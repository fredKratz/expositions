import OMAStatements.S_arxiv_2611_25447

-- Problem: Note on the random triadic process II
-- Upstream: formal-conjectures statements/arxiv-2611.25447.lean:0 (declaration OMA.S_arxiv_2611_25447.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)

namespace OMA.Disproof_2611_25447

open scoped BigOperators
open Finset Classical
open OMA.S_arxiv_2611_25447

noncomputable section

section FiniteProb

def prodWeight {α : Type*} [DecidableEq α] (U : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
  (∏ a ∈ S, q a) * (∏ a ∈ U \ S, (1 - q a))

def prodProb {α : Type*} [DecidableEq α] (U : Finset α) (q : α → ℝ)
    (P : Finset α → Prop) : ℝ :=
  ∑ S ∈ U.powerset, if P S then prodWeight U q S else 0

lemma prodWeight_nonneg {α : Type*} [DecidableEq α] {U : Finset α} {q : α → ℝ}
    (hq : ∀ a ∈ U, 0 ≤ q a ∧ q a ≤ 1) {S : Finset α} (hS : S ∈ U.powerset) :
    0 ≤ prodWeight U q S := by
  have hsub : S ⊆ U := mem_powerset.mp hS
  unfold prodWeight
  apply mul_nonneg
  · exact prod_nonneg fun a ha => (hq a (hsub ha)).1
  · exact prod_nonneg fun a ha => sub_nonneg.mpr (hq a (sdiff_subset ha)).2

lemma prodWeight_insert_of_not_mem {α : Type*} [DecidableEq α] {a : α} {U S : Finset α}
    (haU : a ∉ U) (hSU : S ⊆ U) (q : α → ℝ) :
    prodWeight (insert a U) q S = (1 - q a) * prodWeight U q S := by
  have haS : a ∉ S := fun h => haU (hSU h)
  have hsdiff : insert a U \ S = insert a (U \ S) := by
    ext x
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨rfl | hxU, hxS⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxU, hxS⟩
    · rintro (rfl | ⟨hxU, hxS⟩)
      · exact ⟨Or.inl rfl, haS⟩
      · exact ⟨Or.inr hxU, hxS⟩
  have haUs : a ∉ U \ S := fun h => haU (mem_sdiff.mp h).1
  unfold prodWeight
  rw [hsdiff, prod_insert haUs]
  ring

lemma prodWeight_insert_insert {α : Type*} [DecidableEq α] {a : α} {U S : Finset α}
    (haU : a ∉ U) (hSU : S ⊆ U) (q : α → ℝ) :
    prodWeight (insert a U) q (insert a S) = q a * prodWeight U q S := by
  have haS : a ∉ S := fun h => haU (hSU h)
  have hsdiff : insert a U \ insert a S = U \ S := by
    ext x
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨rfl | hxU, hne, hxS⟩
      · exact (hne rfl).elim
      · exact ⟨hxU, hxS⟩
    · rintro ⟨hxU, hxS⟩
      exact ⟨Or.inr hxU, fun h => haU (h ▸ hxU), hxS⟩
  unfold prodWeight
  rw [prod_insert haS, hsdiff]
  ring

lemma sum_powerset_insert {α : Type*} [DecidableEq α] {a : α} {U : Finset α} (ha : a ∉ U)
    (f : Finset α → ℝ) :
    ∑ S ∈ (insert a U).powerset, f S = ∑ S ∈ U.powerset, (f S + f (insert a S)) := by
  rw [powerset_insert, sum_union]
  · rw [sum_image]
    · rw [← sum_add_distrib]
    · intro S₁ hS₁ S₂ hS₂ hEq
      have ha₁ : a ∉ S₁ := fun h => ha (mem_powerset.mp hS₁ h)
      have ha₂ : a ∉ S₂ := fun h => ha (mem_powerset.mp hS₂ h)
      ext x
      constructor
      · intro hx
        have : x ∈ insert a S₂ := hEq ▸ mem_insert_of_mem hx
        rcases mem_insert.mp this with rfl | hx₂
        · exact (ha₁ hx).elim
        · exact hx₂
      · intro hx
        have : x ∈ insert a S₁ := hEq.symm ▸ mem_insert_of_mem hx
        rcases mem_insert.mp this with rfl | hx₁
        · exact (ha₂ hx).elim
        · exact hx₁
  · rw [disjoint_left]
    intro S hS hIm
    rcases mem_image.mp hIm with ⟨T, _, rfl⟩
    exact ha (mem_powerset.mp hS (mem_insert_self a T))

lemma sum_prodWeight_insert {α : Type*} [DecidableEq α] {a : α} {U : Finset α} (ha : a ∉ U)
    (q : α → ℝ) (f : Finset α → ℝ) :
    ∑ S ∈ (insert a U).powerset, prodWeight (insert a U) q S * f S =
      ∑ S ∈ U.powerset, prodWeight U q S * ((1 - q a) * f S + q a * f (insert a S)) := by
  rw [sum_powerset_insert ha]
  apply sum_congr rfl
  intro S hS
  have hSU : S ⊆ U := mem_powerset.mp hS
  rw [prodWeight_insert_of_not_mem ha hSU, prodWeight_insert_insert ha hSU]
  ring

lemma sum_prodWeight_mul_prod {α : Type*} [DecidableEq α] (U : Finset α) (q g : α → ℝ) :
    ∑ S ∈ U.powerset, prodWeight U q S * (∏ a ∈ S, g a) =
      ∏ a ∈ U, (1 - q a + q a * g a) := by
  induction U using Finset.induction_on with
  | empty =>
    simp [prodWeight]
  | @insert a U ha ih =>
    rw [sum_prodWeight_insert ha, prod_insert ha, ← ih, mul_sum]
    apply sum_congr rfl
    intro S hS
    have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
    rw [prod_insert haS]
    ring

lemma sum_prodWeight_eq_one {α : Type*} [DecidableEq α] (U : Finset α) (q : α → ℝ) :
    ∑ S ∈ U.powerset, prodWeight U q S = 1 := by
  have h := sum_prodWeight_mul_prod U q (fun _ => 1)
  simpa using h

lemma sum_prodWeight_union {α : Type*} [DecidableEq α] {U₁ U₂ : Finset α}
    (hdisj : Disjoint U₁ U₂) (q : α → ℝ) (f : Finset α → ℝ) :
    ∑ S ∈ (U₁ ∪ U₂).powerset, prodWeight (U₁ ∪ U₂) q S * f S =
      ∑ S₁ ∈ U₁.powerset, prodWeight U₁ q S₁ *
        (∑ S₂ ∈ U₂.powerset, prodWeight U₂ q S₂ * f (S₁ ∪ S₂)) := by
  induction U₁ using Finset.induction_on generalizing f with
  | empty =>
    simp [prodWeight]
  | @insert a U₁ ha ih =>
    have hdisj' : Disjoint U₁ U₂ := disjoint_of_subset_left (subset_insert a U₁) hdisj
    have haU₂ : a ∉ U₂ := disjoint_left.mp hdisj (mem_insert_self a U₁)
    have haU : a ∉ U₁ ∪ U₂ := by simp [ha, haU₂]
    rw [insert_union, sum_prodWeight_insert haU]
    have hsplit :
        ∑ S ∈ (U₁ ∪ U₂).powerset,
            prodWeight (U₁ ∪ U₂) q S * ((1 - q a) * f S + q a * f (insert a S)) =
          (1 - q a) * (∑ S ∈ (U₁ ∪ U₂).powerset, prodWeight (U₁ ∪ U₂) q S * f S) +
          q a * (∑ S ∈ (U₁ ∪ U₂).powerset, prodWeight (U₁ ∪ U₂) q S * f (insert a S)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro S _
      ring
    rw [hsplit, ih hdisj' f, ih hdisj' (fun S => f (insert a S))]
    rw [sum_prodWeight_insert ha]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro S₁ _
    have hinner :
        (1 - q a) * (prodWeight U₁ q S₁ * ∑ S₂ ∈ U₂.powerset, prodWeight U₂ q S₂ * f (S₁ ∪ S₂)) +
        q a * (prodWeight U₁ q S₁ * ∑ S₂ ∈ U₂.powerset, prodWeight U₂ q S₂ * f (insert a (S₁ ∪ S₂))) =
        prodWeight U₁ q S₁ *
          ((1 - q a) * (∑ S₂ ∈ U₂.powerset, prodWeight U₂ q S₂ * f (S₁ ∪ S₂)) +
           q a * (∑ S₂ ∈ U₂.powerset, prodWeight U₂ q S₂ * f (insert a S₁ ∪ S₂))) := by
      simp only [insert_union]
      ring
    exact hinner

lemma prodProb_eq_sum_mul {α : Type*} [DecidableEq α] (U : Finset α) (q : α → ℝ)
    (P : Finset α → Prop) :
    prodProb U q P = ∑ S ∈ U.powerset, prodWeight U q S * (if P S then 1 else 0) := by
  unfold prodProb
  apply sum_congr rfl
  intro S _
  split_ifs <;> ring

lemma prodProb_nonneg {α : Type*} [DecidableEq α] {U : Finset α} {q : α → ℝ}
    (hq : ∀ a ∈ U, 0 ≤ q a ∧ q a ≤ 1) (P : Finset α → Prop) :
    0 ≤ prodProb U q P := by
  unfold prodProb
  apply sum_nonneg
  intro S hS
  split_ifs
  · exact prodWeight_nonneg hq hS
  · exact le_rfl

lemma prodProb_compl {α : Type*} [DecidableEq α] (U : Finset α) (q : α → ℝ)
    (P : Finset α → Prop) :
    prodProb U q (fun S => ¬ P S) = 1 - prodProb U q P := by
  have hadd : prodProb U q P + prodProb U q (fun S => ¬ P S) = 1 := by
    unfold prodProb
    rw [← sum_add_distrib]
    trans ∑ S ∈ U.powerset, prodWeight U q S
    · apply sum_congr rfl
      intro S _
      by_cases h : P S <;> simp [h]
    · exact sum_prodWeight_eq_one U q
  linarith

lemma prodProb_le_one {α : Type*} [DecidableEq α] {U : Finset α} {q : α → ℝ}
    (hq : ∀ a ∈ U, 0 ≤ q a ∧ q a ≤ 1) (P : Finset α → Prop) :
    prodProb U q P ≤ 1 := by
  have h := prodProb_nonneg hq (fun S => ¬ P S)
  rw [prodProb_compl] at h
  linarith

lemma prodProb_mono {α : Type*} [DecidableEq α] {U : Finset α} {q : α → ℝ}
    (hq : ∀ a ∈ U, 0 ≤ q a ∧ q a ≤ 1) {P Q : Finset α → Prop}
    (hPQ : ∀ S ∈ U.powerset, P S → Q S) :
    prodProb U q P ≤ prodProb U q Q := by
  classical
  unfold prodProb
  apply sum_le_sum
  intro S hS
  by_cases hP : P S
  · simp [hP, hPQ S hS hP]
  · simp only [hP, ↓reduceIte]
    split_ifs
    · exact prodWeight_nonneg hq hS
    · exact le_rfl

lemma prodProb_congr {α : Type*} [DecidableEq α] {U : Finset α} {q : α → ℝ}
    {P Q : Finset α → Prop} (hPQ : ∀ S ∈ U.powerset, P S ↔ Q S) :
    prodProb U q P = prodProb U q Q := by
  classical
  unfold prodProb
  apply sum_congr rfl
  intro S hS
  simp [hPQ S hS]

lemma prodProb_or_le {α : Type*} [DecidableEq α] {U : Finset α} {q : α → ℝ}
    (hq : ∀ a ∈ U, 0 ≤ q a ∧ q a ≤ 1) (P Q : Finset α → Prop) :
    prodProb U q (fun S => P S ∨ Q S) ≤ prodProb U q P + prodProb U q Q := by
  classical
  unfold prodProb
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  have hw := prodWeight_nonneg hq hS
  by_cases hP : P S <;> by_cases hQ : Q S <;> simp [hP, hQ, hw]

lemma prodProb_exists_le {α ι : Type*} [DecidableEq α] {U : Finset α} {q : α → ℝ}
    (hq : ∀ a ∈ U, 0 ≤ q a ∧ q a ≤ 1) (I : Finset ι) (P : ι → Finset α → Prop) :
    prodProb U q (fun S => ∃ i ∈ I, P i S) ≤ ∑ i ∈ I, prodProb U q (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [prodProb]
  | @insert i I hi ih =>
    rw [sum_insert hi]
    have heq : prodProb U q (fun S => ∃ j ∈ insert i I, P j S) =
        prodProb U q (fun S => P i S ∨ ∃ j ∈ I, P j S) := by
      apply prodProb_congr
      intro S _
      simp
    rw [heq]
    exact (prodProb_or_le hq _ _).trans (add_le_add_right ih _)

lemma prodProb_univ_const {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ)
    (P : Finset α → Prop) :
    prodProb (Finset.univ : Finset α) (fun _ => p) P =
      ∑ S : Finset α,
        if P S then p ^ S.card * (1 - p) ^ (Fintype.card α - S.card) else 0 := by
  unfold prodProb
  rw [powerset_univ]
  apply sum_congr rfl
  intro S _
  unfold prodWeight
  rw [prod_const, prod_const, card_sdiff, inter_univ, card_univ]

lemma prodProb_restrict {α : Type*} [DecidableEq α] {U V : Finset α} (hVU : V ⊆ U)
    (q : α → ℝ) (P : Finset α → Prop)
    (hP : ∀ S ∈ U.powerset, P S ↔ P (S ∩ V)) :
    prodProb U q P = prodProb V q P := by
  classical
  have hU : U = V ∪ (U \ V) := (union_sdiff_of_subset hVU).symm
  have hdisj : Disjoint V (U \ V) := disjoint_sdiff
  rw [prodProb_eq_sum_mul, prodProb_eq_sum_mul]
  conv_lhs => rw [hU]
  rw [sum_prodWeight_union hdisj]
  apply sum_congr rfl
  intro S₁ hS₁
  have hS₁V : S₁ ⊆ V := mem_powerset.mp hS₁
  have hinner :
      ∑ S₂ ∈ (U \ V).powerset,
          prodWeight (U \ V) q S₂ * (if P (S₁ ∪ S₂) then (1 : ℝ) else 0) =
        if P S₁ then 1 else 0 := by
    have hcongr :
        ∑ S₂ ∈ (U \ V).powerset,
            prodWeight (U \ V) q S₂ * (if P (S₁ ∪ S₂) then (1 : ℝ) else 0) =
          ∑ S₂ ∈ (U \ V).powerset,
            prodWeight (U \ V) q S₂ * (if P S₁ then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro S₂ hS₂
      have hS₂sub : S₂ ⊆ U \ V := mem_powerset.mp hS₂
      have hUsub : S₁ ∪ S₂ ∈ U.powerset := by
        rw [mem_powerset, hU]
        exact union_subset_union hS₁V hS₂sub
      have hinter : (S₁ ∪ S₂) ∩ V = S₁ := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hS₁V]
        have hdisj2 : Disjoint S₂ V := disjoint_of_subset_left hS₂sub disjoint_sdiff.symm
        rw [disjoint_iff_inter_eq_empty.mp hdisj2, union_empty]
      have hiff : P (S₁ ∪ S₂) ↔ P S₁ := by
        rw [hP (S₁ ∪ S₂) hUsub, hinter]
      simp [hiff]
    rw [hcongr, ← sum_mul, sum_prodWeight_eq_one, one_mul]
  rw [hinner]

lemma prodProb_nonempty {α : Type*} [DecidableEq α] (B : Finset α) (p : ℝ) :
    prodProb B (fun _ => p) (fun S => S.Nonempty) = 1 - (1 - p) ^ B.card := by
  classical
  have h1 : prodProb B (fun _ => p) (fun S => S.Nonempty) =
      1 - prodProb B (fun _ => p) (fun S => ¬ S.Nonempty) := by
    have := prodProb_compl B (fun _ => p) (fun S => S.Nonempty)
    linarith
  rw [h1]
  congr 1
  unfold prodProb
  rw [sum_eq_single (∅ : Finset α)]
  · simp [prodWeight, prod_const]
  · intro S _ hne
    have : S.Nonempty := nonempty_iff_ne_empty.mpr hne
    simp [this]
  · intro h
    exact (h (empty_mem_powerset B)).elim

lemma prodProb_eq_self {α : Type*} [DecidableEq α] (B : Finset α) (p : ℝ) :
    prodProb B (fun _ => p) (fun S => S = B) = p ^ B.card := by
  classical
  unfold prodProb
  rw [sum_eq_single B]
  · simp [prodWeight, prod_const]
  · intro S _ hne
    simp [hne]
  · intro h
    exact (h (mem_powerset_self B)).elim

lemma prodProb_disjoint_blocks {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {U : Finset α} (q : α → ℝ) (I : Finset ι) (B : ι → Finset α)
    (hBsub : ∀ i ∈ I, B i ⊆ U)
    (hBdisj : (I : Set ι).PairwiseDisjoint B)
    (F : ι → Finset α → Prop) [∀ i S, Decidable (F i S)] (Q : Finset ι → Prop) :
    prodProb U q (fun S => Q (I.filter (fun i => F i (S ∩ B i)))) =
      prodProb I (fun i => prodProb (B i) q (F i)) Q := by
  have hbiSub : I.biUnion B ⊆ U := biUnion_subset.mpr hBsub
  have hrest :
      prodProb U q (fun S => Q (I.filter (fun i => F i (S ∩ B i)))) =
        prodProb (I.biUnion B) q (fun S => Q (I.filter (fun i => F i (S ∩ B i)))) := by
    apply prodProb_restrict hbiSub
    intro S _
    have hfilt : I.filter (fun i => F i (S ∩ B i)) =
        I.filter (fun i => F i ((S ∩ I.biUnion B) ∩ B i)) := by
      apply filter_congr
      intro i hi
      have hBi : B i ⊆ I.biUnion B := subset_biUnion_of_mem B hi
      have : (S ∩ I.biUnion B) ∩ B i = S ∩ B i := by
        rw [inter_assoc, inter_eq_right.mpr hBi]
      rw [this]
    rw [hfilt]
  rw [hrest]
  clear hBsub hbiSub hrest U
  induction I using Finset.induction_on generalizing Q with
  | empty =>
    simp [prodProb, prodWeight]
  | @insert i I hi ih =>
    have hBdisj' : (I : Set ι).PairwiseDisjoint B :=
      hBdisj.subset (by simp)
    have hdisjBi : Disjoint (B i) (I.biUnion B) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hBdisj (mem_coe.mpr (mem_insert_self i I))
        (mem_coe.mpr (mem_insert_of_mem hj)) (fun h => hi (h ▸ hj))
    rw [biUnion_insert, prodProb_eq_sum_mul, sum_prodWeight_union hdisjBi]
    have hstep :
        ∑ S₁ ∈ (B i).powerset, prodWeight (B i) q S₁ *
            (∑ S₂ ∈ (I.biUnion B).powerset, prodWeight (I.biUnion B) q S₂ *
              if Q ((insert i I).filter (fun j => F j ((S₁ ∪ S₂) ∩ B j))) then 1 else 0) =
          (prodProb (B i) q (F i)) *
            prodProb I (fun j => prodProb (B j) q (F j)) (fun T => Q (insert i T)) +
          (1 - prodProb (B i) q (F i)) *
            prodProb I (fun j => prodProb (B j) q (F j)) Q := by
      have hinner : ∀ S₁ ∈ (B i).powerset,
          ∑ S₂ ∈ (I.biUnion B).powerset, prodWeight (I.biUnion B) q S₂ *
            (if Q ((insert i I).filter (fun j => F j ((S₁ ∪ S₂) ∩ B j))) then 1 else 0) =
          if F i S₁ then
            prodProb I (fun j => prodProb (B j) q (F j)) (fun T => Q (insert i T))
          else
            prodProb I (fun j => prodProb (B j) q (F j)) Q := by
        intro S₁ hS₁
        have hS₁sub : S₁ ⊆ B i := mem_powerset.mp hS₁
        have hcongr :
            ∑ S₂ ∈ (I.biUnion B).powerset, prodWeight (I.biUnion B) q S₂ *
              (if Q ((insert i I).filter (fun j => F j ((S₁ ∪ S₂) ∩ B j))) then 1 else 0) =
            ∑ S₂ ∈ (I.biUnion B).powerset, prodWeight (I.biUnion B) q S₂ *
              (if (if F i S₁ then Q (insert i (I.filter (fun j => F j (S₂ ∩ B j))))
                   else Q (I.filter (fun j => F j (S₂ ∩ B j)))) then 1 else 0) := by
          apply sum_congr rfl
          intro S₂ hS₂
          have hS₂sub : S₂ ⊆ I.biUnion B := mem_powerset.mp hS₂
          have hS₁₂i : (S₁ ∪ S₂) ∩ B i = S₁ := by
            rw [union_inter_distrib_right, inter_eq_left.mpr hS₁sub]
            have hdisj2 : Disjoint S₂ (B i) := disjoint_of_subset_left hS₂sub hdisjBi.symm
            rw [disjoint_iff_inter_eq_empty.mp hdisj2, union_empty]
          have hfilt : (insert i I).filter (fun j => F j ((S₁ ∪ S₂) ∩ B j)) =
              if F i S₁ then insert i (I.filter (fun j => F j (S₂ ∩ B j)))
              else I.filter (fun j => F j (S₂ ∩ B j)) := by
            rw [filter_insert, hS₁₂i]
            have hI : I.filter (fun j => F j ((S₁ ∪ S₂) ∩ B j)) =
                I.filter (fun j => F j (S₂ ∩ B j)) := by
              apply filter_congr
              intro j hj
              have hBjSub : B j ⊆ I.biUnion B := subset_biUnion_of_mem B hj
              have hdisj1 : Disjoint S₁ (B j) :=
                disjoint_of_subset_left hS₁sub (disjoint_of_subset_right hBjSub hdisjBi)
              rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hdisj1, empty_union]
            rw [hI]
          rw [hfilt]
          by_cases hFi : F i S₁ <;> simp [hFi]
        rw [hcongr]
        by_cases hFi : F i S₁
        · simp only [hFi, ↓reduceIte]
          rw [← prodProb_eq_sum_mul, ih hBdisj' (fun T => Q (insert i T))]
        · simp only [hFi, ↓reduceIte]
          rw [← prodProb_eq_sum_mul, ih hBdisj' Q]
      calc
        ∑ S₁ ∈ (B i).powerset, prodWeight (B i) q S₁ *
            (∑ S₂ ∈ (I.biUnion B).powerset, prodWeight (I.biUnion B) q S₂ *
              if Q ((insert i I).filter (fun j => F j ((S₁ ∪ S₂) ∩ B j))) then 1 else 0)
            = ∑ S₁ ∈ (B i).powerset, prodWeight (B i) q S₁ *
                (if F i S₁ then prodProb I (fun j => prodProb (B j) q (F j)) (fun T => Q (insert i T))
                 else prodProb I (fun j => prodProb (B j) q (F j)) Q) := by
              apply sum_congr rfl
              intro S₁ hS₁
              rw [hinner S₁ hS₁]
        _ = (∑ S₁ ∈ (B i).powerset, if F i S₁ then prodWeight (B i) q S₁ else 0) *
              prodProb I (fun j => prodProb (B j) q (F j)) (fun T => Q (insert i T)) +
            (∑ S₁ ∈ (B i).powerset, if ¬ F i S₁ then prodWeight (B i) q S₁ else 0) *
              prodProb I (fun j => prodProb (B j) q (F j)) Q := by
              rw [sum_mul, sum_mul, ← sum_add_distrib]
              apply sum_congr rfl
              intro S₁ _
              by_cases hFi : F i S₁ <;> simp [hFi]
        _ = prodProb (B i) q (F i) *
              prodProb I (fun j => prodProb (B j) q (F j)) (fun T => Q (insert i T)) +
            (1 - prodProb (B i) q (F i)) *
              prodProb I (fun j => prodProb (B j) q (F j)) Q := by
              have hc : (∑ S₁ ∈ (B i).powerset, if ¬ F i S₁ then prodWeight (B i) q S₁ else 0) =
                  1 - prodProb (B i) q (F i) := by
                rw [← prodProb_compl (B i) q (F i)]
                unfold prodProb
                apply sum_congr rfl
                intro S _
                by_cases h : F i S <;> simp [h]
              have hp : (∑ S₁ ∈ (B i).powerset, if F i S₁ then prodWeight (B i) q S₁ else 0) =
                  prodProb (B i) q (F i) := by
                unfold prodProb
                apply sum_congr rfl
                intro S _
                by_cases h : F i S <;> simp [h]
              rw [hc, hp]
    rw [hstep]
    conv_rhs => rw [prodProb_eq_sum_mul, sum_prodWeight_insert hi]
    conv_lhs =>
      rw [prodProb_eq_sum_mul I _ (fun T => Q (insert i T)), prodProb_eq_sum_mul I _ Q,
        mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    ring

lemma prodProb_cond_union {α : Type*} [DecidableEq α] {U₁ U₂ : Finset α}
    (hdisj : Disjoint U₁ U₂) {q : α → ℝ} (hq : ∀ a ∈ U₁ ∪ U₂, 0 ≤ q a ∧ q a ≤ 1)
    (E₁ : Finset α → Prop) (E₂ : Finset α → Finset α → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ S₁ ∈ U₁.powerset, E₁ S₁ → prodProb U₂ q (fun S₂ => ¬ E₂ S₁ S₂) ≤ δ) :
    prodProb (U₁ ∪ U₂) q (fun S => ¬ (E₁ (S ∩ U₁) ∧ E₂ (S ∩ U₁) (S ∩ U₂))) ≤
      prodProb U₁ q (fun S₁ => ¬ E₁ S₁) + δ := by
  have hq₁ : ∀ a ∈ U₁, 0 ≤ q a ∧ q a ≤ 1 := fun a ha => hq a (mem_union_left U₂ ha)
  rw [prodProb_eq_sum_mul, sum_prodWeight_union hdisj]
  have hbound :
      ∑ S₁ ∈ U₁.powerset, prodWeight U₁ q S₁ *
          (∑ S₂ ∈ U₂.powerset, prodWeight U₂ q S₂ *
            (by exact if ¬ (E₁ ((S₁ ∪ S₂) ∩ U₁) ∧ E₂ ((S₁ ∪ S₂) ∩ U₁) ((S₁ ∪ S₂) ∩ U₂)) then 1 else 0)) ≤
        ∑ S₁ ∈ U₁.powerset, prodWeight U₁ q S₁ *
          ((if E₁ S₁ then (0 : ℝ) else 1) + δ) := by
    apply sum_le_sum
    intro S₁ hS₁
    have hS₁sub : S₁ ⊆ U₁ := mem_powerset.mp hS₁
    have hw₁ : 0 ≤ prodWeight U₁ q S₁ := prodWeight_nonneg hq₁ hS₁
    apply mul_le_mul_of_nonneg_left _ hw₁
    have hinterEq : ∀ S₂ ∈ U₂.powerset,
        (S₁ ∪ S₂) ∩ U₁ = S₁ ∧ (S₁ ∪ S₂) ∩ U₂ = S₂ := by
      intro S₂ hS₂
      have hS₂sub : S₂ ⊆ U₂ := mem_powerset.mp hS₂
      constructor
      · rw [union_inter_distrib_right, inter_eq_left.mpr hS₁sub]
        have hd : Disjoint S₂ U₁ := disjoint_of_subset_left hS₂sub hdisj.symm
        rw [disjoint_iff_inter_eq_empty.mp hd, union_empty]
      · rw [union_inter_distrib_right, inter_eq_left.mpr hS₂sub]
        have hd : Disjoint S₁ U₂ := disjoint_of_subset_left hS₁sub hdisj
        rw [disjoint_iff_inter_eq_empty.mp hd, empty_union]
    by_cases hE₁ : E₁ S₁
    · simp only [hE₁, ↓reduceIte, zero_add]
      have hcongr :
          ∑ S₂ ∈ U₂.powerset, prodWeight U₂ q S₂ *
            (if ¬ (E₁ ((S₁ ∪ S₂) ∩ U₁) ∧ E₂ ((S₁ ∪ S₂) ∩ U₁) ((S₁ ∪ S₂) ∩ U₂)) then (1 : ℝ) else 0) =
          prodProb U₂ q (fun S₂ => ¬ E₂ S₁ S₂) := by
        rw [prodProb_eq_sum_mul]
        apply sum_congr rfl
        intro S₂ hS₂
        rcases hinterEq S₂ hS₂ with ⟨h1, h2⟩
        rw [h1, h2]
        by_cases h2' : E₂ S₁ S₂ <;> simp [hE₁, h2']
      rw [hcongr]
      exact hstep S₁ hS₁ hE₁
    · simp only [hE₁, ↓reduceIte]
      have hcongr :
          ∑ S₂ ∈ U₂.powerset, prodWeight U₂ q S₂ *
            (if ¬ (E₁ ((S₁ ∪ S₂) ∩ U₁) ∧ E₂ ((S₁ ∪ S₂) ∩ U₁) ((S₁ ∪ S₂) ∩ U₂)) then (1 : ℝ) else 0) =
          1 := by
        trans ∑ S₂ ∈ U₂.powerset, prodWeight U₂ q S₂
        · apply sum_congr rfl
          intro S₂ hS₂
          rcases hinterEq S₂ hS₂ with ⟨h1, _⟩
          rw [h1]
          simp [hE₁]
        · exact sum_prodWeight_eq_one U₂ q
      rw [hcongr]
      linarith
  have heq_rhs :
      ∑ S₁ ∈ U₁.powerset, prodWeight U₁ q S₁ * ((if E₁ S₁ then (0 : ℝ) else 1) + δ) =
        prodProb U₁ q (fun S₁ => ¬ E₁ S₁) + δ := by
    have hsplit :
        ∑ S₁ ∈ U₁.powerset, prodWeight U₁ q S₁ * ((if E₁ S₁ then (0 : ℝ) else 1) + δ) =
        (∑ S₁ ∈ U₁.powerset, prodWeight U₁ q S₁ * (if E₁ S₁ then (0 : ℝ) else 1)) +
          (∑ S₁ ∈ U₁.powerset, prodWeight U₁ q S₁) * δ := by
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro S₁ _
      ring
    rw [hsplit, sum_prodWeight_eq_one, one_mul]
    congr 1
    rw [prodProb_eq_sum_mul]
    apply sum_congr rfl
    intro S₁ _
    by_cases h : E₁ S₁ <;> simp [h]
  convert hbound.trans_eq heq_rhs using 1
  apply sum_congr rfl
  intro S₁ _
  congr 1
  apply sum_congr rfl
  intro S₂ _
  by_cases h : E₁ ((S₁ ∪ S₂) ∩ U₁) ∧ E₂ ((S₁ ∪ S₂) ∩ U₁) ((S₁ ∪ S₂) ∩ U₂) <;> simp [h]

lemma exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 8 / 13 := by
  have h1 : (13 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  rw [inv_le_comm₀ hpos (by norm_num)]
  norm_num
  exact h1

lemma chernoff_lower_half {α : Type*} [DecidableEq α] (U : Finset α) (q : α → ℝ) (p M : ℝ)
    (hp0 : 0 ≤ p) (hq : ∀ a ∈ U, p ≤ q a ∧ q a ≤ 1)
    (hM : M ≤ (1 / 2 : ℝ) * (U.card : ℝ) * p) :
    prodProb U q (fun S => (S.card : ℝ) ≤ M) ≤ Real.exp (-(1 / 8 : ℝ) * (U.card : ℝ) * p) := by
  classical
  have hq01 : ∀ a ∈ U, 0 ≤ q a ∧ q a ≤ 1 := fun a ha => ⟨hp0.trans (hq a ha).1, (hq a ha).2⟩
  have hmarkov :
      Real.exp (-(1 / 2 : ℝ) * M) * prodProb U q (fun S => (S.card : ℝ) ≤ M) ≤
        ∑ S ∈ U.powerset, prodWeight U q S * (∏ _a ∈ S, Real.exp (-(1 / 2 : ℝ))) := by
    rw [prodProb_eq_sum_mul, mul_sum]
    apply sum_le_sum
    intro S hS
    have hw := prodWeight_nonneg hq01 hS
    rw [prod_const, ← Real.exp_nat_mul]
    by_cases hcard : (S.card : ℝ) ≤ M
    · simp only [hcard, ↓reduceIte, mul_one]
      rw [mul_comm (Real.exp _)]
      apply mul_le_mul_of_nonneg_left _ hw
      apply Real.exp_le_exp.mpr
      linarith
    · simp only [hcard, ↓reduceIte, mul_zero]
      exact mul_nonneg hw (Real.exp_pos _).le
  rw [sum_prodWeight_mul_prod] at hmarkov
  have hprod :
      ∏ a ∈ U, (1 - q a + q a * Real.exp (-(1 / 2 : ℝ))) ≤
        Real.exp (-(5 / 13 : ℝ) * (U.card : ℝ) * p) := by
    have hterm : ∀ a ∈ U, 1 - q a + q a * Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(5 / 13 : ℝ) * p) := by
      intro a ha
      have hqa0 : 0 ≤ q a := hp0.trans (hq a ha).1
      have hqa_p : p ≤ q a := (hq a ha).1
      have hstep1 : 1 - q a + q a * Real.exp (-(1 / 2 : ℝ)) ≤ 1 - (5 / 13 : ℝ) * q a := by
        have := mul_le_mul_of_nonneg_left exp_neg_half_le hqa0
        linarith
      have hstep2 : 1 - (5 / 13 : ℝ) * q a ≤ 1 - (5 / 13 : ℝ) * p := by linarith
      have hstep3 : 1 - (5 / 13 : ℝ) * p ≤ Real.exp (-(5 / 13 : ℝ) * p) := by
        have := Real.add_one_le_exp (-(5 / 13 : ℝ) * p)
        linarith
      exact hstep1.trans (hstep2.trans hstep3)
    have hnonneg : ∀ a ∈ U, 0 ≤ 1 - q a + q a * Real.exp (-(1 / 2 : ℝ)) := by
      intro a ha
      have h1 : 0 ≤ 1 - q a := sub_nonneg.mpr (hq a ha).2
      have h2 : 0 ≤ q a * Real.exp (-(1 / 2 : ℝ)) :=
        mul_nonneg (hp0.trans (hq a ha).1) (Real.exp_pos _).le
      linarith
    calc
      ∏ a ∈ U, (1 - q a + q a * Real.exp (-(1 / 2 : ℝ)))
          ≤ ∏ _a ∈ U, Real.exp (-(5 / 13 : ℝ) * p) := prod_le_prod hnonneg hterm
      _ = (Real.exp (-(5 / 13 : ℝ) * p)) ^ U.card := prod_const _
      _ = Real.exp ((U.card : ℝ) * (-(5 / 13 : ℝ) * p)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-(5 / 13 : ℝ) * (U.card : ℝ) * p) := by ring_nf
  have hcomb : Real.exp (-(1 / 2 : ℝ) * M) * prodProb U q (fun S => (S.card : ℝ) ≤ M) ≤
      Real.exp (-(5 / 13 : ℝ) * (U.card : ℝ) * p) := hmarkov.trans hprod
  have hmul : prodProb U q (fun S => (S.card : ℝ) ≤ M) ≤
      Real.exp ((1 / 2 : ℝ) * M) * Real.exp (-(5 / 13 : ℝ) * (U.card : ℝ) * p) := by
    have hpos : (0 : ℝ) < Real.exp ((1 / 2 : ℝ) * M) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_left hcomb hpos.le
    rw [← mul_assoc, ← Real.exp_add] at h1
    have hzero : (1 / 2 : ℝ) * M + -(1 / 2 : ℝ) * M = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul] at h1
    exact h1
  rw [← Real.exp_add] at hmul
  apply hmul.trans
  apply Real.exp_le_exp.mpr
  have hUp : 0 ≤ (U.card : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp0
  linarith

lemma chernoff_upper_one_twelfth {α : Type*} [DecidableEq α] (U : Finset α) (q : α → ℝ)
    (hq : ∀ a ∈ U, 0 ≤ q a ∧ q a ≤ 1 / 50) :
    prodProb U q (fun S => (1 / 12 : ℝ) * (U.card : ℝ) ≤ (S.card : ℝ)) ≤
      Real.exp (-(1 / 25 : ℝ) * (U.card : ℝ)) := by
  classical
  have hq01 : ∀ a ∈ U, 0 ≤ q a ∧ q a ≤ 1 := fun a ha => ⟨(hq a ha).1, (hq a ha).2.trans (by norm_num)⟩
  have hmarkov :
      Real.exp ((1 / 12 : ℝ) * (U.card : ℝ)) *
          prodProb U q (fun S => (1 / 12 : ℝ) * (U.card : ℝ) ≤ (S.card : ℝ)) ≤
        ∑ S ∈ U.powerset, prodWeight U q S * (∏ _a ∈ S, Real.exp (1 : ℝ)) := by
    rw [prodProb_eq_sum_mul, mul_sum]
    apply sum_le_sum
    intro S hS
    have hw := prodWeight_nonneg hq01 hS
    rw [prod_const, ← Real.exp_nat_mul, mul_one]
    by_cases hcard : (1 / 12 : ℝ) * (U.card : ℝ) ≤ (S.card : ℝ)
    · simp only [hcard, ↓reduceIte, mul_one]
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcard) hw
    · simp only [hcard, ↓reduceIte, mul_zero]
      exact mul_nonneg hw (Real.exp_pos _).le
  rw [sum_prodWeight_mul_prod] at hmarkov
  have hexp1 : Real.exp (1 : ℝ) ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hprod :
      ∏ a ∈ U, (1 - q a + q a * Real.exp (1 : ℝ)) ≤ Real.exp ((1 / 25 : ℝ) * (U.card : ℝ)) := by
    have hterm : ∀ a ∈ U, 1 - q a + q a * Real.exp (1 : ℝ) ≤ Real.exp (1 / 25 : ℝ) := by
      intro a ha
      have hqa0 : 0 ≤ q a := (hq a ha).1
      have hqa_ub : q a ≤ 1 / 50 := (hq a ha).2
      have h1 : 1 - q a + q a * Real.exp (1 : ℝ) ≤ 1 + 2 * q a := by
        have := mul_le_mul_of_nonneg_left hexp1 hqa0
        linarith
      have h2 : 1 + 2 * q a ≤ 1 + (1 / 25 : ℝ) := by linarith
      have h3 : 1 + (1 / 25 : ℝ) ≤ Real.exp (1 / 25 : ℝ) := by
        have := Real.add_one_le_exp (1 / 25 : ℝ)
        linarith
      exact h1.trans (h2.trans h3)
    have hnonneg : ∀ a ∈ U, 0 ≤ 1 - q a + q a * Real.exp (1 : ℝ) := by
      intro a ha
      have h1 : 0 ≤ 1 - q a := sub_nonneg.mpr ((hq a ha).2.trans (by norm_num))
      have h2 : 0 ≤ q a * Real.exp (1 : ℝ) := mul_nonneg (hq a ha).1 (Real.exp_pos _).le
      linarith
    calc
      ∏ a ∈ U, (1 - q a + q a * Real.exp (1 : ℝ))
          ≤ ∏ _a ∈ U, Real.exp (1 / 25 : ℝ) := prod_le_prod hnonneg hterm
      _ = (Real.exp (1 / 25 : ℝ)) ^ U.card := prod_const _
      _ = Real.exp ((U.card : ℝ) * (1 / 25 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((1 / 25 : ℝ) * (U.card : ℝ)) := by ring_nf
  have hcomb := hmarkov.trans hprod
  have hmul :
      prodProb U q (fun S => (1 / 12 : ℝ) * (U.card : ℝ) ≤ (S.card : ℝ)) ≤
        Real.exp (-(1 / 12 : ℝ) * (U.card : ℝ)) * Real.exp ((1 / 25 : ℝ) * (U.card : ℝ)) := by
    have hpos : (0 : ℝ) < Real.exp (-(1 / 12 : ℝ) * (U.card : ℝ)) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_left hcomb hpos.le
    rw [← mul_assoc, ← Real.exp_add] at h1
    have hzero : -(1 / 12 : ℝ) * (U.card : ℝ) + (1 / 12 : ℝ) * (U.card : ℝ) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul] at h1
    exact h1
  rw [← Real.exp_add] at hmul
  apply hmul.trans
  apply Real.exp_le_exp.mpr
  have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  linarith

end FiniteProb


section Params

def C_const : ℕ := 128
def kParam : ℕ := 512 ^ 4
def mParam : ℕ := 2 * kParam
def rParam : ℕ := mParam + 2
def N0 : ℕ := 2 ^ 144

def pFn (n : ℕ) : ℝ := min 1 ((C_const : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)))

def layerSize (n t : ℕ) : ℕ := (n - mParam) / (4 * t * (t + 1))

def kOf (n t : ℕ) (pt : ℝ) : ℕ :=
  ⌊(3 / 16 : ℝ) * (layerSize n t : ℝ) * pt ^ 2⌋₊

def pSeq (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => pFn n
  | t + 2 => 1 - (1 - pFn n) ^ (mParam * kOf n (t + 1) (pSeq n (t + 1)))

def kTarget (n t : ℕ) : ℕ := kOf n t (pSeq n t)

lemma four_le_rParam : 4 ≤ rParam := by
  unfold rParam mParam kParam
  norm_num

lemma rParam_sub_two : rParam - 2 = mParam := by
  unfold rParam
  omega

lemma pFn_mem_Icc (n : ℕ) : pFn n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold pFn
  constructor
  · apply le_min zero_le_one
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact min_le_left _ _

lemma rpow_neg_half_eq_inv_sqrt (n : ℕ) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow]

lemma pFn_eq_div_sqrt {n : ℕ} (hn : N0 ≤ n) :
    pFn n = (C_const : ℝ) / Real.sqrt (n : ℝ) := by
  unfold pFn
  rw [rpow_neg_half_eq_inv_sqrt, ← div_eq_mul_inv]
  apply min_eq_right
  have hn' : (C_const : ℝ) ^ 2 ≤ (n : ℝ) := by
    have : C_const ^ 2 ≤ N0 := by unfold C_const N0; norm_num
    exact_mod_cast this.trans hn
  have hsqrt : (C_const : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg C_const)]
    exact Real.sqrt_le_sqrt hn'
  have hpos : (0 : ℝ) < Real.sqrt (n : ℝ) := by
    have : (0 : ℝ) < C_const := by unfold C_const; norm_num
    linarith
  exact (div_le_one hpos).mpr hsqrt

lemma pow_le_two_mul_factorial (k : ℕ) : k ^ k ≤ (2 * k).factorial := by
  have hprod : ∏ i ∈ Finset.Icc (k + 1) (2 * k), i ≤ (2 * k).factorial := by
    have hfac : (2 * k).factorial = ∏ i ∈ Finset.Icc 1 (2 * k), i := by
      have h1 : ∀ m : ℕ, m.factorial = ∏ i ∈ Finset.Icc 1 m, i := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.factorial_succ, ih]
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x
            simp only [mem_Icc, mem_insert]
            omega
          rw [hIcc, prod_insert]
          · simp [mem_Icc]
      exact h1 (2 * k)
    rw [hfac]
    have hsub : Finset.Icc (k + 1) (2 * k) ⊆ Finset.Icc 1 (2 * k) := by
      intro x hx
      simp only [mem_Icc] at hx ⊢
      omega
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun i hi _ => by
      simp only [mem_Icc] at hi
      omega
  have hlb : k ^ k ≤ ∏ i ∈ Finset.Icc (k + 1) (2 * k), i := by
    have hcard : (Finset.Icc (k + 1) (2 * k)).card = k := by
      rw [Nat.card_Icc]
      omega
    calc
      k ^ k = ∏ _i ∈ Finset.Icc (k + 1) (2 * k), k := by rw [prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.Icc (k + 1) (2 * k), i := by
        apply prod_le_prod'
        intro i hi
        simp only [mem_Icc] at hi
        omega
  exact hlb.trans hprod

lemma proposedThreshold_lower (n : ℕ) :
    2 * (C_const : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ proposedThreshold rParam n := by
  unfold proposedThreshold
  rw [rParam_sub_two]
  have hm_pos : (0 : ℝ) < (mParam : ℝ) := by unfold mParam kParam; positivity
  have hk_pos : (0 : ℝ) < (kParam : ℝ) := by unfold kParam; positivity
  have hr_sub : (rParam : ℝ) - 2 = (mParam : ℝ) := by
    have : rParam = mParam + 2 := rfl
    rw [this]; push_cast; ring
  have h2r4 : 2 * (rParam : ℝ) - 4 = 4 * (kParam : ℝ) := by
    have h1 : rParam = 2 * kParam + 2 := rfl
    rw [h1]; push_cast; ring
  have h2r5 : 2 * (rParam : ℝ) - 5 = 2 * (mParam : ℝ) - 1 := by
    have h1 : rParam = mParam + 2 := rfl
    rw [h1]; push_cast; ring
  have hfac_lb : (4 * C_const : ℝ) ≤ ((mParam.factorial : ℝ)) ^ (1 / (2 * (rParam : ℝ) - 4)) := by
    have h1 : (kParam : ℝ) ^ kParam ≤ (mParam.factorial : ℝ) := by
      exact_mod_cast pow_le_two_mul_factorial kParam
    have hexp_nonneg : (0 : ℝ) ≤ 1 / (2 * (rParam : ℝ) - 4) := by
      rw [h2r4]; positivity
    have h2 : ((kParam : ℝ) ^ kParam) ^ (1 / (4 * (kParam : ℝ))) ≤
        (mParam.factorial : ℝ) ^ (1 / (4 * (kParam : ℝ))) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [h2r4]
    refine le_trans ?_ h2
    rw [← Real.rpow_natCast (kParam : ℝ) kParam, ← Real.rpow_mul hk_pos.le]
    have hmul : (kParam : ℝ) * (1 / (4 * (kParam : ℝ))) = 1 / 4 := by
      field_simp [hk_pos.ne']
    rw [hmul]
    have hk_eq : (kParam : ℝ) = (4 * (C_const : ℝ)) ^ (4 : ℕ) := by
      unfold kParam C_const; norm_num
    have h4C0 : (0 : ℝ) ≤ 4 * (C_const : ℝ) := by unfold C_const; norm_num
    rw [hk_eq, ← Real.rpow_natCast (4 * (C_const : ℝ)) 4, ← Real.rpow_mul h4C0]
    norm_num
  have hratio_ge_one :
      (1 : ℝ) ≤ ((2 * (rParam : ℝ) - 5) / ((rParam : ℝ) - 2)) ^
        ((2 * (rParam : ℝ) - 5) / (2 * (rParam : ℝ) - 4)) := by
    apply Real.one_le_rpow
    · rw [h2r5, hr_sub]
      rw [one_le_div hm_pos]
      have : (1 : ℝ) ≤ mParam := by unfold mParam kParam; norm_num
      linarith
    · rw [h2r5, h2r4]
      have hm1 : (1 : ℝ) ≤ mParam := by unfold mParam kParam; norm_num
      exact div_nonneg (by linarith) (by positivity)
  have hprod : 2 * (C_const : ℝ) ≤
      (1 / 2 : ℝ) * (mParam.factorial : ℝ) ^ (1 / (2 * (rParam : ℝ) - 4)) *
        ((2 * (rParam : ℝ) - 5) / ((rParam : ℝ) - 2)) ^
          ((2 * (rParam : ℝ) - 5) / (2 * (rParam : ℝ) - 4)) := by
    have h1 : 2 * (C_const : ℝ) ≤ (1 / 2 : ℝ) * (mParam.factorial : ℝ) ^ (1 / (2 * (rParam : ℝ) - 4)) := by
      linarith
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * (mParam.factorial : ℝ) ^ (1 / (2 * (rParam : ℝ) - 4)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc
      2 * (C_const : ℝ) ≤ (1 / 2 : ℝ) * (mParam.factorial : ℝ) ^ (1 / (2 * (rParam : ℝ) - 4)) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio_ge_one h2
  exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma pFn_le_half_threshold :
    ∀ᶠ n in Filter.atTop, pFn n ≤ (1 - (1 / 2 : ℝ)) * proposedThreshold rParam n := by
  filter_upwards with n
  have h1 : pFn n ≤ (C_const : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := min_le_right _ _
  have h2 := proposedThreshold_lower n
  linarith

lemma pSeq_mem_Icc (n t : ℕ) : 0 ≤ pSeq n t ∧ pSeq n t ≤ 1 := by
  cases t with
  | zero => simp [pSeq]
  | succ t =>
    cases t with
    | zero => exact pFn_mem_Icc n
    | succ t =>
      simp only [pSeq]
      have hp := pFn_mem_Icc n
      have h1 : 0 ≤ 1 - pFn n := sub_nonneg.mpr hp.2
      have h2 : 1 - pFn n ≤ 1 := by linarith [hp.1]
      set E := mParam * kOf n (t + 1) (pSeq n (t + 1))
      have hpow0 : 0 ≤ (1 - pFn n) ^ E := pow_nonneg h1 E
      have hpow1 : (1 - pFn n) ^ E ≤ 1 := pow_le_one₀ h1 h2
      constructor <;> linarith

lemma one_sub_pow_le_add_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    (1 - p) ^ K ≤ 1 - (K : ℝ) * p + ((K : ℝ) * (K - 1) / 2) * p ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hmul := mul_le_mul_of_nonneg_right ih h1p
    push_cast
    have hrem : (1 - (K : ℝ) * p + ((K : ℝ) * ((K : ℝ) - 1) / 2) * p ^ 2) * (1 - p) ≤
        1 - ((K : ℝ) + 1) * p + (((K : ℝ) + 1) * ((K : ℝ) + 1 - 1) / 2) * p ^ 2 := by
      have hdiff :
          (1 - ((K : ℝ) + 1) * p + (((K : ℝ) + 1) * ((K : ℝ) + 1 - 1) / 2) * p ^ 2) -
          (1 - (K : ℝ) * p + ((K : ℝ) * ((K : ℝ) - 1) / 2) * p ^ 2) * (1 - p) =
          ((K : ℝ) * ((K : ℝ) - 1) / 2) * p ^ 3 := by ring
      have hKnonneg : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) / 2 := by
        cases K with
        | zero => simp
        | succ K' =>
          push_cast
          have : ((K' : ℝ) + 1) * ((K' : ℝ) + 1 - 1) / 2 = ((K' : ℝ) + 1) * (K' : ℝ) / 2 := by ring
          rw [this]
          positivity
      have hcub : 0 ≤ ((K : ℝ) * ((K : ℝ) - 1) / 2) * p ^ 3 := mul_nonneg hKnonneg (pow_nonneg hp0 3)
      linarith
    exact hmul.trans hrem

lemma one_sub_pow_ge_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {K : ℕ}
    (hKp : (K : ℝ) * p ≤ 1) :
    (1 / 2 : ℝ) * (K : ℝ) * p ≤ 1 - (1 - p) ^ K := by
  have h1 := one_sub_pow_le_add_sq hp0 hp1 K
  have h2 : ((K : ℝ) * ((K : ℝ) - 1) / 2) * p ^ 2 ≤ (1 / 2 : ℝ) * (K : ℝ) * p := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hKp0 : 0 ≤ (K : ℝ) * p := mul_nonneg hK0 hp0
    nlinarith
  linarith

lemma one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (K : ℕ) :
    (1 - p) ^ K ≤ Real.exp (-(K : ℝ) * p) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc
    (1 - p) ^ K ≤ (Real.exp (-p)) ^ K := pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1 K
    _ = Real.exp ((K : ℝ) * (-p)) := (Real.exp_nat_mul (-p) K).symm
    _ = Real.exp (-(K : ℝ) * p) := by ring_nf

lemma lt_one_of_one_sub_pow_lt_half {p : ℝ} (hp1 : p ≤ 1) {K : ℕ}
    (h : 1 - (1 - p) ^ K < 1 / 2) :
    (K : ℝ) * p < 1 := by
  by_contra hge
  push Not at hge
  have h1 := one_sub_pow_le_exp hp1 K
  have h2 : Real.exp (-(K : ℝ) * p) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h2e : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num
    exact h2e
  linarith

lemma layerSize_lower {n t : ℕ} (hn : N0 ≤ n) (ht1 : 1 ≤ t) (htn : 16 * t * (t + 1) ≤ n) :
    (n : ℝ) / (8 * (t : ℝ) * ((t : ℝ) + 1)) ≤ (layerSize n t : ℝ) := by
  unfold layerSize
  have h4m : 4 * mParam ≤ n := by
    have : 4 * mParam ≤ N0 := by unfold mParam kParam N0; norm_num
    exact this.trans hn
  have hden_pos : (0 : ℝ) < 4 * (t : ℝ) * ((t : ℝ) + 1) := by positivity
  have hdiv : ((n - mParam : ℕ) : ℝ) / (4 * (t : ℝ) * ((t : ℝ) + 1)) - 1 <
      (((n - mParam) / (4 * t * (t + 1)) : ℕ) : ℝ) := by
    have hnat : (n - mParam) < ((n - mParam) / (4 * t * (t + 1)) + 1) * (4 * t * (t + 1)) := by
      have hd : 0 < 4 * t * (t + 1) := by positivity
      have := Nat.lt_div_mul_add hd (a := n - mParam)
      linarith
    have hreal : ((n - mParam : ℕ) : ℝ) <
        ((((n - mParam) / (4 * t * (t + 1)) : ℕ) : ℝ) + 1) * (4 * (t : ℝ) * ((t : ℝ) + 1)) := by
      exact_mod_cast hnat
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hden_pos]
    exact hreal
  have hsub : (3 / 4 : ℝ) * (n : ℝ) ≤ ((n - mParam : ℕ) : ℝ) := by
    have hmle : mParam ≤ n := by omega
    rw [Nat.cast_sub hmle]
    have h4mR : 4 * (mParam : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4m
    linarith
  have hhtnR : 16 * (t : ℝ) * ((t : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast htn
  have hstep : (n : ℝ) / (8 * (t : ℝ) * ((t : ℝ) + 1)) + 1 ≤
      ((3 / 4 : ℝ) * (n : ℝ)) / (4 * (t : ℝ) * ((t : ℝ) + 1)) := by
    rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  have hstep2 : ((3 / 4 : ℝ) * (n : ℝ)) / (4 * (t : ℝ) * ((t : ℝ) + 1)) ≤
      ((n - mParam : ℕ) : ℝ) / (4 * (t : ℝ) * ((t : ℝ) + 1)) :=
    div_le_div_of_nonneg_right hsub hden_pos.le
  linarith

lemma pSeq_growth {n : ℕ} (hn : N0 ≤ n) :
    ∀ t : ℕ, 1 ≤ t → (∀ j, 1 ≤ j → j ≤ t → pSeq n j < 1 / 2) →
      32 * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (t - 1) - 1) ≤ pSeq n t * Real.sqrt (n : ℝ) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ hlt
    cases t with
    | zero =>
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one, pSeq, Nat.cast_one]
      rw [pFn_eq_div_sqrt hn]
      have hpos : (0 : ℝ) < Real.sqrt (n : ℝ) := by
        apply Real.sqrt_pos.mpr
        have : 0 < N0 := by unfold N0; positivity
        exact_mod_cast this.trans_le hn
      rw [div_mul_cancel₀ _ hpos.ne']
      unfold C_const
      norm_num
    | succ t =>
      have ht1 : 1 ≤ t + 1 := by omega
      have hprev := ih ht1 (fun j hj1 hjt => hlt j hj1 (by omega))
      have hpt_lt : pSeq n (t + 1) < 1 / 2 := hlt (t + 1) ht1 (by omega)
      have hpt1_lt : pSeq n (t + 2) < 1 / 2 := hlt (t + 2) (by omega) le_rfl
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := by
        apply Real.sqrt_pos.mpr
        have : 0 < N0 := by unfold N0; positivity
        exact_mod_cast this.trans_le hn
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (t + 1 - 1) - 1) :=
        one_le_pow₀ (by norm_num)
      have ht_sq_bound : 32 * ((t + 1 : ℕ) : ℝ) ^ 2 < (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
        have h1 : 32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * 1 ≤ pSeq n (t + 1) * Real.sqrt (n : ℝ) := by
          have : 32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (1 : ℝ) ≤
              32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (t + 1 - 1) - 1) :=
            mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
          exact this.trans hprev
        have h2 : pSeq n (t + 1) * Real.sqrt (n : ℝ) < (1 / 2 : ℝ) * Real.sqrt (n : ℝ) :=
          mul_lt_mul_of_pos_right hpt_lt hsqrt_pos
        have h3 : ((t + 1 : ℕ) : ℝ) ^ 2 ≤ (((t + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          have hnn : (0 : ℝ) ≤ (t + 1 : ℕ) := Nat.cast_nonneg _
          nlinarith
        linarith
      have htn : 16 * (t + 1) * (t + 2) ≤ n := by
        have h1 : 16 * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1) ≤ (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
            have hn1 : (1 : ℝ) ≤ n := by
              have : 1 ≤ N0 := by unfold N0; norm_num
              exact_mod_cast this.trans hn
            calc
              Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
              _ = (n : ℝ) := Real.sqrt_sq (by linarith)
          have ht2 : (((t + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((t + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          have hnn : (0 : ℝ) ≤ (t + 1 : ℕ) := Nat.cast_nonneg _
          have hprod : 16 * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1) ≤
              32 * ((t + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          linarith
        exact_mod_cast h1
      have hlay := layerSize_lower hn ht1 htn
      set q := pSeq n (t + 1) * Real.sqrt (n : ℝ)
      have hq_sq : (pSeq n (t + 1)) ^ 2 = q ^ 2 / (n : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := by
          have : 0 < N0 := by unfold N0; positivity
          exact_mod_cast (this.trans_le hn).ne'
        dsimp [q]
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        field_simp [hn_ne]
      have hden_pos : (0 : ℝ) < (t + 1 : ℕ) * ((t + 1 : ℕ) + 1) := by positivity
      have hval_lb : (3 / 128 : ℝ) * q ^ 2 / (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) ≤
          (3 / 16 : ℝ) * (layerSize n (t + 1) : ℝ) * (pSeq n (t + 1)) ^ 2 := by
        rw [hq_sq]
        have hn_pos : (0 : ℝ) < n := by
          have : 0 < N0 := by unfold N0; positivity
          exact_mod_cast this.trans_le hn
        have hmul : (n : ℝ) / (8 * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) * (q ^ 2 / (n : ℝ)) ≤
            (layerSize n (t + 1) : ℝ) * (q ^ 2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hlay (by positivity)
        have hsimp : (3 / 16 : ℝ) * ((n : ℝ) / (8 * ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) * (q ^ 2 / (n : ℝ))) =
            (3 / 128 : ℝ) * q ^ 2 / (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) := by
          field_simp [hn_pos.ne']
          ring
        linarith
      have hval_ge2 : (2 : ℝ) ≤ (3 / 16 : ℝ) * (layerSize n (t + 1) : ℝ) * (pSeq n (t + 1)) ^ 2 := by
        refine le_trans ?_ hval_lb
        rw [le_div_iff₀ (by positivity)]
        have hq0 : 32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ q := by
          have := mul_le_mul_of_nonneg_left hpow_ge1 (a := 32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2) (by positivity)
          linarith
        have hq0_sq : (32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2) ^ 2 ≤ q ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq0 2
        have ht_ge1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast ht1
        have hpoly_ge : 2 * (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) ≤
            (3 / 128 : ℝ) * (32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2) ^ 2 := by
          have hu : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) + 1 := by linarith
          have : (3 / 128 : ℝ) * (32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2) ^ 2 =
              24 * (((t + 1 : ℕ) : ℝ) + 1) ^ 4 := by ring
          rw [this]
          have h1 : (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) ≤
              (((t + 1 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
          have h2 : (((t + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (((t + 1 : ℕ) : ℝ) + 1) ^ 4 := by
            have hu2 : (1 : ℝ) ≤ (((t + 1 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
            nlinarith
          linarith
        linarith
      have hk_lb : (3 / 256 : ℝ) * q ^ 2 / (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) ≤
          (kOf n (t + 1) (pSeq n (t + 1)) : ℝ) := by
        unfold kOf
        have hfl : (3 / 16 : ℝ) * (layerSize n (t + 1) : ℝ) * (pSeq n (t + 1)) ^ 2 - 1 ≤
            (⌊(3 / 16 : ℝ) * (layerSize n (t + 1) : ℝ) * (pSeq n (t + 1)) ^ 2⌋₊ : ℝ) :=
          (Nat.sub_one_lt_floor _).le
        have hhalf : (3 / 256 : ℝ) * q ^ 2 / (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) =
            (1 / 2 : ℝ) * ((3 / 128 : ℝ) * q ^ 2 / (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1))) := by ring
        linarith
      have hp_mem := pFn_mem_Icc n
      have hKp_lt : ((mParam * kOf n (t + 1) (pSeq n (t + 1)) : ℕ) : ℝ) * pFn n < 1 :=
        lt_one_of_one_sub_pow_lt_half hp_mem.2 hpt1_lt
      have hp2_lb : (1 / 2 : ℝ) * ((mParam * kOf n (t + 1) (pSeq n (t + 1)) : ℕ) : ℝ) * pFn n ≤
          pSeq n (t + 2) := by
        simpa [pSeq] using one_sub_pow_ge_half hp_mem.1 hp_mem.2 hKp_lt.le
      have hq2_lb : (1 / 2 : ℝ) * (mParam : ℝ) * (C_const : ℝ) *
          (kOf n (t + 1) (pSeq n (t + 1)) : ℝ) ≤ pSeq n (t + 2) * Real.sqrt (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hp2_lb hsqrt_pos.le
        rw [pFn_eq_div_sqrt hn] at hmul
        push_cast at hmul
        have heq : (1 / 2 : ℝ) * ((mParam : ℝ) * (kOf n (t + 1) (pSeq n (t + 1)) : ℝ)) *
            ((C_const : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
            (1 / 2 : ℝ) * (mParam : ℝ) * (C_const : ℝ) * (kOf n (t + 1) (pSeq n (t + 1)) : ℝ) := by
          field_simp [hsqrt_pos.ne']
        linarith
      have hq_prev_sq : (32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ t - 1)) ^ 2 ≤ q ^ 2 := by
        have h0 : (0 : ℝ) ≤ 32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ t - 1) := by positivity
        exact pow_le_pow_left₀ h0 (by simpa using hprev) 2
      have hpow_sq : ((2 : ℝ) ^ (2 ^ t - 1)) ^ 2 = (2 : ℝ) ^ (2 ^ (t + 1) - 1) / 2 := by
        have hpos2t : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        have h2t1 : 2 ^ (t + 1) - 1 = (2 ^ t - 1) * 2 + 1 := by
          rw [pow_succ]
          omega
        conv_rhs => rw [h2t1, pow_succ, pow_mul]
        ring
      have halg : 32 * (((t + 2 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (t + 1) - 1) ≤
          (1 / 2 : ℝ) * (mParam : ℝ) * (C_const : ℝ) *
            ((3 / 256 : ℝ) * q ^ 2 / (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1))) := by
        have hmC : (64 : ℝ) ≤ (mParam : ℝ) * (C_const : ℝ) := by
          unfold mParam kParam C_const; norm_num
        have htr : (((t + 1 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) + 1) ^ 2) ≤
            2 * (((t + 1 : ℕ) : ℝ) + 1) ^ 3 := by
          have hdiff : 2 * (((t + 1 : ℕ) : ℝ) + 1) ^ 3 -
              (((t + 1 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) + 1) ^ 2) =
              (t : ℝ) ^ 3 + 5 * (t : ℝ) ^ 2 + 9 * (t : ℝ) + 7 := by
            push_cast; ring
          have hpos : (0 : ℝ) ≤ (t : ℝ) ^ 3 + 5 * (t : ℝ) ^ 2 + 9 * (t : ℝ) + 7 := by positivity
          linarith
        have hstep1 :
            32 * (((t + 2 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (t + 1) - 1) *
              (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) ≤
            (3 / 512 : ℝ) * ((mParam : ℝ) * (C_const : ℝ)) *
              (32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ t - 1)) ^ 2 := by
          have hsq_eq : (32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ t - 1)) ^ 2 =
              512 * (((t + 1 : ℕ) : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 ^ (t + 1) - 1) := by
            rw [mul_pow, mul_pow, hpow_sq]
            ring
          rw [hsq_eq]
          have h2pow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (t + 1) - 1) := by positivity
          have hu_pos : (0 : ℝ) ≤ (((t + 1 : ℕ) : ℝ) + 1) := by positivity
          have hA : 32 * ((((t + 1 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) + 1) ^ 2) *
              (((t + 1 : ℕ) : ℝ) + 1)) ≤ 64 * (((t + 1 : ℕ) : ℝ) + 1) ^ 4 := by
            have hmul1 := mul_le_mul_of_nonneg_right htr hu_pos
            have hmul2 := mul_le_mul_of_nonneg_left hmul1 (by norm_num : (0 : ℝ) ≤ 32)
            linarith [show 32 * (2 * (((t + 1 : ℕ) : ℝ) + 1) ^ 3 * (((t + 1 : ℕ) : ℝ) + 1)) =
              64 * (((t + 1 : ℕ) : ℝ) + 1) ^ 4 by ring]
          have hB : 64 * (((t + 1 : ℕ) : ℝ) + 1) ^ 4 ≤
              3 * ((mParam : ℝ) * (C_const : ℝ)) * (((t + 1 : ℕ) : ℝ) + 1) ^ 4 := by
            have h64 : (64 : ℝ) ≤ 3 * ((mParam : ℝ) * (C_const : ℝ)) := by linarith
            exact mul_le_mul_of_nonneg_right h64 (pow_nonneg hu_pos 4)
          have hmul := mul_le_mul_of_nonneg_right (hA.trans hB) h2pow_pos
          have hlhs_eq :
              32 * (((t + 2 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (t + 1) - 1) *
                (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) =
              32 * ((((t + 1 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) + 1) ^ 2) *
                (((t + 1 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ (2 ^ (t + 1) - 1) := by ring
          have hrhs_eq :
              (3 / 512 : ℝ) * ((mParam : ℝ) * (C_const : ℝ)) *
                (512 * (((t + 1 : ℕ) : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 ^ (t + 1) - 1)) =
              3 * ((mParam : ℝ) * (C_const : ℝ)) * (((t + 1 : ℕ) : ℝ) + 1) ^ 4 *
                (2 : ℝ) ^ (2 ^ (t + 1) - 1) := by ring
          rw [hlhs_eq, hrhs_eq]
          exact hmul
        have hstep2 :
            (3 / 512 : ℝ) * ((mParam : ℝ) * (C_const : ℝ)) *
              (32 * (((t + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ t - 1)) ^ 2 ≤
            (3 / 512 : ℝ) * ((mParam : ℝ) * (C_const : ℝ)) * q ^ 2 :=
          mul_le_mul_of_nonneg_left hq_prev_sq (by positivity)
        have hcomb := hstep1.trans hstep2
        have hdiv : 32 * (((t + 2 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (t + 1) - 1) ≤
            (3 / 512 : ℝ) * ((mParam : ℝ) * (C_const : ℝ)) * q ^ 2 /
              (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) := by
          rw [le_div_iff₀ hden_pos]
          exact hcomb
        calc
          32 * (((t + 2 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (t + 1) - 1)
              ≤ (3 / 512 : ℝ) * ((mParam : ℝ) * (C_const : ℝ)) * q ^ 2 /
                  (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1)) := hdiv
          _ = (1 / 2 : ℝ) * (mParam : ℝ) * (C_const : ℝ) *
                ((3 / 256 : ℝ) * q ^ 2 / (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1))) := by ring
      have hmon : (1 / 2 : ℝ) * (mParam : ℝ) * (C_const : ℝ) *
            ((3 / 256 : ℝ) * q ^ 2 / (((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1))) ≤
          (1 / 2 : ℝ) * (mParam : ℝ) * (C_const : ℝ) * (kOf n (t + 1) (pSeq n (t + 1)) : ℝ) :=
        mul_le_mul_of_nonneg_left hk_lb (by positivity)
      have hfin := halg.trans (hmon.trans hq2_lb)
      have hcast : ((t + 1 + 1 : ℕ) : ℝ) = ((t + 2 : ℕ) : ℝ) := by push_cast; ring
      have hsub : t + 1 + 1 - 1 = t + 1 := by omega
      rw [hcast, hsub]
      exact hfin

lemma exists_round_ge_half {n : ℕ} (hn : N0 ≤ n) : ∃ t : ℕ, 1 ≤ t ∧ 1 / 2 ≤ pSeq n t := by
  by_contra hall
  push Not at hall
  have h1 := pSeq_growth hn (n + 1) (by omega) (fun j hj1 _ => hall j hj1)
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (n + 1 - 1) - 1) := one_le_pow₀ (by norm_num)
  have h2 : 32 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ pSeq n (n + 1) * Real.sqrt (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpow (a := 32 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2) (by positivity)
    linarith
  have h3 : pSeq n (n + 1) * Real.sqrt (n : ℝ) < (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
    apply mul_lt_mul_of_pos_right (hall (n + 1) (by omega))
    apply Real.sqrt_pos.mpr
    have : 0 < N0 := by unfold N0; positivity
    exact_mod_cast this.trans_le hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
  push_cast at h2
  nlinarith

def TStar (n : ℕ) (hn : N0 ≤ n) : ℕ :=
  Nat.find (exists_round_ge_half hn)

lemma TStar_spec {n : ℕ} (hn : N0 ≤ n) :
    1 ≤ TStar n hn ∧ 1 / 2 ≤ pSeq n (TStar n hn) :=
  Nat.find_spec (exists_round_ge_half hn)

lemma TStar_ge_two {n : ℕ} (hn : N0 ≤ n) : 2 ≤ TStar n hn := by
  have h1 := (TStar_spec hn).1
  by_contra hlt
  have heq : TStar n hn = 1 := by omega
  have hge := (TStar_spec hn).2
  rw [heq] at hge
  change 1 / 2 ≤ pFn n at hge
  rw [pFn_eq_div_sqrt hn] at hge
  have hsqrt : (2 * C_const : ℝ) < Real.sqrt (n : ℝ) := by
    have hsq : (2 * C_const : ℝ) ^ 2 < (n : ℝ) := by
      have : (2 * C_const) ^ 2 < N0 := by unfold C_const N0; norm_num
      exact_mod_cast this.trans_le hn
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * C_const)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hpos : (0 : ℝ) < Real.sqrt (n : ℝ) := by
    have : (0 : ℝ) < 2 * C_const := by unfold C_const; positivity
    linarith
  rw [le_div_iff₀ hpos] at hge
  linarith

lemma pSeq_lt_half_of_lt_TStar {n : ℕ} (hn : N0 ≤ n) {t : ℕ} (ht1 : 1 ≤ t) (hlt : t < TStar n hn) :
    pSeq n t < 1 / 2 := by
  have hmin := Nat.find_min (exists_round_ge_half hn) hlt
  push Not at hmin
  exact hmin ht1

lemma poly_le_double_exp (k : ℕ) : (k + 2) ^ 8 ≤ 2 ^ 16 * 2 ^ (2 ^ k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k <;> norm_num
    · have h2k : 2 ^ 8 ≤ 2 ^ (2 ^ k) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h8 : 8 ≤ 2 ^ 3 := by norm_num
        exact h8.trans (Nat.pow_le_pow_right (by norm_num) hk)
      have hstep : (k + 3) ^ 8 ≤ 2 ^ 8 * (k + 2) ^ 8 := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega) 8
      have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
        rw [pow_succ, mul_two, pow_add]
      calc
        (k + 1 + 2) ^ 8 = (k + 3) ^ 8 := by ring_nf
        _ ≤ 2 ^ 8 * (k + 2) ^ 8 := hstep
        _ ≤ 2 ^ 8 * (2 ^ 16 * 2 ^ (2 ^ k)) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ 16 * (2 ^ 8 * 2 ^ (2 ^ k)) := by ring
        _ ≤ 2 ^ 16 * (2 ^ (2 ^ k) * 2 ^ (2 ^ k)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2k)
        _ = 2 ^ 16 * 2 ^ (2 ^ (k + 1)) := by rw [hpow]

lemma TStar_eighth_pow_le {n : ℕ} (hn : N0 ≤ n) :
    ((TStar n hn : ℝ)) ^ 8 ≤ (2 : ℝ) ^ 17 * Real.sqrt (n : ℝ) := by
  set T := TStar n hn
  have hT2 : 2 ≤ T := TStar_ge_two hn
  have hprev := pSeq_growth hn (T - 1) (by omega)
    (fun j hj1 hjT => pSeq_lt_half_of_lt_TStar hn hj1 (by omega))
  have hlt : pSeq n (T - 1) < 1 / 2 := pSeq_lt_half_of_lt_TStar hn (by omega) (by omega)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : 0 < N0 := by unfold N0; positivity
    exact_mod_cast this.trans_le hn
  have h2pow : (2 : ℝ) ^ (2 ^ (T - 2) - 1) ≤ Real.sqrt (n : ℝ) := by
    have h1 : 32 * (((T - 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (T - 2) - 1) ≤
        pSeq n (T - 1) * Real.sqrt (n : ℝ) := by
      have hsub : T - 1 - 1 = T - 2 := by omega
      rwa [hsub] at hprev
    have h2 : pSeq n (T - 1) * Real.sqrt (n : ℝ) < (1 / 2 : ℝ) * Real.sqrt (n : ℝ) :=
      mul_lt_mul_of_pos_right hlt hsqrt_pos
    have hcoeff : (1 : ℝ) ≤ 32 * (((T - 1 : ℕ) : ℝ) + 1) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (T - 1 : ℕ) := Nat.cast_nonneg _
      nlinarith
    have h3 : (2 : ℝ) ^ (2 ^ (T - 2) - 1) ≤
        32 * (((T - 1 : ℕ) : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (T - 2) - 1) := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 ^ (T - 2) - 1)]
    linarith
  have hpoly : (T : ℝ) ^ 8 ≤ (2 : ℝ) ^ 16 * (2 : ℝ) ^ (2 ^ (T - 2)) := by
    have hnat := poly_le_double_exp (T - 2)
    have heq : T - 2 + 2 = T := by omega
    rw [heq] at hnat
    exact_mod_cast hnat
  have h2mul : (2 : ℝ) ^ (2 ^ (T - 2)) = 2 * (2 : ℝ) ^ (2 ^ (T - 2) - 1) := by
    have hpos : 1 ≤ 2 ^ (T - 2) := Nat.one_le_two_pow
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    ring
  rw [h2mul] at hpoly
  linarith

lemma eight_mul_t_le_fourth_root {n : ℕ} (hn : N0 ≤ n) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ TStar n hn) :
    8 * (t : ℝ) * ((t : ℝ) + 1) ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
  have hT8 := TStar_eighth_pow_le hn
  have hT16 : ((TStar n hn : ℝ)) ^ 16 ≤ (2 : ℝ) ^ 34 * (n : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity) hT8 2
    rw [← pow_mul, mul_pow, ← pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    norm_num at hsq ⊢
    exact hsq
  have hprod : 8 * (t : ℝ) * ((t : ℝ) + 1) ≤ 16 * ((TStar n hn : ℝ)) ^ 2 := by
    have htT' : (t : ℝ) ≤ (TStar n hn : ℝ) := by exact_mod_cast htT
    have ht1' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    nlinarith
  have hpow8 : (8 * (t : ℝ) * ((t : ℝ) + 1)) ^ 8 ≤ (n : ℝ) ^ 2 := by
    calc
      (8 * (t : ℝ) * ((t : ℝ) + 1)) ^ 8 ≤ (16 * ((TStar n hn : ℝ)) ^ 2) ^ 8 :=
        pow_le_pow_left₀ (by positivity) hprod 8
      _ = (2 : ℝ) ^ 32 * ((TStar n hn : ℝ)) ^ 16 := by ring
      _ ≤ (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 34 * (n : ℝ)) := mul_le_mul_of_nonneg_left hT16 (by positivity)
      _ = (2 : ℝ) ^ 66 * (n : ℝ) := by ring
      _ ≤ (n : ℝ) * (n : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
        have h66 : 2 ^ 66 ≤ N0 := by unfold N0; norm_num
        exact_mod_cast h66.trans hn
      _ = (n : ℝ) ^ 2 := by ring
  have hpow4 : (8 * (t : ℝ) * ((t : ℝ) + 1)) ^ 4 ≤ (n : ℝ) := by
    have hsq : ((8 * (t : ℝ) * ((t : ℝ) + 1)) ^ 4) ^ 2 ≤ (n : ℝ) ^ 2 := by
      simpa [← pow_mul] using hpow8
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 8 * (t : ℝ) * ((t : ℝ) + 1)) 4,
               Nat.cast_nonneg (α := ℝ) n]
  have hpow2 : (8 * (t : ℝ) * ((t : ℝ) + 1)) ^ 2 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (8 * (t : ℝ) * ((t : ℝ) + 1)) ^ 2)]
    apply Real.sqrt_le_sqrt
    simpa [← pow_mul] using hpow4
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8 * (t : ℝ) * ((t : ℝ) + 1))]
  exact Real.sqrt_le_sqrt hpow2

lemma fourth_root_ge {n : ℕ} (hn : N0 ≤ n) :
    (2 : ℝ) ^ 36 ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
  have h1 : ((2 : ℝ) ^ 72) ^ 2 ≤ (n : ℝ) := by
    have : (2 ^ 72) ^ 2 ≤ N0 := by unfold N0; norm_num
    exact_mod_cast this.trans hn
  have h2 : (2 : ℝ) ^ 72 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 72)]
    exact Real.sqrt_le_sqrt h1
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 36)]
  apply Real.sqrt_le_sqrt
  have : ((2 : ℝ) ^ 36) ^ 2 = (2 : ℝ) ^ 72 := by ring
  linarith

lemma fourth_root_pow_four (n : ℕ) :
    (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 = (n : ℝ) := by
  have h2 : (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (n : ℝ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  calc
    (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4 = ((Real.sqrt (Real.sqrt (n : ℝ))) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [h2]
    _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)

lemma sixteen_mul_t_le_n {n : ℕ} (hn : N0 ≤ n) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ TStar n hn) :
    16 * t * (t + 1) ≤ n := by
  set u := Real.sqrt (Real.sqrt (n : ℝ))
  have h8 : 8 * (t : ℝ) * ((t : ℝ) + 1) ≤ u := eight_mul_t_le_fourth_root hn ht1 htT
  have hu : (2 : ℝ) ^ 36 ≤ u := fourth_root_ge hn
  have hu4 : u ^ 4 = (n : ℝ) := fourth_root_pow_four n
  have h2u : 2 * u ≤ u ^ 4 := by
    have hu2 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu3 : (2 : ℝ) ≤ u ^ 3 := by nlinarith
    nlinarith
  have hreal : (16 * t * (t + 1) : ℝ) ≤ (n : ℝ) := by linarith
  exact_mod_cast hreal

lemma layerSize_ge_cube_fourth_root {n : ℕ} (hn : N0 ≤ n) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ TStar n hn) :
    (Real.sqrt (Real.sqrt (n : ℝ))) ^ 3 ≤ (layerSize n t : ℝ) := by
  set u := Real.sqrt (Real.sqrt (n : ℝ))
  have hu4 : u ^ 4 = (n : ℝ) := fourth_root_pow_four n
  have h8 : 8 * (t : ℝ) * ((t : ℝ) + 1) ≤ u := eight_mul_t_le_fourth_root hn ht1 htT
  have hlay := layerSize_lower hn ht1 (sixteen_mul_t_le_n hn ht1 htT)
  refine le_trans ?_ hlay
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ u ^ 3)
  linarith [hu4]

lemma pSeq_ge_pFn {n : ℕ} (hn : N0 ≤ n) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ TStar n hn) :
    pFn n ≤ pSeq n t := by
  rcases eq_or_lt_of_le htT with rfl | hlt
  · have hge := (TStar_spec hn).2
    have hpf : pFn n ≤ 1 / 2 := by
      rw [pFn_eq_div_sqrt hn]
      have hu := fourth_root_ge hn
      have hsq : Real.sqrt (n : ℝ) = (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 :=
        (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
      rw [hsq, div_le_iff₀ (by positivity)]
      unfold C_const
      nlinarith
    exact hpf.trans hge
  · have hgrowth := pSeq_growth hn t ht1 (fun j hj1 hjt => pSeq_lt_half_of_lt_TStar hn hj1 (by omega))
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := by
      apply Real.sqrt_pos.mpr
      have : 0 < N0 := by unfold N0; positivity
      exact_mod_cast this.trans_le hn
    rw [pFn_eq_div_sqrt hn, div_le_iff₀ hsqrt_pos]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (t - 1) - 1) := one_le_pow₀ (by norm_num)
    have ht1' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have hsq : (C_const : ℝ) ≤ 32 * ((t : ℝ) + 1) ^ 2 := by
      unfold C_const
      push_cast
      nlinarith
    have h1 : (C_const : ℝ) ≤ 32 * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (t - 1) - 1) := by
      calc
        (C_const : ℝ) = (C_const : ℝ) * 1 := (mul_one _).symm
        _ ≤ 32 * ((t : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 ^ (t - 1) - 1) :=
          mul_le_mul hsq hpow (by norm_num) (by positivity)
    exact h1.trans hgrowth

lemma mu_ge_32 {n : ℕ} (hn : N0 ≤ n) {t : ℕ} (ht1 : 1 ≤ t) (hlt : t < TStar n hn) :
    (32 : ℝ) ≤ (3 / 8 : ℝ) * (layerSize n t : ℝ) * (pSeq n t) ^ 2 := by
  have hgrowth := pSeq_growth hn t ht1 (fun j hj1 hjt => pSeq_lt_half_of_lt_TStar hn hj1 (by omega))
  have hlay := layerSize_lower hn ht1 (sixteen_mul_t_le_n hn ht1 (by omega))
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (t - 1) - 1) := one_le_pow₀ (by norm_num)
  have hq : 32 * ((t : ℝ) + 1) ^ 2 ≤ pSeq n t * Real.sqrt (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpow (a := 32 * ((t : ℝ) + 1) ^ 2) (by positivity)
    linarith
  have hq2 : (32 * ((t : ℝ) + 1) ^ 2) ^ 2 ≤ (pSeq n t) ^ 2 * (n : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity) hq 2
    rw [mul_pow (pSeq n t) (Real.sqrt (n : ℝ)) 2, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    exact hsq
  have hmul := mul_le_mul_of_nonneg_right hlay (pow_nonneg (pSeq_mem_Icc n t).1 2)
  have hsimp : (n : ℝ) / (8 * (t : ℝ) * ((t : ℝ) + 1)) * (pSeq n t) ^ 2 =
      ((pSeq n t) ^ 2 * (n : ℝ)) / (8 * (t : ℝ) * ((t : ℝ) + 1)) := by ring
  rw [hsimp] at hmul
  have hden_pos : (0 : ℝ) < 8 * (t : ℝ) * ((t : ℝ) + 1) := by positivity
  have h32 : (32 : ℝ) ≤ (3 / 8 : ℝ) * (((32 * ((t : ℝ) + 1) ^ 2) ^ 2) / (8 * (t : ℝ) * ((t : ℝ) + 1))) := by
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    nlinarith
  have h33 : ((32 * ((t : ℝ) + 1) ^ 2) ^ 2) / (8 * (t : ℝ) * ((t : ℝ) + 1)) ≤
      ((pSeq n t) ^ 2 * (n : ℝ)) / (8 * (t : ℝ) * ((t : ℝ) + 1)) :=
    div_le_div_of_nonneg_right hq2 hden_pos.le
  linarith

lemma tail_bound_le_half {n : ℕ} (hn : N0 ≤ n) :
    4 * (n : ℝ) ^ 3 * Real.exp (-Real.sqrt (Real.sqrt (n : ℝ))) ≤ 1 / 2 := by
  set u := Real.sqrt (Real.sqrt (n : ℝ))
  have hu := fourth_root_ge hn
  have hu_pos : 0 < u := by linarith [show (0 : ℝ) < 2 ^ 36 by positivity]
  have hu4 : u ^ 4 = (n : ℝ) := fourth_root_pow_four n
  have hexp : u ^ 13 / (Nat.factorial 13 : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_pos.le 13
  have hfac : (8 * (Nat.factorial 13 : ℝ)) ≤ u := by
    have h8 : (8 * (Nat.factorial 13 : ℝ)) ≤ (2 : ℝ) ^ 36 := by
      norm_num [Nat.factorial]
    exact h8.trans hu
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  have h1 : 4 * (n : ℝ) ^ 3 = 4 * u ^ 12 := by rw [← hu4]; ring
  rw [h1]
  have h2 : 4 * u ^ 12 ≤ (1 / 2 : ℝ) * (u ^ 13 / (Nat.factorial 13 : ℝ)) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial 13 : ℝ) := by positivity
    rw [mul_div_assoc', le_div_iff₀ hfac_pos]
    have hu12 : 0 ≤ u ^ 12 := pow_nonneg hu_pos.le 12
    have : 4 * u ^ 12 * (Nat.factorial 13 : ℝ) = (4 * (Nat.factorial 13 : ℝ)) * u ^ 12 := by ring
    rw [this]
    have : (1 / 2 : ℝ) * u ^ 13 = ((1 / 2 : ℝ) * u) * u ^ 12 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hu12
  linarith [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 1 / 2)]

lemma TStar_add_one_le_choose_two {n : ℕ} (hn : N0 ≤ n) :
    TStar n hn + 1 ≤ n.choose 2 := by
  have h16 := sixteen_mul_t_le_n hn (TStar_spec hn).1 le_rfl
  have hT1 : 1 ≤ TStar n hn := (TStar_spec hn).1
  have hT_le_n : TStar n hn + 1 ≤ n / 4 := by
    have h4 : 4 * (TStar n hn + 1) ≤ 16 * TStar n hn * (TStar n hn + 1) := by
      have : 4 ≤ 16 * TStar n hn := by omega
      exact Nat.mul_le_mul_right _ this
    omega
  rw [Nat.choose_two_right]
  have hn4 : 4 ≤ n := by
    have : 4 ≤ N0 := by unfold N0; norm_num
    exact this.trans hn
  have hmul : n / 4 ≤ n * (n - 1) / 2 := by
    have : n ≤ 2 * (n * (n - 1)) := by
      have : 1 ≤ n - 1 := by omega
      nlinarith
    omega
  exact hT_le_n.trans hmul

end Params

section LayersAndSoundness

def hubSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.val < mParam)

def nonHubVerts (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => mParam ≤ v.val)

def nonHubEdges (n : ℕ) : Finset (Edge n) :=
  Finset.univ.filter (fun e => mParam ≤ e.val.1.val)

def mkEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  ⟨(min u v, max u v), min_lt_max.mpr h⟩

lemma mkEdge_symm {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    mkEdge u v h = mkEdge v u h.symm := by
  apply Subtype.ext
  simp [mkEdge, min_comm, max_comm]

lemma mkEdge_mem_nonHubEdges {n : ℕ} {u v : Fin n} (hu : u ∈ nonHubVerts n)
    (hv : v ∈ nonHubVerts n) (h : u ≠ v) :
    mkEdge u v h ∈ nonHubEdges n := by
  simp only [nonHubVerts, nonHubEdges, mem_filter, mem_univ, true_and] at hu hv ⊢
  change mParam ≤ (min u v).val
  rcases le_total u v with huv | hvu
  · rwa [min_eq_left huv]
  · rwa [min_eq_right hvu]

lemma mkEdge_eq_iff {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    mkEdge u₁ v₁ h₁ = mkEdge u₂ v₂ h₂ ↔ (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    have hval : (min u₁ v₁, max u₁ v₁) = (min u₂ v₂, max u₂ v₂) := congrArg Subtype.val heq
    have hmin : min u₁ v₁ = min u₂ v₂ := congrArg Prod.fst hval
    have hmax : max u₁ v₁ = max u₂ v₂ := congrArg Prod.snd hval
    rcases le_total u₁ v₁ with h1 | h1 <;> rcases le_total u₂ v₂ with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2] at hmin
      rw [max_eq_right h1, max_eq_right h2] at hmax
      exact Or.inl ⟨hmin, hmax⟩
    · rw [min_eq_left h1, min_eq_right h2] at hmin
      rw [max_eq_right h1, max_eq_left h2] at hmax
      exact Or.inr ⟨hmin, hmax⟩
    · rw [min_eq_right h1, min_eq_left h2] at hmin
      rw [max_eq_left h1, max_eq_right h2] at hmax
      exact Or.inr ⟨hmax, hmin⟩
    · rw [min_eq_right h1, min_eq_right h2] at hmin
      rw [max_eq_left h1, max_eq_left h2] at hmax
      exact Or.inl ⟨hmax, hmin⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkEdge_symm u₁ v₁ h₁

lemma adjacent_iff_mkEdge {n : ℕ} (G : Set (Edge n)) (u v : Fin n) :
    Adjacent G u v ↔ ∃ h : u ≠ v, mkEdge u v h ∈ G := by
  constructor
  · rintro ⟨e, heG, heval⟩
    have hlt : min u v < max u v := by
      have := e.2
      rw [heval] at this
      exact this
    have hne : u ≠ v := min_lt_max.mp hlt
    refine ⟨hne, ?_⟩
    have heeq : e = mkEdge u v hne := Subtype.ext heval
    rwa [← heeq]
  · rintro ⟨hne, hmem⟩
    exact ⟨mkEdge u v hne, hmem, rfl⟩

lemma adjacent_of_mkEdge_mem {n : ℕ} {E : Finset (Edge n)} {u v : Fin n} {h : u ≠ v}
    (hmem : mkEdge u v h ∈ E) :
    Adjacent (E : Set (Edge n)) u v :=
  (adjacent_iff_mkEdge _ u v).mpr ⟨h, hmem⟩

lemma adjacent_initial_of_hub {n : ℕ} {a u : Fin n} (ha : a ∈ hubSet n)
    (hu : u ∈ nonHubVerts n) :
    Adjacent ({e : Edge n | e.val.1.val < rParam - 2}) u a := by
  simp only [hubSet, nonHubVerts, mem_filter, mem_univ, true_and] at ha hu
  have hlt : a < u := Fin.lt_def.mpr (lt_of_lt_of_le ha hu)
  have hne : u ≠ a := ne_of_gt hlt
  rw [adjacent_iff_mkEdge]
  refine ⟨hne, ?_⟩
  simp only [Set.mem_ofPred_eq, mkEdge, rParam_sub_two]
  rw [min_eq_right hlt.le]
  exact ha

lemma card_hubSet {n : ℕ} (hn : mParam ≤ n) : (hubSet n).card = mParam := by
  symm
  rw [← card_range mParam]
  apply Finset.card_bij (fun i hi => (⟨i, by have := mem_range.mp hi; omega⟩ : Fin n))
  · intro i hi
    simp only [hubSet, mem_filter, mem_univ, true_and]
    exact mem_range.mp hi
  · intro i₁ _ i₂ _ h
    exact congrArg Fin.val h
  · intro v hv
    simp only [hubSet, mem_filter, mem_univ, true_and] at hv
    exact ⟨v.val, mem_range.mpr hv, Fin.eta v _⟩

lemma mParam_le_of_N0 {n : ℕ} (hn : N0 ≤ n) : mParam ≤ n := by
  have : mParam ≤ N0 := by unfold mParam kParam N0; norm_num
  exact this.trans hn

def layerStart (n t : ℕ) : ℕ :=
  mParam + ∑ j ∈ Finset.Ico 1 t, layerSize n j

def W (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => layerStart n t ≤ v.val ∧ v.val < layerStart n t + layerSize n t)

lemma sum_inv_t_mul_succ (T : ℕ) :
    ∑ j ∈ Finset.Ico 1 (T + 1), (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) = 1 - 1 / ((T : ℝ) + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hIco : Finset.Ico 1 (T + 1 + 1) = insert (T + 1) (Finset.Ico 1 (T + 1)) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    rw [hIco, sum_insert (by rw [mem_Ico]; omega), ih]
    push_cast
    ring

lemma sum_layerSize_le (n T : ℕ) :
    ∑ j ∈ Finset.Ico 1 (T + 1), layerSize n j ≤ n - mParam := by
  have hreal : (∑ j ∈ Finset.Ico 1 (T + 1), (layerSize n j : ℝ)) ≤ ((n - mParam : ℕ) : ℝ) := by
    have hterm : ∀ j ∈ Finset.Ico 1 (T + 1),
        (layerSize n j : ℝ) ≤
          (((n - mParam : ℕ) : ℝ) / 4) * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
      intro j hj
      have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hj1pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hdiv : (layerSize n j : ℝ) ≤ ((n - mParam : ℕ) : ℝ) / (4 * (j : ℝ) * ((j : ℝ) + 1)) := by
        unfold layerSize
        rw [le_div_iff₀ (by positivity)]
        have hnat : ((n - mParam) / (4 * j * (j + 1))) * (4 * j * (j + 1)) ≤ n - mParam :=
          Nat.div_mul_le_self _ _
        exact_mod_cast hnat
      have heq : ((n - mParam : ℕ) : ℝ) / (4 * (j : ℝ) * ((j : ℝ) + 1)) =
          (((n - mParam : ℕ) : ℝ) / 4) * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
        have hsub : (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
          field_simp [hjpos.ne', hj1pos.ne']
          ring
        rw [hsub, div_mul_div_comm, mul_one, mul_assoc]
      linarith
    calc
      ∑ j ∈ Finset.Ico 1 (T + 1), (layerSize n j : ℝ)
          ≤ ∑ j ∈ Finset.Ico 1 (T + 1),
              (((n - mParam : ℕ) : ℝ) / 4) * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) :=
            sum_le_sum hterm
      _ = (((n - mParam : ℕ) : ℝ) / 4) *
            ∑ j ∈ Finset.Ico 1 (T + 1), (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := (mul_sum _ _ _).symm
      _ = (((n - mParam : ℕ) : ℝ) / 4) * (1 - 1 / ((T : ℝ) + 1)) := by rw [sum_inv_t_mul_succ]
      _ ≤ (((n - mParam : ℕ) : ℝ) / 4) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : (0 : ℝ) ≤ 1 / ((T : ℝ) + 1) := by positivity
            linarith
      _ ≤ ((n - mParam : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (n - mParam)]
  exact_mod_cast hreal

lemma layerStart_add_layerSize_le {n : ℕ} (hn : mParam ≤ n) {t : ℕ} (ht : 1 ≤ t) :
    layerStart n t + layerSize n t ≤ n := by
  unfold layerStart
  have hIco : Finset.Ico 1 (t + 1) = insert t (Finset.Ico 1 t) := by
    ext x
    simp only [mem_Ico, mem_insert]
    omega
  have hsum : (∑ j ∈ Finset.Ico 1 t, layerSize n j) + layerSize n t =
      ∑ j ∈ Finset.Ico 1 (t + 1), layerSize n j := by
    rw [hIco, sum_insert (by simp [mem_Ico]), add_comm]
  have hle := sum_layerSize_le n t
  omega

lemma card_W {n t : ℕ} (hn : mParam ≤ n) (ht : 1 ≤ t) : (W n t).card = layerSize n t := by
  have hbound := layerStart_add_layerSize_le hn ht
  symm
  rw [← card_range (layerSize n t)]
  apply Finset.card_bij (fun i hi =>
    (⟨layerStart n t + i, by have := mem_range.mp hi; omega⟩ : Fin n))
  · intro i hi
    simp only [W, mem_filter, mem_univ, true_and]
    have := mem_range.mp hi
    omega
  · intro i₁ _ i₂ _ h
    have hval := congrArg Fin.val h
    dsimp only at hval
    omega
  · intro v hv
    simp only [W, mem_filter, mem_univ, true_and] at hv
    refine ⟨v.val - layerStart n t, mem_range.mpr (by omega), ?_⟩
    apply Fin.ext
    dsimp only
    omega

lemma W_subset_nonHub (n t : ℕ) : W n t ⊆ nonHubVerts n := by
  intro v hv
  simp only [W, nonHubVerts, mem_filter, mem_univ, true_and] at hv ⊢
  unfold layerStart at hv
  omega

lemma layerStart_add_le_layerStart {n t₁ t₂ : ℕ} (h1 : 1 ≤ t₁) (hlt : t₁ < t₂) :
    layerStart n t₁ + layerSize n t₁ ≤ layerStart n t₂ := by
  unfold layerStart
  have hIco : Finset.Ico 1 (t₁ + 1) = insert t₁ (Finset.Ico 1 t₁) := by
    ext x
    simp only [mem_Ico, mem_insert]
    omega
  have hsum : (∑ j ∈ Finset.Ico 1 t₁, layerSize n j) + layerSize n t₁ =
      ∑ j ∈ Finset.Ico 1 (t₁ + 1), layerSize n j := by
    rw [hIco, sum_insert (by simp [mem_Ico]), add_comm]
  have hsub : Finset.Ico 1 (t₁ + 1) ⊆ Finset.Ico 1 t₂ := by
    intro x hx
    simp only [mem_Ico] at hx ⊢
    omega
  have hmono : ∑ j ∈ Finset.Ico 1 (t₁ + 1), layerSize n j ≤
      ∑ j ∈ Finset.Ico 1 t₂, layerSize n j :=
    sum_le_sum_of_subset hsub
  omega

lemma W_disjoint {n t₁ t₂ : ℕ} (h1 : 1 ≤ t₁) (h2 : 1 ≤ t₂) (hne : t₁ ≠ t₂) :
    Disjoint (W n t₁) (W n t₂) := by
  rw [disjoint_left]
  intro v hv₁ hv₂
  simp only [W, mem_filter, mem_univ, true_and] at hv₁ hv₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := layerStart_add_le_layerStart (n := n) h1 hlt
    omega
  · have := layerStart_add_le_layerStart (n := n) h2 hgt
    omega

def roundBooks (n : ℕ) : ℕ → Finset (Book rParam n)
  | 0 => ∅
  | 1 => Finset.univ.filter (fun b => b.val.1 ∈ nonHubEdges n ∧ b.val.2 = hubSet n)
  | t + 2 => Finset.univ.filter (fun b =>
      b.val.1 ∈ nonHubEdges n ∧ (b.val.2 \ hubSet n).card = 1 ∧
      ∃ w ∈ W n (t + 1), b.val.2 \ hubSet n = {w})

lemma roundBooks_disjoint {n t₁ t₂ : ℕ} (h1 : 1 ≤ t₁) (h2 : 1 ≤ t₂) (hne : t₁ ≠ t₂) :
    Disjoint (roundBooks n t₁) (roundBooks n t₂) := by
  rw [disjoint_left]
  intro b hb₁ hb₂
  cases t₁ with
  | zero => omega
  | succ t₁ =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      cases t₁ with
      | zero =>
        cases t₂ with
        | zero => exact hne rfl
        | succ t₂ =>
          simp only [roundBooks, mem_filter, mem_univ, true_and] at hb₁ hb₂
          rw [hb₁.2, sdiff_self] at hb₂
          simp at hb₂
      | succ t₁ =>
        cases t₂ with
        | zero =>
          simp only [roundBooks, mem_filter, mem_univ, true_and] at hb₁ hb₂
          rw [hb₂.2, sdiff_self] at hb₁
          simp at hb₁
        | succ t₂ =>
          simp only [roundBooks, mem_filter, mem_univ, true_and] at hb₁ hb₂
          rcases hb₁.2.2 with ⟨w₁, hw₁, heq₁⟩
          rcases hb₂.2.2 with ⟨w₂, hw₂, heq₂⟩
          have hw : w₁ = w₂ := by
            have : ({w₁} : Finset (Fin n)) = {w₂} := heq₁.symm.trans heq₂
            exact Finset.singleton_injective this
          have hd := W_disjoint (n := n) (t₁ := t₁ + 1) (t₂ := t₂ + 1) (by omega) (by omega) (by omega)
          exact disjoint_left.mp hd hw₁ (hw ▸ hw₂)

def edgeBooks1 (n : ℕ) (e : Edge n) : Finset (Book rParam n) :=
  (roundBooks n 1).filter (fun b => b.val.1 = e)

lemma edgeBooks1_subset (n : ℕ) (e : Edge n) : edgeBooks1 n e ⊆ roundBooks n 1 :=
  filter_subset _ _

lemma edgeBooks1_disjoint (n : ℕ) :
    (nonHubEdges n : Set (Edge n)).PairwiseDisjoint (edgeBooks1 n) := by
  intro e₁ _ e₂ _ hne
  change Disjoint (edgeBooks1 n e₁) (edgeBooks1 n e₂)
  rw [disjoint_left]
  intro b hb₁ hb₂
  simp only [edgeBooks1, mem_filter] at hb₁ hb₂
  exact hne (hb₁.2.symm.trans hb₂.2)

lemma card_edgeBooks1 {n : ℕ} (hn : mParam ≤ n) {e : Edge n} (he : e ∈ nonHubEdges n) :
    (edgeBooks1 n e).card = 1 := by
  have he1 : mParam ≤ e.val.1.val := by
    simpa [nonHubEdges] using he
  have he2 : mParam ≤ e.val.2.val := le_trans he1 (Fin.lt_def.mp e.2).le
  have h1notin : e.val.1 ∉ hubSet n := by
    simp only [hubSet, mem_filter, mem_univ, true_and]; omega
  have h2notin : e.val.2 ∉ hubSet n := by
    simp only [hubSet, mem_filter, mem_univ, true_and]; omega
  let b0 : Book rParam n := ⟨(e, hubSet n), ⟨by rw [rParam_sub_two, card_hubSet hn], h1notin, h2notin⟩⟩
  have hEq : edgeBooks1 n e = {b0} := by
    ext b
    simp only [edgeBooks1, roundBooks, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨_, hb2⟩, hb1⟩
      apply Subtype.ext
      exact Prod.ext hb1 hb2
    · rintro rfl
      exact ⟨⟨he, rfl⟩, rfl⟩
  rw [hEq, card_singleton]

def edgeBooksMixed (n t : ℕ) (Sw : Finset (Fin n)) (e : Edge n) : Finset (Book rParam n) :=
  (roundBooks n (t + 2)).filter (fun b => b.val.1 = e ∧ ∃ w ∈ Sw, b.val.2 \ hubSet n = {w})

lemma edgeBooksMixed_subset (n t : ℕ) (Sw : Finset (Fin n)) (e : Edge n) :
    edgeBooksMixed n t Sw e ⊆ roundBooks n (t + 2) :=
  filter_subset _ _

lemma edgeBooksMixed_disjoint (n t : ℕ) (I : Finset (Edge n)) (SwFn : Edge n → Finset (Fin n)) :
    (I : Set (Edge n)).PairwiseDisjoint (fun e => edgeBooksMixed n t (SwFn e) e) := by
  intro e₁ _ e₂ _ hne
  change Disjoint (edgeBooksMixed n t (SwFn e₁) e₁) (edgeBooksMixed n t (SwFn e₂) e₂)
  rw [disjoint_left]
  intro b hb₁ hb₂
  simp only [edgeBooksMixed, mem_filter] at hb₁ hb₂
  exact hne (hb₁.2.1.symm.trans hb₂.2.1)

lemma card_edgeBooksMixed {n t : ℕ} (hn : mParam ≤ n) {e : Edge n} (he : e ∈ nonHubEdges n)
    {Sw : Finset (Fin n)} (hSwW : Sw ⊆ W n (t + 1)) (hSw1 : e.val.1 ∉ Sw) (hSw2 : e.val.2 ∉ Sw) :
    (edgeBooksMixed n t Sw e).card = mParam * Sw.card := by
  have he1 : mParam ≤ e.val.1.val := by simpa [nonHubEdges] using he
  have he2 : mParam ≤ e.val.2.val := le_trans he1 (Fin.lt_def.mp e.2).le
  have h1notin : e.val.1 ∉ hubSet n := by
    simp only [hubSet, mem_filter, mem_univ, true_and]; omega
  have h2notin : e.val.2 ∉ hubSet n := by
    simp only [hubSet, mem_filter, mem_univ, true_and]; omega
  have hSw_nonhub : ∀ w ∈ Sw, w ∉ hubSet n := by
    intro w hw
    have hwnh := W_subset_nonHub n (t + 1) (hSwW hw)
    simp only [nonHubVerts, hubSet, mem_filter, mem_univ, true_and] at hwnh ⊢
    omega
  have hsdiff_aux : ∀ a w : Fin n, w ∉ hubSet n →
      insert w ((hubSet n).erase a) \ hubSet n = {w} := by
    intro a w hwnh
    ext x
    simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, hxh⟩, hnot⟩
      · rfl
      · exact (hnot hxh).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hwnh⟩
  rw [← card_hubSet hn, ← card_product]
  symm
  apply Finset.card_bij (fun (p : Fin n × Fin n) (hp : p ∈ (hubSet n) ×ˢ Sw) =>
    let ha : p.1 ∈ hubSet n := (mem_product.mp hp).1
    let hw : p.2 ∈ Sw := (mem_product.mp hp).2
    let hwnh : p.2 ∉ hubSet n := hSw_nonhub p.2 hw
    (⟨(e, insert p.2 ((hubSet n).erase p.1)),
      ⟨by
        rw [rParam_sub_two, card_insert_of_notMem (fun h => hwnh (mem_of_mem_erase h)),
          card_erase_of_mem ha, card_hubSet hn]
        have hm1 : 1 ≤ mParam := by unfold mParam kParam; norm_num
        omega,
       by
        simp only [mem_insert, mem_erase, not_or]
        exact ⟨fun h => hSw1 (h ▸ hw), fun h => h1notin h.2⟩,
       by
        simp only [mem_insert, mem_erase, not_or]
        exact ⟨fun h => hSw2 (h ▸ hw), fun h => h2notin h.2⟩⟩⟩ : Book rParam n))
  · intro p hp
    rcases mem_product.mp hp with ⟨ha, hw⟩
    have hwnh : p.2 ∉ hubSet n := hSw_nonhub p.2 hw
    have hsdiff := hsdiff_aux p.1 p.2 hwnh
    simp only [edgeBooksMixed, roundBooks, mem_filter, mem_univ, true_and]
    exact ⟨⟨he, by rw [hsdiff, card_singleton], p.2, hSwW hw, hsdiff⟩, p.2, hw, hsdiff⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rcases mem_product.mp hp₁ with ⟨ha₁, hw₁⟩
    rcases mem_product.mp hp₂ with ⟨ha₂, hw₂⟩
    have hwnh₁ : p₁.2 ∉ hubSet n := hSw_nonhub p₁.2 hw₁
    have hwnh₂ : p₂.2 ∉ hubSet n := hSw_nonhub p₂.2 hw₂
    have hset : insert p₁.2 ((hubSet n).erase p₁.1) = insert p₂.2 ((hubSet n).erase p₂.1) :=
      congrArg (fun b : Book rParam n => b.val.2) hEq
    have hsdiff₁ := hsdiff_aux p₁.1 p₁.2 hwnh₁
    have hsdiff₂ := hsdiff_aux p₂.1 p₂.2 hwnh₂
    have h2 : p₁.2 = p₂.2 := by
      have : ({p₁.2} : Finset (Fin n)) = {p₂.2} := by rw [← hsdiff₁, hset, hsdiff₂]
      exact Finset.singleton_injective this
    have h1 : p₁.1 = p₂.1 := by
      by_contra hne
      have hmem : p₁.1 ∈ insert p₂.2 ((hubSet n).erase p₂.1) :=
        mem_insert_of_mem (mem_erase.mpr ⟨hne, ha₁⟩)
      rw [← hset] at hmem
      rcases mem_insert.mp hmem with h12 | h1er
      · exact hwnh₁ (h12 ▸ ha₁)
      · exact (mem_erase.mp h1er).1 rfl
    exact Prod.ext h1 h2
  · intro b hb
    simp only [edgeBooksMixed, roundBooks, mem_filter, mem_univ, true_and] at hb
    rcases hb with ⟨⟨_, hcard1, _⟩, hb1, w, hwSw, hsdiff⟩
    have hwnh : w ∉ hubSet n := hSw_nonhub w hwSw
    have hw_in : w ∈ b.val.2 := by
      have : w ∈ b.val.2 \ hubSet n := by rw [hsdiff]; exact mem_singleton_self w
      exact (mem_sdiff.mp this).1
    have hb_card : b.val.2.card = mParam := by
      rw [← rParam_sub_two]
      exact b.2.1
    have hinter_card : (b.val.2 ∩ hubSet n).card = mParam - 1 := by
      have hadd := card_sdiff_add_card_inter b.val.2 (hubSet n)
      rw [hcard1, hb_card] at hadd
      omega
    have hhub_sdiff_card : (hubSet n \ b.val.2).card = 1 := by
      have hadd := card_sdiff_add_card_inter (hubSet n) b.val.2
      rw [inter_comm, hinter_card, card_hubSet hn] at hadd
      have hm1 : 1 ≤ mParam := by unfold mParam kParam; norm_num
      omega
    rcases Finset.card_eq_one.mp hhub_sdiff_card with ⟨a, ha_eq⟩
    have ha_mem : a ∈ hubSet n := by
      have : a ∈ hubSet n \ b.val.2 := by rw [ha_eq]; exact mem_singleton_self a
      exact (mem_sdiff.mp this).1
    have ha_not : a ∉ b.val.2 := by
      have : a ∈ hubSet n \ b.val.2 := by rw [ha_eq]; exact mem_singleton_self a
      exact (mem_sdiff.mp this).2
    refine ⟨(a, w), mem_product.mpr ⟨ha_mem, hwSw⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hb1.symm
    · dsimp only
      ext x
      simp only [mem_insert, mem_erase]
      constructor
      · rintro (rfl | ⟨hxa, hxh⟩)
        · exact hw_in
        · by_contra hxb
          have : x ∈ hubSet n \ b.val.2 := mem_sdiff.mpr ⟨hxh, hxb⟩
          rw [ha_eq, mem_singleton] at this
          exact hxa this
      · intro hxb
        by_cases hxh : x ∈ hubSet n
        · right
          refine ⟨fun h => ha_not (h ▸ hxb), hxh⟩
        · left
          have : x ∈ b.val.2 \ hubSet n := mem_sdiff.mpr ⟨hxb, hxh⟩
          rwa [hsdiff, mem_singleton] at this

def commonNeighbors {n : ℕ} (E : Finset (Edge n)) (u v : Fin n) (L : Finset (Fin n)) :
    Finset (Fin n) :=
  L.filter (fun w => w ≠ u ∧ w ≠ v ∧ Adjacent (E : Set (Edge n)) u w ∧ Adjacent (E : Set (Edge n)) v w)

lemma commonNeighbors_symm {n : ℕ} (E : Finset (Edge n)) (u v : Fin n) (L : Finset (Fin n)) :
    commonNeighbors E u v L = commonNeighbors E v u L := by
  ext w
  simp only [commonNeighbors, mem_filter]
  tauto

def takeFirst {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).take k).toFinset

lemma takeFirst_subset {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : takeFirst k S ⊆ S := by
  intro w hw
  unfold takeFirst at hw
  rw [List.mem_toFinset] at hw
  have hmem := List.mem_of_mem_take hw
  exact (mem_sort (· ≤ ·)).mp hmem

lemma card_takeFirst {n : ℕ} {k : ℕ} {S : Finset (Fin n)} (hk : k ≤ S.card) :
    (takeFirst k S).card = k := by
  unfold takeFirst
  have hnodup : ((S.sort (· ≤ ·)).take k).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, length_sort, min_eq_left hk]

def goodEdgesOf (n t : ℕ) (Eprev : Finset (Edge n)) : Finset (Edge n) :=
  (nonHubEdges n).filter (fun e => kTarget n (t + 1) ≤ (commonNeighbors Eprev e.val.1 e.val.2 (W n (t + 1))).card)

def stepEdges (n : ℕ) : ℕ → Finset (Edge n) → Finset (Book rParam n) → Finset (Edge n)
  | 0, _, _ => ∅
  | 1, _, S1 => (nonHubEdges n).filter (fun e => (S1 ∩ edgeBooks1 n e).Nonempty)
  | t + 2, Eprev, St =>
      (goodEdgesOf n t Eprev).filter (fun e =>
        (St ∩ edgeBooksMixed n t
          (takeFirst (kTarget n (t + 1)) (commonNeighbors Eprev e.val.1 e.val.2 (W n (t + 1)))) e).Nonempty)

def finalStepEdges (n T : ℕ) (Eprev : Finset (Edge n)) (Sfin : Finset (Book rParam n)) :
    Finset (Edge n) :=
  (nonHubEdges n).filter (fun e =>
    (Sfin ∩ edgeBooksMixed n (T - 1) (commonNeighbors Eprev e.val.1 e.val.2 (W n T)) e).Nonempty)

def roundEdges (n : ℕ) (S : Finset (Book rParam n)) : ℕ → Finset (Edge n)
  | 0 => ∅
  | 1 => stepEdges n 1 ∅ (S ∩ roundBooks n 1)
  | t + 2 => stepEdges n (t + 2) (roundEdges n S (t + 1)) (S ∩ roundBooks n (t + 2))

def prefixBooks (n : ℕ) (t : ℕ) : Finset (Book rParam n) :=
  (Finset.Icc 1 t).biUnion (roundBooks n)

lemma roundBooks_disjoint_prefix {n t : ℕ} (ht : 1 ≤ t) :
    Disjoint (prefixBooks n t) (roundBooks n (t + 1)) := by
  unfold prefixBooks
  rw [disjoint_biUnion_left]
  intro j hj
  simp only [mem_Icc] at hj
  exact roundBooks_disjoint hj.1 (by omega) (by omega)

lemma prefixBooks_succ {n t : ℕ} (ht : 1 ≤ t) :
    prefixBooks n (t + 1) = prefixBooks n t ∪ roundBooks n (t + 1) := by
  unfold prefixBooks
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, biUnion_insert, union_comm]

lemma roundEdges_depends_on_prefix (n : ℕ) :
    ∀ t : ℕ, 1 ≤ t → ∀ S : Finset (Book rParam n),
      roundEdges n S t = roundEdges n (S ∩ prefixBooks n t) t := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ S
    cases t with
    | zero =>
      simp only [roundEdges, prefixBooks]
      have hIcc : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc, singleton_biUnion, inter_assoc, inter_self]
    | succ t =>
      have ht1 : 1 ≤ t + 1 := by omega
      simp only [roundEdges]
      have hsub1 : roundBooks n (t + 2) ⊆ prefixBooks n (t + 2) := by
        unfold prefixBooks
        exact subset_biUnion_of_mem _ (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hsub2 : prefixBooks n (t + 1) ⊆ prefixBooks n (t + 2) := by
        unfold prefixBooks
        apply biUnion_subset_biUnion_of_subset_left
        intro x hx
        simp only [mem_Icc] at hx ⊢
        omega
      have hEprev : roundEdges n (S ∩ prefixBooks n (t + 2)) (t + 1) = roundEdges n S (t + 1) := by
        have h1 := ih ht1 (S ∩ prefixBooks n (t + 2))
        have h2 := ih ht1 S
        have hinter : (S ∩ prefixBooks n (t + 2)) ∩ prefixBooks n (t + 1) =
            S ∩ prefixBooks n (t + 1) := by
          rw [inter_assoc, inter_eq_right.mpr hsub2]
        rw [h1, hinter, ← h2]
      rw [hEprev, inter_assoc, inter_eq_right.mpr hsub1]

lemma addSpines_subset_self {n : ℕ} (S : Finset (Book rParam n)) (G : Set (Edge n)) :
    G ⊆ addSpines S G :=
  Set.subset_union_left

lemma addSpines_mono {n : ℕ} (S : Finset (Book rParam n)) {G₁ G₂ : Set (Edge n)} (h : G₁ ⊆ G₂) :
    addSpines S G₁ ⊆ addSpines S G₂ := by
  intro e he
  rcases he with heG | ⟨b, hbS, hb1, hbw⟩
  · exact Or.inl (h heG)
  · refine Or.inr ⟨b, hbS, hb1, fun w hw => ?_⟩
    rcases hbw w hw with ⟨h1, h2⟩
    rcases h1 with ⟨e₁, he₁, hval₁⟩
    rcases h2 with ⟨e₂, he₂, hval₂⟩
    exact ⟨⟨e₁, h he₁, hval₁⟩, ⟨e₂, h he₂, hval₂⟩⟩

lemma addSpines_iter_mono {n : ℕ} (S : Finset (Book rParam n)) (G : Set (Edge n))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (addSpines S)^[k₁] G ⊆ (addSpines S)^[k₂] G := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    rw [this]
  | succ k₂ ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact Set.Subset.rfl
    · rw [Function.iterate_succ_apply']
      exact (ih (by omega)).trans (addSpines_subset_self S _)

lemma stepEdges_subset_addSpines {n : ℕ} {S St : Finset (Book rParam n)} (hSt : St ⊆ S)
    {G : Set (Edge n)} (hG0 : {e : Edge n | e.val.1.val < rParam - 2} ⊆ G)
    {Eprev : Finset (Edge n)} (hEprev : (Eprev : Set (Edge n)) ⊆ G)
    (t : ℕ) :
    (stepEdges n t Eprev St : Set (Edge n)) ⊆ addSpines S G := by
  cases t with
  | zero => simp [stepEdges]
  | succ t =>
    cases t with
    | zero =>
      intro e he
      simp only [stepEdges, mem_coe, mem_filter] at he
      rcases he with ⟨heNH, ⟨b, hb⟩⟩
      rcases mem_inter.mp hb with ⟨hbSt, hbBk⟩
      simp only [edgeBooks1, roundBooks, mem_filter, mem_univ, true_and] at hbBk
      rcases hbBk with ⟨⟨_, hb2⟩, hb1⟩
      have he1NH : e.val.1 ∈ nonHubVerts n := by
        simp only [nonHubEdges, nonHubVerts, mem_filter, mem_univ, true_and] at heNH ⊢
        exact heNH
      have he2NH : e.val.2 ∈ nonHubVerts n := by
        simp only [nonHubEdges, nonHubVerts, mem_filter, mem_univ, true_and] at heNH ⊢
        exact le_trans heNH (Fin.lt_def.mp e.2).le
      right
      refine ⟨b, hSt hbSt, hb1, fun w hw => ?_⟩
      rw [hb2] at hw
      have hadj1 := adjacent_initial_of_hub hw he1NH
      have hadj2 := adjacent_initial_of_hub hw he2NH
      rcases hadj1 with ⟨e₁, he₁, hv₁⟩
      rcases hadj2 with ⟨e₂, he₂, hv₂⟩
      exact ⟨⟨e₁, hG0 he₁, hv₁⟩, ⟨e₂, hG0 he₂, hv₂⟩⟩
    | succ t =>
      intro e he
      simp only [stepEdges, goodEdgesOf, mem_coe, mem_filter] at he
      rcases he with ⟨⟨heNH, _⟩, ⟨b, hb⟩⟩
      rcases mem_inter.mp hb with ⟨hbSt, hbBk⟩
      simp only [edgeBooksMixed, roundBooks, mem_filter, mem_univ, true_and] at hbBk
      rcases hbBk with ⟨_, hb1, w0, hw0_take, hsdiff⟩
      have hw0_cn := takeFirst_subset _ _ hw0_take
      simp only [commonNeighbors, mem_filter] at hw0_cn
      have he1NH : e.val.1 ∈ nonHubVerts n := by
        simp only [nonHubEdges, nonHubVerts, mem_filter, mem_univ, true_and] at heNH ⊢
        exact heNH
      have he2NH : e.val.2 ∈ nonHubVerts n := by
        simp only [nonHubEdges, nonHubVerts, mem_filter, mem_univ, true_and] at heNH ⊢
        exact le_trans heNH (Fin.lt_def.mp e.2).le
      right
      refine ⟨b, hSt hbSt, hb1, fun w hw => ?_⟩
      by_cases hwh : w ∈ hubSet n
      · rcases adjacent_initial_of_hub hwh he1NH with ⟨e₁, he₁, hv₁⟩
        rcases adjacent_initial_of_hub hwh he2NH with ⟨e₂, he₂, hv₂⟩
        exact ⟨⟨e₁, hG0 he₁, hv₁⟩, ⟨e₂, hG0 he₂, hv₂⟩⟩
      · have hws : w ∈ b.val.2 \ hubSet n := mem_sdiff.mpr ⟨hw, hwh⟩
        rw [hsdiff, mem_singleton] at hws
        rw [hws]
        rcases hw0_cn.2.2.2.1 with ⟨e₁, he₁, hv₁⟩
        rcases hw0_cn.2.2.2.2 with ⟨e₂, he₂, hv₂⟩
        exact ⟨⟨e₁, hEprev he₁, hv₁⟩, ⟨e₂, hEprev he₂, hv₂⟩⟩

lemma finalStepEdges_subset_addSpines {n T : ℕ} {S Sfin : Finset (Book rParam n)} (hSfin : Sfin ⊆ S)
    {G : Set (Edge n)} (hG0 : {e : Edge n | e.val.1.val < rParam - 2} ⊆ G)
    {Eprev : Finset (Edge n)} (hEprev : (Eprev : Set (Edge n)) ⊆ G) :
    (finalStepEdges n T Eprev Sfin : Set (Edge n)) ⊆ addSpines S G := by
  intro e he
  simp only [finalStepEdges, mem_coe, mem_filter] at he
  rcases he with ⟨heNH, ⟨b, hb⟩⟩
  rcases mem_inter.mp hb with ⟨hbSt, hbBk⟩
  simp only [edgeBooksMixed, roundBooks, mem_filter, mem_univ, true_and] at hbBk
  rcases hbBk with ⟨_, hb1, w0, hw0_cn, hsdiff⟩
  simp only [commonNeighbors, mem_filter] at hw0_cn
  have he1NH : e.val.1 ∈ nonHubVerts n := by
    simp only [nonHubEdges, nonHubVerts, mem_filter, mem_univ, true_and] at heNH ⊢
    exact heNH
  have he2NH : e.val.2 ∈ nonHubVerts n := by
    simp only [nonHubEdges, nonHubVerts, mem_filter, mem_univ, true_and] at heNH ⊢
    exact le_trans heNH (Fin.lt_def.mp e.2).le
  right
  refine ⟨b, hSfin hbSt, hb1, fun w hw => ?_⟩
  by_cases hwh : w ∈ hubSet n
  · rcases adjacent_initial_of_hub hwh he1NH with ⟨e₁, he₁, hv₁⟩
    rcases adjacent_initial_of_hub hwh he2NH with ⟨e₂, he₂, hv₂⟩
    exact ⟨⟨e₁, hG0 he₁, hv₁⟩, ⟨e₂, hG0 he₂, hv₂⟩⟩
  · have hws : w ∈ b.val.2 \ hubSet n := mem_sdiff.mpr ⟨hw, hwh⟩
    rw [hsdiff, mem_singleton] at hws
    rw [hws]
    rcases hw0_cn.2.2.2.1 with ⟨e₁, he₁, hv₁⟩
    rcases hw0_cn.2.2.2.2 with ⟨e₂, he₂, hv₂⟩
    exact ⟨⟨e₁, hEprev he₁, hv₁⟩, ⟨e₂, hEprev he₂, hv₂⟩⟩

lemma roundEdges_subset_iter {n : ℕ} (S : Finset (Book rParam n)) :
    ∀ t : ℕ, (roundEdges n S t : Set (Edge n)) ⊆
      (addSpines S)^[t] {e : Edge n | e.val.1.val < rParam - 2} := by
  intro t
  induction t with
  | zero => simp [roundEdges]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hG0 : {e : Edge n | e.val.1.val < rParam - 2} ⊆
        (addSpines S)^[t] {e : Edge n | e.val.1.val < rParam - 2} :=
      addSpines_iter_mono S _ (Nat.zero_le t)
    cases t with
    | zero =>
      simp only [roundEdges, Function.iterate_zero_apply]
      exact stepEdges_subset_addSpines inter_subset_left Set.Subset.rfl (by simp) 1
    | succ t =>
      simp only [roundEdges]
      exact stepEdges_subset_addSpines inter_subset_left hG0 ih (t + 2)

lemma propagates_of_finalStepEdges {n T : ℕ} (hT : T + 1 ≤ n.choose 2)
    {S : Finset (Book rParam n)}
    (hfin : finalStepEdges n T (roundEdges n S T) (S ∩ roundBooks n (T + 1)) = nonHubEdges n) :
    Propagates S := by
  unfold Propagates
  apply Set.eq_univ_of_forall
  intro e
  have hmono := addSpines_iter_mono S {e : Edge n | e.val.1.val < rParam - 2} hT
  apply hmono
  rw [Function.iterate_succ_apply']
  have hG0 : {e : Edge n | e.val.1.val < rParam - 2} ⊆
      (addSpines S)^[T] {e : Edge n | e.val.1.val < rParam - 2} :=
    addSpines_iter_mono S _ (Nat.zero_le T)
  by_cases hlt : e.val.1.val < mParam
  · apply addSpines_subset_self
    apply hG0
    simpa [rParam_sub_two] using hlt
  · have heNH : e ∈ nonHubEdges n := by
      simp only [nonHubEdges, mem_filter, mem_univ, true_and]
      omega
    rw [← hfin] at heNH
    exact finalStepEdges_subset_addSpines inter_subset_left hG0 (roundEdges_subset_iter S T) heNH

end LayersAndSoundness

section ProbabilisticAnalysis

def roundInv (n t : ℕ) (E : Finset (Edge n)) : Prop :=
  ∀ u ∈ nonHubVerts n,
    (9 / 10 : ℝ) * ((W n (t + 1)).card : ℝ) ≤
      (((W n (t + 1)).filter (fun v => kTarget n t ≤ (commonNeighbors E u v (W n t)).card)).card : ℝ)

def stepGoodEdges (n : ℕ) : ℕ → Finset (Edge n) → Finset (Edge n)
  | 0, _ => ∅
  | 1, _ => nonHubEdges n
  | t + 2, Eprev => goodEdgesOf n t Eprev

def prevInv (n : ℕ) : ℕ → Finset (Edge n) → Prop
  | 0, _ => True
  | 1, _ => True
  | t + 2, Eprev => roundInv n (t + 1) Eprev

lemma stepGoodEdges_subset_nonHub (n t : ℕ) (Eprev : Finset (Edge n)) :
    stepGoodEdges n t Eprev ⊆ nonHubEdges n := by
  cases t with
  | zero => simp [stepGoodEdges]
  | succ t =>
    cases t with
    | zero => exact Subset.rfl
    | succ t => exact filter_subset _ _

lemma stepEdges_pushforward {n t : ℕ} (hn : mParam ≤ n) (ht : 1 ≤ t)
    (Eprev : Finset (Edge n)) (Q : Finset (Edge n) → Prop) :
    prodProb (roundBooks n t) (fun _ => pFn n) (fun St => Q (stepEdges n t Eprev St)) =
      prodProb (stepGoodEdges n t Eprev) (fun _ => pSeq n t) Q := by
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      have hblk := prodProb_disjoint_blocks (U := roundBooks n 1) (q := fun _ => pFn n)
        (I := nonHubEdges n) (B := edgeBooks1 n)
        (fun e _ => edgeBooks1_subset n e) (edgeBooks1_disjoint n)
        (fun _ S => S.Nonempty) Q
      change prodProb (roundBooks n 1) (fun _ => pFn n)
          (fun St => Q ((nonHubEdges n).filter (fun e => (St ∩ edgeBooks1 n e).Nonempty))) =
        prodProb (nonHubEdges n) (fun _ => pFn n) Q
      rw [hblk]
      have hq1_eq : ∀ e ∈ nonHubEdges n,
          prodProb (edgeBooks1 n e) (fun _ => pFn n) (fun S => S.Nonempty) = pFn n := by
        intro e he
        rw [prodProb_nonempty, card_edgeBooks1 hn he]
        ring
      unfold prodProb
      apply sum_congr rfl
      intro E hE
      have hEsub : E ⊆ nonHubEdges n := mem_powerset.mp hE
      split_ifs
      · unfold prodWeight
        exact congrArg₂ (· * ·)
          (prod_congr rfl fun e he => hq1_eq e (hEsub he))
          (prod_congr rfl fun e he => congrArg (1 - ·) (hq1_eq e (sdiff_subset he)))
      · rfl
    | succ t =>
      let SwFn : Edge n → Finset (Fin n) := fun e =>
        takeFirst (kTarget n (t + 1)) (commonNeighbors Eprev e.val.1 e.val.2 (W n (t + 1)))
      have hblk := prodProb_disjoint_blocks (U := roundBooks n (t + 2)) (q := fun _ => pFn n)
        (I := goodEdgesOf n t Eprev) (B := fun e => edgeBooksMixed n t (SwFn e) e)
        (fun e _ => edgeBooksMixed_subset n t (SwFn e) e)
        (edgeBooksMixed_disjoint n t (goodEdgesOf n t Eprev) SwFn)
        (fun _ S => S.Nonempty) Q
      change prodProb (roundBooks n (t + 2)) (fun _ => pFn n)
          (fun St => Q ((goodEdgesOf n t Eprev).filter
            (fun e => (St ∩ edgeBooksMixed n t (SwFn e) e).Nonempty))) =
        prodProb (goodEdgesOf n t Eprev) (fun _ => pSeq n (t + 2)) Q
      rw [hblk]
      have hq_eq : ∀ e ∈ goodEdgesOf n t Eprev,
          prodProb (edgeBooksMixed n t (SwFn e) e) (fun _ => pFn n) (fun S => S.Nonempty) =
            pSeq n (t + 2) := by
        intro e he
        simp only [goodEdgesOf, mem_filter] at he
        rcases he with ⟨heNH, hcn_ge⟩
        have hSw_sub : SwFn e ⊆ commonNeighbors Eprev e.val.1 e.val.2 (W n (t + 1)) :=
          takeFirst_subset _ _
        have hSwW : SwFn e ⊆ W n (t + 1) := hSw_sub.trans (filter_subset _ _)
        have hSw1 : e.val.1 ∉ SwFn e := fun h => by
          have := hSw_sub h
          simp only [commonNeighbors, mem_filter] at this
          exact this.2.1 rfl
        have hSw2 : e.val.2 ∉ SwFn e := fun h => by
          have := hSw_sub h
          simp only [commonNeighbors, mem_filter] at this
          exact this.2.2.1 rfl
        rw [prodProb_nonempty, card_edgeBooksMixed hn heNH hSwW hSw1 hSw2, card_takeFirst hcn_ge]
        rfl
      unfold prodProb
      apply sum_congr rfl
      intro E hE
      have hEsub : E ⊆ goodEdgesOf n t Eprev := mem_powerset.mp hE
      split_ifs
      · unfold prodWeight
        exact congrArg₂ (· * ·)
          (prod_congr rfl fun e he => hq_eq e (hEsub he))
          (prod_congr rfl fun e he => congrArg (1 - ·) (hq_eq e (sdiff_subset he)))
      · rfl

def goodWitnesses (n t : ℕ) (G : Finset (Edge n)) (u v : Fin n) : Finset (Fin n) :=
  (W n t).filter (fun w => ∃ h1 : u ≠ w, ∃ h2 : v ≠ w, mkEdge u w h1 ∈ G ∧ mkEdge v w h2 ∈ G)

lemma card_goodWitnesses_ge {n t : ℕ} (hn : N0 ≤ n) (ht1 : 1 ≤ t) (htT : t ≤ TStar n hn)
    {Eprev : Finset (Edge n)} (hprev : prevInv n t Eprev)
    {u v : Fin n} (hu : u ∈ nonHubVerts n) (hv : v ∈ nonHubVerts n) :
    (3 / 4 : ℝ) * ((W n t).card : ℝ) ≤
      ((goodWitnesses n t (stepGoodEdges n t Eprev) u v).card : ℝ) := by
  have hmle := mParam_le_of_N0 hn
  have hcardW : (W n t).card = layerSize n t := card_W hmle ht1
  have hW40 : (40 : ℝ) ≤ ((W n t).card : ℝ) := by
    rw [hcardW]
    have hcube := layerSize_ge_cube_fourth_root hn ht1 htT
    have hu := fourth_root_ge hn
    have h40 : (40 : ℝ) ≤ ((2 : ℝ) ^ 36) ^ 3 := by norm_num
    exact h40.trans ((pow_le_pow_left₀ (by positivity) hu 3).trans hcube)
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      have hsub : ((W n 1).erase u).erase v ⊆ goodWitnesses n 1 (stepGoodEdges n 1 Eprev) u v := by
        intro w hw
        simp only [mem_erase] at hw
        rcases hw with ⟨hwv, hwu, hwW⟩
        rw [goodWitnesses, mem_filter]
        refine ⟨hwW, hwu.symm, hwv.symm,
          mkEdge_mem_nonHubEdges hu (W_subset_nonHub n 1 hwW) hwu.symm,
          mkEdge_mem_nonHubEdges hv (W_subset_nonHub n 1 hwW) hwv.symm⟩
      have hcard_er : ((W n 1).card : ℝ) - 2 ≤ ((((W n 1).erase u).erase v).card : ℝ) := by
        have h1 : (W n 1).card - 1 ≤ ((W n 1).erase u).card := pred_card_le_card_erase
        have h2 : ((W n 1).erase u).card - 1 ≤ (((W n 1).erase u).erase v).card :=
          pred_card_le_card_erase
        have hnat : (W n 1).card ≤ (((W n 1).erase u).erase v).card + 2 := by omega
        have hreal : ((W n 1).card : ℝ) ≤ ((((W n 1).erase u).erase v).card : ℝ) + 2 := by
          exact_mod_cast hnat
        linarith
      have hle : ((((W n 1).erase u).erase v).card : ℝ) ≤
          ((goodWitnesses n 1 (stepGoodEdges n 1 Eprev) u v).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      linarith
    | succ t =>
      simp only [prevInv] at hprev
      let Au := (W n (t + 2)).filter (fun w =>
        kTarget n (t + 1) ≤ (commonNeighbors Eprev u w (W n (t + 1))).card)
      let Av := (W n (t + 2)).filter (fun w =>
        kTarget n (t + 1) ≤ (commonNeighbors Eprev v w (W n (t + 1))).card)
      have hAu : (9 / 10 : ℝ) * ((W n (t + 2)).card : ℝ) ≤ (Au.card : ℝ) := hprev u hu
      have hAv : (9 / 10 : ℝ) * ((W n (t + 2)).card : ℝ) ≤ (Av.card : ℝ) := hprev v hv
      have hinter_card : (8 / 10 : ℝ) * ((W n (t + 2)).card : ℝ) ≤ ((Au ∩ Av).card : ℝ) := by
        have hunion_sub : Au ∪ Av ⊆ W n (t + 2) := union_subset (filter_subset _ _) (filter_subset _ _)
        have hle_W : ((Au ∪ Av).card : ℝ) ≤ ((W n (t + 2)).card : ℝ) := by
          exact_mod_cast card_le_card hunion_sub
        have hinc : ((Au ∪ Av).card : ℝ) + ((Au ∩ Av).card : ℝ) = (Au.card : ℝ) + (Av.card : ℝ) := by
          exact_mod_cast card_union_add_card_inter Au Av
        linarith
      have hsub : ((Au ∩ Av).erase u).erase v ⊆
          goodWitnesses n (t + 2) (stepGoodEdges n (t + 2) Eprev) u v := by
        intro w hw
        simp only [mem_erase, mem_inter] at hw
        rcases hw with ⟨hwv, hwu, hwAu, hwAv⟩
        simp only [Au, Av, mem_filter] at hwAu hwAv
        simp only [goodWitnesses, stepGoodEdges, goodEdgesOf, mem_filter]
        refine ⟨hwAu.1, hwu.symm, hwv.symm, ?_, ?_⟩
        · refine ⟨mkEdge_mem_nonHubEdges hu (W_subset_nonHub n (t + 2) hwAu.1) hwu.symm, ?_⟩
          rcases le_total u w with huw | hwu_le
          · simp only [mkEdge, min_eq_left huw, max_eq_right huw]
            exact hwAu.2
          · simp only [mkEdge, min_eq_right hwu_le, max_eq_left hwu_le]
            rw [commonNeighbors_symm]
            exact hwAu.2
        · refine ⟨mkEdge_mem_nonHubEdges hv (W_subset_nonHub n (t + 2) hwAv.1) hwv.symm, ?_⟩
          rcases le_total v w with hvw | hwv_le
          · simp only [mkEdge, min_eq_left hvw, max_eq_right hvw]
            exact hwAv.2
          · simp only [mkEdge, min_eq_right hwv_le, max_eq_left hwv_le]
            rw [commonNeighbors_symm]
            exact hwAv.2
      have hcard_er : ((Au ∩ Av).card : ℝ) - 2 ≤ ((((Au ∩ Av).erase u).erase v).card : ℝ) := by
        have h1 : (Au ∩ Av).card - 1 ≤ ((Au ∩ Av).erase u).card := pred_card_le_card_erase
        have h2 : ((Au ∩ Av).erase u).card - 1 ≤ (((Au ∩ Av).erase u).erase v).card :=
          pred_card_le_card_erase
        have hnat : (Au ∩ Av).card ≤ (((Au ∩ Av).erase u).erase v).card + 2 := by omega
        have hreal : ((Au ∩ Av).card : ℝ) ≤ ((((Au ∩ Av).erase u).erase v).card : ℝ) + 2 := by
          exact_mod_cast hnat
        linarith
      have hle : ((((Au ∩ Av).erase u).erase v).card : ℝ) ≤
          ((goodWitnesses n (t + 2) (stepGoodEdges n (t + 2) Eprev) u v).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      linarith

lemma exp_neg_four_le : Real.exp (-4 : ℝ) ≤ 1 / 50 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num) 8
  have h50 : (50 : ℝ) ≤ Real.exp (4 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]
  norm_num
  exact h50

lemma edge_level_round_inv_prob {n t : ℕ} (hn : N0 ≤ n) (ht1 : 1 ≤ t) (hlt : t < TStar n hn)
    {G : Finset (Edge n)}
    (hGw : ∀ u ∈ nonHubVerts n, ∀ v ∈ (W n (t + 1)).erase u,
      (3 / 4 : ℝ) * ((W n t).card : ℝ) ≤ ((goodWitnesses n t G u v).card : ℝ)) :
    prodProb G (fun _ => pSeq n t) (fun E => ¬ roundInv n t E) ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-Real.sqrt (Real.sqrt (n : ℝ))) := by
  set p := pSeq n t
  set u_rt := Real.sqrt (Real.sqrt (n : ℝ))
  have hmle := mParam_le_of_N0 hn
  have hp_mem : 0 ≤ p ∧ p ≤ 1 := pSeq_mem_Icc n t
  have hq01 : ∀ e ∈ G, 0 ≤ p ∧ p ≤ 1 := fun _ _ => hp_mem
  have hcardWt : (W n t).card = layerSize n t := card_W hmle ht1
  have hcardWt1 : (W n (t + 1)).card = layerSize n (t + 1) := card_W hmle (by omega)
  have hu_ge : (2 : ℝ) ^ 36 ≤ u_rt := fourth_root_ge hn
  have hWt_cube : u_rt ^ 3 ≤ ((W n t).card : ℝ) := by
    rw [hcardWt]; exact layerSize_ge_cube_fourth_root hn ht1 (by omega)
  have hWt1_cube : u_rt ^ 3 ≤ ((W n (t + 1)).card : ℝ) := by
    rw [hcardWt1]; exact layerSize_ge_cube_fourth_root hn (by omega) (by omega)
  have hp_ge_pFn : pFn n ≤ p := pSeq_ge_pFn hn ht1 (by omega)
  have hstp_ge : 128 * u_rt ≤ ((W n t).card : ℝ) * p := by
    have hp_div : (C_const : ℝ) / u_rt ^ 2 ≤ p := by
      have hsq : Real.sqrt (n : ℝ) = u_rt ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
      rw [← hsq, ← pFn_eq_div_sqrt hn]
      exact hp_ge_pFn
    have hmul : u_rt ^ 3 * ((C_const : ℝ) / u_rt ^ 2) ≤ ((W n t).card : ℝ) * p :=
      mul_le_mul hWt_cube hp_div (by positivity) (Nat.cast_nonneg _)
    have hu_ne : u_rt ≠ 0 := by linarith [show (0 : ℝ) < 2 ^ 36 by positivity]
    have hsimp : u_rt ^ 3 * ((C_const : ℝ) / u_rt ^ 2) = 128 * u_rt := by
      unfold C_const; field_simp [hu_ne]; ring
    linarith
  have hmu32 : (32 : ℝ) ≤ (3 / 8 : ℝ) * ((W n t).card : ℝ) * p ^ 2 := by
    rw [hcardWt]; exact mu_ge_32 hn ht1 hlt
  have hcongr_not :
      prodProb G (fun _ => p) (fun E => ¬ roundInv n t E) =
        prodProb G (fun _ => p) (fun E => ∃ u ∈ nonHubVerts n,
          ¬ ((9 / 10 : ℝ) * ((W n (t + 1)).card : ℝ) ≤
            (((W n (t + 1)).filter (fun v => kTarget n t ≤ (commonNeighbors E u v (W n t)).card)).card : ℝ))) := by
    apply prodProb_congr
    intro E _
    unfold roundInv
    push Not
    rfl
  rw [hcongr_not]
  refine (prodProb_exists_le hq01 (nonHubVerts n) _).trans ?_
  have hper_u : ∀ u ∈ nonHubVerts n,
      prodProb G (fun _ => p) (fun E =>
        ¬ ((9 / 10 : ℝ) * ((W n (t + 1)).card : ℝ) ≤
          (((W n (t + 1)).filter (fun v => kTarget n t ≤ (commonNeighbors E u v (W n t)).card)).card : ℝ))) ≤
        2 * (n : ℝ) * Real.exp (-u_rt) := by
    intro u hu
    let G₁ : Finset (Edge n) := G.filter (fun e => e.val.1 = u ∨ e.val.2 = u)
    let G₂ : Finset (Edge n) := G \ G₁
    have hG_eq : G₁ ∪ G₂ = G := union_sdiff_of_subset (filter_subset _ _)
    have hdisjG : Disjoint G₁ G₂ := disjoint_sdiff
    let I : Finset (Fin n) := (W n (t + 1)).erase u
    let E1Good : Finset (Edge n) → Prop := fun E₁ =>
      ∀ v ∈ I, (3 / 8 : ℝ) * ((W n t).card : ℝ) * p ≤
        (((goodWitnesses n t G u v).filter (fun w => Adjacent (E₁ : Set (Edge n)) u w)).card : ℝ)
    let E2Good : Finset (Edge n) → Finset (Edge n) → Prop := fun E₁ E₂ =>
      (9 / 10 : ℝ) * ((W n (t + 1)).card : ℝ) ≤
        (((W n (t + 1)).filter (fun v => kTarget n t ≤ (commonNeighbors (E₁ ∪ E₂) u v (W n t)).card)).card : ℝ)
    have hmono :
        prodProb G (fun _ => p) (fun E => ¬ E2Good (E ∩ G₁) (E ∩ G₂)) ≤
          prodProb (G₁ ∪ G₂) (fun _ => p) (fun E => ¬ (E1Good (E ∩ G₁) ∧ E2Good (E ∩ G₁) (E ∩ G₂))) := by
      rw [hG_eq]
      apply prodProb_mono hq01
      intro E _ hnot ⟨_, h2⟩
      exact hnot h2
    have hE_eq :
        prodProb G (fun _ => p) (fun E =>
          ¬ ((9 / 10 : ℝ) * ((W n (t + 1)).card : ℝ) ≤
            (((W n (t + 1)).filter (fun v => kTarget n t ≤ (commonNeighbors E u v (W n t)).card)).card : ℝ))) =
          prodProb G (fun _ => p) (fun E => ¬ E2Good (E ∩ G₁) (E ∩ G₂)) := by
      apply prodProb_congr
      intro E hE
      have hEG : E ⊆ G := mem_powerset.mp hE
      have hunion : (E ∩ G₁) ∪ (E ∩ G₂) = E := by
        rw [← inter_union_distrib_left, hG_eq, inter_eq_left.mpr hEG]
      simp only [E2Good, hunion]
    rw [hE_eq]
    refine hmono.trans ?_
    have hstage1 : prodProb G₁ (fun _ => p) (fun E₁ => ¬ E1Good E₁) ≤ (n : ℝ) * Real.exp (-u_rt) := by
      have hq1 : ∀ e ∈ G₁, 0 ≤ p ∧ p ≤ 1 := fun _ _ => hp_mem
      have hnot1 : prodProb G₁ (fun _ => p) (fun E₁ => ¬ E1Good E₁) =
          prodProb G₁ (fun _ => p) (fun E₁ => ∃ v ∈ I,
            ¬ ((3 / 8 : ℝ) * ((W n t).card : ℝ) * p ≤
              (((goodWitnesses n t G u v).filter (fun w => Adjacent (E₁ : Set (Edge n)) u w)).card : ℝ))) := by
        apply prodProb_congr
        intro E₁ _
        simp only [E1Good]
        push Not
        rfl
      rw [hnot1]
      refine (prodProb_exists_le hq1 I _).trans ?_
      have hper_v : ∀ v ∈ I,
          prodProb G₁ (fun _ => p) (fun E₁ =>
            ¬ ((3 / 8 : ℝ) * ((W n t).card : ℝ) * p ≤
              (((goodWitnesses n t G u v).filter (fun w => Adjacent (E₁ : Set (Edge n)) u w)).card : ℝ))) ≤
            Real.exp (-u_rt) := by
        intro v hv
        let Bv := goodWitnesses n t G u v
        have hBv_ge : (3 / 4 : ℝ) * ((W n t).card : ℝ) ≤ (Bv.card : ℝ) := hGw u hu v hv
        let Bblk : Fin n → Finset (Edge n) := fun w =>
          G₁.filter (fun e => ∃ h : u ≠ w, e = mkEdge u w h)
        have hBblk_card : ∀ w ∈ Bv, (Bblk w).card = 1 := by
          intro w hw
          simp only [Bv, goodWitnesses, mem_filter] at hw
          rcases hw with ⟨_, h1, _, he1G, _⟩
          have he1G₁ : mkEdge u w h1 ∈ G₁ := by
            simp only [G₁, mem_filter]
            refine ⟨he1G, ?_⟩
            rcases le_total u w with huw | hwu
            · left; simp [mkEdge, min_eq_left huw]
            · right; simp [mkEdge, max_eq_left hwu]
          have hEq : Bblk w = {mkEdge u w h1} := by
            ext e
            simp only [Bblk, mem_filter, mem_singleton]
            constructor
            · rintro ⟨_, h', rfl⟩
              rfl
            · rintro rfl
              exact ⟨he1G₁, h1, rfl⟩
          rw [hEq, card_singleton]
        have hBblk_disj : (Bv : Set (Fin n)).PairwiseDisjoint Bblk := by
          intro w₁ _ w₂ _ hne
          change Disjoint (Bblk w₁) (Bblk w₂)
          rw [disjoint_left]
          intro e he₁ he₂
          simp only [Bblk, mem_filter] at he₁ he₂
          rcases he₁.2 with ⟨h₁, rfl⟩
          rcases he₂.2 with ⟨h₂, hEq⟩
          rcases (mkEdge_eq_iff h₁ h₂).mp hEq with ⟨_, hw⟩ | ⟨huw2, _⟩
          · exact hne hw
          · exact h₂ huw2
        have hcongr_v :
            prodProb G₁ (fun _ => p) (fun E₁ =>
              ¬ ((3 / 8 : ℝ) * ((W n t).card : ℝ) * p ≤
                ((Bv.filter (fun w => Adjacent (E₁ : Set (Edge n)) u w)).card : ℝ))) ≤
            prodProb G₁ (fun _ => p) (fun E₁ =>
              ((Bv.filter (fun w => (E₁ ∩ Bblk w).Nonempty)).card : ℝ) ≤
                (3 / 8 : ℝ) * ((W n t).card : ℝ) * p) := by
          apply prodProb_mono hq1
          intro E₁ hE₁ hlt_v
          have hE₁sub : E₁ ⊆ G₁ := mem_powerset.mp hE₁
          have hfilt_eq : Bv.filter (fun w => (E₁ ∩ Bblk w).Nonempty) =
              Bv.filter (fun w => Adjacent (E₁ : Set (Edge n)) u w) := by
            apply filter_congr
            intro w hw
            simp only [Bv, goodWitnesses, mem_filter] at hw
            rcases hw with ⟨_, h1, _, he1G, _⟩
            constructor
            · rintro ⟨e, he⟩
              rcases mem_inter.mp he with ⟨heE₁, heB⟩
              simp only [Bblk, mem_filter] at heB
              rcases heB.2 with ⟨h', rfl⟩
              exact adjacent_of_mkEdge_mem heE₁
            · intro hadj
              rcases (adjacent_iff_mkEdge _ u w).mp hadj with ⟨h', hmem⟩
              have he1G₁ : mkEdge u w h' ∈ G₁ := hE₁sub hmem
              exact ⟨mkEdge u w h', mem_inter.mpr ⟨hmem, mem_filter.mpr ⟨he1G₁, h', rfl⟩⟩⟩
          rw [hfilt_eq]
          linarith
        refine hcongr_v.trans ?_
        rw [prodProb_disjoint_blocks (U := G₁) (q := fun _ => p) (I := Bv) (B := Bblk)
          (fun w _ => filter_subset _ _) hBblk_disj (fun _ S => S.Nonempty)
          (fun S => (S.card : ℝ) ≤ (3 / 8 : ℝ) * ((W n t).card : ℝ) * p)]
        have hq_blk : ∀ w ∈ Bv, p ≤ prodProb (Bblk w) (fun _ => p) (fun S => S.Nonempty) ∧
            prodProb (Bblk w) (fun _ => p) (fun S => S.Nonempty) ≤ 1 := by
          intro w hw
          rw [prodProb_nonempty, hBblk_card w hw]
          have : 1 - (1 - p) ^ 1 = p := by ring
          rw [this]
          exact ⟨le_rfl, hp_mem.2⟩
        have hM_le : (3 / 8 : ℝ) * ((W n t).card : ℝ) * p ≤ (1 / 2 : ℝ) * (Bv.card : ℝ) * p := by
          have := mul_le_mul_of_nonneg_right hBv_ge hp_mem.1
          linarith
        refine (chernoff_lower_half Bv _ p ((3 / 8 : ℝ) * ((W n t).card : ℝ) * p) hp_mem.1 hq_blk hM_le).trans ?_
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hBv_ge hp_mem.1
        linarith
      calc
        ∑ v ∈ I, prodProb G₁ (fun _ => p) _ ≤ ∑ _v ∈ I, Real.exp (-u_rt) := sum_le_sum hper_v
        _ = (I.card : ℝ) * Real.exp (-u_rt) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * Real.exp (-u_rt) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have hle : I.card ≤ Fintype.card (Fin n) := card_le_univ I
          rw [Fintype.card_fin] at hle
          exact_mod_cast hle
    have hstage2 : ∀ E₁ ∈ G₁.powerset, E1Good E₁ →
        prodProb G₂ (fun _ => p) (fun E₂ => ¬ E2Good E₁ E₂) ≤ Real.exp (-u_rt) := by
      intro E₁ hE₁ hE1Good
      have hq2 : ∀ e ∈ G₂, 0 ≤ p ∧ p ≤ 1 := fun _ _ => hp_mem
      let Sv : Fin n → Finset (Fin n) := fun v =>
        (goodWitnesses n t G u v).filter (fun w => Adjacent (E₁ : Set (Edge n)) u w)
      let Blk2 : Fin n → Finset (Edge n) := fun v =>
        G₂.filter (fun e => ∃ w ∈ Sv v, ∃ h : v ≠ w, e = mkEdge v w h)
      have hBlk2_card : ∀ v ∈ I, (Blk2 v).card = (Sv v).card := by
        intro v hv
        have hvu : v ≠ u := (mem_erase.mp hv).1
        symm
        apply Finset.card_bij (fun (w : Fin n) (hw : w ∈ Sv v) =>
          let hw' := mem_filter.mp hw
          let hgw := mem_filter.mp hw'.1
          let h2 : v ≠ w := hgw.2.choose_spec.choose
          mkEdge v w h2)
        · intro w hw
          have hw' := mem_filter.mp hw
          have hgw := mem_filter.mp hw'.1
          have h1 : u ≠ w := hgw.2.choose
          have h2 : v ≠ w := hgw.2.choose_spec.choose
          have heG : mkEdge v w h2 ∈ G := hgw.2.choose_spec.choose_spec.2
          have henotG₁ : mkEdge v w h2 ∉ G₁ := by
            simp only [G₁, mem_filter, not_and]
            intro _ hor
            rcases hor with hfst | hsnd
            · have : min v w = u := hfst
              rcases le_total v w with hvw | hwv
              · rw [min_eq_left hvw] at this; exact hvu this
              · rw [min_eq_right hwv] at this; exact h1 this.symm
            · have : max v w = u := hsnd
              rcases le_total v w with hvw | hwv
              · rw [max_eq_right hvw] at this; exact h1 this.symm
              · rw [max_eq_left hwv] at this; exact hvu this
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨heG, henotG₁⟩, w, hw, h2, rfl⟩
        · intro w₁ hw₁ w₂ hw₂ hEq
          have h2₁ : v ≠ w₁ := (mem_filter.mp (mem_filter.mp hw₁).1).2.choose_spec.choose
          have h2₂ : v ≠ w₂ := (mem_filter.mp (mem_filter.mp hw₂).1).2.choose_spec.choose
          rcases (mkEdge_eq_iff h2₁ h2₂).mp hEq with ⟨_, hw⟩ | ⟨hvw2, _⟩
          · exact hw
          · exact (h2₂ hvw2).elim
        · intro e he
          simp only [Blk2, mem_filter] at he
          rcases he.2 with ⟨w, hw, h', rfl⟩
          exact ⟨w, hw, rfl⟩
      have hBlk2_disj : (I : Set (Fin n)).PairwiseDisjoint Blk2 := by
        intro v₁ hv₁ v₂ hv₂ hne
        change Disjoint (Blk2 v₁) (Blk2 v₂)
        rw [disjoint_left]
        intro e he₁ he₂
        simp only [Blk2, mem_filter] at he₁ he₂
        rcases he₁.2 with ⟨w₁, hw₁, h₁, rfl⟩
        rcases he₂.2 with ⟨w₂, hw₂, h₂, hEq⟩
        rcases (mkEdge_eq_iff h₁ h₂).mp hEq with ⟨hv, _⟩ | ⟨hv1w2, _⟩
        · exact hne hv
        · have hv₁W : v₁ ∈ W n (t + 1) := (mem_erase.mp hv₁).2
          have hw₂W : w₂ ∈ W n t := (mem_filter.mp (mem_filter.mp hw₂).1).1
          have hdW := W_disjoint (n := n) ht1 (by omega : 1 ≤ t + 1) (by omega)
          exact disjoint_left.mp hdW hw₂W (hv1w2 ▸ hv₁W)
      have hbad_prob : ∀ v ∈ I,
          prodProb (Blk2 v) (fun _ => p) (fun S => (S.card : ℝ) ≤ (kTarget n t : ℝ)) ≤ 1 / 50 := by
        intro v hv
        have hSv_ge : (3 / 8 : ℝ) * ((W n t).card : ℝ) * p ≤ ((Blk2 v).card : ℝ) := by
          rw [hBlk2_card v hv]
          exact hE1Good v hv
        have hk_le : (kTarget n t : ℝ) ≤ (1 / 2 : ℝ) * ((Blk2 v).card : ℝ) * p := by
          have hk1 : (kTarget n t : ℝ) ≤ (3 / 16 : ℝ) * ((W n t).card : ℝ) * p ^ 2 := by
            rw [hcardWt]
            unfold kTarget kOf
            exact Nat.floor_le (by positivity)
          have h2 : (3 / 16 : ℝ) * ((W n t).card : ℝ) * p ^ 2 ≤ (1 / 2 : ℝ) * ((Blk2 v).card : ℝ) * p := by
            have := mul_le_mul_of_nonneg_right hSv_ge hp_mem.1
            linarith
          exact hk1.trans h2
        have hch := chernoff_lower_half (Blk2 v) (fun _ => p) p (kTarget n t : ℝ)
          hp_mem.1 (fun _ _ => ⟨le_rfl, hp_mem.2⟩) hk_le
        refine hch.trans ?_
        have hexp_le : Real.exp (-(1 / 8 : ℝ) * ((Blk2 v).card : ℝ) * p) ≤ Real.exp (-4 : ℝ) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right hSv_ge hp_mem.1
          linarith
        exact hexp_le.trans exp_neg_four_le
      have himpl :
          prodProb G₂ (fun _ => p) (fun E₂ => ¬ E2Good E₁ E₂) ≤
            prodProb G₂ (fun _ => p) (fun E₂ =>
              (1 / 12 : ℝ) * (I.card : ℝ) ≤
                ((I.filter (fun v => ((E₂ ∩ Blk2 v).card : ℝ) ≤ (kTarget n t : ℝ))).card : ℝ)) := by
        apply prodProb_mono hq2
        intro E₂ _ hnot2
        by_contra hlt_bad
        push Not at hlt_bad
        apply hnot2
        unfold E2Good
        let BadV := I.filter (fun v => ((E₂ ∩ Blk2 v).card : ℝ) ≤ (kTarget n t : ℝ))
        let GoodV := I \ BadV
        have hGoodSub : GoodV ⊆
            (W n (t + 1)).filter (fun v => kTarget n t ≤ (commonNeighbors (E₁ ∪ E₂) u v (W n t)).card) := by
          intro v hv
          rcases mem_sdiff.mp hv with ⟨hvI, hvNotBad⟩
          have hvW : v ∈ W n (t + 1) := (mem_erase.mp hvI).2
          have hgt : (kTarget n t : ℝ) < ((E₂ ∩ Blk2 v).card : ℝ) := by
            simp only [BadV, mem_filter, hvI, true_and, not_le] at hvNotBad
            exact hvNotBad
          have hcard_le_cn : (E₂ ∩ Blk2 v).card ≤ (commonNeighbors (E₁ ∪ E₂) u v (W n t)).card := by
            have h1 : (E₂ ∩ Blk2 v).card ≤ ((Sv v).filter (fun w => Adjacent (E₂ : Set (Edge n)) v w)).card := by
              have hsub_inj : E₂ ∩ Blk2 v ⊆ (Blk2 v).filter (fun e => e ∈ E₂) := by
                intro e he; rcases mem_inter.mp he with ⟨he1, he2⟩; exact mem_filter.mpr ⟨he2, he1⟩
              refine (card_le_card hsub_inj).trans ?_
              apply Finset.card_le_card_of_injOn (fun e =>
                if he : e ∈ Blk2 v then (mem_filter.mp he).2.choose else u)
              · intro e he
                have he' := mem_filter.mp he
                have heB : e ∈ Blk2 v := he'.1
                have heE₂ : e ∈ E₂ := he'.2
                dsimp only
                rw [dif_pos heB]
                have hspec := (mem_filter.mp heB).2.choose_spec
                have hwSv : (mem_filter.mp heB).2.choose ∈ Sv v := hspec.1
                rcases hspec.2 with ⟨hvw, heEq⟩
                have hadj : Adjacent (E₂ : Set (Edge n)) v ((mem_filter.mp heB).2.choose) :=
                  adjacent_of_mkEdge_mem (heEq ▸ heE₂)
                exact mem_coe.mpr (mem_filter.mpr ⟨hwSv, hadj⟩)
              · intro e₁ he₁ e₂ he₂ hEq
                have he₁B : e₁ ∈ Blk2 v := (mem_filter.mp he₁).1
                have he₂B : e₂ ∈ Blk2 v := (mem_filter.mp he₂).1
                dsimp only at hEq
                rw [dif_pos he₁B, dif_pos he₂B] at hEq
                have hspec₁ := (mem_filter.mp he₁B).2.choose_spec
                have hspec₂ := (mem_filter.mp he₂B).2.choose_spec
                rcases hspec₁.2 with ⟨h₁, he₁Eq⟩
                rcases hspec₂.2 with ⟨h₂, he₂Eq⟩
                have hwEq : (mem_filter.mp he₁B).2.choose = (mem_filter.mp he₂B).2.choose := hEq
                rw [he₁Eq, he₂Eq]
                apply Subtype.ext
                change (min v _, max v _) = (min v _, max v _)
                rw [hwEq]
            have h2 : (Sv v).filter (fun w => Adjacent (E₂ : Set (Edge n)) v w) ⊆
                commonNeighbors (E₁ ∪ E₂) u v (W n t) := by
              intro w hw
              rcases mem_filter.mp hw with ⟨hwSv, hadj2⟩
              rcases mem_filter.mp hwSv with ⟨hwGW, hadj1⟩
              rcases mem_filter.mp hwGW with ⟨hwWt, h1, h2, _, _⟩
              simp only [commonNeighbors, mem_filter]
              refine ⟨hwWt, h1.symm, h2.symm, ?_, ?_⟩
              · rcases hadj1 with ⟨e, he, hv'⟩
                exact ⟨e, by simp [he], hv'⟩
              · rcases hadj2 with ⟨e, he, hv'⟩
                exact ⟨e, by simp [he], hv'⟩
            exact h1.trans (card_le_card h2)
          have hkn : kTarget n t ≤ (E₂ ∩ Blk2 v).card := by
            have : (kTarget n t : ℝ) ≤ ((E₂ ∩ Blk2 v).card : ℝ) := hgt.le
            exact_mod_cast this
          exact mem_filter.mpr ⟨hvW, hkn.trans hcard_le_cn⟩
        have hGoodCard : ((GoodV.card : ℝ)) = (I.card : ℝ) - (BadV.card : ℝ) := by
          have hsubB : BadV ⊆ I := filter_subset _ _
          have hadd := card_sdiff_add_card_eq_card hsubB
          have hreal : (GoodV.card : ℝ) + (BadV.card : ℝ) = (I.card : ℝ) := by exact_mod_cast hadd
          linarith
        have hI_ge : ((W n (t + 1)).card : ℝ) - 1 ≤ (I.card : ℝ) := by
          have h1 : (W n (t + 1)).card - 1 ≤ I.card := pred_card_le_card_erase
          have hnat : (W n (t + 1)).card ≤ I.card + 1 := by omega
          have hreal : ((W n (t + 1)).card : ℝ) ≤ (I.card : ℝ) + 1 := by exact_mod_cast hnat
          linarith
        have hW60 : (60 : ℝ) ≤ ((W n (t + 1)).card : ℝ) := by
          have h60 : (60 : ℝ) ≤ ((2 : ℝ) ^ 36) ^ 3 := by norm_num
          exact h60.trans ((pow_le_pow_left₀ (by positivity) hu_ge 3).trans hWt1_cube)
        have hle_filt : (GoodV.card : ℝ) ≤
            (((W n (t + 1)).filter (fun v => kTarget n t ≤ (commonNeighbors (E₁ ∪ E₂) u v (W n t)).card)).card : ℝ) := by
          exact_mod_cast card_le_card hGoodSub
        linarith
      refine himpl.trans ?_
      rw [prodProb_disjoint_blocks (U := G₂) (q := fun _ => p) (I := I) (B := Blk2)
        (fun v _ => filter_subset _ _) hBlk2_disj
        (fun _ S => (S.card : ℝ) ≤ (kTarget n t : ℝ))
        (fun S => (1 / 12 : ℝ) * (I.card : ℝ) ≤ (S.card : ℝ))]
      have hq_blk2 : ∀ v ∈ I,
          0 ≤ prodProb (Blk2 v) (fun _ => p) (fun S => (S.card : ℝ) ≤ (kTarget n t : ℝ)) ∧
          prodProb (Blk2 v) (fun _ => p) (fun S => (S.card : ℝ) ≤ (kTarget n t : ℝ)) ≤ 1 / 50 :=
        fun v hv => ⟨prodProb_nonneg (fun _ _ => hp_mem) _, hbad_prob v hv⟩
      refine (chernoff_upper_one_twelfth I _ hq_blk2).trans ?_
      apply Real.exp_le_exp.mpr
      have hI_ge : ((W n (t + 1)).card : ℝ) - 1 ≤ (I.card : ℝ) := by
        have h1 : (W n (t + 1)).card - 1 ≤ I.card := pred_card_le_card_erase
        have hnat : (W n (t + 1)).card ≤ I.card + 1 := by omega
        have hreal : ((W n (t + 1)).card : ℝ) ≤ (I.card : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have h25u : 25 * u_rt + 1 ≤ u_rt ^ 3 := by
        have hu2 : (2 : ℝ) ^ 72 ≤ u_rt ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hu_ge 2
          norm_num at this ⊢
          exact this
        have h26 : (26 : ℝ) ≤ u_rt ^ 2 := by linarith [show (26 : ℝ) ≤ (2 : ℝ) ^ 72 by norm_num]
        have hu1 : (1 : ℝ) ≤ u_rt := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 36 by norm_num]
        nlinarith
      linarith
    have hcond := prodProb_cond_union hdisjG (fun _ _ => hp_mem) E1Good E2Good
      (Real.exp_pos _).le hstage2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ N0 := by unfold N0; norm_num
      exact_mod_cast this.trans hn
    have hexp_pos : 0 ≤ Real.exp (-u_rt) := (Real.exp_pos _).le
    nlinarith [hcond, hstage1]
  calc
    ∑ u ∈ nonHubVerts n, prodProb G (fun _ => p) _
        ≤ ∑ _u ∈ nonHubVerts n, 2 * (n : ℝ) * Real.exp (-u_rt) := sum_le_sum hper_u
    _ = ((nonHubVerts n).card : ℝ) * (2 * (n : ℝ) * Real.exp (-u_rt)) := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (2 * (n : ℝ) * Real.exp (-u_rt)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hle : (nonHubVerts n).card ≤ Fintype.card (Fin n) := card_le_univ _
          rw [Fintype.card_fin] at hle
          exact_mod_cast hle
    _ = 2 * (n : ℝ) ^ 2 * Real.exp (-u_rt) := by ring

lemma card_nonHubEdges_le (n : ℕ) : (nonHubEdges n).card ≤ n ^ 2 := by
  have h1 : (nonHubEdges n).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := by
    apply Finset.card_le_card_of_injOn (fun e : Edge n => e.val)
    · intro _ _; exact mem_coe.mpr (mem_univ _)
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
  simpa [sq] using h1

def endgameGood (n T : ℕ) (E : Finset (Edge n)) : Prop :=
  ∀ e ∈ nonHubEdges n,
    (3 / 32 : ℝ) * ((W n T).card : ℝ) ≤
      ((commonNeighbors E e.val.1 e.val.2 (W n T)).card : ℝ)

lemma endgame_round_prob {n : ℕ} (hn : N0 ≤ n) {Eprev : Finset (Edge n)}
    (hprev : roundInv n (TStar n hn - 1) Eprev) :
    prodProb (roundBooks n (TStar n hn)) (fun _ => pFn n)
        (fun ST => ¬ endgameGood n (TStar n hn) (stepEdges n (TStar n hn) Eprev ST)) ≤
      (n : ℝ) ^ 2 * Real.exp (-Real.sqrt (Real.sqrt (n : ℝ))) := by
  set T := TStar n hn
  set p := pSeq n T
  set u_rt := Real.sqrt (Real.sqrt (n : ℝ))
  have hT2 : 2 ≤ T := TStar_ge_two hn
  have hT1 : 1 ≤ T := by omega
  have hmle := mParam_le_of_N0 hn
  have hp_mem : 0 ≤ p ∧ p ≤ 1 := pSeq_mem_Icc n T
  have hp_half : (1 / 2 : ℝ) ≤ p := (TStar_spec hn).2
  have hprev_T : prevInv n T Eprev := by
    have hTeq : T = (T - 2) + 2 := by omega
    rw [hTeq]
    simp only [prevInv]
    have hsub : T - 2 + 1 = T - 1 := by omega
    rwa [hsub]
  rw [stepEdges_pushforward hmle hT1 Eprev (fun E => ¬ endgameGood n T E)]
  set G := stepGoodEdges n T Eprev
  have hq01 : ∀ e ∈ G, 0 ≤ p ∧ p ≤ 1 := fun _ _ => hp_mem
  have hcongr_not :
      prodProb G (fun _ => p) (fun E => ¬ endgameGood n T E) =
        prodProb G (fun _ => p) (fun E => ∃ e ∈ nonHubEdges n,
          ¬ ((3 / 32 : ℝ) * ((W n T).card : ℝ) ≤
            ((commonNeighbors E e.val.1 e.val.2 (W n T)).card : ℝ))) := by
    apply prodProb_congr
    intro E _
    unfold endgameGood
    push Not
    rfl
  rw [hcongr_not]
  refine (prodProb_exists_le hq01 (nonHubEdges n) _).trans ?_
  have hcardWT : (W n T).card = layerSize n T := card_W hmle hT1
  have hWT_cube : u_rt ^ 3 ≤ ((W n T).card : ℝ) := by
    rw [hcardWT]; exact layerSize_ge_cube_fourth_root hn hT1 le_rfl
  have hu_ge : (2 : ℝ) ^ 36 ≤ u_rt := fourth_root_ge hn
  have hper_e : ∀ e ∈ nonHubEdges n,
      prodProb G (fun _ => p) (fun E =>
        ¬ ((3 / 32 : ℝ) * ((W n T).card : ℝ) ≤
          ((commonNeighbors E e.val.1 e.val.2 (W n T)).card : ℝ))) ≤
        Real.exp (-u_rt) := by
    intro e he
    set u := e.val.1
    set v := e.val.2
    have huv : u ≠ v := ne_of_lt e.2
    have huNH : u ∈ nonHubVerts n := by
      simp only [nonHubEdges, nonHubVerts, mem_filter, mem_univ, true_and] at he ⊢
      exact he
    have hvNH : v ∈ nonHubVerts n := by
      simp only [nonHubEdges, nonHubVerts, mem_filter, mem_univ, true_and] at he ⊢
      exact le_trans he (Fin.lt_def.mp e.2).le
    let Bv := goodWitnesses n T G u v
    have hBv_ge : (3 / 4 : ℝ) * ((W n T).card : ℝ) ≤ (Bv.card : ℝ) :=
      card_goodWitnesses_ge hn hT1 le_rfl hprev_T huNH hvNH
    let PairBlk : Fin n → Finset (Edge n) := fun w =>
      G.filter (fun e' => (∃ h1 : u ≠ w, e' = mkEdge u w h1) ∨ (∃ h2 : v ≠ w, e' = mkEdge v w h2))
    have hPair_card : ∀ w ∈ Bv, (PairBlk w).card = 2 := by
      intro w hw
      simp only [Bv, goodWitnesses, mem_filter] at hw
      rcases hw with ⟨_, h1, h2, he1G, he2G⟩
      have hne_e : mkEdge u w h1 ≠ mkEdge v w h2 := by
        intro hEq
        rcases (mkEdge_eq_iff h1 h2).mp hEq with ⟨huv', _⟩ | ⟨huw, _⟩
        · exact huv huv'
        · exact h1 huw
      have hEq : PairBlk w = {mkEdge u w h1, mkEdge v w h2} := by
        ext e'
        simp only [PairBlk, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, ⟨h1', rfl⟩ | ⟨h2', rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨he1G, Or.inl ⟨h1, rfl⟩⟩
          · exact ⟨he2G, Or.inr ⟨h2, rfl⟩⟩
      rw [hEq, card_pair hne_e]
    have hPair_disj : (Bv : Set (Fin n)).PairwiseDisjoint PairBlk := by
      intro w₁ hw₁ w₂ hw₂ hne
      have hw₁' := mem_filter.mp (mem_coe.mp hw₁)
      have hw₂' := mem_filter.mp (mem_coe.mp hw₂)
      have huw₁ : u ≠ w₁ := hw₁'.2.choose
      have hvw₁ : v ≠ w₁ := hw₁'.2.choose_spec.choose
      have huw₂ : u ≠ w₂ := hw₂'.2.choose
      have hvw₂ : v ≠ w₂ := hw₂'.2.choose_spec.choose
      change Disjoint (PairBlk w₁) (PairBlk w₂)
      rw [disjoint_left]
      intro e' he₁ he₂
      simp only [PairBlk, mem_filter] at he₁ he₂
      rcases he₁.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases he₂.2 with ⟨h2, hEq⟩ | ⟨h2, hEq⟩
      · rcases (mkEdge_eq_iff h1 h2).mp hEq with ⟨_, hw⟩ | ⟨huw, _⟩
        · exact hne hw
        · exact h2 huw
      · rcases (mkEdge_eq_iff h1 h2).mp hEq with ⟨huv', _⟩ | ⟨huw, _⟩
        · exact huv huv'
        · exact huw₂ huw
      · rcases (mkEdge_eq_iff h1 h2).mp hEq with ⟨hvu', _⟩ | ⟨hvw, _⟩
        · exact huv hvu'.symm
        · exact hvw₂ hvw
      · rcases (mkEdge_eq_iff h1 h2).mp hEq with ⟨_, hw⟩ | ⟨hvw, _⟩
        · exact hne hw
        · exact h2 hvw
    have himpl :
        prodProb G (fun _ => p) (fun E =>
          ¬ ((3 / 32 : ℝ) * ((W n T).card : ℝ) ≤
            ((commonNeighbors E u v (W n T)).card : ℝ))) ≤
        prodProb G (fun _ => p) (fun E =>
          ((Bv.filter (fun w => E ∩ PairBlk w = PairBlk w)).card : ℝ) ≤
            (3 / 32 : ℝ) * ((W n T).card : ℝ)) := by
      apply prodProb_mono hq01
      intro E _ hnot
      have hsub : Bv.filter (fun w => E ∩ PairBlk w = PairBlk w) ⊆ commonNeighbors E u v (W n T) := by
        intro w hw
        rcases mem_filter.mp hw with ⟨hwBv, hinterEq⟩
        simp only [Bv, goodWitnesses, mem_filter] at hwBv
        rcases hwBv with ⟨hwWT, h1, h2, he1G, he2G⟩
        have he1P : mkEdge u w h1 ∈ PairBlk w := mem_filter.mpr ⟨he1G, Or.inl ⟨h1, rfl⟩⟩
        have he2P : mkEdge v w h2 ∈ PairBlk w := mem_filter.mpr ⟨he2G, Or.inr ⟨h2, rfl⟩⟩
        have he1E : mkEdge u w h1 ∈ E := (mem_inter.mp (hinterEq.symm ▸ he1P)).1
        have he2E : mkEdge v w h2 ∈ E := (mem_inter.mp (hinterEq.symm ▸ he2P)).1
        exact mem_filter.mpr ⟨hwWT, h1.symm, h2.symm, adjacent_of_mkEdge_mem he1E, adjacent_of_mkEdge_mem he2E⟩
      have hle : ((Bv.filter (fun w => E ∩ PairBlk w = PairBlk w)).card : ℝ) ≤
          ((commonNeighbors E u v (W n T)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      linarith
    refine himpl.trans ?_
    rw [prodProb_disjoint_blocks (U := G) (q := fun _ => p) (I := Bv) (B := PairBlk)
      (fun w _ => filter_subset _ _) hPair_disj
      (fun w S => S = PairBlk w)
      (fun S => (S.card : ℝ) ≤ (3 / 32 : ℝ) * ((W n T).card : ℝ))]
    have hq_pair : ∀ w ∈ Bv, (1 / 4 : ℝ) ≤ prodProb (PairBlk w) (fun _ => p) (fun S => S = PairBlk w) ∧
        prodProb (PairBlk w) (fun _ => p) (fun S => S = PairBlk w) ≤ 1 := by
      intro w hw
      rw [prodProb_eq_self, hPair_card w hw]
      constructor
      · nlinarith
      · exact pow_le_one₀ hp_mem.1 hp_mem.2
    have hM_le : (3 / 32 : ℝ) * ((W n T).card : ℝ) ≤ (1 / 2 : ℝ) * (Bv.card : ℝ) * (1 / 4 : ℝ) := by
      linarith
    refine (chernoff_lower_half Bv _ (1 / 4 : ℝ) ((3 / 32 : ℝ) * ((W n T).card : ℝ))
      (by norm_num) hq_pair hM_le).trans ?_
    apply Real.exp_le_exp.mpr
    have h128u : 128 * u_rt ≤ u_rt ^ 3 := by
      have hu2 : (2 : ℝ) ^ 72 ≤ u_rt ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hu_ge 2
        norm_num at this ⊢
        exact this
      have h128 : (128 : ℝ) ≤ u_rt ^ 2 := by linarith [show (128 : ℝ) ≤ (2 : ℝ) ^ 72 by norm_num]
      have hu0 : 0 ≤ u_rt := by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 36 by positivity]
      nlinarith
    linarith
  calc
    ∑ e ∈ nonHubEdges n, prodProb G (fun _ => p) _
        ≤ ∑ _e ∈ nonHubEdges n, Real.exp (-u_rt) := sum_le_sum hper_e
    _ = ((nonHubEdges n).card : ℝ) * Real.exp (-u_rt) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * Real.exp (-u_rt) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact_mod_cast card_nonHubEdges_le n

lemma final_round_prob {n : ℕ} (hn : N0 ≤ n) {ET : Finset (Edge n)}
    (hET : endgameGood n (TStar n hn) ET) :
    prodProb (roundBooks n (TStar n hn + 1)) (fun _ => pFn n)
        (fun Sfin => finalStepEdges n (TStar n hn) ET Sfin ≠ nonHubEdges n) ≤
      (n : ℝ) ^ 2 * Real.exp (-Real.sqrt (Real.sqrt (n : ℝ))) := by
  set T := TStar n hn
  set u_rt := Real.sqrt (Real.sqrt (n : ℝ))
  have hT2 : 2 ≤ T := TStar_ge_two hn
  have hT1 : 1 ≤ T := by omega
  have hmle := mParam_le_of_N0 hn
  have hp_mem := pFn_mem_Icc n
  have hq01 : ∀ b ∈ roundBooks n (T + 1), 0 ≤ pFn n ∧ pFn n ≤ 1 := fun _ _ => hp_mem
  have himpl :
      prodProb (roundBooks n (T + 1)) (fun _ => pFn n)
          (fun Sfin => finalStepEdges n T ET Sfin ≠ nonHubEdges n) ≤
      prodProb (roundBooks n (T + 1)) (fun _ => pFn n)
          (fun Sfin => ∃ e ∈ nonHubEdges n,
            ¬ (Sfin ∩ edgeBooksMixed n (T - 1) (commonNeighbors ET e.val.1 e.val.2 (W n T)) e).Nonempty) := by
    apply prodProb_mono hq01
    intro Sfin _ hne
    by_contra hall
    push Not at hall
    apply hne
    ext e
    simp only [finalStepEdges, mem_filter]
    constructor
    · exact fun h => h.1
    · intro he; exact ⟨he, hall e he⟩
  refine himpl.trans ((prodProb_exists_le hq01 (nonHubEdges n) _).trans ?_)
  have hcardWT : (W n T).card = layerSize n T := card_W hmle hT1
  have hWT_cube : u_rt ^ 3 ≤ ((W n T).card : ℝ) := by
    rw [hcardWT]; exact layerSize_ge_cube_fourth_root hn hT1 le_rfl
  have hu_ge : (2 : ℝ) ^ 36 ≤ u_rt := fourth_root_ge hn
  have hper_e : ∀ e ∈ nonHubEdges n,
      prodProb (roundBooks n (T + 1)) (fun _ => pFn n)
          (fun Sfin => ¬ (Sfin ∩ edgeBooksMixed n (T - 1) (commonNeighbors ET e.val.1 e.val.2 (W n T)) e).Nonempty) ≤
        Real.exp (-u_rt) := by
    intro e he
    let Be := edgeBooksMixed n (T - 1) (commonNeighbors ET e.val.1 e.val.2 (W n T)) e
    have hBe_sub : Be ⊆ roundBooks n (T + 1) := by
      have hTeq : T - 1 + 2 = T + 1 := by omega
      have hsub := edgeBooksMixed_subset n (T - 1) (commonNeighbors ET e.val.1 e.val.2 (W n T)) e
      rwa [hTeq] at hsub
    have hrest :
        prodProb (roundBooks n (T + 1)) (fun _ => pFn n) (fun Sfin => ¬ (Sfin ∩ Be).Nonempty) =
          prodProb Be (fun _ => pFn n) (fun S => ¬ S.Nonempty) := by
      rw [prodProb_restrict hBe_sub]
      · apply prodProb_congr
        intro S hS
        rw [inter_eq_left.mpr (mem_powerset.mp hS)]
      · intro S _
        rw [inter_assoc, inter_self]
    rw [hrest, prodProb_compl, prodProb_nonempty]
    have h1sub : 1 - (1 - (1 - pFn n) ^ Be.card) = (1 - pFn n) ^ Be.card := by ring
    rw [h1sub]
    refine (one_sub_pow_le_exp hp_mem.2 Be.card).trans ?_
    apply Real.exp_le_exp.mpr
    have hcn_subW : commonNeighbors ET e.val.1 e.val.2 (W n T) ⊆ W n (T - 1 + 1) := by
      have hTeq : T - 1 + 1 = T := by omega
      rw [hTeq]
      exact filter_subset _ _
    have hcn_not1 : e.val.1 ∉ commonNeighbors ET e.val.1 e.val.2 (W n T) := by
      simp [commonNeighbors]
    have hcn_not2 : e.val.2 ∉ commonNeighbors ET e.val.1 e.val.2 (W n T) := by
      simp [commonNeighbors]
    have hBe_card : Be.card = mParam * (commonNeighbors ET e.val.1 e.val.2 (W n T)).card :=
      card_edgeBooksMixed hmle he hcn_subW hcn_not1 hcn_not2
    have hcn_ge : (3 / 32 : ℝ) * u_rt ^ 3 ≤ ((commonNeighbors ET e.val.1 e.val.2 (W n T)).card : ℝ) := by
      have h1 := hET e he
      linarith
    have hm_ge1 : (1 : ℝ) ≤ (mParam : ℝ) := by unfold mParam kParam; norm_num
    have hBe_ge : (3 / 32 : ℝ) * u_rt ^ 3 ≤ (Be.card : ℝ) := by
      rw [hBe_card, Nat.cast_mul]
      have hcn0 : (0 : ℝ) ≤ (commonNeighbors ET e.val.1 e.val.2 (W n T)).card := Nat.cast_nonneg _
      nlinarith
    have hp_eq : pFn n = (C_const : ℝ) / u_rt ^ 2 := by
      rw [pFn_eq_div_sqrt hn, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hu_ne : u_rt ≠ 0 := by linarith [show (0 : ℝ) < 2 ^ 36 by positivity]
    have hmul : (3 / 32 : ℝ) * u_rt ^ 3 * ((C_const : ℝ) / u_rt ^ 2) ≤ (Be.card : ℝ) * pFn n := by
      rw [← hp_eq]
      exact mul_le_mul_of_nonneg_right hBe_ge hp_mem.1
    have hsimp : (3 / 32 : ℝ) * u_rt ^ 3 * ((C_const : ℝ) / u_rt ^ 2) = 12 * u_rt := by
      unfold C_const; field_simp [hu_ne]; ring
    linarith [show (0 : ℝ) ≤ u_rt by linarith [show (0 : ℝ) ≤ 2 ^ 36 by positivity]]
  calc
    ∑ e ∈ nonHubEdges n, prodProb (roundBooks n (T + 1)) (fun _ => pFn n) _
        ≤ ∑ _e ∈ nonHubEdges n, Real.exp (-u_rt) := sum_le_sum hper_e
    _ = ((nonHubEdges n).card : ℝ) * Real.exp (-u_rt) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * Real.exp (-u_rt) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact_mod_cast card_nonHubEdges_le n

lemma prefix_inv_prob {n : ℕ} (hn : N0 ≤ n) :
    ∀ t : ℕ, 1 ≤ t → t < TStar n hn →
      prodProb (prefixBooks n t) (fun _ => pFn n) (fun S => ¬ roundInv n t (roundEdges n S t)) ≤
        (t : ℝ) * (2 * (n : ℝ) ^ 2 * Real.exp (-Real.sqrt (Real.sqrt (n : ℝ)))) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ hlt
    have hmle := mParam_le_of_N0 hn
    have hp_mem := pFn_mem_Icc n
    cases t with
    | zero =>
      have hpre1 : prefixBooks n 1 = roundBooks n 1 := by
        unfold prefixBooks
        have hIcc : Finset.Icc 1 1 = {1} := by decide
        rw [hIcc, singleton_biUnion]
      rw [hpre1]
      have hcongr :
          prodProb (roundBooks n 1) (fun _ => pFn n) (fun S => ¬ roundInv n 1 (roundEdges n S 1)) =
            prodProb (roundBooks n 1) (fun _ => pFn n) (fun S => ¬ roundInv n 1 (stepEdges n 1 ∅ S)) := by
        apply prodProb_congr
        intro S hS
        simp only [roundEdges, inter_eq_left.mpr (mem_powerset.mp hS)]
      rw [hcongr, stepEdges_pushforward hmle (le_refl 1) ∅ (fun E => ¬ roundInv n 1 E)]
      have hGw : ∀ u ∈ nonHubVerts n, ∀ v ∈ (W n 2).erase u,
          (3 / 4 : ℝ) * ((W n 1).card : ℝ) ≤ ((goodWitnesses n 1 (stepGoodEdges n 1 ∅) u v).card : ℝ) := by
        intro u hu v hv
        exact card_goodWitnesses_ge hn le_rfl (by omega) trivial hu (W_subset_nonHub n 2 (mem_erase.mp hv).2)
      simpa using edge_level_round_inv_prob hn le_rfl hlt hGw
    | succ t =>
      have ht1 : 1 ≤ t + 1 := by omega
      have hprev_prob := ih ht1 (by omega)
      have hdisj := roundBooks_disjoint_prefix (n := n) ht1
      have hpre_eq := prefixBooks_succ (n := n) ht1
      let E1 : Finset (Book rParam n) → Prop := fun S₁ => roundInv n (t + 1) (roundEdges n S₁ (t + 1))
      let E2 : Finset (Book rParam n) → Finset (Book rParam n) → Prop := fun S₁ S₂ =>
        roundInv n (t + 2) (stepEdges n (t + 2) (roundEdges n S₁ (t + 1)) S₂)
      have hmono :
          prodProb (prefixBooks n (t + 2)) (fun _ => pFn n)
              (fun S => ¬ roundInv n (t + 2) (roundEdges n S (t + 2))) ≤
          prodProb (prefixBooks n (t + 1) ∪ roundBooks n (t + 2)) (fun _ => pFn n)
              (fun S => ¬ (E1 (S ∩ prefixBooks n (t + 1)) ∧
                E2 (S ∩ prefixBooks n (t + 1)) (S ∩ roundBooks n (t + 2)))) := by
        rw [← hpre_eq]
        apply prodProb_mono (fun _ _ => hp_mem)
        intro S _ hnot ⟨_, h2⟩
        apply hnot
        have hdep : roundEdges n S (t + 1) = roundEdges n (S ∩ prefixBooks n (t + 1)) (t + 1) :=
          roundEdges_depends_on_prefix n (t + 1) ht1 S
        simpa [E2, roundEdges, hdep] using h2
      have hstep : ∀ S₁ ∈ (prefixBooks n (t + 1)).powerset, E1 S₁ →
          prodProb (roundBooks n (t + 2)) (fun _ => pFn n) (fun S₂ => ¬ E2 S₁ S₂) ≤
            2 * (n : ℝ) ^ 2 * Real.exp (-Real.sqrt (Real.sqrt (n : ℝ))) := by
        intro S₁ _ hE1
        dsimp only [E2]
        rw [stepEdges_pushforward hmle (by omega) (roundEdges n S₁ (t + 1))
          (fun E => ¬ roundInv n (t + 2) E)]
        have hGw : ∀ u ∈ nonHubVerts n, ∀ v ∈ (W n (t + 3)).erase u,
            (3 / 4 : ℝ) * ((W n (t + 2)).card : ℝ) ≤
              ((goodWitnesses n (t + 2) (stepGoodEdges n (t + 2) (roundEdges n S₁ (t + 1))) u v).card : ℝ) := by
          intro u hu v hv
          have hprev' : prevInv n (t + 2) (roundEdges n S₁ (t + 1)) := hE1
          exact card_goodWitnesses_ge hn (by omega) (by omega) hprev' hu
            (W_subset_nonHub n (t + 3) (mem_erase.mp hv).2)
        exact edge_level_round_inv_prob hn (by omega) hlt hGw
      have hδ0 : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-Real.sqrt (Real.sqrt (n : ℝ))) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le
      have hcond := prodProb_cond_union hdisj (fun _ _ => hp_mem) E1 E2 hδ0 hstep
      have hcomb := hmono.trans hcond
      have hcast : ((t + 1 + 1 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

lemma propagationProbability_ge_half {n : ℕ} (hn : N0 ≤ n) :
    (1 / 2 : ℝ) ≤ propagationProbability rParam n (pFn n) := by
  set T := TStar n hn
  set u_rt := Real.sqrt (Real.sqrt (n : ℝ))
  have hT2 : 2 ≤ T := TStar_ge_two hn
  have hT1 : 1 ≤ T := by omega
  have hp_mem := pFn_mem_Icc n
  have hpre_inv := prefix_inv_prob hn (T - 1) (by omega) (by omega)
  have hdisjT : Disjoint (prefixBooks n (T - 1)) (roundBooks n T) := by
    have h := roundBooks_disjoint_prefix (n := n) (t := T - 1) (by omega)
    have hEq : T - 1 + 1 = T := by omega
    rwa [hEq] at h
  have hpreT : prefixBooks n T = prefixBooks n (T - 1) ∪ roundBooks n T := by
    have h := prefixBooks_succ (n := n) (t := T - 1) (by omega)
    have hEq : T - 1 + 1 = T := by omega
    rwa [hEq] at h
  have hδn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * Real.exp (-u_rt) :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hend_prob :
      prodProb (prefixBooks n T) (fun _ => pFn n) (fun S => ¬ endgameGood n T (roundEdges n S T)) ≤
        ((T - 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ 2 * Real.exp (-u_rt)) +
          (n : ℝ) ^ 2 * Real.exp (-u_rt) := by
    let E1 : Finset (Book rParam n) → Prop := fun S₁ => roundInv n (T - 1) (roundEdges n S₁ (T - 1))
    let E2 : Finset (Book rParam n) → Finset (Book rParam n) → Prop := fun S₁ S₂ =>
      endgameGood n T (stepEdges n T (roundEdges n S₁ (T - 1)) S₂)
    have hmono :
        prodProb (prefixBooks n T) (fun _ => pFn n) (fun S => ¬ endgameGood n T (roundEdges n S T)) ≤
        prodProb (prefixBooks n (T - 1) ∪ roundBooks n T) (fun _ => pFn n)
          (fun S => ¬ (E1 (S ∩ prefixBooks n (T - 1)) ∧
            E2 (S ∩ prefixBooks n (T - 1)) (S ∩ roundBooks n T))) := by
      rw [← hpreT]
      apply prodProb_mono (fun _ _ => hp_mem)
      intro S _ hnot ⟨_, h2⟩
      apply hnot
      have hTeq : T = (T - 2) + 2 := by omega
      have hdep : roundEdges n S (T - 1) = roundEdges n (S ∩ prefixBooks n (T - 1)) (T - 1) :=
        roundEdges_depends_on_prefix n (T - 1) (by omega) S
      have hre : roundEdges n S T = stepEdges n T (roundEdges n S (T - 1)) (S ∩ roundBooks n T) := by
        conv_lhs => rw [hTeq]
        simp only [roundEdges]
        have hsub : T - 2 + 1 = T - 1 := by omega
        rw [hsub, ← hTeq]
      rw [hre, hdep]
      exact h2
    have hcond := prodProb_cond_union hdisjT (fun _ _ => hp_mem) E1 E2 hδn2
      (fun S₁ _ hE1 => endgame_round_prob hn hE1)
    linarith [hmono, hcond, hpre_inv]
  have hdisjT1 := roundBooks_disjoint_prefix (n := n) hT1
  have hpreT1 := prefixBooks_succ (n := n) hT1
  have hfin_prob :
      prodProb (prefixBooks n (T + 1)) (fun _ => pFn n)
          (fun S => finalStepEdges n T (roundEdges n S T) (S ∩ roundBooks n (T + 1)) ≠ nonHubEdges n) ≤
        ((T - 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ 2 * Real.exp (-u_rt)) +
          (n : ℝ) ^ 2 * Real.exp (-u_rt) + (n : ℝ) ^ 2 * Real.exp (-u_rt) := by
    let E1 : Finset (Book rParam n) → Prop := fun S₁ => endgameGood n T (roundEdges n S₁ T)
    let E2 : Finset (Book rParam n) → Finset (Book rParam n) → Prop := fun S₁ S₂ =>
      finalStepEdges n T (roundEdges n S₁ T) S₂ = nonHubEdges n
    have hmono :
        prodProb (prefixBooks n (T + 1)) (fun _ => pFn n)
            (fun S => finalStepEdges n T (roundEdges n S T) (S ∩ roundBooks n (T + 1)) ≠ nonHubEdges n) ≤
        prodProb (prefixBooks n T ∪ roundBooks n (T + 1)) (fun _ => pFn n)
          (fun S => ¬ (E1 (S ∩ prefixBooks n T) ∧
            E2 (S ∩ prefixBooks n T) (S ∩ roundBooks n (T + 1)))) := by
      rw [← hpreT1]
      apply prodProb_mono (fun _ _ => hp_mem)
      intro S _ hnot ⟨_, h2⟩
      apply hnot
      dsimp only [E2] at h2
      have hdep := roundEdges_depends_on_prefix n T hT1 S
      rwa [← hdep] at h2
    have hcond := prodProb_cond_union hdisjT1 (fun _ _ => hp_mem) E1 E2 hδn2
      (fun S₁ _ hE1 => final_round_prob hn hE1)
    linarith [hmono, hcond, hend_prob]
  have hfail_univ :
      prodProb (Finset.univ : Finset (Book rParam n)) (fun _ => pFn n) (fun S => ¬ Propagates S) ≤
        1 / 2 := by
    have hmono_prop :
        prodProb (Finset.univ : Finset (Book rParam n)) (fun _ => pFn n) (fun S => ¬ Propagates S) ≤
        prodProb (Finset.univ : Finset (Book rParam n)) (fun _ => pFn n)
          (fun S => finalStepEdges n T (roundEdges n S T) (S ∩ roundBooks n (T + 1)) ≠ nonHubEdges n) := by
      apply prodProb_mono (fun _ _ => hp_mem)
      intro S _ hnot hEq
      exact hnot (propagates_of_finalStepEdges (TStar_add_one_le_choose_two hn) hEq)
    have hrest :
        prodProb (Finset.univ : Finset (Book rParam n)) (fun _ => pFn n)
            (fun S => finalStepEdges n T (roundEdges n S T) (S ∩ roundBooks n (T + 1)) ≠ nonHubEdges n) =
        prodProb (prefixBooks n (T + 1)) (fun _ => pFn n)
            (fun S => finalStepEdges n T (roundEdges n S T) (S ∩ roundBooks n (T + 1)) ≠ nonHubEdges n) := by
      apply prodProb_restrict (subset_univ _)
      intro S _
      have hsubT : prefixBooks n T ⊆ prefixBooks n (T + 1) := by
        rw [hpreT1]; exact subset_union_left
      have hsubR : roundBooks n (T + 1) ⊆ prefixBooks n (T + 1) := by
        rw [hpreT1]; exact subset_union_right
      have hre : roundEdges n (S ∩ prefixBooks n (T + 1)) T = roundEdges n S T := by
        rw [roundEdges_depends_on_prefix n T hT1 (S ∩ prefixBooks n (T + 1)),
          roundEdges_depends_on_prefix n T hT1 S, inter_assoc, inter_eq_right.mpr hsubT]
      have hrb : (S ∩ prefixBooks n (T + 1)) ∩ roundBooks n (T + 1) = S ∩ roundBooks n (T + 1) := by
        rw [inter_assoc, inter_eq_right.mpr hsubR]
      rw [hre, hrb]
    have hT_le_n : (T : ℝ) ≤ (n : ℝ) := by
      have h16 := sixteen_mul_t_le_n hn hT1 le_rfl
      have hle_nat : T ≤ n := by
        have h1 : T ≤ 16 * T * (T + 1) := by
          have : 1 ≤ T + 1 := by omega
          calc
            T ≤ 16 * T := by omega
            _ = 16 * T * 1 := (mul_one _).symm
            _ ≤ 16 * T * (T + 1) := Nat.mul_le_mul_left _ this
        exact h1.trans h16
      exact_mod_cast hle_nat
    have hsum_le :
        ((T - 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ 2 * Real.exp (-u_rt)) +
          (n : ℝ) ^ 2 * Real.exp (-u_rt) + (n : ℝ) ^ 2 * Real.exp (-u_rt) ≤
        4 * (n : ℝ) ^ 3 * Real.exp (-u_rt) := by
      have hTm1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
        rw [Nat.cast_sub hT1, Nat.cast_one]
      rw [hTm1]
      have heq : ((T : ℝ) - 1) * (2 * (n : ℝ) ^ 2 * Real.exp (-u_rt)) +
          (n : ℝ) ^ 2 * Real.exp (-u_rt) + (n : ℝ) ^ 2 * Real.exp (-u_rt) =
          (2 * (T : ℝ)) * ((n : ℝ) ^ 2 * Real.exp (-u_rt)) := by ring
      have hrhs : 4 * (n : ℝ) ^ 3 * Real.exp (-u_rt) =
          (4 * (n : ℝ)) * ((n : ℝ) ^ 2 * Real.exp (-u_rt)) := by ring
      rw [heq, hrhs]
      exact mul_le_mul_of_nonneg_right (by linarith) hδn2
    exact hmono_prop.trans ((hrest.le.trans hfin_prob).trans (hsum_le.trans (tail_bound_le_half hn)))
  have hcompl := prodProb_compl (Finset.univ : Finset (Book rParam n)) (fun _ => pFn n) Propagates
  have huniv := prodProb_univ_const (α := Book rParam n) (pFn n) Propagates
  have hprop_eq : propagationProbability rParam n (pFn n) =
      prodProb (Finset.univ : Finset (Book rParam n)) (fun _ => pFn n) Propagates := by
    rw [huniv]
    unfold propagationProbability
    apply sum_congr rfl
    intro S _
    by_cases h : Propagates S <;> simp [h]
  linarith

theorem not_main : ¬ (type_of% @OMA.S_arxiv_2611_25447.main) := by
  intro hmain
  have h := (hmain rParam four_le_rParam (1 / 2 : ℝ) (by norm_num) pFn pFn_mem_Icc).2
    pFn_le_half_threshold
  have hge : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤ propagationProbability rParam n (pFn n) := by
    rw [Filter.eventually_atTop]
    exact ⟨N0, fun n hn => propagationProbability_ge_half hn⟩
  have hle0 : (1 / 2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds h hge
  norm_num at hle0

end ProbabilisticAnalysis

end
end OMA.Disproof_2611_25447

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_25447.main) :=
  OMA.Disproof_2611_25447.not_main
