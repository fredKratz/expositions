import OMAStatements.S_arxiv_2304_01145

namespace Proof_S_arxiv_2304_01145

open Finset Filter
open OMA.S_arxiv_2304_01145 (Draw unfinishedHistoryCount expectedCoverTime)

lemma card_draw (n r : ℕ) : Fintype.card (Draw n r) = n.choose r := by
  classical
  have e : Draw n r ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard r) :=
    Equiv.subtypeEquivRight fun A => by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

def Adj {n r : ℕ} (A B : Draw n r) : Prop := (A.val \ B.val).card = 1

instance {n r : ℕ} (A B : Draw n r) : Decidable (Adj A B) :=
  inferInstanceAs (Decidable ((A.val \ B.val).card = 1))

lemma adj_symm {n r : ℕ} {A B : Draw n r} : Adj A B ↔ Adj B A := by
  unfold Adj
  rw [Finset.card_sdiff, Finset.card_sdiff, A.property, B.property, inter_comm]

def replace {n r : ℕ} (A : Draw n r) (i j : Fin n)
    (hi : i ∈ A.val) (hj : j ∉ A.val) : Draw n r :=
  ⟨insert j (A.val.erase i), by
    rw [card_insert_of_notMem (fun h => hj (mem_of_mem_erase h)),
      card_erase_of_mem hi, A.property]
    have hc := card_pos.mpr ⟨i, hi⟩
    rw [A.property] at hc
    omega⟩

lemma left_difference {n r : ℕ} (A : Draw n r) {i j : Fin n}
    (hi : i ∈ A.val) (hj : j ∉ A.val) :
    A.val \ (replace A i j hi hj).val = {i} := by
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  ext x
  by_cases h : x = i
  · subst x
    simp [replace, hi, hij]
  · simp [replace, h]
    aesop

lemma right_difference {n r : ℕ} (A : Draw n r) {i j : Fin n}
    (hi : i ∈ A.val) (hj : j ∉ A.val) :
    (replace A i j hi hj).val \ A.val = {j} := by
  ext x
  by_cases h : x = j
  · subst x
    simp [replace, hj]
  · simp [replace, h]

noncomputable def neighborEquiv {n r : ℕ} (A : Draw n r) :
    (↥A.val × ↥(A.valᶜ)) ≃ {B : Draw n r // Adj A B} :=
  Equiv.ofBijective
    (fun (ij : ↥A.val × ↥(A.valᶜ)) =>
      let hj : ij.2.val ∉ A.val := mem_compl.mp ij.2.property
      ⟨replace A ij.1.val ij.2.val ij.1.property hj, by
        simp [Adj, left_difference A ij.1.property hj]⟩) (by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hB := congrArg (fun B : {B : Draw n r // Adj A B} => B.val) h
      change replace A i.val j.val i.property (mem_compl.mp j.property) =
        replace A i'.val j'.val i'.property (mem_compl.mp j'.property) at hB
      have h₁ : ({i.val} : Finset (Fin n)) = {i'.val} := by
        rw [← left_difference A i.property (mem_compl.mp j.property), hB,
          left_difference A i'.property (mem_compl.mp j'.property)]
      have h₂ : ({j.val} : Finset (Fin n)) = {j'.val} := by
        rw [← right_difference A i.property (mem_compl.mp j.property), hB,
          right_difference A i'.property (mem_compl.mp j'.property)]
      exact Prod.ext (Subtype.ext (by simpa using h₁)) (Subtype.ext (by simpa using h₂))
    · rintro ⟨B, hB⟩
      obtain ⟨i, hi⟩ := card_eq_one.mp hB
      obtain ⟨j, hj⟩ := card_eq_one.mp (adj_symm.mp hB)
      have hi' : i ∈ A.val ∧ i ∉ B.val := mem_sdiff.mp (by simp [hi])
      have hj' : j ∈ B.val ∧ j ∉ A.val := mem_sdiff.mp (by simp [hj])
      use (⟨i, hi'.1⟩, ⟨j, mem_compl.mpr hj'.2⟩)
      apply Subtype.ext
      apply Subtype.ext
      change insert j (A.val.erase i) = B.val
      have ih : ∀ x ∈ A.val, x ∉ B.val → x = i := fun x hx hx' =>
        mem_singleton.mp (hi ▸ mem_sdiff.mpr ⟨hx,hx'⟩)
      have jh : ∀ x ∈ B.val, x ∉ A.val → x = j := fun x hx hx' =>
        mem_singleton.mp (hj ▸ mem_sdiff.mpr ⟨hx,hx'⟩)
      ext x
      simp only [mem_insert, mem_erase]
      constructor
      · rintro (rfl | ⟨hx, hx'⟩)
        · exact hj'.1
        · by_contra h
          exact hx (ih x hx' h)
      · intro hx
        by_cases h : x ∈ A.val
        · exact Or.inr ⟨fun he => hi'.2 (he ▸ hx), h⟩
        · exact Or.inl (jh x hx h))

noncomputable def stepWeight {n r : ℕ} (A B : Draw n r) : ℝ :=
  if Adj A B then ((r * (n - r) : ℕ) : ℝ)⁻¹ else 0

lemma stepWeight_nonneg {n r : ℕ} (A B : Draw n r) : 0 ≤ stepWeight A B := by
  unfold stepWeight
  split <;> positivity

lemma stepWeight_symm {n r : ℕ} (A B : Draw n r) : stepWeight A B = stepWeight B A := by
  simp only [stepWeight, adj_symm (A := A) (B := B)]

lemma sum_stepWeight {n r : ℕ} (hr : 0 < r) (hn : r < n) (A : Draw n r) :
    ∑ B, stepWeight A B = 1 := by
  unfold stepWeight
  rw [← sum_filter, sum_subtype _ (fun x => mem_filter_univ x), ←
    Fintype.sum_equiv (neighborEquiv A) _ _ (fun _ => rfl), sum_const,
    card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    card_compl, Fintype.card_fin, A.property, nsmul_eq_mul]
  have hd : 0 < r * (n - r) := Nat.mul_pos hr (Nat.sub_pos_of_lt hn)
  exact mul_inv_cancel₀ (by exact_mod_cast hd.ne')


lemma step_sum_replacements {n r : ℕ} (A : Draw n r) (f : Draw n r → ℝ) :
    (∑ B, stepWeight A B * f B) =
      ((r * (n - r) : ℕ) : ℝ)⁻¹ *
        ∑ i : ↥A.val, ∑ j : ↥(A.valᶜ),
          f (replace A i.val j.val i.property (mem_compl.mp j.property)) := by
  classical
  simp_rw [stepWeight, ite_mul, zero_mul]
  rw [← sum_filter, sum_subtype _ (fun x => mem_filter_univ x)]
  rw [← Fintype.sum_equiv (neighborEquiv A) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rfl

noncomputable def mover {α : Type*} [Fintype α] [DecidableEq α]
    (A B U : Finset α) (hc : A.card = B.card)
    (hA : Disjoint A U) (hB : Disjoint B U) : Equiv.Perm α :=
  let A' : Finset ↥Uᶜ := A.subtype (· ∈ Uᶜ)
  let B' : Finset ↥Uᶜ := B.subtype (· ∈ Uᶜ)
  let e : ↥A' ≃ ↥B' := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, card_subtype, card_subtype]
    have ha : A.filter (· ∈ Uᶜ) = A := filter_eq_self.mpr fun x hx =>
      mem_compl.mpr fun h => disjoint_left.mp hA hx h
    have hb : B.filter (· ∈ Uᶜ) = B := filter_eq_self.mpr fun x hx =>
      mem_compl.mpr fun h => disjoint_left.mp hB hx h
    rwa [ha, hb])
  e.extendSubtype.extendDomain (Equiv.refl ↥Uᶜ)

lemma mover_fixed {α : Type*} [Fintype α] [DecidableEq α]
    {A B U : Finset α} (hc : A.card = B.card)
    (hA : Disjoint A U) (hB : Disjoint B U) (x : α) (hx : x ∈ U) :
    mover A B U hc hA hB x = x := by
  apply Equiv.Perm.extendDomain_apply_not_subtype
  simpa

lemma mover_map {α : Type*} [Fintype α] [DecidableEq α]
    {A B U : Finset α} (hc : A.card = B.card)
    (hA : Disjoint A U) (hB : Disjoint B U) :
    A.map (mover A B U hc hA hB).toEmbedding = B := by
  have h (x : α) (hx : x ∈ A) : mover A B U hc hA hB x ∈ B := by
    have hxc : x ∈ Uᶜ := mem_compl.mpr fun hu => disjoint_left.mp hA hx hu
    unfold mover
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ hxc]
    dsimp
    have HM : (⟨x, hxc⟩ : ↥Uᶜ) ∈ A.subtype (· ∈ Uᶜ) := by simpa
    exact mem_subtype.mp (Equiv.extendSubtype_mem _ (⟨x, hxc⟩ : ↥Uᶜ) HM)
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact h _ hy
  · simpa using hc.ge

def mapDraw {n r : ℕ} (e : Equiv.Perm (Fin n)) : Draw n r ≃ Draw n r :=
  Equiv.subtypeEquiv e.finsetCongr (by intro A; simp)

lemma mapDraw_val {n r : ℕ} (e : Equiv.Perm (Fin n)) (A : Draw n r) :
    (mapDraw e A).val = A.val.map e.toEmbedding := rfl

lemma stepWeight_map {n r : ℕ} (e : Equiv.Perm (Fin n)) (A B : Draw n r) :
    stepWeight (mapDraw e A) (mapDraw e B) = stepWeight A B := by
  simp [stepWeight, Adj, mapDraw_val, ← Finset.map_sdiff]

def avoiding {n r s : ℕ} (C : Finset (Draw n s)) : Finset (Draw n r) :=
  univ.filter fun A => ∀ S ∈ C, ¬ S.val ⊆ A.val

lemma mem_avoiding {n r s : ℕ} {C : Finset (Draw n s)} {A : Draw n r} :
    A ∈ avoiding C ↔ ∀ S ∈ C, ¬ S.val ⊆ A.val := by
  simp [avoiding]

def unionCoupons {n s : ℕ} (C : Finset (Draw n s)) : Finset (Fin n) :=
  C.biUnion Subtype.val

lemma coupon_subset_union {n s : ℕ} {C : Finset (Draw n s)} {S : Draw n s}
    (hS : S ∈ C) : S.val ⊆ unionCoupons C := fun _ h => mem_biUnion.mpr ⟨S, hS, h⟩

lemma avoiding_map {n r s : ℕ} (C : Finset (Draw n s)) (e : Equiv.Perm (Fin n))
    (he : ∀ x ∈ unionCoupons C, e x = x) (A : Draw n r) :
    mapDraw e A ∈ avoiding C ↔ A ∈ avoiding C := by
  rw [mem_avoiding, mem_avoiding]
  apply forall_congr'
  intro S
  apply imp_congr_right
  intro hS
  apply not_congr
  have hs : S.val.map e.toEmbedding = S.val := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      change e x ∈ S.val
      rw [he x (coupon_subset_union hS hx)]
      exact hx
    · simp
  rw [mapDraw_val]
  calc
    S.val ⊆ A.val.map e.toEmbedding ↔
        S.val.map e.toEmbedding ⊆ A.val.map e.toEmbedding := by rw [hs]
    _ ↔ _ := Finset.map_subset_map

lemma zero_level_avoids {n r s : ℕ} {C : Finset (Draw n s)} (hs : 0 < s)
    {A : Draw n r} (hA : Disjoint A.val (unionCoupons C)) :
    A ∈ avoiding C := by
  rw [mem_avoiding]
  intro S hS hsub
  obtain ⟨x, hx⟩ : S.val.Nonempty := card_pos.mp (by simpa only [S.property] using hs)
  exact disjoint_left.mp hA (hsub hx) (coupon_subset_union hS hx)

lemma unionCoupons_card {n s : ℕ} (C : Finset (Draw n s)) :
    (unionCoupons C).card ≤ C.card * s := by
  unfold unionCoupons
  calc
    _ ≤ ∑ S ∈ C, S.val.card := card_biUnion_le
    _ = ∑ _S ∈ C, s := sum_congr rfl (fun S _ => S.property)
    _ = _ := by rw [sum_const]; exact Nat.nsmul_eq_mul _ _


section Kernel

variable {V : Type*} [DecidableEq V]
variable (P : V → V → ℝ) (D : Finset V)

noncomputable def restrictedStep (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ D, P x y * f y

noncomputable def survival (t : ℕ) : V → ℝ :=
  (restrictedStep P D)^[t] (fun _ => 1)

lemma survival_succ (t : ℕ) (x : V) :
    survival P D (t + 1) x = ∑ y ∈ D, P x y * survival P D t y := by
  simp [survival, Function.iterate_succ_apply', restrictedStep]

variable {P D}
variable (hp : ∀ x y, 0 ≤ P x y)
variable {b : ℝ} (hb : 0 ≤ b) (hb₁ : b ≤ 1)
variable (hrow : ∀ x ∈ D, ∑ y ∈ D, P x y ≤ 1)
variable (hstay : ∀ x ∈ D, 1 - b ≤ ∑ y ∈ D, P x y)

include hp hb₁ hrow hstay in
lemma iter_bounds {f : V → ℝ} {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hf : ∀ x ∈ D, m ≤ f x ∧ f x ≤ M) (j : ℕ) {x : V} (hx : x ∈ D) :
    (1 - b) ^ j * m ≤ (restrictedStep P D)^[j] f x ∧
      (restrictedStep P D)^[j] f x ≤ M := by
  induction j generalizing x with
  | zero => simpa using hf x hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change _ ≤ ∑ y ∈ D, P x y * (restrictedStep P D)^[j] f y ∧
      (∑ y ∈ D, P x y * (restrictedStep P D)^[j] f y) ≤ _
    constructor
    · calc
        (1 - b) ^ (j + 1) * m = (1 - b) * ((1 - b) ^ j * m) := by ring
        _ ≤ (∑ y ∈ D, P x y) * ((1 - b) ^ j * m) :=
          mul_le_mul_of_nonneg_right (hstay x hx) (mul_nonneg (pow_nonneg (by linarith) _) hm)
        _ ≤ _ := by
          rw [sum_mul]
          exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ih hy).1 (hp x y)
    · calc
        _ ≤ ∑ y ∈ D, P x y * M :=
          sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ih hy).2 (hp x y)
        _ ≤ M := by
          rw [← sum_mul]
          simpa using mul_le_mul_of_nonneg_right (hrow x hx) hM

variable {level : V → ℕ} {c : ℝ} (hc : 0 ≤ c)
variable (hdrop : ∀ j x, x ∈ D → level x ≤ j + 1 →
  c ≤ ∑ y ∈ D.filter (fun y => level y ≤ j), P x y)

include hp hb₁ hrow hstay hc hdrop in
lemma iter_level_bounds {f : V → ℝ} {m M z : ℝ} (hm : 0 ≤ m)
    (hmz : m ≤ z) (hzM : z ≤ M) (hf : ∀ x ∈ D, m ≤ f x ∧ f x ≤ M)
    (hbase : ∀ x ∈ D, level x = 0 → f x = z)
    (j : ℕ) {x : V} (hx : x ∈ D) (hj : level x ≤ j) :
    (1 - b) ^ j * m + c ^ j * (z - m) ≤ (restrictedStep P D)^[j] f x ∧
      (restrictedStep P D)^[j] f x ≤ M - c ^ j * (M - z) := by
  induction j generalizing x with
  | zero =>
    simp [hbase x hx (Nat.eq_zero_of_le_zero hj)]
  | succ j ih =>
    let G := D.filter (fun y => level y ≤ j)
    let g := (restrictedStep P D)^[j] f
    let l := (1 - b) ^ j * m
    let w := c ^ j * (z - m)
    let u := c ^ j * (M - z)
    have hl : 0 ≤ l := mul_nonneg (pow_nonneg (by linarith) _) hm
    have hw : 0 ≤ w := mul_nonneg (pow_nonneg hc _) (sub_nonneg.mpr hmz)
    have hu : 0 ≤ u := mul_nonneg (pow_nonneg hc _) (sub_nonneg.mpr hzM)
    have hM : 0 ≤ M := by linarith
    have hlow : ∀ y ∈ D, l + (if y ∈ G then w else 0) ≤ g y := by
      intro y hy
      by_cases h : y ∈ G
      · rw [if_pos h]
        exact (ih hy (mem_filter.mp h).2).1
      · simpa only [if_neg h, add_zero] using
          (iter_bounds hp hb₁ hrow hstay hm hM hf j hy).1
    have hupp : ∀ y ∈ D, g y ≤ M - (if y ∈ G then u else 0) := by
      intro y hy
      by_cases h : y ∈ G
      · rw [if_pos h]
        exact (ih hy (mem_filter.mp h).2).2
      · simpa only [if_neg h, sub_zero] using
          (iter_bounds hp hb₁ hrow hstay hm hM hf j hy).2
    have hfilter (v : ℝ) :
        (∑ y ∈ D, P x y * (if y ∈ G then v else 0)) = (∑ y ∈ G, P x y) * v := by
      rw [sum_mul, sum_filter]
      apply sum_congr rfl
      intro y hy
      simp only [G, mem_filter, hy, true_and]
      split <;> simp_all
    rw [Function.iterate_succ_apply']
    change _ ≤ (∑ y ∈ D, P x y * g y) ∧ (∑ y ∈ D, P x y * g y) ≤ _
    constructor
    · calc
        _ = (1 - b) * l + c * w := by dsimp [l, w]; ring
        _ ≤ (∑ y ∈ D, P x y) * l + (∑ y ∈ G, P x y) * w :=
          add_le_add (mul_le_mul_of_nonneg_right (hstay x hx) hl)
            (mul_le_mul_of_nonneg_right (hdrop j x hx hj) hw)
        _ = ∑ y ∈ D, P x y * (l + (if y ∈ G then w else 0)) := by
          simp_rw [mul_add, sum_add_distrib, hfilter, ← sum_mul]
        _ ≤ _ := sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hlow y hy) (hp x y)
    · calc
        _ ≤ ∑ y ∈ D, P x y * (M - (if y ∈ G then u else 0)) :=
          sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hupp y hy) (hp x y)
        _ = (∑ y ∈ D, P x y) * M - (∑ y ∈ G, P x y) * u := by
          simp_rw [mul_sub, sum_sub_distrib, hfilter, ← sum_mul]
        _ ≤ M - c * u := by
          apply sub_le_sub _ (mul_le_mul_of_nonneg_right (hdrop j x hx hj) hu)
          simpa using mul_le_mul_of_nonneg_right (hrow x hx) hM
        _ = _ := by dsimp [u]; ring

lemma bernoulli_sub {b : ℝ} (_hb : 0 ≤ b) (hb₁ : b ≤ 1) (j : ℕ) :
    1 - (j : ℝ) * b ≤ (1 - b) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ]
    calc
      _ ≤ (1 - (j : ℝ) * b) * (1 - b) := by
        have h : 0 ≤ (j : ℝ) * b ^ 2 := by positivity
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hb₁)

include hp hb hb₁ hrow hstay hc hdrop in
lemma survival_spread (L : ℕ) (hL : 0 < L) (hlev : ∀ x ∈ D, level x ≤ L)
    (hD : ∃ x ∈ D, level x = 0)
    (hbase : ∀ t x y, x ∈ D → y ∈ D → level x = 0 → level y = 0 →
      survival P D t x = survival P D t y)
    (hc₁ : c ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : (1 + δ) * ((L : ℝ) * b) ≤ c ^ L * δ) :
    ∀ t x y, x ∈ D → y ∈ D → survival P D t x ≤ (1 + δ) * survival P D t y := by
  classical
  have hbL : 0 ≤ (L : ℝ) * b := by positivity
  have hcL : c ^ L ≤ 1 := pow_le_one₀ hc hc₁
  have hone : 0 ≤ 1 + δ := by linarith
  have hsmall' : (1 + δ) * ((L : ℝ) * b) ≤ δ :=
    hsmall.trans (by simpa using mul_le_mul_of_nonneg_right hcL hδ)
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x y hx hy
    by_cases ht : t < L
    · have hxy (z : V) (hz : z ∈ D) :
          (1 - b) ^ t ≤ survival P D t z ∧ survival P D t z ≤ 1 := by
        simpa [survival] using iter_bounds hp hb₁ hrow hstay
          (f := fun _ => 1) (m := 1) (M := 1) (by norm_num) (by norm_num) (by simp) t hz
      have hbt : (t : ℝ) * b ≤ (L : ℝ) * b :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le) hb
      have h := (sub_le_sub_left hbt 1).trans (bernoulli_sub hb hb₁ t)
      calc
        _ ≤ 1 := (hxy x hx).2
        _ ≤ (1 + δ) * (1 - (L : ℝ) * b) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (hxy y hy).1) hone
    · have hLt : L ≤ t := by omega
      let k := t - L
      have hk : k < t := by dsimp [k]; omega
      have htk : t = L + k := by dsimp [k]; omega
      let f := survival P D k
      have hne : D.Nonempty := ⟨x, hx⟩
      let m := D.inf' hne f
      let M := D.sup' hne f
      obtain ⟨i, hi, him⟩ := exists_mem_eq_inf' hne f
      obtain ⟨j, hj, hjM⟩ := exists_mem_eq_sup' hne f
      have hm : 0 ≤ m := by
        dsimp [m]
        rw [him]
        have h := (iter_bounds hp hb₁ hrow hstay (f := fun _ => 1) (m := 1) (M := 1)
          (by norm_num) (by norm_num) (by simp) k hi).1
        exact (mul_nonneg (pow_nonneg (sub_nonneg.mpr hb₁) _) zero_le_one).trans h
      have hMm : M ≤ (1 + δ) * m := by
        dsimp [m, M]
        rw [him, hjM]
        exact ih k hk j i hj hi
      have hf z (hz : z ∈ D) : m ≤ f z ∧ f z ≤ M :=
        ⟨inf'_le _ hz, le_sup' _ hz⟩
      obtain ⟨p, hpD, hp0⟩ := hD
      let z := f p
      have hmx := (hf p hpD).1
      have hxM := (hf p hpD).2
      have hbnd (v : V) (hv : v ∈ D) :=
        iter_level_bounds hp hb₁ hrow hstay hc hdrop hm hmx hxM hf
          (fun w hw h0 => hbase k w p hw hpD h0 hp0) L hv (hlev v hv)
      have hfx (v : V) :
          survival P D t v = (restrictedStep P D)^[L] f v := by
        rw [htk]
        simp [survival, Function.iterate_add_apply, f]
      rw [hfx x, hfx y]
      have hbern := bernoulli_sub hb hb₁ L
      have hlow :
          (1 - (L : ℝ) * b) * m + c ^ L * (z - m) ≤
            (restrictedStep P D)^[L] f y :=
        (add_le_add_left (mul_le_mul_of_nonneg_right hbern hm) _).trans (hbnd y hy).1
      have hterm : (1 - c ^ L) * M ≤ (1 - c ^ L) * ((1 + δ) * m) :=
        mul_le_mul_of_nonneg_left hMm (sub_nonneg.mpr hcL)
      have hzterm : 0 ≤ δ * (c ^ L * (z - m)) :=
        mul_nonneg hδ (mul_nonneg (pow_nonneg hc _) (sub_nonneg.mpr hmx))
      have herr := mul_le_mul_of_nonneg_right hsmall hm
      calc
        (restrictedStep P D)^[L] f x ≤ M - c ^ L * (M - z) := (hbnd x hx).2
        _ ≤ (1 + δ) * ((1 - (L : ℝ) * b) * m + c ^ L * (z - m)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow hone

end Kernel

section Stationary

variable {V : Type*} [DecidableEq V] {P : V → V → ℝ} {D : Finset V}

lemma survival_nonneg (hp : ∀ x y, 0 ≤ P x y) (t : ℕ) (x : V) :
    0 ≤ survival P D t x := by
  induction t generalizing x with
  | zero => simp [survival]
  | succ t ih =>
    rw [survival_succ]
    exact sum_nonneg fun y _ => mul_nonneg (hp x y) (ih y)

lemma survival_sum_bounds
    (hp : ∀ x y, 0 ≤ P x y) (hsym : ∀ x y, P x y = P y x)
    (hrow : ∀ x ∈ D, ∑ y ∈ D, P x y ≤ 1) (hD : D.Nonempty)
    {δ l u : ℝ} (hδ : 0 ≤ δ) (hl : l ≤ 1) (hu : u ≤ 1)
    (hspread : ∀ t x y, x ∈ D → y ∈ D →
      survival P D t x ≤ (1 + δ) * survival P D t y)
    (hlo : l * (1 + δ) * (D.card : ℝ) ≤ ∑ x ∈ D, (1 - ∑ y ∈ D, P x y))
    (hhi : (∑ x ∈ D, (1 - ∑ y ∈ D, P x y)) * (1 + δ) ≤ u * (D.card : ℝ))
    (t : ℕ) :
    (D.card : ℝ) * (1 - u) ^ t ≤ (∑ x ∈ D, survival P D t x) ∧
    (∑ x ∈ D, survival P D t x) ≤ (D.card : ℝ) * (1 - l) ^ t := by
  induction t with
  | zero => simp [survival]
  | succ t ih =>
    let q x := 1 - ∑ y ∈ D, P x y
    let S := ∑ x ∈ D, survival P D t x
    let E := ∑ x ∈ D, q x
    let X := ∑ x ∈ D, q x * survival P D t x
    let d := (D.card : ℝ)
    have hd : 0 < d := by dsimp [d]; exact_mod_cast hD.card_pos
    have hδp : 0 < 1 + δ := by linarith
    have hq (x) (hx : x ∈ D) : 0 ≤ q x := sub_nonneg.mpr (hrow x hx)
    have hS : 0 ≤ S := sum_nonneg fun x _ => survival_nonneg hp t x
    have hchange : (∑ x ∈ D, survival P D (t + 1) x) = S - X := by
      simp_rw [survival_succ]
      rw [sum_comm]
      have hs (x y : V) : P y x * survival P D t x =
          P x y * survival P D t x := by rw [hsym y x]
      simp_rw [hs, ← sum_mul]
      dsimp [S, X, q]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    have each (x) (hx : x ∈ D) :
        S ≤ (1 + δ) * d * survival P D t x ∧
          d * survival P D t x ≤ (1 + δ) * S := by
      constructor
      · calc
          S ≤ ∑ y ∈ D, ((1 + δ) * survival P D t x) :=
            sum_le_sum fun y hy => hspread t y x hy hx
          _ = _ := by simp [sum_const, nsmul_eq_mul, d] <;> ring
      · calc
          d * survival P D t x = ∑ y ∈ D, survival P D t x := by
            simp [sum_const, nsmul_eq_mul, d]
          _ ≤ ∑ y ∈ D, (1 + δ) * survival P D t y :=
            sum_le_sum fun y hy => hspread t x y hx hy
          _ = _ := by rw [mul_sum]
    have hlo' : S * E ≤ (1 + δ) * d * X := by
      calc
        S * E = ∑ x ∈ D, q x * S := by change _ * (∑ x ∈ D, q x) = _; rw [mul_comm S, sum_mul]
        _ ≤ ∑ x ∈ D, q x * ((1 + δ) * d * survival P D t x) :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (each x hx).1 (hq x hx)
        _ = _ := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    have hhi' : d * X ≤ (1 + δ) * E * S := by
      calc
        d * X = ∑ x ∈ D, q x * (d * survival P D t x) := by
          dsimp [X]; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
        _ ≤ ∑ x ∈ D, q x * ((1 + δ) * S) :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (each x hx).2 (hq x hx)
        _ = _ := by rw [← sum_mul]; ring
    have hlX : l * S ≤ X := by
      apply le_of_mul_le_mul_left _ (mul_pos hδp hd)
      calc
        _ = S * (l * (1 + δ) * d) := by ring
        _ ≤ S * E := mul_le_mul_of_nonneg_left hlo hS
        _ ≤ _ := hlo'
    have hXu : X ≤ u * S := by
      apply le_of_mul_le_mul_left _ hd
      calc
        _ ≤ (1 + δ) * E * S := hhi'
        _ = (E * (1 + δ)) * S := by ring
        _ ≤ (u * d) * S := mul_le_mul_of_nonneg_right hhi hS
        _ = _ := by ring
    rw [hchange]
    constructor
    · calc
        _ = (1 - u) * ((D.card : ℝ) * (1 - u) ^ t) := by ring
        _ ≤ (1 - u) * S := mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr hu)
        _ ≤ _ := by linarith
    · calc
        _ ≤ (1 - l) * S := by linarith
        _ ≤ (1 - l) * ((D.card : ℝ) * (1 - l) ^ t) :=
          mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hl)
        _ = _ := by ring

end Stationary

section Histories

variable {n r : ℕ}

def validWalk {t : ℕ} (h : Fin t → Draw n r) : Prop :=
  ∀ i j : Fin t, j.val = i.val + 1 → Adj (h i) (h j)

instance {t : ℕ} (h : Fin t → Draw n r) : Decidable (validWalk h) := by
  unfold validWalk
  infer_instance

abbrev Walk (D : Finset (Draw n r)) (t : ℕ) :=
  {h : Fin (t + 1) → Draw n r // validWalk h ∧ ∀ i, h i ∈ D}

abbrev From (D : Finset (Draw n r)) (t : ℕ) (x : Draw n r) :=
  {h : Walk D t // h.val 0 = x}

lemma validWalk_cons {t : ℕ} (x : Draw n r) (h : Fin (t + 1) → Draw n r) :
    validWalk (Fin.cons x h) ↔ Adj x (h 0) ∧ validWalk h := by
  constructor
  · intro H
    constructor
    · simpa using H 0 (Fin.succ 0) (by simp)
    · intro i j hij
      have hij' : (j.succ : Fin (t+2)).val = i.succ.val + 1 := by
        simp only [Fin.val_succ]
        omega
      exact H i.succ j.succ hij'
  · rintro ⟨hx, hh⟩ i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hij
      have hval : j.val = 1 := by simpa using hij
      have hJ : j = Fin.succ 0 := Fin.ext hval
      simpa [hJ] using hx
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        have : (0 : ℕ) = i.val + 1 + 1 := hij
        omega
      · intro hij
        have hhij : j.val = i.val + 1 := by
          change j.val + 1 = (i.val + 1) + 1 at hij
          omega
        simpa using hh i j hhij

lemma validWalk_one (h : Fin 1 → Draw n r) : validWalk h := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  omega

def fromSuccEquiv (D : Finset (Draw n r)) (t : ℕ) (x : Draw n r) (hx : x ∈ D) :
    From D (t + 1) x ≃ {h : Walk D t // Adj x (h.val 0)} where
  toFun p :=
    let h : Fin (t + 1) → Draw n r := Fin.tail p.val.val
    have heq : Fin.cons x h = p.val.val := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact p.property.symm
      · rfl
    have hv := validWalk_cons x h |>.mp (heq.symm ▸ p.val.property.1)
    ⟨⟨h, hv.2, fun i => p.val.property.2 i.succ⟩, hv.1⟩
  invFun q := ⟨⟨Fin.cons x q.val.val,
      (validWalk_cons x q.val.val).mpr ⟨q.property, q.val.property.1⟩,
      fun i => Fin.cases hx (fun j => q.val.property.2 j) i⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change Fin.cons x (Fin.tail p.val.val) = p.val.val
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact p.property.symm
    · rfl
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

noncomputable def fromOneEquiv (D : Finset (Draw n r)) (x : Draw n r) (hx : x ∈ D) :
    From D 0 x ≃ Unit := by
  letI : Unique (From D 0 x) := {
    default := ⟨⟨fun _ => x, validWalk_one _, fun _ => hx⟩, rfl⟩
    uniq p := by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have h : i = 0 := by
        apply Fin.ext
        have hi := i.isLt
        change i.val = 0
        omega
      simpa [h] using p.property }
  exact Equiv.ofUnique _ _

lemma card_walk_filter (D : Finset (Draw n r)) (t : ℕ)
    (p : Draw n r → Prop) [DecidablePred p] :
    Fintype.card {h : Walk D t // p (h.val 0)} =
      ∑ x ∈ D, if p x then Fintype.card (From D t x) else 0 := by
  classical
  rw [Fintype.card_subtype]
  have he := sum_card_fiberwise_eq_card_filter
    (univ.filter fun h : Walk D t => p (h.val 0)) D (fun h => h.val 0)
  have heq : (univ.filter fun h : Walk D t => p (h.val 0)).filter
      (fun h => h.val 0 ∈ D) = univ.filter (fun h : Walk D t => p (h.val 0)) :=
    filter_eq_self.mpr (fun h _ => h.property.2 0)
  rw [heq] at he
  rw [← he]
  apply sum_congr rfl
  intro x hx
  by_cases hp : p x
  · rw [if_pos hp, Fintype.card_subtype, filter_filter]
    congr 1
    ext h
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩
  · rw [if_neg hp]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh
    exact hp (hh.2 ▸ hh.1)

lemma card_walk (D : Finset (Draw n r)) (t : ℕ) :
    Fintype.card (Walk D t) = ∑ x ∈ D, Fintype.card (From D t x) := by
  let e : {h : Walk D t // True} ≃ Walk D t := Equiv.subtypeUnivEquiv (fun _ => trivial)
  rw [← Fintype.card_congr e]
  simpa using card_walk_filter D t (fun _ => True)

lemma card_from_normalized (hr : 0 < r) (hn : r < n)
    (D : Finset (Draw n r)) (t : ℕ) (x : Draw n r) (hx : x ∈ D) :
    (Fintype.card (From D t x) : ℝ) / ((r * (n - r) : ℕ) : ℝ) ^ t =
      survival stepWeight D t x := by
  let d := ((r * (n - r) : ℕ) : ℝ)
  change (Fintype.card (From D t x) : ℝ) / d ^ t = _
  induction t generalizing x with
  | zero =>
    rw [Fintype.card_congr (fromOneEquiv D x hx)]
    simp [survival]
  | succ t ih =>
    rw [Fintype.card_congr (fromSuccEquiv D t x hx), card_walk_filter,
      Nat.cast_sum, sum_div, survival_succ]
    apply sum_congr rfl
    intro y hy
    by_cases h : Adj x y
    · rw [if_pos h, ← ih y hy]
      simp only [stepWeight, if_pos h]
      change _ / d ^ (t + 1) = d⁻¹ * (_ / d ^ t)
      rw [pow_succ, div_mul_eq_div_div, div_eq_mul_inv (_ / d ^ t), mul_comm]
    · simp [h, stepWeight]

lemma card_walk_normalized (hr : 0 < r) (hn : r < n)
    (D : Finset (Draw n r)) (t : ℕ) :
    (Fintype.card (Walk D t) : ℝ) /
        ((n.choose r : ℝ) * ((r * (n - r) : ℕ) : ℝ) ^ t) =
      (∑ x ∈ D, survival stepWeight D t x) / (n.choose r : ℝ) := by
  rw [card_walk, Nat.cast_sum, mul_comm, ← div_div, sum_div]
  congr 1
  exact sum_congr rfl fun x hx => card_from_normalized hr hn D t x hx

lemma total_walk_normalized (hr : 0 < r) (hn : r < n) (t : ℕ) :
    (Fintype.card (Walk (univ : Finset (Draw n r)) t) : ℝ) /
        ((n.choose r : ℝ) * ((r * (n - r) : ℕ) : ℝ) ^ t) = 1 := by
  have h (t : ℕ) (x : Draw n r) :
      survival stepWeight (univ : Finset (Draw n r)) t x = 1 := by
    induction t generalizing x with
    | zero => simp [survival]
    | succ t ih => simpa [survival_succ, ih] using sum_stepWeight hr hn x
  rw [card_walk_normalized hr hn]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_one, card_draw]
  exact div_self (by exact_mod_cast (Nat.choose_pos hn.le).ne')

end Histories

lemma sum_as_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (D : Finset V) (f : V → ℝ) :
    (∑ x ∈ D, f x) = ∑ x, if x ∈ D then f x else 0 := by
  rw [← sum_filter]
  congr 1
  ext x
  simp

section Model

variable {n r s : ℕ}
noncomputable section

lemma step_event (A : Draw n r) (D : Finset (Draw n r)) :
    (∑ B ∈ D, stepWeight A B) =
      ((r * (n - r) : ℕ) : ℝ)⁻¹ *
        ∑ i : ↥A.val, ∑ j : ↥(A.valᶜ),
          if replace A i.val j.val i.property (mem_compl.mp j.property) ∈ D then 1 else 0 := by
  rw [sum_as_indicator D]
  simpa only [mul_ite, mul_one, mul_zero] using
    step_sum_replacements A (fun B => if B ∈ D then 1 else 0)

def containsCoupon (r : ℕ) (S : Finset (Fin n)) : Finset (Draw n r) :=
  univ.filter (fun B => S ⊆ B.val)

@[simp] lemma mem_containsCoupon {S : Finset (Fin n)} {B : Draw n r} :
    B ∈ containsCoupon r S ↔ S ⊆ B.val := by
  simp [containsCoupon]

lemma step_hits_bound (hr : 0 < r) (hn : r < n)
    (A : Draw n r) (S : Finset (Fin n)) (hS : ¬ S ⊆ A.val) :
    (∑ B ∈ containsCoupon r S, stepWeight A B) ≤ ((n - r : ℕ) : ℝ)⁻¹ := by
  classical
  obtain ⟨x, hxS, hxA⟩ : ∃ x ∈ S, x ∉ A.val := by
    by_contra h
    apply hS
    intro x hx
    by_contra hn
    exact h ⟨x, hx, hn⟩
  let x' : ↥(A.valᶜ) := ⟨x, mem_compl.mpr hxA⟩
  have hterm (i : ↥A.val) (j : ↥(A.valᶜ)) :
      (if replace A i.val j.val i.property (mem_compl.mp j.property) ∈
        containsCoupon r S then (1 : ℝ) else 0) ≤ if j = x' then 1 else 0 := by
    split_ifs with h h'
    · exact le_rfl
    · exfalso
      apply h'
      apply Subtype.ext
      have hh := mem_containsCoupon.mp h hxS
      rcases mem_insert.mp hh with hc | hc
      · exact hc.symm
      · exact (hxA (mem_of_mem_erase hc)).elim
    · norm_num
    · exact le_rfl
  rw [step_event]
  calc
    _ ≤ ((r * (n - r) : ℕ) : ℝ)⁻¹ *
        ∑ i : ↥A.val, ∑ j : ↥(A.valᶜ), if j = x' then (1 : ℝ) else 0 := by
      gcongr with i _ j _
      exact hterm i j
    _ = _ := by
      simp [Fintype.card_coe, A.property, Nat.cast_mul]
      have hrr : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp

lemma step_leaves_exact (hr : 0 < r) (hn : r < n)
    (A : Draw n r) (S : Finset (Fin n)) (hS : S ⊆ A.val) :
    (∑ B ∈ (containsCoupon r S)ᶜ, stepWeight A B) = (S.card : ℝ) / r := by
  classical
  rw [step_event]
  have hiff (i : ↥A.val) (j : ↥(A.valᶜ)) :
      replace A i.val j.val i.property (mem_compl.mp j.property) ∈
        (containsCoupon r S)ᶜ ↔ i.val ∈ S := by
    rw [mem_compl, mem_containsCoupon]
    constructor
    · intro h
      by_contra hi
      apply h
      intro x hx
      exact mem_insert_of_mem (mem_erase.mpr ⟨by
        rintro rfl
        exact hi hx, hS hx⟩)
    · intro hi h
      have hj : j.val ∉ A.val := mem_compl.mp j.property
      rcases mem_insert.mp (h hi) with he | hmem
      · exact hj (he ▸ i.property)
      · exact (mem_erase.mp hmem).1 rfl
  simp_rw [hiff]
  have hcount : (∑ i : ↥A.val, if i.val ∈ S then (1 : ℝ) else 0) = S.card := by
    rw [← sum_subtype A.val (p := fun x => x ∈ A.val)
      (fun _ => Iff.rfl) (fun x => if x ∈ S then (1 : ℝ) else 0), ← sum_filter]
    have h : A.val.filter (· ∈ S) = S := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hS h,h⟩⟩
    simp [h]
  have hnn : ((n - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
  simp only [sum_const, card_univ, Fintype.card_coe, card_compl,
    Fintype.card_fin, A.property, nsmul_eq_mul, ← mul_sum, hcount]
  push_cast
  field_simp

lemma step_compl (hr : 0 < r) (hn : r < n) (A : Draw n r)
    (D : Finset (Draw n r)) :
    (∑ B ∈ Dᶜ, stepWeight A B) = 1 - ∑ B ∈ D, stepWeight A B := by
  rw [← sum_stepWeight hr hn A, ← sum_add_sum_compl D (stepWeight A)]
  ring

lemma step_row_le (hr : 0 < r) (hn : r < n) (A : Draw n r)
    (D : Finset (Draw n r)) :
    (∑ B ∈ D, stepWeight A B) ≤ 1 := by
  rw [← sum_stepWeight hr hn A]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => stepWeight_nonneg A x

lemma step_avoids (hr : 0 < r) (hn : r < n) (C : Finset (Draw n s))
    (A : Draw n r) (hA : A ∈ avoiding C) :
    1 - (C.card : ℝ) / ((n - r : ℕ) : ℝ) ≤ ∑ B ∈ avoiding C, stepWeight A B := by
  classical
  have hle : (∑ B ∈ (avoiding C)ᶜ, stepWeight A B) ≤
      ∑ S ∈ C, ∑ B ∈ containsCoupon r S.val, stepWeight A B := by
    rw [sum_as_indicator (avoiding C)ᶜ]
    simp_rw [sum_as_indicator (containsCoupon r _)]
    rw [sum_comm]
    apply sum_le_sum
    intro B _
    split_ifs with hB
    · have h : ∃ S ∈ C, S.val ⊆ B.val := by
        simpa [mem_compl, mem_avoiding, not_forall, Classical.not_imp] using hB
      obtain ⟨S, hS, hsub⟩ := h
      refine le_trans ?_ (single_le_sum
        (fun S _ => by split <;> first | exact stepWeight_nonneg A B | exact le_rfl) hS)
      simp [hsub]
    · exact sum_nonneg fun S _ => by split <;> first | exact stepWeight_nonneg A B | rfl
  have hle' := hle.trans (sum_le_sum (fun S hS =>
    step_hits_bound hr hn A S.val (mem_avoiding.mp hA S hS)))
  rw [step_compl hr hn, sum_const, nsmul_eq_mul] at hle'
  simpa [div_eq_mul_inv] using (by linarith :
    1 - (C.card : ℝ) * ((n - r : ℕ) : ℝ)⁻¹ ≤ ∑ B ∈ avoiding C, stepWeight A B)

def level (C : Finset (Draw n s)) (A : Draw n r) : ℕ :=
  (A.val ∩ unionCoupons C).card

lemma level_le (C : Finset (Draw n s)) (A : Draw n r) : level C A ≤ r := by
  unfold level
  exact (card_le_card inter_subset_left).trans (le_of_eq A.property)

lemma level_disjoint (C : Finset (Draw n s)) (A : Draw n r) :
    level C A = 0 ↔ Disjoint A.val (unionCoupons C) := by
  rw [level, card_eq_zero, disjoint_iff_inter_eq_empty]

lemma empty_level_exists (hs : 0 < s) (C : Finset (Draw n s))
    (hn : r + (unionCoupons C).card ≤ n) :
    ∃ A ∈ (avoiding C : Finset (Draw n r)), level C A = 0 := by
  have hc : r ≤ (unionCoupons C)ᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  have hp : 0 < #((unionCoupons C)ᶜ.powersetCard r) := by
    rw [card_powersetCard]
    exact Nat.choose_pos hc
  obtain ⟨A, hA⟩ := card_pos.mp hp
  obtain ⟨hA, ha⟩ := mem_powersetCard.mp hA
  have hd : Disjoint A (unionCoupons C) := disjoint_left.mpr fun x hx hx' =>
    mem_compl.mp (hA hx) hx'
  exact ⟨⟨A, ha⟩, zero_level_avoids hs hd, (level_disjoint _ _).mpr hd⟩

set_option maxHeartbeats 800000 in
lemma step_drop (hr : 0 < r) (hn : r < n) (C : Finset (Draw n s))
    (hsize : 2 * (unionCoupons C).card ≤ n - r)
    (j : ℕ) (A : Draw n r) (hA : A ∈ avoiding C) (hj : level C A ≤ j + 1) :
    (2 * (r : ℝ))⁻¹ ≤
      ∑ B ∈ (avoiding C).filter (fun B => level C B ≤ j), stepWeight A B := by
  classical
  let U := unionCoupons C
  obtain ⟨i, hi⟩ : ∃ i : ↥A.val, level C A ≠ 0 → i.val ∈ U := by
    by_cases h : level C A = 0
    · have hh : 0 < A.val.card := by rw [A.property]; exact hr
      obtain ⟨i, hi⟩ := card_pos.mp hh
      exact ⟨⟨i, hi⟩, fun h' => (h' h).elim⟩
    · obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact ⟨⟨i, (mem_inter.mp hi).1⟩, fun _ => (mem_inter.mp hi).2⟩
  let G := (avoiding C : Finset (Draw n r)).filter (fun B => level C B ≤ j)
  have good (z : ↥(A.valᶜ)) (hz : z.val ∉ U) :
      replace A i.val z.val i.property (mem_compl.mp z.property) ∈ G := by
    let B := replace A i.val z.val i.property (mem_compl.mp z.property)
    have he : B.val ∩ U = (A.val ∩ U).erase i.val := by
      ext x
      simp only [B, replace, mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hne, ha⟩, hu⟩
        · exact (hz hu).elim
        · exact ⟨hne, ha, hu⟩
      · rintro ⟨hne, ha, hu⟩
        exact ⟨Or.inr ⟨hne, ha⟩, hu⟩
    apply mem_filter.mpr
    constructor
    · rw [mem_avoiding]
      intro S hS hs'
      apply mem_avoiding.mp hA S hS
      intro x hx
      have hxu := coupon_subset_union hS hx
      exact (mem_inter.mp (mem_of_mem_erase (he ▸ mem_inter.mpr ⟨hs' hx, hxu⟩))).1
    · change #(B.val ∩ U) ≤ j
      rw [he]
      by_cases hz' : level C A = 0
      · exact (card_erase_le).trans (by change level C A ≤ j; omega)
      · rw [card_erase_of_mem (mem_inter.mpr ⟨i.property, hi hz'⟩)]
        change level C A - 1 ≤ j
        omega
  have hsum :
      (∑ z : ↥(A.valᶜ), if z.val ∉ U then (1 : ℝ) else 0) =
        (((A.val ∪ U)ᶜ).card : ℝ) := by
    rw [← sum_subtype A.valᶜ (p := fun x => x ∈ A.valᶜ)
      (fun _ => Iff.rfl) (fun x => if x ∉ U then (1 : ℝ) else 0), ← sum_filter]
    have h : (A.valᶜ).filter (· ∉ U) = (A.val ∪ U)ᶜ := by
      ext x
      simp [not_or]
    simp [h]
  have hhalf : (n - r : ℕ) ≤ 2 * ((A.val ∪ U)ᶜ).card := by
    have hc := card_union_le (s := A.val) (t := U)
    rw [A.property] at hc
    change 2 * U.card ≤ n - r at hsize
    have hcn : (A.val ∪ U).card ≤ n := by
      simpa using card_le_univ (A.val ∪ U)
    rw [card_compl, Fintype.card_fin]
    omega
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hnn : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hn
  change _ ≤ ∑ B ∈ G, stepWeight A B
  rw [step_event]
  calc
    _ ≤ ((r * (n - r) : ℕ) : ℝ)⁻¹ * (((A.val ∪ U)ᶜ).card : ℝ) := by
      push_cast
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ (mul_pos hrr hnn)).mpr
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * (r : ℝ))]
      have hh : ((n - r : ℕ) : ℝ) ≤ 2 * (((A.val ∪ U)ᶜ).card : ℝ) := by
        exact_mod_cast hhalf
      nlinarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
      rw [← hsum]
      let w (k : ↥A.val) (z : ↥(A.valᶜ)) : ℝ :=
        if replace A k.val z.val k.property (mem_compl.mp z.property) ∈ G then 1 else 0
      change _ ≤ ∑ k, ∑ z, w k z
      calc
        _ ≤ ∑ z, w i z := by
          apply sum_le_sum
          intro z _
          dsimp [w]
          by_cases h₁ : z.val ∈ U
          · simp only [h₁, not_true_eq_false, if_false]
            split <;> norm_num
          · simp [h₁, good z h₁]
        _ ≤ _ := Finset.single_le_sum (f := fun k => ∑ z, w k z)
          (fun k _ => sum_nonneg fun z _ => by dsimp [w]; split <;> norm_num) (mem_univ i)

end
end Model

section Flux

variable {n r s : ℕ}
noncomputable section

lemma survival_map (C : Finset (Draw n s)) (e : Equiv.Perm (Fin n))
    (he : ∀ x ∈ unionCoupons C, e x = x) (t : ℕ) (A : Draw n r) :
    survival stepWeight (avoiding C) t (mapDraw e A) =
      survival stepWeight (avoiding C) t A := by
  classical
  let D : Finset (Draw n r) := avoiding C
  let E := (mapDraw (r := r) e)
  have heD : ∀ x, E x ∈ D ↔ x ∈ D := avoiding_map C e he
  have hD : D.map E.toEmbedding = D := by
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_map.mp h
      exact (heD y).mpr hy
    · intro h
      exact mem_map.mpr ⟨E.symm x, (heD _).mp (by simpa using h), E.apply_symm_apply x⟩
  change survival stepWeight D t (E A) = survival stepWeight D t A
  induction t generalizing A with
  | zero => rfl
  | succ t ih =>
    simp only [survival_succ]
    calc
      _ = ∑ B ∈ D.map E.toEmbedding, stepWeight (E A) B * survival stepWeight D t B := by
        rw [hD]
      _ = _ := by
        rw [sum_map]
        exact sum_congr rfl fun B _ => by
          change stepWeight (mapDraw e A) (mapDraw e B) *
            survival stepWeight D t (mapDraw e B) = _
          rw [stepWeight_map, ih]

lemma draw_spread (hr : 0 < r) (hs : 0 < s) (hn : r < n)
    (C : Finset (Draw n s)) (hsize : 2 * (unionCoupons C).card ≤ n - r)
    (δ : ℝ) (hδ : 0 ≤ δ) (hb : (C.card : ℝ) / ((n - r : ℕ) : ℝ) ≤ 1)
    (hδb : (1 + δ) * ((r : ℝ) * ((C.card : ℝ) / ((n - r : ℕ) : ℝ))) ≤
      (2 * (r : ℝ))⁻¹ ^ r * δ) :
    ∀ (t : ℕ) (A B : Draw n r), A ∈ avoiding C → B ∈ avoiding C →
      survival stepWeight (avoiding C) t A ≤ (1 + δ) * survival stepWeight (avoiding C) t B := by
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hc : (2 * (r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hC := empty_level_exists (r := r) hs C (by omega)
  refine survival_spread (P := stepWeight) (D := avoiding C) stepWeight_nonneg
    (by positivity) hb (fun x _ => step_row_le hr hn x _) (step_avoids hr hn C)
    (level := level C) (by positivity) (step_drop hr hn C hsize) r hr
    (fun x _ => level_le C x) hC ?_ hc δ hδ hδb
  intro t A B _ _ hA hB
  have hAd := (level_disjoint C A).mp hA
  have hBd := (level_disjoint C B).mp hB
  have hcard : A.val.card = B.val.card := A.property.trans B.property.symm
  let e := mover A.val B.val (unionCoupons C) hcard hAd hBd
  have hmap : mapDraw e A = B := Subtype.ext (mover_map hcard hAd hBd)
  rw [← hmap]
  exact (survival_map C e (mover_fixed hcard hAd hBd) t A).symm

lemma contains_card {S : Finset (Fin n)} (hr : S.card ≤ r) :
    (containsCoupon r S).card = (n - S.card).choose (r - S.card) := by
  classical
  let U : Finset (Fin n) := univ
  let E : ↥(containsCoupon r S) ≃ ↥((U.powersetCard r).filter (S ⊆ ·)) :=
    { toFun := fun A => ⟨A.val.val, mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, A.val.property⟩, mem_containsCoupon.mp A.property⟩⟩
      invFun := fun A => ⟨⟨A.val, (mem_powersetCard.mp (mem_filter.mp A.property).1).2⟩,
        mem_containsCoupon.mpr (mem_filter.mp A.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr E, Fintype.card_coe,
    card_filter_powersetCard_subset S U r (subset_univ _) hr]
  simp [U]

lemma contains_fraction {S : Finset (Fin n)} (hr : S.card ≤ r) (hn : r ≤ n) :
    ((containsCoupon r S).card : ℝ) / n.choose r =
      (r.choose S.card : ℝ) / n.choose S.card := by
  have h₁ : (0 : ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos hn
  have h₂ : (0 : ℝ) < n.choose S.card := by exact_mod_cast Nat.choose_pos (hr.trans hn)
  apply (div_eq_div_iff h₁.ne' h₂.ne').mpr
  rw [mul_comm _ (↑(n.choose S.card) : ℝ), mul_comm _ (↑(n.choose r) : ℝ), contains_card hr]
  exact_mod_cast (Nat.choose_mul (n := n) hr).symm

lemma contains_mass_small (hr : 0 < r) (hn : r < n)
    (hs : 0 < s) (S : Draw n s) :
    ((containsCoupon r S.val).card : ℝ) / n.choose r ≤
      (r : ℝ) / ((n - r : ℕ) : ℝ) := by
  have hp : 0 < S.val.card := by rw [S.property]; exact hs
  obtain ⟨x, hx⟩ := card_pos.mp hp
  have hsub : containsCoupon r S.val ⊆ containsCoupon r {x} := by
    intro A ha
    exact mem_containsCoupon.mpr (singleton_subset_iff.mpr (mem_containsCoupon.mp ha hx))
  have hd : (0 : ℝ) ≤ n.choose r := by positivity
  calc
    _ ≤ ((containsCoupon r {x}).card : ℝ) / n.choose r :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) hd
    _ = (r : ℝ) / n := by
      rw [contains_fraction (by simpa using (show 1 ≤ r from hr)) hn.le]
      simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast Nat.sub_pos_of_lt hn) (by exact_mod_cast Nat.sub_le n r)

lemma overlap_small (h : s ≤ r) (hn : r < n) (S T : Draw n s) (hne : S ≠ T) :
    (((containsCoupon r S.val) ∩ (containsCoupon r T.val)).card : ℝ) ≤
      ((containsCoupon r S.val).card : ℝ) * ((r : ℝ) / ((n - r : ℕ) : ℝ)) := by
  obtain ⟨x, hxT, hxS⟩ : ∃ x ∈ T.val, x ∉ S.val := by
    have hns : ¬ T.val ⊆ S.val := fun hst =>
      hne (Subtype.ext (eq_of_subset_of_card_le hst (by rw [S.property, T.property])).symm)
    by_contra h
    apply hns
    intro x hx
    by_contra h'
    exact h ⟨x,hx,h'⟩
  have hin : containsCoupon r S.val ∩ containsCoupon r T.val ⊆
      containsCoupon r (insert x S.val) := by
    intro A ha
    rw [mem_inter] at ha
    rw [mem_containsCoupon]
    exact insert_subset_iff.mpr ⟨mem_containsCoupon.mp ha.2 hxT, mem_containsCoupon.mp ha.1⟩
  have hcard : (insert x S.val).card = s + 1 := by rw [card_insert_of_notMem hxS, S.property]
  by_cases hrs : s < r
  · have hS : S.val.card ≤ r := by rw [S.property]; exact h
    have hX : (insert x S.val).card ≤ r := by rw [hcard]; omega
    have hh := Nat.choose_mul (n := n - s) (k := r - s) (s := 1) (by omega)
    have hident : (containsCoupon r S.val).card * (r - s) =
        (n - s) * (containsCoupon r (insert x S.val)).card := by
      rw [contains_card hS, contains_card hX, S.property, hcard]
      simp only [Nat.choose_one_right] at hh
      have hn' : n - s - 1 = n - (s + 1) := by omega
      have hr' : r - s - 1 = r - (s + 1) := by omega
      simpa only [hn', hr'] using hh
    have hident' :
        ((containsCoupon r S.val).card : ℝ) * ((r - s : ℕ) : ℝ) =
          ((n - s : ℕ) : ℝ) * ((containsCoupon r (insert x S.val)).card : ℝ) := by
      exact_mod_cast hident
    have hd : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
    have hnd : ((n - r : ℕ) : ℝ) ≤ ((n - s : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left h n
    have hrd : ((r - s : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r s
    calc
      _ ≤ ((containsCoupon r (insert x S.val)).card : ℝ) := by
        exact_mod_cast card_le_card hin
      _ ≤ _ := by
        rw [← mul_div_assoc, le_div_iff₀ hd]
        calc
          _ ≤ ((n - s : ℕ) : ℝ) * ((containsCoupon r (insert x S.val)).card : ℝ) := by
            rw [mul_comm ((n - s : ℕ) : ℝ)]
            exact mul_le_mul_of_nonneg_left hnd (by positivity)
          _ = _ := hident'.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hrd (by positivity)
  · have he : containsCoupon r (insert x S.val) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      have hle := card_le_card (mem_containsCoupon.mp ha)
      rw [hcard, A.property] at hle
      omega
    rw [he] at hin
    rw [subset_empty.mp hin, card_empty, Nat.cast_zero]
    positivity

def avoidFlux (D : Finset (Draw n r)) : ℝ :=
  ∑ A ∈ D, (1 - ∑ B ∈ D, stepWeight A B)

lemma avoidFlux_eq (hr : 0 < r) (hn : r < n) (D : Finset (Draw n r)) :
    avoidFlux D = ∑ B ∈ Dᶜ, ∑ A ∈ D, stepWeight B A := by
  unfold avoidFlux
  simp_rw [← step_compl hr hn]
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun A _ => stepWeight_symm A B

lemma avoid_single {S : Draw n s} : avoiding ({S} : Finset (Draw n s)) =
    (containsCoupon r S.val)ᶜ := by
  ext A
  simp [mem_avoiding]

lemma avoid_pair {S T : Draw n s} : avoiding ({S, T} : Finset (Draw n s)) =
    (containsCoupon r S.val ∪ containsCoupon r T.val)ᶜ := by
  ext A
  simp [mem_avoiding, not_or]

lemma single_flux (hr : 0 < r) (hn : r < n) (S : Draw n s) :
    avoidFlux (avoiding (r := r) {S}) = ((containsCoupon r S.val).card : ℝ) * ((s : ℝ) / r) := by
  rw [avoidFlux_eq hr hn, avoid_single, compl_compl]
  calc
    _ = ∑ _A ∈ containsCoupon r S.val, (s : ℝ) / r :=
      sum_congr rfl fun A hA => by rw [step_leaves_exact hr hn _ _ (mem_containsCoupon.mp hA), S.property]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma pair_flux_lower (hr : 0 < r) (hn : r < n) (hs : 0 < s) (hsr : s ≤ r)
    (S T : Draw n s) (hne : S ≠ T) :
    2 * ((containsCoupon r S.val).card : ℝ) * ((s : ℝ) / r) *
      (1 - 2 * (r : ℝ) / ((n - r : ℕ) : ℝ)) ≤ avoidFlux (avoiding (r := r) {S, T}) := by
  classical
  let A := containsCoupon r S.val
  let B := containsCoupon r T.val
  let a := (s : ℝ) / r
  let d := ((n - r : ℕ) : ℝ)⁻¹
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hab : A.card = B.card := by
    dsimp [A, B]
    rw [contains_card (by rw [S.property]; exact hsr),
      contains_card (by rw [T.property]; exact hsr), S.property, T.property]
  have hsmall : ((A ∩ B).card : ℝ) ≤ (A.card : ℝ) * ((r : ℝ) * d) := by
    simpa only [div_eq_mul_inv, A, B, d] using overlap_small hsr hn S T hne
  have hdle : d ≤ a * ((r : ℝ) * d) := by
    have he : a * ((r : ℝ) * d) = (s : ℝ) * d := by dsimp [a]; field_simp
    rw [he]
    simpa using mul_le_mul_of_nonneg_right hs' hd
  have hstep (U V : Finset (Draw n r)) (x : Draw n r) :
      (∑ y ∈ (U ∪ V)ᶜ, stepWeight x y) ≥
        (∑ y ∈ Uᶜ, stepWeight x y) - ∑ y ∈ V, stepWeight x y := by
    rw [step_compl hr hn, step_compl hr hn]
    have hh : (∑ y ∈ U ∪ V, stepWeight x y) ≤
        (∑ y ∈ U, stepWeight x y) + ∑ y ∈ V, stepWeight x y := by
      rw [sum_as_indicator (U ∪ V), sum_as_indicator U, sum_as_indicator V,
        ← sum_add_distrib]
      apply sum_le_sum
      intro y _
      simp only [mem_union]
      by_cases hu : y ∈ U <;> by_cases hv : y ∈ V <;>
        simp only [hu, hv, if_true, if_false, true_or, false_or, add_zero, zero_add, le_refl]
      linarith [stepWeight_nonneg x y]
    linarith
  have hterm (x : Draw n r) (hx : x ∈ A ∪ B) :
      (if x ∈ A then a - d else 0) + (if x ∈ B then a - d else 0) -
        (if x ∈ A ∩ B then 2 * a else 0) ≤
          ∑ y ∈ (A ∪ B)ᶜ, stepWeight x y := by
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
    · simp only [if_pos hA, if_pos hB, if_pos (mem_inter.mpr ⟨hA,hB⟩)]
      linarith [sum_nonneg (s := (A ∪ B)ᶜ) (fun y _ => stepWeight_nonneg x y)]
    · have h₁ := hstep A B x
      have h₂ := step_hits_bound hr hn x T.val (mt mem_containsCoupon.mpr hB)
      have h₃ := step_leaves_exact hr hn x S.val (mem_containsCoupon.mp hA)
      rw [S.property] at h₃
      simp only [hA, hB, mem_inter, and_false, if_true, if_false, add_zero, sub_zero]
      change (s : ℝ) / r - ((n-r : ℕ) : ℝ)⁻¹ ≤ _
      linarith
    · have h₁ := hstep B A x
      rw [union_comm B A] at h₁
      have h₂ := step_hits_bound hr hn x S.val (mt mem_containsCoupon.mpr hA)
      have h₃ := step_leaves_exact hr hn x T.val (mem_containsCoupon.mp hB)
      rw [T.property] at h₃
      simp only [hA, hB, mem_inter, false_and, if_true, if_false, zero_add, sub_zero]
      change (s : ℝ) / r - ((n-r : ℕ) : ℝ)⁻¹ ≤ _
      linarith
    · exact (not_or.mpr ⟨hA,hB⟩ (mem_union.mp hx)).elim
  have htot := sum_le_sum hterm
  have hsum {D : Finset (Draw n r)} (hD : D ⊆ A ∪ B) (z : ℝ) :
      (∑ x ∈ A ∪ B, if x ∈ D then z else 0) = (D.card : ℝ) * z := by
    rw [← sum_filter]
    have hh : (A ∪ B).filter (· ∈ D) = D := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hD h, h⟩⟩
    rw [hh, sum_const, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_add_distrib, hsum subset_union_left, hsum subset_union_right,
    hsum (inter_subset_left.trans subset_union_left), ← hab] at htot
  rw [avoidFlux_eq hr hn, avoid_pair, compl_compl]
  change 2 * (A.card : ℝ) * a * (1 - 2 * (r : ℝ) * d) ≤ _
  have h₁ := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 2 * a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hdle (show 0 ≤ (A.card : ℝ) by positivity)
  exact le_trans (by linarith) htot

end
end Flux

section Moments

variable {Ω I : Type*} [Fintype Ω] [Fintype I]
noncomputable section

def average (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω

def ind (p : Prop) : ℝ := @ite ℝ p (Classical.propDecidable p) 1 0

def probability (p : Ω → Prop) : ℝ := average (fun x => ind (p x))

lemma average_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    average f ≤ average g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma average_sum {J : Type*} (S : Finset J) (f : J → Ω → ℝ) :
    average (fun x => ∑ j ∈ S, f j x) = ∑ j ∈ S, average (f j) := by
  unfold average
  rw [sum_comm, sum_div]

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind
  split <;> norm_num

lemma ind_le_one (p : Prop) : ind p ≤ 1 := by
  unfold ind
  split <;> norm_num

lemma ind_mul_ind (p q : Prop) : ind p * ind q = ind (p ∧ q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [ind, h, h']

lemma probability_count (p : Ω → Prop) [DecidablePred p] :
    probability p = (Fintype.card {x // p x} : ℝ) / Fintype.card Ω := by
  classical
  unfold probability average
  rw [Fintype.card_subtype]
  congr 1
  calc
    _ = ∑ x, if p x then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : p x <;> simp [ind, h]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma probability_nonneg (p : Ω → Prop) : 0 ≤ probability p :=
  div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (by positivity)

lemma probability_le_one (p : Ω → Prop) : probability p ≤ 1 := by
  rcases isEmpty_or_nonempty Ω with h | h
  · simp [probability, average, Fintype.card_eq_zero]
  · have h' : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    unfold probability average
    apply (div_le_iff₀ h').mpr
    calc
      _ ≤ ∑ _x : Ω, (1 : ℝ) := sum_le_sum fun _ _ => ind_le_one _
      _ = _ := by simp

lemma probability_exists_le (p : I → Ω → Prop) {u : ℝ}
    (h : ∀ i, probability (p i) ≤ u) :
    probability (fun x => ∃ i, p i x) ≤ (Fintype.card I : ℝ) * u := by
  classical
  have hpt (x : Ω) : ind (∃ i, p i x) ≤ ∑ i, ind (p i x) := by
    by_cases hex : ∃ i, p i x
    · obtain ⟨i, hi⟩ := hex
      rw [show ind (∃ i, p i x) = ind (p i x) from by simp [ind, hi, show ∃ j, p j x from ⟨i, hi⟩]]
      exact single_le_sum (fun j _ => ind_nonneg (p j x)) (mem_univ i)
    · simpa [ind, hex] using sum_nonneg (fun j _ => ind_nonneg (p j x))
  calc
    _ ≤ average (fun x => ∑ i, ind (p i x)) := average_mono hpt
    _ = ∑ i, probability (p i) := average_sum univ (fun i x => ind (p i x))
    _ ≤ ∑ _i : I, u := sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
lemma probability_exists_ge [Nonempty I] (p : I → Ω → Prop) {q Q : ℝ}
    (hq : 0 < q) (hQ : 0 ≤ Q)
    (hsingle : ∀ i, q ≤ probability (p i))
    (hpair : ∀ i j, i ≠ j → probability (fun x => p i x ∧ p j x) ≤ Q) :
    (1 / ((Fintype.card I : ℝ) * q) + Q / q ^ 2)⁻¹ ≤
      probability (fun x => ∃ i, p i x) := by
  classical
  let m := (Fintype.card I : ℝ)
  let Z (x : Ω) := ∑ i, ind (p i x)
  let A := average Z
  let F := probability (fun x => ∃ i, p i x)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have hmean : A = ∑ i, probability (p i) := average_sum univ (fun i x => ind (p i x))
  have hA : m * q ≤ A := by
    rw [hmean]
    calc
      _ = ∑ _i : I, q := by simp [m]
      _ ≤ _ := sum_le_sum fun i _ => hsingle i
  have hAp : 0 < A := (mul_pos hm hq).trans_le hA
  have hF : 0 ≤ F := probability_nonneg _
  have hcs : A ^ 2 ≤ F * average (fun x => Z x ^ 2) := by
    have hi (x : Ω) : ind (∃ i, p i x) * Z x = Z x := by
      by_cases hx : ∃ i, p i x
      · simp [ind, hx]
      · have h : ∀ i, ¬p i x := fun i hi => hx ⟨i,hi⟩
        simp [Z, ind, h]
    have hi' (x : Ω) : ind (∃ i, p i x) ^ 2 = ind (∃ i, p i x) := by
      unfold ind
      split <;> norm_num
    have h := sum_mul_sq_le_sq_mul_sq (R := ℝ) (univ : Finset Ω)
      (fun x => ind (∃ i, p i x)) Z
    simp only [hi, hi'] at h
    dsimp [A, F, probability, average]
    rw [div_pow, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hsecond : average (fun x => Z x ^ 2) ≤ A + m ^ 2 * Q := by
    have hsq (x : Ω) : Z x ^ 2 = ∑ i, ∑ j, ind (p i x ∧ p j x) := by
      rw [pow_two]
      simp only [Z]
      rw [sum_mul]
      simp_rw [mul_sum, ind_mul_ind]
    simp_rw [hsq, average_sum]
    rw [hmean]
    calc
      _ ≤ ∑ i, (probability (p i) + m * Q) := by
        apply sum_le_sum
        intro i _
        rw [← sum_erase_add _ _ (mem_univ i)]
        have h (j : I) (hj : j ∈ (univ : Finset I).erase i) :=
          hpair i j (Ne.symm (ne_of_mem_erase hj))
        have h₁ := sum_le_sum h
        have h₂ : (∑ _j ∈ (univ : Finset I).erase i, Q) ≤ m * Q := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hQ
          dsimp only [m]
          change _ ≤ (((univ : Finset I).card : ℕ) : ℝ)
          exact_mod_cast (card_le_card (erase_subset i (univ : Finset I)))
        have he : probability (fun x => p i x ∧ p i x) = probability (p i) := by
          simp
        change ((∑ j ∈ univ.erase i, probability (fun x => p i x ∧ p j x)) +
          probability (fun x => p i x ∧ p i x)) ≤ _
        rw [he]
        linarith
      _ = _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; dsimp [m]; ring
  have hmQ : 0 ≤ m ^ 2 * Q := mul_nonneg (sq_nonneg _) hQ
  have hwhole : A ^ 2 ≤ F * (A + m ^ 2 * Q) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsecond hF)
  have hone : 1 ≤ F * (1 / (m * q) + Q / q ^ 2) := by
    calc
      1 ≤ F * ((A + m ^ 2 * Q) / A ^ 2) := by
        rw [← mul_div_assoc]
        exact (one_le_div (sq_pos_of_pos hAp)).mpr hwhole
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hF
        calc
          _ = 1 / A + m ^ 2 * Q / A ^ 2 := by field_simp
          _ ≤ 1 / (m * q) + m ^ 2 * Q / (m * q) ^ 2 :=
            add_le_add (one_div_le_one_div_of_le (mul_pos hm hq) hA)
              (div_le_div_of_nonneg_left hmQ (sq_pos_of_pos (mul_pos hm hq))
                (pow_le_pow_left₀ (by positivity) hA 2))
          _ = _ := by field_simp
  have hd : 0 < 1 / (m * q) + Q / q ^ 2 := by positivity
  rw [← one_div]
  exact (div_le_iff₀ hd).mpr hone

end
end Moments

section Tail

variable {n r s : ℕ}
noncomputable section

abbrev History (n r t : ℕ) := Walk (univ : Finset (Draw n r)) t

def missed (S : Draw n s) {t : ℕ} (h : History n r t) : Prop :=
  ∀ i, ¬ S.val ⊆ (h.val i).val

def tail (n r s t : ℕ) : ℝ :=
  probability (fun h : History n r t => ∃ S : Draw n s, missed S h)

lemma tail_eq (hr : 0 < r) (hn : r < n) (t : ℕ) :
    tail n r s t =
      (unfinishedHistoryCount n r s (t + 1) : ℝ) /
        ((n.choose r : ℝ) * ((r * (n - r) : ℕ) : ℝ) ^ t) := by
  classical
  let E : {h : History n r t // ∃ S : Draw n s, missed S h} ≃
      {h : Fin (t + 1) → Draw n r // validWalk h ∧
        ∃ S : Draw n s, ∀ i, ¬ S.val ⊆ (h i).val} :=
    { toFun := fun h => ⟨h.val.val, h.val.property.1, h.property⟩
      invFun := fun h => ⟨⟨h.val, h.property.1, by simp⟩, h.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htotal := total_walk_normalized hr hn t
  have hpos : (0 : ℝ) < (n.choose r : ℝ) * ((r * (n - r) : ℕ) : ℝ) ^ t := by
    have hh₁ := Nat.choose_pos hn.le
    have hh₂ := Nat.mul_pos hr (Nat.sub_pos_of_lt hn)
    positivity
  rw [div_eq_iff hpos.ne', one_mul] at htotal
  unfold tail unfinishedHistoryCount
  rw [probability_count, Fintype.card_congr E, Nat.card_eq_fintype_card, htotal]
  rfl

lemma family_probability (hr : 0 < r) (hn : r < n) (C : Finset (Draw n s)) (t : ℕ) :
    probability (fun h : History n r t => ∀ S ∈ C, missed S h) =
      (∑ A ∈ avoiding (r := r) C, survival stepWeight (avoiding C) t A) / (n.choose r : ℝ) := by
  classical
  let E : {h : History n r t // ∀ S ∈ C, missed S h} ≃ Walk (avoiding C) t :=
    { toFun := fun h => ⟨h.val.val, h.val.property.1, fun i =>
        mem_avoiding.mpr (fun S hS => h.property S hS i)⟩
      invFun := fun h => ⟨⟨h.val, h.property.1, by simp⟩, fun S hS i =>
        mem_avoiding.mp (h.property.2 i) S hS⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htotal := total_walk_normalized hr hn t
  have hpos : (0 : ℝ) < (n.choose r : ℝ) * ((r * (n - r) : ℕ) : ℝ) ^ t := by
    have hh₁ := Nat.choose_pos hn.le
    have hh₂ := Nat.mul_pos hr (Nat.sub_pos_of_lt hn)
    positivity
  rw [div_eq_iff hpos.ne', one_mul] at htotal
  rw [probability_count, Fintype.card_congr E, htotal]
  exact card_walk_normalized hr hn _ _

lemma tail_expected (hr : 0 < r) (hn : r < n) :
    expectedCoverTime n r s = 1 + ∑' t : ℕ, tail n r s t := by
  unfold expectedCoverTime
  simp only [tail_eq hr hn]

end
end Tail

section Envelope

variable {n r s : ℕ}
noncomputable section

def vac (n r : ℕ) : ℝ := ((n - r : ℕ) : ℝ)⁻¹

def spreadFactor (r : ℕ) : ℝ := 4 * (r : ℝ) / ((2 * (r : ℝ))⁻¹ ^ r)

def errorFactor (r : ℕ) : ℝ := 4 * (spreadFactor r + 2 * (r : ℝ) + 1)

def entrance (n r s : ℕ) : ℝ := ((s : ℝ) / r) * (r.choose s : ℝ) / n.choose s

lemma errorFactor_nonneg (r : ℕ) : 0 ≤ errorFactor r := by
  unfold errorFactor spreadFactor
  positivity

set_option maxHeartbeats 800000 in
lemma finite_target_bounds (hs : 0 < s) (hsr : s ≤ r)
    (hn : r < n) (hlarge : 4 * s + 2 ≤ n - r)
    (he : errorFactor r * vac n r ≤ 1 / 4) :
    let e := errorFactor r * vac n r
    let a := entrance n r s
    0 < a ∧ a ≤ e ∧
    (∀ t (S : Draw n s),
      (1 - e) * (1 - a * (1 + e)) ^ t ≤ probability (missed (t := t) (r := r) S) ∧
      probability (missed (t := t) (r := r) S) ≤ (1 - a * (1 - e)) ^ t) ∧
    (∀ t (S T : Draw n s), S ≠ T →
      probability (fun h : History n r t => missed S h ∧ missed T h) ≤
        (1 - 2 * a * (1 - e)) ^ t) := by
  classical
  dsimp only
  let d := vac n r
  let K := spreadFactor r
  let δ := K * d
  let e := errorFactor r * d
  let a := entrance n r s
  let N := (n.choose r : ℝ)
  let c := (2 * (r : ℝ))⁻¹
  have hr : 0 < r := hs.trans_le hsr
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have hn' : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have hd : 0 ≤ d := by dsimp [d, vac]; positivity
  have hK : 0 ≤ K := by dsimp [K, spreadFactor]; positivity
  have hδ : 0 ≤ δ := mul_nonneg hK hd
  have hrd : 0 ≤ (r : ℝ) * d := mul_nonneg hr'.le hd
  have heq : e = 4 * (δ + 2 * (r : ℝ) * d + d) := by
    simp only [e, errorFactor, δ, K]
    ring
  have he0 : 0 ≤ e := by linarith
  have hδe : δ ≤ e := by linarith
  have hδ₁ : δ ≤ 1 := by linarith
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.choose_pos hn.le
  have hap : 0 < a := by
    unfold a entrance
    have h₁ : 0 < r.choose s := Nat.choose_pos hsr
    have h₂ : 0 < n.choose s := Nat.choose_pos (hsr.trans hn.le)
    positivity
  have hmass (S : Draw n s) : ((containsCoupon r S.val).card : ℝ) / N ≤ (r : ℝ) * d := by
    simpa only [d, vac, N, div_eq_mul_inv] using contains_mass_small hr hn hs S
  have haeq (S : Draw n s) :
      a = ((containsCoupon r S.val).card : ℝ) / N * ((s : ℝ) / r) := by
    have hc := contains_fraction (S := S.val) (by simpa only [S.property] using hsr) hn.le
    rw [S.property] at hc
    dsimp only [a, entrance, N]
    rw [hc]
    ring
  have haD (S : Draw n s) : a ≤ (r : ℝ) * d := by
    rw [haeq S]
    calc
      _ ≤ ((containsCoupon r S.val).card : ℝ) / N := by
        have h₁ : (s : ℝ) / r ≤ 1 := (div_le_one hr').mpr hsr'
        simpa using mul_le_mul_of_nonneg_left h₁ (by positivity :
          0 ≤ ((containsCoupon r S.val).card : ℝ) / N)
      _ ≤ _ := hmass S
  have hex : Nonempty (Draw n s) := Fintype.card_pos_iff.mp (by rw [card_draw]; exact Nat.choose_pos (hsr.trans hn.le))
  let S₀ := Classical.choice hex
  have ha : a ≤ e := (haD S₀).trans (by linarith)
  have hl : a * (1 - e) ≤ 1 := by nlinarith [mul_nonneg hap.le he0]
  have hlu : 2 * a * (1 - e) ≤ 1 := by nlinarith [mul_nonneg hap.le he0]
  have hu : a * (1 + e) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left he hap.le]
  have aux (C : Finset (Draw n s)) (hC : C.card ≤ 2) :
      (avoiding (r := r) C).Nonempty ∧
      ∀ t (A B : Draw n r), A ∈ avoiding C → B ∈ avoiding C →
        survival stepWeight (avoiding C) t A ≤ (1 + δ) * survival stepWeight (avoiding C) t B := by
    have hsize : 2 * (unionCoupons C).card ≤ n - r := by
      have hsz := (unionCoupons_card C).trans (Nat.mul_le_mul_right s hC)
      omega
    have hb : (C.card : ℝ) / ((n - r : ℕ) : ℝ) ≤ 1 := by
      apply (div_le_one hn').mpr
      exact_mod_cast hC.trans (by omega : 2 ≤ n - r)
    have hc : 0 < c ^ r := by dsimp [c]; positivity
    have hcδ : c ^ r * δ = (4 * (r : ℝ)) * d := by
      dsimp only [δ, K, spreadFactor, c]
      have hcc : (2 * (r : ℝ))⁻¹ ^ r ≠ 0 := hc.ne'
      rw [← mul_assoc, mul_div_cancel₀]
      exact hcc
    have hC' : (C.card : ℝ) ≤ 2 := by exact_mod_cast hC
    have hbr : (C.card : ℝ) / ((n - r : ℕ) : ℝ) ≤ 2 * d := by
      simpa only [d, vac, div_eq_mul_inv] using mul_le_mul_of_nonneg_right hC' hd
    have hsmall : (1 + δ) * ((r : ℝ) * ((C.card : ℝ) / ((n - r : ℕ) : ℝ))) ≤ c ^ r * δ := by
      rw [hcδ]
      calc
        _ ≤ (1 + δ) * ((r : ℝ) * (2 * d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr hr'.le) (by linarith)
        _ ≤ 2 * ((r : ℝ) * (2 * d)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    obtain ⟨A,hA,_⟩ := empty_level_exists (r := r) hs C (by omega)
    exact ⟨⟨A,hA⟩, draw_spread hr hs hn C hsize δ hδ hb hsmall⟩
  change 0 < a ∧ a ≤ e ∧ _ ∧ _
  refine ⟨hap, ha, ?_, ?_⟩
  · intro t S
    let D : Finset (Draw n r) := avoiding {S}
    let M := ((containsCoupon r S.val).card : ℝ)
    have hdcard : (D.card : ℝ) = N - M := by
      have hp : (containsCoupon r S.val).card ≤ n.choose r := by
        rw [← card_draw n r]; exact card_le_univ _
      dsimp only [D, M, N]
      rw [avoid_single, card_compl, card_draw, Nat.cast_sub hp]
    have hDle : (D.card : ℝ) ≤ N := by rw [hdcard]; dsimp [M]; linarith [show (0:ℝ) ≤ (containsCoupon r S.val).card by positivity]
    have hde : (1 - e) * N ≤ (D.card : ℝ) := by
      have h := (div_le_iff₀ hN).mp (hmass S)
      rw [hdcard]
      have h' : (r : ℝ) * d ≤ e := by linarith
      dsimp only [M]
      nlinarith [mul_le_mul_of_nonneg_right h' hN.le]
    have hF : avoidFlux D = N * a := by
      rw [haeq S, single_flux hr hn S]
      field_simp [hN.ne']
    have h₁ : (1 - e) * (1 + δ) ≤ 1 := by nlinarith [mul_nonneg he0 hδ]
    have hlo : (a * (1 - e)) * (1 + δ) * (D.card : ℝ) ≤ avoidFlux D := by
      rw [hF]
      have hd' : 0 ≤ (D.card : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hap.le) hd'
      nlinarith [mul_le_mul_of_nonneg_left hDle hap.le]
    have h₂ : N * (1 + δ) ≤ (1 + e) * (D.card : ℝ) := by
      have hM := (div_le_iff₀ hN).mp (hmass S)
      have h₁ : 0 ≤ 1 + e := by linarith
      have h₂ : (1 + e) * ((r : ℝ) * d) ≤ 2 * ((r : ℝ) * d) :=
        mul_le_mul_of_nonneg_right (by linarith) hrd
      have h₃ := mul_le_mul_of_nonneg_right
        (show δ + (1 + e) * ((r : ℝ) * d) ≤ e by linarith) hN.le
      have h₄ := mul_le_mul_of_nonneg_left hM h₁
      rw [hdcard]
      dsimp only [M]
      linarith
    have hhi : avoidFlux D * (1 + δ) ≤ (a * (1 + e)) * (D.card : ℝ) := by
      rw [hF]
      have h := mul_le_mul_of_nonneg_left h₂ hap.le
      linarith
    have haux := aux {S} (by simp)
    have hbnd := survival_sum_bounds stepWeight_nonneg stepWeight_symm
      (fun A _ => step_row_le hr hn A D) haux.1 hδ hl hu haux.2 hlo hhi t
    have hp := family_probability hr hn ({S} : Finset (Draw n s)) t
    simp only [mem_singleton, forall_eq] at hp
    change probability (missed (t := t) (r := r) S) =
      (∑ x ∈ D, survival stepWeight D t x) / N at hp
    rw [hp]
    constructor
    · apply (le_div_iff₀ hN).mpr
      have hh := mul_le_mul_of_nonneg_right hde (pow_nonneg (by linarith) t :
        0 ≤ (1 - a * (1 + e)) ^ t)
      exact (by simpa only [mul_right_comm] using hh : _ ≤ _).trans hbnd.1
    · apply (div_le_iff₀ hN).mpr
      exact hbnd.2.trans (by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hDle
          (pow_nonneg (by linarith) t : 0 ≤ (1 - a * (1 - e)) ^ t))
  · intro t S T hST
    let C : Finset (Draw n s) := {S, T}
    let D : Finset (Draw n r) := avoiding C
    have hC : C.card ≤ 2 := by
      dsimp only [C]
      rw [card_insert_of_notMem (by simpa using hST), card_singleton]
    have haux := aux C hC
    have hDle : (D.card : ℝ) ≤ N := by dsimp [N]; rw [← card_draw n r]; exact_mod_cast card_le_univ D
    have hF : 2 * N * a * (1 - 2 * (r : ℝ) * d) ≤ avoidFlux D := by
      have hEQ : N * a = ((containsCoupon r S.val).card : ℝ) * ((s : ℝ) / r) := by
        rw [haeq S]
        field_simp [hN.ne']
      simpa only [d, vac, div_eq_mul_inv, mul_assoc] using (show
        2 * (N * a) * (1 - 2 * (r : ℝ) / ((n - r : ℕ) : ℝ)) ≤ avoidFlux D by
          rw [hEQ]
          simpa only [mul_assoc] using pair_flux_lower hr hn hs hsr S T hST)
    have hlo : (2 * a * (1 - e)) * (1 + δ) * (D.card : ℝ) ≤ avoidFlux D := by
      have he' : (1 - e) * (1 + δ) ≤ 1 - 2 * (r : ℝ) * d := by
        nlinarith [mul_nonneg he0 hδ]
      have hw : 0 ≤ 1 - 2 * (r : ℝ) * d := by linarith
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he' (show 0 ≤ 2 * a by positivity))
        (show 0 ≤ (D.card : ℝ) by positivity)
      have h' := mul_le_mul_of_nonneg_right hDle (mul_nonneg (show 0 ≤ 2 * a by positivity) hw)
      exact (by linarith : _ ≤ _).trans hF
    have hstay (x : Draw n r) (hx : x ∈ D) :
        (1 - ∑ y ∈ D, stepWeight x y) * (1 + δ) ≤ 1 := by
      have hb : (C.card : ℝ) / ((n - r : ℕ) : ℝ) ≤ 1 / 2 := by
        apply (div_le_iff₀ hn').mpr
        have h₃ : (C.card : ℝ) ≤ 2 := by exact_mod_cast hC
        have h₄ : (4 : ℝ) ≤ ((n - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n-r)
        linarith
      have h := step_avoids hr hn C x hx
      have h' : 1 - ∑ y ∈ D, stepWeight x y ≤ (1 : ℝ) / 2 := by linarith
      have hh := mul_le_mul_of_nonneg_right h' (show 0 ≤ 1 + δ by linarith)
      linarith
    have hhi : avoidFlux D * (1 + δ) ≤ 1 * (D.card : ℝ) := by
      unfold avoidFlux
      rw [sum_mul, one_mul]
      simpa using sum_le_sum hstay
    have hbnd := (survival_sum_bounds stepWeight_nonneg stepWeight_symm
      (fun A _ => step_row_le hr hn A D) haux.1 hδ hlu le_rfl haux.2 hlo hhi t).2
    have hp := family_probability hr hn C t
    have hP : ∀ h : History n r t, (∀ X ∈ C, missed X h) =
        (missed S h ∧ missed T h) := by
      intro h
      simp [C]
    simp only [hP] at hp
    rw [hp]
    apply (div_le_iff₀ hN).mpr
    exact hbnd.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hDle
        (pow_nonneg (by linarith) t : 0 ≤ (1 - 2 * a * (1 - e)) ^ t))

end
end Envelope

section CoverBounds

open scoped Topology

lemma exp_bound_below {u : ℝ} (hu : u < 1) :
    Real.exp (-u / (1 - u)) ≤ 1 - u := by
  have hp : 0 < 1 - u := by linarith
  calc
    _ ≤ Real.exp (Real.log (1 - u)) := by
      apply Real.exp_le_exp.mpr
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [Real.log_inv] at h
      have he : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
      rw [he] at h
      rw [neg_div]
      linarith
    _ = _ := Real.exp_log hp

lemma upper_tsum_bound {m l : ℝ} (hm : 1 < m) (hl : 0 < l) (hl₁ : l ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (hf₁ : ∀ t, f t ≤ 1)
    (hup : ∀ t, f t ≤ m * (1 - l) ^ t) :
    Summable f ∧ 1 + (∑' t, f t) ≤ Real.log m / l + 2 + l⁻¹ := by
  let L := Real.log m / l
  let N := ⌈L⌉₊
  have hlp : 0 ≤ 1 - l := by linarith
  have hlt : 1 - l < 1 := by linarith
  have hL : 0 ≤ L := div_nonneg (Real.log_pos hm).le hl.le
  have hN₁ : L ≤ N := Nat.le_ceil _
  have hN₂ : (N : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL).le
  have hgeo := summable_geometric_of_lt_one hlp hlt
  have hs := Summable.of_nonneg_of_le hf hup (hgeo.mul_left m)
  refine ⟨hs, ?_⟩
  have hcut : m * (1 - l) ^ N ≤ 1 := by
    have hh : Real.log m ≤ (N : ℝ) * l := (div_le_iff₀ hl).mp hN₁
    calc
      _ ≤ m * Real.exp (-((N : ℝ) * l)) := by
        rw [← mul_neg, Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlp (Real.one_sub_le_exp_neg _) _) (by linarith)
      _ = Real.exp (Real.log m - (N : ℝ) * l) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith : 0 < m)]
      _ ≤ 1 := by simpa using Real.exp_le_exp.mpr (sub_nonpos.mpr hh)
  have hshift (t : ℕ) : f (t + N) ≤ (1 - l) ^ t := by
    refine (hup _).trans ?_
    rw [pow_add, mul_left_comm]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hcut (pow_nonneg hlp t)
  have hsh := Summable.of_nonneg_of_le (fun t => hf (t + N)) hshift hgeo
  have htail := Summable.tsum_le_tsum hshift hsh hgeo
  rw [tsum_geometric_of_lt_one hlp hlt, sub_sub_cancel] at htail
  have hhead : (∑ t ∈ range N, f t) ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _t ∈ range N, (1 : ℝ) := sum_le_sum fun t _ => hf₁ t
      _ = _ := by simp
  rw [← hs.sum_add_tsum_nat_add N]
  linarith

lemma ratio_exp_bound {a e g : ℝ} (ha : 0 < a) (hae : a ≤ e) (he : e ≤ 1/4)
    (hg : 0 ≤ g) (t : ℕ) (ht : (t : ℝ) * a ≤ g) :
    (1 - 2 * a * (1 - e)) ^ t /
        ((1 - e) * (1 - a * (1 + e)) ^ t) ^ 2 ≤
      (1 - e)⁻¹ ^ 2 * Real.exp (16 * e * g) := by
  let u := 1 - a * (1 + e)
  let v := 1 - 2 * a * (1 - e)
  have he₀ : 0 ≤ e := ha.le.trans hae
  have hae' : 0 ≤ a * e := mul_nonneg ha.le he₀
  have hbase : (1/2 : ℝ) ≤ u := by
    dsimp [u]
    nlinarith [mul_le_mul_of_nonneg_left he ha.le]
  have hv : 0 ≤ v := by dsimp [v]; nlinarith
  have hue : u ≠ 0 := by linarith
  have he' : 0 < 1 - e := by linarith
  have hrat : v / u ^ 2 ≤ 1 + 16 * a * e := by
    apply (div_le_iff₀ (sq_pos_of_ne_zero hue)).mpr
    have hu2 : (1/4 : ℝ) ≤ u ^ 2 := by nlinarith
    have hdiff : v ≤ u ^ 2 + 4 * a * e := by
      dsimp [v, u]
      nlinarith [sq_nonneg (a * (1 + e))]
    have hmul := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 16 * a * e by positivity)
    nlinarith
  have hgeom : (v / u ^ 2) ^ t ≤ Real.exp (16 * e * g) := by
    have h₁ : v / u ^ 2 ≤ Real.exp (16 * a * e) :=
      hrat.trans (by simpa only [add_comm] using Real.add_one_le_exp (16 * a * e))
    calc
      _ ≤ Real.exp (16 * a * e) ^ t := pow_le_pow_left₀ (by positivity) h₁ _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 16 * e by positivity)]
  change v ^ t / ((1 - e) * u ^ t) ^ 2 ≤ _
  have hid : v ^ t / ((1 - e) * u ^ t) ^ 2 = (1 - e)⁻¹ ^ 2 * (v / u ^ 2) ^ t := by
    rw [mul_pow, pow_right_comm u t 2, div_pow, inv_pow]
    field_simp [he'.ne', hue] <;> ring
  rw [hid]
  exact mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)

set_option maxHeartbeats 800000 in
lemma cover_tsum_lower {m a e θ γ : ℝ}
    (hm : 1 < m) (ha : 0 < a) (hae : a ≤ e) (he : e ≤ 1/4)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hγ : θ * (1 + e) / (1 - a * (1 + e)) ≤ γ)
    (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) (hfs : Summable f)
    (hlo : ∀ t,
      let q := (1 - e) * (1 - a * (1 + e)) ^ t
      let Q := (1 - 2 * a * (1 - e)) ^ t
      (1 / (m * q) + Q / q ^ 2)⁻¹ ≤ f t) :
    θ * (1 / ((1 - e) * Real.exp ((1 - γ) * Real.log m)) +
      (1 - e)⁻¹ ^ 2 * Real.exp (16 * e * Real.log m))⁻¹
      ≤ (1 + ∑' t, f t) / (Real.log m / a) := by
  let L := Real.log m
  let u := a * (1 + e)
  let R := (1 / ((1 - e) * Real.exp ((1 - γ) * L)) +
    (1 - e)⁻¹ ^ 2 * Real.exp (16 * e * L))⁻¹
  let T := ⌊θ * L / a⌋₊
  have hL : 0 < L := Real.log_pos hm
  have hL' : 0 < L / a := div_pos hL ha
  have he' : 0 < 1 - e := by linarith
  have he₀ : 0 ≤ e := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u < 1 := by dsimp [u]; nlinarith [mul_le_mul_of_nonneg_left he ha.le]
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpt (t : ℕ) (ht : t ≤ T) : R ≤ f t := by
    have h₁ : (t : ℝ) * a ≤ θ * L := by
      apply (le_div_iff₀ ha).mp
      exact (show (t : ℝ) ≤ T by exact_mod_cast ht).trans
        (Nat.floor_le (show 0 ≤ θ * L / a by positivity))
    have h₂ : (t : ℝ) * a ≤ L := h₁.trans (by nlinarith)
    let q := (1 - e) * (1 - u) ^ t
    let Q := (1 - 2 * a * (1 - e)) ^ t
    have hq : 0 < q := mul_pos he' (pow_pos (sub_pos.mpr hu') t)
    have hQ : 0 ≤ Q := by
      apply pow_nonneg
      nlinarith [mul_nonneg ha.le he₀]
    have hqlo : (1 - e) * Real.exp ((1 - γ) * L) ≤ m * q := by
      have hm' : m = Real.exp L := (Real.exp_log (by linarith : 0 < m)).symm
      have htbound : (t : ℝ) * u / (1 - u) ≤ γ * L := by
        have h₃ : 0 ≤ (1 + e) / (1 - u) := by positivity
        have h₄ := mul_le_mul_of_nonneg_right h₁ h₃
        have h₅ := mul_le_mul_of_nonneg_right hγ hL.le
        dsimp only [u] at h₃ h₄ ⊢
        simp only [div_eq_mul_inv] at h₄ h₅ ⊢
        nlinarith
      have heq : Real.exp ((1 - γ) * L) = m * Real.exp (-(γ * L)) := by
        rw [show (1 - γ) * L = L + -(γ * L) by ring, Real.exp_add, ← hm']
      rw [heq]
      dsimp only [q]
      rw [mul_left_comm (1 - e) m]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ he'.le
      calc
        _ ≤ Real.exp ((t : ℝ) * (-u / (1 - u))) := by
          apply Real.exp_le_exp.mpr
          rw [← mul_div_assoc, mul_neg, neg_div]
          linarith
        _ ≤ _ := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_bound_below hu') t
    have hden :
        1 / (m * q) + Q / q ^ 2 ≤
          1 / ((1 - e) * Real.exp ((1 - γ) * L)) +
            (1 - e)⁻¹ ^ 2 * Real.exp (16 * e * L) :=
      add_le_add (one_div_le_one_div_of_le (by positivity) hqlo)
        (ratio_exp_bound ha hae he hL.le t h₂)
    have hden' : 0 < 1 / (m * q) + Q / q ^ 2 := by positivity
    exact (inv_le_inv₀ (hden'.trans_le hden) hden').mpr hden |>.trans (hlo t)
  have hfinite : ((T : ℝ) + 1) * R ≤ ∑ t ∈ range (T + 1), f t := by
    calc
      _ = ∑ _t ∈ range (T + 1), R := by simp
      _ ≤ _ := sum_le_sum fun t ht => hpt t (by have := mem_range.mp ht; omega)
  have hsum := hfinite.trans (hfs.sum_le_tsum _ (fun t _ => hf t))
  change θ * R ≤ _
  apply (le_div_iff₀ hL').mpr
  have hT : θ * L / a ≤ (T : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have h := mul_le_mul_of_nonneg_right hT hR
  simp only [div_eq_mul_inv] at h ⊢
  linarith

end CoverBounds

section CoverLimit

open scoped Topology

lemma binomial_tendsto {s : ℕ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (n.choose s : ℝ)) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => ((n + 1 - s : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat s).comp (tendsto_add_atTop_nat 1))
  have hp := (tendsto_pow_atTop hs.ne').comp hn
  have hf : 0 < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have h := hp.const_mul_atTop (inv_pos.mpr hf)
  refine tendsto_atTop_mono' _ (Eventually.of_forall fun n => ?_) h
  simpa only [Function.comp_apply, ← div_eq_inv_mul] using (Nat.pow_le_choose (α := ℝ) s n)

lemma error_tendsto (r : ℕ) :
    Tendsto (fun n : ℕ => errorFactor r * vac n r) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n - r : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat r)
  simpa [vac] using h.inv_tendsto_atTop.const_mul (errorFactor r)

lemma error_log_tendsto (r : ℕ) {s : ℕ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (errorFactor r * vac n r) * Real.log (n.choose s : ℝ))
      atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => Real.log (n : ℝ) / ((n - r : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-(r : ℝ)) 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [eventually_ge_atTop r] with n hn
    simp [Function.comp_apply, Nat.cast_sub hn, sub_eq_add_neg]
  have h₂ : Tendsto (fun n : ℕ => (errorFactor r * (s : ℝ)) *
      (Real.log (n : ℝ) / ((n - r : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using h₁.const_mul (errorFactor r * (s : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
  · filter_upwards [(binomial_tendsto hs).eventually_ge_atTop 1] with n hn
    have he := errorFactor_nonneg r
    have hh : 0 ≤ Real.log (n.choose s : ℝ) := Real.log_nonneg hn
    unfold vac
    positivity
  · filter_upwards [eventually_ge_atTop s] with n hn
    have hpos : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hn
    have hb : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow n s
    have h := Real.log_le_log hpos hb
    rw [Real.log_pow] at h
    have hd : 0 ≤ errorFactor r * vac n r := by
      exact mul_nonneg (errorFactor_nonneg r) (by unfold vac; positivity)
    calc
      _ ≤ (errorFactor r * vac n r) * ((s : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h hd
      _ = _ := by unfold vac; simp only [div_eq_mul_inv]; ring

set_option maxHeartbeats 1000000 in
lemma cover_limit {r s : ℕ} (hs : 0 < s) (hsr : s ≤ r) :
    Tendsto (fun n : ℕ => expectedCoverTime n r s /
      (((r : ℝ) / s) * (n.choose s : ℝ) * Real.log (n.choose s : ℝ) /
        (r.choose s : ℝ))) atTop (𝓝 1) := by
  classical
  let m (n : ℕ) := (n.choose s : ℝ)
  let L (n : ℕ) := Real.log (m n)
  let a (n : ℕ) := entrance n r s
  let e (n : ℕ) := errorFactor r * vac n r
  let f (n : ℕ) := tail n r s
  have hr : 0 < r := hs.trans_le hsr
  have hm : Tendsto m atTop atTop := binomial_tendsto hs
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hm
  have he : Tendsto e atTop (𝓝 0) := error_tendsto r
  have heL : Tendsto (fun n => e n * L n) atTop (𝓝 0) := error_log_tendsto r hs
  have hn' : ∀ᶠ n : ℕ in atTop, r < n ∧ 4 * s + 2 ≤ n - r ∧ e n ≤ 1 / 4 := by
    filter_upwards [eventually_ge_atTop (r + 4 * s + 2),
      he.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hn he'
    exact ⟨by omega, by omega, he'.le⟩
  have haa : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ e n := by
    filter_upwards [hn'] with n ⟨hn, hg, hε⟩
    have h := finite_target_bounds hs hsr hn hg hε
    exact ⟨h.1, h.2.1⟩
  have ha : Tendsto a atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    · filter_upwards [haa] with n h using h.1.le
    · filter_upwards [haa] with n h using h.2
  have hoff : Tendsto (fun n => 1 - e n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub he
  have hinv : Tendsto (fun n => (1 - e n)⁻¹) atTop (𝓝 1) := by
    simpa using hoff.inv₀ one_ne_zero
  have hfin (n : ℕ) (hm' : 1 < m n) (hn : r < n)
      (hg : 4 * s + 2 ≤ n - r) (he' : e n ≤ 1 / 4) :
      0 < a n ∧ a n ≤ e n ∧
      (∀ t, f n t ≤ m n * (1 - a n * (1 - e n)) ^ t) ∧
      (∀ t,
        let q := (1 - e n) * (1 - a n * (1 + e n)) ^ t
        let Q := (1 - 2 * a n * (1 - e n)) ^ t
        (1 / (m n * q) + Q / q ^ 2)⁻¹ ≤ f n t) := by
    obtain ⟨ha', hae, hsingle, hpair⟩ := finite_target_bounds hs hsr hn hg he'
    haveI : Nonempty (Draw n s) := Fintype.card_pos_iff.mp (by rw [card_draw]; exact Nat.choose_pos (hsr.trans hn.le))
    refine ⟨ha', hae, ?_, ?_⟩
    · intro t
      simpa only [f, tail, m, card_draw] using
        probability_exists_le (fun (S : Draw n s) (h : History n r t) => missed S h)
          (fun S => (hsingle t S).2)
    · intro t
      have h₁ : 0 < 1 - a n * (1 + e n) := by
        nlinarith [mul_le_mul_of_nonneg_left he' ha'.le]
      have h₂ : 0 ≤ 1 - 2 * a n * (1 - e n) := by
        have h₃ : 0 ≤ a n * e n := mul_nonneg ha'.le (ha'.le.trans hae)
        nlinarith
      have h₃ : 0 < 1 - e n := by linarith
      simpa only [f, tail, m, card_draw] using
        probability_exists_ge (fun (S : Draw n s) (h : History n r t) => missed S h)
          (q := (1 - e n) * (1 - a n * (1 + e n)) ^ t)
          (Q := (1 - 2 * a n * (1 - e n)) ^ t)
          (by positivity) (pow_nonneg h₂ _) (fun S => (hsingle t S).1) (hpair t)
  have hupper (n : ℕ) (hm' : 1 < m n) (ha' : 0 < a n) (hae : a n ≤ e n)
      (he' : e n ≤ 1 / 4) (hu : ∀ t, f n t ≤ m n * (1 - a n * (1 - e n)) ^ t) :
      Summable (f n) ∧
      (1 + ∑' t, f n t) / (L n / a n) ≤
        (1 - e n)⁻¹ + (2 * a n + (1 - e n)⁻¹) / L n := by
    have hp : 0 < 1 - e n := by linarith
    have hl : 0 < a n * (1 - e n) := mul_pos ha' hp
    have hl' : a n * (1 - e n) ≤ 1 := by
      nlinarith [mul_nonneg ha'.le (ha'.le.trans hae)]
    have hL' : 0 < L n := Real.log_pos hm'
    obtain ⟨hs, hh⟩ := upper_tsum_bound hm' hl hl' (f n)
      (fun _ => probability_nonneg _) (fun _ => probability_le_one _) hu
    refine ⟨hs, (div_le_div_of_nonneg_right hh (div_nonneg hL'.le ha'.le)).trans_eq ?_⟩
    change (L n / (a n * (1 - e n)) + 2 + (a n * (1 - e n))⁻¹) / (L n / a n) = _
    field_simp [hp.ne', ha'.ne', hL'.ne']
    <;> ring
  have hnorm : ∀ᶠ n in atTop,
      expectedCoverTime n r s /
          (((r : ℝ) / s) * (n.choose s : ℝ) * Real.log (n.choose s : ℝ) /
            (r.choose s : ℝ)) =
        (1 + ∑' t, f n t) / (L n / a n) := by
    filter_upwards [hn', hm.eventually_gt_atTop 1] with n ⟨hn, _, _⟩ hm'
    rw [tail_expected hr hn]
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    have hc : (0 : ℝ) < r.choose s := by exact_mod_cast Nat.choose_pos hsr
    have hm₀ : m n ≠ 0 := by linarith
    have hscale : L n / a n =
        ((r : ℝ) / s) * (n.choose s : ℝ) * Real.log (n.choose s : ℝ) /
          (r.choose s : ℝ) := by
      dsimp only [L, a, entrance]
      change Real.log (m n) / (((s : ℝ) / r) * (r.choose s : ℝ) / m n) =
        ((r : ℝ) / s) * m n * Real.log (m n) / r.choose s
      field_simp [hs'.ne', hr'.ne', hc.ne', hm₀]
      <;> ring
    rw [hscale] <;> rfl
  apply tendsto_order.mpr
  constructor
  · intro x hx
    let θ := (max x 0 + 1) / 2
    let γ := (1 + θ) / 2
    have hθ : 0 < θ := by dsimp [θ]; linarith [le_max_right x (0 : ℝ)]
    have hθ' : θ < 1 := by
      dsimp [θ]
      have := max_lt hx (by norm_num : (0 : ℝ) < 1)
      linarith
    have hxθ : x < θ := by dsimp [θ]; linarith [le_max_left x (0 : ℝ)]
    have hγ : θ < γ := by dsimp [γ]; linarith
    have hγ' : γ < 1 := by dsimp [γ]; linarith
    have hep : Tendsto (fun n => 1 + e n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add he
    have hsep : Tendsto (fun n => 1 - a n * (1 + e n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (ha.mul hep)
    have hlim : Tendsto (fun n => θ * (1 + e n) / (1 - a n * (1 + e n))) atTop (𝓝 θ) := by
      simpa [Pi.div_def] using (hep.const_mul θ).div hsep one_ne_zero
    have hexp : Tendsto (fun n => Real.exp ((1 - γ) * L n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (hL.const_mul_atTop (sub_pos.mpr hγ'))
    have hprod : Tendsto (fun n => (1 - e n) * Real.exp ((1 - γ) * L n)) atTop atTop := by
      apply tendsto_atTop_mono' _ _ (hexp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hoff.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)] with n h
      exact mul_le_mul_of_nonneg_right h.le (Real.exp_pos _).le
    have hr₁ : Tendsto (fun n => 1 / ((1 - e n) * Real.exp ((1 - γ) * L n))) atTop (𝓝 0) := by
      simpa only [one_div, Pi.inv_def] using hprod.inv_tendsto_atTop
    have hr₂ : Tendsto (fun n => (1 - e n)⁻¹ ^ 2 * Real.exp (16 * e n * L n)) atTop (𝓝 1) := by
      have hh : Tendsto (fun n => (16 : ℝ) * (e n * L n)) atTop (𝓝 0) := by
        simpa using heL.const_mul 16
      have he' := Real.continuous_exp.continuousAt.tendsto.comp hh
      simpa [Function.comp_def, mul_assoc] using (hinv.pow 2).mul he'
    have hT : Tendsto (fun n => θ * (1 / ((1 - e n) * Real.exp ((1 - γ) * L n)) +
        (1 - e n)⁻¹ ^ 2 * Real.exp (16 * e n * L n))⁻¹) atTop (𝓝 θ) := by
      have hh : Tendsto (fun n => 1 / ((1 - e n) * Real.exp ((1 - γ) * L n)) +
        (1 - e n)⁻¹ ^ 2 * Real.exp (16 * e n * L n)) atTop (𝓝 1) := by
        simpa using hr₁.add hr₂
      simpa using (hh.inv₀ one_ne_zero).const_mul θ
    filter_upwards [hn', hm.eventually_gt_atTop 1, hlim.eventually_lt_const hγ,
      hT.eventually_const_lt hxθ, hnorm] with n ⟨hn,hg,he'⟩ hm' hγn hθn hnrm
    rw [hnrm]
    obtain ⟨ha', hae, hu, hd⟩ := hfin n hm' hn hg he'
    have hsu := (hupper n hm' ha' hae he' hu).1
    exact hθn.trans_le (cover_tsum_lower hm' ha' hae he' hθ hθ'.le hγn.le _
      (fun _ => probability_nonneg _) hsu hd)
  · intro x hx
    have hU : Tendsto (fun n => (1 - e n)⁻¹ +
        (2 * a n + (1 - e n)⁻¹) / L n) atTop (𝓝 1) := by
      have hh : Tendsto (fun n => 2 * a n + (1 - e n)⁻¹) atTop (𝓝 1) := by
        simpa using (ha.const_mul 2).add hinv
      simpa using hinv.add (hh.div_atTop hL)
    filter_upwards [hn', hm.eventually_gt_atTop 1, hU.eventually_lt_const hx, hnorm]
      with n ⟨hn,hg,he'⟩ hm' hUn hnrm
    rw [hnrm]
    obtain ⟨ha', hae, hu, _⟩ := hfin n hm' hn hg he'
    exact (hupper n hm' ha' hae he' hu).2.trans_lt hUn

end CoverLimit

end Proof_S_arxiv_2304_01145

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_01145.main := by
  intro r s hs hsr
  exact Proof_S_arxiv_2304_01145.cover_limit hs hsr
