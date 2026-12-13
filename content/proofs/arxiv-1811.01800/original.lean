import OMAStatements.S_arxiv_1811_01800
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Order.IntermediateValue


namespace U3PlantedFinite

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

noncomputable def weight (p : ι → ℝ) (s G : Finset ι) : ℝ :=
  ∏ i ∈ s, if i ∈ G then p i else 1 - p i

noncomputable def average (p : ι → ℝ) (s : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  ∑ G ∈ s.powerset, weight p s G * f G

lemma weight_nonneg {p : ι → ℝ} {s G : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) : 0 ≤ weight p s G := by
  apply Finset.prod_nonneg
  intro i hi
  split_ifs <;> have := hp i hi <;> linarith

lemma weight_eq_split (p : ι → ℝ) {s G : Finset ι} (hG : G ⊆ s) :
    weight p s G = (∏ i ∈ G, p i) * ∏ i ∈ s \ G, (1 - p i) := by
  classical
  unfold weight
  rw [Finset.prod_ite]
  have he : s.filter (fun i => i ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hG h, h⟩⟩
  have hc : s.filter (fun i => i ∉ G) = s \ G := by ext i; simp
  rw [he, hc]

lemma sum_weight (p : ι → ℝ) (s : Finset ι) :
    ∑ G ∈ s.powerset, weight p s G = 1 := by
  have h := Finset.prod_add p (fun i => 1 - p i) s
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro G hG
  exact weight_eq_split p (Finset.mem_powerset.mp hG)

lemma average_one (p : ι → ℝ) (s : Finset ι) : average p s (fun _ => 1) = 1 := by
  simp [average, sum_weight]

lemma average_nonneg {p : ι → ℝ} {s : Finset ι} {f : Finset ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hf : ∀ G ⊆ s, 0 ≤ f G) : 0 ≤ average p s f := by
  apply Finset.sum_nonneg
  intro G hG
  exact mul_nonneg (weight_nonneg hp) (hf G (Finset.mem_powerset.mp hG))

lemma average_mono {p : ι → ℝ} {s : Finset ι} {f g : Finset ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hfg : ∀ G ⊆ s, f G ≤ g G) : average p s f ≤ average p s g := by
  apply Finset.sum_le_sum
  intro G hG
  exact mul_le_mul_of_nonneg_left (hfg G (Finset.mem_powerset.mp hG))
    (weight_nonneg hp)

lemma uniform_weight {s G : Finset ι} (p : ℝ) (hG : G ⊆ s) :
    weight (fun _ => p) s G = p ^ G.card * (1 - p) ^ (s.card - G.card) := by
  rw [weight_eq_split _ hG]
  simp [Finset.card_sdiff_of_subset hG]

lemma sum_powerset_union (f : Finset ι → ℝ) {A B : Finset ι}
    (hAB : Disjoint A B) :
    ∑ G ∈ (A ∪ B).powerset, f G =
      ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, f (X ∪ Y) := by
  rw [← Finset.sum_product A.powerset B.powerset (fun xy => f (xy.1 ∪ xy.2))]
  symm
  apply Finset.sum_bij (fun xy _ => xy.1 ∪ xy.2)
  · intro xy hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp hx) (Finset.mem_powerset.mp hy))
  · intro xy hxy zw hzw he
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases Finset.mem_product.mp hzw with ⟨hz, hw⟩
    have hx' := Finset.mem_powerset.mp hx
    have hy' := Finset.mem_powerset.mp hy
    have hz' := Finset.mem_powerset.mp hz
    have hw' := Finset.mem_powerset.mp hw
    have hd := Finset.disjoint_left.mp hAB
    apply Prod.ext <;> ext i
    · have hei := Finset.ext_iff.mp he i
      simp only [Finset.mem_union] at hei
      constructor
      · intro hi
        rcases hei.mp (Or.inl hi) with h | h
        · exact h
        · exact False.elim (hd (hx' hi) (hw' h))
      · intro hi
        rcases hei.mpr (Or.inl hi) with h | h
        · exact h
        · exact False.elim (hd (hz' hi) (hy' h))
    · have hei := Finset.ext_iff.mp he i
      simp only [Finset.mem_union] at hei
      constructor
      · intro hi
        rcases hei.mp (Or.inr hi) with h | h
        · exact False.elim (hd (hz' h) (hy' hi))
        · exact h
      · intro hi
        rcases hei.mpr (Or.inr hi) with h | h
        · exact False.elim (hd (hx' h) (hw' hi))
        · exact h
  · intro G hG
    refine ⟨(G ∩ A, G ∩ B), ?_, ?_⟩
    · simp [Finset.mem_powerset, Finset.inter_subset_right]
    · have hg := Finset.mem_powerset.mp hG
      ext i
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · tauto
      · intro hi
        rcases Finset.mem_union.mp (hg hi) with h | h
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, h⟩
  · intro xy hxy
    rfl

lemma weight_union (p : ι → ℝ) {A B X Y : Finset ι}
    (hAB : Disjoint A B) (hX : X ⊆ A) (hY : Y ⊆ B) :
    weight p (A ∪ B) (X ∪ Y) = weight p A X * weight p B Y := by
  unfold weight
  rw [Finset.prod_union hAB]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ Y := fun h => Finset.disjoint_left.mp hAB hi (hY h)
    simp [hn]
  · apply Finset.prod_congr rfl
    intro i hi
    have hn : i ∉ X := fun h => Finset.disjoint_left.mp hAB (hX h) hi
    simp [hn]

lemma average_union (p : ι → ℝ) (f : Finset ι → ℝ) {A B : Finset ι}
    (hAB : Disjoint A B) :
    average p (A ∪ B) f = average p A (fun X => average p B (fun Y => f (X ∪ Y))) := by
  unfold average
  rw [sum_powerset_union _ hAB]
  apply Finset.sum_congr rfl
  intro X hX
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Y hY
  rw [weight_union p hAB (Finset.mem_powerset.mp hX) (Finset.mem_powerset.mp hY)]
  ring

lemma sum_weight_exp_card (p : ℝ) (s : Finset ι) (t : ℝ) :
    average (fun _ => p) s (fun G => Real.exp (t * G.card)) =
      (1 - p + p * Real.exp t) ^ s.card := by
  unfold average
  have h := Finset.prod_add (fun _ : ι => p * Real.exp t) (fun _ => 1 - p) s
  simp only [Finset.prod_const] at h
  rw [show (1 - p + p * Real.exp t) = p * Real.exp t + (1 - p) by ring, h]
  apply Finset.sum_congr rfl
  intro G hG
  rw [uniform_weight p (Finset.mem_powerset.mp hG)]
  dsimp only
  rw [show t * (G.card : ℝ) = G.card * t by ring, Real.exp_nat_mul, mul_pow]
  simp [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hG)]
  ring

lemma exp_sub_one_sub_le_square {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 - t ≤ t ^ 2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (x := t)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg ht] using ht1)
  exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs, abs_of_nonneg ht] using h)

lemma mgf_le {p t : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ι) :
    average (fun _ => p) s (fun G => Real.exp (t * (G.card - p * s.card))) ≤
      Real.exp ((p * s.card) * (Real.exp t - 1 - t)) := by
  have hfac : 0 ≤ 1 - p + p * Real.exp t := by positivity
  have hbase : 1 - p + p * Real.exp t ≤ Real.exp (p * (Real.exp t - 1)) := by
    have h := Real.add_one_le_exp (p * (Real.exp t - 1))
    linarith
  have hpow := pow_le_pow_left₀ hfac hbase s.card
  have heq : average (fun _ => p) s (fun G => Real.exp (t * (G.card - p * s.card))) =
      Real.exp (-t * (p * s.card)) * (1 - p + p * Real.exp t) ^ s.card := by
    unfold average
    dsimp only
    trans ∑ G ∈ s.powerset,
      weight (fun _ => p) s G * Real.exp (t * G.card) * Real.exp (-t * (p * s.card))
    · apply Finset.sum_congr rfl
      intro G hG
      rw [show t * ((G.card : ℝ) - p * s.card) = t * G.card + -t * (p * s.card) by ring,
        Real.exp_add]
      ring
    · rw [← Finset.sum_mul]
      rw [show (∑ G ∈ s.powerset, weight (fun _ => p) s G * Real.exp (t * G.card)) =
        (1 - p + p * Real.exp t) ^ s.card from sum_weight_exp_card p s t]
      ring
  rw [heq]
  calc
    _ ≤ Real.exp (-t * (p * s.card)) * Real.exp (p * (Real.exp t - 1)) ^ s.card :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

lemma total_variation_event_lower_bound {α : Type*} [Fintype α]
    (p q : α → ℝ) (hnorm : ∑ a, q a = ∑ a, p a) (A : Finset α) :
    (∑ a ∈ A, (q a - p a)) ≤ (∑ a, |q a - p a|) / 2 := by
  classical
  let d : α → ℝ := fun a => q a - p a
  have hd : ∑ a, d a = 0 := by simp [d, Finset.sum_sub_distrib, hnorm]
  have hs := Finset.sum_sdiff (f := d) (Finset.subset_univ A)
  have habs := Finset.sum_sdiff (f := fun a => |d a|) (Finset.subset_univ A)
  have hA : (∑ a ∈ A, d a) ≤ ∑ a ∈ A, |d a| :=
    Finset.sum_le_sum (fun a ha => le_abs_self _)
  have hAc : -(∑ a ∈ Finset.univ \ A, d a) ≤ ∑ a ∈ Finset.univ \ A, |d a| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun a ha => neg_le_abs _)
  change (∑ a ∈ A, d a) ≤ (∑ a, |d a|) / 2
  linarith


lemma average_const (p : ι → ℝ) (s : Finset ι) (c : ℝ) :
    average p s (fun _ => c) = c := by
  unfold average
  rw [← Finset.sum_mul, sum_weight, one_mul]

lemma average_add (p : ι → ℝ) (s : Finset ι) (f g : Finset ι → ℝ) :
    average p s (fun G => f G + g G) = average p s f + average p s g := by
  simp [average, mul_add, Finset.sum_add_distrib]

lemma average_mul_const (p : ι → ℝ) (s : Finset ι) (f : Finset ι → ℝ) (c : ℝ) :
    average p s (fun G => f G * c) = average p s f * c := by
  simp [average, mul_assoc, Finset.sum_mul]

lemma average_const_mul (p : ι → ℝ) (s : Finset ι) (f : Finset ι → ℝ) (c : ℝ) :
    average p s (fun G => c * f G) = c * average p s f := by
  simp [average, ← mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum]

lemma average_sum {κ : Type*} (p : ι → ℝ) (s : Finset ι) (t : Finset κ)
    (f : κ → Finset ι → ℝ) :
    average p s (fun G => ∑ k ∈ t, f k G) = ∑ k ∈ t, average p s (f k) := by
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma average_congr (p : ι → ℝ) (s : Finset ι) {f g : Finset ι → ℝ}
    (hfg : ∀ G ⊆ s, f G = g G) : average p s f = average p s g := by
  apply Finset.sum_congr rfl
  intro G hG
  rw [hfg G (Finset.mem_powerset.mp hG)]

lemma average_independent (p : ι → ℝ) {A B : Finset ι} (hAB : Disjoint A B)
    (f g : Finset ι → ℝ) :
    average p (A ∪ B) (fun G => f (G ∩ A) * g (G ∩ B)) =
      average p A f * average p B g := by
  rw [average_union p _ hAB]
  trans average p A (fun X => f X * average p B g)
  · apply average_congr
    intro X hX
    trans average p B (fun Y => f X * g Y)
    · apply average_congr
      intro Y hY
      have hxa : (X ∪ Y) ∩ A = X := by
        ext i
        have hd := Finset.disjoint_left.mp hAB
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hi | hi, ha⟩
          · exact hi
          · exact False.elim (hd ha (hY hi))
        · intro hi
          exact ⟨Or.inl hi, hX hi⟩
      have hyb : (X ∪ Y) ∩ B = Y := by
        ext i
        have hd := Finset.disjoint_left.mp hAB
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hi | hi, hb⟩
          · exact False.elim (hd (hX hi) hb)
          · exact hi
        · intro hi
          exact ⟨Or.inr hi, hY hi⟩
      rw [hxa, hyb]
    · exact average_const_mul p B g (f X)
  · exact average_mul_const p A f _

lemma average_restrict (p : ι → ℝ) {s A : Finset ι} (hA : A ⊆ s)
    (f : Finset ι → ℝ) :
    average p s (fun G => f (G ∩ A)) = average p A f := by
  have hd : Disjoint A (s \ A) := by
    apply Finset.disjoint_left.mpr
    intro i hi his
    exact (Finset.mem_sdiff.mp his).2 hi
  have hu : A ∪ (s \ A) = s := Finset.union_sdiff_of_subset hA
  have he := average_independent p hd f (fun _ => 1)
  simpa [hu, average_one] using he

lemma indicator_card_upper_tail {p a M : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ι) (hM : 0 < M) (hmu : p * s.card ≤ M)
    (ha : 0 ≤ a) (haM : a ≤ 2 * M) :
    average (fun _ => p) s (fun G => if p * s.card + a ≤ (G.card : ℝ) then 1 else 0) ≤
      Real.exp (-(a ^ 2) / (4 * M)) := by
  classical
  let t := a / (2 * M)
  have ht : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr haM
  have hw : ∀ i ∈ s, 0 ≤ (fun _ : ι => p) i ∧ (fun _ : ι => p) i ≤ 1 :=
    fun _ _ => ⟨hp, hp1⟩
  have hmark :
      average (fun _ => p) s (fun G => if p * s.card + a ≤ (G.card : ℝ) then 1 else 0) *
        Real.exp (t * a) ≤
      average (fun _ => p) s (fun G => Real.exp (t * (G.card - p * s.card))) := by
    rw [← average_mul_const]
    apply average_mono hw
    intro G hG
    split_ifs with hg
    · simp only [one_mul]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith) ht
    · simp only [zero_mul]
      exact Real.exp_nonneg _
  have hbound := mgf_le hp hp1 s (t := t)
  have hmu0 : 0 ≤ p * (s.card : ℝ) := by positivity
  have hsmall := mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_square ht ht1) hmu0
  have hsquare := mul_le_mul_of_nonneg_right hmu (sq_nonneg t)
  have hmgf :
      average (fun _ => p) s (fun G => Real.exp (t * (G.card - p * s.card))) ≤
        Real.exp (M * t ^ 2) :=
    hbound.trans (Real.exp_le_exp.mpr (hsmall.trans hsquare))
  have hid : -(a ^ 2) / (4 * M) + t * a = M * t ^ 2 := by
    dsimp [t]
    field_simp
    ring
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (t * a))).mp
  rw [← Real.exp_add, hid]
  exact hmark.trans hmgf



lemma average_product_of_local (p : ι → ℝ) {s A : Finset ι} (hA : A ⊆ s)
    (f g : Finset ι → ℝ)
    (hf : ∀ G ⊆ s, f G = f (G ∩ A))
    (hg : ∀ G ⊆ s, g G = g (G ∩ (s \ A))) :
    average p s (fun G => f G * g G) = average p s f * average p (s \ A) g := by
  have hd : Disjoint A (s \ A) := by
    apply Finset.disjoint_left.mpr
    intro i hi his
    exact (Finset.mem_sdiff.mp his).2 hi
  have hu : A ∪ (s \ A) = s := Finset.union_sdiff_of_subset hA
  have he := average_independent p hd f g
  rw [hu] at he
  have hfl : average p s f = average p A f := by
    trans average p s (fun G => f (G ∩ A))
    · exact average_congr p s hf
    · exact average_restrict p hA f
  rw [hfl]
  rw [← he]
  apply average_congr
  intro G hG
  rw [hf G hG, hg G hG]

lemma adaptive_tail {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : ι → ℝ) (s : Finset ι) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (state : Finset ι → σ) (exposed : σ → Finset ι)
    (bad : σ → Finset ι → Prop) [∀ a G, Decidable (bad a G)] (ε : ℝ)
    (hexposed : ∀ a, exposed a ⊆ s)
    (hstate : ∀ a G H, G ⊆ s → H ⊆ s →
      G ∩ exposed a = H ∩ exposed a → (state G = a ↔ state H = a))
    (hbad : ∀ a G H, G ⊆ s → H ⊆ s →
      G ∩ (s \ exposed a) = H ∩ (s \ exposed a) → (bad a G ↔ bad a H))
    (hbound : ∀ a, average p (s \ exposed a) (fun G => if bad a G then 1 else 0) ≤ ε) :
    average p s (fun G => if bad (state G) G then 1 else 0) ≤ ε := by
  classical
  let f : σ → Finset ι → ℝ := fun a G => if state G = a then 1 else 0
  let g : σ → Finset ι → ℝ := fun a G => if bad a G then 1 else 0
  have hf a G (hG : G ⊆ s) : f a G = f a (G ∩ exposed a) := by
    have hh := hstate a G (G ∩ exposed a) hG (Finset.inter_subset_left.trans hG)
      (by simp [Finset.inter_assoc])
    simp only [f, hh]
  have hg a G (hG : G ⊆ s) : g a G = g a (G ∩ (s \ exposed a)) := by
    have hh := hbad a G (G ∩ (s \ exposed a)) hG (Finset.inter_subset_left.trans hG)
      (by simp [Finset.inter_assoc])
    simp only [g, hh]
  have hn a : 0 ≤ average p s (f a) := by
    apply average_nonneg hp
    intro G hG
    dsimp [f]
    split_ifs <;> norm_num
  have hnorm : ∑ a : σ, average p s (f a) = 1 := by
    rw [← average_sum]
    trans average p s (fun _ => 1)
    · apply average_congr
      intro G hG
      simp [f, eq_comm]
    · exact average_one p s
  trans ∑ a : σ, average p s (fun G => f a G * g a G)
  · apply le_of_eq
    rw [← average_sum]
    apply average_congr
    intro G hG
    simp only [f, g, ite_mul, one_mul, zero_mul]
    simp
  · calc
      _ = ∑ a : σ, average p s (f a) * average p (s \ exposed a) (g a) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact average_product_of_local p (hexposed a) (f a) (g a) (hf a) (hg a)
      _ ≤ ∑ a : σ, average p s (f a) * ε := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_left (hbound a) (hn a)
      _ = ε := by rw [← Finset.sum_mul, hnorm, one_mul]


lemma adaptive_average_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : ι → ℝ) (s : Finset ι) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (state : Finset ι → σ) (exposed : σ → Finset ι)
    (value : σ → Finset ι → ℝ) (bound : σ → ℝ)
    (hexposed : ∀ a, exposed a ⊆ s)
    (hstate : ∀ a G H, G ⊆ s → H ⊆ s →
      G ∩ exposed a = H ∩ exposed a → (state G = a ↔ state H = a))
    (hvalue : ∀ a G H, G ⊆ s → H ⊆ s →
      G ∩ (s \ exposed a) = H ∩ (s \ exposed a) → value a G = value a H)
    (hbound : ∀ a, average p (s \ exposed a) (value a) ≤ bound a) :
    average p s (fun G => value (state G) G) ≤ average p s (fun G => bound (state G)) := by
  classical
  let f : σ → Finset ι → ℝ := fun a G => if state G = a then 1 else 0
  have hf a G (hG : G ⊆ s) : f a G = f a (G ∩ exposed a) := by
    have hh := hstate a G (G ∩ exposed a) hG (Finset.inter_subset_left.trans hG)
      (by simp [Finset.inter_assoc])
    simp only [f, hh]
  have hv a G (hG : G ⊆ s) : value a G = value a (G ∩ (s \ exposed a)) := by
    exact hvalue a G (G ∩ (s \ exposed a)) hG (Finset.inter_subset_left.trans hG)
      (by simp [Finset.inter_assoc])
  have hn a : 0 ≤ average p s (f a) := by
    apply average_nonneg hp
    intro G hG
    dsimp [f]
    split_ifs <;> norm_num
  trans ∑ a : σ, average p s (fun G => f a G * value a G)
  · apply le_of_eq
    rw [← average_sum]
    apply average_congr
    intro G hG
    simp only [f, ite_mul, one_mul, zero_mul]
    simp
  · calc
      _ = ∑ a : σ, average p s (f a) * average p (s \ exposed a) (value a) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact average_product_of_local p (hexposed a) (f a) (value a) (hf a) (hv a)
      _ ≤ ∑ a : σ, average p s (f a) * bound a := by
        apply Finset.sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_left (hbound a) (hn a)
      _ = average p s (fun G => bound (state G)) := by
        simp_rw [← average_mul_const]
        rw [← average_sum]
        apply average_congr
        intro G hG
        simp only [f, ite_mul, one_mul, zero_mul]
        simp

lemma average_indicator_mem (p : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    average p s (fun G => if i ∈ G then 1 else 0) = p i := by
  classical
  have hh := average_restrict p (Finset.singleton_subset_iff.mpr hi)
    (fun G => if i ∈ G then (1 : ℝ) else 0)
  have he : average p s (fun G => if i ∈ G then 1 else 0) =
      average p s (fun G => if i ∈ G ∩ {i} then 1 else 0) := by simp
  rw [he, hh]
  unfold average
  change (∑ G ∈ (insert i (∅ : Finset ι)).powerset, weight p {i} G * (if i ∈ G then 1 else 0)) = p i
  rw [Finset.sum_powerset_insert (by simp)]
  simp [weight]

lemma average_card_inter (p : ι → ℝ) {s J : Finset ι} (hJ : J ⊆ s) :
    average p s (fun G => ((G ∩ J).card : ℝ)) = ∑ i ∈ J, p i := by
  classical
  have hid G : ((G ∩ J).card : ℝ) = ∑ i ∈ J, if i ∈ G then (1 : ℝ) else 0 := by
    have he : J.filter (fun i => i ∈ G) = G ∩ J := by ext i; simp [and_comm]
    simp only [Finset.sum_boole]
    rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
  simp_rw [hid]
  rw [average_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact average_indicator_mem p (hJ hi)

lemma average_empty (p : ι → ℝ) (s : Finset ι) :
    average p s (fun G => if G = ∅ then 1 else 0) = ∏ i ∈ s, (1 - p i) := by
  classical
  simp [average, mul_ite, weight]

lemma average_nonempty_uniform (p : ℝ) (s : Finset ι) :
    average (fun _ => p) s (fun G => if G.Nonempty then 1 else 0) = 1 - (1 - p) ^ s.card := by
  classical
  have he (G : Finset ι) : (if G.Nonempty then (1 : ℝ) else 0) = 1 - (if G = ∅ then 1 else 0) := by
    by_cases hG : G = ∅ <;> simp [hG, Finset.nonempty_iff_ne_empty]
  simp_rw [he]
  unfold average
  simp_rw [mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, sum_weight]
  have hh := average_empty (fun _ : ι => p) s
  simpa [average] using congrArg (fun x : ℝ => 1 - x) hh

lemma bernoulli_bounds {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * p ≤ (1 - p) ^ m ∧
      (1 - p) ^ m ≤ 1 - (m : ℝ) * p + ((m : ℝ) * (m - 1) / 2) * p ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m hm =>
    have hm0 : 0 ≤ (m : ℝ) := by positivity
    have hp0 : 0 ≤ 1 - p := by linarith
    constructor
    · calc
        1 - (m + 1 : ℕ) * p ≤ (1 - (m : ℝ) * p) * (1 - p) := by
          push_cast
          nlinarith
        _ ≤ (1 - p) ^ m * (1 - p) := mul_le_mul_of_nonneg_right hm.1 hp0
        _ = _ := (pow_succ _ _).symm
    · rw [pow_succ]
      have hneg := mul_le_mul_of_nonneg_left hm.1 hp
      have hid : (1 - p) ^ m * (1 - p) = (1 - p) ^ m - p * (1 - p) ^ m := by ring
      rw [hid]
      push_cast
      nlinarith [hm.2]

lemma poisson_discovery_bounds {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (m : ℝ) * p - ((m : ℝ) * p) ^ 2 / 2 ≤ 1 - (1 - p) ^ m ∧
      1 - (1 - p) ^ m ≤ (m : ℝ) * p := by
  have hh := bernoulli_bounds hp hp1 m
  constructor
  · have hm0 : 0 ≤ (m : ℝ) := by positivity
    nlinarith [sq_nonneg p]
  · linarith [hh.1]


lemma average_sub (p : ι → ℝ) (s : Finset ι) (f g : Finset ι → ℝ) :
    average p s (fun G => f G - g G) = average p s f - average p s g := by
  simp [average, mul_sub, Finset.sum_sub_distrib]

lemma average_sq_sub (p : ι → ℝ) (s : Finset ι) (f : Finset ι → ℝ) (c : ℝ) :
    average p s (fun G => (f G - c) ^ 2) =
      average p s (fun G => f G ^ 2) - 2 * c * average p s f + c ^ 2 := by
  have hid G : (f G - c) ^ 2 = f G ^ 2 - (2 * c) * f G + c ^ 2 := by ring
  simp_rw [hid]
  rw [average_add, average_sub, average_const_mul, average_const]

lemma average_product_sub (p : ι → ℝ) (s : Finset ι) (f g : Finset ι → ℝ) (c d : ℝ) :
    average p s (fun G => (f G - c) * (g G - d)) =
      average p s (fun G => f G * g G) - d * average p s f - c * average p s g + c * d := by
  have hid G : (f G - c) * (g G - d) = f G * g G - d * f G - c * g G + c * d := by ring
  simp_rw [hid]
  rw [average_add, average_sub, average_sub, average_const_mul, average_const_mul, average_const]

lemma average_disjoint (p : ι → ℝ) {s A B : Finset ι}
    (hA : A ⊆ s) (hB : B ⊆ s) (hAB : Disjoint A B) (f g : Finset ι → ℝ) :
    average p s (fun G => f (G ∩ A) * g (G ∩ B)) = average p A f * average p B g := by
  have hh := average_restrict p (Finset.union_subset hA hB)
    (fun G => f (G ∩ A) * g (G ∩ B))
  simpa only [Finset.inter_assoc, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    using hh.trans (average_independent p hAB f g)

lemma average_probability_congr {p q : ι → ℝ} (s : Finset ι) (f : Finset ι → ℝ)
    (hpq : ∀ i ∈ s, p i = q i) : average p s f = average q s f := by
  apply Finset.sum_congr rfl
  intro G hG
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [hpq i hi]

lemma second_moment_sum_indicators {κ : Type*} [DecidableEq κ]
    (p : ι → ℝ) (s : Finset ι) (I : Finset κ)
    (f : κ → Finset ι → ℝ) (q : ℝ)
    (hmean : ∀ i ∈ I, average p s (f i) = q)
    (hsq : ∀ i ∈ I, ∀ G ⊆ s, f i G ^ 2 = f i G)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → average p s (fun G => f i G * f j G) = q ^ 2) :
    average p s (fun G => ((∑ i ∈ I, f i G) - (I.card : ℝ) * q) ^ 2) ≤ (I.card : ℝ) * q := by
  have hid G : ((∑ i ∈ I, f i G) - (I.card : ℝ) * q) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, (f i G - q) * (f j G - q) := by
    have hh : (∑ i ∈ I, (f i G - q)) = (∑ i ∈ I, f i G) - (I.card : ℝ) * q := by
      simp [Finset.sum_sub_distrib]
    rw [← hh, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hid, average_sum]
  calc
    _ ≤ ∑ i ∈ I, q := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.sum_eq_single i]
      · change average p s (fun G => (f i G - q) * (f i G - q)) ≤ q
        simp_rw [← pow_two]
        rw [average_sq_sub, average_congr p s (hsq i hi), hmean i hi]
        nlinarith [sq_nonneg q]
      · intro j hj hji
        rw [average_product_sub, hmean i hi, hmean j hj, hpair i hi j hj hji.symm]
        ring
      · intro hni
        exact False.elim (hni hi)
    _ = _ := by simp

lemma lower_tail_second_moment {p : ι → ℝ} {s : Finset ι}
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) (X : Finset ι → ℝ)
    {μ a V : ℝ} (ha : 0 < a) (hvar : average p s (fun G => (X G - μ) ^ 2) ≤ V) :
    average p s (fun G => if X G ≤ μ - a then 1 else 0) ≤ V / a ^ 2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  rw [← average_mul_const]
  calc
    _ ≤ average p s (fun G => (X G - μ) ^ 2) := by
      apply average_mono hp
      intro G hG
      split_ifs with hg
      · simp only [one_mul]
        have hprod : 0 ≤ (μ - X G - a) * (μ - X G + a) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      · simp only [zero_mul]
        exact sq_nonneg _
    _ ≤ V := hvar


lemma block_mean {κ : Type*} (coord : ι → ℝ) (s : Finset ι)
    (I : Finset κ) (J : κ → Finset ι) (p : ℝ) (m : ℕ)
    (hJ : ∀ i ∈ I, J i ⊆ s) (hcard : ∀ i ∈ I, (J i).card = m)
    (hcoord : ∀ i ∈ I, ∀ e ∈ J i, coord e = p) :
    average coord s (fun G => ∑ i ∈ I, if (G ∩ J i).Nonempty then 1 else 0) =
      (I.card : ℝ) * (1 - (1 - p) ^ m) := by
  classical
  rw [average_sum]
  trans ∑ i ∈ I, (1 - (1 - p) ^ m)
  · apply Finset.sum_congr rfl
    intro i hi
    rw [average_restrict coord (hJ i hi) (fun G => if G.Nonempty then (1 : ℝ) else 0)]
    rw [average_probability_congr (J i) (fun G => if G.Nonempty then (1 : ℝ) else 0)
      (q := fun _ => p) (hcoord i hi)]
    rw [average_nonempty_uniform, hcard i hi]
  · simp [mul_sub]

lemma block_second_moment {κ : Type*} [DecidableEq κ] (coord : ι → ℝ) (s : Finset ι)
    (I : Finset κ) (J : κ → Finset ι) (p : ℝ) (m : ℕ)
    (hJ : ∀ i ∈ I, J i ⊆ s) (hcard : ∀ i ∈ I, (J i).card = m)
    (hcoord : ∀ i ∈ I, ∀ e ∈ J i, coord e = p)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (J i) (J j)) :
    average coord s (fun G =>
      ((∑ i ∈ I, if (G ∩ J i).Nonempty then (1 : ℝ) else 0) -
        (I.card : ℝ) * (1 - (1 - p) ^ m)) ^ 2) ≤
      (I.card : ℝ) * (1 - (1 - p) ^ m) := by
  classical
  let f : κ → Finset ι → ℝ := fun i G => if (G ∩ J i).Nonempty then 1 else 0
  have hmean i (hi : i ∈ I) : average coord s (f i) = 1 - (1 - p) ^ m := by
    dsimp [f]
    rw [average_restrict coord (hJ i hi) (fun G => if G.Nonempty then (1 : ℝ) else 0)]
    rw [average_probability_congr (J i) (fun G => if G.Nonempty then (1 : ℝ) else 0)
      (q := fun _ => p) (hcoord i hi)]
    rw [average_nonempty_uniform, hcard i hi]
  apply second_moment_sum_indicators coord s I f _ hmean
  · intro i hi G hG
    dsimp [f]
    split_ifs <;> norm_num
  · intro i hi j hj hne
    dsimp [f]
    rw [average_disjoint coord (hJ i hi) (hJ j hj) (hdisj i hi j hj hne)
      (fun G => if G.Nonempty then (1 : ℝ) else 0)
      (fun G => if G.Nonempty then (1 : ℝ) else 0)]
    rw [average_probability_congr (J i) (fun G => if G.Nonempty then (1 : ℝ) else 0)
      (q := fun _ => p) (hcoord i hi)]
    rw [average_probability_congr (J j) (fun G => if G.Nonempty then (1 : ℝ) else 0)
      (q := fun _ => p) (hcoord j hj)]
    rw [average_nonempty_uniform, average_nonempty_uniform, hcard i hi, hcard j hj]
    ring

end U3PlantedFinite







namespace U3PlantedBFS

abbrev Edge (n : ℕ) := {uv : Fin n × Fin n // uv.1 < uv.2}
abbrev Graph (n : ℕ) := Finset (Edge n)
abbrev State (n : ℕ) := Finset (Fin n) × Finset (Fin n)

def Adj {n : ℕ} (G : Graph n) (u v : Fin n) : Prop :=
  ∃ e ∈ G, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)

lemma adj_symm {n : ℕ} {G : Graph n} {u v : Fin n} : Adj G u v ↔ Adj G v u := by
  unfold Adj
  constructor <;> rintro ⟨e, he, h | h⟩ <;> exact ⟨e, he, by tauto⟩

lemma adj_irrefl {n : ℕ} {G : Graph n} (u : Fin n) : ¬ Adj G u u := by
  rintro ⟨e, he, h | h⟩ <;> have := e.property <;> simp_all

noncomputable def incident {n : ℕ} (A : Finset (Fin n)) : Finset (Edge n) := by
  classical
  exact Finset.univ.filter fun e => e.val.1 ∈ A ∨ e.val.2 ∈ A

lemma mem_incident {n : ℕ} (e : Edge n) (A : Finset (Fin n)) :
    e ∈ incident A ↔ e.val.1 ∈ A ∨ e.val.2 ∈ A := by
  classical
  simp [incident]

lemma incident_mono {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    incident A ⊆ incident B := by
  intro e he
  simp only [mem_incident] at he ⊢
  exact he.imp (fun h => hAB h) (fun h => hAB h)

lemma inter_restrict {α : Type*} [DecidableEq α] {G H A B : Finset α}
    (hAB : A ⊆ B) (he : G ∩ B = H ∩ B) : G ∩ A = H ∩ A := by
  ext e
  have hh := Finset.ext_iff.mp he e
  simp only [Finset.mem_inter] at hh ⊢
  constructor
  · rintro ⟨hg, ha⟩
    exact ⟨(hh.mp ⟨hg, hAB ha⟩).1, ha⟩
  · rintro ⟨hg, ha⟩
    exact ⟨(hh.mpr ⟨hg, hAB ha⟩).1, ha⟩

lemma adj_local {n : ℕ} {G H : Graph n} {A : Finset (Fin n)}
    (he : G ∩ incident A = H ∩ incident A) {u v : Fin n} (hu : u ∈ A) :
    Adj G u v ↔ Adj H u v := by
  have hmem e (hi : e ∈ incident A) : e ∈ G ↔ e ∈ H := by
    have hh := Finset.ext_iff.mp he e
    simpa [hi] using hh
  constructor
  · rintro ⟨e, hg, h | h⟩
    · have hi : e ∈ incident A := (mem_incident e A).mpr (Or.inl (h.1 ▸ hu))
      exact ⟨e, (hmem e hi).mp hg, Or.inl h⟩
    · have hi : e ∈ incident A := (mem_incident e A).mpr (Or.inr (h.2 ▸ hu))
      exact ⟨e, (hmem e hi).mp hg, Or.inr h⟩
  · rintro ⟨e, hg, h | h⟩
    · have hi : e ∈ incident A := (mem_incident e A).mpr (Or.inl (h.1 ▸ hu))
      exact ⟨e, (hmem e hi).mpr hg, Or.inl h⟩
    · have hi : e ∈ incident A := (mem_incident e A).mpr (Or.inr (h.2 ▸ hu))
      exact ⟨e, (hmem e hi).mpr hg, Or.inr h⟩

noncomputable def next {n : ℕ} (G : Graph n) (A F : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w => w ∉ A ∪ F ∧ ∃ u ∈ F, Adj G u w

lemma mem_next {n : ℕ} (G : Graph n) (A F : Finset (Fin n)) (w : Fin n) :
    w ∈ next G A F ↔ w ∉ A ∪ F ∧ ∃ u ∈ F, Adj G u w := by
  classical
  simp [next]

lemma next_disjoint {n : ℕ} (G : Graph n) (A F : Finset (Fin n)) :
    Disjoint (A ∪ F) (next G A F) := by
  apply Finset.disjoint_left.mpr
  intro w hw hn
  exact ((mem_next G A F w).mp hn).1 hw

lemma next_local {n : ℕ} {G H : Graph n} {A F E : Finset (Fin n)}
    (hFE : F ⊆ E) (he : G ∩ incident E = H ∩ incident E) :
    next G A F = next H A F := by
  ext w
  simp only [mem_next]
  apply and_congr_right
  intro hw
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  exact adj_local he (hFE hu)

noncomputable def state {n : ℕ} (G : Graph n) (v : Fin n) : ℕ → State n
  | 0 => (∅, {v})
  | h + 1 =>
      let x := state G v h
      (x.1 ∪ x.2, next G x.1 x.2)

lemma state_disjoint {n : ℕ} (G : Graph n) (v : Fin n) (h : ℕ) :
    Disjoint (state G v h).1 (state G v h).2 := by
  cases h with
  | zero => simp [state]
  | succ h => exact next_disjoint G _ _

lemma state_explored_mono_step {n : ℕ} (G : Graph n) (v : Fin n) (h : ℕ) :
    (state G v h).1 ⊆ (state G v (h + 1)).1 := by
  exact Finset.subset_union_left

lemma state_frontier_explored_step {n : ℕ} (G : Graph n) (v : Fin n) (h : ℕ) :
    (state G v h).2 ⊆ (state G v (h + 1)).1 := by
  exact Finset.subset_union_right

lemma state_local {n : ℕ} (G H : Graph n) (v : Fin n) (h : ℕ)
    (he : G ∩ incident (state G v h).1 = H ∩ incident (state G v h).1) :
    state G v h = state H v h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hm : incident (state G v h).1 ⊆ incident (state G v (h + 1)).1 :=
      incident_mono (state_explored_mono_step G v h)
    have hp : state G v h = state H v h := ih (inter_restrict hm he)
    simp only [state]
    rw [← hp]
    apply Prod.ext
    · rfl
    · exact next_local (state_frontier_explored_step G v h) he

lemma state_cylinder {n : ℕ} (G H : Graph n) (v : Fin n) (h : ℕ) (x : State n)
    (he : G ∩ incident x.1 = H ∩ incident x.1) :
    state G v h = x ↔ state H v h = x := by
  constructor
  · intro hx
    have hh : state G v h = state H v h := state_local G H v h (by simpa [hx] using he)
    exact hh.symm.trans hx
  · intro hx
    have hh : state H v h = state G v h := state_local H G v h (by simpa [hx] using he.symm)
    exact hh.symm.trans hx


noncomputable def star {n : ℕ} (F : Finset (Fin n)) (w : Fin n) : Finset (Edge n) := by
  classical
  exact Finset.univ.filter fun e =>
    (e.val.1 = w ∧ e.val.2 ∈ F) ∨ (e.val.2 = w ∧ e.val.1 ∈ F)

lemma mem_star {n : ℕ} (F : Finset (Fin n)) (w : Fin n) (e : Edge n) :
    e ∈ star F w ↔ (e.val.1 = w ∧ e.val.2 ∈ F) ∨ (e.val.2 = w ∧ e.val.1 ∈ F) := by
  classical
  simp [star]

def other {n : ℕ} (w : Fin n) (e : Edge n) : Fin n :=
  if e.val.1 = w then e.val.2 else e.val.1

lemma other_mem {n : ℕ} {F : Finset (Fin n)} {w : Fin n} {e : Edge n}
    (he : e ∈ star F w) : other w e ∈ F := by
  rcases (mem_star F w e).mp he with h | h
  · simp [other, h.1, h.2]
  · have hn : e.val.1 ≠ w := by have := e.property; omega
    simp [other, hn, h.2]

lemma other_injective {n : ℕ} {w : Fin n} {e f : Edge n}
    (he : e.val.1 = w ∨ e.val.2 = w) (hf : f.val.1 = w ∨ f.val.2 = w)
    (ho : other w e = other w f) : e = f := by
  have hep := e.property
  have hfp := f.property
  rcases he with he | he <;> rcases hf with hf | hf
  · have hoth : e.val.2 = f.val.2 := by simpa [other, he, hf] using ho
    apply Subtype.ext
    exact Prod.ext (he.trans hf.symm) hoth
  · have hfn : f.val.1 ≠ w := by omega
    have hoth : e.val.2 = f.val.1 := by simpa [other, he, hfn] using ho
    omega
  · have hen : e.val.1 ≠ w := by omega
    have hoth : e.val.1 = f.val.2 := by simpa [other, hen, hf] using ho
    omega
  · have hen : e.val.1 ≠ w := by omega
    have hfn : f.val.1 ≠ w := by omega
    have hoth : e.val.1 = f.val.1 := by simpa [other, hen, hfn] using ho
    apply Subtype.ext
    exact Prod.ext hoth (he.trans hf.symm)

lemma star_card_le {n : ℕ} (F : Finset (Fin n)) (w : Fin n) :
    (star F w).card ≤ F.card := by
  apply Finset.card_le_card_of_injOn (other w)
  · intro e he
    exact other_mem he
  · intro e he f hf ho
    apply other_injective _ _ ho
    · exact ((mem_star F w e).mp he).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    · exact ((mem_star F w f).mp hf).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

def makeEdge {n : ℕ} (u w : Fin n) (huw : u ≠ w) : Edge n :=
  if h : u < w then ⟨(u, w), h⟩ else ⟨(w, u), by change w < u; omega⟩

lemma makeEdge_mem_star {n : ℕ} {F : Finset (Fin n)} {u w : Fin n}
    (hu : u ∈ F) (huw : u ≠ w) : makeEdge u w huw ∈ star F w := by
  rw [mem_star]
  unfold makeEdge
  split_ifs <;> simp [hu]

lemma other_makeEdge {n : ℕ} (u w : Fin n) (huw : u ≠ w) :
    other w (makeEdge u w huw) = u := by
  unfold makeEdge
  split_ifs <;> simp [other, huw]

lemma star_card {n : ℕ} {F : Finset (Fin n)} {w : Fin n} (hw : w ∉ F) :
    (star F w).card = F.card := by
  apply le_antisymm (star_card_le F w)
  have hsur : Set.SurjOn (other w) (star F w) F := by
    intro u hu
    have hn : u ≠ w := by intro h; exact hw (h ▸ hu)
    exact ⟨makeEdge u w hn, makeEdge_mem_star hu hn, other_makeEdge u w hn⟩
  exact Finset.card_le_card_of_surjOn (other w) hsur

lemma stars_disjoint {n : ℕ} {F : Finset (Fin n)} {w z : Fin n}
    (hw : w ∉ F) (hz : z ∉ F) (hwz : w ≠ z) : Disjoint (star F w) (star F z) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  rw [mem_star] at he hf
  rcases he with he | he <;> rcases hf with hf | hf
  · exact hwz (he.1.symm.trans hf.1)
  · exact hw (he.1 ▸ hf.2)
  · exact hz (hf.1 ▸ he.2)
  · exact hwz (he.1.symm.trans hf.1)

lemma star_fresh {n : ℕ} {A F : Finset (Fin n)} {w : Fin n}
    (hAF : Disjoint A F) (hw : w ∉ A ∪ F) : Disjoint (star F w) (incident A) := by
  apply Finset.disjoint_left.mpr
  intro e he hi
  rw [mem_star] at he
  rw [mem_incident] at hi
  have hd := Finset.disjoint_left.mp hAF
  have hwA : w ∉ A := fun h => hw (Finset.mem_union_left _ h)
  rcases he with he | he <;> rcases hi with hi | hi
  · exact hwA (he.1 ▸ hi)
  · exact hd hi he.2
  · exact hd hi he.2
  · exact hwA (he.1 ▸ hi)

lemma next_iff_star_nonempty {n : ℕ} (G : Graph n) (A F : Finset (Fin n)) (w : Fin n) :
    w ∈ next G A F ↔ w ∉ A ∪ F ∧ (G ∩ star F w).Nonempty := by
  rw [mem_next]
  apply and_congr_right
  intro hw
  constructor
  · rintro ⟨u, hu, e, he, hh | hh⟩
    · exact ⟨e, Finset.mem_inter.mpr ⟨he, (mem_star F w e).mpr (Or.inr ⟨hh.2, hh.1 ▸ hu⟩)⟩⟩
    · exact ⟨e, Finset.mem_inter.mpr ⟨he, (mem_star F w e).mpr (Or.inl ⟨hh.1, hh.2 ▸ hu⟩)⟩⟩
  · rintro ⟨e, he⟩
    rcases Finset.mem_inter.mp he with ⟨hg, hs⟩
    rcases (mem_star F w e).mp hs with hs | hs
    · exact ⟨e.val.2, hs.2, e, hg, Or.inr ⟨hs.1, rfl⟩⟩
    · exact ⟨e.val.1, hs.2, e, hg, Or.inl ⟨rfl, hs.1⟩⟩

noncomputable def crossing {n : ℕ} (F R : Finset (Fin n)) : Finset (Edge n) := by
  classical
  exact R.biUnion (star F)

lemma crossing_card_le {n : ℕ} (F R : Finset (Fin n)) :
    (crossing F R).card ≤ R.card * F.card := by
  unfold crossing
  calc
    _ ≤ ∑ w ∈ R, (star F w).card := Finset.card_biUnion_le
    _ ≤ ∑ w ∈ R, F.card := Finset.sum_le_sum (fun w hw => star_card_le F w)
    _ = _ := by simp



lemma mem_crossing {n : ℕ} (F R : Finset (Fin n)) (e : Edge n) :
    e ∈ crossing F R ↔ (e.val.1 ∈ F ∧ e.val.2 ∈ R) ∨ (e.val.2 ∈ F ∧ e.val.1 ∈ R) := by
  classical
  simp only [crossing, Finset.mem_biUnion, mem_star]
  constructor
  · rintro ⟨w, hw, hh | hh⟩
    · exact Or.inr ⟨hh.2, hh.1.symm ▸ hw⟩
    · exact Or.inl ⟨hh.2, hh.1.symm ▸ hw⟩
  · rintro (⟨hF, hR⟩ | ⟨hF, hR⟩)
    · exact ⟨e.val.2, hR, Or.inr ⟨rfl, hF⟩⟩
    · exact ⟨e.val.1, hR, Or.inl ⟨rfl, hF⟩⟩

lemma crossing_symm {n : ℕ} (F R : Finset (Fin n)) : crossing F R = crossing R F := by
  ext e
  simp only [mem_crossing]
  tauto

lemma crossing_card {n : ℕ} {F R : Finset (Fin n)} (hFR : Disjoint F R) :
    (crossing F R).card = R.card * F.card := by
  have hn w (hw : w ∈ R) : w ∉ F := fun h => Finset.disjoint_left.mp hFR h hw
  have hd : (R : Set (Fin n)).PairwiseDisjoint (star F) := by
    intro w hw z hz hwz
    exact stars_disjoint (hn w hw) (hn z hz) hwz
  unfold crossing
  rw [Finset.card_biUnion hd]
  trans ∑ w ∈ R, F.card
  · apply Finset.sum_congr rfl
    intro w hw
    exact star_card (hn w hw)
  · simp

lemma card_inter_crossing {n : ℕ} (G : Graph n) {F R : Finset (Fin n)}
    (hFR : Disjoint F R) :
    (G ∩ crossing F R).card = ∑ w ∈ R, (G ∩ star F w).card := by
  classical
  have he : G ∩ crossing F R = R.biUnion (fun w => G ∩ star F w) := by
    ext e
    simp only [Finset.mem_inter, crossing, Finset.mem_biUnion]
    constructor
    · rintro ⟨hg, w, hw, he⟩
      exact ⟨w, hw, hg, he⟩
    · rintro ⟨w, hw, hg, he⟩
      exact ⟨hg, w, hw, he⟩
  rw [he]
  apply Finset.card_biUnion
  intro w hw z hz hwz
  apply Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
  exact stars_disjoint (fun h => Finset.disjoint_left.mp hFR h hw)
    (fun h => Finset.disjoint_left.mp hFR h hz) hwz

lemma next_card_eq_sum {n : ℕ} (G : Graph n) (A F : Finset (Fin n)) :
    (next G A F).card = ∑ w ∈ Finset.univ \ (A ∪ F),
      if (G ∩ star F w).Nonempty then 1 else 0 := by
  classical
  have he : next G A F = (Finset.univ \ (A ∪ F)).filter
      (fun w => (G ∩ star F w).Nonempty) := by
    ext w
    simp [next_iff_star_nonempty]
  rw [he]
  simp

lemma next_card_le_crossing {n : ℕ} (G : Graph n) (A F : Finset (Fin n)) :
    (next G A F).card ≤ (G ∩ crossing F (Finset.univ \ (A ∪ F))).card := by
  classical
  have hd : Disjoint F (Finset.univ \ (A ∪ F)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ hw)
  rw [next_card_eq_sum, card_inter_crossing G hd]
  apply Finset.sum_le_sum
  intro w hw
  split_ifs with h
  · exact Finset.card_pos.mpr h
  · exact Nat.zero_le _

lemma next_depends_fresh {n : ℕ} {G H : Graph n} {A F : Finset (Fin n)}
    (hAF : Disjoint A F)
    (he : G ∩ (Finset.univ \ incident A) = H ∩ (Finset.univ \ incident A)) :
    next G A F = next H A F := by
  classical
  ext w
  simp only [next_iff_star_nonempty]
  apply and_congr_right
  intro hw
  have hs : star F w ⊆ Finset.univ \ incident A := by
    intro e hm
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hi => Finset.disjoint_left.mp (star_fresh hAF hw) hm hi⟩
  rw [inter_restrict hs he]

end U3PlantedBFS




namespace U3PlantedTree

open scoped BigOperators

def start (j : ℕ) : ℕ := ∑ k ∈ Finset.range j, 4 ^ k
def treeSize (h : ℕ) : ℕ := start (h + 1)

lemma start_zero : start 0 = 0 := by simp [start]
lemma start_succ (j : ℕ) : start (j + 1) = start j + 4 ^ j := by
  simp [start, Finset.sum_range_succ]

lemma start_scale (j : ℕ) : start (j + 1) = 4 * start j + 1 := by
  induction j with
  | zero => simp [start_succ, start_zero]
  | succ j ih =>
    rw [start_succ j] at ih
    rw [start_succ (j + 1), start_succ j, pow_succ]
    nlinarith

lemma start_mono : Monotone start := by
  apply monotone_nat_of_le_succ
  intro j
  rw [start_succ]
  exact Nat.le_add_right _ _

lemma treeSize_pos (h : ℕ) : 0 < treeSize h := by
  rw [treeSize, start_scale]
  omega

def parentOf {K : ℕ} (i j : Fin K) : Prop :=
  0 < j.val ∧ i.val = (j.val - 1) / 4

noncomputable def level (h j : ℕ) : Finset (Fin (treeSize h)) := by
  classical
  exact Finset.univ.filter fun i => start j ≤ i.val ∧ i.val < start (j + 1)

noncomputable def seenBefore (h j : ℕ) : Finset (Fin (treeSize h)) := by
  classical
  exact Finset.univ.filter fun i => i.val < start j

lemma mem_level {h j : ℕ} (i : Fin (treeSize h)) :
    i ∈ level h j ↔ start j ≤ i.val ∧ i.val < start (j + 1) := by
  classical
  simp [level]

lemma mem_seenBefore {h j : ℕ} (i : Fin (treeSize h)) :
    i ∈ seenBefore h j ↔ i.val < start j := by
  classical
  simp [seenBefore]

lemma level_card {h j : ℕ} (hj : j ≤ h) : (level h j).card = 4 ^ j := by
  classical
  have hupper : start (j + 1) ≤ treeSize h := start_mono (Nat.add_le_add_right hj 1)
  let f : ∀ r ∈ Finset.range (4 ^ j), Fin (treeSize h) := fun r hr =>
    ⟨start j + r, lt_of_lt_of_le (by have hh := Finset.mem_range.mp hr; rw [start_succ]; omega) hupper⟩
  have hc : (Finset.range (4 ^ j)).card = (level h j).card := by
    apply Finset.card_bij f
    · intro r hr
      rw [mem_level]
      dsimp [f]
      rw [start_succ]
      have hh := Finset.mem_range.mp hr
      omega
    · intro r hr s hs he
      have hh := congrArg Fin.val he
      dsimp [f] at hh
      omega
    · intro i hi
      rcases (mem_level i).mp hi with ⟨hlo, hhi⟩
      refine ⟨i.val - start j, ?_, ?_⟩
      · rw [Finset.mem_range]
        rw [start_succ] at hhi
        omega
      · apply Fin.ext
        dsimp [f]
        omega
  simpa using hc.symm

lemma parent_lt {K : ℕ} {i j : Fin K} (hij : parentOf i j) : i.val < j.val := by
  rcases hij with ⟨hj, hi⟩
  omega

lemma parent_level {h j : ℕ} {i k : Fin (treeSize h)} (hik : parentOf i k) :
    i ∈ level h j ↔ k ∈ level h (j + 1) := by
  rcases hik with ⟨hk, hi⟩
  have hs := start_scale j
  have ht := start_scale (j + 1)
  simp only [mem_level]
  omega

lemma seenBefore_succ (h j : ℕ) : seenBefore h (j + 1) = seenBefore h j ∪ level h j := by
  classical
  have hs := start_mono (Nat.le_succ j)
  change start j ≤ start (j + 1) at hs
  ext i
  simp only [mem_seenBefore, Finset.mem_union, mem_level]
  omega

lemma seenBefore_zero (h : ℕ) : seenBefore h 0 = ∅ := by
  classical
  ext i
  simp [mem_seenBefore, start_zero]

lemma seenBefore_level_disjoint (h j : ℕ) : Disjoint (seenBefore h j) (level h j) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rw [mem_seenBefore] at hi
  rw [mem_level] at hj
  omega

def root (h : ℕ) : Fin (treeSize h) := ⟨0, treeSize_pos h⟩

lemma level_zero (h : ℕ) : level h 0 = {root h} := by
  classical
  ext i
  simp only [mem_level, start_zero, start_succ, pow_zero, zero_add, zero_le, true_and,
    Finset.mem_singleton]
  constructor
  · intro hi
    apply Fin.ext
    dsimp [root]
    omega
  · intro hi
    subst i
    norm_num [root]

noncomputable def children {K : ℕ} (i : Fin K) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter (parentOf i)

noncomputable def parents {K : ℕ} (i : Fin K) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter (fun j => parentOf j i)

lemma children_card_le {K : ℕ} (i : Fin K) : (children i).card ≤ 4 := by
  classical
  have hc : (children i).card ≤ (Finset.range 4).card := by
    apply Finset.card_le_card_of_injOn (fun j : Fin K => (j.val - 1) % 4)
    · intro j hj
      change (j.val - 1) % 4 ∈ Finset.range 4
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro j hj k hk he
      have hh : parentOf i j := by simpa [children] using hj
      have hh' : parentOf i k := by simpa [children] using hk
      change (j.val - 1) % 4 = (k.val - 1) % 4 at he
      apply Fin.ext
      rcases hh with ⟨hj0, hij⟩
      rcases hh' with ⟨hk0, hik⟩
      omega
  simpa using hc

lemma parents_card_le {K : ℕ} (i : Fin K) : (parents i).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro j hj k hk
  have hh : parentOf j i := by simpa [parents] using hj
  have hh' : parentOf k i := by simpa [parents] using hk
  apply Fin.ext
  exact hh.2.trans hh'.2.symm

lemma neighbors_card_le {K : ℕ} (i : Fin K) : (children i ∪ parents i).card ≤ 5 := by
  have h := Finset.card_union_le (children i) (parents i)
  have hc := children_card_le i
  have hp := parents_card_le i
  omega

end U3PlantedTree

namespace U3PlantedMass

open scoped BigOperators
open U3PlantedFinite U3PlantedBFS

noncomputable def forceProb {n : ℕ} (p : ℝ) (P : Graph n) (e : Edge n) : ℝ := by
  classical
  exact if e ∈ P then 1 else p

lemma forceProb_bounds {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : Graph n)
    (e : Edge n) : 0 ≤ forceProb p P e ∧ forceProb p P e ≤ 1 := by
  classical
  by_cases h : e ∈ P <;> simp [forceProb, h, hp, hp1]

lemma weight_force {n : ℕ} (p : ℝ) (P G : Graph n) :
    weight (forceProb p P) Finset.univ G =
      if P ⊆ G then p ^ (G \ P).card *
        (1 - p) ^ (Fintype.card (Edge n) - G.card) else 0 := by
  classical
  by_cases hP : P ⊆ G
  · rw [if_pos hP, weight_eq_split _ (Finset.subset_univ G)]
    have hfirst : (∏ e ∈ G, forceProb p P e) = p ^ (G \ P).card := by
      simp only [forceProb, Finset.prod_ite, Finset.prod_const, one_pow, one_mul,
        ← Finset.sdiff_eq_filter]
    have hlast : (∏ e ∈ Finset.univ \ G, (1 - forceProb p P e)) =
        (1 - p) ^ (Finset.univ \ G).card := by
      trans ∏ e ∈ Finset.univ \ G, (1 - p)
      · apply Finset.prod_congr rfl
        intro e he
        have hn : e ∉ P := fun h => (Finset.mem_sdiff.mp he).2 (hP h)
        simp [forceProb, hn]
      · simp
    rw [hfirst, hlast]
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ G)]
  · rw [if_neg hP]
    obtain ⟨e, heP, heG⟩ := Finset.not_subset.mp hP
    unfold weight
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [heG, forceProb, heP]

lemma average_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (f : Finset ι → ℝ) :
    average p Finset.univ f = ∑ G : Finset ι, weight p Finset.univ G * f G := by
  classical
  have he : (Finset.univ : Finset ι).powerset = Finset.univ := by
    ext G
    simp
  simp [average, he]

lemma sum_conditional_mass {n : ℕ} (p : ℝ) (P : Graph n) :
    (∑ G : Graph n, if P ⊆ G then p ^ (G \ P).card *
      (1 - p) ^ (Fintype.card (Edge n) - G.card) else 0) = 1 := by
  have h := average_one (forceProb p P) Finset.univ
  rw [average_univ] at h
  simpa only [weight_force, mul_one] using h

lemma sum_null_mass {n : ℕ} (p : ℝ) :
    (∑ G : Graph n, p ^ G.card * (1 - p) ^ (Fintype.card (Edge n) - G.card)) = 1 := by
  have h := average_one (fun _ : Edge n => p) Finset.univ
  rw [average_univ] at h
  simpa only [uniform_weight p (Finset.subset_univ _), Finset.card_univ, mul_one] using h

lemma row_force_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (P : Graph n) (d : ℕ)
    (hdegree : ∀ u : Fin n, (P ∩ star Finset.univ u).card ≤ d) (u : Fin n) :
    (∑ e ∈ star Finset.univ u, forceProb p P e) ≤ p * n + d := by
  classical
  have hterms e : forceProb p P e ≤ p + (if e ∈ P then (1 : ℝ) else 0) := by
    by_cases he : e ∈ P <;> simp [forceProb, he] <;> linarith
  have hcard : (star (Finset.univ : Finset (Fin n)) u).card ≤ n := by
    simpa using star_card_le (Finset.univ : Finset (Fin n)) u
  have hsum : (∑ e ∈ star Finset.univ u, if e ∈ P then (1 : ℝ) else 0) =
      ((P ∩ star Finset.univ u).card : ℝ) := by
    simp [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
  calc
    _ ≤ ∑ e ∈ star Finset.univ u, (p + if e ∈ P then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun e he => hterms e)
    _ = p * (star Finset.univ u).card + (P ∩ star Finset.univ u).card := by
      rw [Finset.sum_add_distrib, hsum]
      simp [mul_comm]
    _ ≤ p * n + d := by
      have hdc : ((P ∩ star Finset.univ u).card : ℝ) ≤ d := by exact_mod_cast hdegree u
      have hcc : ((star Finset.univ u).card : ℝ) ≤ n := by exact_mod_cast hcard
      nlinarith

end U3PlantedMass

namespace U3PlantedEmbedding

open U3PlantedBFS U3PlantedTree

abbrev Planting (h n : ℕ) := Fin (treeSize h) ↪ Fin n

noncomputable def plantedEdges {h n : ℕ} (f : Planting h n) : Graph n := by
  classical
  exact Finset.univ.filter fun e => ∃ i j, parentOf i j ∧
    ((f i = e.val.1 ∧ f j = e.val.2) ∨ (f i = e.val.2 ∧ f j = e.val.1))

lemma mem_plantedEdges {h n : ℕ} (f : Planting h n) (e : Edge n) :
    e ∈ plantedEdges f ↔ ∃ i j, parentOf i j ∧
      ((f i = e.val.1 ∧ f j = e.val.2) ∨ (f i = e.val.2 ∧ f j = e.val.1)) := by
  classical
  simp [plantedEdges]

noncomputable def vertices {h n : ℕ} (f : Planting h n) : Finset (Fin n) := by
  classical
  exact Finset.univ.image f

lemma planted_endpoints {h n : ℕ} {f : Planting h n} {e : Edge n}
    (he : e ∈ plantedEdges f) : e.val.1 ∈ vertices f ∧ e.val.2 ∈ vertices f := by
  classical
  rcases (mem_plantedEdges f e).mp he with ⟨i, j, hp, hh | hh⟩
  · exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hh.1⟩,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hh.2⟩⟩
  · exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hh.2⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hh.1⟩⟩

lemma adj_planted_parent {h n : ℕ} (f : Planting h n) {i j : Fin (treeSize h)}
    (hp : parentOf i j) : Adj (plantedEdges f) (f i) (f j) := by
  classical
  have hij : i ≠ j := by intro he; have hh := parent_lt hp; simp [he] at hh
  have hne : f i ≠ f j := fun hh => hij (f.injective hh)
  let e := makeEdge (f i) (f j) hne
  have hv : (f i = e.val.1 ∧ f j = e.val.2) ∨ (f i = e.val.2 ∧ f j = e.val.1) := by
    dsimp [e, makeEdge]
    split_ifs <;> simp
  have he : e ∈ plantedEdges f := (mem_plantedEdges f e).mpr ⟨i, j, hp, hv⟩
  refine ⟨e, he, ?_⟩
  exact hv.elim (fun hh => Or.inl ⟨hh.1.symm, hh.2.symm⟩)
    (fun hh => Or.inr ⟨hh.2.symm, hh.1.symm⟩)

lemma adj_planted_iff {h n : ℕ} (f : Planting h n) (i : Fin (treeSize h)) (w : Fin n) :
    Adj (plantedEdges f) (f i) w ↔
      ∃ j, w = f j ∧ (parentOf i j ∨ parentOf j i) := by
  constructor
  · rintro ⟨e, he, hadj⟩
    rcases (mem_plantedEdges f e).mp he with ⟨a, b, hp, hh | hh⟩
    · rcases hadj with ha | ha
      · have heq : a = i := f.injective (hh.1.trans ha.1)
        subst a
        exact ⟨b, (hh.2.trans ha.2).symm, Or.inl hp⟩
      · have heq : b = i := f.injective (hh.2.trans ha.2)
        subst b
        exact ⟨a, (hh.1.trans ha.1).symm, Or.inr hp⟩
    · rcases hadj with ha | ha
      · have heq : b = i := f.injective (hh.2.trans ha.1)
        subst b
        exact ⟨a, (hh.1.trans ha.2).symm, Or.inr hp⟩
      · have heq : a = i := f.injective (hh.1.trans ha.2)
        subst a
        exact ⟨b, (hh.2.trans ha.1).symm, Or.inl hp⟩
  · rintro ⟨j, rfl, hp | hp⟩
    · exact adj_planted_parent f hp
    · exact adj_symm.mpr (adj_planted_parent f hp)

lemma adj_of_star_other {n : ℕ} {G : Graph n} {F : Finset (Fin n)} {w : Fin n} {e : Edge n}
    (he : e ∈ G) (hs : e ∈ star F w) : Adj G w (other w e) := by
  rcases (mem_star F w e).mp hs with hs | hs
  · simp only [other, if_pos hs.1]
    exact ⟨e, he, Or.inl ⟨hs.1, rfl⟩⟩
  · have hn : e.val.1 ≠ w := by have := e.property; omega
    simp only [other, if_neg hn]
    exact ⟨e, he, Or.inr ⟨rfl, hs.1⟩⟩

lemma planted_degree_le {h n : ℕ} (f : Planting h n) (w : Fin n) :
    (plantedEdges f ∩ star Finset.univ w).card ≤ 5 := by
  classical
  by_cases hw : w ∈ vertices f
  · rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    have hmap : Set.MapsTo (other (f i)) (↑(plantedEdges f ∩ star Finset.univ (f i)) : Set (Edge n))
        (↑((children i ∪ parents i).image f) : Set (Fin n)) := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨hP, hstar⟩
      have ha := adj_of_star_other hP hstar
      rcases (adj_planted_iff f i _).mp ha with ⟨j, hj, hp⟩
      refine Finset.mem_image.mpr ⟨j, ?_, hj.symm⟩
      simpa only [Finset.mem_union, children, parents, Finset.mem_filter,
        Finset.mem_univ, true_and] using hp
    have hinj : (↑(plantedEdges f ∩ star Finset.univ (f i)) : Set (Edge n)).InjOn (other (f i)) := by
      intro e he g hg ho
      have hse := (mem_star Finset.univ (f i) e).mp (Finset.mem_inter.mp he).2
      have hsg := (mem_star Finset.univ (f i) g).mp (Finset.mem_inter.mp hg).2
      exact other_injective (hse.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1))
        (hsg.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)) ho
    exact (Finset.card_le_card_of_injOn _ hmap hinj).trans
      (Finset.card_image_le.trans (neighbors_card_le i))
  · have he : plantedEdges f ∩ star Finset.univ w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      rcases Finset.mem_inter.mp he with ⟨hp, hs⟩
      have hend := planted_endpoints hp
      rcases (mem_star Finset.univ w e).mp hs with hs | hs
      · exact hw (hs.1 ▸ hend.1)
      · exact hw (hs.1 ▸ hend.2)
    simp [he]

lemma vertices_card {h n : ℕ} (f : Planting h n) : (vertices f).card = treeSize h := by
  classical
  simp [vertices, Finset.card_image_of_injective _ f.injective]

end U3PlantedEmbedding

namespace U3PlantedInvariant

open U3PlantedBFS U3PlantedTree U3PlantedEmbedding

lemma mem_image_embedding {h n : ℕ} (f : Planting h n) (S : Finset (Fin (treeSize h)))
    (i : Fin (treeSize h)) : f i ∈ S.image f ↔ i ∈ S := by
  classical
  constructor
  · intro hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, he⟩
    have hh := f.injective he
    simpa [hh] using hj
  · exact Finset.mem_image_of_mem f

noncomputable def Good {h n : ℕ} (f : Planting h n) (j : ℕ) (x : State n) : Prop :=
  x.1 ∩ vertices f = (seenBefore h j).image f ∧
    x.2 ∩ vertices f = (level h j).image f

noncomputable instance decidableGood {h n : ℕ} (f : Planting h n) (j : ℕ) (x : State n) :
    Decidable (Good f j x) := Classical.propDecidable _

lemma image_subset_vertices {h n : ℕ} (f : Planting h n) (S : Finset (Fin (treeSize h))) :
    S.image f ⊆ vertices f := by
  classical
  exact Finset.image_subset_image (Finset.subset_univ S)

lemma known_eq {h n j : ℕ} {f : Planting h n} {A F : Finset (Fin n)}
    (hg : Good f j (A, F)) :
    (A ∪ F) ∩ vertices f = (seenBefore h (j + 1)).image f := by
  classical
  rw [Finset.union_inter_distrib_right, hg.1, hg.2, ← Finset.image_union, ← seenBefore_succ]

lemma known_mem_iff {h n j : ℕ} {f : Planting h n} {A F : Finset (Fin n)}
    (hg : Good f j (A, F)) (i : Fin (treeSize h)) :
    f i ∈ A ∪ F ↔ i.val < start (j + 1) := by
  classical
  have ht : f i ∈ vertices f := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have he := Finset.ext_iff.mp (known_eq hg) (f i)
  simpa only [Finset.mem_inter, ht, and_true, mem_image_embedding, mem_seenBefore] using he

lemma frontier_mem_iff {h n j : ℕ} {f : Planting h n} {A F : Finset (Fin n)}
    (hg : Good f j (A, F)) (i : Fin (treeSize h)) : f i ∈ F ↔ i ∈ level h j := by
  classical
  have ht : f i ∈ vertices f := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have he := Finset.ext_iff.mp hg.2 (f i)
  simpa only [Finset.mem_inter, ht, and_true, mem_image_embedding] using he

noncomputable def extraEdges {n : ℕ} (P : Graph n) (T A F : Finset (Fin n)) (G : Graph n) : Graph n :=
  (G \ P) ∩ crossing F (T \ (A ∪ F))

lemma adj_no_extra {n : ℕ} {P G : Graph n} {T A F : Finset (Fin n)}
    (hex : extraEdges P T A F G = ∅) {u w : Fin n}
    (hu : u ∈ F) (hw : w ∈ T) (hwo : w ∉ A ∪ F) (hadj : Adj G u w) : Adj P u w := by
  classical
  rcases hadj with ⟨e, heG, hh⟩
  have heP : e ∈ P := by
    by_contra hn
    have hc : e ∈ crossing F (T \ (A ∪ F)) := by
      rw [mem_crossing]
      rcases hh with hh | hh
      · rw [hh.1, hh.2]
        exact Or.inl ⟨hu, Finset.mem_sdiff.mpr ⟨hw, hwo⟩⟩
      · rw [hh.1, hh.2]
        exact Or.inr ⟨hu, Finset.mem_sdiff.mpr ⟨hw, hwo⟩⟩
    have hm : e ∈ extraEdges P T A F G :=
      Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨heG, hn⟩, hc⟩
    rw [hex] at hm
    simpa using hm
  exact ⟨e, heP, hh⟩

lemma adj_mono {n : ℕ} {P G : Graph n} (hPG : P ⊆ G) {u w : Fin n}
    (h : Adj P u w) : Adj G u w := by
  rcases h with ⟨e, he, hh⟩
  exact ⟨e, hPG he, hh⟩

lemma good_step {h n j : ℕ} (f : Planting h n) (G : Graph n)
    {A F : Finset (Fin n)} (hPG : plantedEdges f ⊆ G) (hg : Good f j (A, F))
    (hex : extraEdges (plantedEdges f) (vertices f) A F G = ∅) :
    Good f (j + 1) (A ∪ F, next G A F) := by
  classical
  refine ⟨known_eq hg, ?_⟩
  apply Finset.Subset.antisymm
  · intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hwn, hwT⟩
    rcases Finset.mem_image.mp hwT with ⟨i, hi, rfl⟩
    rcases (mem_next G A F (f i)).mp hwn with ⟨hin, u, hu, hau⟩
    have hap := adj_no_extra hex hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hin hau
    have has : Adj (plantedEdges f) (f i) u := adj_symm.mp hap
    rcases (adj_planted_iff f i u).mp has with ⟨k, rfl, hp | hp⟩
    · have hk := (frontier_mem_iff hg k).mp hu
      have hil : ¬ i.val < start (j + 1) := fun hh => hin ((known_mem_iff hg i).mpr hh)
      have hlt := parent_lt hp
      have hku := (mem_level k).mp hk
      omega
    · have hk := (frontier_mem_iff hg k).mp hu
      have hil := (parent_level hp).mp hk
      exact Finset.mem_image.mpr ⟨i, hil, rfl⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    have hil := (mem_level i).mp hi
    have hstart := start_scale j
    have hi0 : 0 < i.val := by omega
    let k : Fin (treeSize h) := ⟨(i.val - 1) / 4, by have := i.isLt; omega⟩
    have hp : parentOf k i := ⟨hi0, rfl⟩
    have hk : k ∈ level h j := (parent_level hp).mpr hi
    have hFk : f k ∈ F := (frontier_mem_iff hg k).mpr hk
    have hin : f i ∉ A ∪ F := by
      intro him
      have hx := (known_mem_iff hg i).mp him
      omega
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    exact (mem_next G A F (f i)).mpr ⟨hin, f k, hFk, adj_mono hPG (adj_planted_parent f hp)⟩

lemma good_zero {h n : ℕ} (f : Planting h n) (G : Graph n) :
    Good f 0 (state G (f (root h)) 0) := by
  classical
  have ht : f (root h) ∈ vertices f := Finset.mem_image.mpr ⟨root h, Finset.mem_univ _, rfl⟩
  simp [Good, state, seenBefore_zero, level_zero, ht]

lemma good_of_no_extra {h n : ℕ} (f : Planting h n) (G : Graph n)
    (hPG : plantedEdges f ⊆ G) (t : ℕ)
    (hex : ∀ j < t, extraEdges (plantedEdges f) (vertices f)
      (state G (f (root h)) j).1 (state G (f (root h)) j).2 G = ∅) :
    Good f t (state G (f (root h)) t) := by
  induction t with
  | zero => exact good_zero f G
  | succ t ih =>
    have hp := ih (fun j hj => hex j (Nat.lt_succ_of_lt hj))
    exact good_step f G hPG hp (hex t (Nat.lt_succ_self t))

lemma final_leaves_subset {h n : ℕ} (f : Planting h n) (G : Graph n)
    {A F : Finset (Fin n)} (hPG : plantedEdges f ⊆ G) (hpos : 0 < h)
    (hg : Good f (h - 1) (A, F)) : (level h h).image f ⊆ next G A F := by
  classical
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
  have hh : h - 1 + 1 = h := by omega
  have hil := (mem_level i).mp hi
  have hs := start_scale (h - 1)
  rw [hh] at hs
  have hi0 : 0 < i.val := by omega
  let k : Fin (treeSize h) := ⟨(i.val - 1) / 4, by have := i.isLt; omega⟩
  have hp : parentOf k i := ⟨hi0, rfl⟩
  have hk : k ∈ level h (h - 1) := by
    apply (parent_level hp).mpr
    simpa only [hh] using hi
  have hFk := (frontier_mem_iff hg k).mpr hk
  have hin : f i ∉ A ∪ F := by
    intro him
    have hx := (known_mem_iff hg i).mp him
    rw [hh] at hx
    omega
  exact (mem_next G A F (f i)).mpr ⟨hin, f k, hFk, adj_mono hPG (adj_planted_parent f hp)⟩

end U3PlantedInvariant

namespace U3PlantedExposure

open scoped BigOperators
open U3PlantedFinite U3PlantedBFS

lemma star_mono {n : ℕ} {F R : Finset (Fin n)} (hFR : F ⊆ R) (w : Fin n) :
    star F w ⊆ star R w := by
  intro e he
  rw [mem_star] at he ⊢
  exact he.elim (fun h => Or.inl ⟨h.1, hFR h.2⟩) (fun h => Or.inr ⟨h.1, hFR h.2⟩)

lemma sum_crossing_le_rows {n : ℕ} (coord : Edge n → ℝ)
    (hc : ∀ e, 0 ≤ coord e) {F R : Finset (Fin n)} (hFR : Disjoint F R) :
    (∑ e ∈ crossing F R, coord e) ≤ ∑ u ∈ F, ∑ e ∈ star Finset.univ u, coord e := by
  classical
  have hd : (F : Set (Fin n)).PairwiseDisjoint (star R) := by
    intro u hu v hv huv
    apply stars_disjoint
    · exact fun h => Finset.disjoint_left.mp hFR hu h
    · exact fun h => Finset.disjoint_left.mp hFR hv h
    · exact huv
  rw [crossing_symm, crossing, Finset.sum_biUnion hd]
  apply Finset.sum_le_sum
  intro u hu
  apply Finset.sum_le_sum_of_subset_of_nonneg (star_mono (Finset.subset_univ R) u)
  intro e he hn
  exact hc e

lemma crossing_fresh_subset {n : ℕ} {A F : Finset (Fin n)} (hAF : Disjoint A F) :
    crossing F (Finset.univ \ (A ∪ F)) ⊆ Finset.univ \ incident A := by
  classical
  intro e he
  change e ∈ (Finset.univ \ (A ∪ F)).biUnion (star F) at he
  rcases Finset.mem_biUnion.mp he with ⟨w, hw, hs⟩
  have hwo := (Finset.mem_sdiff.mp hw).2
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    fun hi => Finset.disjoint_left.mp (star_fresh hAF hwo) hs hi⟩

lemma next_average_le {n : ℕ} (coord : Edge n → ℝ)
    (hc : ∀ e, 0 ≤ coord e ∧ coord e ≤ 1) (C : ℝ)
    (hrow : ∀ u : Fin n, (∑ e ∈ star Finset.univ u, coord e) ≤ C)
    {A F : Finset (Fin n)} (hAF : Disjoint A F) :
    average coord (Finset.univ \ incident A) (fun G => ((next G A F).card : ℝ)) ≤
      C * (F.card : ℝ) := by
  classical
  have hFR : Disjoint F (Finset.univ \ (A ∪ F)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_right _ hw)
  calc
    _ ≤ average coord (Finset.univ \ incident A)
        (fun G => ((G ∩ crossing F (Finset.univ \ (A ∪ F))).card : ℝ)) := by
      apply average_mono (fun e he => hc e)
      intro G hG
      exact_mod_cast next_card_le_crossing G A F
    _ = ∑ e ∈ crossing F (Finset.univ \ (A ∪ F)), coord e :=
      average_card_inter coord (crossing_fresh_subset hAF)
    _ ≤ ∑ u ∈ F, ∑ e ∈ star Finset.univ u, coord e :=
      sum_crossing_le_rows coord (fun e => (hc e).1) hFR
    _ ≤ ∑ u ∈ F, C := Finset.sum_le_sum (fun u hu => hrow u)
    _ = _ := by simp [mul_comm]

noncomputable def newCount {n : ℕ} (x : State n) (G : Graph n) : ℝ := by
  classical
  exact if Disjoint x.1 x.2 then ((next G x.1 x.2).card : ℝ) else 0

lemma frontier_average_step {n : ℕ} (coord : Edge n → ℝ)
    (hc : ∀ e, 0 ≤ coord e ∧ coord e ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ u : Fin n, (∑ e ∈ star Finset.univ u, coord e) ≤ C)
    (v : Fin n) (h : ℕ) :
    average coord Finset.univ (fun G => ((state G v (h + 1)).2.card : ℝ)) ≤
      C * average coord Finset.univ (fun G => ((state G v h).2.card : ℝ)) := by
  classical
  have had := adaptive_average_le coord Finset.univ (fun e he => hc e)
    (fun G => state G v h) (fun x => incident x.1) newCount
    (fun x => C * (x.2.card : ℝ))
    (fun _ => Finset.subset_univ _)
    (fun x G H hG hH he => state_cylinder G H v h x he)
    (by
      intro x G H hG hH he
      by_cases hd : Disjoint x.1 x.2
      · simp only [newCount, if_pos hd]
        rw [next_depends_fresh hd he]
      · simp [newCount, hd])
    (by
      intro x
      change average coord (Finset.univ \ incident x.1) (fun G => newCount x G) ≤ C * (x.2.card : ℝ)
      by_cases hd : Disjoint x.1 x.2
      · simpa only [newCount, if_pos hd] using next_average_le coord hc C hrow hd
      · simp only [newCount, if_neg hd, average_const]
        positivity)
  have he : average coord Finset.univ (fun G => newCount (state G v h) G) =
      average coord Finset.univ (fun G => ((state G v (h + 1)).2.card : ℝ)) := by
    apply average_congr
    intro G hG
    simp only [newCount, state_disjoint, if_true, state]
  rw [he, average_const_mul] at had
  exact had

lemma frontier_average_le_pow {n : ℕ} (coord : Edge n → ℝ)
    (hc : ∀ e, 0 ≤ coord e ∧ coord e ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ u : Fin n, (∑ e ∈ star Finset.univ u, coord e) ≤ C)
    (v : Fin n) (h : ℕ) :
    average coord Finset.univ (fun G => ((state G v h).2.card : ℝ)) ≤ C ^ h := by
  induction h with
  | zero => simp [state, average_const]
  | succ h ih =>
    exact (frontier_average_step coord hc C hC hrow v h).trans
      (by simpa [pow_succ, mul_comm] using mul_le_mul_of_nonneg_left ih hC)

end U3PlantedExposure

namespace U3PlantedExposure

open scoped BigOperators
open U3PlantedFinite U3PlantedBFS

lemma explored_average_le {n : ℕ} (coord : Edge n → ℝ)
    (hc : ∀ e, 0 ≤ coord e ∧ coord e ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ u : Fin n, (∑ e ∈ star Finset.univ u, coord e) ≤ C)
    (v : Fin n) (h : ℕ) :
    average coord Finset.univ (fun G => ((state G v h).1.card : ℝ)) ≤
      ∑ j ∈ Finset.range h, C ^ j := by
  induction h with
  | zero => simp [state, average_const]
  | succ h ih =>
    calc
      _ ≤ average coord Finset.univ (fun G =>
          ((state G v h).1.card : ℝ) + ((state G v h).2.card : ℝ)) := by
        apply average_mono (fun e he => hc e)
        intro G hG
        dsimp only [state]
        exact_mod_cast Finset.card_union_le (state G v h).1 (state G v h).2
      _ = average coord Finset.univ (fun G => ((state G v h).1.card : ℝ)) +
          average coord Finset.univ (fun G => ((state G v h).2.card : ℝ)) := average_add _ _ _ _
      _ ≤ (∑ j ∈ Finset.range h, C ^ j) + C ^ h :=
        add_le_add ih (frontier_average_le_pow coord hc C hC hrow v h)
      _ = _ := (Finset.sum_range_succ _ _).symm

lemma ball_average_le {n : ℕ} (coord : Edge n → ℝ)
    (hc : ∀ e, 0 ≤ coord e ∧ coord e ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ u : Fin n, (∑ e ∈ star Finset.univ u, coord e) ≤ C)
    (v : Fin n) (h : ℕ) :
    average coord Finset.univ (fun G => (((state G v h).1 ∪ (state G v h).2).card : ℝ)) ≤
      ∑ j ∈ Finset.range (h + 1), C ^ j := by
  exact explored_average_le coord hc C hC hrow v (h + 1)

lemma markov_upper {ι : Type*} [DecidableEq ι] (coord : ι → ℝ) (s : Finset ι)
    (hc : ∀ e ∈ s, 0 ≤ coord e ∧ coord e ≤ 1) (X : Finset ι → ℝ)
    (hX : ∀ G ⊆ s, 0 ≤ X G) {a : ℝ} (ha : 0 < a) :
    average coord s (fun G => if a ≤ X G then 1 else 0) ≤ average coord s X / a := by
  classical
  apply (le_div_iff₀ ha).mpr
  rw [← average_mul_const]
  apply average_mono hc
  intro G hG
  split_ifs with h
  · simpa using h
  · simpa using hX G hG

lemma average_aecongr {ι : Type*} [DecidableEq ι] (coord : ι → ℝ) (s : Finset ι)
    {f g : Finset ι → ℝ}
    (hfg : ∀ G ⊆ s, weight coord s G ≠ 0 → f G = g G) :
    average coord s f = average coord s g := by
  apply Finset.sum_congr rfl
  intro G hG
  by_cases hw : weight coord s G = 0
  · simp [hw]
  · rw [hfg G (Finset.mem_powerset.mp hG) hw]

lemma exists_indicator_le_sum {κ : Type*} [Fintype κ] (P : κ → Prop) [DecidablePred P] :
    (if ∃ i, P i then (1 : ℝ) else 0) ≤ ∑ i : κ, if P i then (1 : ℝ) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hh := Finset.single_le_sum (f := fun j => if P j then (1 : ℝ) else 0)
      (fun j hj => by split_ifs <;> norm_num) (Finset.mem_univ i)
    simpa only [if_pos hi] using hh
  · exact Finset.sum_nonneg (fun j hj => by split_ifs <;> norm_num)

end U3PlantedExposure
namespace U3PlantedNull

open scoped BigOperators
open U3PlantedFinite U3PlantedBFS

noncomputable def gap (h : ℕ) : ℝ := (4 : ℝ) ^ h / 2
def cutoff (h : ℕ) : ℝ := (15 : ℝ) ^ h
noncomputable def error (h : ℕ) : ℝ := Real.exp (-(gap h ^ 2) / (36 * cutoff h))

def BadState {n : ℕ} (h : ℕ) (x : State n) (G : Graph n) : Prop :=
  Disjoint x.1 x.2 ∧ ((x.1 ∪ x.2).card : ℝ) ≤ cutoff h ∧
    9 * (x.2.card : ℝ) + gap h < ((next G x.1 x.2).card : ℝ)

noncomputable instance decidableBadState {n : ℕ} (h : ℕ) (x : State n) (G : Graph n) :
    Decidable (BadState h x G) := Classical.propDecidable _

noncomputable def Test {n : ℕ} (h : ℕ) (G : Graph n) : Prop :=
  ∃ v : Fin n, BadState h (state G v (h - 1)) G

noncomputable instance decidableTest {n : ℕ} (h : ℕ) (G : Graph n) :
    Decidable (Test h G) := Classical.propDecidable _

lemma state_bad_probability_le {n : ℕ} (hn : 9 ≤ n) (h : ℕ) (x : State n) :
    average (fun _ : Edge n => 9 / (n : ℝ)) (Finset.univ \ incident x.1)
      (fun G => if BadState h x G then 1 else 0) ≤ error h := by
  classical
  let p : ℝ := 9 / (n : ℝ)
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hnp).mpr (by exact_mod_cast hn)
  have hε : 0 ≤ error h := Real.exp_nonneg _
  by_cases hd : Disjoint x.1 x.2
  swap
  · simpa only [BadState, hd, false_and, if_false, average_const] using hε
  by_cases hB : ((x.1 ∪ x.2).card : ℝ) ≤ cutoff h
  swap
  · simpa only [BadState, hd, true_and, hB, false_and, if_false, average_const] using hε
  let R : Finset (Fin n) := Finset.univ \ (x.1 ∪ x.2)
  let J : Finset (Edge n) := crossing x.2 R
  have hJ : J ⊆ Finset.univ \ incident x.1 := by
    intro e he
    change e ∈ R.biUnion (star x.2) at he
    rcases Finset.mem_biUnion.mp he with ⟨w, hw, hs⟩
    have hwo : w ∉ x.1 ∪ x.2 := (Finset.mem_sdiff.mp hw).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hi => Finset.disjoint_left.mp (star_fresh hd hwo) hs hi⟩
  have hRcard : R.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ R)
  have hJcard : J.card ≤ n * x.2.card :=
    (crossing_card_le x.2 R).trans (Nat.mul_le_mul_right _ hRcard)
  have hmu : p * (J.card : ℝ) ≤ 9 * (x.2.card : ℝ) := by
    calc
      _ ≤ p * ((n : ℝ) * x.2.card) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hJcard) hp
      _ = _ := by dsimp [p]; field_simp
  have hm : (x.2.card : ℝ) ≤ cutoff h := by
    have hh : (x.2.card : ℝ) ≤ ((x.1 ∪ x.2).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.subset_union_right : x.2 ⊆ x.1 ∪ x.2)
    exact hh.trans hB
  have hM : 0 < 9 * cutoff h := by unfold cutoff; positivity
  have ha : 0 ≤ gap h := by unfold gap; positivity
  have haM : gap h ≤ 2 * (9 * cutoff h) := by
    have hh : (4 : ℝ) ^ h ≤ (15 : ℝ) ^ h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
    dsimp [gap, cutoff]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 15) h]
  have htail := indicator_card_upper_tail hp hp1 J hM
    (hmu.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) ha haM
  have hcomp :
      average (fun _ : Edge n => p) (Finset.univ \ incident x.1)
        (fun G => if BadState h x G then 1 else 0) ≤
      average (fun _ : Edge n => p) (Finset.univ \ incident x.1)
        (fun G => if p * J.card + gap h ≤ ((G ∩ J).card : ℝ) then 1 else 0) := by
    apply average_mono (fun e he => ⟨hp, hp1⟩)
    intro G hG
    by_cases hb : BadState h x G
    · have hh := hb.2.2
      have hc : ((next G x.1 x.2).card : ℝ) ≤ ((G ∩ J).card : ℝ) := by
        exact_mod_cast next_card_le_crossing G x.1 x.2
      have ht : p * (J.card : ℝ) + gap h ≤ ((G ∩ J).card : ℝ) := by linarith
      simp only [if_pos hb, if_pos ht, le_refl]
    · simp only [if_neg hb]
      split_ifs <;> norm_num
  refine hcomp.trans ?_
  rw [average_restrict (fun _ : Edge n => p) hJ
    (fun G => if p * J.card + gap h ≤ (G.card : ℝ) then (1 : ℝ) else 0)]
  have he : 4 * (9 * cutoff h) = 36 * cutoff h := by ring
  simpa only [he, error] using htail

lemma vertex_probability_le {n : ℕ} (hn : 9 ≤ n) (h : ℕ) (v : Fin n) :
    average (fun _ : Edge n => 9 / (n : ℝ)) Finset.univ
      (fun G => if BadState h (state G v (h - 1)) G then 1 else 0) ≤ error h := by
  classical
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply adaptive_tail (fun _ : Edge n => 9 / (n : ℝ)) Finset.univ
    (fun e he => ⟨by positivity, (div_le_one hnp).mpr (by exact_mod_cast hn)⟩)
    (fun G => state G v (h - 1)) (fun x => incident x.1) (BadState h) (error h)
    (fun x => Finset.subset_univ _)
    (fun x G H hG hH he => state_cylinder G H v (h - 1) x he)
    (by
      intro x G H hG hH he
      by_cases hd : Disjoint x.1 x.2
      · have hn := next_depends_fresh hd he
        simp only [BadState, hn]
      · simp [BadState, hd])
    (state_bad_probability_le hn h)

theorem test_probability_le {n : ℕ} (hn : 9 ≤ n) (h : ℕ) :
    average (fun _ : Edge n => 9 / (n : ℝ)) Finset.univ
      (fun G => if Test h G then 1 else 0) ≤ (n : ℝ) * error h := by
  classical
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ average (fun _ : Edge n => 9 / (n : ℝ)) Finset.univ
        (fun G => ∑ v : Fin n, if BadState h (state G v (h - 1)) G then (1 : ℝ) else 0) := by
      apply average_mono
        (fun e he => ⟨by positivity, (div_le_one hnp).mpr (by exact_mod_cast hn)⟩)
      intro G hG
      by_cases ht : Test h G
      · rw [if_pos ht]
        obtain ⟨v, hv⟩ := ht
        have hs := Finset.single_le_sum
          (f := fun w : Fin n => if BadState h (state G w (h - 1)) G then (1 : ℝ) else 0)
          (fun w hw => by split_ifs <;> norm_num) (Finset.mem_univ v)
        simpa only [if_pos hv] using hs
      · rw [if_neg ht]
        exact Finset.sum_nonneg (fun v hv => by split_ifs <;> norm_num)
    _ = ∑ v : Fin n, average (fun _ : Edge n => 9 / (n : ℝ)) Finset.univ
        (fun G => if BadState h (state G v (h - 1)) G then 1 else 0) := average_sum _ _ _ _
    _ ≤ ∑ v : Fin n, error h := Finset.sum_le_sum (fun v hv => vertex_probability_le hn h v)
    _ = _ := by simp

end U3PlantedNull

namespace U3PlantedExtra

open scoped BigOperators
open U3PlantedFinite U3PlantedBFS U3PlantedMass U3PlantedExposure
open U3PlantedTree U3PlantedEmbedding U3PlantedInvariant

noncomputable def extraSet {n : ℕ} (P : Graph n) (T : Finset (Fin n)) (x : State n) : Graph n := by
  classical
  exact if Disjoint x.1 x.2 then crossing x.2 (T \ (x.1 ∪ x.2)) \ P else ∅

lemma extraSet_fresh {n : ℕ} (P : Graph n) (T : Finset (Fin n)) (x : State n) :
    extraSet P T x ⊆ Finset.univ \ incident x.1 := by
  classical
  intro e he
  by_cases hd : Disjoint x.1 x.2
  swap
  · simpa [extraSet, hd] using he
  have hh := (Finset.mem_sdiff.mp (show e ∈ crossing x.2 (T \ (x.1 ∪ x.2)) \ P by
    simpa only [extraSet, if_pos hd] using he)).1
  change e ∈ (T \ (x.1 ∪ x.2)).biUnion (star x.2) at hh
  rcases Finset.mem_biUnion.mp hh with ⟨w, hw, hs⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi =>
    Finset.disjoint_left.mp (star_fresh hd (Finset.mem_sdiff.mp hw).2) hs hi⟩

lemma extraSet_not_planted {n : ℕ} (P : Graph n) (T : Finset (Fin n)) (x : State n)
    {e : Edge n} (he : e ∈ extraSet P T x) : e ∉ P := by
  classical
  by_cases hd : Disjoint x.1 x.2
  · exact (Finset.mem_sdiff.mp (show e ∈ crossing x.2 (T \ (x.1 ∪ x.2)) \ P by
      simpa only [extraSet, if_pos hd] using he)).2
  · simpa [extraSet, hd] using he

lemma extraSet_card_le {n : ℕ} (P : Graph n) (T : Finset (Fin n)) (x : State n) :
    (extraSet P T x).card ≤ T.card * x.2.card := by
  classical
  by_cases hd : Disjoint x.1 x.2
  · simp only [extraSet, if_pos hd]
    exact (Finset.card_le_card Finset.sdiff_subset).trans
      ((crossing_card_le x.2 (T \ (x.1 ∪ x.2))).trans
        (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)))
  · simp [extraSet, hd]

lemma extraEdges_eq {n : ℕ} (P G : Graph n) (T A F : Finset (Fin n)) (hd : Disjoint A F) :
    extraEdges P T A F G = G ∩ extraSet P T (A, F) := by
  classical
  ext e
  simp only [extraEdges, extraSet, if_pos hd, Finset.mem_inter, Finset.mem_sdiff]
  tauto

lemma extra_conditional_mean_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (P : Graph n) (T : Finset (Fin n)) (x : State n) :
    average (forceProb p P) (Finset.univ \ incident x.1)
      (fun G => ((G ∩ extraSet P T x).card : ℝ)) ≤
      (p * T.card) * (x.2.card : ℝ) := by
  classical
  rw [average_card_inter (forceProb p P) (extraSet_fresh P T x)]
  have he : (∑ e ∈ extraSet P T x, forceProb p P e) = p * (extraSet P T x).card := by
    trans ∑ e ∈ extraSet P T x, p
    · apply Finset.sum_congr rfl
      intro e he
      simp [forceProb, extraSet_not_planted P T x he]
    · simp [mul_comm]
  rw [he]
  have hcard : ((extraSet P T x).card : ℝ) ≤ (T.card : ℝ) * x.2.card := by
    exact_mod_cast extraSet_card_le P T x
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hcard hp

lemma extra_average_le {n : ℕ} {p C : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C)
    (P : Graph n) (T : Finset (Fin n))
    (hrow : ∀ u : Fin n, (∑ e ∈ star Finset.univ u, forceProb p P e) ≤ C)
    (v : Fin n) (j : ℕ) :
    average (forceProb p P) Finset.univ (fun G =>
      ((extraEdges P T (state G v j).1 (state G v j).2 G).card : ℝ)) ≤
      (p * T.card) * C ^ j := by
  classical
  have had := adaptive_average_le (forceProb p P) Finset.univ
    (fun e he => forceProb_bounds hp hp1 P e)
    (fun G => state G v j) (fun x => incident x.1)
    (fun x G => ((G ∩ extraSet P T x).card : ℝ))
    (fun x => (p * T.card) * (x.2.card : ℝ))
    (fun x => Finset.subset_univ _)
    (fun x G H hG hH he => state_cylinder G H v j x he)
    (by
      intro x G H hG hH he
      rw [inter_restrict (extraSet_fresh P T x) he])
    (extra_conditional_mean_le hp P T)
  have he : average (forceProb p P) Finset.univ (fun G =>
      ((G ∩ extraSet P T (state G v j)).card : ℝ)) =
      average (forceProb p P) Finset.univ (fun G =>
        ((extraEdges P T (state G v j).1 (state G v j).2 G).card : ℝ)) := by
    apply average_congr
    intro G hG
    rw [extraEdges_eq P G T _ _ (state_disjoint G v j)]
  rw [he, average_const_mul] at had
  exact had.trans (mul_le_mul_of_nonneg_left
    (frontier_average_le_pow (forceProb p P) (forceProb_bounds hp hp1 P) C hC hrow v j)
    (by positivity))

lemma extra_sum_average_le {n : ℕ} {p C : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C)
    (P : Graph n) (T : Finset (Fin n))
    (hrow : ∀ u : Fin n, (∑ e ∈ star Finset.univ u, forceProb p P e) ≤ C)
    (v : Fin n) (t : ℕ) :
    average (forceProb p P) Finset.univ (fun G => ∑ j ∈ Finset.range t,
      ((extraEdges P T (state G v j).1 (state G v j).2 G).card : ℝ)) ≤
      (p * T.card) * ∑ j ∈ Finset.range t, C ^ j := by
  rw [average_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj => extra_average_le hp hp1 hC P T hrow v j)

lemma average_aemono {ι : Type*} [DecidableEq ι] (coord : ι → ℝ) (s : Finset ι)
    (hp : ∀ e ∈ s, 0 ≤ coord e ∧ coord e ≤ 1) {f g : Finset ι → ℝ}
    (hfg : ∀ G ⊆ s, weight coord s G ≠ 0 → f G ≤ g G) :
    average coord s f ≤ average coord s g := by
  apply Finset.sum_le_sum
  intro G hG
  by_cases hw : weight coord s G = 0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_left (hfg G (Finset.mem_powerset.mp hG) hw) (weight_nonneg hp)

lemma force_support {n : ℕ} (p : ℝ) (P s G : Graph n)
    (hw : weight (forceProb p P) s G ≠ 0) : P ∩ s ⊆ G := by
  classical
  intro e he
  rcases Finset.mem_inter.mp he with ⟨heP, hes⟩
  by_contra heG
  apply hw
  unfold weight
  apply Finset.prod_eq_zero hes
  simp [heG, forceProb, heP]

lemma bad_good_probability_le {h n : ℕ} (f : Planting h n) {p C : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C)
    (hrow : ∀ u : Fin n, (∑ e ∈ star Finset.univ u, forceProb p (plantedEdges f) e) ≤ C)
    (t : ℕ) :
    average (forceProb p (plantedEdges f)) Finset.univ
      (fun G => if ¬ Good f t (state G (f (root h)) t) then 1 else 0) ≤
      (p * (vertices f).card) * ∑ j ∈ Finset.range t, C ^ j := by
  classical
  refine (average_aemono (forceProb p (plantedEdges f)) Finset.univ
    (fun e he => forceProb_bounds hp hp1 _ e) ?_).trans
    (extra_sum_average_le hp hp1 hC (plantedEdges f) (vertices f) hrow (f (root h)) t)
  intro G hG hw
  by_cases hg : Good f t (state G (f (root h)) t)
  · simp only [not_true_eq_false, hg, if_false]
    exact Finset.sum_nonneg (fun j hj => by positivity)
  · rw [if_pos hg]
    have hPG : plantedEdges f ⊆ G := by simpa using force_support p (plantedEdges f) Finset.univ G hw
    obtain ⟨j, hj, hje⟩ : ∃ j < t, extraEdges (plantedEdges f) (vertices f)
        (state G (f (root h)) j).1 (state G (f (root h)) j).2 G ≠ ∅ := by
      by_contra hn
      apply hg
      apply good_of_no_extra f G hPG t
      intro j hj
      by_contra hje
      exact hn ⟨j, hj, hje⟩
    have hpos : 1 ≤ ((extraEdges (plantedEdges f) (vertices f)
        (state G (f (root h)) j).1 (state G (f (root h)) j).2 G).card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hje))
    exact hpos.trans (Finset.single_le_sum
      (f := fun k => ((extraEdges (plantedEdges f) (vertices f)
        (state G (f (root h)) k).1 (state G (f (root h)) k).2 G).card : ℝ))
      (fun k hk => by positivity) (Finset.mem_range.mpr hj))

end U3PlantedExtra

namespace U3PlantedLastArithmetic

open scoped BigOperators

lemma mean_lower {n m N B q : ℝ} (hn : 0 < n) (hm : 0 ≤ m) (hmB : m ≤ B)
    (hN : 0 ≤ N) (hNn : N ≤ n) (hmissing : n - N ≤ 2 * B)
    (hql : m * (9 / n) - (m * (9 / n)) ^ 2 / 2 ≤ q)
    (hqu : q ≤ m * (9 / n)) : 9 * m - 60 * B ^ 2 / n ≤ N * q := by
  let p : ℝ := 9 / n
  have hp : 0 ≤ p := by positivity
  have hB : 0 ≤ B := hm.trans hmB
  have hδ : 0 ≤ p * m - q := by dsimp [p]; nlinarith [hqu]
  have hδ' : p * m - q ≤ (p * m) ^ 2 / 2 := by dsimp [p]; nlinarith [hql]
  have hfirst := mul_le_mul_of_nonneg_left hmissing (mul_nonneg hp hm)
  have hsecond := mul_le_mul hNn hδ' hδ (le_of_lt hn)
  have hid : 9 * m - N * q = (p * m) * (n - N) + N * (p * m - q) := by
    have he : 9 * m = (p * m) * n := by dsimp [p]; field_simp
    rw [he]
    ring
  have hdef : 9 * m - N * q ≤ p * m * (2 * B) + n * (p * m) ^ 2 / 2 := by
    rw [hid]
    simpa only [mul_div_assoc] using add_le_add hfirst hsecond
  have hmB' : m * B ≤ B ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hmB) hB]
  have hmsq : m ^ 2 ≤ B ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmB) (add_nonneg hB hm)]
  have hcalc : (p * m * (2 * B) + n * (p * m) ^ 2 / 2) * n =
      18 * m * B + 81 * m ^ 2 / 2 := by
    dsimp [p]
    field_simp
    ring
  have hu : p * m * (2 * B) + n * (p * m) ^ 2 / 2 ≤ 60 * B ^ 2 / n := by
    apply (le_div_iff₀ hn).mpr
    rw [hcalc]
    nlinarith [sq_nonneg B]
  linarith

lemma mean_upper {n m N B q : ℝ} (hn : 0 < n) (hm : 0 ≤ m) (hmB : m ≤ B)
    (hN : 0 ≤ N) (hNn : N ≤ n) (hqu : q ≤ m * (9 / n)) : N * q ≤ 9 * B := by
  have hp : 0 ≤ 9 / n := by positivity
  calc
    N * q ≤ N * (m * (9 / n)) := mul_le_mul_of_nonneg_left hqu hN
    _ ≤ n * (m * (9 / n)) := mul_le_mul_of_nonneg_right hNn (mul_nonneg hm hp)
    _ = 9 * m := by field_simp
    _ ≤ 9 * B := by linarith

lemma collision_bound {h : ℕ} (hh : 0 < h) :
    60 * ((15 : ℝ) ^ h) ^ 2 / (65536 : ℝ) ^ h ≤ (4 : ℝ) ^ h / 4 := by
  have hb : (240 : ℝ) * (225 : ℝ) ^ h ≤ (262144 : ℝ) ^ h := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
    have hp : (225 : ℝ) ^ k ≤ (262144 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    rw [pow_succ, pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 262144) k]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (65536 : ℝ) ^ h) (by norm_num : (0 : ℝ) < 4)).mpr
  have hB : ((15 : ℝ) ^ h) ^ 2 = (225 : ℝ) ^ h := by
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul]
    norm_num
  have h4 : (4 : ℝ) ^ h * (65536 : ℝ) ^ h = (262144 : ℝ) ^ h := by
    rw [← mul_pow]
    norm_num
  rw [hB, h4]
  nlinarith

lemma sum_fourteen_le (t : ℕ) : (∑ j ∈ Finset.range t, (14 : ℝ) ^ j) ≤ (14 : ℝ) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 14) t]

end U3PlantedLastArithmetic

namespace U3PlantedLastLayer

open scoped BigOperators
open U3PlantedFinite U3PlantedBFS U3PlantedMass U3PlantedExposure
open U3PlantedTree U3PlantedEmbedding U3PlantedInvariant U3PlantedExtra

noncomputable def outside {n : ℕ} (T A F : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ (T ∪ (A ∪ F))

lemma mem_outside {n : ℕ} (T A F : Finset (Fin n)) (w : Fin n) :
    w ∈ outside T A F ↔ w ∉ T ∧ w ∉ A ∪ F := by
  classical
  simp [outside]

noncomputable def discovery {n : ℕ} (F R : Finset (Fin n)) (G : Graph n) : ℝ := by
  classical
  exact ∑ w ∈ R, if (G ∩ star F w).Nonempty then 1 else 0

lemma star_outside_not_planted {h n : ℕ} (f : Planting h n)
    {F : Finset (Fin n)} {w : Fin n} (hw : w ∉ vertices f) {e : Edge n}
    (he : e ∈ star F w) : e ∉ plantedEdges f := by
  intro hP
  have hend := planted_endpoints hP
  rcases (mem_star F w e).mp he with he | he
  · exact hw (he.1 ▸ hend.1)
  · exact hw (he.1 ▸ hend.2)

lemma outside_variance {h n : ℕ} (f : Planting h n) (p : ℝ)
    {A F : Finset (Fin n)} (hd : Disjoint A F) :
    average (forceProb p (plantedEdges f)) (Finset.univ \ incident A) (fun G =>
      (discovery F (outside (vertices f) A F) G -
        ((outside (vertices f) A F).card : ℝ) * (1 - (1 - p) ^ F.card)) ^ 2) ≤
      ((outside (vertices f) A F).card : ℝ) * (1 - (1 - p) ^ F.card) := by
  classical
  apply block_second_moment (forceProb p (plantedEdges f)) (Finset.univ \ incident A)
    (outside (vertices f) A F) (star F) p F.card
  · intro w hw e he
    have hwo := ((mem_outside _ _ _ _).mp hw).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hi => Finset.disjoint_left.mp (star_fresh hd hwo) he hi⟩
  · intro w hw
    apply star_card
    intro hF
    exact ((mem_outside _ _ _ _).mp hw).2 (Finset.mem_union_right _ hF)
  · intro w hw e he
    simp [forceProb, star_outside_not_planted f ((mem_outside _ _ _ _).mp hw).1 he]
  · intro w hw z hz hwz
    apply stars_disjoint
    · exact fun hF => ((mem_outside _ _ _ _).mp hw).2 (Finset.mem_union_right _ hF)
    · exact fun hF => ((mem_outside _ _ _ _).mp hz).2 (Finset.mem_union_right _ hF)
    · exact hwz

lemma outside_mean_bounds {h n : ℕ} (f : Planting h n) (hn : 9 ≤ n)
    (A F : Finset (Fin n)) {B : ℝ} (hB : ((A ∪ F).card : ℝ) ≤ B)
    (hT : ((vertices f).card : ℝ) ≤ B) :
    9 * (F.card : ℝ) - 60 * B ^ 2 / n ≤
      ((outside (vertices f) A F).card : ℝ) * (1 - (1 - 9 / (n : ℝ)) ^ F.card) ∧
      ((outside (vertices f) A F).card : ℝ) * (1 - (1 - 9 / (n : ℝ)) ^ F.card) ≤ 9 * B := by
  classical
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ 9 / (n : ℝ) := by positivity
  have hp1 : 9 / (n : ℝ) ≤ 1 := (div_le_one hnp).mpr (by exact_mod_cast hn)
  have hmB : (F.card : ℝ) ≤ B := by
    have hh : (F.card : ℝ) ≤ ((A ∪ F).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.subset_union_right : F ⊆ A ∪ F)
    exact hh.trans hB
  let U := vertices f ∪ (A ∪ F)
  have hU : U.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ U)
  have hR : (outside (vertices f) A F).card + U.card = n := by
    rw [outside, Finset.card_sdiff_of_subset (Finset.subset_univ U)]
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_add_cancel hU
  have hRn : ((outside (vertices f) A F).card : ℝ) ≤ n := by
    exact_mod_cast (show (outside (vertices f) A F).card ≤ n by omega)
  have hmissing : (n : ℝ) - (outside (vertices f) A F).card ≤ 2 * B := by
    have hu : (U.card : ℝ) ≤ (vertices f).card + (A ∪ F).card := by
      exact_mod_cast Finset.card_union_le (vertices f) (A ∪ F)
    have hr : ((outside (vertices f) A F).card : ℝ) + U.card = n := by exact_mod_cast hR
    linarith
  have hq := poisson_discovery_bounds hp0 hp1 F.card
  exact ⟨U3PlantedLastArithmetic.mean_lower hnp (by positivity) hmB (by positivity) hRn hmissing hq.1 hq.2,
    U3PlantedLastArithmetic.mean_upper hnp (by positivity) hmB (by positivity) hRn hq.2⟩

lemma discovery_eq_card {n : ℕ} (T A F : Finset (Fin n)) (G : Graph n) :
    discovery F (outside T A F) G = ((next G A F ∩ outside T A F).card : ℝ) := by
  classical
  have he : next G A F ∩ outside T A F =
      (outside T A F).filter (fun w => (G ∩ star F w).Nonempty) := by
    ext w
    simp only [Finset.mem_inter, next_iff_star_nonempty, Finset.mem_filter]
    have hh : w ∈ outside T A F → w ∉ A ∪ F := fun hw => ((mem_outside T A F w).mp hw).2
    tauto
  rw [he]
  simp [discovery]

lemma next_mono {n : ℕ} {G H : Graph n} (hGH : G ⊆ H) (A F : Finset (Fin n)) :
    next G A F ⊆ next H A F := by
  intro w hw
  rcases (mem_next G A F w).mp hw with ⟨hwo, u, hu, ha⟩
  exact (mem_next H A F w).mpr ⟨hwo, u, hu, adj_mono hGH ha⟩

lemma last_layer_lower {h n : ℕ} (f : Planting h n) (hh : 0 < h)
    {A F : Finset (Fin n)} (hg : Good f (h - 1) (A, F)) (G H : Graph n)
    (hPH : plantedEdges f ⊆ H) (hGH : G ⊆ H) :
    (4 : ℝ) ^ h + discovery F (outside (vertices f) A F) G ≤ ((next H A F).card : ℝ) := by
  classical
  let L := (level h h).image f
  let D := next G A F ∩ outside (vertices f) A F
  have hL : L ⊆ next H A F := final_leaves_subset f H hPH hh hg
  have hD : D ⊆ next H A F := Finset.inter_subset_left.trans (next_mono hGH A F)
  have hd : Disjoint L D := by
    apply Finset.disjoint_left.mpr
    intro w hwL hwD
    have hwT : w ∈ vertices f := image_subset_vertices f _ hwL
    exact ((mem_outside _ _ _ _).mp (Finset.mem_inter.mp hwD).2).1 hwT
  have hc := Finset.card_le_card (Finset.union_subset hL hD)
  rw [Finset.card_union_of_disjoint hd] at hc
  have hLc : L.card = 4 ^ h := by
    rw [Finset.card_image_of_injective _ f.injective, level_card le_rfl]
  rw [hLc] at hc
  rw [discovery_eq_card]
  exact_mod_cast hc

lemma next_force_support {n : ℕ} {p : ℝ} (P : Graph n)
    {A F : Finset (Fin n)} (hd : Disjoint A F) (G : Graph n)
    (hw : weight (forceProb p P) (Finset.univ \ incident A) G ≠ 0) :
    next G A F = next (G ∪ P) A F := by
  classical
  have hs := force_support p P (Finset.univ \ incident A) G hw
  apply next_depends_fresh hd
  ext e
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨heG, heS⟩
    exact ⟨Or.inl heG, heS⟩
  · rintro ⟨heG | heP, heS⟩
    · exact ⟨heG, heS⟩
    · exact ⟨hs (Finset.mem_inter.mpr ⟨heP, heS⟩), heS⟩

noncomputable def lastError (h : ℕ) : ℝ :=
  (9 * (15 : ℝ) ^ h) / (((4 : ℝ) ^ h / 4) ^ 2)

lemma conditional_last_failure_le {h n : ℕ} (f : Planting h n) (hh : 0 < h) (hn : 9 ≤ n)
    {A F : Finset (Fin n)} (hd : Disjoint A F) (hg : Good f (h - 1) (A, F))
    (hB : ((A ∪ F).card : ℝ) ≤ (15 : ℝ) ^ h) (hT : ((vertices f).card : ℝ) ≤ (15 : ℝ) ^ h)
    (hloss : 60 * ((15 : ℝ) ^ h) ^ 2 / n ≤ (4 : ℝ) ^ h / 4) :
    average (forceProb (9 / (n : ℝ)) (plantedEdges f)) (Finset.univ \ incident A)
      (fun G => if ((next G A F).card : ℝ) ≤ 9 * (F.card : ℝ) + (4 : ℝ) ^ h / 2 then 1 else 0) ≤
      lastError h := by
  classical
  let coord := forceProb (9 / (n : ℝ)) (plantedEdges f)
  let R := outside (vertices f) A F
  let μ : ℝ := (R.card : ℝ) * (1 - (1 - 9 / (n : ℝ)) ^ F.card)
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ 9 / (n : ℝ) := by positivity
  have hp1 : 9 / (n : ℝ) ≤ 1 := (div_le_one hnp).mpr (by exact_mod_cast hn)
  have hmean := outside_mean_bounds f hn A F hB hT
  have hlow : 9 * (F.card : ℝ) - (4 : ℝ) ^ h / 4 ≤ μ := by
    dsimp [μ, R]
    linarith [hmean.1]
  have hvar : average coord (Finset.univ \ incident A)
      (fun G => (discovery F R G - μ) ^ 2) ≤ 9 * (15 : ℝ) ^ h := by
    exact (outside_variance f (9 / (n : ℝ)) hd).trans hmean.2
  have htail := lower_tail_second_moment
    (fun e he => forceProb_bounds hp0 hp1 (plantedEdges f) e)
    (discovery F R) (by positivity : 0 < (4 : ℝ) ^ h / 4) hvar
  refine (average_aemono coord (Finset.univ \ incident A)
    (fun e he => forceProb_bounds hp0 hp1 (plantedEdges f) e) ?_).trans htail
  intro G hG hw
  have hnxt := next_force_support (plantedEdges f) hd G hw
  have hcard : (4 : ℝ) ^ h + discovery F R G ≤ ((next G A F).card : ℝ) := by
    rw [hnxt]
    exact last_layer_lower f hh hg G (G ∪ plantedEdges f) Finset.subset_union_right Finset.subset_union_left
  by_cases hb : ((next G A F).card : ℝ) ≤ 9 * (F.card : ℝ) + (4 : ℝ) ^ h / 2
  · have ht : discovery F R G ≤ μ - (4 : ℝ) ^ h / 4 := by linarith
    simp only [if_pos hb, if_pos ht, le_refl]
  · simp only [if_neg hb]
    split_ifs <;> norm_num

end U3PlantedLastLayer

namespace U3PlantedAlternative

open scoped BigOperators
open U3PlantedFinite U3PlantedBFS U3PlantedMass U3PlantedExposure
open U3PlantedTree U3PlantedEmbedding U3PlantedInvariant U3PlantedExtra U3PlantedLastLayer

def LastBad {h n : ℕ} (f : Planting h n) (x : State n) (G : Graph n) : Prop :=
  Disjoint x.1 x.2 ∧ Good f (h - 1) x ∧ ((x.1 ∪ x.2).card : ℝ) ≤ (15 : ℝ) ^ h ∧
    ((next G x.1 x.2).card : ℝ) ≤ 9 * (x.2.card : ℝ) + (4 : ℝ) ^ h / 2

noncomputable instance decidableLastBad {h n : ℕ} (f : Planting h n) (x : State n) (G : Graph n) :
    Decidable (LastBad f x G) := Classical.propDecidable _

lemma last_bad_conditional_le {h n : ℕ} (f : Planting h n) (hh : 0 < h) (hn : 9 ≤ n)
    (hT : ((vertices f).card : ℝ) ≤ (15 : ℝ) ^ h)
    (hloss : 60 * ((15 : ℝ) ^ h) ^ 2 / n ≤ (4 : ℝ) ^ h / 4) (x : State n) :
    average (forceProb (9 / (n : ℝ)) (plantedEdges f)) (Finset.univ \ incident x.1)
      (fun G => if LastBad f x G then 1 else 0) ≤ lastError h := by
  classical
  have hε : 0 ≤ lastError h := by unfold lastError; positivity
  by_cases hd : Disjoint x.1 x.2
  swap
  · simpa only [LastBad, hd, false_and, if_false, average_const] using hε
  by_cases hg : Good f (h - 1) x
  swap
  · simpa only [LastBad, hd, true_and, hg, false_and, if_false, average_const] using hε
  by_cases hB : ((x.1 ∪ x.2).card : ℝ) ≤ (15 : ℝ) ^ h
  swap
  · simpa only [LastBad, hd, hg, true_and, hB, false_and, if_false, average_const] using hε
  simpa only [LastBad, hd, hg, hB, true_and] using
    conditional_last_failure_le f hh hn hd hg hB hT hloss

lemma last_bad_probability_le {h n : ℕ} (f : Planting h n) (hh : 0 < h) (hn : 9 ≤ n)
    (hT : ((vertices f).card : ℝ) ≤ (15 : ℝ) ^ h)
    (hloss : 60 * ((15 : ℝ) ^ h) ^ 2 / n ≤ (4 : ℝ) ^ h / 4) :
    average (forceProb (9 / (n : ℝ)) (plantedEdges f)) Finset.univ
      (fun G => if LastBad f (state G (f (root h)) (h - 1)) G then 1 else 0) ≤ lastError h := by
  classical
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ 9 / (n : ℝ) := by positivity
  have hp1 : 9 / (n : ℝ) ≤ 1 := (div_le_one hnp).mpr (by exact_mod_cast hn)
  exact adaptive_tail (forceProb (9 / (n : ℝ)) (plantedEdges f)) Finset.univ
    (fun e he => forceProb_bounds hp0 hp1 _ e)
    (fun G => state G (f (root h)) (h - 1)) (fun x => incident x.1)
    (LastBad f) (lastError h) (fun _ => Finset.subset_univ _)
    (fun x G H hG hH he => state_cylinder G H (f (root h)) (h - 1) x he)
    (by
      intro x G H hG hH he
      by_cases hd : Disjoint x.1 x.2
      · have hn := next_depends_fresh hd he
        simp only [LastBad, hn]
      · simp [LastBad, hd])
    (last_bad_conditional_le f hh hn hT hloss)

lemma ball_bad_probability_le {h n : ℕ} (f : Planting h n) (hh : 0 < h) (hn : 9 ≤ n)
    (hrow : ∀ u : Fin n,
      (∑ e ∈ star Finset.univ u, forceProb (9 / (n : ℝ)) (plantedEdges f) e) ≤ 14) :
    average (forceProb (9 / (n : ℝ)) (plantedEdges f)) Finset.univ
      (fun G => if (15 : ℝ) ^ h <
        (((state G (f (root h)) (h - 1)).1 ∪ (state G (f (root h)) (h - 1)).2).card : ℝ)
        then 1 else 0) ≤ (14 / 15 : ℝ) ^ h := by
  classical
  let coord := forceProb (9 / (n : ℝ)) (plantedEdges f)
  let X : Graph n → ℝ := fun G =>
    (((state G (f (root h)) (h - 1)).1 ∪ (state G (f (root h)) (h - 1)).2).card : ℝ)
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ 9 / (n : ℝ) := by positivity
  have hp1 : 9 / (n : ℝ) ≤ 1 := (div_le_one hnp).mpr (by exact_mod_cast hn)
  have hc := forceProb_bounds hp0 hp1 (plantedEdges f)
  have hex : average coord Finset.univ X ≤ (14 : ℝ) ^ h := by
    have he := ball_average_le coord hc 14 (by norm_num) hrow (f (root h)) (h - 1)
    have ht : h - 1 + 1 = h := by omega
    rw [ht] at he
    exact he.trans (U3PlantedLastArithmetic.sum_fourteen_le h)
  have hmark := markov_upper coord Finset.univ (fun e he => hc e) X
    (fun G hG => by positivity) (by positivity : 0 < (15 : ℝ) ^ h)
  calc
    _ ≤ average coord Finset.univ (fun G => if (15 : ℝ) ^ h ≤ X G then 1 else 0) := by
      apply average_mono (fun e he => hc e)
      intro G hG
      change (if (15 : ℝ) ^ h < X G then (1 : ℝ) else 0) ≤
        (if (15 : ℝ) ^ h ≤ X G then (1 : ℝ) else 0)
      by_cases ht : (15 : ℝ) ^ h < X G
      · simp [ht, le_of_lt ht]
      · simp only [if_neg ht]
        split_ifs <;> norm_num
    _ ≤ average coord Finset.univ X / (15 : ℝ) ^ h := hmark
    _ ≤ (14 : ℝ) ^ h / (15 : ℝ) ^ h := div_le_div_of_nonneg_right hex (by positivity)
    _ = _ := (div_pow _ _ _).symm

lemma indicator_three {P Q R S : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    (hh : P → Q ∨ R ∨ S) :
    (if P then (1 : ℝ) else 0) ≤ (if Q then 1 else 0) + (if R then 1 else 0) + (if S then 1 else 0) := by
  split_ifs <;> norm_num <;> tauto

lemma test_failure_le {h n : ℕ} (f : Planting h n) (hh : 0 < h) (hn : 9 ≤ n)
    (hT : ((vertices f).card : ℝ) ≤ (15 : ℝ) ^ h)
    (hloss : 60 * ((15 : ℝ) ^ h) ^ 2 / n ≤ (4 : ℝ) ^ h / 4)
    (hrow : ∀ u : Fin n,
      (∑ e ∈ star Finset.univ u, forceProb (9 / (n : ℝ)) (plantedEdges f) e) ≤ 14) :
    average (forceProb (9 / (n : ℝ)) (plantedEdges f)) Finset.univ
      (fun G => if ¬ U3PlantedNull.Test h G then 1 else 0) ≤
      ((9 / (n : ℝ)) * (vertices f).card) * (∑ j ∈ Finset.range (h - 1), (14 : ℝ) ^ j) +
        (14 / 15 : ℝ) ^ h + lastError h := by
  classical
  let coord := forceProb (9 / (n : ℝ)) (plantedEdges f)
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ 9 / (n : ℝ) := by positivity
  have hp1 : 9 / (n : ℝ) ≤ 1 := (div_le_one hnp).mpr (by exact_mod_cast hn)
  have hpoint G : (if ¬ U3PlantedNull.Test h G then (1 : ℝ) else 0) ≤
      (if ¬ Good f (h - 1) (state G (f (root h)) (h - 1)) then 1 else 0) +
      (if (15 : ℝ) ^ h <
        (((state G (f (root h)) (h - 1)).1 ∪ (state G (f (root h)) (h - 1)).2).card : ℝ) then 1 else 0) +
      (if LastBad f (state G (f (root h)) (h - 1)) G then 1 else 0) := by
    apply indicator_three
    intro hnt
    by_cases hg : Good f (h - 1) (state G (f (root h)) (h - 1))
    swap
    · exact Or.inl hg
    by_cases hB :
        (((state G (f (root h)) (h - 1)).1 ∪ (state G (f (root h)) (h - 1)).2).card : ℝ) ≤ (15 : ℝ) ^ h
    swap
    · exact Or.inr (Or.inl (lt_of_not_ge hB))
    apply Or.inr
    apply Or.inr
    refine ⟨state_disjoint G (f (root h)) (h - 1), hg, hB, ?_⟩
    by_contra hlt
    apply hnt
    refine ⟨f (root h), state_disjoint G (f (root h)) (h - 1), hB, ?_⟩
    exact lt_of_not_ge hlt
  have hmono := average_mono (p := coord) (s := Finset.univ)
    (fun e he => forceProb_bounds hp0 hp1 _ e) (fun G hG => hpoint G)
  rw [average_add, average_add] at hmono
  exact hmono.trans (add_le_add
    (add_le_add (bad_good_probability_le f hp0 hp1 (by norm_num) hrow (h - 1))
      (ball_bad_probability_le f hh hn hrow))
    (last_bad_probability_le f hh hn hT hloss))

end U3PlantedAlternative


namespace U3PlantedAsymptotics

open Filter
open scoped BigOperators Topology

def treeSize (h : ℕ) : ℕ := ∑ j ∈ Finset.range (h + 1), 4 ^ j
def base : ℕ := 65536
def height (n : ℕ) : ℕ := Nat.log base n

lemma treeSize_le_five_pow (h : ℕ) : treeSize h ≤ 5 ^ h := by
  induction h with
  | zero => norm_num [treeSize]
  | succ h ih =>
    have hpow : 4 ^ h ≤ 5 ^ h := Nat.pow_le_pow_left (by decide) h
    have he : treeSize (h + 1) = treeSize h + 4 ^ (h + 1) := by
      simp only [treeSize, Finset.sum_range_succ]
    rw [he, pow_succ, pow_succ]
    nlinarith

lemma height_tendsto : Tendsto height atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (base ^ k)] with n hn
  apply (Nat.le_log_iff_pow_le (by norm_num [base]) (by
    have hp : 0 < base ^ k := pow_pos (by norm_num [base]) k
    omega)).mpr hn

lemma height_pow (h : ℕ) : height (base ^ h) = h :=
  Nat.log_pow (by norm_num [base]) h

lemma treeSize_fits {n : ℕ} (hn : 0 < n) : treeSize (height n) ≤ n := by
  calc
    _ ≤ 5 ^ height n := treeSize_le_five_pow _
    _ ≤ base ^ height n := Nat.pow_le_pow_left (by norm_num [base]) _
    _ ≤ n := Nat.pow_log_le_self base (Nat.ne_of_gt hn)

lemma treeSize_ratio_bound {n : ℕ} (hn : 0 < n) :
    (treeSize (height n) : ℝ) / Real.sqrt n ≤ (5 / 256 : ℝ) ^ height n := by
  have hk : (treeSize (height n) : ℝ) ≤ (5 : ℝ) ^ height n := by
    exact_mod_cast treeSize_le_five_pow (height n)
  have hb : (65536 : ℝ) ^ height n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self base (Nat.ne_of_gt hn)
  have hs : (256 : ℝ) ^ height n ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have he : ((256 : ℝ) ^ height n) ^ 2 = (65536 : ℝ) ^ height n := by
      rw [← pow_mul, Nat.mul_comm (height n) 2, pow_mul]
      norm_num
    rwa [he]
  rw [div_pow]
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn)) (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))

theorem treeSize_subsqrt :
    Tendsto (fun n : ℕ => (treeSize (height n) : ℝ) / Real.sqrt n) atTop (𝓝 0) := by
  have hgeo := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (5 / 256 : ℝ) by norm_num) (by norm_num : (5 / 256 : ℝ) < 1)).comp height_tendsto
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ hgeo
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact treeSize_ratio_bound (by omega)

theorem null_error_tendsto :
    Tendsto (fun h : ℕ => (65536 : ℝ) ^ h * Real.exp (-((16 / 15 : ℝ) ^ h) / 144))
      atTop (𝓝 0) := by
  let r : ℝ := 16 / 15
  let C : ℝ := 144 * (Real.log 65536 + 1)
  have hr : 1 < r := by norm_num [r]
  have hlog : 0 < Real.log (65536 : ℝ) := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlin := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have hconst := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  have hratio : Tendsto (fun h : ℕ => ((h : ℝ) + 1) / r ^ h) atTop (𝓝 0) := by
    simpa only [pow_one, pow_zero, add_div, add_zero] using hlin.add hconst
  have hsmall := (tendsto_order.1 hratio).2 (1 / C) (by positivity)
  have hupper : ∀ᶠ h : ℕ in atTop,
      (65536 : ℝ) ^ h * Real.exp (-r ^ h / 144) ≤ Real.exp (-(h : ℝ)) := by
    filter_upwards [hsmall] with h hh
    have hp : 0 < r ^ h := pow_pos (by linarith) h
    have hh' := (div_le_div_iff₀ hp hC).mp hh.le
    have hcross : C * ((h : ℝ) + 1) ≤ r ^ h := by nlinarith
    have he : (65536 : ℝ) ^ h = Real.exp ((h : ℝ) * Real.log 65536) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [he, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [C] at hcross
    nlinarith
  have hz : Tendsto (fun h : ℕ => Real.exp (-(h : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall (fun h => by positivity)) _ hz
  simpa only [r] using hupper

end U3PlantedAsymptotics


namespace U3Planted

open Set

noncomputable def poissonTail (D : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * ∑ j ∈ Finset.range D, x ^ j / (j.factorial : ℝ)

noncomputable def criticalDensity (D : ℕ) : ℝ :=
  sSup {c : ℝ | 0 < c ∧ ¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1, p = poissonTail D (c * p)}

lemma poissonTail_four (x : ℝ) : poissonTail 4 x =
    1 - Real.exp (-x) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
  norm_num [poissonTail, Finset.sum_range_succ, Nat.factorial]

lemma exp_gt_twice_cubic {x : ℝ} (hx : 4 ≤ x) :
    2 * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) < Real.exp x := by
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith) 7
  have hpoly : 0 < (∑ j ∈ Finset.range 7, x ^ j / (j.factorial : ℝ)) -
      2 * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
    let y := x - 4
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have hid : (∑ j ∈ Finset.range 7, x ^ j / (j.factorial : ℝ)) -
        2 * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) =
        11 / 9 + (253 / 15) * y + (73 / 6) * y ^ 2 +
        (65 / 18) * y ^ 3 + (13 / 24) * y ^ 4 + (1 / 24) * y ^ 5 + (1 / 720) * y ^ 6 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
      dsimp [y]
      ring
    rw [hid]
    positivity
  linarith

lemma poissonTail_four_gt_half {x : ℝ} (hx : 4 ≤ x) : 1 / 2 < poissonTail 4 x := by
  rw [poissonTail_four]
  have h := mul_lt_mul_of_pos_left (exp_gt_twice_cubic hx) (Real.exp_pos (-x))
  have he : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [he] at h
  nlinarith

lemma poissonTail_four_lt_one {x : ℝ} (hx : 0 ≤ x) : poissonTail 4 x < 1 := by
  rw [poissonTail_four]
  have hpos : 0 < Real.exp (-x) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by positivity
  linarith

lemma fixedPoint_four_of_eight_le {c : ℝ} (hc : 8 ≤ c) :
    ∃ p ∈ Set.Ioc (0 : ℝ) 1, p = poissonTail 4 (c * p) := by
  let f : ℝ → ℝ := fun p => poissonTail 4 (c * p) - p
  have hcont : Continuous f := by
    have he : f = fun p => 1 - Real.exp (-(c * p)) *
        (1 + c * p + (c * p) ^ 2 / 2 + (c * p) ^ 3 / 6) - p := by
      funext p
      simp [f, poissonTail_four]
    rw [he]
    fun_prop
  have hlo : 0 ≤ f (1 / 2) := by
    have h := poissonTail_four_gt_half (x := c * (1 / 2)) (by linarith)
    dsimp [f]
    linarith
  have hhi : f 1 ≤ 0 := by
    have h := poissonTail_four_lt_one (x := c) (by linarith)
    simpa [f] using h.le
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc' (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    hcont.continuousOn (show 0 ∈ Set.Icc (f 1) (f (1 / 2)) from ⟨hhi, hlo⟩)
  refine ⟨p, ⟨by linarith [hp.1], hp.2⟩, ?_⟩
  dsimp [f] at he
  linarith

theorem criticalDensity_four_le_eight : criticalDensity 4 ≤ 8 := by
  let S : Set ℝ := {c : ℝ | 0 < c ∧ ¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1, p = poissonTail 4 (c * p)}
  by_cases hS : S.Nonempty
  · apply csSup_le hS
    intro c hc
    by_contra h
    have h8 : 8 ≤ c := by linarith
    exact hc.2 (fixedPoint_four_of_eight_le h8)
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    change sSup S ≤ 8
    rw [he]
    norm_num

theorem criticalDensity_four_lt_nine : criticalDensity 4 < 9 :=
  lt_of_le_of_lt criticalDensity_four_le_eight (by norm_num)

end U3Planted

namespace OMA.S_arxiv_1811_01800
open Filter
open scoped BigOperators Topology

def RegisteredTarget : Prop :=
∀ (D : ℕ) (c : ℝ) (h : ℕ → ℕ), 2 ≤ D → 0 < c → criticalDensity D < c →
    (∀ᶠ n in atTop, treeSize D (h n) ≤ n) →
    (Tendsto (fun n : ℕ => (treeSize D (h n) : ℝ) / Real.sqrt n) atTop (𝓝 0) →
      Tendsto (fun n : ℕ => detectionDistance D (h n) n c) atTop (𝓝 0)) ∧
    (Tendsto (fun n : ℕ => (treeSize D (h n) : ℝ) / n) atTop (𝓝 0) →
      ∀ estimate : (n : ℕ) → Graph n → Finset (Fin n),
        (∀ᶠ n in atTop, ∀ G, (estimate n G).card = treeSize D (h n)) →
        Tendsto (fun n : ℕ => normalizedOverlap D (h n) n c (estimate n)) atTop (𝓝 0))

end OMA.S_arxiv_1811_01800
namespace U3PlantedRegistered

open scoped BigOperators
open OMA.S_arxiv_1811_01800
open U3PlantedFinite

noncomputable def eventMass {n : ℕ} (w : Graph n → ℝ) (E : Graph n → Prop) : ℝ := by
  classical
  exact ∑ G : Graph n, w G * (if E G then 1 else 0)

lemma conditional_eq_weight {h n : ℕ} (p : ℝ) (f : Planting 4 h n) (G : Graph n) :
    conditionalMass p f G = weight (U3PlantedMass.forceProb p (U3PlantedEmbedding.plantedEdges f))
      Finset.univ G := by
  exact (U3PlantedMass.weight_force p (U3PlantedEmbedding.plantedEdges f) G).symm

lemma null_eq_weight {n : ℕ} (p : ℝ) (G : Graph n) :
    nullMass (n := n) p G = weight (fun _ => p) Finset.univ G := by
  exact (uniform_weight p (Finset.subset_univ G)).symm

lemma conditional_sum {h n : ℕ} (p : ℝ) (f : Planting 4 h n) :
    (∑ G : Graph n, conditionalMass p f G) = 1 := by
  exact U3PlantedMass.sum_conditional_mass p (U3PlantedEmbedding.plantedEdges f)

lemma null_sum {n : ℕ} (p : ℝ) : (∑ G : Graph n, nullMass (n := n) p G) = 1 :=
  U3PlantedMass.sum_null_mass p

lemma alternative_sum {h n : ℕ} (p : ℝ)
    (hC : (Fintype.card (Planting 4 h n) : ℝ) ≠ 0) :
    (∑ G : Graph n, alternativeMass (n := n) 4 h p G) = 1 := by
  classical
  simp only [alternativeMass, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [conditional_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self hC

lemma event_conditional {h n : ℕ} (p : ℝ) (f : Planting 4 h n)
    (E : Graph n → Prop) [DecidablePred E] :
    eventMass (conditionalMass p f) E =
      average (U3PlantedMass.forceProb p (U3PlantedEmbedding.plantedEdges f)) Finset.univ
        (fun G => if E G then 1 else 0) := by
  classical
  rw [U3PlantedMass.average_univ]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro G hG
  rw [conditional_eq_weight] <;> (by_cases he : E G <;> simp [he])

lemma event_null {n : ℕ} (p : ℝ) (E : Graph n → Prop) [DecidablePred E] :
    eventMass (nullMass (n := n) p) E = average (fun _ : Edge n => p) Finset.univ
      (fun G => if E G then 1 else 0) := by
  classical
  rw [U3PlantedMass.average_univ]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro G hG
  rw [null_eq_weight] <;> (by_cases he : E G <;> simp [he])

lemma event_alternative {h n : ℕ} (p : ℝ) (E : Graph n → Prop) :
    eventMass (alternativeMass (n := n) 4 h p) E =
      (∑ f : Planting 4 h n, eventMass (conditionalMass p f) E) /
        (Fintype.card (Planting 4 h n) : ℝ) := by
  classical
  simp only [eventMass, alternativeMass, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma event_complement {n : ℕ} (w : Graph n → ℝ) (E : Graph n → Prop) :
    eventMass w E + eventMass w (fun G => ¬ E G) = ∑ G, w G := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro G hG
  by_cases hE : E G <;> simp [hE]

lemma event_filter {n : ℕ} (w : Graph n → ℝ) (E : Graph n → Prop) [DecidablePred E] :
    eventMass w E = ∑ G ∈ Finset.univ.filter E, w G := by
  classical
  rw [Finset.sum_filter]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro G hG
  by_cases hE : E G <;> simp [hE]

lemma planting_card_pos {h n : ℕ} (hK : treeSize 4 h ≤ n) :
    0 < (Fintype.card (Planting 4 h n) : ℝ) := by
  let f : Planting 4 h n := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hK⟩,
    fun i j hij => Fin.ext (congrArg (fun x : Fin n => x.val) hij)⟩
  have hn : Nonempty (Planting 4 h n) := ⟨f⟩
  exact_mod_cast Fintype.card_pos_iff.mpr hn

lemma event_difference_le_distance (h n : ℕ) (hK : treeSize 4 h ≤ n)
    (E : Graph n → Prop) [DecidablePred E] :
    eventMass (alternativeMass (n := n) 4 h (9 / (n : ℝ))) E - eventMass (nullMass (n := n) (9 / (n : ℝ))) E ≤
      detectionDistance 4 h n 9 := by
  classical
  let A := Finset.univ.filter E
  have hnorm : (∑ G : Graph n, alternativeMass (n := n) 4 h (9 / (n : ℝ)) G) =
      ∑ G : Graph n, nullMass (n := n) (9 / (n : ℝ)) G := by
    rw [alternative_sum _ (ne_of_gt (planting_card_pos hK)), null_sum]
  have htv := total_variation_event_lower_bound (nullMass (n := n) (9 / (n : ℝ)))
    (alternativeMass (n := n) 4 h (9 / (n : ℝ))) hnorm A
  have he : (∑ G ∈ A, (alternativeMass (n := n) 4 h (9 / (n : ℝ)) G - nullMass (n := n) (9 / (n : ℝ)) G)) =
      eventMass (alternativeMass (n := n) 4 h (9 / (n : ℝ))) E - eventMass (nullMass (n := n) (9 / (n : ℝ))) E := by
    rw [Finset.sum_sub_distrib, event_filter, event_filter]
  rw [he] at htv
  exact htv

theorem distance_lower (h n : ℕ) (hK : treeSize 4 h ≤ n) (R Q : ℝ)
    (hcond : ∀ f : Planting 4 h n,
      average (U3PlantedMass.forceProb (9 / (n : ℝ)) (U3PlantedEmbedding.plantedEdges f)) Finset.univ
        (fun G => if ¬ U3PlantedNull.Test h G then 1 else 0) ≤ R)
    (hnull : average (fun _ : Edge n => 9 / (n : ℝ)) Finset.univ
      (fun G => if U3PlantedNull.Test h G then 1 else 0) ≤ Q) :
    1 - R - Q ≤ detectionDistance 4 h n 9 := by
  classical
  have hC := planting_card_pos hK
  have hcomp : eventMass (alternativeMass (n := n) 4 h (9 / (n : ℝ))) (fun G => ¬ U3PlantedNull.Test h G) ≤ R := by
    rw [event_alternative]
    apply (div_le_iff₀ hC).mpr
    calc
      _ ≤ ∑ f : Planting 4 h n, R := by
        apply Finset.sum_le_sum
        intro f hf
        rw [event_conditional]
        exact hcond f
      _ = _ := by simp [mul_comm]
  have hpair := event_complement (alternativeMass (n := n) 4 h (9 / (n : ℝ))) (U3PlantedNull.Test h)
  rw [alternative_sum _ (ne_of_gt hC)] at hpair
  have hnull' : eventMass (nullMass (n := n) (9 / (n : ℝ))) (U3PlantedNull.Test h) ≤ Q := by
    rw [event_null]
    exact hnull
  have hdist := event_difference_le_distance h n hK (U3PlantedNull.Test h)
  linarith

end U3PlantedRegistered

namespace U3PlantedSequence

open Filter
open scoped BigOperators Topology

lemma variance_error_eq (h : ℕ) :
    (9 * (15 : ℝ) ^ h) / (((4 : ℝ) ^ h / 4) ^ 2) = 144 * (15 / 16 : ℝ) ^ h := by
  have h4 : ((4 : ℝ) ^ h) ^ 2 = (16 : ℝ) ^ h := by
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul]
    norm_num
  have hden : ((4 : ℝ) ^ h / 4) ^ 2 = (16 : ℝ) ^ h / 16 := by
    rw [div_pow, h4]
    norm_num
  rw [hden, div_pow]
  field_simp
  ring

lemma null_error_eq (h : ℕ) :
    Real.exp (-(((4 : ℝ) ^ h / 2) ^ 2) / (36 * (15 : ℝ) ^ h)) =
      Real.exp (-((16 / 15 : ℝ) ^ h) / 144) := by
  congr 1
  have h4 : ((4 : ℝ) ^ h) ^ 2 = (16 : ℝ) ^ h := by
    rw [← pow_mul, Nat.mul_comm h 2, pow_mul]
    norm_num
  have hden : ((4 : ℝ) ^ h / 2) ^ 2 = (16 : ℝ) ^ h / 4 := by
    rw [div_pow, h4]
    norm_num
  rw [hden, div_pow]
  field_simp
  ring

lemma shortcut_bound (h : ℕ) :
    ((9 / (((65536 : ℕ) ^ h : ℕ) : ℝ)) * (U3PlantedAsymptotics.treeSize h : ℝ)) *
      (∑ j ∈ Finset.range (h - 1), (14 : ℝ) ^ j) ≤ 9 * (70 / 65536 : ℝ) ^ h := by
  have hk : (U3PlantedAsymptotics.treeSize h : ℝ) ≤ (5 : ℝ) ^ h := by
    exact_mod_cast U3PlantedAsymptotics.treeSize_le_five_pow h
  have hs : (∑ j ∈ Finset.range (h - 1), (14 : ℝ) ^ j) ≤ (14 : ℝ) ^ h := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le h 1))
      (fun j hj hn => by positivity)).trans
    exact U3PlantedLastArithmetic.sum_fourteen_le h
  calc
    _ ≤ (9 / (((65536 : ℕ) ^ h : ℕ) : ℝ) * (5 : ℝ) ^ h) * (14 : ℝ) ^ h := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hk (by positivity)
      · exact hs
      · exact Finset.sum_nonneg (fun j hj => by positivity)
      · positivity
    _ = _ := by
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [div_pow]
      have hp : (70 : ℝ) ^ h = (5 : ℝ) ^ h * (14 : ℝ) ^ h := by rw [← mul_pow]; norm_num
      rw [hp]
      ring

noncomputable def totalError (h : ℕ) : ℝ :=
  9 * (70 / 65536 : ℝ) ^ h + (14 / 15 : ℝ) ^ h + 144 * (15 / 16 : ℝ) ^ h +
    (65536 : ℝ) ^ h * Real.exp (-((16 / 15 : ℝ) ^ h) / 144)

lemma totalError_tendsto : Tendsto totalError atTop (𝓝 0) := by
  change Tendsto (fun h : ℕ =>
    9 * (70 / 65536 : ℝ) ^ h + (14 / 15 : ℝ) ^ h + 144 * (15 / 16 : ℝ) ^ h +
      (65536 : ℝ) ^ h * Real.exp (-((16 / 15 : ℝ) ^ h) / 144)) atTop (𝓝 0)
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (70 / 65536 : ℝ) by norm_num) (by norm_num : (70 / 65536 : ℝ) < 1)
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (14 / 15 : ℝ) by norm_num) (by norm_num : (14 / 15 : ℝ) < 1)
  have hc := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (15 / 16 : ℝ) by norm_num) (by norm_num : (15 / 16 : ℝ) < 1)
  simpa only [totalError, mul_zero, zero_add] using
    (((ha.const_mul 9).add hb).add (hc.const_mul 144)).add U3PlantedAsymptotics.null_error_tendsto

theorem root_disproof_of_bound
    (hbound : ∀ h : ℕ, 0 < h → 1 - totalError h ≤
      OMA.S_arxiv_1811_01800.detectionDistance 4 h ((65536 : ℕ) ^ h) 9) :
    ¬ OMA.S_arxiv_1811_01800.RegisteredTarget := by
  intro hm
  have hcrit : OMA.S_arxiv_1811_01800.criticalDensity 4 < 9 :=
    U3Planted.criticalDensity_four_lt_nine
  have hfit : ∀ᶠ n : ℕ in atTop,
      OMA.S_arxiv_1811_01800.treeSize 4 (U3PlantedAsymptotics.height n) ≤ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact U3PlantedAsymptotics.treeSize_fits (by omega)
  have hsmall : Tendsto (fun n : ℕ =>
      (OMA.S_arxiv_1811_01800.treeSize 4 (U3PlantedAsymptotics.height n) : ℝ) / Real.sqrt n)
      atTop (𝓝 0) := U3PlantedAsymptotics.treeSize_subsqrt
  have hvanish := (hm 4 9 U3PlantedAsymptotics.height (by norm_num) (by norm_num) hcrit hfit).1 hsmall
  have hnseq : Tendsto (fun h : ℕ => U3PlantedAsymptotics.base ^ h) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num [U3PlantedAsymptotics.base])
  have hseq : Tendsto (fun h : ℕ => OMA.S_arxiv_1811_01800.detectionDistance 4 h
      (U3PlantedAsymptotics.base ^ h) 9) atTop (𝓝 0) := by
    simpa only [Function.comp_def, U3PlantedAsymptotics.height_pow] using hvanish.comp hnseq
  have hl : Tendsto (fun h : ℕ => 1 - totalError h) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub totalError_tendsto
  have he : ∀ᶠ h : ℕ in atTop, 1 - totalError h ≤
      OMA.S_arxiv_1811_01800.detectionDistance 4 h (U3PlantedAsymptotics.base ^ h) 9 := by
    filter_upwards [eventually_ge_atTop 1] with h hh
    exact hbound h (by omega)
  have hfalse : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hl hseq he
  norm_num at hfalse

end U3PlantedSequence

namespace U3PlantedWhole

open scoped BigOperators
open U3PlantedBFS U3PlantedMass U3PlantedTree U3PlantedEmbedding

lemma force_row_fourteen {h n : ℕ} (f : Planting h n) (hn : 9 ≤ n) (u : Fin n) :
    (∑ e ∈ star Finset.univ u, forceProb (9 / (n : ℝ)) (plantedEdges f) e) ≤ 14 := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr := row_force_le (by positivity : 0 ≤ 9 / (n : ℝ)) (plantedEdges f) 5 (planted_degree_le f) u
  have he : (9 / (n : ℝ)) * n = 9 := by field_simp
  rw [he] at hr
  norm_num at hr
  exact hr

lemma vertices_le_cutoff {h n : ℕ} (f : Planting h n) : ((vertices f).card : ℝ) ≤ (15 : ℝ) ^ h := by
  rw [vertices_card]
  have hk : (treeSize h : ℝ) ≤ (5 : ℝ) ^ h := by
    exact_mod_cast U3PlantedAsymptotics.treeSize_le_five_pow h
  exact hk.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) h)

lemma sequence_nine_le {h : ℕ} (hh : 0 < h) : 9 ≤ (65536 : ℕ) ^ h := by
  cases h with
  | zero => omega
  | succ k =>
    have hp : 0 < (65536 : ℕ) ^ k := pow_pos (by norm_num) k
    rw [pow_succ]
    omega

theorem distance_lower_sequence (h : ℕ) (hh : 0 < h) :
    1 - U3PlantedSequence.totalError h ≤
      OMA.S_arxiv_1811_01800.detectionDistance 4 h ((65536 : ℕ) ^ h) 9 := by
  classical
  let n : ℕ := (65536 : ℕ) ^ h
  let R : ℝ := 9 * (70 / 65536 : ℝ) ^ h + (14 / 15 : ℝ) ^ h + 144 * (15 / 16 : ℝ) ^ h
  let Q : ℝ := (65536 : ℝ) ^ h * Real.exp (-((16 / 15 : ℝ) ^ h) / 144)
  have hn : 9 ≤ n := sequence_nine_le hh
  have hK : OMA.S_arxiv_1811_01800.treeSize 4 h ≤ n :=
    (U3PlantedAsymptotics.treeSize_le_five_pow h).trans (Nat.pow_le_pow_left (by norm_num) h)
  have hloss : 60 * ((15 : ℝ) ^ h) ^ 2 / (n : ℝ) ≤ (4 : ℝ) ^ h / 4 := by
    simpa only [n, Nat.cast_pow, Nat.cast_ofNat] using U3PlantedLastArithmetic.collision_bound hh
  have hlast : U3PlantedLastLayer.lastError h = 144 * (15 / 16 : ℝ) ^ h :=
    U3PlantedSequence.variance_error_eq h
  have herr : U3PlantedNull.error h = Real.exp (-((16 / 15 : ℝ) ^ h) / 144) :=
    U3PlantedSequence.null_error_eq h
  have hcond : ∀ f : OMA.S_arxiv_1811_01800.Planting 4 h n,
      U3PlantedFinite.average (forceProb (9 / (n : ℝ)) (plantedEdges f)) Finset.univ
        (fun G => if ¬ U3PlantedNull.Test h G then 1 else 0) ≤ R := by
    intro f
    let fOwn : U3PlantedEmbedding.Planting h n := f
    change U3PlantedFinite.average (forceProb (9 / (n : ℝ)) (plantedEdges fOwn)) Finset.univ
      (fun G => if ¬ U3PlantedNull.Test h G then 1 else 0) ≤ R
    have ha := U3PlantedAlternative.test_failure_le fOwn hh hn (vertices_le_cutoff fOwn) hloss
      (force_row_fourteen fOwn hn)
    have hb : ((9 / (n : ℝ)) * (vertices fOwn).card) *
        (∑ j ∈ Finset.range (h - 1), (14 : ℝ) ^ j) ≤ 9 * (70 / 65536 : ℝ) ^ h := by
      rw [vertices_card fOwn]
      exact U3PlantedSequence.shortcut_bound h
    calc
      _ ≤ ((9 / (n : ℝ)) * (vertices fOwn).card) *
          (∑ j ∈ Finset.range (h - 1), (14 : ℝ) ^ j) +
          (14 / 15 : ℝ) ^ h + U3PlantedLastLayer.lastError h := ha
      _ ≤ 9 * (70 / 65536 : ℝ) ^ h + (14 / 15 : ℝ) ^ h + U3PlantedLastLayer.lastError h := by
        linarith
      _ = R := by rw [hlast]
  have hnull : U3PlantedFinite.average (fun _ : Edge n => 9 / (n : ℝ)) Finset.univ
      (fun G => if U3PlantedNull.Test h G then 1 else 0) ≤ Q := by
    simpa only [herr, n, Nat.cast_pow, Nat.cast_ofNat] using U3PlantedNull.test_probability_le hn h
  have hd := U3PlantedRegistered.distance_lower h n hK R Q hcond hnull
  have he : 1 - U3PlantedSequence.totalError h = 1 - R - Q := by
    dsimp [U3PlantedSequence.totalError, R, Q]
    ring
  rw [he]
  exact hd

theorem whole_disproof : ¬ OMA.S_arxiv_1811_01800.RegisteredTarget :=
  U3PlantedSequence.root_disproof_of_bound distance_lower_sequence

end U3PlantedWhole


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1811_01800.main) :=
  U3PlantedWhole.whole_disproof
