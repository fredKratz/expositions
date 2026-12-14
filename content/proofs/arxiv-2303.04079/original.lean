import OMAStatements.S_arxiv_2303_04079

open OMA.S_arxiv_2303_04079
open scoped BigOperators Classical

namespace OMA.P_arxiv_2303_04079

/-! ### Section 1: Divided-difference and trigonometric signotopes -/

noncomputable def divDiff {n : ℕ} (t c : Fin n → ℝ) (X : Finset (Fin n)) : ℝ :=
  ∑ x ∈ X, c x / ∏ y ∈ X.erase x, (t x - t y)

lemma divDiff_erase_sub {n : ℕ} (t c : Fin n → ℝ) (ht : StrictMono t)
    (X : Finset (Fin n)) {a b : Fin n} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    divDiff t c (X.erase a) - divDiff t c (X.erase b) = (t b - t a) * divDiff t c X := by
  have hne : ∀ x y : Fin n, x ≠ y → t x - t y ≠ 0 :=
    fun x y h => sub_ne_zero.mpr (ht.injective.ne h)
  have hprod_ne : ∀ (S : Finset (Fin n)) (x : Fin n),
      (∏ y ∈ S.erase x, (t x - t y)) ≠ 0 := fun S x =>
    Finset.prod_ne_zero_iff.mpr (fun y hy => hne x y (Finset.ne_of_mem_erase hy).symm)
  unfold divDiff
  rw [Finset.mul_sum]
  have hL1 : ∑ x ∈ X.erase a, c x / ∏ y ∈ (X.erase a).erase x, (t x - t y) =
      c b / ∏ y ∈ (X.erase a).erase b, (t b - t y) +
      ∑ x ∈ (X.erase a).erase b, c x / ∏ y ∈ (X.erase a).erase x, (t x - t y) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)]
  have hL2 : ∑ x ∈ X.erase b, c x / ∏ y ∈ (X.erase b).erase x, (t x - t y) =
      c a / ∏ y ∈ (X.erase b).erase a, (t a - t y) +
      ∑ x ∈ (X.erase b).erase a, c x / ∏ y ∈ (X.erase b).erase x, (t x - t y) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, ha⟩)]
  have hR : ∑ x ∈ X, (t b - t a) * (c x / ∏ y ∈ X.erase x, (t x - t y)) =
      (t b - t a) * (c a / ∏ y ∈ X.erase a, (t a - t y)) +
      ((t b - t a) * (c b / ∏ y ∈ X.erase b, (t b - t y)) +
      ∑ x ∈ (X.erase a).erase b, (t b - t a) * (c x / ∏ y ∈ X.erase x, (t x - t y))) := by
    rw [← Finset.add_sum_erase _ _ ha,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)]
  rw [hL1, hL2, hR]
  have hba_eq : (X.erase b).erase a = (X.erase a).erase b := Finset.erase_right_comm
  rw [hba_eq]
  have hterm_b : c b / ∏ y ∈ (X.erase a).erase b, (t b - t y) =
      (t b - t a) * (c b / ∏ y ∈ X.erase b, (t b - t y)) := by
    have hpb : ∏ y ∈ X.erase b, (t b - t y) =
        (t b - t a) * ∏ y ∈ (X.erase b).erase a, (t b - t y) :=
      (Finset.mul_prod_erase (X.erase b) (fun y => t b - t y)
        (Finset.mem_erase.mpr ⟨hab, ha⟩)).symm
    rw [← hba_eq, hpb]
    have h1 : t b - t a ≠ 0 := hne b a hab.symm
    have h2 : (∏ y ∈ (X.erase b).erase a, (t b - t y)) ≠ 0 := hprod_ne (X.erase b) b |> fun _ =>
      Finset.prod_ne_zero_iff.mpr fun y hy =>
        hne b y (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)).symm
    field_simp [h1, h2]
  have hterm_a : -(c a / ∏ y ∈ (X.erase a).erase b, (t a - t y)) =
      (t b - t a) * (c a / ∏ y ∈ X.erase a, (t a - t y)) := by
    have hpa : ∏ y ∈ X.erase a, (t a - t y) =
        (t a - t b) * ∏ y ∈ (X.erase a).erase b, (t a - t y) :=
      (Finset.mul_prod_erase (X.erase a) (fun y => t a - t y)
        (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)).symm
    rw [hpa]
    have h1 : t a - t b ≠ 0 := hne a b hab
    have h2 : (∏ y ∈ (X.erase a).erase b, (t a - t y)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun y hy =>
        hne a y (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)).symm
    field_simp [h1, h2]
    ring
  have hsum : ∑ x ∈ (X.erase a).erase b, c x / ∏ y ∈ (X.erase a).erase x, (t x - t y) -
      ∑ x ∈ (X.erase a).erase b, c x / ∏ y ∈ (X.erase b).erase x, (t x - t y) =
      ∑ x ∈ (X.erase a).erase b, (t b - t a) * (c x / ∏ y ∈ X.erase x, (t x - t y)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxb : x ≠ b := Finset.ne_of_mem_erase hx
    have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hpb : ∏ y ∈ X.erase x, (t x - t y) =
        (t x - t b) * ∏ y ∈ (X.erase b).erase x, (t x - t y) := by
      rw [show (X.erase b).erase x = (X.erase x).erase b from Finset.erase_right_comm]
      exact (Finset.mul_prod_erase (X.erase x) (fun y => t x - t y)
        (Finset.mem_erase.mpr ⟨hxb.symm, hb⟩)).symm
    have hpa2 : ∏ y ∈ (X.erase a).erase x, (t x - t y) =
        (t x - t b) * ∏ y ∈ ((X.erase a).erase b).erase x, (t x - t y) := by
      rw [show ((X.erase a).erase b).erase x = ((X.erase a).erase x).erase b from Finset.erase_right_comm]
      exact (Finset.mul_prod_erase ((X.erase a).erase x) (fun y => t x - t y)
        (Finset.mem_erase.mpr ⟨hxb.symm, Finset.mem_erase.mpr ⟨hab.symm, hb⟩⟩)).symm
    have hpb2 : ∏ y ∈ (X.erase b).erase x, (t x - t y) =
        (t x - t a) * ∏ y ∈ ((X.erase a).erase b).erase x, (t x - t y) := by
      rw [← hba_eq,
        show ((X.erase b).erase a).erase x = ((X.erase b).erase x).erase a from Finset.erase_right_comm]
      exact (Finset.mul_prod_erase ((X.erase b).erase x) (fun y => t x - t y)
        (Finset.mem_erase.mpr ⟨hxa.symm, Finset.mem_erase.mpr ⟨hab, ha⟩⟩)).symm
    have h1 : ∏ y ∈ (X.erase a).erase x, (t x - t y) ≠ 0 := hprod_ne (X.erase a) x
    have h2 : ∏ y ∈ (X.erase b).erase x, (t x - t y) ≠ 0 := hprod_ne (X.erase b) x
    have h3 : ∏ y ∈ X.erase x, (t x - t y) ≠ 0 := hprod_ne X x
    have h4 : ∏ y ∈ ((X.erase a).erase b).erase x, (t x - t y) ≠ 0 :=
      hprod_ne ((X.erase a).erase b) x
    rw [div_sub_div _ _ h1 h2]
    have hnum : c x * (∏ y ∈ (X.erase b).erase x, (t x - t y)) -
        (∏ y ∈ (X.erase a).erase x, (t x - t y)) * c x =
        c x * ((t b - t a) * ∏ y ∈ ((X.erase a).erase b).erase x, (t x - t y)) := by
      rw [hpa2, hpb2]; ring
    have hden : (∏ y ∈ (X.erase a).erase x, (t x - t y)) *
        (∏ y ∈ (X.erase b).erase x, (t x - t y)) =
        (∏ y ∈ X.erase x, (t x - t y)) * ∏ y ∈ ((X.erase a).erase b).erase x, (t x - t y) := by
      rw [hpa2, hpb]; ring
    rw [hnum, hden]
    field_simp [h3, h4]
  linarith [hterm_b, hterm_a, hsum]

lemma isSignotope_divDiff {n : ℕ} (r : ℕ) (t c : Fin n → ℝ) (ht : StrictMono t) :
    IsSignotope r (fun X => decide (0 < divDiff t c X)) := by
  intro X _ a ha b hb c' hc' hab hbc heq
  have h1 := divDiff_erase_sub t c ht X ha hb hab.ne
  have h2 := divDiff_erase_sub t c ht X hb hc' hbc.ne
  have ht1 : 0 < t b - t a := sub_pos.mpr (ht hab)
  have ht2 : 0 < t c' - t b := sub_pos.mpr (ht hbc)
  have hpos_iff : (0 < divDiff t c (X.erase a)) ↔ (0 < divDiff t c (X.erase c')) := by
    simpa [decide_eq_decide] using heq
  have hmid : (0 < divDiff t c (X.erase a)) ↔ (0 < divDiff t c (X.erase b)) := by
    rcases le_total 0 (divDiff t c X) with hX | hX
    · have hba : divDiff t c (X.erase b) ≤ divDiff t c (X.erase a) := by nlinarith
      have hcb : divDiff t c (X.erase c') ≤ divDiff t c (X.erase b) := by nlinarith
      constructor
      · intro ha0; exact lt_of_lt_of_le (hpos_iff.mp ha0) hcb
      · intro hb0; exact lt_of_lt_of_le hb0 hba
    · have hab' : divDiff t c (X.erase a) ≤ divDiff t c (X.erase b) := by nlinarith
      have hbc' : divDiff t c (X.erase b) ≤ divDiff t c (X.erase c') := by nlinarith
      constructor
      · intro ha0; exact lt_of_lt_of_le ha0 hab'
      · intro hb0; exact hpos_iff.mpr (lt_of_lt_of_le hb0 hbc')
  simpa [decide_eq_decide] using hmid

lemma divDiff_const_one {n : ℕ} (t : Fin n → ℝ) (ht : StrictMono t) :
    ∀ k : ℕ, 2 ≤ k → ∀ X : Finset (Fin n), X.card = k →
      divDiff t (fun _ => 1) X = 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro X hX
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX
    unfold divDiff
    rw [Finset.sum_pair hab]
    have hae : ({a, b} : Finset (Fin n)).erase a = {b} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxa, rfl | rfl⟩; exact (hxa rfl).elim; rfl
      · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
    have hbe : ({a, b} : Finset (Fin n)).erase b = {a} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxb, rfl | rfl⟩; rfl; exact (hxb rfl).elim
      · rintro rfl; exact ⟨hab, Or.inl rfl⟩
    rw [hae, hbe, Finset.prod_singleton, Finset.prod_singleton]
    have hne : t a - t b ≠ 0 := sub_ne_zero.mpr (ht.injective.ne hab)
    have hne' : t b - t a ≠ 0 := sub_ne_zero.mpr (ht.injective.ne hab.symm)
    field_simp [hne, hne']
    ring
  | succ k hk ih =>
    intro X hX
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    have hsub := divDiff_erase_sub t (fun _ => 1) ht X ha hb hab
    have hca : (X.erase a).card = k := by rw [Finset.card_erase_of_mem ha, hX]; omega
    have hcb : (X.erase b).card = k := by rw [Finset.card_erase_of_mem hb, hX]; omega
    rw [ih _ hca, ih _ hcb, sub_self] at hsub
    have hne : t b - t a ≠ 0 := sub_ne_zero.mpr (ht.injective.ne hab.symm)
    exact (mul_eq_zero.mp hsub.symm).resolve_left hne

lemma divDiff_mul_t {n : ℕ} (t g : Fin n → ℝ) (ht : StrictMono t)
    (X : Finset (Fin n)) {a : Fin n} (ha : a ∈ X) :
    divDiff t (fun i => t i * g i) X =
      divDiff t g (X.erase a) + t a * divDiff t g X := by
  unfold divDiff
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ ha,
    ← Finset.add_sum_erase X (fun x => t a * (g x / ∏ y ∈ X.erase x, (t x - t y))) ha]
  have hmain : ∑ x ∈ X.erase a, t x * g x / ∏ y ∈ X.erase x, (t x - t y) =
      ∑ x ∈ X.erase a, g x / ∏ y ∈ (X.erase a).erase x, (t x - t y) +
      ∑ x ∈ X.erase a, t a * (g x / ∏ y ∈ X.erase x, (t x - t y)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxa : x ≠ a := Finset.ne_of_mem_erase hx
    have hpa : ∏ y ∈ X.erase x, (t x - t y) =
        (t x - t a) * ∏ y ∈ (X.erase a).erase x, (t x - t y) := by
      rw [show (X.erase a).erase x = (X.erase x).erase a from Finset.erase_right_comm]
      exact (Finset.mul_prod_erase (X.erase x) (fun y => t x - t y)
        (Finset.mem_erase.mpr ⟨hxa.symm, ha⟩)).symm
    have h1 : t x - t a ≠ 0 := sub_ne_zero.mpr (ht.injective.ne hxa)
    have h2 : ∏ y ∈ (X.erase a).erase x, (t x - t y) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun y hy =>
        sub_ne_zero.mpr (ht.injective.ne (Finset.ne_of_mem_erase hy).symm)
    rw [hpa]
    field_simp [h1, h2]
    ring
  rw [hmain]
  ring

lemma divDiff_pow_eq_zero {n : ℕ} (t : Fin n → ℝ) (ht : StrictMono t) :
    ∀ d : ℕ, ∀ X : Finset (Fin n), d + 1 < X.card →
      divDiff t (fun i => (t i) ^ d) X = 0 := by
  intro d
  induction d with
  | zero =>
    intro X hX
    simpa using divDiff_const_one t ht X.card (by omega) X rfl
  | succ d ih =>
    intro X hX
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hstep := divDiff_mul_t t (fun i => (t i) ^ d) ht X ha
    have hpow : (fun i => (t i) ^ (d + 1)) = (fun i => t i * (t i) ^ d) := by
      ext i; rw [pow_succ']
    rw [hpow, hstep]
    have hca : d + 1 < (X.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    rw [ih (X.erase a) hca, ih X (by omega), mul_zero, add_zero]

lemma divDiff_add {n : ℕ} (t c₁ c₂ : Fin n → ℝ) (X : Finset (Fin n)) :
    divDiff t (fun i => c₁ i + c₂ i) X = divDiff t c₁ X + divDiff t c₂ X := by
  unfold divDiff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => add_div _ _ _

lemma divDiff_smul {n : ℕ} (t c : Fin n → ℝ) (a : ℝ) (X : Finset (Fin n)) :
    divDiff t (fun i => a * c i) X = a * divDiff t c X := by
  unfold divDiff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => mul_div_assoc a _ _

lemma divDiff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (t : Fin n → ℝ) (f : ι → Fin n → ℝ)
    (X : Finset (Fin n)) :
    divDiff t (fun i => ∑ j ∈ s, f j i) X = ∑ j ∈ s, divDiff t (f j) X := by
  induction s using Finset.induction_on with
  | empty => simp [divDiff]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [divDiff_add, ih]

noncomputable def trigSum {n : ℕ} (θ w : Fin n → ℝ) (X : Finset (Fin n)) : ℝ :=
  ∑ x ∈ X, w x / ∏ y ∈ X.erase x, Real.sin (θ x - θ y)

lemma divDiff_tan_eq_trigSum {n : ℕ} (r : ℕ) (hr : 2 ≤ r) (θ w : Fin n → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (X : Finset (Fin n)) (hX : X.card = r) :
    divDiff (fun i => Real.tan (θ i)) (fun i => w i / (Real.cos (θ i)) ^ (r - 2)) X =
      (∏ z ∈ X, Real.cos (θ z)) * trigSum θ w X := by
  have hcos : ∀ i, 0 < Real.cos (θ i) := fun i =>
    Real.cos_pos_of_mem_Ioo (hθ i)
  unfold divDiff trigSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hcard : (X.erase x).card = r - 1 := by rw [Finset.card_erase_of_mem hx, hX]
  have hprod_tan : ∏ y ∈ X.erase x, (Real.tan (θ x) - Real.tan (θ y)) =
      (∏ y ∈ X.erase x, Real.sin (θ x - θ y)) /
      ((Real.cos (θ x)) ^ (r - 1) * ∏ y ∈ X.erase x, Real.cos (θ y)) := by
    have h1 : ∀ y ∈ X.erase x,
        Real.tan (θ x) - Real.tan (θ y) =
          Real.sin (θ x - θ y) / (Real.cos (θ x) * Real.cos (θ y)) := fun y _ => by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
        div_sub_div _ _ (hcos x).ne' (hcos y).ne', Real.sin_sub]
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, hcard]
  have hprod_cos : ∏ z ∈ X, Real.cos (θ z) =
      Real.cos (θ x) * ∏ y ∈ X.erase x, Real.cos (θ y) :=
    (Finset.mul_prod_erase X (fun z => Real.cos (θ z)) hx).symm
  have hpow : (Real.cos (θ x)) ^ (r - 1) = Real.cos (θ x) * (Real.cos (θ x)) ^ (r - 2) := by
    have : r - 1 = (r - 2) + 1 := by omega
    rw [this, pow_succ']
  rw [hprod_tan, hprod_cos, hpow]
  have hcx : Real.cos (θ x) ≠ 0 := (hcos x).ne'
  have hpx : (∏ y ∈ X.erase x, Real.cos (θ y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y _ => (hcos y).ne'
  have hpow_ne : (Real.cos (θ x)) ^ (r - 2) ≠ 0 := pow_ne_zero _ hcx
  by_cases hsin : (∏ y ∈ X.erase x, Real.sin (θ x - θ y)) = 0
  · simp [hsin]
  · field_simp [hcx, hpx, hpow_ne, hsin]

lemma isSignotope_trigSum {n : ℕ} (r : ℕ) (hr : 2 ≤ r) (θ w : Fin n → ℝ)
    (hθ_mem : ∀ i, θ i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ_mono : StrictMono θ) :
    IsSignotope r (fun X => decide (0 < trigSum θ w X)) := by
  have htan : StrictMono (fun i => Real.tan (θ i)) := fun a b hab =>
    Real.strictMonoOn_tan (hθ_mem a) (hθ_mem b) (hθ_mono hab)
  have hbase := isSignotope_divDiff r (fun i => Real.tan (θ i))
    (fun i => w i / (Real.cos (θ i)) ^ (r - 2)) htan
  have heq_on : ∀ Y : Finset (Fin n), Y.card = r →
      decide (0 < trigSum θ w Y) =
      decide (0 < divDiff (fun i => Real.tan (θ i))
        (fun i => w i / (Real.cos (θ i)) ^ (r - 2)) Y) := fun Y hY => by
    rw [divDiff_tan_eq_trigSum r hr θ w hθ_mem Y hY]
    have hcos_pos : 0 < ∏ z ∈ Y, Real.cos (θ z) :=
      Finset.prod_pos fun z _ => Real.cos_pos_of_mem_Ioo (hθ_mem z)
    simp [mul_pos_iff_of_pos_left hcos_pos]
  intro X hX a ha b hb c hc hab hbc h
  have hca : (X.erase a).card = r := by rw [Finset.card_erase_of_mem ha, hX]; omega
  have hcb : (X.erase b).card = r := by rw [Finset.card_erase_of_mem hb, hX]; omega
  have hcc : (X.erase c).card = r := by rw [Finset.card_erase_of_mem hc, hX]; omega
  dsimp only at h ⊢
  rw [heq_on _ hca, heq_on _ hcc] at h
  rw [heq_on _ hca, heq_on _ hcb]
  exact hbase X hX a ha b hb c hc hab hbc h

lemma trigSum_const_one_eq_zero {n : ℕ} (r : ℕ) (hr : 2 ≤ r) (heven : Even r)
    (θ : Fin n → ℝ) (hθ_mem : ∀ i, θ i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ_mono : StrictMono θ) (X : Finset (Fin n)) (hX : X.card = r) :
    trigSum θ (fun _ => 1) X = 0 := by
  obtain ⟨k, hk⟩ := heven
  have hk1 : 1 ≤ k := by omega
  have hcos_pos : ∀ i, 0 < Real.cos (θ i) := fun i => Real.cos_pos_of_mem_Ioo (hθ_mem i)
  have htan_mono : StrictMono (fun i => Real.tan (θ i)) := fun a b hab =>
    Real.strictMonoOn_tan (hθ_mem a) (hθ_mem b) (hθ_mono hab)
  have hsec : ∀ i, (1 : ℝ) / (Real.cos (θ i)) ^ (r - 2) =
      (1 + (Real.tan (θ i)) ^ 2) ^ (k - 1) := fun i => by
    have h1 : 1 + (Real.tan (θ i)) ^ 2 = 1 / (Real.cos (θ i)) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 (hcos_pos i).ne')]
      rw [Real.cos_sq_add_sin_sq]
    rw [h1, div_pow, one_pow, ← pow_mul]
    congr 2; omega
  have hdd := divDiff_tan_eq_trigSum r hr θ (fun _ => 1) hθ_mem X hX
  have hzero : divDiff (fun i => Real.tan (θ i))
      (fun i => 1 / (Real.cos (θ i)) ^ (r - 2)) X = 0 := by
    have hfun : (fun i => (1 : ℝ) / (Real.cos (θ i)) ^ (r - 2)) =
        (fun i => ∑ j ∈ Finset.range k,
          ((k - 1).choose j : ℝ) * (Real.tan (θ i)) ^ (2 * j)) := by
      ext i
      rw [hsec i, add_comm, add_pow]
      have hk_eq : k - 1 + 1 = k := by omega
      rw [hk_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, mul_comm, ← pow_mul]
    rw [hfun, divDiff_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [divDiff_smul]
    have hjlt : j < k := Finset.mem_range.mp hj
    have hdlt : 2 * j + 1 < X.card := by omega
    rw [divDiff_pow_eq_zero _ htan_mono (2 * j) X hdlt, mul_zero]
  rw [hzero] at hdd
  have hprod_pos : 0 < ∏ z ∈ X, Real.cos (θ z) := Finset.prod_pos fun z _ => hcos_pos z
  exact (mul_eq_zero.mp hdd.symm).resolve_left hprod_pos.ne'

lemma trigSum_one_sub {n : ℕ} (r : ℕ) (hr : 2 ≤ r) (heven : Even r)
    (θ w : Fin n → ℝ) (hθ_mem : ∀ i, θ i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ_mono : StrictMono θ) (X : Finset (Fin n)) (hX : X.card = r) :
    trigSum θ (fun i => 1 - w i) X = -trigSum θ w X := by
  have hsub : trigSum θ (fun i => 1 - w i) X =
      trigSum θ (fun _ => 1) X - trigSum θ w X := by
    unfold trigSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => sub_div _ _ _
  rw [hsub, trigSum_const_one_eq_zero r hr heven θ hθ_mem hθ_mono X hX, zero_sub]

/-! ### Section 2: Signotope symmetries, fliple forcing, and propagation helpers -/

def ExtendsOn {n : ℕ} (r : ℕ) (S : Finset (Fin n) → ℝ)
    (A B : Finset (Fin n)) (k : Fin (n + 1)) : Prop :=
  ∃ t : Signs (n + 1),
    IsSignotope r t ∧
    (∀ X : Finset (Fin n), X.card = r → S X ≠ 0 →
      t (X.map k.succAboveEmb) = decide (0 < S X)) ∧
    IsFliple r t (insert k (A.map k.succAboveEmb)) ∧
    IsFliple r t (insert k (B.map k.succAboveEmb))

lemma extendsAt_to_extendsOn {n : ℕ} (r : ℕ) (S : Finset (Fin n) → ℝ)
    (A B : Finset (Fin n))
    (h : ExtendsAt r (fun X => decide (0 < S X)) A B) :
    ∃ k : Fin (n + 1), ExtendsOn r S A B k := by
  obtain ⟨k, t, ht, hres, hfA, hfB⟩ := h
  exact ⟨k, t, ht, fun X hX _ => hres X hX, hfA, hfB⟩

lemma extendsOn_swap {n : ℕ} {r : ℕ} {S : Finset (Fin n) → ℝ}
    {A B : Finset (Fin n)} {k : Fin (n + 1)} :
    ExtendsOn r S A B k → ExtendsOn r S B A k :=
  fun ⟨t, ht, hres, hfA, hfB⟩ => ⟨t, ht, hres, hfB, hfA⟩

lemma k_lt_succAbove_iff {n : ℕ} (k : Fin (n + 1)) (y : Fin n) :
    k < k.succAbove y ↔ k ≤ y.castSucc := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [Fin.succAbove_of_castSucc_lt k y hlt] at h
    exact absurd (lt_trans h hlt) (lt_irrefl _)
  · intro h
    rw [Fin.succAbove_of_le_castSucc k y h]
    rw [Fin.lt_def]
    rw [Fin.le_def] at h
    simp only [Fin.val_castSucc] at h
    simp only [Fin.val_succ]
    omega

lemma succAbove_lt_k_iff {n : ℕ} (k : Fin (n + 1)) (y : Fin n) :
    k.succAbove y < k ↔ y.castSucc < k := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    exact absurd (lt_trans h ((k_lt_succAbove_iff k y).mpr hge)) (lt_irrefl _)
  · intro h
    rw [Fin.succAbove_of_castSucc_lt k y h]
    exact h

lemma fliple_forced {n : ℕ} {r : ℕ} {S : Finset (Fin n) → ℝ}
    {t : Signs (n + 1)} {F : Finset (Fin n)} {k : Fin (n + 1)}
    (ht : IsSignotope r t)
    (hf : IsFliple r t (insert k (F.map k.succAboveEmb)))
    (hF : F.card = r - 1)
    {a y : Fin n} (ha : a ∈ F) (hy : y ∉ F)
    (hres : t ((insert y F).map k.succAboveEmb) = decide (0 < S (insert y F))) :
    t (insert k ((insert y (F.erase a)).map k.succAboveEmb)) =
      if (a < y ↔ k ≤ y.castSucc) then decide (0 < S (insert y F))
      else !decide (0 < S (insert y F)) := by
  have hr1 : 1 ≤ r := by
    have := hf.1
    rw [Finset.card_insert_of_notMem, Finset.card_map] at this
    · omega
    · simp
  set F' : Finset (Fin (n + 1)) := insert k (F.map k.succAboveEmb)
  set X : Finset (Fin (n + 1)) := insert k ((insert y F).map k.succAboveEmb)
  set py : Fin (n + 1) := k.succAbove y
  set pa : Fin (n + 1) := k.succAbove a
  have hX_card : X.card = r + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_insert_of_notMem hy, hF]
    · omega
    · simp
  have hpy_mem : py ∈ X := by simp [X, py]
  have hpa_mem : pa ∈ X := by simp [X, pa, ha]
  have hk_mem : k ∈ X := by simp [X]
  have hpy_ne_k : py ≠ k := k.succAbove_ne y
  have hpa_ne_k : pa ≠ k := k.succAbove_ne a
  have hay : a ≠ y := fun h => hy (h ▸ ha)
  have hpa_ne_py : pa ≠ py := fun h => hay (k.succAboveEmb.injective h)
  have hXe_py : X.erase py = F' := by
    ext z
    simp only [X, F', py, Finset.mem_erase, Finset.mem_insert, Finset.mem_map,
      Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨hz, rfl | ⟨u, rfl | hu, rfl⟩⟩
      · exact Or.inl rfl
      · exact (hz rfl).elim
      · exact Or.inr ⟨u, hu, rfl⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨hpy_ne_k.symm, Or.inl rfl⟩
      · exact ⟨fun h => hy (k.succAboveEmb.injective h ▸ hu), Or.inr ⟨u, Or.inr hu, rfl⟩⟩
  have hXe_k : X.erase k = (insert y F).map k.succAboveEmb := by
    rw [Finset.erase_insert]
    simp
  have hXe_pa : X.erase pa = insert k ((insert y (F.erase a)).map k.succAboveEmb) := by
    ext z
    simp only [X, pa, Finset.mem_erase, Finset.mem_insert, Finset.mem_map,
      Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨hz, rfl | ⟨u, hu, rfl⟩⟩
      · exact Or.inl rfl
      · rcases hu with rfl | hu
        · exact Or.inr ⟨u, Or.inl rfl, rfl⟩
        · exact Or.inr ⟨u, Or.inr ⟨fun h => hz (by rw [h]), hu⟩, rfl⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨hpa_ne_k.symm, Or.inl rfl⟩
      · rcases hu with rfl | ⟨hua, hu⟩
        · exact ⟨hpa_ne_py.symm, Or.inr ⟨u, Or.inl rfl, rfl⟩⟩
        · exact ⟨fun h => hua (k.succAboveEmb.injective h), Or.inr ⟨u, Or.inr hu, rfl⟩⟩
  have hflip := hf.2
  have hne_F'_k : X.erase k ≠ F' := by
    intro h; have : k ∈ X.erase k := h.symm ▸ Finset.mem_insert_self k _
    exact Finset.notMem_erase k X this
  have hne_F'_pa : X.erase pa ≠ F' := by
    intro h; have : py ∈ F' := h ▸ Finset.mem_erase.mpr ⟨hpa_ne_py.symm, hpy_mem⟩
    have : py ∈ X.erase py := hXe_py.symm ▸ this
    exact Finset.notMem_erase py X this
  have hpa_lt_py : pa < py ↔ a < y := k.succAbove_lt_succAbove_iff
  have hpy_lt_pa : py < pa ↔ y < a := k.succAbove_lt_succAbove_iff
  have hk_lt_py : k < py ↔ k ≤ y.castSucc := k_lt_succAbove_iff k y
  have hpy_lt_k : py < k ↔ y.castSucc < k := succAbove_lt_k_iff k y
  have hbetween : ∀ u w : Fin (n + 1), u ∈ X → w ∈ X → u < py → py < w →
      X.erase u ≠ F' → X.erase w ≠ F' → t (X.erase u) ≠ t (X.erase w) := by
    intro u w hu hw hup hpw huf hwf heq
    have h1 := ht X hX_card u hu py hpy_mem w hw hup hpw heq
    have h2 := hflip X hX_card u hu py hpy_mem w hw hup hpw (by simp [huf, hwf, heq])
    simp only [huf, hXe_py, ↓reduceIte] at h2
    rw [hXe_py] at h1
    rw [← h1] at h2
    cases htF : t F' <;> simp at h2
  have hsameside : ∀ u w : Fin (n + 1), u ∈ X → w ∈ X →
      ((u < w ∧ w < py) ∨ (py < u ∧ u < w)) →
      X.erase u ≠ F' → X.erase w ≠ F' → t (X.erase u) = t (X.erase w) := by
    intro u w hu hw hord huf hwf
    by_contra hne
    rcases hord with ⟨huw, hwp⟩ | ⟨hpu, huw⟩
    · by_cases htf : t (X.erase u) = t F'
      · have := ht X hX_card u hu w hw py hpy_mem huw hwp (by rw [hXe_py]; exact htf)
        exact hne this
      · have htf' : t (X.erase u) = (!t F') := by
          cases h1 : t (X.erase u) <;> cases h2 : t F' <;> simp_all
        have := hflip X hX_card u hu w hw py hpy_mem huw hwp (by simp [huf, hXe_py, htf'])
        simp only [huf, hwf, ↓reduceIte] at this
        exact hne this
    · by_cases htf : t F' = t (X.erase w)
      · have := ht X hX_card py hpy_mem u hu w hw hpu huw (by rw [hXe_py]; exact htf)
        rw [hXe_py] at this
        exact hne (this.symm.trans htf)
      · have htf' : (!t F') = t (X.erase w) := by
          cases h1 : t (X.erase w) <;> cases h2 : t F' <;> simp_all
        have := hflip X hX_card py hpy_mem u hu w hw hpu huw (by simp [hwf, hXe_py, htf'])
        simp only [huf, hXe_py, ↓reduceIte] at this
        exact hne (this.symm.trans htf')
  rw [← hXe_pa, ← hres, ← hXe_k]
  split_ifs with hcond
  · have hsame : (pa < py ∧ k < py) ∨ (py < pa ∧ py < k) := by
      rw [hpa_lt_py, hk_lt_py, hpy_lt_pa, hpy_lt_k]
      by_cases hay_lt : a < y
      · exact Or.inl ⟨hay_lt, hcond.mp hay_lt⟩
      · have hya : y < a := lt_of_le_of_ne (not_lt.mp hay_lt) hay.symm
        have hky : y.castSucc < k := not_le.mp (fun h => hay_lt (hcond.mpr h))
        exact Or.inr ⟨hya, hky⟩
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases lt_or_gt_of_ne hpa_ne_k with hpk | hkp
      · exact hsameside pa k hpa_mem hk_mem (Or.inl ⟨hpk, h2⟩) hne_F'_pa hne_F'_k
      · exact (hsameside k pa hk_mem hpa_mem (Or.inl ⟨hkp, h1⟩) hne_F'_k hne_F'_pa).symm
    · rcases lt_or_gt_of_ne hpa_ne_k with hpk | hkp
      · exact hsameside pa k hpa_mem hk_mem (Or.inr ⟨h1, hpk⟩) hne_F'_pa hne_F'_k
      · exact (hsameside k pa hk_mem hpa_mem (Or.inr ⟨h2, hkp⟩) hne_F'_k hne_F'_pa).symm
  · have hopp : (pa < py ∧ py < k) ∨ (k < py ∧ py < pa) := by
      rw [hpa_lt_py, hk_lt_py, hpy_lt_pa, hpy_lt_k]
      by_cases hay_lt : a < y
      · have hnk : ¬ k ≤ y.castSucc := fun h => hcond ⟨fun _ => h, fun _ => hay_lt⟩
        exact Or.inl ⟨hay_lt, not_le.mp hnk⟩
      · have hya : y < a := lt_of_le_of_ne (not_lt.mp hay_lt) hay.symm
        have hkle : k ≤ y.castSucc := by
          by_contra hnk; exact hcond ⟨fun h => (hay_lt h).elim, fun h => (hnk h).elim⟩
        exact Or.inr ⟨hkle, hya⟩
    have hne : t (X.erase pa) ≠ t (X.erase k) := by
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hbetween pa k hpa_mem hk_mem h1 h2 hne_F'_pa hne_F'_k
      · exact (hbetween k pa hk_mem hpa_mem h1 h2 hne_F'_k hne_F'_pa).symm
    cases h1 : t (X.erase pa) <;> cases h2 : t (X.erase k) <;> simp_all

lemma prop_u_between_u {n : ℕ} {r : ℕ} {t : Signs (n + 1)} {k : Fin (n + 1)}
    (ht : IsSignotope r t) {Y : Finset (Fin n)} (hY : Y.card = r)
    {a b c : Fin n} (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y)
    (hab : a < b) (hbc : b < c) {v : Bool}
    (hua : t (insert k ((Y.erase a).map k.succAboveEmb)) = v)
    (huc : t (insert k ((Y.erase c).map k.succAboveEmb)) = v) :
    t (insert k ((Y.erase b).map k.succAboveEmb)) = v := by
  set X := insert k (Y.map k.succAboveEmb)
  have hX : X.card = r + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_map, hY]; simp
  have her : ∀ x : Fin n, X.erase (k.succAbove x) = insert k ((Y.erase x).map k.succAboveEmb) := by
    intro x; ext z
    simp only [X, Finset.mem_erase, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨hz, rfl | ⟨u, hu, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, ⟨fun h => hz (by rw [h]), hu⟩, rfl⟩
    · rintro (hkz | ⟨u, ⟨hux, hu⟩, rfl⟩)
      · rw [hkz]; exact ⟨(Fin.succAbove_ne k x).symm, Or.inl rfl⟩
      · exact ⟨fun h => hux (k.succAboveEmb.injective h), Or.inr ⟨u, hu, rfl⟩⟩
  have h1 := ht X hX (k.succAbove a) (by simp [X, ha]) (k.succAbove b) (by simp [X, hb])
    (k.succAbove c) (by simp [X, hc]) (k.succAbove_lt_succAbove_iff.mpr hab)
    (k.succAbove_lt_succAbove_iff.mpr hbc) (by rw [her a, her c, hua, huc])
  rw [her a, her b, hua] at h1
  exact h1.symm

lemma prop_u_left_s {n : ℕ} {r : ℕ} {t : Signs (n + 1)} {k : Fin (n + 1)}
    (ht : IsSignotope r t) {Y : Finset (Fin n)} (hY : Y.card = r)
    {b c : Fin n} (hb : b ∈ Y) (hc : c ∈ Y)
    (hkb : k ≤ b.castSucc) (hbc : b < c) {v : Bool}
    (hs : t (Y.map k.succAboveEmb) = v)
    (huc : t (insert k ((Y.erase c).map k.succAboveEmb)) = v) :
    t (insert k ((Y.erase b).map k.succAboveEmb)) = v := by
  set X := insert k (Y.map k.succAboveEmb)
  have hX : X.card = r + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_map, hY]; simp
  have herk : X.erase k = Y.map k.succAboveEmb := by rw [Finset.erase_insert]; simp
  have her : ∀ x : Fin n, X.erase (k.succAbove x) = insert k ((Y.erase x).map k.succAboveEmb) := by
    intro x; ext z
    simp only [X, Finset.mem_erase, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨hz, rfl | ⟨u, hu, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, ⟨fun h => hz (by rw [h]), hu⟩, rfl⟩
    · rintro (hkz | ⟨u, ⟨hux, hu⟩, rfl⟩)
      · rw [hkz]; exact ⟨(Fin.succAbove_ne k x).symm, Or.inl rfl⟩
      · exact ⟨fun h => hux (k.succAboveEmb.injective h), Or.inr ⟨u, hu, rfl⟩⟩
  have h1 := ht X hX k (by simp [X]) (k.succAbove b) (by simp [X, hb])
    (k.succAbove c) (by simp [X, hc]) ((k_lt_succAbove_iff k b).mpr hkb)
    (k.succAbove_lt_succAbove_iff.mpr hbc) (by rw [herk, her c, hs, huc])
  rw [herk, her b, hs] at h1
  exact h1.symm

lemma conflict_s_u_u {n : ℕ} {r : ℕ} {t : Signs (n + 1)} {k : Fin (n + 1)}
    (ht : IsSignotope r t) {Y : Finset (Fin n)} (hY : Y.card = r)
    {b c : Fin n} (hb : b ∈ Y) (hc : c ∈ Y)
    (hkb : k ≤ b.castSucc) (hbc : b < c) {v : Bool}
    (hs : t (Y.map k.succAboveEmb) = v)
    (hub : t (insert k ((Y.erase b).map k.succAboveEmb)) = !v)
    (huc : t (insert k ((Y.erase c).map k.succAboveEmb)) = v) : False := by
  have h := prop_u_left_s ht hY hb hc hkb hbc hs huc
  rw [hub] at h
  cases v <;> simp at h

lemma conflict_u_s_u {n : ℕ} {r : ℕ} {t : Signs (n + 1)} {k : Fin (n + 1)}
    (ht : IsSignotope r t) {Y : Finset (Fin n)} (hY : Y.card = r)
    {a c : Fin n} (ha : a ∈ Y) (hc : c ∈ Y)
    (hak : a.castSucc < k) (hkc : k ≤ c.castSucc) {v : Bool}
    (hua : t (insert k ((Y.erase a).map k.succAboveEmb)) = v)
    (hs : t (Y.map k.succAboveEmb) = !v)
    (huc : t (insert k ((Y.erase c).map k.succAboveEmb)) = v) : False := by
  set X := insert k (Y.map k.succAboveEmb)
  have hX : X.card = r + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_map, hY]; simp
  have herk : X.erase k = Y.map k.succAboveEmb := by rw [Finset.erase_insert]; simp
  have her : ∀ x : Fin n, X.erase (k.succAbove x) = insert k ((Y.erase x).map k.succAboveEmb) := by
    intro x; ext z
    simp only [X, Finset.mem_erase, Finset.mem_insert, Finset.mem_map, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨hz, rfl | ⟨u, hu, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, ⟨fun h => hz (by rw [h]), hu⟩, rfl⟩
    · rintro (hkz | ⟨u, ⟨hux, hu⟩, rfl⟩)
      · rw [hkz]; exact ⟨(Fin.succAbove_ne k x).symm, Or.inl rfl⟩
      · exact ⟨fun h => hux (k.succAboveEmb.injective h), Or.inr ⟨u, hu, rfl⟩⟩
  have h1 := ht X hX (k.succAbove a) (by simp [X, ha]) k (by simp [X])
    (k.succAbove c) (by simp [X, hc]) ((succAbove_lt_k_iff k a).mpr hak)
    ((k_lt_succAbove_iff k c).mpr hkc) (by rw [her a, her c, hua, huc])
  rw [her a, herk, hua, hs] at h1
  cases v <;> simp at h1

/-! ### Cyclic shift and reversal automorphisms of signotopes -/

def rotL (N : ℕ) [NeZero N] : Fin N ≃ Fin N where
  toFun x := ⟨if x.val = 0 then N - 1 else x.val - 1, by
    have := x.isLt; have := NeZero.pos N; split_ifs <;> omega⟩
  invFun x := ⟨if x.val + 1 < N then x.val + 1 else 0, by
    have := x.isLt; have := NeZero.pos N; split_ifs <;> omega⟩
  left_inv x := by
    ext
    change (if (if x.val = 0 then N - 1 else x.val - 1) + 1 < N then
      (if x.val = 0 then N - 1 else x.val - 1) + 1 else 0) = x.val
    have hx := x.isLt; have hN := NeZero.pos N
    by_cases h0 : x.val = 0
    · have hnot : ¬ (N - 1 + 1 < N) := by omega
      simp only [h0, ↓reduceIte, hnot]
    · have hlt : x.val - 1 + 1 < N := by omega
      simp only [h0, ↓reduceIte, hlt]; omega
  right_inv x := by
    ext
    change (if (if x.val + 1 < N then x.val + 1 else 0) = 0 then N - 1 else
      (if x.val + 1 < N then x.val + 1 else 0) - 1) = x.val
    have hx := x.isLt; have hN := NeZero.pos N
    by_cases hlt : x.val + 1 < N
    · have hne : x.val + 1 ≠ 0 := by omega
      simp only [hlt, ↓reduceIte, hne]; omega
    · simp only [hlt, ↓reduceIte]; omega

lemma rotL_val {N : ℕ} [NeZero N] (x : Fin N) :
    (rotL N x).val = if x.val = 0 then N - 1 else x.val - 1 := rfl

lemma rotL_symm_val {N : ℕ} [NeZero N] (x : Fin N) :
    ((rotL N).symm x).val = if x.val + 1 < N then x.val + 1 else 0 := rfl

def shiftSign {n : ℕ} (t : Signs (n + 1)) : Signs (n + 1) :=
  fun X => if Fin.last n ∈ X then !t (X.map (rotL (n + 1)).symm.toEmbedding)
           else t (X.map (rotL (n + 1)).symm.toEmbedding)

lemma shiftSign_isSignotope {n : ℕ} (r : ℕ) {t : Signs (n + 1)} (ht : IsSignotope r t) :
    IsSignotope r (shiftSign t) := by
  intro X hX a ha b hb c hc hab hbc heq
  have he_lt : ∀ x y : Fin (n + 1), x < y → y < Fin.last n →
      (rotL (n + 1)).symm x < (rotL (n + 1)).symm y := by
    intro x y hxy hy
    rw [Fin.lt_def] at hxy hy ⊢
    simp only [Fin.val_last] at hy
    simp only [rotL, Equiv.coe_fn_symm_mk]
    split_ifs <;> omega
  have he_last : (rotL (n + 1)).symm (Fin.last n) = 0 := by
    ext
    simp only [rotL, Equiv.coe_fn_symm_mk, Fin.val_last, Fin.val_zero]
    split_ifs <;> omega
  have he_pos : ∀ x : Fin (n + 1), x < Fin.last n →
      (0 : Fin (n + 1)) < (rotL (n + 1)).symm x := by
    intro x hx
    rw [Fin.lt_def] at hx ⊢
    simp only [Fin.val_last] at hx
    simp only [rotL, Equiv.coe_fn_symm_mk, Fin.val_zero]
    split_ifs <;> omega
  have hX' : (X.map (rotL (n + 1)).symm.toEmbedding).card = r + 1 := by
    rw [Finset.card_map, hX]
  by_cases hlast : Fin.last n ∈ X
  · by_cases hcl : c = Fin.last n
    · subst hcl
      have hal : a < Fin.last n := lt_trans hab hbc
      have hbl : b < Fin.last n := hbc
      have ha_l : Fin.last n ∈ X.erase a := Finset.mem_erase.mpr ⟨hal.ne', hlast⟩
      have hb_l : Fin.last n ∈ X.erase b := Finset.mem_erase.mpr ⟨hbl.ne', hlast⟩
      have hc_l : Fin.last n ∉ X.erase (Fin.last n) := Finset.notMem_erase _ _
      simp only [shiftSign, ha_l, hb_l, hc_l, ↓reduceIte, Finset.map_erase,
        Equiv.toEmbedding_apply, he_last] at heq ⊢
      have h0a : (0 : Fin (n + 1)) < (rotL (n + 1)).symm a := he_pos a hal
      have hab' : (rotL (n + 1)).symm a < (rotL (n + 1)).symm b := he_lt a b hab hbl
      have h0m : (0 : Fin (n + 1)) ∈ X.map (rotL (n + 1)).symm.toEmbedding := by
        rw [← he_last]; exact Finset.mem_map_of_mem _ hlast
      have ham : (rotL (n + 1)).symm a ∈ X.map (rotL (n + 1)).symm.toEmbedding :=
        Finset.mem_map_of_mem _ ha
      have hbm : (rotL (n + 1)).symm b ∈ X.map (rotL (n + 1)).symm.toEmbedding :=
        Finset.mem_map_of_mem _ hb
      by_contra hne
      have h0b : t ((X.map (rotL (n + 1)).symm.toEmbedding).erase 0) =
          t ((X.map (rotL (n + 1)).symm.toEmbedding).erase ((rotL (n + 1)).symm b)) := by
        cases h1 : t ((X.map (rotL (n + 1)).symm.toEmbedding).erase ((rotL (n + 1)).symm a)) <;>
        cases h2 : t ((X.map (rotL (n + 1)).symm.toEmbedding).erase ((rotL (n + 1)).symm b)) <;>
        cases h3 : t ((X.map (rotL (n + 1)).symm.toEmbedding).erase 0) <;> simp_all
      have h0a_eq := ht _ hX' 0 h0m _ ham _ hbm h0a hab' h0b
      rw [h0a_eq] at heq
      cases h1 : t ((X.map (rotL (n + 1)).symm.toEmbedding).erase ((rotL (n + 1)).symm a)) <;>
        simp [h1] at heq
    · have hclt : c < Fin.last n := lt_of_le_of_ne (Fin.le_last c) hcl
      have hal : Fin.last n ∈ X.erase a :=
        Finset.mem_erase.mpr ⟨(lt_trans hab (lt_trans hbc hclt)).ne', hlast⟩
      have hbl : Fin.last n ∈ X.erase b := Finset.mem_erase.mpr ⟨(lt_trans hbc hclt).ne', hlast⟩
      have hcl' : Fin.last n ∈ X.erase c := Finset.mem_erase.mpr ⟨hclt.ne', hlast⟩
      simp only [shiftSign, hal, hbl, hcl', ↓reduceIte, Finset.map_erase,
        Equiv.toEmbedding_apply] at heq ⊢
      have heq' : t ((X.map (rotL (n + 1)).symm.toEmbedding).erase ((rotL (n + 1)).symm a)) =
          t ((X.map (rotL (n + 1)).symm.toEmbedding).erase ((rotL (n + 1)).symm c)) := by
        cases h1 : t ((X.map (rotL (n + 1)).symm.toEmbedding).erase ((rotL (n + 1)).symm a)) <;>
        cases h2 : t ((X.map (rotL (n + 1)).symm.toEmbedding).erase ((rotL (n + 1)).symm c)) <;>
          simp_all
      have hres := ht _ hX' _ (Finset.mem_map_of_mem _ ha)
        _ (Finset.mem_map_of_mem _ hb) _ (Finset.mem_map_of_mem _ hc)
        (he_lt a b hab (lt_trans hbc hclt)) (he_lt b c hbc hclt) heq'
      simp only [Equiv.toEmbedding_apply] at hres
      rw [hres]
  · have hclt : c < Fin.last n := lt_of_le_of_ne (Fin.le_last c) (fun h => hlast (h ▸ hc))
    have hal : Fin.last n ∉ X.erase a := fun h => hlast (Finset.mem_of_mem_erase h)
    have hbl : Fin.last n ∉ X.erase b := fun h => hlast (Finset.mem_of_mem_erase h)
    have hcl : Fin.last n ∉ X.erase c := fun h => hlast (Finset.mem_of_mem_erase h)
    simp only [shiftSign, hal, hbl, hcl, ↓reduceIte, Finset.map_erase,
      Equiv.toEmbedding_apply] at heq ⊢
    exact ht _ hX' _ (Finset.mem_map_of_mem _ ha)
      _ (Finset.mem_map_of_mem _ hb) _ (Finset.mem_map_of_mem _ hc)
      (he_lt a b hab (lt_trans hbc hclt)) (he_lt b c hbc hclt) heq

lemma shiftSign_isFliple {n : ℕ} (r : ℕ) {t : Signs (n + 1)} {F : Finset (Fin (n + 1))}
    (hf : IsFliple r t F) :
    IsFliple r (shiftSign t) (F.map (rotL (n + 1)).toEmbedding) := by
  refine ⟨by rw [Finset.card_map, hf.1], ?_⟩
  have hfun : (fun Y => if Y = F.map (rotL (n + 1)).toEmbedding then !(shiftSign t Y) else shiftSign t Y) =
      shiftSign (fun Y => if Y = F then !t Y else t Y) := by
    ext Y
    have hiff : Y = F.map (rotL (n + 1)).toEmbedding ↔
        Y.map (rotL (n + 1)).symm.toEmbedding = F := by
      constructor
      · rintro rfl; ext x; simp
      · intro h; rw [← h]; ext x; simp
    simp only [shiftSign, hiff]
    split_ifs <;> simp
  rw [hfun]
  exact shiftSign_isSignotope r hf.2

def revSign {n : ℕ} (t : Signs (n + 1)) : Signs (n + 1) :=
  fun X => t (X.map Fin.revPerm.toEmbedding)

lemma revSign_isSignotope {n : ℕ} (r : ℕ) {t : Signs (n + 1)} (ht : IsSignotope r t) :
    IsSignotope r (revSign t) := by
  intro X hX a ha b hb c hc hab hbc heq
  have hX' : (X.map Fin.revPerm.toEmbedding).card = r + 1 := by rw [Finset.card_map, hX]
  simp only [revSign, Finset.map_erase, Equiv.toEmbedding_apply] at heq ⊢
  have hcb : Fin.revPerm c < Fin.revPerm b := Fin.rev_lt_rev.mpr hbc
  have hba : Fin.revPerm b < Fin.revPerm a := Fin.rev_lt_rev.mpr hab
  have := ht _ hX' _ (Finset.mem_map_of_mem _ hc)
    _ (Finset.mem_map_of_mem _ hb) _ (Finset.mem_map_of_mem _ ha) hcb hba heq.symm
  exact heq.trans this

lemma revSign_isFliple {n : ℕ} (r : ℕ) {t : Signs (n + 1)} {F : Finset (Fin (n + 1))}
    (hf : IsFliple r t F) :
    IsFliple r (revSign t) (F.map Fin.revPerm.toEmbedding) := by
  refine ⟨by rw [Finset.card_map, hf.1], ?_⟩
  have hfun : (fun Y => if Y = F.map Fin.revPerm.toEmbedding then !(revSign t Y) else revSign t Y) =
      revSign (fun Y => if Y = F then !t Y else t Y) := by
    ext Y
    have hiff : Y = F.map Fin.revPerm.toEmbedding ↔
        Y.map Fin.revPerm.toEmbedding = F := by
      constructor
      · rintro rfl; ext x; simp
      · intro h; rw [← h]; ext x; simp
    simp only [revSign, hiff]
  rw [hfun]
  exact revSign_isSignotope r hf.2

lemma lastToZero_extendsOn {n : ℕ} (r : ℕ) (S : Finset (Fin n) → ℝ)
    (A B : Finset (Fin n)) :
    ExtendsOn r S A B (Fin.last n) → ExtendsOn r S A B 0 := by
  rintro ⟨t, ht, hres, hfA, hfB⟩
  set t' := revSign (shiftSign (revSign t))
  have ht' : IsSignotope r t' := revSign_isSignotope r (shiftSign_isSignotope r (revSign_isSignotope r ht))
  have hcomp : ∀ x : Fin (n + 1), Fin.revPerm ((rotL (n + 1)) (Fin.revPerm x)) = (rotL (n + 1)).symm x := by
    intro x; ext
    simp only [Fin.revPerm_apply, Fin.val_rev, rotL, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    have hx := x.isLt
    split_ifs <;> omega
  have hcomp_symm : ∀ x : Fin (n + 1), Fin.revPerm ((rotL (n + 1)).symm (Fin.revPerm x)) = (rotL (n + 1)) x := by
    intro x; ext
    simp only [Fin.revPerm_apply, Fin.val_rev, rotL, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    have hx := x.isLt
    split_ifs <;> omega
  have hmap_t' : ∀ F : Finset (Fin (n + 1)),
      ((F.map Fin.revPerm.toEmbedding).map (rotL (n + 1)).toEmbedding).map Fin.revPerm.toEmbedding =
      F.map (rotL (n + 1)).symm.toEmbedding := by
    intro F; ext z
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, (hcomp x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hcomp x⟩
  have hmap_succ : ∀ F : Finset (Fin n),
      (insert (Fin.last n) (F.map (Fin.last n).succAboveEmb)).map (rotL (n + 1)).symm.toEmbedding =
      insert 0 (F.map (0 : Fin (n + 1)).succAboveEmb) := by
    intro F; ext z
    simp only [Finset.mem_map, Finset.mem_insert, Equiv.toEmbedding_apply, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨y, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · left; ext; simp [rotL]
      · right; refine ⟨u, hu, ?_⟩
        ext; simp [rotL, Fin.succAbove_last]
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · refine ⟨Fin.last n, Or.inl rfl, ?_⟩; ext; simp [rotL]
      · refine ⟨(Fin.last n).succAbove u, Or.inr ⟨u, hu, rfl⟩, ?_⟩
        ext; simp [rotL, Fin.succAbove_last]
  refine ⟨t', ht', ?_, ?_, ?_⟩
  · intro X hX hS
    have h0 : Fin.last n ∉ (X.map (0 : Fin (n + 1)).succAboveEmb).map Fin.revPerm.toEmbedding := by
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Fin.succAboveEmb_apply, not_exists, not_and]
      rintro y ⟨u, _, rfl⟩ hrev
      have := congrArg Fin.val hrev
      simp at this
      have := u.isLt
      omega
    simp only [t', revSign, shiftSign, h0, ↓reduceIte]
    have hXmap : (((X.map (0 : Fin (n + 1)).succAboveEmb).map Fin.revPerm.toEmbedding).map
        (rotL (n + 1)).symm.toEmbedding).map Fin.revPerm.toEmbedding =
        X.map (Fin.last n).succAboveEmb := by
      ext z
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨_, ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨u, hu, ?_⟩
        rw [hcomp_symm]
        ext; simp [rotL, Fin.succAbove_last]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨_, ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [hcomp_symm]
        ext; simp [rotL, Fin.succAbove_last]
    rw [hXmap]
    exact hres X hX hS
  · have := revSign_isFliple r (shiftSign_isFliple r (revSign_isFliple r hfA))
    rwa [hmap_t', hmap_succ] at this
  · have := revSign_isFliple r (shiftSign_isFliple r (revSign_isFliple r hfB))
    rwa [hmap_t', hmap_succ] at this

/-! ### Section 3: Master alternating-sum lemma and regular polygon sine product -/

lemma csc_mid_convex {x h : ℝ} (hh0 : 0 < h) (hhpi : h < Real.pi / 2)
    (hx1 : 0 < x - h) (hx2 : x + h < Real.pi) :
    2 * (1 / Real.sin x) < 1 / Real.sin (x - h) + 1 / Real.sin (x + h) := by
  have hx_pos : 0 < x := by linarith
  have hx_lt : x < Real.pi := by linarith
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt
  have hsm : 0 < Real.sin (x - h) := Real.sin_pos_of_pos_of_lt_pi hx1 (by linarith)
  have hsp : 0 < Real.sin (x + h) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hx2
  have hch_pos : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hhpi⟩
  have hch_lt : Real.cos h < 1 := by
    have hlt := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hh0.le, by linarith⟩ hh0
    simpa [Real.cos_zero] using hlt
  have hnum : (Real.sin (x + h) + Real.sin (x - h)) * Real.sin x -
      2 * (Real.sin (x - h) * Real.sin (x + h)) =
      2 * (1 - Real.cos h) * ((Real.cos x) ^ 2 + Real.cos h) := by
    rw [Real.sin_add, Real.sin_sub]
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq h]
  have hpos_num : 0 < 2 * (1 - Real.cos h) * ((Real.cos x) ^ 2 + Real.cos h) := by
    have h1 : 0 < 1 - Real.cos h := by linarith
    have h2 : 0 < (Real.cos x) ^ 2 + Real.cos h := by positivity
    positivity
  have hdiff : 1 / Real.sin (x - h) + 1 / Real.sin (x + h) - 2 * (1 / Real.sin x) =
      ((Real.sin (x + h) + Real.sin (x - h)) * Real.sin x -
        2 * (Real.sin (x - h) * Real.sin (x + h))) /
      (Real.sin (x - h) * Real.sin (x + h) * Real.sin x) := by
    field_simp [hsx.ne', hsm.ne', hsp.ne']
  rw [hnum] at hdiff
  have hden : 0 < Real.sin (x - h) * Real.sin (x + h) * Real.sin x := by positivity
  linarith [div_pos hpos_num hden]

lemma two_mul_alt_sum_range (a : ℕ → ℝ) (p : ℕ) :
    ∀ d : ℕ, 2 * ∑ t ∈ Finset.range (d + 1), (-1 : ℝ) ^ t * a (p + t) =
      a p + (-1 : ℝ) ^ d * a (p + d) +
      ∑ t ∈ Finset.range d, (-1 : ℝ) ^ t * (a (p + t) - a (p + t + 1)) := by
  intro d
  induction d with
  | zero => simp; ring
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    rw [pow_succ]
    ring

lemma alt_sum_dec_nonneg (f : ℕ → ℝ) :
    ∀ k : ℕ, (∀ t, t + 1 < 2 * k → f (t + 1) ≤ f t) →
      0 ≤ ∑ t ∈ Finset.range (2 * k), (-1 : ℝ) ^ t * f t := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hf
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hih : 0 ≤ ∑ t ∈ Finset.range (2 * k), (-1 : ℝ) ^ t * f t :=
      ih fun t ht => hf t (by omega)
    have hstep : f (2 * k + 1) ≤ f (2 * k) := hf (2 * k) (by omega)
    have hpe : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    have hpo : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hpe]; ring
    rw [hpe, hpo]
    linarith

lemma symmetric_convex_alt_sum_pos {m : ℕ} (a : ℕ → ℝ)
    (hpos : ∀ k < m, 0 < a k)
    (hsym : ∀ k < m, a (m - 1 - k) = a k)
    (hconv : ∀ k, k + 2 < m → 2 * a (k + 1) < a k + a (k + 2)) :
    (∀ p d, p + d < m → Even d →
      0 < ∑ t ∈ Finset.range (d + 1), (-1 : ℝ) ^ t * a (p + t)) ∧
    (∀ p d, 2 * p + d + 2 ≤ m → Odd d →
      0 < ∑ t ∈ Finset.range (d + 1), (-1 : ℝ) ^ t * a (p + t)) := by
  let diff : ℕ → ℝ := fun k => a k - a (k + 1)
  have hdiff_step : ∀ k, k + 2 < m → diff (k + 1) < diff k := fun k hk => by
    dsimp [diff]; linarith [hconv k hk]
  have hdiff_anti : ∀ i j, i ≤ j → j + 1 < m → diff j ≤ diff i := by
    intro i j hij hj
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 : diff (i + s + 1) < diff (i + s) := hdiff_step (i + s) (by omega)
      have h2 : diff (i + s) ≤ diff i := ih (by omega) (by omega)
      rw [← add_assoc]; linarith
  have hdiff_sym : ∀ k, k + 1 < m → diff (m - 2 - k) = -diff k := by
    intro k hk
    dsimp [diff]
    have h1 : a (m - 1 - (k + 1)) = a (k + 1) := hsym (k + 1) (by omega)
    have h2 : a (m - 1 - k) = a k := hsym k (by omega)
    have he1 : m - 2 - k = m - 1 - (k + 1) := by omega
    have he2 : m - 2 - k + 1 = m - 1 - k := by omega
    rw [he2, he1, h1, h2]; ring
  have hdiff_pos : ∀ k, 2 * k + 2 < m → 0 < diff k := by
    intro k hk
    have hlt : diff (m - 2 - k) < diff k := by
      have h1 := hdiff_step k (by omega)
      have h2 := hdiff_anti (k + 1) (m - 2 - k) (by omega) (by omega)
      linarith
    rw [hdiff_sym k (by omega)] at hlt
    linarith
  have ha_anti_half : ∀ u v, u ≤ v → 2 * v < m → a v ≤ a u := by
    intro u v huv hv
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le huv
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 : 0 < diff (u + s) := hdiff_pos (u + s) (by omega)
      have h2 : a (u + s) ≤ a u := ih (by omega) (by omega)
      dsimp [diff] at h1
      rw [← add_assoc]; linarith
  have ha_le_end : ∀ u v, u ≤ v → v + u + 1 ≤ m → a v ≤ a u := by
    intro u v huv hvu
    by_cases hv : 2 * v < m
    · exact ha_anti_half u v huv hv
    · have hv' : 2 * (m - 1 - v) < m := by omega
      have hle := ha_anti_half u (m - 1 - v) (by omega) hv'
      rwa [hsym v (by omega)] at hle
  constructor
  · intro p d hpd ⟨k, hk⟩
    have h2 := two_mul_alt_sum_range a p d
    have hdk : d = 2 * k := by omega
    rw [hdk] at h2
    have hpe : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpe, one_mul] at h2
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (2 * k), (-1 : ℝ) ^ t * diff (p + t) :=
      alt_sum_dec_nonneg (fun t => diff (p + t)) k fun t ht =>
        (hdiff_step (p + t) (by omega)).le
    have hap : 0 < a p := hpos p (by omega)
    have haq : 0 < a (p + 2 * k) := hpos (p + 2 * k) (by omega)
    rw [hdk]
    linarith
  · intro p d hpd ⟨k, hk⟩
    have h2 := two_mul_alt_sum_range a p d
    rw [hk] at h2
    have hpo : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ]; simp [pow_mul]
    have hpe : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpo] at h2
    nth_rw 2 [Finset.sum_range_succ] at h2
    rw [hpe, one_mul] at h2
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (2 * k), (-1 : ℝ) ^ t * diff (p + t) :=
      alt_sum_dec_nonneg (fun t => diff (p + t)) k fun t ht =>
        (hdiff_step (p + t) (by omega)).le
    have ha_q : a (p + (2 * k + 1)) ≤ a (p + 1) :=
      ha_le_end (p + 1) (p + (2 * k + 1)) (by omega) (by omega)
    have hd_q : diff (m - 3 - p) ≤ diff (p + 2 * k) :=
      hdiff_anti (p + 2 * k) (m - 3 - p) (by omega) (by omega)
    have hd_sym : diff (m - 3 - p) = a (p + 2) - a (p + 1) := by
      dsimp [diff]
      have h1 : m - 3 - p = m - 1 - (p + 2) := by omega
      have h2' : m - 3 - p + 1 = m - 1 - (p + 1) := by omega
      rw [h2', h1, hsym (p + 2) (by omega), hsym (p + 1) (by omega)]
    have hcv := hconv p (by omega)
    have hlead : 0 < a p - a (p + (2 * k + 1)) + diff (p + 2 * k) := by
      linarith
    rw [hk]
    dsimp [diff] at h2 hsum_nn hlead
    linarith

lemma prod_sin_reg {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {i : ℕ} (hi : i < m) :
    ∏ l ∈ (Finset.range m).erase i, Real.sin (((i : ℝ) - (l : ℝ)) * (Real.pi / m)) =
      (-1 : ℝ) ^ i * ∏ k ∈ Finset.Ioo 0 m, Real.sin ((k : ℝ) * (Real.pi / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.range m).erase i) (fun l => l < i)]
  have hL : ∏ l ∈ ((Finset.range m).erase i).filter (fun l => l < i),
      Real.sin (((i : ℝ) - (l : ℝ)) * (Real.pi / m)) =
      ∏ k ∈ Finset.Ioo 0 (i + 1), Real.sin ((k : ℝ) * (Real.pi / m)) := by
    refine Finset.prod_bij (fun l _ => i - l) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo] at hl ⊢
      omega
    · intro l1 hl1 l2 hl2 h
      simp only [Finset.mem_filter] at hl1 hl2
      omega
    · intro k hk
      simp only [Finset.mem_Ioo] at hk
      refine ⟨i - k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      omega
    · intro l hl
      simp only [Finset.mem_filter] at hl
      rw [Nat.cast_sub hl.2.le]
  have hR : ∏ l ∈ ((Finset.range m).erase i).filter (fun l => ¬ l < i),
      Real.sin (((i : ℝ) - (l : ℝ)) * (Real.pi / m)) =
      (-1 : ℝ) ^ (m - 1 - i) *
      ∏ k ∈ Finset.Ioo i m, Real.sin ((k : ℝ) * (Real.pi / m)) := by
    have hcard : (((Finset.range m).erase i).filter (fun l => ¬ l < i)).card = m - 1 - i := by
      have heq : ((Finset.range m).erase i).filter (fun l => ¬ l < i) = Finset.Ioo i m := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]
        omega
      rw [heq, Nat.card_Ioo]; omega
    have hneg : ∏ l ∈ ((Finset.range m).erase i).filter (fun l => ¬ l < i),
        Real.sin (((i : ℝ) - (l : ℝ)) * (Real.pi / m)) =
        ∏ l ∈ ((Finset.range m).erase i).filter (fun l => ¬ l < i),
          ((-1 : ℝ) * Real.sin (((m - (l - i) : ℕ) : ℝ) * (Real.pi / m))) := by
      refine Finset.prod_congr rfl fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hl
      have hil : i < l := by omega
      have harg : ((m - (l - i) : ℕ) : ℝ) * (Real.pi / m) =
          Real.pi - ((l : ℝ) - (i : ℝ)) * (Real.pi / m) := by
        rw [Nat.cast_sub (by omega : l - i ≤ m), Nat.cast_sub hil.le]
        field_simp [hm0]
      rw [harg, Real.sin_pi_sub]
      have : ((i : ℝ) - (l : ℝ)) * (Real.pi / m) = -(((l : ℝ) - (i : ℝ)) * (Real.pi / m)) := by ring
      rw [this, Real.sin_neg]
      ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    congr 1
    refine Finset.prod_bij (fun l _ => m - (l - i)) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo] at hl ⊢
      omega
    · intro l1 hl1 l2 hl2 h
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hl1 hl2
      omega
    · intro k hk
      simp only [Finset.mem_Ioo] at hk
      refine ⟨m + i - k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      omega
    · intro _ _; rfl
  rw [hL, hR]
  have hsign : (-1 : ℝ) ^ (m - 1 - i) = (-1 : ℝ) ^ i := by
    obtain ⟨t, ht⟩ := hodd
    have h1 : m - 1 - i + i = 2 * t := by omega
    have h2 : (-1 : ℝ) ^ (m - 1 - i) * (-1 : ℝ) ^ i = 1 := by
      rw [← pow_add, h1]; simp [pow_mul]
    have h3 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
      rw [← pow_add, ← two_mul]; simp [pow_mul]
    have h4 : ((-1 : ℝ) ^ (m - 1 - i) - (-1 : ℝ) ^ i) * (-1 : ℝ) ^ i = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right (pow_ne_zero _ (by norm_num)))
  have hdisj : Disjoint (Finset.Ioo 0 (i + 1)) (Finset.Ioo i m) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ioo] at hk1 hk2
    omega
  have hunion : Finset.Ioo 0 (i + 1) ∪ Finset.Ioo i m = Finset.Ioo 0 m := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Ioo]
    omega
  rw [hsign, ← mul_left_comm, ← Finset.prod_union hdisj, hunion]

/-! ### Section 4: The cyclically symmetric 4(r-1)-element circle signotope -/

def shiftS {n : ℕ} [NeZero n] (S : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  fun X =>
    if (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) ∈ X then
      -S (X.map (rotL n).symm.toEmbedding)
    else S (X.map (rotL n).symm.toEmbedding)

def revS {n : ℕ} (S : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  fun X => S (X.map Fin.revPerm.toEmbedding)

lemma rotL_succAbove {n : ℕ} [NeZero n] (k : Fin (n + 1)) (hk : 0 < k.val) (x : Fin n) :
    rotL (n + 1) (k.succAbove x) =
      (⟨k.val - 1, by omega⟩ : Fin (n + 1)).succAbove (rotL n x) := by
  ext
  have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hx := x.isLt
  have hn := NeZero.pos n
  by_cases h0 : x.val = 0
  · have hlt : x.castSucc < k := by rw [Fin.lt_def]; simp [h0, hk]
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have hle : (⟨k.val - 1, by omega⟩ : Fin (n + 1)) ≤ (rotL n x).castSucc := by
      rw [Fin.le_def]; simp only [Fin.val_castSucc, rotL_val, h0, ↓reduceIte]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    simp only [Fin.val_succ, Fin.val_castSucc, rotL_val, h0, ↓reduceIte]; omega
  · by_cases hxk : x.val < k.val
    · have hlt : x.castSucc < k := by rw [Fin.lt_def]; simpa using hxk
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      have hlt' : (rotL n x).castSucc < (⟨k.val - 1, by omega⟩ : Fin (n + 1)) := by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc, rotL_val, h0, ↓reduceIte]; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
      simp only [Fin.val_castSucc, rotL_val, h0, ↓reduceIte]
    · have hle : k ≤ x.castSucc := by rw [Fin.le_def]; simp; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      have hle' : (⟨k.val - 1, by omega⟩ : Fin (n + 1)) ≤ (rotL n x).castSucc := by
        rw [Fin.le_def]; simp only [Fin.val_castSucc, rotL_val, h0, ↓reduceIte]; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle']
      simp only [Fin.val_succ, rotL_val, h0, ↓reduceIte]
      have hne : x.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]; omega

lemma shift1_extendsOn {n : ℕ} [NeZero n] {r : ℕ} (S : Finset (Fin n) → ℝ)
    (A B : Finset (Fin n)) (k : Fin (n + 1)) (hk : 0 < k.val) :
    ExtendsOn r S A B k →
    ExtendsOn r (shiftS S) (A.map (rotL n).toEmbedding) (B.map (rotL n).toEmbedding)
      ⟨k.val - 1, by omega⟩ := by
  rintro ⟨t, ht, hres, hfA, hfB⟩
  set k' : Fin (n + 1) := ⟨k.val - 1, by omega⟩
  have hrot_k : rotL (n + 1) k = k' := by
    ext; simp only [rotL_val, k', Nat.ne_of_gt hk, ↓reduceIte]
  have hmap_ins : ∀ F : Finset (Fin n),
      (insert k (F.map k.succAboveEmb)).map (rotL (n + 1)).toEmbedding =
      insert k' ((F.map (rotL n).toEmbedding).map k'.succAboveEmb) := by
    intro F; ext z
    simp only [Finset.mem_map, Finset.mem_insert, Equiv.toEmbedding_apply, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨y, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · exact Or.inl hrot_k
      · exact Or.inr ⟨rotL n u, ⟨u, hu, rfl⟩, (rotL_succAbove k hk u).symm⟩
    · rintro (rfl | ⟨v, ⟨u, hu, rfl⟩, rfl⟩)
      · exact ⟨k, Or.inl rfl, hrot_k⟩
      · exact ⟨k.succAbove u, Or.inr ⟨u, hu, rfl⟩, rotL_succAbove k hk u⟩
  refine ⟨shiftSign t, shiftSign_isSignotope r ht, ?_, ?_, ?_⟩
  · intro X hX hS
    have hinv_map : (X.map k'.succAboveEmb).map (rotL (n + 1)).symm.toEmbedding =
        (X.map (rotL n).symm.toEmbedding).map k.succAboveEmb := by
      ext z
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨(rotL n).symm u, ⟨u, hu, rfl⟩, ?_⟩
        apply (rotL (n + 1)).injective
        rw [Equiv.apply_symm_apply, rotL_succAbove k hk, Equiv.apply_symm_apply]
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨k'.succAbove u, ⟨u, hu, rfl⟩, ?_⟩
        apply (rotL (n + 1)).injective
        rw [Equiv.apply_symm_apply, rotL_succAbove k hk, Equiv.apply_symm_apply]
    have hlast_iff : Fin.last n ∈ X.map k'.succAboveEmb ↔
        (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) ∈ X := by
      simp only [Finset.mem_map, Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨u, hu, hku⟩
        have : u = ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
          ext
          have hu' := u.isLt; have hk' : k'.val ≤ n - 1 := by simp [k']; omega
          have hv := congrArg Fin.val hku
          by_cases hle : k' ≤ u.castSucc
          · rw [Fin.succAbove_of_le_castSucc _ _ hle] at hv
            simp only [Fin.val_succ, Fin.val_last] at hv; dsimp; omega
          · push Not at hle
            rw [Fin.succAbove_of_castSucc_lt _ _ hle] at hv
            simp only [Fin.val_castSucc, Fin.val_last] at hv; dsimp; omega
        rwa [← this]
      · intro hmem
        refine ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩, hmem, ?_⟩
        have hle : k' ≤ (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n).castSucc := by
          rw [Fin.le_def]; simp only [Fin.val_castSucc, k']; have := k.isLt; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        ext; simp only [Fin.val_succ, Fin.val_last]; have := NeZero.pos n; omega
    have hXc : (X.map (rotL n).symm.toEmbedding).card = r := by rw [Finset.card_map, hX]
    simp only [shiftSign, shiftS] at hS ⊢
    by_cases hm : (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) ∈ X
    · have hm' : Fin.last n ∈ X.map k'.succAboveEmb := hlast_iff.mpr hm
      simp only [hm, hm', ↓reduceIte] at hS ⊢
      have hS' : S (X.map (rotL n).symm.toEmbedding) ≠ 0 := neg_ne_zero.mp hS
      rw [hinv_map, hres _ hXc hS']
      have hiff : (¬ 0 < S (X.map (rotL n).symm.toEmbedding)) ↔
          0 < -S (X.map (rotL n).symm.toEmbedding) := by
        constructor
        · intro h; rcases lt_or_gt_of_ne hS' with h1 | h1 <;> linarith
        · intro h; linarith
      cases hdec : decide (0 < S (X.map (rotL n).symm.toEmbedding)) with
      | true =>
        have hpos : 0 < S (X.map (rotL n).symm.toEmbedding) := of_decide_eq_true hdec
        have hneg : ¬ 0 < -S (X.map (rotL n).symm.toEmbedding) := by linarith
        simp [hneg]
      | false =>
        have hnpos : ¬ 0 < S (X.map (rotL n).symm.toEmbedding) := of_decide_eq_false hdec
        simp [hiff.mp hnpos]
    · have hm' : Fin.last n ∉ X.map k'.succAboveEmb := fun h => hm (hlast_iff.mp h)
      simp only [hm, hm', ↓reduceIte] at hS ⊢
      rw [hinv_map, hres _ hXc hS]
  · have := shiftSign_isFliple r hfA; rwa [hmap_ins] at this
  · have := shiftSign_isFliple r hfB; rwa [hmap_ins] at this

lemma rev_extendsOn {n : ℕ} {r : ℕ} (S : Finset (Fin n) → ℝ)
    (A B : Finset (Fin n)) (k : Fin (n + 1)) :
    ExtendsOn r S A B k →
    ExtendsOn r (revS S) (A.map Fin.revPerm.toEmbedding) (B.map Fin.revPerm.toEmbedding)
      (Fin.revPerm k) := by
  rintro ⟨t, ht, hres, hfA, hfB⟩
  have hrev_succ : ∀ x : Fin n,
      Fin.revPerm (k.succAbove x) = (Fin.revPerm k).succAbove (Fin.revPerm x) := by
    intro x; ext
    have hx := x.isLt; have hk := k.isLt
    by_cases hlt : x.castSucc < k
    · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      have hle : Fin.revPerm k ≤ (Fin.revPerm x).castSucc := by
        rw [Fin.lt_def] at hlt; rw [Fin.le_def]; simp at hlt ⊢; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      simp; omega
    · push Not at hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hlt]
      have hlt' : (Fin.revPerm x).castSucc < Fin.revPerm k := by
        rw [Fin.le_def] at hlt; rw [Fin.lt_def]; simp at hlt ⊢; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
      simp
  have hmap_ins : ∀ F : Finset (Fin n),
      (insert k (F.map k.succAboveEmb)).map Fin.revPerm.toEmbedding =
      insert (Fin.revPerm k) ((F.map Fin.revPerm.toEmbedding).map (Fin.revPerm k).succAboveEmb) := by
    intro F; ext z
    simp only [Finset.mem_map, Finset.mem_insert, Equiv.toEmbedding_apply, Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨y, rfl | ⟨u, hu, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Fin.revPerm u, ⟨u, hu, rfl⟩, (hrev_succ u).symm⟩
    · rintro (rfl | ⟨v, ⟨u, hu, rfl⟩, rfl⟩)
      · exact ⟨k, Or.inl rfl, rfl⟩
      · exact ⟨k.succAbove u, Or.inr ⟨u, hu, rfl⟩, hrev_succ u⟩
  refine ⟨revSign t, revSign_isSignotope r ht, ?_, ?_, ?_⟩
  · intro X hX hS
    have hmapX : (X.map (Fin.revPerm k).succAboveEmb).map Fin.revPerm.toEmbedding =
        (X.map Fin.revPerm.toEmbedding).map k.succAboveEmb := by
      ext z
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Fin.succAboveEmb_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨Fin.revPerm u, ⟨u, hu, rfl⟩, ?_⟩
        apply Fin.revPerm.injective
        rw [hrev_succ]
        simp only [Fin.revPerm_apply, Fin.rev_rev]
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨(Fin.revPerm k).succAbove u, ⟨u, hu, rfl⟩, ?_⟩
        apply Fin.revPerm.injective
        rw [hrev_succ]
        simp only [Fin.revPerm_apply, Fin.rev_rev]
    simp only [revSign, revS] at hS ⊢
    rw [hmapX]
    exact hres _ (by rw [Finset.card_map, hX]) hS
  · have := revSign_isFliple r hfA; rwa [hmap_ins] at this
  · have := revSign_isFliple r hfB; rwa [hmap_ins] at this

lemma extendsOn_congr {n : ℕ} {r : ℕ} {S₁ S₂ : Finset (Fin n) → ℝ}
    {A B : Finset (Fin n)} {k : Fin (n + 1)}
    (h : ∀ X : Finset (Fin n), X.card = r → S₁ X = S₂ X) :
    ExtendsOn r S₁ A B k → ExtendsOn r S₂ A B k := by
  rintro ⟨t, ht, hres, hfA, hfB⟩
  refine ⟨t, ht, fun X hX hS => ?_, hfA, hfB⟩
  rw [← h X hX] at hS ⊢
  exact hres X hX hS

noncomputable def offVal (δ : ℝ) : ℕ → ℝ
  | 0 => 1 / 8
  | 1 => 1 / 8 + δ
  | 2 => 5 / 8
  | _ => 5 / 8 + δ

noncomputable def theta (m : ℕ) (δ : ℝ) (i : Fin (4 * m)) : ℝ :=
  -(Real.pi / 2) + ((i.val / 4 : ℕ) + offVal δ (i.val % 4)) * (Real.pi / m)

def wt (δ : ℝ) {N : ℕ} (i : Fin N) : ℝ :=
  match i.val % 4 with
  | 0 => 0
  | 1 => 1
  | 2 => δ
  | _ => 1 - δ

noncomputable def circleS (m : ℕ) (δ : ℝ) (X : Finset (Fin (4 * m))) : ℝ :=
  trigSum (theta m δ) (wt δ) X

def Aset (m : ℕ) : Finset (Fin (4 * m)) := Finset.univ.filter (fun i => i.val % 4 = 0)
def Bset (m : ℕ) : Finset (Fin (4 * m)) := Finset.univ.filter (fun i => i.val % 4 = 1)

lemma Aset_card (m : ℕ) : (Aset m).card = m := by
  let f : Fin m ↪ Fin (4 * m) :=
    ⟨fun j => ⟨4 * j.val, by omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have heq : Aset m = Finset.univ.map f := by
    ext x
    simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    constructor
    · intro h
      refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
      ext; change 4 * (x.val / 4) = x.val; omega
    · rintro ⟨j, rfl⟩; change (4 * j.val) % 4 = 0; omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma Bset_card (m : ℕ) : (Bset m).card = m := by
  let f : Fin m ↪ Fin (4 * m) :=
    ⟨fun j => ⟨4 * j.val + 1, by omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have heq : Bset m = Finset.univ.map f := by
    ext x
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    constructor
    · intro h
      refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
      ext; change 4 * (x.val / 4) + 1 = x.val; omega
    · rintro ⟨j, rfl⟩; change (4 * j.val + 1) % 4 = 1; omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma Aset_disjoint_Bset (m : ℕ) : Disjoint (Aset m) (Bset m) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  simp only [Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  omega

lemma offVal_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) (c : ℕ) :
    1 / 8 ≤ offVal δ c ∧ offVal δ c < 1 := by
  match c with
  | 0 => change 1 / 8 ≤ (1 / 8 : ℝ) ∧ (1 / 8 : ℝ) < 1; constructor <;> norm_num
  | 1 => change 1 / 8 ≤ 1 / 8 + δ ∧ 1 / 8 + δ < 1; constructor <;> linarith
  | 2 => change 1 / 8 ≤ (5 / 8 : ℝ) ∧ (5 / 8 : ℝ) < 1; constructor <;> norm_num
  | c + 3 => change 1 / 8 ≤ 5 / 8 + δ ∧ 5 / 8 + δ < 1; constructor <;> linarith

lemma theta_mem_Ioo {m : ℕ} (hm : 3 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8)
    (i : Fin (4 * m)) :
    theta m δ i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  unfold theta
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD : 0 < Real.pi / m := div_pos hpi hm_pos
  have hq_lt : i.val / 4 ≤ m - 1 := by have := i.isLt; omega
  have hq_real : ((i.val / 4 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
    have : (i.val / 4 : ℕ) + 1 ≤ m := by omega
    have h' : ((i.val / 4 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
    linarith
  have ho := offVal_bounds hδ0 hδ1 (i.val % 4)
  have hlo : (0 : ℝ) < ((i.val / 4 : ℕ) : ℝ) + offVal δ (i.val % 4) := by
    have : (0 : ℝ) ≤ (i.val / 4 : ℕ) := Nat.cast_nonneg _; linarith [ho.1]
  have hhi : ((i.val / 4 : ℕ) : ℝ) + offVal δ (i.val % 4) < (m : ℝ) := by linarith
  have h1 : 0 < (((i.val / 4 : ℕ) : ℝ) + offVal δ (i.val % 4)) * (Real.pi / m) :=
    mul_pos hlo hD
  have h2 : (((i.val / 4 : ℕ) : ℝ) + offVal δ (i.val % 4)) * (Real.pi / m) < Real.pi := by
    calc (((i.val / 4 : ℕ) : ℝ) + offVal δ (i.val % 4)) * (Real.pi / m)
        < (m : ℝ) * (Real.pi / m) := mul_lt_mul_of_pos_right hhi hD
      _ = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'
  exact ⟨by linarith, by linarith⟩

lemma theta_strictMono {m : ℕ} (hm : 3 ≤ m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) :
    StrictMono (theta m δ) := by
  intro i j hij
  unfold theta
  have hD : 0 < Real.pi / m := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  suffices h : ((i.val / 4 : ℕ) : ℝ) + offVal δ (i.val % 4) <
      ((j.val / 4 : ℕ) : ℝ) + offVal δ (j.val % 4) by
    linarith [mul_lt_mul_of_pos_right h hD]
  have hij' : i.val < j.val := hij
  by_cases hq : i.val / 4 < j.val / 4
  · have hq' : ((i.val / 4 : ℕ) : ℝ) + 1 ≤ ((j.val / 4 : ℕ) : ℝ) := by exact_mod_cast hq
    have ho1 := (offVal_bounds hδ0 hδ1 (i.val % 4)).2
    have ho2 := (offVal_bounds hδ0 hδ1 (j.val % 4)).1
    linarith
  · have hqe : i.val / 4 = j.val / 4 := by omega
    rw [hqe]
    have hr : i.val % 4 < j.val % 4 := by omega
    have h4i : i.val % 4 < 4 := Nat.mod_lt _ (by omega)
    have h4j : j.val % 4 < 4 := Nat.mod_lt _ (by omega)
    have : offVal δ (i.val % 4) < offVal δ (j.val % 4) := by
      rcases (show i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 by omega) with hi | hi | hi <;>
      rcases (show j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 by omega) with hj | hj | hj <;>
      try omega
      all_goals (rw [hi, hj]; simp [offVal]; linarith)
    linarith

lemma trigSum_sin_wrap {n : ℕ} {r : ℕ} (heven : Even r)
    (θ θ' w : Fin n → ℝ) (e : Fin n ≃ Fin n) (W : Finset (Fin n))
    (hw : ∀ x, w (e x) = w x)
    (hθ : ∀ x y, Real.sin (θ' (e x) - θ' (e y)) =
      if (x ∈ W ↔ y ∈ W) then Real.sin (θ x - θ y) else -Real.sin (θ x - θ y))
    (X : Finset (Fin n)) (hX : X.card = r) :
    trigSum θ' w (X.map e.toEmbedding) =
      (-1 : ℝ) ^ (X ∩ W).card * trigSum θ w X := by
  unfold trigSum
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Equiv.toEmbedding_apply, hw x]
  have her : (X.map e.toEmbedding).erase (e x) = (X.erase x).map e.toEmbedding := by
    rw [Finset.map_erase]; rfl
  rw [her, Finset.prod_map]
  simp only [Equiv.toEmbedding_apply]
  have hprod : ∏ y ∈ X.erase x, Real.sin (θ' (e x) - θ' (e y)) =
      (-1 : ℝ) ^ (X ∩ W).card * ∏ y ∈ X.erase x, Real.sin (θ x - θ y) := by
    have hsplit : ∏ y ∈ X.erase x, Real.sin (θ' (e x) - θ' (e y)) =
        ∏ y ∈ X.erase x,
          ((if (x ∈ W ↔ y ∈ W) then (1 : ℝ) else -1) * Real.sin (θ x - θ y)) := by
      refine Finset.prod_congr rfl fun y _ => ?_
      rw [hθ x y]; split_ifs <;> ring
    rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (X.erase x) (fun y => x ∈ W ↔ y ∈ W)]
    have h1 : ∏ y ∈ (X.erase x).filter (fun y => x ∈ W ↔ y ∈ W),
        (if (x ∈ W ↔ y ∈ W) then (1 : ℝ) else -1) = 1 :=
      Finset.prod_eq_one fun y hy => by simp [(Finset.mem_filter.mp hy).2]
    have h2 : ∏ y ∈ (X.erase x).filter (fun y => ¬(x ∈ W ↔ y ∈ W)),
        (if (x ∈ W ↔ y ∈ W) then (1 : ℝ) else -1) =
        (-1 : ℝ) ^ ((X.erase x).filter (fun y => ¬(x ∈ W ↔ y ∈ W))).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
    rw [h1, one_mul, h2]
    by_cases hxW : x ∈ W
    · have hfilt : (X.erase x).filter (fun y => ¬(x ∈ W ↔ y ∈ W)) = X \ W := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, hxW, true_iff]
        constructor
        · rintro ⟨⟨_, hyX⟩, hyW⟩; exact ⟨hyX, hyW⟩
        · rintro ⟨hyX, hyW⟩; exact ⟨⟨fun h => hyW (h ▸ hxW), hyX⟩, hyW⟩
      rw [hfilt]
      have hcard : (X \ W).card + (X ∩ W).card = r := by
        rw [Finset.card_sdiff_add_card_inter, hX]
      obtain ⟨k, hk⟩ := heven
      have hsum : (X \ W).card + (X ∩ W).card = 2 * k := by omega
      have hp1 : (-1 : ℝ) ^ (X \ W).card * (-1 : ℝ) ^ (X ∩ W).card = 1 := by
        rw [← pow_add, hsum]; simp [pow_mul]
      have hp2 : (-1 : ℝ) ^ (X ∩ W).card * (-1 : ℝ) ^ (X ∩ W).card = 1 := by
        rw [← pow_add, ← two_mul]; simp [pow_mul]
      have hdiff : ((-1 : ℝ) ^ (X \ W).card - (-1 : ℝ) ^ (X ∩ W).card) *
          (-1 : ℝ) ^ (X ∩ W).card = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero _ (by norm_num)))
    · have hfilt : (X.erase x).filter (fun y => ¬(x ∈ W ↔ y ∈ W)) = X ∩ W := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, hxW, false_iff, not_not]
        constructor
        · rintro ⟨⟨_, hyX⟩, hyW⟩; exact ⟨hyX, hyW⟩
        · rintro ⟨hyX, hyW⟩; exact ⟨⟨fun h => hxW (h ▸ hyW), hyX⟩, hyW⟩
      rw [hfilt]
  rw [hprod]
  have hsgn : (-1 : ℝ) ^ (X ∩ W).card * (-1 : ℝ) ^ (X ∩ W).card = 1 := by
    rw [← pow_add, ← two_mul]; simp [pow_mul]
  have hsgn_ne : (-1 : ℝ) ^ (X ∩ W).card ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases hp : ∏ y ∈ X.erase x, Real.sin (θ x - θ y) = 0
  · simp [hp]
  · field_simp [hsgn_ne, hp]
    rw [sq, hsgn, mul_one]

lemma shiftS_iter_eq {n : ℕ} [NeZero n] (S : Finset (Fin n) → ℝ) :
    ∀ d : ℕ, d ≤ n → ∀ X : Finset (Fin n),
      (shiftS^[d] S) X =
        (-1 : ℝ) ^ (X.filter (fun x => n - d ≤ x.val)).card *
        S (X.map ((rotL n).symm ^ d).toEmbedding) := by
  intro d hd
  induction d with
  | zero =>
    intro X
    have h0 : X.filter (fun x => n - 0 ≤ x.val) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _; have := x.isLt; omega
    rw [h0, Finset.card_empty, pow_zero, one_mul, Function.iterate_zero, id_eq]
    congr 1; ext x; simp [Equiv.Perm.one_def]
  | succ d ih =>
    intro X
    rw [Function.iterate_succ_apply']
    change (if (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) ∈ X then
        -(shiftS^[d] S) (X.map (rotL n).symm.toEmbedding)
      else (shiftS^[d] S) (X.map (rotL n).symm.toEmbedding)) = _
    set last_n : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
    have hmap_comp : (X.map (rotL n).symm.toEmbedding).map ((rotL n).symm ^ d).toEmbedding =
        X.map ((rotL n).symm ^ (d + 1)).toEmbedding := by
      ext z
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, pow_succ, Equiv.Perm.coe_mul,
        Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hfilt : ((X.map (rotL n).symm.toEmbedding).filter (fun y => n - d ≤ y.val)).card =
        ((X.erase last_n).filter (fun x => n - (d + 1) ≤ x.val)).card := by
      refine Finset.card_bij (fun y _ => rotL n y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply,
          Finset.mem_erase] at hy ⊢
        rcases hy with ⟨⟨u, hu, rfl⟩, hle⟩
        rw [Equiv.apply_symm_apply]
        have hu' := u.isLt
        rw [rotL_symm_val] at hle
        split_ifs at hle with hlt
        · refine ⟨⟨?_, hu⟩, by omega⟩
          intro heq; have := congrArg Fin.val heq; simp [last_n] at this; omega
        · omega
      · intro y1 _ y2 _ h; exact (rotL n).injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_erase] at hx
        refine ⟨(rotL n).symm x, ?_, Equiv.apply_symm_apply _ _⟩
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
        refine ⟨⟨x, hx.1.2, rfl⟩, ?_⟩
        have hne : x.val ≠ n - 1 := fun h => hx.1.1 (by ext; simpa [last_n] using h)
        have hx' := x.isLt
        rw [rotL_symm_val]
        split_ifs <;> omega
    rw [ih (by omega), hmap_comp, hfilt]
    by_cases hmem : last_n ∈ X
    · have hcard : (X.filter (fun x => n - (d + 1) ≤ x.val)).card =
          ((X.erase last_n).filter (fun x => n - (d + 1) ≤ x.val)).card + 1 := by
        have hins : X.filter (fun x => n - (d + 1) ≤ x.val) =
            insert last_n ((X.erase last_n).filter (fun x => n - (d + 1) ≤ x.val)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro ⟨hx, hle⟩
            by_cases hxl : x = last_n
            · exact Or.inl hxl
            · exact Or.inr ⟨⟨hxl, hx⟩, hle⟩
          · rintro (rfl | ⟨⟨_, hx⟩, hle⟩)
            · refine ⟨hmem, ?_⟩; simp [last_n]; omega
            · exact ⟨hx, hle⟩
        rw [hins, Finset.card_insert_of_notMem]
        simp
      simp only [hmem, ↓reduceIte, hcard, pow_succ]
      ring
    · have her : X.erase last_n = X := Finset.erase_eq_of_notMem hmem
      simp only [hmem, ↓reduceIte, her]

lemma rotL_symm_pow_val {n : ℕ} [NeZero n] :
    ∀ d : ℕ, d ≤ n → ∀ x : Fin n,
      (((rotL n).symm ^ d) x).val = if n - d ≤ x.val then x.val + d - n else x.val + d := by
  intro d hd
  induction d with
  | zero =>
    intro x
    have hx := x.isLt
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.sub_zero, Nat.add_zero]
    split_ifs <;> omega
  | succ d ih =>
    intro x
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, rotL_symm_val, ih (by omega)]
    have hx := x.isLt
    split_ifs <;> omega

lemma rotL_pow_val {n : ℕ} [NeZero n] :
    ∀ d : ℕ, d ≤ n → ∀ x : Fin n,
      (((rotL n) ^ d) x).val = if x.val < d then x.val + n - d else x.val - d := by
  intro d hd
  induction d with
  | zero =>
    intro x
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  | succ d ih =>
    intro x
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, rotL_val, ih (by omega)]
    have hx := x.isLt
    split_ifs <;> omega

lemma shift4_circleS {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {δ : ℝ} :
    haveI : NeZero (4 * m) := ⟨by omega⟩
    ∀ X : Finset (Fin (4 * m)), X.card = m + 1 →
      (shiftS^[4] (circleS m δ)) X = circleS m δ X := by
  have : NeZero (4 * m) := ⟨by omega⟩
  intro X hX
  rw [shiftS_iter_eq (circleS m δ) 4 (by omega) X]
  set e : Fin (4 * m) ≃ Fin (4 * m) := (rotL (4 * m)).symm ^ 4
  set W : Finset (Fin (4 * m)) := Finset.univ.filter (fun x => 4 * m - 4 ≤ x.val)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he_val : ∀ x : Fin (4 * m),
      (e x).val = if 4 * m - 4 ≤ x.val then x.val + 4 - 4 * m else x.val + 4 :=
    rotL_symm_pow_val 4 (by omega)
  have hwt : ∀ x : Fin (4 * m), wt δ (e x) = wt δ x := by
    intro x
    have hmod : (e x).val % 4 = x.val % 4 := by
      rw [he_val x]; have := x.isLt; split_ifs <;> omega
    simp only [wt, hmod]
  have hθ_eq : ∀ x : Fin (4 * m),
      theta m δ (e x) = if x ∈ W then theta m δ x + Real.pi / m - Real.pi
                        else theta m δ x + Real.pi / m := by
    intro x
    unfold theta
    have hx := x.isLt
    have hmod : (e x).val % 4 = x.val % 4 := by rw [he_val x]; split_ifs <;> omega
    rw [hmod]
    by_cases hxW : x ∈ W
    · simp only [hxW, ↓reduceIte]
      have hle : 4 * m - 4 ≤ x.val := (Finset.mem_filter.mp hxW).2
      have hq : (e x).val / 4 = 0 := by rw [he_val x]; simp [hle]; omega
      have hqx : x.val / 4 = m - 1 := by omega
      rw [hq, hqx, Nat.cast_zero, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      field_simp [hm0]; ring
    · simp only [hxW, ↓reduceIte]
      have hlt : ¬ (4 * m - 4 ≤ x.val) := fun h => hxW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hq : (e x).val / 4 = x.val / 4 + 1 := by rw [he_val x]; simp [hlt]
      rw [hq, Nat.cast_add, Nat.cast_one]
      ring
  have hsin : ∀ x y : Fin (4 * m),
      Real.sin (theta m δ (e x) - theta m δ (e y)) =
        if (x ∈ W ↔ y ∈ W) then Real.sin (theta m δ x - theta m δ y)
        else -Real.sin (theta m δ x - theta m δ y) := by
    intro x y
    rw [hθ_eq x, hθ_eq y]
    by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W <;> simp only [hxW, hyW, ↓reduceIte, iff_self,
      true_iff, false_iff, not_true_eq_false]
    · congr 1; ring
    · have : (theta m δ x + Real.pi / m - Real.pi) - (theta m δ y + Real.pi / m) =
          (theta m δ x - theta m δ y) - Real.pi := by ring
      rw [this, Real.sin_sub_pi]
    · have : (theta m δ x + Real.pi / m) - (theta m δ y + Real.pi / m - Real.pi) =
          (theta m δ x - theta m δ y) + Real.pi := by ring
      rw [this, Real.sin_add_pi]
    · congr 1; ring
  have heven : Even (m + 1) := hodd.add_one
  have hwrap := trigSum_sin_wrap heven (theta m δ) (theta m δ) (wt δ) e W hwt hsin X hX
  change (-1 : ℝ) ^ (X.filter (fun x => 4 * m - 4 ≤ x.val)).card *
      trigSum (theta m δ) (wt δ) (X.map e.toEmbedding) = circleS m δ X
  rw [hwrap]
  have hXW : X ∩ W = X.filter (fun x => 4 * m - 4 ≤ x.val) := by
    ext x; simp [W]
  rw [hXW, ← mul_assoc, ← pow_add, ← two_mul]
  simp [pow_mul, circleS]

lemma shift4_extendsOn {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {δ : ℝ}
    (k : Fin (4 * m + 1)) (hk : 4 ≤ k.val) :
    ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) k →
    ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) ⟨k.val - 4, by omega⟩ := by
  have : NeZero (4 * m) := ⟨by omega⟩
  intro h
  have h1 := shift1_extendsOn (circleS m δ) (Aset m) (Bset m) k (by omega) h
  have h2 := shift1_extendsOn _ _ _ ⟨k.val - 1, by omega⟩ (by dsimp; omega) h1
  have h3 := shift1_extendsOn _ _ _ ⟨k.val - 1 - 1, by omega⟩ (by dsimp; omega) h2
  have h4 := shift1_extendsOn _ _ _ ⟨k.val - 1 - 1 - 1, by omega⟩ (by dsimp; omega) h3
  have hk4 : (⟨k.val - 1 - 1 - 1 - 1, by omega⟩ : Fin (4 * m + 1)) = ⟨k.val - 4, by omega⟩ := by
    ext; dsimp; omega
  have hmap4 : ∀ F : Finset (Fin (4 * m)),
      (((F.map (rotL (4 * m)).toEmbedding).map (rotL (4 * m)).toEmbedding).map
        (rotL (4 * m)).toEmbedding).map (rotL (4 * m)).toEmbedding =
      F.map ((rotL (4 * m)) ^ 4).toEmbedding := by
    intro F; ext z
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have hrot4_inv : ∀ z : Fin (4 * m), ((rotL (4 * m)) ^ 4) (((rotL (4 * m)).symm ^ 4) z) = z := by
    intro z; ext
    rw [rotL_pow_val 4 (by omega), rotL_symm_pow_val 4 (by omega)]
    have := z.isLt; split_ifs <;> omega
  have hA4 : (Aset m).map ((rotL (4 * m)) ^ 4).toEmbedding = Aset m := by
    ext z
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Aset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; rw [rotL_pow_val 4 (by omega)]; have := u.isLt; split_ifs <;> omega
    · intro hz
      refine ⟨((rotL (4 * m)).symm ^ 4) z, ?_, hrot4_inv z⟩
      rw [rotL_symm_pow_val 4 (by omega)]; have := z.isLt; split_ifs <;> omega
  have hB4 : (Bset m).map ((rotL (4 * m)) ^ 4).toEmbedding = Bset m := by
    ext z
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Bset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; rw [rotL_pow_val 4 (by omega)]; have := u.isLt; split_ifs <;> omega
    · intro hz
      refine ⟨((rotL (4 * m)).symm ^ 4) z, ?_, hrot4_inv z⟩
      rw [rotL_symm_pow_val 4 (by omega)]; have := z.isLt; split_ifs <;> omega
  rw [hk4, hmap4, hmap4, hA4, hB4] at h4
  exact extendsOn_congr (shift4_circleS hm hodd) h4

lemma revS_shift2_circleS {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) :
    haveI : NeZero (4 * m) := ⟨by omega⟩
    ∀ X : Finset (Fin (4 * m)), X.card = m + 1 →
      revS (shiftS^[2] (circleS m δ)) X = circleS m δ X := by
  have : NeZero (4 * m) := ⟨by omega⟩
  intro X hX
  unfold revS
  rw [shiftS_iter_eq (circleS m δ) 2 (by omega) (X.map Fin.revPerm.toEmbedding)]
  set phi : Fin (4 * m) ≃ Fin (4 * m) := Fin.revPerm.trans ((rotL (4 * m)).symm ^ 2)
  set W : Finset (Fin (4 * m)) := Finset.univ.filter (fun x => x.val < 2)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hphi_val : ∀ x : Fin (4 * m),
      (phi x).val = if x.val < 2 then 1 - x.val else 4 * m + 1 - x.val := by
    intro x
    change (((rotL (4 * m)).symm ^ 2) (Fin.revPerm x)).val = _
    rw [rotL_symm_pow_val 2 (by omega), Fin.revPerm_apply, Fin.val_rev]
    have hx := x.isLt
    split_ifs <;> omega
  have hmap_eq : (X.map Fin.revPerm.toEmbedding).map ((rotL (4 * m)).symm ^ 2).toEmbedding =
      X.map phi.toEmbedding := by
    ext z; simp only [Finset.mem_map, Equiv.toEmbedding_apply, phi, Equiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hfilt_card : ((X.map Fin.revPerm.toEmbedding).filter (fun y => 4 * m - 2 ≤ y.val)).card =
      (X ∩ W).card := by
    refine Finset.card_bij (fun y _ => Fin.revPerm y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_inter,
        W, Finset.mem_univ, true_and] at hy ⊢
      rcases hy with ⟨⟨u, hu, rfl⟩, hle⟩
      simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev] at hle ⊢
      have := u.isLt; exact ⟨hu, by omega⟩
    · intro y1 _ y2 _ h; exact Fin.revPerm.injective h
    · intro x hx
      simp only [Finset.mem_inter, W, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨Fin.revPerm x, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have := x.isLt; omega
  have hwt : ∀ x : Fin (4 * m), wt δ (phi x) = 1 - wt δ x := by
    intro x
    have hx := x.isLt
    have h4 : x.val % 4 < 4 := Nat.mod_lt _ (by omega)
    have hval := hphi_val x
    rcases (show x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 by omega) with
      h0 | h1 | h2 | h3
    · have hpm : (phi x).val % 4 = 1 := by rw [hval]; split_ifs <;> omega
      simp [wt, h0, hpm]
    · have hpm : (phi x).val % 4 = 0 := by rw [hval]; split_ifs <;> omega
      simp [wt, h1, hpm]
    · have hpm : (phi x).val % 4 = 3 := by rw [hval]; split_ifs <;> omega
      simp [wt, h2, hpm]
    · have hpm : (phi x).val % 4 = 2 := by rw [hval]; split_ifs <;> omega
      simp [wt, h3, hpm]
  have hθ_sum : ∀ x : Fin (4 * m),
      theta m δ (phi x) + theta m δ x =
        if x ∈ W then -Real.pi + (1 / 4 + δ) * (Real.pi / m)
        else (1 / 4 + δ) * (Real.pi / m) := by
    intro x
    unfold theta
    have hx := x.isLt
    have hval := hphi_val x
    have h4 : x.val % 4 < 4 := Nat.mod_lt _ (by omega)
    by_cases hxW : x ∈ W
    · simp only [hxW, ↓reduceIte]
      have hlt2 : x.val < 2 := (Finset.mem_filter.mp hxW).2
      rcases (show x.val = 0 ∨ x.val = 1 by omega) with hx0 | hx1
      · have hp1 : (phi x).val = 1 := by rw [hval]; simp [hx0]
        rw [hp1, hx0]; simp [offVal]; ring
      · have hp0 : (phi x).val = 0 := by rw [hval]; simp [hx1]
        rw [hp0, hx1]; simp [offVal]; ring
    · simp only [hxW, ↓reduceIte]
      have hge2 : ¬ (x.val < 2) := fun h => hxW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hval' : (phi x).val = 4 * m + 1 - x.val := by rw [hval]; simp [hge2]
      rcases (show x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 by omega) with
        h0 | h1 | h2 | h3
      · have hpm : (phi x).val % 4 = 1 := by omega
        have hq : (phi x).val / 4 + x.val / 4 = m := by omega
        rw [hpm, h0]
        have hqr : (((phi x).val / 4 : ℕ) : ℝ) + ((x.val / 4 : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast hq
        have hpi : (m : ℝ) * (Real.pi / m) = Real.pi := mul_div_cancel₀ Real.pi hm0
        change -(Real.pi / 2) + (((phi x).val / 4 : ℕ) + (1 / 8 + δ)) * (Real.pi / m) +
          (-(Real.pi / 2) + ((x.val / 4 : ℕ) + (1 / 8 : ℝ)) * (Real.pi / m)) = _
        calc -(Real.pi / 2) + (((phi x).val / 4 : ℕ) + (1 / 8 + δ)) * (Real.pi / m) +
              (-(Real.pi / 2) + ((x.val / 4 : ℕ) + (1 / 8 : ℝ)) * (Real.pi / m))
            = ((((phi x).val / 4 : ℕ) : ℝ) + ((x.val / 4 : ℕ) : ℝ)) * (Real.pi / m) -
              Real.pi + (1 / 4 + δ) * (Real.pi / m) := by ring
          _ = (1 / 4 + δ) * (Real.pi / m) := by rw [hqr, hpi]; ring
      · have hpm : (phi x).val % 4 = 0 := by omega
        have hq : (phi x).val / 4 + x.val / 4 = m := by omega
        rw [hpm, h1]
        have hqr : (((phi x).val / 4 : ℕ) : ℝ) + ((x.val / 4 : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast hq
        have hpi : (m : ℝ) * (Real.pi / m) = Real.pi := mul_div_cancel₀ Real.pi hm0
        change -(Real.pi / 2) + (((phi x).val / 4 : ℕ) + (1 / 8 : ℝ)) * (Real.pi / m) +
          (-(Real.pi / 2) + ((x.val / 4 : ℕ) + (1 / 8 + δ)) * (Real.pi / m)) = _
        calc -(Real.pi / 2) + (((phi x).val / 4 : ℕ) + (1 / 8 : ℝ)) * (Real.pi / m) +
              (-(Real.pi / 2) + ((x.val / 4 : ℕ) + (1 / 8 + δ)) * (Real.pi / m))
            = ((((phi x).val / 4 : ℕ) : ℝ) + ((x.val / 4 : ℕ) : ℝ)) * (Real.pi / m) -
              Real.pi + (1 / 4 + δ) * (Real.pi / m) := by ring
          _ = (1 / 4 + δ) * (Real.pi / m) := by rw [hqr, hpi]; ring
      · have hpm : (phi x).val % 4 = 3 := by omega
        have hq1 : (phi x).val / 4 + x.val / 4 + 1 = m := by omega
        rw [hpm, h2]
        have hqr : (((phi x).val / 4 : ℕ) : ℝ) + ((x.val / 4 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast hq1
        have hpi : (m : ℝ) * (Real.pi / m) = Real.pi := mul_div_cancel₀ Real.pi hm0
        change -(Real.pi / 2) + (((phi x).val / 4 : ℕ) + (5 / 8 + δ)) * (Real.pi / m) +
          (-(Real.pi / 2) + ((x.val / 4 : ℕ) + (5 / 8 : ℝ)) * (Real.pi / m)) = _
        calc -(Real.pi / 2) + (((phi x).val / 4 : ℕ) + (5 / 8 + δ)) * (Real.pi / m) +
              (-(Real.pi / 2) + ((x.val / 4 : ℕ) + (5 / 8 : ℝ)) * (Real.pi / m))
            = ((((phi x).val / 4 : ℕ) : ℝ) + ((x.val / 4 : ℕ) : ℝ) + 1) * (Real.pi / m) -
              Real.pi + (1 / 4 + δ) * (Real.pi / m) := by ring
          _ = (1 / 4 + δ) * (Real.pi / m) := by rw [hqr, hpi]; ring
      · have hpm : (phi x).val % 4 = 2 := by omega
        have hq1 : (phi x).val / 4 + x.val / 4 + 1 = m := by omega
        rw [hpm, h3]
        have hqr : (((phi x).val / 4 : ℕ) : ℝ) + ((x.val / 4 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast hq1
        have hpi : (m : ℝ) * (Real.pi / m) = Real.pi := mul_div_cancel₀ Real.pi hm0
        change -(Real.pi / 2) + (((phi x).val / 4 : ℕ) + (5 / 8 : ℝ)) * (Real.pi / m) +
          (-(Real.pi / 2) + ((x.val / 4 : ℕ) + (5 / 8 + δ)) * (Real.pi / m)) = _
        calc -(Real.pi / 2) + (((phi x).val / 4 : ℕ) + (5 / 8 : ℝ)) * (Real.pi / m) +
              (-(Real.pi / 2) + ((x.val / 4 : ℕ) + (5 / 8 + δ)) * (Real.pi / m))
            = ((((phi x).val / 4 : ℕ) : ℝ) + ((x.val / 4 : ℕ) : ℝ) + 1) * (Real.pi / m) -
              Real.pi + (1 / 4 + δ) * (Real.pi / m) := by ring
          _ = (1 / 4 + δ) * (Real.pi / m) := by rw [hqr, hpi]; ring
  have hsin : ∀ x y : Fin (4 * m),
      Real.sin (theta m δ (phi x) - theta m δ (phi y)) =
        if (x ∈ W ↔ y ∈ W) then Real.sin (-(theta m δ x) - -(theta m δ y))
        else -Real.sin (-(theta m δ x) - -(theta m δ y)) := by
    intro x y
    have hx := hθ_sum x
    have hy := hθ_sum y
    by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W <;>
      simp only [hxW, hyW, ↓reduceIte, iff_self, true_iff, false_iff,
        not_true_eq_false] at hx hy ⊢
    · congr 1; linarith
    · have : theta m δ (phi x) - theta m δ (phi y) =
          (-(theta m δ x) - -(theta m δ y)) - Real.pi := by linarith
      rw [this, Real.sin_sub_pi]
    · have : theta m δ (phi x) - theta m δ (phi y) =
          (-(theta m δ x) - -(theta m δ y)) + Real.pi := by linarith
      rw [this, Real.sin_add_pi]
    · congr 1; linarith
  have heven : Even (m + 1) := hodd.add_one
  have hwrap : trigSum (theta m δ) (wt δ) (X.map phi.toEmbedding) =
      (-1 : ℝ) ^ (X ∩ W).card * trigSum (fun i => -(theta m δ i)) (fun i => 1 - wt δ i) X := by
    -- Wait: trigSum_sin_wrap uses same w; here w(phi x) = 1 - w(x), so apply trigSum_sin_wrap
    -- with w' := fun i => 1 - wt δ (phi.symm i) which equals wt δ i!
    have hwt' : ∀ x, wt δ (phi x) = (fun i => 1 - wt δ i) x := hwt
    unfold trigSum
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Equiv.toEmbedding_apply, hwt' x]
    have her : (X.map phi.toEmbedding).erase (phi x) = (X.erase x).map phi.toEmbedding := by
      rw [Finset.map_erase]; rfl
    rw [her, Finset.prod_map]
    simp only [Equiv.toEmbedding_apply]
    have hprod : ∏ y ∈ X.erase x, Real.sin (theta m δ (phi x) - theta m δ (phi y)) =
        (-1 : ℝ) ^ (X ∩ W).card * ∏ y ∈ X.erase x, Real.sin (-(theta m δ x) - -(theta m δ y)) := by
      have hsplit : ∏ y ∈ X.erase x, Real.sin (theta m δ (phi x) - theta m δ (phi y)) =
          ∏ y ∈ X.erase x, ((if (x ∈ W ↔ y ∈ W) then (1 : ℝ) else -1) *
            Real.sin (-(theta m δ x) - -(theta m δ y))) :=
        Finset.prod_congr rfl fun y _ => by rw [hsin x y]; split_ifs <;> ring
      rw [hsplit, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not (X.erase x) (fun y => x ∈ W ↔ y ∈ W)]
      have h1 : ∏ y ∈ (X.erase x).filter (fun y => x ∈ W ↔ y ∈ W),
          (if (x ∈ W ↔ y ∈ W) then (1 : ℝ) else -1) = 1 :=
        Finset.prod_eq_one fun y hy => by simp [(Finset.mem_filter.mp hy).2]
      have h2 : ∏ y ∈ (X.erase x).filter (fun y => ¬(x ∈ W ↔ y ∈ W)),
          (if (x ∈ W ↔ y ∈ W) then (1 : ℝ) else -1) =
          (-1 : ℝ) ^ ((X.erase x).filter (fun y => ¬(x ∈ W ↔ y ∈ W))).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun y hy => by simp [(Finset.mem_filter.mp hy).2]
      rw [h1, one_mul, h2]
      by_cases hxW : x ∈ W
      · have hfilt : (X.erase x).filter (fun y => ¬(x ∈ W ↔ y ∈ W)) = X \ W := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, hxW, true_iff]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => h2 (h ▸ hxW), h1⟩, h2⟩⟩
        rw [hfilt]
        have hcard : (X \ W).card + (X ∩ W).card = m + 1 := by
          rw [Finset.card_sdiff_add_card_inter, hX]
        obtain ⟨k, hk⟩ := heven
        have hsum : (X \ W).card + (X ∩ W).card = 2 * k := by omega
        have hp1 : (-1 : ℝ) ^ (X \ W).card * (-1 : ℝ) ^ (X ∩ W).card = 1 := by
          rw [← pow_add, hsum]; simp [pow_mul]
        have hp2 : (-1 : ℝ) ^ (X ∩ W).card * (-1 : ℝ) ^ (X ∩ W).card = 1 := by
          rw [← pow_add, ← two_mul]; simp [pow_mul]
        have hdiff : ((-1 : ℝ) ^ (X \ W).card - (-1 : ℝ) ^ (X ∩ W).card) *
            (-1 : ℝ) ^ (X ∩ W).card = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero _ (by norm_num)))
      · have hfilt : (X.erase x).filter (fun y => ¬(x ∈ W ↔ y ∈ W)) = X ∩ W := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, hxW, false_iff, not_not]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => hxW (h ▸ h2), h1⟩, h2⟩⟩
        rw [hfilt]
    rw [hprod]
    have hsgn : (-1 : ℝ) ^ (X ∩ W).card * (-1 : ℝ) ^ (X ∩ W).card = 1 := by
      rw [← pow_add, ← two_mul]; simp [pow_mul]
    have hsgn_ne : (-1 : ℝ) ^ (X ∩ W).card ≠ 0 := pow_ne_zero _ (by norm_num)
    by_cases hp : ∏ y ∈ X.erase x, Real.sin (-(theta m δ x) - -(theta m δ y)) = 0
    · simp only [hp, mul_zero, div_zero]
    · field_simp [hsgn_ne, hp]; rw [sq, hsgn, mul_one]
  have hneg_θ : trigSum (fun i => -(theta m δ i)) (fun i => 1 - wt δ i) X =
      -trigSum (theta m δ) (fun i => 1 - wt δ i) X := by
    unfold trigSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hcard : (X.erase x).card = m := by rw [Finset.card_erase_of_mem hx, hX]; omega
    have hprod : ∏ y ∈ X.erase x, Real.sin (-(theta m δ x) - -(theta m δ y)) =
        (-1 : ℝ) ^ m * ∏ y ∈ X.erase x, Real.sin (theta m δ x - theta m δ y) := by
      have h1 : ∀ y ∈ X.erase x,
          Real.sin (-(theta m δ x) - -(theta m δ y)) =
            (-1 : ℝ) * Real.sin (theta m δ x - theta m δ y) := fun y _ => by
        have : -(theta m δ x) - -(theta m δ y) = -(theta m δ x - theta m δ y) := by ring
        rw [this, Real.sin_neg]; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    obtain ⟨t, ht⟩ := hodd
    have hm_sgn : (-1 : ℝ) ^ m = -1 := by rw [ht, pow_succ]; simp [pow_mul]
    rw [hprod, hm_sgn]; ring
  rw [hmap_eq, hfilt_card]
  change (-1 : ℝ) ^ (X ∩ W).card * trigSum (theta m δ) (wt δ) (X.map phi.toEmbedding) =
    circleS m δ X
  rw [hwrap, hneg_θ,
    trigSum_one_sub (m + 1) (by omega) heven (theta m δ) (wt δ)
      (theta_mem_Ioo hm hδ0 hδ1) (theta_strictMono hm hδ0 hδ1) X hX]
  rw [neg_neg, ← mul_assoc, ← pow_add, ← two_mul]
  simp [pow_mul, circleS]

lemma twoToZero_extendsOn {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) :
    ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) ⟨2, by omega⟩ →
    ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) 0 := by
  have : NeZero (4 * m) := ⟨by omega⟩
  intro h
  have h1 := shift1_extendsOn (circleS m δ) (Aset m) (Bset m) ⟨2, by omega⟩ (by dsimp; omega) h
  have h2 := shift1_extendsOn _ _ _ ⟨2 - 1, by omega⟩ (by dsimp; omega) h1
  have h3 := rev_extendsOn _ _ _ ⟨2 - 1 - 1, by omega⟩ h2
  have hk_last : Fin.revPerm (⟨2 - 1 - 1, by omega⟩ : Fin (4 * m + 1)) = Fin.last (4 * m) := by
    ext; simp
  rw [hk_last] at h3
  have h4 := lastToZero_extendsOn _ _ _ _ h3
  have h5 := extendsOn_swap h4
  have hmap_AB : ∀ F : Finset (Fin (4 * m)),
      ((F.map (rotL (4 * m)).toEmbedding).map (rotL (4 * m)).toEmbedding).map
        Fin.revPerm.toEmbedding =
      F.map (((rotL (4 * m)) ^ 2).trans Fin.revPerm).toEmbedding := by
    intro F; ext z
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
  set psi : Fin (4 * m) ≃ Fin (4 * m) := ((rotL (4 * m)) ^ 2).trans Fin.revPerm
  have hpsi_val : ∀ x : Fin (4 * m),
      (psi x).val = if x.val < 2 then 1 - x.val else 4 * m + 1 - x.val := by
    intro x
    change (Fin.revPerm (((rotL (4 * m)) ^ 2) x)).val = _
    rw [Fin.revPerm_apply, Fin.val_rev, rotL_pow_val 2 (by omega)]
    have hx := x.isLt; split_ifs <;> omega
  have hpsi_inv : ∀ x : Fin (4 * m), psi (psi x) = x := by
    intro x; ext; rw [hpsi_val, hpsi_val]; have := x.isLt; split_ifs <;> omega
  have hA_to_B : (Aset m).map psi.toEmbedding = Bset m := by
    ext z
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Aset, Bset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; rw [hpsi_val]; have := u.isLt; split_ifs <;> omega
    · intro hz
      refine ⟨psi z, ?_, hpsi_inv z⟩
      rw [hpsi_val]; have := z.isLt; split_ifs <;> omega
  have hB_to_A : (Bset m).map psi.toEmbedding = Aset m := by
    ext z
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Aset, Bset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; rw [hpsi_val]; have := u.isLt; split_ifs <;> omega
    · intro hz
      refine ⟨psi z, ?_, hpsi_inv z⟩
      rw [hpsi_val]; have := z.isLt; split_ifs <;> omega
  rw [hmap_AB, hmap_AB, hA_to_B, hB_to_A] at h5
  exact extendsOn_congr (revS_shift2_circleS hm hodd hδ0 hδ1) h5

lemma reduce_to_013 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) :
    ∀ k : Fin (4 * m + 1),
      ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) k →
      ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) 0 ∨
      ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) ⟨1, by omega⟩ ∨
      ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) ⟨3, by omega⟩ := by
  intro k
  obtain ⟨kv, hkv⟩ := k
  induction kv using Nat.strong_induction_on with
  | h kv ih =>
    intro h
    by_cases h4 : 4 ≤ kv
    · have h' := shift4_extendsOn hm hodd ⟨kv, hkv⟩ h4 h
      exact ih (kv - 4) (by omega) (by omega) h'
    · rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 by omega) with rfl | rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (twoToZero_extendsOn hm hodd hδ0 hδ1 h)
      · exact Or.inr (Or.inr h)

/-! ### Exact 1-term flip signs -/

lemma prod_sin_sub_sign {n : ℕ} (θ : Fin n → ℝ)
    (hθ_mem : ∀ i, θ i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ_mono : StrictMono θ) (Y : Finset (Fin n)) (y : Fin n) (hy : y ∉ Y) :
    0 < (-1 : ℝ) ^ (Y.filter (fun z => y < z)).card *
      ∏ z ∈ Y, Real.sin (θ y - θ z) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Y (fun z => y < z)]
  have hgt : 0 < (-1 : ℝ) ^ (Y.filter (fun z => y < z)).card *
      ∏ z ∈ Y.filter (fun z => y < z), Real.sin (θ y - θ z) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun z hz => ?_
    have hyz : y < z := (Finset.mem_filter.mp hz).2
    have hsub_pos : 0 < θ z - θ y := sub_pos.mpr (hθ_mono hyz)
    have hsub_lt : θ z - θ y < Real.pi := by
      have h1 := hθ_mem y; have h2 := hθ_mem z; linarith [h1.1, h2.2]
    have hsin : 0 < Real.sin (θ z - θ y) := Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt
    have : θ y - θ z = -(θ z - θ y) := by ring
    rw [this, Real.sin_neg]
    linarith
  have hlt : 0 < ∏ z ∈ Y.filter (fun z => ¬ y < z), Real.sin (θ y - θ z) := by
    refine Finset.prod_pos fun z hz => ?_
    have hzY : z ∈ Y := (Finset.mem_filter.mp hz).1
    have hnyz : ¬ y < z := (Finset.mem_filter.mp hz).2
    have hzy : z < y := lt_of_le_of_ne (not_lt.mp hnyz) (fun h => hy (h ▸ hzY))
    have hsub_pos : 0 < θ y - θ z := sub_pos.mpr (hθ_mono hzy)
    have hsub_lt : θ y - θ z < Real.pi := by
      have h1 := hθ_mem z; have h2 := hθ_mem y; linarith [h1.1, h2.2]
    exact Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt
  rw [← mul_assoc]
  exact mul_pos hgt hlt

lemma trigSum_single_pos {n : ℕ} (θ w : Fin n → ℝ)
    (hθ_mem : ∀ i, θ i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ_mono : StrictMono θ) {F : Finset (Fin n)} {y : Fin n} (hy : y ∉ F)
    (hwF : ∀ x ∈ F, w x = 0) (hwy : 0 < w y)
    (heven : Even (F.filter (fun z => y < z)).card) :
    0 < trigSum θ w (insert y F) := by
  unfold trigSum
  rw [Finset.sum_insert hy, Finset.erase_insert hy]
  have hrest : ∑ x ∈ F, w x / ∏ z ∈ (insert y F).erase x, Real.sin (θ x - θ z) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hwF x hx, zero_div]
  rw [hrest, add_zero]
  have hprod := prod_sin_sub_sign θ hθ_mem hθ_mono F y hy
  obtain ⟨k, hk⟩ := heven
  have hsgn : (-1 : ℝ) ^ (F.filter (fun z => y < z)).card = 1 := by
    rw [hk, ← two_mul]; simp [pow_mul]
  rw [hsgn, one_mul] at hprod
  exact div_pos hwy hprod

lemma trigSum_single_neg {n : ℕ} (θ w : Fin n → ℝ)
    (hθ_mem : ∀ i, θ i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθ_mono : StrictMono θ) {F : Finset (Fin n)} {y : Fin n} (hy : y ∉ F)
    (hwF : ∀ x ∈ F, w x = 0) (hwy : 0 < w y)
    (hodd : Odd (F.filter (fun z => y < z)).card) :
    trigSum θ w (insert y F) < 0 := by
  unfold trigSum
  rw [Finset.sum_insert hy, Finset.erase_insert hy]
  have hrest : ∑ x ∈ F, w x / ∏ z ∈ (insert y F).erase x, Real.sin (θ x - θ z) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hwF x hx, zero_div]
  rw [hrest, add_zero]
  have hprod := prod_sin_sub_sign θ hθ_mem hθ_mono F y hy
  obtain ⟨k, hk⟩ := hodd
  have hsgn : (-1 : ℝ) ^ (F.filter (fun z => y < z)).card = -1 := by
    rw [hk, pow_succ]; simp [pow_mul]
  rw [hsgn] at hprod
  have hp_neg : ∏ z ∈ F, Real.sin (θ y - θ z) < 0 := by linarith
  exact div_neg_of_pos_of_neg hwy hp_neg

lemma flip_signs {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8) :
    let e0 : Fin (4 * m) := ⟨0, by omega⟩
    let e2 : Fin (4 * m) := ⟨2, by omega⟩
    let e5 : Fin (4 * m) := ⟨5, by omega⟩
    let eBmax : Fin (4 * m) := ⟨4 * m - 3, by omega⟩
    let emax : Fin (4 * m) := ⟨4 * m - 1, by omega⟩
    0 < circleS m δ (insert e0 (Bset m)) ∧
    circleS m δ (insert emax (Bset m)) < 0 ∧
    0 < circleS m δ (insert emax (Aset m)) ∧
    circleS m δ (insert e5 (Aset m)) < 0 ∧
    circleS m δ (insert e2 (Bset m)) < 0 ∧
    0 < circleS m δ (insert eBmax (Aset m)) ∧
    0 < circleS m δ (insert e2 (Aset m)) := by
  intro e0 e2 e5 eBmax emax
  have hθm := theta_mem_Ioo hm hδ0 hδ1
  have hθs := theta_strictMono hm hδ0 hδ1
  have hev : Even (m + 1) := hodd.add_one
  have hA0 : ∀ x ∈ Aset m, wt δ x = 0 := fun x hx => by
    have : x.val % 4 = 0 := (Finset.mem_filter.mp hx).2; simp [wt, this]
  have hB1 : ∀ x ∈ Bset m, 1 - wt δ x = 0 := fun x hx => by
    have : x.val % 4 = 1 := (Finset.mem_filter.mp hx).2; simp [wt, this]
  have he0B : e0 ∉ Bset m := by simp [Bset, e0]
  have hemaxB : emax ∉ Bset m := by simp [Bset, emax]; omega
  have hemaxA : emax ∉ Aset m := by simp [Aset, emax]; omega
  have he5A : e5 ∉ Aset m := by simp [Aset, e5]
  have he2B : e2 ∉ Bset m := by simp [Bset, e2]
  have heBmaxA : eBmax ∉ Aset m := by simp [Aset, eBmax]; omega
  have he2A : e2 ∉ Aset m := by simp [Aset, e2]
  have hc_insB : ∀ y, y ∉ Bset m → (insert y (Bset m)).card = m + 1 := fun y hy => by
    rw [Finset.card_insert_of_notMem hy, Bset_card]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. insert e0 Bset > 0
    have h1 := trigSum_one_sub (m + 1) (by omega) hev (theta m δ) (wt δ) hθm hθs
      (insert e0 (Bset m)) (hc_insB e0 he0B)
    have hfilt : (Bset m).filter (fun z => e0 < z) = Bset m := by
      ext z; simp only [Finset.mem_filter, Bset, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hz; rw [Fin.lt_def]; dsimp [e0]; omega
    have hneg := trigSum_single_neg (theta m δ) (fun i => 1 - wt δ i) hθm hθs he0B hB1
      (by simp [wt, e0]) (by rw [hfilt, Bset_card]; exact hodd)
    change 0 < trigSum (theta m δ) (wt δ) (insert e0 (Bset m)); linarith
  · -- 2. insert emax Bset < 0
    have h1 := trigSum_one_sub (m + 1) (by omega) hev (theta m δ) (wt δ) hθm hθs
      (insert emax (Bset m)) (hc_insB emax hemaxB)
    have hfilt : (Bset m).filter (fun z => emax < z) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _; rw [Fin.lt_def]; dsimp [emax]; have := z.isLt; omega
    have hwm : 1 - wt δ emax = δ := by
      have : emax.val % 4 = 3 := by dsimp [emax]; omega
      simp [wt, this]
    have hpos := trigSum_single_pos (theta m δ) (fun i => 1 - wt δ i) hθm hθs hemaxB hB1
      (by linarith) (by rw [hfilt, Finset.card_empty]; exact Even.zero)
    change trigSum (theta m δ) (wt δ) (insert emax (Bset m)) < 0; linarith
  · -- 3. insert emax Aset > 0
    have hfilt : (Aset m).filter (fun z => emax < z) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _; rw [Fin.lt_def]; dsimp [emax]; have := z.isLt; omega
    have hwm : wt δ emax = 1 - δ := by
      have : emax.val % 4 = 3 := by dsimp [emax]; omega
      simp [wt, this]
    exact trigSum_single_pos (theta m δ) (wt δ) hθm hθs hemaxA hA0
      (by linarith) (by rw [hfilt, Finset.card_empty]; exact Even.zero)
  · -- 4. insert e5 Aset < 0
    have hfilt : (Aset m).filter (fun z => e5 < z) = ((Aset m).erase e0).erase ⟨4, by omega⟩ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, Aset, Finset.mem_univ, true_and, Fin.lt_def]
      constructor
      · rintro ⟨hz4, hlt⟩
        refine ⟨?_, ?_, hz4⟩
        · intro h; have := congrArg Fin.val h; dsimp [e5] at hlt this; omega
        · intro h; have := congrArg Fin.val h; dsimp [e0, e5] at hlt this; omega
      · rintro ⟨h4, h0, hz4⟩
        refine ⟨hz4, ?_⟩
        have h4' : z.val ≠ 4 := fun h => h4 (by ext; exact h)
        have h0' : z.val ≠ 0 := fun h => h0 (by ext; exact h)
        dsimp [e5]; omega
    have hc : ((Aset m).filter (fun z => e5 < z)).card = m - 2 := by
      have h0mem : e0 ∈ Aset m := by simp [Aset, e0]
      have h4mem : (⟨4, by omega⟩ : Fin (4 * m)) ∈ (Aset m).erase e0 := by
        simp only [Finset.mem_erase, Aset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e0] at this; omega, trivial⟩
      rw [hfilt, Finset.card_erase_of_mem h4mem, Finset.card_erase_of_mem h0mem, Aset_card]
      omega
    have hodd2 : Odd (m - 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t - 1, by omega⟩
    exact trigSum_single_neg (theta m δ) (wt δ) hθm hθs he5A hA0
      (by simp [wt, e5]) (by rw [hc]; exact hodd2)
  · -- 5. insert e2 Bset < 0
    have h1 := trigSum_one_sub (m + 1) (by omega) hev (theta m δ) (wt δ) hθm hθs
      (insert e2 (Bset m)) (hc_insB e2 he2B)
    have hfilt : (Bset m).filter (fun z => e2 < z) = (Bset m).erase ⟨1, by omega⟩ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, Bset, Finset.mem_univ, true_and, Fin.lt_def]
      constructor
      · rintro ⟨hz, hlt⟩
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp [e2] at hlt this; omega, hz⟩
      · rintro ⟨h1, hz⟩
        have h1' : z.val ≠ 1 := fun h => h1 (by ext; exact h)
        exact ⟨hz, by dsimp [e2]; omega⟩
    have hc : ((Bset m).filter (fun z => e2 < z)).card = m - 1 := by
      rw [hfilt, Finset.card_erase_of_mem, Bset_card]; simp [Bset]
    have hev1 : Even (m - 1) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
    have hw2 : 1 - wt δ e2 = 1 - δ := by simp [wt, e2]
    have hpos := trigSum_single_pos (theta m δ) (fun i => 1 - wt δ i) hθm hθs he2B hB1
      (by linarith) (by rw [hc]; exact hev1)
    change trigSum (theta m δ) (wt δ) (insert e2 (Bset m)) < 0; linarith
  · -- 6. insert eBmax Aset > 0
    have hfilt : (Aset m).filter (fun z => eBmax < z) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hz; rw [Fin.lt_def]; dsimp [eBmax]
      have hz4 : z.val % 4 = 0 := (Finset.mem_filter.mp hz).2
      have := z.isLt; omega
    have hwm : wt δ eBmax = 1 := by
      have : eBmax.val % 4 = 1 := by dsimp [eBmax]; omega
      simp [wt, this]
    exact trigSum_single_pos (theta m δ) (wt δ) hθm hθs heBmaxA hA0
      (by linarith) (by rw [hfilt, Finset.card_empty]; exact Even.zero)
  · -- 7. insert e2 Aset > 0
    have hfilt : (Aset m).filter (fun z => e2 < z) = (Aset m).erase e0 := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_erase, Aset, Finset.mem_univ, true_and, Fin.lt_def]
      constructor
      · rintro ⟨hz, hlt⟩
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp [e0, e2] at hlt this; omega, hz⟩
      · rintro ⟨h0, hz⟩
        have h0' : z.val ≠ 0 := fun h => h0 (by ext; exact h)
        exact ⟨hz, by dsimp [e2]; omega⟩
    have hc : ((Aset m).filter (fun z => e2 < z)).card = m - 1 := by
      rw [hfilt, Finset.card_erase_of_mem, Aset_card]; simp [Aset, e0]
    have hev1 : Even (m - 1) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by omega⟩
    exact trigSum_single_pos (theta m δ) (wt δ) hθm hθs he2A hA0
      (by simp [wt, e2, hδ0]) (by rw [hc]; exact hev1)

/-! ### Section 4c: Asymptotic signs as δ → 0⁺ for the three propagation families -/

noncomputable def aSeq (m : ℕ) (k : ℕ) : ℝ :=
  1 / Real.sin (((k : ℝ) + 1 / 2) * (Real.pi / m))

noncomputable def Cm (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ioo 0 m, Real.sin ((k : ℝ) * (Real.pi / m))

lemma Cm_pos {m : ℕ} (hm : 3 ≤ m) : 0 < Cm m := by
  unfold Cm
  refine Finset.prod_pos fun k hk => ?_
  simp only [Finset.mem_Ioo] at hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
  have hk_lt : (k : ℝ) < m := Nat.cast_lt.mpr hk.2
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hk_pos (div_pos Real.pi_pos hm_pos)) ?_
  calc (k : ℝ) * (Real.pi / m) < (m : ℝ) * (Real.pi / m) :=
        mul_lt_mul_of_pos_right hk_lt (div_pos Real.pi_pos hm_pos)
    _ = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'

lemma aSeq_props {m : ℕ} (hm : 3 ≤ m) :
    (∀ k < m, 0 < aSeq m k) ∧
    (∀ k < m, aSeq m (m - 1 - k) = aSeq m k) ∧
    (∀ k, k + 2 < m → 2 * aSeq m (k + 1) < aSeq m k + aSeq m (k + 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos
  have hpi_eq : (m : ℝ) * (Real.pi / m) = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    unfold aSeq
    have hk1 : (k : ℝ) + 1 / 2 < (m : ℝ) := by
      have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
      linarith
    have hpos : 0 < ((k : ℝ) + 1 / 2) * (Real.pi / m) := by positivity
    have hlt : ((k : ℝ) + 1 / 2) * (Real.pi / m) < Real.pi := by nlinarith
    exact div_pos one_pos (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  · intro k hk
    unfold aSeq
    have hsub : ((m - 1 - k : ℕ) : ℝ) = (m : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have harg : (((m - 1 - k : ℕ) : ℝ) + 1 / 2) * (Real.pi / m) =
        Real.pi - ((k : ℝ) + 1 / 2) * (Real.pi / m) := by
      rw [hsub]; nlinarith
    rw [harg, Real.sin_pi_sub]
  · intro k hk
    unfold aSeq
    have hD_lt : Real.pi / m < Real.pi / 2 := by
      have hm2 : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
      have h1 : Real.pi / m < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) hm2
      exact h1
    set x := (((k + 1 : ℕ) : ℝ) + 1 / 2) * (Real.pi / m)
    set h := Real.pi / m
    have hx_sub : x - h = ((k : ℝ) + 1 / 2) * (Real.pi / m) := by
      simp only [x, h, Nat.cast_add, Nat.cast_one]; ring
    have hx_add : x + h = (((k + 2 : ℕ) : ℝ) + 1 / 2) * (Real.pi / m) := by
      simp only [x, h, Nat.cast_add, Nat.cast_ofNat]; ring
    have hx1 : 0 < x - h := by rw [hx_sub]; positivity
    have hx2 : x + h < Real.pi := by
      rw [hx_add]
      have hk2 : ((k + 2 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
      nlinarith
    rw [← hx_sub, ← hx_add]
    exact csc_mid_convex hD hD_lt hx1 hx2

lemma aSeq_sum_k0_pos {m : ℕ} (hm : 3 ≤ m) {j : ℕ} (hj : j ≤ m - 2) :
    0 < ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * aSeq m i := by
  have ⟨hp, hs, hc⟩ := aSeq_props hm
  have ⟨hev, hodd'⟩ := symmetric_convex_alt_sum_pos (aSeq m) hp hs hc
  rcases Nat.even_or_odd j with hje | hjo
  · simpa using hev 0 j (by omega) hje
  · simpa using hodd' 0 j (by omega) hjo

lemma aSeq_sum_k3_pos {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {j : ℕ}
    (hj2 : 2 ≤ j) (hjm : j ≤ m - 2) :
    0 < ∑ i ∈ Finset.Ico j m, (-1 : ℝ) ^ i * aSeq m (i - 1) := by
  have ⟨hp, hs, hc⟩ := aSeq_props hm
  have ⟨hev, hodd'⟩ := symmetric_convex_alt_sum_pos (aSeq m) hp hs hc
  -- Reindex via t = m - 1 - i, t in range (m - j): i = m - 1 - t, i - 1 = m - 2 - t = m - 1 - (1 + t)
  have hreindex : ∑ i ∈ Finset.Ico j m, (-1 : ℝ) ^ i * aSeq m (i - 1) =
      ∑ t ∈ Finset.range (m - j), (-1 : ℝ) ^ t * aSeq m (1 + t) := by
    refine Finset.sum_bij (fun i _ => m - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
    · intro t ht; simp only [Finset.mem_range] at ht
      refine ⟨m - 1 - t, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have hsym : aSeq m (1 + (m - 1 - i)) = aSeq m (i - 1) := by
        have heq : 1 + (m - 1 - i) = m - 1 - (i - 1) := by omega
        rw [heq]; exact hs (i - 1) (by omega)
      have hpar : (-1 : ℝ) ^ (m - 1 - i) = (-1 : ℝ) ^ i := by
        obtain ⟨u, hu⟩ := hodd
        have h1 : m - 1 - i + i = 2 * u := by omega
        have h2 : (-1 : ℝ) ^ (m - 1 - i) * (-1 : ℝ) ^ i = 1 := by
          rw [← pow_add, h1]; simp [pow_mul]
        have h3 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
          rw [← pow_add, ← two_mul]; simp [pow_mul]
        have h4 : ((-1 : ℝ) ^ (m - 1 - i) - (-1 : ℝ) ^ i) * (-1 : ℝ) ^ i = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right (pow_ne_zero _ (by norm_num)))
      rw [hsym, hpar]
  rw [hreindex]
  have hd_eq : m - j = (m - j - 1) + 1 := by omega
  rw [hd_eq]
  rcases Nat.even_or_odd (m - j - 1) with he | ho
  · exact hev 1 (m - j - 1) (by omega) he
  · have h3 : 3 ≤ j := by
      obtain ⟨u, hu⟩ := hodd; obtain ⟨v, hv⟩ := ho; omega
    exact hodd' 1 (m - j - 1) (by omega) ho

lemma aSeq_sum_k3_W1_neg {m : ℕ} (hm : 3 ≤ m) :
    ∑ i ∈ Finset.Ico 1 m, (-1 : ℝ) ^ i * aSeq m (i - 1) < 0 := by
  have hpos := aSeq_sum_k0_pos hm (j := m - 2) (le_refl _)
  have hreindex : ∑ i ∈ Finset.Ico 1 m, (-1 : ℝ) ^ i * aSeq m (i - 1) =
      -(∑ t ∈ Finset.range (m - 2 + 1), (-1 : ℝ) ^ t * aSeq m t) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
    · intro t ht; simp only [Finset.mem_range] at ht
      refine ⟨t + 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  linarith

def Y0 (m j : ℕ) : Finset (Fin (4 * m)) :=
  Finset.univ.filter fun x =>
    (x.val % 4 = 0 ∧ x.val / 4 ≤ j) ∨ (x.val % 4 = 1 ∧ j < x.val / 4) ∨ x.val = 4 * m - 1

def Y1 (m j : ℕ) : Finset (Fin (4 * m)) :=
  Finset.univ.filter fun x =>
    x.val = 0 ∨ (x.val % 4 = 1 ∧ x.val / 4 ≤ j) ∨ (x.val % 4 = 0 ∧ j < x.val / 4)

def Wset (m j : ℕ) : Finset (Fin (4 * m)) :=
  Finset.univ.filter fun x =>
    x.val = 2 ∨ (x.val % 4 = 0 ∧ x.val / 4 < j) ∨ (x.val % 4 = 1 ∧ j ≤ x.val / 4)

lemma Y0_card {m : ℕ} (hm : 3 ≤ m) (j : ℕ) : (Y0 m j).card = m + 1 := by
  let f : Fin m ↪ Fin (4 * m) :=
    ⟨fun i => ⟨if i.val ≤ j then 4 * i.val else 4 * i.val + 1, by split_ifs <;> omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega)⟩
  have hf_val : ∀ i : Fin m, (f i).val = if i.val ≤ j then 4 * i.val else 4 * i.val + 1 := fun _ => rfl
  set emax : Fin (4 * m) := ⟨4 * m - 1, by omega⟩
  have heq : Y0 m j = insert emax (Finset.univ.map f) := by
    ext x
    simp only [Y0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (⟨hm0, hle⟩ | ⟨hm1, hgt⟩ | hmax)
      · right; refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
        ext; rw [hf_val]; simp only [hle, ↓reduceIte]; omega
      · right; refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
        ext; rw [hf_val]
        have hnot : ¬ x.val / 4 ≤ j := by omega
        simp only [hnot, ↓reduceIte]; omega
      · left; ext; exact hmax
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · rw [hf_val]; split_ifs with h
        · left; omega
        · right; left; omega
  have hnot : emax ∉ Finset.univ.map f := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i h
    have h1 := congrArg Fin.val h
    rw [hf_val] at h1
    dsimp [emax] at h1
    split_ifs at h1 <;> omega
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma Y1_card {m : ℕ} (hm : 3 ≤ m) (j : ℕ) : (Y1 m j).card = m + 1 := by
  let f : Fin m ↪ Fin (4 * m) :=
    ⟨fun i => ⟨if i.val ≤ j then 4 * i.val + 1 else 4 * i.val, by split_ifs <;> omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega)⟩
  have hf_val : ∀ i : Fin m, (f i).val = if i.val ≤ j then 4 * i.val + 1 else 4 * i.val := fun _ => rfl
  set e0 : Fin (4 * m) := ⟨0, by omega⟩
  have heq : Y1 m j = insert e0 (Finset.univ.map f) := by
    ext x
    simp only [Y1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (h0 | ⟨hm1, hle⟩ | ⟨hm0, hgt⟩)
      · left; ext; exact h0
      · right; refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
        ext; rw [hf_val]; simp only [hle, ↓reduceIte]; omega
      · right; refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
        ext; rw [hf_val]
        have hnot : ¬ x.val / 4 ≤ j := by omega
        simp only [hnot, ↓reduceIte]; omega
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · rw [hf_val]; split_ifs with h
        · right; left; omega
        · right; right; omega
  have hnot : e0 ∉ Finset.univ.map f := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i h
    have h1 := congrArg Fin.val h
    rw [hf_val] at h1
    dsimp [e0] at h1
    split_ifs at h1
    omega
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma Wset_card {m : ℕ} (hm : 3 ≤ m) (j : ℕ) : (Wset m j).card = m + 1 := by
  let f : Fin m ↪ Fin (4 * m) :=
    ⟨fun i => ⟨if i.val < j then 4 * i.val else 4 * i.val + 1, by split_ifs <;> omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega)⟩
  have hf_val : ∀ i : Fin m, (f i).val = if i.val < j then 4 * i.val else 4 * i.val + 1 := fun _ => rfl
  set e2 : Fin (4 * m) := ⟨2, by omega⟩
  have heq : Wset m j = insert e2 (Finset.univ.map f) := by
    ext x
    simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (h2 | ⟨hm0, hlt⟩ | ⟨hm1, hge⟩)
      · left; ext; exact h2
      · right; refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
        ext; rw [hf_val]; simp only [hlt, ↓reduceIte]; omega
      · right; refine ⟨⟨x.val / 4, by omega⟩, ?_⟩
        ext; rw [hf_val]
        have hnot : ¬ x.val / 4 < j := by omega
        simp only [hnot, ↓reduceIte]; omega
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · rw [hf_val]; split_ifs with h
        · right; left; omega
        · right; right; omega
  have hnot : e2 ∉ Finset.univ.map f := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i h
    have h1 := congrArg Fin.val h
    rw [hf_val] at h1
    dsimp [e2] at h1
    split_ifs at h1 <;> omega
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma tendsto_theta_zero {m : ℕ} (i : Fin (4 * m)) :
    Filter.Tendsto (fun δ => theta m δ i) (nhds 0) (nhds (theta m 0 i)) := by
  unfold theta
  have hid : Filter.Tendsto (fun δ : ℝ => δ) (nhds 0) (nhds 0) := Filter.tendsto_id
  have hoff : Filter.Tendsto (fun δ => offVal δ (i.val % 4)) (nhds 0) (nhds (offVal 0 (i.val % 4))) := by
    match i.val % 4 with
    | 0 => exact tendsto_const_nhds
    | 1 => simpa [offVal] using (tendsto_const_nhds (x := (1 / 8 : ℝ))).add hid
    | 2 => exact tendsto_const_nhds
    | _ + 3 => simpa [offVal] using (tendsto_const_nhds (x := (5 / 8 : ℝ))).add hid
  exact tendsto_const_nhds.add ((tendsto_const_nhds.add hoff).mul tendsto_const_nhds)

lemma tendsto_wt_zero {N : ℕ} (i : Fin N) :
    Filter.Tendsto (fun δ => wt δ i) (nhds 0) (nhds (wt 0 i)) := by
  unfold wt
  have hid : Filter.Tendsto (fun δ : ℝ => δ) (nhds 0) (nhds 0) := Filter.tendsto_id
  match i.val % 4 with
  | 0 => exact tendsto_const_nhds
  | 1 => exact tendsto_const_nhds
  | 2 => exact hid
  | _ + 3 => simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid

lemma theta_zero_val {m : ℕ} (i : Fin (4 * m)) :
    theta m 0 i = -(Real.pi / 2) +
      ((i.val / 4 : ℕ) + if i.val % 4 < 2 then (1 / 8 : ℝ) else 5 / 8) * (Real.pi / m) := by
  unfold theta
  have h4 : i.val % 4 < 4 := Nat.mod_lt _ (by omega)
  rcases (show i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 by omega) with
    h | h | h | h <;> simp [h, offVal]

lemma sin_mul_pi_div_ne_zero {m : ℕ} (hm : 3 ≤ m) {d : ℤ} (hd0 : d ≠ 0)
    (hdlo : -(m : ℤ) < d) (hdhi : d < m) :
    Real.sin ((d : ℝ) * (Real.pi / m)) ≠ 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · have h1 : 0 < ((-d : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < -d by omega)
    have h2 : ((-d : ℤ) : ℝ) < m := by exact_mod_cast (show -d < (m : ℤ) by omega)
    have hs : 0 < Real.sin (((-d : ℤ) : ℝ) * (Real.pi / m)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos h1 hD) ?_
      calc ((-d : ℤ) : ℝ) * (Real.pi / m) < (m : ℝ) * (Real.pi / m) :=
            mul_lt_mul_of_pos_right h2 hD
        _ = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'
    have heq : (d : ℝ) * (Real.pi / m) = -(((-d : ℤ) : ℝ) * (Real.pi / m)) := by push_cast; ring
    rw [heq, Real.sin_neg]; linarith
  · have h1 : 0 < (d : ℝ) := by exact_mod_cast hpos
    have h2 : (d : ℝ) < m := by exact_mod_cast hdhi
    have hs : 0 < Real.sin ((d : ℝ) * (Real.pi / m)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos h1 hD) ?_
      calc (d : ℝ) * (Real.pi / m) < (m : ℝ) * (Real.pi / m) :=
            mul_lt_mul_of_pos_right h2 hD
        _ = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'
    exact hs.ne'

lemma sin_half_ne_zero {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : k < m) :
    Real.sin (((k : ℝ) + 1 / 2) * (Real.pi / m)) ≠ 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos
  have hk1 : (k : ℝ) + 1 / 2 < (m : ℝ) := by
    have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
    linarith
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  calc ((k : ℝ) + 1 / 2) * (Real.pi / m) < (m : ℝ) * (Real.pi / m) :=
        mul_lt_mul_of_pos_right hk1 hD
    _ = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'

lemma theta_zero_sub_lt2 {m : ℕ} {x y : Fin (4 * m)}
    (hx : x.val % 4 < 2) (hy : y.val % 4 < 2) :
    theta m 0 x - theta m 0 y =
      ((((x.val / 4 : ℕ) : ℤ) - ((y.val / 4 : ℕ) : ℤ) : ℤ) : ℝ) * (Real.pi / m) := by
  rw [theta_zero_val x, theta_zero_val y]
  simp only [hx, hy, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
  ring

lemma theta_zero_sub_emax {m : ℕ} (hm : 3 ≤ m) {x y : Fin (4 * m)}
    (hx : x.val % 4 < 2) (hym : y.val = 4 * m - 1) :
    theta m 0 x - theta m 0 y =
      (((x.val / 4 : ℕ) : ℝ) + 1 / 2) * (Real.pi / m) - Real.pi := by
  rw [theta_zero_val x, theta_zero_val y]
  have hymq : y.val / 4 = m - 1 := by omega
  have hymr : ¬ y.val % 4 < 2 := by omega
  have hpi : (m : ℝ) * (Real.pi / m) = Real.pi :=
    mul_div_cancel₀ Real.pi (Nat.cast_ne_zero.mpr (by omega))
  simp only [hx, hymr, ↓reduceIte, hymq, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  nlinarith

lemma theta_zero_sub_e2 {m : ℕ} {x y : Fin (4 * m)}
    (hx : x.val % 4 < 2) (hy2 : y.val = 2) :
    theta m 0 x - theta m 0 y =
      if x.val / 4 = 0 then -((1 / 2 : ℝ) * (Real.pi / m))
      else (((x.val / 4 - 1 : ℕ) : ℝ) + 1 / 2) * (Real.pi / m) := by
  rw [theta_zero_val x, theta_zero_val y]
  have hyq : y.val / 4 = 0 := by omega
  have hyr : ¬ y.val % 4 < 2 := by omega
  simp only [hx, hyr, ↓reduceIte, hyq, Nat.cast_zero]
  split_ifs with hxq
  · simp only [hxq, Nat.cast_zero]; ring
  · rw [Nat.cast_sub (by omega : 1 ≤ x.val / 4), Nat.cast_one]; ring

lemma sin_theta_zero_sub_ne_zero_of_lt2 {m : ℕ} (hm : 3 ≤ m) {x y : Fin (4 * m)}
    (hx : x.val % 4 < 2) (hy : y.val % 4 < 2) (hq : x.val / 4 ≠ y.val / 4) :
    Real.sin (theta m 0 x - theta m 0 y) ≠ 0 := by
  rw [theta_zero_sub_lt2 hx hy]
  have hxi : x.val / 4 < m := by have := x.isLt; omega
  have hyi : y.val / 4 < m := by have := y.isLt; omega
  exact sin_mul_pi_div_ne_zero hm (by omega) (by omega) (by omega)

lemma sin_theta_zero_sub_ne_zero_of_emax {m : ℕ} (hm : 3 ≤ m) {x y : Fin (4 * m)}
    (hx : x.val % 4 < 2) (hym : y.val = 4 * m - 1) :
    Real.sin (theta m 0 x - theta m 0 y) ≠ 0 := by
  rw [theta_zero_sub_emax hm hx hym, Real.sin_sub_pi]
  exact neg_ne_zero.mpr (sin_half_ne_zero hm (by have := x.isLt; omega))

lemma sin_theta_zero_sub_ne_zero_of_e2 {m : ℕ} (hm : 3 ≤ m) {x y : Fin (4 * m)}
    (hx : x.val % 4 < 2) (hy2 : y.val = 2) :
    Real.sin (theta m 0 x - theta m 0 y) ≠ 0 := by
  rw [theta_zero_sub_e2 hx hy2]
  split_ifs with hxq
  · rw [Real.sin_neg]
    exact neg_ne_zero.mpr (by simpa using sin_half_ne_zero hm (k := 0) (by omega))
  · exact sin_half_ne_zero hm (by have := x.isLt; omega)

lemma tendsto_Y0 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {j : ℕ} (hj : j ≤ m - 2) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < circleS m δ (Y0 m j) := by
  have hlim_pos : 0 < (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * aSeq m i) / Cm m :=
    div_pos (aSeq_sum_k0_pos hm hj) (Cm_pos hm)
  suffices ht : Filter.Tendsto (fun δ => circleS m δ (Y0 m j))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * aSeq m i) / Cm m)) by
    exact ht.eventually (lt_mem_nhds hlim_pos)
  -- For δ ∈ (0, 1/8), circleS m δ (Y0 m j) = -trigSum (theta m δ) (1 - wt δ) (Y0 m j)
  have hev_eq : (fun δ => circleS m δ (Y0 m j)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun δ => -trigSum (theta m δ) (fun i => 1 - wt δ i) (Y0 m j)) := by
    have hIoo : Set.Ioo (0 : ℝ) (1 / 8) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hIoo] with δ ⟨hδ0, hδ1⟩
    have h1 := trigSum_one_sub (m + 1) (by omega) hodd.add_one (theta m δ) (wt δ)
      (theta_mem_Ioo hm hδ0 hδ1) (theta_strictMono hm hδ0 hδ1) (Y0 m j) (Y0_card hm j)
    change trigSum (theta m δ) (wt δ) (Y0 m j) = _; linarith
  refine Filter.Tendsto.congr' hev_eq.symm ?_
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  -- Prove limit at nhds 0 of -trigSum (theta m δ) (1 - wt δ) (Y0 m j)
  have hden_ne : ∀ x ∈ Y0 m j,
      (∏ y ∈ (Y0 m j).erase x, Real.sin (theta m 0 x - theta m 0 y)) ≠ 0 := by
    intro x hx
    refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
    have hxy : y ≠ x := Finset.ne_of_mem_erase hy
    have hy0 : y ∈ Y0 m j := Finset.mem_of_mem_erase hy
    simp only [Y0, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy0
    by_cases hxm : x.val = 4 * m - 1
    · have hy2 : y.val % 4 < 2 := by
        rcases hy0 with ⟨h0, _⟩ | ⟨h1, _⟩ | hym
        · omega
        · omega
        · exfalso; apply hxy; ext; omega
      rw [← neg_sub (theta m 0 y), Real.sin_neg]
      exact neg_ne_zero.mpr (sin_theta_zero_sub_ne_zero_of_emax hm hy2 hxm)
    · have hx2 : x.val % 4 < 2 := by rcases hx with ⟨h0, _⟩ | ⟨h1, _⟩ | h <;> omega
      by_cases hym : y.val = 4 * m - 1
      · exact sin_theta_zero_sub_ne_zero_of_emax hm hx2 hym
      · have hy2 : y.val % 4 < 2 := by rcases hy0 with ⟨h0, _⟩ | ⟨h1, _⟩ | h <;> omega
        have hxq : x.val / 4 ≠ y.val / 4 := by
          intro hq
          rcases hx with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rcases hy0 with ⟨_, _⟩ | ⟨_, _⟩ | _
          · apply hxy; ext; omega
          · omega
          · omega
          · omega
          · apply hxy; ext; omega
          · omega
          · omega
          · omega
          · omega
        exact sin_theta_zero_sub_ne_zero_of_lt2 hm hx2 hy2 hxq
  have hcont : Filter.Tendsto (fun δ => -trigSum (theta m δ) (fun i => 1 - wt δ i) (Y0 m j))
      (nhds 0) (nhds (-trigSum (theta m 0) (fun i => 1 - wt 0 i) (Y0 m j))) := by
    refine Filter.Tendsto.neg ?_
    unfold trigSum
    refine tendsto_finsetSum _ fun x hx => ?_
    refine Filter.Tendsto.div (tendsto_const_nhds.sub (tendsto_wt_zero x)) ?_ (hden_ne x hx)
    refine tendsto_finsetProd _ fun y _ => ?_
    exact Real.continuous_sin.continuousAt.tendsto.comp
      ((tendsto_theta_zero x).sub (tendsto_theta_zero y))
  have hval : -trigSum (theta m 0) (fun i => 1 - wt 0 i) (Y0 m j) =
      (∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * aSeq m i) / Cm m := by
    unfold trigSum
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    have hfilt : ∑ x ∈ Y0 m j,
        -((1 - wt 0 x) / ∏ y ∈ (Y0 m j).erase x, Real.sin (theta m 0 x - theta m 0 y)) =
        ∑ x ∈ (Y0 m j).filter (fun x => x.val % 4 = 0),
        -((1 - wt 0 x) / ∏ y ∈ (Y0 m j).erase x, Real.sin (theta m 0 x - theta m 0 y)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Y0 m j) (fun x => x.val % 4 = 0)]
      have h0 : ∑ x ∈ (Y0 m j).filter (fun x => ¬ x.val % 4 = 0),
          -((1 - wt 0 x) / ∏ y ∈ (Y0 m j).erase x, Real.sin (theta m 0 x - theta m 0 y)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Y0, Finset.mem_univ, true_and] at hx
        rcases hx.1 with ⟨h0, _⟩ | ⟨h1, _⟩ | hmax
        · exact (hx.2 h0).elim
        · simp [wt, h1]
        · have : x.val % 4 = 3 := by omega
          simp [wt, this]
      rw [h0, add_zero]
    rw [hfilt]
    refine Finset.sum_bij (fun x _ => x.val / 4) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Y0, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
      rcases hx.1 with ⟨_, hle⟩ | ⟨h1, _⟩ | hmax <;> omega
    · intro x1 hx1 x2 hx2 h
      simp only [Finset.mem_filter] at hx1 hx2
      ext; omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      refine ⟨⟨4 * i, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Y0, Finset.mem_univ, true_and]
      exact ⟨Or.inl ⟨by omega, by omega⟩, by omega⟩
    · intro x hx
      simp only [Finset.mem_filter, Y0, Finset.mem_univ, true_and] at hx
      have hx0 : x.val % 4 = 0 := hx.2
      have hxi : x.val / 4 < m := by have := x.isLt; omega
      have hwx : 1 - wt 0 x = 1 := by simp [wt, hx0]
      set emax : Fin (4 * m) := ⟨4 * m - 1, by omega⟩
      have hemax_mem : emax ∈ (Y0 m j).erase x := by
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro h; have := congrArg Fin.val h; dsimp [emax] at this; omega
        · simp [Y0, emax]
      have hprod_split : ∏ y ∈ (Y0 m j).erase x, Real.sin (theta m 0 x - theta m 0 y) =
          Real.sin (theta m 0 x - theta m 0 emax) *
          ∏ y ∈ ((Y0 m j).erase x).erase emax, Real.sin (theta m 0 x - theta m 0 y) :=
        (Finset.mul_prod_erase _ _ hemax_mem).symm
      have hsin_max : Real.sin (theta m 0 x - theta m 0 emax) =
          -Real.sin (((x.val / 4 : ℕ) + 1 / 2) * (Real.pi / m)) := by
        rw [theta_zero_sub_emax hm (by omega) rfl, Real.sin_sub_pi]
      have hprod_reg : ∏ y ∈ ((Y0 m j).erase x).erase emax, Real.sin (theta m 0 x - theta m 0 y) =
          (-1 : ℝ) ^ (x.val / 4) * Cm m := by
        unfold Cm
        rw [← prod_sin_reg hm hodd hxi]
        refine Finset.prod_bij (fun y _ => y.val / 4) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_erase, Y0, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hy ⊢
          rcases hy.2.2 with ⟨hy0, _⟩ | ⟨hy1, _⟩ | hymax
          · refine ⟨?_, by have := y.isLt; omega⟩
            intro h; apply hy.2.1; ext; omega
          · refine ⟨?_, by have := y.isLt; omega⟩
            intro h; rcases hx.1 with ⟨_, hxle⟩ | ⟨h1, _⟩ | hxmax <;> omega
          · exfalso; apply hy.1; ext; exact hymax
        · intro y1 hy1 y2 hy2 h
          simp only [Finset.mem_erase, Y0, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
          rcases hy1.2.2 with ⟨_, _⟩ | ⟨_, _⟩ | h1max
          · rcases hy2.2.2 with ⟨_, _⟩ | ⟨_, _⟩ | h2max
            · ext; omega
            · omega
            · exfalso; apply hy2.1; ext; exact h2max
          · rcases hy2.2.2 with ⟨_, _⟩ | ⟨_, _⟩ | h2max
            · omega
            · ext; omega
            · exfalso; apply hy2.1; ext; exact h2max
          · exfalso; apply hy1.1; ext; exact h1max
        · intro l hl
          simp only [Finset.mem_erase, Finset.mem_range] at hl
          refine ⟨⟨if l ≤ j then 4 * l else 4 * l + 1, by split_ifs <;> omega⟩, ?_, by
            dsimp; split_ifs <;> omega⟩
          simp only [Finset.mem_erase, Y0, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp [emax] at this; split_ifs at this <;> omega
          · intro h; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega
          · by_cases hlj : l ≤ j
            · simp only [hlj, ↓reduceIte]; left; omega
            · simp only [hlj, ↓reduceIte]; right; left; omega
        · intro y hy
          simp only [Finset.mem_erase, Y0, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [theta_zero_val x, theta_zero_val y]
          have hy2 : y.val % 4 < 2 := by
            rcases hy.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | hmax
            · omega
            · omega
            · exfalso; apply hy.1; ext; exact hmax
          simp [hx0, hy2]; congr 1; ring
      rw [hwx, hprod_split, hsin_max, hprod_reg, aSeq]
      have h1 : ((-1 : ℝ) ^ (x.val / 4)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      have hsne : Real.sin (((x.val / 4 : ℕ) + 1 / 2) * (Real.pi / m)) ≠ 0 :=
        sin_half_ne_zero hm hxi
      have hcne : Cm m ≠ 0 := (Cm_pos hm).ne'
      have hpne : (-1 : ℝ) ^ (x.val / 4) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hsne, hcne, hpne]
      rw [h1]
  rwa [hval] at hcont

lemma tendsto_Wset {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {j : ℕ} (hj1 : 1 ≤ j) :
    Filter.Tendsto (fun δ => circleS m δ (Wset m j)) (nhds 0)
      (nhds ((∑ i ∈ Finset.Ico j m, (-1 : ℝ) ^ i * aSeq m (i - 1)) / Cm m)) := by
  have hden_ne : ∀ x ∈ Wset m j,
      (∏ y ∈ (Wset m j).erase x, Real.sin (theta m 0 x - theta m 0 y)) ≠ 0 := by
    intro x hx
    refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
    have hxy : y ≠ x := Finset.ne_of_mem_erase hy
    have hy0 : y ∈ Wset m j := Finset.mem_of_mem_erase hy
    simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy0
    by_cases hx2e : x.val = 2
    · have hy2 : y.val % 4 < 2 := by
        rcases hy0 with hy2 | ⟨h0, _⟩ | ⟨h1, _⟩
        · exfalso; apply hxy; ext; omega
        · omega
        · omega
      rw [← neg_sub (theta m 0 y), Real.sin_neg]
      exact neg_ne_zero.mpr (sin_theta_zero_sub_ne_zero_of_e2 hm hy2 hx2e)
    · have hx2 : x.val % 4 < 2 := by rcases hx with h | ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
      by_cases hy2e : y.val = 2
      · exact sin_theta_zero_sub_ne_zero_of_e2 hm hx2 hy2e
      · have hy2 : y.val % 4 < 2 := by rcases hy0 with h | ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
        have hxq : x.val / 4 ≠ y.val / 4 := by
          intro hq
          rcases hx with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy0 with _ | ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · omega
          · omega
          · omega
          · apply hxy; ext; omega
          · omega
          · omega
          · omega
          · apply hxy; ext; omega
        exact sin_theta_zero_sub_ne_zero_of_lt2 hm hx2 hy2 hxq
  have hcont : Filter.Tendsto (fun δ => circleS m δ (Wset m j))
      (nhds 0) (nhds (circleS m 0 (Wset m j))) := by
    unfold circleS trigSum
    refine tendsto_finsetSum _ fun x hx => ?_
    refine Filter.Tendsto.div (tendsto_wt_zero x) ?_ (hden_ne x hx)
    refine tendsto_finsetProd _ fun y _ => ?_
    exact Real.continuous_sin.continuousAt.tendsto.comp
      ((tendsto_theta_zero x).sub (tendsto_theta_zero y))
  have hval : circleS m 0 (Wset m j) =
      (∑ i ∈ Finset.Ico j m, (-1 : ℝ) ^ i * aSeq m (i - 1)) / Cm m := by
    unfold circleS trigSum
    rw [Finset.sum_div]
    have hfilt : ∑ x ∈ Wset m j,
        wt 0 x / ∏ y ∈ (Wset m j).erase x, Real.sin (theta m 0 x - theta m 0 y) =
        ∑ x ∈ (Wset m j).filter (fun x => x.val % 4 = 1),
        wt 0 x / ∏ y ∈ (Wset m j).erase x, Real.sin (theta m 0 x - theta m 0 y) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Wset m j) (fun x => x.val % 4 = 1)]
      have h0 : ∑ x ∈ (Wset m j).filter (fun x => ¬ x.val % 4 = 1),
          wt 0 x / ∏ y ∈ (Wset m j).erase x, Real.sin (theta m 0 x - theta m 0 y) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_filter, Wset, Finset.mem_univ, true_and] at hx
        rcases hx.1 with hx2 | ⟨h0, _⟩ | ⟨h1, _⟩
        · have : x.val % 4 = 2 := by omega
          simp [wt, this]
        · simp [wt, h0]
        · exact (hx.2 h1).elim
      rw [h0, add_zero]
    rw [hfilt]
    refine Finset.sum_bij (fun x _ => x.val / 4) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Wset, Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
      rcases hx.1 with hx2 | ⟨h0, _⟩ | ⟨_, hge⟩
      · omega
      · omega
      · exact ⟨hge, by have := x.isLt; omega⟩
    · intro x1 hx1 x2 hx2 h
      simp only [Finset.mem_filter] at hx1 hx2; ext; omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      refine ⟨⟨4 * i + 1, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Wset, Finset.mem_univ, true_and]
      exact ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), by omega⟩
    · intro x hx
      simp only [Finset.mem_filter, Wset, Finset.mem_univ, true_and] at hx
      have hx1 : x.val % 4 = 1 := hx.2
      have hxi : x.val / 4 < m := by have := x.isLt; omega
      have hxge : j ≤ x.val / 4 := by
        rcases hx.1 with hx2 | ⟨h0, _⟩ | ⟨_, hge⟩ <;> omega
      have hwx : wt 0 x = 1 := by simp [wt, hx1]
      set e2 : Fin (4 * m) := ⟨2, by omega⟩
      have he2_mem : e2 ∈ (Wset m j).erase x := by
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro h; have := congrArg Fin.val h; dsimp [e2] at this; omega
        · simp [Wset, e2]
      have hprod_split : ∏ y ∈ (Wset m j).erase x, Real.sin (theta m 0 x - theta m 0 y) =
          Real.sin (theta m 0 x - theta m 0 e2) *
          ∏ y ∈ ((Wset m j).erase x).erase e2, Real.sin (theta m 0 x - theta m 0 y) :=
        (Finset.mul_prod_erase _ _ he2_mem).symm
      have hsin_e2 : Real.sin (theta m 0 x - theta m 0 e2) =
          Real.sin (((x.val / 4 - 1 : ℕ) + 1 / 2) * (Real.pi / m)) := by
        rw [theta_zero_sub_e2 (by omega) rfl]
        have hxq0 : x.val / 4 ≠ 0 := by omega
        simp only [hxq0, ↓reduceIte]
      have hprod_reg : ∏ y ∈ ((Wset m j).erase x).erase e2, Real.sin (theta m 0 x - theta m 0 y) =
          (-1 : ℝ) ^ (x.val / 4) * Cm m := by
        unfold Cm
        rw [← prod_sin_reg hm hodd hxi]
        refine Finset.prod_bij (fun y _ => y.val / 4) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_erase, Wset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hy ⊢
          rcases hy.2.2 with hy2 | ⟨hy0, hlt⟩ | ⟨hy1, hge⟩
          · exfalso; apply hy.1; ext; exact hy2
          · exact ⟨by omega, by have := y.isLt; omega⟩
          · refine ⟨?_, by have := y.isLt; omega⟩
            intro h; apply hy.2.1; ext; omega
        · intro y1 hy1 y2 hy2 h
          simp only [Finset.mem_erase, Wset, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
          rcases hy1.2.2 with h1 | ⟨_, _⟩ | ⟨_, _⟩
          · exfalso; apply hy1.1; ext; exact h1
          · rcases hy2.2.2 with h2 | ⟨_, _⟩ | ⟨_, _⟩
            · exfalso; apply hy2.1; ext; exact h2
            · ext; omega
            · omega
          · rcases hy2.2.2 with h2 | ⟨_, _⟩ | ⟨_, _⟩
            · exfalso; apply hy2.1; ext; exact h2
            · omega
            · ext; omega
        · intro l hl
          simp only [Finset.mem_erase, Finset.mem_range] at hl
          refine ⟨⟨if l < j then 4 * l else 4 * l + 1, by split_ifs <;> omega⟩, ?_, by
            dsimp; split_ifs <;> omega⟩
          simp only [Finset.mem_erase, Wset, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp [e2] at this; split_ifs at this <;> omega
          · intro h; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega
          · by_cases hlj : l < j
            · simp only [hlj, ↓reduceIte]; right; left; omega
            · simp only [hlj, ↓reduceIte]; right; right; omega
        · intro y hy
          simp only [Finset.mem_erase, Wset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [theta_zero_val x, theta_zero_val y]
          have hy2 : y.val % 4 < 2 := by
            rcases hy.2.2 with h2 | ⟨h0, _⟩ | ⟨h1, _⟩
            · exfalso; apply hy.1; ext; exact h2
            · omega
            · omega
          simp [hx1, hy2]; congr 1; ring
      rw [hwx, hprod_split, hsin_e2, hprod_reg, aSeq]
      have h1 : ((-1 : ℝ) ^ (x.val / 4)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      have hsne : Real.sin (((x.val / 4 - 1 : ℕ) + 1 / 2) * (Real.pi / m)) ≠ 0 :=
        sin_half_ne_zero hm (by omega)
      have hcne : Cm m ≠ 0 := (Cm_pos hm).ne'
      have hpne : (-1 : ℝ) ^ (x.val / 4) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hsne, hcne, hpne]
      rw [h1]
  rwa [hval] at hcont

lemma tendsto_Y1 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {j : ℕ} (hj1 : 1 ≤ j) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < circleS m δ (Y1 m j) := by
  set e0 : Fin (4 * m) := ⟨0, by omega⟩
  set e1 : Fin (4 * m) := ⟨1, by omega⟩
  have he0_mem : e0 ∈ Y1 m j := by simp [Y1, e0]
  have he1_mem : e1 ∈ Y1 m j := by simp [Y1, e1]
  have he01 : e0 ≠ e1 := by intro h; have := congrArg Fin.val h; simp [e0, e1] at this
  -- Multiply by sin(δ * π / m) > 0 on (0, 1/8)
  have hlim_pos : 0 < 1 / Cm m := div_pos one_pos (Cm_pos hm)
  have hsin_eq : ∀ δ : ℝ, theta m δ e1 - theta m δ e0 = δ * (Real.pi / m) := by
    intro δ; unfold theta; simp [e0, e1, offVal]; ring
  have hprod_e1_lim : Filter.Tendsto
      (fun δ => ∏ y ∈ ((Y1 m j).erase e1).erase e0, Real.sin (theta m δ e1 - theta m δ y))
      (nhds 0) (nhds (Cm m)) := by
    have hval : ∏ y ∈ ((Y1 m j).erase e1).erase e0, Real.sin (theta m 0 e1 - theta m 0 y) = Cm m := by
      have hreg := prod_sin_reg hm hodd (i := 0) (by omega)
      rw [pow_zero, one_mul] at hreg
      unfold Cm
      rw [← hreg]
      refine Finset.prod_bij (fun y _ => y.val / 4) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_erase, Y1, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hy ⊢
        rcases hy.2.2 with h0 | ⟨h1, hle⟩ | ⟨h0, hgt⟩
        · exfalso; apply hy.1; ext; exact h0
        · refine ⟨?_, by have := y.isLt; omega⟩
          intro hq0; apply hy.2.1; ext; dsimp [e1]; omega
        · exact ⟨by omega, by have := y.isLt; omega⟩
      · intro y1 hy1 y2 hy2 h
        simp only [Finset.mem_erase, Y1, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        rcases hy1.2.2 with h1 | ⟨_, _⟩ | ⟨_, _⟩
        · exfalso; apply hy1.1; ext; exact h1
        · rcases hy2.2.2 with h2 | ⟨_, _⟩ | ⟨_, _⟩
          · exfalso; apply hy2.1; ext; exact h2
          · ext; omega
          · omega
        · rcases hy2.2.2 with h2 | ⟨_, _⟩ | ⟨_, _⟩
          · exfalso; apply hy2.1; ext; exact h2
          · omega
          · ext; omega
      · intro l hl
        simp only [Finset.mem_erase, Finset.mem_range] at hl
        refine ⟨⟨if l ≤ j then 4 * l + 1 else 4 * l, by split_ifs <;> omega⟩, ?_, by
          dsimp; split_ifs <;> omega⟩
        simp only [Finset.mem_erase, Y1, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h; dsimp [e0] at this; split_ifs at this; omega
        · intro h; have := congrArg Fin.val h; dsimp [e1] at this; split_ifs at this <;> omega
        · by_cases hlj : l ≤ j
          · simp only [hlj, ↓reduceIte]; right; left; omega
          · simp only [hlj, ↓reduceIte]; right; right; omega
      · intro y hy
        simp only [Finset.mem_erase, Y1, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hy2 : y.val % 4 < 2 := by
          rcases hy.2.2 with h0 | ⟨h1, _⟩ | ⟨h0, _⟩ <;> omega
        congr 1
        rw [theta_zero_val e1, theta_zero_val y]
        simp [e1, hy2]; ring
    rw [← hval]
    refine tendsto_finsetProd _ fun y _ => ?_
    exact Real.continuous_sin.continuousAt.tendsto.comp
      ((tendsto_theta_zero e1).sub (tendsto_theta_zero y))
  have hden_rest_ne : ∀ x ∈ ((Y1 m j).erase e1).erase e0,
      (∏ y ∈ (Y1 m j).erase x, Real.sin (theta m 0 x - theta m 0 y)) ≠ 0 := by
    intro x hx
    simp only [Finset.mem_erase, Y1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hxq_pos : 0 < x.val / 4 := by
      rcases hx.2.2 with h0 | ⟨h1, _⟩ | ⟨h0, hgt⟩
      · exfalso; apply hx.1; ext; exact h0
      · by_contra hq0; apply hx.2.1; ext; dsimp [e1]; omega
      · omega
    have hx2 : x.val % 4 < 2 := by rcases hx.2.2 with h0 | ⟨h1, _⟩ | ⟨h0, _⟩ <;> omega
    refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
    have hxy : y ≠ x := Finset.ne_of_mem_erase hy
    have hyY : y ∈ Y1 m j := Finset.mem_of_mem_erase hy
    simp only [Y1, Finset.mem_filter, Finset.mem_univ, true_and] at hyY
    have hy2 : y.val % 4 < 2 := by rcases hyY with h0 | ⟨h1, _⟩ | ⟨h0, _⟩ <;> omega
    have hqne : x.val / 4 ≠ y.val / 4 := by
      intro hq
      rcases hx.2.2 with hx0 | ⟨hx1, hxle⟩ | ⟨hx0, hxgt⟩
      · exact hx.1 (by ext; exact hx0)
      · rcases hyY with hy0 | ⟨hy1, hyle⟩ | ⟨hy0, hygt⟩
        · omega
        · apply hxy; ext; omega
        · omega
      · rcases hyY with hy0 | ⟨hy1, hyle⟩ | ⟨hy0, hygt⟩
        · omega
        · omega
        · apply hxy; ext; omega
    exact sin_theta_zero_sub_ne_zero_of_lt2 hm hx2 hy2 hqne
  have hmain_lim : Filter.Tendsto
      (fun δ => Real.sin (δ * (Real.pi / m)) * circleS m δ (Y1 m j))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 / Cm m)) := by
    have hrew : (fun δ => Real.sin (δ * (Real.pi / m)) * circleS m δ (Y1 m j)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun δ => (1 / ∏ y ∈ ((Y1 m j).erase e1).erase e0, Real.sin (theta m δ e1 - theta m δ y)) +
          Real.sin (δ * (Real.pi / m)) *
            ∑ x ∈ ((Y1 m j).erase e1).erase e0,
              wt δ x / ∏ y ∈ (Y1 m j).erase x, Real.sin (theta m δ x - theta m δ y)) := by
      have hIoo : Set.Ioo (0 : ℝ) (1 / 8) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [hIoo] with δ ⟨hδ0, hδ1⟩
      unfold circleS trigSum
      rw [← Finset.add_sum_erase _ _ he1_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01, he0_mem⟩)]
      have hw0 : wt δ e0 = 0 := by simp [wt, e0]
      have hw1 : wt δ e1 = 1 := by simp [wt, e1]
      rw [hw0, zero_div, zero_add, hw1, mul_add]
      congr 1
      have hp1 : ∏ y ∈ (Y1 m j).erase e1, Real.sin (theta m δ e1 - theta m δ y) =
          Real.sin (δ * (Real.pi / m)) *
          ∏ y ∈ ((Y1 m j).erase e1).erase e0, Real.sin (theta m δ e1 - theta m δ y) := by
        rw [← hsin_eq δ]
        exact (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨he01, he0_mem⟩)).symm
      rw [hp1]
      have hspos : 0 < Real.sin (δ * (Real.pi / m)) := by
        have hD : 0 < Real.pi / m := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
        refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hδ0 hD) ?_
        have h1 : δ < (m : ℝ) := by
          have : (3 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        calc δ * (Real.pi / m) < (m : ℝ) * (Real.pi / m) := mul_lt_mul_of_pos_right h1 hD
          _ = Real.pi := mul_div_cancel₀ Real.pi (Nat.cast_ne_zero.mpr (by omega))
      rw [mul_one_div, div_mul_eq_div_div, div_self hspos.ne']
    refine Filter.Tendsto.congr' hrew.symm ?_
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have ht1 : Filter.Tendsto
        (fun δ => 1 / ∏ y ∈ ((Y1 m j).erase e1).erase e0, Real.sin (theta m δ e1 - theta m δ y))
        (nhds 0) (nhds (1 / Cm m)) :=
      tendsto_const_nhds.div hprod_e1_lim (Cm_pos hm).ne'
    have ht_sin : Filter.Tendsto (fun δ : ℝ => Real.sin (δ * (Real.pi / m))) (nhds 0) (nhds 0) := by
      have hid : Filter.Tendsto (fun δ : ℝ => δ) (nhds 0) (nhds 0) := Filter.tendsto_id
      have hcomp := Real.continuous_sin.continuousAt.tendsto.comp
        (hid.mul (tendsto_const_nhds (x := Real.pi / m)))
      simpa [Function.comp_def] using hcomp
    have ht_sum : Filter.Tendsto
        (fun δ => ∑ x ∈ ((Y1 m j).erase e1).erase e0,
          wt δ x / ∏ y ∈ (Y1 m j).erase x, Real.sin (theta m δ x - theta m δ y))
        (nhds 0)
        (nhds (∑ x ∈ ((Y1 m j).erase e1).erase e0,
          wt 0 x / ∏ y ∈ (Y1 m j).erase x, Real.sin (theta m 0 x - theta m 0 y))) := by
      refine tendsto_finsetSum _ fun x hx => ?_
      refine Filter.Tendsto.div (tendsto_wt_zero x) ?_ (hden_rest_ne x hx)
      refine tendsto_finsetProd _ fun y _ => ?_
      exact Real.continuous_sin.continuousAt.tendsto.comp
        ((tendsto_theta_zero x).sub (tendsto_theta_zero y))
    have ht2 := ht_sin.mul ht_sum
    rw [zero_mul] at ht2
    simpa using ht1.add ht2
  have hIoo : Set.Ioo (0 : ℝ) (1 / 8) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hmain_lim.eventually (lt_mem_nhds hlim_pos), hIoo] with δ hprod ⟨hδ0, hδ1⟩
  have hspos : 0 < Real.sin (δ * (Real.pi / m)) := by
    have hD : 0 < Real.pi / m := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos hδ0 hD) ?_
    have h1 : δ < (m : ℝ) := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc δ * (Real.pi / m) < (m : ℝ) * (Real.pi / m) := mul_lt_mul_of_pos_right h1 hD
      _ = Real.pi := mul_div_cancel₀ Real.pi (Nat.cast_ne_zero.mpr (by omega))
  exact (mul_pos_iff_of_pos_left hspos).mp hprod

lemma exists_good_delta {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧
      (∀ j ∈ Finset.Icc 1 (m - 2), 0 < circleS m δ (Y0 m j)) ∧
      (∀ j ∈ Finset.Icc 1 (m - 2), 0 < circleS m δ (Y1 m j)) ∧
      circleS m δ (Wset m 1) < 0 ∧
      (∀ j ∈ Finset.Icc 2 (m - 2), 0 < circleS m δ (Wset m j)) := by
  have h0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ∈ Set.Ioo (0 : ℝ) (1 / 8) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hY0 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ j ∈ Finset.Icc 1 (m - 2), 0 < circleS m δ (Y0 m j) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    exact tendsto_Y0 hm hodd (Finset.mem_Icc.mp hj).2
  have hY1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ j ∈ Finset.Icc 1 (m - 2), 0 < circleS m δ (Y1 m j) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    exact tendsto_Y1 hm hodd (Finset.mem_Icc.mp hj).1
  have hW1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), circleS m δ (Wset m 1) < 0 := by
    have hlim := (tendsto_Wset hm hodd (j := 1) (le_refl _)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hneg : (∑ i ∈ Finset.Ico 1 m, (-1 : ℝ) ^ i * aSeq m (i - 1)) / Cm m < 0 :=
      div_neg_of_neg_of_pos (aSeq_sum_k3_W1_neg hm) (Cm_pos hm)
    exact hlim.eventually (gt_mem_nhds hneg)
  have hWj : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ j ∈ Finset.Icc 2 (m - 2), 0 < circleS m δ (Wset m j) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hlim := (tendsto_Wset hm hodd (j := j) (by omega)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hpos : 0 < (∑ i ∈ Finset.Ico j m, (-1 : ℝ) ^ i * aSeq m (i - 1)) / Cm m :=
      div_pos (aSeq_sum_k3_pos hm hodd hj'.1 hj'.2) (Cm_pos hm)
    exact hlim.eventually (lt_mem_nhds hpos)
  have hall := h0.and (hY0.and (hY1.and (hW1.and hWj)))
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨δ, ⟨hδ0, hδ1⟩, h1, h2, h3, h4⟩ := hall.exists
  exact ⟨δ, hδ0, hδ1, h1, h2, h3, h4⟩

/-! ### Section 5: Refutation of k = 0, 1, 3 and main theorem -/

def ZL (m t : ℕ) : Finset (Fin (4 * m)) :=
  Finset.univ.filter fun x =>
    x.val = 0 ∨ x.val = 4 * m - 1 ∨ (x.val % 4 = 1 ∧ x.val / 4 ≠ t ∧ x.val / 4 ≠ t + 1)

def ZR (m j : ℕ) : Finset (Fin (4 * m)) :=
  Finset.univ.filter fun x =>
    (x.val % 4 = 0 ∧ x.val / 4 < j) ∨ (x.val % 4 = 1 ∧ j < x.val / 4) ∨ x.val = 4 * m - 1

def Z1 (m j : ℕ) : Finset (Fin (4 * m)) :=
  Finset.univ.filter fun x =>
    x.val = 0 ∨ (x.val % 4 = 1 ∧ x.val / 4 < j - 1) ∨ (x.val % 4 = 0 ∧ j ≤ x.val / 4)

def Z3 (m j : ℕ) : Finset (Fin (4 * m)) :=
  Finset.univ.filter fun x =>
    x.val = 2 ∨ (x.val % 4 = 0 ∧ x.val / 4 < j) ∨ (x.val % 4 = 1 ∧ j < x.val / 4)

lemma refute_k0 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8)
    (hY0 : ∀ j ∈ Finset.Icc 1 (m - 2), 0 < circleS m δ (Y0 m j)) :
    ¬ ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) 0 := by
  rintro ⟨t, ht, hres, hfA, hfB⟩
  have hflips := flip_signs hm hodd hδ0 hδ1
  dsimp only at hflips
  set e0 : Fin (4 * m) := ⟨0, by omega⟩
  set emax : Fin (4 * m) := ⟨4 * m - 1, by omega⟩
  have he0B : e0 ∉ Bset m := by simp [Bset, e0]
  have hemaxB : emax ∉ Bset m := by simp [Bset, emax]; omega
  have hemaxA : emax ∉ Aset m := by simp [Aset, emax]; omega
  have hB_emax : ∀ b ∈ Bset m,
      t (insert 0 ((insert emax ((Bset m).erase b)).map (0 : Fin (4 * m + 1)).succAboveEmb)) = false := by
    intro b hb
    have hsb := hres (insert emax (Bset m))
      (by rw [Finset.card_insert_of_notMem hemaxB, Bset_card]) hflips.2.1.ne
    have hf := fliple_forced ht hfB (by rw [Bset_card]; omega) hb hemaxB hsb
    have hlt : b < emax := by rw [Fin.lt_def]; have := b.isLt; have := (Finset.mem_filter.mp hb).2; dsimp [emax]; omega
    have hkle : (0 : Fin (4 * m + 1)) ≤ emax.castSucc := Fin.zero_le _
    have hdec : decide (0 < circleS m δ (insert emax (Bset m))) = false :=
      decide_eq_false (not_lt.mpr hflips.2.1.le)
    simpa [hlt, hkle, hdec] using hf
  have hB_e0 : t (insert 0 ((insert e0 ((Bset m).erase ⟨4 * (m - 1) + 1, by omega⟩)).map
      (0 : Fin (4 * m + 1)).succAboveEmb)) = false := by
    have hb : (⟨4 * (m - 1) + 1, by omega⟩ : Fin (4 * m)) ∈ Bset m := by simp [Bset]
    have hsb := hres (insert e0 (Bset m))
      (by rw [Finset.card_insert_of_notMem he0B, Bset_card]) hflips.1.ne'
    have hf := fliple_forced ht hfB (by rw [Bset_card]; omega) hb he0B hsb
    have hnlt : ¬ (⟨4 * (m - 1) + 1, by omega⟩ : Fin (4 * m)) < e0 := by
      rw [Fin.lt_def]; dsimp [e0]; omega
    have hkle : (0 : Fin (4 * m + 1)) ≤ e0.castSucc := Fin.zero_le _
    have hdec : decide (0 < circleS m δ (insert e0 (Bset m))) = true := decide_eq_true hflips.1
    simpa [hnlt, hkle, hdec] using hf
  -- Left chain: u (ZL m (m - 2 - d)) = false for all d ≤ m - 2
  have hZL : ∀ d : ℕ, d ≤ m - 2 →
      t (insert 0 ((ZL m (m - 2 - d)).map (0 : Fin (4 * m + 1)).succAboveEmb)) = false := by
    intro d
    induction d with
    | zero =>
      intro _
      set Yb : Finset (Fin (4 * m)) :=
        insert e0 (insert emax ((Bset m).erase ⟨4 * (m - 1) + 1, by omega⟩))
      have hb_mem : (⟨4 * (m - 1) + 1, by omega⟩ : Fin (4 * m)) ∈ Bset m := by simp [Bset]
      have hYb_card : Yb.card = m + 1 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_erase_of_mem hb_mem, Bset_card]
        · omega
        · simp [Bset, emax]; omega
        · simp only [Finset.mem_insert, Finset.mem_erase, Bset, Finset.mem_filter,
            Finset.mem_univ, true_and, not_or]
          exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e0, emax] at this; omega,
            by intro h; dsimp [e0] at h; omega⟩
      have he0_Y : e0 ∈ Yb := Finset.mem_insert_self _ _
      have hemax_Y : emax ∈ Yb := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hmid_Y : (⟨4 * (m - 2) + 1, by omega⟩ : Fin (4 * m)) ∈ Yb := by
        simp only [Yb, Finset.mem_insert, Finset.mem_erase, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        right; right
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
      have her0 : Yb.erase e0 = insert emax ((Bset m).erase ⟨4 * (m - 1) + 1, by omega⟩) := by
        rw [Finset.erase_insert]
        simp only [Finset.mem_insert, Finset.mem_erase, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e0, emax] at this; omega,
          by intro h; dsimp [e0] at h; omega⟩
      have hermax : Yb.erase emax = insert e0 ((Bset m).erase ⟨4 * (m - 1) + 1, by omega⟩) := by
        ext x; simp only [Yb, Finset.mem_erase, Finset.mem_insert, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxm, rfl | rfl | h⟩
          · exact Or.inl rfl
          · exact (hxm rfl).elim
          · exact Or.inr h
        · rintro (rfl | ⟨hne, hm1⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e0, emax] at this; omega, Or.inl rfl⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [emax] at this; omega, Or.inr (Or.inr ⟨hne, hm1⟩)⟩
      have hermid : Yb.erase ⟨4 * (m - 2) + 1, by omega⟩ = ZL m (m - 2 - 0) := by
        ext x; simp only [Yb, ZL, Finset.mem_erase, Finset.mem_insert, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, rfl | rfl | ⟨h2, hm1⟩⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · right; right; refine ⟨hm1, ?_, ?_⟩
            · intro h; apply h1; ext; dsimp; omega
            · intro h; apply h2; ext; dsimp; omega
        · rintro (hx0 | hxm | ⟨hm1, h1, h2⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl (by ext; exact hx0)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl (by ext; exact hxm))⟩
          · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              Or.inr (Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hm1⟩)⟩
      have hprop := prop_u_between_u (k := 0) (v := false) ht hYb_card he0_Y hmid_Y hemax_Y
        (by rw [Fin.lt_def]; dsimp [e0]; omega)
        (by rw [Fin.lt_def]; dsimp [emax]; omega)
        (by rw [her0]; exact hB_emax _ hb_mem)
        (by rw [hermax]; exact hB_e0)
      rwa [hermid] at hprop
    | succ d ih =>
      intro hd
      set s := m - 2 - (d + 1)
      have hs : s + 1 = m - 2 - d := by omega
      set Yt : Finset (Fin (4 * m)) :=
        insert e0 (insert emax ((Bset m).erase ⟨4 * (s + 1) + 1, by omega⟩))
      have hb_mem : (⟨4 * (s + 1) + 1, by omega⟩ : Fin (4 * m)) ∈ Bset m := by simp [Bset]
      have hYt_card : Yt.card = m + 1 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_erase_of_mem hb_mem, Bset_card]
        · omega
        · simp [Bset, emax]; omega
        · simp only [Finset.mem_insert, Finset.mem_erase, Bset, Finset.mem_filter,
            Finset.mem_univ, true_and, not_or]
          exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e0, emax] at this; omega,
            by intro h; dsimp [e0] at h; omega⟩
      have he0_Y : e0 ∈ Yt := Finset.mem_insert_self _ _
      have ha_Y : (⟨4 * s + 1, by omega⟩ : Fin (4 * m)) ∈ Yt := by
        simp only [Yt, Finset.mem_insert, Finset.mem_erase, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        right; right; exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
      have hc_Y : (⟨4 * (s + 2) + 1, by omega⟩ : Fin (4 * m)) ∈ Yt := by
        simp only [Yt, Finset.mem_insert, Finset.mem_erase, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        right; right; exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
      have her0 : Yt.erase e0 = insert emax ((Bset m).erase ⟨4 * (s + 1) + 1, by omega⟩) := by
        rw [Finset.erase_insert]
        simp only [Finset.mem_insert, Finset.mem_erase, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e0, emax] at this; omega,
          by intro h; dsimp [e0] at h; omega⟩
      have herc : Yt.erase ⟨4 * (s + 2) + 1, by omega⟩ = ZL m (m - 2 - d) := by
        ext x; simp only [Yt, ZL, Finset.mem_erase, Finset.mem_insert, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, rfl | rfl | ⟨h2, hm1⟩⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · right; right; refine ⟨hm1, ?_, ?_⟩
            · intro h; apply h2; ext; dsimp; omega
            · intro h; apply h1; ext; dsimp; omega
        · rintro (hx0 | hxm | ⟨hm1, h1, h2⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl (by ext; exact hx0)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl (by ext; exact hxm))⟩
          · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              Or.inr (Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hm1⟩)⟩
      have hera : Yt.erase ⟨4 * s + 1, by omega⟩ = ZL m s := by
        ext x; simp only [Yt, ZL, Finset.mem_erase, Finset.mem_insert, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, rfl | rfl | ⟨h2, hm1⟩⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · right; right; refine ⟨hm1, ?_, ?_⟩
            · intro h; apply h1; ext; dsimp; omega
            · intro h; apply h2; ext; dsimp; omega
        · rintro (hx0 | hxm | ⟨hm1, h1, h2⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl (by ext; exact hx0)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl (by ext; exact hxm))⟩
          · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              Or.inr (Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hm1⟩)⟩
      have hprop := prop_u_between_u (k := 0) (v := false) ht hYt_card he0_Y ha_Y hc_Y
        (by rw [Fin.lt_def]; dsimp [e0]; omega)
        (by rw [Fin.lt_def]; dsimp; omega)
        (by rw [her0]; exact hB_emax _ hb_mem)
        (by rw [herc]; exact ih (by omega))
      rwa [hera] at hprop
  have hZL0 : t (insert 0 ((ZL m 0).map (0 : Fin (4 * m + 1)).succAboveEmb)) = false := by
    have := hZL (m - 2) (le_refl _); simpa using this
  -- Right chain: u (ZR m (m - 1 - d)) = true for all d ≤ m - 3
  have hZR : ∀ d : ℕ, d ≤ m - 3 →
      t (insert 0 ((ZR m (m - 1 - d)).map (0 : Fin (4 * m + 1)).succAboveEmb)) = true := by
    intro d
    induction d with
    | zero =>
      intro _
      have ha_mem : (⟨4 * (m - 1), by omega⟩ : Fin (4 * m)) ∈ Aset m := by simp [Aset]
      have hsa := hres (insert emax (Aset m))
        (by rw [Finset.card_insert_of_notMem hemaxA, Aset_card]) hflips.2.2.1.ne'
      have hf := fliple_forced ht hfA (by rw [Aset_card]; omega) ha_mem hemaxA hsa
      have hlt : (⟨4 * (m - 1), by omega⟩ : Fin (4 * m)) < emax := by
        rw [Fin.lt_def]; dsimp [emax]; omega
      have hkle : (0 : Fin (4 * m + 1)) ≤ emax.castSucc := Fin.zero_le _
      have hdec : decide (0 < circleS m δ (insert emax (Aset m))) = true :=
        decide_eq_true hflips.2.2.1
      have hset : insert emax ((Aset m).erase ⟨4 * (m - 1), by omega⟩) = ZR m (m - 1 - 0) := by
        ext x; simp only [ZR, Finset.mem_insert, Finset.mem_erase, Aset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨hne, hm0⟩)
          · exact Or.inr (Or.inr rfl)
          · left; refine ⟨hm0, ?_⟩
            have := x.isLt
            by_contra hge; apply hne; ext; dsimp; omega
        · rintro (⟨hm0, hlt'⟩ | ⟨_, hgt⟩ | hxm)
          · right; exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hm0⟩
          · have := x.isLt; omega
          · left; ext; exact hxm
      rw [hset] at hf
      simpa [hlt, hkle, hdec] using hf
    | succ d ih =>
      intro hd
      set j := m - 1 - (d + 1)
      have hj1 : j ∈ Finset.Icc 1 (m - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsj : t ((Y0 m j).map (0 : Fin (4 * m + 1)).succAboveEmb) = true := by
        rw [hres _ (Y0_card hm j) (hY0 j hj1).ne']
        exact decide_eq_true (hY0 j hj1)
      have hb_Y : (⟨4 * j, by omega⟩ : Fin (4 * m)) ∈ Y0 m j := by
        simp only [Y0, Finset.mem_filter, Finset.mem_univ, true_and]; left; omega
      have hc_Y : (⟨4 * (j + 1) + 1, by omega⟩ : Fin (4 * m)) ∈ Y0 m j := by
        simp only [Y0, Finset.mem_filter, Finset.mem_univ, true_and]; right; left; omega
      have herc : (Y0 m j).erase ⟨4 * (j + 1) + 1, by omega⟩ = ZR m (m - 1 - d) := by
        ext x; simp only [Y0, ZR, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, ⟨hm0, hle⟩ | ⟨hm1, hgt⟩ | hxm⟩
          · left; exact ⟨hm0, by omega⟩
          · right; left; refine ⟨hm1, ?_⟩
            by_contra hle'; apply hne; ext; dsimp; omega
          · exact Or.inr (Or.inr hxm)
        · rintro (⟨hm0, hlt'⟩ | ⟨hm1, hgt⟩ | hxm)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl ⟨hm0, by omega⟩⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm1, by omega⟩)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr hxm)⟩
      have herb : (Y0 m j).erase ⟨4 * j, by omega⟩ = ZR m j := by
        ext x; simp only [Y0, ZR, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, ⟨hm0, hle⟩ | ⟨hm1, hgt⟩ | hxm⟩
          · left; refine ⟨hm0, ?_⟩
            by_contra hge; apply hne; ext; dsimp; omega
          · exact Or.inr (Or.inl ⟨hm1, hgt⟩)
          · exact Or.inr (Or.inr hxm)
        · rintro (⟨hm0, hlt'⟩ | ⟨hm1, hgt⟩ | hxm)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl ⟨hm0, by omega⟩⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm1, hgt⟩)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr hxm)⟩
      have hprop := prop_u_left_s ht (Y0_card hm j) hb_Y hc_Y (Fin.zero_le _)
        (by rw [Fin.lt_def]; dsimp; omega) hsj (by rw [herc]; exact ih (by omega))
      rwa [herb] at hprop
  have hZR2 : t (insert 0 ((ZR m 2).map (0 : Fin (4 * m + 1)).succAboveEmb)) = true := by
    have := hZR (m - 3) (le_refl _)
    have heq : m - 1 - (m - 3) = 2 := by omega
    rwa [heq] at this
  -- Final conflict on Y0 m 1
  have h1_mem : 1 ∈ Finset.Icc 1 (m - 2) := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
  have hs1 : t ((Y0 m 1).map (0 : Fin (4 * m + 1)).succAboveEmb) = true := by
    rw [hres _ (Y0_card hm 1) (hY0 1 h1_mem).ne']
    exact decide_eq_true (hY0 1 h1_mem)
  have h4_Y : (⟨4, by omega⟩ : Fin (4 * m)) ∈ Y0 m 1 := by simp [Y0]
  have h9_Y : (⟨9, by omega⟩ : Fin (4 * m)) ∈ Y0 m 1 := by simp [Y0]
  have her4 : (Y0 m 1).erase ⟨4, by omega⟩ = ZL m 0 := by
    ext x; simp only [Y0, ZL, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, ⟨hm0, hle⟩ | ⟨hm1, hgt⟩ | hxm⟩
      · left; by_contra h0; apply hne; ext; dsimp; omega
      · exact Or.inr (Or.inr ⟨hm1, by omega, by omega⟩)
      · exact Or.inr (Or.inl hxm)
    · rintro (hx0 | hxm | ⟨hm1, h0, h1⟩)
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr hxm)⟩
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm1, by omega⟩)⟩
  have her9 : (Y0 m 1).erase ⟨9, by omega⟩ = ZR m 2 := by
    ext x; simp only [Y0, ZR, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, ⟨hm0, hle⟩ | ⟨hm1, hgt⟩ | hxm⟩
      · exact Or.inl ⟨hm0, by omega⟩
      · right; left; refine ⟨hm1, ?_⟩
        by_contra hle'; apply hne; ext; dsimp; omega
      · exact Or.inr (Or.inr hxm)
    · rintro (⟨hm0, hlt'⟩ | ⟨hm1, hgt⟩ | hxm)
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl ⟨hm0, by omega⟩⟩
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm1, by omega⟩)⟩
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr hxm)⟩
  exact conflict_s_u_u ht (Y0_card hm 1) h4_Y h9_Y (Fin.zero_le _)
    (by rw [Fin.lt_def]; dsimp; omega) hs1 (by rw [her4]; exact hZL0) (by rw [her9]; exact hZR2)

lemma refute_k1 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8)
    (hY1 : ∀ j ∈ Finset.Icc 1 (m - 2), 0 < circleS m δ (Y1 m j)) :
    ¬ ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) ⟨1, by omega⟩ := by
  rintro ⟨t, ht, hres, hfA, hfB⟩
  have hflips := flip_signs hm hodd hδ0 hδ1
  dsimp only at hflips
  set k1 : Fin (4 * m + 1) := ⟨1, by omega⟩
  set e0 : Fin (4 * m) := ⟨0, by omega⟩
  set e5 : Fin (4 * m) := ⟨5, by omega⟩
  have he0B : e0 ∉ Bset m := by simp [Bset, e0]
  have he5A : e5 ∉ Aset m := by simp [Aset, e5]
  -- Right chain: u (Z1 m (m - d)) = true for all d ≤ m - 3
  have hZ1 : ∀ d : ℕ, d ≤ m - 3 →
      t (insert k1 ((Z1 m (m - d)).map k1.succAboveEmb)) = true := by
    intro d
    induction d with
    | zero =>
      intro _
      have hb : (⟨4 * (m - 1) + 1, by omega⟩ : Fin (4 * m)) ∈ Bset m := by simp [Bset]
      have hsb := hres (insert e0 (Bset m))
        (by rw [Finset.card_insert_of_notMem he0B, Bset_card]) hflips.1.ne'
      have hf := fliple_forced ht hfB (by rw [Bset_card]; omega) hb he0B hsb
      have hnlt : ¬ (⟨4 * (m - 1) + 1, by omega⟩ : Fin (4 * m)) < e0 := by
        rw [Fin.lt_def]; dsimp [e0]; omega
      have hnkle : ¬ k1 ≤ e0.castSucc := by rw [Fin.le_def]; simp [k1, e0]
      have hdec : decide (0 < circleS m δ (insert e0 (Bset m))) = true := decide_eq_true hflips.1
      have hset : insert e0 ((Bset m).erase ⟨4 * (m - 1) + 1, by omega⟩) = Z1 m (m - 0) := by
        ext x; simp only [Z1, Finset.mem_insert, Finset.mem_erase, Bset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨hne, hm1⟩)
          · exact Or.inl rfl
          · right; left; refine ⟨hm1, ?_⟩
            have := x.isLt; by_contra hge; apply hne; ext; dsimp; omega
        · rintro (hx0 | ⟨hm1, hlt⟩ | ⟨_, hge⟩)
          · left; ext; exact hx0
          · right; exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hm1⟩
          · have := x.isLt; omega
      rw [hset] at hf
      simpa [hnlt, hnkle, hdec] using hf
    | succ d ih =>
      intro hd
      set j := m - 2 - d
      have hj_mem : j ∈ Finset.Icc 1 (m - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsj : t ((Y1 m j).map k1.succAboveEmb) = true := by
        rw [hres _ (Y1_card hm j) (hY1 j hj_mem).ne']
        exact decide_eq_true (hY1 j hj_mem)
      have hb_Y : (⟨4 * j + 1, by omega⟩ : Fin (4 * m)) ∈ Y1 m j := by
        simp only [Y1, Finset.mem_filter, Finset.mem_univ, true_and]; right; left; omega
      have hc_Y : (⟨4 * (j + 1), by omega⟩ : Fin (4 * m)) ∈ Y1 m j := by
        simp only [Y1, Finset.mem_filter, Finset.mem_univ, true_and]; right; right; omega
      have herc : (Y1 m j).erase ⟨4 * (j + 1), by omega⟩ = Z1 m (m - d) := by
        ext x; simp only [Y1, Z1, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hx0 | ⟨hm1, hle⟩ | ⟨hm0, hgt⟩⟩
          · exact Or.inl hx0
          · exact Or.inr (Or.inl ⟨hm1, by omega⟩)
          · right; right; refine ⟨hm0, ?_⟩
            by_contra hlt; apply hne; ext; dsimp; omega
        · rintro (hx0 | ⟨hm1, hlt⟩ | ⟨hm0, hge⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl hx0⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm1, by omega⟩)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr ⟨hm0, by omega⟩)⟩
      have herb : (Y1 m j).erase ⟨4 * j + 1, by omega⟩ = Z1 m (m - (d + 1)) := by
        ext x; simp only [Y1, Z1, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hx0 | ⟨hm1, hle⟩ | ⟨hm0, hgt⟩⟩
          · exact Or.inl hx0
          · right; left; refine ⟨hm1, ?_⟩
            by_contra hge; apply hne; ext; dsimp; omega
          · exact Or.inr (Or.inr ⟨hm0, by omega⟩)
        · rintro (hx0 | ⟨hm1, hlt⟩ | ⟨hm0, hge⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl hx0⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm1, by omega⟩)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr ⟨hm0, by omega⟩)⟩
      have hprop := prop_u_left_s ht (Y1_card hm j) hb_Y hc_Y
        (by rw [Fin.le_def]; simp [k1]) (by rw [Fin.lt_def]; dsimp; omega)
        hsj (by rw [herc]; exact ih (by omega))
      rwa [herb] at hprop
  have hZ1_3 : t (insert k1 ((Z1 m 3).map k1.succAboveEmb)) = true := by
    have := hZ1 (m - 3) (le_refl _)
    have heq : m - (m - 3) = 3 := by omega
    rwa [heq] at this
  -- From A + 5 del 4: u(insert 5 (A \ {4})) = false
  have hA5 : t (insert k1 ((insert e5 ((Aset m).erase ⟨4, by omega⟩)).map k1.succAboveEmb)) = false := by
    have ha4 : (⟨4, by omega⟩ : Fin (4 * m)) ∈ Aset m := by simp [Aset]
    have hsa := hres (insert e5 (Aset m))
      (by rw [Finset.card_insert_of_notMem he5A, Aset_card]) hflips.2.2.2.1.ne
    have hf := fliple_forced ht hfA (by rw [Aset_card]; omega) ha4 he5A hsa
    have hlt : (⟨4, by omega⟩ : Fin (4 * m)) < e5 := by rw [Fin.lt_def]; dsimp [e5]; omega
    have hkle : k1 ≤ e5.castSucc := by rw [Fin.le_def]; simp [k1, e5]
    have hdec : decide (0 < circleS m δ (insert e5 (Aset m))) = false :=
      decide_eq_false (not_lt.mpr hflips.2.2.2.1.le)
    simpa [hlt, hkle, hdec] using hf
  -- Final conflict on Y1 m 1
  have h1_mem : 1 ∈ Finset.Icc 1 (m - 2) := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
  have hs1 : t ((Y1 m 1).map k1.succAboveEmb) = true := by
    rw [hres _ (Y1_card hm 1) (hY1 1 h1_mem).ne']
    exact decide_eq_true (hY1 1 h1_mem)
  have h1_Y : (⟨1, by omega⟩ : Fin (4 * m)) ∈ Y1 m 1 := by simp [Y1]
  have h8_Y : (⟨8, by omega⟩ : Fin (4 * m)) ∈ Y1 m 1 := by simp [Y1]
  have her1 : (Y1 m 1).erase ⟨1, by omega⟩ = insert e5 ((Aset m).erase ⟨4, by omega⟩) := by
    ext x; simp only [Y1, Finset.mem_erase, Finset.mem_insert, Aset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hx0 | ⟨hm1, hle⟩ | ⟨hm0, hgt⟩⟩
      · right; exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
      · left; ext; dsimp [e5]; by_contra h5; apply hne; ext; dsimp; omega
      · right; exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hm0⟩
    · rintro (rfl | ⟨hne, hm0⟩)
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e5] at this; omega,
          Or.inr (Or.inl ⟨by simp [e5], by simp [e5]⟩)⟩
      · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
        by_cases hx0 : x.val = 0
        · exact Or.inl hx0
        · right; right; refine ⟨hm0, ?_⟩
          have hne4 : x.val ≠ 4 := fun h => hne (by ext; exact h)
          omega
  have her8 : (Y1 m 1).erase ⟨8, by omega⟩ = Z1 m 3 := by
    ext x; simp only [Y1, Z1, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hx0 | ⟨hm1, hle⟩ | ⟨hm0, hgt⟩⟩
      · exact Or.inl hx0
      · exact Or.inr (Or.inl ⟨hm1, by omega⟩)
      · right; right; refine ⟨hm0, ?_⟩
        by_contra hlt; apply hne; ext; dsimp; omega
    · rintro (hx0 | ⟨hm1, hlt⟩ | ⟨hm0, hge⟩)
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl hx0⟩
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm1, by omega⟩)⟩
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr ⟨hm0, by omega⟩)⟩
  exact conflict_s_u_u ht (Y1_card hm 1) h1_Y h8_Y
    (by rw [Fin.le_def]; simp [k1]) (by rw [Fin.lt_def]; dsimp; omega)
    hs1 (by rw [her1]; exact hA5) (by rw [her8]; exact hZ1_3)

lemma refute_k3 {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 8)
    (hW1 : circleS m δ (Wset m 1) < 0)
    (hWj : ∀ j ∈ Finset.Icc 2 (m - 2), 0 < circleS m δ (Wset m j)) :
    ¬ ExtendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) ⟨3, by omega⟩ := by
  rintro ⟨t, ht, hres, hfA, hfB⟩
  have hflips := flip_signs hm hodd hδ0 hδ1
  dsimp only at hflips
  set k3 : Fin (4 * m + 1) := ⟨3, by omega⟩
  set e2 : Fin (4 * m) := ⟨2, by omega⟩
  set eBmax : Fin (4 * m) := ⟨4 * m - 3, by omega⟩
  have he2B : e2 ∉ Bset m := by simp [Bset, e2]
  have he2A : e2 ∉ Aset m := by simp [Aset, e2]
  have heBmaxA : eBmax ∉ Aset m := by simp [Aset, eBmax]; omega
  -- From B + 2 del 1: u(insert 2 (B \ {1})) = true
  have hB2 : t (insert k3 ((insert e2 ((Bset m).erase ⟨1, by omega⟩)).map k3.succAboveEmb)) = true := by
    have hb1 : (⟨1, by omega⟩ : Fin (4 * m)) ∈ Bset m := by simp [Bset]
    have hsb := hres (insert e2 (Bset m))
      (by rw [Finset.card_insert_of_notMem he2B, Bset_card]) hflips.2.2.2.2.1.ne
    have hf := fliple_forced ht hfB (by rw [Bset_card]; omega) hb1 he2B hsb
    have hlt : (⟨1, by omega⟩ : Fin (4 * m)) < e2 := by rw [Fin.lt_def]; dsimp [e2]; omega
    have hnkle : ¬ k3 ≤ e2.castSucc := by rw [Fin.le_def]; simp [k3, e2]
    have hdec : decide (0 < circleS m δ (insert e2 (Bset m))) = false :=
      decide_eq_false (not_lt.mpr hflips.2.2.2.2.1.le)
    simpa [hlt, hnkle, hdec] using hf
  -- Base W_base -> u(Z3 m (m - 2)) = true, then downward induction to u(Z3 m 1) = true
  have hZ3 : ∀ d : ℕ, d ≤ m - 3 →
      t (insert k3 ((Z3 m (m - 2 - d)).map k3.succAboveEmb)) = true := by
    intro d
    induction d with
    | zero =>
      intro _
      have ha_last : (⟨4 * (m - 1), by omega⟩ : Fin (4 * m)) ∈ Aset m := by simp [Aset]
      have hA_Bmax : t (insert k3 ((insert eBmax ((Aset m).erase ⟨4 * (m - 1), by omega⟩)).map
          k3.succAboveEmb)) = true := by
        have hsa := hres (insert eBmax (Aset m))
          (by rw [Finset.card_insert_of_notMem heBmaxA, Aset_card]) hflips.2.2.2.2.2.1.ne'
        have hf := fliple_forced ht hfA (by rw [Aset_card]; omega) ha_last heBmaxA hsa
        have hlt : (⟨4 * (m - 1), by omega⟩ : Fin (4 * m)) < eBmax := by
          rw [Fin.lt_def]; dsimp [eBmax]; omega
        have hkle : k3 ≤ eBmax.castSucc := by rw [Fin.le_def]; simp [k3, eBmax]; omega
        have hdec : decide (0 < circleS m δ (insert eBmax (Aset m))) = true :=
          decide_eq_true hflips.2.2.2.2.2.1
        simpa [hlt, hkle, hdec] using hf
      have hA_e2 : t (insert k3 ((insert e2 ((Aset m).erase ⟨4 * (m - 1), by omega⟩)).map
          k3.succAboveEmb)) = true := by
        have hsa := hres (insert e2 (Aset m))
          (by rw [Finset.card_insert_of_notMem he2A, Aset_card]) hflips.2.2.2.2.2.2.ne'
        have hf := fliple_forced ht hfA (by rw [Aset_card]; omega) ha_last he2A hsa
        have hnlt : ¬ (⟨4 * (m - 1), by omega⟩ : Fin (4 * m)) < e2 := by
          rw [Fin.lt_def]; dsimp [e2]; omega
        have hnkle : ¬ k3 ≤ e2.castSucc := by rw [Fin.le_def]; simp [k3, e2]
        have hdec : decide (0 < circleS m δ (insert e2 (Aset m))) = true :=
          decide_eq_true hflips.2.2.2.2.2.2
        simpa [hnlt, hnkle, hdec] using hf
      set Wb : Finset (Fin (4 * m)) :=
        insert e2 (insert eBmax ((Aset m).erase ⟨4 * (m - 1), by omega⟩))
      have hWb_card : Wb.card = m + 1 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_erase_of_mem ha_last, Aset_card]
        · omega
        · simp [Aset, eBmax]; omega
        · simp only [Finset.mem_insert, Finset.mem_erase, Aset, Finset.mem_filter,
            Finset.mem_univ, true_and, not_or]
          exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e2, eBmax] at this; omega,
            by intro h; dsimp [e2] at h; omega⟩
      have he2_W : e2 ∈ Wb := Finset.mem_insert_self _ _
      have heBm_W : eBmax ∈ Wb := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hmid_W : (⟨4 * (m - 2), by omega⟩ : Fin (4 * m)) ∈ Wb := by
        simp only [Wb, Finset.mem_insert, Finset.mem_erase, Aset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        right; right; exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
      have her2 : Wb.erase e2 = insert eBmax ((Aset m).erase ⟨4 * (m - 1), by omega⟩) := by
        rw [Finset.erase_insert]
        simp only [Finset.mem_insert, Finset.mem_erase, Aset, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or]
        exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e2, eBmax] at this; omega,
          by intro h; dsimp [e2] at h; omega⟩
      have herBm : Wb.erase eBmax = insert e2 ((Aset m).erase ⟨4 * (m - 1), by omega⟩) := by
        ext x; simp only [Wb, Finset.mem_erase, Finset.mem_insert, Aset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxm, rfl | rfl | h⟩
          · exact Or.inl rfl
          · exact (hxm rfl).elim
          · exact Or.inr h
        · rintro (rfl | ⟨hne, hm0⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e2, eBmax] at this; omega, Or.inl rfl⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [eBmax] at this; omega, Or.inr (Or.inr ⟨hne, hm0⟩)⟩
      have hermid : Wb.erase ⟨4 * (m - 2), by omega⟩ = Z3 m (m - 2 - 0) := by
        ext x; simp only [Wb, Z3, Finset.mem_erase, Finset.mem_insert, Aset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, rfl | rfl | ⟨h2, hm0⟩⟩
          · exact Or.inl rfl
          · right; right; dsimp [eBmax]; omega
          · right; left; refine ⟨hm0, ?_⟩
            have := x.isLt
            have hn1 : x.val ≠ 4 * (m - 2) := fun h => h1 (by ext; exact h)
            have hn2 : x.val ≠ 4 * (m - 1) := fun h => h2 (by ext; exact h)
            omega
        · rintro (hx2 | ⟨hm0, hlt⟩ | ⟨hm1, hgt⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl (by ext; exact hx2)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              Or.inr (Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hm0⟩)⟩
          · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ?_)⟩
            ext; dsimp [eBmax]; have := x.isLt; omega
      have hprop := prop_u_between_u (k := k3) (v := true) ht hWb_card he2_W hmid_W heBm_W
        (by rw [Fin.lt_def]; dsimp [e2]; omega)
        (by rw [Fin.lt_def]; dsimp [eBmax]; omega)
        (by rw [her2]; exact hA_Bmax)
        (by rw [herBm]; exact hA_e2)
      rwa [hermid] at hprop
    | succ d ih =>
      intro hd
      set j := m - 2 - d
      have hj_mem : j ∈ Finset.Icc 2 (m - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsj : t ((Wset m j).map k3.succAboveEmb) = true := by
        rw [hres _ (Wset_card hm j) (hWj j hj_mem).ne']
        exact decide_eq_true (hWj j hj_mem)
      have hb_W : (⟨4 * (j - 1), by omega⟩ : Fin (4 * m)) ∈ Wset m j := by
        simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]; right; left; omega
      have hc_W : (⟨4 * j + 1, by omega⟩ : Fin (4 * m)) ∈ Wset m j := by
        simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]; right; right; omega
      have herc : (Wset m j).erase ⟨4 * j + 1, by omega⟩ = Z3 m j := by
        ext x; simp only [Wset, Z3, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hx2 | ⟨hm0, hlt⟩ | ⟨hm1, hge⟩⟩
          · exact Or.inl hx2
          · exact Or.inr (Or.inl ⟨hm0, hlt⟩)
          · right; right; refine ⟨hm1, ?_⟩
            by_contra hle; apply hne; ext; dsimp; omega
        · rintro (hx2 | ⟨hm0, hlt⟩ | ⟨hm1, hgt⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl hx2⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm0, hlt⟩)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr ⟨hm1, by omega⟩)⟩
      have herb : (Wset m j).erase ⟨4 * (j - 1), by omega⟩ = Z3 m (m - 2 - (d + 1)) := by
        ext x; simp only [Wset, Z3, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hx2 | ⟨hm0, hlt⟩ | ⟨hm1, hge⟩⟩
          · exact Or.inl hx2
          · right; left; refine ⟨hm0, ?_⟩
            by_contra hge'; apply hne; ext; dsimp; omega
          · exact Or.inr (Or.inr ⟨hm1, by omega⟩)
        · rintro (hx2 | ⟨hm0, hlt⟩ | ⟨hm1, hgt⟩)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl hx2⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm0, by omega⟩)⟩
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr ⟨hm1, by omega⟩)⟩
      have hprop := prop_u_left_s ht (Wset_card hm j) hb_W hc_W
        (by rw [Fin.le_def]; simp [k3]; omega) (by rw [Fin.lt_def]; dsimp; omega)
        hsj (by rw [herc]; exact ih (by omega))
      rwa [herb] at hprop
  have hZ3_1 : t (insert k3 ((Z3 m 1).map k3.succAboveEmb)) = true := by
    have := hZ3 (m - 3) (le_refl _)
    have heq : m - 2 - (m - 3) = 1 := by omega
    rwa [heq] at this
  -- Final conflict on Wset m 1
  have hs1 : t ((Wset m 1).map k3.succAboveEmb) = false := by
    rw [hres _ (Wset_card hm 1) hW1.ne]
    exact decide_eq_false (not_lt.mpr hW1.le)
  have h0_W : (⟨0, by omega⟩ : Fin (4 * m)) ∈ Wset m 1 := by simp [Wset]
  have h5_W : (⟨5, by omega⟩ : Fin (4 * m)) ∈ Wset m 1 := by simp [Wset]
  have her0 : (Wset m 1).erase ⟨0, by omega⟩ = insert e2 ((Bset m).erase ⟨1, by omega⟩) := by
    ext x; simp only [Wset, Finset.mem_erase, Finset.mem_insert, Bset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hx2 | ⟨hm0, hlt⟩ | ⟨hm1, hge⟩⟩
      · left; ext; exact hx2
      · exfalso; apply hne; ext; dsimp; omega
      · right; exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hm1⟩
    · rintro (rfl | ⟨hne, hm1⟩)
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [e2] at this; omega, Or.inl rfl⟩
      · refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr ⟨hm1, ?_⟩)⟩
        have h1 : x.val ≠ 1 := fun h => hne (by ext; exact h)
        omega
  have her5 : (Wset m 1).erase ⟨5, by omega⟩ = Z3 m 1 := by
    ext x; simp only [Wset, Z3, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hx2 | ⟨hm0, hlt⟩ | ⟨hm1, hge⟩⟩
      · exact Or.inl hx2
      · exact Or.inr (Or.inl ⟨hm0, hlt⟩)
      · right; right; refine ⟨hm1, ?_⟩
        by_contra hle; apply hne; ext; dsimp; omega
    · rintro (hx2 | ⟨hm0, hlt⟩ | ⟨hm1, hgt⟩)
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inl hx2⟩
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl ⟨hm0, hlt⟩)⟩
      · exact ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr ⟨hm1, by omega⟩)⟩
  exact conflict_u_s_u (k := k3) (v := true) ht (Wset_card hm 1) h0_W h5_W
    (by rw [Fin.lt_def]; simp [k3]) (by rw [Fin.le_def]; simp [k3])
    (by rw [her0]; exact hB2) hs1 (by rw [her5]; exact hZ3_1)

end OMA.P_arxiv_2303_04079

open OMA.S_arxiv_2303_04079 OMA.P_arxiv_2303_04079 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_04079.main := by
  intro r hr heven
  set m := r - 1
  have hm : 3 ≤ m := by omega
  have hr_eq : r = m + 1 := by omega
  have hodd : Odd m := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k - 1, by omega⟩
  obtain ⟨δ, hδ0, hδ1, hY0, hY1, hW1, hWj⟩ := exists_good_delta hm hodd
  refine ⟨4 * m, fun X => decide (0 < circleS m δ X), ?_, Aset m, Bset m, ?_, ?_, ?_, ?_⟩
  · rw [hr_eq]
    exact isSignotope_trigSum (m + 1) (by omega) (theta m δ) (wt δ)
      (theta_mem_Ioo hm hδ0 hδ1) (theta_strictMono hm hδ0 hδ1)
  · exact Aset_card m
  · exact Bset_card m
  · exact Aset_disjoint_Bset m
  · intro hext
    rw [hr_eq] at hext
    obtain ⟨k, hk⟩ := extendsAt_to_extendsOn (m + 1) (circleS m δ) (Aset m) (Bset m) hext
    rcases reduce_to_013 hm hodd hδ0 hδ1 k hk with h0 | h1 | h3
    · exact refute_k0 hm hodd hδ0 hδ1 hY0 h0
    · exact refute_k1 hm hodd hδ0 hδ1 hY1 h1
    · exact refute_k3 hm hodd hδ0 hδ1 hW1 hWj h3
