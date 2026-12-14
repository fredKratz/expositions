import OMAStatements.S_arxiv_2603_08378

/- Crux. For every p, k, a, x, y : ℝ with 0 < p, 0 < k,
   0 < a < 1, 0 < x < 1, 0 < y < 1, a * (k + a) = 1,
   and x * (k + y) = 1, put c = a ^ (-p) / (1 - a).
   Then c ≤ x ^ (-p) + x * c or
   c ≤ x ^ (-p) + x * y ^ (-p) + (x * y) * c. -/

open OMA.S_arxiv_2603_08378
open Set
open scoped ENNReal

private noncomputable def fixedCost (p a : ℝ) : ℝ := a ^ (-p) / (1 - a)

private theorem rpow_ratio {x a r : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    (x / a) ^ r = x ^ r / a ^ r := by
  rw [div_eq_mul_inv, Real.mul_rpow hx (inv_nonneg.mpr ha.le), Real.inv_rpow ha.le,
    ← div_eq_mul_inv]

private theorem pos_tangent {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    1 + (1 + p) * (t - 1) ≤ t ^ (1 + p) := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ t - 1 by linarith) (show 1 ≤ 1 + p by linarith)
  rwa [show 1 + (t - 1) = t by ring] at h

private theorem neg_tangent {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) :
    1 - p * (t - 1) ≤ t ^ (-p) := by
  have h := pos_tangent hp (inv_nonneg.mpr ht.le)
  calc
    1 - p * (t - 1) = t * (1 + (1 + p) * (t⁻¹ - 1)) := by
      field_simp
      <;> ring
    _ ≤ t * (t⁻¹ ^ (1 + p)) := mul_le_mul_of_nonneg_left h ht.le
    _ = t ^ (-p) := by
      rw [Real.inv_rpow ht.le, Real.rpow_add ht, Real.rpow_one, Real.rpow_neg ht.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos ht p)]

private theorem one_step {p a x : ℝ} (hp : 0 ≤ p) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hx : 0 < x) (hs : 0 ≤ ((1 + p) * a - p) * (x - a)) :
    fixedCost p a ≤ x ^ (-p) + x * fixedCost p a := by
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have haP := Real.rpow_pos_of_pos ha0 (-p)
  have ht := neg_tangent hp (div_pos hx ha0)
  rw [rpow_ratio hx.le ha0, le_div_iff₀ haP] at ht
  have hs' := mul_nonneg (div_nonneg hs ha0.le) haP.le
  have he : (1 - p * (x / a - 1)) * a ^ (-p) * (1 - a) - (1 - x) * a ^ (-p) =
      (((1 + p) * a - p) * (x - a) / a) * a ^ (-p) := by
    field_simp
    <;> ring
  have hl : (1 - x) * a ^ (-p) ≤ x ^ (-p) * (1 - a) := by
    linarith [mul_le_mul_of_nonneg_right ht ha1.le]
  have hcancel : fixedCost p a * (1 - a) = a ^ (-p) := div_mul_cancel₀ _ ha1.ne'
  apply le_of_mul_le_mul_right ?_ ha1
  rw [add_mul, mul_assoc x, hcancel]
  linarith

private theorem two_step {p k a x y : ℝ} (hp : 0 ≤ p) (hk : 0 < k)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y)
    (haf : a * (k + a) = 1) (hxf : x * (k + y) = 1)
    (hs : 0 ≤ ((1 + p) * a - p) * (y - a)) :
    fixedCost p a ≤ x ^ (-p) + x * y ^ (-p) + (x * y) * fixedCost p a := by
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have haP := Real.rpow_pos_of_pos ha0 (-p)
  have hav : k + a = a⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff ha0.ne').2
    simpa [mul_comm] using haf
  have hxv : k + y = x⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hx.ne').2
    simpa [mul_comm] using hxf
  have reciprocal_pow {z : ℝ} (hz : 0 < z) :
      z⁻¹ ^ (1 + p) = z ^ (-p) / z := by
    rw [Real.inv_rpow hz.le, Real.rpow_add hz, Real.rpow_one, Real.rpow_neg hz.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hz p)]
  have ht₁ := pos_tangent hp (div_nonneg (by positivity : 0 ≤ k + y)
    (by positivity : 0 ≤ k + a))
  rw [rpow_ratio (by positivity : 0 ≤ k + y) (by positivity : 0 < k + a),
    hxv, hav, reciprocal_pow hx, reciprocal_pow ha0,
    le_div_iff₀ (div_pos haP ha0)] at ht₁
  rw [show x⁻¹ / a⁻¹ = 1 + a * (y - a) by
    rw [← hxv, ← hav]
    apply (div_eq_iff (by positivity : k + a ≠ 0)).2
    linear_combination -(y - a) * haf] at ht₁
  have ht₂ := neg_tangent hp (div_pos hy ha0)
  rw [rpow_ratio hy.le ha0, le_div_iff₀ haP] at ht₂
  have hc : k * fixedCost p a = a ^ (-p) / a + a ^ (-p) := by
    calc
      k * fixedCost p a = (a ^ (-p) + a * a ^ (-p)) / a := by
        apply (eq_div_iff ha0.ne').2
        unfold fixedCost
        rw [show k * (a ^ (-p) / (1 - a)) * a =
          (a * k * a ^ (-p)) / (1 - a) by ring]
        apply (div_eq_iff ha1.ne').2
        linear_combination a ^ (-p) * haf
      _ = _ := by field_simp
  have hSum : k * fixedCost p a ≤ x ^ (-p) / x + y ^ (-p) := by
    rw [hc]
    have ha_cancel : (1 + (1 + p) * (1 + a * (y - a) - 1)) *
        (a ^ (-p) / a) = a ^ (-p) / a + (1 + p) * (y - a) * a ^ (-p) := by
      field_simp
      <;> ring
    rw [ha_cancel] at ht₁
    have hNeg : (1 - p * (y / a - 1)) * a ^ (-p) =
        a ^ (-p) - (p * (y - a) / a) * a ^ (-p) := by
      field_simp
      <;> ring
    rw [hNeg] at ht₂
    have hs' : 0 ≤ ((1 + p) * (y - a) - p * (y - a) / a) * a ^ (-p) := by
      apply mul_nonneg _ haP.le
      rw [show (1 + p) * (y - a) - p * (y - a) / a =
          ((1 + p) * a - p) * (y - a) / a by field_simp <;> ring]
      exact div_nonneg hs ha0.le
    linarith
  have h := mul_le_mul_of_nonneg_left hSum hx.le
  rw [mul_add, show x * (x ^ (-p) / x) = x ^ (-p) by field_simp] at h
  have hIdentity : x * (k * fixedCost p a) + (x * y) * fixedCost p a =
      fixedCost p a := by
    rw [show x * (k * fixedCost p a) + (x * y) * fixedCost p a =
      (x * (k + y)) * fixedCost p a by ring, hxf, one_mul]
  linarith

private theorem cylinder_bound (p k a x y : ℝ) (hp : 0 < p) (hk : 0 < k)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (haf : a * (k + a) = 1) (hxf : x * (k + y) = 1) :
    fixedCost p a ≤ x ^ (-p) + x * fixedCost p a ∨
    fixedCost p a ≤ x ^ (-p) + x * y ^ (-p) + (x * y) * fixedCost p a := by
  by_cases hs : 0 ≤ ((1 + p) * a - p) * (x - a)
  · exact Or.inl (one_step hp.le ha hx.1 hs)
  · right
    apply two_step hp.le hk ha hx.1 hy.1 haf hxf
    have hrel : a * (y - a) = (a - x) * (k + y) := by
      linear_combination hxf - haf
    have hm : 0 ≤ (-(((1 + p) * a - p) * (x - a))) * (k + y) :=
      mul_nonneg (neg_nonneg.mpr (le_of_not_ge hs)) (add_nonneg hk.le hy.1.le)
    apply nonneg_of_mul_nonneg_right _ ha.1
    calc
      a * (((1 + p) * a - p) * (y - a)) =
          ((1 + p) * a - p) * (a * (y - a)) := by ring
      _ = -(((1 + p) * a - p) * (x - a)) * (k + y) := by rw [hrel]; ring
      _ ≥ 0 := hm

private theorem fixedPoint_pos (n : ℕ) : 0 < fixedPoint n := by
  unfold fixedPoint
  have hn : (0 : ℝ) ≤ n := by positivity
  have hsq := Real.sq_sqrt (show 0 ≤ (n : ℝ) ^ 2 + 4 by positivity)
  have hs := Real.sqrt_nonneg ((n : ℝ) ^ 2 + 4)
  by_contra! h
  have hh : Real.sqrt ((n : ℝ) ^ 2 + 4) ≤ n := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hn hs)]

private theorem fixedPoint_mul (n : ℕ) : fixedPoint n * ((n : ℝ) + fixedPoint n) = 1 := by
  unfold fixedPoint
  nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) ^ 2 + 4 by positivity)]

private theorem fixedPoint_mem {n : ℕ} (hn : 0 < n) : fixedPoint n ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fixedPoint_pos n, ?_⟩
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := fixedPoint_mul n
  by_contra! hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (fixedPoint_pos n).le,
    mul_nonneg (sub_nonneg.mpr hN) (fixedPoint_pos n).le]

private theorem fixedPoint_inv (n : ℕ) : (fixedPoint n)⁻¹ = (n : ℝ) + fixedPoint n := by
  rw [← one_div, div_eq_iff (fixedPoint_pos n).ne']
  simpa [mul_comm] using (fixedPoint_mul n).symm

private theorem fixedPoint_anti : StrictAnti fixedPoint := by
  intro m n hmn
  by_contra! h
  have hm := fixedPoint_pos m
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hk : (m : ℝ) + fixedPoint m < (n : ℝ) + fixedPoint n := by linarith
  have H := mul_lt_mul_of_pos_left hk hm
  have H' := mul_le_mul_of_nonneg_right h
    (add_nonneg (Nat.cast_nonneg n) (fixedPoint_pos n).le)
  linarith [fixedPoint_mul m, fixedPoint_mul n]

private theorem fixedPoint_irr {n : ℕ} (hn : 0 < n) : Irrational (fixedPoint n) := by
  have hnS : Irrational (Real.sqrt ((n : ℝ) ^ 2 + 4)) := by
    by_cases h : n = 1
    · subst n
      norm_num
    · have h₂ : 2 ≤ n := by omega
      apply Mathlib.Meta.NormNum.irrational_sqrt_nat
        (n := n ^ 2 + 4) (k := n) ⟨by push_cast; rfl⟩
      · omega
      · nlinarith
  have hi := (hnS.sub_intCast (n : ℤ)).div_ratCast (q := 2) (by norm_num)
  simpa [fixedPoint] using hi

private theorem fixedPoint_gauss {n : ℕ} (hn : 0 < n) :
    gaussMap (fixedPoint n) = fixedPoint n := by
  have h := fixedPoint_mem hn
  unfold gaussMap Int.fract
  rw [one_div, fixedPoint_inv]
  have hf : ⌊(n : ℝ) + fixedPoint n⌋ = (n : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [hf]
  push_cast
  ring

private theorem gauss_irr {x : ℝ} (hx : Irrational x) : Irrational (gaussMap x) := by
  unfold gaussMap Int.fract
  rw [one_div]
  exact hx.inv.sub_intCast _

private theorem gauss_mem {x : ℝ} (hx : Irrational x) : gaussMap x ∈ Ioo (0 : ℝ) 1 := by
  exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (gauss_irr hx).ne_zero.symm,
    Int.fract_lt_one _⟩

private theorem gauss_digit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ k : ℕ, 0 < k ∧ x * ((k : ℝ) + gaussMap x) = 1 := by
  have hi : 1 < 1 / x := (lt_div_iff₀ hx.1).2 (by simpa using hx.2)
  have hz : 0 < ⌊1 / x⌋ := Int.floor_pos.2 hi.le
  refine ⟨⌊1 / x⌋.toNat, by omega, ?_⟩
  have hc : (↑⌊1 / x⌋.toNat : ℝ) = (⌊1 / x⌋ : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg hz.le
  rw [hc, gaussMap, Int.fract, add_sub_cancel, mul_one_div_cancel (ne_of_gt hx.1)]

private theorem gauss_pair {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) :
    x * gaussMap x ≤ 1 / 2 := by
  obtain ⟨k, hk, h⟩ := gauss_digit hx
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy := (gauss_mem hi).2
  nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hK),
    mul_nonneg hx.1.le (sub_nonneg.mpr hy.le)]

private theorem brjuno_step (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) (hi : Irrational x) :
    brjuno σ x = ENNReal.ofReal (x ^ (-1 / σ)) +
      ENNReal.ofReal x * brjuno σ (gaussMap x) := by
  classical
  unfold brjuno
  rw [if_pos hi, if_pos (gauss_irr hi), tsum_eq_zero_add' ENNReal.summable]
  simp only [Finset.range_zero, Finset.prod_empty, Function.iterate_zero_apply, one_mul]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [Finset.prod_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [← ENNReal.ofReal_mul hx]
  congr 1
  ring

private theorem brjuno_fixed (σ : ℝ) {n : ℕ} (hn : 0 < n) :
    brjuno σ (fixedPoint n) = ENNReal.ofReal (fixedCost (1 / σ) (fixedPoint n)) := by
  classical
  let a := fixedPoint n
  have ha : a ∈ Ioo (0 : ℝ) 1 := fixedPoint_mem hn
  have hiter (j : ℕ) : gaussMap^[j] a = a := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, fixedPoint_gauss hn]
  change brjuno σ a = _
  unfold brjuno
  rw [if_pos (fixedPoint_irr hn)]
  simp_rw [hiter, Finset.prod_const, Finset.card_range]
  change (∑' j : ℕ, ENNReal.ofReal (a ^ j * a ^ (-1 / σ : ℝ))) =
    ENNReal.ofReal (fixedCost (1 / σ) a)
  have hsum : Summable (fun j : ℕ => a ^ j * a ^ (-1 / σ : ℝ)) :=
    (summable_geometric_of_lt_one ha.1.le ha.2).mul_right _
  have hnonneg (j : ℕ) : 0 ≤ a ^ j * a ^ (-1 / σ : ℝ) :=
    mul_nonneg (pow_nonneg ha.1.le j) (Real.rpow_nonneg ha.1.le _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, tsum_mul_right,
    tsum_geometric_of_lt_one ha.1.le ha.2]
  congr 1
  change (1 - a)⁻¹ * a ^ (-1 / σ) = a ^ (-(1 / σ)) / (1 - a)
  rw [show (-1 / σ : ℝ) = -(1 / σ) by ring,
    div_eq_mul_inv (a ^ (-(1 / σ))) (1 - a)]
  exact mul_comm _ _

private theorem brjuno_real_step (σ : ℝ) {x : ℝ} (hx : 0 < x) (hi : Irrational x)
    (hf : brjuno σ x ≠ ⊤) :
    brjuno σ (gaussMap x) ≠ ⊤ ∧
      (brjuno σ x).toReal = x ^ (-(1 / σ)) + x * (brjuno σ (gaussMap x)).toReal := by
  have h := brjuno_step σ hx.le hi
  have h_tail : brjuno σ (gaussMap x) ≠ ⊤ := by
    intro ht
    apply hf
    rw [h]
    exact ENNReal.add_eq_top.mpr (Or.inr (ENNReal.mul_eq_top.mpr
      (Or.inl ⟨(ENNReal.ofReal_pos.mpr hx).ne', ht⟩)))
  refine ⟨h_tail, ?_⟩
  have hm : ENNReal.ofReal x * brjuno σ (gaussMap x) ≠ ⊤ := by
    simp [ENNReal.mul_eq_top, h_tail]
  have hr := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_add ENNReal.ofReal_ne_top hm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _),
    neg_div] using hr

private theorem brjuno_lower {σ c : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c)
    (hfix : ∀ k : ℕ, 0 < k → c ≤ fixedCost (1 / σ) (fixedPoint k)) :
    ∀ x ∈ Icc (0 : ℝ) 1, ENNReal.ofReal c ≤ brjuno σ x := by
  let p : ℝ := 1 / σ
  have hp : 0 < p := one_div_pos.mpr hσ
  let D (x : ℝ) := c - (brjuno σ x).toReal
  have step (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) (hf : brjuno σ x ≠ ⊤) :
      D x ≤ x * D (gaussMap x) ∨
      D x ≤ (x * gaussMap x) * D (gaussMap (gaussMap x)) := by
    let y := gaussMap x
    have hy : y ∈ Ioo (0 : ℝ) 1 := gauss_mem hi
    obtain ⟨k, hk, hxy⟩ := gauss_digit hx
    have hkc : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨hyf, hr⟩ := brjuno_real_step σ hx.1 hi hf
    rcases cylinder_bound p k (fixedPoint k) x y hp hkc (fixedPoint_mem hk) hx hy
      (fixedPoint_mul k) hxy with h | h
    · left
      have hdiff := mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr (hfix k hk))
      dsimp only [D]
      change (brjuno σ x).toReal = x ^ (-p) + x * (brjuno σ y).toReal at hr
      nlinarith only [hr, h, hdiff]
    · right
      have hdiff := mul_nonneg (show 0 ≤ 1 - x * y by linarith [gauss_pair hx hi])
        (sub_nonneg.mpr (hfix k hk))
      have hs := (brjuno_real_step σ hy.1 (gauss_irr hi) hyf).2
      change (brjuno σ x).toReal = x ^ (-p) + x * (brjuno σ y).toReal at hr
      change (brjuno σ y).toReal = y ^ (-p) + y * (brjuno σ (gaussMap y)).toReal at hs
      change c - (brjuno σ x).toReal ≤ x * y * (c - (brjuno σ (gaussMap y)).toReal)
      rw [hr, hs]
      nlinarith only [h, hdiff]
  have bound (m : ℕ) : ∀ x ∈ Ioo (0 : ℝ) 1, Irrational x → brjuno σ x ≠ ⊤ →
      D x ≤ c * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero =>
      intro x _ _ _
      simp only [pow_zero, mul_one, D]
      exact sub_le_self c ENNReal.toReal_nonneg
    | succ m ih =>
      intro x hx hi hf
      let y := gaussMap x
      let z := gaussMap y
      have hy : y ∈ Ioo (0 : ℝ) 1 := gauss_mem hi
      have hiy : Irrational y := gauss_irr hi
      have hyf : brjuno σ y ≠ ⊤ := (brjuno_real_step σ hx.1 hi hf).1
      have hzf : brjuno σ z ≠ ⊤ := (brjuno_real_step σ hy.1 hiy hyf).1
      have hw0 : 0 ≤ x * y := mul_nonneg hx.1.le hy.1.le
      have hw : x * y ≤ 1 / 2 := gauss_pair hx hi
      have decay {w d : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2)
          (hd : d ≤ c * (1 / 2 : ℝ) ^ m) :
          w * d ≤ c * (1 / 2 : ℝ) ^ (m + 1) := by
        calc
          w * d ≤ w * (c * (1 / 2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hd hw0
          _ ≤ (1 / 2 : ℝ) * (c * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right hw (mul_nonneg hc (by positivity))
          _ = _ := by rw [pow_succ]; ring
      rcases step x hx hi hf with h₁ | h₂
      · change D x ≤ x * D y at h₁
        rcases step y hy hiy hyf with h₁' | h₂'
        · change D y ≤ y * D z at h₁'
          calc
            D x ≤ x * D y := h₁
            _ ≤ x * (y * D z) := mul_le_mul_of_nonneg_left h₁' hx.1.le
            _ = (x * y) * D z := by ring
            _ ≤ _ := decay hw0 hw (ih z (gauss_mem hiy) (gauss_irr hiy) hzf)
        · change D y ≤ y * z * D (gaussMap z) at h₂'
          have hz : z ∈ Ioo (0 : ℝ) 1 := gauss_mem hiy
          have hiz : Irrational z := gauss_irr hiy
          have htf := (brjuno_real_step σ hz.1 hiz hzf).1
          calc
            D x ≤ x * D y := h₁
            _ ≤ x * (y * z * D (gaussMap z)) := mul_le_mul_of_nonneg_left h₂' hx.1.le
            _ = (x * y * z) * D (gaussMap z) := by ring
            _ ≤ _ := decay (mul_nonneg hw0 hz.1.le)
              ((mul_le_mul_of_nonneg_left hz.2.le hw0).trans (by simpa using hw))
              (ih _ (gauss_mem hiz) (gauss_irr hiz) htf)
      · exact h₂.trans (decay hw0 hw (ih z (gauss_mem hiy) (gauss_irr hiy) hzf))
  intro x hx
  by_cases hi : Irrational x
  · by_cases hf : brjuno σ x = ⊤
    · rw [hf]
      exact le_top
    have hx1 : x ≠ 1 := by
      intro h
      subst x
      exact (by norm_num : ¬ Irrational (1 : ℝ)) hi
    have hxo : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx.1 hi.ne_zero.symm, lt_of_le_of_ne hx.2 hx1⟩
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    have ht' : Filter.Tendsto (fun m : ℕ => c * (1 / 2 : ℝ) ^ m)
        Filter.atTop (nhds 0) := by simpa only [mul_zero] using ht.const_mul c
    have h0 : D x ≤ 0 := ge_of_tendsto' ht' (fun m => bound m x hxo hi hf)
    exact (ENNReal.ofReal_le_iff_le_toReal hf).mpr (sub_nonpos.mp h0)
  · simp [brjuno, hi]

private theorem brjuno_min_of_fixed {σ : ℝ} {n : ℕ} (hσ : 0 < σ) (hn : 0 < n)
    (h : ∀ k : ℕ, 0 < k → fixedCost (1 / σ) (fixedPoint n) ≤
      fixedCost (1 / σ) (fixedPoint k)) :
    IsMinOn (brjuno σ) (Icc 0 1) (fixedPoint n) := by
  intro x hx
  rw [brjuno_fixed σ hn]
  exact brjuno_lower hσ (div_nonneg (Real.rpow_nonneg (fixedPoint_pos n).le _)
    (sub_nonneg.mpr (fixedPoint_mem hn).2.le)) h x hx

private theorem cost_position {σ a x : ℝ} (hσ : 0 < σ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : 0 ≤ ((σ + 1) * a - 1) * (x - a)) :
    fixedCost (1 / σ) a ≤ fixedCost (1 / σ) x := by
  have hs' : 0 ≤ ((1 + 1 / σ) * a - 1 / σ) * (x - a) := by
    rw [show (1 + 1 / σ) * a - 1 / σ = ((σ + 1) * a - 1) / σ by
      field_simp
      <;> ring, div_mul_eq_mul_div]
    exact div_nonneg hs hσ.le
  have h := one_step (one_div_nonneg.mpr hσ.le) ha hx.1 hs'
  change fixedCost (1 / σ) a ≤ x ^ (-(1 / σ)) / (1 - x)
  apply (le_div_iff₀ (sub_pos.mpr hx.2)).2
  linarith only [h]

private noncomputable def crossing (a b : ℝ) : ℝ :=
  Real.log (a / b) / Real.log ((1 - b) / (1 - a))

private theorem crossing_den_pos {a b : ℝ} (ha : a < 1) (hab : b < a) :
    0 < Real.log ((1 - b) / (1 - a)) :=
  Real.log_pos ((one_lt_div (sub_pos.mpr ha)).2 (by linarith))

private theorem cost_compare {σ a b : ℝ} (hσ : 0 < σ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : b < a) :
    (fixedCost (1 / σ) a ≤ fixedCost (1 / σ) b ↔ σ ≤ crossing a b) ∧
    (fixedCost (1 / σ) b ≤ fixedCost (1 / σ) a ↔ crossing a b ≤ σ) := by
  let A := fixedCost (1 / σ) a
  let B := fixedCost (1 / σ) b
  let L := Real.log ((1 - b) / (1 - a))
  have hLa : 0 < 1 - a := sub_pos.mpr ha.2
  have hLb : 0 < 1 - b := sub_pos.mpr hb.2
  have hL : 0 < L := crossing_den_pos ha.2 hab
  have hA : 0 < A := div_pos (Real.rpow_pos_of_pos ha.1 _) hLa
  have hB : 0 < B := div_pos (Real.rpow_pos_of_pos hb.1 _) hLb
  have hd : σ * (Real.log A - Real.log B) = L * (σ - crossing a b) := by
    dsimp only [A, B, L, crossing, fixedCost]
    rw [Real.log_div (Real.rpow_pos_of_pos ha.1 (-(1 / σ))).ne' hLa.ne',
      Real.log_div (Real.rpow_pos_of_pos hb.1 (-(1 / σ))).ne' hLb.ne',
      Real.log_rpow ha.1, Real.log_rpow hb.1, Real.log_div ha.1.ne' hb.1.ne']
    have hLn : Real.log ((1 - b) / (1 - a)) ≠ 0 := hL.ne'
    rw [Real.log_div hLb.ne' hLa.ne'] at hLn ⊢
    field_simp [hσ.ne', hLn]
    <;> ring
  have diff_le {r d : ℝ} (hr : 0 < r) : r * d ≤ 0 ↔ d ≤ 0 := by
    constructor
    · intro h
      by_contra! hd
      exact (not_lt_of_ge h) (mul_pos hr hd)
    · exact mul_nonpos_of_nonneg_of_nonpos hr.le
  have diff_ge {r d : ℝ} (hr : 0 < r) : 0 ≤ r * d ↔ 0 ≤ d := by
    exact ⟨fun h => nonneg_of_mul_nonneg_right h hr, mul_nonneg hr.le⟩
  change (A ≤ B ↔ _) ∧ (B ≤ A ↔ _)
  constructor
  · rw [← Real.log_le_log_iff hA hB, ← sub_nonpos, ← diff_le hσ, hd, diff_le hL, sub_nonpos]
  · rw [← Real.log_le_log_iff hB hA, ← sub_nonneg, ← diff_ge hσ, hd, diff_ge hL, sub_nonneg]

private noncomputable def switchParameter (n : ℕ) : ℝ :=
  crossing (fixedPoint n) (fixedPoint (n + 1))

private theorem switch_compare {σ : ℝ} {n : ℕ} (hσ : 0 < σ) (hn : 0 < n) :
    (fixedCost (1 / σ) (fixedPoint n) ≤ fixedCost (1 / σ) (fixedPoint (n + 1)) ↔
      σ ≤ switchParameter n) ∧
    (fixedCost (1 / σ) (fixedPoint (n + 1)) ≤ fixedCost (1 / σ) (fixedPoint n) ↔
      switchParameter n ≤ σ) :=
  cost_compare hσ (fixedPoint_mem hn) (fixedPoint_mem (by omega))
    (fixedPoint_anti (Nat.lt_succ_self n))

private theorem fixed_gap {n : ℕ} (hn : 0 < n) :
    1 - fixedPoint n < (n : ℝ) * fixedPoint (n + 1) := by
  let a := fixedPoint n
  let b := fixedPoint (n + 1)
  let u := b + b ^ 2
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := fixedPoint_pos n
  have hb : 0 < b := fixedPoint_pos (n + 1)
  have hbf : b * ((n : ℝ) + 1 + b) = 1 := by
    simpa [b, Nat.cast_add] using fixedPoint_mul (n + 1)
  have hbu : (n : ℝ) * b + u = 1 := by
    dsimp only [u]
    linear_combination hbf
  have h1 : 0 < 1 - u := by linarith [mul_pos hN hb]
  have hU : u * ((n : ℝ) + u) < 1 := by
    have he : u * ((n : ℝ) + u) + b ^ 2 * (1 - u) = 1 := by
      dsimp only [u]
      linear_combination (1 + b) * hbf
    linarith [mul_pos (pow_pos hb 2) h1]
  have hau : u < a := by
    by_contra! h
    have hh : a * ((n : ℝ) + a) ≤ u * ((n : ℝ) + u) :=
      mul_le_mul h (by gcongr) (add_nonneg hN.le ha.le) (ha.le.trans h)
    linarith [fixedPoint_mul n]
  change 1 - a < (n : ℝ) * b
  linarith

private theorem switch_mem {n : ℕ} (hn : 0 < n) :
    switchParameter n ∈ Ioo ((n : ℝ) - 1) (n : ℝ) := by
  let a := fixedPoint n
  let b := fixedPoint (n + 1)
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : a ∈ Ioo (0 : ℝ) 1 := fixedPoint_mem hn
  have hb : b ∈ Ioo (0 : ℝ) 1 := fixedPoint_mem (by omega)
  have hab : b < a := fixedPoint_anti (Nat.lt_succ_self n)
  have hLa : 0 < 1 - a := sub_pos.mpr ha.2
  have hLb : 0 < 1 - b := sub_pos.mpr hb.2
  refine ⟨?_, ?_⟩
  · let s : ℝ := n - 1 + a / 2
    have hN' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : 0 < s := by dsimp [s]; linarith [ha.1]
    have hs1 : (s + 1) * a ≤ 1 := by
      have hsA : s + 1 ≤ (n : ℝ) + a := by dsimp [s]; linarith [ha.1]
      exact (mul_le_mul_of_nonneg_right hsA ha.1.le).trans
        (le_of_eq (by simpa [mul_comm] using fixedPoint_mul n))
    have hcost := cost_position hs ha hb
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs1) (sub_nonpos.mpr hab.le))
    have h := (switch_compare hs hn).1.mp hcost
    exact (show (n : ℝ) - 1 < s by dsimp [s]; linarith [ha.1]).trans_le h
  · change crossing a b < (n : ℝ)
    have hL := crossing_den_pos ha.2 hab
    let z := (a - b) / (1 - a)
    have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hab.le) hLa.le
    have hcoef : 1 / b < (n : ℝ) / (1 - a) := by
      apply (div_lt_div_iff₀ hb.1 hLa).2
      simpa only [one_mul] using fixed_gap hn
    have hrat : a / b < ((1 - b) / (1 - a)) ^ n := by
      calc
        a / b = 1 + (a - b) * (1 / b) := by field_simp [hb.1.ne']; ring
        _ < 1 + (a - b) * ((n : ℝ) / (1 - a)) :=
          by gcongr
        _ = 1 + (n : ℝ) * z := by dsimp [z]; ring
        _ ≤ (1 + z) ^ n := one_add_mul_le_pow (by linarith) n
        _ = _ := by
          congr 1
          dsimp [z]
          field_simp [hLa.ne']
          <;> ring
    apply (div_lt_iff₀ hL).2
    have hl := Real.log_lt_log (div_pos ha.1 hb.1) hrat
    rwa [← Real.rpow_natCast, Real.log_rpow (div_pos hLb hLa)] at hl

private theorem adjacent_costs {n : ℕ} {σ : ℝ} (hn : 0 < n) (hσ : 0 < σ)
    (hlo : (n : ℝ) - 1 ≤ σ) (hhi : σ ≤ n) (k : ℕ) (hk : 0 < k) :
    min (fixedCost (1 / σ) (fixedPoint n)) (fixedCost (1 / σ) (fixedPoint (n + 1))) ≤
      fixedCost (1 / σ) (fixedPoint k) := by
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 0 < m := by omega
    have hkm : k ≤ m := by omega
    have hlo' : (m : ℝ) ≤ σ := by push_cast at hlo; linarith
    have hcross : switchParameter m ≤ σ := (switch_mem hm).2.le.trans hlo'
    have hcost := (switch_compare hσ hm).2.mpr hcross
    have ha := fixedPoint_mem hm
    have hside : 0 ≤ (σ + 1) * fixedPoint m - 1 := by
      have hs : (m : ℝ) + fixedPoint m ≤ σ + 1 := by linarith [ha.2]
      have hh := mul_le_mul_of_nonneg_left hs ha.1.le
      rw [fixedPoint_mul] at hh
      rw [mul_comm] at hh
      exact sub_nonneg.mpr hh
    exact (min_le_left _ _).trans (hcost.trans
      (cost_position hσ ha (fixedPoint_mem hk)
        (mul_nonneg hside (sub_nonneg.mpr (fixedPoint_anti.antitone hkm)))))
  · exact min_le_left _ _
  · have hb := fixedPoint_mem (show 0 < n + 1 by omega)
    have hside : (σ + 1) * fixedPoint (n + 1) - 1 ≤ 0 := by
      have hh : σ + 1 ≤ ((n + 1 : ℕ) : ℝ) + fixedPoint (n + 1) := by
        push_cast
        linarith [hb.1]
      have hy := mul_le_mul_of_nonneg_left hh hb.1.le
      rw [fixedPoint_mul] at hy
      rw [mul_comm] at hy
      exact sub_nonpos.mpr hy
    exact (min_le_right _ _).trans (cost_position hσ hb (fixedPoint_mem hk)
      (mul_nonneg_of_nonpos_of_nonpos hside
        (sub_nonpos.mpr (fixedPoint_anti.antitone (show n + 1 ≤ k by omega)))))

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08378.main := by
  intro n hn
  have hτ := switch_mem hn
  refine ⟨switchParameter n, hτ, ?_, ?_⟩
  · intro σ hσ hpos
    apply brjuno_min_of_fixed hpos hn
    intro k hk
    have hm := adjacent_costs hn hpos hσ.1 (hσ.2.le.trans hτ.2.le) k hk
    rwa [min_eq_left ((switch_compare hpos hn).1.mpr hσ.2.le)] at hm
  · intro σ hσ
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < σ := by linarith [hτ.1, hσ.1]
    apply brjuno_min_of_fixed hpos (show 0 < n + 1 by omega)
    intro k hk
    have hm := adjacent_costs hn hpos (hτ.1.le.trans hσ.1) hσ.2 k hk
    rwa [min_eq_right ((switch_compare hpos hn).2.mpr hσ.1)] at hm
