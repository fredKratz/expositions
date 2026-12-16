import OMAStatements.S_opg_roller_coaster_permutations

/-
Roller Coaster permutations: the Ahmed--Snevily counts.

1. Replace sums over positional subsequences by a weighted triple statistic.
2. Optimize over independent comparison signs; factor each alternating optimum
   into its endpoint order and two smaller, independent sign problems.
3. Prove root alternation by charging defects and averaging over fair cuts.
   The density estimates use finite-depth rational arithmetic.
4. Prove descendant alternation by two strict repair inequalities.
5. Count only orders attaining the sign-array optimum, then prove nonemptiness.
All finite checks below use kernel reduction.
-/


/- RCEnergy -/
section
namespace RCEnergy

abbrev Sign (n : Nat) := Fin n → Fin n → ℚ
variable {n : Nat}

def H (t α β : ℚ) (z : Sign n) : ℚ :=
  (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i < j ∧ j < k then -(t^(k.val-i.val-2)) * z i j * z j k else 0) +
  (∑ i : Fin n, ∑ j : Fin n, if i < j then
    (β*t^(n-1-i.val-1)-α*t^(j.val-1))*z i j else 0)

def P (t α : ℚ) (z : Sign n) (i : Fin n) : ℚ :=
  α * t ^ i.val +
    ∑ a : Fin n, if a < i then t^(i.val-a.val-1) * z a i else 0

def Q (t β : ℚ) (z : Sign n) (j : Fin n) : ℚ :=
  β * t ^ (n-1-j.val) -
    ∑ c : Fin n, if j < c then t^(c.val-j.val-1) * z j c else 0

def IsSign (z : Sign n) : Prop :=
  ∀ i j, i < j → z i j = 1 ∨ z i j = -1

def Maximal (t α β : ℚ) (z : Sign n) : Prop :=
  IsSign z ∧ ∀ w : Sign n, IsSign w → H t α β w ≤ H t α β z

def setEdge (z : Sign n) (i j : Fin n) (x : ℚ) : Sign n :=
  fun a b => if a = i ∧ b = j then x else z a b

private theorem triple_change (t : ℚ) (z : Sign n) {i j : Fin n} (hij : i < j)
    (x : ℚ) (a b c : Fin n) :
    (if a < b ∧ b < c then
      -(t^(c.val-a.val-2)) * setEdge z i j x a b * setEdge z i j x b c else 0)
    - (if a < b ∧ b < c then -(t^(c.val-a.val-2)) * z a b * z b c else 0) =
    (if a = i ∧ b = j then
      (-(x - z i j) * t^(j.val-i.val-1)) *
      (if j < c then t^(c.val-j.val-1) * z j c else 0) else 0) +
    (if b = i ∧ c = j then
      (-(x - z i j) * t^(j.val-i.val-1)) *
      (if a < i then t^(i.val-a.val-1) * z a i else 0) else 0) := by
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hc : b < c
    · have e : c.val-a.val-2 = b.val-a.val-1 + (c.val-b.val-1) := by omega
      simp only [setEdge, if_pos (And.intro hij hc), true_and, if_true,
        if_neg (show ¬(b = a ∧ c = b) by omega), if_pos hc, e, pow_add]
      ring
    · simp [hij, hc, ne_of_gt hij]
  by_cases g : b = i ∧ c = j
  · obtain ⟨rfl, rfl⟩ := g
    by_cases ha : a < b
    · have e : c.val-a.val-2 = c.val-b.val-1 + (b.val-a.val-1) := by omega
      simp only [setEdge, if_pos (And.intro ha hij), true_and, if_true,
        if_neg h, if_pos ha, e, pow_add]
      ring
    · simp only [setEdge, if_neg h, if_neg (show ¬(a < b ∧ b < c) by omega),
        true_and, if_true, if_neg ha]
      ring
  simp only [setEdge, if_neg h, if_neg g, sub_self, add_zero]

private theorem boundary_change (t α β : ℚ) (z : Sign n) {i j : Fin n} (hij : i < j)
    (x : ℚ) (a b : Fin n) :
    (if a < b then (β*t^(n-1-a.val-1)-α*t^(b.val-1))*setEdge z i j x a b else 0) -
    (if a < b then (β*t^(n-1-a.val-1)-α*t^(b.val-1))*z a b else 0) =
    (if a = i ∧ b = j then
      (x - z i j) * t^(j.val-i.val-1) *
      (β * t^(n-1-j.val) - α * t^i.val) else 0) := by
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    have e : n-1-a.val-1 = b.val-a.val-1 + (n-1-b.val) := by omega
    have f : b.val-1 = b.val-a.val-1 + a.val := by omega
    simp only [setEdge, if_pos hij, true_and, if_true, e, f, pow_add]
    ring
  simp only [setEdge, if_neg h, sub_self]

private theorem left_pick (i j : Fin n) (f : Fin n → ℚ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a = i ∧ b = j then f c else 0) = ∑ c : Fin n, f c := by
  simp [ite_and, Finset.sum_ite_irrel]

private theorem right_pick (i j : Fin n) (f : Fin n → ℚ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if b = i ∧ c = j then f a else 0) = ∑ a : Fin n, f a := by
  simp [ite_and, Finset.sum_ite_irrel]

private theorem pair_pick (i j : Fin n) (x : ℚ) :
    (∑ a : Fin n, ∑ b : Fin n, if a = i ∧ b = j then x else 0) = x := by
  simp [ite_and, Finset.sum_ite_irrel]

theorem update_diff (t α β : ℚ) (z : Sign n) {i j : Fin n} (hij : i < j) (x : ℚ) :
    H t α β (setEdge z i j x) - H t α β z =
      (x - z i j) * t^(j.val-i.val-1) * (Q t β z j - P t α z i) := by
  unfold H
  rw [add_sub_add_comm]
  simp only [← Finset.sum_sub_distrib, triple_change t z hij x,
    boundary_change t α β z hij x, Finset.sum_add_distrib]
  rw [left_pick, right_pick, pair_pick, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold P Q
  ring

theorem flip_sign {z : Sign n} (hz : IsSign z) (i j : Fin n) :
    IsSign (setEdge z i j (-z i j)) := by
  intro a b hab
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    rcases hz a b hab with ha | ha <;> simp [setEdge, ha]
  · simpa only [setEdge, if_neg h] using hz a b hab

theorem flip_diff (t α β : ℚ) (z : Sign n) {i j : Fin n} (hij : i < j) :
    H t α β (setEdge z i j (-z i j)) - H t α β z =
      (2 * t^(j.val-i.val-1)) * (z i j * (P t α z i - Q t β z j)) := by
  rw [update_diff t α β z hij]
  ring

theorem stationary {t α β : ℚ} {z : Sign n} (ht : 0 < t) (hz : Maximal t α β z)
    {i j : Fin n} (hij : i < j) : z i j * (P t α z i - Q t β z j) ≤ 0 := by
  have h := sub_nonpos.mpr (hz.2 _ (flip_sign hz.1 i j))
  rw [flip_diff t α β z hij] at h
  by_contra! hp
  exact (not_lt_of_ge h) (mul_pos (mul_pos (by decide : (0:ℚ) < 2) (pow_pos ht _)) hp)

end RCEnergy
end

/- RCProduct -/
section
namespace RCProduct
open RCEnergy

variable {n : ℕ}

def X (R : ℚ) (z : Sign n) (i : Fin n) : ℚ :=
  ∑ j : Fin n, if j < i ∧ z j i = 1 then R ^ j.val else 0

def Y (R : ℚ) (z : Sign n) (i : Fin n) : ℚ :=
  ∑ j : Fin n, if i < j ∧ z i j = -1 then R ^ (n-1-j.val) else 0

def param (R α : ℚ) : ℚ := 1/(R-1) + α/R

def score (R a b : ℚ) (z : Sign n) : ℚ :=
  ∑ i : Fin n, (2 * X R z i + a) * (2 * Y R z i + b)

private def W (t : ℚ) (z : Sign n) (i j : Fin n) : ℚ :=
  if i < j then t ^ (j.val-i.val-1) * z i j else 0

private theorem H_eq_W (t α β : ℚ) (z : Sign n) :
    H t α β z =
      (∑ i, ∑ j, ∑ k, -(W t z i j * W t z j k)) +
      ((∑ i, ∑ j, W t z i j * (β * t^(n-1-j.val))) -
       (∑ i, ∑ j, α * t^i.val * W t z i j)) := by
  unfold H
  simp only [← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases hij : i < j
    · by_cases hjk : j < k
      · have e : k.val - i.val - 2 = (j.val - i.val - 1) + (k.val - j.val - 1) := by omega
        simp only [W, hij, hjk, and_self, if_true, e, pow_add]
        ring
      · simp [W, hjk]
    · simp [W, hij]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · have e : n-1-i.val-1 = j.val-i.val-1 + (n-1-j.val) := by omega
      have f : j.val-1 = i.val + (j.val-i.val-1) := by omega
      simp only [W, hij, if_true, e, f, pow_add]
      ring
    · simp [W,hij]

theorem sum_PQ (t α β : ℚ) (z : Sign n) :
    (∑ j : Fin n, P t α z j * Q t β z j) =
      H t α β z + ∑ _ : Fin n, α * β * t ^ (n-1) := by
  rw [H_eq_W,
    Finset.sum_comm (f := fun i j => ∑ k, -(W t z i j * W t z j k)),
    Finset.sum_comm (f := fun i j => W t z i j * (β * t^(n-1-j.val)))]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e : t^(n-1) = t^j.val * t^(n-1-j.val) := by
    rw [← pow_add, show j.val + (n-1-j.val) = n-1 by omega]
  simp only [P, Q, W, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem sum_P_add_Q (t α β : ℚ) (z : Sign n) :
    (∑ j : Fin n, (P t α z j + Q t β z j)) =
    ∑ j : Fin n, (α * t^j.val + β * t^(n-1-j.val)) := by
  simp only [P, Q, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j i : Fin n => if i < j then t ^ (j.val-i.val-1) * z i j else 0)]
  ring

private theorem pref_geom {R : ℚ} (h : R ≠ 1) (i : Fin n) :
    (∑ j : Fin n, if j < i then R ^ j.val else 0) + 1/(R-1) = R ^ i.val * (1/(R-1)) := by
  have he : (∑ j : Fin n, if j < i then R ^ j.val else 0) =
      ∑ j ∈ Finset.range i.val, R ^ j := by
    change (∑ j : Fin n, if j.val < i.val then R ^ j.val else 0) = _
    have f := Fin.sum_univ_eq_sum_range (fun j => if j < i.val then R ^ j else 0) n
    rw [f, ← Finset.sum_filter]
    have e : (Finset.range n).filter (fun j => j < i.val) = Finset.range i.val := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
  rw [he]
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [add_mul, geom_sum_mul, mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  ring

private theorem suff_geom {R : ℚ} (h : R ≠ 1) (i : Fin n) :
    (∑ j : Fin n, if i < j then R ^ (n-1-j.val) else 0) + 1/(R-1) =
      R ^ (n-1-i.val) * (1/(R-1)) := by
  have he := pref_geom h i.rev
  rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j : Fin n => if j < i.rev then R^j.val else 0)] at he
  have hr (j : Fin n) : j.rev.val = n-1-j.val := by rw [Fin.val_rev]; omega
  simpa only [Fin.revPerm_apply, Fin.rev_lt_rev, hr] using he

private theorem scale_pow {R : ℚ} (h : R ≠ 0) (m : ℕ) (x : ℚ) :
    R ^ m * (1/R * (x * (1/R) ^ m)) = x / R := by
  have e : R ^ m * (1/R) ^ m = 1 := by
    rw [← mul_pow, mul_one_div_cancel h, one_pow]
  calc
    _ = (R ^ m * (1/R) ^ m) * (x/R) := by ring
    _ = _ := by rw [e, one_mul]

private theorem scale_edge {R : ℚ} (h : R ≠ 0) {a b : ℕ} (hab : b < a) (x : ℚ) :
    R ^ a * (1/R * ((1/R) ^ (a-b-1) * x)) = R ^ b * x := by
  rw [← mul_assoc (1/R), ← pow_succ', ← mul_assoc, one_div_pow, one_div,
      ← pow_sub₀ R h (show a-b-1+1 ≤ a by omega),
      show a-(a-b-1+1) = b by omega]

theorem X_shape {R : ℚ} (hR : 2 ≤ R) (α : ℚ) {z : Sign n} (hz : IsSign z) (i : Fin n) :
    2 * X R z i + param R α =
      R^i.val * (1/(R-1) + 1/R * P (1/R) α z i) := by
  have h0 : R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0:ℚ)<2) hR)
  have h1 : R ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1:ℚ)<2) hR)
  have he : 2 * X R z i = (∑ j : Fin n, if j < i then R ^ j.val else 0) +
      ∑ j : Fin n, R^i.val * (1/R * (if j < i then (1/R)^(i.val-j.val-1)*z j i else 0)) := by
    rw [X, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j < i
    · rw [if_pos h, if_pos h, scale_edge h0 (show j.val < i.val from h)]
      rcases hz j i h with hz' | hz' <;> simp [h, hz', show (-1:ℚ) ≠ 1 by decide]; ring
    · simp [h]
  rw [he, param, P, mul_add (1/R), mul_add (R^i.val), mul_add (R^i.val),
      scale_pow h0, ← pref_geom h1, Finset.mul_sum, Finset.mul_sum]
  ring

theorem Y_shape {R : ℚ} (hR : 2 ≤ R) (β : ℚ) {z : Sign n} (hz : IsSign z) (i : Fin n) :
    2 * Y R z i + param R β =
      R^(n-1-i.val) * (1/(R-1) + 1/R * Q (1/R) β z i) := by
  have h0 : R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0:ℚ)<2) hR)
  have h1 : R ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : (1:ℚ)<2) hR)
  have he : 2 * Y R z i = (∑ j : Fin n, if i < j then R ^ (n-1-j.val) else 0) -
      ∑ j : Fin n, R^(n-1-i.val) * (1/R * (if i < j then (1/R)^(j.val-i.val-1)*z i j else 0)) := by
    rw [Y, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · have e : j.val-i.val-1 = (n-1-i.val)-(n-1-j.val)-1 := by omega
      rw [if_pos h, if_pos h, e, scale_edge h0 (show n-1-j.val < n-1-i.val by omega)]
      rcases hz i j h with hz' | hz' <;> simp [h, hz', show (1:ℚ) ≠ -1 by decide]; ring
    · simp [h]
  rw [he, param, Q, mul_sub (1/R), mul_add (R^(n-1-i.val)), mul_sub (R^(n-1-i.val)),
      scale_pow h0, ← suff_geom h1, Finset.mul_sum, Finset.mul_sum]
  ring

theorem score_formula {R : ℚ} (hR : 2 ≤ R) (α β : ℚ) {z : Sign n} (hz : IsSign z) :
    score R (param R α) (param R β) z =
    R^(n-1) * ((∑ _ : Fin n, 1/(R-1) * (1/(R-1))) +
      (1/(R-1) * (1/R)) * (∑ i : Fin n, (α * (1/R)^i.val + β * (1/R)^(n-1-i.val))) +
      (1/R * (1/R)) * (H (1/R) α β z + ∑ _ : Fin n, α * β * (1/R)^(n-1))) := by
  rw [← sum_PQ (1/R) α β z, ← sum_P_add_Q (1/R) α β z]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold score
  apply Finset.sum_congr rfl
  intro i _
  rw [X_shape hR α hz, Y_shape hR β hz, mul_mul_mul_comm, ← pow_add,
      show i.val + (n-1-i.val) = n-1 by omega]
  ring

theorem score_diff (hn : 3 ≤ n) {R : ℚ} (hR : 2 ≤ R) (α β : ℚ)
    {z w : Sign n} (hz : IsSign z) (hw : IsSign w) :
    score R (param R α) (param R β) z - score R (param R α) (param R β) w =
    R^(n-3) * (H (1/R) α β z - H (1/R) α β w) := by
  have h0 : R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0:ℚ)<2) hR)
  have e : R^(n-3) = R^(n-1) * (1/R * (1/R)) := by
    rw [← pow_two, one_div_pow, one_div, ← pow_sub₀ _ h0 (show 2 ≤ n-1 by omega)]
    rfl
  rw [score_formula hR α β hz, score_formula hR α β hw, e]
  ring

theorem score_le_iff (hn : 3 ≤ n) {R : ℚ} (hR : 2 ≤ R) (α β : ℚ)
    {z w : Sign n} (hz : IsSign z) (hw : IsSign w) :
    score R (param R α) (param R β) z ≤ score R (param R α) (param R β) w ↔
    H (1/R) α β z ≤ H (1/R) α β w := by
  have hr : 0 < R := lt_of_lt_of_le (by decide : (0:ℚ)<2) hR
  rw [← sub_nonpos, score_diff hn hR α β hz hw]
  rw [← mul_zero (R^(n-3)), mul_le_mul_iff_right₀ (pow_pos hr _), sub_nonpos]

theorem score_diff_all {R : ℚ} (hR : 2 ≤ R) (α β : ℚ)
    {z w : Sign n} (hz : IsSign z) (hw : IsSign w) :
    score R (param R α) (param R β) z - score R (param R α) (param R β) w =
    R^(n-1) * (1/R * (1/R)) * (H (1/R) α β z - H (1/R) α β w) := by
  rw [score_formula hR α β hz, score_formula hR α β hw]
  ring

theorem score_le_iff_all {R : ℚ} (hR : 2 ≤ R) (α β : ℚ)
    {z w : Sign n} (hz : IsSign z) (hw : IsSign w) :
    score R (param R α) (param R β) z ≤ score R (param R α) (param R β) w ↔
    H (1/R) α β z ≤ H (1/R) α β w := by
  have hr : 0 < R := lt_of_lt_of_le (by decide : (0:ℚ)<2) hR
  have ht := one_div_pos.mpr hr
  have hp := mul_pos (pow_pos hr (n-1)) (mul_pos ht ht)
  rw [← sub_nonpos, score_diff_all hR α β hz hw, ← mul_zero (R^(n-1) * (1/R * (1/R))),
      mul_le_mul_iff_right₀ hp, sub_nonpos]

theorem maximal_iff_score {R : ℚ} (hR : 2 ≤ R) (α β : ℚ) {z : Sign n} :
    Maximal (1/R) α β z ↔
    IsSign z ∧ ∀ w : Sign n, IsSign w →
      score R (param R α) (param R β) w ≤ score R (param R α) (param R β) z := by
  constructor
  · rintro ⟨hz, hm⟩
    exact ⟨hz, fun w hw => (score_le_iff_all hR α β hw hz).mpr (hm w hw)⟩
  · rintro ⟨hz, hm⟩
    exact ⟨hz, fun w hw => (score_le_iff_all hR α β hw hz).mp (hm w hw)⟩

end RCProduct
end

/- RCBoundary -/
section
namespace RCBoundary

def K (R : ℚ) : ℚ := 2 / (R - 1)

def Valid (R x : ℚ) : Prop := K R / R ≤ x ∧ x ≤ 2 / R

def Step (i : ℕ) : Prop := i = 1 ∨ i = 2

def reflect (R x : ℚ) (flip : Bool) : ℚ := if flip then K R - x else x

theorem reflect_eq_iff (R x y : ℚ) (flip : Bool) :
    reflect R x flip = reflect R y flip ↔ x = y := by
  cases flip <;> simp [reflect]

theorem Step.other {i : ℕ} (hi : Step i) : Step (3 - i) := by
  unfold Step at *; omega

theorem Valid.pos {R x : ℚ} (h : Valid R x) (hR : 2 ≤ R) : 0 < x := by
  have hp : 0 < R - 1 := by linarith
  have hq : 0 < R := by linarith
  exact lt_of_lt_of_le (show 0 < K R / R from by unfold K; positivity) h.1

theorem Valid.lt_K {R x : ℚ} (h : Valid R x) (hR : 2 ≤ R) : x < K R :=
  lt_of_le_of_lt h.2 (div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith))

theorem Valid.complement {R x : ℚ} (h : Valid R x) (hR : 2 ≤ R) :
    Valid R (K R - x) := by
  have hp : 0 < R - 1 := by linarith
  have hq : 0 < R := by linarith
  have hk : K R = K R / R + 2 / R := by
    unfold K
    field_simp
    ring
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem Valid.reflected {R x : ℚ} (h : Valid R x) (hR : 2 ≤ R) (flip : Bool) :
    Valid R (reflect R x flip) := by
  cases flip
  · exact h
  · exact h.complement hR

theorem Valid.scale {R x : ℚ} {i : ℕ} (h : Valid R x) (hR : 2 ≤ R)
    (hi : Step i) : Valid (R ^ 2) (x / R ^ i) := by
  have hp : 0 < R - 1 := by linarith
  have hq : 0 < R := by linarith
  have hlo : K (R ^ 2) ≤ K R / R := by
    unfold K
    rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hb : R ≤ R ^ i ∧ R ^ i ≤ R ^ 2 := by
    rcases hi with rfl | rfl <;> constructor <;> nlinarith
  constructor
  · calc
      _ ≤ x / R ^ 2 := div_le_div_of_nonneg_right (hlo.trans h.1) (sq_nonneg R)
      _ ≤ _ := div_le_div_of_nonneg_left (h.pos hR).le (by positivity) hb.2
  · calc
      _ ≤ (2 / R) / R ^ i := div_le_div_of_nonneg_right h.2 (by positivity)
      _ ≤ (2 / R) / R := div_le_div_of_nonneg_left (by positivity) hq hb.1
      _ = 2 / R ^ 2 := by rw [div_div, pow_two]

theorem Valid.cross {R x y : ℚ} (hx : Valid R x) (hy : Valid R y)
    (hR : 2 ≤ R) : x / R ^ 2 < y / R ^ 1 := by
  have hq : 0 < R := by linarith
  rw [pow_two, div_mul_eq_div_div, pow_one]
  exact div_lt_div_of_pos_right
    ((div_lt_div_of_pos_right (hx.lt_K hR) hq).trans_le hy.1) hq

theorem Valid.scale_eq_iff {R x y : ℚ} {i j : ℕ} (hx : Valid R x)
    (hy : Valid R y) (hR : 2 ≤ R) (hi : Step i) (hj : Step j) :
    x / R ^ i = y / R ^ j ↔ x = y ∧ i = j := by
  have hq : 0 < R := by linarith
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · rw [div_left_inj' (by positivity)]
    simp
  · exact ⟨fun h => ((hy.cross hx hR).ne' h).elim, fun h => (by omega)⟩
  · exact ⟨fun h => ((hx.cross hy hR).ne h).elim, fun h => (by omega)⟩
  · rw [div_left_inj' (by positivity)]
    simp

def Den (S : ℕ) (x : ℚ) : Prop :=
  ∃ u m : ℕ, x * 2 ^ u * ((S : ℚ) - 1) = m

theorem Den.add {S : ℕ} {x y : ℚ} (hx : Den S x) (hy : Den S y) :
    Den S (x + y) := by
  obtain ⟨u, m, hm⟩ := hx
  obtain ⟨v, n, hn⟩ := hy
  refine ⟨u + v, m * 2 ^ v + n * 2 ^ u, ?_⟩
  push_cast
  rw [pow_add, ← hm, ← hn]
  ring

theorem Den.upgrade {S : ℕ} {x : ℚ} (hx : Den S x) :
    Den (S ^ 2) x := by
  obtain ⟨u, m, hm⟩ := hx
  refine ⟨u, m * (S + 1), ?_⟩
  push_cast
  rw [← hm]
  ring

theorem Den.complement {S : ℕ} {x : ℚ} (hx : Den S x)
    (hS : 2 ≤ S) (hle : x ≤ K S) : Den S (K S - x) := by
  obtain ⟨u, m, hm⟩ := hx
  have hs : (2 : ℚ) ≤ S := by exact_mod_cast hS
  have hpos : 0 < (S : ℚ) - 1 := by linarith
  have hk : K S * 2 ^ u * ((S : ℚ) - 1) = 2 * 2 ^ u := by
    unfold K
    field_simp
  have hle' : (m : ℚ) ≤ 2 * 2 ^ u := by
    rw [← hm, ← hk]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (by positivity)) hpos.le
  have hn : m ≤ 2 * 2 ^ u := by exact_mod_cast hle'
  refine ⟨u, 2 * 2 ^ u - m, ?_⟩
  rw [sub_mul, sub_mul, hk, hm, Nat.cast_sub hn]
  push_cast
  rfl

theorem Den.divide {S : ℕ} {x : ℚ} (hx : Den S x)
    (dyadic : ∃ p : ℕ, S = 2 ^ p) (i : ℕ) : Den S (x / (S : ℚ) ^ i) := by
  obtain ⟨u, m, hm⟩ := hx
  obtain ⟨p, rfl⟩ := dyadic
  refine ⟨p * i + u, m, ?_⟩
  have hp : 0 < ((2 : ℚ) ^ p) ^ i := by positivity
  push_cast at hm ⊢
  rw [pow_add, pow_mul, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
  exact hm

theorem Den.no_tie {S : ℕ} {x : ℚ} (hx : Den S x)
    (hS : 2 ≤ S) (dyadic : ∃ p : ℕ, S = 2 ^ p) : x ≠ K ((S : ℚ) ^ 2) := by
  rintro rfl
  obtain ⟨u, m, hm⟩ := hx
  have hs : (2 : ℚ) ≤ S := by exact_mod_cast hS
  have hp : 0 < (S : ℚ) ^ 2 - 1 := by nlinarith
  have hk : K ((S : ℚ) ^ 2) * ((S : ℚ) - 1) * ((S : ℚ) + 1) = 2 := by
    rw [mul_assoc, show ((S : ℚ) - 1) * (S + 1) = S ^ 2 - 1 by ring]
    exact div_mul_cancel₀ 2 hp.ne'
  have he : ((S : ℚ) + 1) * m = 2 ^ (u + 1) := by
    calc
      _ = 2 ^ u * (K ((S : ℚ) ^ 2) * ((S : ℚ) - 1) * ((S : ℚ) + 1)) := by
        rw [← hm]
        ring
      _ = _ := by rw [hk, pow_succ]
  have he' : (S + 1) * m = 2 ^ (u + 1) := by exact_mod_cast he
  have ho : Odd (S + 1) := by
    obtain ⟨p, hp⟩ := dyadic
    cases p with
    | zero => rw [pow_zero] at hp; omega
    | succ k =>
      rw [hp, pow_succ]
      exact ⟨2 ^ k, by ring⟩
  have hc := (Nat.coprime_two_right.mpr ho).pow_right (u + 1)
  have := hc.eq_one_of_dvd ⟨m, he'.symm⟩
  omega

def param (R α : ℚ) : ℚ := 1 / (R - 1) + α / R
def field (R x : ℚ) : ℚ := R * (x - 1 / (R - 1))
def fieldMax (R : ℚ) : ℚ := (R - 2) / (R - 1)

theorem param_field {R : ℚ} (hR : 2 ≤ R) (x : ℚ) :
    param R (field R x) = x := by
  have hp : 0 < R := by linarith
  unfold param field
  rw [mul_div_cancel_left₀ _ hp.ne']
  ring

theorem field_param {R : ℚ} (hR : 2 ≤ R) (α : ℚ) :
    field R (param R α) = α := by
  have hp : 0 < R := by linarith
  unfold param field
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hp.ne']

theorem valid_field {R : ℚ} (hR : 2 ≤ R) (x : ℚ) :
    Valid R x ↔ |field R x| ≤ fieldMax R := by
  have hp : 0 < R := by linarith
  have hq : 0 < R - 1 := by linarith
  have hlo : K R - R * (1 / (R - 1)) = -fieldMax R := by
    unfold K fieldMax
    field_simp
    ring
  have hhi : 2 - R * (1 / (R - 1)) = fieldMax R := by
    unfold fieldMax
    field_simp
    ring
  rw [Valid, div_le_iff₀ hp, le_div_iff₀ hp, abs_le, field, mul_sub, mul_comm R x,
      ← hlo, ← hhi]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem valid_param {R : ℚ} (hR : 2 ≤ R) (α : ℚ) :
    Valid R (param R α) ↔ |α| ≤ fieldMax R := by
  rw [valid_field hR, field_param hR]

theorem field_order {R : ℚ} (hR : 2 ≤ R) (x y : ℚ) :
    field R x < field R y ↔ x < y := by
  have hp : 0 < R := by linarith
  unfold field
  rw [mul_lt_mul_iff_of_pos_left hp, sub_lt_sub_iff_right]

theorem field_eq {R : ℚ} (hR : 2 ≤ R) (x y : ℚ) :
    field R x = field R y ↔ x = y := by
  constructor
  · intro h
    simpa only [param_field hR] using congrArg (param R) h
  · exact congrArg _

theorem field_sum_eq_zero {R : ℚ} (hR : 2 ≤ R) (x y : ℚ) :
    field R x + field R y = 0 ↔ x + y = K R := by
  have hp : 0 < R := by linarith
  have he : field R x + field R y = R * (x + y - K R) := by
    unfold field K
    ring
  rw [he, mul_eq_zero, or_iff_right hp.ne', sub_eq_zero]

structure State where
  S : ℕ
  hs : 2 ≤ S
  dyadic : ∃ p : ℕ, S = 2 ^ p
  a : ℚ
  b : ℚ
  va : Valid ((S : ℚ) ^ 2) a
  vb : Valid ((S : ℚ) ^ 2) b
  da : Den S a
  db : Den S b

namespace State

def R (d : State) : ℚ := (d.S : ℚ) ^ 2

theorem R_ge_four (d : State) : 4 ≤ d.R := by
  have h : (2 : ℚ) ≤ d.S := by exact_mod_cast d.hs
  unfold R
  nlinarith

theorem R_ge_two (d : State) : 2 ≤ d.R := by linarith [d.R_ge_four]

theorem no_tie (d : State) : d.a + d.b ≠ K d.R :=
  (d.da.add d.db).no_tie d.hs d.dyadic

theorem no_field_tie (d : State) : field d.R d.a + field d.R d.b ≠ 0 :=
  fun h => d.no_tie ((field_sum_eq_zero d.R_ge_two d.a d.b).mp h)

theorem root_param (flip : Bool) : reflect 2 (param 2 0) flip = 1 := by
  cases flip <;> norm_num [reflect, param, K]

private theorem first_valid : Valid 2 1 := by norm_num [Valid, K]

private theorem first_den (i : ℕ) : Den 2 (1 / 2 ^ i) := by
  have h : Den 2 1 := ⟨0, 1, by norm_num⟩
  simpa using h.divide ⟨1, by norm_num⟩ i

def first (i j : ℕ) (hi : Step i) (hj : Step j) : State where
  S := 2
  hs := by decide
  dyadic := ⟨1, by decide⟩
  a := 1 / 2 ^ i
  b := 1 / 2 ^ j
  va := by simpa using first_valid.scale (by norm_num) hi
  vb := by simpa using first_valid.scale (by norm_num) hj
  da := first_den i
  db := first_den j

theorem first_R (i j : ℕ) (hi : Step i) (hj : Step j) :
    (first i j hi hj).R = 4 := by norm_num [R, first]

theorem first_eq_iff (i j : ℕ) (hi : Step i) (hj : Step j) :
    (first i j hi hj).a = (first i j hi hj).b ↔ i = j := by
  change (1 : ℚ) / 2 ^ i = 1 / 2 ^ j ↔ i = j
  rw [first_valid.scale_eq_iff first_valid (by norm_num) hi hj]
  simp

theorem first_peak_eq_iff (i j : ℕ) (hi : Step i) (hj : Step j) :
    let p := first (3 - i) (3 - j) hi.other hj.other
    p.a = p.b ↔ i = j := by
  dsimp only
  rw [first_eq_iff]
  unfold Step at hi hj
  omega

private theorem sq_ge_two (d : State) : 2 ≤ d.S ^ 2 := by
  have h := d.hs
  nlinarith

private theorem sq_dyadic (d : State) : ∃ p : ℕ, d.S ^ 2 = 2 ^ p := by
  obtain ⟨p, hp⟩ := d.dyadic
  exact ⟨p * 2, by rw [hp, pow_mul]⟩

private theorem den_next (d : State) {x : ℚ} (hx : Valid d.R x)
    (hd : Den d.S x) (flip : Bool) (i : ℕ) :
    Den (d.S ^ 2) (reflect d.R x flip / d.R ^ i) := by
  have h : Den (d.S ^ 2) (reflect d.R x flip) := by
    cases flip
    · exact hd.upgrade
    · have hle : x ≤ K (↑(d.S ^ 2 : ℕ)) := by
        rw [Nat.cast_pow]
        exact (hx.lt_K d.R_ge_two).le
      have h' := hd.upgrade.complement d.sq_ge_two hle
      rw [Nat.cast_pow] at h'
      exact h'
  have h' := h.divide d.sq_dyadic i
  rw [Nat.cast_pow] at h'
  exact h'

def child (d : State) (flip : Bool) (i j : ℕ)
    (hi : Step i) (hj : Step j) : State where
  S := d.S ^ 2
  hs := d.sq_ge_two
  dyadic := d.sq_dyadic
  a := reflect d.R d.a flip / d.R ^ i
  b := reflect d.R d.b flip / d.R ^ j
  va := by
    rw [Nat.cast_pow]
    exact (d.va.reflected d.R_ge_two flip).scale d.R_ge_two hi
  vb := by
    rw [Nat.cast_pow]
    exact (d.vb.reflected d.R_ge_two flip).scale d.R_ge_two hj
  da := d.den_next d.va d.da flip i
  db := d.den_next d.vb d.db flip j

theorem child_R (d : State) (flip : Bool) (i j : ℕ) (hi : Step i) (hj : Step j) :
    (d.child flip i j hi hj).R = d.R ^ 2 := by
  simp only [child, R, Nat.cast_pow]

theorem child_eq_iff (d : State) (flip : Bool) (i j : ℕ) (hi : Step i) (hj : Step j) :
    (d.child flip i j hi hj).a = (d.child flip i j hi hj).b ↔
      d.a = d.b ∧ i = j := by
  change reflect d.R d.a flip / d.R ^ i = reflect d.R d.b flip / d.R ^ j ↔ _
  have ha : Valid d.R d.a := d.va
  have hb : Valid d.R d.b := d.vb
  rw [(ha.reflected d.R_ge_two flip).scale_eq_iff
       (hb.reflected d.R_ge_two flip) d.R_ge_two hi hj, reflect_eq_iff]

theorem peak_eq_iff (d : State) (i j : ℕ) (hi : Step i) (hj : Step j) :
    let p := d.child true (3 - i) (3 - j) hi.other hj.other
    p.a = p.b ↔ d.a = d.b ∧ i = j := by
  dsimp only
  rw [child_eq_iff]
  apply and_congr Iff.rfl
  unfold Step at hi hj
  omega

end State
end RCBoundary
end

/- RCComplement -/
section
namespace RCProduct
open RCEnergy
open RCBoundary (field K)

variable {n : ℕ}

theorem neg_sign {z : Sign n} (hz : IsSign z) : IsSign (-z) := by
  intro i j hij
  rcases hz i j hij with he | he <;> simp [he]

theorem neg_H (t α β : ℚ) (z : Sign n) :
    H t (-α) (-β) (-z) = H t α β z := by
  unfold H
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.neg_apply]
    split <;> ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.neg_apply]
    split <;> ring

theorem neg_maximal {t α β : ℚ} {z : Sign n} (hz : Maximal t α β z) :
    Maximal t (-α) (-β) (-z) := by
  refine ⟨neg_sign hz.1, ?_⟩
  intro w hw
  have h := hz.2 _ (neg_sign hw)
  rw [← neg_H t α β (-w), neg_neg] at h
  rw [neg_H]
  exact h

theorem param_eq {R : ℚ} (hR : 2 ≤ R) (x : ℚ) :
    param R (field R x) = x :=
  RCBoundary.param_field hR x

theorem field_complement (R x : ℚ) :
    field R (K R - x) = -field R x := by
  unfold field K
  ring

theorem score_diff_field {R : ℚ} (hR : 2 ≤ R) (a b : ℚ)
    {z w : Sign n} (hz : IsSign z) (hw : IsSign w) :
    score R a b z - score R a b w =
    R^(n-1) * (1/R * (1/R)) *
    (H (1/R) (field R a) (field R b) z - H (1/R) (field R a) (field R b) w) := by
  simpa only [param_eq hR] using score_diff_all hR (field R a) (field R b) hz hw

theorem score_le_iff_field {R : ℚ} (hR : 2 ≤ R) (a b : ℚ)
    {z w : Sign n} (hz : IsSign z) (hw : IsSign w) :
    score R a b z ≤ score R a b w ↔
    H (1/R) (field R a) (field R b) z ≤ H (1/R) (field R a) (field R b) w := by
  simpa only [param_eq hR] using score_le_iff_all hR (field R a) (field R b) hz hw

theorem maximal_iff_field {R : ℚ} (hR : 2 ≤ R) (a b : ℚ) {z : Sign n} :
    Maximal (1/R) (field R a) (field R b) z ↔
    IsSign z ∧ ∀ w : Sign n, IsSign w → score R a b w ≤ score R a b z := by
  simpa only [param_eq hR] using maximal_iff_score (z := z) hR (field R a) (field R b)

theorem score_diff_complement {R : ℚ} (hR : 2 ≤ R) (a b : ℚ)
    {z w : Sign n} (hz : IsSign z) (hw : IsSign w) :
    score R a b z - score R a b w =
    score R (K R - a) (K R - b) (-z) - score R (K R - a) (K R - b) (-w) := by
  rw [score_diff_field hR a b hz hw,
    score_diff_field hR _ _ (neg_sign hz) (neg_sign hw), field_complement, field_complement,
    neg_H, neg_H]

end RCProduct
end

/- RCTurns -/
section
namespace RCTurns

def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: t => subs t ++ (subs t).map (a :: ·)

theorem subs_map {α β : Type} (f : α → β) (xs : List α) :
    subs (xs.map f) = (subs xs).map (List.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [subs, ih, List.map_map, Function.comp_def]

theorem mem_subs {α : Type} {ys xs : List α} : ys ∈ subs xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [subs]
  | cons x xs ih =>
    simp only [subs, List.mem_append, List.mem_map, List.sublist_cons_iff, ih]
    exact or_congr Iff.rfl (exists_congr fun _ => by simp [eq_comm, and_comm])

private theorem nodup_cons_map {α : Type} (a : α) {xs : List (List α)} (h : xs.Nodup) :
    (xs.map (a :: ·)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    simp [List.nodup_cons, h1, ih h2]

theorem nodup_subs {α : Type} {xs : List α} (h : xs.Nodup) : (subs xs).Nodup := by
  induction xs with
  | nil => simp [subs]
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    rw [subs, List.nodup_append]
    refine ⟨ih h2, nodup_cons_map x (ih h2), ?_⟩
    intro a ha b hb e
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    subst a
    exact h1 ((mem_subs.mp ha).subset (by simp))

theorem length_subs {α : Type} (xs : List α) : (subs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [subs, ih, Nat.pow_succ, Nat.mul_two]

def turns : List Nat → Nat
  | a :: b :: c :: t =>
    (if (a < b ∧ c < b) ∨ (b < a ∧ b < c) then 1 else 0) + turns (b :: c :: t)
  | _ => 0

def totalRuns (l : List Nat) : Nat :=
  ((subs l).map fun s => if 3 ≤ s.length then 1 + turns s else 0).sum

def turn (a b c : Nat) : Nat :=
  if (a < b ∧ c < b) ∨ (b < a ∧ b < c) then 1 else 0

def sumOver {α : Type} (xs : List α) (F : α → Nat) : Nat := (xs.map F).sum

theorem over_add {α : Type} (xs : List α) (F G : α → Nat) :
    sumOver xs (fun s => F s + G s) = sumOver xs F + sumOver xs G := by
  induction xs with
  | nil => simp [sumOver]
  | cons a t ih => simp only [sumOver, List.map_cons, List.sum_cons] at *; omega

theorem over_mul {α : Type} (xs : List α) (F : α → Nat) (d : Nat) :
    d * sumOver xs F = sumOver xs (fun s => d * F s) := by
  induction xs with
  | nil => simp [sumOver]
  | cons a t ih => simp only [sumOver, List.map_cons, List.sum_cons, Nat.mul_add] at *; rw [ih]

theorem over_const {α : Type} (xs : List α) (d : Nat) :
    sumOver xs (fun _ => d) = xs.length * d := by
  induction xs with
  | nil => simp [sumOver]
  | cons a t ih =>
    simp only [sumOver, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem over_congr {α : Type} (xs : List α) {F G : α → Nat} (h : ∀ s, F s = G s) :
    sumOver xs F = sumOver xs G := by rw [funext h]

theorem split {α : Type} (a : α) (t : List α) (F : List α → Nat) :
    sumOver (subs (a :: t)) F = sumOver (subs t) F + sumOver (subs t) (fun s => F (a :: s)) := by
  simp [sumOver, subs, List.map_map, Function.comp_def]

def thirds (a b : Nat) : List Nat → Nat
  | [] => 0
  | c :: t => 2 ^ t.length * turn a b c + thirds a b t

def pairs (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: t => thirds a b t + pairs a t

def weighted : List Nat → Nat
  | [] => 0
  | a :: t => pairs a t + 2 * weighted t

def closing (a b : Nat) : List Nat → Nat
  | [] => 0
  | c :: _ => turn a b c

def opening (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: t => closing a b t

theorem turns_cons (a : Nat) (t : List Nat) :
    turns (a :: t) = opening a t + turns t := by
  cases t with
  | nil => rfl
  | cons b u =>
    cases u with
    | nil => rfl
    | cons c v => rw [turns]; rfl

theorem over_closing (a b : Nat) (xs : List Nat) :
    sumOver (subs xs) (closing a b) = thirds a b xs := by
  induction xs with
  | nil => rfl
  | cons c t ih =>
    rw [split, ih, thirds]
    change _ + sumOver (subs t) (fun _ => turn a b c) = _
    rw [over_const, length_subs, Nat.add_comm]

theorem over_opening (a : Nat) (xs : List Nat) :
    sumOver (subs xs) (opening a) = pairs a xs := by
  induction xs with
  | nil => rfl
  | cons b t ih =>
    rw [split, ih, pairs]
    change _ + sumOver (subs t) (closing a b) = _
    rw [over_closing, Nat.add_comm]

theorem over_turns (xs : List Nat) :
    sumOver (subs xs) turns = weighted xs := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    rw [split, over_congr (subs t) (turns_cons a), over_add, over_opening, ih, weighted]
    omega

def short (k : Nat) (xs : List Nat) : Nat :=
  sumOver (subs xs) (fun s => if s.length < k then 1 else 0)

theorem short_succ (k a : Nat) (xs : List Nat) :
    short (k+1) (a :: xs) = short (k+1) xs + short k xs := by
  unfold short
  rw [split]
  simp

theorem short_zero (xs : List Nat) : short 0 xs = 0 := by
  unfold short
  simp only [Nat.not_lt_zero, ↓reduceIte]
  rw [over_const, Nat.mul_zero]

theorem short_one (xs : List Nat) : short 1 xs = 1 := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [short_succ 0, short_zero, ih]

theorem short_two (xs : List Nat) : short 2 xs = 1 + xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [short_succ 1, short_one, ih, List.length_cons]; omega

def chooseTwo : Nat → Nat
  | 0 => 0
  | n+1 => chooseTwo n + n

theorem short_three (xs : List Nat) :
    short 3 xs = 1 + xs.length + chooseTwo xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [short_succ 2, short_two, ih, List.length_cons, chooseTwo]; omega

theorem twice_chooseTwo (n : Nat) : 2 * chooseTwo n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chooseTwo, Nat.succ_mul, Nat.mul_succ]; omega

theorem short_turns (xs : List Nat) (h : xs.length < 3) : turns xs = 0 := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | _ :: _ :: _ :: _ => simp at h; omega

theorem add_short (xs : List Nat) :
    totalRuns xs + short 3 xs = 2 ^ xs.length + weighted xs := by
  have h (s : List Nat) :
      (if 3 ≤ s.length then 1 + turns s else 0) +
      (if s.length < 3 then 1 else 0) = 1 + turns s := by
    by_cases h : s.length < 3
    · simp [h, Nat.not_le.mpr h, short_turns s h]
    · simp [h, Nat.le_of_not_lt h]
  unfold totalRuns short
  change sumOver (subs xs) (fun s => if 3 ≤ s.length then 1 + turns s else 0) + _ = _
  rw [← over_add, over_congr _ h, over_add _ (fun _ => 1) turns, over_const, length_subs,
      Nat.mul_one, over_turns]

def base (n : Nat) : Nat := 2 ^ n - (1 + n + chooseTwo n)

theorem short_le (xs : List Nat) : short 3 xs ≤ 2 ^ xs.length := by
  suffices ∀ ls : List (List Nat),
      sumOver ls (fun s => if s.length < 3 then 1 else 0) ≤ ls.length by
    simpa [short, length_subs] using this (subs xs)
  intro ls
  induction ls with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [sumOver, List.map_cons, List.sum_cons, List.length_cons] at *
    split <;> omega

theorem totalRuns_eq_weighted (xs : List Nat) :
    totalRuns xs = base xs.length + weighted xs := by
  have h := add_short xs
  have l := short_le xs
  rw [short_three] at h l
  unfold base
  omega

def sumOn (start stop : Nat) (F : Nat → Nat) : Nat :=
  sumOver (List.range' start (stop - start)) F

theorem sumOn_empty (p n : Nat) (h : n ≤ p) (F : Nat → Nat) : sumOn p n F = 0 := by
  simp [sumOn, sumOver, Nat.sub_eq_zero_of_le h]

theorem sumOn_step (p n : Nat) (h : p < n) (F : Nat → Nat) :
    sumOn p n F = F p + sumOn (p+1) n F := by
  unfold sumOn sumOver
  rw [show n - p = n - (p + 1) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons]

theorem sumOn_mul (p n d : Nat) (F : Nat → Nat) :
    d * sumOn p n F = sumOn p n (fun i => d * F i) :=
  over_mul _ F d

def tripleSum (n : Nat) (f : Nat → Nat) : Nat :=
  sumOn 0 n fun i =>
    sumOn (i+1) n fun j =>
      sumOn (j+1) n fun k =>
        2 ^ (i + (n - (k+1))) * turn (f i) (f j) (f k)

private def word (p m : Nat) (f : Nat → Nat) := (List.range' p m).map f

private theorem word_succ (p m : Nat) (f : Nat → Nat) :
    word p (m+1) f = f p :: word (p+1) m f := by
  simp [word, List.range'_succ]

private theorem thirds_word (f : Nat → Nat) (a b p m : Nat) :
    thirds a b (word p m f) =
      sumOn p (p+m) fun k => 2 ^ (p+m-(k+1)) * turn a b (f k) := by
  induction m generalizing p with
  | zero => rw [sumOn_empty _ _ (by omega)]; rfl
  | succ m ih =>
    rw [word_succ, thirds, ih, sumOn_step p _ (by omega)]
    simp [word, show p + (m+1) = p+1+m by omega]

private theorem pairs_word (f : Nat → Nat) (a p m : Nat) :
    pairs a (word p m f) =
      sumOn p (p+m) fun j =>
        sumOn (j+1) (p+m) fun k => 2 ^ (p+m-(k+1)) * turn a (f j) (f k) := by
  induction m generalizing p with
  | zero => rw [sumOn_empty _ _ (by omega)]; rfl
  | succ m ih =>
    rw [word_succ, pairs, ih, thirds_word, sumOn_step p _ (by omega)]
    rw [show p + (m+1) = p+1+m by omega]

private theorem weighted_word (f : Nat → Nat) (p m : Nat) :
    2 ^ p * weighted (word p m f) =
      sumOn p (p+m) fun i =>
        sumOn (i+1) (p+m) fun j =>
          sumOn (j+1) (p+m) fun k =>
            2 ^ (i + (p+m-(k+1))) * turn (f i) (f j) (f k) := by
  induction m generalizing p with
  | zero => rw [sumOn_empty _ _ (by omega)]; simp [word, weighted]
  | succ m ih =>
    rw [word_succ, weighted, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, ih, pairs_word,
        sumOn_step p _ (by omega), show p + (m+1) = p+1+m by omega]
    simp only [sumOn_mul, Nat.pow_add, Nat.mul_assoc]

theorem totalRuns_range (n : Nat) (f : Nat → Nat) :
    totalRuns ((List.range n).map f) = base n + tripleSum n f := by
  rw [totalRuns_eq_weighted, List.length_map, List.length_range]
  have h := weighted_word f 0 n
  simp only [word, Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h
  rw [List.range_eq_range', h]
  rfl

def extend {n : Nat} (f : Fin n → Nat) (i : Nat) : Nat :=
  if h : i < n then f ⟨i,h⟩ else 0

theorem totalRuns_finRange {n : Nat} (f : Fin n → Nat) :
    totalRuns ((List.finRange n).map f) = base n + tripleSum n (extend f) := by
  have hw : (List.finRange n).map f = (List.range n).map (extend f) := by
    apply List.ext_getElem (by simp)
    intro i hx hy
    have hi : i < n := by simpa using hy
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_finRange]
    simp [extend, hi]
  rw [hw, totalRuns_range]

private theorem turns_word (f : Nat → Nat) (p m : Nat) :
    turns (word p m f) = sumOn p (p + (m-2))
      (fun i => turn (f i) (f (i+1)) (f (i+2))) := by
  induction m generalizing p with
  | zero => rw [sumOn_empty _ _ (by omega)]; rfl
  | succ m ih =>
    cases m with
    | zero => rw [sumOn_empty _ _ (by omega)]; rfl
    | succ m =>
      cases m with
      | zero => rw [sumOn_empty _ _ (by omega)]; rfl
      | succ m =>
        rw [word_succ, turns_cons, ih, sumOn_step p _ (by omega),
            show p + (m.succ.succ.succ - 2) = p+1 + (m.succ.succ - 2) by omega]
        rw [word_succ, word_succ]
        rfl

theorem turns_range (n : Nat) (f : Nat → Nat) :
    turns ((List.range n).map f) = sumOn 0 (n-2)
      (fun i => turn (f i) (f (i+1)) (f (i+2))) := by
  simpa only [word, List.range_eq_range', Nat.zero_add] using turns_word f 0 n

def isumOn (start stop : Nat) (F : Nat → Int) : Int :=
  ((List.range' start (stop - start)).map F).sum

def orientation (a b : Nat) : Int := if a < b then 1 else -1

def signedEnergy (n : Nat) (f : Nat → Nat) : Int :=
  isumOn 0 n fun i =>
    isumOn (i+1) n fun j =>
      isumOn (j+1) n fun k =>
        -(2 : Int) ^ (i + (n - (k+1))) *
          (orientation (f i) (f j) * orientation (f j) (f k))

def mass (n : Nat) : Int :=
  isumOn 0 n fun i =>
    isumOn (i+1) n fun j =>
      isumOn (j+1) n fun k => (2 : Int) ^ (i + (n - (k+1)))

private theorem twice_sum_int (p n : Nat) (F : Nat → Nat) :
    (2 : Int) * ↑(sumOn p n F) = isumOn p n (fun x => 2 * ↑(F x)) := by
  unfold sumOn sumOver isumOn
  induction List.range' p (n - p) with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.mul_add, ih]

private theorem isumOn_congr_add (p n : Nat) (X Y Z : Nat → Int)
    (h : ∀ i, p ≤ i → i < n → X i = Y i + Z i) :
    isumOn p n X = isumOn p n Y + isumOn p n Z := by
  have hm : (List.range' p (n-p)).map X =
      (List.range' p (n-p)).map (fun i => Y i + Z i) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨j,hj,hij⟩ := List.mem_range'.mp hi
    simp only [Nat.one_mul] at hij
    exact h i (by omega) (by omega)
  unfold isumOn
  rw [hm]
  induction List.range' p (n - p) with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega

theorem turn_sign (a b c : Nat) (ab : a ≠ b) (bc : b ≠ c) :
    (2 : Int) * ↑(turn a b c) = 1 - orientation a b * orientation b c := by
  rcases Nat.lt_or_gt_of_ne ab with h | h <;>
    rcases Nat.lt_or_gt_of_ne bc with g | g <;>
    simp [turn, orientation, h, g, Nat.not_lt_of_ge (Nat.le_of_lt h),
      Nat.not_lt_of_ge (Nat.le_of_lt g)]

theorem twice_tripleSum_signed (n : Nat) (f : Nat → Nat)
    (hd : ∀ i j, i < j → j < n → f i ≠ f j) :
    (2 : Int) * ↑(tripleSum n f) = mass n + signedEnergy n f := by
  unfold tripleSum mass signedEnergy
  simp only [twice_sum_int]
  apply isumOn_congr_add
  intro i _ hi
  apply isumOn_congr_add
  intro j ij hj
  apply isumOn_congr_add
  intro k jk hk
  rw [Int.natCast_mul, Int.natCast_pow, Int.mul_left_comm,
      turn_sign _ _ _ (hd i j ij hj) (hd j k jk hk)]
  rw [Int.mul_sub, Int.mul_one, Int.neg_mul, Int.sub_eq_add_neg]
  rfl

theorem twice_totalRuns_signed {n : Nat} (f : Fin n → Nat)
    (hf : ∀ i j, f i = f j → i = j) :
    (2 : Int) * ↑(totalRuns ((List.finRange n).map f)) =
      2 * ↑(base n) + mass n + signedEnergy n (extend f) := by
  have hd : ∀ i j, i < j → j < n → extend f i ≠ extend f j := by
    intro i j hij hj h
    have hi : i < n := Nat.lt_trans hij hj
    simp [extend, hi, hj] at h
    have e := congrArg Fin.val (hf _ _ h)
    exact Nat.ne_of_lt hij e
  rw [totalRuns_finRange, Int.natCast_add, Int.mul_add, twice_tripleSum_signed _ _ hd,
      Int.add_assoc]

theorem totalRuns_le_iff_signedEnergy_le {n : Nat} (f g : Fin n → Nat)
    (hf : ∀ i j, f i = f j → i = j) (hg : ∀ i j, g i = g j → i = j) :
    totalRuns ((List.finRange n).map f) ≤ totalRuns ((List.finRange n).map g) ↔
    signedEnergy n (extend f) ≤ signedEnergy n (extend g) := by
  have a := twice_totalRuns_signed f hf
  have b := twice_totalRuns_signed g hg
  omega

end RCTurns
end

/- RCIndexed -/
section
namespace RCTurns

theorem increasing_ext {n : Nat} {xs ys : List (Fin n)}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (mem : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (List.not_mem_nil ((mem y).mpr (by simp))).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (List.not_mem_nil ((mem x).mp (by simp))).elim
    | cons y ys =>
      obtain ⟨hxl, hxt⟩ := List.pairwise_cons.mp hx
      obtain ⟨hyl, hyt⟩ := List.pairwise_cons.mp hy
      have hxy : x = y := by
        by_cases h : x = y
        · exact h
        · have h1 := hxl y ((List.mem_cons.mp ((mem y).mpr (by simp))).resolve_left (Ne.symm h))
          have h2 := hyl x ((List.mem_cons.mp ((mem x).mp (by simp))).resolve_left h)
          omega
      subst y
      congr 1
      apply ih hxt hyt
      intro i
      by_cases hix : i = x
      · subst i
        have hn₁ : x ∉ xs := fun h => Nat.lt_irrefl _ (hxl x h)
        have hn₂ : x ∉ ys := fun h => Nat.lt_irrefl _ (hyl x h)
        simp [hn₁, hn₂]
      · simpa [hix] using mem i

theorem mem_subs_range {n : Nat} (xs : List (Fin n)) :
    xs ∈ subs (List.finRange n) ↔ xs.Pairwise (· < ·) := by
  constructor
  · exact fun h => List.Pairwise.sublist (mem_subs.mp h) (List.pairwise_lt_finRange n)
  · intro h
    let f := fun i => decide (i ∈ xs)
    have hs := List.Pairwise.filter f (List.pairwise_lt_finRange n)
    have eq : xs = (List.finRange n).filter f := increasing_ext h hs (by
      intro i
      simp [f, List.mem_finRange])
    exact mem_subs.mpr (eq ▸ List.filter_sublist)

theorem indexed_subs {I : Type} {n : Nat} (idx : List I) (g : I → List (Fin n))
    (hn : idx.Nodup) (hi : ∀ {i j}, g i = g j → i = j)
    (hs : ∀ i, (g i).Pairwise (· < ·))
    (hc : ∀ l : List (Fin n), ∃ i ∈ idx, ∀ j, j ∈ g i ↔ j ∈ l) :
    (idx.map g).Perm (subs (List.finRange n)) := by
  apply (List.perm_ext_iff_of_nodup
    (List.Pairwise.map g (fun _ _ h e => h (hi e)) hn)
    (nodup_subs (List.nodup_finRange n))).mpr
  intro l
  rw [mem_subs_range, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact hs i
  · intro h
    obtain ⟨i, hi', hmem⟩ := hc l
    exact ⟨i, hi', increasing_ext (hs i) h hmem⟩

private theorem permNatSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem indexed_sum {I : Type} {n : Nat} (idx : List I) (g : I → List (Fin n))
    (hn : idx.Nodup) (hi : ∀ {i j}, g i = g j → i = j)
    (hs : ∀ i, (g i).Pairwise (· < ·))
    (hc : ∀ l : List (Fin n), ∃ i ∈ idx, ∀ j, j ∈ g i ↔ j ∈ l)
    (f : Fin n → Nat) :
    (idx.map fun i => if 3 ≤ (g i).length then 1 + turns ((g i).map f) else 0).sum =
      totalRuns ((List.finRange n).map f) := by
  have p := indexed_subs idx g hn hi hs hc
  unfold totalRuns
  rw [subs_map]
  have h := permNatSum (p.map (fun l => if 3 ≤ l.length then 1 + turns (l.map f) else 0))
  simpa [List.map_map,Function.comp_def] using h

end RCTurns
end

/- RCCount -/
section
namespace RCCount

def f (m : Nat) : Nat :=
  if m ≤ 1 then 0
  else if m = 2 then 1
  else if m % 2 = 0 then 2
  else 1 + f (m / 2 - 1) + f (m / 2)
termination_by m
decreasing_by all_goals omega

@[simp] theorem f_zero : f 0 = 0 := by rw [f]; decide
@[simp] theorem f_one : f 1 = 0 := by rw [f]; decide
@[simp] theorem f_two : f 2 = 1 := by rw [f]; decide

theorem f_even (s : Nat) (hs : 2 ≤ s) : f (2 * s) = 2 := by
  rw [f]
  split
  · omega
  split
  · omega
  split <;> omega

theorem f_odd (s : Nat) (hs : 1 ≤ s) :
    f (2 * s + 1) = 1 + f (s - 1) + f s := by
  rw [f]
  split
  · omega
  split
  · omega
  split
  · omega
  rw [show (2 * s + 1) / 2 = s by omega]

theorem f_le (m : Nat) : f m ≤ m / 2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [f]
    split
    · omega
    split
    · omega
    split
    · omega
    have h₁ := ih (m / 2 - 1) (by omega)
    have h₂ := ih (m / 2) (by omega)
    omega

theorem odd_bound (k : Nat) (hk : 1 ≤ k) :
    2 + f (k - 1) + f k ≤ k + 1 := by
  have := f_le k
  have := f_le (k - 1)
  omega

def e (u : Nat) : Nat := 2 + f (u - 2) + f (u - 1)

theorem e_small (u : Nat) (lo : 2 ≤ u) (hi : u < 6) : e u = u := by
  have h₃ : f 3 = 1 := by simpa using f_odd 1 (by decide)
  have h₄ : f 4 = 2 := f_even 2 (by decide)
  have hu : u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases hu with rfl | rfl | rfl | rfl <;> simp [e, h₃, h₄]

theorem e_step (u : Nat) (hu : 6 ≤ u) : e u = 3 + e (u / 2) := by
  let s := u / 2 - 1
  have hs : 2 ≤ s := by unfold s; omega
  have he := f_even s hs
  have ho := f_odd s (by omega)
  unfold e
  have h₂ : u / 2 - 2 = s - 1 := by unfold s; omega
  rw [h₂, show u / 2 - 1 = s from rfl]
  by_cases h : u % 2 = 0
  · rw [show u - 2 = 2 * s by unfold s; omega,
        show u - 1 = 2 * s + 1 by unfold s; omega, he, ho]
    omega
  · rw [show u - 2 = 2 * s + 1 by unfold s; omega,
        show u - 1 = 2 * (s + 1) by unfold s; omega,
        f_even (s + 1) (by omega), ho]
    omega

def scale (u : Nat) := (u / 3).log2

theorem scale_spec (u : Nat) (hu : 3 ≤ u) :
    3 * 2 ^ scale u ≤ u ∧ u < 6 * 2 ^ scale u := by
  have lo := Nat.log2_self_le (n := u / 3) (by omega)
  have hi := Nat.lt_log2_self (n := u / 3)
  rw [Nat.pow_succ] at hi
  unfold scale
  omega

theorem scale_unique (u j : Nat) (lo : 3 * 2 ^ j ≤ u) (hi : u < 6 * 2 ^ j) :
    j = scale u := by
  have hj : 0 < 2 ^ j := Nat.pow_pos (by decide)
  obtain ⟨lo', hi'⟩ := scale_spec u (by omega)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro h
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt h)
    rw [Nat.pow_succ] at hp
    omega
  · apply Nat.le_of_not_lt
    intro h
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt h)
    rw [Nat.pow_succ] at hp
    omega

theorem e_closed (u j : Nat) (lo : 3 * 2 ^ j ≤ u) (hi : u < 6 * 2 ^ j) :
    e u = 3 * j + u / 2 ^ j := by
  induction j generalizing u with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at lo hi
    simp [e_small u (by omega) hi]
  | succ j ih =>
    rw [Nat.pow_succ] at lo hi
    have hp : 0 < 2 ^ j := Nat.pow_pos (by decide)
    rw [e_step u (by omega), ih (u / 2) (by omega) (by omega),
        Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2 (2 ^ j)]
    omega

theorem e_formula (u : Nat) (hu : 3 ≤ u) :
    e u = 3 * scale u + u / 2 ^ scale u := by
  obtain ⟨lo, hi⟩ := scale_spec u hu
  exact e_closed u (scale u) lo hi

theorem e_cubic (u : Nat) (hu : 3 ≤ u) :
    3 * 2 ^ e u ≤ u ^ 3 ∧ u ^ 3 < 8 * 2 ^ e u := by
  let j := scale u
  let b := 2 ^ j
  let q := u / b
  have hb : 0 < b := Nat.pow_pos (by decide)
  have hlo : 3 * b ≤ u := (scale_spec u hu).1
  have hhi : u < 6 * b := (scale_spec u hu).2
  have qlo : 3 ≤ q := (Nat.le_div_iff_mul_le hb).mpr hlo
  have qhi : q < 6 := (Nat.div_lt_iff_lt_mul hb).mpr hhi
  have hq : q = 3 ∨ q = 4 ∨ q = 5 := by omega
  have hq' : 3 * 2 ^ q ≤ q ^ 3 ∧ (q + 1) ^ 3 ≤ 8 * 2 ^ q := by
    rcases hq with h | h | h <;> rw [h] <;> decide
  have hpow : 2 ^ e u = 2 ^ q * b ^ 3 := by
    have he : e u = 3 * j + q := e_formula u hu
    rw [he, Nat.add_comm, Nat.pow_add, Nat.mul_comm 3 j, Nat.pow_mul]
  have l : q * b ≤ u := Nat.div_mul_le_self u b
  have r : u < (q + 1) * b :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self q)
  rw [hpow]
  constructor
  · calc
      _ = 3 * 2 ^ q * b ^ 3 := (Nat.mul_assoc ..).symm
      _ ≤ q ^ 3 * b ^ 3 := Nat.mul_le_mul_right _ hq'.1
      _ = (q * b) ^ 3 := (Nat.mul_pow ..).symm
      _ ≤ u ^ 3 := Nat.pow_le_pow_left l _
  · calc
      _ < ((q + 1) * b) ^ 3 := Nat.pow_lt_pow_left r (by decide)
      _ = (q + 1) ^ 3 * b ^ 3 := Nat.mul_pow ..
      _ ≤ 8 * 2 ^ q * b ^ 3 := Nat.mul_le_mul_right _ hq'.2
      _ = _ := Nat.mul_assoc ..

universe v

structure Recurrence {σ : Type v} (eqp : σ → Bool)
    (D : σ → Nat → Nat) (C : Nat → Nat) : Prop where
  empty : ∀ s, D s 0 = 1
  singleton : ∀ s, D s 1 = 1
  pair : ∀ s, D s 2 = if eqp s then 2 else 1
  even_child : ∀ s k, 2 ≤ k →
    ∃ l r, eqp l = false ∧ eqp r = false ∧
      D s (2 * k) = (if eqp s then 4 else 1) * D l (k - 1) * D r (k - 1)
  odd_child : ∀ s k, 1 ≤ k →
    ∃ l r, eqp l = eqp s ∧ eqp r = eqp s ∧
      D s (2 * k + 1) = (if eqp s then 2 else 1) * D l (k - 1) * D r k
  even_root : ∀ k, 2 ≤ k →
    ∃ l r, eqp l = false ∧ eqp r = false ∧
      C (2 * k) = 4 * D l (k - 1) * D r (k - 1)
  odd_root : ∀ k, 1 ≤ k →
    ∃ l r, eqp l = true ∧ eqp r = true ∧
      C (2 * k + 1) = 4 * D l (k - 1) * D r k

variable {σ : Type v} {eqp : σ → Bool} {D : σ → Nat → Nat} {C : Nat → Nat}

theorem descendant (h : Recurrence eqp D C) (s : σ) (m : Nat) :
    D s m = if eqp s then 2 ^ f m else 1 := by
  induction m using Nat.strongRecOn generalizing s with
  | ind m ih =>
    by_cases hm : m ≤ 2
    · have cases' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases cases' with rfl | rfl | rfl <;> simp [h.empty, h.singleton, h.pair]
    let k := m / 2
    have hk : k = m / 2 := rfl
    by_cases he : m % 2 = 0
    · have hk' : 2 ≤ k := by omega
      obtain ⟨l, r, hl, hr, hprod⟩ := h.even_child s k hk'
      rw [show m = 2 * k by omega, hprod, ih (k - 1) (by omega) l,
        ih (k - 1) (by omega) r, hl, hr, f_even k hk']
      cases eqp s <;> rfl
    · have hk' : 1 ≤ k := by omega
      obtain ⟨l, r, hl, hr, hprod⟩ := h.odd_child s k hk'
      rw [show m = 2 * k + 1 by omega, hprod, ih (k - 1) (by omega) l,
        ih k (by omega) r, hl, hr, f_odd k hk']
      cases eqp s <;> simp [Nat.pow_add]

theorem root_even (h : Recurrence eqp D C) (k : Nat) (hk : 2 ≤ k) :
    C (2 * k) = 4 := by
  obtain ⟨l, r, hl, hr, hprod⟩ := h.even_root k hk
  rw [hprod, descendant h l, descendant h r, hl, hr]
  rfl

theorem root_odd (h : Recurrence eqp D C) (k : Nat) (hk : 1 ≤ k) :
    C (2 * k + 1) = 2 ^ (2 + f (k - 1) + f k) := by
  obtain ⟨l, r, hl, hr, hprod⟩ := h.odd_root k hk
  rw [hprod, descendant h l, descendant h r, hl, hr,
    Nat.pow_add, Nat.pow_add]
  rfl

theorem root_odd_bound (h : Recurrence eqp D C) (k : Nat) (hk : 1 ≤ k) :
    C (2 * k + 1) ≤ 2 ^ (k + 1) := by
  rw [root_odd h k hk]
  exact Nat.pow_le_pow_right (by decide) (odd_bound k hk)

theorem root_exponent (h : Recurrence eqp D C) (u : Nat) (hu : 2 ≤ u) :
    C (2 * u - 1) = 2 ^ e u := by
  rw [show 2 * u - 1 = 2 * (u - 1) + 1 by omega, root_odd h (u - 1) (by omega),
      show u - 1 - 1 = u - 2 by omega]
  rfl

theorem root_closed (h : Recurrence eqp D C) (u j : Nat)
    (lo : 3 * 2 ^ j ≤ u) (hi : u < 6 * 2 ^ j) :
    C (2 * u - 1) = 2 ^ (3 * j + u / 2 ^ j) := by
  have hp : 0 < 2 ^ j := Nat.pow_pos (by decide)
  rw [root_exponent h u (by omega), e_closed u j lo hi]

theorem root_formula (h : Recurrence eqp D C) (u : Nat) (hu : 3 ≤ u) :
    C (2 * u - 1) = 2 ^ (3 * scale u + u / 2 ^ scale u) := by
  rw [root_exponent h u (by omega), e_formula u hu]

theorem root_cubic (h : Recurrence eqp D C) (u : Nat) (hu : 3 ≤ u) :
    3 * C (2 * u - 1) ≤ u ^ 3 ∧ u ^ 3 < 8 * C (2 * u - 1) := by
  rw [root_exponent h u (by omega)]
  exact e_cubic u hu

theorem reduce_counts (h : Recurrence eqp D C) :
    (∀ s m, D s m = if eqp s then 2 ^ f m else 1) ∧
    (∀ k, 2 ≤ k → C (2 * k) = 4) ∧
    (∀ k, 1 ≤ k → C (2 * k + 1) = 2 ^ (2 + f (k - 1) + f k)) ∧
    (∀ k, 1 ≤ k → C (2 * k + 1) ≤ 2 ^ (k + 1)) ∧
    (∀ u j, 3 * 2 ^ j ≤ u → u < 6 * 2 ^ j →
      C (2 * u - 1) = 2 ^ (3 * j + u / 2 ^ j)) ∧
    (∀ u, 3 ≤ u → 3 * C (2 * u - 1) ≤ u ^ 3 ∧ u ^ 3 < 8 * C (2 * u - 1)) :=
  ⟨descendant h, root_even h, root_odd h, root_odd_bound h, root_closed h, root_cubic h⟩

theorem main_of_recurrence (h : Recurrence eqp D C) : ∀ n : Nat, 3 ≤ n →
    ((∃ k : Nat, n = k + k) → C n = 4) ∧
    (∀ k : Nat, n = 2 * k + 1 → ∃ j : Nat, j ≤ k + 1 ∧ C n = 2 ^ j) := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    rw [show n = 2 * k by omega]
    exact root_even h k (by omega)
  · intro k hk
    subst n
    exact ⟨_, odd_bound k (by omega), root_odd h k (by omega)⟩

end RCCount
end

/- RCGoal -/
section
namespace OMA.S_opg_roller_coaster_permutations

theorem turns_list_eq (l : List ℕ) : turns l = RCTurns.turns l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: t => rw [turns, RCTurns.turns, turns_list_eq (b :: c :: t)]

def word {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map fun i => ((π i : Fin n) : ℕ)

@[simp] theorem word_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (word π).length = n := by simp [word]

theorem totalRuns_list_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    totalRuns π = RCTurns.totalRuns (word π) := by
  let u : Finset (Finset (Fin n)) := Finset.univ
  let g : Finset (Fin n) → List (Fin n) := fun S => S.sort (· ≤ ·)
  have hi : ∀ {i j}, g i = g j → i = j := by
    intro i j h
    ext x
    have hh : x ∈ g i ↔ x ∈ g j := by rw [h]
    simpa [g] using hh
  have hs : ∀ i, (g i).Pairwise (· < ·) :=
    fun i => List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort i)
  have hc : ∀ l : List (Fin n), ∃ i ∈ u.toList, ∀ j, j ∈ g i ↔ j ∈ l := by
    intro l
    exact ⟨l.toFinset, by simp [u], fun j => by simp [g]⟩
  let f : Fin n → ℕ := fun i => (π i).val
  have h := RCTurns.indexed_sum u.toList g u.nodup_toList hi hs hc f
  rw [Finset.sum_map_toList] at h
  unfold totalRuns
  rw [Finset.sum_filter]
  simpa only [u, g, f, Finset.length_sort, word, subseq, turns_list_eq] using h

theorem totalRuns_weighted {n : ℕ} (π : Equiv.Perm (Fin n)) :
    totalRuns π = RCTurns.base n + RCTurns.weighted (word π) := by
  rw [totalRuns_list_eq, RCTurns.totalRuns_eq_weighted, word_length]

theorem mem_RC_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ RC n ↔ ∀ τ : Equiv.Perm (Fin n),
      RCTurns.weighted (word τ) ≤ RCTurns.weighted (word π) := by
  classical
  simp [RC, totalRuns_weighted]

noncomputable def weightedRC (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun π => ∀ τ : Equiv.Perm (Fin n),
    RCTurns.weighted (word τ) ≤ RCTurns.weighted (word π)

theorem RC_eq_weighted (n : ℕ) : RC n = weightedRC n := by
  classical
  ext π
  simp [weightedRC, mem_RC_iff]

theorem catalogue_of_recurrence {σ : Type} {eqp : σ → Bool} {D : σ → ℕ → ℕ}
    (h : RCCount.Recurrence eqp D (fun n => (weightedRC n).card)) :
    ∀ n : ℕ, 3 ≤ n →
    (Even n → (RC n).card = 4) ∧
    (∀ k : ℕ, n = 2 * k + 1 → ∃ j : ℕ, j ≤ k + 1 ∧ (RC n).card = 2 ^ j) := by
  intro n hn
  rw [RC_eq_weighted]
  exact RCCount.main_of_recurrence h n hn

end OMA.S_opg_roller_coaster_permutations
end

/- RCRank -/
section
namespace RCRank
abbrev P (n : Nat) := Equiv.Perm (Fin n)
abbrev Slot (l r : Nat) := Fin l ⊕ Fin 2 ⊕ Fin r
abbrev Layout (n l r : Nat) := Slot l r ≃ Fin n
abbrev Choices (l r : Nat) := P 2 × P l × P r
variable {l r n m : Nat}

theorem perm_eq_of_strict {π τ : P n}
    (h : ∀ i j, π i < π j → τ i < τ j) : π = τ := by
  have hm : StrictMono (fun i => τ (π.symm i)) := by
    intro i j hij
    exact h _ _ (by simpa using hij)
  apply Equiv.ext
  intro i
  have hi := congrFun hm.eq_id (π i)
  simpa using hi.symm

noncomputable def standard (f : Fin m → Fin n) (hf : Function.Injective f) : P m := by
  classical
  let e := Equiv.ofInjective f hf
  letI : Fintype (Set.range f) := Fintype.ofEquiv (Fin m) e
  have hc : Fintype.card (Set.range f) = m :=
    (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  exact e.trans (Fintype.orderIsoFinOfCardEq _ hc).symm.toEquiv

theorem standard_lt (f : Fin m → Fin n) (hf : Function.Injective f) (i j : Fin m) :
    standard f hf i < standard f hf j ↔ f i < f j := by
  classical
  unfold standard
  simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.lt_iff_lt]
  rfl

def low (L : Layout n l r) (i : Fin l) := L (.inl i)
def mid (L : Layout n l r) (i : Fin 2) := L (.inr (.inl i))
def high (L : Layout n l r) (i : Fin r) := L (.inr (.inr i))

theorem low_inj (L : Layout n l r) : Function.Injective (low L) := by
  intro i j h
  exact Sum.inl.inj (L.injective h)
theorem mid_inj (L : Layout n l r) : Function.Injective (mid L) := by
  intro i j h
  exact Sum.inl.inj (Sum.inr.inj (L.injective h))
theorem high_inj (L : Layout n l r) : Function.Injective (high L) := by
  intro i j h
  exact Sum.inr.inj (Sum.inr.inj (L.injective h))

def Separated (L : Layout n l r) (π : P n) : Prop :=
  (∀ i j, π (low L i) < π (mid L j)) ∧
  (∀ i j, π (mid L i) < π (high L j))

theorem Separated.low_high {L : Layout n l r} {π : P n} (h : Separated L π)
    (i : Fin l) (j : Fin r) : π (low L i) < π (high L j) :=
  lt_trans (h.1 i 0) (h.2 0 j)

theorem length_layout (L : Layout n l r) : l + 2 + r = n := by
  have h := Fintype.card_congr L
  simpa [Slot, Nat.add_assoc] using h

def rankFun (h : l + 2 + r = n) : Slot l r → Fin n
  | .inl i => ⟨i.val, by omega⟩
  | .inr (.inl i) => ⟨l + i.val, by omega⟩
  | .inr (.inr i) => ⟨l + 2 + i.val, by omega⟩

theorem rankFun_inj (h : l + 2 + r = n) : Function.Injective (rankFun h) := by
  rintro (i | i | i) (j | j | j) he
  all_goals simp [rankFun, Fin.ext_iff] at *
  all_goals omega

noncomputable def rankEquiv (h : l + 2 + r = n) : Slot l r ≃ Fin n :=
  Equiv.ofBijective (rankFun h) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rankFun_inj h, by simpa [Slot, Nat.add_assoc] using h⟩)

noncomputable def join (L : Layout n l r) (v : Choices l r) : P n :=
  L.symm.trans ((Equiv.sumCongr v.2.1 (Equiv.sumCongr v.1 v.2.2)).trans
    (rankEquiv (length_layout L)))

@[simp] theorem join_low (L : Layout n l r) (v : Choices l r) (i : Fin l) :
    (join L v (low L i)).val = (v.2.1 i).val := by
  simp [join, low, rankEquiv, rankFun]

@[simp] theorem join_mid (L : Layout n l r) (v : Choices l r) (i : Fin 2) :
    (join L v (mid L i)).val = l + (v.1 i).val := by
  simp [join, mid, rankEquiv, rankFun]

@[simp] theorem join_high (L : Layout n l r) (v : Choices l r) (i : Fin r) :
    (join L v (high L i)).val = l + 2 + (v.2.2 i).val := by
  simp [join, high, rankEquiv, rankFun]

theorem join_sep (L : Layout n l r) (v : Choices l r) :
    Separated L (join L v) := by
  constructor <;> intro i j <;> simp only [Fin.lt_def, join_low, join_mid, join_high] <;> omega

noncomputable def cut (L : Layout n l r) (π : P n) : Choices l r :=
  (standard (π ∘ mid L) (π.injective.comp (mid_inj L)),
   standard (π ∘ low L) (π.injective.comp (low_inj L)),
   standard (π ∘ high L) (π.injective.comp (high_inj L)))

@[simp] theorem cut_mid (L : Layout n l r) (π : P n) (i j : Fin 2) :
    (cut L π).1 i < (cut L π).1 j ↔ π (mid L i) < π (mid L j) :=
  standard_lt _ _ _ _

@[simp] theorem cut_low (L : Layout n l r) (π : P n) (i j : Fin l) :
    (cut L π).2.1 i < (cut L π).2.1 j ↔ π (low L i) < π (low L j) :=
  standard_lt _ _ _ _

@[simp] theorem cut_high (L : Layout n l r) (π : P n) (i j : Fin r) :
    (cut L π).2.2 i < (cut L π).2.2 j ↔ π (high L i) < π (high L j) :=
  standard_lt _ _ _ _

theorem cut_join (L : Layout n l r) (v : Choices l r) : cut L (join L v) = v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply perm_eq_of_strict
    intro i j
    rw [cut_mid]
    simp only [Fin.lt_def, join_mid, Nat.add_lt_add_iff_left]
    exact id
  · apply perm_eq_of_strict
    intro i j
    rw [cut_low]
    simp only [Fin.lt_def, join_low]
    exact id
  · apply perm_eq_of_strict
    intro i j
    rw [cut_high]
    simp only [Fin.lt_def, join_high, Nat.add_lt_add_iff_left]
    exact id

theorem join_inj (L : Layout n l r) : Function.Injective (join L) :=
  Function.LeftInverse.injective (cut_join L)

theorem join_cut {L : Layout n l r} {π : P n} (h : Separated L π) :
    join L (cut L π) = π := by
  apply Eq.symm
  apply perm_eq_of_strict
  intro i j
  obtain ⟨a, rfl⟩ := L.surjective i
  obtain ⟨b, rfl⟩ := L.surjective j
  have h' := join_sep L (cut L π)
  rcases a with i | i | i <;> rcases b with j | j | j
  · change π (low L i) < π (low L j) → join L _ (low L i) < join L _ (low L j)
    rw [Fin.lt_def (a := join L _ _), join_low, join_low, ← Fin.lt_def, cut_low]
    exact id
  · exact fun _ => h'.1 i j
  · exact fun _ => h'.low_high i j
  · exact fun e => (lt_asymm (h.1 j i) e).elim
  · change π (mid L i) < π (mid L j) → join L _ (mid L i) < join L _ (mid L j)
    rw [Fin.lt_def (a := join L _ _), join_mid, join_mid, Nat.add_lt_add_iff_left,
      ← Fin.lt_def, cut_mid]
    exact id
  · exact fun _ => h'.2 i j
  · exact fun e => (lt_asymm (h.low_high j i) e).elim
  · exact fun e => (lt_asymm (h.2 j i) e).elim
  · change π (high L i) < π (high L j) → join L _ (high L i) < join L _ (high L j)
    rw [Fin.lt_def (a := join L _ _), join_high, join_high, Nat.add_lt_add_iff_left,
      ← Fin.lt_def, cut_high]
    exact id

noncomputable def family (L : Layout n l r)
    (E : Finset (P 2)) (V : Finset (P l)) (U : Finset (P r)) : Finset (P n) := by
  classical
  exact (E ×ˢ (V ×ˢ U)).image (join L)

theorem mem_family (L : Layout n l r)
    (E : Finset (P 2)) (V : Finset (P l)) (U : Finset (P r)) (π : P n) :
    π ∈ family L E V U ↔ Separated L π ∧
      (cut L π).1 ∈ E ∧ (cut L π).2.1 ∈ V ∧ (cut L π).2.2 ∈ U := by
  classical
  unfold family
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, h, rfl⟩
    rw [cut_join]
    exact ⟨join_sep L v, by simpa only [Finset.mem_product] using h⟩
  · rintro ⟨hs, h⟩
    exact ⟨cut L π, by simpa only [Finset.mem_product] using h, join_cut hs⟩

theorem card_family (L : Layout n l r)
    (E : Finset (P 2)) (V : Finset (P l)) (U : Finset (P r)) :
    (family L E V U).card = E.card * (V.card * U.card) := by
  classical
  unfold family
  rw [Finset.card_image_of_injective _ (join_inj L), Finset.card_product, Finset.card_product]

end RCRank
end

/- RCSigned -/
section
namespace RCTurns

def H {n : ℕ} (t : ℚ) (z : Fin n → Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i < j ∧ j < k then -(t ^ (k.val - i.val - 2)) * z i j * z j k else 0

def zOf {n : ℕ} (f : Fin n → ℕ) (i j : Fin n) : ℚ :=
  if f i < f j then 1 else -1

private theorem isumOn_rat (p n : ℕ) (F : ℕ → ℤ) :
    (isumOn p n F : ℚ) =
      ∑ i : Fin n, if p ≤ i.val then (F i.val : ℚ) else 0 := by
  have s : (List.range' p (n-p)).toFinset =
      (Finset.range n).filter (fun i => p ≤ i) := by
    ext i
    simp only [List.mem_toFinset, List.mem_range', one_mul, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ha, e⟩
      omega
    · rintro ⟨hi, hp⟩
      exact ⟨i-p, by omega, by omega⟩
  unfold isumOn
  rw [← List.sum_toFinset F (List.nodup_range' 1), s, Int.cast_sum,
      Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]

private theorem cast_orientation {n : ℕ} (f : Fin n → ℕ) (i j : Fin n) :
    (orientation (extend f i.val) (extend f j.val) : ℚ) = zOf f i j := by
  simp [extend, orientation, zOf, i.isLt, j.isLt, apply_ite (fun x : ℤ => (x : ℚ))]

private theorem scale_identity {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    (2 : ℚ) ^ (i.val + (n - (k.val + 1))) =
    2 ^ (n-3) * (1/2 : ℚ) ^ (k.val - i.val - 2) := by
  rw [one_div_pow, one_div, ← pow_sub₀ (2 : ℚ) (ne_of_gt two_pos) (show k.val-i.val-2 ≤ n-3 by omega)]
  congr 1
  omega

theorem signedEnergy_eq_H {n : ℕ} (f : Fin n → ℕ) :
    (signedEnergy n (extend f) : ℚ) = (2 : ℚ) ^ (n-3) * H (1/2) (zOf f) := by
  unfold signedEnergy H
  rw [isumOn_rat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [if_pos (Nat.zero_le _), isumOn_rat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [if_pos (show i.val + 1 ≤ j.val from hij), isumOn_rat, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hjk : j < k
    · rw [if_pos (show j.val + 1 ≤ k.val from hjk), if_pos ⟨hij,hjk⟩,
          Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_mul, cast_orientation,
          cast_orientation]
      simp only [Int.cast_ofNat, scale_identity i j k hij hjk, neg_mul, mul_neg, mul_assoc]
    · simp [hjk, show ¬(j.val+1 ≤ k.val) from hjk]
  · simp [hij, show ¬(i.val+1 ≤ j.val) from hij]

theorem totalRuns_le_iff_H_le {n : ℕ} (f g : Fin n → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    totalRuns ((List.finRange n).map f) ≤ totalRuns ((List.finRange n).map g) ↔
    H (1/2) (zOf f) ≤ H (1/2) (zOf g) := by
  rw [totalRuns_le_iff_signedEnergy_le f g (fun _ _ h => hf h) (fun _ _ h => hg h),
      ← Int.cast_le (R := ℚ), signedEnergy_eq_H, signedEnergy_eq_H,
      mul_le_mul_iff_right₀ (pow_pos two_pos _)]

end RCTurns
end

/- RCPerm -/
section
namespace RCPerm
open RCEnergy
open OMA.S_opg_roller_coaster_permutations

variable {n : ℕ}

def ofPerm (π : RCRank.P n) : Sign n := RCTurns.zOf fun i => (π i).val

theorem ofPerm_def (π : RCRank.P n) (i j : Fin n) :
    ofPerm π i j = if π i < π j then 1 else -1 := by
  simp only [ofPerm, RCTurns.zOf, Fin.lt_def]

theorem isSign (π : RCRank.P n) : IsSign (ofPerm π) := by
  intro i j _
  rw [ofPerm_def]
  split <;> simp

def Agrees (z w : Sign n) : Prop := ∀ i j, i < j → z i j = w i j

theorem Agrees.symm {z w : Sign n} (h : Agrees z w) : Agrees w z :=
  fun i j hij => (h i j hij).symm

theorem energy_eq {z w : Sign n} (h : Agrees z w) (t α β : ℚ) :
    H t α β z = H t α β w := by
  unfold H
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    by_cases h₀ : i < j ∧ j < k
    · exact if_congr Iff.rfl (by rw [h i j h₀.1, h j k h₀.2]) rfl
    · simp [h₀]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h₀ : i < j
    · rw [h i j h₀]
    · simp [h₀]

theorem Maximal_congr {z w : Sign n} {t α β : ℚ}
    (hz : Maximal t α β z) (h : Agrees z w) : Maximal t α β w := by
  refine ⟨fun i j hij => ?_, fun u hu => ?_⟩
  · rw [← h i j hij]
    exact hz.1 i j hij
  · rw [← energy_eq h]
    exact hz.2 u hu

def signOf (v : Fin n → Fin n → Bool) : Sign n :=
  fun i j => if v i j then 1 else -1

theorem signOf_valid (v : Fin n → Fin n → Bool) : IsSign (signOf v) := by
  intro i j _
  unfold signOf
  split <;> simp

theorem exists_maximal (n : ℕ) (t α β : ℚ) : ∃ z : Sign n, Maximal t α β z := by
  classical
  let V := (Finset.univ : Finset (Fin n → Fin n → Bool))
  have hv : V.Nonempty := ⟨fun _ _ => false, Finset.mem_univ _⟩
  obtain ⟨v, _, hm⟩ := Finset.exists_max_image V (fun v => H t α β (signOf v)) hv
  refine ⟨signOf v, signOf_valid v, ?_⟩
  intro w hw
  let b : Fin n → Fin n → Bool := fun i j => decide (w i j = 1)
  have h : Agrees w (signOf b) := by
    intro i j hij
    rcases hw i j hij with h | h <;> simp [b, signOf, h]
  rw [energy_eq h]
  exact hm b (Finset.mem_univ _)

noncomputable def Opt (t α β : ℚ) (n : ℕ) : Finset (RCRank.P n) := by
  classical
  exact Finset.univ.filter fun π =>
    ∀ τ : RCRank.P n, H t α β (ofPerm τ) ≤ H t α β (ofPerm π)

theorem mem_Opt {t α β : ℚ} {π : RCRank.P n} :
    π ∈ Opt t α β n ↔
      ∀ τ : RCRank.P n, H t α β (ofPerm τ) ≤ H t α β (ofPerm π) := by
  classical
  simp [Opt]

theorem unrestricted_to_perm {t α β : ℚ} {π : RCRank.P n}
    (h : Maximal t α β (ofPerm π)) : π ∈ Opt t α β n :=
  mem_Opt.mpr fun τ => h.2 _ (isSign τ)

theorem mem_Opt_iff_maximal {t α β : ℚ}
    (h : ∃ ρ : RCRank.P n, Maximal t α β (ofPerm ρ)) {π : RCRank.P n} :
    π ∈ Opt t α β n ↔ Maximal t α β (ofPerm π) := by
  refine ⟨?_, unrestricted_to_perm⟩
  rintro hp
  obtain ⟨ρ, hρ⟩ := h
  exact ⟨isSign _, fun w hw => (hρ.2 w hw).trans (mem_Opt.mp hp ρ)⟩

theorem zero_energy (t : ℚ) (z : Sign n) : H t 0 0 z = RCTurns.H t z := by
  simp [H, RCTurns.H]

theorem totalRuns_le_iff_energy (π τ : RCRank.P n) :
    totalRuns π ≤ totalRuns τ ↔ H (1/2) 0 0 (ofPerm π) ≤ H (1/2) 0 0 (ofPerm τ) := by
  rw [zero_energy, zero_energy, totalRuns_list_eq, totalRuns_list_eq]
  exact RCTurns.totalRuns_le_iff_H_le (fun i => (π i).val) (fun i => (τ i).val)
    (fun _ _ h => π.injective (Fin.ext h)) (fun _ _ h => τ.injective (Fin.ext h))

theorem catalogue_eq_Opt (n : ℕ) : RC n = Opt (1/2) 0 0 n := by
  classical
  ext π
  simp only [RC, Finset.mem_filter, Finset.mem_univ, true_and, mem_Opt,
    totalRuns_le_iff_energy]

end RCPerm
end

/- RCSeparate -/
section
namespace RCEnergy

variable {n : Nat} {t α β : ℚ} {z : Sign n} {i j : Fin n}

def A (t : ℚ) : ℚ := (1 - 2*t)/(1-t)
def Admissible (t α β : ℚ) : Prop :=
  0 < t ∧ t ≤ 1/2 ∧ |α| ≤ A t ∧ |β| ≤ A t

def Peak (z : Sign n) (i : Fin n) : Prop :=
  ∃ a b : Fin n, i.val = a.val + 1 ∧ b.val = i.val + 1 ∧ z a i = 1 ∧ z i b = -1

def Valley (z : Sign n) (i : Fin n) : Prop :=
  ∃ a b : Fin n, i.val = a.val + 1 ∧ b.val = i.val + 1 ∧ z a i = -1 ∧ z i b = 1

def Terminal (i : Fin n) : Prop := i.val = 0 ∨ i.val + 1 = n

private def prof (t a : ℚ) (u : Equiv.Perm (Fin n)) (f : Fin n → ℚ) (d : ℕ) : ℚ :=
  a * t^d + ∑ k : Fin n, if (u k).val < d then t^(d - (u k).val - 1) * f k else 0

private theorem prof_step (t a : ℚ) (u : Equiv.Perm (Fin n)) (f : Fin n → ℚ)
    (i : Fin n) :
    prof t a u f ((u i).val + 1) = f i + t * prof t a u f (u i).val := by
  have split (k : Fin n) :
      (if (u k).val < (u i).val + 1 then t^((u i).val + 1 - (u k).val - 1) * f k else 0) =
      (if k = i then f i else 0) +
      t * (if (u k).val < (u i).val then t^((u i).val - (u k).val - 1) * f k else 0) := by
    by_cases he : k = i
    · subst k
      simp
    have hn : (u k).val ≠ (u i).val := fun h => he (u.injective (Fin.ext h))
    by_cases hl : (u k).val < (u i).val
    · have e : (u i).val + 1 - (u k).val - 1 = ((u i).val - (u k).val - 1) + 1 := by omega
      rw [if_pos (by omega), if_neg he, if_pos hl, e, pow_succ]
      ring
    · rw [if_neg (by omega), if_neg he, if_neg hl]
      ring
  unfold prof
  simp only [split, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, pow_succ]
  ring

private def cap (t : ℚ) : ℚ := 1/(1-t)

private theorem cap_eq (ht : t ≤ 1/2) : 1 + t * cap t = cap t := by
  have h : 1-t ≠ 0 := by linarith
  unfold cap
  field_simp
  ring

private theorem A_eq (ht : t ≤ 1/2) : A t = 1 - t * cap t := by
  have h : 1-t ≠ 0 := by linarith
  unfold cap A
  field_simp
  ring

private theorem prof_bound (ht : 0 < t) (ht' : t ≤ 1/2) {a : ℚ} (ha : |a| ≤ A t)
    (u : Equiv.Perm (Fin n)) (f : Fin n → ℚ) {d : ℕ} (hd : d ≤ n)
    (hf : ∀ k, (u k).val < d → f k = 1 ∨ f k = -1) :
    |prof t a u f d| < cap t := by
  induction d with
  | zero =>
    have hp : 0 < cap t := div_pos (by decide) (by linarith)
    rw [A_eq ht'] at ha
    have hc := cap_eq ht'
    have htp := mul_pos ht hp
    simp [prof]
    linarith
  | succ d ih =>
    let p : Fin n := ⟨d, by omega⟩
    let i := u.symm p
    have hi : (u i).val = d := by simp [i, p]
    have hh := ih (by omega) (fun k hk => hf k (by omega))
    have hs := hf i (by omega)
    have hstep := prof_step t a u f i
    rw [hi] at hstep
    rw [hstep]
    obtain ⟨lo, hi'⟩ := abs_lt.mp hh
    have h₁ := mul_lt_mul_of_pos_left lo ht
    have h₂ := mul_lt_mul_of_pos_left hi' ht
    have hc := cap_eq ht'
    rw [abs_lt]
    rcases hs with he | he <;> rw [he] <;> constructor <;> linarith

private theorem prof_dom (ht : 0 < t) (ht' : t ≤ 1/2) {a : ℚ} (ha : |a| ≤ A t)
    (u : Equiv.Perm (Fin n)) (f : Fin n → ℚ) (i : Fin n)
    (hf : ∀ k, (u k).val < (u i).val + 1 → f k = 1 ∨ f k = -1) :
    A t < f i * prof t a u f ((u i).val + 1) := by
  have hb := prof_bound ht ht' ha u f (d := (u i).val) (by omega)
    (fun k hk => hf k (by omega))
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hb
  have h₁ := mul_lt_mul_of_pos_left hlo ht
  have h₂ := mul_lt_mul_of_pos_left hhi ht
  rw [A_eq ht', prof_step]
  rcases hf i (by omega) with he | he <;> rw [he] <;> linarith

theorem near_P (h : Admissible t α β) (hz : IsSign z) (hij : j.val = i.val + 1) :
    A t < z i j * P t α z j := by
  have hn := prof_dom h.1 h.2.1 h.2.2.1 (Equiv.refl (Fin n)) (fun a => z a j) i
    (fun a ha => hz a j (by change a.val < i.val + 1 at ha; omega))
  simpa only [Equiv.refl_apply, ← hij, prof, P, Fin.lt_def] using hn

theorem near_Q (h : Admissible t α β) (hz : IsSign z) (hij : j.val = i.val + 1) :
    A t < -z i j * Q t β z i := by
  have hn := prof_dom h.1 h.2.1 h.2.2.2 Fin.revPerm (fun a => -z i a) j
    (fun a ha => by
      simp only [Fin.revPerm_apply, Fin.val_rev] at ha
      rcases hz i a (by omega) with hx | hx <;> simp [hx])
  have eq : prof t β Fin.revPerm (fun a => -z i a) ((Fin.revPerm j).val + 1) = Q t β z i := by
    unfold prof Q
    have ep : (Fin.revPerm j).val + 1 = n-1-i.val := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [ep, sub_eq_add_neg (β * _), ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp only [Fin.revPerm_apply, Fin.val_rev]
    split <;> split
    · rw [show n-1-i.val-(n-(a.val+1))-1 = a.val-i.val-1 by omega, mul_neg]
    · omega
    · omega
    · simp
  rw [eq] at hn
  exact hn

theorem peak_fields (h : Admissible t α β) (hz : IsSign z) (hp : Peak z i) :
    A t < P t α z i ∧ A t < Q t β z i := by
  obtain ⟨a,b,ha,hb,hu,hv⟩ := hp
  have l := near_P h hz ha
  have r := near_Q h hz hb
  rw [hu, one_mul] at l
  rw [hv, neg_neg, one_mul] at r
  exact ⟨l,r⟩

theorem valley_fields (h : Admissible t α β) (hz : IsSign z) (hv : Valley z i) :
    P t α z i < -A t ∧ Q t β z i < -A t := by
  obtain ⟨a,b,ha,hb,hu,hw⟩ := hv
  have l := near_P h hz ha
  have r := near_Q h hz hb
  rw [hu, neg_one_mul] at l
  rw [hw, neg_one_mul] at r
  constructor <;> linarith

theorem P_first (t α : ℚ) (z : Sign n) (hi : i.val = 0) :
    P t α z i = α := by
  have f (a : Fin n) : ¬ a < i := by omega
  simp [P, f, hi]

theorem Q_last (t β : ℚ) (z : Sign n) (hi : i.val + 1 = n) :
    Q t β z i = β := by
  have f (a : Fin n) : ¬ i < a := by omega
  simp [Q, f, show n-1-i.val = 0 by omega]

theorem terminal_P (h : Admissible t α β) (z : Sign n)
    (hij : i < j) (hi : Terminal i) : -A t ≤ P t α z i ∧ P t α z i ≤ A t := by
  unfold Terminal at hi
  rw [P_first t α z (by omega)]
  exact abs_le.mp h.2.2.1

theorem terminal_Q (h : Admissible t α β) (z : Sign n)
    (hij : i < j) (hj : Terminal j) : -A t ≤ Q t β z j ∧ Q t β z j ≤ A t := by
  unfold Terminal at hj
  rw [Q_last t β z (by omega)]
  exact abs_le.mp h.2.2.2

theorem neg_of_gt (ht : 0 < t) (hz : Maximal t α β z)
    (hij : i < j) (hgt : Q t β z j < P t α z i) : z i j = -1 := by
  rcases hz.1 i j hij with hp | hp
  · have s := stationary ht hz hij
    rw [hp, one_mul] at s
    linarith
  · exact hp

theorem pos_of_lt (ht : 0 < t) (hz : Maximal t α β z)
    (hij : i < j) (hlt : P t α z i < Q t β z j) : z i j = 1 := by
  rcases hz.1 i j hij with hp | hp
  · exact hp
  · have s := stationary ht hz hij
    rw [hp, neg_one_mul] at s
    linarith

theorem A_nonneg (h : Admissible t α β) : 0 ≤ A t :=
  le_trans (abs_nonneg α) h.2.2.1

theorem peak_valley (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Peak z i) (hj : Valley z j) : z i j = -1 := by
  apply neg_of_gt h.1 hz hij
  linarith only [(peak_fields h hz.1 hi).1, (valley_fields h hz.1 hj).2, A_nonneg h]

theorem valley_peak (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Valley z i) (hj : Peak z j) : z i j = 1 := by
  apply pos_of_lt h.1 hz hij
  linarith only [(valley_fields h hz.1 hi).1, (peak_fields h hz.1 hj).2, A_nonneg h]

theorem peak_terminal (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Peak z i) (hj : Terminal j) : z i j = -1 := by
  exact neg_of_gt h.1 hz hij (lt_of_le_of_lt (terminal_Q h z hij hj).2 (peak_fields h hz.1 hi).1)

theorem terminal_peak (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Terminal i) (hj : Peak z j) : z i j = 1 := by
  exact pos_of_lt h.1 hz hij (lt_of_le_of_lt (terminal_P h z hij hi).2 (peak_fields h hz.1 hj).2)

theorem valley_terminal (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Valley z i) (hj : Terminal j) : z i j = 1 := by
  exact pos_of_lt h.1 hz hij (lt_of_lt_of_le (valley_fields h hz.1 hi).1 (terminal_Q h z hij hj).1)

theorem terminal_valley (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Terminal i) (hj : Valley z j) : z i j = -1 := by
  exact neg_of_gt h.1 hz hij (lt_of_lt_of_le (valley_fields h hz.1 hj).2 (terminal_P h z hij hi).1)

end RCEnergy
end

/- RCLayout -/
section
namespace RCRank
open RCEnergy RCBoundary
variable {n l r : ℕ}

structure Shape (n l r : ℕ) where
  x : ℕ
  y : ℕ
  hx : Step x
  hy : Step y
  hn : 3 ≤ n
  size : l + 2 + r = n
  low_size : x + y + 2*l = n+1

def evenA (k : ℕ) (hk : 2 ≤ k) : Shape (2*k) (k-1) (k-1) :=
  ⟨1,2, Or.inl rfl, Or.inr rfl, by omega, by omega, by omega⟩

def evenB (k : ℕ) (hk : 2 ≤ k) : Shape (2*k) (k-1) (k-1) :=
  ⟨2,1, Or.inr rfl, Or.inl rfl, by omega, by omega, by omega⟩

def oddA (k : ℕ) (hk : 1 ≤ k) : Shape (2*k+1) k (k-1) :=
  ⟨1,1, Or.inl rfl, Or.inl rfl, by omega, by omega, by omega⟩

def oddB (k : ℕ) (hk : 1 ≤ k) : Shape (2*k+1) (k-1) k :=
  ⟨2,2, Or.inr rfl, Or.inr rfl, by omega, by omega, by omega⟩

namespace Shape
variable (d : Shape n l r)

theorem high_size : (3-d.x) + (3-d.y) + 2*r = n+1 := by
  have := d.low_size
  have := d.size
  have hx := d.hx
  have hy := d.hy
  unfold Step at *
  omega

def pos : Slot l r → Fin n
  | .inl i => ⟨d.x + 2*i.val, by
      have hy := d.hy; unfold Step at hy
      have := d.low_size; omega⟩
  | .inr (.inl i) => ⟨if i.val = 0 then 0 else n-1, by
      have := d.hn; split <;> omega⟩
  | .inr (.inr i) => ⟨3-d.x + 2*i.val, by
      have hy := d.hy; unfold Step at hy
      have := d.high_size; omega⟩

theorem pos_injective : Function.Injective d.pos := by
  have hx := d.hx
  have hy := d.hy
  have hn := d.hn
  have hv := d.low_size
  have hp := d.high_size
  unfold Step at hx hy
  rintro (i | i | i) (j | j | j) he
  all_goals simp only [pos, Fin.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at *
  all_goals first | omega | (split_ifs at he <;> omega)

noncomputable def layout : Layout n l r :=
  Equiv.ofBijective d.pos ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨d.pos_injective, by simpa [Slot, Nat.add_assoc] using d.size⟩)

@[simp] theorem low_val (i : Fin l) :
    (low d.layout i).val = d.x + 2*i.val := rfl

@[simp] theorem mid_val (i : Fin 2) :
    (mid d.layout i).val = if i.val = 0 then 0 else n-1 := rfl

@[simp] theorem high_val (i : Fin r) :
    (high d.layout i).val = 3-d.x + 2*i.val := rfl

theorem low_distance (i : Fin l) :
    n - 1 - (low d.layout i).val = d.y + 2*(l-1-i.val) := by
  rw [low_val]
  have := d.low_size
  omega

theorem high_distance (i : Fin r) :
    n - 1 - (high d.layout i).val = 3-d.y + 2*(r-1-i.val) := by
  rw [high_val]
  have := d.high_size
  omega

theorem low_strict : StrictMono (low d.layout) := by
  intro i j h
  rw [Fin.lt_def, low_val, low_val]
  omega

theorem high_strict : StrictMono (high d.layout) := by
  intro i j h
  rw [Fin.lt_def, high_val, high_val]
  omega

theorem mid_strict : StrictMono (mid d.layout) := by
  intro i j h
  have := d.hn
  rw [Fin.lt_def, mid_val, mid_val]
  split_ifs <;> omega

theorem mid_terminal (i : Fin 2) : Terminal (mid d.layout i) := by
  have := d.hn
  unfold Terminal
  rw [mid_val]
  split <;> omega

theorem low_interior (i : Fin l) :
    0 < (low d.layout i).val ∧ (low d.layout i).val+1 < n := by
  have hx := d.hx; have hy := d.hy
  unfold Step at hx hy
  have := d.low_size
  rw [low_val]; omega

theorem high_interior (i : Fin r) :
    0 < (high d.layout i).val ∧ (high d.layout i).val+1 < n := by
  have hx := d.hx; have hy := d.hy
  unfold Step at hx hy
  have := d.high_size
  rw [high_val]; omega

end Shape

def Below (z : Sign n) (i j : Fin n) : Prop :=
  (i < j → z i j = 1) ∧ (j < i → z j i = -1)

def Layered (L : Layout n l r) (z : Sign n) : Prop :=
  (∀ i j, Below z (low L i) (mid L j)) ∧
  (∀ i j, Below z (mid L i) (high L j)) ∧
  (∀ i j, Below z (low L i) (high L j))

def HasPattern (L : Layout n l r) (z : Sign n) : Prop :=
  (∀ i, Valley z (low L i)) ∧ (∀ j, Peak z (high L j))

theorem Shape.layered {t α β : ℚ} {z : Sign n} (d : Shape n l r)
    (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : HasPattern d.layout z) : Layered d.layout z := by
  refine ⟨fun i j => ⟨?_,?_⟩, fun i j => ⟨?_,?_⟩, fun i j => ⟨?_,?_⟩⟩
  · exact fun e => valley_terminal h hz e (hp.1 i) (d.mid_terminal j)
  · exact fun e => terminal_valley h hz e (d.mid_terminal j) (hp.1 i)
  · exact fun e => terminal_peak h hz e (d.mid_terminal i) (hp.2 j)
  · exact fun e => peak_terminal h hz e (hp.2 j) (d.mid_terminal i)
  · exact fun e => valley_peak h hz e (hp.1 i) (hp.2 j)
  · exact fun e => peak_valley h hz e (hp.2 j) (hp.1 i)

theorem below_perm_iff {π : P n} {i j : Fin n} (h : i ≠ j) :
    Below (RCPerm.ofPerm π) i j ↔ π i < π j := by
  unfold Below
  have h' := π.injective.ne h
  rw [RCPerm.ofPerm_def, RCPerm.ofPerm_def]
  by_cases hl : π i < π j
  · simp [hl, not_lt.mpr hl.le]
  · have hr : π j < π i := by omega
    rcases lt_or_gt_of_ne h with hij | hij <;> norm_num [hl, hr, hij]

theorem layered_perm_iff (L : Layout n l r) (π : P n) :
    Layered L (RCPerm.ofPerm π) ↔ Separated L π := by
  have hlm (i : Fin l) (j : Fin 2) : low L i ≠ mid L j := by simp [low, mid]
  have hmh (i : Fin 2) (j : Fin r) : mid L i ≠ high L j := by simp [high, mid]
  have hlh (i : Fin l) (j : Fin r) : low L i ≠ high L j := by simp [high, low]
  constructor
  · intro h
    exact ⟨fun i j => (below_perm_iff (hlm i j)).mp (h.1 i j),
      fun i j => (below_perm_iff (hmh i j)).mp (h.2.1 i j)⟩
  · intro h
    exact ⟨fun i j => (below_perm_iff (hlm i j)).mpr (h.1 i j),
      fun i j => (below_perm_iff (hmh i j)).mpr (h.2 i j),
      fun i j => (below_perm_iff (hlh i j)).mpr (h.low_high i j)⟩

end RCRank
end

/- RCBlend -/
section
namespace RCRank
open RCEnergy RCPerm
variable {n l r : ℕ}

def slotSign (e : Sign 2) (v : Sign l) (u : Sign r) : Slot l r → Slot l r → ℚ
  | .inl i, .inl j => v i j
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => -1
  | .inr (.inl i), .inr (.inl j) => e i j
  | .inr (.inl _), .inr (.inr _) => 1
  | .inr (.inr _), .inr (.inl _) => -1
  | .inr (.inr i), .inr (.inr j) => u i j

def blend (L : Layout n l r) (e : Sign 2) (v : Sign l) (u : Sign r) : Sign n :=
  fun i j => slotSign e v u (L.symm i) (L.symm j)

def within {m : ℕ} (z : Sign n) (f : Fin m → Fin n) : Sign m :=
  fun i j => z (f i) (f j)

theorem within_sign {m : ℕ} {z : Sign n} (hz : IsSign z)
    {f : Fin m → Fin n} (hf : StrictMono f) : IsSign (within z f) :=
  fun i j hij => hz (f i) (f j) (hf hij)

section
variable (L : Layout n l r) (e : Sign 2) (v : Sign l) (u : Sign r)

@[simp] theorem blend_low_low (i : Fin l) (j : Fin l) :
    blend L e v u (low L i) (low L j) = v i j := by
  simp [blend, slotSign, low]

@[simp] theorem blend_low_mid (i : Fin l) (j : Fin 2) :
    blend L e v u (low L i) (mid L j) = 1 := by
  simp [blend, slotSign, low, mid]

@[simp] theorem blend_low_high (i : Fin l) (j : Fin r) :
    blend L e v u (low L i) (high L j) = 1 := by
  simp [blend, slotSign, low, high]

@[simp] theorem blend_mid_low (i : Fin 2) (j : Fin l) :
    blend L e v u (mid L i) (low L j) = -1 := by
  simp [blend, slotSign, mid, low]

@[simp] theorem blend_mid_mid (i : Fin 2) (j : Fin 2) :
    blend L e v u (mid L i) (mid L j) = e i j := by
  simp [blend, slotSign, mid]

@[simp] theorem blend_mid_high (i : Fin 2) (j : Fin r) :
    blend L e v u (mid L i) (high L j) = 1 := by
  simp [blend, slotSign, mid, high]

@[simp] theorem blend_high_low (i : Fin r) (j : Fin l) :
    blend L e v u (high L i) (low L j) = -1 := by
  simp [blend, slotSign, high, low]

@[simp] theorem blend_high_mid (i : Fin r) (j : Fin 2) :
    blend L e v u (high L i) (mid L j) = -1 := by
  simp [blend, slotSign, high, mid]

@[simp] theorem blend_high_high (i : Fin r) (j : Fin r) :
    blend L e v u (high L i) (high L j) = u i j := by
  simp [blend, slotSign, high]

theorem blend_layered : Layered L (blend L e v u) := by
  unfold Layered Below
  simp
end

theorem blend_sign (d : Shape n l r) {e : Sign 2} {v : Sign l} {u : Sign r}
    (he : IsSign e) (hv : IsSign v) (hu : IsSign u) :
    IsSign (blend d.layout e v u) := by
  intro a b hab
  obtain ⟨i, rfl⟩ := d.layout.surjective a
  obtain ⟨j, rfl⟩ := d.layout.surjective b
  rcases i with i | i | i <;> rcases j with j | j | j
  · change low d.layout i < low d.layout j at hab
    have h := hv i j (d.low_strict.lt_iff_lt.mp hab)
    simpa [blend, slotSign, low] using h
  · simp [blend, slotSign]
  · simp [blend, slotSign]
  · simp [blend, slotSign]
  · change mid d.layout i < mid d.layout j at hab
    have h := he i j (d.mid_strict.lt_iff_lt.mp hab)
    simpa [blend, slotSign, mid] using h
  · simp [blend, slotSign]
  · simp [blend, slotSign]
  · simp [blend, slotSign]
  · change high d.layout i < high d.layout j at hab
    have h := hu i j (d.high_strict.lt_iff_lt.mp hab)
    simpa [blend, slotSign, high] using h

theorem blend_agrees {z : Sign n} {L : Layout n l r} (h : Layered L z) :
    Agrees z (blend L (within z (mid L)) (within z (low L)) (within z (high L))) := by
  intro a b hab
  obtain ⟨i, rfl⟩ := L.surjective a
  obtain ⟨j, rfl⟩ := L.surjective b
  rcases i with i | i | i <;> rcases j with j | j | j
  · change z (low L i) (low L j) = blend L _ _ _ (low L i) (low L j)
    rw [blend_low_low]
    rfl
  · change z (low L i) (mid L j) = blend L _ _ _ (low L i) (mid L j)
    rw [blend_low_mid]
    exact (h.1 i j).1 hab
  · change z (low L i) (high L j) = blend L _ _ _ (low L i) (high L j)
    rw [blend_low_high]
    exact (h.2.2 i j).1 hab
  · change z (mid L i) (low L j) = blend L _ _ _ (mid L i) (low L j)
    rw [blend_mid_low]
    exact (h.1 j i).2 hab
  · change z (mid L i) (mid L j) = blend L _ _ _ (mid L i) (mid L j)
    rw [blend_mid_mid]
    rfl
  · change z (mid L i) (high L j) = blend L _ _ _ (mid L i) (high L j)
    rw [blend_mid_high]
    exact (h.2.1 i j).1 hab
  · change z (high L i) (low L j) = blend L _ _ _ (high L i) (low L j)
    rw [blend_high_low]
    exact (h.2.2 j i).2 hab
  · change z (high L i) (mid L j) = blend L _ _ _ (high L i) (mid L j)
    rw [blend_high_mid]
    exact (h.2.1 j i).2 hab
  · change z (high L i) (high L j) = blend L _ _ _ (high L i) (high L j)
    rw [blend_high_high]
    rfl

theorem join_ofPerm (L : Layout n l r) (p : Choices l r) :
    ofPerm (join L p) = blend L (ofPerm p.1) (ofPerm p.2.1) (ofPerm p.2.2) := by
  funext a b
  obtain ⟨i, rfl⟩ := L.surjective a
  obtain ⟨j, rfl⟩ := L.surjective b
  rcases i with i | i | i <;> rcases j with j | j | j
  · change ofPerm (join L p) (low L i) (low L j) = blend L _ _ _ (low L i) (low L j)
    rw [blend_low_low, ofPerm_def, ofPerm_def]
    simp only [Fin.lt_def, join_low]
  · change ofPerm (join L p) (low L i) (mid L j) = blend L _ _ _ (low L i) (mid L j)
    rw [blend_low_mid, ofPerm_def]
    simp only [Fin.lt_def, join_low, join_mid]
    rw [if_pos (by omega)]
  · change ofPerm (join L p) (low L i) (high L j) = blend L _ _ _ (low L i) (high L j)
    rw [blend_low_high, ofPerm_def]
    simp only [Fin.lt_def, join_low, join_high]
    rw [if_pos (by omega)]
  · change ofPerm (join L p) (mid L i) (low L j) = blend L _ _ _ (mid L i) (low L j)
    rw [blend_mid_low, ofPerm_def]
    simp only [Fin.lt_def, join_mid, join_low]
    rw [if_neg (by omega)]
  · change ofPerm (join L p) (mid L i) (mid L j) = blend L _ _ _ (mid L i) (mid L j)
    rw [blend_mid_mid, ofPerm_def, ofPerm_def]
    simp only [Fin.lt_def, join_mid]
    simp only [Nat.add_lt_add_iff_left]
  · change ofPerm (join L p) (mid L i) (high L j) = blend L _ _ _ (mid L i) (high L j)
    rw [blend_mid_high, ofPerm_def]
    simp only [Fin.lt_def, join_mid, join_high]
    rw [if_pos (by omega)]
  · change ofPerm (join L p) (high L i) (low L j) = blend L _ _ _ (high L i) (low L j)
    rw [blend_high_low, ofPerm_def]
    simp only [Fin.lt_def, join_high, join_low]
    rw [if_neg (by omega)]
  · change ofPerm (join L p) (high L i) (mid L j) = blend L _ _ _ (high L i) (mid L j)
    rw [blend_high_mid, ofPerm_def]
    simp only [Fin.lt_def, join_high, join_mid]
    rw [if_neg (by omega)]
  · change ofPerm (join L p) (high L i) (high L j) = blend L _ _ _ (high L i) (high L j)
    rw [blend_high_high, ofPerm_def, ofPerm_def]
    simp only [Fin.lt_def, join_high]
    simp only [Nat.add_lt_add_iff_left]

def complement (π : P n) : P n := π.trans Fin.revPerm

theorem complement_involution (π : P n) : complement (complement π) = π := by
  apply Equiv.ext
  intro i
  simp [complement, Fin.revPerm]

theorem complement_injective : Function.Injective (@complement n) :=
  Function.LeftInverse.injective complement_involution

theorem complement_agrees (π : P n) : Agrees (ofPerm (complement π)) (-ofPerm π) := by
  intro i j hij
  have he := π.injective.ne hij.ne
  rw [ofPerm_def, Pi.neg_apply, Pi.neg_apply, ofPerm_def]
  change (if (π i).rev < (π j).rev then (1 : ℚ) else -1) = _
  simp only [Fin.rev_lt_rev]
  rcases lt_or_gt_of_ne he with h | h <;> simp [h, not_lt.mpr h.le]

end RCRank
end

/- RCChildScore -/
section
namespace RCProduct
open RCEnergy RCRank
open RCBoundary (field K)

variable {n m l r : ℕ}

def Bottom (f : Fin m → Fin n) (z : Sign n) (v : Sign m) : Prop :=
  (∀ i j, z (f i) (f j) = v i j) ∧
  ∀ j, j ∉ Set.range f → ∀ i, Below z (f i) j

def SameOutside (f : Fin m → Fin n) (z w : Sign n) : Prop :=
  ∀ i, i ∉ Set.range f → ∀ j, z i j = w i j ∧ z j i = w j i

theorem X_bottom {f : Fin m → Fin n} (hf : StrictMono f)
    {x : ℕ} (hx : ∀ i, (f i).val = x + 2*i.val) {z : Sign n} {v : Sign m}
    (hb : Bottom f z v) (R : ℚ) (i : Fin m) :
    X R z (f i) = R^x * X (R^2) v i := by
  unfold X
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective f hf.injective
  · intro j hj
    have hn : ¬ (j < f i ∧ z j (f i) = 1) := by
      rintro ⟨hl, he⟩
      exact (show (-1:ℚ) ≠ 1 by decide) (((hb.2 j hj i).2 hl).symm.trans he)
    rw [if_neg hn]
  · intro j
    simp only [hf.lt_iff_lt, hb.1, hx, pow_add, pow_mul]
    split <;> simp

theorem Y_bottom {f : Fin m → Fin n} (hf : StrictMono f)
    {y : ℕ} (hy : ∀ i, n-1-(f i).val = y + 2*(m-1-i.val)) {z : Sign n} {v : Sign m}
    (hb : Bottom f z v) (R : ℚ) (i : Fin m) :
    Y R z (f i) = R^y * Y (R^2) v i := by
  unfold Y
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective f hf.injective
  · intro j hj
    have hn : ¬ (f i < j ∧ z (f i) j = -1) := by
      rintro ⟨hl, he⟩
      exact (show (1:ℚ) ≠ -1 by decide) (((hb.2 j hj i).1 hl).symm.trans he)
    rw [if_neg hn]
  · intro j
    simp only [hf.lt_iff_lt, hb.1, hy, pow_add, pow_mul]
    split <;> simp

private theorem scale_factor {R : ℚ} (hr : R ≠ 0) (x : ℕ) (q a : ℚ) :
    2 * (R^x * q) + a = R^x * (2 * q + a/R^x) := by
  rw [mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hr)]
  ring

theorem score_diff_bottom {f : Fin m → Fin n} (hf : StrictMono f)
    {x y : ℕ} (hx : ∀ i, (f i).val = x + 2*i.val)
    (hy : ∀ i, n-1-(f i).val = y + 2*(m-1-i.val))
    {z w : Sign n} {v v' : Sign m} (hz : Bottom f z v) (hw : Bottom f w v')
    (ho : SameOutside f z w) {R : ℚ} (hR : 2 ≤ R) (a b : ℚ) :
    score R a b z - score R a b w =
      R^(x+y) * (score (R^2) (a/R^x) (b/R^y) v - score (R^2) (a/R^x) (b/R^y) v') := by
  have hr : R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : (0:ℚ)<2) hR)
  unfold score
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective f hf.injective
  · intro i hi
    have he (j : Fin n) : z i j = w i j := (ho i hi j).1
    have he' (j : Fin n) : z j i = w j i := (ho i hi j).2
    simp only [X, Y, he, he', sub_self]
  · intro i
    rw [X_bottom hf hx hz, Y_bottom hf hy hz, X_bottom hf hx hw, Y_bottom hf hy hw,
      scale_factor hr x, scale_factor hr y, scale_factor hr x, scale_factor hr y, pow_add]
    ring

theorem low_bottom (L : Layout n l r) (e : Sign 2) (v : Sign l) (u : Sign r) :
    Bottom (low L) (blend L e v u) v := by
  refine ⟨blend_low_low L e v u, ?_⟩
  intro j hj i
  obtain ⟨k, rfl⟩ := L.surjective j
  rcases k with k | k | k
  · exact (hj ⟨k,rfl⟩).elim
  · simp [Below, low, blend, slotSign]
  · simp [Below, low, blend, slotSign]

theorem high_bottom (L : Layout n l r) (e : Sign 2) (v : Sign l) (u : Sign r) :
    Bottom (high L) (-(blend L e v u)) (-u) := by
  refine ⟨by intro i j; simp, ?_⟩
  intro j hj i
  obtain ⟨k, rfl⟩ := L.surjective j
  rcases k with k | k | k
  · simp [Below, high, blend, slotSign]
  · simp [Below, high, blend, slotSign]
  · exact (hj ⟨k,rfl⟩).elim

private theorem low_outside (L : Layout n l r) (e : Sign 2) (v v' : Sign l) (u : Sign r) :
    SameOutside (low L) (blend L e v u) (blend L e v' u) := by
  intro i hi j
  obtain ⟨k,rfl⟩ := L.surjective i
  obtain ⟨m,rfl⟩ := L.surjective j
  rcases k with k | k | k
  · exact (hi ⟨k,rfl⟩).elim
  · rcases m with m | m | m <;> simp [blend,slotSign]
  · rcases m with m | m | m <;> simp [blend,slotSign]

private theorem high_outside (L : Layout n l r) (e : Sign 2) (v : Sign l) (u u' : Sign r) :
    SameOutside (high L) (-blend L e v u) (-blend L e v u') := by
  intro i hi j
  obtain ⟨k,rfl⟩ := L.surjective i
  obtain ⟨m,rfl⟩ := L.surjective j
  rcases k with k | k | k
  · rcases m with m | m | m <;> simp [blend,slotSign]
  · rcases m with m | m | m <;> simp [blend,slotSign]
  · exact (hi ⟨k,rfl⟩).elim

theorem low_diff (d : Shape n l r) {R : ℚ} (hR : 2 ≤ R) (a b : ℚ)
    (e : Sign 2) (v v' : Sign l) (u : Sign r) :
    score R a b (blend d.layout e v u) - score R a b (blend d.layout e v' u) =
    R^(d.x+d.y) * (score (R^2) (a/R^d.x) (b/R^d.y) v -
      score (R^2) (a/R^d.x) (b/R^d.y) v') :=
  score_diff_bottom d.low_strict d.low_val d.low_distance
    (low_bottom _ e v u) (low_bottom _ e v' u) (low_outside _ e v v' u) hR a b

theorem high_diff (d : Shape n l r) {R : ℚ} (hR : 2 ≤ R) (a b : ℚ)
    {e : Sign 2} {v : Sign l} {u u' : Sign r}
    (he : IsSign e) (hv : IsSign v) (hu : IsSign u) (hu' : IsSign u') :
    score R a b (blend d.layout e v u) - score R a b (blend d.layout e v u') =
    R^((3-d.x)+(3-d.y)) * (score (R^2) ((K R-a)/R^(3-d.x)) ((K R-b)/R^(3-d.y)) (-u) -
      score (R^2) ((K R-a)/R^(3-d.x)) ((K R-b)/R^(3-d.y)) (-u')) := by
  rw [score_diff_complement hR a b (blend_sign d he hv hu) (blend_sign d he hv hu')]
  exact score_diff_bottom d.high_strict d.high_val d.high_distance
    (high_bottom _ e v u) (high_bottom _ e v u') (high_outside _ e v u u') hR _ _

theorem low_le_iff (d : Shape n l r) {R : ℚ} (hR : 2 ≤ R) (a b : ℚ)
    (e : Sign 2) (v v' : Sign l) (u : Sign r) :
    score R a b (blend d.layout e v u) ≤ score R a b (blend d.layout e v' u) ↔
    score (R^2) (a/R^d.x) (b/R^d.y) v ≤ score (R^2) (a/R^d.x) (b/R^d.y) v' := by
  have hr : 0 < R := by linarith
  rw [← sub_nonpos, low_diff d hR a b e v v' u, ← mul_zero (R^(d.x+d.y)),
    mul_le_mul_iff_right₀ (pow_pos hr _), sub_nonpos]

theorem high_le_iff (d : Shape n l r) {R : ℚ} (hR : 2 ≤ R) (a b : ℚ)
    {e : Sign 2} {v : Sign l} {u u' : Sign r}
    (he : IsSign e) (hv : IsSign v) (hu : IsSign u) (hu' : IsSign u') :
    score R a b (blend d.layout e v u) ≤ score R a b (blend d.layout e v u') ↔
    score (R^2) ((K R-a)/R^(3-d.x)) ((K R-b)/R^(3-d.y)) (-u) ≤
      score (R^2) ((K R-a)/R^(3-d.x)) ((K R-b)/R^(3-d.y)) (-u') := by
  have hr : 0 < R := by linarith
  rw [← sub_nonpos, high_diff d hR a b he hv hu hu', ← mul_zero (R^((3-d.x)+(3-d.y))),
    mul_le_mul_iff_right₀ (pow_pos hr _), sub_nonpos]

theorem component_signs (d : Shape n l r) {e : Sign 2} {v : Sign l} {u : Sign r}
    (h : IsSign (blend d.layout e v u)) : IsSign e ∧ IsSign v ∧ IsSign u := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    simpa using h _ _ (d.mid_strict hij)
  · intro i j hij
    simpa using h _ _ (d.low_strict hij)
  · intro i j hij
    simpa using h _ _ (d.high_strict hij)

section
variable (d : Shape n l r) {R : ℚ} (hR : 2 ≤ R) {a b : ℚ}
    {e : Sign 2} {v : Sign l} {u : Sign r}

include hR in
theorem maximal_low
    (h : Maximal (1/R) (field R a) (field R b) (blend d.layout e v u)) :
    Maximal (1/R^2) (field (R^2) (a/R^d.x)) (field (R^2) (b/R^d.y)) v := by
  have h2 : 2 ≤ R^2 := by nlinarith
  obtain ⟨he,hv,hu⟩ := component_signs d h.1
  have hm := ((maximal_iff_field hR a b).mp h).2
  apply (maximal_iff_field h2 _ _).mpr
  refine ⟨hv,?_⟩
  intro v' hv'
  exact (low_le_iff d hR a b e v' v u).mp (hm _ (blend_sign d he hv' hu))

include hR in
theorem maximal_high
    (h : Maximal (1/R) (field R a) (field R b) (blend d.layout e v u)) :
    Maximal (1/R^2) (field (R^2) ((K R-a)/R^(3-d.x)))
      (field (R^2) ((K R-b)/R^(3-d.y))) (-u) := by
  have h2 : 2 ≤ R^2 := by nlinarith
  obtain ⟨he,hv,hu⟩ := component_signs d h.1
  have hm := ((maximal_iff_field hR a b).mp h).2
  apply (maximal_iff_field h2 _ _).mpr
  refine ⟨neg_sign hu,?_⟩
  intro w hw
  have hw' := neg_sign hw
  have hle := (high_le_iff d hR a b he hv hw' hu).mp (hm _ (blend_sign d he hv hw'))
  simpa only [neg_neg] using hle

include hR in
theorem patch_low {v' : Sign l}
    (h : Maximal (1/R) (field R a) (field R b) (blend d.layout e v u))
    (hv' : Maximal (1/R^2) (field (R^2) (a/R^d.x)) (field (R^2) (b/R^d.y)) v') :
    Maximal (1/R) (field R a) (field R b) (blend d.layout e v' u) := by
  have h2 : 2 ≤ R^2 := by nlinarith
  obtain ⟨he,hv,hu⟩ := component_signs d h.1
  have hm := ((maximal_iff_field hR a b).mp h).2
  have hc := ((maximal_iff_field h2 _ _).mp hv').2 v hv
  have hle := (low_le_iff d hR a b e v v' u).mpr hc
  apply (maximal_iff_field hR _ _).mpr
  exact ⟨blend_sign d he hv'.1 hu, fun _ hw => (hm _ hw).trans hle⟩

include hR in
theorem patch_high {u' : Sign r}
    (h : Maximal (1/R) (field R a) (field R b) (blend d.layout e v u))
    (hu' : Maximal (1/R^2) (field (R^2) ((K R-a)/R^(3-d.x)))
      (field (R^2) ((K R-b)/R^(3-d.y))) (-u')) :
    Maximal (1/R) (field R a) (field R b) (blend d.layout e v u') := by
  have h2 : 2 ≤ R^2 := by nlinarith
  obtain ⟨he,hv,hu⟩ := component_signs d h.1
  have hm := ((maximal_iff_field hR a b).mp h).2
  have hc := ((maximal_iff_field h2 _ _).mp hu').2 (-u) (neg_sign hu)
  have hu'' : IsSign u' := by simpa only [neg_neg] using neg_sign hu'.1
  have hle := (high_le_iff d hR a b he hv hu hu'').mpr hc
  apply (maximal_iff_field hR _ _).mpr
  exact ⟨blend_sign d he hv hu'', fun _ hw => (hm _ hw).trans hle⟩

end

end RCProduct
end

/- RCChildMid -/
section
namespace RCProduct
open RCEnergy RCRank RCPerm

variable {n l r : ℕ}

theorem pair_H (t α β : ℚ) (e : Sign 2) :
    H t α β e = (β-α) * e 0 1 := by
  simp [H, Fin.sum_univ_two]

private theorem mid_agrees (d : Shape n l r) (e e' : Sign 2) (v : Sign l) (u : Sign r) :
    Agrees
      (setEdge (blend d.layout e' v u) (mid d.layout 0) (mid d.layout 1) (e 0 1))
      (blend d.layout e v u) := by
  intro i j hij
  obtain ⟨a,rfl⟩ := d.layout.surjective i
  obtain ⟨b,rfl⟩ := d.layout.surjective j
  rcases a with a | a | a <;> rcases b with b | b | b
  all_goals simp [setEdge, blend, mid, slotSign]
  have hp : a < b := d.mid_strict.lt_iff_lt.mp hij
  rw [show a=0 by omega, show b=1 by omega]
  simp

theorem mid_diff (d : Shape n l r) (t α β : ℚ) (e e' : Sign 2) (v : Sign l) (u : Sign r) :
    H t α β (blend d.layout e v u) - H t α β (blend d.layout e' v u) =
    t^(n-2) * (H t α β e - H t α β e') := by
  have hij : mid d.layout 0 < mid d.layout 1 := d.mid_strict (by decide)
  have hf : (mid d.layout 0).val = 0 := by rw [d.mid_val]; rfl
  have hl : (mid d.layout 1).val+1 = n := by
    have := d.hn
    rw [d.mid_val, if_neg (by decide)]
    omega
  rw [← energy_eq (mid_agrees d e e' v u), update_diff _ _ _ _ hij,
      P_first _ _ _ hf, Q_last _ _ _ hl, blend_mid_mid, pair_H, pair_H,
      show (mid d.layout 1).val-(mid d.layout 0).val-1=n-2 by omega]
  ring

theorem mid_le_iff (d : Shape n l r) {t : ℚ} (ht : 0 < t) (α β : ℚ)
    (e e' : Sign 2) (v : Sign l) (u : Sign r) :
    H t α β (blend d.layout e v u) ≤ H t α β (blend d.layout e' v u) ↔
    H t α β e ≤ H t α β e' := by
  rw [← sub_nonpos, mid_diff d t α β e e' v u, ← mul_zero (t^(n-2)),
    mul_le_mul_iff_right₀ (pow_pos ht _), sub_nonpos]

theorem maximal_mid (d : Shape n l r) {t : ℚ} (ht : 0 < t) {α β : ℚ}
    {e : Sign 2} {v : Sign l} {u : Sign r}
    (h : Maximal t α β (blend d.layout e v u)) : Maximal t α β e := by
  obtain ⟨he,hv,hu⟩ := component_signs d h.1
  refine ⟨he, ?_⟩
  intro e' he'
  exact (mid_le_iff d ht α β e' e v u).mp (h.2 _ (blend_sign d he' hv hu))

theorem patch_mid (d : Shape n l r) {t : ℚ} (ht : 0 < t) {α β : ℚ}
    {e e' : Sign 2} {v : Sign l} {u : Sign r}
    (h : Maximal t α β (blend d.layout e v u)) (he' : Maximal t α β e') :
    Maximal t α β (blend d.layout e' v u) := by
  obtain ⟨he,hv,hu⟩ := component_signs d h.1
  have hle := (mid_le_iff d ht α β e e' v u).mpr (he'.2 e he)
  exact ⟨blend_sign d he'.1 hv hu, fun _ hw => (h.2 _ hw).trans hle⟩

end RCProduct
end

/- RCSymmetry -/
section
namespace RCSymmetry
open RCEnergy

variable {n : ℕ}

def neg (z : Sign n) : Sign n := fun i j => -z i j
def revcomp (z : Sign n) : Sign n := fun i j => z j.rev i.rev
def rev (z : Sign n) : Sign n := neg (revcomp z)

def first (z : Sign n) (hn : 2 ≤ n) : ℚ := z ⟨0, by omega⟩ ⟨1, by omega⟩
def last (z : Sign n) (hn : 2 ≤ n) : ℚ := z ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩

theorem first_sign {z : Sign n} (hz : IsSign z) (hn : 2 ≤ n) :
    first z hn = 1 ∨ first z hn = -1 :=
  hz ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)

theorem neg_sign {z : Sign n} (hz : IsSign z) : IsSign (neg z) := by
  intro i j hij
  rcases hz i j hij with h | h <;> simp [neg, h]

theorem revcomp_sign {z : Sign n} (hz : IsSign z) : IsSign (revcomp z) :=
  fun i j hij => hz j.rev i.rev (Fin.rev_lt_rev.mpr hij)

theorem rev_sign {z : Sign n} (hz : IsSign z) : IsSign (rev z) :=
  neg_sign (revcomp_sign hz)

theorem first_revcomp (z : Sign n) (hn : 2 ≤ n) : first (revcomp z) hn = last z hn := by
  rfl

theorem first_rev (z : Sign n) (hn : 2 ≤ n) : first (rev z) hn = -last z hn :=
  congrArg Neg.neg (first_revcomp z hn)

theorem revcomp_twice (z : Sign n) : revcomp (revcomp z) = z := by
  funext i j
  simp [revcomp]

theorem rev_twice (z : Sign n) : rev (rev z) = z := by
  funext i j
  simp [rev, neg, revcomp]

def L (t : ℚ) (z : Sign n) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then t ^ (j.val - 1) * z i j else 0

def R (t : ℚ) (z : Sign n) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then t ^ (n - 1 - i.val - 1) * z i j else 0

def base (t : ℚ) (z : Sign n) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i < j ∧ j < k then -(t ^ (k.val - i.val - 2)) * z i j * z j k else 0

theorem decompose (t α β : ℚ) (z : Sign n) :
    H t α β z = base t z + (β * R t z - α * L t z) := by
  unfold H base L R
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h]
  ring

private theorem sum_rev (f : Fin n → ℚ) :
    (∑ i : Fin n, f i.rev) = ∑ i : Fin n, f i :=
  Equiv.sum_comp Fin.revPerm f

private theorem reindex₂ (f : Fin n → Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      ∑ i : Fin n, ∑ j : Fin n, f j.rev i.rev := by
  rw [Finset.sum_comm, ← sum_rev (fun j => ∑ i, f i j)]
  exact Finset.sum_congr rfl fun i _ => (sum_rev (fun j => f j i.rev)).symm

private theorem reindex₃ (f : Fin n → Fin n → Fin n → ℚ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f i j k) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, f k.rev j.rev i.rev := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, f k.rev j i.rev := reindex₂ (fun i k => ∑ j, f i j k)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, ← sum_rev (fun j => ∑ k : Fin n, f k.rev j i.rev)]

theorem base_revcomp (t : ℚ) (z : Sign n) : base t (revcomp z) = base t z := by
  unfold base
  rw [reindex₃]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [revcomp, Fin.rev_rev, Fin.rev_lt_rev]
  rw [show i.rev.val - k.rev.val - 2 = k.val - i.val - 2 by
        simp only [Fin.val_rev]; omega]
  simp only [@and_comm (j < k) (i < j)]
  split <;> ring

theorem L_revcomp (t : ℚ) (z : Sign n) : L t (revcomp z) = R t z := by
  unfold L R
  rw [reindex₂]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [revcomp, Fin.rev_rev, Fin.rev_lt_rev]
  rw [show i.rev.val - 1 = n - 1 - i.val - 1 by rw [Fin.val_rev]; omega]

theorem R_revcomp (t : ℚ) (z : Sign n) : R t (revcomp z) = L t z := by
  rw [← L_revcomp, revcomp_twice]

theorem base_neg (t : ℚ) (z : Sign n) : base t (neg z) = base t z := by
  simp [base, neg]

theorem L_neg (t : ℚ) (z : Sign n) : L t (neg z) = -L t z := by
  simp only [L, neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [h]

theorem R_neg (t : ℚ) (z : Sign n) : R t (neg z) = -R t z := by
  rw [← L_revcomp, ← L_revcomp]
  exact L_neg t (revcomp z)

theorem rev_diff (t α β : ℚ) (z : Sign n) :
    H t α β z - H t α β (rev z) = (β - α) * (L t z + R t z) := by
  rw [decompose, decompose, rev, base_neg, R_neg, L_neg,
      base_revcomp, L_revcomp, R_revcomp]
  ring

theorem revcomp_diff (t α β : ℚ) (z : Sign n) :
    H t α β z - H t α β (revcomp z) = (α + β) * (R t z - L t z) := by
  rw [decompose, decompose, base_revcomp, L_revcomp, R_revcomp]
  ring

theorem neg_eq (t α β : ℚ) (z : Sign n) : H t α β (neg z) = H t (-α) (-β) z := by
  rw [decompose, decompose, base_neg, R_neg, L_neg]
  ring

private def cost (j : ℕ) : ℚ :=
  if 2 ≤ j then (j : ℚ) * (1 / 4) ^ (j - 1) else 0

private def tail (j : ℕ) : ℚ :=
  if 2 ≤ j then (12 * (j : ℚ) + 4) / 9 * (1 / 4) ^ (j - 1) else 7 / 9

private theorem cost_eq (j : ℕ) : cost j = tail j - tail (j + 1) := by
  by_cases h : 2 ≤ j
  · simp only [cost, tail, if_pos h, if_pos (show 2 ≤ j + 1 by omega)]
    rw [show j + 1 - 1 = j - 1 + 1 by omega, pow_succ]
    push_cast
    ring
  · have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> norm_num [cost, tail]

private theorem cost_sum (n : ℕ) : (∑ j : Fin n, cost j.val) ≤ 7 / 9 := by
  rw [Fin.sum_univ_eq_sum_range cost]
  simp_rw [cost_eq]
  rw [Finset.sum_range_sub']
  have hp : 0 ≤ tail n := by unfold tail; split <;> positivity
  have ht : tail 0 = 7 / 9 := by norm_num [tail]
  linarith

private def col (t : ℚ) (z : Sign n) (j : Fin n) : ℚ :=
  ∑ i : Fin n, if i < j then t ^ (j.val - 1) * z i j else 0

private theorem col_bound {t : ℚ} {z : Sign n} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    (hz : IsSign z) (j : Fin n) :
    |col t z j| ≤ (j.val : ℚ) * (1 / 4) ^ (j.val - 1) := by
  have hi : Finset.univ.filter (fun i => i < j) = Finset.Iio j := by
    ext i
    simp
  unfold col
  rw [← Finset.sum_filter, hi]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.Iio j, (1 / 4 : ℚ) ^ (j.val - 1) := by
      refine Finset.sum_le_sum fun i hi' => ?_
      have ha : |z i j| = 1 := by
        rcases hz i j (Finset.mem_Iio.mp hi') with h | h <;> simp [h]
      rw [abs_mul, ha, mul_one, abs_of_nonneg (pow_nonneg ht _)]
      exact pow_le_pow_left₀ ht ht' _
    _ = _ := by rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]

private theorem col_error {t : ℚ} {z : Sign n} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    (hz : IsSign z) (hn : 2 ≤ n) (j : Fin n) :
    |col t z j - (if j = ⟨1, by omega⟩ then first z hn else 0)| ≤ cost j.val := by
  by_cases hj : j = ⟨1, by omega⟩
  · subst j
    have he (i : Fin n) : i < ⟨1, by omega⟩ ↔ i = ⟨0, by omega⟩ := by
      simp only [Fin.lt_def, Fin.ext_iff]
      omega
    simp [col, he, first, cost]
  · rw [if_neg hj, sub_zero]
    by_cases h : 2 ≤ j.val
    · rw [cost, if_pos h]
      exact col_bound ht ht' hz j
    · have hj' : j.val = 0 := by
        simp only [Fin.ext_iff] at hj
        omega
      simpa [cost, hj'] using col_bound ht ht' hz j

theorem L_error {t : ℚ} {z : Sign n} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    (hz : IsSign z) (hn : 2 ≤ n) : |L t z - first z hn| ≤ 7 / 9 := by
  have hL : L t z = ∑ j, col t z j := Finset.sum_comm
  have hF : first z hn = ∑ j : Fin n, if j = ⟨1, by omega⟩ then first z hn else 0 := by
    simp
  rw [hL, hF, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j _ => col_error ht ht' hz hn j)).trans (cost_sum n))

theorem R_error {t : ℚ} {z : Sign n} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    (hz : IsSign z) (hn : 2 ≤ n) : |R t z - last z hn| ≤ 7 / 9 := by
  simpa only [L_revcomp, first_revcomp] using L_error ht ht' (revcomp_sign hz) hn

variable {t α β : ℚ} {z : Sign n}

theorem rev_maximal (hz : Maximal t α β z) (he : α = β) :
    Maximal t α β (rev z) := by
  have h := rev_diff t α β z
  rw [he, sub_self, zero_mul] at h
  subst α
  refine ⟨rev_sign hz.1, fun w hw => ?_⟩
  rw [← sub_eq_zero.mp h]
  exact hz.2 w hw

theorem revcomp_maximal (hz : Maximal t α β z) (he : α + β = 0) :
    Maximal t α β (revcomp z) := by
  have h := revcomp_diff t α β z
  rw [he, zero_mul] at h
  refine ⟨revcomp_sign hz.1, fun w hw => ?_⟩
  rw [← sub_eq_zero.mp h]
  exact hz.2 w hw

theorem neg_maximal (hz : Maximal t 0 0 z) : Maximal t 0 0 (neg z) := by
  refine ⟨neg_sign hz.1, fun w hw => ?_⟩
  rw [neg_eq, neg_zero]
  exact hz.2 w hw

private theorem first_sq (hz : IsSign z) (hn : 2 ≤ n) :
    first z hn * first z hn = 1 := by
  rcases first_sign hz hn with h | h <;> norm_num [h]

private theorem leading (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) (hz : IsSign z)
    (hn : 2 ≤ n) : 2 / 9 ≤ L t z * first z hn := by
  obtain ⟨hl, hr⟩ := abs_le.mp (L_error ht ht' hz hn)
  rcases first_sign hz hn with h | h <;> rw [h] at hl hr ⊢ <;> linarith

theorem leading_bounds (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) (hz : IsSign z)
    (hn : 2 ≤ n) :
    2 / 9 ≤ L t z * first z hn ∧ 2 / 9 ≤ R t z * last z hn := by
  refine ⟨leading ht ht' hz hn, ?_⟩
  simpa only [L_revcomp, first_revcomp] using leading ht ht' (revcomp_sign hz) hn

theorem even_forced (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) (hz : Maximal t α β z)
    (hn : 2 ≤ n) (hp : last z hn = first z hn) :
    0 ≤ (β - α) * first z hn := by
  obtain ⟨hl, hr⟩ := leading_bounds ht ht' hz.1 hn
  rw [hp] at hr
  have hpos : 0 < (L t z + R t z) * first z hn := by
    rw [add_mul]
    linarith
  apply nonneg_of_mul_nonneg_left _ hpos
  rw [show (β - α) * first z hn * ((L t z + R t z) * first z hn) =
       (β - α) * (L t z + R t z) * (first z hn * first z hn) by ring,
      first_sq hz.1 hn, mul_one, ← rev_diff, sub_nonneg]
  exact hz.2 _ (rev_sign hz.1)

theorem odd_forced (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) (hz : Maximal t α β z)
    (hn : 2 ≤ n) (hp : last z hn = -first z hn) :
    (α + β) * first z hn ≤ 0 := by
  obtain ⟨hl, hr⟩ := leading_bounds ht ht' hz.1 hn
  rw [hp, mul_neg] at hr
  have hpos : 0 < (L t z - R t z) * first z hn := by
    rw [sub_mul]
    linarith
  apply neg_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ hpos
  rw [show -((α + β) * first z hn) * ((L t z - R t z) * first z hn) =
       (α + β) * (R t z - L t z) * (first z hn * first z hn) by ring,
      first_sq hz.1 hn, mul_one, ← revcomp_diff, sub_nonneg]
  exact hz.2 _ (revcomp_sign hz.1)

private theorem opposite_test {c x : ℚ} (hs : x = 1 ∨ x = -1)
    (h : 0 ≤ c * x) (h' : 0 ≤ c * -x) : c = 0 := by
  rcases hs with hx | hx <;> rw [hx] at h h' <;> linarith

theorem even_tie_iff (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) (hz : Maximal t α β z)
    (hn : 2 ≤ n) (hp : last z hn = first z hn) :
    (∃ w : Sign n, Maximal t α β w ∧ last w hn = first w hn ∧
      first w hn = -first z hn) ↔ α = β := by
  constructor
  · rintro ⟨w, hw, hwp, hwo⟩
    have h' := even_forced ht ht' hw hn hwp
    rw [hwo] at h'
    exact (sub_eq_zero.mp (opposite_test (first_sign hz.1 hn)
      (even_forced ht ht' hz hn hp) h')).symm
  · intro he
    have h₁ : first (rev z) hn = -first z hn := by rw [first_rev, hp]
    have h₂ := first_rev (rev z) hn
    rw [rev_twice] at h₂
    exact ⟨rev z, rev_maximal hz he, by linarith, h₁⟩

theorem odd_tie_iff (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) (hz : Maximal t α β z)
    (hn : 2 ≤ n) (hp : last z hn = -first z hn) :
    (∃ w : Sign n, Maximal t α β w ∧ last w hn = -first w hn ∧
      first w hn = -first z hn) ↔ α + β = 0 := by
  constructor
  · rintro ⟨w, hw, hwp, hwo⟩
    have h := odd_forced ht ht' hz hn hp
    have h' := odd_forced ht ht' hw hn hwp
    rw [hwo] at h'
    apply opposite_test (first_sign hz.1 hn) <;> linarith
  · intro he
    have h₁ : first (revcomp z) hn = -first z hn := by rw [first_revcomp, hp]
    have h₂ := first_revcomp (revcomp z) hn
    rw [revcomp_twice] at h₂
    exact ⟨revcomp z, revcomp_maximal hz he, by linarith, h₁⟩

end RCSymmetry
end

/- RCDefect -/
section
namespace RCEnergy
variable {n : Nat} {t α β : ℚ} {z : Sign n} {i j : Fin n}

def Rising (z : Sign n) (i : Fin n) : Prop :=
  ∃ a b : Fin n, i.val = a.val + 1 ∧ b.val = i.val + 1 ∧ z a i = 1 ∧ z i b = 1

def Falling (z : Sign n) (i : Fin n) : Prop :=
  ∃ a b : Fin n, i.val = a.val + 1 ∧ b.val = i.val + 1 ∧ z a i = -1 ∧ z i b = -1

def Defect (z : Sign n) (i : Fin n) : Prop := Rising z i ∨ Falling z i

theorem type_cases (hz : IsSign z) (i : Fin n) :
    Terminal i ∨ Peak z i ∨ Valley z i ∨ Rising z i ∨ Falling z i := by
  by_cases e : Terminal i
  · exact Or.inl e
  unfold Terminal at e
  let a : Fin n := ⟨i.val-1, by omega⟩
  let b : Fin n := ⟨i.val+1, by omega⟩
  have ha : i.val = a.val+1 := by dsimp [a]; omega
  have hb : b.val = i.val+1 := rfl
  rcases hz a i (by omega) with hl|hl <;> rcases hz i b (by omega) with hr|hr
  · exact .inr (.inr (.inr (.inl ⟨a,b,ha,hb,hl,hr⟩)))
  · exact .inr (.inl ⟨a,b,ha,hb,hl,hr⟩)
  · exact .inr (.inr (.inl ⟨a,b,ha,hb,hl,hr⟩))
  · exact .inr (.inr (.inr (.inr ⟨a,b,ha,hb,hl,hr⟩)))

theorem rising_fields (h : Admissible t α β) (hz : IsSign z) (hi : Rising z i) :
    A t < P t α z i ∧ Q t β z i < -A t := by
  obtain ⟨a,b,ha,hb,hu,hv⟩ := hi
  have l := near_P h hz ha
  have r := near_Q h hz hb
  rw [hu, one_mul] at l
  rw [hv, neg_one_mul] at r
  exact ⟨l, by linarith⟩

theorem falling_fields (h : Admissible t α β) (hz : IsSign z) (hi : Falling z i) :
    P t α z i < -A t ∧ A t < Q t β z i := by
  obtain ⟨a,b,ha,hb,hu,hv⟩ := hi
  have l := near_P h hz ha
  have r := near_Q h hz hb
  rw [hu, neg_one_mul] at l
  rw [hv, neg_neg, one_mul] at r
  exact ⟨by linarith,r⟩

theorem peak_rising (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Peak z i) (hj : Rising z j) : z i j = -1 := by
  apply neg_of_gt h.1 hz hij
  linarith only [(peak_fields h hz.1 hi).1, (rising_fields h hz.1 hj).2, A_nonneg h]

theorem rising_valley (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Rising z i) (hj : Valley z j) : z i j = -1 := by
  apply neg_of_gt h.1 hz hij
  linarith only [(rising_fields h hz.1 hi).1, (valley_fields h hz.1 hj).2, A_nonneg h]

theorem terminal_rising (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Terminal i) (hj : Rising z j) : z i j = -1 := by
  exact neg_of_gt h.1 hz hij (lt_of_lt_of_le (rising_fields h hz.1 hj).2 (terminal_P h z hij hi).1)

theorem rising_terminal (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Rising z i) (hj : Terminal j) : z i j = -1 := by
  exact neg_of_gt h.1 hz hij (lt_of_le_of_lt (terminal_Q h z hij hj).2 (rising_fields h hz.1 hi).1)

theorem valley_falling (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Valley z i) (hj : Falling z j) : z i j = 1 := by
  apply pos_of_lt h.1 hz hij
  linarith only [(valley_fields h hz.1 hi).1, (falling_fields h hz.1 hj).2, A_nonneg h]

theorem falling_peak (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Falling z i) (hj : Peak z j) : z i j = 1 := by
  apply pos_of_lt h.1 hz hij
  linarith only [(falling_fields h hz.1 hi).1, (peak_fields h hz.1 hj).2, A_nonneg h]

theorem terminal_falling (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Terminal i) (hj : Falling z j) : z i j = 1 := by
  exact pos_of_lt h.1 hz hij (lt_of_le_of_lt (terminal_P h z hij hi).2 (falling_fields h hz.1 hj).2)

theorem falling_terminal (h : Admissible t α β) (hz : Maximal t α β z) (hij : i < j)
    (hi : Falling z i) (hj : Terminal j) : z i j = 1 := by
  exact pos_of_lt h.1 hz hij (lt_of_lt_of_le (falling_fields h hz.1 hi).1 (terminal_Q h z hij hj).1)

theorem no_first_defect (h : Admissible t α β) (hz : Maximal t α β z)
    (hi : i.val = 1) : ¬ Defect z i := by
  rintro (hr|hf)
  · obtain ⟨a,b,ha,hb,hu,hv⟩ := hr
    have he := terminal_rising h hz (i:=a) (j:=i) (by omega) (.inl (by omega)) ⟨a,b,ha,hb,hu,hv⟩
    linarith
  · obtain ⟨a,b,ha,hb,hu,hv⟩ := hf
    have he := terminal_falling h hz (i:=a) (j:=i) (by omega) (.inl (by omega)) ⟨a,b,ha,hb,hu,hv⟩
    linarith

theorem no_last_defect (h : Admissible t α β) (hz : Maximal t α β z)
    (hi : i.val + 2 = n) : ¬ Defect z i := by
  rintro (hr|hf)
  · obtain ⟨a,b,ha,hb,hu,hv⟩ := hr
    have he := rising_terminal h hz (i:=i) (j:=b) (by omega) ⟨a,b,ha,hb,hu,hv⟩ (.inr (by omega))
    linarith
  · obtain ⟨a,b,ha,hb,hu,hv⟩ := hf
    have he := falling_terminal h hz (i:=i) (j:=b) (by omega) ⟨a,b,ha,hb,hu,hv⟩ (.inr (by omega))
    linarith

theorem no_three_equal (h : Admissible t α β) (hz : Maximal t α β z) {a b c d : Fin n}
    (hab : b.val = a.val+1) (hbc : c.val = b.val+1) (hcd : d.val = c.val+1)
    (h₁ : z a b = z b c) (h₂ : z b c = z c d) : False := by
  have pl := near_P h hz.1 hab
  have qr := near_Q h hz.1 hcd
  have s := stationary h.1 hz (i:=b) (j:=c) (by omega)
  rw [h₁] at pl
  rw [← h₂] at qr
  have hn := A_nonneg h
  rcases hz.1 b c (by omega) with e | e <;> rw [e] at s pl qr <;> linarith

theorem no_adjacent_defects (h : Admissible t α β) (hz : Maximal t α β z)
    (hij : j.val = i.val + 1) : ¬(Defect z i ∧ Defect z j) := by
  rintro ⟨(hi|hi),(hj|hj)⟩
  all_goals
    obtain ⟨a,b,ha,hb,hu,hv⟩ := hi
    obtain ⟨c,d,hc,hd,hx,hy⟩ := hj
    have hbj : b = j := by omega
    have hci : c = i := by omega
    subst b; subst c
    exact no_three_equal h hz ha hij hd (hu.trans hv.symm) (hx.trans hy.symm)

end RCEnergy
end

/- RCOrient -/
section
namespace RCOrient

open RCEnergy RCSymmetry RCRank RCPerm

variable {n l r : ℕ} {z : Sign n}

def NoDefects (z : Sign n) : Prop := ∀ i, ¬ Defect z i

theorem opposite (hz : IsSign z) (ha : NoDefects z) {a i b : Fin n}
    (hl : i.val = a.val + 1) (hr : b.val = i.val + 1) : z i b = -z a i := by
  rcases hz a i (by omega) with h₁ | h₁ <;> rcases hz i b (by omega) with h₂ | h₂
  · exact (ha i (.inl ⟨a, b, hl, hr, h₁, h₂⟩)).elim
  · rw [h₁, h₂]
  · rw [h₁, h₂, neg_neg]
  · exact (ha i (.inr ⟨a, b, hl, hr, h₁, h₂⟩)).elim

theorem adjacent (hz : IsSign z) (ha : NoDefects z) (hn : 2 ≤ n)
    {a b : Fin n} (hab : b.val = a.val + 1) :
    z a b = if a.val % 2 = 0 then first z hn else -first z hn := by
  have h : ∀ m : ℕ, ∀ hm : m + 1 < n,
      z ⟨m, by omega⟩ ⟨m + 1, hm⟩ =
        if m % 2 = 0 then first z hn else -first z hn := by
    intro m
    induction m with
    | zero =>
      intro _
      rfl
    | succ m ih =>
      intro hm
      have hp := opposite hz ha (a := ⟨m, by omega⟩) (i := ⟨m + 1, by omega⟩)
        (b := ⟨m + 1 + 1, hm⟩) rfl rfl
      rw [hp, ih (by omega)]
      by_cases he : m % 2 = 0
      · rw [if_pos he, if_neg (by omega)]
      · rw [if_neg he, if_pos (by omega), neg_neg]
  have e : b = ⟨a.val + 1, by omega⟩ := Fin.ext hab
  rw [e]
  exact h a.val (by omega)

theorem last_sign (hz : IsSign z) (ha : NoDefects z) (hn : 2 ≤ n) :
    last z hn = if (n - 2) % 2 = 0 then first z hn else -first z hn := by
  unfold last
  exact adjacent hz ha hn (a := ⟨n - 2, by omega⟩) (b := ⟨n - 1, by omega⟩)
    (by simp; omega)

theorem even_last {k : ℕ} {z : Sign (2 * k)} (hk : 2 ≤ k)
    (hz : IsSign z) (ha : NoDefects z) : last z (by omega) = first z (by omega) := by
  rw [last_sign hz ha, if_pos (by omega)]

theorem odd_last {k : ℕ} {z : Sign (2 * k + 1)} (hk : 1 ≤ k)
    (hz : IsSign z) (ha : NoDefects z) : last z (by omega) = -first z (by omega) := by
  rw [last_sign hz ha, if_neg (by omega)]

theorem pattern (d : Shape n l r) (hz : IsSign z) (ha : NoDefects z)
    (hf : first z (by have := d.hn; omega) = if d.x = 1 then -1 else 1) :
    HasPattern d.layout z := by
  have hn : 2 ≤ n := by have := d.hn; omega
  constructor
  · intro j
    let i := low d.layout j
    have hv : i.val = d.x + 2 * j.val := d.low_val j
    have hp : 0 < i.val ∧ i.val + 1 < n := d.low_interior j
    let a : Fin n := ⟨i.val - 1, by omega⟩
    let b : Fin n := ⟨i.val + 1, by omega⟩
    have hl : i.val = a.val + 1 := by dsimp [a]; omega
    have hr : b.val = i.val + 1 := rfl
    have hsign : z a i = -1 := by
      rw [adjacent hz ha hn hl, hf]
      rcases d.hx with hx | hx
      · rw [if_pos (show a.val % 2 = 0 by omega), if_pos hx]
      · rw [if_neg (show a.val % 2 ≠ 0 by omega), if_neg (by omega)]
    exact ⟨a, b, hl, hr, hsign, by change z i b = 1; rw [opposite hz ha hl hr, hsign, neg_neg]⟩
  · intro j
    let i := high d.layout j
    have hv : i.val = 3 - d.x + 2 * j.val := d.high_val j
    have hp : 0 < i.val ∧ i.val + 1 < n := d.high_interior j
    let a : Fin n := ⟨i.val - 1, by omega⟩
    let b : Fin n := ⟨i.val + 1, by omega⟩
    have hl : i.val = a.val + 1 := by dsimp [a]; omega
    have hr : b.val = i.val + 1 := rfl
    have hsign : z a i = 1 := by
      rw [adjacent hz ha hn hl, hf]
      rcases d.hx with hx | hx
      · rw [if_neg (show a.val % 2 ≠ 0 by omega), if_pos hx, neg_neg]
      · rw [if_pos (show a.val % 2 = 0 by omega), if_neg (by omega)]
    exact ⟨a, b, hl, hr, hsign, by change z i b = -1; rw [opposite hz ha hl hr, hsign]⟩

theorem pattern_evenA {k : ℕ} {z : Sign (2 * k)} (hk : 2 ≤ k)
    (hz : IsSign z) (ha : NoDefects z) (hf : first z (by omega) = -1) :
    HasPattern (evenA k hk).layout z :=
  pattern (evenA k hk) hz ha hf

theorem pattern_evenB {k : ℕ} {z : Sign (2 * k)} (hk : 2 ≤ k)
    (hz : IsSign z) (ha : NoDefects z) (hf : first z (by omega) = 1) :
    HasPattern (evenB k hk).layout z :=
  pattern (evenB k hk) hz ha hf

theorem pattern_oddA {k : ℕ} {z : Sign (2 * k + 1)} (hk : 1 ≤ k)
    (hz : IsSign z) (ha : NoDefects z) (hf : first z (by omega) = -1) :
    HasPattern (oddA k hk).layout z :=
  pattern (oddA k hk) hz ha hf

theorem pattern_oddB {k : ℕ} {z : Sign (2 * k + 1)} (hk : 1 ≤ k)
    (hz : IsSign z) (ha : NoDefects z) (hf : first z (by omega) = 1) :
    HasPattern (oddB k hk).layout z :=
  pattern (oddB k hk) hz ha hf

theorem layered_first (d : Shape n l r) (hs : Layered d.layout z) :
    first z (by have := d.hn; omega) = if d.x = 1 then -1 else 1 := by
  have hn := d.hn
  have hy := d.hy
  unfold RCBoundary.Step at hy
  have hm : mid d.layout 0 = ⟨0, by omega⟩ := by
    apply Fin.ext
    simp
  unfold first
  rw [← hm]
  rcases d.hx with hx | hx
  · have hl : 0 < l := by have := d.low_size; omega
    let j : Fin l := ⟨0, hl⟩
    have hj : low d.layout j = ⟨1, by omega⟩ := by
      apply Fin.ext
      simp [j, hx]
    rw [if_pos hx, ← hj]
    exact (hs.1 j 0).2 (by rw [hm, hj]; simp)
  · have hr : 0 < r := by have := d.high_size; omega
    let j : Fin r := ⟨0, hr⟩
    have hj : high d.layout j = ⟨1, by omega⟩ := by
      apply Fin.ext
      simp [j, hx]
    rw [if_neg (by omega), ← hj]
    exact (hs.2.1 0 j).1 (by rw [hm, hj]; simp)

theorem separated_first (d : Shape n l r) {π : RCRank.P n} (hs : Separated d.layout π) :
    first (ofPerm π) (by have := d.hn; omega) = if d.x = 1 then -1 else 1 :=
  layered_first d ((layered_perm_iff d.layout π).mpr hs)

theorem disjoint {l' r' : ℕ} (d : Shape n l r) (e : Shape n l' r') (hne : d.x ≠ e.x)
    {π : RCRank.P n} (hd : Separated d.layout π) (he : Separated e.layout π) : False := by
  have h := (separated_first d hd).symm.trans (separated_first e he)
  rcases d.hx with h₁ | h₁ <;> rcases e.hx with h₂ | h₂
  all_goals first | omega | norm_num [h₁, h₂] at h

theorem disjoint_even {k : ℕ} (hk : 2 ≤ k) {π : RCRank.P (2 * k)}
    (ha : Separated (evenA k hk).layout π) (hb : Separated (evenB k hk).layout π) :
    False :=
  disjoint (evenA k hk) (evenB k hk) (show (1 : ℕ) ≠ 2 by decide) ha hb

theorem disjoint_odd {k : ℕ} (hk : 1 ≤ k) {π : RCRank.P (2 * k + 1)}
    (ha : Separated (oddA k hk).layout π) (hb : Separated (oddB k hk).layout π) :
    False :=
  disjoint (oddA k hk) (oddB k hk) (show (1 : ℕ) ≠ 2 by decide) ha hb

end RCOrient
end

/- RCSplit -/
section
namespace RCSplit
open RCBoundary

def eqp (d : State) : Bool := decide (d.a = d.b)
def endpoint (d : State) : ℕ := if d.a = d.b then 2 else 1
def α (d : State) : ℚ := field d.R d.a
def β (d : State) : ℚ := field d.R d.b

theorem even_tie (d : State) : α d - β d = 0 ↔ d.a = d.b := by
  rw [sub_eq_zero]
  exact field_eq d.R_ge_two d.a d.b

theorem odd_strict (d : State) : α d + β d ≠ 0 := d.no_field_tie

theorem step1 : Step 1 := Or.inl rfl
theorem step2 : Step 2 := Or.inr rfl

def orient (tie : Prop) [Decidable tie] (o : Bool) (A B : ℕ) : ℕ :=
  if tie then A + B else if o then B else A

variable (D : State → ℕ → ℕ)

def evenA (d : State) (k : ℕ) : ℕ :=
  D (d.child false 1 2 step1 step2) (k - 1) * D (d.child true 2 1 step2 step1) (k - 1)

def evenB (d : State) (k : ℕ) : ℕ :=
  D (d.child false 2 1 step2 step1) (k - 1) * D (d.child true 1 2 step1 step2) (k - 1)

def oddA (d : State) (k : ℕ) : ℕ :=
  D (d.child false 1 1 step1 step1) k * D (d.child true 2 2 step2 step2) (k - 1)

def oddB (d : State) (k : ℕ) : ℕ :=
  D (d.child false 2 2 step2 step2) (k - 1) * D (d.child true 1 1 step1 step1) k

structure Catalogue (C : ℕ → ℕ) : Prop where
  empty : ∀ d, D d 0 = 1
  singleton : ∀ d, D d 1 = 1
  pair : ∀ d, D d 2 = endpoint d
  even_child : ∀ d k, 2 ≤ k → ∃ o : Bool,
    D d (2 * k) = endpoint d *
      orient (α d - β d = 0) o (evenA D d k) (evenB D d k)
  odd_child : ∀ d k, 1 ≤ k → ∃ o : Bool,
    D d (2 * k + 1) = endpoint d *
      orient (α d + β d = 0) o (oddA D d k) (oddB D d k)
  even_root : ∀ k, 2 ≤ k →
    let A := D (State.first 1 2 step1 step2) (k - 1)
    let B := D (State.first 2 1 step2 step1) (k - 1)
    C (2 * k) = 2 * (A * B + B * A)
  odd_root : ∀ k, 1 ≤ k →
    let A := D (State.first 1 1 step1 step1) k
    let B := D (State.first 2 2 step2 step2) (k - 1)
    C (2 * k + 1) = 2 * (A * B + B * A)

variable {D} {C : ℕ → ℕ}

namespace Catalogue

theorem unique (h : Catalogue D C) (d : State) (m : ℕ) (hne : d.a ≠ d.b) :
    D d m = 1 := by
  induction m using Nat.strongRecOn generalizing d with
  | ind m ih =>
    by_cases hm : m ≤ 2
    · have hsmall : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hsmall with rfl | rfl | rfl <;>
        simp [h.empty, h.singleton, h.pair, endpoint, hne]
    have rigid : ∀ n, n < m → ∀ (flip : Bool) (i j : ℕ) (hi : Step i) (hj : Step j),
        D (d.child flip i j hi hj) n = 1 := by
      intro n hn flip i j hi hj
      apply ih n hn
      intro he
      exact hne ((d.child_eq_iff flip i j hi hj).mp he).1
    let k := m / 2
    have hk : k = m / 2 := rfl
    have h₁ := rigid (k - 1) (by omega)
    have h₂ := rigid k (by omega)
    by_cases he : m % 2 = 0
    · obtain ⟨o, ho⟩ := h.even_child d k (by omega)
      rw [show m = 2 * k by omega, ho]
      simp [endpoint, orient, even_tie, hne, evenA, evenB, h₁]
    · obtain ⟨o, ho⟩ := h.odd_child d k (by omega)
      rw [show m = 2 * k + 1 by omega, ho]
      simp [endpoint, orient, odd_strict, hne, oddA, oddB, h₁, h₂]

theorem even_products (h : Catalogue D C) (d : State) (k : ℕ) :
    evenA D d k = 1 ∧ evenB D d k = 1 := by
  have h₁ (flip : Bool) : D (d.child flip 1 2 step1 step2) (k - 1) = 1 := by
    apply h.unique
    simp [State.child_eq_iff]
  have h₂ (flip : Bool) : D (d.child flip 2 1 step2 step1) (k - 1) = 1 := by
    apply h.unique
    simp [State.child_eq_iff]
  simp [evenA, evenB, h₁, h₂]

theorem recurrence (h : Catalogue D C) : RCCount.Recurrence eqp D C where
  empty := h.empty
  singleton := h.singleton
  pair d := by simp [h.pair, eqp, endpoint]
  even_child d k hk := by
    refine ⟨d.child false 1 2 step1 step2, d.child true 2 1 step2 step1, ?_, ?_, ?_⟩
    · simp [eqp, State.child_eq_iff]
    · simp [eqp, State.child_eq_iff]
    · obtain ⟨o, ho⟩ := h.even_child d k hk
      obtain ⟨ha, hb⟩ := h.even_products d k
      rw [ho, ha, hb, Nat.mul_assoc]
      change _ = _ * evenA D d k
      rw [ha]
      by_cases he : d.a = d.b <;> simp [eqp, endpoint, orient, even_tie, he]
  odd_child d k hk := by
    obtain ⟨o, ho⟩ := h.odd_child d k hk
    cases o with
    | false =>
      refine ⟨d.child true 2 2 step2 step2, d.child false 1 1 step1 step1, ?_, ?_, ?_⟩
      · simp [eqp, State.child_eq_iff]
      · simp [eqp, State.child_eq_iff]
      · rw [ho]
        simp [eqp, endpoint, orient, odd_strict, oddA]
        ac_rfl
    | true =>
      refine ⟨d.child false 2 2 step2 step2, d.child true 1 1 step1 step1, ?_, ?_, ?_⟩
      · simp [eqp, State.child_eq_iff]
      · simp [eqp, State.child_eq_iff]
      · rw [ho]
        simp [eqp, endpoint, orient, odd_strict, oddB]
        ac_rfl
  even_root k hk := by
    refine ⟨State.first 1 2 step1 step2, State.first 2 1 step2 step1, ?_, ?_, ?_⟩
    · simp [eqp, State.first_eq_iff]
    · simp [eqp, State.first_eq_iff]
    · have hr := h.even_root k hk
      dsimp only at hr
      rw [hr]
      ring
  odd_root k hk := by
    refine ⟨State.first 2 2 step2 step2, State.first 1 1 step1 step1, ?_, ?_, ?_⟩
    · simp [eqp, State.first_eq_iff]
    · simp [eqp, State.first_eq_iff]
    · have hr := h.odd_root k hk
      dsimp only at hr
      rw [hr]
      ring

theorem main (h : Catalogue D C) : ∀ n : ℕ, 3 ≤ n →
    (Even n → C n = 4) ∧
    (∀ k : ℕ, n = 2 * k + 1 → ∃ j : ℕ, j ≤ k + 1 ∧ C n = 2 ^ j) :=
  RCCount.main_of_recurrence h.recurrence

theorem closed (h : Catalogue D C) (u : ℕ) (hu : 3 ≤ u) :
    C (2 * u - 1) = 2 ^ (3 * RCCount.scale u + u / 2 ^ RCCount.scale u) :=
  RCCount.root_formula h.recurrence u hu

theorem cubic (h : Catalogue D C) (u : ℕ) (hu : 3 ≤ u) :
    3 * C (2 * u - 1) ≤ u ^ 3 ∧ u ^ 3 < 8 * C (2 * u - 1) :=
  RCCount.root_cubic h.recurrence u hu

end Catalogue
end RCSplit
end

/- RCOrbits -/
section
namespace RCOrbits
open RCEnergy RCPerm RCSymmetry RCOrient

variable {n : ℕ} {t α β : ℚ}

def Present (t α β : ℚ) (hn : 2 ≤ n) (s : ℚ) : Prop :=
  ∃ z : Sign n, Maximal t α β z ∧ first z hn = s

theorem present_or (t α β : ℚ) (hn : 2 ≤ n) :
    Present t α β hn (-1) ∨ Present t α β hn 1 := by
  obtain ⟨z, hz⟩ := exists_maximal n t α β
  rcases first_sign hz.1 hn with hf | hf
  · exact .inr ⟨z, hz, hf⟩
  · exact .inl ⟨z, hz, hf⟩

theorem present_root (t : ℚ) (hn : 2 ≤ n) :
    Present t 0 0 hn (-1) ∧ Present t 0 0 hn 1 := by
  obtain ⟨z, hz⟩ := exists_maximal n t 0 0
  have hf : first (neg z) hn = -first z hn := rfl
  rcases first_sign hz.1 hn with h | h
  · exact ⟨⟨neg z, neg_maximal hz, by rw [hf,h]⟩, ⟨z,hz,h⟩⟩
  · exact ⟨⟨z,hz,h⟩, ⟨neg z,neg_maximal hz,by rw [hf,h,neg_neg]⟩⟩

theorem present_even {k : ℕ} (hk : 2 ≤ k) (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    (ha : ∀ z : Sign (2 * k), Maximal t α β z → NoDefects z) :
    let hn : 2 ≤ 2 * k := by omega
    (Present t α β hn (-1) ∧ Present t α β hn 1) ↔ α - β = 0 := by
  intro hn
  rw [sub_eq_zero]
  constructor
  · rintro ⟨⟨z,hz,hf⟩, ⟨w,hw,hg⟩⟩
    exact (even_tie_iff ht ht' hz hn (even_last hk hz.1 (ha _ hz))).mp
      ⟨w,hw,even_last hk hw.1 (ha _ hw),by rw [hf,hg,neg_neg]⟩
  · intro he
    obtain ⟨z,hz⟩ := exists_maximal (2 * k) t α β
    obtain ⟨w,hw,_,hopp⟩ := (even_tie_iff ht ht' hz hn (even_last hk hz.1 (ha _ hz))).mpr he
    rcases first_sign hz.1 hn with hf | hf
    · exact ⟨⟨w,hw,by rw [hopp,hf]⟩, ⟨z,hz,hf⟩⟩
    · exact ⟨⟨z,hz,hf⟩, ⟨w,hw,by rw [hopp,hf,neg_neg]⟩⟩

theorem present_odd {k : ℕ} (hk : 1 ≤ k) (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    (ha : ∀ z : Sign (2 * k + 1), Maximal t α β z → NoDefects z) :
    let hn : 2 ≤ 2 * k + 1 := by omega
    (Present t α β hn (-1) ∧ Present t α β hn 1) ↔ α + β = 0 := by
  intro hn
  constructor
  · rintro ⟨⟨z,hz,hf⟩, ⟨w,hw,hg⟩⟩
    exact (odd_tie_iff ht ht' hz hn (odd_last hk hz.1 (ha _ hz))).mp
      ⟨w,hw,odd_last hk hw.1 (ha _ hw),by rw [hf,hg,neg_neg]⟩
  · intro he
    obtain ⟨z,hz⟩ := exists_maximal (2 * k + 1) t α β
    obtain ⟨w,hw,_,hopp⟩ := (odd_tie_iff ht ht' hz hn (odd_last hk hz.1 (ha _ hz))).mpr he
    rcases first_sign hz.1 hn with hf | hf
    · exact ⟨⟨w,hw,by rw [hopp,hf]⟩, ⟨z,hz,hf⟩⟩
    · exact ⟨⟨z,hz,hf⟩, ⟨w,hw,by rw [hopp,hf,neg_neg]⟩⟩

noncomputable def W (t α β : ℚ) (n : ℕ) : Finset (RCRank.P n) := by
  classical
  exact Finset.univ.filter fun π => Maximal t α β (ofPerm π)

noncomputable def branch (t α β : ℚ) (hn : 2 ≤ n) (s : ℚ) : Finset (RCRank.P n) :=
  (W t α β n).filter fun π => first (ofPerm π) hn = s

noncomputable def fiber {l r : ℕ} (d : RCRank.Shape n l r) (t α β : ℚ) :
    Finset (RCRank.P n) := by
  classical
  exact (W t α β n).filter (RCRank.Separated d.layout)

def Available {l r : ℕ} (d : RCRank.Shape n l r) (t α β : ℚ) : Prop :=
  ∃ z : Sign n, Maximal t α β z ∧
    first z (by have := d.hn; omega) = if d.x = 1 then -1 else 1

theorem mem_W {π : RCRank.P n} :
    π ∈ W t α β n ↔ Maximal t α β (ofPerm π) := by
  classical
  simp [W]

theorem mem_fiber {l r : ℕ} {d : RCRank.Shape n l r} {π : RCRank.P n} :
    π ∈ fiber d t α β ↔ Maximal t α β (ofPerm π) ∧ RCRank.Separated d.layout π := by
  classical
  simp [fiber, mem_W]

theorem mem_branch {π : RCRank.P n} {s : ℚ} {hn : 2 ≤ n} :
    π ∈ branch t α β hn s ↔ Maximal t α β (ofPerm π) ∧ first (ofPerm π) hn = s := by
  simp [branch, mem_W]

theorem W_eq_Opt (h : ∃ ρ : RCRank.P n, Maximal t α β (ofPerm ρ)) :
    W t α β n = Opt t α β n := by
  ext π
  rw [mem_W, mem_Opt_iff_maximal h]

theorem partition (t α β : ℚ) (hn : 2 ≤ n) :
    (W t α β n).card =
      (branch t α β hn (-1)).card + (branch t α β hn 1).card := by
  classical
  have hsplit : W t α β n = branch t α β hn (-1) ∪ branch t α β hn 1 := by
    ext π
    simp only [mem_W, Finset.mem_union, mem_branch]
    rcases first_sign (isSign π) hn with h | h <;> rw [h] <;> norm_num
  have hd : Disjoint (branch t α β hn (-1)) (branch t α β hn 1) := by
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    have e := (mem_branch.mp h₁).2.symm.trans (mem_branch.mp h₂).2
    norm_num at e
  rw [hsplit, Finset.card_union_of_disjoint hd]

theorem absent {s : ℚ} {hn : 2 ≤ n} (ha : ¬ Present t α β hn s) :
    (branch t α β hn s).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun π h => ha ⟨ofPerm π, mem_branch.mp h⟩

theorem orient_count (hn : 2 ≤ n) (tie : Prop) [Decidable tie]
    (htie : (Present t α β hn (-1) ∧ Present t α β hn 1) ↔ tie)
    (m A B : ℕ)
    (hA : Present t α β hn (-1) → (branch t α β hn (-1)).card = m * A)
    (hB : Present t α β hn 1 → (branch t α β hn 1).card = m * B) :
    ∃ o : Bool, (W t α β n).card = m * RCSplit.orient tie o A B := by
  rw [partition t α β hn]
  by_cases h : tie
  · obtain ⟨ha, hb⟩ := htie.mpr h
    exact ⟨false, by simp [RCSplit.orient, h, hA ha, hB hb, Nat.mul_add]⟩
  · rcases present_or t α β hn with ha | hb
    · have hx : ¬Present t α β hn 1 := fun hb => h (htie.mp ⟨ha,hb⟩)
      exact ⟨false, by simp [RCSplit.orient, h, hA ha, absent hx]⟩
    · have hx : ¬Present t α β hn (-1) := fun ha => h (htie.mp ⟨ha,hb⟩)
      exact ⟨true, by simp [RCSplit.orient, h, hB hb, absent hx]⟩

theorem root_count (t : ℚ) (hn : 2 ≤ n) (A B : ℕ)
    (hA : Present t 0 0 hn (-1) → (branch t 0 0 hn (-1)).card = 2 * A)
    (hB : Present t 0 0 hn 1 → (branch t 0 0 hn 1).card = 2 * B) :
    (W t 0 0 n).card = 2 * (A + B) := by
  obtain ⟨ha, hb⟩ := present_root t hn
  rw [partition t 0 0 hn, hA ha, hB hb, Nat.mul_add]

end RCOrbits
end

/- RCEnd -/
section
namespace RCEnd
open RCEnergy RCRank RCPerm
variable {t α β : ℚ} {n l r : ℕ}

theorem H_two (t α β : ℚ) (z : Sign 2) :
    H t α β z = (β-α) * z 0 1 := by
  norm_num [H, Fin.sum_univ_two]

theorem realizes_small (hn : n ≤ 1) (z : Sign n) : Agrees z (ofPerm 1) := by
  intro i j hij
  omega

theorem maximal_small (hn : n ≤ 1) (t α β : ℚ) (π : RCRank.P n) :
    Maximal t α β (ofPerm π) := by
  refine ⟨isSign π, ?_⟩
  intro w _
  exact le_of_eq (energy_eq (show Agrees w (ofPerm π) from fun i j hij => by omega) _ _ _)

theorem small_card (hn : n ≤ 1) (t α β : ℚ) : (Opt t α β n).card = 1 := by
  classical
  have h : Opt t α β n = Finset.univ := by
    ext π; exact iff_of_true (unrestricted_to_perm (maximal_small hn _ _ _ π)) (Finset.mem_univ π)
  rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  interval_cases n <;> rfl

theorem realizes_two {z : Sign 2} (hz : IsSign z) : ∃ π : RCRank.P 2, Agrees z (ofPerm π) := by
  rcases hz 0 1 (by decide) with h | h
  · refine ⟨1, ?_⟩
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i; subst j
    rw [h]; rfl
  · refine ⟨Fin.revPerm, ?_⟩
    intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i; subst j
    rw [h]; rfl

theorem pair_has_max (t α β : ℚ) : ∃ π : RCRank.P 2, Maximal t α β (ofPerm π) := by
  obtain ⟨z,h⟩ := exists_maximal 2 t α β
  obtain ⟨π,he⟩ := realizes_two h.1
  exact ⟨π, Maximal_congr h he⟩

private theorem perm2_eq {π τ : RCRank.P 2} (h : ofPerm π 0 1 = ofPerm τ 0 1) :
    π = τ := by
  have hp := π.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have hq := τ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  rw [ofPerm_def, ofPerm_def] at h
  apply Equiv.ext
  intro i
  split_ifs at h <;> try norm_num at h
  all_goals fin_cases i <;> simp <;> omega

theorem pair_card (t α β : ℚ) :
    (Opt t α β 2).card = if α = β then 2 else 1 := by
  classical
  by_cases hab : α = β
  · have hu : Opt t α β 2 = Finset.univ := by
      ext π; simp [mem_Opt, H_two, hab]
    rw [hu, if_pos hab, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  · obtain ⟨π,h⟩ := pair_has_max t α β
    have hu : Opt t α β 2 = {π} := by
      ext τ
      rw [Finset.mem_singleton]
      constructor
      · intro ht
        have he := le_antisymm (h.2 (ofPerm τ) (isSign τ)) (mem_Opt.mp ht π)
        rw [H_two, H_two] at he
        exact perm2_eq (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hab)) he)
      · rintro rfl
        exact unrestricted_to_perm h
    rw [hu, if_neg hab, Finset.card_singleton]

end RCEnd
end

/- RCFiber -/
section
namespace RCFiber
open RCRank RCEnergy RCPerm RCOrient RCOrbits RCBoundary RCProduct

variable {n l r : ℕ} {R a b : ℚ} {t α β : ℚ}

theorem exists_blend (d : Shape n l r) (had : Admissible t α β)
    (ha : ∀ z : Sign n, Maximal t α β z → NoDefects z)
    (hav : Available d t α β) :
    ∃ e v u, Maximal t α β (blend d.layout e v u) := by
  obtain ⟨z,hz,hf⟩ := hav
  have hp := pattern d hz.1 (ha z hz) hf
  exact ⟨_,_,_,Maximal_congr hz (blend_agrees (d.layered had hz hp))⟩

noncomputable def lowSet (d : Shape n l r) (R a b : ℚ) :=
  W (1/R^2) (field (R^2) (a/R^d.x)) (field (R^2) (b/R^d.y)) l

noncomputable def highSet (d : Shape n l r) (R a b : ℚ) :=
  W (1/R^2) (field (R^2) ((K R-a)/R^(3-d.x)))
    (field (R^2) ((K R-b)/R^(3-d.y))) r

theorem mem_complement {π : RCRank.P n} :
    π ∈ (W t α β n).image complement ↔ Maximal t α β (-ofPerm π) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨τ,hτ,rfl⟩
    have h := (complement_agrees (complement τ)).symm
    rw [complement_involution] at h
    exact Maximal_congr (mem_W.mp hτ) h.symm
  · intro h
    exact ⟨complement π, mem_W.mpr (Maximal_congr h (complement_agrees _).symm),
      complement_involution π⟩

theorem factor (d : Shape n l r) (hR : 2 ≤ R)
    (had : Admissible (1/R) (field R a) (field R b))
    (ha : ∀ z : Sign n, Maximal (1/R) (field R a) (field R b) z → NoDefects z)
    (hav : Available d (1/R) (field R a) (field R b)) :
    fiber d (1/R) (field R a) (field R b) =
      family d.layout (Opt (1/R) (field R a) (field R b) 2)
        (lowSet d R a b) ((highSet d R a b).image complement) := by
  obtain ⟨e,v,u,hw⟩ := exists_blend d had ha hav
  ext π
  rw [mem_fiber, mem_family, mem_Opt_iff_maximal (RCEnd.pair_has_max _ _ _)]
  unfold lowSet highSet
  rw [mem_W, mem_complement]
  constructor
  · rintro ⟨hπ,hs⟩
    have h : Maximal (1/R) (field R a) (field R b)
        (ofPerm (RCRank.join d.layout (cut d.layout π))) := by
      rwa [join_cut hs]
    rw [join_ofPerm] at h
    exact ⟨hs, maximal_mid d had.1 h, maximal_low d hR h, maximal_high d hR h⟩
  · rintro ⟨hs,he,hv,hu⟩
    refine ⟨?_,hs⟩
    have h := patch_high d hR (patch_low d hR (patch_mid d had.1 hw he) hv) hu
    rw [← join_cut hs, join_ofPerm]
    exact h

theorem factor_card (d : Shape n l r) (hR : 2 ≤ R)
    (had : Admissible (1/R) (field R a) (field R b))
    (ha : ∀ z : Sign n, Maximal (1/R) (field R a) (field R b) z → NoDefects z)
    (hav : Available d (1/R) (field R a) (field R b)) :
    (fiber d (1/R) (field R a) (field R b)).card =
      (if a = b then 2 else 1) * ((lowSet d R a b).card * (highSet d R a b).card) := by
  rw [factor d hR had ha hav, card_family, RCEnd.pair_card,
    Finset.card_image_of_injective _ complement_injective]
  simp only [field_eq hR]

end RCFiber
end

/- RCRegular -/
section
namespace RCRegular
open RCEnergy RCRank RCPerm RCProduct RCBoundary

variable {n m l r : ℕ} {R a b : ℚ} {z : Sign n}

def F (R a : ℚ) {n : ℕ} (z : Sign n) (i : Fin n) : ℚ :=
  1-a*(1/R)^i.val-2*∑ j : Fin n, if j < i ∧ z j i = 1 then (1/R)^(i.val-j.val) else 0

def G (R b : ℚ) {n : ℕ} (z : Sign n) (i : Fin n) : ℚ :=
  1-b*(1/R)^(n-1-i.val)-2*∑ j : Fin n, if i < j ∧ z i j = -1 then (1/R)^(j.val-i.val) else 0

def value (R a b : ℚ) {n : ℕ} (z : Sign n) : ℚ := ∑ i : Fin n, F R a z i * G R b z i

noncomputable def optArray (R a b : ℚ) (n : ℕ) : Sign n :=
  Classical.choose (exists_maximal n (1/R) (field R a) (field R b))

theorem optArray_max (R a b : ℚ) (n : ℕ) :
    Maximal (1/R) (field R a) (field R b) (optArray R a b n) :=
  Classical.choose_spec (exists_maximal n (1/R) (field R a) (field R b))

noncomputable def umax (R a b : ℚ) (n : ℕ) : ℚ := value R a b (optArray R a b n)
noncomputable def U (a b : ℚ) (n : ℕ) : ℚ := 4 * umax 4 a b n

theorem exists_valued (_hR : 2 ≤ R) (a b : ℚ) (n : ℕ) :
    ∃ z : Sign n, IsSign z ∧ value R a b z = umax R a b n :=
  ⟨optArray R a b n, (optArray_max R a b n).1, rfl⟩

private theorem ratio_pow (hR : R ≠ 0) {x y : ℕ} (h : y ≤ x) :
    (1/R)^(x-y) = (1/R)^x * R^y := by
  rw [one_div, inv_pow, inv_pow, ← div_eq_inv_mul]
  conv_rhs => rw [← Nat.sub_add_cancel h, pow_add]
  field_simp

theorem F_X (hR : 2 ≤ R) (a : ℚ) (z : Sign n) (i : Fin n) :
    F R a z i = 1 - (1/R)^i.val * (2 * X R z i + a) := by
  have hp : R ≠ 0 := by linarith
  have he : (∑ j : Fin n, if j < i ∧ z j i = 1 then (1/R)^(i.val-j.val) else 0) =
      (1/R)^i.val * X R z i := by
    rw [X, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    · next h => exact ratio_pow hp h.1.le
    · simp
  rw [F, he]
  ring

theorem G_Y (hR : 2 ≤ R) (b : ℚ) (z : Sign n) (i : Fin n) :
    G R b z i = 1 - (1/R)^(n-1-i.val) * (2 * Y R z i + b) := by
  have hp : R ≠ 0 := by linarith
  have he : (∑ j : Fin n, if i < j ∧ z i j = -1 then (1/R)^(j.val-i.val) else 0) =
      (1/R)^(n-1-i.val) * Y R z i := by
    rw [Y, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    · next h =>
        rw [show j.val-i.val = n-1-i.val-(n-1-j.val) by omega]
        exact ratio_pow hp (by omega)
    · simp
  rw [G, he]
  ring

def c (R : ℚ) : ℚ := 1/(R-1)
def D (R : ℚ) : ℚ := 1-c R
def S (R : ℚ) (n : ℕ) : ℚ := (1-(1/R)^n)/(1-1/R)

theorem F_P (hR : 2 ≤ R) (a : ℚ) (hz : IsSign z) (i : Fin n) :
    F R a z i = D R - 1/R * RCEnergy.P (1/R) (field R a) z i := by
  have hp : R ≠ 0 := by linarith
  have he := X_shape hR (field R a) hz i
  rw [param_eq hR] at he
  rw [F_X hR, he, ← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hp, one_pow, one_mul]
  unfold D c
  ring

theorem G_Q (hR : 2 ≤ R) (b : ℚ) (hz : IsSign z) (i : Fin n) :
    G R b z i = D R - 1/R * Q (1/R) (field R b) z i := by
  have hp : R ≠ 0 := by linarith
  have he := Y_shape hR (field R b) hz i
  rw [param_eq hR] at he
  rw [G_Y hR, he, ← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hp, one_pow, one_mul]
  unfold D c
  ring

theorem value_diff (hR : 2 ≤ R) (a b : ℚ) {w : Sign n} (hz : IsSign z) (hw : IsSign w) :
    value R a b z - value R a b w = (1/R)^2 *
      (H (1/R) (field R a) (field R b) z - H (1/R) (field R a) (field R b) w) := by
  let t := 1/R
  let α := field R a
  let β := field R b
  have E (v : Sign n) (hv : IsSign v) :
      value R a b v = (∑ _ : Fin n, D R ^ 2) -
        D R * t * (∑ i : Fin n, (α * t^i.val + β * t^(n-1-i.val))) +
        t^2 * (H t α β v + ∑ _ : Fin n, α * β * t^(n-1)) := by
    rw [← sum_PQ t α β v, ← sum_P_add_Q t α β v]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [F_P hR _ hv, G_Q hR _ hv]
    unfold t α β
    ring
  rw [E z hz,E w hw]
  unfold t α β
  ring

theorem value_le_umax (hR : 2 ≤ R) (a b : ℚ) (hz : IsSign z) :
    value R a b z ≤ umax R a b n := by
  have hm := optArray_max R a b n
  rw [umax, ← sub_nonpos, value_diff hR _ _ hz hm.1]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (hm.2 _ hz))

theorem maximal_value (hR : 2 ≤ R) (hz : Maximal (1/R) (field R a) (field R b) z) :
    value R a b z = umax R a b n := by
  have hm := optArray_max R a b n
  refine le_antisymm (value_le_umax hR _ _ hz.1) ?_
  rw [umax, ← sub_nonpos, value_diff hR _ _ hm.1 hz.1]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (hz.2 _ hm.1))

noncomputable def both (w : ℕ) : ℚ :=
  U (1/2) (if w%2 = 1 then 1/2 else 1/4) ((w+1)/2) +
  U (1/4) (if w%2 = 1 then 1/4 else 1/2) (w/2)

noncomputable def oneEnd (w : ℕ) : ℚ :=
  U (1/2) 0 ((w+1)/2) + U (1/4) 0 (w/2)

noncomputable def neither (w : ℕ) : ℚ :=
  U 0 0 ((w+1)/2) + U 0 0 (w/2)

end RCRegular
end

/- RCZero -/
section
namespace RCRegular
open RCEnergy RCRank RCPerm RCProduct RCBoundary
variable {n : ℕ} {R a b : ℚ} {z : Sign n}

theorem F_rev (R a : ℚ) (z : Sign n) (i : Fin n) :
    F R a (RCSymmetry.rev z) i = G R a z i.rev := by
  unfold F G
  rw [show n-1-i.rev.val = i.val by rw [Fin.val_rev]; omega]
  congr 2
  rw [← Equiv.sum_comp (Fin.revPerm (n := n))
    (fun j : Fin n => if i.rev < j ∧ z i.rev j = -1 then (1/R)^(j.val-i.rev.val) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev, RCSymmetry.rev,
    RCSymmetry.neg, RCSymmetry.revcomp, neg_eq_iff_eq_neg]
  rw [show j.rev.val - i.rev.val = i.val-j.val by rw [Fin.val_rev,Fin.val_rev]; omega]

theorem G_rev (R a : ℚ) (z : Sign n) (i : Fin n) :
    G R a (RCSymmetry.rev z) i = F R a z i.rev := by
  simpa only [RCSymmetry.rev_twice, Fin.rev_rev] using
    (F_rev R a (RCSymmetry.rev z) i.rev).symm

theorem value_rev (R a b : ℚ) (z : Sign n) :
    value R a b (RCSymmetry.rev z) = value R b a z := by
  unfold value
  rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun i => F R b z i * G R a z i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [F_rev, G_rev, Fin.revPerm_apply, mul_comm]

theorem umax_rev (hR : 2 ≤ R) (a b : ℚ) (n : ℕ) :
    umax R a b n = umax R b a n := by
  have h (x y : ℚ) : umax R x y n ≤ umax R y x n := by
    obtain ⟨v,hv,he⟩ := exists_valued hR x y n
    rw [← he, ← value_rev]
    exact value_le_umax hR _ _ (RCSymmetry.rev_sign hv)
  exact le_antisymm (h a b) (h b a)

theorem U_rev (a b : ℚ) (n : ℕ) : U a b n = U b a n := by
  rw [U,U,umax_rev (by norm_num : (2:ℚ) ≤ 4)]

@[simp] theorem umax_zero (R a b : ℚ) : umax R a b 0 = 0 := by simp [umax,value]
@[simp] theorem U_zero (a b : ℚ) : U a b 0 = 0 := by simp [U]
@[simp] theorem umax_one (R a b : ℚ) : umax R a b 1 = (1-a)*(1-b) := by
  simp [umax,value,F,G]

def push (z : Sign n) : Sign (n+1) :=
  fun i j => Fin.lastCases (-1) (fun j' => Fin.lastCases 1 (fun i' => z i' j') i) j

@[simp] theorem push_cast (z : Sign n) (i j : Fin n) :
    push z i.castSucc j.castSucc = z i j := by simp [push]

@[simp] theorem push_last (z : Sign n) (i : Fin (n+1)) :
    push z i (Fin.last n) = -1 := by simp [push]

theorem push_sign (hz : IsSign z) : IsSign (push z) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last => exact Or.inr (push_last z i)
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact False.elim ((Fin.castSucc_lt_last j).asymm hij)
    | cast i => simpa only [push_cast] using hz i j (Fin.castSucc_lt_castSucc_iff.mp hij)

theorem F_push (R a : ℚ) (z : Sign n) (i : Fin n) :
    F R a (push z) i.castSucc = F R a z i := by
  rw [F,F,Fin.sum_univ_castSucc]
  simp [not_lt_of_ge (Fin.le_last i.castSucc)]

theorem G_push (R : ℚ) (z : Sign n) (i : Fin n) :
    G R 0 (push z) i.castSucc = G R (2/R) z i := by
  rw [G,G,Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, zero_mul, sub_zero, Fin.castSucc_lt_castSucc_iff,
    push_cast, Fin.castSucc_lt_last, push_last, and_self, if_true, Fin.val_last]
  rw [show n-i.val = n-1-i.val+1 by omega, pow_succ]
  ring

theorem value_push (R a : ℚ) (z : Sign n) :
    value R a 0 (push z) = 1-a*(1/R)^n + value R a (2/R) z := by
  have hlast : F R a (push z) (Fin.last n) = 1-a*(1/R)^n := by
    simp [F, show (-1:ℚ) ≠ 1 by norm_num]
  have gright : G R 0 (push z) (Fin.last n) = 1 := by
    simp [G, fun j : Fin (n+1) => not_lt_of_ge (Fin.le_last j)]
  unfold value
  rw [Fin.sum_univ_castSucc, hlast, gright, mul_one, add_comm]
  simp only [F_push,G_push]

theorem push_improves (hR : 2 ≤ R) (ha : 0 ≤ a) (z : Sign (n+1)) :
    score R a 0 z ≤ score R a 0 (push (within z Fin.castSucc)) := by
  have hp : 0 < R := by linarith
  unfold score
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc
    (fun i => (2 * X R (push (within z Fin.castSucc)) i + a) *
      (2 * Y R (push (within z Fin.castSucc)) i + 0))]
  have et (v : Sign (n+1)) : Y R v (Fin.last n) = 0 := by
    simp [Y, fun j : Fin (n+1) => not_lt_of_ge (Fin.le_last j)]
  simp only [et,mul_zero,add_zero]
  apply Finset.sum_le_sum
  intro i _
  have ex : X R z i.castSucc = X R (push (within z Fin.castSucc)) i.castSucc := by
    unfold X
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc
      (fun j => if j < i.castSucc ∧ push (within z Fin.castSucc) j i.castSucc = 1
        then R ^ j.val else 0)]
    simp [not_lt_of_ge (Fin.le_last i.castSucc), within]
  rw [← ex]
  apply mul_le_mul_of_nonneg_left
  · gcongr
    unfold Y
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc
      (fun j => if i.castSucc < j ∧ push (within z Fin.castSucc) i.castSucc j = -1
        then R ^ (n+1-1-j.val) else 0)]
    simp [within]
    split <;> norm_num
  · have hx : 0 ≤ X R z i.castSucc := by
      unfold X; exact Finset.sum_nonneg fun j _ => by split <;> positivity
    positivity

theorem umax_right_zero (hR : 2 ≤ R) (ha : 0 ≤ a) (n : ℕ) :
    umax R a 0 (n+1) = 1-a*(1/R)^n + umax R a (2/R) n := by
  apply le_antisymm
  · let v := optArray R a 0 (n+1)
    have hv : Maximal (1/R) (field R a) (field R 0) v := optArray_max _ _ _ _
    let u := within v Fin.castSucc
    have hu : IsSign u := within_sign hv.1 (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h)
    have hm : Maximal (1/R) (field R a) (field R 0) (push u) := by
      rw [maximal_iff_field hR a 0]
      exact ⟨push_sign hu, fun w hw =>
        (((maximal_iff_field hR a 0).mp hv).2 w hw).trans (push_improves hR ha v)⟩
    rw [← maximal_value hR hm, value_push]
    exact add_le_add_right (value_le_umax hR _ _ hu) _
  · obtain ⟨u, hu, he⟩ := exists_valued hR a (2/R) n
    rw [← he, ← value_push]
    exact value_le_umax hR _ _ (push_sign hu)

end RCRegular
end

/- RCRegularSplit -/
section
namespace RCRegular
open RCEnergy RCRank RCPerm RCProduct RCBoundary
variable {n m l r : ℕ} {R a b : ℚ} {z : Sign n}

theorem sum_geom (hR : 2 ≤ R) (m : ℕ) :
    ∑ i : Fin m, (1/R)^i.val = S R m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (1/R)^i), S]
  have h : 1-1/R ≠ 0 := by
    have : 1/R ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hR
    linarith
  apply mul_right_cancel₀ h
  rw [div_mul_cancel₀ _ h, show (1:ℚ)-1/R = -(1/R-1) by ring, mul_neg, geom_sum_mul]
  ring

theorem rev_geom (hR : 2 ≤ R) (m : ℕ) :
    ∑ i : Fin m, (1/R)^(m-1-i.val) = S R m := by
  rw [← sum_geom hR, ← Equiv.sum_comp (Fin.revPerm (n := m)) (fun i : Fin m => (1/R)^i.val)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fin.revPerm_apply,Fin.val_rev,show m-1-i.val = m-(i.val+1) by omega]

theorem sum_FG (hR : 2 ≤ R) (a b : ℚ) (hz : IsSign z) :
    (∑ i, (F R a z i + G R b z i)) = 2 * D R * n - (a+b-2*c R)*S R n := by
  have hp : R ≠ 0 := by linarith
  have h (i : Fin n) :
      F R a z i + G R b z i =
        2*D R - 1/R * (RCEnergy.P (1/R) (field R a) z i + Q (1/R) (field R b) z i) := by
    rw [F_P hR _ hz, G_Q hR _ hz]; ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_P_add_Q]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_geom hR, rev_geom hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold field c
  field_simp
  ring

private theorem negite (p : Prop) [Decidable p] (x : ℚ) :
    (if p then -x else 0) = -(if p then x else 0) := by split <;> simp

theorem F_complement (hR : 2 ≤ R) (a : ℚ) (hz : IsSign z) (i : Fin n) :
    F R a z i = 2*D R - F R (K R-a) (-z) i := by
  rw [F_P hR _ hz, F_P hR _ (neg_sign hz), field_complement]
  have he : RCEnergy.P (1/R) (-(field R a)) (-z) i =
      -RCEnergy.P (1/R) (field R a) z i := by
    simp only [RCEnergy.P,Pi.neg_apply,mul_neg,neg_mul,negite,Finset.sum_neg_distrib]
    ring
  rw [he]; ring

theorem G_complement (hR : 2 ≤ R) (b : ℚ) (hz : IsSign z) (i : Fin n) :
    G R b z i = 2*D R - G R (K R-b) (-z) i := by
  rw [G_Q hR _ hz, G_Q hR _ (neg_sign hz), field_complement]
  have he : Q (1/R) (-(field R b)) (-z) i = -Q (1/R) (field R b) z i := by
    simp only [Q,Pi.neg_apply,mul_neg,neg_mul,negite,Finset.sum_neg_distrib]
    ring
  rw [he]; ring

private theorem scale (hR : 2 ≤ R) (x i : ℕ) (v a : ℚ) :
    (1/R)^(x+2*i) * (2*(R^x*v)+a) = (1/R^2)^i * (2*v + a/R^x) := by
  have hp : R ≠ 0 := by linarith
  rw [pow_add, pow_mul, one_div, one_div, inv_pow, inv_pow, inv_pow]
  field_simp

theorem F_bottom (hR : 2 ≤ R) (a : ℚ) {f : Fin m → Fin n} (hf : StrictMono f)
    {x : ℕ} (hx : ∀ i, (f i).val = x+2*i.val) {v : Sign m}
    (hb : Bottom f z v) (i : Fin m) :
    F R a z (f i) = F (R^2) (a/R^x) v i := by
  have h2 : 2 ≤ R^2 := by nlinarith
  rw [F_X hR, X_bottom hf hx hb, hx, F_X h2, scale hR]

theorem G_bottom (hR : 2 ≤ R) (b : ℚ) {f : Fin m → Fin n} (hf : StrictMono f)
    {y : ℕ} (hy : ∀ i, n-1-(f i).val = y+2*(m-1-i.val)) {v : Sign m}
    (hb : Bottom f z v) (i : Fin m) :
    G R b z (f i) = G (R^2) (b/R^y) v i := by
  have h2 : 2 ≤ R^2 := by nlinarith
  rw [G_Y hR, Y_bottom hf hy hb, hy, G_Y h2, scale hR]

noncomputable def terminals (d : Shape n l r) (R a b : ℚ) (z : Sign n) : ℚ :=
  ∑ i : Fin 2, F R a z (mid d.layout i) * G R b z (mid d.layout i)

def correction (R A B : ℚ) (r : ℕ) : ℚ :=
  4 * D R * (D R-D (R^2)) * r + 2 * D R * (A+B-2*c (R^2)) * S (R^2) r

theorem split_value (d : Shape n l r) (hR : 2 ≤ R) (a b : ℚ)
    {e : Sign 2} {v : Sign l} {u : Sign r} (hz : IsSign (blend d.layout e v u)) :
    value R a b (blend d.layout e v u) =
      value (R^2) (a/R^d.x) (b/R^d.y) v +
      value (R^2) ((K R-a)/R^(3-d.x)) ((K R-b)/R^(3-d.y)) (-u) +
      terminals d R a b (blend d.layout e v u) +
      correction R ((K R-a)/R^(3-d.x)) ((K R-b)/R^(3-d.y)) r := by
  let w := blend d.layout e v u
  let A := (K R-a)/R^(3-d.x)
  let B := (K R-b)/R^(3-d.y)
  have h2 : 2 ≤ R^2 := by nlinarith
  have hu := (component_signs d hz).2.2
  have lo : (∑ i, F R a w (low d.layout i) * G R b w (low d.layout i)) =
      value (R^2) (a/R^d.x) (b/R^d.y) v := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ (· * ·)
      (F_bottom hR a d.low_strict d.low_val (low_bottom _ e v u) i)
      (G_bottom hR b d.low_strict d.low_distance (low_bottom _ e v u) i)
  have hi : (∑ i, F R a w (high d.layout i) * G R b w (high d.layout i)) =
      value (R^2) A B (-u) + correction R A B r := by
    have hx : (∑ i, F R a w (high d.layout i) * G R b w (high d.layout i)) =
        value (R^2) A B (-u) + (∑ _ : Fin r, 4 * D R ^ 2) -
        2 * D R * (∑ i, (F (R^2) A (-u) i + G (R^2) B (-u) i)) := by
      rw [value, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold w A B
      rw [F_complement hR a hz,G_complement hR b hz,
        F_bottom hR _ d.high_strict d.high_val (high_bottom _ e v u),
        G_bottom hR _ d.high_strict d.high_distance (high_bottom _ e v u)]
      ring
    rw [hx, sum_FG h2 _ _ (neg_sign hu), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, correction]
    ring
  change value R a b w = _
  rw [value, ← Equiv.sum_comp d.layout (fun i => F R a w i * G R b w i),
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i, F R a w (low d.layout i) * G R b w (low d.layout i)) +
    (terminals d R a b w + (∑ i, F R a w (high d.layout i) * G R b w (high d.layout i))) = _
  rw [lo,hi]
  unfold w A B
  ring

theorem root_value (hz : IsSign z) : 4 * value 2 1 1 z = H (1/2) 0 0 z := by
  have he : field 2 1 = 0 := by norm_num [field]
  have hd : D 2 = 0 := by norm_num [D,c]
  have hp := sum_PQ (1/2) 0 0 z
  simp only [zero_mul,Finset.sum_const_zero,add_zero] at hp
  rw [← hp,value,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [F_P (by norm_num) _ hz,G_Q (by norm_num) _ hz,he,hd]
  ring

theorem root_terminals (d : Shape n l r) (z : Sign n) : terminals d 2 1 1 z = 0 := by
  have h0 : F 2 1 z (mid d.layout 0) = 0 := by
    have e (j : Fin n) : ¬j < mid d.layout 0 := by
      rw [Fin.lt_def,Shape.mid_val]; norm_num
    simp [F,e]
  have h1 : G 2 1 z (mid d.layout 1) = 0 := by
    have e (j : Fin n) : ¬mid d.layout 1 < j := by
      rw [Fin.lt_def,Shape.mid_val]; norm_num; omega
    simp [G,e]
  rw [terminals,Fin.sum_univ_two,h0,h1,zero_mul,mul_zero,zero_add]

theorem benchmark_shape (d : Shape n l r) :
    ∃ z : Sign n, IsSign z ∧ H (1/2) 0 0 z =
      U (1/2^d.x) (1/2^d.y) l + U (1/2^(3-d.x)) (1/2^(3-d.y)) r := by
  obtain ⟨v,hv,ev⟩ := exists_valued (R:=4) (by norm_num) (1/2^d.x) (1/2^d.y) l
  obtain ⟨u,hu,eu⟩ := exists_valued (R:=4) (by norm_num) (1/2^(3-d.x)) (1/2^(3-d.y)) r
  have hz := blend_sign d (isSign (1 : RCRank.P 2)) hv (neg_sign hu)
  refine ⟨_,hz,?_⟩
  rw [← root_value hz,split_value d (by norm_num) 1 1 hz, root_terminals,neg_neg,
    show K 2-1 = 1 by norm_num [K], show (2:ℚ)^2 = 4 by norm_num,ev,eu]
  have hd : D 2 = 0 := by norm_num [D,c]
  simp only [correction,hd,U]
  ring

theorem benchmark (hn : 3 ≤ n) :
    ∃ z : Sign n, IsSign z ∧ H (1/2) 0 0 z = both (n-2) := by
  by_cases h : n % 2 = 0
  · let k := n/2
    have e : n = 2*k := by dsimp [k]; omega
    have hk : 2 ≤ k := by omega
    rw [e, both, if_neg (show ¬(2*k-2)%2=1 by omega), if_neg (show ¬(2*k-2)%2=1 by omega),
      show (2*k-2+1)/2 = k-1 by omega,show (2*k-2)/2 = k-1 by omega]
    exact benchmark_shape (evenA k hk)
  · let k := n/2
    have e : n = 2*k+1 := by dsimp [k]; omega
    have hk : 1 ≤ k := by omega
    rw [e, both, if_pos (show (2*k+1-2)%2=1 by omega), if_pos (show (2*k+1-2)%2=1 by omega),
      show (2*k+1-2+1)/2 = k by omega,show (2*k+1-2)/2 = k-1 by omega]
    exact benchmark_shape (oddA k hk)

end RCRegular
end

/- RCOrbitSum -/
section
namespace RCOrbits
open RCEnergy RCRank RCPerm RCSymmetry RCOrient

variable {n l r k : ℕ} {t α β : ℚ}

theorem fiber_eq_branch (d : Shape n l r) (had : Admissible t α β)
    (ha : ∀ z : Sign n, Maximal t α β z → NoDefects z) :
    fiber d t α β = branch t α β (by have := d.hn; omega)
      (if d.x = 1 then -1 else 1) := by
  ext π
  rw [mem_fiber, mem_branch]
  constructor
  · exact fun h => ⟨h.1, separated_first d h.2⟩
  · rintro ⟨hz, hf⟩
    have hp := pattern d hz.1 (ha _ hz) hf
    exact ⟨hz, (layered_perm_iff d.layout π).mp (d.layered had hz hp)⟩

theorem branch_card (d : Shape n l r) (had : Admissible t α β)
    (ha : ∀ z : Sign n, Maximal t α β z → NoDefects z) {c : ℕ}
    (hc : Available d t α β → (fiber d t α β).card = c) :
    let hn : 2 ≤ n := by have := d.hn; omega
    let s : ℚ := if d.x = 1 then -1 else 1
    Present t α β hn s → (branch t α β hn s).card = c := by
  intro hn s hp
  rw [fiber_eq_branch d had ha] at hc
  exact hc hp

theorem even_count (hk : 2 ≤ k) (had : Admissible t α β) (ht' : t ≤ 1 / 4)
    (ha : ∀ z : Sign (2 * k), Maximal t α β z → NoDefects z)
    (m A B : ℕ)
    (hA : Available (evenA k hk) t α β → (fiber (evenA k hk) t α β).card = m * A)
    (hB : Available (evenB k hk) t α β → (fiber (evenB k hk) t α β).card = m * B) :
    ∃ o : Bool, (W t α β (2 * k)).card =
      m * RCSplit.orient (α - β = 0) o A B :=
  orient_count (by omega) (α - β = 0) (present_even hk had.1.le ht' ha) m A B
    (branch_card (evenA k hk) had ha hA) (branch_card (evenB k hk) had ha hB)

theorem odd_count (hk : 1 ≤ k) (had : Admissible t α β) (ht' : t ≤ 1 / 4)
    (ha : ∀ z : Sign (2 * k + 1), Maximal t α β z → NoDefects z)
    (m A B : ℕ)
    (hA : Available (oddA k hk) t α β → (fiber (oddA k hk) t α β).card = m * A)
    (hB : Available (oddB k hk) t α β → (fiber (oddB k hk) t α β).card = m * B) :
    ∃ o : Bool, (W t α β (2 * k + 1)).card =
      m * RCSplit.orient (α + β = 0) o A B :=
  orient_count (by omega) (α + β = 0) (present_odd hk had.1.le ht' ha) m A B
    (branch_card (oddA k hk) had ha hA) (branch_card (oddB k hk) had ha hB)

theorem root_admissible : Admissible (1/2) 0 0 := by norm_num [Admissible, RCEnergy.A]

theorem root_even_count (hk : 2 ≤ k)
    (ha : ∀ z : Sign (2 * k), Maximal (1/2) 0 0 z → NoDefects z)
    (A B : ℕ)
    (hA : Available (evenA k hk) (1/2) 0 0 → (fiber (evenA k hk) (1/2) 0 0).card = 2 * A)
    (hB : Available (evenB k hk) (1/2) 0 0 → (fiber (evenB k hk) (1/2) 0 0).card = 2 * B) :
    (W (1/2) 0 0 (2 * k)).card = 2 * (A + B) :=
  root_count (1/2) (by omega) A B
    (branch_card (evenA k hk) root_admissible ha hA)
    (branch_card (evenB k hk) root_admissible ha hB)

theorem root_odd_count (hk : 1 ≤ k)
    (ha : ∀ z : Sign (2 * k + 1), Maximal (1/2) 0 0 z → NoDefects z)
    (A B : ℕ)
    (hA : Available (oddA k hk) (1/2) 0 0 → (fiber (oddA k hk) (1/2) 0 0).card = 2 * A)
    (hB : Available (oddB k hk) (1/2) 0 0 → (fiber (oddB k hk) (1/2) 0 0).card = 2 * B) :
    (W (1/2) 0 0 (2 * k + 1)).card = 2 * (A + B) :=
  root_count (1/2) (by omega) A B
    (branch_card (oddA k hk) root_admissible ha hA)
    (branch_card (oddB k hk) root_admissible ha hB)

end RCOrbits
end

/- RCReduction -/
section
namespace RCReduction
open RCEnergy RCRank RCOrient RCOrbits RCPerm RCBoundary RCFiber
open OMA.S_opg_roller_coaster_permutations

variable {n l r : ℕ}

noncomputable def D (d : State) (n : ℕ) : ℕ :=
  (W (1/d.R) (RCSplit.α d) (RCSplit.β d) n).card

noncomputable def C (n : ℕ) : ℕ := (W (1/2) 0 0 n).card

def TopAlternation : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ z : Sign n,
  Maximal (1/2) 0 0 z → NoDefects z

def ChildAlternation : Prop := ∀ (d : State) (n : ℕ), 3 ≤ n → ∀ z : Sign n,
  Maximal (1/d.R) (RCSplit.α d) (RCSplit.β d) z → NoDefects z

theorem state_discount (d : State) : 1/d.R ≤ 1/4 := by
  exact one_div_le_one_div_of_le (by norm_num) d.R_ge_four

theorem state_admissible (d : State) :
    Admissible (1/d.R) (RCSplit.α d) (RCSplit.β d) := by
  have hp : 0 < d.R := by linarith [d.R_ge_four]
  have hq : 0 < d.R - 1 := by linarith [d.R_ge_four]
  have he : A (1/d.R) = fieldMax d.R := by
    unfold A fieldMax
    have hh : 0 < 1 - 1/d.R := by linarith [state_discount d]
    field_simp
  refine ⟨by positivity, by linarith [state_discount d], ?_, ?_⟩
  · rw [he]; exact (valid_field d.R_ge_two _).mp d.va
  · rw [he]; exact (valid_field d.R_ge_two _).mp d.vb

theorem small (d : State) (hn : n ≤ 1) : D d n = 1 := by
  unfold D
  rw [W_eq_Opt ⟨1, RCEnd.maximal_small hn _ _ _ _⟩]
  exact RCEnd.small_card hn _ _ _

theorem pair (d : State) : D d 2 = RCSplit.endpoint d := by
  unfold D RCSplit.endpoint RCSplit.α RCSplit.β
  rw [W_eq_Opt (RCEnd.pair_has_max _ _ _), RCEnd.pair_card]
  simp only [field_eq d.R_ge_two]

theorem child_fiber (ha : ChildAlternation) (d : State) (p : Shape n l r)
    (hav : Available p (1/d.R) (RCSplit.α d) (RCSplit.β d)) :
    (fiber p (1/d.R) (RCSplit.α d) (RCSplit.β d)).card =
      RCSplit.endpoint d *
        (D (d.child false p.x p.y p.hx p.hy) l *
         D (d.child true (3-p.x) (3-p.y) p.hx.other p.hy.other) r) := by
  have h := factor_card p d.R_ge_two (a := d.a) (b := d.b)
    (state_admissible d) (ha d n p.hn) hav
  unfold D RCSplit.α RCSplit.β
  simp only [State.child_R]
  exact h

theorem root_fiber (ha : TopAlternation) (p : Shape n l r)
    (hav : Available p (1/2) 0 0) :
    (fiber p (1/2) 0 0).card =
      2 * (D (State.first p.x p.y p.hx p.hy) l *
          D (State.first (3-p.x) (3-p.y) p.hx.other p.hy.other) r) := by
  have he : field 2 1 = 0 := by norm_num [field]
  have had : Admissible (1/2) (field 2 1) (field 2 1) := by
    rw [he]; exact root_admissible
  have h := factor_card p (R := 2) (by norm_num) (a := 1) (b := 1) had
  rw [he] at h
  have h' := h (ha n p.hn) hav
  have hc : K 2 - 1 = 1 := by norm_num [K]
  unfold lowSet highSet at h'
  rw [hc, if_pos rfl] at h'
  unfold D RCSplit.α RCSplit.β
  simp only [State.first_R]
  norm_num only [show (2:ℚ)^2 = 4 by norm_num] at h'
  exact h'

theorem catalogue (h0 : TopAlternation) (h1 : ChildAlternation) :
    RCSplit.Catalogue D C where
  empty d := small d (by decide)
  singleton d := small d (by decide)
  pair := pair
  even_child d k hk := even_count hk (state_admissible d) (state_discount d)
    (h1 d _ (by omega)) _ _ _ (child_fiber h1 d (evenA k hk))
      (child_fiber h1 d (evenB k hk))
  odd_child d k hk := odd_count hk (state_admissible d) (state_discount d)
    (h1 d _ (by omega)) _ _ _ (child_fiber h1 d (oddA k hk))
      (child_fiber h1 d (oddB k hk))
  even_root k hk := root_even_count hk (h0 _ (by omega)) _ _
    (root_fiber h0 (evenA k hk)) (root_fiber h0 (evenB k hk))
  odd_root k hk := root_odd_count hk (h0 _ (by omega)) _ _
    (root_fiber h0 (oddA k hk)) (root_fiber h0 (oddB k hk))

theorem C_pos (h : RCSplit.Catalogue D C) (hn : 3 ≤ n) : 0 < C n := by
  obtain ⟨hev,hod⟩ := h.main n hn
  by_cases he : Even n
  · rw [hev he]; decide
  · have e : n = 2 * (n / 2) + 1 := by
      by_contra hh
      exact he ⟨n/2, by omega⟩
    obtain ⟨j,_,hj⟩ := hod _ e
    rw [hj]
    positivity

theorem official_count (h : RCSplit.Catalogue D C) (hn : 3 ≤ n) :
    (RC n).card = C n := by
  obtain ⟨π,hπ⟩ := Finset.card_pos.mp (show 0 < (W (1/2) 0 0 n).card from C_pos h hn)
  unfold C
  rw [catalogue_eq_Opt, W_eq_Opt ⟨π,mem_W.mp hπ⟩]

theorem main_of_alternation (h0 : TopAlternation) (h1 : ChildAlternation) :
    ∀ n : ℕ, 3 ≤ n →
    (Even n → (RC n).card = 4) ∧
    (∀ k : ℕ, n = 2*k+1 → ∃ j : ℕ, j ≤ k+1 ∧ (RC n).card = 2^j) := by
  intro n hn
  have h := catalogue h0 h1
  rw [official_count h hn]
  exact h.main n hn

theorem odd_formula (h0 : TopAlternation) (h1 : ChildAlternation) (u : ℕ) (hu : 3 ≤ u) :
    (RC (2*u-1)).card = 2^(3 * RCCount.scale u + u / 2^RCCount.scale u) := by
  have h := catalogue h0 h1
  rw [official_count h (by omega)]
  exact h.closed u hu

end RCReduction
end

/- RCRegularRec -/
section
namespace RCRegular
open RCEnergy RCRank RCPerm RCProduct RCBoundary
open RCOrient RCOrbits RCReduction
variable {n m l r : ℕ} {R a b : ℚ} {z : Sign n}

theorem midL (d : Shape n l r) (hR : 2 ≤ R) (b : ℚ) (e : Sign 2) (v : Sign l) (u : Sign r) :
    G R b (blend d.layout e v u) (mid d.layout 0) =
      1-b*(1/R)^(n-1)-2*((1/R)^d.x*S (R^2) l +
       if e 0 1 = -1 then (1/R)^(n-1) else 0) := by
  have hl (i : Fin l) : mid d.layout 0 < low d.layout i := (d.low_interior i).1
  have hc : mid d.layout 0 < mid d.layout 1 := d.mid_strict (by decide)
  have hs : (∑ i : Fin l, (1/R)^(d.x+2*i.val)) = (1/R)^d.x*S (R^2) l := by
    have h2 : 2 ≤ R^2 := by nlinarith
    rw [← sum_geom h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add,pow_mul,div_pow (1:ℚ) R 2,one_pow]
  let w := blend d.layout e v u
  rw [G,← Equiv.sum_comp d.layout (fun j : Fin n =>
    if mid d.layout 0 < j ∧ w (mid d.layout 0) j = -1 then
      (1/R)^(j.val-(mid d.layout 0).val) else 0),Fintype.sum_sum_type,Fintype.sum_sum_type]
  change 1-b*(1/R)^(n-1-0)-2*((∑ i, if mid d.layout 0 < low d.layout i ∧
    w (mid d.layout 0) (low d.layout i) = -1 then (1/R)^((low d.layout i).val-0) else 0)
    + ((∑ i, if mid d.layout 0 < mid d.layout i ∧ w (mid d.layout 0) (mid d.layout i) = -1
      then (1/R)^((mid d.layout i).val-0) else 0)
    + (∑ i, if mid d.layout 0 < high d.layout i ∧ w (mid d.layout 0) (high d.layout i) = -1
      then (1/R)^((high d.layout i).val-0) else 0))) = _
  simp only [w, Fin.sum_univ_two,Nat.sub_zero,hl,hc,lt_self_iff_false,blend_mid_low,
    blend_mid_mid,blend_mid_high,Shape.low_val,true_and,false_and,
    show (1:ℚ) ≠ -1 by norm_num, and_false, if_false,if_true, Finset.sum_const_zero,
    zero_add,add_zero,hs]
  rfl

theorem midR (d : Shape n l r) (hR : 2 ≤ R) (a : ℚ) (e : Sign 2) (v : Sign l) (u : Sign r) :
    F R a (blend d.layout e v u) (mid d.layout 1) =
      1-a*(1/R)^(n-1)-2*((1/R)^d.y*S (R^2) l +
       if e 0 1 = 1 then (1/R)^(n-1) else 0) := by
  have hl (i : Fin l) : low d.layout i < mid d.layout 1 := by
    change (low d.layout i).val < n-1
    have := (d.low_interior i).2; omega
  have hc : mid d.layout 0 < mid d.layout 1 := d.mid_strict (by decide)
  have hs : (∑ i : Fin l, (1/R)^(d.y+2*(l-1-i.val))) = (1/R)^d.y*S (R^2) l := by
    have h2 : 2 ≤ R^2 := by nlinarith
    rw [← rev_geom h2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add,pow_mul,div_pow (1:ℚ) R 2,one_pow]
  let w := blend d.layout e v u
  rw [F,← Equiv.sum_comp d.layout (fun j : Fin n =>
    if j < mid d.layout 1 ∧ w j (mid d.layout 1) = 1 then
      (1/R)^((mid d.layout 1).val-j.val) else 0),Fintype.sum_sum_type,Fintype.sum_sum_type]
  change 1-a*(1/R)^(n-1)-2*((∑ i, if low d.layout i < mid d.layout 1 ∧
    w (low d.layout i) (mid d.layout 1) = 1 then (1/R)^(n-1-(low d.layout i).val) else 0)
    + ((∑ i, if mid d.layout i < mid d.layout 1 ∧ w (mid d.layout i) (mid d.layout 1) = 1
      then (1/R)^(n-1-(mid d.layout i).val) else 0)
    + (∑ i, if high d.layout i < mid d.layout 1 ∧ w (high d.layout i) (mid d.layout 1) = 1
      then (1/R)^(n-1-(high d.layout i).val) else 0))) = _
  simp only [w,Fin.sum_univ_two,hl,hc,lt_self_iff_false,blend_low_mid,
    blend_mid_mid,blend_high_mid,Shape.low_distance,true_and,false_and,
    show (-1:ℚ) ≠ 1 by norm_num, and_false, if_false,if_true, Finset.sum_const_zero,
    add_zero,hs]
  rfl

def terminalPart (R a b : ℚ) (n l x y : ℕ) : ℚ :=
  2-a-b-2*((1-a)*(1/R)^x+(1-b)*(1/R)^y)*S (R^2) l -
    (a+b-2*a*b+2*min (1-a) (1-b))*(1/R)^(n-1)

theorem mid_opt {e : Sign 2} (hR : 2 ≤ R)
    (he : Maximal (1/R) (field R a) (field R b) e) :
    (e 0 1 = 1 ∧ a ≤ b) ∨ (e 0 1 = -1 ∧ b ≤ a) := by
  have hs := stationary (show 0 < 1/R by exact one_div_pos.mpr (by linarith)) he
    (show (0:Fin 2) < 1 by decide)
  rw [P_first _ _ _ rfl, Q_last _ _ _ rfl] at hs
  rcases he.1 0 1 (by decide) with h|h
  · rw [h,one_mul] at hs
    exact .inl ⟨h,le_of_not_gt fun h => not_lt_of_ge (sub_nonpos.mp hs) ((field_order hR b a).mpr h)⟩
  · rw [h,neg_one_mul] at hs
    exact .inr ⟨h,le_of_not_gt fun h => not_lt_of_ge (by linarith) ((field_order hR a b).mpr h)⟩

theorem terminals_eq (d : Shape n l r) (hR : 2 ≤ R) {e : Sign 2} (v : Sign l) (u : Sign r)
    (he : Maximal (1/R) (field R a) (field R b) e) :
    terminals d R a b (blend d.layout e v u) = terminalPart R a b n l d.x d.y := by
  have h0 (z : Sign n) : F R a z (mid d.layout 0) = 1-a := by
    have h (j : Fin n) : ¬j < mid d.layout 0 := by
      rw [Fin.lt_def,Shape.mid_val]; norm_num
    simp [F,h]
  have h1 (z : Sign n) : G R b z (mid d.layout 1) = 1-b := by
    have h (j : Fin n) : ¬mid d.layout 1 < j := by
      rw [Fin.lt_def,Shape.mid_val]; norm_num; omega
    simp [G,h]
  rw [terminals,Fin.sum_univ_two,h0,h1,midL d hR,midR d hR,terminalPart]
  rcases mid_opt hR he with ⟨he,h⟩|⟨he,h⟩
  · rw [he,min_eq_right (by linarith)]
    norm_num; ring
  · rw [he,min_eq_left (by linarith)]
    norm_num; ring

theorem umax_two (hR : 2 ≤ R) (a b : ℚ) (x y : ℕ) :
    umax R a b 2 = terminalPart R a b 2 0 x y := by
  let z := optArray R a b 2
  have hz : Maximal (1/R) (field R a) (field R b) z := optArray_max _ _ _ _
  rw [← maximal_value hR hz]
  have h2 : S (R^2) 0 = 0 := by simp [S]
  rw [terminalPart,h2]
  rcases mid_opt hR hz with ⟨he,h⟩ | ⟨he,h⟩
  · rw [min_eq_right (by linarith)]
    norm_num [value,F,G,Fin.sum_univ_two,he,show (0:Fin 2) < 1 by decide]; ring
  · rw [min_eq_left (by linarith)]
    norm_num [value,F,G,Fin.sum_univ_two,he,show (0:Fin 2) < 1 by decide]; ring

def x (R a b : ℚ) (n : ℕ) : ℕ :=
  if n%2 = 0 then if b ≤ a then 1 else 2 else if K R < a+b then 1 else 2

def y (R a b : ℚ) (n : ℕ) : ℕ :=
  if n%2 = 0 then 3-x R a b n else x R a b n

theorem chosen (ha : ChildAlternation) (d : State) (hn : 3 ≤ n) :
    ∃ (l r : ℕ) (p : Shape n l r), Available p (1/d.R) (RCSplit.α d) (RCSplit.β d)
        ∧ p.x = x d.R d.a d.b n ∧ p.y = y d.R d.a d.b n := by
  have ht := (state_admissible d).1.le
  have hq := state_discount d
  by_cases he : n%2 = 0
  · obtain ⟨k,hk,rfl⟩ : ∃ k, 2 ≤ k ∧ n = 2*k := ⟨n/2,by omega,by omega⟩
    by_cases hb : d.b ≤ d.a
    · refine ⟨_,_,evenA k hk,?_,by simp [evenA,x,he,hb],by simp [evenA,y,x,he,hb]⟩
      change Present _ _ _ (by omega : 2 ≤ 2*k) (-1)
      rcases hb.eq_or_lt with h|h
      · exact ((present_even hk ht hq (ha d _ hn)).mpr ((RCSplit.even_tie d).mpr h.symm)).1
      rcases present_or (1/d.R) (RCSplit.α d) (RCSplit.β d) (by omega : 2 ≤ 2*k) with h'|⟨z,hz,hf⟩
      · exact h'
      have c := RCSymmetry.even_forced ht hq hz (by omega) (even_last hk hz.1 (ha d _ hn _ hz))
      rw [hf,mul_one] at c
      exact False.elim (not_lt_of_ge (sub_nonneg.mp c) ((field_order d.R_ge_two _ _).mpr h))
    · refine ⟨_,_,evenB k hk,?_,by simp [evenB,x,he,hb],by simp [evenB,y,x,he,hb]⟩
      change Present _ _ _ (by omega : 2 ≤ 2*k) 1
      rcases present_or (1/d.R) (RCSplit.α d) (RCSplit.β d) (by omega : 2 ≤ 2*k) with ⟨z,hz,hf⟩|h'
      · have c := RCSymmetry.even_forced ht hq hz (by omega) (even_last hk hz.1 (ha d _ hn _ hz))
        rw [hf,mul_neg_one] at c
        have h : RCSplit.β d ≤ RCSplit.α d := by linarith
        exact False.elim (not_lt_of_ge h ((field_order d.R_ge_two _ _).mpr (lt_of_not_ge hb)))
      · exact h'
  · obtain ⟨k,hk,rfl⟩ : ∃ k, 1 ≤ k ∧ n = 2*k+1 := ⟨n/2,by omega,by omega⟩
    have hsum : RCSplit.α d + RCSplit.β d = d.R*(d.a+d.b-K d.R) := by
      unfold RCSplit.α RCSplit.β field K; ring
    have hp : 0 < d.R := by linarith [d.R_ge_four]
    by_cases hb : K d.R < d.a+d.b
    · refine ⟨_,_,oddA k hk,?_,by simp [oddA,x,hb],by simp [oddA,y,x,hb]⟩
      change Present _ _ _ (by omega : 2 ≤ 2*k+1) (-1)
      rcases present_or (1/d.R) (RCSplit.α d) (RCSplit.β d) (by omega : 2 ≤ 2*k+1) with h'|⟨z,hz,hf⟩
      · exact h'
      have c := RCSymmetry.odd_forced ht hq hz (by omega) (odd_last hk hz.1 (ha d _ hn _ hz))
      rw [hf,mul_one,hsum] at c
      exact False.elim (not_lt_of_ge c (mul_pos hp (sub_pos.mpr hb)))
    · refine ⟨_,_,oddB k hk,?_,by simp [oddB,x,hb],by simp [oddB,y,x,hb]⟩
      change Present _ _ _ (by omega : 2 ≤ 2*k+1) 1
      rcases present_or (1/d.R) (RCSplit.α d) (RCSplit.β d) (by omega : 2 ≤ 2*k+1) with ⟨z,hz,hf⟩|h'
      · have c := RCSymmetry.odd_forced ht hq hz (by omega) (odd_last hk hz.1 (ha d _ hn _ hz))
        rw [hf,mul_neg_one,hsum] at c
        have lt := lt_of_le_of_ne (le_of_not_gt hb) d.no_tie
        exact False.elim (not_lt_of_ge (neg_nonpos.mp c) (mul_neg_of_pos_of_neg hp (sub_neg.mpr lt)))
      · exact h'

theorem split_umax (ha : ChildAlternation) (d : State) (p : Shape n l r)
    (hav : Available p (1/d.R) (RCSplit.α d) (RCSplit.β d)) :
    umax d.R d.a d.b n =
      umax (d.R^2) (d.a/d.R^p.x) (d.b/d.R^p.y) l +
      umax (d.R^2) ((K d.R-d.a)/d.R^(3-p.x)) ((K d.R-d.b)/d.R^(3-p.y)) r +
      terminalPart d.R d.a d.b n l p.x p.y +
      correction d.R ((K d.R-d.a)/d.R^(3-p.x)) ((K d.R-d.b)/d.R^(3-p.y)) r := by
  obtain ⟨e,v,u,hw⟩ := RCFiber.exists_blend p (state_admissible d) (ha d _ p.hn) hav
  unfold RCSplit.α RCSplit.β at hw
  have hR := d.R_ge_two
  have h2 : 2 ≤ d.R^2 := by nlinarith
  rw [← maximal_value hR hw, split_value p hR d.a d.b hw.1,
    maximal_value h2 (maximal_low p hR hw), maximal_value h2 (maximal_high p hR hw),
    terminals_eq p hR _ _ (maximal_mid p (state_admissible d).1 hw)]

theorem recurrence (ha : ChildAlternation) (d : State) (hn : 2 ≤ n) :
    let X := x d.R d.a d.b n
    let Y := y d.R d.a d.b n
    let L := (n-X)/2
    let J := n-2-L
    umax d.R d.a d.b n =
      umax (d.R^2) (d.a/d.R^X) (d.b/d.R^Y) L +
      umax (d.R^2) ((K d.R-d.a)/d.R^(3-X)) ((K d.R-d.b)/d.R^(3-Y)) J +
      terminalPart d.R d.a d.b n L X Y +
      correction d.R ((K d.R-d.a)/d.R^(3-X)) ((K d.R-d.b)/d.R^(3-Y)) J := by
  intro X Y L J
  by_cases e : n = 2
  · have hx : X = 1 ∨ X = 2 := by unfold X x; split_ifs <;> simp
    have hL : L = 0 := by unfold L; omega
    have hJ : J = 0 := by unfold J; omega
    rw [hL,hJ,umax_zero,umax_zero,e,umax_two d.R_ge_two d.a d.b X Y]
    simp [correction,S]
  · obtain ⟨l,r,p,hp,hx,hy⟩ := chosen ha d (show 3 ≤ n by omega)
    have hL : L = l := by
      have hu := p.hy
      have hs := p.low_size
      unfold Step at hu
      change p.x = X at hx
      unfold L
      omega
    have hJ : J = r := by have := p.size; unfold J; omega
    have h := split_umax ha d p hp
    rw [hL,hJ]
    rw [hx,hy] at h
    exact h

end RCRegular
end

/- RCDensity -/
section
namespace RCDensity
open RCRegular RCBoundary
open RCReduction (ChildAlternation)

variable {R a b : ℚ} {m n k : ℕ}

def mu : ℕ → ℚ → ℚ
  | 0, R => D R ^ 2
  | k+1, R => mu k (R^2) + 2 * D R * (D R-D (R^2))

noncomputable def eps (k : ℕ) (R a b : ℚ) (n : ℕ) : ℚ :=
  umax R a b n - n * mu k R

def terms (R a b M : ℚ) (n l r X Y : ℕ) : ℚ :=
  let u := (K R-a)/R^(3-X)
  let v := (K R-b)/R^(3-Y)
  terminalPart R a b n l X Y - 2*M +
    2*D R*(D R-D (R^2))*(2*(r:ℚ)-n) +
    2*D R*(u+v-2*c (R^2))*S (R^2) r

def approx : ℕ → ℚ → ℚ → ℚ → ℕ → ℚ
  | 0,_,_,_,_ => 0
  | k+1,R,a,b,n =>
    if n = 0 then 0 else if n = 1 then (1-a)*(1-b)-mu (k+1) R else
    let X := x R a b n
    let Y := y R a b n
    let l := (n-X)/2
    let r := n-2-l
    approx k (R^2) (a/R^X) (b/R^Y) l +
    approx k (R^2) ((K R-a)/R^(3-X)) ((K R-b)/R^(3-Y)) r +
    terms R a b (mu k (R^2)) n l r X Y

theorem x_step (R a b : ℚ) (n : ℕ) : Step (x R a b n) := by
  unfold Step x; split_ifs <;> simp

theorem y_step (R a b : ℚ) (n : ℕ) : Step (y R a b n) := by
  unfold y; split
  · exact (x_step _ _ _ _).other
  · exact x_step _ _ _ _

theorem size_spec (hn : 2 ≤ n) {X : ℕ} (hx : Step X) :
    let l := (n-X)/2
    let r := n-2-l
    l+r+2 = n ∧ 2*l+3 ≥ n ∧ 2*r+3 ≥ n ∧ 2*l ≤ n ∧ 2*r ≤ n := by
  unfold Step at hx; dsimp only; omega

theorem eps_step (ha : ChildAlternation) (d : State) (k : ℕ) (hn : 2 ≤ n) :
    let X := x d.R d.a d.b n
    let Y := y d.R d.a d.b n
    let l := (n-X)/2
    let r := n-2-l
    eps (k+1) d.R d.a d.b n =
      eps k (d.R^2) (d.a/d.R^X) (d.b/d.R^Y) l +
      eps k (d.R^2) ((K d.R-d.a)/d.R^(3-X)) ((K d.R-d.b)/d.R^(3-Y)) r +
      terms d.R d.a d.b (mu k (d.R^2)) n l r X Y := by
  intro X Y l r
  have e : (l:ℚ)+r+2 = n := by exact_mod_cast (size_spec hn (x_step d.R d.a d.b n)).1
  have h := recurrence ha d hn
  change umax d.R d.a d.b n =
      umax (d.R^2) (d.a/d.R^X) (d.b/d.R^Y) l +
      umax (d.R^2) ((K d.R-d.a)/d.R^(3-X)) ((K d.R-d.b)/d.R^(3-Y)) r +
      terminalPart d.R d.a d.b n l X Y +
      correction d.R ((K d.R-d.a)/d.R^(3-X)) ((K d.R-d.b)/d.R^(3-Y)) r at h
  unfold eps terms
  rw [mu,h]
  unfold correction
  linear_combination (mu k (d.R^2)) * e

theorem inv_bounds (hR : 4 ≤ R) : 0 < 1/R ∧ 1/R ≤ 1/4 :=
  ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) hR⟩

theorem c_bounds (hR : 4 ≤ R) : 0 ≤ c R ∧ c R ≤ 2*(1/R) := by
  have hp : 0 < R := by linarith
  have hq : 0 < R-1 := by linarith
  unfold c
  refine ⟨by positivity,?_⟩
  field_simp
  linarith

theorem D_bounds (hR : 4 ≤ R) : 0 ≤ D R ∧ D R ≤ 1 := by
  unfold D
  obtain ⟨h,h'⟩ := c_bounds hR
  constructor <;> linarith [(inv_bounds hR).2]

theorem D_change (hR : 4 ≤ R) :
    0 ≤ D (R^2) - D R ∧ D (R^2) - D R ≤ 2*(1/R) := by
  have h2 : 4 ≤ R^2 := by nlinarith
  have hle : c (R^2) ≤ c R :=
    one_div_le_one_div_of_le (by linarith) (by nlinarith)
  unfold D
  constructor <;> linarith [(c_bounds hR).2,(c_bounds h2).1]

theorem mu_bounds (k : ℕ) (hR : 4 ≤ R) : D R ^ 2 ≤ mu k R ∧ mu k R ≤ 1 := by
  induction k generalizing R with
  | zero =>
    rw [mu]
    obtain ⟨hd,hd'⟩ := D_bounds hR
    exact ⟨le_rfl,by nlinarith⟩
  | succ k ih =>
    rw [mu]
    obtain ⟨hl,hu⟩ := ih (R:=R^2) (by nlinarith)
    have hn := mul_nonneg (D_bounds hR).1 (D_change hR).1
    exact ⟨by nlinarith [sq_nonneg (D R - D (R^2))],by nlinarith⟩

theorem mu_close (k : ℕ) (hR : 4 ≤ R) : 0 ≤ 1-mu k R ∧ 1-mu k R ≤ 4*(1/R) := by
  obtain ⟨hl,hu⟩ := mu_bounds k hR
  unfold D at hl
  exact ⟨by linarith,by nlinarith [(c_bounds hR).2,sq_nonneg (c R)]⟩

theorem mu_compare (p k : ℕ) (hR : 4 ≤ R) :
    0 ≤ mu (p+k) R - mu k R ∧ mu (p+k) R - mu k R ≤ 4*(1/R)^(2^k) := by
  induction k generalizing R with
  | zero =>
    rw [Nat.add_zero,mu, pow_zero,pow_one]
    have hc := (mu_close 0 hR).2
    rw [mu] at hc
    exact ⟨by linarith [(mu_bounds p hR).1],by linarith [(mu_bounds p hR).2]⟩
  | succ k ih =>
    have h2 : 4 ≤ R^2 := by nlinarith
    rw [← Nat.add_assoc,mu,mu,add_sub_add_right_eq_sub,
      pow_succ' (2:ℕ) k,pow_mul, div_pow (1:ℚ) R 2,one_pow]
    exact ih h2

theorem S_bounds (hR : 4 ≤ R) (n : ℕ) : 0 ≤ S R n ∧ S R n ≤ 2 := by
  obtain ⟨hp,ht⟩ := inv_bounds hR
  have hs : 0 < 1-1/R := by linarith
  have he := pow_le_one₀ hp.le (show 1/R ≤ 1 by linarith) (n:=n)
  unfold S
  refine ⟨div_nonneg (by linarith) hs.le, (div_le_iff₀ hs).mpr ?_⟩
  linarith [pow_nonneg hp.le n]

theorem exact_approx (ha : ChildAlternation) (d : State) (hn : n ≤ k) :
    eps k d.R d.a d.b n = approx k d.R d.a d.b n := by
  induction k generalizing d n with
  | zero => rw [show n = 0 by omega]; simp [eps,approx]
  | succ k ih =>
    by_cases h₀ : n = 0
    · simp [h₀,eps,approx]
    by_cases h₁ : n = 1
    · rw [h₁,approx]; simp only [eps,umax_one,Nat.cast_one,one_mul,if_neg (by decide : ¬1=0),if_true]
    have ht : 2 ≤ n := by omega
    let X := x d.R d.a d.b n
    let Y := y d.R d.a d.b n
    let l := (n-X)/2
    let r := n-2-l
    have hx : Step X := x_step _ _ _ _
    have hy : Step Y := y_step _ _ _ _
    have he : l+r+2 = n := (size_spec ht hx).1
    have hl := ih (d.child false X Y hx hy) (n:=l) (by omega)
    have hr := ih (d.child true (3-X) (3-Y) hx.other hy.other) (n:=r) (by omega)
    simp only [State.child_R] at hl hr
    change eps k (d.R^2) (d.a/d.R^X) (d.b/d.R^Y) l =
      approx k (d.R^2) (d.a/d.R^X) (d.b/d.R^Y) l at hl
    change eps k (d.R^2) ((K d.R-d.a)/d.R^(3-X)) ((K d.R-d.b)/d.R^(3-Y)) r =
      approx k (d.R^2) ((K d.R-d.a)/d.R^(3-X)) ((K d.R-d.b)/d.R^(3-Y)) r at hr
    rw [eps_step ha d k ht,approx,if_neg h₀,if_neg h₁]
    exact congrArg (· + _) (congrArg₂ (· + ·) hl hr)

end RCDensity
end

/- RCDensityBounds -/
section
namespace RCDensity
open RCRegular RCBoundary

variable {R a b : ℚ} {m n k l r X Y : ℕ}

theorem valid_bounds (hR : 4 ≤ R) (ha : Valid R a) :
    0 ≤ a ∧ a ≤ 2*(1/R) ∧ a ≤ 1 := by
  have ht := (inv_bounds hR).2
  have hp := ha.pos (by linarith)
  have h : a ≤ 2*(1/R) := by rw [← mul_div_assoc,mul_one]; exact ha.2
  exact ⟨hp.le,h,by linarith⟩

theorem unit_pow (hR : 4 ≤ R) (n : ℕ) : 0 ≤ (1/R)^n ∧ (1/R)^n ≤ 1 := by
  obtain ⟨hp,ht⟩ := inv_bounds hR
  exact ⟨pow_nonneg hp.le _, pow_le_one₀ hp.le (by linarith)⟩

theorem pow_first (hR : 4 ≤ R) (hn : 1 ≤ n) : (1/R)^n ≤ 1/R := by
  obtain ⟨hp,ht⟩ := inv_bounds hR
  simpa only [pow_one] using
    (pow_le_pow_of_le_one hp.le (show 1/R ≤ 1 by linarith) hn)

theorem attenuation (hR : 4 ≤ R) (ha : Valid R a) (hx : Step X) :
    0 ≤ (1-a)*(1/R)^X ∧ (1-a)*(1/R)^X ≤ 1/R := by
  obtain ⟨hp,_,ht⟩ := valid_bounds hR ha
  have h := (unit_pow hR X).1
  refine ⟨mul_nonneg (by linarith) h,?_⟩
  exact (mul_le_of_le_one_left h (by linarith)).trans (pow_first hR (by unfold Step at hx; omega))

theorem terminal_coeff (hR : 4 ≤ R) (ha : Valid R a) (hb : Valid R b) :
    0 ≤ a+b-2*a*b+2*min (1-a) (1-b) ∧ a+b-2*a*b+2*min (1-a) (1-b) ≤ 4 := by
  obtain ⟨ha₀,_,ha₁⟩ := valid_bounds hR ha
  obtain ⟨hb₀,_,hb₁⟩ := valid_bounds hR hb
  have hc : 0 ≤ min (1-a) (1-b) := le_min (by linarith) (by linarith)
  have hd : min (1-a) (1-b) ≤ 1-a := min_le_left _ _
  constructor
  · nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr hb₁),mul_nonneg hb₀ (sub_nonneg.mpr ha₁)]
  · nlinarith [mul_nonneg ha₀ hb₀]

theorem terminal_error (hR : 4 ≤ R) (ha : Valid R a) (hb : Valid R b)
    (hn : 2 ≤ n) (l : ℕ) (hx : Step X) (hy : Step Y) :
    |terminalPart R a b n l X Y - 2| ≤ 16*(1/R) := by
  obtain ⟨ha₀,ha₁,_⟩ := valid_bounds hR ha
  obtain ⟨hb₀,hb₁,_⟩ := valid_bounds hR hb
  obtain ⟨hc,hc'⟩ := terminal_coeff hR ha hb
  obtain ⟨hx₀,hx₁⟩ := attenuation hR ha hx
  obtain ⟨hy₀,hy₁⟩ := attenuation hR hb hy
  obtain ⟨hs,hs'⟩ := S_bounds (R:=R^2) (by nlinarith) l
  have hp := (inv_bounds hR).1
  have ht := (unit_pow hR (n-1)).1
  have ht' := pow_first (n:=n-1) hR (by omega)
  have hxy := add_le_add hx₁ hy₁
  have htpos := mul_nonneg hc ht
  have htneg := mul_le_mul hc' ht' ht (by norm_num)
  have hsp := mul_nonneg (add_nonneg hx₀ hy₀) hs
  have hsn := mul_le_mul hxy hs' hs (by positivity)
  unfold terminalPart
  apply abs_le.mpr
  constructor <;> linarith

theorem spread_error (hR : 4 ≤ R) (hl : 2*r ≤ n) (hu : n ≤ 2*r+3) :
    |2*D R*(D R-D (R^2))*(2*(r:ℚ)-n)| ≤ 12*(1/R) := by
  have hl' : 2*(r:ℚ) ≤ n := by exact_mod_cast hl
  have hu' : (n:ℚ) ≤ 2*r+3 := by exact_mod_cast hu
  have hn : |2*(r:ℚ)-n| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hd : |D R-D (R^2)| ≤ 2*(1/R) := by
    rw [abs_sub_comm,abs_of_nonneg (D_change hR).1]
    exact (D_change hR).2
  have hp := (inv_bounds hR).1
  have hbase : |2*D R| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (D_bounds hR).1)]
    linarith [(D_bounds hR).2]
  rw [abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul hbase hd (abs_nonneg _) (by norm_num)) hn
    (abs_nonneg _) (by positivity)).trans (by linarith)

theorem corr_coeff (hR : 4 ≤ R) (ha : Valid (R^2) a) (hb : Valid (R^2) b) :
    |2*D R*(a+b-2*c (R^2))| ≤ 8*(1/R)^2 := by
  have h2 : 4 ≤ R^2 := by nlinarith
  obtain ⟨ha₀,ha₁,_⟩ := valid_bounds h2 ha
  obtain ⟨hb₀,hb₁,_⟩ := valid_bounds h2 hb
  obtain ⟨hc,hc'⟩ := c_bounds h2
  have hbase : |2*D R| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (D_bounds hR).1)]
    linarith [(D_bounds hR).2]
  have hh : |a+b-2*c (R^2)| ≤ 4*(1/R^2) := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,div_pow,one_pow]
  exact (mul_le_mul hbase hh (abs_nonneg _) (by norm_num)).trans (by linarith)

theorem terms_bound (hR : 4 ≤ R) (ha : Valid R a) (hb : Valid R b)
    (hn : 2 ≤ n) (l k : ℕ) (hl : 2*r ≤ n) (hu : n ≤ 2*r+3)
    (hx : Step X) (hy : Step Y) :
    |terms R a b (mu k (R^2)) n l r X Y| ≤ 28*(1/R)+24*(1/R)^2 := by
  have h2 : 4 ≤ R^2 := by nlinarith
  have ht : 2 ≤ R := by linarith
  have he := abs_le.mp (terminal_error hR ha hb hn l hx hy)
  have hv := abs_le.mp (spread_error hR hl hu)
  have hc := corr_coeff hR ((ha.complement ht).scale ht hx.other)
    ((hb.complement ht).scale ht hy.other)
  obtain ⟨hs,hs'⟩ := S_bounds h2 r
  have hs'' : |S (R^2) r| ≤ 2 := by rw [abs_of_nonneg hs]; exact hs'
  have hw := mul_le_mul hc hs'' (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hw
  obtain ⟨hw₀,hw₁⟩ := abs_le.mp hw
  obtain ⟨hm,hm'⟩ := mu_close k h2
  rw [← one_pow 2 (M:=ℚ), ← div_pow] at hm'
  unfold terms
  dsimp only
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem approx_bound (k : ℕ) (hR : 16 ≤ R) (ha : Valid R a) (hb : Valid R b) (n : ℕ) :
    |approx k R a b n| ≤ 48*(1/R) := by
  induction k generalizing n R a b with
  | zero =>
    have hp : 0 < R := by linarith
    rw [approx,abs_zero]; positivity
  | succ k ih =>
    have h4 : 4 ≤ R := by linarith
    have ht : 2 ≤ R := by linarith
    have h2 : 16 ≤ R^2 := by nlinarith
    have hp := (inv_bounds h4).1
    have hq : 1/R ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) hR
    rw [approx]
    split
    · rw [abs_zero]; positivity
    split
    · obtain ⟨ha₀,ha₁,ha₂⟩ := valid_bounds h4 ha
      obtain ⟨hb₀,hb₁,hb₂⟩ := valid_bounds h4 hb
      obtain ⟨hm,hm'⟩ := mu_close (k+1) h4
      exact abs_le.mpr ⟨by nlinarith [mul_nonneg ha₀ hb₀],
        by nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr hb₂)]⟩
    have hn : 2 ≤ n := by omega
    let X := x R a b n
    let Y := y R a b n
    let l := (n-X)/2
    let r := n-2-l
    have hx : Step X := x_step _ _ _ _
    have hy : Step Y := y_step _ _ _ _
    obtain ⟨_,_,hu,_,hl⟩ := size_spec hn hx
    have hw := terms_bound h4 ha hb hn l k hl hu hx hy
    have hv := ih h2 (ha.scale ht hx) (hb.scale ht hy) l
    have hu' := ih h2 ((ha.complement ht).scale ht hx.other)
      ((hb.complement ht).scale ht hy.other) r
    have he : 1/R^2 = (1/R)^2 := by rw [div_pow,one_pow]
    have hs : 120 * (1/R)^2 ≤ 20*(1/R) := by nlinarith
    obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu'
    change |approx k (R^2) (a/R^X) (b/R^Y) l +
        approx k (R^2) ((K R-a)/R^(3-X)) ((K R-b)/R^(3-Y)) r +
        terms R a b (mu k (R^2)) n l r X Y| ≤ _
    change |terms R a b (mu k (R^2)) n l r X Y| ≤ _ at hw
    obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end RCDensity
end

/- RCDensityCompare -/
section
namespace RCDensity
open RCRegular RCBoundary
variable {R a b : ℚ} {n m k l r X Y j i h u : ℕ}

def Related (k n m : ℕ) : Prop :=
  n = m ∨ (4*2^k ≤ m+3 ∧ ∃ u : ℕ, n = m + 2^k*u)

def cost : ℕ → ℚ
  | 0 => 48
  | k+1 => 2 * cost k + 64

theorem cost_ge (k : ℕ) : 48 ≤ cost k := by
  induction k with
  | zero => rw [cost]
  | succ k ih => rw [cost]; linarith

theorem pow_compare (hR : 4 ≤ R) (hi : h ≤ i) (hj : h ≤ j) :
    |(1/R)^i - (1/R)^j| ≤ (1/R)^h := by
  obtain ⟨ha,hb⟩ := inv_bounds hR
  have hc : 1/R ≤ 1 := by linarith
  have hl := pow_le_pow_of_le_one ha.le hc hi
  have hu := pow_le_pow_of_le_one ha.le hc hj
  exact abs_le.mpr ⟨by linarith [(unit_pow hR i).1],by linarith [(unit_pow hR j).1]⟩

theorem S_compare (hR : 4 ≤ R) (hi : h ≤ 2*i) (hj : h ≤ 2*j) :
    |S (R^2) i - S (R^2) j| ≤ 2*(1/R)^h := by
  have h2 : 4 ≤ R^2 := by nlinarith
  have he := pow_compare hR hi hj
  rw [pow_mul,pow_mul,div_pow (1:ℚ) R 2,one_pow] at he
  have hh : 0 < 1-1/R^2 := by linarith [(inv_bounds h2).2]
  have hi : 1/(1-1/R^2) ≤ 2 := (div_le_iff₀ hh).mpr (by linarith [(inv_bounds h2).2])
  have hd : S (R^2) i - S (R^2) j =
      ((1/R^2)^j - (1/R^2)^i) * (1/(1-1/R^2)) := by unfold S; ring
  rw [hd,abs_mul,abs_sub_comm,abs_of_pos (one_div_pos.mpr hh)]
  exact (mul_le_mul he hi (one_div_pos.mpr hh).le (unit_pow hR h).1).trans (by linarith)

theorem terminal_compare (hR : 4 ≤ R) (ha : Valid R a) (hb : Valid R b)
    (hx : Step X) (hy : Step Y)
    (hp : |(1/R)^(n-1)-(1/R)^(m-1)| ≤ (1/R)^h)
    (hs : |S (R^2) i - S (R^2) j| ≤ 2*(1/R)^h) :
    |terminalPart R a b n i X Y - terminalPart R a b m j X Y| ≤ 12*(1/R)^h := by
  let A := (1-a)*(1/R)^X+(1-b)*(1/R)^Y
  let B := a+b-2*a*b+2*min (1-a) (1-b)
  have ht := (unit_pow hR h).1
  obtain ⟨hx₀,hx₁⟩ := attenuation hR ha hx
  obtain ⟨hy₀,hy₁⟩ := attenuation hR hb hy
  have hu : |2*A| ≤ 4 := by
    change |2*((1-a)*(1/R)^X+(1-b)*(1/R)^Y)| ≤ 4
    exact abs_le.mpr ⟨by linarith,by linarith [(inv_bounds hR).2]⟩
  have hv : |B| ≤ 4 := by
    have hc := terminal_coeff hR ha hb
    rw [abs_of_nonneg (show 0 ≤ B from hc.1)]; exact hc.2
  have he : terminalPart R a b n i X Y - terminalPart R a b m j X Y =
      -(2*A*(S (R^2) i - S (R^2) j)) - B*((1/R)^(n-1)-(1/R)^(m-1)) := by
    unfold terminalPart A B
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul,abs_mul B]
  exact (add_le_add (mul_le_mul hu hs (abs_nonneg _) (by norm_num))
    (mul_le_mul hv hp (abs_nonneg _) (by norm_num))).trans (by linarith)

theorem terms_compare (hR : 4 ≤ R) (ha : Valid R a) (hb : Valid R b)
    (hx : Step X) (hy : Step Y) (p : ℕ)
    (hp : |(1/R)^(n-1)-(1/R)^(m-1)| ≤ (1/R)^(2^(k+1)))
    (hl : |S (R^2) i-S (R^2) j| ≤ 2*(1/R)^(2^(k+1)))
    (hr : |S (R^2) l-S (R^2) r| ≤ 2*(1/R)^(2^(k+1)))
    (he : 2*(l:ℚ)-n = 2*(r:ℚ)-m) :
    |terms R a b (mu (p+k) (R^2)) n i l X Y -
      terms R a b (mu k (R^2)) m j r X Y| ≤ 64*(1/R)^(2^(k+1)) := by
  have h2 : 4 ≤ R^2 := by nlinarith
  have ht : 2 ≤ R := by linarith
  have hm := mu_compare p k h2
  have hq : (1/R^2)^(2^k) = (1/R)^(2^(k+1)) := by
    rw [pow_succ' (2:ℕ) k,pow_mul,div_pow (1:ℚ) R 2,one_pow]
  rw [hq] at hm
  have hc := corr_coeff hR ((ha.complement ht).scale ht hx.other)
    ((hb.complement ht).scale ht hy.other)
  have hw := mul_le_mul (hc.trans (show 8*(1/R)^2 ≤ 8 by linarith [(unit_pow hR 2).2]))
    hr (abs_nonneg _) (by norm_num)
  rw [← abs_mul, mul_sub] at hw
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp (terminal_compare hR ha hb hx hy hp hl)
  unfold terms
  dsimp only
  rw [he]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Related.step (h : Related (k+1) n m) (hn : 2 ≤ n) (hR : 4 ≤ R) (a b : ℚ) :
    let X := x R a b n
    let i := (n-X)/2
    let j := (m-X)/2
    let l := n-2-i
    let r := m-2-j
    2 ≤ m ∧ x R a b m = X ∧ y R a b m = y R a b n ∧
    Related k i j ∧ Related k l r ∧
    |(1/R)^(n-1)-(1/R)^(m-1)| ≤ (1/R)^(2^(k+1)) ∧
    |S (R^2) i-S (R^2) j| ≤ 2*(1/R)^(2^(k+1)) ∧
    |S (R^2) l-S (R^2) r| ≤ 2*(1/R)^(2^(k+1)) ∧
    2*(l:ℚ)-n = 2*(r:ℚ)-m := by
  intro X i j l r
  rcases h with he | ⟨hb,u,h⟩
  · subst m
    have hp := (unit_pow hR (2^(k+1))).1
    refine ⟨hn,rfl,rfl,Or.inl rfl,Or.inl rfl,?_,?_,?_,rfl⟩
    · rw [sub_self,abs_zero]; exact hp
    · change |S (R^2) i-S (R^2) i| ≤ _
      rw [sub_self,abs_zero]; positivity
    · change |S (R^2) l-S (R^2) l| ≤ _
      rw [sub_self,abs_zero]; positivity
  have h1 : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  rw [pow_succ',Nat.mul_assoc] at h
  rw [pow_succ'] at hb
  have hm : 2 ≤ m := by omega
  have he : n%2 = m%2 := by omega
  have hx : Step X := x_step _ _ _ _
  obtain ⟨_,hl₁,hr₁,_,_⟩ := size_spec hn hx
  obtain ⟨_,hl₂,hr₂,_,_⟩ := size_spec hm hx
  change 2*i+3 ≥ n at hl₁
  change 2*j+3 ≥ m at hl₂
  change 2*l+3 ≥ n at hr₁
  change 2*r+3 ≥ m at hr₂
  have hi : i = j + 2^k*u := by
    unfold i j; unfold Step at hx; omega
  have hr : l = r + 2^k*u := by unfold l r; omega
  refine ⟨hm, by unfold X x; rw [he], by unfold y x; rw [he],
    .inr ⟨by omega,u,hi⟩, .inr ⟨by omega,u,hr⟩, ?_, ?_, ?_, ?_⟩
  · apply pow_compare hR <;> rw [pow_succ'] <;> omega
  · apply S_compare hR <;> rw [pow_succ'] <;> omega
  · apply S_compare hR <;> rw [pow_succ'] <;> omega
  · rw [sub_eq_sub_iff_add_eq_add]
    exact_mod_cast (show 2*l + m = 2*r + n by omega)

theorem approx_compare (k p : ℕ) (h : Related k n m) (hR : 4 ≤ R) (hd : 16 ≤ R^(2^k))
    (ha : Valid R a) (hb : Valid R b) :
    |approx (p+k) R a b n - approx k R a b m| ≤ cost k * (1/R)^(2^k) := by
  induction k generalizing n m R a b with
  | zero =>
    rw [pow_zero,pow_one] at hd
    rw [Nat.add_zero,approx,sub_zero,cost,pow_zero,pow_one]
    exact approx_bound p hd ha hb n
  | succ k ih =>
    have hp := (unit_pow hR (2^(k+1))).1
    have hs : 0 ≤ cost (k+1) := by linarith [cost_ge (k+1)]
    have hsm : n ≤ 1 → n = m := by
      intro hn
      rcases h with h | ⟨hb,u,he⟩
      · exact h
      rw [pow_succ',Nat.mul_assoc] at he
      rw [pow_succ'] at hb
      have h1 : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
      omega
    rw [← Nat.add_assoc,approx,approx]
    by_cases hn : n = 0
    · have hm := hsm (by omega)
      rw [← hm,if_pos hn,if_pos hn,sub_zero,abs_zero]
      exact mul_nonneg hs hp
    by_cases hn' : n = 1
    · have hm := hsm (by omega)
      rw [← hm,if_neg hn,if_neg hn,if_pos hn',if_pos hn',sub_sub_sub_cancel_left,
        abs_sub_comm]
      have hh := mu_compare p (k+1) hR
      rw [← Nat.add_assoc] at hh
      rw [abs_of_nonneg hh.1]
      exact hh.2.trans (mul_le_mul_of_nonneg_right (by linarith [cost_ge (k+1)]) hp)
    have hn₂ : 2 ≤ n := by omega
    obtain ⟨hm,hx,hy,hi,hr,hp',hl',hr',he⟩ := h.step hn₂ hR a b
    rw [if_neg hn,if_neg hn',if_neg (by omega : m ≠ 0),if_neg (by omega : m ≠ 1),hx,hy]
    let X := x R a b n
    let Y := y R a b n
    have ht : 2 ≤ R := by linarith
    have h2 : 4 ≤ R^2 := by nlinarith
    have hd' : 16 ≤ (R^2)^(2^k) := by rw [← pow_mul,← pow_succ']; exact hd
    have hx' : Step X := x_step _ _ _ _
    have hy' : Step Y := y_step _ _ _ _
    have hh := terms_compare hR ha hb hx' hy' p hp' hl' hr' he
    have hv := ih hi h2 hd' (ha.scale ht hx') (hb.scale ht hy')
    have hu := ih hr h2 hd' ((ha.complement ht).scale ht hx'.other)
      ((hb.complement ht).scale ht hy'.other)
    have hq : (1/R^2)^(2^k) = (1/R)^(2^(k+1)) := by
      rw [pow_succ' (2:ℕ) k,pow_mul,div_pow (1:ℚ) R 2,one_pow]
    rw [hq] at hv hu
    rw [cost, add_sub_add_comm, add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hv hu)) hh).trans ?_)
    exact le_of_eq (by ring)

end RCDensity
end

/- RCPenalty -/
section
namespace RCPenalty

def γ : ℚ := 4/7

def series (g : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => g k + series g k / 2

structure Tail (m : ℕ) (d g : ℕ → ℚ) : Prop where
  length : 0 < m
  signs : ∀ k, k < m → d k = 1 ∨ d k = -1
  terminal : 1 ≤ g 0
  nearest : 1 ≤ g (m-1)
  favourable : ∀ k, k+1 < m → d k = -1 → 1 ≤ g (k+1)
  otherPeak : ∀ k, k+1 < m → d k = 1 → d (k+1) = -1 → -1 ≤ g (k+1)
  rising : ∀ k, k+1 < m → d k = 1 → d (k+1) = 1 → 0 ≤ g (k+1)
  noThree : ∀ k, k+2 < m → d k = 1 → d (k+1) = 1 → d (k+2) = 1 → False

variable {d g : ℕ → ℚ} {m : ℕ}

theorem tail_states (h : Tail m d g) (k : ℕ) (hk : k < m) :
    -6/7 ≤ series g (k+1) ∧
    (d k = 1 → 2/7 ≤ series g (k+1)) ∧
    (k = 0 ∨ d (k-1) = -1 → 4/7 ≤ series g (k+1)) := by
  induction k with
  | zero =>
    simp only [series]
    have ht := h.terminal
    refine ⟨by linarith, ?_, ?_⟩ <;> intro _ <;> linarith
  | succ k ih =>
    obtain ⟨hl,hp,hs⟩ := ih (by omega)
    rw [series]
    rcases h.signs k (by omega) with e|e
    · have ep := hp e
      have impossible : ¬(k + 1 = 0 ∨ d (k+1-1) = -1) := by norm_num [e]
      refine ⟨?_, ?_, fun hv => (impossible hv).elim⟩
      · rcases h.signs (k+1) hk with f|f
        · linarith only [h.rising k hk e f, ep]
        · linarith only [h.otherPeak k hk e f, ep]
      · intro f
        have prev : k = 0 ∨ d (k-1) = -1 := by
          cases k with
          | zero => exact .inl rfl
          | succ l =>
            rcases h.signs l (by omega) with u|u
            · exact (h.noThree l hk u e f).elim
            · exact .inr u
        linarith only [hs prev, h.rising k hk e f]
    · have hw := h.favourable k hk e
      refine ⟨by linarith, ?_, ?_⟩ <;> intro _ <;> linarith

theorem tail_bound (h : Tail m d g) : γ ≤ series g m := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 h.length).elim
  | succ k =>
    have hw : 1 ≤ g k := h.nearest
    rw [series]
    unfold γ
    cases k with
    | zero => rw [series]; linarith
    | succ l => linarith only [hw, (tail_states h l (by omega)).1]

def penalty (x y : ℚ) : ℚ := min (x*y) (min (γ*x) (γ*y))

theorem gamma_pos : 0 < γ := by unfold γ; norm_num

theorem pure_charge {X Y u v : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : γ ≤ X - u/2) (hr : γ ≤ Y - v/2) :
    γ * (u+v) ≤ X*Y - (X-u)*(Y-v) := by
  linarith only [mul_le_mul_of_nonneg_right hl hv, mul_le_mul_of_nonneg_right hr hu]

theorem defect_charge {X Y u v : ℚ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : u ≤ X) (hy : v ≤ Y) :
    penalty X Y ≤ (X-u)*(Y-v) + γ*(u+v) := by
  unfold penalty
  by_cases h : γ ≤ X-u
  · refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hy),
      mul_nonneg gamma_pos.le hu]
  have h' := le_of_not_ge h
  by_cases q : γ ≤ Y
  · refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
    linarith only [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_right h' hv]
  · refine le_trans (min_le_left _ _) ?_
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge q) hu,
      mul_le_mul_of_nonneg_right h' hv]

theorem penalty_mono {x y X Y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : x ≤ X) (hr : y ≤ Y) :
    penalty x y ≤ penalty X Y := by
  exact min_le_min (mul_le_mul hl hr hy (hx.trans hl))
    (min_le_min (mul_le_mul_of_nonneg_left hl gamma_pos.le)
      (mul_le_mul_of_nonneg_left hr gamma_pos.le))

structure Profile where
  X : ℚ
  Y : ℚ
  u : ℚ
  v : ℚ
  hu : 0 ≤ u
  hv : 0 ≤ v
  hx : u ≤ X
  hy : v ≤ Y

def Profile.canon (p : Profile) := p.X * p.Y
def Profile.actual (p : Profile) := (p.X-p.u)*(p.Y-p.v)
def Profile.shift (p : Profile) := p.u + p.v

def Witness (x : ℚ) : Prop := ∃ m d g, Tail m d g ∧ x = series g m

theorem witness_bound {x : ℚ} (h : Witness x) : γ ≤ x := by
  obtain ⟨m,d,g,w,rfl⟩ := h
  exact tail_bound w

variable {ι : Type*}

theorem transfer (p r : Finset ι) (v : ι → Profile) (e : ι → ι → ℚ)
    (hp : ∀ i ∈ p, (v i).shift = ∑ j ∈ r, e i j)
    (hr : ∀ j ∈ r, (v j).shift = ∑ i ∈ p, e i j) :
    ∑ i ∈ p, (v i).shift = ∑ j ∈ r, (v j).shift := by
  rw [Finset.sum_congr rfl hp, Finset.sum_congr rfl hr, Finset.sum_comm]

theorem aggregate (p r : Finset ι) (v : ι → Profile) (e : ι → ι → ℚ)
    (hp : ∀ i ∈ p, (v i).shift = ∑ j ∈ r, e i j)
    (hr : ∀ j ∈ r, (v j).shift = ∑ i ∈ p, e i j)
    (hw : ∀ i ∈ p, Witness ((v i).X - (v i).u / 2) ∧ Witness ((v i).Y - (v i).v / 2))
    (x y : ι → ℚ)
    (hb : ∀ i ∈ r, 0 ≤ x i ∧ 0 ≤ y i ∧ x i ≤ (v i).X ∧ y i ≤ (v i).Y) :
    (∑ i ∈ p, (v i).actual) - (∑ j ∈ r, (v j).actual) ≤
    (∑ i ∈ p, (v i).canon) - ∑ j ∈ r, penalty (x j) (y j) := by
  have hl : γ * (∑ i ∈ p, (v i).shift) ≤
      (∑ i ∈ p, (v i).canon) - (∑ i ∈ p, (v i).actual) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    exact pure_charge (v i).hu (v i).hv (witness_bound (hw i hi).1) (witness_bound (hw i hi).2)
  have hd : (∑ j ∈ r, penalty (x j) (y j)) ≤
      (∑ j ∈ r, (v j).actual) + γ * (∑ j ∈ r, (v j).shift) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hx,hy,hh,hg⟩ := hb j hj
    exact (penalty_mono hx hy hh hg).trans
      (defect_charge (v j).hu (v j).hv (v j).hx (v j).hy)
  rw [transfer p r v e hp hr] at hl
  linarith only [hl,hd]

end RCPenalty
end

/- RCTail -/
section
namespace RCPenalty
open RCEnergy
variable {n : ℕ} {z : Sign n} {i : Fin n}

open scoped Classical in
noncomputable def pcanon (z : Sign n) (i : Fin n) (s : ℚ) : ℚ :=
  P (1/2) 0 (fun a b => if Defect z a then s else z a b) i

open scoped Classical in
noncomputable def qcanon (z : Sign n) (i : Fin n) (s : ℚ) : ℚ :=
  Q (1/2) 0 (fun a b => if Defect z b then -s else z a b) i

theorem top_admissible : Admissible (1/2) 0 0 := by
  norm_num [Admissible,A]

private def idx (i : Fin n) (k : ℕ) : Fin n := ⟨min k i.val, by omega⟩

private theorem idx_val (i : Fin n) {k : ℕ} (hk : k ≤ i.val) :
    (idx i k).val = k := min_eq_left hk

private theorem idx_self (i : Fin n) : idx i i.val = i := by
  exact Fin.ext (idx_val i le_rfl)

private def pref (f : Fin n → ℚ) (m : ℕ) : ℚ :=
  ∑ a : Fin n, if a.val < m then (1/2:ℚ)^(m-a.val-1) * f a else 0

private theorem series_sum (i : Fin n) (f : Fin n → ℚ) {m : ℕ} (hm : m ≤ i.val) :
    series (fun k => f (idx i k)) m = pref f m := by
  induction m with
  | zero => simp [pref,series]
  | succ m ih =>
    have e := idx_val i (k:=m) (by omega)
    have delta (a : Fin n) :
        (if a.val < m+1 then (1/2:ℚ)^(m+1-a.val-1) * f a else 0) =
        (if a = idx i m then f (idx i m) else 0) +
        (if a.val < m then (1/2:ℚ)^(m-a.val-1) * f a else 0) / 2 := by
      by_cases ha : a = idx i m
      · subst a
        simp [e]
      by_cases h : a.val < m
      · rw [if_neg ha, if_pos h, if_pos (by omega),
          show m+1-a.val-1 = (m-a.val-1)+1 by omega, pow_succ]
        ring
      · rw [if_neg ha, if_neg h, if_neg (by omega)]
        ring
    rw [series, ih (by omega)]
    unfold pref
    simp only [delta, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    simp only [div_eq_mul_inv, Finset.sum_mul]

open scoped Classical in
private noncomputable def average (z : Sign n) (i a : Fin n) : ℚ :=
  (z a i + (if Defect z a then 1 else z a i)) / 2

private theorem avg_one {a : Fin n} (ha : z a i = 1) : average z i a = 1 := by
  unfold average
  rw [ha]
  split <;> norm_num

private theorem peak_tail (hz : Maximal (1/2) 0 0 z) (hi : Peak z i) :
    Tail i.val (fun k => z (idx i k) (idx i (k+1))) (fun k => average z i (idx i k)) := by
  have hpos : 0 < i.val := by obtain ⟨a,b,ha,_⟩ := hi; omega
  have step (k : ℕ) (hk : k < i.val) :
      (idx i (k+1)).val = (idx i k).val + 1 := by
    rw [idx_val i hk, idx_val i hk.le]
  have lt (k : ℕ) (hk : k < i.val) : idx i k < i := by
    have := idx_val i hk.le
    omega
  have sg (k : ℕ) (hk : k < i.val) : z (idx i k) (idx i (k+1)) = 1 ∨
      z (idx i k) (idx i (k+1)) = -1 := hz.1 _ _ (by have := step k hk; omega)
  refine ⟨hpos,sg,?_,?_,?_,?_,?_,?_⟩
  · exact (avg_one (terminal_peak top_admissible hz (lt 0 hpos)
      (.inl (idx_val i (Nat.zero_le _))) hi)).ge
  · obtain ⟨a,b,ha,_,hu,_⟩ := hi
    have he : idx i (i.val-1) = a := by
      apply Fin.ext
      rw [idx_val i (Nat.sub_le _ _)]
      omega
    rw [he]
    exact (avg_one hu).ge
  · intro k hk hu
    have ha := step k (by omega)
    have hb := step (k+1) hk
    rcases sg (k+1) hk with hv|hv
    · exact (avg_one (valley_peak top_admissible hz (lt _ hk)
        ⟨_,_,ha,hb,hu,hv⟩ hi)).ge
    · exact (avg_one (falling_peak top_admissible hz (lt _ hk)
        ⟨_,_,ha,hb,hu,hv⟩ hi)).ge
  · intro k hk _ _
    unfold average
    rcases hz.1 _ _ (lt _ hk) with e|e <;> rw [e] <;> split <;> norm_num
  · intro k hk hu hv
    have df : Defect z (idx i (k+1)) :=
      .inl ⟨_,_,step k (by omega),step (k+1) hk,hu,hv⟩
    unfold average
    rw [if_pos df]
    rcases hz.1 _ _ (lt _ hk) with e|e <;> rw [e] <;> norm_num
  · intro k hk h₁ h₂ h₃
    exact no_three_equal top_admissible hz (step k (by omega)) (step (k+1) (by omega))
      (step (k+2) hk) (h₁.trans h₂.symm) (h₂.trans h₃.symm)

theorem peak_incoming (hz : Maximal (1/2) 0 0 z) (hi : Peak z i) :
    Witness ((P (1/2) 0 z i + pcanon z i 1)/2) := by
  refine ⟨_,_,_,peak_tail hz hi,?_⟩
  rw [series_sum i (average z i) le_rfl]
  unfold pcanon P pref
  simp only [zero_mul, zero_add, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a < i
  · rw [if_pos h, if_pos h, if_pos (show a.val < i.val from h)]
    unfold average
    ring
  · rw [if_neg h, if_neg h, if_neg (show ¬a.val < i.val from h)]
    norm_num

theorem neg_defect (h : Defect z i) : Defect (-z) i := by
  rcases h with ⟨a,b,ha,hb,hl,hr⟩|⟨a,b,ha,hb,hl,hr⟩
  · exact .inr ⟨a,b,ha,hb,by simp [hl],by simp [hr]⟩
  · exact .inl ⟨a,b,ha,hb,by simp [hl],by simp [hr]⟩

theorem neg_defect_iff (z : Sign n) (i : Fin n) : Defect (-z) i ↔ Defect z i :=
  ⟨fun h => by simpa using neg_defect h,neg_defect⟩

theorem neg_valley (h : Valley z i) : Peak (-z) i := by
  obtain ⟨a,b,ha,hb,hl,hr⟩ := h
  exact ⟨a,b,ha,hb,by simp [hl],by simp [hr]⟩

theorem neg_field (z : Sign n) (i : Fin n) :
    P (1/2) 0 (-z) i = -P (1/2) 0 z i := by
  simp only [P, zero_mul, zero_add, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.neg_apply]
  split <;> ring

theorem neg_pcanon (z : Sign n) (i : Fin n) :
    pcanon (-z) i 1 = -pcanon z i (-1) := by
  classical
  unfold pcanon
  rw [← neg_field]
  congr 1
  funext a b
  simp only [Pi.neg_apply, neg_defect_iff]
  split <;> ring

theorem valley_incoming (hz : Maximal (1/2) 0 0 z) (hi : Valley z i) :
    Witness ((-P (1/2) 0 z i - pcanon z i (-1))/2) := by
  have hn : Maximal (1/2) 0 0 (-z) := by simpa using RCProduct.neg_maximal hz
  have hw := peak_incoming hn (neg_valley hi)
  rw [neg_field,neg_pcanon,← sub_eq_add_neg] at hw
  exact hw

open RCSymmetry (rev rev_sign rev_twice rev_diff)
theorem rev_defect (h : Defect z i) : Defect (rev z) i.rev := by
  rcases h with ⟨a,b,ha,hb,hl,hr⟩|⟨a,b,ha,hb,hl,hr⟩
  · refine .inr ⟨b.rev,a.rev,?_,?_,?_,?_⟩
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
    · simp [rev,RCSymmetry.neg,RCSymmetry.revcomp,hr]
    · simp [rev,RCSymmetry.neg,RCSymmetry.revcomp,hl]
  · refine .inl ⟨b.rev,a.rev,?_,?_,?_,?_⟩
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
    · simp [rev,RCSymmetry.neg,RCSymmetry.revcomp,hr]
    · simp [rev,RCSymmetry.neg,RCSymmetry.revcomp,hl]

theorem rev_defect_iff (z : Sign n) (i : Fin n) : Defect (rev z) i ↔ Defect z i.rev :=
  ⟨fun h => by simpa [rev_twice] using rev_defect h,fun h => by simpa using rev_defect h⟩

theorem rev_peak (h : Peak z i) : Peak (rev z) i.rev := by
  obtain ⟨a,b,ha,hb,hl,hr⟩ := h
  refine ⟨b.rev,a.rev,?_,?_,?_,?_⟩
  · simp only [Fin.val_rev]; omega
  · simp only [Fin.val_rev]; omega
  · simp [rev,RCSymmetry.neg,RCSymmetry.revcomp,hr]
  · simp [rev,RCSymmetry.neg,RCSymmetry.revcomp,hl]

theorem rev_valley (h : Valley z i) : Valley (rev z) i.rev := by
  obtain ⟨a,b,ha,hb,hl,hr⟩ := h
  refine ⟨b.rev,a.rev,?_,?_,?_,?_⟩
  · simp only [Fin.val_rev]; omega
  · simp only [Fin.val_rev]; omega
  · simp [rev,RCSymmetry.neg,RCSymmetry.revcomp,hr]
  · simp [rev,RCSymmetry.neg,RCSymmetry.revcomp,hl]

theorem rev_max (hz : Maximal (1/2) 0 0 z) : Maximal (1/2) 0 0 (rev z) := by
  refine ⟨rev_sign hz.1, ?_⟩
  intro w hw
  have he : H (1/2) 0 0 z = H (1/2) 0 0 (rev z) :=
    sub_eq_zero.mp (by rw [rev_diff]; ring)
  rw [← he]
  exact hz.2 w hw

private theorem reflect_sum (f : Fin n → ℚ) :
    (∑ a : Fin n, f a) = ∑ a : Fin n, f a.rev :=
  (Equiv.sum_comp Fin.revPerm f).symm

theorem rev_field (z : Sign n) (i : Fin n) :
    P (1/2) 0 (rev z) i.rev = Q (1/2) 0 z i := by
  simp only [P,Q,zero_mul,zero_add,zero_sub, ← Finset.sum_neg_distrib]
  rw [reflect_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [rev,RCSymmetry.neg,RCSymmetry.revcomp,Fin.rev_rev,Fin.rev_lt_rev]
  rw [show i.rev.val-a.rev.val-1 = a.val-i.val-1 by simp only [Fin.val_rev]; omega]
  split <;> ring

theorem rev_pcanon (z : Sign n) (i : Fin n) (s : ℚ) :
    pcanon (rev z) i.rev s = qcanon z i s := by
  classical
  unfold pcanon qcanon
  rw [← rev_field]
  congr 1
  funext a b
  simp only [rev_defect_iff]
  simp only [rev,RCSymmetry.neg,RCSymmetry.revcomp]
  split <;> ring

theorem peak_outgoing (hz : Maximal (1/2) 0 0 z) (hi : Peak z i) :
    Witness ((Q (1/2) 0 z i + qcanon z i 1)/2) := by
  have hw := peak_incoming (rev_max hz) (rev_peak hi)
  rw [rev_field,rev_pcanon] at hw
  exact hw

theorem valley_outgoing (hz : Maximal (1/2) 0 0 z) (hi : Valley z i) :
    Witness ((-Q (1/2) 0 z i - qcanon z i (-1))/2) := by
  have hw := valley_incoming (rev_max hz) (rev_valley hi)
  rw [rev_field,rev_pcanon] at hw
  exact hw

end RCPenalty
end

/- RCCharge -/
section
namespace RCPenalty
open RCEnergy
open scoped Classical
noncomputable section

variable {n : ℕ} {z : Sign n} {i j : Fin n}

def pures (z : Sign n) := Finset.univ.filter fun i => Peak z i ∨ Valley z i
def defects (z : Sign n) := Finset.univ.filter fun i => Defect z i
def pureSign (z : Sign n) (i : Fin n) : ℚ := if Peak z i then 1 else -1
def pureScore (z : Sign n) (i : Fin n) : ℚ :=
  pcanon z i (pureSign z i) * qcanon z i (pureSign z i)

def devL (z : Sign n) (i j : Fin n) : ℚ :=
  if j < i then (1/2:ℚ)^(i.val-j.val-1) * (1 - pureSign z i * z j i) else 0
def devR (z : Sign n) (i j : Fin n) : ℚ :=
  if i < j then (1/2:ℚ)^(j.val-i.val-1) * (1 + pureSign z i * z i j) else 0

def X (z : Sign n) (j : Fin n) : ℚ :=
  |P (1/2) 0 z j| + ∑ i ∈ pures z, devR z i j
def Y (z : Sign n) (j : Fin n) : ℚ :=
  |Q (1/2) 0 z j| + ∑ i ∈ pures z, devL z i j

theorem sign_peak (hi : Peak z i) : pureSign z i = 1 := if_pos hi

theorem sign_valley (hi : Valley z i) : pureSign z i = -1 := by
  apply if_neg
  rintro ⟨a,b,ha,_,hl,_⟩
  obtain ⟨c,d,hc,_,hu,_⟩ := hi
  have : a = c := by omega
  subst c
  linarith

theorem sign_cases (z : Sign n) (i : Fin n) : pureSign z i = 1 ∨ pureSign z i = -1 := by
  unfold pureSign
  split <;> simp

theorem devL_nonneg (hz : IsSign z) (i j : Fin n) : 0 ≤ devL z i j := by
  unfold devL
  split
  next h =>
    apply mul_nonneg (by positivity)
    rcases hz j i h with u|u <;> rcases sign_cases z i with v|v <;> norm_num [u,v]
  next => exact le_rfl

theorem devR_nonneg (hz : IsSign z) (i j : Fin n) : 0 ≤ devR z i j := by
  unfold devR
  split
  next h =>
    apply mul_nonneg (by positivity)
    rcases hz i j h with u|u <;> rcases sign_cases z i with v|v <;> norm_num [u,v]
  next => exact le_rfl

theorem left_shift (z : Sign n) (i : Fin n) :
    pureSign z i * (pcanon z i (pureSign z i) - P (1/2) 0 z i) =
      ∑ j ∈ defects z, devL z i j := by
  unfold pcanon P defects
  simp only [zero_mul,zero_add,← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j < i
  · by_cases e : Defect z j
    · rcases sign_cases z i with f|f <;> simp only [devL, if_pos h, if_pos e, f] <;> ring
    · simp [h,e]
  · simp [h,devL]

theorem right_shift (z : Sign n) (i : Fin n) :
    pureSign z i * (qcanon z i (pureSign z i) - Q (1/2) 0 z i) =
      ∑ j ∈ defects z, devR z i j := by
  unfold qcanon Q defects
  simp only [zero_mul, zero_sub, neg_sub_neg, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j
  · by_cases e : Defect z j
    · rcases sign_cases z i with f|f <;> simp only [devR, if_pos h, if_pos e, f] <;> ring
    · simp [h,e]
  · simp [h,devR]

theorem pure_half (hz : Maximal (1/2) 0 0 z) (hi : i ∈ pures z) :
    γ ≤ pureSign z i * (P (1/2) 0 z i + pcanon z i (pureSign z i))/2 ∧
    γ ≤ pureSign z i * (Q (1/2) 0 z i + qcanon z i (pureSign z i))/2 := by
  rcases (Finset.mem_filter.mp hi).2 with hp|hv
  · rw [sign_peak hp, one_mul, one_mul]
    exact ⟨witness_bound (peak_incoming hz hp),witness_bound (peak_outgoing hz hp)⟩
  · rw [sign_valley hv]
    constructor
    · linarith only [witness_bound (valley_incoming hz hv)]
    · linarith only [witness_bound (valley_outgoing hz hv)]

theorem pure_gain (hz : Maximal (1/2) 0 0 z) (hi : i ∈ pures z) :
    P (1/2) 0 z i * Q (1/2) 0 z i +
      γ * (∑ j ∈ defects z, (devL z i j + devR z i j)) ≤ pureScore z i := by
  have hl : 0 ≤ ∑ j ∈ defects z, devL z i j :=
    Finset.sum_nonneg fun j _ => devL_nonneg hz.1 i j
  have hr : 0 ≤ ∑ j ∈ defects z, devR z i j :=
    Finset.sum_nonneg fun j _ => devR_nonneg hz.1 i j
  rw [Finset.sum_add_distrib, ← left_shift, ← right_shift]
  obtain ⟨lx,ly⟩ := pure_half hz hi
  have a := mul_le_mul_of_nonneg_right lx hr
  have b := mul_le_mul_of_nonneg_right ly hl
  rw [← right_shift] at a
  rw [← left_shift] at b
  unfold pureScore
  rcases sign_cases z i with e|e <;> rw [e] at a b ⊢ <;> linarith only [a,b]

theorem X_nonneg (hz : IsSign z) (j : Fin n) : 0 ≤ X z j :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => devR_nonneg hz i j)

theorem Y_nonneg (hz : IsSign z) (j : Fin n) : 0 ≤ Y z j :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => devL_nonneg hz i j)

theorem defect_product (hz : Maximal (1/2) 0 0 z) (hj : Defect z j) :
    P (1/2) 0 z j * Q (1/2) 0 z j = -(|P (1/2) 0 z j| * |Q (1/2) 0 z j|) := by
  have hn := A_nonneg top_admissible
  rcases hj with hr|hf
  · obtain ⟨a,b⟩ := rising_fields top_admissible hz.1 hr
    rw [abs_of_pos (lt_of_le_of_lt hn a),abs_of_neg (by linarith : Q (1/2) 0 z j < 0)]
    ring
  · obtain ⟨a,b⟩ := falling_fields top_admissible hz.1 hf
    rw [abs_of_neg (by linarith : P (1/2) 0 z j < 0),abs_of_pos (lt_of_le_of_lt hn b)]
    ring

theorem defect_gain (hz : Maximal (1/2) 0 0 z) (hj : j ∈ defects z) :
    P (1/2) 0 z j * Q (1/2) 0 z j + penalty (X z j) (Y z j) ≤
      γ * (∑ i ∈ pures z, (devL z i j + devR z i j)) := by
  have hl : 0 ≤ ∑ i ∈ pures z, devL z i j :=
    Finset.sum_nonneg fun i _ => devL_nonneg hz.1 i j
  have hr : 0 ≤ ∑ i ∈ pures z, devR z i j :=
    Finset.sum_nonneg fun i _ => devR_nonneg hz.1 i j
  have hx : ∑ i ∈ pures z, devR z i j ≤ X z j := le_add_of_nonneg_left (abs_nonneg _)
  have hy : ∑ i ∈ pures z, devL z i j ≤ Y z j := le_add_of_nonneg_left (abs_nonneg _)
  have hc := defect_charge hr hl hx hy
  rw [defect_product hz (Finset.mem_filter.mp hj).2, Finset.sum_add_distrib]
  unfold X Y at hc ⊢
  linarith only [hc]

private theorem sum_split (hz : Maximal (1/2) 0 0 z) :
    H (1/2) 0 0 z =
    (∑ i ∈ pures z, P (1/2) 0 z i * Q (1/2) 0 z i) +
    (∑ j ∈ defects z, P (1/2) 0 z j * Q (1/2) 0 z j) := by
  have h := RCProduct.sum_PQ (1/2) 0 0 z
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at h
  rw [← h]
  unfold pures defects
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hn := A_nonneg top_admissible
  by_cases hp : Peak z a ∨ Valley z a
  · have hnd : ¬ Defect z a := by
      rintro (hr|hf)
      · obtain ⟨x,y⟩ := rising_fields top_admissible hz.1 hr
        rcases hp with e|e
        · linarith only [y,(peak_fields top_admissible hz.1 e).2,hn]
        · linarith only [x,(valley_fields top_admissible hz.1 e).1,hn]
      · obtain ⟨x,y⟩ := falling_fields top_admissible hz.1 hf
        rcases hp with e|e
        · linarith only [x,(peak_fields top_admissible hz.1 e).1,hn]
        · linarith only [y,(valley_fields top_admissible hz.1 e).2,hn]
    rw [if_pos hp,if_neg hnd,add_zero]
  · rw [if_neg hp,zero_add]
    by_cases hd : Defect z a
    · rw [if_pos hd]
    rw [if_neg hd]
    rcases type_cases hz.1 a with h₀|h₁|h₂|h₃|h₄
    · rcases h₀ with l|r
      · rw [P_first _ _ _ l,zero_mul]
      · rw [Q_last _ _ _ r,mul_zero]
    · exact (hp (.inl h₁)).elim
    · exact (hp (.inr h₂)).elim
    · exact (hd (.inl h₃)).elim
    · exact (hd (.inr h₄)).elim

theorem top_charge (hz : Maximal (1/2) 0 0 z) :
    H (1/2) 0 0 z ≤ (∑ i ∈ pures z, pureScore z i) -
      ∑ j ∈ defects z, penalty (X z j) (Y z j) := by
  have hp := Finset.sum_le_sum (s := pures z) (fun _ hi => pure_gain hz hi)
  have hd := Finset.sum_le_sum (s := defects z) (fun _ hj => defect_gain hz hj)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hd
  rw [sum_split hz]
  linarith only [hp,hd]

end
end RCPenalty
end

/- RCGap -/
section
namespace RCGap

def rep (w : Nat) : Nat := if w < 18 then w else 18 + (w-18)%8

structure Row where
  fLo : Int
  fHi : Int
  gHi : Int
  iHi : Int
  eightL : Int

def data : Nat → Row
  | 1 => ⟨-1078064, -1077998, -77998, 1922002, 2990082⟩
  | 2 => ⟨-1156095, -1156029, 843971, 3843971, 2607368⟩
  | 3 => ⟨-1484126, -1484060, 1265940, 3765940, 3611058⟩
  | 4 => ⟨-1312157, -1312091, 1437909, 3687909, 3620892⟩
  | 5 => ⟨-1577689, -1577622, 1234878, 4109878, 3621595⟩
  | 6 => ⟨-1655720, -1655653, 1344347, 4531847, 3656394⟩
  | 7 => ⟨-1686876, -1686809, 1547566, 4328816, 3578970⟩
  | 8 => ⟨-1468032, -1467965, 1422660, 4125785, 3549450⟩
  | 9 => ⟨-1542156, -1542090, 1243066, 4329004, 3618794⟩
  | 10 => ⟨-1612375, -1612308, 1348629, 4532223, 3681152⟩
  | 11 => ⟨-1636695, -1636629, 1545989, 4352629, 3473594⟩
  | 12 => ⟨-1397343, -1397277, 1476747, 4173036, 3610096⟩
  | 13 => ⟨-1532747, -1532681, 1284946, 4370395, 3550810⟩
  | 14 => ⟨-1652771, -1652704, 1393194, 4567755, 3732366⟩
  | 15 => ⟨-1645169, -1645103, 1586770, 4375954, 3529606⟩
  | 16 => ⟨-1476680, -1476613, 1459239, 4184154, 3520727⟩
  | 17 => ⟨-1548714, -1548565, 1261268, 4377957, 3581699⟩
  | 18 => ⟨-1613226, -1612677, 1349821, 4571761, 3640982⟩
  | 19 => ⟨-1633526, -1632921, 1547102, 4373561, 3452004⟩
  | 20 => ⟨-1398476, -1397563, 1478622, 4175362, 3609623⟩
  | 21 => ⟨-1532271, -1531926, 1285953, 4372642, 3549305⟩
  | 22 => ⟨-1652494, -1652268, 1393510, 4569922, 3730199⟩
  | 23 => ⟨-1643842, -1643514, 1587099, 4377253, 3528307⟩
  | 24 => ⟨-1476531, -1475719, 1459746, 4184583, 3520413⟩
  | 25 => ⟨-1547988, -1547567, 1261546, 4378172, 3581530⟩
  | _ => ⟨0,0,0,0,0⟩

def row (w : Nat) : Row := data (rep w)
def FLo (w : Nat) := (row w).fLo
def FHi (w : Nat) := (row w).fHi
def G (w : Nat) := (row w).gHi
def I (w : Nat) := (row w).iHi

def M : Int := 33554432
def D : Int := 7*M*M
def unit : Int := D*1000000

def rawPsi (w : Nat) (terminal : Bool) : Int :=
  let c : Int := if w%2 = 0 then 5 else if terminal then 1 else 4
  (2*M - c * ((2:Nat)^(25-w) : Nat)) / 3

def pi0 (w : Nat) : Int := rawPsi (rep w) false
def pi1 (w : Nat) : Int := rawPsi (rep w) true

def P (x y : Int) : Int := 1000000 * min (7*x*y) (4*M*min x y)

def added (x b : Nat) : Int :=
  if x = 2 ∧ b ≥ 3 then 2097152 else 0

def gap1 (a b : Nat) : Int :=
  D*(4156000 + 2*FLo (a+b+1) - FHi (a+b) - G a - G b)
  + 2*P (pi1 a) (pi1 b)

def gap2 (a x b : Nat) : Int :=
  D*(16624000 + 4*FLo (a+x+b+2) - FHi (a+x+b) -
    2*(G a + G b) - G (a+x) - G (b+x) - I x)
  + 4*(P (pi1 a) (pi0 x + added x b) + P (pi1 b) (pi0 x + added x a))

def T (a x : Nat) : Int :=
  8*P (pi1 a) (pi0 x)
  + D*((4580000 - I x) + 4*(1600000-G a) + 2*(1600000-G (a+x)))
def E (x y : Nat) : Int :=
  8*P (pi0 x) (pi0 y)
  + D*(3*4580000 - I x - I y - I (x+y))
def L (x : Nat) : Int := D*(row x).eightL

def check (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f (n+1) && check f n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem at_check {n i : Nat} {f : Nat → Bool}
    (h : check f n = true) (hi : 1 ≤ i) (le : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    by_cases he : i = n+1
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

def rowOk (w : Nat) : Prop :=
  FLo w ≤ FHi w ∧ G w ≤ 1600000 ∧ I w ≤ 4580000 ∧
  (4 ≤ w → FHi w ≤ -1304000) ∧ (5 ≤ w → -1692000 ≤ FLo w)
instance (w : Nat) : Decidable (rowOk w) := by unfold rowOk; infer_instance

def pairOk (x y : Nat) : Prop :=
  60000*D ≤ gap1 x y ∧ L y ≤ T x y ∧
  2240000*D ≤ E x y ∧ 4800000*D ≤ L x + E x y ∧
  7920000*D ≤ L x + E x y + L y
instance (x y : Nat) : Decidable (pairOk x y) := by unfold pairOk; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rows_done : check (fun w => decide (rowOk w)) 25 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem pairs_done :
    check (fun a => check (fun b => decide (pairOk a b)) 25) 25 = true := by
  decide +kernel

def triples (x : Nat) : Bool :=
  check (fun a => check (fun b => decide (80000*D ≤ gap2 a x b)) 25) 25

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri1 : triples 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri2 : triples 2 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri3 : triples 3 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri4 : triples 4 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri5 : triples 5 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri6 : triples 6 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri7 : triples 7 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri8 : triples 8 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri9 : triples 9 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri10 : triples 10 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri11 : triples 11 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri12 : triples 12 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri13 : triples 13 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri14 : triples 14 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri15 : triples 15 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri16 : triples 16 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri17 : triples 17 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri18 : triples 18 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri19 : triples 19 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri20 : triples 20 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri21 : triples 21 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri22 : triples 22 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri23 : triples 23 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri24 : triples 24 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem tri25 : triples 25 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem triples_done : check triples 25 = true := by
  simp only [check, Bool.and_eq_true]
  exact ⟨tri25, tri24, tri23, tri22, tri21, tri20, tri19, tri18, tri17, tri16, tri15, tri14, tri13, tri12, tri11, tri10, tri9, tri8, tri7, tri6, tri5, tri4, tri3, tri2, tri1, by trivial⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_pos {w : Nat} (hw : 1 ≤ w) : 1 ≤ rep w := by
  unfold rep; split <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_upper (w : Nat) : rep w ≤ 25 := by
  unfold rep; split <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
@[simp] theorem rep_idem (w : Nat) : rep (rep w) = rep w := by
  unfold rep
  repeat' split
  all_goals omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_add_left (a b : Nat) : rep (rep a + b) = rep (a+b) := by
  unfold rep
  repeat' split
  all_goals omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_add_right (a b : Nat) : rep (a + rep b) = rep (a+b) := by
  rw [Nat.add_comm a (rep b), rep_add_left, Nat.add_comm]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_add_both (a b : Nat) : rep (rep a + rep b) = rep (a+b) := by
  rw [rep_add_left, rep_add_right]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_add_more (a b c : Nat) :
    rep (rep a + rep b + c) = rep (a+b+c) := by
  calc
    _ = rep (rep (rep a + rep b) + c) := (rep_add_left _ _).symm
    _ = _ := by rw [rep_add_both, rep_add_left]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_add_three (a b c : Nat) :
    rep (rep a + rep b + rep c) = rep (a+b+c) := by
  rw [rep_add_right, rep_add_more]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_add_four (a b c d : Nat) :
    rep (rep a + rep b + rep c + d) = rep (a+b+c+d) := by
  calc
    _ = rep (rep (rep a + rep b + rep c) + d) := (rep_add_left _ _).symm
    _ = _ := by rw [rep_add_three, rep_add_left]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_eq_two (w : Nat) : rep w = 2 ↔ w = 2 := by
  unfold rep; split <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_ge_three (w : Nat) : 3 ≤ rep w ↔ 3 ≤ w := by
  unfold rep; split <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_ge_four (w : Nat) : 4 ≤ rep w ↔ 4 ≤ w := by
  unfold rep; split <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_ge_five (w : Nat) : 5 ≤ rep w ↔ 5 ≤ w := by
  unfold rep; split <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem added_rep (x b : Nat) : added (rep x) (rep b) = added x b := by
  simp only [added, ge_iff_le, rep_eq_two, rep_ge_three]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem row_cert (w : Nat) (hw : 1 ≤ w) : rowOk w := by
  have h : rowOk (rep w) := of_decide_eq_true
    (at_check rows_done (rep_pos hw) (rep_upper w))
  simpa only [rowOk, FLo, FHi, G, I, row, rep_idem, rep_ge_four, rep_ge_five] using h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem pair_cert (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) : pairOk x y := by
  have h₁ := at_check (n:=25) (i:=rep x)
    (f:=fun a => check (fun b => decide (pairOk a b)) 25)
    pairs_done (rep_pos hx) (rep_upper x)
  have h₂ := at_check (n:=25) (i:=rep y) (f:=fun b => decide (pairOk (rep x) b))
    h₁ (rep_pos hy) (rep_upper y)
  have h : pairOk (rep x) (rep y) := of_decide_eq_true h₂
  simpa only [pairOk, gap1, L, T, E, FLo, FHi, G, I, row, pi0, pi1,
    rep_idem, rep_add_both, rep_add_more] using h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem gap2_bound (a x b : Nat) (ha : 1 ≤ a) (hx : 1 ≤ x) (hb : 1 ≤ b) :
    80000*D ≤ gap2 a x b := by
  have h := at_check (n:=25) (i:=rep x) (f:=triples)
    triples_done (rep_pos hx) (rep_upper x)
  unfold triples at h
  have h₁ := at_check (n:=25) (i:=rep a)
    (f:=fun i => check (fun j => decide (80000*D ≤ gap2 i (rep x) j)) 25)
    h (rep_pos ha) (rep_upper a)
  have h₂ := at_check (n:=25) (i:=rep b)
    (f:=fun j => decide (80000*D ≤ gap2 (rep a) (rep x) j))
    h₁ (rep_pos hb) (rep_upper b)
  have out : 80000*D ≤ gap2 (rep a) (rep x) (rep b) := of_decide_eq_true h₂
  simpa only [gap2, FLo, FHi, G, I, row, pi0, pi1, added_rep, rep_idem,
    rep_add_both, rep_add_three, rep_add_four] using out

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem gap1_bound (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    60000*D ≤ gap1 a b := (pair_cert a b ha hb).1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem L_bound (a x : Nat) (ha : 1 ≤ a) (hx : 1 ≤ x) :
    L x ≤ T a x := (pair_cert a x ha hx).2.1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem E_bound (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2240000*D ≤ E x y := (pair_cert x y hx hy).2.2.1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem LE_bound (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    4800000*D ≤ L x + E x y := (pair_cert x y hx hy).2.2.2.1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem LEL_bound (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    7920000*D ≤ L x + E x y + L y := (pair_cert x y hx hy).2.2.2.2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem checked_result :
    (∀ w : Nat, 1 ≤ w → rowOk w) ∧
    (∀ x y : Nat, 1 ≤ x → 1 ≤ y → pairOk x y) ∧
    (∀ a x b : Nat, 1 ≤ a → 1 ≤ x → 1 ≤ b → 80000*D ≤ gap2 a x b) :=
  ⟨row_cert, pair_cert, gap2_bound⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem finite_result (a x b : Fin 25) :
    rowOk (a.val+1) ∧ pairOk (x.val+1) (b.val+1) ∧
    80000*D ≤ gap2 (a.val+1) (x.val+1) (b.val+1) :=
  ⟨row_cert _ (by omega), pair_cert _ _ (by omega) (by omega),
   gap2_bound _ _ _ (by omega) (by omega) (by omega)⟩

end RCGap
end

/- RCGapGlobal -/
section
namespace RCGapGlobal
open Finset

def fl (w : ℕ) : ℚ := RCGap.FLo w / 1000000
def fu (w : ℕ) : ℚ := RCGap.FHi w / 1000000
def gu (w : ℕ) : ℚ := RCGap.G w / 1000000
def iu (w : ℕ) : ℚ := RCGap.I w / 1000000
def p (a b : ℤ) : ℚ := RCGap.P a b / (RCGap.D * (1000000:ℚ))
def l (x : ℕ) : ℚ := RCGap.L x / (RCGap.D * (8000000:ℚ))
def q : ℚ := 1/2
def g₀ : ℚ := 160/100
def i₀ : ℚ := 458/100
def base : ℚ := 2078/1000
def B (x : ℕ) : ℚ := (i₀ - iu x)/8
def C (a x : ℕ) : ℚ := (g₀-gu a)/2 + (g₀-gu (a+x))/4

def terminal (a x : ℕ) : ℚ := p (RCGap.pi1 a) (RCGap.pi0 x)
def inner (x y : ℕ) : ℚ := p (RCGap.pi0 x) (RCGap.pi0 y)
def edge (x y : ℕ) : ℚ := inner x y + B x + B y + B (x+y)
def solo (a b : ℕ) : ℚ := p (RCGap.pi1 a) (RCGap.pi1 b)
def special (a x b : ℕ) : ℚ :=
  p (RCGap.pi1 a) (RCGap.pi0 x + RCGap.added x b)

set_option maxHeartbeats 800000 in
theorem g_cap {w : ℕ} (hw : 1 ≤ w) : gu w ≤ g₀ := by
  have h : (RCGap.G w : ℚ) ≤ 1600000 := by exact_mod_cast (RCGap.row_cert w hw).2.1
  unfold gu g₀; linarith

set_option maxHeartbeats 800000 in
theorem i_cap {w : ℕ} (hw : 1 ≤ w) : iu w ≤ i₀ := by
  have h : (RCGap.I w : ℚ) ≤ 4580000 := by exact_mod_cast (RCGap.row_cert w hw).2.2.1
  unfold iu i₀; linarith

set_option maxHeartbeats 800000 in
theorem fu_cap {w : ℕ} (hw : 4 ≤ w) : fu w ≤ -1304/1000 := by
  have h : (RCGap.FHi w : ℚ) ≤ -1304000 := by
    exact_mod_cast (RCGap.row_cert w (by omega)).2.2.2.1 hw
  unfold fu; linarith

set_option maxHeartbeats 800000 in
theorem fl_cap {w : ℕ} (hw : 5 ≤ w) : -1692/1000 ≤ fl w := by
  have h : (-1692000:ℚ) ≤ RCGap.FLo w := by
    exact_mod_cast (RCGap.row_cert w (by omega)).2.2.2.2 hw
  unfold fl; linarith

set_option maxHeartbeats 800000 in
theorem one_check {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    30/1000 ≤ base + fl (a+b+1) - fu (a+b)/2 + solo a b - (gu a+gu b)/2 := by
  have h : 60000*(RCGap.D : ℚ) ≤ RCGap.gap1 a b := by
    exact_mod_cast RCGap.gap1_bound a b ha hb
  unfold RCGap.gap1 at h
  unfold base fl fu gu solo p
  norm_num [RCGap.D, RCGap.M] at h ⊢
  linarith

set_option maxHeartbeats 800000 in
theorem two_check {a x b : ℕ} (ha : 1 ≤ a) (hx : 1 ≤ x) (hb : 1 ≤ b) :
    20/1000 ≤ 2*base + fl (a+x+b+2) - fu (a+x+b)/4 + special a x b + special b x a
      - (gu a+gu b)/2 - (gu (a+x) + gu (b+x) + iu x)/4 := by
  have h : 80000*(RCGap.D : ℚ) ≤ RCGap.gap2 a x b := by
    exact_mod_cast RCGap.gap2_bound a x b ha hx hb
  unfold RCGap.gap2 at h
  unfold base fl fu gu iu special p
  norm_num [RCGap.D, RCGap.M] at h ⊢
  linarith

set_option maxHeartbeats 800000 in
theorem terminal_check {a x : ℕ} (ha : 1 ≤ a) (hx : 1 ≤ x) :
    l x ≤ terminal a x + B x + C a x := by
  have h : (RCGap.L x : ℚ) ≤ RCGap.T a x := by
    exact_mod_cast RCGap.L_bound a x ha hx
  unfold RCGap.T at h
  unfold l terminal B C gu iu p i₀ g₀
  norm_num [RCGap.D, RCGap.M] at h ⊢
  linarith

set_option maxHeartbeats 800000 in
theorem edge_check {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    28/100 ≤ edge x y ∧ 60/100 ≤ l x + edge x y ∧
    99/100 ≤ l x + edge x y + l y := by
  have h₁ : 2240000*(RCGap.D : ℚ) ≤ RCGap.E x y := by
    exact_mod_cast RCGap.E_bound x y hx hy
  have h₂ : 4800000*(RCGap.D : ℚ) ≤ RCGap.L x + (RCGap.E x y : ℚ) := by
    exact_mod_cast RCGap.LE_bound x y hx hy
  have h₃ : 7920000*(RCGap.D : ℚ) ≤ RCGap.L x + (RCGap.E x y : ℚ) + RCGap.L y := by
    exact_mod_cast RCGap.LEL_bound x y hx hy
  unfold RCGap.E at h₁ h₂ h₃
  unfold l edge inner p B iu i₀
  norm_num [RCGap.D, RCGap.M] at h₁ h₂ h₃ ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
theorem edge_symm (x y : ℕ) : edge x y = edge y x := by
  have hp : inner x y = inner y x := by
    unfold inner p RCGap.P
    rw [show 7*RCGap.pi0 x*RCGap.pi0 y = 7*RCGap.pi0 y*RCGap.pi0 x by ring, min_comm (RCGap.pi0 x)]
  unfold edge
  rw [hp, Nat.add_comm x y]
  ring

def size (w : ℕ → ℕ) (i n : ℕ) : ℕ := ∑ j ∈ range n, w (i+j)
def ends (w : ℕ → ℕ) (G : ℕ → ℚ) (r i : ℕ) : ℚ :=
  q^(i+1) * (G (size w 0 (i+1)) + G (size w (r-i) (i+1)))
def inside (w : ℕ → ℕ) (I : ℕ → ℚ) (r d : ℕ) : ℚ :=
  q^(d+2) * ∑ i ∈ range (r-1-d), I (size w (i+1) (d+1))

def gain (w : ℕ → ℕ) (r : ℕ) (lam : ℚ) (F G I z : ℕ → ℚ) : ℚ :=
  let W := size w 0 (r+1)
  lam*r + F (W+r) - q^r * F W + (∑ i ∈ range r, z i)
    - (∑ i ∈ range r, ends w G r i)
    - (∑ d ∈ range (r-1), inside w I r d)

structure Envelope (lam : ℚ) (F G I : ℕ → ℚ) : Prop where
  slope : base ≤ lam
  fLo : ∀ w, 1 ≤ w → fl w ≤ F w
  fHi : ∀ w, 1 ≤ w → F w ≤ fu w
  gHi : ∀ w, 1 ≤ w → G w ≤ gu w
  iHi : ∀ w, 1 ≤ w → I w ≤ iu w

structure Charges (r : ℕ) (w : ℕ → ℕ) (z : ℕ → ℚ) : Prop where
  one : r = 1 → solo (w 0) (w 1) ≤ z 0
  twoL : r = 2 → special (w 0) (w 1) (w 2) ≤ z 0
  twoR : r = 2 → special (w 2) (w 1) (w 0) ≤ z 1
  left : 3 ≤ r → terminal (w 0) (w 1) ≤ z 0
  right : 3 ≤ r → terminal (w r) (w (r-1)) ≤ z (r-1)
  middle : ∀ i, i+2 < r → inner (w (i+1)) (w (i+2)) ≤ z (i+1)

set_option maxHeartbeats 800000 in
theorem size_ge {w : ℕ → ℕ} (hw : ∀ i, 1 ≤ w i) (i n : ℕ) : n ≤ size w i n := by
  unfold size
  simpa using (sum_le_sum (s:=range n) (f:=fun _ => (1:ℕ)) (g:=fun j => w (i+j))
    (fun j _ => hw (i+j)))

set_option maxHeartbeats 800000 in
@[simp] theorem size_one (w : ℕ → ℕ) (i : ℕ) : size w i 1 = w i := by
  simp [size]

set_option maxHeartbeats 800000 in
@[simp] theorem size_two (w : ℕ → ℕ) (i : ℕ) : size w i 2 = w i + w (i+1) := by
  simp [size, sum_range_succ]

set_option maxHeartbeats 800000 in
theorem geo (r : ℕ) : (∑ i ∈ range r, q^(i+1)) = 1-q^r := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    unfold q
    ring

def intMass (r d : ℕ) : ℚ := q^(d+2) * ↑(r-1-d)

set_option maxHeartbeats 800000 in
theorem int_mass (r : ℕ) :
    (∑ d ∈ range (r-1), intMass r d) = (r:ℚ)/2 - 1 + q^r := by
  cases r with
  | zero => simp
  | succ n =>
    induction n with
    | zero => norm_num [q]
    | succ n ih =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hf : (∑ d ∈ range (n+1), intMass (n+1+1) d) =
          (∑ d ∈ range (n+1), (intMass (n+1) d + q^(d+1) * q)) := by
        apply sum_congr rfl
        intro d hd
        have hd' := mem_range.mp hd
        have h : n+1-d = n-d+1 := by omega
        unfold intMass
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, h, Nat.cast_add, Nat.cast_one,
          pow_succ q (d+1)]
        ring
      rw [hf, sum_add_distrib, ← sum_mul, geo, sum_range_succ, ih]
      have he : intMass (n+1) n = 0 := by simp [intMass]
      rw [he, pow_succ q (n+1)]
      push_cast
      unfold q
      ring

set_option maxHeartbeats 800000 in
theorem two_savings {f g : ℕ → ℚ} {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ i, i < n → f i ≤ g i) (a b : ℚ)
    (ha : a + f 0 ≤ g 0) (hb : b + f 1 ≤ g 1) :
    a+b + (∑ i ∈ range n, f i) ≤ ∑ i ∈ range n, g i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  subst n
  rw [sum_range_add, sum_range_add g]
  have htail : (∑ i ∈ range m, f (2+i)) ≤ ∑ i ∈ range m, g (2+i) := by
    apply sum_le_sum
    intro i hi
    exact h (2+i) (by have := mem_range.mp hi; omega)
  simp only [sum_range_succ, sum_range_zero]
  linarith

variable {w : ℕ → ℕ} {lam : ℚ} {F G I z : ℕ → ℚ} {r : ℕ}

set_option maxHeartbeats 800000 in
theorem end_bound (hw : ∀ i, 1 ≤ w i) (hr : 3 ≤ r) (env : Envelope lam F G I) :
    C (w 0) (w 1) + C (w r) (w (r-1)) + (∑ i ∈ range r, ends w G r i)
    ≤ 2*g₀*(1-q^r) := by
  let f := ends w G r
  let g := fun i : ℕ => q^(i+1)*(2*g₀)
  have cap (i n : ℕ) : G (size w i (n+1)) ≤ g₀ := by
    have h : 1 ≤ size w i (n+1) := le_trans (by omega) (size_ge hw i _)
    exact (env.gHi _ h).trans (g_cap h)
  have hm (i : ℕ) (_hi : i < r) : f i ≤ g i := by
    unfold f g ends
    apply mul_le_mul_of_nonneg_left
    · linarith [cap 0 i, cap (r-i) i]
    · unfold q; positivity
  let a := ((g₀-gu (w 0)) + (g₀-gu (w r)))/2
  let b := ((g₀-gu (w 0 + w 1)) + (g₀-gu (w r + w (r-1))))/4
  have ha : a + f 0 ≤ g 0 := by
    simp only [a, f, g, Nat.reduceAdd, ends, q, Nat.sub_zero, size_one]
    linarith [env.gHi (w 0) (hw 0), env.gHi (w r) (hw r)]
  have hb : b + f 1 ≤ g 1 := by
    have e : r-1+1 = r := by omega
    simp only [b, f, g, Nat.reduceAdd, ends, q, size_two, e]
    rw [Nat.add_comm (w (r-1)) (w r)]
    linarith [env.gHi (w 0 + w 1) (by have := hw 0; omega),
      env.gHi (w r + w (r-1)) (by have := hw r; omega)]
  have h := two_savings (by omega) hm a b ha hb
  unfold g at h
  rw [← sum_mul, geo] at h
  unfold a b f at h
  unfold C
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem cost_bound {n : ℕ} (v : ℕ → ℕ) (h : ∀ i, I (v i) ≤ iu (v i)) :
    (∑ i ∈ range n, B (v i)) + (1/8) * (∑ i ∈ range n, I (v i)) ≤
      (1/8) * (n:ℚ) * i₀ := by
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ range n, i₀/8 := by
      apply sum_le_sum
      intro i _
      unfold B
      linarith [h i]
    _ = _ := by simp; ring

set_option maxHeartbeats 800000 in
theorem inside_bound (hw : ∀ i, 1 ≤ w i) (hr : 3 ≤ r) (env : Envelope lam F G I) :
    2*(∑ i ∈ range (r-1), B (w (i+1))) +
      (∑ i ∈ range (r-2), B (w (i+1) + w (i+2))) +
      (∑ d ∈ range (r-1), inside w I r d)
    ≤ ((r:ℚ)/2 - 1 + q^r)*i₀ := by
  let f := inside w I r
  let g := fun d : ℕ => intMass r d * i₀
  have hm (d : ℕ) (_hd : d < r-1) : f d ≤ g d := by
    unfold f g inside intMass
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left
    · calc
        _ ≤ ∑ _ ∈ range (r-1-d), i₀ := by
          apply sum_le_sum
          intro i _
          have h : 1 ≤ size w (i+1) (d+1) :=
            le_trans (by omega) (size_ge hw _ _)
          exact (env.iHi _ h).trans (i_cap h)
        _ = _ := by simp
    · unfold q; positivity
  let a := 2*(∑ i ∈ range (r-1), B (w (i+1)))
  let b := ∑ i ∈ range (r-2), B (w (i+1) + w (i+2))
  have ha : a + f 0 ≤ g 0 := by
    have h := cost_bound (n:=r-1) (fun i => w (i+1)) (fun i => env.iHi _ (hw _))
    simp only [a, f, g, Nat.reduceAdd, inside, intMass, q, Nat.sub_zero, size_one]
    linarith only [h]
  have hb : b + f 1 ≤ g 1 := by
    have h := cost_bound (n:=r-2) (fun i => w (i+1) + w (i+2))
      (fun i => env.iHi _ (by have := hw (i+1); omega))
    simp only [b, f, g, Nat.reduceAdd, inside, intMass, q, size_two, Nat.sub_sub]
    linarith only [h]
  have h := two_savings (by omega) hm a b ha hb
  unfold g at h
  rw [← sum_mul, int_mass] at h
  exact h

set_option maxHeartbeats 800000 in
theorem chain (v : ℕ → ℕ) (hv : ∀ i, 1 ≤ v i) (n : ℕ) :
    98/100 + 22/100*(n:ℚ) ≤ l (v 0) + l (v (n+1)) +
      ∑ i ∈ range (n+1), edge (v i) (v (i+1)) := by
  let e := fun i => edge (v i) (v (i+1))
  cases n with
  | zero =>
    simp only [Nat.reduceAdd, sum_range_one, Nat.cast_zero]
    linarith [(edge_check (hv 0) (hv 1)).2.2]
  | succ n =>
    have h₁ : 60/100 ≤ l (v 0) + e 0 := (edge_check (hv 0) (hv 1)).2.1
    have h₂ : 60/100 ≤ l (v (n+1+1)) + e (n+1) := by
      unfold e
      rw [edge_symm]
      exact (edge_check (hv _) (hv _)).2.1
    have hm : 28/100*(n:ℚ) ≤ ∑ i ∈ range n, e (i+1) := by
      calc
        _ = ∑ _ ∈ range n, (28/100:ℚ) := by simp; ring
        _ ≤ _ := sum_le_sum fun i _ => (edge_check (hv _) (hv _)).1
    change _ ≤ _ + ∑ i ∈ range (n+1+1), e i
    rw [sum_range_succ, sum_range_succ' e n, Nat.cast_add, Nat.cast_one]
    linarith only [h₁, h₂, hm, Nat.cast_nonneg (α:=ℚ) n]

set_option maxHeartbeats 800000 in
theorem path_bound (hw : ∀ i, 1 ≤ w i) (n : ℕ) (hz : Charges (n+3) w z) :
    98/100 + 22/100*(n:ℚ) ≤
    (∑ i ∈ range (n+3), z i) + C (w 0) (w 1) + C (w (n+3)) (w (n+2)) +
    2*(∑ i ∈ range (n+2), B (w (i+1))) +
      (∑ i ∈ range (n+1), B (w (i+1) + w (i+2))) := by
  have hl := (terminal_check (hw 0) (hw 1)).trans
    (add_le_add_left (add_le_add_left (hz.left (by omega)) _) _)
  have hr := (terminal_check (hw (n+3)) (hw (n+2))).trans
    (add_le_add_left (add_le_add_left (hz.right (by omega)) _) _)
  have hm : (∑ i ∈ range (n+1), edge (w (i+1)) (w (i+2))) ≤
      ∑ i ∈ range (n+1), (z (i+1) + B (w (i+1)) + B (w (i+2)) +
        B (w (i+1) + w (i+2))) := by
    apply sum_le_sum
    intro i hi
    unfold edge
    have h := hz.middle i (by have := mem_range.mp hi; omega)
    linarith only [h]
  simp only [sum_add_distrib] at hm
  have h := chain (fun i => w (i+1)) (fun i => hw _) n
  have h₁ := sum_range_succ (fun i => B (w (i+1))) (n+1)
  have h₂ := sum_range_succ' (fun i => B (w (i+1))) (n+1)
  rw [sum_range_succ z (n+2), sum_range_succ' z (n+1)]
  simp only [Nat.add_assoc, Nat.reduceAdd] at h h₁ h₂
  rw [show n+3-1 = n+2 by omega] at hr
  linarith only [hl, hr, hm, h, h₁, h₂]

set_option maxHeartbeats 800000 in
theorem many_positive (hw : ∀ i, 1 ≤ w i) (n : ℕ)
    (env : Envelope lam F G I) (hz : Charges (n+3) w z) :
    0 < gain w (n+3) lam F G I z := by
  let W := size w 0 (n+3+1)
  have hW : 4 ≤ W := le_trans (by omega) (size_ge hw 0 _)
  have hlo : -1692/1000 ≤ F (W + (n+3)) :=
    (fl_cap (by omega)).trans (env.fLo _ (by omega))
  have hhi : F W ≤ -1304/1000 :=
    (env.fHi _ (by omega)).trans (fu_cap hW)
  have hh := mul_le_mul_of_nonneg_left hhi (show 0 ≤ q^(n+3) by unfold q; positivity)
  have ht : q^(n+3) ≤ 1/8 := by
    calc
      _ ≤ q^3 := pow_le_pow_of_le_one (by norm_num [q]) (by norm_num [q]) (by omega)
      _ = _ := by norm_num [q]
  have hs := mul_le_mul_of_nonneg_right env.slope (Nat.cast_nonneg (α:=ℚ) (n+3))
  have he := end_bound hw (r:=n+3) (by omega) env
  have hi := inside_bound hw (r:=n+3) (by omega) env
  have hp := path_bound hw n hz
  rw [show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega] at hi
  rw [show n+3-1 = n+2 by omega] at he
  unfold base at hs
  unfold g₀ at he
  unfold i₀ at hi
  unfold gain
  dsimp only
  rw [show n+3-1 = n+2 by omega]
  unfold W at hlo hh
  push_cast at hs hi ⊢
  linarith only [hlo, hh, ht, hs, he, hi, hp, Nat.cast_nonneg (α:=ℚ) n]

set_option maxHeartbeats 800000 in
theorem one_positive (hw : ∀ i, 1 ≤ w i)
    (env : Envelope lam F G I) (hz : Charges 1 w z) :
    0 < gain w 1 lam F G I z := by
  have h := one_check (hw 0) (hw 1)
  have hw0 := hw 0
  have hu := env.fHi (w 0 + w 1) (by omega)
  have hl := env.fLo (w 0 + w 1 + 1) (by omega)
  norm_num [gain, ends, q, size, sum_range_succ]
  linarith only [h, hu, hl, env.gHi _ (hw 0), env.gHi _ (hw 1), hz.one rfl, env.slope]

set_option maxHeartbeats 800000 in
theorem two_positive (hw : ∀ i, 1 ≤ w i)
    (env : Envelope lam F G I) (hz : Charges 2 w z) :
    0 < gain w 2 lam F G I z := by
  have h := two_check (hw 0) (hw 1) (hw 2)
  have hw0 := hw 0
  have hw1 := hw 1
  have hu := env.fHi (w 0 + w 1 + w 2) (by omega)
  have hl := env.fLo (w 0 + w 1 + w 2 + 2) (by omega)
  have hg := env.gHi (w 0 + w 1) (by omega)
  have hg' := env.gHi (w 2 + w 1) (by omega)
  norm_num [gain, ends, inside, q, size, sum_range_succ]
  rw [Nat.add_comm (w 1) (w 2)]
  linarith only [h, hu, hl, hg, hg', env.gHi _ (hw 0), env.gHi _ (hw 2),
    env.iHi _ (hw 1), hz.twoL rfl, hz.twoR rfl, env.slope]

set_option maxHeartbeats 800000 in
theorem gain_positive (hw : ∀ i, 1 ≤ w i) (hr : 1 ≤ r)
    (env : Envelope lam F G I) (hz : Charges r w z) :
    0 < gain w r lam F G I z := by
  rcases r with _ | _ | _ | n
  · omega
  · exact one_positive hw env hz
  · exact two_positive hw env hz
  · exact many_positive hw n env hz

end RCGapGlobal
end

/- RCGapProfiles -/
section
namespace RCGapGlobal
open Finset

def psi (w : ℕ) (terminalSide : Bool) : ℚ :=
  (∑ j ∈ range ((w-1)/2), q^(2*j+1)) +
    if w%2 = 0 ∨ terminalSide = true then q^w else 0

def c (w : ℕ) (terminalSide : Bool) : ℤ :=
  if w%2 = 0 then 5 else if terminalSide then 1 else 4

set_option maxHeartbeats 500000 in
theorem odd_mass (n : ℕ) :
    (∑ j ∈ range n, q^(2*j+1)) = 2/3*(1 - q^(2*n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, show 2*(n+1) = 2*n+2 by omega,
      pow_add q (2*n) 2, pow_add q (2*n) 1]
    unfold q
    ring

set_option maxHeartbeats 500000 in
theorem psi_eq {w : ℕ} (hw : 1 ≤ w) (e : Bool) :
    psi w e = (2 - (c w e : ℚ)*q^w)/3 := by
  unfold psi c
  rw [odd_mass]
  by_cases he : w%2 = 0
  · have ht : q^w = q^(2*((w-1)/2))*q^2 := by
      rw [← pow_add, show 2*((w-1)/2)+2 = w by omega]
    rw [if_pos he, if_pos (Or.inl he), ht]
    norm_num [q]
    ring
  · have ht : q^w = q^(2*((w-1)/2))*q := by
      rw [← pow_succ, show 2*((w-1)/2)+1 = w by omega]
    rw [if_neg he, ht]
    cases e <;> norm_num [he, q] <;> ring

set_option maxHeartbeats 500000 in
theorem psi_nonneg (w : ℕ) (e : Bool) : 0 ≤ psi w e := by
  unfold psi q
  apply add_nonneg
  · exact sum_nonneg (fun i _ => by positivity)
  · split <;> positivity

set_option maxHeartbeats 500000 in
theorem psi_rep {w : ℕ} (hw : 1 ≤ w) (e : Bool) :
    psi (RCGap.rep w) e ≤ psi w e := by
  have hc : c (RCGap.rep w) e = c w e := by
    have h : RCGap.rep w % 2 = w % 2 := by
      unfold RCGap.rep; split <;> omega
    simp only [c, h]
  have hr : RCGap.rep w ≤ w := by unfold RCGap.rep; split <;> omega
  have ht : q^w ≤ q^(RCGap.rep w) :=
    pow_le_pow_of_le_one (by norm_num [q]) (by norm_num [q]) hr
  have hz : (0:ℚ) ≤ c w e := by cases e <;> unfold c <;> split <;> norm_num
  rw [psi_eq (RCGap.rep_pos hw), psi_eq hw, hc]
  linarith [mul_le_mul_of_nonneg_left ht hz]

private def ExactAtom (w : ℕ) (e : Bool) : Prop :=
  3*RCGap.rawPsi w e = 2*RCGap.M - c w e * ((2:ℕ)^(25-w) : ℕ)
private instance (w : ℕ) (e : Bool) : Decidable (ExactAtom w e) := by
  unfold ExactAtom; infer_instance

set_option maxHeartbeats 500000 in
private theorem atoms_done : RCGap.check (fun w => decide
    (ExactAtom w true ∧ ExactAtom w false)) 25 = true := by decide +kernel

set_option maxHeartbeats 500000 in
theorem psi_exact {w : ℕ} (hw : 1 ≤ w) (hw' : w ≤ 25) (e : Bool) :
    (RCGap.rawPsi w e : ℚ) / RCGap.M = psi w e := by
  have ht : ExactAtom w true ∧ ExactAtom w false :=
    of_decide_eq_true (RCGap.at_check atoms_done hw hw')
  have h : ExactAtom w e := by cases e; exact ht.2; exact ht.1
  unfold ExactAtom at h
  have hd : (2:ℚ)^(25-w) = (RCGap.M : ℚ) * q^w := by
    have hm : (RCGap.M : ℚ) = (2:ℚ)^25 := by norm_num [RCGap.M]
    rw [hm, q, div_pow, one_pow, mul_one_div, eq_div_iff (by positivity),
        ← pow_add, Nat.sub_add_cancel hw']
  have hQ : 3*(RCGap.rawPsi w e : ℚ) =
      2*(RCGap.M : ℚ) - c w e * (2:ℚ)^(25-w) := by exact_mod_cast h
  rw [hd] at hQ
  rw [psi_eq hw]
  norm_num [RCGap.M] at hQ ⊢
  linarith

def penalty (x y : ℚ) : ℚ := min (x*y) (4/7*min x y)

set_option maxHeartbeats 500000 in
theorem p_eq (a b : ℤ) :
    p a b = penalty ((a:ℚ)/RCGap.M) ((b:ℚ)/RCGap.M) := by
  unfold p penalty RCGap.P
  push_cast
  norm_num [RCGap.D, RCGap.M]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 1000000),
      ← min_div_div_right (by norm_num : (0:ℚ) ≤ 7881299347898368000000),
      min_div_div_right (by norm_num : (0:ℚ) ≤ 33554432)]
  congr 1 <;> ring

set_option maxHeartbeats 500000 in
theorem penalty_mono {x y x' y' : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x ≤ x') (h₂ : y ≤ y') : penalty x y ≤ penalty x' y' :=
  min_le_min (mul_le_mul h₁ h₂ hy (hx.trans h₁))
    (mul_le_mul_of_nonneg_left (min_le_min h₁ h₂) (by norm_num))

set_option maxHeartbeats 500000 in
theorem capped {w : ℕ} (hw : 1 ≤ w) (e : Bool) :
    (RCGap.rawPsi (RCGap.rep w) e : ℚ)/RCGap.M = psi (RCGap.rep w) e :=
  psi_exact (RCGap.rep_pos hw) (RCGap.rep_upper w) e

set_option maxHeartbeats 500000 in
theorem p_le {a x : ℕ} (ha : 1 ≤ a) (hx : 1 ≤ x) (e f : Bool) :
    p (RCGap.rawPsi (RCGap.rep a) e) (RCGap.rawPsi (RCGap.rep x) f)
      ≤ penalty (psi a e) (psi x f) := by
  rw [p_eq, capped ha, capped hx]
  exact penalty_mono (psi_nonneg _ _) (psi_nonneg _ _) (psi_rep ha _) (psi_rep hx _)

def bonus (x b : ℕ) : ℚ := if x = 2 ∧ b ≥ 3 then 1/16 else 0

set_option maxHeartbeats 500000 in
theorem special_le {a x b : ℕ} (ha : 1 ≤ a) (hx : 1 ≤ x) :
    special a x b ≤ penalty (psi a true) (psi x false + bonus x b) := by
  have hu : (RCGap.added x b : ℚ) / RCGap.M = bonus x b := by
    unfold RCGap.added bonus
    split <;> norm_num [RCGap.M]
  have hu' : 0 ≤ bonus x b := by unfold bonus; split <;> norm_num
  unfold special RCGap.pi0 RCGap.pi1
  rw [p_eq, Int.cast_add, add_div, capped ha, capped hx, hu]
  exact penalty_mono (psi_nonneg _ _) (add_nonneg (psi_nonneg _ _) hu')
    (psi_rep ha _) (add_le_add_left (psi_rep hx _) _)

set_option maxHeartbeats 500000 in
theorem penalty_symm (x y : ℚ) : penalty x y = penalty y x := by
  unfold penalty; rw [mul_comm x y, min_comm x y]

def charge (w : ℕ → ℕ) (r i : ℕ) : ℚ :=
  penalty (psi (w i) (decide (i = 0)) +
    if r = 2 ∧ i = 1 then bonus (w 1) (w 0) else 0)
    (psi (w (i+1)) (decide (i+1 = r)) +
    if r = 2 ∧ i = 0 then bonus (w 1) (w 2) else 0)

set_option maxHeartbeats 500000 in
theorem charges_of_profile {w : ℕ → ℕ} {z : ℕ → ℚ} {r : ℕ}
    (hw : ∀ i, 1 ≤ w i) (hz : ∀ i, i < r → charge w r i ≤ z i) :
    Charges r w z := by
  constructor
  · intro h; subst r
    have h := hz 0 (by omega)
    norm_num [charge] at h
    exact (p_le (hw 0) (hw 1) true true).trans h
  · intro h; subst r
    have h := hz 0 (by omega)
    norm_num [charge] at h
    exact (special_le (b:=w 2) (hw 0) (hw 1)).trans h
  · intro h; subst r
    have h := hz 1 (by omega)
    norm_num [charge] at h
    rw [penalty_symm] at h
    exact (special_le (b:=w 0) (hw 2) (hw 1)).trans h
  · intro hr
    have h := hz 0 (by omega)
    simp [charge, show r ≠ 2 by omega, show 1 ≠ r by omega] at h
    exact (p_le (hw 0) (hw 1) true false).trans h
  · intro hr
    have h := hz (r-1) (by omega)
    simp [charge, show r ≠ 2 by omega, show r-1 ≠ 0 by omega,
      show r-1+1 = r by omega] at h
    rw [penalty_symm] at h
    exact (p_le (hw r) (hw (r-1)) true false).trans h
  · intro i hi
    have h := hz (i+1) (by omega)
    simp [charge, show r ≠ 2 by omega, show i+1+1 ≠ r by omega] at h
    exact (p_le (hw (i+1)) (hw (i+2)) false false).trans h

set_option maxHeartbeats 500000 in
theorem actual_gain_positive {w : ℕ → ℕ} {r : ℕ} {lam : ℚ} {F G I z : ℕ → ℚ}
    (hw : ∀ i, 1 ≤ w i) (hr : 1 ≤ r)
    (env : Envelope lam F G I) (hz : ∀ i, i < r → charge w r i ≤ z i) :
    0 < gain w r lam F G I z :=
  gain_positive hw hr env (charges_of_profile hw hz)

set_option maxHeartbeats 500000 in
theorem profile_gain_positive {w : ℕ → ℕ} {r : ℕ} {lam : ℚ} {F G I : ℕ → ℚ}
    (hw : ∀ i, 1 ≤ w i) (hr : 1 ≤ r) (env : Envelope lam F G I) :
    0 < gain w r lam F G I (charge w r) :=
  actual_gain_positive hw hr env (fun _ _ => le_rfl)

end RCGapGlobal
end

/- RCPsi -/
section
namespace RCPenalty
open RCEnergy Finset
open RCSymmetry (rev rev_twice)
open RCGapGlobal (q psi bonus)
open scoped Classical
noncomputable section

variable {n : ℕ} {z : Sign n} {j : Fin n} {w b : ℕ}

def back (j : Fin n) (k : ℕ) : Fin n := ⟨j.val-k-1, by omega⟩

set_option maxHeartbeats 500000 in
private theorem back_lt {k : ℕ} (hk : k < j.val) : back j k < j := by
  simp only [Fin.lt_def,back]; omega

set_option maxHeartbeats 500000 in
private theorem sum_back (j : Fin n) (f : Fin n → ℚ) :
    (∑ k ∈ range j.val, f (back j k)) = ∑ a : Fin n, if a < j then f a else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun k _ => back j k)
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,back_lt (mem_range.mp hk)⟩
  · intro k hk l hl he
    simp only [mem_range] at hk hl
    simp only [Fin.ext_iff,back] at he
    omega
  · intro a ha
    have := (mem_filter.mp ha).2
    exact ⟨j.val-a.val-1, mem_range.mpr (by omega), by apply Fin.ext; simp only [back]; omega⟩
  · intro _ _; rfl

set_option maxHeartbeats 500000 in
private theorem sum_geom (m : ℕ) : (∑ k ∈ range m, q^k) = 2*(1-q^m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, pow_succ]; unfold q; ring

private def credit (z : Sign n) (j : Fin n) (s : ℚ) (k : ℕ) : ℚ :=
  q^k*(1+s*z (back j k) j) +
    if back j k ∈ pures z then devR z (back j k) j else 0

set_option maxHeartbeats 500000 in
private theorem sum_credit (z : Sign n) (j : Fin n) {s : ℚ} (hs : s=1 ∨ s= -1) :
    (∑ k ∈ range j.val, credit z j s k) ≤ 2*(1-q^j.val) + X z j := by
  have hP : (∑ k ∈ range j.val, q^k * z (back j k) j) = P (1/2) 0 z j := by
    simp only [P,zero_mul,zero_add]
    rw [← sum_back]
    apply sum_congr rfl
    intro k hk
    have hm := mem_range.mp hk
    rw [show j.val - (back j k).val - 1 = k by simp only [back]; omega]
    rfl
  have hD : (∑ k ∈ range j.val,
      if back j k ∈ pures z then devR z (back j k) j else 0) =
      ∑ a ∈ pures z, devR z a j := by
    rw [sum_back j (fun a => if a ∈ pures z then devR z a j else 0)]
    unfold pures
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h : a < j <;> simp [devR,h]
  have hsg : s * P (1/2) 0 z j ≤ |P (1/2) 0 z j| := by
    rcases hs with rfl|rfl
    · simpa using le_abs_self (P (1/2) 0 z j)
    · simpa using neg_le_abs (P (1/2) 0 z j)
  have hc : ∀ k, q^k * (1+s*z (back j k) j) = q^k+s*(q^k*z (back j k) j) := by
    intro k; ring
  simp only [X, credit, hc, sum_add_distrib, ← Finset.mul_sum, hP, hD, sum_geom]
  linarith only [hsg]

set_option maxHeartbeats 500000 in
private theorem credit_nonneg (hz : IsSign z) {s : ℚ} (hs : s = 1 ∨ s = -1)
    {k : ℕ} (hk : k < j.val) : 0 ≤ credit z j s k := by
  unfold credit
  apply add_nonneg
  · apply mul_nonneg (by unfold q; positivity)
    rcases hs with rfl|rfl <;> rcases hz _ _ (back_lt hk) with u|u <;> norm_num [u]
  · split
    · exact devR_nonneg hz _ _
    · exact le_rfl

set_option maxHeartbeats 500000 in
private theorem credit_near (hz : IsSign z) (hj : 0 < j.val) :
    2 ≤ credit z j (z (back j 0) j) 0 := by
  unfold credit
  have h : q^0*(1+z (back j 0) j*z (back j 0) j) = 2 := by
    rcases hz _ _ (back_lt hj) with u|u <;> norm_num [u]
  rw [h]
  apply le_add_of_nonneg_right
  split
  · exact devR_nonneg hz _ _
  · exact le_rfl

set_option maxHeartbeats 500000 in
private theorem credit_fav {s : ℚ} {k : ℕ} (hk : k+1 < j.val)
    (hp : back j (k+1) ∈ pures z) (he : pureSign z (back j (k+1)) = -s) :
    q^k ≤ credit z j s (k+1) := by
  unfold credit
  rw [if_pos hp, devR, if_pos (back_lt hk), he,
    show j.val - (back j (k+1)).val - 1 = k+1 by simp only [back]; omega,
    pow_succ]
  unfold q
  apply le_of_eq; ring

private def edge (z : Sign n) (j : Fin n) (k : ℕ) : ℚ :=
  z (back j k) ⟨j.val-k, by omega⟩

set_option maxHeartbeats 500000 in
private theorem edge_zero (z : Sign n) (j : Fin n) : edge z j 0 = z (back j 0) j := rfl

set_option maxHeartbeats 500000 in
private theorem edge_pair {a d : Fin n} {k : ℕ}
    (h₁ : (back j k).val = a.val+1) (h₂ : d.val = (back j k).val+1) :
    back j (k+1) = a ∧ (⟨j.val-(k+1), by omega⟩ : Fin n) = back j k ∧
      (⟨j.val-k, by omega⟩ : Fin n) = d := by
  simp only [back, Fin.ext_iff]
  have t : (back j k).val = j.val-k-1 := rfl
  omega

set_option maxHeartbeats 500000 in
private theorem pure_edges {k : ℕ} (hp : back j k ∈ pures z) :
    edge z j (k+1) = -edge z j k ∧ pureSign z (back j k) = -edge z j k := by
  rcases (mem_filter.mp hp).2 with h|h
  · rw [sign_peak h]
    obtain ⟨a,d,ha,hd,hl,hr⟩ := h
    obtain ⟨u,v,w⟩ := edge_pair ha hd
    simp only [edge,u,v,w,hl,hr]; norm_num
  · rw [sign_valley h]
    obtain ⟨a,d,ha,hd,hl,hr⟩ := h
    obtain ⟨u,v,w⟩ := edge_pair ha hd
    simp only [edge,u,v,w,hl,hr]; norm_num

set_option maxHeartbeats 500000 in
private theorem defect_edges {k : ℕ} (hd : Defect z (back j k)) :
    edge z j (k+1) = edge z j k := by
  rcases hd with ⟨a,d,ha,hd,hl,hr⟩|⟨a,d,ha,hd,hl,hr⟩
  all_goals
    obtain ⟨u,v,w⟩ := edge_pair ha hd
    simp only [edge,u,v,w,hl,hr]

structure LeftGap (z : Sign n) (j : Fin n) (w : ℕ) (e : Bool) (b : ℕ) : Prop where
  pos : 1 ≤ w
  fit : w+1 ≤ j.val
  near : ∀ k, k < w → back j k ∈ pures z
  terminal : e = true → j.val = w+1 ∧ b = 0
  other : e = false → w+1 < j.val ∧ Defect z (back j w) ∧ back j (w+1) ∈ pures z
  extra : w = 2 → 3 ≤ b → 5 < j.val ∧ back j 4 ∈ pures z ∧ back j 5 ∈ pures z

variable {e : Bool}

set_option maxHeartbeats 500000 in
private theorem local_edge (h : LeftGap z j w e b) {k : ℕ} (hk : k ≤ w) :
    edge z j k = if k % 2 = 0 then edge z j 0 else -edge z j 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(pure_edges (h.near _ hk)).1, ih (by omega)]
    split <;> split <;> first | omega | ring

set_option maxHeartbeats 500000 in
private theorem sum_extend {m m' N : ℕ} {c : ℕ → ℚ}
    (hc : ∀ k, k < N → 0 ≤ c k) (h : m ≤ m') (h' : m' ≤ N) :
    ∑ k ∈ range m, c k ≤ ∑ k ∈ range m', c k :=
  sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun k hk _ => hc k ((mem_range.mp hk).trans_le h'))

set_option maxHeartbeats 500000 in
private theorem sum_base {m N : ℕ} {c : ℕ → ℚ}
    (hc : ∀ k, k < N → 0 ≤ c k) (h₀ : 2 ≤ c 0)
    (hg : ∀ a, a < m → q^(2*a+1) ≤ c (2*a+2)) (hm : 2*m+1 ≤ N) :
    2 + (∑ a ∈ range m, q^(2*a+1)) ≤ ∑ k ∈ range (2*m+1), c k := by
  induction m with
  | zero => simpa using h₀
  | succ m ih =>
    have hh := ih (fun a ha => hg a (by omega)) (by omega)
    rw [sum_range_succ (fun a => q^(2*a+1)), show 2*(m+1)+1=2*m+1+1+1 by omega,
      sum_range_succ c, sum_range_succ c]
    linarith only [hh,hc (2*m+1) (by omega),hg m (by omega)]

set_option maxHeartbeats 500000 in
theorem LeftGap.bound (h : LeftGap z j w e b) (hz : IsSign z) :
    psi w e + bonus w b ≤ X z j := by
  let s := z (back j 0) j
  let c := credit z j s
  let m := (w-1)/2
  have hw := h.pos
  have hfit := h.fit
  have hj : 0 < j.val := by omega
  have hs : s = 1 ∨ s = -1 := hz _ _ (back_lt hj)
  have he : edge z j 0 = s := edge_zero z j
  have hc : ∀ k, k < j.val → 0 ≤ c k := fun _ hk => credit_nonneg hz hs hk
  have hb : 2 ≤ c 0 := credit_near hz hj
  have hg : ∀ a, a < m → q^(2*a+1) ≤ c (2*a+2) := by
    intro a ha
    have hk : 2*a+2 < w := by unfold m at ha; omega
    have hp := h.near _ hk
    apply credit_fav (by omega) hp
    rw [(pure_edges hp).2, local_edge h hk.le, if_pos (by omega), he]
  have hm : 2*m+1 ≤ w := by unfold m; omega
  have hbase := sum_base hc hb hg (by omega)
  have hsum : (∑ k ∈ range j.val, c k) ≤ 2*(1-q^j.val) + X z j := sum_credit z j hs
  have hnon : 0 ≤ q^j.val := by unfold q; positivity
  unfold psi bonus
  cases e with
  | true =>
    obtain ⟨het,hb'⟩ := h.terminal rfl
    have ht : 2*q^j.val = q^w := by rw [het,pow_succ]; unfold q; ring
    rw [if_pos (Or.inr rfl),if_neg (by omega)]
    have hx := hbase.trans (sum_extend hc (m':=j.val) (by omega) le_rfl)
    unfold m at hx
    linarith only [hx, hsum, ht]
  | false =>
    obtain ⟨hfar,hd,hp⟩ := h.other rfl
    by_cases hwe : w%2 = 0
    · rw [if_pos (Or.inl hwe)]
      have hew : edge z j (w+1) = s := by
        rw [defect_edges hd, local_edge h le_rfl, if_pos hwe, he]
      have hf : q^w ≤ c (w+1) := by
        apply credit_fav hfar hp
        rw [(pure_edges hp).2,hew]
      have hx := hbase.trans (sum_extend hc (m':=w+1) (by omega) (by omega))
      have hx' : 2 + (∑ a ∈ range m, q^(2*a+1)) + q^w ≤ ∑ k ∈ range (w+2), c k := by
        rw [sum_range_succ]
        exact add_le_add hx hf
      split
      next hsp =>
        obtain ⟨hw2,hb3⟩ := hsp
        obtain ⟨hj6,hp4,hp5⟩ := h.extra hw2 hb3
        have hf5 : q^4 ≤ c 5 := by
          apply credit_fav hj6 hp5
          subst w
          rw [(pure_edges hp5).2, (pure_edges hp4).1, (pure_edges hp).1, hew]
          ring
        have hx5 := hx'.trans (sum_extend hc (m':=5) (by omega) (by omega))
        have hx6 := sum_extend hc (m:=6) (m':=j.val) (by omega) le_rfl
        rw [sum_range_succ c 5] at hx6
        norm_num [q] at hf5
        unfold m at hx5
        linarith only [hx5,hx6,hsum,hf5,hnon]
      next =>
        have hxf := hx'.trans (sum_extend hc (m':=j.val) (by omega) le_rfl)
        unfold m at hxf
        linarith only [hxf,hsum,hnon]
    · rw [if_neg (by simp [hwe]), if_neg (by omega)]
      have hx := hbase.trans (sum_extend hc (m':=j.val) (by omega) le_rfl)
      unfold m at hx
      linarith only [hx,hsum,hnon]

set_option maxHeartbeats 500000 in
theorem rev_pure_iff (z : Sign n) (i : Fin n) : i.rev ∈ pures (rev z) ↔ i ∈ pures z := by
  simp only [pures,mem_filter,mem_univ,true_and]
  constructor
  · rintro (hp|hv)
    · exact .inl (by simpa [rev_twice] using rev_peak hp)
    · exact .inr (by simpa [rev_twice] using rev_valley hv)
  · exact fun h => h.imp rev_peak rev_valley

set_option maxHeartbeats 500000 in
theorem rev_pureSign {i : Fin n} (h : i ∈ pures z) : pureSign (rev z) i.rev = pureSign z i := by
  rcases (mem_filter.mp h).2 with hp|hv
  · rw [sign_peak hp,sign_peak (rev_peak hp)]
  · rw [sign_valley hv,sign_valley (rev_valley hv)]

set_option maxHeartbeats 500000 in
theorem rev_X (z : Sign n) (j : Fin n) : X (rev z) j.rev = Y z j := by
  have hrefl (f : Fin n → ℚ) : (∑ a, f a) = ∑ a : Fin n, f a.rev :=
    (Equiv.sum_comp Fin.revPerm f).symm
  unfold X Y
  rw [rev_field]
  congr 1
  have hu (s : Finset (Fin n)) : s = univ.filter fun a => a ∈ s := by ext; simp
  rw [hu (pures (rev z)), hu (pures z), sum_filter, sum_filter, hrefl]
  apply sum_congr rfl
  intro i _
  simp only [rev_pure_iff]
  by_cases hi : i ∈ pures z
  · rw [if_pos hi, if_pos hi, devR, devL, rev_pureSign hi,
      show j.rev.val-i.rev.val-1 = i.val-j.val-1 by simp only [Fin.val_rev]; omega]
    simp only [Fin.rev_lt_rev,rev,RCSymmetry.neg,RCSymmetry.revcomp, Fin.rev_rev]
    split <;> ring
  · simp [hi]

end
end RCPenalty
end

/- RCGapCuts -/
section
namespace RCGapCuts
open Finset RCGapGlobal
abbrev Cut := ℕ → ℚ
def fair : Cut := fun _ => q
def Corner (r : ℕ) (x : Cut) : Prop :=
  ∀ i, i < r → x i = 0 ∨ x i = 1

def Multi (f : Cut → ℚ) : Prop :=
  ∀ x i, f (Function.update x i q) =
    (f (Function.update x i 0) + f (Function.update x i 1))/2
def Fixed (f : Cut → ℚ) (i : ℕ) : Prop :=
  ∀ x u, f (Function.update x i u) = f x

variable {f g : Cut → ℚ}

set_option maxHeartbeats 700000 in
theorem compare {r : ℕ} (hf : Multi f) (hg : Multi g)
    (h : ∀ x, Corner r x → f x ≤ g x) : f fair ≤ g fair := by
  have step (k : ℕ) (hk : k ≤ r) (x : Cut)
      (h₁ : ∀ i, i < k → x i = q)
      (h₂ : ∀ i, k ≤ i → i < r → x i = 0 ∨ x i = 1) :
      f x ≤ g x := by
    induction k generalizing x with
    | zero => exact h x (fun i hi => h₂ i (Nat.zero_le _) hi)
    | succ k ih =>
      have endpoints (u : ℚ) (hu : u = 0 ∨ u = 1) :
          f (Function.update x k u) ≤ g (Function.update x k u) := by
        apply ih (by omega)
        · intro i hi
          rw [Function.update_of_ne (by omega : i ≠ k)]
          exact h₁ i (by omega)
        · intro i hi hi'
          by_cases he : i = k
          · subst i; simpa using hu
          · rw [Function.update_of_ne he]
            exact h₂ i (by omega) hi'
      have hmid : Function.update x k q = x := by
        funext i
        by_cases he : i = k
        · subst i; simpa using (h₁ k (by omega)).symm
        · exact Function.update_of_ne he _ _
      have e := hf x k
      have e' := hg x k
      rw [hmid] at e e'
      linarith only [e, e', endpoints 0 (.inl rfl), endpoints 1 (.inr rfl)]
  exact step r le_rfl fair (fun _ _ => rfl) (fun i h₁ h₂ => by omega)

set_option maxHeartbeats 700000 in
theorem const_multi (a : ℚ) : Multi (fun _ => a) := by
  intro x i; ring

set_option maxHeartbeats 700000 in
theorem coord_multi (j : ℕ) : Multi (fun x => x j) := by
  intro x i
  by_cases he : j = i
  · subst j; simp [q]
  · simp only [Function.update_of_ne he]
    ring

set_option maxHeartbeats 700000 in
theorem Multi.add (hf : Multi f) (hg : Multi g) : Multi (fun x => f x + g x) := by
  intro x i; simp only; rw [hf x i, hg x i]; ring

set_option maxHeartbeats 700000 in
theorem Multi.sub (hf : Multi f) (hg : Multi g) : Multi (fun x => f x - g x) := by
  intro x i; simp only; rw [hf x i, hg x i]; ring

set_option maxHeartbeats 700000 in
theorem Multi.mul (hf : Multi f) (hg : Multi g)
    (hs : ∀ i, Fixed f i ∨ Fixed g i) : Multi (fun x => f x * g x) := by
  intro x i
  simp only
  rcases hs i with h|h
  · rw [h x q, h x 0, h x 1, hg x i]; ring
  · rw [h x q, h x 0, h x 1, hf x i]; ring

set_option maxHeartbeats 700000 in
theorem Multi.rmul (hf : Multi f) (a : ℚ) : Multi (fun x => f x * a) :=
  hf.mul (const_multi a) (fun _ => Or.inr (fun _ _ => rfl))

set_option maxHeartbeats 700000 in
theorem Multi.lmul (hf : Multi f) (a : ℚ) : Multi (fun x => a * f x) :=
  (const_multi a).mul hf (fun _ => Or.inl (fun _ _ => rfl))

set_option maxHeartbeats 700000 in
theorem sum_multi {α : Type*} (s : Finset α) (h : α → Cut → ℚ)
    (hf : ∀ j ∈ s, Multi (h j)) : Multi (fun x => ∑ j ∈ s, h j x) := by
  intro x i
  simp only
  rw [← sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro j hj; rw [hf j hj x i, div_eq_mul_inv]

def span (a n : ℕ) (x : Cut) : ℚ := ∏ i ∈ range n, x (a+i)

set_option maxHeartbeats 700000 in
theorem span_fixed {a n j : ℕ} (hj : j < a ∨ a+n ≤ j) : Fixed (span a n) j := by
  intro x u
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact Function.update_of_ne (by omega : a+i ≠ j) _ _

set_option maxHeartbeats 700000 in
theorem span_multi (a n : ℕ) : Multi (span a n) := by
  induction n with
  | zero => unfold span; simpa using const_multi 1
  | succ n ih =>
    have h : span a (n+1) = fun x => span a n x * x (a+n) := by
      funext x; unfold span; rw [prod_range_succ]
    rw [h]
    apply ih.mul (coord_multi _)
    intro i
    by_cases he : i = a+n
    · exact .inl (span_fixed (by omega))
    · exact .inr (fun _ _ => Function.update_of_ne (Ne.symm he) _ _)

set_option maxHeartbeats 700000 in
@[simp] theorem span_fair (a n : ℕ) : span a n fair = q^n := by
  simp [span, fair]

def prefixMask (i : ℕ) (x : Cut) : ℚ := span 0 i x * (1-x i)
def suffixMask (r i : ℕ) (x : Cut) : ℚ := (1-x (r-1-i)) * span (r-i) i x
def interiorMask (i d : ℕ) (x : Cut) : ℚ :=
  (1-x i) * span (i+1) d x * (1-x (i+d+1))

set_option maxHeartbeats 700000 in
theorem closed_multi (j : ℕ) : Multi (fun x => 1 - x j) :=
  (const_multi 1).sub (coord_multi j)

set_option maxHeartbeats 700000 in
theorem closed_fixed {i j : ℕ} (h : i ≠ j) : Fixed (fun x => 1 - x i) j := by
  intro x u
  simp only [Function.update_of_ne h]

set_option maxHeartbeats 700000 in
theorem prefix_multi (i : ℕ) : Multi (prefixMask i) := by
  apply (span_multi 0 i).mul (closed_multi i)
  intro j
  by_cases he : i = j
  · exact .inl (span_fixed (by omega))
  · exact .inr (closed_fixed he)

set_option maxHeartbeats 700000 in
theorem suffix_multi {r i : ℕ} (hi : i < r) : Multi (suffixMask r i) := by
  apply (closed_multi (r-1-i)).mul (span_multi (r-i) i)
  intro j
  by_cases he : r-1-i = j
  · exact .inr (span_fixed (by omega))
  · exact .inl (closed_fixed he)

set_option maxHeartbeats 700000 in
theorem interior_multi (i d : ℕ) : Multi (interiorMask i d) := by
  have hm : Multi (fun x => (1-x i) * span (i+1) d x) := by
    apply (closed_multi i).mul (span_multi _ _)
    intro j
    by_cases he : i = j
    · exact .inr (span_fixed (by omega))
    · exact .inl (closed_fixed he)
  apply hm.mul (closed_multi _)
  intro j
  by_cases he : i+d+1 = j
  · left
    intro x u
    have h₁ := span_fixed (a:=i+1) (n:=d) (j:=j) (by omega) x u
    simp only [Function.update_of_ne (by omega : i ≠ j), h₁]
  · exact .inr (closed_fixed he)

set_option maxHeartbeats 700000 in
theorem prefix_fair (i : ℕ) : prefixMask i fair = q^(i+1) := by
  rw [prefixMask, span_fair, pow_succ]
  unfold fair q; ring

set_option maxHeartbeats 700000 in
theorem suffix_fair (r i : ℕ) : suffixMask r i fair = q^(i+1) := by
  rw [suffixMask, span_fair, pow_succ]
  unfold fair q; ring

set_option maxHeartbeats 700000 in
theorem interior_fair (i d : ℕ) : interiorMask i d fair = q^(d+2) := by
  rw [interiorMask, span_fair, pow_add]
  unfold fair q; ring

def cap (w : ℕ → ℕ) (r : ℕ) (lam : ℚ) (F G I : ℕ → ℚ) (x : Cut) : ℚ :=
  let W := size w 0 (r+1)
  lam*W + span 0 r x * F W +
  (∑ i ∈ range r, (prefixMask i x * G (size w 0 (i+1)) +
    suffixMask r i x * G (size w (r-i) (i+1)))) +
  (∑ d ∈ range (r-1), ∑ i ∈ range (r-1-d),
    interiorMask i d x * I (size w (i+1) (d+1)))

set_option maxHeartbeats 700000 in
theorem cap_multi (w : ℕ → ℕ) (r : ℕ) (lam : ℚ) (F G I : ℕ → ℚ) :
    Multi (cap w r lam F G I) := by
  unfold cap
  dsimp only
  refine Multi.add (Multi.add (Multi.add (const_multi _) ((span_multi _ _).rmul _)) ?_) ?_
  · apply sum_multi
    intro i hi
    exact ((prefix_multi i).rmul _).add ((suffix_multi (mem_range.mp hi)).rmul _)
  · apply sum_multi
    intro d _
    apply sum_multi
    intro i _
    exact (interior_multi i d).rmul _

set_option maxHeartbeats 700000 in
theorem cap_fair (w : ℕ → ℕ) (r : ℕ) (lam : ℚ) (F G I : ℕ → ℚ) :
    cap w r lam F G I fair = lam * size w 0 (r+1) + q^r * F (size w 0 (r+1)) +
    (∑ i ∈ range r, ends w G r i) + (∑ d ∈ range (r-1), inside w I r d) := by
  simp only [cap, ends, inside, span_fair, prefix_fair, suffix_fair, interior_fair,
    mul_add, mul_sum]

def benchmark (w : ℕ → ℕ) (r : ℕ) (lam : ℚ) (F : ℕ → ℚ) : ℚ :=
  let m := size w 0 (r+1) + r
  lam*m + F m

set_option maxHeartbeats 700000 in
theorem gain_eq (w : ℕ → ℕ) (r : ℕ) (lam : ℚ) (F G I z : ℕ → ℚ) :
    gain w r lam F G I z =
      benchmark w r lam F - (cap w r lam F G I fair - ∑ i ∈ range r, z i) := by
  rw [cap_fair]
  simp only [gain, benchmark, Nat.cast_add]
  ring

variable {α : Type*}

structure Grid (α : Type*) where
  pos : α → ℕ
  lvl : α → ℕ
  left : α → Finset α
  right : α → Finset α

def Grid.lead (a : Grid α) (i : α) (x : Cut) : ℚ :=
  1 - q^(a.pos i) * span 0 (a.lvl i) x -
    2*(∑ j ∈ a.left i, q^(a.pos i - a.pos j) * span (a.lvl j) (a.lvl i - a.lvl j) x)
def Grid.trail (a : Grid α) (i : α) (W r : ℕ) (x : Cut) : ℚ :=
  1 - q^(W+1-a.pos i) * span (a.lvl i) (r-a.lvl i) x -
    2*(∑ j ∈ a.right i, q^(a.pos j - a.pos i) * span (a.lvl i) (a.lvl j - a.lvl i) x)

def Grid.score (a : Grid α) (s : Finset α) (W r : ℕ) (x : Cut) : ℚ :=
  ∑ i ∈ s, 4*(a.lead i x * a.trail i W r x)

set_option maxHeartbeats 700000 in
theorem Grid.lead_multi (a : Grid α) (i : α) : Multi (a.lead i) := by
  unfold lead
  refine ((const_multi _).sub ((span_multi _ _).lmul _)).sub (Multi.lmul ?_ _)
  apply sum_multi
  intro j _
  exact (span_multi _ _).lmul _

set_option maxHeartbeats 700000 in
theorem Grid.trail_multi (a : Grid α) (i : α) (W r : ℕ) :
    Multi (a.trail i W r) := by
  unfold trail
  refine ((const_multi _).sub ((span_multi _ _).lmul _)).sub (Multi.lmul ?_ _)
  apply sum_multi
  intro j _
  exact (span_multi _ _).lmul _

set_option maxHeartbeats 700000 in
theorem Grid.lead_fixed (a : Grid α) (i : α) {k : ℕ} (hk : a.lvl i ≤ k) :
    Fixed (a.lead i) k := by
  intro x u
  unfold lead
  rw [span_fixed (a:=0) (j:=k) (n:=a.lvl i) (by omega) x u]
  congr 2
  apply sum_congr rfl
  intro j _
  rw [span_fixed (a:=a.lvl j) (j:=k) (n:=a.lvl i-a.lvl j) (by omega) x u]

set_option maxHeartbeats 700000 in
theorem Grid.trail_fixed (a : Grid α) (i : α) (W r : ℕ) {k : ℕ} (hk : k < a.lvl i) :
    Fixed (a.trail i W r) k := by
  intro x u
  unfold trail
  rw [span_fixed (a:=a.lvl i) (j:=k) (n:=r-a.lvl i) (.inl hk) x u]
  congr 2
  apply sum_congr rfl
  intro j _
  rw [span_fixed (a:=a.lvl i) (j:=k) (n:=a.lvl j-a.lvl i) (.inl hk) x u]

set_option maxHeartbeats 700000 in
theorem Grid.score_multi (a : Grid α) (s : Finset α) (W r : ℕ) :
    Multi (a.score s W r) := by
  unfold score
  apply sum_multi
  intro i _
  refine Multi.lmul ((a.lead_multi i).mul (a.trail_multi i W r) ?_) _
  intro k
  rcases lt_or_ge k (a.lvl i) with h|h
  · exact .inr (a.trail_fixed i W r h)
  · exact .inl (a.lead_fixed i h)

def Grid.physical (a : Grid α) (i : α) (W r : ℕ) : ℚ :=
  let t := fun j => a.pos j + a.lvl j
  4*((1-q^(t i) - 2*(∑ j ∈ a.left i, q^(t i-t j))) *
    (1-q^(W+1+r-t i) - 2*(∑ j ∈ a.right i, q^(t j-t i))))

structure Ordered (a : Grid α) (s : Finset α) (W r : ℕ) : Prop where
  pos : ∀ i ∈ s, a.pos i ≤ W
  lvl : ∀ i ∈ s, a.lvl i ≤ r
  left : ∀ i ∈ s, ∀ j ∈ a.left i, a.pos j ≤ a.pos i ∧ a.lvl j ≤ a.lvl i
  right : ∀ i ∈ s, ∀ j ∈ a.right i, a.pos i ≤ a.pos j ∧ a.lvl i ≤ a.lvl j

set_option maxHeartbeats 700000 in
theorem score_fair {a : Grid α} {s : Finset α} {W r : ℕ} (h : Ordered a s W r) :
    a.score s W r fair = ∑ i ∈ s, a.physical i W r := by
  unfold Grid.score
  apply sum_congr rfl
  intro i hi
  have hl : (∑ j ∈ a.left i, q^(a.pos i-a.pos j) * q^(a.lvl i-a.lvl j)) =
      ∑ j ∈ a.left i, q^(a.pos i+a.lvl i-(a.pos j+a.lvl j)) := by
    apply sum_congr rfl
    intro j hj
    rw [← pow_add]
    obtain ⟨hp,hq⟩ := h.left i hi j hj
    congr 1; omega
  have hr : (∑ j ∈ a.right i, q^(a.pos j-a.pos i) * q^(a.lvl j-a.lvl i)) =
      ∑ j ∈ a.right i, q^(a.pos j+a.lvl j-(a.pos i+a.lvl i)) := by
    apply sum_congr rfl
    intro j hj
    rw [← pow_add]
    obtain ⟨hp,hq⟩ := h.right i hi j hj
    congr 1; omega
  have he : W+1-a.pos i+(r-a.lvl i) = W+1+r-(a.pos i+a.lvl i) := by
    have := h.pos i hi
    have := h.lvl i hi
    omega
  simp only [Grid.lead, Grid.trail, Grid.physical, span_fair, hl, hr]
  rw [← pow_add, ← pow_add, he]

set_option maxHeartbeats 700000 in
theorem strict_of_corners {w : ℕ → ℕ} {r : ℕ} {lam : ℚ} {F G I : ℕ → ℚ}
    {H : ℚ} {a : Grid α} {s : Finset α}
    (hw : ∀ i, 1 ≤ w i) (hr : 1 ≤ r) (env : Envelope lam F G I)
    (ho : Ordered a s (size w 0 (r+1)) r)
    (hH : H ≤ (∑ i ∈ s, a.physical i (size w 0 (r+1)) r) -
      ∑ i ∈ range r, charge w r i)
    (hc : ∀ x, Corner r x →
      a.score s (size w 0 (r+1)) r x ≤ cap w r lam F G I x) :
    H < benchmark w r lam F := by
  have h := compare (a.score_multi s (size w 0 (r+1)) r) (cap_multi w r lam F G I) hc
  rw [score_fair ho] at h
  have hd := profile_gain_positive hw hr env
  rw [gain_eq] at hd
  linarith only [h, hd, hH]

end RCGapCuts
end

/- RCGapBridge -/
section
namespace RCGapCuts
open Finset RCGapGlobal RCEnergy RCPenalty
open scoped Classical
noncomputable section
variable {n r W : ℕ} {z : Sign n} {i j : Fin n}
variable {w : ℕ → ℕ} {lam : ℚ} {F G I : ℕ → ℚ}

def grid (z : Sign n) : Grid (Fin n) where
  pos i := ((Iio i).filter fun j => ¬Defect z j).card
  lvl i := ((Iio i).filter (Defect z)).card
  left i := univ.filter fun j => j < i ∧ ¬Defect z j ∧ z j i ≠ pureSign z i
  right i := univ.filter fun j => i < j ∧ ¬Defect z j ∧ z i j ≠ -pureSign z i

set_option maxHeartbeats 800000 in
theorem grid_decompose (z : Sign n) (i : Fin n) :
    (grid z).pos i + (grid z).lvl i = i.val := by
  rw [Nat.add_comm]
  exact (card_filter_add_card_filter_not (s:=Iio i) (Defect z)).trans (Fin.card_Iio i)

set_option maxHeartbeats 800000 in
theorem grid_mono (z : Sign n) (hi : i < j) :
    (grid z).pos i ≤ (grid z).pos j ∧ (grid z).lvl i ≤ (grid z).lvl j := by
  constructor <;> apply card_le_card <;> intro k hk <;>
    simp only [mem_filter, mem_Iio] at hk ⊢ <;> exact ⟨lt_trans hk.1 hi,hk.2⟩

set_option maxHeartbeats 800000 in
theorem pure_not_defect (hi : i ∈ pures z) : ¬Defect z i := by
  have ht := (mem_filter.mp hi).2
  rintro (hd|hd)
  all_goals
    rcases ht with ⟨a,b,ha,hb,hl,hr⟩|⟨a,b,ha,hb,hl,hr⟩
  all_goals
    obtain ⟨c,d,hc,he,h₁,h₂⟩ := hd
    have e₁ : a = c := by omega
    have e₂ : b = d := by omega
    subst c d
    linarith

set_option maxHeartbeats 800000 in
theorem grid_ordered (hc : (defects z).card = r) (hn : n = W+2+r) :
    Ordered (grid z) (pures z) W r := by
  constructor
  · intro i hi
    let j : Fin n := ⟨n-1, by omega⟩
    have hj : j.val = n-1 := rfl
    have hij : i < j := by
      rcases (mem_filter.mp hi).2 with ⟨a,b,_,h,_⟩|⟨a,b,_,h,_⟩ <;> omega
    have hlt : (grid z).pos i < (grid z).pos j := by
      have hsub : ((Iio i).filter fun k => ¬Defect z k) ⊆
          ((Iio j).filter fun k => ¬Defect z k) := by
        intro k hk
        simp only [mem_filter, mem_Iio] at hk ⊢
        exact ⟨lt_trans hk.1 hij,hk.2⟩
      apply card_lt_card
      rw [ssubset_iff_of_subset hsub]
      exact ⟨i, mem_filter.mpr ⟨mem_Iio.mpr hij, pure_not_defect hi⟩, by simp⟩
    have hj' : (grid z).lvl j = r := by
      have h : (Iio j).filter (Defect z) = defects z := by
        ext k
        simp only [defects, mem_filter, mem_univ, true_and, mem_Iio]
        refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
        rcases h with ⟨a,b,_,h,_⟩|⟨a,b,_,h,_⟩ <;> omega
      exact (congrArg Finset.card h).trans hc
    have hh := grid_decompose z j
    omega
  · intro i _
    rw [← hc]
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩
  · intro i _ j hj
    exact grid_mono z (mem_filter.mp hj).2.1
  · intro i _ j hj
    exact grid_mono z (mem_filter.mp hj).2.1

set_option maxHeartbeats 800000 in
theorem left_mass (i : Fin n) :
    (∑ j : Fin n, if j < i then q^(i.val-j.val-1) else 0) = 2*(1-q^i.val) := by
  change (∑ j : Fin n, if j.val < i.val then q^(i.val-j.val-1) else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val then q^(i.val-j-1) else 0),
      ← sum_filter]
  have h : (range n).filter (· < i.val) = range i.val := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [h]
  have e : (∑ j ∈ range i.val, q^(i.val-j-1)) =
      ∑ j ∈ range i.val, q^j := by
    rw [← sum_range_reflect (fun j => q^j) i.val]
    apply sum_congr rfl
    intro j _
    rw [show i.val-j-1 = i.val-1-j by omega]
  have g := geo i.val
  simp only [pow_succ, ← sum_mul] at g
  rw [e]
  unfold q at *
  linarith only [g]

set_option maxHeartbeats 800000 in
theorem right_mass (i : Fin n) :
    (∑ j : Fin n, if i < j then q^(j.val-i.val-1) else 0) = 2*(1-q^(n-1-i.val)) := by
  have h := left_mass i.rev
  rw [← Equiv.sum_comp (Fin.revPerm (n:=n))
    (fun j => if j < i.rev then q^(i.rev.val-j.val-1) else 0)] at h
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev, Fin.val_rev] at h
  have he : ∀ j : Fin n, n-(i.val+1) - (n-(j.val+1)) - 1 = j.val-i.val-1 :=
    fun j => by omega
  simp only [he] at h
  simpa only [show n-(i.val+1)=n-1-i.val by omega] using h

set_option maxHeartbeats 800000 in
theorem minus_step {u v : ℕ} (h : v < u) :
    q^(u-v) = q^(u-v-1)/2 := by
  rw [show u-v = u-v-1+1 by omega]
  rw [Nat.add_sub_cancel, pow_succ]
  unfold q
  ring

set_option maxHeartbeats 800000 in
theorem left_grid (hz : IsSign z) (i : Fin n) :
    pureSign z i * pcanon z i (pureSign z i) =
      2*(1-q^i.val) - 4*(∑ j ∈ (grid z).left i, q^(i.val-j.val)) := by
  rw [← left_mass]
  simp only [pcanon, P, grid, zero_mul, zero_add, sum_filter, mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hij : j < i
  · rw [minus_step (show j.val < i.val from hij)]
    by_cases hd : Defect z j <;>
      rcases hz j i hij with he|he <;> rcases sign_cases z i with hs|hs <;>
      norm_num [hij, hd, he, hs, q] <;> ring
  · simp [hij]

set_option maxHeartbeats 800000 in
theorem right_grid (hz : IsSign z) (i : Fin n) :
    pureSign z i * qcanon z i (pureSign z i) =
      2*(1-q^(n-1-i.val)) - 4*(∑ j ∈ (grid z).right i, q^(j.val-i.val)) := by
  rw [← right_mass]
  simp only [qcanon, Q, grid, zero_mul, zero_sub, mul_neg, sum_filter, mul_sum,
    ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [minus_step (show i.val < j.val from hij)]
    by_cases hd : Defect z j <;>
      rcases hz i j hij with he|he <;> rcases sign_cases z i with hs|hs <;>
      norm_num [hij, hd, he, hs, q] <;> ring
  · simp [hij]

set_option maxHeartbeats 800000 in
theorem pure_eq_physical (hz : IsSign z) (hn : n = W+2+r) (i : Fin n) :
    pureScore z i = (grid z).physical i W r := by
  have h := congrArg₂ (· * ·) (left_grid hz i) (right_grid hz i)
  have hs := sign_cases z i
  unfold pureScore
  simp only [Grid.physical, grid_decompose, show W+1+r = n-1 by omega]
  rcases hs with hs|hs <;> rw [hs] at h ⊢ <;> linarith only [h]

def leftBound (w : ℕ → ℕ) (r i : ℕ) : ℚ :=
  psi (w i) (decide (i = 0)) +
    if r = 2 ∧ i = 1 then bonus (w 1) (w 0) else 0
def rightBound (w : ℕ → ℕ) (r i : ℕ) : ℚ :=
  psi (w (i+1)) (decide (i+1 = r)) +
    if r = 2 ∧ i = 0 then bonus (w 1) (w 2) else 0

set_option maxHeartbeats 800000 in
theorem charge_le (w : ℕ → ℕ) (r i : ℕ) (X Y : ℚ)
    (hx : leftBound w r i ≤ X) (hy : rightBound w r i ≤ Y) :
    charge w r i ≤ RCPenalty.penalty X Y := by
  have hp : 0 ≤ leftBound w r i := by
    unfold leftBound
    apply add_nonneg (psi_nonneg _ _)
    unfold bonus; split <;> norm_num
    split <;> norm_num
  have hq : 0 ≤ rightBound w r i := by
    unfold rightBound
    apply add_nonneg (psi_nonneg _ _)
    unfold bonus; split <;> norm_num
    split <;> norm_num
  have he : charge w r i = RCPenalty.penalty (leftBound w r i) (rightBound w r i) := by
    change RCGapGlobal.penalty (leftBound w r i) (rightBound w r i) = _
    unfold RCGapGlobal.penalty RCPenalty.penalty RCPenalty.γ
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 4/7)]
  rw [he]
  exact RCPenalty.penalty_mono hp hq hx hy

structure BlockBounds (z : Sign n) (r : ℕ) (w : ℕ → ℕ) (dd : ℕ → Fin n) : Prop where
  bij : Set.BijOn dd (↑(range r)) (↑(defects z))
  pos : ∀ i, 1 ≤ w i
  length : n = size w 0 (r+1) + 2 + r
  left : ∀ i, i < r → leftBound w r i ≤ X z (dd i)
  right : ∀ i, i < r → rightBound w r i ≤ Y z (dd i)

variable {dd : ℕ → Fin n}

set_option maxHeartbeats 800000 in
theorem actual_loss (hz : Maximal (1/2) 0 0 z) (hb : BlockBounds z r w dd) :
    H (1/2) 0 0 z ≤ (∑ i ∈ pures z, (grid z).physical i (size w 0 (r+1)) r) -
      ∑ i ∈ range r, charge w r i := by
  have h := top_charge hz
  have he : (∑ i ∈ range r, RCPenalty.penalty (X z (dd i)) (Y z (dd i))) =
      ∑ j ∈ defects z, RCPenalty.penalty (X z j) (Y z j) :=
    sum_nbij dd (fun i hi => hb.bij.mapsTo hi) hb.bij.injOn hb.bij.surjOn
      (fun _ _ => rfl)
  rw [← he] at h
  apply h.trans
  refine sub_le_sub ?_ ?_
  · exact le_of_eq (sum_congr rfl (fun i _ => pure_eq_physical hz.1 hb.length i))
  · apply sum_le_sum
    intro i hi
    exact charge_le w r i _ _ (hb.left i (mem_range.mp hi)) (hb.right i (mem_range.mp hi))

set_option maxHeartbeats 800000 in
theorem strict_tournament (hz : Maximal (1/2) 0 0 z) (hr : 1 ≤ r)
    (hb : BlockBounds z r w dd) (env : Envelope lam F G I)
    (hc : ∀ x, Corner r x →
      (grid z).score (pures z) (size w 0 (r+1)) r x ≤ cap w r lam F G I x) :
    H (1/2) 0 0 z < benchmark w r lam F := by
  have hc' : (defects z).card = r := by simpa using hb.bij.finsetCard_eq.symm
  exact strict_of_corners hb.pos hr env (grid_ordered hc' hb.length)
    (actual_loss hz hb) hc

set_option maxHeartbeats 800000 in
theorem no_positive_defect_count (hz : Maximal (1/2) 0 0 z)
    (hb : BlockBounds z r w dd) (env : Envelope lam F G I)
    (hc : ∀ x, Corner r x →
      (grid z).score (pures z) (size w 0 (r+1)) r x ≤ cap w r lam F G I x)
    (ha : ∃ y : Sign n, IsSign y ∧ benchmark w r lam F ≤ H (1/2) 0 0 y) :
    r = 0 := by
  obtain ⟨y,hy,he⟩ := ha
  by_contra h
  exact (not_lt_of_ge (he.trans (hz.2 y hy)))
    (strict_tournament hz (by omega) hb env hc)

end

end RCGapCuts
end

/- RCBlocks -/
section
namespace RCPenalty
open RCEnergy Finset
open RCSymmetry (rev rev_twice)
open RCGapGlobal (q psi bonus size)
open RCGapCuts (leftBound rightBound BlockBounds)
open scoped Classical
noncomputable section

variable {n r i : ℕ} {z : Sign n} {dd : ℕ → Fin n} {w : ℕ → ℕ}

structure Blocks (z : Sign n) (r : ℕ) (dd : ℕ → Fin n) (w : ℕ → ℕ) : Prop where
  pos : ∀ i, 1 ≤ w i
  bij : Set.BijOn dd (↑(range r)) (↑(defects z))
  mono : StrictMonoOn dd (↑(range r))
  first : (dd 0).val = w 0 + 1
  step : ∀ i, i+1 < r → (dd (i+1)).val = (dd i).val + w (i+1) + 1
  last : n = (dd (r-1)).val + w r + 2

set_option maxHeartbeats 600000 in
theorem defect_interior (hz : Maximal (1/2) 0 0 z) {j : Fin n}
    (hj : Defect z j) : 2 ≤ j.val ∧ j.val + 3 ≤ n := by
  have l : j.val ≠ 1 := fun he => no_first_defect top_admissible hz he hj
  have h : j.val + 2 ≠ n := fun he => no_last_defect top_admissible hz he hj
  rcases hj with ⟨a,b,ha,hb,_⟩|⟨a,b,ha,hb,_⟩ <;> omega

set_option maxHeartbeats 600000 in
theorem blocks_exist (hz : Maximal (1/2) 0 0 z) (hd : (defects z).Nonempty) :
    ∃ (r : ℕ) (dd : ℕ → Fin n) (w : ℕ → ℕ), 0 < r ∧ Blocks z r dd w := by
  let r := (defects z).card
  have hr : 0 < r := card_pos.mpr hd
  let f : Fin r ↪o Fin n := (defects z).orderEmbOfFin rfl
  let dd := fun i : ℕ => if h : i < r then f ⟨i,h⟩ else f ⟨0,hr⟩
  have hdv : ∀ i (hi : i < r), dd i = f ⟨i,hi⟩ := by
    intro i hi; simp [dd,hi]
  have hmono : StrictMonoOn dd (↑(range r)) := by
    intro i hi j hj hij
    rw [hdv i (mem_range.mp hi),hdv j (mem_range.mp hj)]
    exact f.strictMono hij
  have hbij : Set.BijOn dd (↑(range r)) (↑(defects z)) := by
    refine ⟨?_,hmono.injOn,?_⟩
    · intro i hi
      rw [hdv i (mem_range.mp hi)]
      exact orderEmbOfFin_mem _ _ _
    · intro j hj
      rw [← range_orderEmbOfFin (defects z) rfl] at hj
      obtain ⟨a,rfl⟩ := hj
      exact ⟨a.val,mem_range.mpr a.isLt,hdv a.val a.isLt⟩
  have hdd : ∀ i, i < r → Defect z (dd i) :=
    fun i hi => (mem_filter.mp (hbij.mapsTo (mem_range.mpr hi))).2
  have hi₀ := defect_interior hz (hdd 0 hr)
  have hi₁ := defect_interior hz (hdd (r-1) (by omega))
  have hsep : ∀ i, i+1 < r → (dd i).val+2 ≤ (dd (i+1)).val := by
    intro i hi
    have hlt := hmono (a:=i) (b:=i+1) (mem_range.mpr (by omega)) (mem_range.mpr hi) (by omega)
    have hn : (dd (i+1)).val ≠ (dd i).val+1 :=
      fun e => no_adjacent_defects top_admissible hz e ⟨hdd i (by omega),hdd _ hi⟩
    omega
  let w := fun i : ℕ =>
    if i = 0 then (dd 0).val-1
    else if i < r then (dd i).val-(dd (i-1)).val-1
    else if i = r then n-(dd (r-1)).val-2 else 1
  refine ⟨r,dd,w,hr,?_,hbij,hmono,?_,?_,?_⟩
  · intro i
    unfold w
    split
    · omega
    next h0 =>
      split
      next hi =>
        have hh := hsep (i-1) (by omega)
        rw [show i-1+1=i by omega] at hh
        omega
      next => split <;> omega
  · simp [w]; omega
  · intro i hi
    have h := hsep i hi
    simp [w,hi]; omega
  · simp [w,show r ≠ 0 by omega]; omega

namespace Blocks

set_option maxHeartbeats 600000 in
theorem is_defect (hb : Blocks z r dd w) (hi : i < r) : Defect z (dd i) :=
  (mem_filter.mp (hb.bij.mapsTo (mem_range.mpr hi))).2

set_option maxHeartbeats 600000 in
theorem mono' (hb : Blocks z r dd w) {i k : ℕ} (hk : k < r) (hik : i ≤ k) :
    dd i ≤ dd k := hb.mono.monotoneOn (mem_range.mpr (by omega)) (mem_range.mpr hk) hik

set_option maxHeartbeats 600000 in
theorem coord (hb : Blocks z r dd w) (hi : i < r) :
    (dd i).val = size w 0 (i+1) + i + 1 := by
  induction i with
  | zero => simpa using hb.first
  | succ i ih =>
    have h := ih (by omega)
    rw [hb.step i hi]
    unfold size at *
    rw [sum_range_succ (fun j => w (0+j)) (i+1),zero_add]
    omega

set_option maxHeartbeats 600000 in
theorem length (hb : Blocks z r dd w) (hr : 1 ≤ r) : n = size w 0 (r+1) + 2 + r := by
  have h := hb.coord (i:=r-1) (by omega)
  rw [show r-1+1=r by omega] at h
  have h' := hb.last
  unfold size at *
  rw [sum_range_succ,zero_add]
  omega

set_option maxHeartbeats 600000 in
theorem reflected (hb : Blocks z r dd w) (hr : 1 ≤ r) :
    Blocks (rev z) r (fun i => (dd (r-1-i)).rev) (fun i => w (r-i)) := by
  have hmono : StrictMonoOn (fun i => (dd (r-1-i)).rev) (↑(range r)) := by
    intro i hi j hj hij
    have hj' := mem_range.mp hj
    exact Fin.rev_lt_rev.mpr (hb.mono (mem_range.mpr (by omega))
      (mem_range.mpr (by omega)) (by omega))
  refine ⟨fun _ => hb.pos _, ?_,hmono,?_,?_,?_⟩
  · refine ⟨?_,hmono.injOn,?_⟩
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,rev_defect (hb.is_defect (by omega))⟩
    · intro a ha
      have hda := (rev_defect_iff z a).mp (mem_filter.mp ha).2
      obtain ⟨i,hi,he⟩ := hb.bij.surjOn (mem_filter.mpr ⟨mem_univ _,hda⟩)
      have hi' := mem_range.mp hi
      refine ⟨r-1-i,mem_range.mpr (by omega),?_⟩
      simp only [show r-1-(r-1-i)=i by omega, he, Fin.rev_rev]
  · have h := hb.last
    simp only [Fin.val_rev,Nat.sub_zero]
    omega
  · intro i hi
    have h := hb.step (r-1-(i+1)) (by omega)
    rw [show r-1-(i+1)+1=r-1-i by omega] at h
    simp only [Fin.val_rev,show r-(i+1)=r-1-i by omega]
    omega
  · have h := hb.first
    simp only [Nat.sub_self,Fin.val_rev]
    have hf := (dd 0).isLt
    omega

set_option maxHeartbeats 600000 in
private theorem pure_of (hz : IsSign z) {a : Fin n}
    (h₀ : 0 < a.val) (h₁ : a.val + 1 < n) (hd : ¬ Defect z a) : a ∈ pures z := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases type_cases hz a with (h|h|h|h|h)
  · unfold Terminal at h; omega
  · exact .inl h
  · exact .inr h
  · exact (hd (.inl h)).elim
  · exact (hd (.inr h)).elim

set_option maxHeartbeats 600000 in
theorem pure_before (hb : Blocks z r dd w) (hz : IsSign z) (_hr : 0 < r)
    {a : Fin n} (h₀ : 0 < a.val) (h₁ : a < dd 0) : a ∈ pures z := by
  apply pure_of hz h₀ (by omega)
  intro hd
  obtain ⟨k,hk,he⟩ := hb.bij.surjOn (mem_filter.mpr ⟨mem_univ _,hd⟩)
  have hm := hb.mono' (mem_range.mp hk) (Nat.zero_le _)
  omega

set_option maxHeartbeats 600000 in
theorem pure_between (hb : Blocks z r dd w) (hz : IsSign z)
    (hi : i+1 < r) {a : Fin n} (h₀ : dd i < a) (h₁ : a < dd (i+1)) : a ∈ pures z := by
  apply pure_of hz (by omega) (by omega)
  intro hd
  obtain ⟨k,hk,he⟩ := hb.bij.surjOn (mem_filter.mpr ⟨mem_univ _,hd⟩)
  by_cases h : k ≤ i
  · have hm := hb.mono' (by omega) h
    omega
  · have hm := hb.mono' (i:=i+1) (mem_range.mp hk) (by omega)
    omega

set_option maxHeartbeats 600000 in
theorem gap0 (hb : Blocks z r dd w) (hz : IsSign z) (hr : 0 < r) :
    LeftGap z (dd 0) (w 0) true 0 := by
  have h := hb.first
  refine ⟨hb.pos _, by omega, ?_, fun _ => ⟨h,rfl⟩, by simp, by omega⟩
  intro k hk
  apply hb.pure_before hz hr
  · simp only [back]; omega
  · simp only [back,Fin.lt_def]; omega

set_option maxHeartbeats 600000 in
theorem gap (hb : Blocks z r dd w) (hz : Maximal (1/2) 0 0 z) (hi : i+1 < r) :
    LeftGap z (dd (i+1)) (w (i+1)) false (if r=2 ∧ i=0 then w 0 else 0) := by
  have h := hb.step i hi
  have hd := hb.is_defect (i:=i) (by omega)
  have hb₀ := defect_interior hz hd
  refine ⟨hb.pos _, by omega, ?_, by simp, ?_, ?_⟩
  · intro k hk
    apply hb.pure_between hz.1 hi <;> simp only [Fin.lt_def,back] <;> omega
  · intro _
    have he : back (dd (i+1)) (w (i+1)) = dd i := by
      apply Fin.ext; simp only [back]; omega
    rw [he]
    refine ⟨by omega, hd, ?_⟩
    have hn : (dd i).val = (back (dd (i+1)) (w (i+1)+1)).val + 1 := by
      simp only [back]; omega
    exact pure_of hz.1 (by omega) (by omega) (fun h' =>
      no_adjacent_defects top_admissible hz hn ⟨h',hd⟩)
  · intro hw he
    split at he
    next hs =>
      obtain ⟨_,rfl⟩ := hs
      have h₀ := hb.first
      refine ⟨by omega,?_,?_⟩
      all_goals
        apply hb.pure_before hz.1 (by omega) <;> simp only [Fin.lt_def,back] <;> omega
    next => omega

set_option maxHeartbeats 600000 in
theorem X_bound (hb : Blocks z r dd w) (hz : Maximal (1/2) 0 0 z) (hi : i < r) :
    leftBound w r i ≤ X z (dd i) := by
  cases i with
  | zero =>
    have hh := (hb.gap0 hz.1 hi).bound hz.1
    simpa [leftBound,bonus] using hh
  | succ i =>
    have hh := (hb.gap hz hi).bound hz.1
    by_cases hs : r=2 ∧ i=0
    · obtain ⟨rfl,rfl⟩ := hs
      simpa [leftBound] using hh
    · simp [leftBound,hs,bonus] at hh ⊢
      exact hh

set_option maxHeartbeats 600000 in
theorem Y_bound (hb : Blocks z r dd w) (hz : Maximal (1/2) 0 0 z) (hi : i < r) :
    rightBound w r i ≤ Y z (dd i) := by
  have hh := (hb.reflected (by omega)).X_bound (rev_max hz) (i:=r-1-i) (by omega)
  rw [show r-1-(r-1-i)=i by omega,rev_X] at hh
  have eq : (r-1-i = 0) ↔ (i+1 = r) := by omega
  have hs : (r=2 ∧ r-1-i = 1) ↔ (r=2 ∧ i=0) := by omega
  simp only [leftBound, show r-(r-1-i)=i+1 by omega, eq, hs, Nat.sub_zero] at hh
  unfold rightBound
  by_cases ht : r=2 ∧ i=0
  · obtain ⟨rfl,rfl⟩ := ht; exact hh
  · rw [if_neg ht] at hh ⊢
    exact hh

set_option maxHeartbeats 600000 in
theorem toBounds (hb : Blocks z r dd w) (hz : Maximal (1/2) 0 0 z) (hr : 1 ≤ r) :
    BlockBounds z r w dd :=
  ⟨hb.bij, hb.pos, hb.length hr, fun _ => hb.X_bound hz, fun _ => hb.Y_bound hz⟩

end Blocks

set_option maxHeartbeats 600000 in
theorem bounds_exist (hz : Maximal (1/2) 0 0 z) (hd : (defects z).Nonempty) :
    ∃ (r : ℕ) (dd : ℕ → Fin n) (w : ℕ → ℕ), 0 < r ∧ BlockBounds z r w dd := by
  obtain ⟨r,dd,w,hr,hb⟩ := blocks_exist hz hd
  exact ⟨r,dd,w,hr,hb.toBounds hz hr⟩

end
end RCPenalty
end

/- RCSegmentPartition -/
section
namespace RCGapCuts
open Finset RCGapGlobal

set_option maxHeartbeats 800000 in
theorem span_succ (a n : ℕ) (x : Cut) :
    span a (n+1) x = span a n x * x (a+n) := by
  unfold span; rw [prod_range_succ]

set_option maxHeartbeats 800000 in
theorem open_right (a n k : ℕ) (hk : k ≤ n) (x : Cut) :
    span a n x + (∑ d ∈ range n, if k ≤ d then
      span a d x * (1-x (a+d)) else 0) = span a k x := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    by_cases hl : k ≤ n
    · rw [sum_range_succ, if_pos hl, span_succ]
      linarith only [ih hl]
    · rw [sum_eq_zero (fun i hi => if_neg (by have := mem_range.mp hi; omega)), add_zero]
      rw [show k = n+1 by omega]

set_option maxHeartbeats 800000 in
theorem open_left (k : ℕ) (x : Cut) :
    span 0 k x + (∑ i ∈ range k, (1-x i)*span (i+1) (k-1-i) x) = 1 := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    have hs : (∑ i ∈ range k, (1-x i)*span (i+1) (k+1-1-i) x) =
        (∑ i ∈ range k, (1-x i)*span (i+1) (k-1-i) x)*x k := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show k+1-1-i = k-1-i+1 by omega, span_succ,
        show i+1+(k-1-i) = k by omega]
      ring
    rw [sum_range_succ, hs, span_succ, Nat.zero_add,
      show k+1-1-k = 0 by omega, show span (k+1) 0 x = 1 by simp [span]]
    linarith only [congrArg (fun a : ℚ => a*x k) ih]

set_option maxHeartbeats 800000 in
theorem range_ite {m n : ℕ} (h : n ≤ m) (f : ℕ → ℚ) :
    (∑ i ∈ range m, if i < n then f i else 0) = ∑ i ∈ range n, f i := by
  rw [← sum_filter, show (range m).filter (· < n) = range n from
    by ext i; simp only [mem_filter, mem_range]; omega]

set_option maxHeartbeats 800000 in
theorem triangle (r : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ d ∈ range (r-1), ∑ i ∈ range (r-1-d), f i d) =
      ∑ i ∈ range r, ∑ d ∈ range (r-1-i), f i d := by
  calc
    _ = ∑ d ∈ range (r-1), ∑ i ∈ range r,
        if i < r-1-d then f i d else 0 := by
      apply sum_congr rfl
      intro d _
      exact (range_ite (by omega) (fun i => f i d)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← range_ite (show r-1-i ≤ r-1 by omega) (fun d => f i d)]
      apply sum_congr rfl
      intro d _
      simp only [show i < r-1-d ↔ d < r-1-i by omega]

def includes (k a n : ℕ) : ℚ := if a ≤ k ∧ k < a+n then 1 else 0
def segments (r : ℕ) (x : Cut) (f : ℕ → ℕ → ℚ) : ℚ :=
  span 0 r x * f 0 (r+1) +
  (∑ i ∈ range r, (prefixMask i x * f 0 (i+1) +
    suffixMask r i x * f (r-i) (i+1))) +
  (∑ d ∈ range (r-1), ∑ i ∈ range (r-1-d), interiorMask i d x * f (i+1) (d+1))

set_option maxHeartbeats 800000 in
theorem after_left_cut (r i k : ℕ) (hi : i < r) (hk : k ≤ r) (x : Cut) :
    suffixMask r (r-1-i) x * includes k (r-(r-1-i)) (r-1-i+1) +
    (∑ d ∈ range (r-1-i), interiorMask i d x * includes k (i+1) (d+1)) =
    if i < k then (1-x i)*span (i+1) (k-1-i) x else 0 := by
  rw [suffixMask, show r-(r-1-i) = i+1 by omega,
    show r-1-(r-1-i) = i by omega]
  by_cases h : i < k
  · rw [if_pos h, includes, if_pos (by omega), mul_one]
    have hs : (∑ d ∈ range (r-1-i), interiorMask i d x * includes k (i+1) (d+1)) =
        (1-x i) * (∑ d ∈ range (r-1-i), if k-1-i ≤ d then
          span (i+1) d x * (1-x (i+1+d)) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      unfold interiorMask includes
      rw [show i+d+1 = i+1+d by omega]
      split <;> split <;> first | omega | ring
    rw [hs, ← mul_add, open_right _ _ _ (by omega)]
  · rw [if_neg h, includes, if_neg (by omega), mul_zero, zero_add]
    apply sum_eq_zero
    intro d _
    rw [includes, if_neg (by omega), mul_zero]

set_option maxHeartbeats 800000 in
theorem partition (r k : ℕ) (hk : k ≤ r) (x : Cut) :
    segments r x (includes k) = 1 := by
  unfold segments
  rw [sum_add_distrib, triangle r (fun i d => interiorMask i d x * includes k (i+1) (d+1)),
    ← sum_range_reflect (fun i => suffixMask r i x * includes k (r-i) (i+1)) r]
  have hs : span 0 r x * includes k 0 (r+1) +
      (∑ i ∈ range r, prefixMask i x * includes k 0 (i+1)) = span 0 k x := by
    rw [includes, if_pos (by omega), mul_one, ← open_right 0 r k hk x]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold prefixMask includes
    rw [Nat.zero_add i]
    split <;> split <;> first | omega | ring
  have ht := open_left k x
  rw [← range_ite hk (fun i => (1-x i)*span (i+1) (k-1-i) x)] at ht
  rw [← add_assoc, hs, add_assoc, ← sum_add_distrib]
  have hu : (∑ i ∈ range r, (suffixMask r (r-1-i) x * includes k (r-(r-1-i)) (r-1-i+1) +
      ∑ d ∈ range (r-1-i), interiorMask i d x * includes k (i+1) (d+1))) =
      ∑ i ∈ range r, if i < k then (1-x i)*span (i+1) (k-1-i) x else 0 :=
    sum_congr rfl (fun i hi => after_left_cut r i k (mem_range.mp hi) hk x)
  rw [hu, ht]

variable {α : Type*}

set_option maxHeartbeats 800000 in
theorem segments_add (r : ℕ) (x : Cut) (f g : ℕ → ℕ → ℚ) :
    segments r x (fun a n => f a n + g a n) = segments r x f + segments r x g := by
  simp only [segments, mul_add, sum_add_distrib]; ring

set_option maxHeartbeats 800000 in
theorem segments_scale (r : ℕ) (x : Cut) (f : ℕ → ℕ → ℚ) (u : ℚ) :
    segments r x (fun a n => f a n * u) = segments r x f * u := by
  simp only [segments, add_mul, sum_mul, mul_assoc]

set_option maxHeartbeats 800000 in
theorem sum_partition (r : ℕ) (x : Cut) (s : Finset α) (lvl : α → ℕ) (v : α → ℚ)
    (hl : ∀ i ∈ s, lvl i ≤ r) :
    segments r x (fun a n => ∑ i ∈ s, includes (lvl i) a n * v i) = ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [segments]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [segments_add _ _ (fun a n => includes (lvl i) a n * v i)
      (fun a n => ∑ j ∈ s, includes (lvl j) a n * v j),
      segments_scale r x (includes (lvl i)) (v i),
      partition _ _ (hl i (by simp)) x, one_mul,
      ih (fun j hj => hl j (by simp [hj]))]

def Grid.subset (a : Grid α) (s : Finset α) (b n : ℕ) :=
  s.filter fun i => b ≤ a.lvl i ∧ a.lvl i < b+n
def Grid.excess (a : Grid α) (s : Finset α) (W r : ℕ) (lam : ℚ)
    (x : Cut) (b n : ℕ) : ℚ :=
  a.score (a.subset s b n) W r x - lam*(a.subset s b n).card

set_option maxHeartbeats 800000 in
theorem split_score (a : Grid α) (s : Finset α) (W r : ℕ) (lam : ℚ) (x : Cut)
    (hl : ∀ i ∈ s, a.lvl i ≤ r) :
    segments r x (a.excess s W r lam x) = a.score s W r x - lam*s.card := by
  let v := fun i => 4*(a.lead i x * a.trail i W r x) - lam
  have hv : ∀ t : Finset α, a.score t W r x - lam*t.card = ∑ i ∈ t, v i := by
    intro t
    simp only [v, sum_sub_distrib, sum_const, nsmul_eq_mul, Grid.score]
    rw [mul_comm lam]
  have he : a.excess s W r lam x =
      fun b n => ∑ i ∈ s, includes (a.lvl i) b n * v i := by
    funext b n
    rw [Grid.excess, hv, Grid.subset, sum_filter]
    apply sum_congr rfl
    intro i _
    unfold includes
    split <;> simp
  rw [he, sum_partition _ _ _ _ _ hl, hv]

set_option maxHeartbeats 800000 in
theorem span_nn {x : Cut} {r : ℕ} (hx : Corner r x) {a n : ℕ} (h : a+n ≤ r) :
    0 ≤ span a n x := by
  apply prod_nonneg
  intro i hi
  have := mem_range.mp hi
  rcases hx (a+i) (by omega) with h|h <;> norm_num [h]

set_option maxHeartbeats 800000 in
theorem drop_nn {x : Cut} {r : ℕ} (hx : Corner r x) {i : ℕ} (h : i < r) :
    0 ≤ 1 - x i := by
  rcases hx i h with hh|hh <;> rw [hh] <;> norm_num

set_option maxHeartbeats 800000 in
theorem mask_bound {m a b : ℚ} (hm : 0 ≤ m) (h : m ≠ 0 → a ≤ b) :
    m*a ≤ m*b := by
  by_cases hz : m = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (h hz) hm

structure SegmentCap (w : ℕ → ℕ) (r : ℕ) (F G I : ℕ → ℚ) (x : Cut)
    (f : ℕ → ℕ → ℚ) : Prop where
  full : span 0 r x ≠ 0 → f 0 (r+1) ≤ F (size w 0 (r+1))
  start : ∀ i, i < r → prefixMask i x ≠ 0 → f 0 (i+1) ≤ G (size w 0 (i+1))
  finish : ∀ i, i < r → suffixMask r i x ≠ 0 →
    f (r-i) (i+1) ≤ G (size w (r-i) (i+1))
  internal : ∀ d, d < r-1 → ∀ i, i < r-1-d → interiorMask i d x ≠ 0 →
    f (i+1) (d+1) ≤ I (size w (i+1) (d+1))

set_option maxHeartbeats 800000 in
theorem score_le_cap {w : ℕ → ℕ} {r : ℕ} {F G I : ℕ → ℚ} {x : Cut}
    {a : Grid α} {s : Finset α} {lam : ℚ}
    (hx : Corner r x) (hl : ∀ i ∈ s, a.lvl i ≤ r) (ht : s.card = size w 0 (r+1))
    (hs : SegmentCap w r F G I x (a.excess s (size w 0 (r+1)) r lam x)) :
    a.score s (size w 0 (r+1)) r x ≤ cap w r lam F G I x := by
  have h := split_score a s (size w 0 (r+1)) r lam x hl
  rw [ht] at h
  rw [show a.score s (size w 0 (r+1)) r x = lam * size w 0 (r+1) +
        segments r x (a.excess s (size w 0 (r+1)) r lam x) by linarith only [h]]
  unfold cap segments
  dsimp only
  rw [← add_assoc, ← add_assoc]
  refine add_le_add (add_le_add (add_le_add le_rfl
    (mask_bound (span_nn hx (by omega)) hs.full)) ?_) ?_
  · apply sum_le_sum
    intro i hi
    have hv := mem_range.mp hi
    exact add_le_add (mask_bound (mul_nonneg (span_nn hx (by omega)) (drop_nn hx hv))
      (hs.start i hv)) (mask_bound (mul_nonneg (drop_nn hx (by omega))
      (span_nn hx (by omega))) (hs.finish i hv))
  · apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro i hi
    have hu := mem_range.mp hd
    have hv := mem_range.mp hi
    exact mask_bound (mul_nonneg (mul_nonneg (drop_nn hx (by omega))
      (span_nn hx (by omega))) (drop_nn hx (by omega))) (hs.internal d hu i hv)

end RCGapCuts
end

/- RCGridGeometry -/
section
namespace RCGapCuts
open Finset RCEnergy RCPenalty RCGapGlobal
open scoped Classical
noncomputable section
variable {n r W : ℕ} {z : Sign n} {i j : Fin n}
variable {w : ℕ → ℕ} {dd : ℕ → Fin n}

set_option maxHeartbeats 800000 in
theorem pure_interior (hi : i ∈ pures z) : 0 < i.val ∧ i.val+1 < n := by
  rcases (mem_filter.mp hi).2 with ⟨a,b,h,g,_⟩|⟨a,b,h,g,_⟩ <;> omega

set_option maxHeartbeats 800000 in
theorem pos_strict (hd : ¬Defect z i) (hij : i < j) :
    (grid z).pos i < (grid z).pos j := by
  have hsub : ((Iio i).filter fun k => ¬Defect z k) ⊆
      ((Iio j).filter fun k => ¬Defect z k) := by
    intro k hk
    simp only [mem_filter, mem_Iio] at hk ⊢
    exact ⟨lt_trans hk.1 hij,hk.2⟩
  apply card_lt_card
  rw [ssubset_iff_of_subset hsub]
  exact ⟨i, mem_filter.mpr ⟨mem_Iio.mpr hij, hd⟩, by simp⟩

set_option maxHeartbeats 800000 in
theorem lvl_strict (hd : Defect z i) (hij : i < j) :
    (grid z).lvl i < (grid z).lvl j := by
  have hsub : ((Iio i).filter (Defect z)) ⊆ ((Iio j).filter (Defect z)) := by
    intro k hk
    simp only [mem_filter, mem_Iio] at hk ⊢
    exact ⟨lt_trans hk.1 hij,hk.2⟩
  apply card_lt_card
  rw [ssubset_iff_of_subset hsub]
  exact ⟨i, mem_filter.mpr ⟨mem_Iio.mpr hij, hd⟩, by simp⟩

set_option maxHeartbeats 800000 in
theorem pure_pos (hi : i ∈ pures z) : 1 ≤ (grid z).pos i := by
  have := i.isLt
  let a : Fin n := ⟨0, by omega⟩
  have ha : a.val = 0 := rfl
  have hd : ¬Defect z a := by rintro (⟨b,c,h,_⟩|⟨b,c,h,_⟩) <;> omega
  have hv := pure_interior hi
  have hg := pos_strict (j:=i) hd (by omega)
  omega

set_option maxHeartbeats 800000 in
theorem pos_inj (z : Sign n) : Set.InjOn (grid z).pos ↑(pures z) := by
  intro i hi j hj h
  rcases lt_trichotomy i j with e|e|e
  · exact ((pos_strict (pure_not_defect hi) e).ne h).elim
  · exact e
  · exact ((pos_strict (pure_not_defect hj) e).ne h.symm).elim

set_option maxHeartbeats 800000 in
theorem pure_card (hz : IsSign z) (hn : 2 ≤ n) :
    (pures z).card + (defects z).card + 2 = n := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = n-1 := rfl
  have hab : a ≠ b := by omega
  have hu : pures z ∪ defects z ∪ {a,b} = univ := by
    ext i
    simp only [mem_union, mem_insert, mem_singleton, mem_univ, iff_true]
    rcases type_cases hz i with ht|hp|hv|hu|hd
    · rcases ht with h|h
      · exact .inr (.inl (by omega))
      · exact .inr (.inr (by omega))
    · exact .inl (.inl (mem_filter.mpr ⟨mem_univ _,.inl hp⟩))
    · exact .inl (.inl (mem_filter.mpr ⟨mem_univ _,.inr hv⟩))
    · exact .inl (.inr (mem_filter.mpr ⟨mem_univ _,.inl hu⟩))
    · exact .inl (.inr (mem_filter.mpr ⟨mem_univ _,.inr hd⟩))
  have h₁ : Disjoint (pures z) (defects z) := by
    exact disjoint_left.mpr fun _ hi hj => pure_not_defect hi (mem_filter.mp hj).2
  have h₂ : Disjoint (pures z ∪ defects z) {a,b} := by
    apply disjoint_left.mpr
    intro i hi hj
    have h : 0 < i.val ∧ i.val+1 < n := by
      rcases mem_union.mp hi with hp|hd
      · exact pure_interior hp
      rcases (mem_filter.mp hd).2 with ⟨u,v,hl,hr,_⟩|⟨u,v,hl,hr,_⟩ <;> omega
    rcases mem_insert.mp hj with e|e
    · omega
    have := mem_singleton.mp e
    omega
  have h := congrArg Finset.card hu
  rw [card_union_of_disjoint h₂, card_union_of_disjoint h₁] at h
  simpa [hab] using h

set_option maxHeartbeats 800000 in
theorem pos_onto (hz : IsSign z) (hD : (defects z).card = r)
    (hn : n = W+2+r) : (pures z).image (grid z).pos = Icc 1 W := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨pure_pos hi,(grid_ordered hD hn).pos i hi⟩
  rw [card_image_of_injOn (pos_inj _), Nat.card_Icc]
  have := pure_card hz (by omega)
  omega

def initial (z : Sign n) : ℚ := if h : 2 ≤ n then z ⟨0,by omega⟩ ⟨1,by omega⟩ else 0

set_option maxHeartbeats 800000 in
theorem def_iff (hz : IsSign z) {a b i : Fin n}
    (ha : i.val = a.val+1) (hb : b.val = i.val+1) :
    Defect z i ↔ z a i = z i b := by
  constructor
  · rintro (⟨u,v,hu,hv,hl,hr⟩|⟨u,v,hu,hv,hl,hr⟩) <;>
      have e : a = u := by omega
    all_goals
      have f : b = v := by omega
      subst u v
      exact hl.trans hr.symm
  · intro he
    rcases hz a i (by omega) with h|h
    · exact .inl ⟨a,b,ha,hb,h,he.symm.trans h⟩
    · exact .inr ⟨a,b,ha,hb,h,he.symm.trans h⟩

set_option maxHeartbeats 800000 in
theorem nearest_sign (hz : IsSign z) {a i : Fin n} (hi : i.val = a.val+1) :
    z a i = if (grid z).pos i % 2 = 1 then initial z else -initial z := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
   induction a using Fin.induction generalizing i with
   | zero =>
     have h₁ : i.val = 1 := hi
     have hD : ¬Defect z 0 := by rintro (⟨u,v,h,_⟩|⟨u,v,h,_⟩) <;> simp at h
     have hp := pos_strict (j:=i) hD (by omega)
     have h := grid_decompose z i
     have h₂ : (grid z).pos i % 2 = 1 := by omega
     rw [if_pos h₂, initial, dif_pos (by omega)]
     congr 1
     exact Fin.ext h₁
   | succ a ih =>
     have h₀ : a.succ.val = a.castSucc.val+1 := rfl
     have ih' := ih h₀
     have h₁ := grid_decompose z a.succ
     have h₂ := grid_decompose z i
     have h₃ : a.succ < i := by omega
     obtain ⟨h₄,h₅⟩ := grid_mono z h₃
     by_cases hd : Defect z a.succ
     · have h₆ := lvl_strict hd h₃
       have h₇ : (grid z).pos i = (grid z).pos a.succ := by omega
       rw [← (def_iff hz h₀ hi).mp hd, ih', h₇]
     · have h₆ := pos_strict hd h₃
       have h₇ := (def_iff hz h₀ hi).not.mp hd
       have h₈ : z a.succ i = -z a.castSucc a.succ := by
         rcases hz a.castSucc a.succ (by omega) with u|u <;>
           rcases hz a.succ i h₃ with v|v <;> first | exact (h₇ (u.trans v.symm)).elim | linarith
       rw [h₈, ih']
       split <;> split <;> first | omega | ring

set_option maxHeartbeats 800000 in
theorem pure_parity (hz : IsSign z) (hi : i ∈ pures z) :
    pureSign z i = if (grid z).pos i % 2 = 1 then initial z else -initial z := by
  rcases (mem_filter.mp hi).2 with hp|hv
  · rw [sign_peak hp]
    obtain ⟨a,b,ha,hb,hl,hr⟩ := hp
    exact hl.symm.trans (nearest_sign hz ha)
  · rw [sign_valley hv]
    obtain ⟨a,b,ha,hb,hl,hr⟩ := hv
    exact hl.symm.trans (nearest_sign hz ha)

set_option maxHeartbeats 800000 in
theorem parity_iff (hz : IsSign z) (hi : i ∈ pures z) (hj : j ∈ pures z) :
    (grid z).pos i % 2 = (grid z).pos j % 2 ↔ pureSign z i = pureSign z j := by
  constructor
  · intro h; rw [pure_parity hz hi, pure_parity hz hj, h]
  · intro h
    have hi' := pure_parity hz hi
    have hj' := pure_parity hz hj
    split at hi' <;> split at hj' <;> first | omega | (rcases sign_cases z i with e|e <;> linarith)

set_option maxHeartbeats 800000 in
theorem bad_left (hz : Maximal (1/2) 0 0 z) (hi : i ∈ pures z)
    (hj : j ∈ (grid z).left i) :
    j ∈ pures z ∧ (grid z).pos j % 2 = (grid z).pos i % 2 := by
  obtain ⟨hji,hd,he⟩ := (mem_filter.mp hj).2
  have hp : j ∈ pures z := by
    rcases type_cases hz.1 j with ht|hp|hv|hu|hf
    · rcases (mem_filter.mp hi).2 with h|h
      · exact (he ((terminal_peak top_admissible hz hji ht h).trans (sign_peak h).symm)).elim
      · exact (he ((terminal_valley top_admissible hz hji ht h).trans (sign_valley h).symm)).elim
    · exact mem_filter.mpr ⟨mem_univ _, .inl hp⟩
    · exact mem_filter.mpr ⟨mem_univ _, .inr hv⟩
    · exact (hd (.inl hu)).elim
    · exact (hd (.inr hf)).elim
  refine ⟨hp, (parity_iff hz.1 hp hi).mpr ?_⟩
  rcases (mem_filter.mp hp).2 with a|a <;> rcases (mem_filter.mp hi).2 with b|b
  · rw [sign_peak a, sign_peak b]
  · exact (he ((peak_valley top_admissible hz hji a b).trans (sign_valley b).symm)).elim
  · exact (he ((valley_peak top_admissible hz hji a b).trans (sign_peak b).symm)).elim
  · rw [sign_valley a, sign_valley b]

set_option maxHeartbeats 800000 in
theorem bad_right (hz : Maximal (1/2) 0 0 z) (hi : i ∈ pures z)
    (hj : j ∈ (grid z).right i) :
    j ∈ pures z ∧ (grid z).pos j % 2 = (grid z).pos i % 2 := by
  obtain ⟨hij,hd,he⟩ := (mem_filter.mp hj).2
  have hp : j ∈ pures z := by
    rcases type_cases hz.1 j with ht|hp|hv|hu|hf
    · rcases (mem_filter.mp hi).2 with h|h
      · exact (he (by rw [peak_terminal top_admissible hz hij h ht, sign_peak h])).elim
      · exact (he (by rw [valley_terminal top_admissible hz hij h ht, sign_valley h]; norm_num)).elim
    · exact mem_filter.mpr ⟨mem_univ _, .inl hp⟩
    · exact mem_filter.mpr ⟨mem_univ _, .inr hv⟩
    · exact (hd (.inl hu)).elim
    · exact (hd (.inr hf)).elim
  refine ⟨hp, (parity_iff hz.1 hp hi).mpr ?_⟩
  rcases (mem_filter.mp hi).2 with a|a <;> rcases (mem_filter.mp hp).2 with b|b
  · rw [sign_peak a, sign_peak b]
  · exact (he (by rw [peak_valley top_admissible hz hij a b, sign_peak a])).elim
  · exact (he (by rw [valley_peak top_admissible hz hij a b, sign_valley a]; norm_num)).elim
  · rw [sign_valley a, sign_valley b]

end
end RCGapCuts
end

/- RCBlockIndex -/
section
namespace RCGapCuts
open Finset RCEnergy RCPenalty RCGapGlobal
open scoped Classical
noncomputable section
variable {n r : ℕ} {z : Sign n} {dd : ℕ → Fin n} {w : ℕ → ℕ}

theorem grid_at_defect (hb : Blocks z r dd w) {k : ℕ} (hk : k < r) :
    (grid z).lvl (dd k) = k ∧ (grid z).pos (dd k) = size w 0 (k+1) + 1 := by
  have h : (range k).card = ((Iio (dd k)).filter (Defect z)).card := by
    apply card_nbij dd
    · intro i hi
      have hit := mem_range.mp hi
      have hir := hit.trans hk
      exact mem_filter.mpr ⟨mem_Iio.mpr (hb.mono (mem_range.mpr hir) (mem_range.mpr hk) hit),
        hb.is_defect hir⟩
    · exact hb.bij.injOn.mono (show (↑(range k) : Set ℕ) ⊆ ↑(range r) from
        fun _ hi => mem_range.mpr ((mem_range.mp hi).trans hk))
    · intro a ha
      obtain ⟨had,had'⟩ := mem_filter.mp ha
      obtain ⟨i,hi,rfl⟩ := hb.bij.surjOn (mem_filter.mpr ⟨mem_univ _,had'⟩)
      exact ⟨i,mem_range.mpr ((hb.mono.lt_iff_lt hi (mem_range.mpr hk)).mp (mem_Iio.mp had)),rfl⟩
  rw [card_range] at h
  have hl : (grid z).lvl (dd k) = k := h.symm
  have hp := grid_decompose z (dd k)
  have ht := hb.coord hk
  exact ⟨hl, by omega⟩

theorem size_chain (w : ℕ → ℕ) (b m : ℕ) :
    size w 0 (b+m) = size w 0 b + size w b m := by
  unfold size
  simp only [Nat.zero_add, sum_range_add w b m]

theorem block_index (_hz : Maximal (1/2) 0 0 z) (hb : Blocks z r dd w) (hr : 1 ≤ r)
    {i : Fin n} (hi : i ∈ pures z) {b : ℕ} (hb' : b ≤ r+1) :
    b ≤ (grid z).lvl i ↔ size w 0 b < (grid z).pos i := by
  cases b with
  | zero =>
    have hp := pure_pos hi
    simp [size]
    exact hp
  | succ k =>
    by_cases hk : k < r
    · obtain ⟨hl,hp⟩ := grid_at_defect hb hk
      have hd := hb.is_defect hk
      rcases lt_trichotomy i (dd k) with h|h|h
      · have h₁ := pos_strict (pure_not_defect hi) h
        have h₂ := (grid_mono z h).2
        omega
      · subst i; exact (pure_not_defect hi hd).elim
      · have h₁ := lvl_strict hd h
        have h₂ := (grid_mono z h).1
        omega
    · have hc : (defects z).card = r := by simpa using hb.bij.finsetCard_eq.symm
      have ho := grid_ordered hc (hb.length hr)
      have h₁ := ho.pos i hi
      have h₂ := ho.lvl i hi
      rw [show k = r by omega]
      omega

theorem block_member (hz : Maximal (1/2) 0 0 z) (hb : Blocks z r dd w) (hr : 1 ≤ r)
    {i : Fin n} (hi : i ∈ pures z) {b m : ℕ} (hm : b+m ≤ r+1) :
    (b ≤ (grid z).lvl i ∧ (grid z).lvl i < b+m) ↔
      size w 0 b < (grid z).pos i ∧ (grid z).pos i ≤ size w 0 b + size w b m := by
  rw [← Nat.not_le, block_index hz hb hr hi hm, block_index hz hb hr hi (b:=b) (by omega),
    size_chain, Nat.not_lt]

theorem block_interval (hz : Maximal (1/2) 0 0 z) (hb : Blocks z r dd w) (hr : 1 ≤ r)
    {b m : ℕ} (hm : b+m ≤ r+1) :
    ((grid z).subset (pures z) b m).image (grid z).pos =
      Ioc (size w 0 b) (size w 0 b + size w b m) := by
  ext k
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hip,hil⟩ := mem_filter.mp hi
    exact mem_Ioc.mpr ((block_member hz hb hr hip hm).mp hil)
  · intro h
    have hkm := mem_Ioc.mp h
    have hle : size w 0 (b+m) ≤ size w 0 (r+1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hm) (by intros; omega)
    rw [size_chain] at hle
    have hc : (defects z).card = r := by simpa using hb.bij.finsetCard_eq.symm
    have hp : k ∈ (pures z).image (grid z).pos := by
      rw [pos_onto hz.1 hc (hb.length hr)]
      exact mem_Icc.mpr (by omega)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(block_member hz hb hr hi hm).mpr hkm⟩,rfl⟩

theorem block_card (hz : Maximal (1/2) 0 0 z) (hb : Blocks z r dd w) (hr : 1 ≤ r)
    {b m : ℕ} (hm : b+m ≤ r+1) :
    ((grid z).subset (pures z) b m).card = size w b m := by
  have h := congrArg Finset.card (block_interval hz hb hr hm)
  have hs : (↑((grid z).subset (pures z) b m) : Set (Fin n)) ⊆ ↑(pures z) :=
    fun _ hi => (mem_filter.mp hi).1
  rw [card_image_of_injOn ((pos_inj z).mono hs),
    Nat.card_Ioc] at h
  omega

end
end RCGapCuts
end

/- RCStrip -/
section
namespace RCGapCuts
open Finset RCEnergy RCPenalty RCGapGlobal
open scoped Classical
noncomputable section
variable {n r b l W A J m δ ρ : ℕ} {z : Sign n} {i j : Fin n}
variable {w : ℕ → ℕ} {x : Cut}

structure Active (x : Cut) (r b l : ℕ) : Prop where
  length : 1 ≤ l
  bound : b+l ≤ r+1
  left : 0 < b → x (b-1) = 0
  right : b+l ≤ r → x (b+l-1) = 0
  opened : ∀ k, b ≤ k → k+1 < b+l → x k = 1

set_option maxHeartbeats 800000 in
theorem span_opened {a m : ℕ} (hx : Corner r x) (h : a+m ≤ r) (hn : span a m x ≠ 0)
    (k : ℕ) (hk : a ≤ k) (hk' : k < a+m) : x k = 1 := by
  rcases hx k (by omega) with he|he
  · exfalso
    apply hn
    apply prod_eq_zero (mem_range.mpr (show k-a < m by omega))
    rw [Nat.add_sub_of_le hk, he]
  · exact he

set_option maxHeartbeats 800000 in
theorem full_active (hx : Corner r x) (hn : span 0 r x ≠ 0) :
    Active x r 0 (r+1) := by
  exact ⟨by omega, by omega, by omega, by omega,
    fun k h g => span_opened hx (by omega) hn k h (by omega)⟩

set_option maxHeartbeats 800000 in
theorem prefix_active (hx : Corner r x) {i : ℕ} (hi : i < r) (hn : prefixMask i x ≠ 0) :
    Active x r 0 (i+1) := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  refine ⟨by omega, by omega, by omega, ?_, fun k h g => span_opened hx (by omega) ha k h (by omega)⟩
  intro _
  rw [show 0+(i+1)-1=i by omega]
  rcases hx i hi with h|h
  · exact h
  · exact (hb (sub_eq_zero.mpr h.symm)).elim

set_option maxHeartbeats 800000 in
theorem suffix_active (hx : Corner r x) {i : ℕ} (hi : i < r) (hn : suffixMask r i x ≠ 0) :
    Active x r (r-i) (i+1) := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  refine ⟨by omega, by omega, ?_, by omega,
    fun k h g => span_opened hx (by omega) hb k h (by omega)⟩
  intro _
  rw [show r-i-1=r-1-i by omega]
  rcases hx (r-1-i) (by omega) with h|h
  · exact h
  · exact (ha (sub_eq_zero.mpr h.symm)).elim

set_option maxHeartbeats 800000 in
theorem middle_active (hx : Corner r x) {i d : ℕ} (hi : i < r-1-d)
    (hn : interiorMask i d x ≠ 0) : Active x r (i+1) (d+1) := by
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hc
  refine ⟨by omega, by omega, ?_, ?_,
    fun k h g => span_opened hx (by omega) hb k h (by omega)⟩
  · intro _
    rw [Nat.add_sub_cancel]
    rcases hx i (by omega) with h|h
    · exact h
    · exact (ha (sub_eq_zero.mpr h.symm)).elim
  · intro _
    rw [show i+1+(d+1)-1=i+d+1 by omega]
    rcases hx (i+d+1) (by omega) with h|h
    · exact h
    · exact (hd (sub_eq_zero.mpr h.symm)).elim

set_option maxHeartbeats 800000 in
theorem Active.span_one (h : Active x r b l) {u v : ℕ} (hu : b ≤ u) (hv : v < b+l) :
    span u (v-u) x = 1 := by
  apply prod_eq_one
  intro i hi
  have := mem_range.mp hi
  exact h.opened _ (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem Active.left_zero (h : Active x r b l) {u v : ℕ} (hu : u < b) (hv : b ≤ v) :
    span u (v-u) x = 0 := by
  apply prod_eq_zero (mem_range.mpr (show b-1-u < v-u by omega))
  rw [show u+(b-1-u) = b-1 by omega]
  exact h.left (by omega)

set_option maxHeartbeats 800000 in
theorem Active.right_zero (h : Active x r b l) {u v : ℕ} (hu : u < b+l) (hv : b+l ≤ v) (hv' : v ≤ r) :
    span u (v-u) x = 0 := by
  apply prod_eq_zero (mem_range.mpr (show b+l-1-u < v-u by omega))
  rw [show u+(b+l-1-u) = b+l-1 by omega]
  exact h.right (by omega)

abbrev localSet (z : Sign n) (b l : ℕ) : Finset (Fin n) :=
  (grid z).subset (pures z) b l

set_option maxHeartbeats 800000 in
theorem local_iff : i ∈ localSet z b l ↔ i ∈ pures z ∧
    b ≤ (grid z).lvl i ∧ (grid z).lvl i < b+l := mem_filter

structure Strip (z : Sign n) (b l A J δ ρ : ℕ) (f : Fin m → Fin n) : Prop where
  member : ∀ i, f i ∈ localSet z b l
  pos : ∀ i, (grid z).pos (f i) = A + δ + 2*i.val
  revpos : ∀ i, A + J + 1 - (grid z).pos (f i) = ρ + 2*(m-1-i.val)
  cover : ∀ j ∈ localSet z b l, (grid z).pos j % 2 = (A+δ) % 2 → ∃ i, f i = j

variable {f : Fin m → Fin n}

set_option maxHeartbeats 800000 in
theorem Strip.pure (s : Strip z b l A J δ ρ f) (i : Fin m) :
    f i ∈ pures z := (local_iff.mp (s.member i)).1

set_option maxHeartbeats 800000 in
theorem Strip.interior (s : Strip z b l A J δ ρ f) (i : Fin m) :
    b ≤ (grid z).lvl (f i) ∧ (grid z).lvl (f i) < b+l := (local_iff.mp (s.member i)).2

set_option maxHeartbeats 800000 in
theorem Strip.mono (s : Strip z b l A J δ ρ f) : StrictMono f := by
  intro i j hij
  have h : (grid z).pos (f i) < (grid z).pos (f j) := by rw [s.pos, s.pos]; omega
  rcases lt_trichotomy (f i) (f j) with e|e|e
  · exact e
  · exact (h.ne (congrArg _ e)).elim
  · exact (not_lt_of_ge (grid_mono z e).1 h).elim

def localSign (z : Sign n) (f : Fin m → Fin n) : Sign m :=
  fun i j => -pureSign z (f i) * z (f i) (f j)

set_option maxHeartbeats 800000 in
theorem Strip.valid (s : Strip z b l A J δ ρ f) (hz : IsSign z) :
    IsSign (localSign z f) := by
  intro i j hij
  unfold localSign
  rcases sign_cases z (f i) with h|h <;>
    rcases hz (f i) (f j) (s.mono hij) with u|u <;> norm_num [h,u]

set_option maxHeartbeats 800000 in
theorem Strip.left_iff (s : Strip z b l A J δ ρ f) (hz : IsSign z) (i j : Fin m) :
    f j ∈ (grid z).left (f i) ↔ (j < i ∧ localSign z f j i = 1) := by
  change f j ∈ univ.filter (fun u => u < f i ∧ ¬Defect z u ∧ z u (f i) ≠ pureSign z (f i)) ↔ _
  have he : pureSign z (f j) = pureSign z (f i) :=
    (parity_iff hz (s.pure j) (s.pure i)).mp (by rw [s.pos,s.pos];omega)
  simp only [mem_filter, mem_univ, true_and, s.mono.lt_iff_lt, pure_not_defect (s.pure j),
    not_false_eq_true, localSign, he]
  by_cases hij : j < i
  · rcases sign_cases z (f i) with h|h <;>
      rcases hz (f j) (f i) (s.mono hij) with u|u <;> norm_num [h,u]
  · simp [hij]

set_option maxHeartbeats 800000 in
theorem Strip.right_iff (s : Strip z b l A J δ ρ f) (hz : IsSign z) (i j : Fin m) :
    f j ∈ (grid z).right (f i) ↔ (i < j ∧ localSign z f i j = -1) := by
  change f j ∈ univ.filter (fun u => f i < u ∧ ¬Defect z u ∧ z (f i) u ≠ -pureSign z (f i)) ↔ _
  simp only [mem_filter, mem_univ, true_and, s.mono.lt_iff_lt, pure_not_defect (s.pure j),
    not_false_eq_true, localSign]
  by_cases hij : i < j
  · rcases sign_cases z (f i) with h|h <;>
      rcases hz (f i) (f j) (s.mono hij) with u|u <;> norm_num [h,u]
  · simp [hij]

set_option maxHeartbeats 800000 in
theorem Strip.diff (s : Strip z b l A J δ ρ f) (i j : Fin m) :
    q^((grid z).pos (f i) - (grid z).pos (f j)) = (1/4:ℚ)^(i.val-j.val) := by
  rw [s.pos,s.pos,show A+δ+2*i.val-(A+δ+2*j.val)=2*(i.val-j.val) by omega, pow_mul]
  norm_num [q]

set_option maxHeartbeats 800000 in
theorem Strip.lead_sum (s : Strip z b l A J δ ρ f) (hz : Maximal (1/2) 0 0 z)
    (h : Active x r b l) (i : Fin m) :
    (∑ j ∈ (grid z).left (f i), q^((grid z).pos (f i) - (grid z).pos j) *
        span (grid z |>.lvl j) ((grid z).lvl (f i) - (grid z).lvl j) x) =
    ∑ j : Fin m, if j < i ∧ localSign z f j i = 1 then
        (1/4:ℚ)^(i.val-j.val) else 0 := by
  let t := (grid z).left (f i) ∩ localSet z b l
  rw [← sum_subset (show t ⊆ (grid z).left (f i) from inter_subset_left) ?_, ← sum_filter]
  · symm
    apply sum_nbij f
    · intro j hj
      exact mem_inter.mpr ⟨(s.left_iff hz.1 i j).mpr (mem_filter.mp hj).2, s.member j⟩
    · exact s.mono.injective.injOn
    · intro j hj
      obtain ⟨hjl,hjt⟩ := mem_inter.mp hj
      have he := (bad_left hz (s.pure i) hjl).2
      rw [s.pos] at he
      obtain ⟨u,hu⟩ := s.cover j hjt (by omega)
      exact ⟨u, mem_filter.mpr ⟨mem_univ u,(s.left_iff hz.1 i u).mp (hu.symm ▸ hjl)⟩,hu⟩
    · intro j _
      rw [s.diff,h.span_one (s.interior j).1 (s.interior i).2,mul_one]
  · intro j hj hn
    have hp := (bad_left hz (s.pure i) hj).1
    have he := (grid_mono z (mem_filter.mp hj).2.1).2
    have hu : (grid z).lvl j < b := by
      by_contra! hh
      exact hn (mem_inter.mpr ⟨hj,local_iff.mpr ⟨hp,hh,lt_of_le_of_lt he (s.interior i).2⟩⟩)
    rw [h.left_zero hu (s.interior i).1, mul_zero]

set_option maxHeartbeats 800000 in
theorem Strip.trail_sum (s : Strip z b l A J δ ρ f) (hz : Maximal (1/2) 0 0 z)
    (h : Active x r b l) (ho : Ordered (grid z) (pures z) W r) (i : Fin m) :
    (∑ j ∈ (grid z).right (f i), q^((grid z).pos j - (grid z).pos (f i)) *
        span ((grid z).lvl (f i)) ((grid z).lvl j - (grid z).lvl (f i)) x) =
    ∑ j : Fin m, if i < j ∧ localSign z f i j = -1 then
        (1/4:ℚ)^(j.val-i.val) else 0 := by
  let t := (grid z).right (f i) ∩ localSet z b l
  rw [← sum_subset (show t ⊆ (grid z).right (f i) from inter_subset_left) ?_, ← sum_filter]
  · symm
    apply sum_nbij f
    · intro j hj
      exact mem_inter.mpr ⟨(s.right_iff hz.1 i j).mpr (mem_filter.mp hj).2, s.member j⟩
    · exact s.mono.injective.injOn
    · intro j hj
      obtain ⟨hjr,hjt⟩ := mem_inter.mp hj
      have he := (bad_right hz (s.pure i) hjr).2
      rw [s.pos] at he
      obtain ⟨u,hu⟩ := s.cover j hjt (by omega)
      exact ⟨u, mem_filter.mpr ⟨mem_univ u,(s.right_iff hz.1 i u).mp (hu.symm ▸ hjr)⟩,hu⟩
    · intro j _
      rw [s.diff,h.span_one (s.interior i).1 (s.interior j).2,mul_one]
  · intro j hj hn
    have hp := (bad_right hz (s.pure i) hj).1
    have he := (grid_mono z (mem_filter.mp hj).2.1).2
    have hu : b+l ≤ (grid z).lvl j := by
      by_contra! hh
      exact hn (mem_inter.mpr ⟨hj,local_iff.mpr ⟨hp,(s.interior i).1.trans he,hh⟩⟩)
    rw [h.right_zero (s.interior i).2 hu (ho.lvl j hp), mul_zero]

def leftParam (b δ : ℕ) : ℚ := if b = 0 then q^δ else 0
def rightParam (r b l ρ : ℕ) : ℚ := if b+l = r+1 then q^ρ else 0

set_option maxHeartbeats 800000 in
theorem Strip.regular_left (s : Strip z b l A J δ ρ f) (hz : Maximal (1/2) 0 0 z)
    (h : Active x r b l) (hA : b = 0 → A = 0) (i : Fin m) :
    (grid z).lead (f i) x = RCRegular.F 4 (leftParam b δ) (localSign z f) i := by
  rw [Grid.lead, s.lead_sum hz h, RCRegular.F]
  by_cases he : b = 0
  · have hm := h.span_one (u:=0) (v:=(grid z).lvl (f i)) (by omega) (s.interior i).2
    rw [Nat.sub_zero] at hm
    rw [hm, mul_one, s.pos, hA he, Nat.zero_add, pow_add, pow_mul, leftParam, if_pos he]
    norm_num [q]
  · have hm := h.left_zero (u:=0) (v:=(grid z).lvl (f i)) (by omega) (s.interior i).1
    rw [Nat.sub_zero] at hm
    rw [hm, mul_zero, leftParam, if_neg he, zero_mul]

set_option maxHeartbeats 800000 in
theorem Strip.regular_right (s : Strip z b l A J δ ρ f) (hz : Maximal (1/2) 0 0 z)
    (h : Active x r b l) (ho : Ordered (grid z) (pures z) W r)
    (hW : b+l = r+1 → W = A+J) (i : Fin m) :
    (grid z).trail (f i) W r x =
      RCRegular.G 4 (rightParam r b l ρ) (localSign z f) i := by
  rw [Grid.trail, s.trail_sum hz h ho, RCRegular.G]
  by_cases he : b+l = r+1
  · have hm := h.span_one (v:=r) (s.interior i).1 (by omega)
    rw [hm, mul_one, hW he, s.revpos, pow_add, pow_mul, rightParam, if_pos he]
    norm_num [q]
  · have hm := h.right_zero (v:=r) (s.interior i).2 (by have := h.bound; omega) le_rfl
    rw [hm, mul_zero, rightParam, if_neg he, zero_mul]

set_option maxHeartbeats 800000 in
theorem Strip.upper (s : Strip z b l A J δ ρ f) (hz : Maximal (1/2) 0 0 z)
    (h : Active x r b l) (ho : Ordered (grid z) (pures z) W r)
    (hA : b = 0 → A = 0) (hW : b+l = r+1 → W = A+J) :
    (grid z).score (univ.image f) W r x ≤
    RCRegular.U (leftParam b δ) (rightParam r b l ρ) m := by
  rw [Grid.score, sum_image s.mono.injective.injOn, ← mul_sum]
  simp only [s.regular_left hz h hA, s.regular_right hz h ho hW]
  exact mul_le_mul_of_nonneg_left (RCRegular.value_le_umax (by norm_num : (2:ℚ) ≤ 4)
    _ _ (s.valid hz.1)) (by norm_num)

end
end RCGapCuts
end

/- RCFinishGap -/
section
namespace RCGapCuts
open Finset RCGapGlobal RCEnergy RCPenalty
open scoped Classical
noncomputable section

def Density : Prop := ∀ N : ℕ, ∃ (lam : ℚ) (F G I : ℕ → ℚ),
  Envelope lam F G I ∧
  (∀ w ≤ N, F w + lam*w = RCRegular.both w) ∧
  (∀ w ≤ N, G w + lam*w = RCRegular.oneEnd w) ∧
  (∀ w ≤ N, I w + lam*w = RCRegular.neither w)

def SegmentBound : Prop := ∀ {n r b l : ℕ} {z : Sign n} {dd : ℕ → Fin n}
    {w : ℕ → ℕ} {x : Cut}, Maximal (1/2) 0 0 z → Blocks z r dd w → 1 ≤ r →
    Active x r b l →
    (grid z).score ((grid z).subset (pures z) b l) (size w 0 (r+1)) r x ≤
      if b = 0 ∧ b+l = r+1 then RCRegular.both (size w b l)
      else if b = 0 ∨ b+l = r+1 then RCRegular.oneEnd (size w b l)
      else RCRegular.neither (size w b l)

variable {n r b l : ℕ} {z : Sign n} {dd : ℕ → Fin n} {w : ℕ → ℕ} {x : Cut}
variable {lam : ℚ} {F G I : ℕ → ℚ}

set_option maxHeartbeats 600000 in
theorem active_size (hb : Blocks z r dd w) (hr : 1 ≤ r)
    (h : Active x r b l) : size w b l ≤ n := by
  have ht : size w 0 (b+l) ≤ size w 0 (r+1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono h.bound) (by intros; omega)
  have hn := hb.length hr
  rw [size_chain] at ht
  omega

set_option maxHeartbeats 600000 in
theorem active_excess (hs : SegmentBound) (hz : Maximal (1/2) 0 0 z)
    (hb : Blocks z r dd w) (hr : 1 ≤ r)
    (hf : ∀ m ≤ n, F m + lam*m = RCRegular.both m)
    (hg : ∀ m ≤ n, G m + lam*m = RCRegular.oneEnd m)
    (hi : ∀ m ≤ n, I m + lam*m = RCRegular.neither m)
    (h : Active x r b l) :
    (grid z).excess (pures z) (size w 0 (r+1)) r lam x b l ≤
      if b = 0 ∧ b+l = r+1 then F (size w b l)
      else if b = 0 ∨ b+l = r+1 then G (size w b l)
      else I (size w b l) := by
  have ht := hs hz hb hr h
  have hm := active_size hb hr h
  rw [Grid.excess, block_card hz hb hr h.bound, sub_le_iff_le_add]
  rw [← hf _ hm, ← hg _ hm, ← hi _ hm] at ht
  split_ifs at ht ⊢ <;> exact ht

set_option maxHeartbeats 600000 in
theorem cap_all_segments (hs : SegmentBound) (hz : Maximal (1/2) 0 0 z)
    (hb : Blocks z r dd w) (hr : 1 ≤ r)
    (hf : ∀ m ≤ n, F m + lam*m = RCRegular.both m)
    (hg : ∀ m ≤ n, G m + lam*m = RCRegular.oneEnd m)
    (hi : ∀ m ≤ n, I m + lam*m = RCRegular.neither m)
    (hx : Corner r x) :
    SegmentCap w r F G I x
      ((grid z).excess (pures z) (size w 0 (r+1)) r lam x) := by
  constructor
  · intro hn
    simpa using active_excess hs hz hb hr hf hg hi (full_active hx hn)
  · intro i hit hn
    have hh := active_excess hs hz hb hr hf hg hi (prefix_active hx hit hn)
    rw [if_neg (by omega), if_pos (Or.inl rfl)] at hh
    exact hh
  · intro i hit hn
    have hh := active_excess hs hz hb hr hf hg hi (suffix_active hx hit hn)
    rw [if_neg (by omega), if_pos (by omega)] at hh
    exact hh
  · intro d _ i hit hn
    have hh := active_excess hs hz hb hr hf hg hi (middle_active hx hit hn)
    rw [if_neg (by omega),if_neg (by omega)] at hh
    exact hh

set_option maxHeartbeats 600000 in
theorem top_of_bounds (hd : Density) (hs : SegmentBound) : RCReduction.TopAlternation := by
  intro n hn z hz i hi
  have hne : (defects z).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨r,dd,w,hr,hb⟩ := blocks_exist hz hne
  obtain ⟨lam,F,G,I,env,hf,hg,hI⟩ := hd n
  have hlen := hb.length hr
  have hcard : (defects z).card = r := by simpa using hb.bij.finsetCard_eq.symm
  have h₀ : (pures z).card = size w 0 (r+1) := by
    have h := pure_card hz.1 (by omega); omega
  have hc : ∀ x, Corner r x →
      (grid z).score (pures z) (size w 0 (r+1)) r x ≤ cap w r lam F G I x :=
    fun _ hx => score_le_cap hx (grid_ordered hcard hlen).lvl h₀
      (cap_all_segments hs hz hb hr hf hg hI hx)
  have ha : ∃ y : Sign n, IsSign y ∧ benchmark w r lam F ≤ H (1/2) 0 0 y := by
    obtain ⟨y,hy,he⟩ := RCRegular.benchmark hn
    refine ⟨y,hy,?_⟩
    unfold benchmark
    dsimp only
    rw [he, show n-2 = size w 0 (r+1) + r by omega, ← hf _ (by omega), add_comm]
  have he := no_positive_defect_count hz (hb.toBounds hz hr) env hc ha
  omega

end
end RCGapCuts
end

/- RCRegularSegment -/
section
namespace RCGapCuts
open Finset RCEnergy RCPenalty RCGapGlobal RCRegular
open scoped Classical
noncomputable section
variable {n r b l W A J m δ ρ : ℕ} {z : Sign n} {i j : Fin n}
variable {w : ℕ → ℕ} {x : Cut} {dd : ℕ → Fin n}

set_option maxHeartbeats 800000 in
theorem strip_exists (hi : (localSet z b l).image (grid z).pos = Ioc A (A+J))
    (hδ : δ = 1 ∨ δ = 2) (hm : m = (J+2-δ)/2)
    (hρ : ρ = if J%2 = 1 then δ else 3-δ) :
    ∃ f : Fin m → Fin n, Strip z b l A J δ ρ f := by
  have hu (i : Fin m) : A+δ+2*i.val ∈ (localSet z b l).image (grid z).pos := by
    rw [hi, mem_Ioc]
    omega
  have he (i : Fin m) : ∃ j : Fin n, j ∈ localSet z b l ∧ (grid z).pos j = A+δ+2*i.val :=
    mem_image.mp (hu i)
  choose f hf hg using he
  refine ⟨f, hf, hg, ?_, ?_⟩
  · intro i
    rw [hg]
    split at hρ <;> omega
  · intro j hj hpar
    have hv := mem_image_of_mem (grid z).pos hj
    rw [hi, mem_Ioc] at hv
    let i : Fin m := ⟨((grid z).pos j-A-δ)/2, by omega⟩
    refine ⟨i, pos_inj z (local_iff.mp (hf i)).1 (local_iff.mp hj).1 ?_⟩
    rw [hg]
    dsimp [i]
    omega

set_option maxHeartbeats 800000 in
theorem sum_strips {m₁ m₂ ρ₁ ρ₂ : ℕ} {f : Fin m₁ → Fin n} {g : Fin m₂ → Fin n}
    (s : Strip z b l A J 1 ρ₁ f) (t : Strip z b l A J 2 ρ₂ g)
    (W r : ℕ) (x : Cut) :
    (grid z).score (localSet z b l) W r x =
      (grid z).score (univ.image f) W r x + (grid z).score (univ.image g) W r x := by
  have hd : Disjoint (univ.image f) (univ.image g) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,hv⟩ := mem_image.mp hj
    have he := congrArg (grid z).pos hv
    rw [s.pos,t.pos] at he
    omega
  have he : localSet z b l = univ.image f ∪ univ.image g := by
    ext i
    rw [mem_union]
    constructor
    · intro hi
      by_cases hp : (grid z).pos i % 2 = (A+1)%2
      · obtain ⟨u,rfl⟩ := s.cover _ hi hp
        exact .inl (mem_image_of_mem _ (mem_univ _))
      · obtain ⟨u,rfl⟩ := t.cover _ hi (by omega)
        exact .inr (mem_image_of_mem _ (mem_univ _))
    · rintro (hu|hv)
      · obtain ⟨u,_,rfl⟩ := mem_image.mp hu
        exact s.member _
      · obtain ⟨v,_,rfl⟩ := mem_image.mp hv
        exact t.member _
  unfold Grid.score
  rw [he, sum_union hd]

set_option maxHeartbeats 800000 in
theorem boundaries (r b l J : ℕ) :
    U (leftParam b 1) (rightParam r b l (if J%2 = 1 then 1 else 2)) ((J+1)/2) +
    U (leftParam b 2) (rightParam r b l (if J%2 = 1 then 2 else 1)) (J/2) =
    if b = 0 ∧ b+l = r+1 then both J
    else if b = 0 ∨ b+l = r+1 then oneEnd J else neither J := by
  by_cases h₁ : b = 0
  · subst b
    by_cases h₂ : l = r+1
    · by_cases h₃ : J%2 = 1 <;>
        norm_num [leftParam, rightParam, RCGapGlobal.q, both, h₂, h₃]
    · norm_num [leftParam, rightParam, RCGapGlobal.q, oneEnd, h₂]
  · by_cases h₂ : b+l = r+1
    · simp only [leftParam, rightParam, h₁, h₂, false_and, false_or, if_true, if_false]
      rw [U_rev 0 _ ((J+1)/2), U_rev 0 _ (J/2)]
      by_cases h₃ : J%2 = 1
      · norm_num [h₃, RCGapGlobal.q, oneEnd]
      · norm_num [h₃, RCGapGlobal.q, oneEnd]
        rw [show (J+1)/2 = J/2 by omega, add_comm]
    · simp [leftParam, rightParam, h₁, h₂, neither]

set_option maxHeartbeats 800000 in
theorem segment_bound (hz : Maximal (1/2) 0 0 z) (hb : Blocks z r dd w) (hr : 1 ≤ r)
    (h : Active x r b l) :
    (grid z).score ((grid z).subset (pures z) b l) (size w 0 (r+1)) r x ≤
      if b = 0 ∧ b+l = r+1 then both (size w b l)
      else if b = 0 ∨ b+l = r+1 then oneEnd (size w b l) else neither (size w b l) := by
  let A := size w 0 b
  let J := size w b l
  let W := size w 0 (r+1)
  have hi : (localSet z b l).image (grid z).pos = Ioc A (A+J) :=
    block_interval hz hb hr h.bound
  obtain ⟨f,s⟩ := strip_exists hi (δ:=1) (ρ:=if J%2 = 1 then 1 else 2)
    (m:=(J+1)/2) (.inl rfl) (by omega) rfl
  obtain ⟨g,t⟩ := strip_exists hi (δ:=2) (ρ:=if J%2 = 1 then 2 else 1)
    (m:=J/2) (.inr rfl) (by omega) rfl
  have ho : Ordered (grid z) (pures z) W r :=
    grid_ordered (by simpa using hb.bij.finsetCard_eq.symm) (hb.toBounds hz hr).length
  have hA : b = 0 → A = 0 := by intro e; simp [A, e, size]
  have hW : b+l = r+1 → W = A+J := by
    intro he
    unfold W; rw [← he]; exact size_chain w b l
  change (grid z).score (localSet z b l) W r x ≤ _
  rw [sum_strips s t, ← boundaries]
  exact add_le_add (s.upper hz h ho hA hW) (t.upper hz h ho hA hW)

set_option maxHeartbeats 800000 in
theorem top_of_density (hd : Density) : RCReduction.TopAlternation := by
  apply top_of_bounds hd
  intro n r b l z dd w x hz hb hr h
  exact segment_bound hz hb hr h

end
end RCGapCuts
end

/- RCApproxTable -/
section
namespace RCDensity

def cap (w : ℕ) : ℕ := if w < 132 then w else 132+(w-132)%32

def ref (a b : ℚ) (n : ℕ) : ℚ :=
  if n = 0 then 0 else
  if b ≠ 0 then approx 4 4 a b n else
  if a ≠ 0 then 1-a*(1/4)^(n-1)-mu 4 4 + approx 4 4 a (1/2) (n-1) else
  if n = 1 then 1-mu 4 4 else
  2-(1/2)*(1/4)^(n-2)-2*mu 4 4 + approx 4 4 (1/2) (1/2) (n-2)

def fref (w : ℕ) : ℚ :=
  4 * ref (1/2) (if w%2 = 1 then 1/2 else 1/4) ((w+1)/2) +
  4 * ref (1/4) (if w%2 = 1 then 1/4 else 1/2) (w/2)

def gref (w : ℕ) : ℚ :=
  4 * ref (1/2) 0 ((w+1)/2) + 4 * ref (1/4) 0 (w/2)

def iref (w : ℕ) : ℚ :=
  4 * ref 0 0 ((w+1)/2) + 4 * ref 0 0 (w/2)

end RCDensity
end

/- RCDensityFinal -/
section
namespace RCDensity
open RCGapGlobal
noncomputable section

def Accuracy : Prop :=
  ∀ (p n m : ℕ) (a b : ℚ), n ≤ p+4 →
    (m = n ∨ (66 ≤ m ∧ m ≤ n ∧ n%16 = m%16)) →
    (a = 0 ∨ a = 1/4 ∨ a = 1/2) → (b = 0 ∨ b = 1/4 ∨ b = 1/2) →
    (a = 0 → b = 0) →
    |RCRegular.U a b n - 4*mu (p+4) 4 * n - 4*ref a b m| ≤ 4/1000000

def TableBounds : Prop := ∀ w : ℕ, 1 ≤ w →
  fl w ≤ fref (cap w) - 8/1000000 ∧ fref (cap w) + 8/1000000 ≤ fu w ∧
  gref (cap w) + 8/1000000 ≤ gu w ∧ iref (cap w) + 8/1000000 ≤ iu w

def SlopeBounds : Prop := ∀ p : ℕ, base ≤ 4*mu (p+4) 4

set_option maxHeartbeats 800000 in
theorem cap_even (w : ℕ) : cap w % 2 = w % 2 := by
  unfold cap; split <;> omega

set_option maxHeartbeats 800000 in
theorem cap_half (w : ℕ) (i : ℕ) (hi : i ≤ 1) :
    let m := (cap w+i)/2
    let n := (w+i)/2
    m = n ∨ (66 ≤ m ∧ m ≤ n ∧ n%16 = m%16) := by
  dsimp only
  unfold cap
  split
  · exact .inl rfl
  · right; omega

set_option maxHeartbeats 800000 in
theorem paired (acc : Accuracy) {p w : ℕ} (hw : w ≤ p) (a b c d : ℚ)
    (ha : a = 0 ∨ a = 1/4 ∨ a = 1/2) (hb : b = 0 ∨ b = 1/4 ∨ b = 1/2)
    (hc : c = 0 ∨ c = 1/4 ∨ c = 1/2) (hd : d = 0 ∨ d = 1/4 ∨ d = 1/2)
    (hab : a = 0 → b = 0) (hcd : c = 0 → d = 0) :
    |RCRegular.U a b ((w+1)/2) + RCRegular.U c d (w/2) - 4*mu (p+4) 4*w -
      (4*ref a b ((cap w+1)/2) + 4*ref c d (cap w/2))| ≤ 8/1000000 := by
  have h₁ := abs_le.mp (acc p ((w+1)/2) ((cap w+1)/2) a b (by omega)
    (cap_half w 1 le_rfl) ha hb hab)
  have h₂ := abs_le.mp (acc p (w/2) (cap w/2) c d (by omega)
    (cap_half w 0 (by omega)) hc hd hcd)
  have h : (((w+1)/2:ℕ) : ℚ) + ((w/2:ℕ) : ℚ) = w := by
    exact_mod_cast (show (w+1)/2 + w/2 = w by omega)
  have he := congrArg (fun t : ℚ => 4*mu (p+4) 4*t) h
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, he]

set_option maxHeartbeats 800000 in
theorem both_near (acc : Accuracy) {p w : ℕ} (hw : w ≤ p) :
    |RCRegular.both w - 4*mu (p+4) 4*w - fref (cap w)| ≤ 8/1000000 := by
  rw [RCRegular.both, fref, cap_even]
  apply paired acc hw <;> norm_num <;> omega

set_option maxHeartbeats 800000 in
theorem one_near (acc : Accuracy) {p w : ℕ} (hw : w ≤ p) :
    |RCRegular.oneEnd w - 4*mu (p+4) 4*w - gref (cap w)| ≤ 8/1000000 := by
  rw [RCRegular.oneEnd, gref]
  apply paired acc hw <;> norm_num

set_option maxHeartbeats 800000 in
theorem neither_near (acc : Accuracy) {p w : ℕ} (hw : w ≤ p) :
    |RCRegular.neither w - 4*mu (p+4) 4*w - iref (cap w)| ≤ 8/1000000 := by
  rw [RCRegular.neither, iref]
  apply paired acc hw <;> norm_num

set_option maxHeartbeats 800000 in
theorem density_of_bounds (acc : Accuracy) (sl : SlopeBounds) (tab : TableBounds) :
    RCGapCuts.Density := by
  intro p
  let a := 4*mu (p+4) 4
  let F := fun w => if w ≤ p then RCRegular.both w - a*w else fref (cap w)
  let G := fun w => if w ≤ p then RCRegular.oneEnd w - a*w else gref (cap w)
  let I := fun w => if w ≤ p then RCRegular.neither w - a*w else iref (cap w)
  refine ⟨a,F,G,I,?_,?_,?_,?_⟩
  · refine ⟨sl p,?_,?_,?_,?_⟩
    · intro w hw
      have h := (tab w hw).1
      unfold F a
      split
      next e => linarith only [h, (abs_le.mp (both_near acc e)).1]
      next => linarith only [h]
    · intro w hw
      have h := (tab w hw).2.1
      unfold F a
      split
      next e => linarith only [h, (abs_le.mp (both_near acc e)).2]
      next => linarith only [h]
    · intro w hw
      have h := (tab w hw).2.2.1
      unfold G a
      split
      next e => linarith only [h, (abs_le.mp (one_near acc e)).2]
      next => linarith only [h]
    · intro w hw
      have h := (tab w hw).2.2.2
      unfold I a
      split
      next e => linarith only [h, (abs_le.mp (neither_near acc e)).2]
      next => linarith only [h]
  · intro w hw; simp [F, hw]
  · intro w hw; simp [G, hw]
  · intro w hw; simp [I, hw]

set_option maxHeartbeats 800000 in
theorem top_of_bounds (acc : Accuracy) (sl : SlopeBounds) (tab : TableBounds) :
    RCReduction.TopAlternation :=
  RCGapCuts.top_of_density (density_of_bounds acc sl tab)

end
end RCDensity
end

/- RCAccuracy -/
section
namespace RCDensity
open RCRegular RCBoundary
open RCReduction (ChildAlternation)
variable {n m p k : ℕ} {a b : ℚ}

def Near (n m : ℕ) : Prop := m = n ∨ (66 ≤ m ∧ m ≤ n ∧ n%16 = m%16)

theorem Near.reduce (h : Near n m) (hk : k ≤ 2) : Related 4 (n-k) (m-k) := by
  rcases h with e | ⟨hm,hl,he⟩
  · exact .inl (by omega)
  · exact .inr ⟨by norm_num; omega, (n-m)/16, by norm_num; omega⟩

theorem Near.pow (h : Near n m) (hk : k ≤ 2) :
    |(1/4:ℚ)^(n-k)-(1/4)^(m-k)| ≤ 1/1000000000 := by
  rcases h with h|⟨hh,hl,_⟩
  · rw [h,sub_self,abs_zero]; norm_num
  · exact (pow_compare (R:=4) (h:=16) (by norm_num) (by omega) (by omega)).trans (by norm_num)

theorem root_mu (p : ℕ) : 0 ≤ mu (p+4) 4 - mu 4 4 ∧
    mu (p+4) 4 - mu 4 4 ≤ 1/1000000000 := by
  have h := mu_compare p 4 (R:=4) (by norm_num)
  exact ⟨h.1,h.2.trans (by norm_num)⟩

def Small (a : ℚ) : Prop := a = 1/4 ∨ a = 1/2

theorem Small.state (ha : Small a) : ∃ i, Step i ∧ a = 1/2^i := by
  rcases ha with rfl|rfl
  · exact ⟨2,.inr rfl,by norm_num⟩
  · exact ⟨1,.inl rfl,by norm_num⟩

theorem regular_error (h : ChildAlternation) (ha : Small a) (hb : Small b)
    (hn : n ≤ p+4) (hc : Related 4 n m) :
    |eps (p+4) 4 a b n - approx 4 4 a b m| ≤ 1/2000000 := by
  obtain ⟨i,hi,rfl⟩ := ha.state
  obtain ⟨j,hj,rfl⟩ := hb.state
  let d := State.first i j hi hj
  have he := exact_approx h d hn
  have e : d.R = 4 := State.first_R _ _ _ _
  have hv : Valid d.R d.a := d.va
  have hw : Valid d.R d.b := d.vb
  rw [e] at he hv hw
  change |eps (p+4) 4 d.a d.b n - approx 4 4 d.a d.b m| ≤ _
  rw [he]
  exact (approx_compare 4 p hc (by norm_num) (by norm_num) hv hw).trans (by norm_num [cost])

theorem zero_right (k n : ℕ) (ha : 0 ≤ a) (hn : 1 ≤ n) :
    eps k 4 a 0 n = 1-a*(1/4)^(n-1)-mu k 4 + eps k 4 a (1/2) (n-1) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  subst n
  simp only [eps,umax_right_zero (R:=4) (by norm_num) ha, Nat.succ_sub_one,
    Nat.cast_succ,show (2:ℚ)/4 = 1/2 by norm_num]
  ring

theorem zero_both (k n : ℕ) (hn : 2 ≤ n) :
    eps k 4 0 0 n = 2-(1/2)*(1/4)^(n-2)-2*mu k 4 + eps k 4 (1/2) (1/2) (n-2) := by
  have h : eps k 4 0 (1/2) (n-1) = eps k 4 (1/2) 0 (n-1) := by
    rw [eps,eps,umax_rev (by norm_num : (2:ℚ) ≤ 4)]
  rw [zero_right _ _ (le_refl _) (by omega),h, zero_right _ _ (by norm_num) (by omega),
    Nat.sub_sub]
  norm_num; ring

theorem left_error (h : ChildAlternation) (ha : Small a)
    (hn : n ≤ p+4) (hp : 1 ≤ n) (hc : Near n m) :
    |eps (p+4) 4 a 0 n - ref a 0 m| ≤ 1/1000000 := by
  have hm : m ≠ 0 := by unfold Near at hc; omega
  have ha' : 0 < a ∧ a ≤ 1 := by rcases ha with rfl|rfl <;> norm_num
  have ht := mul_le_mul_of_nonneg_left (hc.pow (k:=1) (by decide)) ha'.1.le
  have hv : |a*((1/4:ℚ)^(n-1)-(1/4)^(m-1))| ≤ 1/1000000000 := by
    rw [abs_mul,abs_of_pos ha'.1]
    exact ht.trans (mul_le_of_le_one_left (by norm_num) ha'.2)
  rw [zero_right _ _ ha'.1.le hp,ref,if_neg hm,if_neg (by simp : ¬(0:ℚ) ≠ 0),
    if_pos ha'.1.ne']
  have hw := abs_le.mp (regular_error h ha (b:=1/2) (.inr rfl) (p:=p)
    (by omega) (hc.reduce (k:=1) (by decide)))
  have he := abs_le.mp hv
  have hu := root_mu p
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem both_error (h : ChildAlternation) (hn : n ≤ p+4) (hp : 1 ≤ n) (hc : Near n m) :
    |eps (p+4) 4 0 0 n - ref 0 0 m| ≤ 1/1000000 := by
  have hm : m ≠ 0 := by unfold Near at hc; omega
  have hu := root_mu p
  simp only [ref, if_neg hm,ne_eq,not_true_eq_false,if_false]
  by_cases he : m = 1
  · rw [if_pos he,show n = 1 by unfold Near at hc; omega,eps,umax_one,Nat.cast_one]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [if_neg he,zero_both _ _ (by unfold Near at hc; omega)]
  have hw := abs_le.mp (regular_error h (a:=1/2) (b:=1/2) (.inr rfl) (.inr rfl) (p:=p)
    (by omega) (hc.reduce (k:=2) (by decide)))
  have ht := abs_le.mp (hc.pow (k:=2) (by decide))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem accuracy (h : ChildAlternation) : Accuracy := by
  intro p n m a b hn hc ha hb h0
  change Near n m at hc
  have he : |eps (p+4) 4 a b n - ref a b m| ≤ 1/1000000 := by
    by_cases hz : n = 0
    · have hm : m = 0 := by unfold Near at hc; omega
      simp [hz,hm,eps,ref]
    rcases ha with rfl|ha
    · rw [h0 rfl]
      exact both_error h hn (by omega) hc
    rcases hb with rfl|hb
    · exact left_error h ha hn (by omega) hc
    have hm : m ≠ 0 := by unfold Near at hc; omega
    have hb' : b ≠ 0 := by rcases hb with rfl|rfl <;> norm_num
    rw [ref,if_neg hm,if_pos hb']
    have hd := hc.reduce (k:=0) (by decide)
    exact (regular_error h ha hb hn hd).trans (by norm_num)
  unfold U
  unfold eps at he
  have hw := abs_le.mp he
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end RCDensity
end

/- RCVerifyTable -/
section
namespace RCDensity
open RCGapGlobal (fl fu gu iu)

def TableRow (k : ℕ) : Prop :=
  fl k ≤ fref k - 8/1000000 ∧ fref k + 8/1000000 ≤ fu k ∧
  gref k + 8/1000000 ≤ gu k ∧ iref k + 8/1000000 ≤ iu k
instance (k : ℕ) : Decidable (TableRow k) := by unfold TableRow; infer_instance

private def batch (k : ℕ) : Bool :=
  RCGap.check (fun i => decide (TableRow (4*(k-1)+i))) 4

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b1 : batch 1 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b2 : batch 2 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b3 : batch 3 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b4 : batch 4 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b5 : batch 5 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b6 : batch 6 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b7 : batch 7 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b8 : batch 8 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b9 : batch 9 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b10 : batch 10 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b11 : batch 11 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b12 : batch 12 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b13 : batch 13 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b14 : batch 14 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b15 : batch 15 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b16 : batch 16 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b17 : batch 17 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b18 : batch 18 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b19 : batch 19 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b20 : batch 20 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b21 : batch 21 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b22 : batch 22 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b23 : batch 23 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b24 : batch 24 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b25 : batch 25 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b26 : batch 26 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b27 : batch 27 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b28 : batch 28 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b29 : batch 29 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b30 : batch 30 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b31 : batch 31 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b32 : batch 32 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b33 : batch 33 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b34 : batch 34 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b35 : batch 35 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b36 : batch 36 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b37 : batch 37 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b38 : batch 38 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b39 : batch 39 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b40 : batch 40 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem b41 : batch 41 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem all_batches : RCGap.check batch 41 = true := by
  simp only [RCGap.check, Bool.and_eq_true]
  exact ⟨b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, by trivial⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem finite_table (i : ℕ) (hi : 1 ≤ i) (ht : i ≤ 163) : TableRow i := by
  let k := (i-1)/4+1
  let j := (i-1)%4+1
  have hk := RCGap.at_check (i:=k) all_batches (by unfold k; omega) (by unfold k; omega)
  unfold batch at hk
  have hh := RCGap.at_check (i:=j) hk (by unfold j; omega) (by unfold j; omega)
  have h : TableRow (4*(k-1)+j) := of_decide_eq_true hh
  rwa [show 4*(k-1)+j=i by unfold j k; omega] at h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem rep_cap (w : ℕ) : RCGap.rep (cap w) = RCGap.rep w := by
  unfold RCGap.rep cap
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem verify_table (w : ℕ) (hw : 1 ≤ w) :
    fl w ≤ fref (cap w) - 8/1000000 ∧ fref (cap w) + 8/1000000 ≤ fu w ∧
    gref (cap w) + 8/1000000 ≤ gu w ∧ iref (cap w) + 8/1000000 ≤ iu w := by
  have h := finite_table (cap w) (by unfold cap; split <;> omega) (by unfold cap; split <;> omega)
  simpa only [TableRow,fl,fu,gu,iu,RCGap.FLo,RCGap.FHi,RCGap.G,RCGap.I,RCGap.row,rep_cap] using h

end RCDensity
end

/- RCSlope -/
section
namespace RCDensity

theorem slope_verified : SlopeBounds := by
  intro p
  have base₀ : RCGapGlobal.base ≤ 4 * mu 4 4 := by decide +kernel
  have h := (mu_compare p 4 (show (4:ℚ) ≤ 4 from le_rfl)).1
  linarith only [base₀, h]

end RCDensity
end

/- RCTop -/
section
namespace RCReduction

theorem top_of_child (h : ChildAlternation) : TopAlternation :=
  RCDensity.top_of_bounds (RCDensity.accuracy h) RCDensity.slope_verified RCDensity.verify_table

open OMA.S_opg_roller_coaster_permutations

theorem main_of_child (h : ChildAlternation) :
    ∀ n : ℕ, 3 ≤ n →
    (Even n → (RC n).card = 4) ∧
    (∀ k : ℕ, n = 2*k+1 → ∃ j : ℕ, j ≤ k+1 ∧ (RC n).card = 2^j) :=
  main_of_alternation (top_of_child h) h

end RCReduction
end

/- RCWing -/
section
namespace RCWing
open RCEnergy RCSymmetry

variable {n : ℕ} {t α β : ℚ} {z : Sign n} {p i j : Fin n}

def Earlier (z : Sign n) (p : Fin n) : Prop := ∀ i, i < p → ¬ Defect z i

structure Isolated (z : Sign n) (p : Fin n) : Prop where
  rise : Rising z p
  unique : ∀ i, Defect z i → i = p

theorem Isolated.earlier (h : Isolated z p) : Earlier z p :=
  fun i hi hd => hi.ne (h.unique i hd)

theorem left_adjacent (hz : IsSign z) (hp : Rising z p) (ha : Earlier z p)
    (h : j.val = i.val+1) (hle : j ≤ p) :
    z i j = if (p.val-i.val)%2 = 1 then 1 else -1 := by
  induction d : p.val-j.val generalizing i j with
  | zero =>
    obtain ⟨a,b,h₁,h₂,hs,_⟩ := hp
    have e : j = p := by omega
    have g : i = a := by omega
    rw [if_pos (by omega), e, g, hs]
  | succ m ih =>
    let k : Fin n := ⟨j.val+1,by omega⟩
    have hk : k.val = j.val + 1 := rfl
    have hs := ih (i := j) (j := k) hk (by omega) (by omega)
    have opp : z i j = -z j k := by
      rcases hz i j (by omega) with hl | hl <;> rcases hz j k (by omega) with hr | hr
      · exact (ha j (by omega) (.inl ⟨i,k,h,hk,hl,hr⟩)).elim
      · rw [hl, hr, neg_neg]
      · rw [hl, hr]
      · exact (ha j (by omega) (.inr ⟨i,k,h,hk,hl,hr⟩)).elim
    rw [opp, hs]
    by_cases e : (p.val-j.val)%2 = 1
    · rw [if_pos e, if_neg (by omega)]
    · rw [if_neg e, if_pos (by omega), neg_neg]

theorem left_types (hz : IsSign z) (hp : Rising z p) (ha : Earlier z p)
    (hi : 0 < i.val) (hip : i < p) :
    ((p.val-i.val)%2 = 1 → Valley z i) ∧
    ((p.val-i.val)%2 = 0 → Peak z i) := by
  let a : Fin n := ⟨i.val-1,by omega⟩
  let b : Fin n := ⟨i.val+1,by omega⟩
  have h₁ : i.val = a.val+1 := by dsimp [a]; omega
  have h₂ : b.val = i.val+1 := rfl
  have hs := left_adjacent hz hp ha h₁ (by omega)
  have ht := left_adjacent hz hp ha h₂ (by omega)
  constructor
  · intro e
    exact ⟨a,b,h₁,h₂,by rw [hs, if_neg (by omega)],by rw [ht, if_pos e]⟩
  · intro e
    exact ⟨a,b,h₁,h₂,by rw [hs, if_pos (by omega)],by rw [ht, if_neg (by omega)]⟩

theorem left_forced (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : Rising z p) (ha : Earlier z p) (hij : i < j) (hjp : j < p)
    (odd : (j.val-i.val)%2 = 1 ∨ i.val = 0) :
    z i j = if (p.val-j.val)%2 = 1 then -1 else 1 := by
  obtain ⟨hv,hk⟩ := left_types hz.1 hp ha (i:=j) (by omega) hjp
  by_cases hpj : (p.val-j.val)%2 = 1
  · rw [if_pos hpj]
    by_cases h0 : i.val = 0
    · exact terminal_valley h hz hij (.inl h0) (hv hpj)
    · exact peak_valley h hz hij
        ((left_types hz.1 hp ha (i:=i) (by omega) (by omega)).2 (by omega)) (hv hpj)
  · rw [if_neg hpj]
    by_cases h0 : i.val = 0
    · exact terminal_peak h hz hij (.inl h0) (hk (by omega))
    · exact valley_peak h hz hij
        ((left_types hz.1 hp ha (i:=i) (by omega) (by omega)).1 (by omega)) (hk (by omega))

theorem left_to_center_forced (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : Rising z p) (ha : Earlier z p) (hip : i < p)
    (even : (p.val-i.val)%2 = 0 ∨ i.val = 0) : z i p = -1 := by
  by_cases h0 : i.val = 0
  · exact terminal_rising h hz hip (.inl h0) hp
  · exact peak_rising h hz hip
      ((left_types hz.1 hp ha (i:=i) (by omega) hip).2 (by omega)) hp

def T (t : ℚ) := 1/(1+t)

theorem T_eq (ht : 0 < t) : 1 - t * T t = T t := by
  unfold T
  have h : 1+t ≠ 0 := by linarith
  field_simp
  ring

theorem A_lt_T (ht : 0 < t) (ht' : t ≤ 1/2) : A t < T t := by
  unfold T A
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private def prefixP (t α : ℚ) (z : Sign n) (i : Fin n) (m : ℕ) : ℚ :=
  α * t ^ m +
    ∑ a : Fin n, if a.val < m then t^(m-a.val-1) * z a i else 0

private theorem prefixP_step (t α : ℚ) (z : Sign n) (i a : Fin n) :
    prefixP t α z i (a.val+1) = z a i + t * prefixP t α z i a.val := by
  have step (b : Fin n) :
      (if b.val < a.val+1 then t^(a.val+1-b.val-1) * z b i else 0) =
      (if b = a then z a i else 0) +
      t * (if b.val < a.val then t^(a.val-b.val-1) * z b i else 0) := by
    by_cases e : b = a
    · subst b; simp
    by_cases hl : b.val < a.val
    · rw [if_pos (by omega), if_neg e, if_pos hl,
        show a.val+1-b.val-1 = (a.val-b.val-1)+1 by omega, pow_succ]
      ring
    · rw [if_neg (by omega), if_neg e, if_neg hl]
      ring
  unfold prefixP
  simp only [step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, pow_succ]
  ring

theorem alternating_lower (h : Admissible t α β) (hz : IsSign z) (hi : 0 < i.val)
    (s : ℚ) (hs : s = 1 ∨ s = -1) (k : ℕ)
    (hf : ∀ a : Fin n, a < i → (k + a.val)%2 = 1 ∨ a.val = 0 → s * z a i = 1) :
    (if (k+i.val)%2 = 0 then T t else -T t) < s * P t α z i := by
  have ht := h.1
  have he := T_eq ht
  have hp : 0 < T t := div_pos (by decide) (by linarith)
  have hc : -T t < s * α := by
    obtain ⟨hl,hr⟩ := abs_le.mp h.2.2.1
    have ht' := A_lt_T ht h.2.1
    rcases hs with hs | hs <;> rw [hs] <;> linarith
  have go (m : ℕ) (hm : m ≤ i.val) (hm' : 0 < m) :
      (if (k+m)%2 = 0 then T t else -T t) < s * prefixP t α z i m := by
    induction m with
    | zero => omega
    | succ m ih =>
      let a : Fin n := ⟨m,by omega⟩
      have ha : a.val = m := rfl
      have hstep : s * prefixP t α z i (m+1) =
          s * z a i + t * (s * prefixP t α z i m) := by
        rw [← ha, prefixP_step]; ring
      rw [hstep]
      by_cases hm0 : m = 0
      · rw [hf a (by omega) (.inr (by omega)), hm0]
        have hzero : prefixP t α z i 0 = α := by simp [prefixP]
        rw [hzero]
        have hh := mul_lt_mul_of_pos_left hc ht
        split <;> linarith
      · have hh := ih (by omega) (by omega)
        by_cases heven : (k+(m+1))%2 = 0
        · rw [if_pos heven, hf a (by omega) (.inl (by omega))]
          rw [if_neg (by omega)] at hh
          have hh' := mul_lt_mul_of_pos_left hh ht
          linarith
        · rw [if_neg heven]
          rw [if_pos (by omega)] at hh
          have hh' := mul_lt_mul_of_pos_left hh ht
          have hval : -1 ≤ s * z a i := by
            rcases hs with hs|hs <;> rcases hz a i (by omega) with h'|h' <;>
              rw [hs,h'] <;> norm_num
          linarith
  exact go i.val le_rfl hi

theorem center_left_lt (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : Rising z p) (ha : Earlier z p) :
    P t α z p < T t := by
  have hpos : 0 < p.val := by obtain ⟨a,b,h1,_⟩ := hp; omega
  have hlow := alternating_lower h hz.1 hpos (-1) (Or.inr rfl) (p.val+1)
    (by
      intro a hap he
      rw [left_to_center_forced h hz hp ha hap (by omega)]
      norm_num)
  rw [if_neg (by omega)] at hlow
  linarith

theorem ordinary_left_bound (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : Rising z p) (ha : Earlier z p) (hi : 0 < i.val) (hip : i < p) :
    T t < (if (p.val-i.val)%2=1 then -1 else 1) * P t α z i := by
  let s : ℚ := if (p.val-i.val)%2 = 1 then -1 else 1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  have hlow := alternating_lower h hz.1 hi s hs i.val
    (by
      intro a hai he
      rw [left_forced h hz hp ha hai hip (by omega)]
      change s * s = 1
      rcases hs with hs|hs <;> rw [hs] <;> norm_num)
  rw [if_pos (by omega)] at hlow
  exact hlow

theorem mirror_energy (t α β : ℚ) (z : Sign n) :
    H t (-β) (-α) (revcomp z) = H t α β z := by
  rw [decompose, decompose, base_revcomp, R_revcomp, L_revcomp]
  ring

theorem mirror_maximal (hz : Maximal t α β z) :
    Maximal t (-β) (-α) (revcomp z) := by
  refine ⟨revcomp_sign hz.1,?_⟩
  intro w hw
  have h := hz.2 _ (revcomp_sign hw)
  rw [← mirror_energy t α β (revcomp w), revcomp_twice] at h
  rw [mirror_energy]
  exact h

theorem mirror_admissible (h : Admissible t α β) : Admissible t (-β) (-α) :=
  ⟨h.1, h.2.1, by simpa only [abs_neg] using h.2.2.2, by simpa only [abs_neg] using h.2.2.1⟩

theorem mirror_rising (h : Rising z p) : Rising (revcomp z) p.rev := by
  obtain ⟨a,b,ha,hb,hl,hr⟩ := h
  refine ⟨b.rev,a.rev,?_,?_,?_,?_⟩
  · simp only [Fin.val_rev]; omega
  · simp only [Fin.val_rev]; omega
  · simp [revcomp,hr]
  · simp [revcomp,hl]

theorem mirror_falling (h : Falling z p) : Falling (revcomp z) p.rev := by
  obtain ⟨a,b,ha,hb,hl,hr⟩ := h
  refine ⟨b.rev,a.rev,?_,?_,?_,?_⟩
  · simp only [Fin.val_rev]; omega
  · simp only [Fin.val_rev]; omega
  · simp [revcomp,hr]
  · simp [revcomp,hl]

theorem mirror_defect (h : Defect z p) : Defect (revcomp z) p.rev :=
  h.imp mirror_rising mirror_falling

theorem Isolated.mirror (h : Isolated z p) : Isolated (revcomp z) p.rev := by
  refine ⟨mirror_rising h.rise,?_⟩
  intro i hi
  have hm := mirror_defect hi
  rw [revcomp_twice] at hm
  simpa using congrArg Fin.rev (h.unique _ hm)

theorem mirror_P (t β : ℚ) (z : Sign n) (j : Fin n) :
    P t (-β) (revcomp z) j.rev = -Q t β z j := by
  unfold P Q
  rw [← Equiv.sum_comp (Fin.revPerm (n:=n))
    (fun a => if a < j.rev then t^(j.rev.val-a.val-1) * revcomp z a j.rev else 0)]
  simp only [Fin.revPerm_apply, revcomp, Fin.rev_rev, Fin.rev_lt_rev, Fin.val_rev]
  have he (a : Fin n) : n-(j.val+1)-(n-(a.val+1))-1 = a.val-j.val-1 := by omega
  simp only [he]
  rw [show n-(j.val+1) = n-1-j.val by omega]
  ring

theorem center_right_lt (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : Isolated z p) : -Q t β z p < T t := by
  rw [← mirror_P]
  exact center_left_lt (mirror_admissible h) (mirror_maximal hz) hp.mirror.rise hp.mirror.earlier

theorem left_incident (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : Isolated z p) (hip : i < p) :
    z i p = if (p.val-i.val)%2 = 1 ∧ i.val ≠ 0 then 1 else -1 := by
  split
  next hpos =>
    have h₁ := ordinary_left_bound h hz hp.rise hp.earlier (i:=i) (by omega) hip
    rw [if_pos hpos.1] at h₁
    exact pos_of_lt h.1 hz hip (by linarith [center_right_lt h hz hp])
  next hneg =>
    exact left_to_center_forced h hz hp.rise hp.earlier hip (by omega)

theorem right_incident (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : Isolated z p) (hpi : p < i) :
    z p i = if (i.val-p.val)%2 = 1 ∧ i.val+1 ≠ n then 1 else -1 := by
  have he := left_incident (mirror_admissible h) (mirror_maximal hz) hp.mirror
    (Fin.rev_lt_rev.mpr hpi)
  simp only [revcomp, Fin.rev_rev, Fin.val_rev] at he
  rw [he]
  congr 1
  apply propext
  omega

theorem right_forced (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : Isolated z p) (hpi : p < i) (hij : i < j)
    (odd : (j.val-i.val)%2 = 1 ∨ j.val+1 = n) :
    z i j = if (i.val-p.val)%2 = 1 then -1 else 1 := by
  have he := left_forced (mirror_admissible h) (mirror_maximal hz)
    hp.mirror.rise hp.mirror.earlier (Fin.rev_lt_rev.mpr hij)
    (Fin.rev_lt_rev.mpr hpi) (by simp only [Fin.val_rev]; omega)
  simp only [revcomp, Fin.rev_rev, Fin.val_rev] at he
  rw [he]
  congr 1
  apply propext
  omega

theorem Isolated.distances (hp : Isolated z p) (h : Admissible t α β)
    (hz : Maximal t α β z) : 2 ≤ p.val ∧ 2 ≤ n-1-p.val := by
  have hd : Defect z p := Or.inl hp.rise
  have h₁ : p.val ≠ 1 := fun he => no_first_defect h hz he hd
  have h₂ : p.val+2 ≠ n := fun he => no_last_defect h hz he hd
  obtain ⟨a,b,ha,hb,_,_⟩ := hp.rise
  omega

theorem falling_to_rising (hf : Falling z p) (hu : ∀ i, Defect z i → i=p) :
    Isolated (-z) p := by
  obtain ⟨a,b,ha,hb,hl,hr⟩ := hf
  refine ⟨⟨a,b,ha,hb,by simp [hl],by simp [hr]⟩,?_⟩
  intro i hi
  apply hu i
  rcases hi with ⟨c,d,hc,hd,h₁,h₂⟩|⟨c,d,hc,hd,h₁,h₂⟩
  · simp only [Pi.neg_apply] at h₁ h₂
    exact .inr ⟨c,d,hc,hd, by linarith, by linarith⟩
  · simp only [Pi.neg_apply] at h₁ h₂
    exact .inl ⟨c,d,hc,hd, by linarith, by linarith⟩

theorem neg_admissible (h : Admissible t α β) : Admissible t (-α) (-β) :=
  ⟨h.1, h.2.1, by simpa only [abs_neg] using h.2.2.1, by simpa only [abs_neg] using h.2.2.2⟩

theorem normalize (h : Admissible t α β) (hz : Maximal t α β z)
    (hp : Defect z p) (hu : ∀ i, Defect z i → i = p) :
    ∃ a b : ℚ, ∃ w : Sign n, Admissible t a b ∧ Maximal t a b w ∧ Isolated w p := by
  rcases hp with hr|hf
  · exact ⟨α, β, z, h, hz, hr, hu⟩
  · exact ⟨-α, -β, -z, neg_admissible h, RCProduct.neg_maximal hz, falling_to_rising hf hu⟩

end RCWing
end

/- RCPrefix -/
section
namespace RCPrefix
open RCEnergy

variable {d h : ℕ}

abbrev Cross (d h : ℕ) := Fin d → Fin h → ℚ

def front (z : Sign (d+h)) : Sign d :=
  fun i j => z (Fin.castAdd h i) (Fin.castAdd h j)

def back (z : Sign (d+h)) : Sign h :=
  fun i j => z (Fin.natAdd d i) (Fin.natAdd d j)

def across (z : Sign (d+h)) : Cross d h :=
  fun i j => z (Fin.castAdd h i) (Fin.natAdd d j)

def stitch (u : Sign d) (v : Sign h) (b : Cross d h) : Sign (d+h) :=
  Fin.append (fun i => Fin.append (u i) (b i)) (fun j => Fin.append (fun _ => 0) (v j))

theorem front_stitch (u : Sign d) (v : Sign h) (b : Cross d h) :
    front (stitch u v b) = u := by
  funext i j
  simp [front, stitch]

theorem back_stitch (u : Sign d) (v : Sign h) (b : Cross d h) :
    back (stitch u v b) = v := by
  funext i j
  simp [back, stitch]

theorem across_stitch (u : Sign d) (v : Sign h) (b : Cross d h) :
    across (stitch u v b) = b := by
  funext i j
  simp [across, stitch]

theorem front_sign {z : Sign (d+h)} (hz : IsSign z) : IsSign (front (d:=d) (h:=h) z) :=
  fun i j hij => hz _ _ (show Fin.castAdd h i < Fin.castAdd h j from hij)

theorem back_sign {z : Sign (d+h)} (hz : IsSign z) : IsSign (back (d:=d) (h:=h) z) :=
  fun _ _ hij => hz _ _ ((Fin.natAdd_lt_natAdd_iff d).mpr hij)

theorem across_sign {z : Sign (d+h)} (hz : IsSign z) (i : Fin d) (j : Fin h) :
    across z i j = 1 ∨ across z i j = -1 :=
  hz (Fin.castAdd h i) (Fin.natAdd d j) (by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)

theorem stitch_sign {u : Sign d} {v : Sign h} {b : Cross d h} (hu : IsSign u)
    (hv : IsSign v) (hb : ∀ i j, b i j = 1 ∨ b i j = -1) : IsSign (stitch u v b) := by
  intro i j
  refine Fin.addCases ?_ ?_ i <;> intro i <;> refine Fin.addCases ?_ ?_ j <;> intro j hij
  · simpa [stitch] using hu i j hij
  · simpa [stitch] using hb i j
  · simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hij
    omega
  · simpa [stitch] using hv i j ((Fin.natAdd_lt_natAdd_iff d).mp hij)

theorem P_front (t α : ℚ) (z : Sign (d+h)) (i : Fin d) :
    P t α z (Fin.castAdd h i) = P t α (front z) i := by
  have bad (j : Fin h) : ¬ Fin.natAdd d j < Fin.castAdd h i := by
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
  unfold P
  rw [Fin.sum_univ_add]
  have hc (a : Fin d) : Fin.castAdd h a < Fin.castAdd h i ↔ a < i := Iff.rfl
  simp only [bad, if_false, Finset.sum_const_zero, add_zero, hc, Fin.val_castAdd, front]

theorem Q_back (t β : ℚ) (z : Sign (d+h)) (j : Fin h) :
    Q t β z (Fin.natAdd d j) = Q t β (back z) j := by
  have bad (i : Fin d) : ¬ Fin.natAdd d j < Fin.castAdd h i := by
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
  unfold Q
  rw [Fin.sum_univ_add]
  simp only [bad, if_false, Finset.sum_const_zero, zero_add, Fin.natAdd_lt_natAdd_iff,
    Fin.val_natAdd, back, Nat.add_sub_add_left, show d+h-1-(d+j.val)=h-1-j.val by omega]

theorem Q_front (t β : ℚ) (z : Sign (d+h)) (i : Fin d) :
    Q t β z (Fin.castAdd h i) = Q t (β*t^h) (front z) i -
      ∑ j : Fin h, t^(d-1-i.val+j.val) * across z i j := by
  have yes (j : Fin h) : Fin.castAdd h i < Fin.natAdd d j := by
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
  have he (j : Fin h) : d+j.val-i.val-1 = d-1-i.val+j.val := by omega
  have hc (a : Fin d) : Fin.castAdd h i < Fin.castAdd h a ↔ i < a := Iff.rfl
  unfold Q
  rw [Fin.sum_univ_add]
  simp only [yes, if_true, Fin.val_castAdd, Fin.val_natAdd, he, hc, front, across,
    show d+h-1-i.val=h+(d-1-i.val) by omega, pow_add]
  ring

theorem P_back (t α : ℚ) (z : Sign (d+h)) (j : Fin h) :
    P t α z (Fin.natAdd d j) = P t (α*t^d) (back z) j +
      ∑ i : Fin d, t^(d-1-i.val+j.val) * across z i j := by
  have yes (i : Fin d) : Fin.castAdd h i < Fin.natAdd d j := by
    simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega
  have he (i : Fin d) : d+j.val-i.val-1 = d-1-i.val+j.val := by omega
  unfold P
  rw [Fin.sum_univ_add]
  simp only [yes, if_true, Fin.val_castAdd, Fin.val_natAdd, he, Fin.natAdd_lt_natAdd_iff,
    back, across, Nat.add_sub_add_left, pow_add]
  ring

def pairTerm (t α β : ℚ) (u : Sign d) (v : Sign h) (b : Cross d h) : ℚ :=
  ∑ i : Fin d, t^(d-1-i.val) *
    ∑ j : Fin h, t^j.val * b i j * (Q t β v j - P t α u i)

theorem split_H (t α β : ℚ) (z : Sign (d+h)) (hd : 0 < d) (hh : 0 < h) :
    H t α β z = H t α (β*t^h) (front (d:=d) z) +
      H t (α*t^d) β (back (h:=h) z) +
      pairTerm t α β (front z) (back z) (across z) := by
  have hl (i : Fin d) :
      P t α z (Fin.castAdd h i) * Q t β z (Fin.castAdd h i) =
        P t α (front z) i * Q t (β*t^h) (front z) i -
        ∑ j : Fin h, t^(d-1-i.val+j.val) * across z i j * P t α (front z) i := by
    rw [P_front, Q_front, ← Finset.sum_mul]
    ring
  have hr (j : Fin h) :
      P t α z (Fin.natAdd d j) * Q t β z (Fin.natAdd d j) =
        P t (α*t^d) (back z) j * Q t β (back z) j +
        ∑ i : Fin d, t^(d-1-i.val+j.val) * across z i j * Q t β (back z) j := by
    rw [P_back, Q_back, ← Finset.sum_mul]
    ring
  have hs := RCProduct.sum_PQ t α β z
  rw [Fin.sum_univ_add, Fin.sum_univ_add (fun _ : Fin (d+h) => α * β * t^(d+h-1))] at hs
  simp only [hl, hr, Finset.sum_sub_distrib, Finset.sum_add_distrib, RCProduct.sum_PQ] at hs
  rw [Finset.sum_comm (f:=fun (j : Fin h) (i : Fin d) =>
       t^(d-1-i.val+j.val) * across z i j * Q t β (back z) j)] at hs
  have he : α * β * t^(d+h-1) = α * (β*t^h) * t^(d-1) := by
    rw [show d+h-1 = h+(d-1) by omega, pow_add]
    ring
  have he' : α * β * t^(d+h-1) = (α*t^d) * β * t^(h-1) := by
    rw [show d+h-1=d+(h-1) by omega, pow_add]
    ring
  rw [← he, ← he'] at hs
  have hc : pairTerm t α β (front z) (back z) (across z) =
      (∑ i : Fin d, ∑ j : Fin h, t^(d-1-i.val+j.val) * across z i j * Q t β (back z) j) -
      ∑ i : Fin d, ∑ j : Fin h, t^(d-1-i.val+j.val) * across z i j * P t α (front z) i := by
    simp only [pairTerm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hc]
  linarith

def bestCross (t α β : ℚ) (u : Sign d) (v : Sign h) : Cross d h :=
  fun i j => if 0 ≤ Q t β v j - P t α u i then 1 else -1

theorem bestCross_abs (t α β : ℚ) (u : Sign d) (v : Sign h) (i : Fin d) (j : Fin h) :
    bestCross t α β u v i j * (Q t β v j - P t α u i) = |Q t β v j - P t α u i| := by
  unfold bestCross
  split
  next h => rw [one_mul, abs_of_nonneg h]
  next h => rw [neg_one_mul, abs_of_nonpos (le_of_not_ge h)]

def row (t α β : ℚ) (u w : Sign d) (v : Sign h) (b : Cross d h) (i : Fin d) : ℚ :=
  ∑ j : Fin h, t^j.val * (|Q t β v j - P t α w i| - b i j * (Q t β v j - P t α u i))

theorem compare {t α β : ℚ} {z : Sign (d+h)} (hd : 0 < d) (hh : 0 < h)
    (hz : Maximal t α β z) {w : Sign d} (hw : IsSign w) :
    H t α 0 w - H t α 0 (front z) +
    β * t^h * (RCSymmetry.R t w - RCSymmetry.R t (front z)) +
    (∑ i : Fin d, t^(d-1-i.val) * row t α β (front z) w (back z) (across z) i) ≤ 0 := by
  let b := bestCross t α β w (back (h:=h) z)
  have hb (i j) : b i j = 1 ∨ b i j = -1 := by unfold b bestCross; split <;> simp
  have hc := hz.2 _ (stitch_sign hw (back_sign hz.1) hb)
  rw [split_H t α β _ hd hh, split_H t α β z hd hh,
      front_stitch, back_stitch, across_stitch] at hc
  have hr : (∑ i : Fin d, t^(d-1-i.val) * row t α β (front z) w (back z) (across z) i) =
      pairTerm t α β w (back z) b - pairTerm t α β (front z) (back z) (across z) := by
    simp only [row, pairTerm, b, mul_assoc, bestCross_abs]
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hr]
  rw [RCSymmetry.decompose, RCSymmetry.decompose]
  rw [RCSymmetry.decompose t α (β*t^h) w,
      RCSymmetry.decompose t α (β*t^h) (front (d:=d) z)] at hc
  linarith

end RCPrefix
end

/- RCRow -/
section
namespace RCRow
open RCEnergy RCWing RCPrefix

def S (t : ℚ) : ℚ := 1 / (1-t)
def alt (k : ℕ) : ℚ := (-1)^k

theorem alt_sign (k : ℕ) : alt k = 1 ∨ alt k = -1 := neg_one_pow_eq_or ℚ k

theorem alt_if (k : ℕ) : alt k = if k%2 = 1 then -1 else 1 := by
  by_cases he : k%2 = 1
  · rw [if_pos he]
    exact (Nat.odd_iff.mpr he).neg_one_pow
  · rw [if_neg he]
    exact (Nat.even_iff.mpr (show k%2 = 0 by omega)).neg_one_pow

theorem S_ge {t : ℚ} (ht : 0 < t) (hu : t ≤ 1/4) : 1 ≤ S t := by
  rw [S, le_div_iff₀ (by linarith)]
  linarith

theorem T_le {t : ℚ} (ht : 0 < t) : T t ≤ 1 := by
  rw [T, div_le_iff₀ (by linarith)]
  linarith

theorem T_pos {t : ℚ} (ht : 0 < t) : 0 < T t := by
  unfold T
  positivity

theorem geom (h : ℕ) (x : ℚ) (hx : x ≠ 1) :
    (∑ j : Fin h, x^j.val) = (1 - x^h) * (1 / (1-x)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => x^j) h, ← mul_div_assoc, mul_one,
      eq_div_iff (sub_ne_zero.mpr (Ne.symm hx))]
  linarith [geom_sum_mul x h]

theorem geoPair {t : ℚ} (ht : 0 < t) (hu : t ≤ 1/4) (h : ℕ) (u v : ℚ) :
    (∑ j : Fin h, t^j.val * (u + alt j.val * v)) =
      (1-t^h)*S t*u + (1-alt h*t^h)*T t*v := by
  have hh (j : Fin h) : t^j.val * (u + alt j.val*v) =
      t^j.val*u + (-t)^j.val*v := by
    rw [neg_pow, alt]
    ring
  simp only [hh, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [geom h t (by linarith), geom h (-t) (by linarith), neg_pow, sub_neg_eq_add]
  rfl

theorem sum_row {t u v e : ℚ} {h : ℕ} (ht : 0 < t) (hu : t ≤ 1/4)
    (f : Fin (h+1) → ℚ) (h₁ : ∀ j : Fin h, u + alt j.val * v ≤ f j.castSucc)
    (h₂ : e ≤ f (Fin.last h)) :
    S t*u + T t*v + t^h*(e-S t*u-alt h*T t*v) ≤
      ∑ j : Fin (h+1), t^j.val * f j := by
  rw [Fin.sum_univ_castSucc]
  calc
    _ = (∑ j : Fin h, t^j.val*(u + alt j.val*v)) + t^h*e := by
      rw [geoPair ht hu]
      ring
    _ ≤ _ := add_le_add (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (h₁ j) (pow_nonneg ht.le _)))
      (mul_le_mul_of_nonneg_left h₂ (pow_nonneg ht.le _))

private theorem ordinary_cross {T X W Y s q b : ℚ}
    (hs : s = 1 ∨ s = -1) (hq : q = 1 ∨ q = -1) (hb : b = 1 ∨ b = -1)
    (hT : 0 < T) (hX : T ≤ s*X) (hY : T ≤ q*Y) :
    -(s*X) + T + q * (s * (-(s*W) + T)) ≤ |Y-W| - b*(Y-X) := by
  have hl := le_abs_self (Y-W)
  have hr := neg_le_abs (Y-W)
  rcases hs with rfl|rfl <;> rcases hq with rfl|rfl <;> rcases hb with rfl|rfl <;>
    norm_num at hX hY ⊢ <;> linarith

private theorem terminal_cross {T X W β s b : ℚ}
    (hs : s = 1 ∨ s = -1) (hb : b = 1 ∨ b = -1)
    (hX : T ≤ s*X) (hβ : |β| ≤ T) :
    2*s*β + (-(s*W)) - s*X ≤ |β-W| - b*(β-X) := by
  have hl := le_abs_self (β-W)
  have hr := neg_le_abs (β-W)
  obtain ⟨lo, hi⟩ := abs_le.mp hβ
  rcases hs with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num at hX ⊢ <;> linarith

private theorem same_sign_le {X b : ℚ} (hb : b = 1 ∨ b = -1) : b*X ≤ |X| := by
  rcases hb with rfl | rfl
  · rw [one_mul]; exact le_abs_self X
  · rw [neg_one_mul]; exact neg_le_abs X

variable {t α β : ℚ} {p h : ℕ}

theorem ordinary_row {X W s : ℚ} (ht : 0 < t) (hu : t ≤ 1/4)
    (s₁ : s = 1 ∨ s = -1) (hX : T t ≤ s * X) (hW : T t ≤ -(s * W))
    (Y b : Fin (h+1) → ℚ)
    (hy : ∀ j : Fin h, T t ≤ alt j.val * Y j.castSucc)
    (hb : ∀ j, b j = 1 ∨ b j = -1)
    (he : Y (Fin.last h) = β) (hβ : |β| ≤ T t) :
    S t * (-(s*X) + T t) + T t * (s * (-(s*W) + T t)) +
      t^h * (2*s*(β-alt h*(T t)^2)) ≤
      ∑ j : Fin (h+1), t^j.val * (|Y j-W| - b j*(Y j-X)) := by
  let U := s * X
  let V := -(s * W)
  refine le_trans ?_ (sum_row (u := -U + T t) (v := s*(V+T t))
    (e := 2*s*β+V-U) ht hu (fun j => |Y j-W| - b j*(Y j-X))
    (fun j => ordinary_cross s₁ (alt_sign _) (hb _) (T_pos ht) hX (hy j)) ?_)
  · apply add_le_add (le_refl _)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
    have hs : 0 ≤ (S t - 1)*(U - T t) :=
      mul_nonneg (sub_nonneg.mpr (S_ge ht hu)) (sub_nonneg.mpr hX)
    have hr : 0 ≤ 1 - alt h * s * T t := by
      rcases alt_sign h with hr|hr <;> rcases s₁ with ho|ho <;>
        rw [hr,ho] <;> linarith [T_le ht, T_pos ht]
    have hw := mul_nonneg hr (show 0 ≤ V-T t from sub_nonneg.mpr hW)
    linarith only [hs,hw]
  · rw [he]
    exact terminal_cross s₁ (hb _) hX hβ

theorem center_row {X W : ℚ} (ht : 0 < t) (hu : t ≤ 1/4)
    (hX : X ≤ T t) (hW : T t ≤ -W) (Y b : Fin (h+1) → ℚ)
    (hb : ∀ j : Fin h, b j.castSucc = alt j.val)
    (hl : b (Fin.last h) = -1) (he : Y (Fin.last h) = β) :
    T t * (X-W) + t^h * (2*(β-alt h*(T t)^2)) ≤
      ∑ j : Fin (h+1), t^j.val * (|Y j-W| - b j*(Y j-X)) := by
  refine le_trans ?_ (sum_row (u := 0) (v := X-W) (e := 2*β-W-X)
      ht hu (fun j => |Y j-W| - b j*(Y j-X)) ?_ ?_)
  · rw [mul_zero, zero_add]
    apply add_le_add (le_refl _)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
    have hr : 0 ≤ 1 - alt h * T t ∧ 0 ≤ 1 + alt h * T t := by
      rcases alt_sign h with hr|hr <;> rw [hr] <;> constructor <;>
        linarith [T_le ht, T_pos ht]
    have ha := mul_nonneg hr.1 (sub_nonneg.mpr hW)
    have hb' := mul_nonneg hr.2 (sub_nonneg.mpr hX)
    linarith only [ha,hb']
  · intro j
    rw [hb]
    linarith only [same_sign_le (X := Y j.castSucc - W) (alt_sign j.val)]
  · rw [hl,he]
    linarith only [le_abs_self (β-W)]

structure Old (u : Sign (p+1)) : Prop where
  sign : IsSign u
  forced : ∀ i j : Fin (p+1), i < j → j.val < p →
    (j.val-i.val)%2 = 1 ∨ i.val = 0 → u i j = alt (p-j.val)
  center : ∀ i : Fin (p+1), i.val < p →
    u i (Fin.last p) = if (p-i.val)%2 = 1 ∧ i.val ≠ 0 then 1 else -1

structure New (w : Sign (p+1)) : Prop where
  sign : IsSign w
  forced : ∀ i j : Fin (p+1), i < j →
    (j.val-i.val)%2 = 1 ∨ i.val = 0 → w i j = -alt (p-j.val)

def F (t a : ℚ) (u w : Sign (p+1)) : ℚ :=
  H t a 0 w - H t a 0 u +
    ∑ i : Fin (p+1), t^(p-i.val) *
      (if i.val = 0 then 0 else if i.val = p then T t * (P t a u i - P t a w i) else
        S t * (-(alt (p-i.val) * P t a u i) + T t) +
        T t * (alt (p-i.val) * (-(alt (p-i.val) * P t a w i) + T t)))

end RCRow
end

/- RCClass -/
section
namespace RCClass
open RCEnergy

def block {m : ℕ} (t g l r : ℚ) (z : Sign m) : ℚ :=
  ∑ i : Fin m, (g+l*t^(2*i.val)+t*P (t^2) 0 z i) *
    (g+r*t^(2*(m-1-i.val))+t*Q (t^2) 0 z i)

def pure (m : ℕ) (t g l r : ℚ) : ℚ :=
  (m:ℚ)*g^2+g*(l+r)*((1-t^(2*m))/(1-t^2))+(m:ℚ)*l*r*t^(2*(m-1))

def weight (m : ℕ) (t : ℚ) : ℚ :=
  t/(1-t^2)^2*(1-(m:ℚ)*t^(2*(m-1))+((m:ℚ)-1)*t^(2*m))

variable {m : ℕ} {t q k : ℚ} {z : Sign m}

private theorem geom_f (m : ℕ) (q : ℚ) (hq : q ≠ 1) :
    (∑ i : Fin m, q^i.val) = (1-q^m)/(1-q) := by
  rw [RCRow.geom m q hq, ← mul_div_assoc, mul_one]

private theorem geom_r (m : ℕ) (q : ℚ) (hq : q ≠ 1) :
    (∑ i : Fin m, q^(m-1-i.val)) = (1-q^m)/(1-q) := by
  rw [← geom_f m q hq,← Equiv.sum_comp (Fin.revPerm (n:=m)) (fun i : Fin m => q^i.val)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.revPerm_apply,Fin.val_rev,show m-1-i.val=m-(i.val+1) by omega]

theorem P_bound (hq : 0 ≤ q) (hq' : q < 1) (hz : IsSign z) (i : Fin m) :
    |P q 0 z i| ≤ (1-q^i.val)/(1-q) := by
  let f : Fin i.val → Fin m := fun k => ⟨i.val-1-k.val,by omega⟩
  have hf : Function.Injective f := by
    intro x y h
    have h' := congrArg Fin.val h
    dsimp [f] at h'
    exact Fin.ext (by omega)
  rw [P,zero_mul,zero_add,← geom_f _ q hq'.ne]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  symm
  apply Fintype.sum_of_injective f hf
  · intro j hj
    have he : ¬j < i := by
      intro h
      exact hj ⟨⟨i.val-1-j.val,by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    rw [if_neg he,abs_zero]
  · intro j
    have he : f j < i := by change i.val-1-j.val < i.val; omega
    have hd : i.val-(f j).val-1 = j.val := by dsimp [f]; omega
    rw [if_pos he,hd,abs_mul,abs_of_nonneg (pow_nonneg hq _)]
    rcases hz _ _ he with h|h <;> simp [h]

theorem Q_bound (hq : 0 ≤ q) (hq' : q < 1) (hz : IsSign z) (i : Fin m) :
    |Q q 0 z i| ≤ (1-q^(m-1-i.val))/(1-q) := by
  let f : Fin (m-1-i.val) → Fin m := fun k => ⟨i.val+1+k.val,by omega⟩
  have hf : Function.Injective f := by
    intro x y h
    have h' := congrArg Fin.val h
    dsimp [f] at h'
    exact Fin.ext (by omega)
  rw [Q,zero_mul,zero_sub,abs_neg,← geom_f _ q hq'.ne]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  symm
  apply Fintype.sum_of_injective f hf
  · intro j hj
    have he : ¬i < j := by
      intro h
      exact hj ⟨⟨j.val-i.val-1,by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
    rw [if_neg he,abs_zero]
  · intro j
    have he : i < f j := by change i.val < i.val+1+j.val; omega
    have hd : (f j).val-i.val-1 = j.val := by dsimp [f]; omega
    rw [if_pos he,hd,abs_mul,abs_of_nonneg (pow_nonneg hq _)]
    rcases hz _ _ he with h|h <;> simp [h]

def left (t : ℚ) (z : Sign m) : ℚ := ∑ i : Fin m, t*(t^2)^i.val*Q (t^2) 0 z i
def right (t : ℚ) (z : Sign m) : ℚ :=
  ∑ i : Fin m, t*(t^2)^(m-1-i.val)*P (t^2) 0 z i

private theorem weighted_sum (ht : t^2 < 1) (a b : Fin m → ℕ)
    (hab : ∀ i, a i + b i = m-1)
    (he : (∑ i, (t^2)^(a i)) = (1-(t^2)^m)/(1-t^2)) :
    (∑ i, t*(t^2)^(a i) * ((1-(t^2)^(b i))/(1-t^2))) = weight m t := by
  have hh (i : Fin m) :
      t*(t^2)^(a i) * ((1-(t^2)^(b i))/(1-t^2)) =
        t/(1-t^2) * ((t^2)^(a i)-(t^2)^(m-1)) := by
    rw [← hab i,pow_add]
    ring
  simp only [hh,← Finset.mul_sum,Finset.sum_sub_distrib,he,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  cases m with
  | zero => simp [weight]
  | succ m =>
    have hp : 1-t^2 ≠ 0 := by linarith
    rw [weight,pow_mul,pow_mul,Nat.succ_sub_one,pow_succ (t^2) m]
    field_simp
    ring

theorem left_bound (ht : 0 < t) (ht' : t ≤ 1/4) (hz : IsSign z) :
    |left t z| ≤ weight m t := by
  have hq : t^2 < 1 := by nlinarith
  rw [left,← weighted_sum hq (fun i : Fin m => i.val) (fun i => m-1-i.val)
    (by intro i; omega) (geom_f m _ hq.ne)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_pos (show 0 < t*(t^2)^i.val by positivity)]
  exact mul_le_mul_of_nonneg_left (Q_bound (sq_nonneg _) hq hz i) (by positivity)

theorem right_bound (ht : 0 < t) (ht' : t ≤ 1/4) (hz : IsSign z) :
    |right t z| ≤ weight m t := by
  have hq : t^2 < 1 := by nlinarith
  rw [right,← weighted_sum hq (fun i : Fin m => m-1-i.val) (fun i => i.val)
    (by intro i; omega) (geom_r m _ hq.ne)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_pos (show 0 < t*(t^2)^(m-1-i.val) by positivity)]
  exact mul_le_mul_of_nonneg_left (P_bound (sq_nonneg _) hq hz i) (by positivity)

private theorem P_scale (q k : ℚ) (z : Sign m) (i : Fin m) :
    P q 0 (fun a b => k * z a b) i = k * P q 0 z i := by
  simp only [P,zero_mul,zero_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

private theorem Q_scale (q k : ℚ) (z : Sign m) (i : Fin m) :
    Q q 0 (fun a b => k * z a b) i = k * Q q 0 z i := by
  simp only [Q,zero_mul,zero_sub,mul_neg,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split <;> ring

theorem block_expand (ht : t^2 < 1) (g l r k : ℚ) (z : Sign m) :
    block t g l r (fun i j => k*z i j) =
      pure m t g l r + k*l*left t z + k*r*right t z +
        k^2*t^2*(∑ i : Fin m, P (t^2) 0 z i * Q (t^2) 0 z i) := by
  have hbase : (∑ i : Fin m, (g+l*t^(2*i.val))*(g+r*t^(2*(m-1-i.val)))) =
      pure m t g l r := by
    have h (i : Fin m) : (g+l*t^(2*i.val))*(g+r*t^(2*(m-1-i.val))) =
        g^2 + g*l*(t^2)^i.val + g*r*(t^2)^(m-1-i.val) + l*r*t^(2*(m-1)) := by
      have he : (t^2)^(m-1) = (t^2)^i.val * (t^2)^(m-1-i.val) := by
        rw [← pow_add,show i.val+(m-1-i.val)=m-1 by omega]
      rw [pow_mul,pow_mul,pow_mul,he]
      ring
    simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,geom_f m _ ht.ne,
      geom_r m _ ht.ne,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [pure,pow_mul t 2 m]
    ring
  have hz : (∑ i : Fin m, (P (t^2) 0 z i + Q (t^2) 0 z i)) = 0 := by
    simpa using RCProduct.sum_P_add_Q (t^2) 0 0 z
  rw [← hbase]
  calc
    _ = (∑ i : Fin m, (g+l*t^(2*i.val))*(g+r*t^(2*(m-1-i.val)))) +
        k*l*left t z + k*r*right t z +
        k^2*t^2*(∑ i : Fin m, P (t^2) 0 z i * Q (t^2) 0 z i) +
        g*k*t*(∑ i : Fin m, (P (t^2) 0 z i + Q (t^2) 0 z i)) := by
      simp only [left,right,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [P_scale,Q_scale,pow_mul,pow_mul]
      ring
    _ = _ := by rw [hz,mul_zero,add_zero]

theorem block_lower (ht : 0 < t) (ht' : t ≤ 1/4) (hk : k = 1 ∨ k = -1) (hz : IsSign z)
    (g l r g' l' r' : ℚ) :
    pure m t g' l' r' - pure m t g l r - (|k*l'-l|+|k*r'-r|)*weight m t ≤
      block t g' l' r' (fun i j => k*z i j) - block t g l r z := by
  have hq : t^2 < 1 := by nlinarith
  have hl := mul_le_mul_of_nonneg_left (left_bound ht ht' hz) (abs_nonneg (k*l'-l))
  have hr := mul_le_mul_of_nonneg_left (right_bound ht ht' hz) (abs_nonneg (k*r'-r))
  rw [← abs_mul] at hl hr
  have h₁ := (abs_le.mp hl).1
  have h₂ := (abs_le.mp hr).1
  have hb := block_expand hq g l r 1 z
  simp only [one_mul,one_pow] at hb
  have he : k^2 = 1 := by rcases hk with rfl|rfl <;> norm_num
  rw [block_expand hq,hb,he]
  linarith only [h₁,h₂]

end RCClass
end

/- RCRepairGrid -/
section
namespace RCRepair
open RCEnergy RCRow RCWing RCClass
open RCRank hiding P

def C (t : ℚ) := 1/(1-t^2)
def field (t a q : ℚ) (x : ℕ) := a*t^x + q*((if x = 1 then 0 else t)-C t*t^2)
def edge (t d s : ℚ) := if d = 1 then s * S t else -T t

variable {p m n x y : ℕ} {t a d s : ℚ} {z : Sign (p+1)}

structure Grid (x y : ℕ) (f : Fin m → Fin (p+1)) : Prop where
  xs : x = 1 ∨ x = 2
  ys : y = 1 ∨ y = 2
  size : x+y+2*m=p+2
  val : ∀ i, (f i).val = x+2*i.val

variable {f : Fin m → Fin (p+1)}

theorem Grid.mono (hf : Grid x y f) : StrictMono f := by
  intro i j hij
  rw [Fin.lt_def,hf.val,hf.val]
  omega

theorem Grid.dist (hf : Grid x y f) (i : Fin m) : p-(f i).val = y+2*(m-1-i.val) := by
  rw [hf.val]; have := hf.size; omega

theorem Grid.inner (hf : Grid x y f) (i : Fin m) : 0 < (f i).val ∧ (f i).val < p := by
  have := hf.size
  have := hf.xs
  have := hf.ys
  rw [hf.val]; omega

theorem Grid.range (hf : Grid x y f) (b : Fin (p+1)) (h₁ : 0 < b.val)
    (h₂ : b.val < p) (h₃ : b.val%2 = x%2) : b ∈ Set.range f := by
  have := hf.size
  have := hf.xs
  have := hf.ys
  let j : Fin m := ⟨(b.val-x)/2,by omega⟩
  refine ⟨j,Fin.ext ?_⟩
  rw [hf.val]; dsimp [j]; omega

theorem Grid.flip (hf : Grid x y f) : Grid y x (fun i => (f i.rev).rev) := by
  refine ⟨hf.ys,hf.xs,by have := hf.size; omega,fun i => ?_⟩
  rw [Fin.val_rev, hf.val, Fin.val_rev]
  have := hf.size; omega

theorem low_grid (D : Shape (p+1) m n) : Grid D.x D.y (low D.layout) :=
  ⟨D.hx,D.hy,by have := D.low_size; omega,D.low_val⟩

theorem high_grid (D : Shape (p+1) m n) :
    Grid (3-D.x) (3-D.y) (high D.layout) :=
  ⟨D.hx.other,D.hy.other,by have := D.high_size; omega,D.high_val⟩

structure Pattern (d : ℚ) (z : Sign (p+1)) : Prop where
  inner : ∀ i j : Fin (p+1), i < j → j.val < p →
    (j.val-i.val)%2 = 1 ∨ i.val = 0 → z i j = d * alt (p-j.val)
  last : ∀ i : Fin (p+1), i.val < p →
    z i (Fin.last p) = if i.val = 0 then -1 else -(d * alt (p-i.val))

theorem old_pattern (h : Old z) : Pattern 1 z := by
  constructor
  · intro i j hij hj ho
    rw [h.forced i j hij hj ho,one_mul]
  · intro i hi
    rw [h.center i hi,one_mul, alt_if]
    split_ifs <;> norm_num <;> omega

private def odd (t : ℚ) (k : ℕ) :=
  ∑ j ∈ Finset.range k, if j % 2 = 0 then t^j else 0

theorem C_eq (ht : 0 < t) (hu : t ≤ 1/4) : 1 + C t*t^2 = C t := by
  have hne : 1-t^2 ≠ 0 := by nlinarith
  unfold C; field_simp; ring

private theorem oddEven (ht : 0 < t) (hu : t ≤ 1/4) (k : ℕ) :
    odd t (2*k) = C t*(1-t^(2*k)) := by
  induction k with
  | zero => simp [odd]
  | succ k ih =>
    unfold odd at *
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,ih,
      if_pos (by omega), if_neg (by omega), pow_add t (2*k) 2]
    linarith only [congrArg (fun a => a * t^(2*k)) (C_eq ht hu)]

private theorem odd_field (ht : 0 < t) (hu : t ≤ 1/4)
    (hx : x = 1 ∨ x = 2) (k : ℕ) (a q : ℚ) :
    a*t^(x+2*k) + (odd t (x+2*k-1) + t^(x+2*k-1))*q =
      q*C t + field t a q x*t^(2*k) := by
  have he : 1 - C t = -(C t*t^2) := by linarith [C_eq ht hu]
  rcases hx with rfl|rfl
  · rw [show 1+2*k-1=2*k by omega, oddEven ht hu,pow_add]
    simp only [field,if_true,pow_one]
    linarith only [congrArg (fun b => b * t^(2*k)*q) he]
  · rw [show 2+2*k-1=2*k+1 by omega]
    have hodd : odd t (2*k+1) = odd t (2*k) + t^(2*k) := by
      simp [odd,Finset.sum_range_succ]
    rw [hodd, oddEven ht hu, pow_add t 2 (2*k), pow_succ t (2*k)]
    simp only [field, if_neg (by decide : ¬ (2:ℕ) = 1)]
    linarith only [congrArg (fun b => b * t^(2*k)*q) he]

private def fixedIn (t : ℚ) (i b : Fin (p+1)) :=
  if b < i ∧ ((i.val-b.val)%2 = 1 ∨ b.val = 0) then t^(i.val-b.val-1) else 0

private theorem fixed_sum (t : ℚ) {i : Fin (p+1)} (hi : 0 < i.val) :
    ∑ b, fixedIn t i b = odd t (i.val-1) + t^(i.val-1) := by
  let e : Fin i.val → Fin (p+1) := fun b => ⟨b.val,by omega⟩
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun a : Fin (p+1) => a.val) h)
  rw [← Fintype.sum_of_injective e he (fun j => fixedIn t i (e j)) (fixedIn t i) (by
    intro j hj
    rw [fixedIn, if_neg]
    exact fun h => hj ⟨⟨j.val,h.1⟩,rfl⟩) (fun _ => rfl)]
  let g : ℕ → ℚ := fun k => if k % 2 = 0 ∨ k = i.val-1 then t^k else 0
  have hf (b : Fin i.val) : fixedIn t i (e b) = g (i.val-1-b.val) := by
    have hb : e b < i := b.isLt
    unfold fixedIn g
    rw [show (e b).val = b.val by rfl, show i.val-b.val-1=i.val-1-b.val by omega]
    split_ifs <;> first | rfl | omega
  simp only [hf]
  rw [Fin.sum_univ_eq_sum_range (fun b => g (i.val-1-b)) i.val, Finset.sum_range_reflect]
  conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hi]
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [g, ne_of_lt hj']
  · simp [g]

private theorem same_sum (hf : Grid x y f) (t : ℚ) (z : Sign (p+1)) (j : Fin m) :
    t*P (t^2) 0 (within z f) j =
    ∑ b, if b < f j ∧ ¬(( (f j).val-b.val)%2 = 1 ∨ b.val = 0)
      then t^((f j).val-b.val-1)*z b (f j) else 0 := by
  simp only [P,zero_mul,zero_add,Finset.mul_sum]
  refine Fintype.sum_of_injective f hf.mono.injective _ _ ?_ ?_
  · intro b hb
    rw [if_neg]
    intro hk
    apply hb
    have he := hf.inner j
    have h1 := hf.val j
    exact hf.range b (by omega) (by omega) (by omega)
  · intro b
    have hb := hf.inner b
    have hne : ¬ (((f j).val-(f b).val)%2 = 1 ∨ (f b).val = 0) := by
      have hj := hf.val j
      have he := hf.val b
      omega
    simp only [hf.mono.lt_iff_lt, and_iff_left hne]
    by_cases he : b < j
    · have hpow : (f j).val-(f b).val-1 = 1 + 2*(j.val-b.val-1) := by
        rw [hf.val,hf.val]; omega
      rw [if_pos he,if_pos he,hpow,pow_add,pow_one,← pow_mul, mul_assoc]
      rfl
    · simp [he]

theorem grid_P (hf : Grid x y f) (ht : 0 < t) (hu : t ≤ 1/4)
    {q : ℚ} (j : Fin m) (a : ℚ)
    (hz : ∀ b : Fin (p+1), b < f j →
      ((f j).val-b.val)%2 = 1 ∨ b.val = 0 → z b (f j) = q) :
    P t a z (f j) = q*C t + field t a q x*t^(2*j.val)+t*P (t^2) 0 (within z f) j := by
  have hfixed : a*t^(f j).val + (∑ b, fixedIn t (f j) b)*q =
      q*C t + field t a q x*t^(2*j.val) := by
    rw [fixed_sum t (hf.inner j).1, hf.val]
    exact odd_field ht hu hf.xs j.val a q
  rw [← hfixed,same_sum hf,P,add_assoc, Finset.sum_mul,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  unfold fixedIn
  by_cases hb : b < f j
  · by_cases he : ((f j).val-b.val)%2 = 1 ∨ b.val = 0
    · rw [if_pos hb, if_pos ⟨hb,he⟩,if_neg (fun h => h.2 he), hz b hb he,add_zero]
    · rw [if_pos hb, if_neg (fun h => he h.2), if_pos ⟨hb,he⟩, zero_mul, zero_add]
  · simp [hb]

open RCSymmetry

theorem P_rev {n : ℕ} (t a : ℚ) (z : Sign n) (i : Fin n) :
    P t a (rev z) i.rev = Q t a z i := by
  rw [P,Q,Fin.val_rev]
  rw [show n-(i.val+1)=n-1-i.val by omega]
  rw [← Equiv.sum_comp Fin.revPerm (fun b =>
    if b < i.rev then t^(n-1-i.val-b.val-1)*rev z b i.rev else 0)]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev,rev,neg,revcomp,Fin.rev_rev,Fin.val_rev]
  rw [show n-1-i.val-(n-(j.val+1))-1=j.val-i.val-1 by omega]
  split <;> ring

theorem grid_Q (hf : Grid x y f) (ht : 0 < t) (hu : t ≤ 1/4)
    {q : ℚ} (j : Fin m) (a : ℚ)
    (hz : ∀ b : Fin (p+1), f j < b →
      (b.val-(f j).val)%2 = 1 ∨ b.val = p → z (f j) b = -q) :
    Q t a z (f j) = q*C t + field t a q y*t^(2*(m-1-j.val))+t*Q (t^2) 0 (within z f) j := by
  have hj := grid_P (z := rev z) (q:=q) hf.flip ht hu j.rev a
  simp only [Fin.rev_rev, P_rev, Fin.val_rev,
    show m-(j.val+1)=m-1-j.val by omega] at hj
  have hw : within (rev z) (fun i => (f i.rev).rev) = rev (within z f) := by
    funext i k; simp [within, rev, neg, revcomp]
  rw [hw, P_rev] at hj
  apply hj
  intro b hb h
  have hbb : f j < b.rev := by
    rw [← Fin.rev_lt_rev,Fin.rev_rev]
    exact hb
  have hbr : (b.rev.val-(f j).val)%2 = 1 ∨ b.rev.val = p := by
    simp only [Fin.val_rev] at h ⊢
    omega
  simp only [rev,neg,revcomp,Fin.rev_rev,hz b.rev hbb hbr,neg_neg]

def row (t a d : ℚ) (z : Sign (p+1)) (i : Fin (p+1)) :=
  if 0 < i.val ∧ i.val < p then
    P t a z i * Q t (edge t d (alt (p-i.val))) z i
  else 0

theorem row_grid (hf : Grid x y f) (ht : 0 < t) (hu : t ≤ 1/4) (hz : Pattern d z)
    (a : ℚ) :
    ∑ i, row t a d z (f i) = block t (d*alt y*C t)
      (field t a (d*alt y) x) (field t (edge t d (alt y)) (d*alt y) y) (within z f) := by
  apply Finset.sum_congr rfl
  intro i _
  have hi := hf.inner i
  have hd := hf.dist i
  have hsy : alt (p-(f i).val) = alt y := by
    rw [alt_if,alt_if]
    split_ifs <;> first | rfl | omega
  rw [row, if_pos hi, hsy,
    grid_P hf ht hu (q:=d*alt y) i a,
    grid_Q hf ht hu (q:=d*alt y) i (edge t d (alt y))]
  · intro b hb ho
    by_cases he : b.val = p
    · have e : b = Fin.last p := Fin.ext he
      rw [e,hz.last (f i) hi.2, if_neg hi.1.ne', hsy]
    · have hn : alt (p-b.val) = -alt y := by
        rw [alt_if,alt_if]
        split_ifs <;> norm_num <;> omega
      rw [hz.inner (f i) b hb (by omega) (by omega), hn,mul_neg]
  · intro b hb ho
    rw [hz.inner b (f i) hb hi.2 ho,hsy]

def rows (t a d : ℚ) (z : Sign (p+1)) := ∑ i, row t a d z i

theorem rows_split (D : Shape (p+1) m n) (ht : 0 < t) (hu : t ≤ 1/4)
    (hz : Pattern d z) (a : ℚ) :
    rows t a d z =
      block t (d*alt D.y*C t)
        (field t a (d*alt D.y) D.x)
        (field t (edge t d (alt D.y)) (d*alt D.y) D.y)
        (within z (low D.layout)) +
      block t (d*alt (3-D.y)*C t)
        (field t a (d*alt (3-D.y)) (3-D.x))
        (field t (edge t d (alt (3-D.y))) (d*alt (3-D.y)) (3-D.y))
        (within z (high D.layout)) := by
  have hm : ∑ i, row t a d z (mid D.layout i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [row,if_neg]
    rw [D.mid_val]; split <;> omega
  rw [← row_grid (low_grid D) ht hu hz,← row_grid (high_grid D) ht hu hz]
  rw [rows,← Equiv.sum_comp D.layout (row t a d z), Fintype.sum_sum_type,Fintype.sum_sum_type]
  change _ + ((∑ i, row t a d z (mid D.layout i)) + _) = _
  rw [hm, zero_add]
  rfl

end RCRepair
end

/- RCRepairScalar -/
section
namespace RCRepair
open RCEnergy RCWing RCRow RCClass

def endpoint (t e : ℚ) (p : ℕ) : ℚ :=
  2*T t*(T t-A t)*(1+e*t^(p-1)) +
    t*T t*((S t)^2*(1-t^(p-1))-(T t)^2*(1+e*t^(p-1)))

def scalar (t e : ℚ) (p m n : ℕ) : ℚ :=
  let c := 1/(1-t^2)
  let u := A t*t+c*t^2
  let v := t*c
  let w := A t*t-c*t^2
  let r := A t*t^2+t-c*t^2
  let q := -A t*t^2+t-c*t^2
  let l := if e=1 then w else q
  let j := if e=1 then -q else -w
  endpoint t e p +
    (RCClass.pure m t c l (-v) - RCClass.pure m t (-e*c) (e*u) (-e*v) -
      (|e*l-e*u|+|e*(-v)-(-e*v)|)*weight m t) +
    (RCClass.pure n t (-c) j (-u) - RCClass.pure n t (e*c) (e*r) (e*v) -
      (|(-e)*j-e*r|+|(-e)*(-u)-e*v|)*weight n t)

variable {t : ℚ}

private def np (t m y g l r : ℚ) : ℚ :=
  t^2*m*g^2 + t^2*g*(l+r)*((1-y)/(1-t^2)) + m*l*r*y

private def nw (t m y : ℚ) : ℚ :=
  t/(1-t^2)^2*(t^2-m*y+(m-1)*t^2*y)

private theorem np_scale (m : ℕ) (t g l r : ℚ) :
    t^2 * RCClass.pure m t g l r = np t m (t^(2*m)) g l r := by
  rw [RCClass.pure,np]
  cases m with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,show 2*(i+1) = 2*i + 2 by omega,pow_add]
    ring

private theorem nw_scale (m : ℕ) (t : ℚ) :
    t^2 * weight m t = nw t m (t^(2*m)) := by
  rw [weight,nw]
  cases m with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,show 2*(i+1) = 2*i + 2 by omega,pow_add]
    ring

private def norm (t e h m n x y : ℚ) : ℚ :=
  let c := 1/(1-t^2)
  let u := A t*t+c*t^2
  let v := t*c
  let w := A t*t-c*t^2
  let r := A t*t^2+t-c*t^2
  let q := -A t*t^2+t-c*t^2
  let l := if e=1 then w else q
  let j := if e=1 then -q else -w
  t^2 * (2*T t*(T t-A t)*(1+e*h) + t*T t*((S t)^2*(1-h)-(T t)^2*(1+e*h))) +
    (np t m x c l (-v) - np t m x (-e*c) (e*u) (-e*v) -
      (|e*l-e*u|+|e*(-v)-(-e*v)|)*nw t m x) +
    (np t n y (-c) j (-u) - np t n y (e*c) (e*r) (e*v) -
      (|(-e)*j-e*r|+|(-e)*(-u)-e*v|)*nw t n y)

private theorem norm_eq (t e : ℚ) (p m n : ℕ) :
    t^2 * scalar t e p m n =
      norm t e (t^(p-1)) m n (t^(2*m)) (t^(2*n)) := by
  unfold scalar norm endpoint
  dsimp only
  simp only [mul_add (t^2),mul_sub (t^2),np_scale,
    show ∀ (x : ℚ) (i : ℕ), t^2*(x*weight i t) = x*nw t i (t^(2*i)) from
      fun x i => by rw [← nw_scale]; ring]

private theorem signs (ht : 0 < t) (hu : t ≤ 1/4) :
    let c := 1/(1-t^2)
    let u := A t*t+c*t^2
    let v := t*c
    let w := A t*t-c*t^2
    let r := A t*t^2+t-c*t^2
    let q := -A t*t^2+t-c*t^2
    w ≤ u ∧ q ≤ u ∧ q ≤ r ∧ w ≤ r ∧ u ≤ v := by
  intro c u v w r q
  have hp : 0 < 1-t := by linarith
  have hd : 0 < 1-t^2 := by nlinarith
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 < A t := div_pos (by linarith) hp
  have hl : t*c ≤ 1 := by
    unfold c; rw [← mul_div_assoc,mul_one,div_le_iff₀ hd]; nlinarith
  have h1 : u-q = 2*t^2*(1-t*c) := by
    unfold u q c A
    field_simp
    ring
  have h2 : r-w = 2*t^2 := by
    unfold r w A
    field_simp
    ring
  have h3 : v-u = 2*t^3*c := by
    unfold v u A c
    field_simp
    ring
  refine ⟨?_,sub_nonneg.mp ?_,?_,by linarith [sq_nonneg t],sub_nonneg.mp ?_⟩
  · unfold w u; linarith [mul_pos hc (pow_pos ht 2)]
  · rw [h1]; exact mul_nonneg (by positivity) (by linarith)
  · unfold q r; linarith [mul_pos ha (pow_pos ht 2)]
  · rw [h3]; positivity

private def goal (t : ℚ) := 4*t^2*(1-4*t+2*t^3)/(1-t^2)^3

private def evenRem (t p : ℚ) :=
  p*t^4-3*p*t^2+2*p-2*t^4+2*t^3+4*t^2-4*t+2

private def oddRem (t p : ℚ) :=
  p*t^5-2*p*t^3+p*t^2+p*t-p-t^5+4*t^4+2*t^3-9*t^2+t+1

set_option maxHeartbeats 3000000 in
private theorem even_formula (ht : 0 < t) (hu : t ≤ 1/4) (h p : ℚ) :
    norm t 1 (h*t) (p/2) ((p-2)/2) (h*t^2) h =
      t^2 * (goal t + h*t*(2*t^2/(1-t^2)^3)*evenRem t p) := by
  have hp : 0 < 1-t := by linarith
  have ht' : 0 < 1+t := by linarith
  have hd : 0 < 1-t^2 := by nlinarith
  obtain ⟨hw,_,hq,_,huv⟩ := signs ht hu
  unfold norm
  simp only [if_true,one_mul,neg_mul,neg_neg,sub_self,abs_zero,add_zero]
  simp only [neg_mul] at hq
  rw [abs_of_nonpos (sub_nonpos.mpr hw), abs_of_nonpos (sub_nonpos.mpr hq),
      abs_of_nonpos (sub_nonpos.mpr huv)]
  unfold S T A np nw goal evenRem
  field_simp
  ring

set_option maxHeartbeats 3000000 in
private theorem odd_formula (ht : 0 < t) (hu : t ≤ 1/4) (h p : ℚ) :
    norm t (-1) h ((p-1)/2) ((p-1)/2) h h =
      t^2 * (goal t - h*(2*t/(1-t^2)^3)*oddRem t p) := by
  have hp : 0 < 1-t := by linarith
  have ht' : 0 < 1+t := by linarith
  have hd : 0 < 1-t^2 := by nlinarith
  obtain ⟨_,hq,_,hw,huv⟩ := signs ht hu
  unfold norm
  simp only [if_neg (show (-1:ℚ) ≠ 1 by norm_num),one_mul,neg_mul,neg_neg,
    sub_self,abs_zero,add_zero,neg_sub_neg]
  simp only [neg_mul] at hq
  rw [abs_of_nonneg (sub_nonneg.mpr hq),abs_of_nonneg (sub_nonneg.mpr hw),
      abs_of_nonneg (sub_nonneg.mpr huv)]
  unfold S T A np nw goal oddRem
  field_simp
  ring

private theorem even_sign (ht : 0 < t) (hu : t ≤ 1/4) {p : ℚ} (hp : 2 ≤ p) :
    0 ≤ evenRem t p := by
  have h : 0 ≤ t^4-3*t^2+2 := by nlinarith [sq_nonneg (t^2)]
  have h' := mul_nonneg (show 0 ≤ p by linarith) h
  have g := mul_nonneg (pow_pos ht 3).le (show 0 ≤ 1-t by linarith)
  unfold evenRem
  linarith only [show 0 ≤ p*t^4-3*p*t^2+2*p by nlinarith only [h'],
    show 0 ≤ -2*t^4+2*t^3 by nlinarith only [g],hu,sq_nonneg t]

private theorem odd_sign (ht : 0 < t) (hu : t ≤ 1/4) {p : ℚ} (hp : 2 ≤ p) :
    oddRem t p ≤ 0 := by
  have h2 : t^2 ≤ 1 := by nlinarith
  have h5 : t^5 ≤ t^3 := by nlinarith [mul_nonneg (pow_pos ht 3).le (sub_nonneg.mpr h2)]
  have h4 : t^4 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h2)]
  have h3 : t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t by linarith)]
  have h : t^5-2*t^3+t^2+t-1 ≤ -2/3 := by nlinarith [pow_pos ht 3]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ p by linarith)
  unfold oddRem
  nlinarith only [h',hp,h4,h3,sq_nonneg t,pow_pos ht 5,hu]

theorem scalar_bound {p m n : ℕ} {t : ℚ} (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4)
    (hm : m = p/2) (hn : n = (p-1)/2) :
    4*t^2*(1-4*t+2*t^3)/(1-t^2)^3 ≤ scalar t (alt p) p m n := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hd : 0 < 1-t^2 := by nlinarith
  change goal t ≤ _
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  rw [norm_eq,alt_if]
  split
  next h =>
    have em : (m:ℚ) = ((p:ℚ)-1)/2 := by
      rw [eq_div_iff (by norm_num),eq_sub_iff_add_eq]; exact_mod_cast (show m*2+1=p by omega)
    have en : n = m := by omega
    rw [en,em,show 2*m=p-1 by omega,odd_formula ht hu]
    have hsg := odd_sign ht hu hp'
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_right (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsg))
  next h =>
    have em : (m:ℚ) = (p:ℚ)/2 := by
      rw [eq_div_iff (by norm_num)]; exact_mod_cast (show m*2=p by omega)
    have en : (n:ℚ) = ((p:ℚ)-2)/2 := by
      rw [eq_div_iff (by norm_num),eq_sub_iff_add_eq]; exact_mod_cast (show n*2+2=p by omega)
    have he : t^(p-1) = t^(p-2)*t := by rw [← pow_succ,show p-2+1=p-1 by omega]
    have hf : t^(2*m) = t^(p-2)*t^2 := by rw [← pow_add,show p-2+2=2*m by omega]
    rw [em,en,he,hf,show 2*n=p-2 by omega,even_formula ht hu]
    have hsg := even_sign ht hu hp'
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hsg)

end RCRepair
end

/- RCRepairSwap -/
section
namespace RCRepair
open RCEnergy RCRow RCWing RCClass RCSymmetry
open RCRank hiding P

variable {p m n : ℕ} {t : ℚ}

def parityStep (p : ℕ) := if p%2 = 0 then 1 else 2

theorem parityStep_step (p : ℕ) : RCBoundary.Step (parityStep p) := by
  unfold parityStep RCBoundary.Step; split <;> omega

def source (hp : 2 ≤ p) : Shape (p+1) (p/2) ((p-1)/2) :=
  ⟨1, parityStep p, Or.inl rfl, parityStep_step p,by omega,by omega,
   by unfold parityStep; split <;> omega⟩

def target (hp : 2 ≤ p) : Shape (p+1) (p/2) ((p-1)/2) :=
  ⟨parityStep p, 1, parityStep_step p, Or.inl rfl,by omega,by omega,
   by unfold parityStep; split <;> omega⟩

noncomputable def swapped (D : Shape (p+1) m n) (v : Sign m) (w : Sign n) :=
  neg (blend D.layout (fun _ _ => 1) (neg v) (neg w))

theorem swapped_sign (D : Shape (p+1) m n) {v : Sign m} {w : Sign n}
    (hv : IsSign v) (hw : IsSign w) : IsSign (swapped D v w) :=
  neg_sign (blend_sign D (fun _ _ _ => Or.inl rfl) (neg_sign hv) (neg_sign hw))

theorem within_low (D : Shape (p+1) m n) (v : Sign m) (w : Sign n) :
    within (swapped D v w) (low D.layout) = v := by
  funext i j
  simp [within,swapped,neg]

theorem within_high (D : Shape (p+1) m n) (v : Sign m) (w : Sign n) :
    within (swapped D v w) (high D.layout) = w := by
  funext i j
  simp [within,swapped,neg]

theorem swapped_pattern (D : Shape (p+1) m n) (hy : D.y = 1)
    (v : Sign m) (w : Sign n) : Pattern (-1) (swapped D v w) := by
  have hl (i : Fin m) : alt (p-(low D.layout i).val) = -1 := by
    have he := (low_grid D).dist i
    rw [alt_if, if_pos (by omega)]
  have hh (i : Fin n) : alt (p-(high D.layout i).val) = 1 := by
    have he := (high_grid D).dist i
    rw [alt_if,if_neg (by omega)]
  have he : Fin.last p = mid D.layout 1 := by
    apply Fin.ext; simp [D.mid_val]
  constructor
  · intro a b hab hb h
    obtain ⟨i,rfl⟩ := D.layout.surjective a
    obtain ⟨j,rfl⟩ := D.layout.surjective b
    rcases i with i|i|i <;> rcases j with j|j|j
    · change (low D.layout j).val < p at hb
      change ((low D.layout j).val - (low D.layout i).val)%2 = 1 ∨ (low D.layout i).val = 0 at h
      have := (low_grid D).inner i
      rw [D.low_val, D.low_val] at h
      rw [D.low_val] at this
      omega
    · change (mid D.layout j).val < p at hb
      change low D.layout i < mid D.layout j at hab
      rw [Fin.lt_def, D.mid_val] at hab
      rw [D.mid_val] at hb
      split_ifs at * <;> omega
    · change swapped D v w (low D.layout i) (high D.layout j) = -1 * alt (p-(high D.layout j).val)
      rw [hh]; simp [swapped,neg]
    · change swapped D v w (mid D.layout i) (low D.layout j) = -1 * alt (p-(low D.layout j).val)
      rw [hl]; simp [swapped,neg]
    · change (mid D.layout j).val < p at hb
      change mid D.layout i < mid D.layout j at hab
      rw [Fin.lt_def, D.mid_val (i:=j)] at hab
      rw [D.mid_val] at hb
      split_ifs at * <;> omega
    · change swapped D v w (mid D.layout i) (high D.layout j) = -1 * alt (p-(high D.layout j).val)
      rw [hh]; simp [swapped,neg]
    · change swapped D v w (high D.layout i) (low D.layout j) = -1 * alt (p-(low D.layout j).val)
      rw [hl]; simp [swapped,neg]
    · change (mid D.layout j).val < p at hb
      change high D.layout i < mid D.layout j at hab
      rw [Fin.lt_def, D.mid_val] at hab
      rw [D.mid_val] at hb
      split_ifs at * <;> omega
    · change ((high D.layout j).val - (high D.layout i).val)%2 = 1 ∨ (high D.layout i).val = 0 at h
      have := (high_grid D).inner i
      rw [D.high_val, D.high_val] at h
      rw [D.high_val] at this
      omega
  · intro a ha
    rw [he]
    obtain ⟨i,rfl⟩ := D.layout.surjective a
    rcases i with i|i|i
    · change swapped D v w (low D.layout i) (mid D.layout 1) =
        if (low D.layout i).val = 0 then -1 else -(-1 * alt (p-(low D.layout i).val))
      rw [if_neg ((low_grid D).inner i).1.ne',hl]
      simp [swapped,neg]
    · change (mid D.layout i).val < p at ha
      have hi : (mid D.layout i).val = 0 := by
        rw [D.mid_val] at ha ⊢
        split_ifs at * <;> omega
      change swapped D v w (mid D.layout i) (mid D.layout 1) =
        if (mid D.layout i).val = 0 then -1 else -(-1 * alt (p-(mid D.layout i).val))
      rw [if_pos hi]
      simp [swapped,neg]
    · change swapped D v w (high D.layout i) (mid D.layout 1) =
        if (high D.layout i).val = 0 then -1 else -(-1 * alt (p-(high D.layout i).val))
      rw [if_neg ((high_grid D).inner i).1.ne',hh]
      simp [swapped,neg]

theorem new_of_pattern {w : Sign (p+1)} (hs : IsSign w) (hw : Pattern (-1) w) : New w := by
  refine ⟨hs,?_⟩
  intro i j hij h
  by_cases hj : j.val < p
  · rw [hw.inner i j hij hj h,neg_one_mul]
  · have he : j = Fin.last p := Fin.ext (by simp; omega)
    subst j
    rw [hw.last i (by omega)]
    simp only [Fin.val_last, Nat.sub_self, alt_if]
    split_ifs <;> norm_num <;> omega

def u (t : ℚ) := A t*t + C t*t^2
def v (t : ℚ) := t*C t
def w (t : ℚ) := A t*t - C t*t^2
def r (t : ℚ) := A t*t^2 + t - C t*t^2
def q (t : ℚ) := -A t*t^2 + t - C t*t^2
def firstL (t e : ℚ) := if e = 1 then w t else q t
def secondL (t e : ℚ) := if e = 1 then -q t else -w t

theorem old_right (ht : 0 < t) (hu : t ≤ 1/4) (s : ℚ) {y : ℕ}
    (hy : y = 1 ∨ y = 2) :
    field t (edge t 1 s) (1*s) y = s*v t := by
  have h1 : 1-t^2 ≠ 0 := by nlinarith
  have h2 : 1-t ≠ 0 := by linarith
  rcases hy with rfl|rfl <;> norm_num [field,edge,S,v,C] <;> field_simp <;> ring

theorem new_right (ht : 0 < t) (hu : t ≤ 1/4) :
    field t (edge t (-1) (-1)) ((-1)*(-1)) 1 = -v t ∧
    field t (edge t (-1) 1) ((-1)*1) 2 = -u t := by
  have h1 : 1-t^2 ≠ 0 := by nlinarith
  have h2 : 1-t ≠ 0 := by linarith
  have h3 : 1+t ≠ 0 := by linarith
  constructor <;> norm_num [field,edge,T,v,C,u,A] <;> field_simp <;> ring

theorem new_left (t : ℚ) (p : ℕ) :
    field t (alt p*A t) ((-1)*(-1)) (parityStep p) = firstL t (alt p) ∧
    field t (alt p*A t) ((-1)*1) (3-parityStep p) = secondL t (alt p) := by
  by_cases h : p%2 = 0
  · rw [alt_if, if_neg (by omega)]
    constructor <;> norm_num [field,parityStep,h,firstL,secondL,w,q] <;> ring
  · rw [alt_if,if_pos (by omega)]
    constructor <;> norm_num [field,parityStep,h,firstL,secondL,w,q] <;> ring

theorem old_rows {z : Sign (p+1)} (hp : 2 ≤ p)
    (ht : 0 < t) (hu : t ≤ 1/4) (ho : Old z) :
    rows t (alt p*A t) 1 z =
      block t (-alt p*C t) (alt p*u t) (-alt p*v t)
        (within z (low (source hp).layout)) +
      block t (alt p*C t) (alt p*r t) (alt p*v t)
        (within z (high (source hp).layout)) := by
  have hstep := parityStep_step p
  have hstep' := hstep.other
  have hs : alt (parityStep p) = -alt p ∧ alt (3-parityStep p) = alt p := by
    unfold parityStep
    split_ifs with h
    · rw [alt_if p,if_neg (by omega)]
      norm_num [alt]
    · rw [alt_if p,if_pos (by omega)]
      norm_num [alt]
  have h₁ : field t (alt p*A t) (1*(-alt p)) 1 = alt p*u t := by
    simp [field,u]; ring
  have h₂ : field t (alt p*A t) (1*alt p) 2 = alt p*r t := by
    norm_num [field,r]; ring
  rw [rows_split (source hp) ht hu (old_pattern ho),
    show (source hp).x = 1 by rfl, show (source hp).y = parityStep p by rfl,
    show 3-1=2 by rfl, hs.1,hs.2,h₁,h₂,old_right ht hu _ hstep,old_right ht hu _ hstep',
    one_mul,one_mul]

theorem new_rows {z : Sign (p+1)} (hp : 2 ≤ p)
    (ht : 0 < t) (hu : t ≤ 1/4) (hw : Pattern (-1) z) :
    rows t (alt p*A t) (-1) z =
      block t (C t) (firstL t (alt p)) (-v t)
        (within z (low (target hp).layout)) +
      block t (-C t) (secondL t (alt p)) (-u t)
        (within z (high (target hp).layout)) := by
  rw [rows_split (target hp) ht hu hw,
    show (target hp).x = parityStep p by rfl, show (target hp).y = 1 by rfl,
    show 3-1=2 by rfl, show alt 1 = -1 by norm_num [alt], show alt 2 = 1 by norm_num [alt],
    (new_right ht hu).1,(new_right ht hu).2,(new_left t p).1,(new_left t p).2]
  simp

theorem is_signed {k : ℚ} {z : Sign m} (hk : k = 1 ∨ k = -1) (hz : IsSign z) :
    IsSign (fun i j => k*z i j) := by
  intro i j hij
  rcases hk with rfl | rfl <;> rcases hz i j hij with h|h <;> norm_num [h]

theorem transfer {z : Sign (p+1)} (hp : 2 ≤ p)
    (ht : 0 < t) (hu : t ≤ 1/4) (ho : Old z) :
    ∃ z' : Sign (p+1), New z' ∧ Pattern (-1) z' ∧
      scalar t (alt p) p (p/2) ((p-1)/2) ≤ endpoint t (alt p) p +
        (rows t (alt p*A t) (-1) z' - rows t (alt p*A t) 1 z) := by
  let U := within z (low (source hp).layout)
  let W := within z (high (source hp).layout)
  have he : -alt p = 1 ∨ -alt p = -1 := by
    rcases alt_sign p with h|h <;> simp [h]
  have hU : IsSign U := within_sign ho.sign (source hp).low_strict
  have hW : IsSign W := within_sign ho.sign (source hp).high_strict
  let z' := swapped (target hp) (fun i j => alt p*U i j) (fun i j => -alt p*W i j)
  have hs : IsSign z' := swapped_sign _ (is_signed (alt_sign p) hU) (is_signed he hW)
  have hw : Pattern (-1) z' := swapped_pattern (target hp) rfl _ _
  refine ⟨z',new_of_pattern hs hw,hw,?_⟩
  have hm := block_lower ht hu (alt_sign p) hU (-alt p*C t) (alt p*u t)
    (-alt p*v t) (C t) (firstL t (alt p)) (-v t)
  have hn := block_lower ht hu he hW (alt p*C t) (alt p*r t)
    (alt p*v t) (-C t) (secondL t (alt p)) (-u t)
  rw [old_rows hp ht hu ho,new_rows hp ht hu hw]
  unfold z'
  rw [within_low,within_high]
  refine le_trans (add_le_add (add_le_add_right hm (endpoint t (alt p) p)) hn) ?_
  exact le_of_eq (by unfold U W; ring)

end RCRepair
end

/- RCRepairEnd -/
section
namespace RCRepair
open RCWing RCEnergy RCRow
variable {p : ℕ} {t a : ℚ} {u w : Sign (p+1)}

private def inside (p : ℕ) (i : Fin (p-1)) : Fin (p+1) := ⟨i.val+1,by omega⟩

private theorem inside_bounds (i : Fin (p-1)) :
    0 < (inside p i).val ∧ (inside p i).val < p := by
  unfold inside
  simp only
  omega

private theorem split_ends (hp : 2 ≤ p) (f : Fin (p+1) → ℚ) :
    (∑ i, f i) = f 0 + f (Fin.last p) + ∑ i : Fin (p-1), f (inside p i) := by
  cases p with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    change f 0 + ((∑ i : Fin m, f (inside (m+1) i)) + f (Fin.last (m+1))) = _
    rw [add_comm (∑ i : Fin m, f (inside (m+1) i)), ← add_assoc]
    rfl

private theorem alt_prev (hp : 2 ≤ p) : alt (p-1) = -alt p := by
  rw [alt_if,alt_if]
  split_ifs <;> norm_num <;> omega

private theorem geo_alt (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4) :
    (∑ i : Fin (p-1), t^i.val * alt i.val) = (1+alt p*t^(p-1))*T t := by
  simpa only [alt_prev hp,mul_one,zero_add,mul_zero,neg_mul,sub_neg_eq_add] using
    geoPair ht hu (p-1) 0 1

private theorem left_change (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4)
    (ho : Pattern 1 u) (hw : Pattern (-1) w) :
    (alt p * A t) * (Q t 0 w 0 - Q t 0 u 0) =
      -2*A t*T t*(1+alt p*t^(p-1)) := by
  have hx : Q t 0 w 0 - Q t 0 u 0 =
      (-2 * alt p) * ∑ i : Fin (p-1), t^i.val * alt i.val := by
    unfold Q
    rw [split_ends hp,split_ends hp,hw.last 0 (by simp; omega),ho.last 0 (by simp; omega)]
    simp only [Fin.val_zero,ite_true,ite_false,lt_self_iff_false,zero_mul,zero_add,
        zero_sub,neg_sub_neg,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := inside_bounds i
    have hb : (0 : Fin (p+1)) < inside p i := hi.1
    have hs : alt (p-(inside p i).val) = -(alt p * alt i.val) := by
      have hx : alt (p-(inside p i).val) * alt i.val = -alt p := by
        rw [← alt_prev hp]
        unfold alt
        rw [← pow_add, show p - (inside p i).val + i.val = p-1 by
          simp only [inside]; omega]
      rcases alt_sign i.val with h|h <;> rw [h] at hx ⊢ <;> linarith
    rw [if_pos hb,if_pos hb,ho.inner 0 _ hb hi.2 (.inr rfl),hw.inner 0 _ hb hi.2 (.inr rfl),hs]
    simp only [inside, Nat.sub_zero, Nat.add_sub_cancel]
    ring
  rw [hx,geo_alt hp ht hu]
  rcases alt_sign p with h|h <;> rw [h] <;> ring

private theorem right_change (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4)
    (ho : Pattern 1 u) (hw : Pattern (-1) w) (a : ℚ) :
    P t a u (Fin.last p) - P t a w (Fin.last p) =
      2*T t*(1+alt p*t^(p-1)) := by
  have hx : P t a u (Fin.last p) - P t a w (Fin.last p) =
      2 * ∑ i : Fin (p-1), t^i.val * alt i.val := by
    unfold P
    rw [split_ends hp,split_ends hp,ho.last 0 (by simp; omega),hw.last 0 (by simp; omega)]
    simp only [Fin.val_zero,ite_true,ite_false,lt_self_iff_false,add_zero,add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp (Fin.revPerm (n:=p-1)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.revPerm_apply]
    have hi := inside_bounds i.rev
    have hb : inside p i.rev < Fin.last p := hi.2
    have he : p - (inside p i.rev).val = i.val+1 := by
      simp only [inside, Fin.val_rev]; omega
    rw [if_pos hb, if_pos hb, ho.last _ hi.2, hw.last _ hi.2,if_neg hi.1.ne',if_neg hi.1.ne',
      Fin.val_last, he,Nat.add_sub_cancel,alt,alt,pow_succ]
    ring
  rw [hx,geo_alt hp ht hu]
  ring

private def extra (t : ℚ) (i : Fin (p+1)) :=
  t^(p-i.val) * (S t*T t + alt (p-i.val) * (T t)^2)

private theorem extra_sum (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4) :
    (∑ i : Fin (p-1), extra t (inside p i)) =
    t*T t*((S t)^2*(1-t^(p-1))-(T t)^2*(1+alt p*t^(p-1))) := by
  calc
    _ = t * ∑ i : Fin (p-1), t^i.val * (S t*T t + alt i.val * (-(T t)^2)) := by
      rw [← Equiv.sum_comp (Fin.revPerm (n:=p-1)),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.revPerm_apply,extra,show p - (inside p i.rev).val = i.val+1 by
        simp only [inside, Fin.val_rev]; omega]
      simp only [alt,pow_succ]
      ring
    _ = _ := by rw [geoPair ht hu,alt_prev hp]; ring

private def chunk (t a : ℚ) (u w : Sign (p+1)) (i : Fin (p+1)) :=
  P t a w i * Q t 0 w i - P t a u i * Q t 0 u i +
    t^(p-i.val) *
      (if i.val = 0 then 0 else if i.val = p then T t * (P t a u i - P t a w i) else
        S t * (-(alt (p-i.val) * P t a u i) + T t) +
        T t * (alt (p-i.val) * (-(alt (p-i.val) * P t a w i) + T t)))

private theorem F_sum (t a : ℚ) (u w : Sign (p+1)) :
    F t a u w = ∑ i : Fin (p+1), chunk t a u w i := by
  have h0 (z : Sign (p+1)) : H t a 0 z = ∑ i, P t a z i * Q t 0 z i := by
    rw [RCProduct.sum_PQ]
    simp
  rw [F,h0,h0,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  rfl

private theorem chunk_first (t a : ℚ) (u w : Sign (p+1)) :
    chunk t a u w 0 = a * (Q t 0 w 0 - Q t 0 u 0) := by
  simp [chunk,P_first t a w (i:=0) rfl,P_first t a u (i:=0) rfl,mul_sub]

private theorem chunk_last (hp : 2 ≤ p) (t a : ℚ) (u w : Sign (p+1)) :
    chunk t a u w (Fin.last p) = T t * (P t a u (Fin.last p) - P t a w (Fin.last p)) := by
  simp [chunk,Q_last t 0 w (i:=Fin.last p) rfl,Q_last t 0 u (i:=Fin.last p) rfl,
    show p ≠ 0 by omega]

private theorem inner_chunk (t a : ℚ) (u w : Sign (p+1)) (i : Fin (p+1))
    (hi : 0 < i.val ∧ i.val < p) :
    chunk t a u w i = extra t i + (row t a (-1) w i - row t a 1 u i) := by
  have hQ (z : Sign (p+1)) (b : ℚ) :
      Q t b z i = Q t 0 z i + b*t^(p-i.val) := by
    unfold Q; rw [Nat.add_sub_cancel]; ring
  simp only [chunk, extra, row, if_neg hi.1.ne', if_neg hi.2.ne, if_pos hi, edge,
    if_neg (by decide : (-1:ℚ) ≠ 1), ite_true]
  rw [hQ w (-T t), hQ u (alt (p-i.val) * S t)]
  rcases alt_sign (p-i.val) with h|h <;> rw [h] <;> ring

private theorem rows_inner (hp : 2 ≤ p) (t a d : ℚ) (z : Sign (p+1)) :
    rows t a d z = ∑ i : Fin (p-1), row t a d z (inside p i) := by
  rw [rows,split_ends hp]
  have h0 : row t a d z 0 = 0 := by simp [row]
  have hp' : row t a d z (Fin.last p) = 0 := by simp [row]
  rw [h0,hp',zero_add,zero_add]

theorem F_eq {p : ℕ} {t : ℚ} {u w : Sign (p+1)} (hp : 2 ≤ p)
    (ht : 0 < t) (hu : t ≤ 1/4) (ho : Old u) (hw : Pattern (-1) w) :
    F t (alt p * A t) u w = endpoint t (alt p) p +
      (rows t (alt p*A t) (-1) w - rows t (alt p*A t) 1 u) := by
  have hf (a : ℚ) :
      (∑ i : Fin (p-1), chunk t a u w (inside p i)) =
        (∑ i : Fin (p-1), extra t (inside p i)) + (rows t a (-1) w - rows t a 1 u) := by
    rw [rows_inner hp,rows_inner hp,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => inner_chunk t a u w _ (inside_bounds i)
  rw [F_sum,split_ends hp,chunk_first,chunk_last hp,hf,
    left_change hp ht hu (old_pattern ho) hw,right_change hp ht hu (old_pattern ho) hw,
    extra_sum hp ht hu,endpoint]
  ring

end RCRepair
end

/- RCFold -/
section
namespace RCRow
open RCEnergy RCWing RCPrefix

variable {p h : ℕ} {t α β : ℚ}

def center (p h : ℕ) : Fin (p+1+(h+1)) := Fin.castAdd (h+1) (Fin.last p)

@[simp] theorem center_val (p h : ℕ) : (center p h).val = p := rfl

variable {z : Sign (p+1+(h+1))}

theorem old_front (ha : Admissible t α β) (hz : Maximal t α β z)
    (hp : Isolated z (center p h)) : Old (front (d:=p+1) (h:=h+1) z) where
  sign := front_sign hz.1
  forced i j hij hj he := by
    rw [alt_if]
    exact left_forced ha hz hp.rise hp.earlier
      (i := Fin.castAdd (h+1) i) (j := Fin.castAdd (h+1) j) hij hj he
  center i hi := left_incident ha hz hp (i := Fin.castAdd (h+1) i) hi

theorem New.lower {w : Sign (p+1)} (hw : New w) (ha : Admissible t α β)
    (i : Fin (p+1)) (hi : 0 < i.val) :
    T t ≤ -(alt (p-i.val) * P t α w i) := by
  have hs : -alt (p-i.val) = 1 ∨ -alt (p-i.val) = -1 := by
    rcases alt_sign (p-i.val) with hx|hx <;> simp [hx]
  have hx := alternating_lower ha hw.sign hi _ hs i.val (by
    intro j hj he
    rw [hw.forced j i hj (by omega)]
    rcases hs with hv|hv <;> rw [hv] <;> norm_num)
  rw [if_pos (by omega), neg_mul] at hx
  exact hx.le

theorem back_lower (ha : Admissible t α β) (hz : Maximal t α β z)
    (hp : Isolated z (center p h)) (j : Fin h) :
    T t ≤ alt j.val * Q t β (back (d:=p+1) z) j.castSucc := by
  let b := Fin.natAdd (p+1) j.castSucc
  have hb : b.val = p+1+j.val := rfl
  have hi : 0 < b.rev.val := by rw [Fin.val_rev]; omega
  have hc : center p h < b := by rw [Fin.lt_def, center_val]; omega
  have hw := ordinary_left_bound (mirror_admissible ha) (mirror_maximal hz)
    hp.mirror.rise hp.mirror.earlier hi (Fin.rev_lt_rev.mpr hc)
  rw [mirror_P, ← alt_if, show (center p h).rev.val - b.rev.val = j.val+1 by
      rw [Fin.val_rev, Fin.val_rev, center_val]; omega] at hw
  rw [← Q_back]
  change T t ≤ alt j.val * Q t β z b
  simpa only [alt, pow_succ, mul_neg_one, neg_mul_neg] using hw.le

def value (t α : ℚ) (u w : Sign (p+1)) (i : Fin (p+1)) : ℚ :=
  if i.val = 0 then 0 else if i.val = p then T t * (P t α u i - P t α w i) else
    S t * (-(alt (p-i.val) * P t α u i) + T t) +
    T t * (alt (p-i.val) * (-(alt (p-i.val) * P t α w i) + T t))

def coeff (i : Fin (p+1)) : ℚ :=
  if i.val = 0 then 0 else alt (p - i.val)

private theorem same_sign_le' {X b : ℚ} (hb : b = 1 ∨ b = -1) : b*X ≤ |X| := by
  rcases hb with rfl|rfl
  · rw [one_mul]; exact le_abs_self X
  · rw [neg_one_mul]; exact neg_le_abs X

theorem row_ge (ha : Admissible t α β) (hu : t ≤ 1/4) (hz : Maximal t α β z)
    (hp : Isolated z (center p h)) {w : Sign (p+1)} (hw : New w) (i : Fin (p+1)) :
    value t α (front z) w i + t^h * (2 * coeff i * (β-alt h*(T t)^2)) ≤
      row t α β (front z) w (back z) (across z) i := by
  have he : Q t β (back (d:=p+1) z) (Fin.last h) = β :=
    Q_last _ _ _ (by simp)
  by_cases hi : i.val = 0
  · rw [value, coeff, if_pos hi, if_pos hi]
    simp only [mul_zero, zero_mul, add_zero]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (pow_nonneg ha.1.le _)
    rw [P_first t α _ hi, P_first t α _ hi]
    exact sub_nonneg.mpr (same_sign_le' (across_sign hz.1 i j))
  have hW := hw.lower ha i (by omega)
  rw [value, coeff, if_neg hi, if_neg hi]
  by_cases hc : i.val = p
  · rw [if_pos hc]
    have hi' : i = Fin.last p := Fin.ext hc
    subst i
    simp only [Fin.val_last, Nat.sub_self, alt, pow_zero, mul_one]
    have hc₀ : P t α (front (d:=p+1) z) (Fin.last p) ≤ T t := by
      rw [← P_front]
      exact (center_left_lt ha hz hp.rise hp.earlier).le
    simp only [Fin.val_last, Nat.sub_self, alt, pow_zero, one_mul] at hW
    apply center_row ha.1 hu hc₀ hW (Q t β (back z)) (across z (Fin.last p)) _ _ he
    · intro j
      change z (center p h) (Fin.natAdd (p+1) j.castSucc) = _
      rw [right_incident ha hz hp (by simp only [Fin.lt_def, center_val, Fin.val_natAdd]; omega),
        alt_if]
      split
      next hj =>
        simp only [center_val, Fin.val_natAdd, Fin.val_castSucc] at hj
        rw [if_neg (by omega)]
      next hj =>
        simp only [center_val, Fin.val_natAdd, Fin.val_castSucc] at hj
        rw [if_pos (by omega)]
    · change z (center p h) (Fin.natAdd (p+1) (Fin.last h)) = _
      rw [right_incident ha hz hp (by simp only [Fin.lt_def, center_val, Fin.val_natAdd]; omega)]
      split
      next hj =>
        simp only [center_val, Fin.val_natAdd, Fin.val_last] at hj
        omega
      next => rfl
  · rw [if_neg hc]
    have hi' : Fin.castAdd (h+1) i < center p h := by
      rw [Fin.lt_def, Fin.val_castAdd, center_val]
      omega
    have hx := ordinary_left_bound ha hz hp.rise hp.earlier
      (i:=Fin.castAdd (h+1) i) (by rw [Fin.val_castAdd]; omega) hi'
    rw [P_front, center_val, Fin.val_castAdd, ← alt_if] at hx
    exact ordinary_row ha.1 hu (alt_sign _) hx.le hW (Q t β (back z)) (across z i)
      (back_lower ha hz hp) (across_sign hz.1 i) he
      (ha.2.2.2.trans (A_lt_T ha.1 ha.2.1).le)

def W (p : ℕ) (t : ℚ) := (1-(-t)^p)*T t

theorem coeff_sum (p : ℕ) (ht : 0 < t) :
    (∑ i : Fin (p+1), t^(p-i.val) * coeff i) = W p t := by
  rw [Fin.sum_univ_succ]
  have he (i : Fin p) : t^(p-i.succ.val) * coeff i.succ = (-t)^i.rev.val := by
    simp only [coeff, Fin.val_succ, Nat.add_one_ne_zero, if_false, alt, Fin.val_rev]
    rw [neg_pow t, mul_comm]
  simp only [he]
  simp only [coeff, Fin.val_zero, if_true, mul_zero, zero_add]
  have hrev : (∑ i : Fin p, (-t)^i.rev.val) = ∑ i : Fin p, (-t)^i.val :=
    Equiv.sum_comp Fin.revPerm (fun i : Fin p => (-t)^i.val)
  rw [hrev, geom p (-t) (by linarith), sub_neg_eq_add]
  rfl

theorem W_bounds (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4) :
    1-t ≤ W p t ∧ W p t ≤ 1-t+t^2 := by
  have hv : 0 < 1+t := by linarith
  have hm : (-t)^p ≤ t^2 := by
    have hpow := pow_le_pow_of_le_one ht.le (show t ≤ 1 by linarith) hp
    rw [neg_pow]
    rcases alt_sign p with he|he <;> unfold alt at he <;> rw [he] <;>
      linarith [pow_nonneg ht.le p]
  have hn : -(t^3) ≤ (-t)^p := by
    by_cases he : p = 2
    · rw [he]
      linarith [sq_nonneg (-t), pow_nonneg ht.le 3]
    have hpow := pow_le_pow_of_le_one ht.le (show t ≤ 1 by linarith)
      (show 3 ≤ p by omega)
    rw [neg_pow]
    rcases alt_sign p with he|he <;> unfold alt at he <;> rw [he] <;>
      linarith [pow_nonneg ht.le p]
  rw [W, T, ← mul_div_assoc, mul_one, le_div_iff₀ hv, div_le_iff₀ hv]
  constructor <;> linarith

theorem old_last {u : Sign (p+1)} (ho : Old u) (hp : 2 ≤ p) :
    RCSymmetry.last u (by omega) = 1 := by
  let i : Fin (p+1) := ⟨p+1-2, by omega⟩
  have hv : i.val = p-1 := by dsimp [i]; omega
  have he : (⟨p+1-1, by omega⟩ : Fin (p+1)) = Fin.last p := Fin.ext (by simp)
  unfold RCSymmetry.last
  rw [he]
  change u i (Fin.last p) = 1
  rw [ho.center i (by omega), if_pos (by omega)]

theorem new_last {w : Sign (p+1)} (hw : New w) (hp : 2 ≤ p) :
    RCSymmetry.last w (by omega) = -1 := by
  let i : Fin (p+1) := ⟨p+1-2, by omega⟩
  have hv : i.val = p-1 := by dsimp [i]; omega
  have he : (⟨p+1-1, by omega⟩ : Fin (p+1)) = Fin.last p := Fin.ext (by simp)
  unfold RCSymmetry.last
  rw [he]
  change w i (Fin.last p) = -1
  rw [hw.forced i _ (by rw [Fin.lt_def, Fin.val_last]; omega)
      (.inl (by rw [Fin.val_last]; omega))]
  simp [alt]

theorem R_diff {u w : Sign (p+1)} (ho : Old u) (hw : New w)
    (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4) :
    -4 ≤ RCSymmetry.R t w - RCSymmetry.R t u ∧
    RCSymmetry.R t w - RCSymmetry.R t u ≤ 0 := by
  have h₁ := RCSymmetry.R_error ht.le hu ho.sign (by omega)
  have h₂ := RCSymmetry.R_error ht.le hu hw.sign (by omega)
  rw [old_last ho hp, abs_le] at h₁
  rw [new_last hw hp, abs_le] at h₂
  constructor <;> linarith

theorem finite_compare (ha : Admissible t α β) (hu : t ≤ 1/4) (hz : Maximal t α β z)
    (hp : Isolated z (center p h)) {w : Sign (p+1)} (hw : New w) :
    F t α (front z) w +
      t^h * (β * (2 * W p t + t * (RCSymmetry.R t w - RCSymmetry.R t (front z))) -
        2 * W p t * alt h * (T t)^2) ≤ 0 := by
  have he := RCPrefix.compare (d:=p+1) (h:=h+1) (by omega) (by omega) hz hw.sign
  rw [pow_succ t h, Nat.add_sub_cancel] at he
  have hg := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin (p+1)) _ =>
    mul_le_mul_of_nonneg_left (row_ge ha hu hz hp hw i) (pow_nonneg ha.1.le (p-i.val)))
  have hg' : (∑ i : Fin (p+1), t^(p-i.val) * value t α (front z) w i) +
      t^h * (2 * W p t * (β-alt h*(T t)^2)) ≤
      ∑ i : Fin (p+1), t^(p-i.val) * row t α β (front z) w (back z) (across z) i := by
    refine le_trans (le_of_eq ?_) hg
    rw [← coeff_sum p ha.1]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change H t α 0 w - H t α 0 (front z) +
      (∑ i : Fin (p+1), t^(p-i.val) * value t α (front z) w i) + _ ≤ 0
  linarith only [he, hg']

def Err (t : ℚ) := 2 * t^4 * (1-t+t^2) * (A t + (T t)^2)

theorem A_tilt (ht : 0 < t) (hu : t ≤ 1/4) : A t - (T t)^2 ≤ t*(A t + (T t)^2) := by
  have h₁ : (1-t)*A t = 1-2*t := by
    unfold A
    exact mul_div_cancel₀ _ (by linarith)
  have h₂ : (1+t)*(T t)^2 = T t := by
    rw [pow_two, ← mul_assoc]
    have he : (1+t)*T t = 1 := mul_div_cancel₀ 1 (by linarith)
    rw [he, one_mul]
  have h₃ : 1-2*t ≤ T t := by
    rw [T, le_div_iff₀ (by linarith)]
    nlinarith
  linarith

theorem price (ht : 0 < t) (hu : t ≤ 1/4) (hb : |β| ≤ A t)
    (hp : 2 ≤ p) (hh : 3 ≤ h) {r : ℚ} (hr : -4 ≤ r ∧ r ≤ 0) :
    -(t^h * (β * (2 * W p t + t*r) - 2 * W p t * alt h * (T t)^2)) ≤ Err t := by
  obtain ⟨hl, hh'⟩ := W_bounds hp ht hu
  have ha : 0 ≤ A t := (abs_nonneg β).trans hb
  have hc : 0 ≤ 2*W p t+t*r := by
    linarith [mul_le_mul_of_nonneg_left hr.1 ht.le]
  have hw : 0 ≤ W p t := by linarith
  have ht' := pow_nonneg ht.le h
  have h₁ : -β * (2*W p t + t*r) ≤ A t * (2*W p t) := by
    refine le_trans (mul_le_mul_of_nonneg_right ((neg_le_abs β).trans hb) hc) ?_
    exact mul_le_mul_of_nonneg_left (by linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hr.2]) ha
  have h₂ : t^h * (A t + alt h * (T t)^2) ≤ t^4 * (A t + (T t)^2) := by
    by_cases hs : h = 3
    · subst h
      have he : alt 3 = -1 := by norm_num [alt]
      rw [he, neg_one_mul, ← sub_eq_add_neg]
      exact le_trans (mul_le_mul_of_nonneg_left (A_tilt ht hu) ht')
        (le_of_eq (by ring))
    have hv : t^h ≤ t^4 :=
      pow_le_pow_of_le_one ht.le (by linarith) (by omega)
    have hs' : alt h * (T t)^2 ≤ (T t)^2 := by
      rcases alt_sign h with h'|h' <;> rw [h'] <;> linarith [sq_nonneg (T t)]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hs' _) ht')
      (mul_le_mul_of_nonneg_right hv (by positivity))
  unfold Err
  have h₃ := mul_le_mul_of_nonneg_left h₁ ht'
  have h₄ := mul_le_mul_of_nonneg_left h₂ hw
  have h₅ := mul_le_mul_of_nonneg_right hh' (show 0 ≤ t^4*(A t + (T t)^2) by positivity)
  linarith only [h₃,h₄,h₅]

theorem gain_bound (ha : Admissible t α β) (hu : t ≤ 1/4) (hz : Maximal t α β z)
    (hp : Isolated z (center p h)) (hh : 3 ≤ h) {w : Sign (p+1)} (hw : New w) :
    F t α (front z) w ≤ Err t := by
  have hp' : 2 ≤ p := (hp.distances ha hz).1
  have hr := R_diff (old_front ha hz hp) hw hp' ha.1 hu
  linarith only [finite_compare ha hu hz hp hw, price ha.1 hu ha.2.2.2 hp' hh hr]

end RCRow
end

/- RCTiny -/
section
namespace RCTiny
open RCEnergy RCSymmetry RCWing

variable {t a b : ℚ}

set_option maxHeartbeats 1600000 in
private theorem slack_hi (h : Admissible t a b) : 0 ≤ 1 - 2*t - (1-t)*a := by
  have hp : 0 < 1-t := by linarith [h.2.1]
  have hx := (le_div_iff₀ hp).mp (abs_le.mp h.2.2.1).2
  linarith

set_option maxHeartbeats 1600000 in
private theorem slack_lo (h : Admissible t a b) : 0 ≤ 1 - 2*t + (1-t)*a := by
  have hp : 0 < 1-t := by linarith [h.2.1]
  have hx := (le_div_iff₀ hp).mp (neg_le_abs a |>.trans h.2.2.1)
  linarith

set_option maxHeartbeats 1600000 in
private theorem slack_right (h : Admissible t a b) : 0 ≤ 1 - 2*t + (1-t)*b := by
  have hp : 0 < 1-t := by linarith [h.2.1]
  have hx := (le_div_iff₀ hp).mp (neg_le_abs b |>.trans h.2.2.2)
  linarith

set_option maxHeartbeats 1600000 in
private theorem step_bound (ht : 0 < t) (hu : t ≤ 1/4) (j : ℕ) :
    t ^ (j+1) ≤ (1/4 : ℚ) ^ (j+1) :=
  pow_le_pow_left₀ ht.le hu _

set_option maxHeartbeats 1600000 in
private theorem signed_bounds {n : ℕ} {z : Sign n} (hz : IsSign z) (i j : Fin n)
    (hij : i < j) : 0 ≤ 1 + z i j ∧ 0 ≤ 1 - z i j := by
  rcases hz i j hij with hs | hs <;> norm_num [hs]
set_option maxHeartbeats 1600000 in
private theorem sum5 (g : Fin 5 → ℚ) : (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]
  rfl

private def w5 (i j : Fin 5) : ℚ :=
  if i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 3 ∨ i = 2 ∧ j = 3 ∨ i = 2 ∧ j = 4
  then 1 else -1

set_option maxHeartbeats 1600000 in
private theorem valid5 : IsSign w5 := by
  intro i j _
  unfold w5
  split <;> simp

set_option maxHeartbeats 1600000 in
theorem tiny22 {z : Sign 5} (h : Admissible t a b) (hu : t ≤ 1/4)
    (hz : Maximal t a b z) (hp : Isolated z 2) : False := by
  have h01 : z 0 1 = -1 :=
    left_forced h hz hp.rise hp.earlier (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have h02 : z 0 2 = -1 :=
    left_incident h hz hp (i := 0) (by decide)
  have h12 : z 1 2 = 1 :=
    left_incident h hz hp (i := 1) (by decide)
  have h23 : z 2 3 = 1 :=
    right_incident h hz hp (i := 3) (by decide)
  have h24 : z 2 4 = -1 :=
    right_incident h hz hp (i := 4) (by decide)
  have h34 : z 3 4 = -1 :=
    right_forced h hz hp (i := 3) (j := 4) (by decide) (by decide) (by decide)
  have hty1 : Valley z 1 := ⟨0, 2, rfl, rfl, h01, h12⟩
  have hty3 : Peak z 3 := ⟨2, 4, rfl, rfl, h23, h34⟩
  have h03 : z 0 3 = 1 :=
    terminal_peak h hz (i := 0) (j := 3) (by decide) (by unfold Terminal; decide) hty3
  have h13 : z 1 3 = 1 :=
    valley_peak h hz (i := 1) (j := 3) (by decide) hty1 hty3
  have h14 : z 1 4 = 1 :=
    valley_terminal h hz (i := 1) (j := 4) (by decide) hty1 (by unfold Terminal; decide)
  let x := z 0 4
  have he : (1-t) * (H t a b w5 - H t a b z) =
    4*t^2*(3-5*t+t^2) + (1-2*t)*(1+x)*2*t^3 +
    (1-2*t-(1-t)*a)*(2*(1-t-t^2-t^3)+t^3*(1-x)) +
    (1-2*t+(1-t)*b)*(2*t*(1-3*t)+t^3*(1-x)) := by
    simp only [H, sum5]
    norm_num [Fin.lt_def, Fin.val_ofNat]
    simp only [h01, h02, h03, h12, h13, h14, h23, h24, h34]
    simp +decide only [w5, if_true, if_false]
    dsimp only [x]
    ring
  have ht := h.1
  have hq : 0 < 1-t := by linarith
  have hr : 0 ≤ 1-2*t := by linarith
  obtain ⟨hx₁, hx₂⟩ : 0 ≤ 1 + x ∧ 0 ≤ 1 - x := signed_bounds hz.1 0 4 (by decide)
  have h₁ : 0 < 3-5*t+t^2 := by linarith [sq_nonneg t]
  have h₂ : 0 ≤ 1-t-t^2-t^3 := by linarith [step_bound ht hu 1, step_bound ht hu 2]
  have h₃ : 0 ≤ 1-3*t := by linarith
  have h₄ := slack_hi h
  have h₅ := slack_right h
  have hg : 0 < (1-t) * (H t a b w5 - H t a b z) := by
    rw [he]
    positivity
  exact (not_lt_of_ge (hz.2 _ valid5)) (sub_pos.mp (pos_of_mul_pos_right hg hq.le))

set_option maxHeartbeats 1600000 in
private theorem sum6 (g : Fin 6 → ℚ) : (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]
  rfl

private def w6 (i j : Fin 6) : ℚ :=
  if i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 3 ∨ i = 2 ∧ j = 3 ∨ i = 2 ∧ j = 5 ∨ i = 4 ∧ j = 5
  then 1 else -1

set_option maxHeartbeats 1600000 in
private theorem valid6 : IsSign w6 := by
  intro i j _
  unfold w6
  split <;> simp

set_option maxHeartbeats 1600000 in
theorem tiny23 {z : Sign 6} (h : Admissible t a b) (hu : t ≤ 1/4)
    (hz : Maximal t a b z) (hp : Isolated z 2) : False := by
  have h01 : z 0 1 = -1 :=
    left_forced h hz hp.rise hp.earlier (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have h02 : z 0 2 = -1 :=
    left_incident h hz hp (i := 0) (by decide)
  have h12 : z 1 2 = 1 :=
    left_incident h hz hp (i := 1) (by decide)
  have h23 : z 2 3 = 1 :=
    right_incident h hz hp (i := 3) (by decide)
  have h24 : z 2 4 = -1 :=
    right_incident h hz hp (i := 4) (by decide)
  have h25 : z 2 5 = -1 :=
    right_incident h hz hp (i := 5) (by decide)
  have h34 : z 3 4 = -1 :=
    right_forced h hz hp (i := 3) (j := 4) (by decide) (by decide) (by decide)
  have h35 : z 3 5 = -1 :=
    right_forced h hz hp (i := 3) (j := 5) (by decide) (by decide) (by decide)
  have h45 : z 4 5 = 1 :=
    right_forced h hz hp (i := 4) (j := 5) (by decide) (by decide) (by decide)
  have hty1 : Valley z 1 := ⟨0, 2, rfl, rfl, h01, h12⟩
  have hty3 : Peak z 3 := ⟨2, 4, rfl, rfl, h23, h34⟩
  have hty4 : Valley z 4 := ⟨3, 5, rfl, rfl, h34, h45⟩
  have h03 : z 0 3 = 1 :=
    terminal_peak h hz (i := 0) (j := 3) (by decide) (by unfold Terminal; decide) hty3
  have h04 : z 0 4 = -1 :=
    terminal_valley h hz (i := 0) (j := 4) (by decide) (by unfold Terminal; decide) hty4
  have h13 : z 1 3 = 1 :=
    valley_peak h hz (i := 1) (j := 3) (by decide) hty1 hty3
  have h15 : z 1 5 = 1 :=
    valley_terminal h hz (i := 1) (j := 5) (by decide) hty1 (by unfold Terminal; decide)
  let x := z 0 5
  let y := z 1 4
  have he : (1-t) * (H t a b w6 - H t a b z) =
    4*t^3*(2-4*t+t^2) + (1-2*t)*(2*(1+x)*t^4+2*(1+y)*t^3) +
    (1-2*t-(1-t)*a)*(2*(1-t-t^2-t^3-t^4)+(1-x)*t^4+(1-y)*t^3) +
    (1-2*t+(1-t)*b)*(t^2*2*(1-4*t)+(1-x)*t^4+(1-y)*t^3) := by
    simp only [H, sum6]
    norm_num [Fin.lt_def, Fin.val_ofNat]
    simp only [h01, h02, h03, h04, h12, h13, h15, h23, h24, h25,
      h34, h35, h45]
    simp +decide only [w6, if_true, if_false]
    dsimp only [x, y]
    ring
  have ht := h.1
  have hq : 0 < 1-t := by linarith
  have hr : 0 ≤ 1-2*t := by linarith
  obtain ⟨hx₁, hx₂⟩ : 0 ≤ 1 + x ∧ 0 ≤ 1 - x := signed_bounds hz.1 0 5 (by decide)
  obtain ⟨hy₁, hy₂⟩ : 0 ≤ 1 + y ∧ 0 ≤ 1 - y := signed_bounds hz.1 1 4 (by decide)
  have h₁ : 0 < 2-4*t+t^2 := by linarith [sq_nonneg t]
  have h₂ : 0 ≤ 1-t-t^2-t^3-t^4 := by
    linarith [step_bound ht hu 1, step_bound ht hu 2, step_bound ht hu 3]
  have h₃ : 0 ≤ 1-4*t := by linarith
  have h₄ := slack_hi h
  have h₅ := slack_right h
  have hg : 0 < (1-t) * (H t a b w6 - H t a b z) := by
    rw [he]
    positivity
  exact (not_lt_of_ge (hz.2 _ valid6)) (sub_pos.mp (pos_of_mul_pos_right hg hq.le))

set_option maxHeartbeats 1600000 in
private theorem sum7 (g : Fin 7 → ℚ) : (∑ i, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]
  rfl

private def w7 (i j : Fin 7) : ℚ :=
  if i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 4 ∨ i = 1 ∧ j = 2 ∨ i = 1 ∧ j = 4 ∨ i = 1 ∧ j = 6 ∨ i = 2 ∧ j = 4 ∨ i = 3 ∧ j = 4 ∨ i = 3 ∧ j = 5 ∨ i = 3 ∧ j = 6 ∨ i = 5 ∧ j = 6
  then 1 else -1

set_option maxHeartbeats 1600000 in
private theorem valid7 : IsSign w7 := by
  intro i j _
  unfold w7
  split <;> simp

set_option maxHeartbeats 1600000 in
theorem tiny33 {z : Sign 7} (h : Admissible t a b) (hu : t ≤ 1/4)
    (hz : Maximal t a b z) (hp : Isolated z 3) (hb : 0 ≤ b) : False := by
  have h01 : z 0 1 = 1 :=
    left_forced h hz hp.rise hp.earlier (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have h02 : z 0 2 = -1 :=
    left_forced h hz hp.rise hp.earlier (i := 0) (j := 2) (by decide) (by decide) (by decide)
  have h03 : z 0 3 = -1 :=
    left_incident h hz hp (i := 0) (by decide)
  have h12 : z 1 2 = -1 :=
    left_forced h hz hp.rise hp.earlier (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have h13 : z 1 3 = -1 :=
    left_incident h hz hp (i := 1) (by decide)
  have h23 : z 2 3 = 1 :=
    left_incident h hz hp (i := 2) (by decide)
  have h34 : z 3 4 = 1 :=
    right_incident h hz hp (i := 4) (by decide)
  have h35 : z 3 5 = -1 :=
    right_incident h hz hp (i := 5) (by decide)
  have h36 : z 3 6 = -1 :=
    right_incident h hz hp (i := 6) (by decide)
  have h45 : z 4 5 = -1 :=
    right_forced h hz hp (i := 4) (j := 5) (by decide) (by decide) (by decide)
  have h46 : z 4 6 = -1 :=
    right_forced h hz hp (i := 4) (j := 6) (by decide) (by decide) (by decide)
  have h56 : z 5 6 = 1 :=
    right_forced h hz hp (i := 5) (j := 6) (by decide) (by decide) (by decide)
  have hty1 : Peak z 1 := ⟨0, 2, rfl, rfl, h01, h12⟩
  have hty2 : Valley z 2 := ⟨1, 3, rfl, rfl, h12, h23⟩
  have hty4 : Peak z 4 := ⟨3, 5, rfl, rfl, h34, h45⟩
  have hty5 : Valley z 5 := ⟨4, 6, rfl, rfl, h45, h56⟩
  have h04 : z 0 4 = 1 :=
    terminal_peak h hz (i := 0) (j := 4) (by decide) (by unfold Terminal; decide) hty4
  have h05 : z 0 5 = -1 :=
    terminal_valley h hz (i := 0) (j := 5) (by decide) (by unfold Terminal; decide) hty5
  have h15 : z 1 5 = -1 :=
    peak_valley h hz (i := 1) (j := 5) (by decide) hty1 hty5
  have h16 : z 1 6 = -1 :=
    peak_terminal h hz (i := 1) (j := 6) (by decide) hty1 (by unfold Terminal; decide)
  have h24 : z 2 4 = 1 :=
    valley_peak h hz (i := 2) (j := 4) (by decide) hty2 hty4
  have h26 : z 2 6 = 1 :=
    valley_terminal h hz (i := 2) (j := 6) (by decide) hty2 (by unfold Terminal; decide)
  let x := z 0 6
  let y := z 1 4
  let u := z 2 5
  have he : (1-t) * (H t a b w7 - H t a b z) =
    2*t^3*(1-t^2) + (1-2*t)*(1-x)*t^5 + (1-y)*t^3*(2-3*t) + (1-u)*t^3*(1-2*t^2) +
    (1-2*t+(1-t)*a)*((2-4*t+2*t^2-2*(t^3+t^4+t^5))+(1+x)*t^5+(1+y)*t^3+(1+u)*t^4) +
    (1-t)*b*(t^2*(4-6*t+4*t^2-2*t^3)+(1-x)*t^5+(1-y)*t^4+(1-u)*t^3) := by
    simp only [H, sum7]
    norm_num [Fin.lt_def, Fin.val_ofNat]
    simp only [h01, h02, h03, h04, h05, h12, h13, h15, h16, h23,
      h24, h26, h34, h35, h36, h45, h46, h56]
    simp +decide only [w7, if_true, if_false]
    dsimp only [x, y, u]
    ring
  have ht := h.1
  have hq : 0 < 1-t := by linarith
  have hr : 0 ≤ 1-2*t := by linarith
  obtain ⟨hx₁, hx₂⟩ : 0 ≤ 1 + x ∧ 0 ≤ 1 - x := signed_bounds hz.1 0 6 (by decide)
  obtain ⟨hy₁, hy₂⟩ : 0 ≤ 1 + y ∧ 0 ≤ 1 - y := signed_bounds hz.1 1 4 (by decide)
  obtain ⟨hu₁, hu₂⟩ : 0 ≤ 1 + u ∧ 0 ≤ 1 - u := signed_bounds hz.1 2 5 (by decide)
  have h₁ : 0 < 1-t^2 := by linarith [step_bound ht hu 1]
  have h₂ : 0 ≤ 2-3*t := by linarith
  have h₃ : 0 ≤ 1-2*t^2 := by linarith [step_bound ht hu 1]
  have h₄ : 0 ≤ 2-4*t+2*t^2-2*(t^3+t^4+t^5) := by
    linarith [sq_nonneg t, step_bound ht hu 2, step_bound ht hu 3, step_bound ht hu 4]
  have h₅ : 0 ≤ 4-6*t+4*t^2-2*t^3 := by linarith [sq_nonneg t, step_bound ht hu 2]
  have h₆ := slack_lo h
  have hg : 0 < (1-t) * (H t a b w7 - H t a b z) := by
    rw [he]
    positivity
  exact (not_lt_of_ge (hz.2 _ valid7)) (sub_pos.mp (pos_of_mul_pos_right hg hq.le))

set_option maxHeartbeats 1600000 in
theorem tiny33_all {z : Sign 7} (h : Admissible t a b) (hu : t ≤ 1/4)
    (hz : Maximal t a b z) (hp : Isolated z 3) : False := by
  by_cases hb : 0 ≤ b
  · exact tiny33 h hu hz hp hb
  by_cases ha : a ≤ 0
  · exact tiny33 (mirror_admissible h) hu (mirror_maximal hz) hp.mirror (neg_nonneg.mpr ha)
  have hf : first z (by decide) = 1 :=
    left_forced h hz hp.rise hp.earlier (i := 0) (j := 1) (by decide) (by decide) (by decide)
  have hl : last z (by decide) = 1 :=
    right_forced h hz hp (i := 5) (j := 6) (by decide) (by decide) (by decide)
  obtain ⟨hL,hR⟩ := leading_bounds h.1.le hu hz.1 (by decide)
  rw [hf, mul_one] at hL
  rw [hl, mul_one] at hR
  have h₁ := mul_pos (lt_of_not_ge ha) (show 0 < L t z by linarith)
  have h₂ := mul_neg_of_neg_of_pos (lt_of_not_ge hb) (show 0 < R t z by linarith)
  have hd := hz.2 _ (neg_sign hz.1)
  rw [neg_eq, decompose, decompose] at hd
  linarith

set_option maxHeartbeats 1600000 in
theorem tiny {n : ℕ} {z : Sign n} {p : Fin n}
    (h : Admissible t a b) (hu : t ≤ 1/4) (hz : Maximal t a b z)
    (hp : Isolated z p) (hl : p.val ≤ 3) (hr : n-1-p.val ≤ 3) : False := by
  obtain ⟨h₁,h₂⟩ := hp.distances h hz
  have hc : n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hc with rfl | rfl | rfl
  · have he : p = 2 := Fin.ext (show p.val = 2 by omega)
    subst p
    exact tiny22 h hu hz hp
  · have he : p = 2 ∨ p = 3 := by
      have : p.val = 2 ∨ p.val = 3 := by omega
      exact this.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
    rcases he with rfl | rfl
    · exact tiny23 h hu hz hp
    · exact tiny23 (mirror_admissible h) hu (mirror_maximal hz) hp.mirror
  · have he : p = 3 := Fin.ext (show p.val = 3 by omega)
    subst p
    exact tiny33_all h hu hz hp

end RCTiny
end

/- RCExtreme -/
section
namespace RCRow
open RCEnergy RCWing RCPrefix

variable {p h : ℕ} {t α β : ℚ} {u w : Sign (p+1)}

def slope (t : ℚ) (i : Fin (p+1)) : ℚ :=
  if i.val = 0 ∨ i.val = p then 0
  else t^p * (-(S t * alt (p-i.val)) - T t)

theorem slope_identity (t a b : ℚ) (u w : Sign (p+1)) (i : Fin (p+1)) :
    t^(p-i.val) * value t a u w i - t^(p-i.val) * value t b u w i =
      slope t i * (a-b) := by
  have hu : P t a u i = P t b u i + t^i.val*(a-b) := by unfold P; ring
  have hw : P t a w i = P t b w i + t^i.val*(a-b) := by unfold P; ring
  by_cases he : i.val = 0
  · simp [value, slope, he]
  by_cases hp : i.val = p
  · simp only [value, slope, if_neg he, if_pos hp, if_pos (Or.inr hp : i.val = 0 ∨ i.val = p), hu, hw]
    ring
  have hpow : t^p = t^(p-i.val) * t^i.val := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [value, slope, if_neg he, if_neg hp, if_neg (not_or.mpr ⟨he,hp⟩), hu, hw, hpow]
  rcases alt_sign (p-i.val) with hs|hs <;> rw [hs] <;> ring

theorem F_delta (t a b : ℚ) (u w : Sign (p+1)) :
    F t a u w - F t b u w =
      (RCSymmetry.L t u - RCSymmetry.L t w + ∑ i : Fin (p+1), slope t i) * (a-b) := by
  have h (x : ℚ) : F t x u w =
      H t x 0 w - H t x 0 u +
        ∑ i : Fin (p+1), t^(p-i.val) * value t x u w i := rfl
  rw [h, h, add_sub_add_comm, ← Finset.sum_sub_distrib]
  simp only [slope_identity, ← Finset.sum_mul, RCSymmetry.decompose]
  ring

private theorem count_bound (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4) :
    ((p : ℚ)+1)*t^p ≤ 3/16 := by
  induction p, hp using Nat.le_induction with
  | base =>
    have h := pow_le_pow_left₀ ht.le hu 2
    norm_num at h ⊢
    linarith
  | succ p hp ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : ((p:ℚ)+1+1)*t ≤ (p:ℚ)+1 := by
      nlinarith [show (0:ℚ) ≤ p by positivity]
    linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg ht.le p), ih]

theorem slope_bound (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4) :
    |∑ i : Fin (p+1), slope t i| ≤ 7/16 := by
  have hs : S t ≤ 4/3 := by
    rw [S, div_le_iff₀ (by linarith)]
    linarith
  have hb (i : Fin (p+1)) : |slope t i| ≤ t^p*(7/3) := by
    unfold slope
    split
    · rw [abs_zero]; positivity
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le p)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le p)
    rw [abs_le]
    rcases alt_sign (p-i.val) with he|he <;> rw [he] <;> constructor <;>
      linarith [T_le ht, T_pos ht, S_ge ht hu]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hb i)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one]
  linarith only [count_bound hp ht hu]

theorem first_old_new (hp : 2 ≤ p) (ho : Old u) (hw : New w) :
    RCSymmetry.first u (by omega) = -alt p ∧ RCSymmetry.first w (by omega) = alt p := by
  let a : Fin (p+1) := ⟨0, by omega⟩
  let b : Fin (p+1) := ⟨1, by omega⟩
  have hab : a < b := by rw [Fin.lt_def]; exact Nat.zero_lt_succ 0
  have hv : alt p = -alt (p-b.val) := by
    have hi : b.val = 1 := rfl
    rw [hi, alt, alt, show (-1:ℚ)^p = (-1)^(p-1+1) by rw [Nat.sub_add_cancel (by omega)],
        pow_succ, mul_neg_one]
  change u a b = -alt p ∧ w a b = alt p
  rw [ho.forced a b hab (by simp [b]; omega) (.inr rfl),
    hw.forced a b hab (.inr rfl), hv, neg_neg]
  exact ⟨rfl,rfl⟩

theorem extremal (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4) (ha : |α| ≤ A t)
    (ho : Old u) (hw : New w) : F t (alt p * A t) u w ≤ F t α u w := by
  obtain ⟨he,hf⟩ := first_old_new hp ho hw
  have hl := RCSymmetry.L_error ht.le hu ho.sign (by omega)
  have hr := RCSymmetry.L_error ht.le hu hw.sign (by omega)
  have hs := slope_bound hp ht hu
  rw [he, abs_le] at hl
  rw [hf, abs_le] at hr
  rw [abs_le] at hs ha
  rw [← sub_nonpos, F_delta]
  rcases alt_sign p with e|e
  · rw [e] at hl hr ⊢
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [e] at hl hr ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem Err_lt (ht : 0 < t) (hu : t ≤ 1/4) :
    Err t < 4*t^2*(1-4*t+2*t^3)/(1-t^2)^3 := by
  have h₁ : 0 < 1-t := by linarith
  have h₂ : 0 < 1+t := by linarith
  have h₃ : 0 < 1-t^2 := by nlinarith
  have hq : 0 ≤ 1-4*t := by linarith
  have he : (A t + (T t)^2) * (1-t^2)^3 =
      (1-2*t)*(1-t)^2*(1+t)^3 + (1-t)^3*(1+t) := by
    unfold A T
    rw [show 1-t^2=(1-t)*(1+t) by ring, mul_pow]
    field_simp
  rw [lt_div_iff₀ (pow_pos h₃ 3), ← sub_pos]
  unfold Err
  rw [mul_assoc (2*t^4*(1-t+t^2)), he]
  have hp : 0 < 2*t^2*(
      8206*t^10 + 508695*t^9*(1-4*t) + 1137161*t^8*(1-4*t)^2 +
      1143585*t^7*(1-4*t)^3 + 672112*t^6*(1-4*t)^4 +
      253875*t^5*(1-4*t)^5 + 63867*t^4*(1-4*t)^6 +
      10697*t^3*(1-4*t)^7 + 1150*t^2*(1-4*t)^8 +
      72*t*(1-4*t)^9 + 2*(1-4*t)^10) := by positivity
  exact hp.trans_eq (by ring)

def Repair : Prop :=
  ∀ {p : ℕ} {t : ℚ} {u : Sign (p+1)}, 2 ≤ p → 0 < t → t ≤ 1/4 → Old u →
    ∃ w, New w ∧ 4*t^2*(1-4*t+2*t^3)/(1-t^2)^3 ≤ F t (alt p * A t) u w

theorem not_center (repair : Repair) {z : Sign (p+1+(h+1))}
    (ha : Admissible t α β) (hu : t ≤ 1/4) (hz : Maximal t α β z)
    (hp : Isolated z (center p h)) (hh : 3 ≤ h) : False := by
  have hs : 2 ≤ p := (hp.distances ha hz).1
  have ho := old_front ha hz hp
  obtain ⟨w,hw,hf⟩ := repair hs ha.1 hu ho
  have hupp := (extremal hs ha.1 hu ha.2.2.1 ho hw).trans (gain_bound ha hu hz hp hh hw)
  exact (Err_lt ha.1 hu).not_ge (hf.trans hupp)

theorem not_long_right (repair : Repair) {n : ℕ} {z : Sign n} {i : Fin n}
    (ha : Admissible t α β) (hu : t ≤ 1/4) (hz : Maximal t α β z)
    (hp : Isolated z i) (hh : 4 ≤ n-1-i.val) : False := by
  have gen : ∀ p h : ℕ, 3 ≤ h → n = p+1+(h+1) → i.val = p → False := by
    intro p h h₁ h₂ h₃
    subst n
    have he : i = center p h := Fin.ext h₃
    rw [he] at hp
    exact not_center repair ha hu hz hp h₁
  exact gen i.val (n-2-i.val) (by omega) (by omega) rfl

theorem not_isolated (repair : Repair) {n : ℕ} {z : Sign n} {i : Fin n}
    (ha : Admissible t α β) (hu : t ≤ 1/4) (hz : Maximal t α β z)
    (hp : Isolated z i) : False := by
  by_cases hr : 4 ≤ n-1-i.val
  · exact not_long_right repair ha hu hz hp hr
  by_cases hl : 4 ≤ i.val
  · exact not_long_right repair (mirror_admissible ha) hu (mirror_maximal hz)
      hp.mirror (by rw [Fin.val_rev]; omega)
  exact RCTiny.tiny ha hu hz hp (by omega) (by omega)

theorem not_unique_defect (repair : Repair) {n : ℕ} {z : Sign n} {i : Fin n}
    (ha : Admissible t α β) (hu : t ≤ 1/4) (hz : Maximal t α β z)
    (hp : Defect z i) (huniq : ∀ j, Defect z j → j = i) : False := by
  obtain ⟨_,_,_,had,hm,hi⟩ := normalize ha hz hp huniq
  exact not_isolated repair had hu hm hi

end RCRow
end

/- RCRepair -/
section
namespace RCRepair
open RCEnergy RCWing RCRow

theorem repair {p : ℕ} {t : ℚ} {z : Sign (p+1)}
    (hp : 2 ≤ p) (ht : 0 < t) (hu : t ≤ 1/4) (ho : Old z) :
    ∃ w, New w ∧ 4*t^2*(1-4*t+2*t^3)/(1-t^2)^3 ≤ F t (alt p * A t) z w := by
  obtain ⟨w,hw,hpat,hb⟩ := transfer hp ht hu ho
  refine ⟨w,hw,?_⟩
  rw [F_eq hp ht hu ho hpat]
  exact (scalar_bound hp ht hu rfl rfl).trans hb

theorem repair_all : RCRow.Repair := @repair

theorem no_unique {t α β : ℚ} {n : ℕ} {z : Sign n} {i : Fin n}
    (ha : Admissible t α β) (hu : t ≤ 1/4) (hz : Maximal t α β z)
    (hp : Defect z i) (huniq : ∀ j, Defect z j → j = i) : False :=
  not_unique_defect repair_all ha hu hz hp huniq

end RCRepair
end

/- RCMultiLoss -/
section
namespace RCMulti
open RCEnergy RCSymmetry Finset

def loss (p : ℕ) : ℚ := if p = 2 then 5/27 else 13/216

private def price (k j : ℕ) : ℚ :=
  if k < j then (j:ℚ)*(2/3)*(1/4)^(j-1) else 0

private def reserve (k j : ℕ) : ℚ :=
  if k < j then (2/3)*(4*j/3+4/9)*(1/4)^(j-1) else loss k

set_option maxHeartbeats 400000 in
private theorem price_step {k : ℕ} (hk : k=2 ∨ k=3) (j : ℕ) :
    price k j = reserve k j - reserve k (j+1) := by
  by_cases h : k < j
  · simp only [price,reserve,if_pos h,if_pos (show k < j+1 by omega)]
    rw [show j+1-1=j-1+1 by omega,pow_succ]
    push_cast
    ring
  · by_cases he : k = j
    · subst j; rcases hk with rfl|rfl <;> norm_num [price,reserve,loss]
    · simp [price,reserve,h,show ¬ k < j+1 by omega]

set_option maxHeartbeats 400000 in
private theorem prices {k : ℕ} (hk : k=2 ∨ k=3) (n : ℕ) :
    (∑ j : Fin n, price k j.val) ≤ loss k := by
  rw [Fin.sum_univ_eq_sum_range (price k)]
  simp_rw [price_step hk]
  rw [sum_range_sub']
  have hu : 0 ≤ reserve k n := by unfold reserve loss; split_ifs <;> positivity
  have hf : reserve k 0 = loss k := by simp [reserve]
  linarith

set_option maxHeartbeats 400000 in
private theorem weighted_pow {t a : ℚ} (ht : 0 < t) (ht4 : t ≤ 1/4) (ha : |a| ≤ A t)
    {m : ℕ} (hm : 1 ≤ m) : |a| * t^m ≤ (2/3) * (1/4)^m := by
  have hb : |a| * t ≤ (2/3)*(1/4) := by
    apply (mul_le_mul_of_nonneg_right ha ht.le).trans
    unfold A
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 1-4*t by linarith) (show 0 ≤ 1-3*t by linarith)]
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  rw [pow_succ',pow_succ',← mul_assoc,← mul_assoc]
  exact mul_le_mul hb (pow_le_pow_left₀ ht.le ht4 _) (by positivity) (by norm_num)

variable {n : ℕ} {t a : ℚ} {z w : Sign n} {p : Fin n}

private def lossColumn (t : ℚ) (z : Sign n) (j : Fin n) : ℚ :=
  ∑ i : Fin n, if i < j then t^(j.val-1) * z i j else 0

set_option maxHeartbeats 400000 in
private theorem column_estimate (ht : 0 < t) (ht4 : t ≤ 1/4) (ha : |a| ≤ A t)
    (hz : IsSign z) {k : ℕ} (hk : 2 ≤ k) {j : Fin n} (hj : k < j.val) :
    |a * lossColumn t z j| ≤ price k j.val := by
  have he : univ.filter (fun i => i < j) = Iio j := by ext; simp
  rw [lossColumn,← sum_filter,he,mul_sum,price,if_pos hj]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Iio j, (2/3:ℚ)*(1/4)^(j.val-1) := by
      apply sum_le_sum
      intro i hi
      have hv : |z i j| = 1 := by rcases hz i j (mem_Iio.mp hi) with h|h <;> simp [h]
      rw [abs_mul,abs_mul,hv,mul_one,abs_of_nonneg (pow_nonneg ht.le _)]
      exact weighted_pow ht ht4 ha (by omega)
    _ = _ := by rw [sum_const,Fin.card_Iio,nsmul_eq_mul,mul_assoc]

set_option maxHeartbeats 400000 in
private theorem left_loss (ht : 0 < t) (ht4 : t ≤ 1/4) (ha : |a| ≤ A t)
    (hz : IsSign z) (hw : IsSign w) (hp : 2 ≤ p.val)
    (hl : ∀ i j : Fin n, i < j → j ≤ p → w i j = z i j) :
    |a * (L t w - L t z)| ≤ 2*loss p.val := by
  let k := min p.val 3
  have hk : k = 2 ∨ k = 3 := by unfold k; omega
  have he : loss p.val = loss k := by unfold k loss; split_ifs <;> first | omega | rfl
  have hL (u : Sign n) : L t u = ∑ j, lossColumn t u j := sum_comm
  rw [hL,hL,← sum_sub_distrib,mul_sum,he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (prices hk n) (by norm_num : (0:ℚ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hj : k < j.val
  · rw [mul_sub]
    have hw' := column_estimate ht ht4 ha hw (by omega) hj
    have hz' := column_estimate ht ht4 ha hz (by omega) hj
    exact (abs_sub _ _).trans (by linarith only [hw',hz'])
  · have hjp : j ≤ p := by unfold k at hj; omega
    have hcol : lossColumn t w j = lossColumn t z j := by
      apply sum_congr rfl
      intro i _
      by_cases h : i < j
      · rw [if_pos h, if_pos h, hl i j h hjp]
      · simp [h]
    simp [hcol,price,hj]

set_option maxHeartbeats 400000 in
theorem field_loss {n : ℕ} {t α β : ℚ} {z w : Sign n} {p c : Fin n}
    (ht : Admissible t α β) (ht4 : t ≤ 1/4) (hz : IsSign z) (hw : IsSign w)
    (hp : 2 ≤ p.val) (hc : 2 ≤ n-1-c.val)
    (hl : ∀ i j : Fin n, i < j → j ≤ p → w i j = z i j)
    (hr : ∀ i j : Fin n, i < j → c ≤ i → w i j = z i j) :
    H t 0 0 w - H t 0 0 z - 2*(loss p.val + loss (n-1-c.val)) ≤
      H t α β w - H t α β z := by
  have hL := left_loss ht.1 ht4 ht.2.2.1 hz hw hp hl
  have he : c.rev.val = n-1-c.val := by simp only [Fin.val_rev]; omega
  have hR := left_loss ht.1 ht4 ht.2.2.2 (revcomp_sign hz) (revcomp_sign hw)
    (p:=c.rev) (by omega) (by
      intro i j h₁ h₂
      exact hr j.rev i.rev (Fin.rev_lt_rev.mpr h₁) (by simpa using (Fin.rev_le_rev.mpr h₂)))
  rw [L_revcomp,L_revcomp,he] at hR
  simp only [decompose,zero_mul,sub_zero,add_zero]
  linarith only [(abs_le.mp hL).2,(abs_le.mp hR).1]

end RCMulti
end

/- RCMultiScalar -/
section
namespace RCMulti
open RCEnergy RCPrefix Finset

variable {t x y a b : ℚ} {d h : ℕ}

def Spaced {n : ℕ} (z : Sign n) : Prop :=
  ∀ i j : Fin n, j.val = i.val+1 → ¬(Defect z i ∧ Defect z j)

def Band (x : ℚ) : Prop := 2/3 ≤ x ∧ x ≤ 4/3

def credit (x y : ℚ) : ℚ := (|y+x| - |y-x|) / 2

set_option maxHeartbeats 800000 in
theorem credit_neg_left (x y : ℚ) : credit (-x) y = -credit x y := by
  simp only [credit, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

set_option maxHeartbeats 800000 in
theorem credit_neg_right (x y : ℚ) : credit x (-y) = -credit x y := by
  rw [credit, credit, show -y+x = -(y-x) by ring, show -y-x = -(y+x) by ring,
    abs_neg, abs_neg]
  ring

set_option maxHeartbeats 800000 in
theorem credit_pos_eq (hx : 0 ≤ x) (hy : 0 ≤ y) : credit x y = min x y := by
  rw [credit, abs_of_nonneg (by linarith : 0 ≤ y+x)]
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (by linarith : 0 ≤ y-x), min_eq_left h]; ring
  · rw [abs_of_nonpos (by linarith : y-x ≤ 0), min_eq_right h]; ring

set_option maxHeartbeats 800000 in
theorem credit_bound (x y : ℚ) (hy : |y| ≤ 4/3) : -(4/3:ℚ) ≤ credit x y := by
  have hb := abs_add_le (2*y) (-(y+x))
  rw [show 2*y + -(y+x) = y-x by ring, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℚ)<2)] at hb
  unfold credit
  linarith

def mass (t : ℚ) (d : ℕ) (f : ℕ → ℚ) : ℚ := ∑ i ∈ range d, t^i * f i

set_option maxHeartbeats 800000 in
theorem mass_succ (t : ℚ) (d : ℕ) (f : ℕ → ℚ) :
    mass t (d+1) f = f 0 + t * mass t d (fun i => f (i+1)) := by
  rw [mass, mass, sum_range_succ', mul_sum, pow_zero, one_mul, add_comm]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [pow_succ]; ring)

set_option maxHeartbeats 800000 in
theorem mass_lower (ht : 0 < t) (ht4 : t ≤ 1/4) {c : ℚ} (hc : 0 ≤ c)
    {f : ℕ → ℚ} (hf : ∀ i, i < d → -c ≤ f i) :
    -(4/3:ℚ)*c ≤ mass t d f := by
  induction d generalizing f with
  | zero => simp [mass]; linarith
  | succ d ih =>
    have he := ih (f:=fun i => f (i+1)) fun i hi => hf _ (by omega)
    rw [mass_succ]
    nlinarith [hf 0 (by omega), mul_le_mul_of_nonneg_left he ht.le]

def column (t : ℚ) (d : ℕ) (X : ℕ → ℚ) (y : ℚ) : ℚ :=
  mass t d fun i => credit (X i) y

def gain (t : ℚ) (d h : ℕ) (X Y : ℕ → ℚ) : ℚ :=
  mass t h fun j => column t d X (Y j)

set_option maxHeartbeats 800000 in
theorem Band.nz (hx : Band x) : 0 ≤ x := by linarith [hx.1]

set_option maxHeartbeats 800000 in
theorem Band.min (hx : Band x) (hy : Band y) : Band (min x y) :=
  ⟨le_min hx.1 hy.1, le_trans (min_le_left _ _) hx.2⟩

def tier (x : ℚ) := min (1/2:ℚ) (x-1/3)

set_option maxHeartbeats 800000 in
theorem three_col (ht : 0 < t) (ht4 : t ≤ 1/4)
    (hx : Band x) (ha : Band a) (hb : Band b) (hy : Band y) :
    tier x + 1/24 ≤ credit x y + t * (credit (-a) y + t * credit b y) ∧
    credit x y + t * (credit (-a) y + t * credit b y) ≤ x - t/3 := by
  rw [credit_neg_left, credit_pos_eq hx.nz hy.nz, credit_pos_eq ha.nz hy.nz,
    credit_pos_eq hb.nz hy.nz]
  have h1 := ha.min hy
  have h2 := hb.min hy
  constructor
  · have e : tier x ≤ min x y - min a y / 4 := by
      rcases le_total x y with h|h
      · rw [min_eq_left h]; unfold tier
        linarith [min_le_right (1/2:ℚ) (x-1/3), h1.2]
      · rw [min_eq_right h]; unfold tier
        linarith [min_le_left (1/2:ℚ) (x-1/3), hy.1, min_le_right a y]
    have f : (1/4-t) * ((min a y) - (1/4+t)*(2/3)) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith [h1.1])
    linarith [mul_le_mul_of_nonneg_left h2.1 (sq_nonneg t)]
  · have e : -min a y + t * min b y ≤ -(1/3:ℚ) := by
      nlinarith [h1.1, h2.2]
    linarith [min_le_left x y, mul_le_mul_of_nonneg_left e ht.le]

set_option maxHeartbeats 800000 in
theorem three_col_neg (ht : 0 < t) (ht4 : t ≤ 1/4)
    (hx : Band x) (ha : Band a) (hb : Band b) (hy : y=0 ∨ Band y ∨ Band (-y)) :
    -(x - t/3) ≤ credit x y + t * (credit (-a) y + t * credit b y) := by
  rcases hy with rfl|h|h
  · simp [credit]; linarith [hx.1]
  · have he := (three_col ht ht4 hx ha hb h).1
    have hp : 0 ≤ tier x := le_min (by norm_num) (by linarith [hx.1])
    linarith [hx.1]
  · have he := (three_col ht ht4 hx ha hb h).2
    simp only [credit_neg_right] at he
    linarith

set_option maxHeartbeats 800000 in
theorem column_split (t : ℚ) (d : ℕ) (X : ℕ → ℚ) (y : ℚ) :
    column t (d+3) X y =
      credit (X 0) y + t * (credit (X 1) y + t * credit (X 2) y) +
        t^3 * mass t d (fun i => credit (X (i+3)) y) := by
  rw [column, mass_succ, mass_succ, mass_succ]
  ring

set_option maxHeartbeats 800000 in
theorem column_err (ht : 0 < t) (ht4 : t ≤ 1/4)
    (d : ℕ) (X : ℕ → ℚ) (y : ℚ) (hy : |y| ≤ 4/3) :
    -(1/36:ℚ) ≤ t^3 * mass t d (fun i => credit (X (i+3)) y) := by
  have hm := mass_lower ht ht4 (d:=d) (c:=4/3) (f:=fun i => credit (X (i+3)) y)
    (by norm_num) (fun i _ => credit_bound _ _ hy)
  have he := mul_le_mul_of_nonneg_left hm (pow_nonneg ht.le 3)
  linarith [pow_le_pow_left₀ ht.le ht4 3]

set_option maxHeartbeats 800000 in
theorem long_gain (ht : 0 < t) (ht4 : t ≤ 1/4) (hd : 4 ≤ d) (hh : 1 ≤ h)
    {X Y : ℕ → ℚ} (hx : Band (X 0)) (ha : Band (-(X 1))) (hb : Band (X 2))
    (hy : Band (Y 0)) (hy' : ∀ j, j < h → Y j = 0 ∨ Band (Y j) ∨ Band (-(Y j))) :
    (13/216:ℚ) < gain t d h X Y := by
  obtain ⟨k,hk⟩ : ∃ k, d = k+3 := ⟨d-3, by omega⟩
  obtain ⟨l,hl⟩ : ∃ l, h = l+1 := ⟨h-1, by omega⟩
  subst d; subst h
  have hm : tier (X 0) + 1/72 ≤ column t (k+3) X (Y 0) := by
    have he := (three_col ht ht4 hx ha hb hy).1
    rw [neg_neg] at he
    rw [column_split]
    linarith [column_err ht ht4 k X (Y 0) (by rw [abs_of_nonneg hy.nz]; exact hy.2)]
  have hc : 0 ≤ X 0 - t/3 + 1/36 := by linarith [hx.1]
  have hf (i : ℕ) (hi : i < l) : -(X 0 - t/3 + 1/36) ≤ column t (k+3) X (Y (i+1)) := by
    have hs := hy' (i+1) (by omega)
    have he := three_col_neg ht ht4 hx ha hb hs
    rw [neg_neg] at he
    have he' : |Y (i+1)| ≤ 4/3 := by
      rcases hs with h|h|h
      · rw [h, abs_zero]; norm_num
      · rw [abs_of_nonneg h.nz]; exact h.2
      · rw [← abs_neg, abs_of_nonneg h.nz]; exact h.2
    rw [column_split]
    linarith [column_err ht ht4 k X (Y (i+1)) he']
  have H := mass_lower ht ht4 (d:=l) hc (f:=fun i => column t (k+3) X (Y (i+1))) hf
  rw [gain, mass_succ]
  have hs := mul_le_mul_of_nonneg_left H ht.le
  have E : (1/4-t)*(X 0 - (1/4+t)/3 + 1/36) ≥ 0 :=
    mul_nonneg (by linarith) (by linarith [hx.1])
  unfold tier at hm
  rcases le_total (1/2:ℚ) (X 0-1/3) with e|e
  · rw [min_eq_left e] at hm; linarith [hx.2]
  · rw [min_eq_right e] at hm; linarith [hx.1]

set_option maxHeartbeats 800000 in
theorem short_col (ht : 0 < t) (ht4 : t ≤ 1/4)
    (hx : 1-t ≤ x ∧ x ≤ 1+t) (hy : Band y) :
    1/2 ≤ credit x y + t * credit (-1) y ∧ credit x y + t * credit (-1) y ≤ 1 := by
  rw [credit_neg_left, credit_pos_eq (by linarith [hx.1]) hy.nz,
    credit_pos_eq (by norm_num) hy.nz]
  constructor
  · rcases le_total x y with h|h
    · rw [min_eq_left h]
      nlinarith [hx.1, min_le_left (1:ℚ) y]
    · rw [min_eq_right h]
      nlinarith [hy.1, min_le_right (1:ℚ) y,
        mul_le_mul_of_nonneg_left (min_le_right (1:ℚ) y) ht.le]
  · rcases le_total (1:ℚ) y with h|h
    · rw [min_eq_left h]; linarith [hx.2, min_le_left x y]
    · rw [min_eq_right h]; linarith [min_le_right x y, mul_nonneg ht.le hy.nz]

set_option maxHeartbeats 800000 in
theorem column_three (t : ℚ) (X : ℕ → ℚ) (y : ℚ) (h1 : X 1 = -1) (h2 : X 2 = 0) :
    column t 3 X y = credit (X 0) y + t * credit (-1) y := by
  rw [column_split t 0]
  simp [mass, h1, h2, credit]

set_option maxHeartbeats 800000 in
theorem mass_four (ht : 0 < t) (ht4 : t ≤ 1/4) (hh : 4 ≤ h)
    {f : ℕ → ℚ} (hf : ∀ i, i < h → -1 ≤ f i) (h0 : 1/2 ≤ f 0)
    (he : h = 4 → f 3 = 0)
    (hpos : 5 ≤ h → 1/2 ≤ f 1 ∨ 1/2 ≤ f 2 ∨ 1/2 ≤ f 3) :
    (5/27:ℚ) < mass t h f := by
  obtain ⟨k,hk⟩ : ∃ k, h = k+4 := ⟨h-4, by omega⟩
  subst h
  rw [mass_succ, mass_succ, mass_succ, mass_succ]
  let r := mass t k (fun i => f (i+4))
  have hr : -(4/3:ℚ) ≤ r := by
    simpa only [mul_one] using mass_lower ht ht4 (d:=k) (c:=1)
      (f:=fun i => f (i+4)) (by norm_num) (fun i hi => hf _ (by omega))
  have h3 : -(4/3:ℚ) ≤ f 3 + t*r := by nlinarith [hf 3 (by omega)]
  have h2 : -(4/3:ℚ) ≤ f 2 + t*(f 3 + t*r) := by
    linarith [hf 2 (by omega), mul_le_mul_of_nonneg_left h3 ht.le]
  have h1 : -(5/4:ℚ) ≤ f 1 + t*(f 2 + t*(f 3 + t*r)) := by
    by_cases ek : k=0
    · have er : r = 0 := by simp [r, ek, mass]
      rw [he (by omega),er]
      nlinarith [hf 2 (by omega), hf 1 (by omega)]
    rcases hpos (by omega) with e|e|e
    · linarith [mul_le_mul_of_nonneg_left h2 ht.le]
    · have e' : 0 ≤ f 2 + t*(f 3 + t*r) := by
        linarith [mul_le_mul_of_nonneg_left h3 ht.le]
      linarith [hf 1 (by omega), mul_nonneg ht.le e']
    · have e' : 0 ≤ f 3 + t*r := by nlinarith
      have e'' : -1 ≤ f 2 + t*(f 3 + t*r) := by
        linarith [hf 2 (by omega), mul_nonneg ht.le e']
      linarith [hf 1 (by omega), mul_le_mul_of_nonneg_left e'' ht.le]
  change (5/27:ℚ) < f 0 + t*(f 1 + t*(f 2 + t*(f 3 + t*r)))
  linarith [mul_le_mul_of_nonneg_left h1 ht.le]

set_option maxHeartbeats 800000 in
theorem short_gain (ht : 0 < t) (ht4 : t ≤ 1/4) (hh : 4 ≤ h)
    {X Y : ℕ → ℚ} (hx : 1-t ≤ X 0 ∧ X 0 ≤ 1+t) (h1 : X 1 = -1) (h2 : X 2 = 0)
    (hy : Band (Y 0)) (hy' : ∀ j, j < h → Y j = 0 ∨ Band (Y j) ∨ Band (-(Y j)))
    (he : h = 4 → Y 3 = 0)
    (hpos : 5 ≤ h → Band (Y 1) ∨ Band (Y 2) ∨ Band (Y 3)) :
    (5/27:ℚ) < gain t 3 h X Y := by
  unfold gain
  apply mass_four ht ht4 hh
  · intro i hi
    rw [column_three t X _ h1 h2]
    rcases hy' i hi with e|e|e
    · simp [e, credit]
    · linarith [(short_col ht ht4 hx e).1]
    · have hf := (short_col ht ht4 hx e).2
      simp only [credit_neg_right] at hf
      linarith
  · rw [column_three t X _ h1 h2]; exact (short_col ht ht4 hx hy).1
  · intro h'
    rw [he h']
    simp [column, mass, credit]
  · intro h'
    simp only [column_three t X _ h1 h2]
    exact (hpos h').imp (fun e => (short_col ht ht4 hx e).1)
      (Or.imp (fun e => (short_col ht ht4 hx e).1) (fun e => (short_col ht ht4 hx e).1))

def Repair : Prop := ∀ {n : ℕ} {t : ℚ} {z : Sign n} {p : Fin n},
    0 < t → t ≤ 1/4 → IsSign z → 2 ≤ p.val → p.val+5 ≤ n →
    Defect z p → RCWing.Earlier z p → Spaced z →
    ∃ w : Sign n, IsSign w ∧ H t 0 0 z + 2*loss p.val < H t 0 0 w ∧
      (∀ i j : Fin n, i < j → j ≤ p → w i j = -z i j) ∧
      (∀ i j : Fin n, i < j → p < i → w i j = z i j) ∧
      (∀ i : Fin n, Defect w i ↔ Defect z i ∧ i ≠ p)

end RCMulti
end

/- RCMultiProfiles -/
section
namespace RCMulti
open RCEnergy RCWing RCPrefix RCSymmetry Finset

variable {t : ℚ} {d h n : ℕ}

def left (t : ℚ) (u : Sign d) (i : ℕ) : ℚ :=
  if hi : i < d then P t 0 u (Fin.rev ⟨i,hi⟩) else 0

def right (t : ℚ) (v : Sign h) (j : ℕ) : ℚ :=
  if hj : j < h then Q t 0 v ⟨j,hj⟩ else 0

set_option maxHeartbeats 800000 in
private theorem adm (ht : 0 < t) (ht4 : t ≤ 1/4) :
    Admissible t 0 0 ∧ 2/3 ≤ A t := by
  have ha : 2/3 ≤ A t := by
    rw [A, le_div_iff₀ (by linarith : 0 < 1-t)]
    linarith
  exact ⟨⟨ht,by linarith, by rw [abs_zero]; linarith, by rw [abs_zero]; linarith⟩,ha⟩

set_option maxHeartbeats 800000 in
private theorem geometric (ht : 0 < t) (ht4 : t ≤ 1/4) (k : ℕ) :
    (1-t^k)/(1-t) ≤ 4/3 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-t)]
  linarith [pow_nonneg ht.le k]

set_option maxHeartbeats 800000 in
theorem left_band (ht : 0 < t) (ht4 : t ≤ 1/4)
    {z : Sign (d+h)} {p : Fin (d+h)} (hz : IsSign z) (ep : p.val + 1 = d)
    (hd : Rising z p) (ha : Earlier z p) {i : ℕ} (hi : i+1 < d) :
    Band (if i%2 = 0 then left t (front (d:=d) z) i else -left t (front (d:=d) z) i) := by
  let j : Fin (d+h) := Fin.castAdd h (Fin.rev (⟨i,by omega⟩ : Fin d))
  let a : Fin (d+h) := ⟨j.val-1,by omega⟩
  have hj : j.val = d-(i+1) := by simp [j, Fin.val_rev]
  have e : j.val = a.val + 1 := by dsimp [a]; omega
  have hs := left_adjacent hz hd ha e (by omega)
  have h₁ := near_P (adm ht ht4).1 hz e
  have h₂ := (RCClass.P_bound ht.le (by linarith : t < 1) hz j).trans (geometric ht ht4 _)
  have hx : left t (front (d:=d) z) i = P t 0 z j := by
    rw [left, dif_pos (by omega), P_front t 0 z]
  rw [hx]
  by_cases hi' : i%2=0
  · rw [if_pos hi']
    rw [if_pos (by omega)] at hs
    rw [hs, one_mul] at h₁
    exact ⟨(adm ht ht4).2.trans h₁.le, (le_abs_self _).trans h₂⟩
  · rw [if_neg hi']
    rw [if_neg (by omega)] at hs
    rw [hs, neg_one_mul] at h₁
    exact ⟨(adm ht ht4).2.trans h₁.le, (neg_le_abs _).trans h₂⟩

set_option maxHeartbeats 800000 in
theorem right_band (ht : 0 < t) (ht4 : t ≤ 1/4) {v : Sign h} (hv : IsSign v)
    {i j : Fin h} (hij : j.val = i.val+1) :
    Band (-v i j * right t v i.val) := by
  rw [right, dif_pos i.isLt]
  have h₁ := near_Q (adm ht ht4).1 hv hij
  have h₂ := (RCClass.Q_bound ht.le (by linarith : t < 1) hv i).trans (geometric ht ht4 _)
  refine ⟨(adm ht ht4).2.trans h₁.le, ?_⟩
  rcases hv i j (by omega) with e|e
  · rw [e,neg_one_mul]; exact (neg_le_abs _).trans h₂
  · rw [e,neg_neg,one_mul]; exact (le_abs_self _).trans h₂

set_option maxHeartbeats 800000 in
theorem right_last (t : ℚ) (v : Sign h) {j : ℕ} (hj : j+1 = h) :
    right t v j = 0 := by
  rw [right, dif_pos (by omega)]
  exact Q_last _ _ _ hj

set_option maxHeartbeats 800000 in
theorem right_cases (ht : 0 < t) (ht4 : t ≤ 1/4) {v : Sign h} (hv : IsSign v)
    (j : ℕ) (hj : j < h) :
    right t v j = 0 ∨ Band (right t v j) ∨ Band (-(right t v j)) := by
  by_cases he : j+1 = h
  · exact .inl (right_last _ _ he)
  let a : Fin h := ⟨j, hj⟩
  let b : Fin h := ⟨j+1, by omega⟩
  have hl := right_band ht ht4 hv (i:=a) (j:=b) rfl
  rcases hv a b (show j < j+1 by omega) with hs|hs
  · rw [hs, neg_one_mul] at hl; exact .inr (.inr hl)
  · rw [hs, neg_neg, one_mul] at hl; exact .inr (.inl hl)

set_option maxHeartbeats 800000 in
private theorem plus_if_not_band (ht : 0 < t) (ht4 : t ≤ 1/4)
    {z : Sign (d+h)} (hz : IsSign z)
    {i j : Fin (d+h)} {k : ℕ} (hi : i.val = d+k) (hj : j.val = i.val+1)
    (hn : ¬ Band (right t (back (h:=h) z) k)) : z i j = 1 := by
  let a : Fin h := ⟨k,by omega⟩
  let b : Fin h := ⟨k+1,by omega⟩
  have he : Fin.natAdd d a = i := Fin.ext (by simp [a,hi])
  have he' : Fin.natAdd d b = j := Fin.ext (by simp [b,hi,hj,Nat.add_assoc])
  have hr := right_band ht ht4 (back_sign hz) (i:=a) (j:=b) rfl
  have hs : back (d:=d) z a b = z i j := by rw [back, he, he']
  rcases hz i j (by omega) with e|e
  · exact e
  · rw [hs,e,neg_neg,one_mul] at hr
    exact (hn hr).elim

set_option maxHeartbeats 800000 in
theorem right_zero (ht : 0 < t) (ht4 : t ≤ 1/4)
    {z : Sign (d+h)} {p : Fin (d+h)} (hz : IsSign z) (ep : p.val + 1 = d)
    (hh : 4 ≤ h) (hd : Rising z p) (hs : Spaced z) :
    Band (right t (back (h:=h) z) 0) := by
  by_contra hn
  obtain ⟨a,b,ha,hb,hl,hr⟩ := hd
  let j : Fin (d+h) := ⟨d+1, by omega⟩
  have hj : j.val = b.val+1 := by dsimp [j]; omega
  have he := plus_if_not_band ht ht4 hz (i:=b) (by omega) hj hn
  exact hs p b hb ⟨.inl ⟨a,b,ha,hb,hl,hr⟩,.inl ⟨p,j,hb,hj,hr,he⟩⟩

set_option maxHeartbeats 800000 in
theorem right_three (ht : 0 < t) (ht4 : t ≤ 1/4)
    {z : Sign (d+h)} (hz : IsSign z) (hs : Spaced z) (hh : 5 ≤ h) :
    Band (right t (back (h:=h) z) 1) ∨ Band (right t (back (h:=h) z) 2) ∨
    Band (right t (back (h:=h) z) 3) := by
  by_contra! hn
  let a : Fin (d+h) := ⟨d+1,by omega⟩
  let b : Fin (d+h) := ⟨d+2,by omega⟩
  let c : Fin (d+h) := ⟨d+3,by omega⟩
  let e : Fin (d+h) := ⟨d+4,by omega⟩
  have h1 := plus_if_not_band ht ht4 hz (i:=a) (j:=b) rfl rfl hn.1
  have h2 := plus_if_not_band ht ht4 hz (i:=b) (j:=c) rfl rfl hn.2.1
  have h3 := plus_if_not_band ht ht4 hz (i:=c) (j:=e) rfl rfl hn.2.2
  exact hs b c rfl ⟨.inl ⟨a,c,rfl,rfl,h1,h2⟩,.inl ⟨b,e,rfl,rfl,h2,h3⟩⟩

set_option maxHeartbeats 800000 in
theorem left_three (ht : 0 < t) (ht4 : t ≤ 1/4) {u : Sign 3} (hu : IsSign u)
    (h0 : Band (left t u 0)) (h1 : Band (-(left t u 1))) :
    (1-t ≤ left t u 0 ∧ left t u 0 ≤ 1+t) ∧ left t u 1 = -1 ∧ left t u 2 = 0 := by
  have e0 : left t u 0 = t*u 0 2 + u 1 2 := by
    simp [left, P, Fin.sum_univ_three]
  have e1 : left t u 1 = u 0 1 := by
    simp [left, P]
  have e2 : left t u 2 = 0 := by
    rw [left, dif_pos (by omega)]
    exact P_first _ _ _ rfl
  rw [e0] at h0
  rw [e1] at h1
  refine ⟨?_,?_,e2⟩
  · rw [e0]
    rcases hu 0 2 (by decide) with ha|ha <;> rcases hu 1 2 (by decide) with hb|hb <;>
      rw [ha,hb] at h0 ⊢ <;> constructor <;> linarith [h0.1]
  · rw [e1]
    rcases hu 0 1 (by decide) with ha|ha <;> linarith [h1.1]

set_option maxHeartbeats 800000 in
theorem profile_gain (ht : 0 < t) (ht4 : t ≤ 1/4)
    {z : Sign (d+h)} {p : Fin (d+h)} (hz : IsSign z) (hd : 3 ≤ d) (hh : 4 ≤ h)
    (ep : p.val + 1 = d) (hr : Rising z p) (ha : Earlier z p) (hs : Spaced z) :
    loss p.val < gain t d h (left t (front z)) (right t (back z)) := by
  have h0 : Band (left t (front (d:=d) z) 0) := left_band ht ht4 hz ep hr ha (i:=0) (by omega)
  have h1 : Band (-(left t (front (d:=d) z) 1)) := left_band ht ht4 hz ep hr ha (i:=1) (by omega)
  have hy := right_zero ht ht4 hz ep hh hr hs
  have hy' := right_cases ht ht4 (back_sign (h:=h) hz)
  by_cases he : d = 3
  · subst d
    rw [loss, if_pos (by omega)]
    obtain ⟨h₀,h₁,h₂⟩ := left_three ht ht4 (front_sign hz) h0 h1
    exact short_gain ht ht4 hh h₀ h₁ h₂ hy hy' (fun e => right_last _ _ e.symm)
      (right_three ht ht4 hz hs)
  · rw [loss, if_neg (by omega)]
    have h2 : Band (left t (front (d:=d) z) 2) := left_band ht ht4 hz ep hr ha (i:=2) (by omega)
    exact long_gain ht ht4 (by omega) (by omega) h0 h1 h2 hy hy'

end RCMulti
end

/- RCMultiGlue -/
section
namespace RCMulti
open RCEnergy RCPrefix RCWing
open RCSymmetry (neg neg_sign)

def RiseRepair : Prop := ∀ {d h : ℕ} {t : ℚ} {z : Sign (d+h)} {p : Fin (d+h)},
    0 < t → t ≤ 1/4 → IsSign z → 3 ≤ d → 4 ≤ h → p.val+1 = d →
    Rising z p → Earlier z p → Spaced z →
    ∃ w : Sign (d+h), IsSign w ∧ H t 0 0 z + 2*loss p.val < H t 0 0 w ∧
      front (d:=d) w = neg (front z) ∧ back (h:=h) w = back z ∧
      (∀ j : Fin (d+h), j.val = p.val+1 → w p j = z p j)

variable {n : ℕ} {t : ℚ} {z w : Sign n} {p i : Fin n}

set_option maxHeartbeats 500000 in
private theorem defect_equal (hz : IsSign z) :
    Defect z i ↔ ∃ a b : Fin n, i.val = a.val+1 ∧ b.val = i.val+1 ∧ z a i = z i b := by
  constructor
  · rintro (⟨a,b,h,g,u,v⟩|⟨a,b,h,g,u,v⟩) <;> exact ⟨a,b,h,g,u.trans v.symm⟩
  · rintro ⟨a,b,h,g,u⟩
    rcases hz a i (by omega) with e|e
    · exact .inl ⟨a,b,h,g,e,u.symm.trans e⟩
    · exact .inr ⟨a,b,h,g,e,u.symm.trans e⟩

set_option maxHeartbeats 500000 in
private theorem neg_def (hz : IsSign z) (i : Fin n) :
    Defect (neg z) i ↔ Defect z i := by
  rw [defect_equal (neg_sign hz), defect_equal hz]
  simp [neg]

set_option maxHeartbeats 500000 in
private theorem defect_update (hz : IsSign z) (hw : IsSign w) (hd : Defect z p)
    (hl : ∀ i j : Fin n, i < j → j ≤ p → w i j = -z i j)
    (hr : ∀ i j : Fin n, i < j → p < i → w i j = z i j)
    (hc : ∀ j : Fin n, j.val = p.val+1 → w p j = z p j) (i : Fin n) :
    Defect w i ↔ Defect z i ∧ i ≠ p := by
  have hn (a b : Fin n) (h : b.val = a.val+1) (hp : p ≤ a) : w a b = z a b := by
    rcases hp.eq_or_lt with e|e
    · subst a; exact hc b h
    · exact hr a b (by omega) e
  rw [defect_equal hw, defect_equal hz]
  constructor
  · rintro ⟨a,b,h,g,e⟩
    rcases lt_trichotomy i p with he|he|he
    · rw [hl _ _ (by omega) he.le, hl _ _ (by omega) (by omega), neg_inj] at e
      exact ⟨⟨a,b,h,g,e⟩,he.ne⟩
    · subst i
      rw [hl _ _ (by omega) le_rfl, hc _ g] at e
      obtain ⟨u,v,hu,hv,huv⟩ := (defect_equal hz).mp hd
      have ea : a = u := by omega
      have eb : b = v := by omega
      subst u v
      rcases hz a p (by omega) with f|f <;> linarith
    · rw [hn _ _ h (by omega), hn _ _ g he.le] at e
      exact ⟨⟨a,b,h,g,e⟩,he.ne'⟩
  · rintro ⟨⟨a,b,h,g,e⟩,hne⟩
    refine ⟨a,b,h,g,?_⟩
    rcases lt_or_gt_of_ne hne with he|he
    · rw [hl _ _ (by omega) he.le, hl _ _ (by omega) (by omega), e]
    · rw [hn _ _ h (by omega), hn _ _ g he.le, e]

private def Result (t : ℚ) (z : Sign n) (p : Fin n) : Prop :=
  ∃ w : Sign n, IsSign w ∧ H t 0 0 z + 2*loss p.val < H t 0 0 w ∧
    (∀ i j : Fin n, i < j → j ≤ p → w i j = -z i j) ∧
    (∀ i j : Fin n, i < j → p < i → w i j = z i j) ∧
    (∀ j : Fin n, j.val = p.val+1 → w p j = z p j)

set_option maxHeartbeats 500000 in
private theorem of_rise (rep : RiseRepair) (ht : 0 < t) (ht4 : t ≤ 1/4) (hz : IsSign z)
    (hp : 2 ≤ p.val) (hh : p.val+5 ≤ n) (hd : Rising z p)
    (ha : Earlier z p) (hs : Spaced z) : Result t z p := by
  obtain ⟨d,h,he,hd₁,hh₁,hp₁⟩ : ∃ d h : ℕ, n = d+h ∧ 3 ≤ d ∧ 4 ≤ h ∧ p.val+1 = d :=
    ⟨p.val+1,n-(p.val+1),by omega⟩
  subst n
  obtain ⟨w,hw,hg,hf,hb,hc⟩ := rep ht ht4 hz hd₁ hh₁ hp₁ hd ha hs
  refine ⟨w,hw,hg,?_,?_,hc⟩
  · intro i j hij hj
    let a : Fin d := ⟨i.val,by omega⟩
    let b : Fin d := ⟨j.val,by omega⟩
    exact congrFun (congrFun hf a) b
  · intro i j hij hi
    let a : Fin h := ⟨i.val-d,by omega⟩
    let b : Fin h := ⟨j.val-d,by omega⟩
    have he := congrFun (congrFun hb a) b
    have ei : Fin.natAdd d a = i := by apply Fin.ext; simp only [Fin.val_natAdd,a]; omega
    have ej : Fin.natAdd d b = j := by apply Fin.ext; simp only [Fin.val_natAdd,b]; omega
    simpa only [back,ei,ej] using he

set_option maxHeartbeats 500000 in
private theorem of_fall (rep : RiseRepair) (ht : 0 < t) (ht4 : t ≤ 1/4) (hz : IsSign z)
    (hp : 2 ≤ p.val) (hh : p.val+5 ≤ n) (hd : Falling z p)
    (ha : Earlier z p) (hs : Spaced z) : Result t z p := by
  have hdn : Rising (neg z) p := by
    obtain ⟨a,b,h,g,u,v⟩ := hd
    exact ⟨a,b,h,g,by simp [neg,u],by simp [neg,v]⟩
  have han : Earlier (neg z) p := fun i h e => ha i h ((neg_def hz i).mp e)
  have hsn : Spaced (neg z) := fun i j h e =>
    hs i j h ⟨(neg_def hz i).mp e.1, (neg_def hz j).mp e.2⟩
  obtain ⟨w,hw,hg,hl,hr,hc⟩ := of_rise rep ht ht4 (neg_sign hz) hp hh hdn han hsn
  refine ⟨neg w,neg_sign hw,?_,?_,?_,?_⟩
  · simpa only [RCSymmetry.neg_eq,neg_zero] using hg
  · intro i j h g
    simp [neg,hl i j h g]
  · intro i j h g
    simp [neg,hr i j h g]
  · intro j h
    simp [neg,hc j h]

set_option maxHeartbeats 500000 in
theorem repair_of_rise (rep : RiseRepair) : Repair := by
  intro n t z p ht ht4 hz hp hh hd ha hs
  have hr : Result t z p := by
    rcases hd with h|h
    · exact of_rise rep ht ht4 hz hp hh h ha hs
    · exact of_fall rep ht ht4 hz hp hh h ha hs
  obtain ⟨w,hw,hg,hl,hr,hc⟩ := hr
  exact ⟨w,hw,hg,hl,hr,defect_update hz hw hd hl hr hc⟩

end RCMulti
end

/- RCMultiRepair -/
section
namespace RCMulti
open RCEnergy RCWing RCPrefix RCSymmetry Finset

variable {t : ℚ} {d h : ℕ}

set_option maxHeartbeats 700000 in
theorem gain_eq (t : ℚ) (u : Sign d) (v : Sign h) :
    gain t d h (left t u) (right t v) =
      ∑ i : Fin d, t^(d-1-i.val) * ∑ j : Fin h, t^j.val * credit (P t 0 u i) (Q t 0 v j) := by
  unfold gain column mass
  simp only [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Fin.revPerm (n:=d)) (fun i : Fin d =>
    ∑ j : Fin h, t^j.val * (t^i.val * credit (left t u i.val) (right t v j.val)))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, left, right, dif_pos (Fin.isLt _), Fin.eta, Fin.rev_rev]
  rw [Fin.val_rev,show d-(i.val+1) = d-1-i.val by omega]
  ring

set_option maxHeartbeats 700000 in
private theorem P_neg (t : ℚ) (u : Sign d) (i : Fin d) :
    P t 0 (neg u) i = -P t 0 u i := by
  simp only [P, neg, zero_mul, zero_add, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

set_option maxHeartbeats 700000 in
theorem pair_gain (ht : 0 < t) (u : Sign d) (v : Sign h) (b : Cross d h)
    (hb : ∀ i j, b i j = 1 ∨ b i j = -1) :
    2 * gain t d h (left t u) (right t v) ≤
      pairTerm t 0 0 (neg u) v (bestCross t 0 0 (neg u) v) - pairTerm t 0 0 u v b := by
  rw [gain_eq, pairTerm, pairTerm, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, mul_left_comm, ← sum_sub_distrib, mul_sum]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc (t^j.val), bestCross_abs, P_neg, sub_neg_eq_add,
    mul_assoc (t^j.val), ← mul_sub, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
  rw [credit]
  rcases hb i j with e|e
  · rw [e, one_mul]
    linarith [le_abs_self (Q t 0 v j - P t 0 u i)]
  · rw [e, neg_one_mul]
    linarith [neg_le_abs (Q t 0 v j - P t 0 u i)]

set_option maxHeartbeats 700000 in
theorem rise_compare {z : Sign (d+h)} {p : Fin (d+h)} (ht : 0 < t)
    (ht4 : t ≤ 1/4) (hz : IsSign z) (hd : 3 ≤ d) (hh : 4 ≤ h) (ep : p.val+1 = d)
    (hr : Rising z p) (ha : Earlier z p) (hs : Spaced z) :
    H t 0 0 z + 2*loss p.val < H t 0 0
      (stitch (neg (front (d:=d) z)) (back (h:=h) z)
        (bestCross t 0 0 (neg (front z)) (back z))) := by
  have hprofile := profile_gain ht ht4 hz hd hh ep hr ha hs
  have hgain := pair_gain ht (front (d:=d) z) (back (h:=h) z) (across z) (across_sign hz)
  have hleft : H t 0 0 (neg (front (d:=d) z)) = H t 0 0 (front (d:=d) z) := by
    rw [neg_eq, neg_zero]
  rw [split_H t 0 0 z (d:=d) (by omega) (by omega),
    split_H t 0 0 _ (d:=d) (h:=h) (by omega) (by omega),
    front_stitch, back_stitch, across_stitch, zero_mul, zero_mul, hleft]
  linarith

set_option maxHeartbeats 700000 in
theorem nearest {z : Sign (d+h)} {p : Fin (d+h)} (ht : 0 < t)
    (ht4 : t ≤ 1/4) (hz : IsSign z) (hd : 3 ≤ d) (hh : 4 ≤ h) (ep : p.val+1 = d)
    (hr : Rising z p) (ha : Earlier z p) (hs : Spaced z)
    (j : Fin (d+h)) (hj : j.val = p.val+1) :
    stitch (neg (front (d:=d) z)) (back (h:=h) z)
        (bestCross t 0 0 (neg (front z)) (back z)) p j = z p j := by
  let a : Fin d := Fin.rev ⟨0,by omega⟩
  let b : Fin h := ⟨0,by omega⟩
  have he : Fin.castAdd h a = p := Fin.ext (by simp [a,Fin.val_rev]; omega)
  have he' : Fin.natAdd d b = j := Fin.ext (by simp [b]; omega)
  have h0 : Band (left t (front (d:=d) z) 0) := left_band ht ht4 hz ep hr ha (i:=0) (by omega)
  have hy := right_zero ht ht4 hz ep hh hr hs
  rw [left, dif_pos (by omega)] at h0
  rw [right, dif_pos (by omega)] at hy
  have h1 : 0 ≤ P t 0 (front (d:=d) z) a := h0.nz
  have h2 : 0 ≤ Q t 0 (back (h:=h) z) b := hy.nz
  obtain ⟨c,e,_,he'',_,hr'⟩ := hr
  have ej : e = j := by omega
  rw [ej] at hr'
  rw [hr', ← he, ← he']
  change across (d:=d) (h:=h) (stitch _ _ _) a b = 1
  rw [across_stitch, bestCross, P_neg, if_pos (by linarith)]

set_option maxHeartbeats 700000 in
theorem riseRepair : RiseRepair := by
  intro d h t z p ht ht4 hz hd hh ep hr ha hs
  let u := neg (front (d:=d) z)
  let v := back (h:=h) z
  let b := bestCross t 0 0 u v
  have hb (i : Fin d) (j : Fin h) : b i j = 1 ∨ b i j = -1 := by
    unfold b bestCross
    split <;> simp
  exact ⟨stitch u v b, stitch_sign (neg_sign (front_sign hz)) (back_sign hz) hb,
    rise_compare ht ht4 hz hd hh ep hr ha hs,
    front_stitch _ _ _, back_stitch _ _ _, nearest ht ht4 hz hd hh ep hr ha hs⟩

set_option maxHeartbeats 700000 in
theorem repair : Repair := repair_of_rise riseRepair

end RCMulti
end

/- RCMultiFinish -/
section
namespace RCMulti
open RCEnergy RCWing RCSymmetry Finset
open scoped Classical

variable {n : ℕ} {t α β : ℚ} {z : Sign n} {p c : Fin n}

set_option maxHeartbeats 600000 in
private theorem back_defect {u : Sign n} {i : Fin n} (hi : Defect (revcomp u) i) :
    Defect u i.rev := by simpa only [revcomp_twice] using mirror_defect hi

set_option maxHeartbeats 600000 in
private theorem limits (ht : Admissible t α β) (hz : Maximal t α β z)
    (hd : Defect z p) : 2 ≤ p.val ∧ 2 ≤ n-1-p.val := by
  have h₁ : p.val ≠ 1 := fun he => no_first_defect ht hz he hd
  have h₂ : p.val+2 ≠ n := fun he => no_last_defect ht hz he hd
  rcases hd with ⟨a,b,ha,hb,_⟩|⟨a,b,ha,hb,_⟩ <;> omega

set_option maxHeartbeats 600000 in
theorem double_contradiction (rep : Repair) (ht : Admissible t α β) (ht4 : t ≤ 1/4)
    (hz : Maximal t α β z) (hp : Defect z p) (hc : Defect z c) (hpc : p < c)
    (ha : Earlier z p) (hb : ∀ i, c < i → ¬Defect z i) : False := by
  have hs : Spaced z := fun _ _ e => no_adjacent_defects ht hz e
  have hg : p.val+2 ≤ c.val := by
    have hn : c.val ≠ p.val+1 := fun e => hs p c e ⟨hp,hc⟩
    omega
  have hp₂ := (limits ht hz hp).1
  have hc₂ := (limits ht hz hc).2
  have hc' : c.rev.val = n-1-c.val := by simp only [Fin.val_rev]; omega
  obtain ⟨u,hu,gu,lu,ru,du⟩ := rep ht.1 ht4 hz.1 hp₂ (by omega) hp ha hs
  have hrev : Defect (revcomp u) c.rev := mirror_defect ((du c).mpr ⟨hc,hpc.ne'⟩)
  have ha' : Earlier (revcomp u) c.rev := by
    intro i hi hd
    have hit : c < i.rev := by simpa using Fin.rev_lt_rev.mpr hi
    exact hb _ hit ((du _).mp (back_defect hd)).1
  have hs' : Spaced (revcomp u) := by
    intro i j he hd
    exact hs j.rev i.rev (by simp only [Fin.val_rev]; omega)
      ⟨((du _).mp (back_defect hd.2)).1,((du _).mp (back_defect hd.1)).1⟩
  obtain ⟨v,hv,gv,lv,rv,_⟩ := rep ht.1 ht4 (revcomp_sign hu) (p:=c.rev)
    (by omega) (by omega) hrev ha' hs'
  let w := neg (revcomp v)
  have hw : IsSign w := neg_sign (revcomp_sign hv)
  have left : ∀ i j : Fin n, i < j → j ≤ p → w i j = z i j := by
    intro i j hij hj
    change -v j.rev i.rev = z i j
    rw [rv _ _ (Fin.rev_lt_rev.mpr hij) (Fin.rev_lt_rev.mpr (hj.trans_lt hpc))]
    simp [revcomp,lu i j hij hj]
  have right : ∀ i j : Fin n, i < j → c ≤ i → w i j = z i j := by
    intro i j hij hi
    change -v j.rev i.rev = z i j
    rw [lv _ _ (Fin.rev_lt_rev.mpr hij) (Fin.rev_le_rev.mpr hi)]
    simp [revcomp,ru i j hij (hpc.trans_le hi)]
  have hl := field_loss ht ht4 hz.1 hw hp₂ hc₂ left right
  have he : H t 0 0 w = H t 0 0 v := by
    simp only [w,decompose,base_neg,base_revcomp,zero_mul,sub_zero,add_zero]
  have hr : H t 0 0 (revcomp u) = H t 0 0 u := by
    simp only [decompose,base_revcomp,zero_mul,sub_zero,add_zero]
  rw [hc',hr] at gv
  rw [he] at hl
  linarith only [hz.2 w hw,hl,gu,gv]

set_option maxHeartbeats 600000 in
theorem at_most_one_of_repair (rep : Repair) (ht : Admissible t α β) (ht4 : t ≤ 1/4)
    (hz : Maximal t α β z) {i j : Fin n} (hi : Defect z i) (hj : Defect z j) : i = j := by
  let s := univ.filter (Defect z)
  have mem (k : Fin n) : k ∈ s ↔ Defect z k := by simp [s]
  have hs : s.Nonempty := ⟨i,(mem i).mpr hi⟩
  let p := s.min' hs
  let c := s.max' hs
  have hp : Defect z p := (mem p).mp (min'_mem _ _)
  have hc : Defect z c := (mem c).mp (max'_mem _ _)
  have hmin : ∀ k, Defect z k → p ≤ k := fun k hk => min'_le _ _ ((mem k).mpr hk)
  have hmax : ∀ k, Defect z k → k ≤ c := fun k hk => le_max' _ _ ((mem k).mpr hk)
  by_contra he
  have hpc : p < c := by
    have h₁ := hmin i hi
    have h₂ := hmin j hj
    have h₃ := hmax i hi
    have h₄ := hmax j hj
    omega
  exact double_contradiction rep ht ht4 hz hp hc hpc
    (fun k hk h => (not_lt_of_ge (hmin k h)) hk)
    (fun k hk h => (not_lt_of_ge (hmax k h)) hk)

set_option maxHeartbeats 600000 in
theorem at_most_one (ht : Admissible t α β) (ht4 : t ≤ 1/4)
    (hz : Maximal t α β z) {i j : Fin n} (hi : Defect z i) (hj : Defect z j) : i = j :=
  at_most_one_of_repair repair ht ht4 hz hi hj

end RCMulti
end

/- RCMain -/
section
namespace RCReduction

theorem child_alternation : ChildAlternation := by
  intro d n _ z hz i hi
  have ht := state_admissible d
  have hu := state_discount d
  exact RCRepair.no_unique ht hu hz hi
    (fun j hj => RCMulti.at_most_one ht hu hz hj hi)

theorem top_alternation : TopAlternation := top_of_child child_alternation

end RCReduction

theorem OMA.solution : type_of% @OMA.S_opg_roller_coaster_permutations.main :=
  RCReduction.main_of_child RCReduction.child_alternation
end
