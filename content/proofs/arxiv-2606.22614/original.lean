import OMAStatements.S_arxiv_2606_22614

/-!
# Block 1: Height-Function Bijection, Lemma 0, Compression Bijections, Part 1, and Theorem A
-/

noncomputable section

namespace OMA.P_arxiv_2606_22614

open scoped BigOperators Classical
open Finset

/-! ## Mirrored Statement Definitions -/

private def adjacent {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

private noncomputable def extremumCount {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (univ.filter fun u =>
    ∀ v w, adjacent u v → adjacent u w → color v = color w).card

private noncomputable def degreeCount (d m n : ℕ) : ℕ :=
  Nat.card {color : Fin m × Fin n → ZMod 3 //
    (∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0) ∧
    (∀ u v, adjacent u v → color u ≠ color v) ∧ extremumCount color = d}

private def IsHighPolynomial (d : ℕ) (p : Polynomial (Polynomial ℚ)) : Prop :=
  ∀ m n : ℕ, d - 1 ≤ m → d - 1 ≤ n →
    (p.eval (Polynomial.C (m : ℚ))).eval (n : ℚ) = (degreeCount d m n : ℚ)

variable {m n : ℕ}

/-! ## Section 1.1: Height Functions and Bijection with Pinned 3-Colorings -/

structure HGrid (m n : ℕ) where
  h : Fin m × Fin n → ℤ
  h0 : ∀ u : Fin m × Fin n, u.1.val = 0 → u.2.val = 0 → h u = 0
  step : ∀ u v : Fin m × Fin n, adjacent u v → |h u - h v| = 1

lemma HGrid.ext {g1 g2 : HGrid m n} (hh : g1.h = g2.h) : g1 = g2 := by
  cases g1; cases g2; congr

variable (g : HGrid m n)

lemma adjacent_symm {u v : Fin m × Fin n} (h : adjacent u v) : adjacent v u := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

lemma adjacent_swap {u v : Fin m × Fin n} (h : adjacent u v) :
    adjacent (u.2, u.1) (v.2, v.1) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

lemma adjacent_horiz (i : Fin m) (j : ℕ) (hj : j + 1 < n) :
    adjacent (i, (⟨j, by omega⟩ : Fin n)) (i, (⟨j + 1, hj⟩ : Fin n)) :=
  Or.inl ⟨rfl, Or.inl rfl⟩

lemma adjacent_vert (i : ℕ) (hi : i + 1 < m) (c : Fin n) :
    adjacent ((⟨i, by omega⟩ : Fin m), c) ((⟨i + 1, hi⟩ : Fin m), c) :=
  Or.inr ⟨rfl, Or.inl rfl⟩

def HGrid.ofSteps (hf : Fin m × Fin n → ℤ)
    (h0 : ∀ u : Fin m × Fin n, u.1.val = 0 → u.2.val = 0 → hf u = 0)
    (hh : ∀ (i : Fin m) (j : ℕ) (hj : j + 1 < n),
      hf (i, ⟨j + 1, hj⟩) - hf (i, ⟨j, by omega⟩) = 1 ∨
      hf (i, ⟨j + 1, hj⟩) - hf (i, ⟨j, by omega⟩) = -1)
    (hv : ∀ (i : ℕ) (hi : i + 1 < m) (j : Fin n),
      hf (⟨i + 1, hi⟩, j) - hf (⟨i, by omega⟩, j) = 1 ∨
      hf (⟨i + 1, hi⟩, j) - hf (⟨i, by omega⟩, j) = -1) : HGrid m n where
  h := hf
  h0 := h0
  step := fun ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩ ⟨⟨i2, hi2⟩, ⟨j2, hj2⟩⟩ hadj => by
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · have : i1 = i2 := congrArg Fin.val h1; subst this; simp only at h2; subst h2
      rcases hh ⟨i1, hi1⟩ j1 hj2 with h | h <;> rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] <;> omega
    · have : i1 = i2 := congrArg Fin.val h1; subst this; simp only at h2; subst h2
      rcases hh ⟨i1, hi1⟩ j2 hj1 with h | h <;> rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] <;> omega
    · have : j1 = j2 := congrArg Fin.val h1; subst this; simp only at h2; subst h2
      rcases hv i1 hi2 ⟨j1, hj1⟩ with h | h <;> rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] <;> omega
    · have : j1 = j2 := congrArg Fin.val h1; subst this; simp only at h2; subst h2
      rcases hv i2 hi1 ⟨j1, hj1⟩ with h | h <;> rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] <;> omega

def HGrid.val (g : HGrid m n) (i j : ℕ) : ℤ :=
  if hi : i < m then if hj : j < n then g.h (⟨i, hi⟩, ⟨j, hj⟩) else 0 else 0

def HGrid.eta (g : HGrid m n) (i j : ℕ) : ℤ :=
  if i < m ∧ j + 1 < n then g.val i (j + 1) - g.val i j else 0

def HGrid.vv (g : HGrid m n) (i c : ℕ) : ℤ :=
  if i + 1 < m ∧ c < n then g.val (i + 1) c - g.val i c else 0

lemma HGrid.val_eq {i j : ℕ} (hi : i < m) (hj : j < n) :
    g.val i j = g.h (⟨i, hi⟩, ⟨j, hj⟩) := by simp [HGrid.val, hi, hj]

lemma HGrid.val_zero_zero (hm : 0 < m) (hn : 0 < n) :
    g.val 0 0 = 0 := by rw [g.val_eq hm hn]; exact g.h0 _ rfl rfl

lemma HGrid.eta_eq {i j : ℕ} (hi : i < m) (hj : j + 1 < n) :
    g.eta i j = g.val i (j + 1) - g.val i j := by simp [HGrid.eta, hi, hj]

lemma HGrid.vv_eq {i c : ℕ} (hi : i + 1 < m) (hc : c < n) :
    g.vv i c = g.val (i + 1) c - g.val i c := by simp [HGrid.vv, hi, hc]

lemma HGrid.eta_pm {i j : ℕ} (hi : i < m) (hj : j + 1 < n) :
    g.eta i j = 1 ∨ g.eta i j = -1 := by
  rw [g.eta_eq hi hj, g.val_eq hi hj, g.val_eq hi (by omega)]
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (g.step _ _ (adjacent_horiz ⟨i, hi⟩ j hj)) with h | h <;> omega

lemma HGrid.vv_pm {i c : ℕ} (hi : i + 1 < m) (hc : c < n) :
    g.vv i c = 1 ∨ g.vv i c = -1 := by
  rw [g.vv_eq hi hc, g.val_eq hi hc, g.val_eq (by omega) hc]
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (g.step _ _ (adjacent_vert i hi ⟨c, hc⟩)) with h | h <;> omega

lemma HGrid.face_sum {i j : ℕ}
    (hi : i + 1 < m) (hj : j + 1 < n) :
    g.eta i j + g.vv i (j + 1) - g.eta (i + 1) j - g.vv i j = 0 := by
  rw [g.eta_eq (by omega) hj, g.vv_eq hi hj, g.eta_eq hi hj, g.vv_eq hi (by omega)]; ring

def HGrid.isFlip (g : HGrid m n) (i j : ℕ) : Prop :=
  i + 1 < m ∧ j + 1 < n ∧ g.eta i j ≠ g.eta (i + 1) j

lemma HGrid.isFlip_iff_vv {i j : ℕ} :
    g.isFlip i j ↔ i + 1 < m ∧ j + 1 < n ∧ g.vv i j ≠ g.vv i (j + 1) := by
  constructor <;> rintro ⟨hi, hj, hne⟩ <;> refine ⟨hi, hj, ?_⟩ <;> have := g.face_sum hi hj <;> omega

lemma HGrid.flip_rule {i j : ℕ} (hf : g.isFlip i j) :
    g.eta i j = g.vv i j ∧ g.vv i (j + 1) = -g.vv i j ∧ g.eta (i + 1) j = -g.eta i j := by
  rcases hf with ⟨hi, hj, hne⟩
  have := g.face_sum hi hj
  rcases g.eta_pm (i := i) (j := j) (by omega) hj with h1 | h1 <;>
  rcases g.eta_pm (i := i + 1) (j := j) hi hj with h2 | h2 <;>
  rcases g.vv_pm (i := i) (c := j) hi (by omega) with h3 | h3 <;>
  rcases g.vv_pm (i := i) (c := j + 1) hi hj with h4 | h4 <;> omega

lemma HGrid.val_bound {i j : ℕ} (hi : i < m) (hj : j < n) :
    |g.val i j| ≤ (i : ℤ) + (j : ℤ) := by
  induction j with
  | zero =>
    induction i with
    | zero => rw [g.val_zero_zero hi hj]; simp
    | succ i ihi =>
      have hp := ihi (by omega); have := g.vv_eq hi hj
      rcases g.vv_pm hi hj with h | h <;> rw [abs_le] at hp ⊢ <;> omega
  | succ j ihj =>
    have hp := ihj (by omega); have := g.eta_eq hi hj
    rcases g.eta_pm hi hj with h | h <;> rw [abs_le] at hp ⊢ <;> omega

instance instFintypeHGrid (m n : ℕ) : Fintype (HGrid m n) := by
  let B : ℤ := (m : ℤ) + (n : ℤ)
  let emb : HGrid m n → (Fin m × Fin n → Icc (-B) B) := fun g u =>
    ⟨g.h u, by
      rw [mem_Icc]
      have hb := g.val_bound u.1.isLt u.2.isLt
      rw [g.val_eq u.1.isLt u.2.isLt] at hb
      have hu : (⟨u.1.val, u.1.isLt⟩, ⟨u.2.val, u.2.isLt⟩) = u := rfl
      rw [hu, abs_le] at hb; have := u.1.isLt; have := u.2.isLt; omega⟩
  exact Fintype.ofInjective emb fun g1 g2 h =>
    HGrid.ext (funext fun u => congrArg Subtype.val (congrFun h u))

/-! ### Bijection between `HGrid m n` and Pinned Proper 3-Colorings -/

def HGrid.isExt (g : HGrid m n) (u : Fin m × Fin n) : Prop :=
  ∀ v w : Fin m × Fin n, adjacent u v → adjacent u w → g.h v = g.h w

def HGrid.extCount (g : HGrid m n) : ℕ :=
  (univ.filter g.isExt).card

def HGrid.toColor (g : HGrid m n) : Fin m × Fin n → ZMod 3 :=
  fun u => (g.h u : ZMod 3)

lemma zmod3_cast_step_ne {a b : ℤ} (h : |a - b| = 1) : (a : ZMod 3) ≠ (b : ZMod 3) := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h1 | h1
  · have : a = b + 1 := by omega
    subst this; push_cast; intro heq; exact absurd (by linear_combination heq : (1 : ZMod 3) = 0) (by decide)
  · have : b = a + 1 := by omega
    subst this; push_cast; intro heq; exact absurd (by linear_combination -heq : (1 : ZMod 3) = 0) (by decide)

lemma zmod3_eq_of_pm_eq {u v w : ℤ} (hv : |u - v| = 1) (hw : |u - w| = 1)
    (heq : (v : ZMod 3) = (w : ZMod 3)) : v = w := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hv with h1 | h1 <;>
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hw with h2 | h2
  · omega
  · have : v = u - 1 := by omega
    have : w = u + 1 := by omega
    subst_vars; push_cast at heq; exact absurd (by linear_combination -heq : (2 : ZMod 3) = 0) (by decide)
  · have : v = u + 1 := by omega
    have : w = u - 1 := by omega
    subst_vars; push_cast at heq; exact absurd (by linear_combination heq : (2 : ZMod 3) = 0) (by decide)
  · omega

lemma HGrid.extremumCount_toColor :
    extremumCount g.toColor = g.extCount := by
  unfold extremumCount HGrid.extCount; congr 1; ext u
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, HGrid.isExt, HGrid.toColor]
  exact ⟨fun hc v w hv hw => zmod3_eq_of_pm_eq (g.step u v hv) (g.step u w hw) (hc v w hv hw),
         fun hh v w hv hw => by rw [hh v w hv hw]⟩

def stepZ3 (a b : ZMod 3) : ℤ := if b - a = 1 then 1 else -1

lemma stepZ3_cast {a b : ZMod 3} (hne : a ≠ b) : ((stepZ3 a b : ℤ) : ZMod 3) = b - a := by
  unfold stepZ3; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide

lemma stepZ3_pm (a b : ZMod 3) : stepZ3 a b = 1 ∨ stepZ3 a b = -1 := by
  unfold stepZ3; split_ifs <;> simp

lemma stepZ3_four_cycle {a b c d : ZMod 3}
    (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ a) :
    stepZ3 a b + stepZ3 b c + stepZ3 c d + stepZ3 d a = 0 := by
  have hc : ((stepZ3 a b + stepZ3 b c + stepZ3 c d + stepZ3 d a : ℤ) : ZMod 3) = 0 := by
    push_cast; rw [stepZ3_cast h1, stepZ3_cast h2, stepZ3_cast h3, stepZ3_cast h4]; ring
  rcases stepZ3_pm a b with e1 | e1 <;> rcases stepZ3_pm b c with e2 | e2 <;>
  rcases stepZ3_pm c d with e3 | e3 <;> rcases stepZ3_pm d a with e4 | e4 <;>
  (rw [e1, e2, e3, e4] at hc ⊢; norm_num at hc ⊢; try exact absurd hc (by decide))

lemma stepZ3_symm {a b : ZMod 3} (hne : a ≠ b) : stepZ3 b a = -stepZ3 a b := by
  unfold stepZ3; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | decide

def colorToHGrid (color : Fin m × Fin n → ZMod 3)
    (_h0 : ∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0)
    (hprop : ∀ u v, adjacent u v → color u ≠ color v) : HGrid m n := by
  let col0 (i : ℕ) (hi : i < m) (hn : 0 < n) : ℤ :=
    ∑ r : Fin i, stepZ3 (color (⟨r.val, by omega⟩, ⟨0, hn⟩)) (color (⟨r.val + 1, by omega⟩, ⟨0, hn⟩))
  let rowSum (i : Fin m) (j : ℕ) (hj : j < n) : ℤ :=
    ∑ c : Fin j, stepZ3 (color (i, ⟨c.val, by omega⟩)) (color (i, ⟨c.val + 1, by omega⟩))
  let hf : Fin m × Fin n → ℤ := fun u =>
    col0 u.1.val u.1.isLt (Nat.pos_of_ne_zero (by have := u.2.isLt; omega)) + rowSum u.1 u.2.val u.2.isLt
  have hhoriz : ∀ (i : Fin m) (j : ℕ) (hj : j + 1 < n),
      hf (i, ⟨j + 1, hj⟩) - hf (i, ⟨j, by omega⟩) = stepZ3 (color (i, ⟨j, by omega⟩)) (color (i, ⟨j + 1, hj⟩)) := by
    intro i j hj; simp only [hf, rowSum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; ring
  have hvert : ∀ (i : ℕ) (hi : i + 1 < m) (j : ℕ) (hj : j < n),
      hf (⟨i + 1, hi⟩, ⟨j, hj⟩) - hf (⟨i, by omega⟩, ⟨j, hj⟩) =
        stepZ3 (color (⟨i, by omega⟩, ⟨j, hj⟩)) (color (⟨i + 1, hi⟩, ⟨j, hj⟩)) := by
    intro i hi j hj
    induction j with
    | zero =>
      simp only [hf, col0, rowSum, univ_eq_empty, sum_empty, add_zero, Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last]; ring
    | succ j ih =>
      have := ih (by omega); have := hhoriz ⟨i, by omega⟩ j hj; have := hhoriz ⟨i + 1, hi⟩ j hj
      have := stepZ3_four_cycle (hprop _ _ (adjacent_horiz ⟨i, by omega⟩ j hj))
        (hprop _ _ (adjacent_vert i hi ⟨j + 1, hj⟩))
        (hprop _ _ (adjacent_symm (adjacent_horiz ⟨i + 1, hi⟩ j hj)))
        (hprop _ _ (adjacent_symm (adjacent_vert i hi ⟨j, by omega⟩)))
      have := stepZ3_symm (hprop _ _ (adjacent_horiz ⟨i + 1, hi⟩ j hj))
      have := stepZ3_symm (hprop _ _ (adjacent_vert i hi ⟨j, by omega⟩)); omega
  exact HGrid.ofSteps hf
    (fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ h1 h2 => by simp only at h1 h2; subst h1 h2; simp [hf, col0, rowSum])
    (fun i j hj => by rw [hhoriz i j hj]; exact stepZ3_pm _ _)
    (fun i hi j => by rw [hvert i hi j.val j.isLt]; exact stepZ3_pm _ _)

lemma colorToHGrid_toColor (color : Fin m × Fin n → ZMod 3)
    (h0 : ∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0)
    (hprop : ∀ u v, adjacent u v → color u ≠ color v) :
    (colorToHGrid color h0 hprop).toColor = color := by
  funext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [HGrid.toColor, colorToHGrid, HGrid.ofSteps]
  have hrow : ∀ (j' : ℕ) (hj' : j' < n),
      ((∑ c : Fin j', stepZ3 (color (⟨i, hi⟩, ⟨c.val, by omega⟩)) (color (⟨i, hi⟩, ⟨c.val + 1, by omega⟩)) : ℤ) : ZMod 3) =
      color (⟨i, hi⟩, ⟨j', hj'⟩) - color (⟨i, hi⟩, ⟨0, by omega⟩) := by
    intro j' hj'; induction j' with
    | zero => simp
    | succ j' ih =>
      rw [Fin.sum_univ_castSucc, Int.cast_add]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), stepZ3_cast (hprop _ _ (adjacent_horiz ⟨i, hi⟩ j' hj'))]; ring
  have hcol : ∀ (i' : ℕ) (hi' : i' < m),
      ((∑ r : Fin i', stepZ3 (color (⟨r.val, by omega⟩, ⟨0, by omega⟩)) (color (⟨r.val + 1, by omega⟩, ⟨0, by omega⟩)) : ℤ) : ZMod 3) =
      color (⟨i', hi'⟩, ⟨0, by omega⟩) - color (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    intro i' hi'; induction i' with
    | zero => simp
    | succ i' ih =>
      rw [Fin.sum_univ_castSucc, Int.cast_add]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), stepZ3_cast (hprop _ _ (adjacent_vert i' hi' ⟨0, by omega⟩))]; ring
  rw [Int.cast_add, hcol i hi, hrow j hj, h0 (⟨0, by omega⟩, ⟨0, by omega⟩) rfl rfl]; ring

lemma HGrid.toColor_injective {m n : ℕ} :
    Function.Injective (HGrid.toColor (m := m) (n := n)) := by
  intro g1 g2 h; apply HGrid.ext; funext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hcol : ∀ (i' : ℕ) (hi' : i' < m),
      g1.h (⟨i', hi'⟩, ⟨0, by omega⟩) = g2.h (⟨i', hi'⟩, ⟨0, by omega⟩) := by
    intro i' hi'; induction i' with
    | zero => rw [g1.h0 _ rfl rfl, g2.h0 _ rfl rfl]
    | succ i' ih =>
      have s1 := g1.step _ _ (adjacent_vert i' hi' ⟨0, by omega⟩)
      rw [ih (by omega)] at s1
      exact zmod3_eq_of_pm_eq s1 (g2.step _ _ (adjacent_vert i' hi' ⟨0, by omega⟩)) (congrFun h _)
  have hrow : ∀ (j' : ℕ) (hj' : j' < n),
      g1.h (⟨i, hi⟩, ⟨j', hj'⟩) = g2.h (⟨i, hi⟩, ⟨j', hj'⟩) := by
    intro j' hj'; induction j' with
    | zero => exact hcol i hi
    | succ j' ih =>
      have s1 := g1.step _ _ (adjacent_horiz ⟨i, hi⟩ j' hj')
      rw [ih (by omega)] at s1
      exact zmod3_eq_of_pm_eq s1 (g2.step _ _ (adjacent_horiz ⟨i, hi⟩ j' hj')) (congrFun h _)
  exact hrow j hj

lemma degreeCount_eq_card_HGrid (d m n : ℕ) :
    degreeCount d m n = Fintype.card {g : HGrid m n // g.extCount = d} := by
  unfold degreeCount; rw [← Nat.card_eq_fintype_card]; refine Nat.card_congr (Equiv.symm ?_)
  exact
    { toFun := fun g => ⟨g.1.toColor,
        ⟨fun u h1 h2 => by simp [HGrid.toColor, g.1.h0 u h1 h2],
         fun u v hadj => zmod3_cast_step_ne (g.1.step u v hadj),
         by rw [g.1.extremumCount_toColor, g.2]⟩⟩
      invFun := fun c => ⟨colorToHGrid c.1 c.2.1 c.2.2.1, by
        rw [← (colorToHGrid c.1 c.2.1 c.2.2.1).extremumCount_toColor, colorToHGrid_toColor]; exact c.2.2.2⟩
      left_inv := fun g => Subtype.ext (HGrid.toColor_injective (colorToHGrid_toColor g.1.toColor
        (fun u h1 h2 => by simp [HGrid.toColor, g.1.h0 u h1 h2])
        (fun u v hadj => zmod3_cast_step_ne (g.1.step u v hadj))))
      right_inv := fun c => Subtype.ext (colorToHGrid_toColor c.1 c.2.1 c.2.2.1) }

/-! ## Section 1.2: Transpose, Negation, Extrema Characterization, and Lemma 0 -/

def HGrid.transpose (g : HGrid m n) : HGrid n m where
  h u := g.h (u.2, u.1)
  h0 u h1 h2 := g.h0 (u.2, u.1) h2 h1
  step u v hadj := g.step (u.2, u.1) (v.2, v.1) (adjacent_swap hadj)

lemma HGrid.transpose_val (i j : ℕ) :
    g.transpose.val i j = g.val j i := by
  by_cases hi : i < n <;> by_cases hj : j < m <;> simp [HGrid.val, HGrid.transpose, hi, hj]

lemma HGrid.transpose_eta (i j : ℕ) :
    g.transpose.eta i j = g.vv j i := by
  by_cases hi : i < n <;> by_cases hj : j + 1 < m <;> simp [HGrid.eta, HGrid.vv, g.transpose_val, hi, hj]

lemma HGrid.transpose_vv (i c : ℕ) :
    g.transpose.vv i c = g.eta c i := by
  by_cases hi : i + 1 < n <;> by_cases hc : c < m <;> simp [HGrid.eta, HGrid.vv, g.transpose_val, hi, hc]

lemma HGrid.transpose_extCount : g.transpose.extCount = g.extCount := by
  unfold HGrid.extCount
  refine card_bij (fun u _ => (u.2, u.1)) ?_ (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
  · intro u hu; simp only [mem_filter, mem_univ, true_and, HGrid.isExt] at hu ⊢
    exact fun v w hv hw => hu (v.2, v.1) (w.2, w.1) (adjacent_swap hv) (adjacent_swap hw)
  · intro u hu; rw [mem_filter] at hu
    exact ⟨(u.2, u.1), mem_filter.mpr ⟨mem_univ _, fun v w hv hw =>
      hu.2 (v.2, v.1) (w.2, w.1) (adjacent_swap hv) (adjacent_swap hw)⟩, rfl⟩

def HGrid.neg (g : HGrid m n) : HGrid m n where
  h u := -g.h u
  h0 u h1 h2 := by simp [g.h0 u h1 h2]
  step u v hadj := by
    rw [show -g.h u - -g.h v = -(g.h u - g.h v) by ring, abs_neg]; exact g.step u v hadj

lemma HGrid.neg_val (i j : ℕ) : g.neg.val i j = -g.val i j := by
  by_cases hi : i < m <;> by_cases hj : j < n <;> simp [HGrid.val, HGrid.neg, hi, hj]

lemma HGrid.neg_eta (i j : ℕ) : g.neg.eta i j = -g.eta i j := by
  by_cases h : i < m ∧ j + 1 < n <;> simp [HGrid.eta, g.neg_val, h]; ring

lemma HGrid.neg_vv (i c : ℕ) : g.neg.vv i c = -g.vv i c := by
  by_cases h : i + 1 < m ∧ c < n <;> simp [HGrid.vv, g.neg_val, h]; ring

lemma HGrid.neg_isFlip (i j : ℕ) : g.neg.isFlip i j ↔ g.isFlip i j := by
  simp [HGrid.isFlip, g.neg_eta]

lemma HGrid.neg_isExt (u : Fin m × Fin n) : g.neg.isExt u ↔ g.isExt u := by
  simp [HGrid.isExt, HGrid.neg]

def HGrid.isHMin (g : HGrid m n) (i c : ℕ) : Prop :=
  (0 < c → g.eta i (c - 1) = -1) ∧ (c + 1 < n → g.eta i c = 1)

def HGrid.isHMax (g : HGrid m n) (i c : ℕ) : Prop :=
  (0 < c → g.eta i (c - 1) = 1) ∧ (c + 1 < n → g.eta i c = -1)

def HGrid.isVMin (g : HGrid m n) (i c : ℕ) : Prop :=
  (0 < i → g.vv (i - 1) c = -1) ∧ (i + 1 < m → g.vv i c = 1)

def HGrid.isVMax (g : HGrid m n) (i c : ℕ) : Prop :=
  (0 < i → g.vv (i - 1) c = 1) ∧ (i + 1 < m → g.vv i c = -1)

def HGrid.isVTP (g : HGrid m n) (i c : ℕ) : Prop :=
  0 < i ∧ i + 1 < m ∧ c < n ∧ g.vv (i - 1) c ≠ g.vv i c

lemma HGrid.isExt_iff (_hm : 2 ≤ m) (hn : 2 ≤ n)
    {i c : ℕ} (hi : i < m) (hc : c < n) :
    g.isExt (⟨i, hi⟩, ⟨c, hc⟩) ↔
      (g.isHMin i c ∧ g.isVMin i c) ∨ (g.isHMax i c ∧ g.isVMax i c) := by
  have hex : ∃ v, adjacent ((⟨i, hi⟩ : Fin m), (⟨c, hc⟩ : Fin n)) v := by
    by_cases h0 : c + 1 < n
    · exact ⟨(⟨i, hi⟩, ⟨c + 1, h0⟩), adjacent_horiz ⟨i, hi⟩ c h0⟩
    · exact ⟨(⟨i, hi⟩, ⟨c - 1, by omega⟩), Or.inl ⟨rfl, Or.inr (by simp; omega)⟩⟩
  have hnb : ∀ s : ℤ,
      ((∀ v, adjacent ((⟨i, hi⟩ : Fin m), (⟨c, hc⟩ : Fin n)) v →
          g.h v = g.h (⟨i, hi⟩, ⟨c, hc⟩) + s) ↔
       ((0 < c → g.eta i (c - 1) = -s) ∧ (c + 1 < n → g.eta i c = s) ∧
        (0 < i → g.vv (i - 1) c = -s) ∧ (i + 1 < m → g.vv i c = s))) := by
    intro s; constructor
    · intro hall
      refine ⟨fun hc0 => ?_, fun hcn => ?_, fun hi0 => ?_, fun him => ?_⟩
      · have hv := hall (⟨i, hi⟩, ⟨c - 1, by omega⟩) (Or.inl ⟨rfl, Or.inr (by simp; omega)⟩)
        rw [g.eta_eq hi (by omega), g.val_eq hi (by omega), g.val_eq hi (by omega),
          show (⟨c - 1 + 1, by omega⟩ : Fin n) = ⟨c, hc⟩ from Fin.ext (by simp; omega)]; omega
      · have hv := hall _ (adjacent_horiz ⟨i, hi⟩ c hcn)
        rw [g.eta_eq hi hcn, g.val_eq hi hcn, g.val_eq hi hc]; omega
      · have hv := hall (⟨i - 1, by omega⟩, ⟨c, hc⟩) (Or.inr ⟨rfl, Or.inr (by simp; omega)⟩)
        rw [g.vv_eq (by omega) hc, g.val_eq (by omega) hc, g.val_eq (by omega) hc,
          show (⟨i - 1 + 1, by omega⟩ : Fin m) = ⟨i, hi⟩ from Fin.ext (by simp; omega)]; omega
      · have hv := hall _ (adjacent_vert i him ⟨c, hc⟩)
        rw [g.vv_eq him hc, g.val_eq him hc, g.val_eq hi hc]; omega
    · rintro ⟨hL, hR, hU, hD⟩ ⟨⟨i', hi'⟩, ⟨c', hc'⟩⟩ hadj
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · have : i = i' := congrArg Fin.val h1; subst this; simp only at h2; subst h2
        have := hR hc'; rw [g.eta_eq hi hc', g.val_eq hi hc', g.val_eq hi hc] at this; omega
      · have : i = i' := congrArg Fin.val h1; subst this; simp only at h2
        have he := hL (by omega); rw [show c - 1 = c' by omega, g.eta_eq hi (by omega),
          g.val_eq hi (by omega), g.val_eq hi hc',
          show (⟨c' + 1, by omega⟩ : Fin n) = ⟨c, hc⟩ from Fin.ext (by simp; omega)] at he; omega
      · have : c = c' := congrArg Fin.val h1; subst this; simp only at h2; subst h2
        have := hD hi'; rw [g.vv_eq hi' hc, g.val_eq hi' hc, g.val_eq hi hc] at this; omega
      · have : c = c' := congrArg Fin.val h1; subst this; simp only at h2
        have hv' := hU (by omega); rw [show i - 1 = i' by omega, g.vv_eq (by omega) hc,
          g.val_eq (by omega) hc, g.val_eq hi' hc,
          show (⟨i' + 1, by omega⟩ : Fin m) = ⟨i, hi⟩ from Fin.ext (by simp; omega)] at hv'; omega
  constructor
  · intro hext; rcases hex with ⟨v0, hv0⟩
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (g.step _ v0 hv0) with h1 | h1
    · right
      have h4 := (hnb (-1)).mp fun v hv => by rw [hext v v0 hv hv0]; omega
      exact ⟨⟨by simpa using h4.1, h4.2.1⟩, ⟨by simpa using h4.2.2.1, h4.2.2.2⟩⟩
    · left
      have h4 := (hnb 1).mp fun v hv => by rw [hext v v0 hv hv0]; omega
      exact ⟨⟨h4.1, h4.2.1⟩, ⟨h4.2.2.1, h4.2.2.2⟩⟩
  · rintro (⟨hH, hV⟩ | ⟨hH, hV⟩)
    · have hall := (hnb 1).mpr ⟨hH.1, hH.2, hV.1, hV.2⟩
      exact fun v w hv hw => by rw [hall v hv, hall w hw]
    · have hall := (hnb (-1)).mpr ⟨by simpa using hH.1, hH.2, by simpa using hV.1, hV.2⟩
      exact fun v w hv hw => by rw [hall v hv, hall w hw]

lemma HGrid.not_hMin_and_hMax (hn : 2 ≤ n)
    {i c : ℕ} (_hi : i < m) (hc : c < n) : ¬ (g.isHMin i c ∧ g.isHMax i c) := by
  rintro ⟨h1, h2⟩
  by_cases hc0 : 0 < c
  · have := h1.1 hc0; have := h2.1 hc0; omega
  · have := h1.2 (by omega); have := h2.2 (by omega); omega

/-! ### Lemma 0: Segment Extremum Existence and Width/Height Bounds -/

lemma exists_max_interval {m : ℕ} (P : ℕ → Prop)
    {i : ℕ} (hi : i < m) (hP : P i) :
    ∃ a b : ℕ, a ≤ i ∧ i ≤ b ∧ b < m ∧
      (∀ k, a ≤ k → k ≤ b → P k) ∧ (0 < a → ¬ P (a - 1)) ∧ (b + 1 < m → ¬ P (b + 1)) := by
  have ha : ∃ a ≤ i, (∀ k, a ≤ k → k ≤ i → P k) ∧ (0 < a → ¬ P (a - 1)) := by
    induction i with
    | zero => exact ⟨0, le_refl 0, fun k _ hk2 => (show k = 0 by omega) ▸ hP, by omega⟩
    | succ i ih =>
      by_cases hp : P i
      · rcases ih (by omega) hp with ⟨a, ha1, ha2, ha3⟩
        exact ⟨a, by omega, fun k hk1 hk2 => if h : k ≤ i then ha2 k hk1 h else (show k = i + 1 by omega) ▸ hP, ha3⟩
      · exact ⟨i + 1, le_refl _, fun k hk1 hk2 => (show k = i + 1 by omega) ▸ hP, fun _ => by simpa using hp⟩
  have hb : ∃ b, i ≤ b ∧ b < m ∧ (∀ k, i ≤ k → k ≤ b → P k) ∧ (b + 1 < m → ¬ P (b + 1)) := by
    suffices ∀ t : ℕ, i + t < m → (∀ k, i ≤ k → k ≤ i + t → P k) →
        ∃ b, i + t ≤ b ∧ b < m ∧ (∀ k, i ≤ k → k ≤ b → P k) ∧ (b + 1 < m → ¬ P (b + 1)) from
      this 0 (by omega) fun k hk1 hk2 => (show k = i by omega) ▸ hP
    intro t; induction ht : m - 1 - (i + t) generalizing t with
    | zero => intro hlt hall; exact ⟨i + t, le_refl _, hlt, hall, by omega⟩
    | succ r ih =>
      intro hlt hall
      by_cases hnx : P (i + t + 1)
      · rcases ih (t + 1) (by omega) (by omega) (fun k hk1 hk2 => if h : k ≤ i + t then hall k hk1 h
          else (show k = i + t + 1 by omega) ▸ hnx) with ⟨b, h1, h2, h3, h4⟩
        exact ⟨b, by omega, h2, h3, h4⟩
      · exact ⟨i + t, le_refl _, hlt, hall, fun _ => hnx⟩
  rcases ha with ⟨a, ha1, ha2, ha3⟩; rcases hb with ⟨b, hb1, hb2, hb3, hb4⟩
  exact ⟨a, b, ha1, hb1, hb2, fun k hk1 hk2 => if h : k ≤ i then ha2 k hk1 h else hb3 k (by omega) hk2, ha3, hb4⟩

lemma HGrid.exists_ext_in_col_of_hMin (_hm : 2 ≤ m) (_hn : 2 ≤ n)
    {i c : ℕ} (hi : i < m) (hc : c < n) (hmin : g.isHMin i c) :
    ∃ i' < m, g.isHMin i' c ∧ g.isVMin i' c := by
  rcases exists_max_interval (fun k => g.isHMin k c) hi hmin with ⟨a, b, hai, hib, hbm, hall, hstopA, hstopB⟩
  rcases exists_min_image (Icc a b) (fun k => g.val k c) ⟨i, mem_Icc.mpr ⟨hai, hib⟩⟩ with ⟨i0, hi0, hminv⟩
  rw [mem_Icc] at hi0
  refine ⟨i0, by omega, hall i0 hi0.1 hi0.2, ?_, ?_⟩
  · intro hi0_pos
    by_cases hgt : a < i0
    · have := hminv (i0 - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have heq := g.vv_eq (i := i0 - 1) (by omega) hc; rw [show i0 - 1 + 1 = i0 by omega] at heq
      rcases g.vv_pm (i := i0 - 1) (by omega) hc with hv | hv <;> omega
    · obtain rfl : i0 = a := by omega
      have hnot := hstopA hi0_pos; have hA := hall i0 (le_refl i0) hi0.2
      simp only [HGrid.isHMin, not_and_or, not_forall] at hnot
      rcases hnot with ⟨hc0, hneL⟩ | ⟨hcn, hneR⟩
      · have hfr := g.flip_rule (i := i0 - 1) (j := c - 1) ⟨by omega, by omega, by
          rw [show i0 - 1 + 1 = i0 by omega]; have := hA.1 hc0; intro heq; exact hneL (by omega)⟩
        rw [show c - 1 + 1 = c by omega] at hfr
        rcases g.eta_pm (i := i0 - 1) (j := c - 1) (by omega) (by omega) with h | h <;> [omega; exact absurd h hneL]
      · have hfr := g.flip_rule (i := i0 - 1) (j := c) ⟨by omega, hcn, by
          rw [show i0 - 1 + 1 = i0 by omega]; have := hA.2 hcn; intro heq; exact hneR (by omega)⟩
        rcases g.eta_pm (i := i0 - 1) (j := c) (by omega) hcn with h | h <;> [exact absurd h hneR; omega]
  · intro hi0_lt
    by_cases hlt : i0 < b
    · have := hminv (i0 + 1) (mem_Icc.mpr ⟨by omega, by omega⟩); have := g.vv_eq hi0_lt hc
      rcases g.vv_pm hi0_lt hc with hv | hv <;> omega
    · obtain rfl : i0 = b := by omega
      have hnot := hstopB hi0_lt; have hB := hall i0 hi0.1 (le_refl i0)
      simp only [HGrid.isHMin, not_and_or, not_forall] at hnot
      rcases hnot with ⟨hc0, hneL⟩ | ⟨hcn, hneR⟩
      · have hfr := g.flip_rule (i := i0) (j := c - 1) ⟨hi0_lt, by omega, fun heq => hneL (heq ▸ hB.1 hc0)⟩
        rw [show c - 1 + 1 = c by omega] at hfr; have := hB.1 hc0; omega
      · have hfr := g.flip_rule (i := i0) (j := c) ⟨hi0_lt, hcn, fun heq => hneR (heq ▸ hB.2 hcn)⟩
        have := hB.2 hcn; omega

lemma HGrid.exists_ext_in_col_of_hMax (hm : 2 ≤ m) (hn : 2 ≤ n)
    {i c : ℕ} (hi : i < m) (hc : c < n) (hmax : g.isHMax i c) :
    ∃ i' < m, g.isHMax i' c ∧ g.isVMax i' c := by
  have hmin : g.neg.isHMin i c := ⟨fun hc0 => by rw [g.neg_eta, hmax.1 hc0],
    fun hcn => by rw [g.neg_eta, hmax.2 hcn]; norm_num⟩
  rcases g.neg.exists_ext_in_col_of_hMin hm hn hi hc hmin with ⟨i', hi', hH, hV⟩
  exact ⟨i', hi',
    ⟨fun hc0 => by have := hH.1 hc0; rw [g.neg_eta] at this; omega,
     fun hcn => by have := hH.2 hcn; rw [g.neg_eta] at this; omega⟩,
    ⟨fun hi0 => by have := hV.1 hi0; rw [g.neg_vv] at this; omega,
     fun him => by have := hV.2 him; rw [g.neg_vv] at this; omega⟩⟩

/-! ### Uniform Gaps and Primitiveness -/

def HGrid.isUnifColGap (g : HGrid m n) (j : ℕ) (s : ℤ) : Prop :=
  j + 1 < n ∧ (s = 1 ∨ s = -1) ∧ ∀ i < m, g.eta i j = s

def HGrid.isUnifRowGap (g : HGrid m n) (i : ℕ) (s : ℤ) : Prop :=
  i + 1 < m ∧ (s = 1 ∨ s = -1) ∧ ∀ c < n, g.vv i c = s

def HGrid.unifColGaps (g : HGrid m n) : Finset ℕ :=
  (range (n - 1)).filter (fun j => g.isUnifColGap j 1 ∨ g.isUnifColGap j (-1))

def HGrid.unifRowGaps (g : HGrid m n) : Finset ℕ :=
  (range (m - 1)).filter (fun i => g.isUnifRowGap i 1 ∨ g.isUnifRowGap i (-1))

def HGrid.isColPrim (g : HGrid m n) : Prop :=
  ∀ j, j + 2 < n → ∀ s, ¬ (g.isUnifColGap j s ∧ g.isUnifColGap (j + 1) s)

def HGrid.isRowPrim (g : HGrid m n) : Prop :=
  ∀ i, i + 2 < m → ∀ s, ¬ (g.isUnifRowGap i s ∧ g.isUnifRowGap (i + 1) s)

lemma HGrid.transpose_isUnifColGap (j : ℕ) (s : ℤ) :
    g.transpose.isUnifColGap j s ↔ g.isUnifRowGap j s := by
  simp [HGrid.isUnifColGap, HGrid.isUnifRowGap, g.transpose_eta]

lemma HGrid.transpose_unifColGaps :
    g.transpose.unifColGaps = g.unifRowGaps := by
  ext j; simp [HGrid.unifColGaps, HGrid.unifRowGaps, g.transpose_isUnifColGap]

lemma HGrid.transpose_isColPrim :
    g.transpose.isColPrim ↔ g.isRowPrim := by
  simp [HGrid.isColPrim, HGrid.isRowPrim, g.transpose_isUnifColGap]

lemma HGrid.colPrim_col_has_hExt (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hp : g.isColPrim) {c : ℕ} (hc : c < n) :
    ∃ i < m, g.isHMin i c ∨ g.isHMax i c := by
  by_cases hc0 : c = 0
  · subst hc0
    rcases g.eta_pm (i := 0) (j := 0) (by omega) (by omega) with h | h
    · exact ⟨0, by omega, Or.inl ⟨by omega, fun _ => h⟩⟩
    · exact ⟨0, by omega, Or.inr ⟨by omega, fun _ => h⟩⟩
  · by_cases hcn : c + 1 = n
    · rcases g.eta_pm (i := 0) (j := c - 1) (by omega) (by omega) with h | h
      · exact ⟨0, by omega, Or.inr ⟨fun _ => h, by omega⟩⟩
      · exact ⟨0, by omega, Or.inl ⟨fun _ => h, by omega⟩⟩
    · by_contra hno; push Not at hno
      have heq_all : ∀ i < m, g.eta i (c - 1) = g.eta i c := fun i hi => by
        rcases g.eta_pm hi (j := c - 1) (by omega) with hL | hL <;>
        rcases g.eta_pm hi (j := c) (by omega) with hR | hR
        · omega
        · exact absurd ⟨fun _ => hL, fun _ => hR⟩ (hno i hi).2
        · exact absurd ⟨fun _ => hL, fun _ => hR⟩ (hno i hi).1
        · omega
      by_cases hunif : ∀ i < m, g.eta i (c - 1) = g.eta 0 (c - 1)
      · have hs := g.eta_pm (i := 0) (j := c - 1) (by omega) (by omega)
        exact hp (c - 1) (by omega) (g.eta 0 (c - 1))
          ⟨⟨by omega, hs, hunif⟩, by rw [show c - 1 + 1 = c by omega]; exact ⟨by omega, hs, fun i hi => by rw [← heq_all i hi, hunif i hi]⟩⟩
      · push Not at hunif
        have hfl : ∃ r, r + 1 < m ∧ g.eta r (c - 1) ≠ g.eta (r + 1) (c - 1) := by
          by_contra hnf; push Not at hnf; rcases hunif with ⟨i, hi, hne⟩
          have hall : ∀ k < m, g.eta k (c - 1) = g.eta 0 (c - 1) := fun k hk => by
            induction k with | zero => rfl | succ k ih => rw [← hnf k hk, ih (by omega)]
          exact hne (hall i hi)
        rcases hfl with ⟨r, hr, hne⟩
        have h1 := g.flip_rule (i := r) (j := c - 1) ⟨hr, by omega, hne⟩
        have h2 := g.flip_rule (i := r) (j := c) ⟨hr, by omega, by rw [← heq_all r (by omega), ← heq_all (r + 1) hr]; exact hne⟩
        rw [show c - 1 + 1 = c by omega] at h1
        have := heq_all r (by omega); have := g.eta_pm (i := r) (j := c - 1) (by omega) (by omega); omega

def HGrid.colExtCount (g : HGrid m n) (c : Fin n) : ℕ :=
  (univ.filter (fun i : Fin m => g.isExt (i, c))).card

lemma HGrid.colPrim_col_ext_card_ge_one (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hp : g.isColPrim) (c : Fin n) : 1 ≤ g.colExtCount c := by
  unfold HGrid.colExtCount
  rcases g.colPrim_col_has_hExt hm hn hp c.isLt with ⟨i, hi, hmin | hmax⟩
  · rcases g.exists_ext_in_col_of_hMin hm hn hi c.isLt hmin with ⟨i', hi', hH, hV⟩
    exact card_pos.mpr ⟨⟨i', hi'⟩, mem_filter.mpr ⟨mem_univ _, (g.isExt_iff hm hn hi' c.isLt).mpr (Or.inl ⟨hH, hV⟩)⟩⟩
  · rcases g.exists_ext_in_col_of_hMax hm hn hi c.isLt hmax with ⟨i', hi', hH, hV⟩
    exact card_pos.mpr ⟨⟨i', hi'⟩, mem_filter.mpr ⟨mem_univ _, (g.isExt_iff hm hn hi' c.isLt).mpr (Or.inr ⟨hH, hV⟩)⟩⟩

lemma HGrid.extCount_eq_sum_col_cards :
    g.extCount = ∑ c : Fin n, g.colExtCount c := by
  unfold HGrid.extCount HGrid.colExtCount
  rw [← card_sigma]
  exact card_bij (fun u _ => (⟨u.2, u.1⟩ : Σ _ : Fin n, Fin m)) (by intro u hu; simp_all)
    (fun u1 _ u2 _ h => by cases u1; cases u2; simp_all)
    (fun x hx => ⟨(x.2, x.1), by simp_all, rfl⟩)

lemma HGrid.colPrim_width_le (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hp : g.isColPrim) : n ≤ g.extCount := by
  rw [g.extCount_eq_sum_col_cards]
  calc n = ∑ _c : Fin n, 1 := by simp
    _ ≤ ∑ c : Fin n, g.colExtCount c := sum_le_sum fun c _ => g.colPrim_col_ext_card_ge_one hm hn hp c

lemma HGrid.nonunif_gap_both_signs {j : ℕ} (hj : j + 1 < n)
    (hnu : j ∉ g.unifColGaps) : (∃ i < m, g.eta i j = 1) ∧ (∃ i < m, g.eta i j = -1) := by
  constructor <;>
  · by_contra h; push Not at h; apply hnu
    rw [HGrid.unifColGaps, mem_filter]
    refine ⟨mem_range.mpr (by omega), ?_⟩
    first
    | exact Or.inr ⟨hj, Or.inr rfl, fun i hi => (g.eta_pm hi hj).resolve_left (h i hi)⟩
    | exact Or.inl ⟨hj, Or.inl rfl, fun i hi => (g.eta_pm hi hj).resolve_right (h i hi)⟩

lemma HGrid.colExtCount_ge_two_of_both (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : Fin n} {i1 i2 : ℕ} (hi1 : i1 < m) (hi2 : i2 < m)
    (h1 : g.isHMin i1 c.val) (h2 : g.isHMax i2 c.val) : 2 ≤ g.colExtCount c := by
  rcases g.exists_ext_in_col_of_hMin hm hn hi1 c.isLt h1 with ⟨a, ha, hH1, hV1⟩
  rcases g.exists_ext_in_col_of_hMax hm hn hi2 c.isLt h2 with ⟨b, hb, hH2, hV2⟩
  have hab : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun heq => by
    have : a = b := congrArg Fin.val heq; subst this; exact g.not_hMin_and_hMax hn ha c.isLt ⟨hH1, hH2⟩
  calc 2 = ({⟨a, ha⟩, ⟨b, hb⟩} : Finset (Fin m)).card := (card_pair hab).symm
    _ ≤ g.colExtCount c := card_le_card fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, (g.isExt_iff hm hn ha c.isLt).mpr (Or.inl ⟨hH1, hV1⟩)⟩
      · exact mem_filter.mpr ⟨mem_univ _, (g.isExt_iff hm hn hb c.isLt).mpr (Or.inr ⟨hH2, hV2⟩)⟩

lemma HGrid.colPrim_width_sub_unif_le (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hd : 3 ≤ g.extCount) (hp : g.isColPrim) :
    n - g.unifColGaps.card ≤ g.extCount - 2 := by
  have hle := g.colPrim_width_le hm hn hp
  have hge0 : 0 ∉ g.unifColGaps → 2 ≤ g.colExtCount ⟨0, by omega⟩ := fun hnu => by
    rcases g.nonunif_gap_both_signs (by omega) hnu with ⟨⟨i1, hi1, e1⟩, ⟨i2, hi2, e2⟩⟩
    exact g.colExtCount_ge_two_of_both hm hn (c := ⟨0, by omega⟩) hi1 hi2
      ⟨fun h => by dsimp at h; omega, fun _ => e1⟩ ⟨fun h => by dsimp at h; omega, fun _ => e2⟩
  have hgel : n - 2 ∉ g.unifColGaps → 2 ≤ g.colExtCount ⟨n - 1, by omega⟩ := fun hnu => by
    rcases g.nonunif_gap_both_signs (j := n - 2) (by omega) hnu with ⟨⟨i1, hi1, e1⟩, ⟨i2, hi2, e2⟩⟩
    exact g.colExtCount_ge_two_of_both hm hn (c := ⟨n - 1, by omega⟩) hi2 hi1
      ⟨fun _ => by change g.eta i2 (n - 1 - 1) = -1; rw [show n - 1 - 1 = n - 2 by omega]; exact e2, fun h => by dsimp at h; omega⟩
      ⟨fun _ => by change g.eta i1 (n - 1 - 1) = 1; rw [show n - 1 - 1 = n - 2 by omega]; exact e1, fun h => by dsimp at h; omega⟩
  set C := g.unifColGaps.card
  by_cases hC2 : 2 ≤ C
  · omega
  · by_cases hC1 : C = 1
    · by_cases hn2 : n = 2
      · omega
      · have h0_or : 0 ∉ g.unifColGaps ∨ n - 2 ∉ g.unifColGaps := by
          by_contra hb; push Not at hb
          have h2 : 2 ≤ C := calc 2 = ({0, n - 2} : Finset ℕ).card := (card_pair (by omega)).symm
            _ ≤ g.unifColGaps.card := card_le_card fun x hx => by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> [exact hb.1; exact hb.2]
          omega
        rcases (show ∃ c0 : Fin n, 2 ≤ g.colExtCount c0 from
          h0_or.elim (fun h => ⟨⟨0, by omega⟩, hge0 h⟩) (fun h => ⟨⟨n - 1, by omega⟩, hgel h⟩)) with ⟨c0, hc0⟩
        have hsum : n + 1 ≤ g.extCount := by
          rw [g.extCount_eq_sum_col_cards, ← add_sum_erase univ g.colExtCount (mem_univ c0)]
          have hrest : n - 1 ≤ ∑ c ∈ univ.erase c0, g.colExtCount c :=
            calc n - 1 = ∑ _c ∈ univ.erase c0, 1 := by simp
              _ ≤ _ := sum_le_sum fun c _ => g.colPrim_col_ext_card_ge_one hm hn hp c
          omega
        omega
    · have hC0 : C = 0 := by omega
      let c0 : Fin n := ⟨0, by omega⟩; let c1 : Fin n := ⟨n - 1, by omega⟩
      have hcne : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this; omega
      have hc1_mem : c1 ∈ univ.erase c0 := mem_erase.mpr ⟨hcne.symm, mem_univ c1⟩
      have hsum : n + 2 ≤ g.extCount := by
        rw [g.extCount_eq_sum_col_cards, ← add_sum_erase univ g.colExtCount (mem_univ c0),
            ← add_sum_erase (univ.erase c0) g.colExtCount hc1_mem]
        have hrest : n - 2 ≤ ∑ c ∈ (univ.erase c0).erase c1, g.colExtCount c :=
          calc n - 2 = ((univ.erase c0).erase c1).card := by
                rw [card_erase_of_mem hc1_mem, card_erase_of_mem (mem_univ c0)]; simp; omega
            _ = ∑ _c ∈ (univ.erase c0).erase c1, 1 := by simp
            _ ≤ _ := sum_le_sum fun c _ => g.colPrim_col_ext_card_ge_one hm hn hp c
        have hg0 : 2 ≤ g.colExtCount c0 := hge0 (fun h => by have := card_pos.mpr ⟨0, h⟩; omega)
        have hg1 : 2 ≤ g.colExtCount c1 := hgel (fun h => by have := card_pos.mpr ⟨n - 2, h⟩; omega); omega
      omega

lemma HGrid.rowPrim_height_sub_unif_le (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hd : 3 ≤ g.extCount) (hp : g.isRowPrim) :
    m - g.unifRowGaps.card ≤ g.extCount - 2 := by
  rw [← g.transpose_unifColGaps, ← g.transpose_extCount]
  exact g.transpose.colPrim_width_sub_unif_le hn hm (by rwa [g.transpose_extCount]) (g.transpose_isColPrim.mpr hp)

lemma HGrid.vtp_count_le_extCount (hm : 2 ≤ m) (hn : 2 ≤ n)
    {c : ℕ} (hc : c < n) :
    ((Ioo 0 (m - 1)).filter (fun i => g.vv (i - 1) c ≠ g.vv i c)).card ≤ g.extCount := by
  set S := (Ioo 0 (m - 1)).filter (fun i => g.vv (i - 1) c ≠ g.vv i c)
  have hrow_ext : ∀ i ∈ S, ∃ u : Fin m × Fin n, u.1.val = i ∧ g.isExt u := by
    intro i hi; simp only [S, mem_filter, mem_Ioo] at hi; rcases hi with ⟨⟨hi0, him⟩, hne⟩
    have hgt : g.transpose.isHMin c i ∨ g.transpose.isHMax c i := by
      rcases g.vv_pm (i := i - 1) (by omega) hc with h1 | h1 <;>
      rcases g.vv_pm (i := i) (by omega) hc with h2 | h2
      · omega
      · exact Or.inr ⟨fun _ => by rw [g.transpose_eta]; exact h1, fun _ => by rw [g.transpose_eta]; exact h2⟩
      · exact Or.inl ⟨fun _ => by rw [g.transpose_eta]; exact h1, fun _ => by rw [g.transpose_eta]; exact h2⟩
      · omega
    have from_tr : ∀ c' (hc' : c' < n), g.transpose.isExt (⟨c', hc'⟩, ⟨i, by omega⟩) →
        ∃ u : Fin m × Fin n, u.1.val = i ∧ g.isExt u := fun c' hc' hext_t =>
      ⟨(⟨i, by omega⟩, ⟨c', hc'⟩), rfl, fun v w hv hw =>
        hext_t (v.2, v.1) (w.2, w.1) (adjacent_swap hv) (adjacent_swap hw)⟩
    rcases hgt with hmin | hmax
    · rcases g.transpose.exists_ext_in_col_of_hMin hn hm hc (by omega) hmin with ⟨c', hc', hH, hV⟩
      exact from_tr c' hc' ((g.transpose.isExt_iff hn hm hc' (by omega)).mpr (Or.inl ⟨hH, hV⟩))
    · rcases g.transpose.exists_ext_in_col_of_hMax hn hm hc (by omega) hmax with ⟨c', hc', hH, hV⟩
      exact from_tr c' hc' ((g.transpose.isExt_iff hn hm hc' (by omega)).mpr (Or.inr ⟨hH, hV⟩))
  unfold HGrid.extCount
  refine card_le_card_of_injOn
    (fun i => if h : i ∈ S then (hrow_ext i h).choose else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
  · intro i hi; have hi' : i ∈ S := hi; rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, by simp only [hi', dite_true]; exact (hrow_ext i hi').choose_spec.2⟩
  · intro i1 h1 i2 h2 heq; simp only [mem_coe] at h1 h2; simp only [h1, h2, dite_true] at heq
    rw [← (hrow_ext i1 h1).choose_spec.1, ← (hrow_ext i2 h2).choose_spec.1, heq]

/-! ## Section 1.3: Column Signatures, Multiplicities, and Compression Bijections -/

structure ColSig (n0 : ℕ) where
  U : Finset (Fin (n0 - 1))
  eps : Fin (n0 - 1) → Bool
  canon : ∀ j, j ∉ U → eps j = false
  alt : ∀ j : Fin (n0 - 1), ∀ h : j.val + 1 < n0 - 1,
    j ∈ U → (⟨j.val + 1, h⟩ : Fin (n0 - 1)) ∈ U → eps j ≠ eps ⟨j.val + 1, h⟩

lemma ColSig.ext {n0 : ℕ} {s1 s2 : ColSig n0} (hU : s1.U = s2.U) (he : s1.eps = s2.eps) :
    s1 = s2 := by cases s1; cases s2; congr

instance instFintypeColSig (n0 : ℕ) : Fintype (ColSig n0) :=
  Fintype.ofInjective (fun s : ColSig n0 => (s.U, s.eps)) fun _ _ h =>
    ColSig.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

def HGrid.colSigOf {m n0 : ℕ} (g : HGrid m n0) (hp : g.isColPrim) : ColSig n0 where
  U := univ.filter (fun j : Fin (n0 - 1) => g.isUnifColGap j.val 1 ∨ g.isUnifColGap j.val (-1))
  eps j := decide (g.isUnifColGap j.val 1)
  canon j hj := by simp only [mem_filter, mem_univ, true_and, not_or] at hj; simp [hj.1]
  alt j h hj1 hj2 heq := by
    rw [mem_filter] at hj1 hj2
    by_cases h1 : g.isUnifColGap j.val 1
    · exact hp j.val (by omega) 1 ⟨h1, of_decide_eq_true (by simpa [h1] using heq.symm)⟩
    · exact hp j.val (by omega) (-1) ⟨hj1.2.resolve_left h1,
        hj2.2.resolve_left (of_decide_eq_false (by simpa [h1] using heq.symm))⟩

lemma HGrid.colSigOf_card {m n0 : ℕ} (g : HGrid m n0) (hp : g.isColPrim) :
    (g.colSigOf hp).U.card = g.unifColGaps.card := by
  unfold HGrid.colSigOf HGrid.unifColGaps
  exact card_bij (fun (j : Fin (n0 - 1)) _ => j.val)
    (fun j hj => mem_filter.mpr ⟨mem_range.mpr j.isLt, (mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h => Fin.ext h)
    (fun j hj => ⟨⟨j, mem_range.mp (mem_filter.mp hj).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩)

def Mult (n0 n : ℕ) (U : Finset ℕ) : Type :=
  {μ : Fin (n0 - 1) → ℕ // (∀ j, 1 ≤ μ j) ∧ (∀ j, j.val ∉ U → μ j = 1) ∧ ∑ j, μ j = n - 1}

instance instFintypeMult (n0 n : ℕ) (U : Finset ℕ) : Fintype (Mult n0 n U) :=
  Fintype.ofInjective (fun (μ : Mult n0 n U) j =>
    (⟨μ.1 j, by
      have := single_le_sum (f := μ.1) (fun _ _ => Nat.zero_le _) (mem_univ j)
      have := μ.2.2.2; have := μ.2.1 j; omega⟩ : Fin n))
    fun _ _ h => Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j))

instance instFintypeNatSum (k s : ℕ) : Fintype {f : Fin k → ℕ // ∑ i, f i = s} :=
  Fintype.ofInjective (fun f i =>
    (⟨f.1 i, by have := single_le_sum (f := f.1) (fun _ _ => Nat.zero_le _) (mem_univ i); rw [f.2] at this; omega⟩ : Fin (s + 1)))
    fun _ _ h => Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

lemma card_nat_sum_eq (k s : ℕ) (hk : 1 ≤ k) :
    Fintype.card {f : Fin k → ℕ // ∑ i, f i = s} = Nat.choose (s + k - 1) (k - 1) := by
  induction k generalizing s with
  | zero => omega
  | succ k ihk =>
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.add_sub_cancel]; rw [Fintype.card_eq_one_iff]
      exact ⟨⟨fun _ => s, by simp⟩, fun ⟨f, hf⟩ => Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; simpa using hf)⟩
    | succ k =>
      induction s with
      | zero =>
        simp only [zero_add, Nat.add_sub_cancel, Nat.choose_self]; rw [Fintype.card_eq_one_iff]
        exact ⟨⟨fun _ => 0, by simp⟩, fun ⟨f, hf⟩ => Subtype.ext (funext fun i => by
          have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i); change f i = 0; omega)⟩
      | succ s ihs =>
        let e : {f : Fin (k + 2) → ℕ // ∑ i, f i = s + 1} ≃
            {f : Fin (k + 1) → ℕ // ∑ i, f i = s + 1} ⊕ {f : Fin (k + 2) → ℕ // ∑ i, f i = s} :=
          { toFun := fun ⟨f, hf⟩ =>
              if h0 : f (Fin.last (k + 1)) = 0 then
                Sum.inl ⟨fun i => f i.castSucc, by rw [Fin.sum_univ_castSucc, h0, add_zero] at hf; exact hf⟩
              else
                Sum.inr ⟨fun i => if i = Fin.last (k + 1) then f i - 1 else f i, by
                  rw [Fin.sum_univ_castSucc] at hf ⊢; simp only [Fin.castSucc_ne_last, ↓reduceIte]; omega⟩
            invFun := fun
              | Sum.inl ⟨g, hg⟩ => ⟨Fin.snoc g 0, by rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hg]⟩
              | Sum.inr ⟨g, hg⟩ => ⟨fun i => if i = Fin.last (k + 1) then g i + 1 else g i, by
                  rw [Fin.sum_univ_castSucc] at hg ⊢; simp only [Fin.castSucc_ne_last, ↓reduceIte]; omega⟩
            left_inv := fun ⟨f, hf⟩ => by
              by_cases h0 : f (Fin.last (k + 1)) = 0
              · simp only [h0, dite_true]; apply Subtype.ext; funext i
                refine Fin.lastCases (by simp [Fin.snoc_last, h0]) (fun _ => by simp [Fin.snoc_castSucc]) i
              · simp only [h0, dite_false]; apply Subtype.ext; funext i
                by_cases hi : i = Fin.last (k + 1) <;> [subst hi; simp [hi]]; simp; omega
            right_inv := fun
              | Sum.inl ⟨g, hg⟩ => by simp [Fin.snoc_last, Fin.snoc_castSucc]
              | Sum.inr ⟨g, hg⟩ => by
                simp only [↓reduceIte, Nat.succ_ne_zero, dite_false]; congr 1; apply Subtype.ext; funext i
                by_cases hi : i = Fin.last (k + 1) <;> [subst hi; simp [hi]]; simp }
        rw [Fintype.card_congr e, Fintype.card_sum, ihk (s + 1) (by omega), ihs,
            show s + 1 + (k + 2) - 1 = (s + k + 1) + 1 by omega,
            show s + 1 + (k + 1) - 1 = s + k + 1 by omega,
            show s + (k + 2) - 1 = s + k + 1 by omega]
        exact (Nat.choose_succ_succ (s + k + 1) k).symm

lemma card_Mult {n0 n : ℕ} {U : Finset ℕ} (hn0 : 2 ≤ n0) (hn : 2 ≤ n)
    (hU : ∀ j ∈ U, j < n0 - 1) :
    Fintype.card (Mult n0 n U) =
      if U.card = 0 then (if n = n0 then 1 else 0)
      else if n0 ≤ n then Nat.choose (n - n0 + U.card - 1) (U.card - 1) else 0 := by
  have hsum_ge : ∀ μ : Mult n0 n U, n0 ≤ n := fun μ => by
    have h1 : n0 - 1 ≤ ∑ j : Fin (n0 - 1), μ.1 j :=
      calc n0 - 1 = ∑ _j : Fin (n0 - 1), 1 := by simp
        _ ≤ _ := sum_le_sum fun j _ => μ.2.1 j
    rw [μ.2.2.2] at h1; omega
  by_cases hU0 : U.card = 0
  · simp only [hU0, ↓reduceIte]; have hUe : U = ∅ := card_eq_zero.mp hU0
    by_cases heq : n = n0
    · subst heq; simp only [↓reduceIte]; rw [Fintype.card_eq_one_iff]
      exact ⟨⟨fun _ => 1, fun _ => le_refl 1, fun _ _ => rfl, by simp⟩,
        fun μ => Subtype.ext (funext fun j => μ.2.2.1 j (by rw [hUe]; simp))⟩
    · simp only [heq, ↓reduceIte]; rw [Fintype.card_eq_zero_iff]
      exact ⟨fun μ => heq (by
        have hs := μ.2.2.2
        simp only [fun j => μ.2.2.1 j (by rw [hUe]; simp), sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
        omega)⟩
  · simp only [hU0, ↓reduceIte]
    by_cases hle : n0 ≤ n
    · simp only [hle, ↓reduceIte]
      let eU : Fin U.card ≃ {j : Fin (n0 - 1) // j.val ∈ U} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype]
          exact card_bij (fun (j : Fin (n0 - 1)) _ => j.val) (fun _ hj => (mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h) (fun j hj => ⟨⟨j, hU j hj⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩))).symm
      have hsum_emb : ∀ (g : Fin (n0 - 1) → ℕ), (∀ j, j.val ∉ U → g j = 0) →
          ∑ j : Fin (n0 - 1), g j = ∑ i : Fin U.card, g (eU i).1 := fun g hg => by
        rw [← sum_subset (filter_subset (fun j : Fin (n0 - 1) => j.val ∈ U) univ)
          (fun j _ hj => hg j fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩))]
        symm
        exact sum_bij (fun i _ => (eU i).1) (fun i _ => mem_filter.mpr ⟨mem_univ _, (eU i).2⟩)
          (fun _ _ _ _ h => eU.injective (Subtype.ext h))
          (fun j hj => ⟨eU.symm ⟨j, (mem_filter.mp hj).2⟩, mem_univ _, by simp⟩) (fun _ _ => rfl)
      have hbij : Mult n0 n U ≃ {f : Fin U.card → ℕ // ∑ i, f i = n - n0} :=
        { toFun := fun μ => ⟨fun i => μ.1 (eU i).1 - 1, by
            have hs : ∑ j : Fin (n0 - 1), (μ.1 j - 1 + 1) = n - 1 := by
              convert μ.2.2.2 using 2 with j; exact Nat.sub_add_cancel (μ.2.1 j)
            rw [sum_add_distrib] at hs
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
            rw [← hsum_emb (fun j => μ.1 j - 1) (fun j hj => by rw [μ.2.2.1 j hj])]; omega⟩
          invFun := fun ⟨f, hf⟩ =>
            ⟨fun j => if h : j.val ∈ U then f (eU.symm ⟨j, h⟩) + 1 else 1,
             fun j => by dsimp only; split_ifs <;> omega,
             fun j hj => by simp [hj],
             by
              have hsp : ∑ j : Fin (n0 - 1), (if h : j.val ∈ U then f (eU.symm ⟨j, h⟩) + 1 else 1) =
                  (∑ j : Fin (n0 - 1), if h : j.val ∈ U then f (eU.symm ⟨j, h⟩) else 0) + ∑ _j : Fin (n0 - 1), 1 := by
                rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by split_ifs <;> omega
              rw [hsp, hsum_emb _ (fun j hj => by simp [hj])]
              simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              have : ∑ i : Fin U.card, (if h : (eU i).1.val ∈ U then f (eU.symm ⟨(eU i).1, h⟩) else 0) =
                  ∑ i : Fin U.card, f i := sum_congr rfl fun i _ => by simp [(eU i).2]
              rw [this, hf]; omega⟩
          left_inv := fun μ => Subtype.ext (funext fun j => by
            by_cases h : j.val ∈ U
            · simp only [h, dite_true, Equiv.apply_symm_apply]; exact Nat.sub_add_cancel (μ.2.1 j)
            · simp only [h, dite_false]; exact (μ.2.2.1 j h).symm)
          right_inv := fun ⟨_, _⟩ => Subtype.ext (funext fun i => by simp [(eU i).2]) }
      rw [Fintype.card_congr hbij, card_nat_sum_eq U.card (n - n0) (by omega)]
    · simp only [hle, ↓reduceIte]; rw [Fintype.card_eq_zero_iff]; exact ⟨fun μ => hle (hsum_ge μ)⟩

/-! ### Column Expansion and Compression -/

def multPref {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U) (k : ℕ) : ℕ :=
  ∑ j : Fin (n0 - 1), if j.val < k then μ.1 j else 0

lemma multPref_zero {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U) : multPref μ 0 = 0 := by
  simp [multPref]

lemma multPref_succ {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U) {k : ℕ} (hk : k < n0 - 1) :
    multPref μ (k + 1) = multPref μ k + μ.1 ⟨k, hk⟩ := by
  unfold multPref
  rw [← add_sum_erase _ _ (mem_univ (⟨k, hk⟩ : Fin (n0 - 1))),
      ← add_sum_erase _ _ (mem_univ (⟨k, hk⟩ : Fin (n0 - 1)))]
  simp only [Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl, zero_add]
  have heq : ∑ j ∈ univ.erase ⟨k, hk⟩, (if j.val < k + 1 then μ.1 j else 0) =
      ∑ j ∈ univ.erase ⟨k, hk⟩, (if j.val < k then μ.1 j else 0) :=
    sum_congr rfl fun j hj => by
      have hne : j.val ≠ k := fun h => (mem_erase.mp hj).1 (Fin.ext h)
      by_cases h : j.val < k <;> simp [h, show j.val < k + 1 ↔ j.val < k by omega]
  rw [heq]; ring

lemma multPref_last {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U) :
    multPref μ (n0 - 1) = n - 1 := by
  unfold multPref
  have : ∑ j : Fin (n0 - 1), (if j.val < n0 - 1 then μ.1 j else 0) = ∑ j : Fin (n0 - 1), μ.1 j :=
    sum_congr rfl fun j _ => by simp [j.isLt]
  rw [this, μ.2.2.2]

lemma multPref_strictMono {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U)
    {a b : ℕ} (hab : a < b) (hb : b ≤ n0 - 1) : multPref μ a < multPref μ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [multPref_succ μ (by omega)]; have := μ.2.1 ⟨b, by omega⟩
    by_cases ha : a = b <;> [subst ha; have := ih (by omega) (by omega)] <;> omega

lemma multPref_mono {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n0 - 1) : multPref μ a ≤ multPref μ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (multPref_strictMono μ hlt hb)

def colIdx {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U) (c : ℕ) : ℕ :=
  ((range (n0 - 1)).filter (fun j => multPref μ (j + 1) ≤ c)).card

lemma colIdx_eq_of_between {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U)
    {j c : ℕ} (hj : j < n0 - 1) (h1 : multPref μ j ≤ c) (h2 : c < multPref μ (j + 1)) :
    colIdx μ c = j := by
  unfold colIdx
  have hset : (range (n0 - 1)).filter (fun k => multPref μ (k + 1) ≤ c) = range j := by
    ext k; simp only [mem_filter, mem_range]
    exact ⟨fun ⟨hk, hle⟩ => by by_contra hge; have := multPref_mono μ (a := j + 1) (b := k + 1) (by omega) (by omega); omega,
           fun hk => ⟨by omega, by have := multPref_mono μ (a := k + 1) (b := j) (by omega) (by omega); omega⟩⟩
  rw [hset, card_range]

lemma colIdx_last {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U) : colIdx μ (n - 1) = n0 - 1 := by
  unfold colIdx
  have hset : (range (n0 - 1)).filter (fun k => multPref μ (k + 1) ≤ n - 1) = range (n0 - 1) := by
    ext k; simp only [mem_filter, mem_range, and_iff_left_iff_imp]
    intro hk; rw [← multPref_last μ]; exact multPref_mono μ (by omega) (le_refl _)
  rw [hset, card_range]

lemma colIdx_pref {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U)
    {j : ℕ} (hj : j < n0) : colIdx μ (multPref μ j) = j := by
  by_cases hlast : j = n0 - 1
  · subst hlast; rw [multPref_last, colIdx_last]
  · exact colIdx_eq_of_between μ (by omega) (le_refl _) (multPref_strictMono μ (by omega) (by omega))

lemma colIdx_bounds {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U) {c : ℕ} (hc : c < n - 1) :
    colIdx μ c < n0 - 1 ∧ multPref μ (colIdx μ c) ≤ c ∧ c < multPref μ (colIdx μ c + 1) := by
  set S := (range (n0 - 1)).filter (fun k => multPref μ (k + 1) ≤ c)
  have hj_le : S.card ≤ n0 - 1 := le_trans (card_filter_le _ _) (by rw [card_range])
  have hj_lt : S.card < n0 - 1 := by
    by_contra hge; have hcard : S.card = (range (n0 - 1)).card := by rw [card_range]; omega
    have hsub := eq_of_subset_of_card_le (filter_subset _ _) (le_of_eq hcard.symm)
    have hpos : 0 < n0 - 1 := by
      by_contra h0; have hlast := multPref_last μ; rw [show n0 - 1 = 0 by omega, multPref_zero] at hlast; omega
    have hle := (mem_filter.mp (hsub ▸ mem_range.mpr (show n0 - 2 < n0 - 1 by omega))).2
    rw [show n0 - 2 + 1 = n0 - 1 by omega, multPref_last] at hle; omega
  have h1 : multPref μ S.card ≤ c := by
    by_cases hj0 : S.card = 0
    · rw [hj0, multPref_zero]; omega
    · by_contra hgt
      have hsub : S ⊆ range (S.card - 1) := fun k hk => by
        rw [mem_filter, mem_range] at hk; rw [mem_range]; by_contra hkge
        have := multPref_mono μ (a := S.card) (b := k + 1) (by omega) (by omega); omega
      have := (card_le_card hsub).trans_eq (card_range _); omega
  have h2 : c < multPref μ (S.card + 1) := by
    by_contra hle
    have hsub : range (S.card + 1) ⊆ S := fun k hk => by
      rw [mem_range] at hk; refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      have := multPref_mono μ (a := k + 1) (b := S.card + 1) (by omega) (by omega); omega
    have := (card_range _).symm.trans_le (card_le_card hsub); omega
  exact ⟨hj_lt, h1, h2⟩

lemma colIdx_lt_n0 {n0 n : ℕ} {U : Finset ℕ} (μ : Mult n0 n U) (hn0 : 2 ≤ n0)
    {c : ℕ} (hc : c < n) : colIdx μ c < n0 := by
  by_cases hlast : c = n - 1
  · subst hlast; rw [colIdx_last]; omega
  · have := (colIdx_bounds μ (c := c) (by omega)).1; omega

lemma HGrid.val_eq_col0_add_eta_sum {i c : ℕ}
    (hi : i < m) (hc : c < n) : g.val i c = g.val i 0 + ∑ t : Fin c, g.eta i t.val := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have := ih (by omega); have := g.eta_eq hi hc; omega

lemma HGrid.expandCols_offset_indep {m n0 n : ℕ} (g0 : HGrid m n0) (_hm : 2 ≤ m) (hn0 : 2 ≤ n0)
    (μ : Mult n0 n g0.unifColGaps) {i1 i2 c : ℕ} (hi1 : i1 < m) (hi2 : i2 < m) (hc : c < n) :
    (g0.val i1 0 + ∑ t : Fin c, g0.eta i1 (colIdx μ t.val)) - g0.val i1 (colIdx μ c) =
    (g0.val i2 0 + ∑ t : Fin c, g0.eta i2 (colIdx μ t.val)) - g0.val i2 (colIdx μ c) := by
  induction c with
  | zero =>
    have hc0 : colIdx μ 0 = 0 := by have := colIdx_pref μ (j := 0) (by omega); rwa [multPref_zero] at this
    simp [hc0]
  | succ c ih =>
    have hprev := ih (by omega)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rcases colIdx_bounds μ (c := c) (by omega) with ⟨hj, h1, h2⟩
    set j := colIdx μ c
    by_cases hstep : c + 1 = multPref μ (j + 1)
    · rw [hstep, colIdx_pref μ (by omega)]
      have := g0.eta_eq hi1 (j := j) (by omega); have := g0.eta_eq hi2 (j := j) (by omega); omega
    · rw [colIdx_eq_of_between μ hj (by omega) (by omega)]
      have hmem : j ∈ g0.unifColGaps := by
        by_contra hnot; have := μ.2.2.1 ⟨j, hj⟩ hnot; have := multPref_succ μ hj; omega
      rcases (mem_filter.mp hmem).2 with ⟨_, _, hall⟩ | ⟨_, _, hall⟩ <;>
        have := hall i1 hi1 <;> have := hall i2 hi2 <;> omega

def expandCols {m n0 n : ℕ} (g0 : HGrid m n0) (hm : 2 ≤ m) (hn0 : 2 ≤ n0)
    (μ : Mult n0 n g0.unifColGaps) : HGrid m n := by
  let hf : Fin m × Fin n → ℤ := fun u =>
    g0.val u.1.val 0 + ∑ t : Fin u.2.val, g0.eta u.1.val (colIdx μ t.val)
  exact HGrid.ofSteps hf
    (fun ⟨⟨i, hi⟩, ⟨c, hc⟩⟩ h1 h2 => by
      simp only at h1 h2; subst h1 h2
      simp only [hf, univ_eq_empty, sum_empty, add_zero]; exact g0.val_zero_zero hi (by omega))
    (fun i c hc => by
      rw [show hf (i, ⟨c + 1, hc⟩) - hf (i, ⟨c, by omega⟩) = g0.eta i.val (colIdx μ c) by
        simp only [hf, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; ring]
      exact g0.eta_pm i.isLt (by have := (colIdx_bounds μ (c := c) (by omega)).1; omega))
    (fun i hi c => by
      rw [show hf (⟨i + 1, hi⟩, c) - hf (⟨i, by omega⟩, c) = g0.vv i (colIdx μ c.val) by
        have := g0.expandCols_offset_indep hm hn0 μ (i1 := i + 1) (i2 := i) hi (by omega) c.isLt
        have := g0.vv_eq hi (colIdx_lt_n0 μ hn0 c.isLt); dsimp only [hf]; omega]
      exact g0.vv_pm hi (colIdx_lt_n0 μ hn0 c.isLt))

lemma expandCols_eta {m n0 n : ℕ} (g0 : HGrid m n0) (hm : 2 ≤ m) (hn0 : 2 ≤ n0)
    (μ : Mult n0 n g0.unifColGaps) {i c : ℕ} (hi : i < m) (hc : c + 1 < n) :
    (expandCols g0 hm hn0 μ).eta i c = g0.eta i (colIdx μ c) := by
  rw [(expandCols g0 hm hn0 μ).eta_eq hi hc, (expandCols g0 hm hn0 μ).val_eq hi hc,
      (expandCols g0 hm hn0 μ).val_eq hi (by omega)]
  simp only [expandCols, HGrid.ofSteps, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; ring

lemma expandCols_vv {m n0 n : ℕ} (g0 : HGrid m n0) (hm : 2 ≤ m) (hn0 : 2 ≤ n0)
    (μ : Mult n0 n g0.unifColGaps) {i c : ℕ} (hi : i + 1 < m) (hc : c < n) :
    (expandCols g0 hm hn0 μ).vv i c = g0.vv i (colIdx μ c) := by
  rw [(expandCols g0 hm hn0 μ).vv_eq hi hc, (expandCols g0 hm hn0 μ).val_eq hi hc,
      (expandCols g0 hm hn0 μ).val_eq (by omega) hc]
  simp only [expandCols, HGrid.ofSteps]
  have := g0.expandCols_offset_indep hm hn0 μ (i1 := i + 1) (i2 := i) hi (by omega) hc
  have := g0.vv_eq hi (colIdx_lt_n0 μ hn0 hc); omega

lemma expandCols_val_col0 {m n0 n : ℕ} (g0 : HGrid m n0) (hm : 2 ≤ m) (hn0 : 2 ≤ n0)
    (μ : Mult n0 n g0.unifColGaps) {i : ℕ} (hi : i < m) (hn : 2 ≤ n) :
    (expandCols g0 hm hn0 μ).val i 0 = g0.val i 0 := by
  rw [(expandCols g0 hm hn0 μ).val_eq hi (by omega)]; simp [expandCols, HGrid.ofSteps]

lemma expandCols_isUnifColGap {m n0 n : ℕ} (g0 : HGrid m n0) (hm : 2 ≤ m) (hn0 : 2 ≤ n0)
    (μ : Mult n0 n g0.unifColGaps) {c : ℕ} (hc : c + 1 < n) (s : ℤ) :
    (expandCols g0 hm hn0 μ).isUnifColGap c s ↔ g0.isUnifColGap (colIdx μ c) s := by
  have hjlt : colIdx μ c + 1 < n0 := by have := (colIdx_bounds μ (c := c) (by omega)).1; omega
  simp only [HGrid.isUnifColGap, hc, hjlt, true_and]
  exact ⟨fun ⟨hs, hall⟩ => ⟨hs, fun i hi => by rw [← expandCols_eta g0 hm hn0 μ hi hc]; exact hall i hi⟩,
         fun ⟨hs, hall⟩ => ⟨hs, fun i hi => by rw [expandCols_eta g0 hm hn0 μ hi hc]; exact hall i hi⟩⟩

lemma expandCols_isUnifRowGap {m n0 n : ℕ} (g0 : HGrid m n0) (hm : 2 ≤ m) (hn0 : 2 ≤ n0)
    (μ : Mult n0 n g0.unifColGaps) (i : ℕ) (s : ℤ) :
    (expandCols g0 hm hn0 μ).isUnifRowGap i s ↔ g0.isUnifRowGap i s := by
  simp only [HGrid.isUnifRowGap]; constructor
  · rintro ⟨hi, hs, hall⟩; refine ⟨hi, hs, fun j hj => ?_⟩
    have hc : multPref μ j < n := by
      have hmono := multPref_mono μ (a := j) (b := n0 - 1) (by omega) (le_refl _)
      rw [multPref_last] at hmono
      have h1 : n0 - 1 ≤ ∑ k : Fin (n0 - 1), μ.1 k :=
        calc n0 - 1 = ∑ _k : Fin (n0 - 1), 1 := by simp
          _ ≤ _ := sum_le_sum fun k _ => μ.2.1 k
      rw [μ.2.2.2] at h1; omega
    have hvv := expandCols_vv g0 hm hn0 μ hi hc; rw [colIdx_pref μ hj] at hvv
    rw [← hvv]; exact hall (multPref μ j) hc
  · rintro ⟨hi, hs, hall⟩
    exact ⟨hi, hs, fun c hc => by rw [expandCols_vv g0 hm hn0 μ hi hc]; exact hall _ (colIdx_lt_n0 μ hn0 hc)⟩

lemma expandCols_extCount {m n0 n : ℕ} (g0 : HGrid m n0) (hm : 2 ≤ m) (hn0 : 2 ≤ n0)
    (hn : 2 ≤ n) (μ : Mult n0 n g0.unifColGaps) :
    (expandCols g0 hm hn0 μ).extCount = g0.extCount := by
  set g := expandCols g0 hm hn0 μ
  have hpref_lt : ∀ j < n0, multPref μ j < n := fun j hj => by
    have := multPref_mono μ (a := j) (b := n0 - 1) (by omega) (le_refl _); rw [multPref_last] at this; omega
  have hcolIdx_prev : ∀ j, 0 < j → j < n0 → colIdx μ (multPref μ j - 1) = j - 1 := fun j hj0 hjn => by
    have := multPref_strictMono μ (a := j - 1) (b := j) (by omega) (by omega)
    exact colIdx_eq_of_between μ (j := j - 1) (by omega) (by omega) (by rw [show j - 1 + 1 = j by omega]; omega)
  have hnot_pref : ∀ (i : Fin m) (c : Fin n), (∀ j < n0, c.val ≠ multPref μ j) → ¬ g.isExt (i, c) := by
    intro i c hnot hext
    have hc_pos : 0 < c.val := by have := hnot 0 (by omega); rw [multPref_zero] at this; omega
    have hc_lt : c.val + 1 < n := by have := hnot (n0 - 1) (by omega); rw [multPref_last] at this; omega
    rcases colIdx_bounds μ (c := c.val) (by omega) with ⟨hj, h1, h2⟩
    have hgt : multPref μ (colIdx μ c.val) < c.val := by have := hnot (colIdx μ c.val) (by omega); omega
    have he1 : g.eta i.val (c.val - 1) = g0.eta i.val (colIdx μ c.val) := by
      rw [expandCols_eta g0 hm hn0 μ i.isLt (by omega), colIdx_eq_of_between μ hj (by omega) (by omega)]
    have he2 : g.eta i.val c.val = g0.eta i.val (colIdx μ c.val) :=
      expandCols_eta g0 hm hn0 μ i.isLt hc_lt
    rcases (g.isExt_iff hm hn i.isLt c.isLt).mp hext with ⟨hH, _⟩ | ⟨hH, _⟩
    · have := hH.1 hc_pos; have := hH.2 hc_lt; omega
    · have := hH.1 hc_pos; have := hH.2 hc_lt; omega
  have hext_iff : ∀ (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n0),
      g.isExt (⟨i, hi⟩, ⟨multPref μ j, hpref_lt j hj⟩) ↔ g0.isExt (⟨i, hi⟩, ⟨j, hj⟩) := by
    intro i hi j hj
    rw [g.isExt_iff hm hn hi (hpref_lt j hj), g0.isExt_iff hm hn0 hi hj]
    have hL : 0 < multPref μ j ↔ 0 < j :=
      ⟨fun h => by by_contra h0; rw [show j = 0 by omega, multPref_zero] at h; omega,
       fun h => by have := multPref_strictMono μ (a := 0) (b := j) h (by omega); rw [multPref_zero] at this; omega⟩
    have hR : multPref μ j + 1 < n ↔ j + 1 < n0 :=
      ⟨fun h => by by_contra hge; rw [show j = n0 - 1 by omega, multPref_last] at h; omega,
       fun h => by have := multPref_strictMono μ (a := j) (b := n0 - 1) (by omega) (le_refl _); rw [multPref_last] at this; omega⟩
    have hvv : ∀ k, k + 1 < m → g.vv k (multPref μ j) = g0.vv k j := fun k hk => by
      rw [expandCols_vv g0 hm hn0 μ hk (hpref_lt j hj), colIdx_pref μ hj]
    have hEL : ∀ hj0 : 0 < j, g.eta i (multPref μ j - 1) = g0.eta i (j - 1) := fun hj0 => by
      rw [expandCols_eta g0 hm hn0 μ hi (by have := hL.mpr hj0; have := hpref_lt j hj; omega), hcolIdx_prev j hj0 hj]
    have hER : ∀ hjn : j + 1 < n0, g.eta i (multPref μ j) = g0.eta i j := fun hjn => by
      rw [expandCols_eta g0 hm hn0 μ hi (hR.mpr hjn), colIdx_pref μ hj]
    simp only [HGrid.isHMin, HGrid.isHMax, HGrid.isVMin, HGrid.isVMax]
    refine or_congr (and_congr (and_congr ?_ ?_) (and_congr ?_ ?_)) (and_congr (and_congr ?_ ?_) (and_congr ?_ ?_)) <;>
    first
    | exact ⟨fun h hj0 => hEL hj0 ▸ h (hL.mpr hj0), fun h hp => (hEL (hL.mp hp)).symm ▸ h (hL.mp hp)⟩
    | exact ⟨fun h hjn => hER hjn ▸ h (hR.mpr hjn), fun h hr => (hER (hR.mp hr)).symm ▸ h (hR.mp hr)⟩
    | exact ⟨fun h hi0 => hvv (i - 1) (by omega) ▸ h hi0, fun h hi0 => (hvv (i - 1) (by omega)).symm ▸ h hi0⟩
    | exact ⟨fun h him => hvv i him ▸ h him, fun h him => (hvv i him).symm ▸ h him⟩
  unfold HGrid.extCount; symm
  refine card_bij (fun (u : Fin m × Fin n0) _ => (u.1, (⟨multPref μ u.2.val, hpref_lt u.2.val u.2.isLt⟩ : Fin n))) ?_ ?_ ?_
  · intro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hu
    exact mem_filter.mpr ⟨mem_univ _, (hext_iff i hi j hj).mpr (mem_filter.mp hu).2⟩
  · intro u1 _ u2 _ h
    have h2 : multPref μ u1.2.val = multPref μ u2.2.val := congrArg (fun x : Fin m × Fin n => x.2.val) h
    have hj : u1.2.val = u2.2.val := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;>
        [have := multPref_strictMono μ hlt (by omega); have := multPref_strictMono μ hgt (by omega)] <;> omega
    exact Prod.ext (congrArg (fun x : Fin m × Fin n => x.1) h) (Fin.ext hj)
  · intro ⟨⟨i, hi⟩, ⟨c, hc⟩⟩ hu
    have hex : ∃ j < n0, c = multPref μ j := by
      by_contra hno; push Not at hno; exact hnot_pref ⟨i, hi⟩ ⟨c, hc⟩ hno (mem_filter.mp hu).2
    rcases hex with ⟨j, hj, rfl⟩
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), mem_filter.mpr ⟨mem_univ _, (hext_iff i hi j hj).mp (mem_filter.mp hu).2⟩, rfl⟩

/-! ### Column Compression Inverse: Injectivity and Surjectivity -/

def HGrid.keptCols (g : HGrid m n) : Finset ℕ :=
  (range n).filter (fun c => c = 0 ∨ c = n - 1 ∨ ¬ ∃ s, g.isUnifColGap (c - 1) s ∧ g.isUnifColGap c s)

lemma expandCols_keptCols {m n0 n : ℕ} (g0 : HGrid m n0) (hm : 2 ≤ m) (hn0 : 2 ≤ n0)
    (hn : 2 ≤ n) (hp : g0.isColPrim) (μ : Mult n0 n g0.unifColGaps) :
    (expandCols g0 hm hn0 μ).keptCols = (range n0).image (multPref μ) := by
  set g := expandCols g0 hm hn0 μ
  ext c; simp only [HGrid.keptCols, mem_filter, mem_range, mem_image]; constructor
  · rintro ⟨hc, hcond⟩
    by_cases hc0 : c = 0
    · exact ⟨0, by omega, by rw [multPref_zero, hc0]⟩
    · by_cases hclast : c = n - 1
      · exact ⟨n0 - 1, by omega, by rw [multPref_last, hclast]⟩
      · rcases colIdx_bounds μ (c := c) (by omega) with ⟨hj, h1, h2⟩
        by_cases heq : multPref μ (colIdx μ c) = c
        · exact ⟨colIdx μ c, by omega, heq⟩
        · exfalso
          have hnot : ¬ ∃ s, g.isUnifColGap (c - 1) s ∧ g.isUnifColGap c s := by
            rcases hcond with rfl | rfl | h <;> [exact absurd rfl hc0; exact absurd rfl hclast; exact h]
          have hprev : colIdx μ (c - 1) = colIdx μ c := colIdx_eq_of_between μ hj (by omega) (by omega)
          have hmem : colIdx μ c ∈ g0.unifColGaps := by
            by_contra hnu; have := μ.2.2.1 ⟨colIdx μ c, hj⟩ hnu; have := multPref_succ μ hj; omega
          rcases (mem_filter.mp hmem).2 with hu | hu <;>
            exact hnot ⟨_, by rw [expandCols_isUnifColGap g0 hm hn0 μ (by omega), hprev]; exact hu,
              by rw [expandCols_isUnifColGap g0 hm hn0 μ (by omega)]; exact hu⟩
  · rintro ⟨j, hj, rfl⟩
    have hc : multPref μ j < n := by
      have := multPref_mono μ (a := j) (b := n0 - 1) (by omega) (le_refl _); rw [multPref_last] at this; omega
    refine ⟨hc, ?_⟩
    by_cases hj0 : j = 0
    · exact Or.inl (by rw [hj0, multPref_zero])
    · by_cases hjl : j = n0 - 1
      · exact Or.inr (Or.inl (by rw [hjl, multPref_last]))
      · refine Or.inr (Or.inr ?_); rintro ⟨s, hu1, hu2⟩
        have hpos : 0 < multPref μ j := by
          have := multPref_strictMono μ (a := 0) (b := j) (by omega) (by omega); rw [multPref_zero] at this; omega
        have hlt : multPref μ j + 1 < n := by
          have := multPref_strictMono μ (a := j) (b := n0 - 1) (by omega) (le_refl _); rw [multPref_last] at this; omega
        have hprev : colIdx μ (multPref μ j - 1) = j - 1 := by
          have := multPref_strictMono μ (a := j - 1) (b := j) (by omega) (by omega)
          exact colIdx_eq_of_between μ (j := j - 1) (by omega) (by omega) (by rw [show j - 1 + 1 = j by omega]; omega)
        rw [expandCols_isUnifColGap g0 hm hn0 μ (by omega), hprev] at hu1
        rw [expandCols_isUnifColGap g0 hm hn0 μ hlt, colIdx_pref μ hj] at hu2
        exact hp (j - 1) (by omega) s ⟨hu1, by rw [show j - 1 + 1 = j by omega]; exact hu2⟩

lemma expandCols_injective {m n n1 n2 : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hn1 : 2 ≤ n1) (hn2 : 2 ≤ n2) (g1 : HGrid m n1) (g2 : HGrid m n2)
    (hp1 : g1.isColPrim) (hp2 : g2.isColPrim)
    (μ1 : Mult n1 n g1.unifColGaps) (μ2 : Mult n2 n g2.unifColGaps)
    (heq : expandCols g1 hm hn1 μ1 = expandCols g2 hm hn2 μ2) :
    ∃ h : n1 = n2, (h ▸ g1) = g2 ∧ ∀ j : Fin (n1 - 1), μ1.1 j = μ2.1 ⟨j.val, by omega⟩ := by
  have hK : (range n1).image (multPref μ1) = (range n2).image (multPref μ2) := by
    rw [← expandCols_keptCols g1 hm hn1 hn hp1 μ1, heq, expandCols_keptCols g2 hm hn2 hn hp2 μ2]
  have hinj : ∀ {u : ℕ} {U : Finset ℕ} (μ : Mult u n U), Set.InjOn (multPref μ) (range u) :=
    fun μ a ha b hb hab => by
      rw [mem_coe, mem_range] at ha hb; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;>
        [have := multPref_strictMono μ hlt (by omega); have := multPref_strictMono μ hgt (by omega)] <;> omega
  have hn_eq : n1 = n2 := by
    have c1 := card_image_of_injOn (hinj μ1); have c2 := card_image_of_injOn (hinj μ2)
    rw [card_range] at c1 c2; rw [← c1, hK, c2]
  subst hn_eq
  have hpref_eq : ∀ k < n1, multPref μ1 k = multPref μ2 k := by
    set S := (range n1).image (multPref μ1)
    have hcard : S.card = n1 := by rw [card_image_of_injOn (hinj μ1), card_range]
    have he1 : (fun j : Fin n1 => multPref μ1 j.val) = S.orderEmbOfFin hcard :=
      orderEmbOfFin_unique hcard (fun j => mem_image.mpr ⟨j.val, mem_range.mpr j.isLt, rfl⟩)
        (fun _ _ hab => multPref_strictMono μ1 hab (by omega))
    have he2 : (fun j : Fin n1 => multPref μ2 j.val) = S.orderEmbOfFin hcard :=
      orderEmbOfFin_unique hcard (fun j => by rw [hK]; exact mem_image.mpr ⟨j.val, mem_range.mpr j.isLt, rfl⟩)
        (fun _ _ hab => multPref_strictMono μ2 hab (by omega))
    exact fun k hk => congrFun (he1.trans he2.symm) ⟨k, hk⟩
  refine ⟨rfl, ?_, fun j => by
    have h1 := multPref_succ μ1 j.isLt; have h2 := multPref_succ μ2 j.isLt
    change multPref μ1 (j.val + 1) = multPref μ1 j.val + μ1.1 j at h1
    change multPref μ2 (j.val + 1) = multPref μ2 j.val + μ2.1 ⟨j.val, by omega⟩ at h2
    have := hpref_eq j.val (by omega); have := hpref_eq (j.val + 1) (by omega); omega⟩
  apply HGrid.ext; funext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [← g1.val_eq hi hj, ← g2.val_eq hi hj, g1.val_eq_col0_add_eta_sum hi hj, g2.val_eq_col0_add_eta_sum hi hj,
      ← expandCols_val_col0 g1 hm hn1 μ1 hi hn, heq, expandCols_val_col0 g2 hm hn2 μ2 hi hn]
  congr 1; refine sum_congr rfl fun t _ => ?_
  have hlt : multPref μ1 t.val + 1 < n := by
    have := multPref_strictMono μ1 (a := t.val) (b := n1 - 1) (by omega) (le_refl _); rw [multPref_last] at this; omega
  have e1 := expandCols_eta g1 hm hn1 μ1 hi hlt; rw [colIdx_pref μ1 (by omega)] at e1
  have hlt2 : multPref μ2 t.val + 1 < n := by rwa [← hpref_eq t.val (by omega)]
  have e2 := expandCols_eta g2 hm hn2 μ2 hi hlt2; rw [colIdx_pref μ2 (by omega)] at e2
  rw [← e1, heq, hpref_eq t.val (by omega), e2]

lemma expandCols_surjective (hm : 2 ≤ m) (hn : 2 ≤ n) (g : HGrid m n) :
    ∃ (n0 : ℕ) (hn0 : 2 ≤ n0), n0 ≤ g.extCount ∧
      ∃ (g0 : HGrid m n0), g0.isColPrim ∧
        ∃ (μ : Mult n0 n g0.unifColGaps), expandCols g0 hm hn0 μ = g := by
  set K := g.keptCols
  have h0_mem : 0 ∈ K := mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩
  have hlast_mem : n - 1 ∈ K := mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr (Or.inl rfl)⟩
  have hn0_ge : 2 ≤ K.card :=
    calc 2 = ({0, n - 1} : Finset ℕ).card := (card_pair (by omega)).symm
      _ ≤ K.card := card_le_card fun x hx => by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> [exact h0_mem; exact hlast_mem]
  set n0 := K.card
  let emb : Fin n0 ↪o ℕ := K.orderEmbOfFin rfl
  have hemb_lt : ∀ j : Fin n0, emb j < n := fun j => mem_range.mp (mem_filter.mp (K.orderEmbOfFin_mem rfl j)).1
  have hemb0 : emb ⟨0, by omega⟩ = 0 := by
    have hmem : 0 ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact h0_mem
    rcases hmem with ⟨j, hj⟩
    have : emb ⟨0, by omega⟩ ≤ emb j := emb.monotone (Nat.zero_le _); omega
  have hemblast : emb ⟨n0 - 1, by omega⟩ = n - 1 := by
    have := hemb_lt ⟨n0 - 1, by omega⟩
    have hmem : n - 1 ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hlast_mem
    rcases hmem with ⟨j, hj⟩
    have := emb.monotone (show j ≤ ⟨n0 - 1, by omega⟩ by change j.val ≤ n0 - 1; omega); omega
  have hgap_unif : ∀ (j : ℕ) (hj : j + 1 < n0) (d : ℕ),
      emb ⟨j, by omega⟩ < d → d < emb ⟨j + 1, hj⟩ →
      ∃ s, g.isUnifColGap (d - 1) s ∧ g.isUnifColGap d s := by
    intro j hj d hd1 hd2
    have hnotK : d ∉ K := fun hmem => by
      have hrg : d ∈ Set.range emb := by rw [range_orderEmbOfFin]; exact hmem
      rcases hrg with ⟨r, hr⟩
      have h1 : j < r.val := by by_contra h; have := emb.monotone (show r ≤ ⟨j, by omega⟩ by change r.val ≤ j; omega); omega
      have h2 : r.val < j + 1 := by by_contra h; have := emb.monotone (show (⟨j + 1, hj⟩ : Fin n0) ≤ r by change j + 1 ≤ r.val; omega); omega
      omega
    have := hemb_lt ⟨j + 1, hj⟩
    by_contra hno; exact hnotK (mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr (Or.inr hno)⟩)
  have hgap_const : ∀ (j : ℕ) (hj : j + 1 < n0) (c : ℕ),
      emb ⟨j, by omega⟩ ≤ c → c < emb ⟨j + 1, hj⟩ → ∀ i < m, g.eta i c = g.eta i (emb ⟨j, by omega⟩) := by
    intro j hj c h1 h2 i hi; induction c with
    | zero => rw [show emb ⟨j, by omega⟩ = 0 by omega]
    | succ c ih =>
      by_cases heq : emb ⟨j, by omega⟩ = c + 1
      · rw [heq]
      · rcases hgap_unif j hj (c + 1) (by omega) h2 with ⟨s, hs1, hs2⟩
        have h1' := hs1.2.2 i hi; rw [show c + 1 - 1 = c by omega] at h1'
        rw [hs2.2.2 i hi, ← h1', ih (by omega) (by omega)]
  let hf0 : Fin m × Fin n0 → ℤ := fun u =>
    g.val u.1.val 0 + ∑ t : Fin u.2.val, g.eta u.1.val (emb ⟨t.val, by omega⟩)
  have hoffset : ∀ (i1 i2 : ℕ) (hi1 : i1 < m) (hi2 : i2 < m) (j : Fin n0),
      hf0 (⟨i1, hi1⟩, j) - g.val i1 (emb j) = hf0 (⟨i2, hi2⟩, j) - g.val i2 (emb j) := by
    intro i1 i2 hi1 hi2 ⟨j, hj⟩; induction j with
    | zero => simp only [hf0, univ_eq_empty, sum_empty, add_zero, hemb0]; ring
    | succ j ih =>
      have hprev := ih (by omega)
      simp only [hf0, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at hprev ⊢
      set a := emb ⟨j, by omega⟩; set b := emb ⟨j + 1, hj⟩
      have hab : a < b := emb.strictMono (show (⟨j, by omega⟩ : Fin n0) < ⟨j + 1, hj⟩ by change j < j + 1; omega)
      have hb_lt := hemb_lt ⟨j + 1, hj⟩
      have hdiff : ∀ i < m, g.val i b - g.val i a = ((b - a : ℕ) : ℤ) * g.eta i a := fun i hi => by
        have hst : ∀ t, a + t ≤ b → g.val i (a + t) - g.val i a = (t : ℤ) * g.eta i a := fun t => by
          induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro hle; have := iht (by omega); have := g.eta_eq hi (j := a + t) (by omega)
            have : g.eta i (a + t) = g.eta i a := hgap_const j hj (a + t) (by omega) (by omega) i hi
            rw [show a + (t + 1) = a + t + 1 by omega]; push_cast; linarith
        simpa [show a + (b - a) = b by omega] using hst (b - a) (by omega)
      have hd1 := hdiff i1 hi1; have hd2 := hdiff i2 hi2
      by_cases hlen : b = a + 1
      · rw [show b - a = 1 by omega] at hd1 hd2; push_cast at hd1 hd2; linarith
      · rcases hgap_unif j hj (a + 1) (by omega) (by omega) with ⟨s, hs, _⟩
        have h1' := hs.2.2 i1 hi1; have h2' := hs.2.2 i2 hi2; rw [show a + 1 - 1 = a by omega] at h1' h2'
        rw [h1'] at hd1 ⊢; rw [h2'] at hd2 ⊢; linarith
  let g0 : HGrid m n0 := HGrid.ofSteps hf0
    (fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ h1 h2 => by
      simp only at h1 h2; subst h1 h2
      simp only [hf0, univ_eq_empty, sum_empty, add_zero]; exact g.val_zero_zero hi (by omega))
    (fun i j hj => by
      rw [show hf0 (i, ⟨j + 1, hj⟩) - hf0 (i, ⟨j, by omega⟩) = g.eta i.val (emb ⟨j, by omega⟩) by
        simp only [hf0, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; ring]
      have := emb.strictMono (show (⟨j, by omega⟩ : Fin n0) < ⟨j + 1, hj⟩ by change j < j + 1; omega)
      have := hemb_lt ⟨j + 1, hj⟩; exact g.eta_pm i.isLt (by omega))
    (fun i hi j => by
      have := hoffset (i + 1) i hi (by omega) j; have := g.vv_eq hi (hemb_lt j)
      rcases g.vv_pm hi (hemb_lt j) with hv | hv <;> [left; right] <;> omega)
  have hg0_eta : ∀ (i j : ℕ), i < m → (hj : j + 1 < n0) → g0.eta i j = g.eta i (emb ⟨j, by omega⟩) := by
    intro i j hi hj
    rw [g0.eta_eq hi hj, g0.val_eq hi hj, g0.val_eq hi (by omega)]
    simp only [g0, HGrid.ofSteps, hf0, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; ring
  have hg0_unif : ∀ (j : ℕ) (s : ℤ) (hj : j + 1 < n0), g0.isUnifColGap j s ↔ g.isUnifColGap (emb ⟨j, by omega⟩) s := by
    intro j s hj
    have hlt : emb ⟨j, by omega⟩ + 1 < n := by
      have := emb.strictMono (show (⟨j, by omega⟩ : Fin n0) < ⟨j + 1, hj⟩ by change j < j + 1; omega)
      have := hemb_lt ⟨j + 1, hj⟩; omega
    simp only [HGrid.isUnifColGap, hj, hlt, true_and]
    exact ⟨fun ⟨hs, hall⟩ => ⟨hs, fun i hi => by rw [← hg0_eta i j hi hj]; exact hall i hi⟩,
           fun ⟨hs, hall⟩ => ⟨hs, fun i hi => by rw [hg0_eta i j hi hj]; exact hall i hi⟩⟩
  have hg0_prim : g0.isColPrim := fun j hj s ⟨hu1, hu2⟩ => by
    rw [hg0_unif j s (by omega)] at hu1; rw [hg0_unif (j + 1) s hj] at hu2
    have hmem : emb ⟨j + 1, by omega⟩ = 0 ∨ emb ⟨j + 1, by omega⟩ = n - 1 ∨
        ¬ ∃ s', g.isUnifColGap (emb ⟨j + 1, by omega⟩ - 1) s' ∧ g.isUnifColGap (emb ⟨j + 1, by omega⟩) s' :=
      (mem_filter.mp (K.orderEmbOfFin_mem rfl ⟨j + 1, by omega⟩)).2
    have hpos : 0 < emb ⟨j + 1, by omega⟩ := by
      have := emb.strictMono (show (⟨0, by omega⟩ : Fin n0) < ⟨j + 1, by omega⟩ by change 0 < j + 1; omega)
      rw [hemb0] at this; omega
    have hlt_last : emb ⟨j + 1, by omega⟩ < n - 1 := by
      have := emb.strictMono (show (⟨j + 1, by omega⟩ : Fin n0) < ⟨n0 - 1, by omega⟩ by change j + 1 < n0 - 1; omega)
      rw [hemblast] at this; omega
    have hnot : ¬ ∃ s', g.isUnifColGap (emb ⟨j + 1, by omega⟩ - 1) s' ∧ g.isUnifColGap (emb ⟨j + 1, by omega⟩) s' := by
      rcases hmem with h0 | hl | hn' <;> [omega; omega; exact hn']
    have hst := emb.strictMono (show (⟨j, by omega⟩ : Fin n0) < ⟨j + 1, by omega⟩ by change j < j + 1; omega)
    exact hnot ⟨s, ⟨by omega, hu1.2.1, fun i hi => by
      rw [hgap_const j (by omega) (emb ⟨j + 1, by omega⟩ - 1) (by omega) (by omega) i hi]; exact hu1.2.2 i hi⟩, hu2⟩
  have hsum_emb : ∑ j : Fin (n0 - 1), (emb ⟨j.val + 1, by omega⟩ - emb ⟨j.val, by omega⟩) = n - 1 := by
    have htel : ∀ (k : ℕ) (hk : k ≤ n0 - 1),
        (∑ j : Fin k, (emb ⟨j.val + 1, by omega⟩ - emb ⟨j.val, by omega⟩)) = emb ⟨k, by omega⟩ := by
      intro k hk; induction k with
      | zero => simp [hemb0]
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]
        have := emb.monotone (show (⟨k, by omega⟩ : Fin n0) ≤ ⟨k + 1, by omega⟩ by change k ≤ k + 1; omega); omega
    simpa [hemblast] using htel (n0 - 1) (le_refl _)
  let μ : Mult n0 n g0.unifColGaps :=
    ⟨fun j => emb ⟨j.val + 1, by omega⟩ - emb ⟨j.val, by omega⟩,
     fun j => by
       have := emb.strictMono (show (⟨j.val, by omega⟩ : Fin n0) < ⟨j.val + 1, by omega⟩ by change j.val < j.val + 1; omega)
       change 1 ≤ emb ⟨j.val + 1, by omega⟩ - emb ⟨j.val, by omega⟩; omega,
     fun j hj => by
       change emb ⟨j.val + 1, by omega⟩ - emb ⟨j.val, by omega⟩ = 1; by_contra hne
       have := emb.strictMono (show (⟨j.val, by omega⟩ : Fin n0) < ⟨j.val + 1, by omega⟩ by change j.val < j.val + 1; omega)
       rcases hgap_unif j.val (by omega) (emb ⟨j.val, by omega⟩ + 1) (by omega) (by omega) with ⟨s, hs, _⟩
       rw [show emb ⟨j.val, by omega⟩ + 1 - 1 = emb ⟨j.val, by omega⟩ by omega] at hs
       have hgu := (hg0_unif j.val s (by omega)).mpr hs
       exact hj (mem_filter.mpr ⟨mem_range.mpr j.isLt, hs.2.1.elim (fun h => Or.inl (h ▸ hgu)) (fun h => Or.inr (h ▸ hgu))⟩),
     hsum_emb⟩
  have hpref_emb : ∀ k (hk : k < n0), multPref μ k = emb ⟨k, hk⟩ := fun k => by
    induction k with
    | zero => intro _; rw [multPref_zero, hemb0]
    | succ k ih =>
      intro hk; rw [multPref_succ μ (by omega), ih (by omega)]; simp only [μ]
      have := emb.monotone (show (⟨k, by omega⟩ : Fin n0) ≤ ⟨k + 1, hk⟩ by change k ≤ k + 1; omega); omega
  have hexp_eq : expandCols g0 hm hn0_ge μ = g := by
    apply HGrid.ext; funext ⟨⟨i, hi⟩, ⟨c, hc⟩⟩
    rw [← (expandCols g0 hm hn0_ge μ).val_eq hi hc, ← g.val_eq hi hc,
        (expandCols g0 hm hn0_ge μ).val_eq_col0_add_eta_sum hi hc, g.val_eq_col0_add_eta_sum hi hc,
        expandCols_val_col0 g0 hm hn0_ge μ hi hn, show g0.val i 0 = g.val i 0 by rw [g0.val_eq hi (by omega)]; simp [g0, HGrid.ofSteps, hf0]]
    congr 1; refine sum_congr rfl fun t _ => ?_
    rw [expandCols_eta g0 hm hn0_ge μ hi (by omega)]
    rcases colIdx_bounds μ (c := t.val) (by omega) with ⟨hj, h1, h2⟩
    rw [hg0_eta i (colIdx μ t.val) hi (by omega)]
    rw [hpref_emb _ (by omega)] at h1; rw [hpref_emb _ (by omega)] at h2
    exact (hgap_const _ (by omega) t.val h1 h2 i hi).symm
  exact ⟨n0, hn0_ge, by rw [← hexp_eq, expandCols_extCount g0 hm hn0_ge hn μ]; exact g0.colPrim_width_le hm hn0_ge hg0_prim,
    g0, hg0_prim, μ, hexp_eq⟩

lemma card_HGrid_eq_sum_colPrim (d m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Fintype.card {g : HGrid m n // g.extCount = d} =
      ∑ n0 ∈ Icc 2 d, ∑ sig : ColSig n0,
        Fintype.card {g0 : HGrid m n0 // ∃ hp : g0.isColPrim, g0.extCount = d ∧ g0.colSigOf hp = sig} *
        Fintype.card (Mult n0 n (sig.U.image Fin.val)) := by
  have hU_eq : ∀ (n0 : ℕ) (g0 : HGrid m n0) (hp : g0.isColPrim),
      (g0.colSigOf hp).U.image Fin.val = g0.unifColGaps := fun n0 g0 hp => by
    ext j; simp only [mem_image, HGrid.colSigOf, HGrid.unifColGaps, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨⟨k, hk⟩, hgap, hkj⟩ => hkj ▸ ⟨hk, hgap⟩, fun ⟨hj, hgap⟩ => ⟨⟨j, hj⟩, hgap, rfl⟩⟩
  let T := Σ (n0 : {k : ℕ // k ∈ Icc 2 d}), Σ (sig : ColSig n0.1),
      {g0 : HGrid m n0.1 // ∃ hp : g0.isColPrim, g0.extCount = d ∧ g0.colSigOf hp = sig} ×
      Mult n0.1 n (sig.U.image Fin.val)
  let fwd : T → {g : HGrid m n // g.extCount = d} := fun ⟨⟨n0, hn0⟩, sig, ⟨g0, hg0⟩, μ⟩ =>
    let μ' : Mult n0 n g0.unifColGaps :=
      ⟨μ.1, μ.2.1, by rw [← hU_eq n0 g0 hg0.choose, hg0.choose_spec.2]; exact μ.2.2.1, μ.2.2.2⟩
    ⟨expandCols g0 hm (mem_Icc.mp hn0).1 μ', by rw [expandCols_extCount g0 hm (mem_Icc.mp hn0).1 hn μ', hg0.choose_spec.1]⟩
  have hbij : Function.Bijective fwd := ⟨
    by rintro ⟨⟨n1, hn1⟩, sig1, ⟨g1, hp1, hc1, hs1⟩, μ1⟩ ⟨⟨n2, hn2⟩, sig2, ⟨g2, hp2, hc2, hs2⟩, μ2⟩ heq
       rcases expandCols_injective hm hn (mem_Icc.mp hn1).1 (mem_Icc.mp hn2).1 g1 g2 hp1 hp2
         ⟨μ1.1, μ1.2.1, by rw [← hU_eq n1 g1 hp1, hs1]; exact μ1.2.2.1, μ1.2.2.2⟩
         ⟨μ2.1, μ2.2.1, by rw [← hU_eq n2 g2 hp2, hs2]; exact μ2.2.2.1, μ2.2.2.2⟩
         (congrArg Subtype.val heq) with ⟨hn_eq, hg_eq, hμ_eq⟩
       subst hn_eq; simp only at hg_eq; subst hg_eq
       have : sig1 = sig2 := hs1.symm.trans hs2; subst this
       have : μ1 = μ2 := Subtype.ext (funext hμ_eq); subst this; rfl,
    fun ⟨g, hg⟩ => by
      rcases expandCols_surjective hm hn g with ⟨n0, hn0_ge, hn0_le, g0, hp, μ, hexp⟩
      have hg0_cnt : g0.extCount = d := by rw [← expandCols_extCount g0 hm hn0_ge hn μ, hexp, hg]
      exact ⟨⟨⟨n0, mem_Icc.mpr ⟨hn0_ge, by omega⟩⟩, g0.colSigOf hp, ⟨g0, hp, hg0_cnt, rfl⟩,
        ⟨μ.1, μ.2.1, by rw [hU_eq n0 g0 hp]; exact μ.2.2.1, μ.2.2.2⟩⟩, Subtype.ext hexp⟩⟩
  rw [← Fintype.card_congr (Equiv.ofBijective fwd hbij)]
  simp only [T, Fintype.card_sigma, Fintype.card_prod]
  exact sum_coe_sort (Icc 2 d) (fun n0 => ∑ sig : ColSig n0,
    Fintype.card {g0 : HGrid m n0 // ∃ hp : g0.isColPrim, g0.extCount = d ∧ g0.colSigOf hp = sig} *
    Fintype.card (Mult n0 n (sig.U.image Fin.val)))

/-! ### Row Compression on Fixed `(n0, sig)` -/

lemma card_colPrim_eq_sum_2DPrim (d m n0 : ℕ) (hm : 2 ≤ m) (hn0 : 2 ≤ n0) (sig : ColSig n0) :
    Fintype.card {g : HGrid m n0 // ∃ hp : g.isColPrim, g.extCount = d ∧ g.colSigOf hp = sig} =
      ∑ m0 ∈ Icc 2 d,
        ∑ P ∈ (univ : Finset (HGrid m0 n0)).filter
            (fun P => ∃ hp : P.isColPrim, P.isRowPrim ∧ P.extCount = d ∧ P.colSigOf hp = sig),
          Fintype.card (Mult m0 m P.unifRowGaps) := by
  have htr_inv : ∀ {u v : ℕ} (g : HGrid u v), g.transpose.transpose = g := fun _ => HGrid.ext rfl
  have htr_colSig : ∀ {u : ℕ} (hu : 2 ≤ u) (P : HGrid u n0) (μ : Mult u m P.transpose.unifColGaps),
      let g := (expandCols P.transpose hn0 hu μ).transpose
      (∀ j s, g.isUnifColGap j s ↔ P.isUnifColGap j s) ∧ (g.isColPrim ↔ P.isColPrim) ∧ g.extCount = P.extCount := by
    intro u hu P μ
    have hiff : ∀ j s, (expandCols P.transpose hn0 hu μ).transpose.isUnifColGap j s ↔ P.isUnifColGap j s := fun j s => by
      rw [HGrid.transpose_isUnifColGap, expandCols_isUnifRowGap]
      simp [HGrid.isUnifRowGap, HGrid.isUnifColGap, P.transpose_vv]
    exact ⟨hiff, by simp only [HGrid.isColPrim, hiff],
      by rw [HGrid.transpose_extCount, expandCols_extCount P.transpose hn0 hu hm μ, P.transpose_extCount]⟩
  have hcolSig_eq : ∀ {u1 u2 : ℕ} (g1 : HGrid u1 n0) (g2 : HGrid u2 n0) (hp1 : g1.isColPrim) (hp2 : g2.isColPrim),
      (∀ j s, g1.isUnifColGap j s ↔ g2.isUnifColGap j s) → g1.colSigOf hp1 = g2.colSigOf hp2 :=
    fun g1 g2 hp1 hp2 hiff => ColSig.ext (by ext j; simp [HGrid.colSigOf, hiff]) (funext fun j => by simp [HGrid.colSigOf, hiff])
  let T := Σ (m0 : {k : ℕ // k ∈ Icc 2 d}),
    Σ (P : {P : HGrid m0.1 n0 // ∃ hp : P.isColPrim, P.isRowPrim ∧ P.extCount = d ∧ P.colSigOf hp = sig}),
      Mult m0.1 m P.1.unifRowGaps
  let fwd : T → {g : HGrid m n0 // ∃ hp : g.isColPrim, g.extCount = d ∧ g.colSigOf hp = sig} :=
    fun ⟨⟨m0, hm0⟩, ⟨P, hP⟩, μ⟩ =>
      let μt : Mult m0 m P.transpose.unifColGaps := ⟨μ.1, μ.2.1, by rw [P.transpose_unifColGaps]; exact μ.2.2.1, μ.2.2.2⟩
      let hprop := htr_colSig (mem_Icc.mp hm0).1 P μt
      ⟨(expandCols P.transpose hn0 (mem_Icc.mp hm0).1 μt).transpose,
        hprop.2.1.mpr hP.choose, hprop.2.2.trans hP.choose_spec.2.1,
        (hcolSig_eq _ P _ hP.choose hprop.1).trans hP.choose_spec.2.2⟩
  have hbij : Function.Bijective fwd := ⟨
    by rintro ⟨⟨m1, hm1⟩, ⟨P1, hPc1, hPr1, _, _⟩, μ1⟩ ⟨⟨m2, hm2⟩, ⟨P2, hPc2, hPr2, _, _⟩, μ2⟩ heq
       let μ1t : Mult m1 m P1.transpose.unifColGaps := ⟨μ1.1, μ1.2.1, by rw [P1.transpose_unifColGaps]; exact μ1.2.2.1, μ1.2.2.2⟩
       let μ2t : Mult m2 m P2.transpose.unifColGaps := ⟨μ2.1, μ2.2.1, by rw [P2.transpose_unifColGaps]; exact μ2.2.2.1, μ2.2.2.2⟩
       have htr_eq : expandCols P1.transpose hn0 (mem_Icc.mp hm1).1 μ1t = expandCols P2.transpose hn0 (mem_Icc.mp hm2).1 μ2t := by
         have hv := congrArg Subtype.val heq
         rw [← htr_inv (expandCols P1.transpose hn0 _ μ1t), ← htr_inv (expandCols P2.transpose hn0 _ μ2t)]; exact congrArg HGrid.transpose hv
       rcases expandCols_injective hn0 hm (mem_Icc.mp hm1).1 (mem_Icc.mp hm2).1 P1.transpose P2.transpose
         (P1.transpose_isColPrim.mpr hPr1) (P2.transpose_isColPrim.mpr hPr2) μ1t μ2t htr_eq with ⟨hm_eq, hPt_eq, hμ_eq⟩
       subst hm_eq; simp only at hPt_eq
       have : P1 = P2 := by rw [← htr_inv P1, ← htr_inv P2, hPt_eq]
       subst this; have : μ1 = μ2 := Subtype.ext (funext hμ_eq); subst this; rfl,
    fun ⟨g, hgc, hgcnt, hgsig⟩ => by
      rcases expandCols_surjective hn0 hm g.transpose with ⟨m0, hm0_ge, hm0_le, Pt, hPt_prim, μt, hexp⟩
      let P := Pt.transpose
      have hP_row : P.isRowPrim := by rw [← P.transpose_isColPrim, htr_inv]; exact hPt_prim
      let μ : Mult m0 m P.unifRowGaps := ⟨μt.1, μt.2.1, by rw [← P.transpose_unifColGaps, htr_inv]; exact μt.2.2.1, μt.2.2.2⟩
      let μt' : Mult m0 m P.transpose.unifColGaps := ⟨μ.1, μ.2.1, by rw [P.transpose_unifColGaps]; exact μ.2.2.1, μ.2.2.2⟩
      have hg_eq : (expandCols P.transpose hn0 hm0_ge μt').transpose = g := by
        have h1 : expandCols P.transpose hn0 hm0_ge μt' = g.transpose := by
          rw [← hexp]; apply HGrid.ext; funext u
          simp only [expandCols, HGrid.ofSteps, HGrid.val, HGrid.eta, colIdx, multPref, μt', μ]; rfl
        rw [h1, htr_inv]
      have hprop := htr_colSig hm0_ge P μt'
      have hPc : P.isColPrim := by rw [← hprop.2.1, hg_eq]; exact hgc
      refine ⟨⟨⟨m0, mem_Icc.mpr ⟨hm0_ge, by rw [g.transpose_extCount, hgcnt] at hm0_le; exact hm0_le⟩⟩,
        ⟨P, hPc, hP_row, by rw [← hprop.2.2, hg_eq]; exact hgcnt,
          (hcolSig_eq P g hPc hgc fun j s => by rw [← hg_eq]; exact (hprop.1 j s).symm).trans hgsig⟩, μ⟩,
        Subtype.ext hg_eq⟩⟩
  rw [← Fintype.card_congr (Equiv.ofBijective fwd hbij)]
  simp only [T, Fintype.card_sigma]
  rw [sum_coe_sort (Icc 2 d) (fun m0 =>
    ∑ P : {P : HGrid m0 n0 // ∃ hp : P.isColPrim, P.isRowPrim ∧ P.extCount = d ∧ P.colSigOf hp = sig},
      Fintype.card (Mult m0 m P.1.unifRowGaps))]
  refine sum_congr rfl fun m0 _ =>
    sum_bij (fun P _ => P.1) (fun P _ => mem_filter.mpr ⟨mem_univ _, P.2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun P hP => ⟨⟨P, (mem_filter.mp hP).2⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)

/-! ## Section 1.4: Binomial Polynomials, Backward Difference `∇`, Part 1, and Theorem A -/

section Poly

open Polynomial

lemma poly_natDegree_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (B : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ B) : (∑ i ∈ s, f i).natDegree ≤ B := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (natDegree_add_le _ _).trans (max_le (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

def binomPoly (k : ℕ) (a : ℤ) : Polynomial ℚ :=
  ((k - 1).factorial : ℚ)⁻¹ • ∏ i ∈ range (k - 1), (X - C ((a - 1 - (i : ℤ)) : ℚ))

lemma binomPoly_natDegree_le (k : ℕ) (a : ℤ) : (binomPoly k a).natDegree ≤ k - 1 := by
  refine (natDegree_smul_le _ _).trans ?_
  have hprod : ∀ r : ℕ, (∏ i ∈ range r, (X - C ((a - 1 - (i : ℤ)) : ℚ))).natDegree ≤ r := fun r => by
    induction r with
    | zero => simp
    | succ r ih => rw [prod_range_succ]; refine natDegree_mul_le.trans ?_; rw [natDegree_X_sub_C]; omega
  exact hprod (k - 1)

lemma binomPoly_eval_nat (k a n : ℕ) (hk : 1 ≤ k) (hle : (a : ℤ) - (k : ℤ) + 1 ≤ (n : ℤ)) :
    (binomPoly k (a : ℤ)).eval (n : ℚ) =
      if a ≤ n then (Nat.choose (n - a + k - 1) (k - 1) : ℚ) else 0 := by
  unfold binomPoly
  rw [eval_smul, smul_eq_mul, eval_prod]
  simp only [eval_sub, eval_X, eval_C]; push_cast
  by_cases han : a ≤ n
  · simp only [han, ↓reduceIte]
    have hprod : (∏ i ∈ range (k - 1), ((n : ℚ) - ((a : ℚ) - 1 - (i : ℚ)))) =
        ((∏ i ∈ range (k - 1), (n - a + 1 + i) : ℕ) : ℚ) := by
      push_cast; exact prod_congr rfl fun i _ => by rw [Nat.cast_sub han]; ring
    have hdesc : ∀ r m : ℕ, ∏ i ∈ range r, (m + 1 + i) = (m + r).descFactorial r := fun r => by
      induction r with
      | zero => intro m; simp
      | succ r ih =>
        intro m; rw [prod_range_succ, ih m, show m + (r + 1) = (m + r) + 1 by omega, Nat.succ_descFactorial_succ]; ring
    rw [hprod, show ∏ i ∈ range (k - 1), (n - a + 1 + i) = (n - a + k - 1).descFactorial (k - 1) by
      simpa [show n - a + (k - 1) = n - a + k - 1 by omega] using hdesc (k - 1) (n - a),
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; have hfac : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _); field_simp [hfac]
  · simp only [han, ↓reduceIte]
    rw [prod_eq_zero (i := a - 1 - n) (mem_range.mpr (by omega)) (by
      have : ((a - 1 - n : ℕ) : ℚ) = (a : ℚ) - 1 - (n : ℚ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      rw [this]; ring), mul_zero]

/-! ### Backward Difference Operator `∇` and Downward Induction -/

def bdiff (f : ℤ → ℚ) (k : ℤ) : ℚ := f k - f (k - 1)

lemma bdiff_iter_add (R : ℕ) (f g : ℤ → ℚ) (k : ℤ) :
    bdiff^[R] (fun m => f m + g m) k = bdiff^[R] f k + bdiff^[R] g k := by
  induction R generalizing k with
  | zero => rfl
  | succ R ih => simp only [Function.iterate_succ_apply', show bdiff^[R] (fun m => f m + g m) = fun m => bdiff^[R] f m + bdiff^[R] g m from funext ih, bdiff]; ring

lemma bdiff_iter_sub (R : ℕ) (f g : ℤ → ℚ) (k : ℤ) :
    bdiff^[R] (fun m => f m - g m) k = bdiff^[R] f k - bdiff^[R] g k := by
  induction R generalizing k with
  | zero => rfl
  | succ R ih => simp only [Function.iterate_succ_apply', show bdiff^[R] (fun m => f m - g m) = fun m => bdiff^[R] f m - bdiff^[R] g m from funext ih, bdiff]; ring

lemma bdiff_iter_zero (R : ℕ) (k : ℤ) : bdiff^[R] (fun _ : ℤ => (0 : ℚ)) k = 0 := by
  induction R generalizing k with
  | zero => rfl
  | succ R ih => rw [Function.iterate_succ_apply', bdiff, ih k, ih (k - 1), sub_self]

lemma bdiff_iter_sum {ι : Type*} (s : Finset ι) (R : ℕ) (f : ι → ℤ → ℚ) (k : ℤ) :
    bdiff^[R] (fun m => ∑ i ∈ s, f i m) k = ∑ i ∈ s, bdiff^[R] (f i) k := by
  induction s using Finset.induction_on with
  | empty => simp [bdiff_iter_zero]
  | insert a s ha ih => simp_rw [sum_insert ha]; rw [bdiff_iter_add, ih]

lemma bdiff_iter_mono_R {R1 R2 : ℕ} {K : ℤ} {f : ℤ → ℚ} (hR : R1 ≤ R2)
    (h0 : ∀ k : ℤ, (R1 : ℤ) + K < k → bdiff^[R1] f k = 0) :
    ∀ k : ℤ, (R2 : ℤ) + K < k → bdiff^[R2] f k = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hR
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    intro k hk; rw [show R1 + (t + 1) = (R1 + t) + 1 by omega, Function.iterate_succ_apply']
    change bdiff^[R1 + t] f k - bdiff^[R1 + t] f (k - 1) = 0
    rw [ih (by omega) k (by omega), ih (by omega) (k - 1) (by omega), sub_self]

lemma bdiff_iter_poly_eq_zero (R : ℕ) (p : Polynomial ℚ) (hdeg : p.natDegree < R) :
    ∀ k : ℤ, bdiff^[R] (fun m => p.eval (m : ℚ)) k = 0 := by
  induction R generalizing p with
  | zero => omega
  | succ R ih =>
    let q : Polynomial ℚ := p - p.comp (X - C 1)
    have hq_deg : q.natDegree < R ∨ q = 0 := by
      by_cases hp0 : p = 0
      · exact Or.inr (by simp [q, hp0])
      · by_cases hpd : p.natDegree = 0
        · exact Or.inr (by dsimp only [q]; rw [eq_C_of_natDegree_eq_zero hpd]; simp)
        · left
          by_cases hq0 : q = 0
          · rw [hq0, natDegree_zero]; omega
          · have hdeg1 : (X - C (1 : ℚ)).natDegree = 1 := natDegree_X_sub_C 1
            have hnd : (p.comp (X - C 1)).natDegree = p.natDegree := by rw [natDegree_comp, hdeg1, mul_one]
            have hle : q.natDegree ≤ p.natDegree := (natDegree_sub_le _ _).trans (max_le (le_refl _) (le_of_eq hnd))
            have hne : q.natDegree ≠ p.natDegree := fun heq => by
              apply leadingCoeff_ne_zero.mpr hq0
              change q.coeff q.natDegree = 0
              rw [heq]; simp only [q, coeff_sub]
              have hlc : (p.comp (X - C 1)).coeff p.natDegree = p.coeff p.natDegree :=
                calc (p.comp (X - C 1)).coeff p.natDegree
                    = (p.comp (X - C 1)).leadingCoeff := by rw [← hnd]; rfl
                  _ = p.leadingCoeff := by rw [leadingCoeff_comp (by rw [hdeg1]; omega), (monic_X_sub_C 1).leadingCoeff, one_pow, mul_one]
                  _ = p.coeff p.natDegree := rfl
              rw [hlc, sub_self]
            omega
    intro k; rw [Function.iterate_succ_apply, show bdiff (fun m : ℤ => p.eval (m : ℚ)) = fun m : ℤ => q.eval (m : ℚ) from
      funext fun m => by simp [bdiff, q, eval_sub, eval_comp]]
    rcases hq_deg with hlt | hq0
    · exact ih q hlt k
    · rw [hq0]; simp [bdiff_iter_zero]

lemma bdiff_downward_induction (R : ℕ) (m0 K : ℤ) (Δ : ℤ → ℚ)
    (h0 : ∀ k : ℤ, m0 ≤ k → Δ k = 0) (hR : ∀ k : ℤ, (R : ℤ) + K < k → bdiff^[R] Δ k = 0) :
    ∀ k : ℤ, K < k → Δ k = 0 := by
  induction R generalizing m0 K Δ with
  | zero => simpa using hR
  | succ R ih =>
    have hdiff0 := ih (m0 + 1) (K + 1) (bdiff Δ)
      (fun k hk => by simp [bdiff, h0 k (by omega), h0 (k - 1) (by omega)])
      (fun k hk => by rw [← Function.iterate_succ_apply]; exact hR k (by omega))
    have hshift : ∀ (t : ℕ) (k : ℤ), K < k → Δ k = Δ (k + (t : ℤ)) := fun t => by
      induction t with
      | zero => intro k _; simp
      | succ t iht =>
        intro k hk
        have h1 := hdiff0 (k + (t : ℤ) + 1) (by omega); simp only [bdiff, add_sub_cancel_right] at h1
        have h2 := iht k hk; rw [h2]; push_cast; rw [← add_assoc]; linarith
    intro k hk
    by_cases hm : m0 ≤ k
    · exact h0 k hm
    · rw [hshift (m0 - k).toNat k hk]; exact h0 _ (by omega)

/-! ### Theorem A (Master Reduction to Column-Primitive `∇^R` Vanishing) -/

def colPrimCountZ (d n0 : ℕ) (sig : ColSig n0) (m : ℤ) : ℚ :=
  if 2 ≤ m then
    (Fintype.card {g : HGrid m.toNat n0 // ∃ hp : g.isColPrim, g.extCount = d ∧ g.colSigOf hp = sig} : ℚ)
  else 0

lemma theoremA_master_reduction (d : ℕ) (hd : 4 ≤ d)
    (hmain : ∀ (n0 : ℕ), 2 ≤ n0 → n0 ≤ d → ∀ (sig : ColSig n0), 1 ≤ sig.U.card →
      ∃ R : ℕ, ∀ m : ℤ, (R : ℤ) + ((d : ℤ) - (sig.U.card : ℤ)) < m →
        bdiff^[R] (colPrimCountZ d n0 sig) m = 0) :
    ∃ p : Polynomial (Polynomial ℚ), IsHighPolynomial d p ∧
      ∀ s : ℕ, 2 ≤ s → s ≤ d - 2 →
        ∃ correction : Polynomial ℚ, correction.natDegree ≤ d - s - 1 ∧
          ∀ n : ℕ, d - 1 ≤ n →
            correction.eval (n : ℚ) = (degreeCount d s n : ℚ) - (p.eval (C (s : ℚ))).eval (n : ℚ) := by
  let prim2D (m0 n0 : ℕ) (sig : ColSig n0) : Finset (HGrid m0 n0) :=
    univ.filter (fun P => ∃ hp : P.isColPrim, P.isRowPrim ∧ P.extCount = d ∧ P.colSigOf hp = sig)
  let prim2DPos (m0 n0 : ℕ) (sig : ColSig n0) : Finset (HGrid m0 n0) :=
    (prim2D m0 n0 sig).filter (fun P => 1 ≤ P.unifRowGaps.card)
  let Q (n0 : ℕ) (sig : ColSig n0) : Polynomial ℚ :=
    ∑ m0 ∈ Icc 2 d, ∑ P ∈ prim2DPos m0 n0 sig, binomPoly P.unifRowGaps.card (m0 : ℤ)
  have hQ_deg : ∀ n0 sig, (Q n0 sig).natDegree < d := fun n0 sig => by
    suffices (Q n0 sig).natDegree ≤ d - 1 by omega
    refine poly_natDegree_sum_le _ _ _ fun m0 hm0 => poly_natDegree_sum_le _ _ _ fun P _ => ?_
    have hcard : P.unifRowGaps.card ≤ m0 - 1 := (card_filter_le _ _).trans_eq (card_range _)
    have := (mem_Icc.mp hm0).2; have := binomPoly_natDegree_le P.unifRowGaps.card (m0 : ℤ); omega
  have hQ_agree : ∀ n0, 2 ≤ n0 → ∀ sig : ColSig n0, ∀ m : ℕ, d - 1 ≤ m →
      (Q n0 sig).eval (m : ℚ) = colPrimCountZ d n0 sig (m : ℤ) := by
    intro n0 hn0 sig m hm
    simp only [colPrimCountZ, show (2 : ℤ) ≤ (m : ℤ) by omega, ↓reduceIte, Int.toNat_natCast]
    rw [card_colPrim_eq_sum_2DPrim d m n0 (by omega) hn0 sig]
    simp only [Q, eval_finsetSum]; push_cast
    refine sum_congr rfl fun m0 hm0 => ?_; rw [mem_Icc] at hm0
    have hU_lt : ∀ P : HGrid m0 n0, ∀ j ∈ P.unifRowGaps, j < m0 - 1 := fun _ _ hj => mem_range.mp (mem_filter.mp hj).1
    have hsplit : ∑ P ∈ prim2D m0 n0 sig, (Fintype.card (Mult m0 m P.unifRowGaps) : ℚ) =
        ∑ P ∈ prim2DPos m0 n0 sig, (Fintype.card (Mult m0 m P.unifRowGaps) : ℚ) := by
      symm; refine sum_subset (filter_subset _ _) fun P hP hnot => ?_
      have h0 : P.unifRowGaps.card = 0 := by by_contra hpos; exact hnot (mem_filter.mpr ⟨hP, by omega⟩)
      rcases (mem_filter.mp hP).2 with ⟨_, hPr, hcnt, _⟩
      have hsub := P.rowPrim_height_sub_unif_le hm0.1 hn0 (by omega) hPr
      rw [card_Mult hm0.1 (by omega) (hU_lt P)]; simp [h0, show m ≠ m0 by omega]
    rw [show ∑ P ∈ univ.filter _, _ = ∑ P ∈ prim2D m0 n0 sig, _ from rfl, hsplit]
    refine sum_congr rfl fun P hP => ?_
    have hpos : 1 ≤ P.unifRowGaps.card := (mem_filter.mp hP).2
    rcases (mem_filter.mp (mem_filter.mp hP).1).2 with ⟨_, hPr, hcnt, _⟩
    have hsub := P.rowPrim_height_sub_unif_le hm0.1 hn0 (by omega) hPr
    rw [binomPoly_eval_nat _ m0 m hpos (by omega), card_Mult hm0.1 (by omega) (hU_lt P)]
    simp only [show P.unifRowGaps.card ≠ 0 by omega, ↓reduceIte]; split_ifs <;> simp
  let sigPos (n0 : ℕ) : Finset (ColSig n0) := univ.filter (fun sig => 1 ≤ sig.U.card)
  let p : Polynomial (Polynomial ℚ) :=
    ∑ n0 ∈ Icc 2 d, ∑ sig ∈ sigPos n0, ((Q n0 sig).map C) * C (binomPoly sig.U.card (n0 : ℤ))
  have hp_eval : ∀ (m n : ℕ), (p.eval (C (m : ℚ))).eval (n : ℚ) =
      ∑ n0 ∈ Icc 2 d, ∑ sig ∈ sigPos n0, (Q n0 sig).eval (m : ℚ) * (binomPoly sig.U.card (n0 : ℤ)).eval (n : ℚ) := by
    intro m n; simp only [p, eval_finsetSum, eval_mul, eval_C, eval_map_apply]
  have hdeg_expand : ∀ (m n : ℕ), 2 ≤ m → d - 1 ≤ n → (degreeCount d m n : ℚ) =
      ∑ n0 ∈ Icc 2 d, ∑ sig ∈ sigPos n0, colPrimCountZ d n0 sig (m : ℤ) * (binomPoly sig.U.card (n0 : ℤ)).eval (n : ℚ) := by
    intro m n hm hn
    rw [degreeCount_eq_card_HGrid, card_HGrid_eq_sum_colPrim d m n hm (by omega)]; push_cast
    refine sum_congr rfl fun n0 hn0 => ?_; rw [mem_Icc] at hn0
    have hU_lt : ∀ sig : ColSig n0, ∀ j ∈ sig.U.image Fin.val, j < n0 - 1 := fun _ _ hj => by
      rcases mem_image.mp hj with ⟨k, _, rfl⟩; exact k.isLt
    have hsplit : ∑ sig : ColSig n0,
          (Fintype.card {g0 : HGrid m n0 // ∃ hp : g0.isColPrim, g0.extCount = d ∧ g0.colSigOf hp = sig} : ℚ) *
          (Fintype.card (Mult n0 n (sig.U.image Fin.val)) : ℚ) =
        ∑ sig ∈ sigPos n0,
          (Fintype.card {g0 : HGrid m n0 // ∃ hp : g0.isColPrim, g0.extCount = d ∧ g0.colSigOf hp = sig} : ℚ) *
          (Fintype.card (Mult n0 n (sig.U.image Fin.val)) : ℚ) := by
      symm; refine sum_subset (filter_subset _ _) fun sig _ hnot => ?_
      have h0 : sig.U.card = 0 := by by_contra hpos; exact hnot (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      by_cases hex : Nonempty {g0 : HGrid m n0 // ∃ hp : g0.isColPrim, g0.extCount = d ∧ g0.colSigOf hp = sig}
      · rcases hex with ⟨⟨g0, hp, hcnt, hsig⟩⟩
        have hsub := g0.colPrim_width_sub_unif_le hm hn0.1 (by omega) hp
        have hcard : g0.unifColGaps.card = 0 := by rw [← g0.colSigOf_card hp, hsig, h0]
        rw [card_Mult hn0.1 (by omega) (hU_lt sig), card_image_of_injective _ Fin.val_injective]
        simp [h0, show n ≠ n0 by omega]
      · rw [@Fintype.card_eq_zero _ _ (not_nonempty_iff.mp hex)]; simp
    rw [hsplit]; refine sum_congr rfl fun sig hsig => ?_; rw [mem_filter] at hsig
    simp only [colPrimCountZ, show (2 : ℤ) ≤ (m : ℤ) by omega, ↓reduceIte, Int.toNat_natCast]
    by_cases hex : Nonempty {g0 : HGrid m n0 // ∃ hp : g0.isColPrim, g0.extCount = d ∧ g0.colSigOf hp = sig}
    · rcases hex with ⟨⟨g0, hp, hcnt, hsig'⟩⟩
      have hsub := g0.colPrim_width_sub_unif_le hm hn0.1 (by omega) hp
      have hcard : g0.unifColGaps.card = sig.U.card := by rw [← g0.colSigOf_card hp, hsig']
      rw [binomPoly_eval_nat _ n0 n hsig.2 (by omega), card_Mult hn0.1 (by omega) (hU_lt sig),
          card_image_of_injective _ Fin.val_injective]
      simp only [show sig.U.card ≠ 0 by omega, ↓reduceIte]; split_ifs <;> simp
    · rw [@Fintype.card_eq_zero _ _ (not_nonempty_iff.mp hex)]; simp
  refine ⟨p, fun m n hm hn => by
      rw [hp_eval m n, hdeg_expand m n (by omega) hn]
      exact sum_congr rfl fun n0 hn0 => sum_congr rfl fun sig _ => by rw [hQ_agree n0 (mem_Icc.mp hn0).1 sig m hm],
    fun s hs2 hsd => ?_⟩
  have hcancel : ∀ n0 ∈ Icc 2 d, ∀ sig : ColSig n0, 1 ≤ sig.U.card → d - s + 1 ≤ sig.U.card →
      colPrimCountZ d n0 sig (s : ℤ) = (Q n0 sig).eval (s : ℚ) := fun n0 hn0 sig hC1 hCbig => by
    rcases hmain n0 (mem_Icc.mp hn0).1 (mem_Icc.mp hn0).2 sig hC1 with ⟨R0, hR0⟩
    set R := max d R0
    let Δ : ℤ → ℚ := fun m => colPrimCountZ d n0 sig m - (Q n0 sig).eval (m : ℚ)
    have hres := bdiff_downward_induction R ((d - 1 : ℕ) : ℤ) ((d : ℤ) - (sig.U.card : ℤ)) Δ
      (fun k hk => by
        lift k to ℕ using (by omega)
        simp only [Δ, Int.cast_natCast]; rw [hQ_agree n0 (mem_Icc.mp hn0).1 sig k (by omega), sub_self])
      (fun k hk => by
        simp only [Δ]; rw [bdiff_iter_sub, bdiff_iter_mono_R (le_max_right d R0) hR0 k hk,
          bdiff_iter_poly_eq_zero R (Q n0 sig) (lt_of_lt_of_le (hQ_deg n0 sig) (le_max_left d R0)) k, sub_self])
      (s : ℤ) (by omega)
    simp only [Δ, Int.cast_natCast] at hres; linarith
  let sigSmall (n0 : ℕ) : Finset (ColSig n0) := (sigPos n0).filter (fun sig => sig.U.card ≤ d - s)
  let corr : Polynomial ℚ :=
    ∑ n0 ∈ Icc 2 d, ∑ sig ∈ sigSmall n0,
      C (colPrimCountZ d n0 sig (s : ℤ) - (Q n0 sig).eval (s : ℚ)) * binomPoly sig.U.card (n0 : ℤ)
  refine ⟨corr, poly_natDegree_sum_le _ _ _ fun n0 _ => poly_natDegree_sum_le _ _ _ fun sig hsig => by
      have := (mem_filter.mp hsig).2; have := binomPoly_natDegree_le sig.U.card (n0 : ℤ)
      exact (natDegree_C_mul_le _ _).trans (by omega),
    fun n hn => by
      rw [hdeg_expand s n hs2 hn, hp_eval s n]
      simp only [corr, eval_finsetSum, eval_mul, eval_C]
      rw [← sum_sub_distrib]; refine sum_congr rfl fun n0 hn0 => ?_; rw [← sum_sub_distrib]; symm
      rw [show ∑ sig ∈ sigPos n0, _ = ∑ sig ∈ sigPos n0, (colPrimCountZ d n0 sig (s : ℤ) - (Q n0 sig).eval (s : ℚ)) *
            (binomPoly sig.U.card (n0 : ℤ)).eval (n : ℚ) from sum_congr rfl fun _ _ => by ring]
      symm; refine sum_subset (filter_subset _ _) fun sig hsig hnot => ?_
      rw [hcancel n0 hn0 sig (mem_filter.mp hsig).2 (by by_contra hle; exact hnot (mem_filter.mpr ⟨hsig, by omega⟩)),
        sub_self, zero_mul]⟩

end Poly

namespace Block3

open scoped BigOperators Classical
open Finset

variable {d : ℕ}

/-! ## Section 3.1: Generic Polytope Indicator Identity (Lawrence) -/

def vdot (u v : Fin d → ℝ) : ℝ := ∑ k : Fin d, u k * v k

lemma vdot_comm (u v : Fin d → ℝ) : vdot u v = vdot v u :=
  sum_congr rfl fun _ _ => mul_comm _ _

lemma vdot_add_right (u v w : Fin d → ℝ) : vdot u (v + w) = vdot u v + vdot u w := by
  unfold vdot; simp only [Pi.add_apply, mul_add, sum_add_distrib]

lemma vdot_sub_right (u v w : Fin d → ℝ) : vdot u (v - w) = vdot u v - vdot u w := by
  unfold vdot; simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma vdot_smul_right (u : Fin d → ℝ) (r : ℝ) (v : Fin d → ℝ) :
    vdot u (r • v) = r * vdot u v := by
  unfold vdot; simp only [Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma vdot_add_left (u v w : Fin d → ℝ) : vdot (u + v) w = vdot u w + vdot v w := by
  rw [vdot_comm, vdot_add_right, vdot_comm w u, vdot_comm w v]

lemma vdot_sub_left (u v w : Fin d → ℝ) : vdot (u - v) w = vdot u w - vdot v w := by
  rw [vdot_comm, vdot_sub_right, vdot_comm w u, vdot_comm w v]

lemma vdot_smul_left (r : ℝ) (u v : Fin d → ℝ) : vdot (r • u) v = r * vdot u v := by
  rw [vdot_comm, vdot_smul_right, vdot_comm]

lemma vdot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) (w : Fin d → ℝ) :
    vdot (∑ i ∈ s, f i) w = ∑ i ∈ s, vdot (f i) w := by
  unfold vdot; simp only [Finset.sum_apply, sum_mul]; rw [sum_comm]

lemma vdot_sum_right {ι : Type*} (u : Fin d → ℝ) (s : Finset ι) (f : ι → Fin d → ℝ) :
    vdot u (∑ i ∈ s, f i) = ∑ i ∈ s, vdot u (f i) := by
  rw [vdot_comm, vdot_sum_left]; exact sum_congr rfl fun _ _ => vdot_comm _ _

lemma vdot_intCast (u v : Fin d → ℤ) :
    vdot (fun x => (u x : ℝ)) (fun x => (v x : ℝ)) = ((∑ x : Fin d, u x * v x : ℤ) : ℝ) := by
  unfold vdot; rw [Int.cast_sum]; simp only [Int.cast_mul]

lemma vdot_self_pos {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < vdot u u := by
  have hex : ∃ k : Fin d, u k ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  rcases hex with ⟨k0, hk0⟩
  exact lt_of_lt_of_le (mul_self_pos.mpr hk0) (single_le_sum (fun k _ => mul_self_nonneg (u k)) (mem_univ k0))

structure PolySys (d : ℕ) (I : Type*) where
  a : I → Fin d → ℝ
  b : I → ℝ

def PolySys.P {I : Type*} (S : PolySys d I) : Set (Fin d → ℝ) :=
  {x | ∀ i, S.b i ≤ vdot (S.a i) x}

def PolySys.IsBounded {I : Type*} (S : PolySys d I) : Prop :=
  ∃ B : ℝ, ∀ x ∈ S.P, ∀ k : Fin d, |x k| ≤ B

section PolySysOps

variable {I : Type*} [Fintype I]

def PolySys.Iact (S : PolySys d I) (x : Fin d → ℝ) : Finset I :=
  univ.filter (fun i => vdot (S.a i) x = S.b i)

def PolySys.IsSimple (S : PolySys d I) : Prop :=
  ∀ x ∈ S.P, LinearIndependent ℝ (fun i : {i : I // i ∈ S.Iact x} => S.a i.1)

def PolySys.IsVert (S : PolySys d I) (v : Fin d → ℝ) : Prop :=
  v ∈ S.P ∧ (S.Iact v).card = d

lemma dual_basis_exists (S : PolySys d I)
    (hsimp : S.IsSimple) {v : Fin d → ℝ} (hv : S.IsVert v) :
    ∃ ρ : I → Fin d → ℝ,
      (∀ i ∈ S.Iact v, ∀ j ∈ S.Iact v, vdot (S.a j) (ρ i) = if j = i then 1 else 0) ∧
      (∀ i ∉ S.Iact v, ρ i = 0) := by
  let e : Fin d ≃ {i : I // i ∈ S.Iact v} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hv.2)).symm
  let M : Matrix (Fin d) (Fin d) ℝ := fun r c => S.a (e r).1 c
  have hliM : LinearIndependent ℝ M := (hsimp v hv.1).comp e e.injective
  have hdet : IsUnit M.det := by
    have hne : M.transpose.det ≠ 0 := fun h0 => by
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨w, hwne, hw⟩
      rw [Matrix.mulVec_transpose] at hw
      exact hwne (funext (Fintype.linearIndependent_iff.mp hliM w (funext fun c => by
        simpa [Matrix.vecMul, dotProduct, M] using congrFun hw c)))
    rw [Matrix.det_transpose] at hne; exact isUnit_iff_ne_zero.mpr hne
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  refine ⟨fun i => if hi : i ∈ S.Iact v then (fun c => M⁻¹ c (e.symm ⟨i, hi⟩)) else 0,
    fun i hi j hj => ?_, fun i hi => by simp [hi]⟩
  simp only [hi, dite_true]
  have hent := congrFun (congrFun hmul (e.symm ⟨j, hj⟩)) (e.symm ⟨i, hi⟩)
  rw [Matrix.mul_apply, Matrix.one_apply] at hent
  simp_rw [show ∀ c, M (e.symm ⟨j, hj⟩) c = S.a j c from fun c => by simp [M]] at hent
  change vdot (S.a j) (fun c => M⁻¹ c (e.symm ⟨i, hi⟩)) = if j = i then 1 else 0
  unfold vdot; rw [hent]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, show e.symm ⟨j, hj⟩ ≠ e.symm ⟨i, hi⟩ from fun h => hji (congrArg Subtype.val (e.symm.injective h))]

def PolySys.rho (S : PolySys d I) (hsimp : S.IsSimple) (v : Fin d → ℝ) : I → Fin d → ℝ :=
  if hv : S.IsVert v then (dual_basis_exists S hsimp hv).choose else fun _ => 0

lemma PolySys.rho_spec (S : PolySys d I) (hsimp : S.IsSimple) {v : Fin d → ℝ} (hv : S.IsVert v) :
    ∀ i ∈ S.Iact v, ∀ j ∈ S.Iact v, vdot (S.a j) (S.rho hsimp v i) = if j = i then 1 else 0 := by
  simp only [PolySys.rho, hv, dite_true]; exact (dual_basis_exists S hsimp hv).choose_spec.1

lemma PolySys.vec_eq_zero_of_orth_Iact (S : PolySys d I) (hsimp : S.IsSimple)
    {v : Fin d → ℝ} (hv : S.IsVert v) {w : Fin d → ℝ} (hw : ∀ i ∈ S.Iact v, vdot (S.a i) w = 0) : w = 0 := by
  have hsp : Submodule.span ℝ (Set.range fun i : {i : I // i ∈ S.Iact v} => S.a i.1) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card (hsimp v hv.1), Fintype.card_coe, hv.2, Module.finrank_fin_fun])
  have hw0 : ∀ x ∈ Submodule.span ℝ (Set.range fun i : {i : I // i ∈ S.Iact v} => S.a i.1), vdot x w = 0 :=
    fun x hx => Submodule.span_induction (by rintro _ ⟨⟨i, hi⟩, rfl⟩; exact hw i hi) (by simp [vdot])
      (fun _ _ _ _ hx hy => by rw [vdot_add_left, hx, hy, add_zero])
      (fun _ _ _ hx => by rw [vdot_smul_left, hx, mul_zero]) hx
  by_contra hne; exact ne_of_gt (vdot_self_pos hne) (hw0 w (hsp.symm ▸ trivial))

lemma PolySys.rho_unique (S : PolySys d I) (hsimp : S.IsSimple)
    {v : Fin d → ℝ} (hv : S.IsVert v) {i : I} (hi : i ∈ S.Iact v) {w : Fin d → ℝ}
    (hw : ∀ j ∈ S.Iact v, vdot (S.a j) w = if j = i then 1 else 0) : w = S.rho hsimp v i := by
  rw [← sub_eq_zero]
  exact S.vec_eq_zero_of_orth_Iact hsimp hv fun j hj => by rw [vdot_sub_right, hw j hj, S.rho_spec hsimp hv i hi j hj, sub_self]

lemma PolySys.expand_in_rho (S : PolySys d I) (hsimp : S.IsSimple)
    {v : Fin d → ℝ} (hv : S.IsVert v) (w : Fin d → ℝ) :
    w = ∑ i ∈ S.Iact v, vdot (S.a i) w • S.rho hsimp v i := by
  rw [← sub_eq_zero]
  refine S.vec_eq_zero_of_orth_Iact hsimp hv fun j hj => ?_
  rw [vdot_sub_right, vdot_sum_right,
    show ∑ i ∈ S.Iact v, vdot (S.a j) (vdot (S.a i) w • S.rho hsimp v i) =
      ∑ i ∈ S.Iact v, if j = i then vdot (S.a i) w else 0 from sum_congr rfl fun i hi => by
        rw [vdot_smul_right, S.rho_spec hsimp hv i hi j hj]; split_ifs <;> ring]
  simp [hj]

lemma PolySys.vert_inj_Iact (S : PolySys d I) (hsimp : S.IsSimple)
    {v1 v2 : Fin d → ℝ} (hv1 : S.IsVert v1) (_hv2 : S.IsVert v2) (heq : S.Iact v1 = S.Iact v2) : v1 = v2 := by
  rw [← sub_eq_zero]
  exact S.vec_eq_zero_of_orth_Iact hsimp hv1 fun i hi => by
    have hi2 : i ∈ S.Iact v2 := heq ▸ hi
    rw [vdot_sub_right, (mem_filter.mp hi).2, (mem_filter.mp hi2).2, sub_self]

lemma PolySys.finite_verts (S : PolySys d I) (hsimp : S.IsSimple) :
    {v : Fin d → ℝ | S.IsVert v}.Finite :=
  Set.Finite.of_finite_image (f := S.Iact) (Set.toFinite _) fun _ hv1 _ hv2 heq => S.vert_inj_Iact hsimp hv1 hv2 heq

def PolySys.vertSet (S : PolySys d I) (hsimp : S.IsSimple) : Finset (Fin d → ℝ) :=
  (S.finite_verts hsimp).toFinset

lemma PolySys.mem_vertSet (S : PolySys d I) (hsimp : S.IsSimple) (v : Fin d → ℝ) :
    v ∈ S.vertSet hsimp ↔ S.IsVert v := Set.Finite.mem_toFinset _

def PolySys.IsGeneric (S : PolySys d I) (hsimp : S.IsSimple) (c : Fin d → ℝ) : Prop :=
  ∀ v, S.IsVert v → ∀ i ∈ S.Iact v, vdot c (S.rho hsimp v i) ≠ 0

def PolySys.Ipos (S : PolySys d I) (hsimp : S.IsSimple) (c : Fin d → ℝ) (v : Fin d → ℝ) : Finset I :=
  (S.Iact v).filter (fun i => 0 < vdot c (S.rho hsimp v i))

def PolySys.Ineg (S : PolySys d I) (hsimp : S.IsSimple) (c : Fin d → ℝ) (v : Fin d → ℝ) : Finset I :=
  (S.Iact v).filter (fun i => vdot c (S.rho hsimp v i) < 0)

def PolySys.Ksharp (S : PolySys d I) (hsimp : S.IsSimple) (c : Fin d → ℝ) (v : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i ∈ S.Ipos hsimp c v, S.b i ≤ vdot (S.a i) x) ∧ (∀ i ∈ S.Ineg hsimp c v, vdot (S.a i) x < S.b i)}

lemma PolySys.exists_vertex 
    (S : PolySys d I) (hbdd : S.IsBounded) (hsimp : S.IsSimple) (hne : S.P.Nonempty) :
    ∃ v, S.IsVert v := by
  have hle_d : ∀ x ∈ S.P, (S.Iact x).card ≤ d := fun x hx => by
    have := LinearIndependent.fintype_card_le_finrank (hsimp x hx)
    rwa [Fintype.card_coe, Module.finrank_fin_fun] at this
  let vals : Finset ℕ := (range (d + 1)).filter (fun k => ∃ x ∈ S.P, (S.Iact x).card = k)
  have hvals_ne : vals.Nonempty := by
    rcases hne with ⟨x0, hx0⟩
    exact ⟨(S.Iact x0).card, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle_d x0 hx0)), x0, hx0, rfl⟩⟩
  rcases (mem_filter.mp (max'_mem vals hvals_ne)).2 with ⟨x, hxP, hxcard⟩
  by_cases hk : vals.max' hvals_ne = d
  · exact ⟨x, hxP, hxcard.trans hk⟩
  · exfalso
    have hlt : (S.Iact x).card < d := by have := hle_d x hxP; omega
    let L : (Fin d → ℝ) →ₗ[ℝ] ({i : I // i ∈ S.Iact x} → ℝ) :=
      { toFun := fun w i => vdot (S.a i.1) w
        map_add' := fun _ _ => funext fun _ => vdot_add_right _ _ _
        map_smul' := fun _ _ => funext fun _ => vdot_smul_right _ _ _ }
    have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot => by
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨w, hwker, hwne⟩
    have hworth : ∀ i ∈ S.Iact x, vdot (S.a i) w = 0 := fun i hi => congrFun (LinearMap.mem_ker.mp hwker) ⟨i, hi⟩
    let J : Finset I := univ.filter (fun i => vdot (S.a i) w < 0)
    have hJne : J.Nonempty := by
      by_contra hJe; rw [not_nonempty_iff_eq_empty] at hJe
      have hge0 : ∀ i : I, 0 ≤ vdot (S.a i) w := fun i => by
        by_contra hlt0; push Not at hlt0
        exact notMem_empty i (hJe ▸ mem_filter.mpr ⟨mem_univ i, hlt0⟩)
      rcases hbdd with ⟨B, hB⟩
      have hexk : ∃ k : Fin d, w k ≠ 0 := by by_contra h0; push Not at h0; exact hwne (funext h0)
      rcases hexk with ⟨k0, hk0⟩
      let t : ℝ := (|x k0| + |B| + 1) / |w k0|
      have ht0 : 0 ≤ t := by positivity
      have hxt : x + t • w ∈ S.P := fun i => by
        rw [vdot_add_right, vdot_smul_right]; have := hxP i; have := mul_nonneg ht0 (hge0 i); linarith
      have hbd := hB (x + t • w) hxt k0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbd
      have habs : t * |w k0| = |x k0| + |B| + 1 := by dsimp only [t]; field_simp [abs_ne_zero.mpr hk0]
      have h2 := abs_sub_abs_le_abs_sub (t * w k0) (-x k0)
      simp only [abs_neg, sub_neg_eq_add, add_comm (t * w k0) (x k0), abs_mul, abs_of_nonneg ht0] at h2
      linarith [le_abs_self B]
    let step (i : I) : ℝ := (vdot (S.a i) x - S.b i) / (-vdot (S.a i) w)
    rcases exists_min_image J step hJne with ⟨i0, hi0, hmin⟩
    have hi0_neg : vdot (S.a i0) w < 0 := (mem_filter.mp hi0).2
    have hi0_not : i0 ∉ S.Iact x := fun h => by linarith [hworth i0 h]
    have hi0_gt : S.b i0 < vdot (S.a i0) x := lt_of_le_of_ne (hxP i0) fun h => hi0_not (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
    let t0 : ℝ := step i0
    have ht0_pos : 0 < t0 := div_pos (by linarith) (by linarith)
    let x' : Fin d → ℝ := x + t0 • w
    have hx'P : x' ∈ S.P := fun i => by
      rw [vdot_add_right, vdot_smul_right]
      by_cases hiJ : i ∈ J
      · have hneg := (mem_filter.mp hiJ).2
        have := (le_div_iff₀ (show 0 < -vdot (S.a i) w by linarith)).mp (hmin i hiJ); linarith
      · have hge : 0 ≤ vdot (S.a i) w := by by_contra h; push Not at h; exact hiJ (mem_filter.mpr ⟨mem_univ _, h⟩)
        linarith [hxP i, mul_nonneg (le_of_lt ht0_pos) hge]
    have hsub : S.Iact x ⊆ S.Iact x' := fun i hi => mem_filter.mpr ⟨mem_univ _, by
      rw [vdot_add_right, vdot_smul_right, (mem_filter.mp hi).2, hworth i hi]; ring⟩
    have hi0_act : i0 ∈ S.Iact x' := mem_filter.mpr ⟨mem_univ _, by
      rw [vdot_add_right, vdot_smul_right]; dsimp only [t0, step]; field_simp [ne_of_lt hi0_neg]; ring⟩
    have hgt_card : (S.Iact x).card < (S.Iact x').card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hi0_not (h ▸ hi0_act)⟩)
    have := le_max' vals _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hle_d x' hx'P)), x', hx'P, rfl⟩)
    omega

lemma exists_generic_ray (c : Fin d → ℝ) (hc : c ≠ 0)
    (S : Finset (Fin d → ℝ)) (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ u : Fin d → ℝ, 0 < vdot c u ∧ ∀ v ∈ S, vdot v u ≠ 0 := by
  let ucurve (s : ℝ) : Fin d → ℝ := fun k => c k + s ^ (k.val + 1)
  let polyV (v : Fin d → ℝ) : Polynomial ℝ :=
    Polynomial.C (vdot v c) + ∑ k : Fin d, Polynomial.C (v k) * Polynomial.X ^ (k.val + 1)
  have hpeval : ∀ v s, (polyV v).eval s = vdot v (ucurve s) := fun v s => by
    simp only [polyV, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, vdot, ucurve, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hpne : ∀ v ∈ S, polyV v ≠ 0 := fun v hv h0 => by
    have hex : ∃ k : Fin d, v k ≠ 0 := by by_contra h; push Not at h; exact hS v hv (funext h)
    rcases hex with ⟨k0, hk0⟩
    have hcoeff : (polyV v).coeff (k0.val + 1) = v k0 := by
      simp only [polyV, Polynomial.coeff_add, Polynomial.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
        zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [sum_eq_single k0]
      · simp
      · intro k _ hkne; simp [show k0.val ≠ k.val from fun h => hkne (Fin.ext h.symm)]
      · intro h; exact absurd (mem_univ k0) h
    rw [h0, Polynomial.coeff_zero] at hcoeff; exact hk0 hcoeff.symm
  have hbad_fin : (⋃ v ∈ S, {s : ℝ | (polyV v).eval s = 0}).Finite :=
    Set.Finite.biUnion S.finite_toSet fun v hv => ((polyV v).roots.toFinset.finite_toSet).subset fun s hs => by
      simpa [Polynomial.mem_roots (hpne v hv), Polynomial.IsRoot.def] using hs
  have hcc : 0 < vdot c c := vdot_self_pos hc
  let M : ℝ := ∑ k : Fin d, |c k|
  have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  let δ : ℝ := min 1 (vdot c c / (M + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hcc (by linarith))
  rcases ((Set.Ioo_infinite hδ).sdiff hbad_fin).nonempty with ⟨s, hsIoo, hsnot⟩
  refine ⟨ucurve s, ?_, fun v hv heq => hsnot (Set.mem_biUnion hv (show (polyV v).eval s = 0 by rw [hpeval]; exact heq))⟩
  have hbound : |∑ k : Fin d, c k * s ^ (k.val + 1)| ≤ s * M :=
    calc |∑ k : Fin d, c k * s ^ (k.val + 1)|
        ≤ ∑ k : Fin d, |c k * s ^ (k.val + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin d, |c k| * s := sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hsIoo.1) _)]
          have hs1 : s ≤ 1 := le_of_lt (lt_of_lt_of_le hsIoo.2 (min_le_left _ _))
          have hpow : s ^ (k.val + 1) ≤ s := by
            rw [pow_succ']; simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hsIoo.1) hs1) (le_of_lt hsIoo.1)
          exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = s * M := by rw [← sum_mul, mul_comm]
  have h1 : s * (M + 1) < vdot c c := (lt_div_iff₀ (by linarith)).mp (lt_of_lt_of_le hsIoo.2 (min_le_right _ _))
  have heq : vdot c (ucurve s) = vdot c c + ∑ k : Fin d, c k * s ^ (k.val + 1) := by
    unfold vdot ucurve; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [heq]; nlinarith [hsIoo.1, neg_abs_le (∑ k : Fin d, c k * s ^ (k.val + 1))]

lemma PolySys.drop_inactive (S : PolySys d I) (hne : S.P.Nonempty) :
    let I' := {i : I // ∃ x ∈ S.P, vdot (S.a i) x = S.b i}
    (PolySys.mk (fun i : I' => S.a i.1) (fun i => S.b i.1)).P = S.P := by
  intro I'; ext x; refine ⟨fun hx' => ?_, fun hx ⟨i, _⟩ => hx i⟩
  by_contra hx; simp only [PolySys.P, Set.mem_ofPred_eq, not_forall, not_le] at hx
  rcases hne with ⟨x0, hx0⟩
  let J : Finset I := univ.filter (fun i => vdot (S.a i) x < S.b i)
  have hJne : J.Nonempty := let ⟨i, hi⟩ := hx; ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let tf (i : I) : ℝ := (vdot (S.a i) x0 - S.b i) / (vdot (S.a i) x0 - vdot (S.a i) x)
  rcases exists_min_image J tf hJne with ⟨i0, hi0, hmin⟩
  have hi0_lt := (mem_filter.mp hi0).2
  have hdenom : 0 < vdot (S.a i0) x0 - vdot (S.a i0) x := by linarith [hx0 i0]
  let t0 : ℝ := tf i0
  have ht0_ge : 0 ≤ t0 := div_nonneg (by linarith [hx0 i0]) (le_of_lt hdenom)
  have ht0_lt : t0 < 1 := (div_lt_one hdenom).mpr (by linarith)
  let y : Fin d → ℝ := (1 - t0) • x0 + t0 • x
  have hyP : y ∈ S.P := fun i => by
    rw [vdot_add_right, vdot_smul_right, vdot_smul_right]
    by_cases hiJ : i ∈ J
    · have := (mem_filter.mp hiJ).2
      have := (le_div_iff₀ (show 0 < vdot (S.a i) x0 - vdot (S.a i) x by linarith [hx0 i])).mp (hmin i hiJ); nlinarith
    · have : S.b i ≤ vdot (S.a i) x := by by_contra h; push Not at h; exact hiJ (mem_filter.mpr ⟨mem_univ _, h⟩)
      nlinarith [hx0 i]
  have hy_eq : vdot (S.a i0) y = S.b i0 := by
    rw [vdot_add_right, vdot_smul_right, vdot_smul_right]; dsimp only [t0, tf]; field_simp [ne_of_gt hdenom]; ring
  linarith [hx' ⟨i0, y, hyP, hy_eq⟩]

lemma affine_sign_const {A B t1 t2 : ℝ} (hB : B ≠ 0) (hle : t1 ≤ t2)
    (hno : ∀ t, t1 ≤ t → t ≤ t2 → A - B * t ≠ 0) :
    (0 < A - B * t1 ↔ 0 < A - B * t2) ∧ (A - B * t1 < 0 ↔ A - B * t2 < 0) := by
  let troot := A / B
  have hnot_in : troot < t1 ∨ t2 < troot := by
    by_contra h; push Not at h; exact hno troot h.1 h.2 (by dsimp only [troot]; field_simp [hB]; ring)
  rw [show A - B * t1 = B * (troot - t1) by dsimp only [troot]; field_simp [hB],
      show A - B * t2 = B * (troot - t2) by dsimp only [troot]; field_simp [hB]]
  rcases hnot_in with hl | hr <;> rcases lt_or_gt_of_ne hB with hBn | hBp <;>
    exact ⟨⟨fun _ => by nlinarith, fun _ => by nlinarith⟩, ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩⟩

lemma affine_same_sign {a z u : Fin d → ℝ} {b t1 t2 : ℝ} (hu : vdot a u ≠ 0) (hle : t1 ≤ t2)
    (hno : ∀ t, t1 ≤ t → t ≤ t2 → vdot a z - b - vdot a u * t ≠ 0) :
    (b < vdot a (z - t1 • u) ↔ b < vdot a (z - t2 • u)) ∧
    (vdot a (z - t1 • u) < b ↔ vdot a (z - t2 • u) < b) := by
  have hc := affine_sign_const hu hle hno
  have hrew : ∀ t : ℝ, vdot a z - b - vdot a u * t = vdot a (z - t • u) - b :=
    fun t => by rw [vdot_sub_right, vdot_smul_right]; ring
  rw [hrew, hrew] at hc
  exact ⟨⟨fun h => by linarith [hc.1.mp (by linarith)], fun h => by linarith [hc.1.mpr (by linarith)]⟩,
         ⟨fun h => by linarith [hc.2.mp (by linarith)], fun h => by linarith [hc.2.mpr (by linarith)]⟩⟩

/-! ### Modular Steps for Lawrence Indicator Identity -/

def PolySys.Psi (S : PolySys d I) (hsimp : S.IsSimple) (c x : Fin d → ℝ) : ℤ :=
  (∑ v ∈ S.vertSet hsimp, (-1 : ℤ) ^ (S.Ineg hsimp c v).card * (if x ∈ S.Ksharp hsimp c v then 1 else 0)) -
  (if x ∈ S.P then (1 : ℤ) else 0)

lemma lawrence_drop_inactive 
    (S : PolySys d I) (c : Fin d → ℝ) (hbdd : S.IsBounded) (hsimp : S.IsSimple)
    (hgen : S.IsGeneric hsimp c) (hne : S.P.Nonempty) :
    let I' := {i : I // ∃ x ∈ S.P, vdot (S.a i) x = S.b i}
    let S' : PolySys d I' := ⟨fun i => S.a i.1, fun i => S.b i.1⟩
    ∃ (_hbdd' : S'.IsBounded) (hsimp' : S'.IsSimple),
      S'.IsGeneric hsimp' c ∧ S'.P = S.P ∧ ∀ z : Fin d → ℝ, S'.Psi hsimp' c z = S.Psi hsimp c z := by
  intro I' S'
  have hP_eq : S'.P = S.P := S.drop_inactive hne
  have hIact_card : ∀ x ∈ S.P, (S'.Iact x).card = (S.Iact x).card := fun x hx =>
    card_bij (fun i _ => i.1) (fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun i hi => ⟨⟨i, x, hx, (mem_filter.mp hi).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩)
  have hsimp' : S'.IsSimple := fun x hx =>
    (hsimp x (hP_eq ▸ hx)).comp (fun i : {i : I' // i ∈ S'.Iact x} => (⟨i.1.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp i.2).2⟩⟩ : {i : I // i ∈ S.Iact x}))
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun p : {i : I // i ∈ S.Iact x} => p.1) h))
  have hvert_iff : ∀ v, S'.IsVert v ↔ S.IsVert v := fun v => by
    simp only [PolySys.IsVert, hP_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rwa [← hIact_card v h1]⟩, fun ⟨h1, h2⟩ => ⟨h1, by rwa [hIact_card v h1]⟩⟩
  have hrho_eq : ∀ v (hv : S.IsVert v) (i : I') (hi : i ∈ S'.Iact v), S'.rho hsimp' v i = S.rho hsimp v i.1 := by
    intro v hv i hi
    refine S.rho_unique hsimp hv (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩) fun j hj => ?_
    have hj' : (⟨j, v, hv.1, (mem_filter.mp hj).2⟩ : I') ∈ S'.Iact v := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    have hsp := S'.rho_spec hsimp' ((hvert_iff v).mpr hv) i hi _ hj'
    change vdot (S.a j) (S'.rho hsimp' v i) = _ at hsp; rw [hsp]
    by_cases hji : j = i.1
    · simp [hji]
    · simp [hji, show (⟨j, v, hv.1, (mem_filter.mp hj).2⟩ : I') ≠ i from fun h => hji (congrArg Subtype.val h)]
  have hgen' : S'.IsGeneric hsimp' c := fun v hv i hi => by
    have hvS := (hvert_iff v).mp hv; rw [hrho_eq v hvS i hi]
    exact hgen v hvS i.1 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
  refine ⟨let ⟨B, hB⟩ := hbdd; ⟨B, fun x hx => hB x (hP_eq ▸ hx)⟩, hsimp', hgen', hP_eq, fun z => ?_⟩
  have hvs : S'.vertSet hsimp' = S.vertSet hsimp := by ext v; rw [S'.mem_vertSet hsimp', S.mem_vertSet hsimp, hvert_iff]
  simp only [PolySys.Psi, hP_eq, hvs]; congr 1; refine sum_congr rfl fun v hv => ?_
  have hvS := (S.mem_vertSet hsimp v).mp hv
  have hIn_card : (S'.Ineg hsimp' c v).card = (S.Ineg hsimp c v).card :=
    card_bij (fun i _ => i.1)
      (fun i hi => by rw [PolySys.Ineg, mem_filter] at hi ⊢
                      exact ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi.1).2⟩, hrho_eq v hvS i hi.1 ▸ hi.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => by
        rw [PolySys.Ineg, mem_filter] at hi
        let i' : I' := ⟨i, v, hvS.1, (mem_filter.mp hi.1).2⟩
        have hi'a : i' ∈ S'.Iact v := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi.1).2⟩
        exact ⟨i', mem_filter.mpr ⟨hi'a, by rw [hrho_eq v hvS i' hi'a]; exact hi.2⟩, rfl⟩)
  have hK_iff : z ∈ S'.Ksharp hsimp' c v ↔ z ∈ S.Ksharp hsimp c v := by
    simp only [PolySys.Ksharp, Set.mem_ofPred_eq, PolySys.Ipos, PolySys.Ineg, mem_filter]; constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => h1 ⟨i, v, hvS.1, (mem_filter.mp hi.1).2⟩ ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi.1).2⟩, by rw [hrho_eq v hvS _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi.1).2⟩)]; exact hi.2⟩,
             fun i hi => h2 ⟨i, v, hvS.1, (mem_filter.mp hi.1).2⟩ ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi.1).2⟩, by rw [hrho_eq v hvS _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi.1).2⟩)]; exact hi.2⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => h1 i.1 ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi.1).2⟩, hrho_eq v hvS i hi.1 ▸ hi.2⟩,
             fun i hi => h2 i.1 ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi.1).2⟩, hrho_eq v hvS i hi.1 ▸ hi.2⟩⟩
  rw [hIn_card, hK_iff]

def hpPsi (k0 : Fin (d + 1)) (x : Fin (d + 1) → ℝ) : Fin d → ℝ := fun j => x (k0.succAbove j)

def hpPhi (a0 : Fin (d + 1) → ℝ) (b0 : ℝ) (k0 : Fin (d + 1)) (y : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  k0.insertNth ((b0 - ∑ j : Fin d, a0 (k0.succAbove j) * y j) / a0 k0) y

def hpL (a0 : Fin (d + 1) → ℝ) (k0 : Fin (d + 1)) (y : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  k0.insertNth (-(∑ j : Fin d, a0 (k0.succAbove j) * y j) / a0 k0) y

def hpLadj (a0 : Fin (d + 1) → ℝ) (k0 : Fin (d + 1)) (w : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun j => w (k0.succAbove j) - (w k0 / a0 k0) * a0 (k0.succAbove j)

def hpSys (S : PolySys (d + 1) I) (i0 : I) (k0 : Fin (d + 1)) :
    PolySys d {i : I // i ≠ i0} :=
  ⟨fun i => hpLadj (S.a i0) k0 (S.a i.1), fun i => S.b i.1 - S.a i.1 k0 * S.b i0 / S.a i0 k0⟩

lemma hpPhi_dot0 {a0 : Fin (d + 1) → ℝ} {b0 : ℝ} {k0 : Fin (d + 1)}
    (hk0 : a0 k0 ≠ 0) (y : Fin d → ℝ) : vdot a0 (hpPhi a0 b0 k0 y) = b0 := by
  unfold vdot hpPhi; rw [Fin.sum_univ_succAbove _ k0]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; field_simp [hk0]; ring

lemma hpPsi_hpPhi (a0 : Fin (d + 1) → ℝ) (b0 : ℝ) (k0 : Fin (d + 1)) (y : Fin d → ℝ) :
    hpPsi k0 (hpPhi a0 b0 k0 y) = y := funext fun _ => by simp [hpPsi, hpPhi]

lemma hpPhi_hpPsi {a0 : Fin (d + 1) → ℝ} {b0 : ℝ} {k0 : Fin (d + 1)}
    (hk0 : a0 k0 ≠ 0) {x : Fin (d + 1) → ℝ} (hx : vdot a0 x = b0) : hpPhi a0 b0 k0 (hpPsi k0 x) = x := by
  funext k; refine Fin.succAboveCases k0 ?_ (fun _ => by simp [hpPhi, hpPsi]) k
  simp only [hpPhi, hpPsi, Fin.insertNth_apply_same]
  unfold vdot at hx; rw [Fin.sum_univ_succAbove _ k0] at hx; field_simp [hk0]; linarith

lemma hpL_hpPsi {a0 : Fin (d + 1) → ℝ} {k0 : Fin (d + 1)}
    (hk0 : a0 k0 ≠ 0) {x : Fin (d + 1) → ℝ} (hx : vdot a0 x = 0) : hpL a0 k0 (hpPsi k0 x) = x := by
  funext k; refine Fin.succAboveCases k0 ?_ (fun _ => by simp [hpL, hpPsi]) k
  simp only [hpL, hpPsi, Fin.insertNth_apply_same]
  unfold vdot at hx; rw [Fin.sum_univ_succAbove _ k0] at hx; field_simp [hk0]; linarith

lemma hpLadj_dot {a0 : Fin (d + 1) → ℝ} {k0 : Fin (d + 1)}
    (hk0 : a0 k0 ≠ 0) (w : Fin (d + 1) → ℝ) (y : Fin d → ℝ) :
    vdot (hpLadj a0 k0 w) y = vdot w (hpL a0 k0 y) := by
  unfold vdot hpLadj hpL; rw [Fin.sum_univ_succAbove _ k0]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [show ∑ j : Fin d, (w (k0.succAbove j) - w k0 / a0 k0 * a0 (k0.succAbove j)) * y j =
      (∑ j : Fin d, w (k0.succAbove j) * y j) - (w k0 / a0 k0) * ∑ j : Fin d, a0 (k0.succAbove j) * y j by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring]
  field_simp [hk0]; ring

lemma hpPhi_dot {a0 : Fin (d + 1) → ℝ} {b0 : ℝ} {k0 : Fin (d + 1)}
    (hk0 : a0 k0 ≠ 0) (w : Fin (d + 1) → ℝ) (y : Fin d → ℝ) :
    vdot w (hpPhi a0 b0 k0 y) = vdot (hpLadj a0 k0 w) y + w k0 * b0 / a0 k0 := by
  have hdiff : hpPhi a0 b0 k0 y - hpL a0 k0 y = Pi.single k0 (b0 / a0 k0) := by
    funext k; refine Fin.succAboveCases k0 ?_ (fun _ => by simp [hpPhi, hpL]) k
    simp only [Pi.sub_apply, hpPhi, hpL, Fin.insertNth_apply_same, Pi.single_eq_same]; field_simp [hk0]; ring
  rw [show vdot w (hpPhi a0 b0 k0 y) = vdot w (hpL a0 k0 y) + vdot w (Pi.single k0 (b0 / a0 k0)) by
    rw [← vdot_add_right, ← hdiff]; congr 1; funext k; simp, ← hpLadj_dot hk0]
  congr 1; unfold vdot; rw [sum_eq_single k0]
  · simp [mul_div_assoc]
  · intro k _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (mem_univ k0) h

omit [Fintype I] in
lemma hpSys_eval (S : PolySys (d + 1) I)
    (i0 : I) {k0 : Fin (d + 1)} (hk0 : S.a i0 k0 ≠ 0) (i : {i : I // i ≠ i0}) (y : Fin d → ℝ) :
    vdot ((hpSys S i0 k0).a i) y - (hpSys S i0 k0).b i =
      vdot (S.a i.1) (hpPhi (S.a i0) (S.b i0) k0 y) - S.b i.1 := by
  simp only [hpSys, hpPhi_dot hk0]; ring

omit [Fintype I] in
lemma hpSys_mem_P (S : PolySys (d + 1) I)
    (i0 : I) {k0 : Fin (d + 1)} (hk0 : S.a i0 k0 ≠ 0) (y : Fin d → ℝ) :
    y ∈ (hpSys S i0 k0).P ↔ hpPhi (S.a i0) (S.b i0) k0 y ∈ S.P := by
  simp only [PolySys.P, Set.mem_ofPred_eq]
  exact ⟨fun hy i => if hi : i = i0 then by subst hi; rw [hpPhi_dot0 hk0] else by linarith [hy ⟨i, hi⟩, hpSys_eval S i0 hk0 ⟨i, hi⟩ y],
         fun hy ⟨i, hi⟩ => by linarith [hy i, hpSys_eval S i0 hk0 ⟨i, hi⟩ y]⟩

lemma hpSys_mem_Iact (S : PolySys (d + 1) I)
    (i0 : I) {k0 : Fin (d + 1)} (hk0 : S.a i0 k0 ≠ 0) (y : Fin d → ℝ) (i : {i : I // i ≠ i0}) :
    i ∈ (hpSys S i0 k0).Iact y ↔ i.1 ∈ S.Iact (hpPhi (S.a i0) (S.b i0) k0 y) := by
  simp only [PolySys.Iact, mem_filter, mem_univ, true_and]
  have := hpSys_eval S i0 hk0 i y; constructor <;> intro <;> linarith

omit [Fintype I] in
lemma hpSys_isBounded (S : PolySys (d + 1) I)
    (i0 : I) {k0 : Fin (d + 1)} (hk0 : S.a i0 k0 ≠ 0) (hbdd : S.IsBounded) :
    (hpSys S i0 k0).IsBounded :=
  let ⟨B, hB⟩ := hbdd; ⟨B, fun y hy j => by simpa [hpPhi] using hB _ ((hpSys_mem_P S i0 hk0 y).mp hy) (k0.succAbove j)⟩

lemma hpSys_isSimple (S : PolySys (d + 1) I)
    (i0 : I) {k0 : Fin (d + 1)} (hk0 : S.a i0 k0 ≠ 0) (hsimp : S.IsSimple) :
    (hpSys S i0 k0).IsSimple := by
  intro y hy; rw [Fintype.linearIndependent_iff]; intro g hg
  let w : Fin (d + 1) → ℝ := ∑ i : {i : {i : I // i ≠ i0} // i ∈ (hpSys S i0 k0).Iact y}, g i • S.a i.1.1
  have hLadj_w : hpLadj (S.a i0) k0 w = 0 := funext fun j => by
    have hgj : ∑ i : {i : {i : I // i ≠ i0} // i ∈ (hpSys S i0 k0).Iact y},
        g i * (S.a i.1.1 (k0.succAbove j) - S.a i.1.1 k0 / S.a i0 k0 * S.a i0 (k0.succAbove j)) = 0 := by
      simpa [hpSys, hpLadj] using congrFun hg j
    simp only [hpLadj, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [sum_div, sum_mul, ← sum_sub_distrib, ← hgj]; exact sum_congr rfl fun _ _ => by ring
  let lam : ℝ := -w k0 / S.a i0 k0
  have hw_eq : w + lam • S.a i0 = 0 := by
    funext k; refine Fin.succAboveCases k0 ?_ (fun j => ?_) k
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lam]; field_simp [hk0]; ring
    · have hj := congrFun hLadj_w j; simp only [hpLadj, Pi.zero_apply] at hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lam, neg_div, neg_mul]; linarith
  have hi0_mem : i0 ∈ S.Iact (hpPhi (S.a i0) (S.b i0) k0 y) := mem_filter.mpr ⟨mem_univ _, hpPhi_dot0 hk0 y⟩
  let coeff (k : {i : I // i ∈ S.Iact (hpPhi (S.a i0) (S.b i0) k0 y)}) : ℝ :=
    if h : k.1 = i0 then lam else g ⟨⟨k.1, h⟩, (hpSys_mem_Iact S i0 hk0 y ⟨k.1, h⟩).mpr k.2⟩
  have hsum_eq : ∑ k : {i : I // i ∈ S.Iact (hpPhi (S.a i0) (S.b i0) k0 y)}, coeff k • S.a k.1 = w + lam • S.a i0 := by
    rw [← add_sum_erase _ _ (mem_univ (⟨i0, hi0_mem⟩ : {i : I // i ∈ S.Iact _})), show coeff ⟨i0, hi0_mem⟩ = lam by simp [coeff], add_comm w]
    congr 1; symm
    refine sum_bij (fun i _ => ⟨i.1.1, (hpSys_mem_Iact S i0 hk0 y i.1).mp i.2⟩)
      (fun i _ => mem_erase.mpr ⟨fun h => i.1.2 (congrArg Subtype.val h), mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : {i : I // i ∈ S.Iact _} => x.1) h)))
      (fun k hk => have hne : k.1 ≠ i0 := fun h => (mem_erase.mp hk).1 (Subtype.ext h)
        ⟨⟨⟨k.1, hne⟩, (hpSys_mem_Iact S i0 hk0 y ⟨k.1, hne⟩).mpr k.2⟩, mem_univ _, rfl⟩)
      (fun i _ => by simp [coeff, i.1.2])
  have hall0 := Fintype.linearIndependent_iff.mp (hsimp _ ((hpSys_mem_P S i0 hk0 y).mp hy)) coeff (by rw [hsum_eq, hw_eq])
  exact fun i => by simpa [coeff, i.1.2] using hall0 ⟨i.1.1, (hpSys_mem_Iact S i0 hk0 y i.1).mp i.2⟩

lemma hpSys_isVert (S : PolySys (d + 1) I)
    (i0 : I) {k0 : Fin (d + 1)} (hk0 : S.a i0 k0 ≠ 0) (y : Fin d → ℝ) :
    (hpSys S i0 k0).IsVert y ↔ S.IsVert (hpPhi (S.a i0) (S.b i0) k0 y) := by
  have hi0_mem : i0 ∈ S.Iact (hpPhi (S.a i0) (S.b i0) k0 y) := mem_filter.mpr ⟨mem_univ _, hpPhi_dot0 hk0 y⟩
  have hbij : ((hpSys S i0 k0).Iact y).card = ((S.Iact (hpPhi (S.a i0) (S.b i0) k0 y)).erase i0).card :=
    card_bij (fun i _ => i.1) (fun i hi => mem_erase.mpr ⟨i.2, (hpSys_mem_Iact S i0 hk0 y i).mp hi⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (mem_erase.mp hj).1⟩, (hpSys_mem_Iact S i0 hk0 y _).mpr (mem_erase.mp hj).2, rfl⟩)
  have hcard : ((hpSys S i0 k0).Iact y).card + 1 = (S.Iact (hpPhi (S.a i0) (S.b i0) k0 y)).card := by
    rw [hbij, card_erase_add_one hi0_mem]
  simp only [PolySys.IsVert, hpSys_mem_P S i0 hk0]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

lemma hpSys_cdot (S : PolySys (d + 1) I)
    (c : Fin (d + 1) → ℝ) (i0 : I) {k0 : Fin (d + 1)} (hk0 : S.a i0 k0 ≠ 0)
    (hsimp : S.IsSimple) {y : Fin d → ℝ} (hy : (hpSys S i0 k0).IsVert y)
    {i : {i : I // i ≠ i0}} (hi : i ∈ (hpSys S i0 k0).Iact y) :
    vdot (hpLadj (S.a i0) k0 c) ((hpSys S i0 k0).rho (hpSys_isSimple S i0 hk0 hsimp) y i) =
      vdot c (S.rho hsimp (hpPhi (S.a i0) (S.b i0) k0 y) i.1) := by
  have hv := (hpSys_isVert S i0 hk0 y).mp hy
  have hi' := (hpSys_mem_Iact S i0 hk0 y i).mp hi
  have horth0 : vdot (S.a i0) (S.rho hsimp (hpPhi (S.a i0) (S.b i0) k0 y) i.1) = 0 := by
    rw [S.rho_spec hsimp hv i.1 hi' i0 (mem_filter.mpr ⟨mem_univ _, hpPhi_dot0 hk0 y⟩)]; simp [i.2.symm]
  have hrho : (hpSys S i0 k0).rho (hpSys_isSimple S i0 hk0 hsimp) y i =
      hpPsi k0 (S.rho hsimp (hpPhi (S.a i0) (S.b i0) k0 y) i.1) := by
    symm; refine (hpSys S i0 k0).rho_unique (hpSys_isSimple S i0 hk0 hsimp) hy hi fun j hj => ?_
    change vdot (hpLadj (S.a i0) k0 (S.a j.1)) _ = _
    rw [hpLadj_dot hk0, hpL_hpPsi hk0 horth0, S.rho_spec hsimp hv i.1 hi' j.1 ((hpSys_mem_Iact S i0 hk0 y j).mp hj)]
    by_cases hji : j = i <;> [subst hji; simp [hji, show j.1 ≠ i.1 from fun h => hji (Subtype.ext h)]]; simp
  rw [hrho, hpLadj_dot hk0, hpL_hpPsi hk0 horth0]

end PolySysOps

lemma lawrence_zero_jump {I : Type} [Fintype I]
    (ih : ∀ {J : Type} [Fintype J] (F : PolySys d J) (cF : Fin d → ℝ),
      F.IsBounded → (hF : F.IsSimple) → F.IsGeneric hF cF →
      ∀ y : Fin d → ℝ, (∀ j : J, vdot (F.a j) y ≠ F.b j) → F.Psi hF cF y = 0)
    (S : PolySys (d + 1) I) (c : Fin (d + 1) → ℝ)
    (hbdd : S.IsBounded) (hsimp : S.IsSimple) (hgen : S.IsGeneric hsimp c)
    (i0 : I) (ha0 : S.a i0 ≠ 0) (x_in x_out x_star : Fin (d + 1) → ℝ)
    (hstar_eq : vdot (S.a i0) x_star = S.b i0) (hin_gt : S.b i0 < vdot (S.a i0) x_in)
    (hout_lt : vdot (S.a i0) x_out < S.b i0) (hstar_off : ∀ i : I, i ≠ i0 → vdot (S.a i) x_star ≠ S.b i)
    (hsame_sign : ∀ i : I, i ≠ i0 →
      (S.b i < vdot (S.a i) x_in ↔ S.b i < vdot (S.a i) x_star) ∧
      (vdot (S.a i) x_in < S.b i ↔ vdot (S.a i) x_star < S.b i) ∧
      (S.b i < vdot (S.a i) x_out ↔ S.b i < vdot (S.a i) x_star) ∧
      (vdot (S.a i) x_out < S.b i ↔ vdot (S.a i) x_star < S.b i)) :
    S.Psi hsimp c x_in = S.Psi hsimp c x_out := by
  have hexk : ∃ k0 : Fin (d + 1), S.a i0 k0 ≠ 0 := by by_contra h0; push Not at h0; exact ha0 (funext h0)
  rcases hexk with ⟨k0, hk0⟩
  let I'' := {i : I // i ≠ i0}
  let F := hpSys S i0 k0; let cF := hpLadj (S.a i0) k0 c
  let phi := hpPhi (S.a i0) (S.b i0) k0; let psi := hpPsi k0
  have hF_simp : F.IsSimple := hpSys_isSimple S i0 hk0 hsimp
  have hF_gen : F.IsGeneric hF_simp cF := fun y hy i hi => by
    rw [hpSys_cdot S c i0 hk0 hsimp hy hi]
    exact hgen (phi y) ((hpSys_isVert S i0 hk0 y).mp hy) i.1 ((hpSys_mem_Iact S i0 hk0 y i).mp hi)
  let y_star := psi x_star
  have hphi_ystar : hpPhi (S.a i0) (S.b i0) k0 y_star = x_star := hpPhi_hpPsi hk0 hstar_eq
  have hIH : F.Psi hF_simp cF y_star = 0 := ih F cF (hpSys_isBounded S i0 hk0 hbdd) hF_simp hF_gen y_star
    fun i heq => hstar_off i.1 i.2 (by have := hpSys_eval S i0 hk0 i y_star; rw [hphi_ystar] at this; linarith)
  have hin_off : ∀ i : I, i ≠ i0 → vdot (S.a i) x_in ≠ S.b i := fun i hi heq => by
    rcases lt_or_gt_of_ne (hstar_off i hi) with h | h <;> [linarith [(hsame_sign i hi).2.1.mpr h]; linarith [(hsame_sign i hi).1.mpr h]]
  have hout_off : ∀ i : I, i ≠ i0 → vdot (S.a i) x_out ≠ S.b i := fun i hi heq => by
    rcases lt_or_gt_of_ne (hstar_off i hi) with h | h <;> [linarith [(hsame_sign i hi).2.2.2.mpr h]; linarith [(hsame_sign i hi).2.2.1.mpr h]]
  have hP_jump : (if x_in ∈ S.P then (1 : ℤ) else 0) - (if x_out ∈ S.P then (1 : ℤ) else 0) = if y_star ∈ F.P then (1 : ℤ) else 0 := by
    have houtP : x_out ∉ S.P := fun h => by linarith [h i0]
    have hinP : x_in ∈ S.P ↔ y_star ∈ F.P := by
      rw [hpSys_mem_P S i0 hk0, hphi_ystar]; simp only [PolySys.P, Set.mem_ofPred_eq]
      exact ⟨fun h i => if hi : i = i0 then by subst hi; linarith else le_of_lt ((hsame_sign i hi).1.mp (lt_of_le_of_ne (h i) (Ne.symm (hin_off i hi)))),
             fun h i => if hi : i = i0 then by subst hi; exact le_of_lt hin_gt else le_of_lt ((hsame_sign i hi).1.mpr (lt_of_le_of_ne (h i) (Ne.symm (hstar_off i hi))))⟩
    simp [houtP, hinP]
  have hK_jump :
      (∑ v ∈ S.vertSet hsimp, (-1 : ℤ) ^ (S.Ineg hsimp c v).card *
        ((if x_in ∈ S.Ksharp hsimp c v then (1 : ℤ) else 0) - (if x_out ∈ S.Ksharp hsimp c v then (1 : ℤ) else 0))) =
      ∑ y ∈ F.vertSet hF_simp, (-1 : ℤ) ^ (F.Ineg hF_simp cF y).card * (if y_star ∈ F.Ksharp hF_simp cF y then (1 : ℤ) else 0) := by
    rw [show ∑ v ∈ S.vertSet hsimp, _ = ∑ v ∈ (S.vertSet hsimp).filter (fun v => i0 ∈ S.Iact v), _ from
      (sum_subset (filter_subset _ _) fun v hv hnot => by
        have hi0_not : i0 ∉ S.Iact v := fun h => hnot (mem_filter.mpr ⟨hv, h⟩)
        have hKeq : x_in ∈ S.Ksharp hsimp c v ↔ x_out ∈ S.Ksharp hsimp c v := by
          simp only [PolySys.Ksharp, Set.mem_ofPred_eq]
          have hne_of : ∀ {s : Finset I}, s ⊆ S.Iact v → ∀ i ∈ s, i ≠ i0 := fun hs i hi h => hi0_not (h ▸ hs hi)
          exact ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => by
              have hne := hne_of (filter_subset _ _) i hi
              exact le_of_lt ((hsame_sign i hne).2.2.1.mpr ((hsame_sign i hne).1.mp (lt_of_le_of_ne (h1 i hi) (Ne.symm (hin_off i hne))))),
            fun i hi => by
              have hne := hne_of (filter_subset _ _) i hi
              exact (hsame_sign i hne).2.2.2.mpr ((hsame_sign i hne).2.1.mp (h2 i hi))⟩,
            fun ⟨h1, h2⟩ => ⟨fun i hi => by
              have hne := hne_of (filter_subset _ _) i hi
              exact le_of_lt ((hsame_sign i hne).1.mpr ((hsame_sign i hne).2.2.1.mp (lt_of_le_of_ne (h1 i hi) (Ne.symm (hout_off i hne))))),
            fun i hi => by
              have hne := hne_of (filter_subset _ _) i hi
              exact (hsame_sign i hne).2.1.mpr ((hsame_sign i hne).2.2.2.mp (h2 i hi))⟩⟩
        simp [hKeq]).symm]
    symm
    refine sum_bij (fun y _ => phi y)
      (fun y hy => mem_filter.mpr ⟨(S.mem_vertSet hsimp _).mpr ((hpSys_isVert S i0 hk0 y).mp ((F.mem_vertSet hF_simp y).mp hy)),
        mem_filter.mpr ⟨mem_univ _, hpPhi_dot0 hk0 y⟩⟩)
      (fun y1 _ y2 _ h => by rw [← hpPsi_hpPhi (S.a i0) (S.b i0) k0 y1, ← hpPsi_hpPhi (S.a i0) (S.b i0) k0 y2]; exact congrArg psi h)
      (fun v hv => by
        rw [mem_filter] at hv; have hvp : hpPhi (S.a i0) (S.b i0) k0 (psi v) = v := hpPhi_hpPsi hk0 (mem_filter.mp hv.2).2
        exact ⟨psi v, (F.mem_vertSet hF_simp _).mpr ((hpSys_isVert S i0 hk0 _).mpr (by rw [hvp]; exact (S.mem_vertSet hsimp v).mp hv.1)), hvp⟩)
      (fun y hy => ?_)
    have hyv := (F.mem_vertSet hF_simp y).mp hy
    have hv := (hpSys_isVert S i0 hk0 y).mp hyv
    have hi0_act : i0 ∈ S.Iact (phi y) := mem_filter.mpr ⟨mem_univ _, hpPhi_dot0 hk0 y⟩
    have hIn_erase : (F.Ineg hF_simp cF y).card = ((S.Ineg hsimp c (phi y)).erase i0).card :=
      card_bij (fun i _ => i.1)
        (fun i hi => by rw [PolySys.Ineg, mem_filter] at hi
                        exact mem_erase.mpr ⟨i.2, mem_filter.mpr ⟨(hpSys_mem_Iact S i0 hk0 y i).mp hi.1, hpSys_cdot S c i0 hk0 hsimp hyv hi.1 ▸ hi.2⟩⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => by
          rw [mem_erase, PolySys.Ineg, mem_filter] at hj
          have hjF := (hpSys_mem_Iact S i0 hk0 y ⟨j, hj.1⟩).mpr hj.2.1
          exact ⟨⟨j, hj.1⟩, mem_filter.mpr ⟨hjF, by rw [hpSys_cdot S c i0 hk0 hsimp hyv hjF]; exact hj.2.2⟩, rfl⟩)
    have hK_rest : ∀ x : Fin (d + 1) → ℝ,
        (∀ i : I, i ≠ i0 → (S.b i < vdot (S.a i) x ↔ S.b i < vdot (S.a i) x_star) ∧
          (vdot (S.a i) x < S.b i ↔ vdot (S.a i) x_star < S.b i) ∧ vdot (S.a i) x ≠ S.b i) →
        (((∀ i ∈ (S.Ipos hsimp c (phi y)).erase i0, S.b i ≤ vdot (S.a i) x) ∧
          (∀ i ∈ (S.Ineg hsimp c (phi y)).erase i0, vdot (S.a i) x < S.b i)) ↔ y_star ∈ F.Ksharp hF_simp cF y) := by
      intro x hx; simp only [PolySys.Ksharp, Set.mem_ofPred_eq]; constructor
      · rintro ⟨h1, h2⟩; refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rw [PolySys.Ipos, mem_filter] at hi
          have hi' : i.1 ∈ (S.Ipos hsimp c (phi y)).erase i0 :=
            mem_erase.mpr ⟨i.2, mem_filter.mpr ⟨(hpSys_mem_Iact S i0 hk0 y i).mp hi.1, hpSys_cdot S c i0 hk0 hsimp hyv hi.1 ▸ hi.2⟩⟩
          have := (hx i.1 i.2).1.mp (lt_of_le_of_ne (h1 i.1 hi') (Ne.symm (hx i.1 i.2).2.2))
          have := hpSys_eval S i0 hk0 i y_star; rw [hphi_ystar] at this; linarith
        · rw [PolySys.Ineg, mem_filter] at hi
          have hi' : i.1 ∈ (S.Ineg hsimp c (phi y)).erase i0 :=
            mem_erase.mpr ⟨i.2, mem_filter.mpr ⟨(hpSys_mem_Iact S i0 hk0 y i).mp hi.1, hpSys_cdot S c i0 hk0 hsimp hyv hi.1 ▸ hi.2⟩⟩
          have := (hx i.1 i.2).2.1.mp (h2 i.1 hi')
          have := hpSys_eval S i0 hk0 i y_star; rw [hphi_ystar] at this; linarith
      · rintro ⟨h1, h2⟩; refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rw [mem_erase, PolySys.Ipos, mem_filter] at hi
          have hia := (hpSys_mem_Iact S i0 hk0 y ⟨i, hi.1⟩).mpr hi.2.1
          have := h1 ⟨i, hi.1⟩ (mem_filter.mpr ⟨hia, by rw [hpSys_cdot S c i0 hk0 hsimp hyv hia]; exact hi.2.2⟩)
          have := hpSys_eval S i0 hk0 ⟨i, hi.1⟩ y_star; rw [hphi_ystar] at this
          exact le_of_lt ((hx i hi.1).1.mpr (lt_of_le_of_ne (by linarith) (Ne.symm (hstar_off i hi.1))))
        · rw [mem_erase, PolySys.Ineg, mem_filter] at hi
          have hia := (hpSys_mem_Iact S i0 hk0 y ⟨i, hi.1⟩).mpr hi.2.1
          have := h2 ⟨i, hi.1⟩ (mem_filter.mpr ⟨hia, by rw [hpSys_cdot S c i0 hk0 hsimp hyv hia]; exact hi.2.2⟩)
          have := hpSys_eval S i0 hk0 ⟨i, hi.1⟩ y_star; rw [hphi_ystar] at this
          exact (hx i hi.1).2.1.mpr (by linarith)
    rcases lt_or_gt_of_ne (hgen (phi y) hv i0 hi0_act) with hneg0 | hpos0
    · have hi0_in : i0 ∈ S.Ineg hsimp c (phi y) := mem_filter.mpr ⟨hi0_act, hneg0⟩
      have hi0_notp : i0 ∉ S.Ipos hsimp c (phi y) := fun h => by linarith [(mem_filter.mp h).2]
      have hin_notK : x_in ∉ S.Ksharp hsimp c (phi y) := fun h => by linarith [h.2 i0 hi0_in]
      have hout_iff : x_out ∈ S.Ksharp hsimp c (phi y) ↔ y_star ∈ F.Ksharp hF_simp cF y := by
        rw [← hK_rest x_out (fun i hi => ⟨(hsame_sign i hi).2.2.1, (hsame_sign i hi).2.2.2, hout_off i hi⟩)]
        simp only [PolySys.Ksharp, Set.mem_ofPred_eq, erase_eq_of_notMem hi0_notp]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i hi => h2 i (mem_of_mem_erase hi)⟩,
               fun ⟨h1, h2⟩ => ⟨h1, fun i hi => if he : i = i0 then he ▸ hout_lt else h2 i (mem_erase.mpr ⟨he, hi⟩)⟩⟩
      rw [show (S.Ineg hsimp c (phi y)).card = (F.Ineg hF_simp cF y).card + 1 by rw [hIn_erase, card_erase_add_one hi0_in], pow_succ]
      simp only [hin_notK, ↓reduceIte, hout_iff, zero_sub]; split_ifs <;> ring
    · have hi0_inp : i0 ∈ S.Ipos hsimp c (phi y) := mem_filter.mpr ⟨hi0_act, hpos0⟩
      have hi0_notn : i0 ∉ S.Ineg hsimp c (phi y) := fun h => by linarith [(mem_filter.mp h).2]
      have hout_notK : x_out ∉ S.Ksharp hsimp c (phi y) := fun h => by linarith [h.1 i0 hi0_inp]
      have hin_iff : x_in ∈ S.Ksharp hsimp c (phi y) ↔ y_star ∈ F.Ksharp hF_simp cF y := by
        rw [← hK_rest x_in (fun i hi => ⟨(hsame_sign i hi).1, (hsame_sign i hi).2.1, hin_off i hi⟩)]
        simp only [PolySys.Ksharp, Set.mem_ofPred_eq, erase_eq_of_notMem hi0_notn]
        exact ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => h1 i (mem_of_mem_erase hi), h2⟩,
               fun ⟨h1, h2⟩ => ⟨fun i hi => if he : i = i0 then le_of_lt (he ▸ hin_gt) else h1 i (mem_erase.mpr ⟨he, hi⟩), h2⟩⟩
      rw [show (S.Ineg hsimp c (phi y)).card = (F.Ineg hF_simp cF y).card by rw [hIn_erase, erase_eq_of_notMem hi0_notn]]
      simp only [hout_notK, ↓reduceIte, hin_iff, sub_zero]
  have hdiff : S.Psi hsimp c x_in - S.Psi hsimp c x_out = 0 := by
    have hre : S.Psi hsimp c x_in - S.Psi hsimp c x_out =
        (∑ v ∈ S.vertSet hsimp, (-1 : ℤ) ^ (S.Ineg hsimp c v).card *
          ((if x_in ∈ S.Ksharp hsimp c v then (1 : ℤ) else 0) - (if x_out ∈ S.Ksharp hsimp c v then (1 : ℤ) else 0))) -
        ((if x_in ∈ S.P then (1 : ℤ) else 0) - (if x_out ∈ S.P then (1 : ℤ) else 0)) := by
      simp only [PolySys.Psi]; rw [show ∀ a b c d : ℤ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring, ← sum_sub_distrib]
      congr 1; exact sum_congr rfl fun _ _ => by ring
    rw [hre, hK_jump, hP_jump]; exact hIH
  omega

lemma lawrence_psi_zero :
    ∀ (d : ℕ) {I : Type} [Fintype I] (S : PolySys d I) (c : Fin d → ℝ),
      S.IsBounded → (hsimp : S.IsSimple) → S.IsGeneric hsimp c →
      ∀ z : Fin d → ℝ, (∀ i : I, vdot (S.a i) z ≠ S.b i) → S.Psi hsimp c z = 0 := by
  intro d; induction d with
  | zero =>
    intro I _ S c _ hsimp _ z _
    by_cases hne : S.P.Nonempty
    · rcases hne with ⟨x0, hx0⟩
      have hzP : z ∈ S.P := by rwa [show z = x0 from funext fun k => Fin.elim0 k]
      have hIact0 : S.Iact z = ∅ := by
        ext i; simp only [notMem_empty, iff_false]
        exact fun hi => (hsimp z hzP).ne_zero ⟨i, hi⟩ (funext fun k => Fin.elim0 k)
      have hvs : S.vertSet hsimp = {z} := by
        ext v; rw [S.mem_vertSet hsimp, mem_singleton]
        exact ⟨fun _ => funext fun k => Fin.elim0 k, fun hv => hv ▸ ⟨hzP, by rw [hIact0]; rfl⟩⟩
      simp [PolySys.Psi, PolySys.Ineg, PolySys.Ipos, PolySys.Ksharp, hvs, hIact0, hzP]
    · have hvs : S.vertSet hsimp = ∅ := by
        ext v; rw [S.mem_vertSet hsimp]; simp only [notMem_empty, iff_false]; exact fun hv => hne ⟨v, hv.1⟩
      simp [PolySys.Psi, hvs, show z ∉ S.P from fun h => hne ⟨z, h⟩]
  | succ d ih =>
    intro I _ S c hbdd hsimp hgen z hzoff
    by_cases hne : S.P.Nonempty
    · rcases lawrence_drop_inactive S c hbdd hsimp hgen hne with ⟨hbdd', hsimp', hgen', hP_eq, hPsi_eq⟩
      rw [← hPsi_eq z]
      let I' := {i : I // ∃ x ∈ S.P, vdot (S.a i) x = S.b i}
      let S' : PolySys (d + 1) I' := ⟨fun i => S.a i.1, fun i => S.b i.1⟩
      change S'.Psi hsimp' c z = 0
      have ha_ne0 : ∀ i : I', S'.a i ≠ 0 := fun i => let ⟨x, hxP, hxeq⟩ := i.2
        (hsimp' x (hP_eq.symm ▸ hxP)).ne_zero ⟨i, mem_filter.mpr ⟨mem_univ _, hxeq⟩⟩
      have hw_ne0 : ∀ i j : I', i ≠ j →
          (vdot (S'.a j) z - S'.b j) • S'.a i - (vdot (S'.a i) z - S'.b i) • S'.a j ≠ 0 := by
        intro i j hij h0
        have hzi : vdot (S'.a i) z - S'.b i ≠ 0 := sub_ne_zero.mpr (hzoff i.1)
        have hzj : vdot (S'.a j) z - S'.b j ≠ 0 := sub_ne_zero.mpr (hzoff j.1)
        let α : ℝ := (vdot (S'.a j) z - S'.b j) / (vdot (S'.a i) z - S'.b i)
        have haj : S'.a j = α • S'.a i := funext fun k => by
          have hk := congrFun h0 k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
          dsimp only [α]; field_simp [hzi]; linarith
        have hbj : S'.b j = α * S'.b i := by
          have hdz : vdot (S'.a j) z = α * vdot (S'.a i) z := by rw [haj, vdot_smul_left]
          have : α * (vdot (S'.a i) z - S'.b i) = vdot (S'.a j) z - S'.b j := by dsimp only [α]; field_simp [hzi]
          linarith
        rcases i.2 with ⟨x, hxP, hxeq⟩
        have hx' : x ∈ S'.P := hP_eq.symm ▸ hxP
        let fi : {k : I' // k ∈ S'.Iact x} := ⟨i, mem_filter.mpr ⟨mem_univ _, hxeq⟩⟩
        let fj : {k : I' // k ∈ S'.Iact x} := ⟨j, mem_filter.mpr ⟨mem_univ _, by rw [haj, vdot_smul_left, hxeq, hbj]⟩⟩
        have hne_sub : fi ≠ fj := fun h => hij (congrArg Subtype.val h)
        have h0' := Fintype.linearIndependent_iff.mp (hsimp' x hx') (fun k => if k = fi then α else if k = fj then -1 else 0) (by
          rw [← add_sum_erase _ _ (mem_univ fi), ← add_sum_erase _ _ (mem_erase.mpr ⟨hne_sub.symm, mem_univ fj⟩)]
          simp only [↓reduceIte, hne_sub.symm]
          rw [sum_eq_zero fun k hk => by simp [(mem_erase.mp (mem_erase.mp hk).2).1, (mem_erase.mp hk).1], add_zero]
          change α • S'.a i + (-1 : ℝ) • S'.a j = 0; rw [haj]; ext k; simp) fi
        simp only [↓reduceIte] at h0'; exact div_ne_zero hzj hzi h0'
      have hcne : c ≠ 0 := by
        rcases S'.exists_vertex hbdd' hsimp' (hP_eq.symm ▸ hne) with ⟨v0, hv0⟩
        rcases card_pos.mp (by rw [hv0.2]; omega) with ⟨i0, hi0⟩
        intro hc0; have := hgen' v0 hv0 i0 hi0; rw [hc0] at this; simp [vdot] at this
      let badVecs : Finset (Fin (d + 1) → ℝ) :=
        univ.image S'.a ∪ ((univ ×ˢ univ).filter (fun p : I' × I' => p.1 ≠ p.2)).image
          (fun p => (vdot (S'.a p.2) z - S'.b p.2) • S'.a p.1 - (vdot (S'.a p.1) z - S'.b p.1) • S'.a p.2)
      rcases exists_generic_ray c hcne badVecs (fun w hw => by
        rw [mem_union, mem_image, mem_image] at hw
        rcases hw with ⟨i, _, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
        · exact ha_ne0 i
        · exact hw_ne0 i j (mem_filter.mp hij).2) with ⟨u, hcu, hubad⟩
      have hu_a : ∀ i : I', vdot (S'.a i) u ≠ 0 := fun i => hubad (S'.a i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
      let tcross (i : I') : ℝ := (vdot (S'.a i) z - S'.b i) / vdot (S'.a i) u
      have htcross_inj : Function.Injective tcross := fun i j heq => by
        by_contra hne_ij
        have hne_w : vdot ((vdot (S'.a j) z - S'.b j) • S'.a i - (vdot (S'.a i) z - S'.b i) • S'.a j) u ≠ 0 :=
          hubad _ (mem_union_right _ (mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hne_ij⟩, rfl⟩))
        rw [vdot_sub_left, vdot_smul_left, vdot_smul_left] at hne_w
        have := (div_eq_div_iff (hu_a i) (hu_a j)).mp heq; exact hne_w (by linarith)
      have hc_lb_K : ∀ v ∈ S'.vertSet hsimp', ∀ x ∈ S'.Ksharp hsimp' c v, vdot c v ≤ vdot c x := fun v hv x hx => by
        have hv' := (S'.mem_vertSet hsimp' v).mp hv
        have hdiff : vdot c x - vdot c v = ∑ i ∈ S'.Iact v, (vdot (S'.a i) x - S'.b i) * vdot c (S'.rho hsimp' v i) := by
          rw [← vdot_sub_right, S'.expand_in_rho hsimp' hv' (x - v), vdot_sum_right]
          exact sum_congr rfl fun i hi => by rw [vdot_smul_right, vdot_sub_right, (mem_filter.mp hi).2]
        have hge0 : 0 ≤ ∑ i ∈ S'.Iact v, (vdot (S'.a i) x - S'.b i) * vdot c (S'.rho hsimp' v i) :=
          sum_nonneg fun i hi => by
            rcases lt_or_gt_of_ne (hgen' v hv' i hi) with hneg | hpos
            · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2 i (mem_filter.mpr ⟨hi, hneg⟩)]) (le_of_lt hneg)
            · exact mul_nonneg (by linarith [hx.1 i (mem_filter.mpr ⟨hi, hpos⟩)]) (le_of_lt hpos)
        linarith
      rcases hbdd' with ⟨B, hB⟩
      let minVal : ℝ := min (-|B| * ∑ k : Fin (d + 1), |c k|) (-∑ v ∈ S'.vertSet hsimp', |vdot c v|)
      have hmin_P : ∀ x ∈ S'.P, minVal ≤ vdot c x := fun x hx => le_trans (min_le_left _ _) (by
        have h1 : |vdot c x| ≤ |B| * ∑ k : Fin (d + 1), |c k| :=
          calc |vdot c x| ≤ ∑ k : Fin (d + 1), |c k * x k| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin (d + 1), |c k| * |B| := sum_le_sum fun k _ => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hB x hx k).trans (le_abs_self B)) (abs_nonneg _)
            _ = |B| * ∑ k : Fin (d + 1), |c k| := by rw [← sum_mul, mul_comm]
        linarith [neg_abs_le (vdot c x)])
      have hmin_V : ∀ v ∈ S'.vertSet hsimp', minVal ≤ vdot c v := fun v hv => le_trans (min_le_right _ _) (by
        linarith [neg_abs_le (vdot c v), single_le_sum (f := fun w => |vdot c w|) (fun _ _ => abs_nonneg _) hv])
      let T : ℝ := max 1 (max ((vdot c z - minVal) / vdot c u + 1) ((∑ i : I', |tcross i|) + 1))
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hT_gt_cross : ∀ i : I', tcross i < T := fun i => by
        have h1 : |tcross i| ≤ ∑ j : I', |tcross j| := single_le_sum (f := fun j : I' => |tcross j|) (fun _ _ => abs_nonneg _) (mem_univ i)
        have h2 : (∑ j : I', |tcross j|) + 1 ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith [le_abs_self (tcross i)]
      have hPsi_T : S'.Psi hsimp' c (z - T • u) = 0 := by
        have hT_big : (vdot c z - minVal) / vdot c u < T := by
          have : (vdot c z - minVal) / vdot c u + 1 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        have hdotT : vdot c (z - T • u) < minVal := by
          rw [vdot_sub_right, vdot_smul_right]; linarith [(div_lt_iff₀ hcu).mp hT_big]
        simp only [PolySys.Psi, show z - T • u ∉ S'.P from fun h => by linarith [hmin_P _ h], ↓reduceIte, sub_zero]
        exact sum_eq_zero fun v hv => by simp [show z - T • u ∉ S'.Ksharp hsimp' c v from fun h => by linarith [hc_lb_K v hv _ h, hmin_V v hv]]
      let cs : Finset ℝ := (univ.image tcross).filter (fun t => 0 < t ∧ t < T)
      let N := cs.card; let ts : Fin N ↪o ℝ := cs.orderEmbOfFin rfl
      have hts_bounds : ∀ k : Fin N, 0 < ts k ∧ ts k < T := fun k => (mem_filter.mp (cs.orderEmbOfFin_mem rfl k)).2
      rw [← hPsi_T]
      by_cases hN0 : N = 0
      · have hno_cross : ∀ (i : I') (t : ℝ), 0 ≤ t → t ≤ T → vdot (S'.a i) z - S'.b i - vdot (S'.a i) u * t ≠ 0 := by
          intro i t ht0 _ heq
          have hteq : t = tcross i := by dsimp only [tcross]; field_simp [hu_a i]; linarith
          have ht_ne0 : t ≠ 0 := fun h0 => by subst h0; simp only [mul_zero, sub_zero] at heq; exact hzoff i.1 (by linarith)
          have hmem : tcross i ∈ cs := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),
            by rw [← hteq]; exact lt_of_le_of_ne ht0 ht_ne0.symm, hT_gt_cross i⟩
          have := card_pos.mpr ⟨tcross i, hmem⟩; omega
        have hsame : ∀ i : I', (S'.b i < vdot (S'.a i) z ↔ S'.b i < vdot (S'.a i) (z - T • u)) ∧
            (vdot (S'.a i) z < S'.b i ↔ vdot (S'.a i) (z - T • u) < S'.b i) := fun i => by
          simpa using affine_same_sign (hu_a i) (le_of_lt hT_pos) (hno_cross i)
        have hT_off : ∀ i : I', vdot (S'.a i) (z - T • u) ≠ S'.b i := fun i h =>
          hno_cross i T (le_of_lt hT_pos) (le_refl T) (by rw [vdot_sub_right, vdot_smul_right] at h; linarith)
        have hPeq : z ∈ S'.P ↔ z - T • u ∈ S'.P := by
          simp only [PolySys.P, Set.mem_ofPred_eq]
          exact ⟨fun h i => le_of_lt ((hsame i).1.mp (lt_of_le_of_ne (h i) (Ne.symm (hzoff i.1)))),
                 fun h i => le_of_lt ((hsame i).1.mpr (lt_of_le_of_ne (h i) (Ne.symm (hT_off i))))⟩
        have hKeq : ∀ v, z ∈ S'.Ksharp hsimp' c v ↔ z - T • u ∈ S'.Ksharp hsimp' c v := fun v => by
          simp only [PolySys.Ksharp, Set.mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => le_of_lt ((hsame i).1.mp (lt_of_le_of_ne (h1 i hi) (Ne.symm (hzoff i.1)))), fun i hi => (hsame i).2.mp (h2 i hi)⟩,
                 fun ⟨h1, h2⟩ => ⟨fun i hi => le_of_lt ((hsame i).1.mpr (lt_of_le_of_ne (h1 i hi) (Ne.symm (hT_off i)))), fun i hi => (hsame i).2.mpr (h2 i hi)⟩⟩
        simp only [PolySys.Psi, hPeq, hKeq]
      · let mid (k : ℕ) : ℝ := if hk0 : k = 0 then 0 else if hkn : k < N then (ts ⟨k - 1, by omega⟩ + ts ⟨k, hkn⟩) / 2 else T
        have hmid_step : ∀ k (hk : k < N), S'.Psi hsimp' c (z - mid k • u) = S'.Psi hsimp' c (z - mid (k + 1) • u) := by
          intro k hk
          have hlt1 : mid k < ts ⟨k, hk⟩ := by
            by_cases hk0 : k = 0
            · subst hk0; simp only [mid, ↓reduceDIte]; exact (hts_bounds ⟨0, hk⟩).1
            · simp only [mid, hk0, hk, ↓reduceDIte]
              linarith [ts.strictMono (show (⟨k - 1, by omega⟩ : Fin N) < ⟨k, hk⟩ by change k - 1 < k; omega)]
          have hlt2 : ts ⟨k, hk⟩ < mid (k + 1) := by
            by_cases hkn : k + 1 < N
            · simp only [mid, Nat.succ_ne_zero, hkn, ↓reduceDIte, Nat.add_sub_cancel]
              linarith [ts.strictMono (show (⟨k, hk⟩ : Fin N) < ⟨k + 1, hkn⟩ by change k < k + 1; omega)]
            · simp only [mid, Nat.succ_ne_zero, hkn, ↓reduceDIte]; exact (hts_bounds ⟨k, hk⟩).2
          have hmid_ge0 : 0 ≤ mid k := by
            by_cases hk0 : k = 0
            · subst hk0; simp [mid]
            · simp only [mid, hk0, hk, ↓reduceDIte]; linarith [(hts_bounds ⟨k - 1, by omega⟩).1, (hts_bounds ⟨k, hk⟩).1]
          rcases mem_image.mp (mem_filter.mp (cs.orderEmbOfFin_mem rfl ⟨k, hk⟩)).1 with ⟨i0, _, hi0_eq⟩
          have hno_other : ∀ (i : I') (t : ℝ), i ≠ i0 → mid k ≤ t → t ≤ mid (k + 1) →
              vdot (S'.a i) z - S'.b i - vdot (S'.a i) u * t ≠ 0 := by
            intro i t hne h1 h2 heq
            have hteq : t = tcross i := by dsimp only [tcross]; field_simp [hu_a i]; linarith
            have ht_ne0 : t ≠ 0 := fun h0 => by subst h0; simp only [mul_zero, sub_zero] at heq; exact hzoff i.1 (by linarith)
            have hmem : tcross i ∈ cs := mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),
              by rw [← hteq]; exact lt_of_le_of_ne (le_trans hmid_ge0 h1) ht_ne0.symm, hT_gt_cross i⟩
            rcases (show tcross i ∈ Set.range ts by rw [range_orderEmbOfFin]; exact hmem) with ⟨r, hr⟩
            have hr_ne : r.val ≠ k := fun h => hne (htcross_inj (by rw [← hr, show r = ⟨k, hk⟩ from Fin.ext h, hi0_eq]))
            rcases lt_or_gt_of_ne hr_ne with hlt | hgt
            · have hk0 : k ≠ 0 := by omega
              have := ts.monotone (show r ≤ ⟨k - 1, by omega⟩ by change r.val ≤ k - 1; omega)
              have hlt' := ts.strictMono (show (⟨k - 1, by omega⟩ : Fin N) < ⟨k, hk⟩ by change k - 1 < k; omega)
              have : ts ⟨k - 1, by omega⟩ < mid k := by simp only [mid, hk0, hk, ↓reduceDIte]; linarith
              linarith
            · have hkn : k + 1 < N := by omega
              have := ts.monotone (show (⟨k + 1, hkn⟩ : Fin N) ≤ r by change k + 1 ≤ r.val; omega)
              have hlt' := ts.strictMono (show (⟨k, hk⟩ : Fin N) < ⟨k + 1, hkn⟩ by change k < k + 1; omega)
              have : mid (k + 1) < ts ⟨k + 1, hkn⟩ := by simp only [mid, Nat.succ_ne_zero, hkn, ↓reduceDIte, Nat.add_sub_cancel]; linarith
              linarith
          let xL := z - mid k • u; let xR := z - mid (k + 1) • u; let xS := z - ts ⟨k, hk⟩ • u
          have hi0_ts : tcross i0 = ts ⟨k, hk⟩ := hi0_eq
          have hxS_eq : vdot (S'.a i0) xS = S'.b i0 := by
            simp only [xS, vdot_sub_right, vdot_smul_right, ← hi0_ts, tcross]; field_simp [hu_a i0]; ring
          have hsame_LR : ∀ i : I', i ≠ i0 →
              (S'.b i < vdot (S'.a i) xL ↔ S'.b i < vdot (S'.a i) xS) ∧ (vdot (S'.a i) xL < S'.b i ↔ vdot (S'.a i) xS < S'.b i) ∧
              (S'.b i < vdot (S'.a i) xR ↔ S'.b i < vdot (S'.a i) xS) ∧ (vdot (S'.a i) xR < S'.b i ↔ vdot (S'.a i) xS < S'.b i) := fun i hi => by
            have h1 := affine_same_sign (hu_a i) (le_of_lt hlt1) (fun t a b => hno_other i t hi a (le_trans b (le_of_lt hlt2)))
            have h2 := affine_same_sign (hu_a i) (le_of_lt hlt2) (fun t a b => hno_other i t hi (le_trans (le_of_lt hlt1) a) b)
            exact ⟨h1.1, h1.2, h2.1.symm, h2.2.symm⟩
          have hxS_off : ∀ i : I', i ≠ i0 → vdot (S'.a i) xS ≠ S'.b i := fun i hi heq =>
            hno_other i (ts ⟨k, hk⟩) hi (le_of_lt hlt1) (le_of_lt hlt2) (by simp only [xS, vdot_sub_right, vdot_smul_right] at heq; linarith)
          have hdiffL : vdot (S'.a i0) xL - S'.b i0 = (ts ⟨k, hk⟩ - mid k) * vdot (S'.a i0) u := by
            simp only [xL, vdot_sub_right, vdot_smul_right, ← hi0_ts, tcross]; field_simp [hu_a i0]; ring
          have hdiffR : vdot (S'.a i0) xR - S'.b i0 = (ts ⟨k, hk⟩ - mid (k + 1)) * vdot (S'.a i0) u := by
            simp only [xR, vdot_sub_right, vdot_smul_right, ← hi0_ts, tcross]; field_simp [hu_a i0]; ring
          rcases lt_or_gt_of_ne (hu_a i0) with hneg | hpos
          · exact (lawrence_zero_jump ih S' c ⟨B, hB⟩ hsimp' hgen' i0 (ha_ne0 i0) xR xL xS hxS_eq
              (by nlinarith) (by nlinarith) hxS_off
              (fun i hi => ⟨(hsame_LR i hi).2.2.1, (hsame_LR i hi).2.2.2, (hsame_LR i hi).1, (hsame_LR i hi).2.1⟩)).symm
          · exact lawrence_zero_jump ih S' c ⟨B, hB⟩ hsimp' hgen' i0 (ha_ne0 i0) xL xR xS hxS_eq
              (by nlinarith) (by nlinarith) hxS_off hsame_LR
        have hall_eq : ∀ k ≤ N, S'.Psi hsimp' c (z - mid 0 • u) = S'.Psi hsimp' c (z - mid k • u) := fun k => by
          induction k with | zero => intro _; rfl | succ k ihk => intro hk; rw [ihk (by omega), hmid_step k (by omega)]
        simpa [mid, hN0] using hall_eq N (le_refl N)
    · have hvs : S.vertSet hsimp = ∅ := by
        ext v; rw [S.mem_vertSet hsimp]; simp only [notMem_empty, iff_false]; exact fun hv => hne ⟨v, hv.1⟩
      simp [PolySys.Psi, hvs, show z ∉ S.P from fun h => hne ⟨z, h⟩]

lemma lawrence_indicator {I : Type} [Fintype I]
    (S : PolySys d I) (c : Fin d → ℝ) (hbdd : S.IsBounded) (hsimp : S.IsSimple) (hgen : S.IsGeneric hsimp c)
    (z : Fin d → ℝ) (hzoff : ∀ i : I, vdot (S.a i) z ≠ S.b i) :
    (if z ∈ S.P then (1 : ℤ) else 0) =
      ∑ v ∈ S.vertSet hsimp, (-1 : ℤ) ^ (S.Ineg hsimp c v).card * (if z ∈ S.Ksharp hsimp c v then 1 else 0) := by
  have h := lawrence_psi_zero d S c hbdd hsimp hgen z hzoff; simp only [PolySys.Psi] at h; omega

/-! ## Section 3.2: Balanced Ternary & Spanning-Tree Dual Basis -/

lemma zpow_three_pos (k : ℤ) : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos (by norm_num : (0 : ℝ) < 3) k

lemma zpow_three_neg_le_one_ninth (k : ℕ) : (3 : ℝ) ^ (-(k + 2 : ℤ)) ≤ (1 : ℝ) / 9 :=
  (zpow_le_zpow_right₀ (by norm_num) (by omega : -(k + 2 : ℤ) ≤ -(2 : ℤ))).trans (by norm_num)

lemma int_ge_sub_pow3_iff (w a : ℤ) (k : ℕ) :
    (w : ℝ) - (3 : ℝ) ^ (-(k + 2 : ℤ)) ≤ (a : ℝ) ↔ w ≤ a := by
  have hpos := zpow_three_pos (-(k + 2 : ℤ))
  have hlt1 : (3 : ℝ) ^ (-(k + 2 : ℤ)) < 1 := lt_of_le_of_lt (zpow_three_neg_le_one_ninth k) (by norm_num)
  constructor
  · intro h
    have : ((w - 1 : ℤ) : ℝ) < (a : ℝ) := by push_cast; linarith
    have : w - 1 < a := by exact_mod_cast this
    omega
  · intro h
    have : (w : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    linarith

lemma int_lt_sub_pow3_iff (w a : ℤ) (k : ℕ) :
    (a : ℝ) < (w : ℝ) - (3 : ℝ) ^ (-(k + 2 : ℤ)) ↔ a ≤ w - 1 := by
  have hpos := zpow_three_pos (-(k + 2 : ℤ))
  have hlt1 : (3 : ℝ) ^ (-(k + 2 : ℤ)) < 1 := lt_of_le_of_lt (zpow_three_neg_le_one_ninth k) (by norm_num)
  constructor
  · intro h
    have : a < w := by exact_mod_cast (by linarith : (a : ℝ) < (w : ℝ))
    omega
  · intro h
    have : (a : ℝ) ≤ ((w - 1 : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

lemma geom_three_inv_eq (n : ℕ) :
    ∑ k ∈ range n, (3 : ℝ) ^ (-(k + 2 : ℤ)) = (1 : ℝ) / 6 - ((1 : ℝ) / 6) * (3 : ℝ) ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 : (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (3 : ℝ) ^ (-(n : ℤ)) / 3 := by
      rw [show (-((n + 1 : ℕ) : ℤ)) = -(n : ℤ) + (-1) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; norm_num; ring
    have h2 : (3 : ℝ) ^ (-(n + 2 : ℤ)) = (3 : ℝ) ^ (-(n : ℤ)) / 9 := by
      rw [show (-(n + 2 : ℤ)) = -(n : ℤ) + (-2) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; norm_num; ring
    rw [h1, h2]; ring

lemma balanced_ternary_inv_lt {M : ℕ} (s : Fin M → ℤ) (hs : ∀ k, s k = -1 ∨ s k = 0 ∨ s k = 1) :
    |∑ k : Fin M, (s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ))| < (1 : ℝ) / 6 := by
  calc |∑ k : Fin M, (s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ))|
      ≤ ∑ k : Fin M, |(s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin M, (3 : ℝ) ^ (-(k.val + 2 : ℤ)) := sum_le_sum fun k _ => by
        rw [abs_mul, abs_of_pos (zpow_three_pos _)]
        have : |(s k : ℝ)| ≤ 1 := by rcases hs k with h | h | h <;> simp [h]
        nlinarith [zpow_three_pos (-(k.val + 2 : ℤ))]
    _ = ∑ k ∈ range M, (3 : ℝ) ^ (-(k + 2 : ℤ)) := Fin.sum_univ_eq_sum_range (fun k => (3 : ℝ) ^ (-(k + 2 : ℤ))) M
    _ < (1 : ℝ) / 6 := by rw [geom_three_inv_eq]; linarith [zpow_three_pos (-(M : ℤ))]

lemma balanced_ternary_inv_ne_zero {M : ℕ} (s : Fin M → ℤ)
    (hs : ∀ k, s k = -1 ∨ s k = 0 ∨ s k = 1) (hne : ∃ k, s k ≠ 0) :
    ∑ k : Fin M, (s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ)) ≠ 0 := by
  let nz := univ.filter (fun k : Fin M => s k ≠ 0)
  have hnz : nz.Nonempty := let ⟨k, hk⟩ := hne; ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  let k0 := nz.min' hnz
  have hk0_ne : s k0 ≠ 0 := (mem_filter.mp (min'_mem nz hnz)).2
  have hk0_min : ∀ k : Fin M, k.val < k0.val → s k = 0 := fun k hlt => by
    by_contra h; exact absurd (min'_le nz k (mem_filter.mpr ⟨mem_univ _, h⟩)) (not_le_of_gt hlt)
  have hsplit : ∑ k : Fin M, (s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ)) =
      (s k0 : ℝ) * (3 : ℝ) ^ (-(k0.val + 2 : ℤ)) +
      ∑ k ∈ univ.filter (fun k : Fin M => k0.val < k.val), (s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ)) := by
    rw [← add_sum_erase _ _ (mem_univ k0)]; congr 1
    refine (sum_subset (fun k hk => mem_erase.mpr ⟨fun heq => by subst heq; exact lt_irrefl _ (mem_filter.mp hk).2, mem_univ _⟩) ?_).symm
    intro k hk hnot
    have hlt_k : k.val < k0.val := lt_of_le_of_ne (by by_contra h; push Not at h; exact hnot (mem_filter.mpr ⟨mem_univ _, h⟩))
      (fun h => (mem_erase.mp hk).1 (Fin.ext h))
    simp [hk0_min k hlt_k]
  have htail : |∑ k ∈ univ.filter (fun k : Fin M => k0.val < k.val), (s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ))| <
      (3 : ℝ) ^ (-(k0.val + 2 : ℤ)) := by
    calc |∑ k ∈ univ.filter (fun k : Fin M => k0.val < k.val), (s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ))|
        ≤ ∑ k ∈ univ.filter (fun k : Fin M => k0.val < k.val), |(s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ univ.filter (fun k : Fin M => k0.val < k.val), (3 : ℝ) ^ (-(k.val + 2 : ℤ)) := sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_pos (zpow_three_pos _)]
          have : |(s k : ℝ)| ≤ 1 := by rcases hs k with h | h | h <;> simp [h]
          nlinarith [zpow_three_pos (-(k.val + 2 : ℤ))]
      _ ≤ ∑ k ∈ Ico (k0.val + 1) M, (3 : ℝ) ^ (-(k + 2 : ℤ)) := by
          rw [← sum_image (f := fun n : ℕ => (3 : ℝ) ^ (-(n + 2 : ℤ))) (g := Fin.val) (fun _ _ _ _ h => Fin.ext h)]
          exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun k hk => mem_Ico.mpr ⟨by have := (mem_filter.mp hk).2; omega, k.isLt⟩)
            (fun _ _ _ => le_of_lt (zpow_three_pos _))
      _ < (3 : ℝ) ^ (-(k0.val + 2 : ℤ)) := by
          have hdisj : Disjoint (range (k0.val + 1)) (Ico (k0.val + 1) M) :=
            disjoint_left.mpr fun n h1 h2 => by rw [mem_range] at h1; rw [mem_Ico] at h2; omega
          have hun : range (k0.val + 1) ∪ Ico (k0.val + 1) M = range M := by
            ext n; simp only [mem_union, mem_range, mem_Ico]; have := k0.isLt; omega
          have hsub : ∑ k ∈ Ico (k0.val + 1) M, (3 : ℝ) ^ (-(k + 2 : ℤ)) =
              (∑ k ∈ range M, (3 : ℝ) ^ (-(k + 2 : ℤ))) - ∑ k ∈ range (k0.val + 1), (3 : ℝ) ^ (-(k + 2 : ℤ)) := by
            have := sum_union hdisj (f := fun k : ℕ => (3 : ℝ) ^ (-(k + 2 : ℤ))); rw [hun] at this; linarith
          rw [hsub, geom_three_inv_eq M, geom_three_inv_eq (k0.val + 1),
              show (3 : ℝ) ^ (-((k0.val + 1 : ℕ) : ℤ)) = 3 * (3 : ℝ) ^ (-(k0.val + 2 : ℤ)) by
                rw [show (-(k0.val + 2 : ℤ)) = -((k0.val + 1 : ℕ) : ℤ) + (-1) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]; norm_num; ring]
          linarith [zpow_three_pos (-(M : ℤ)), zpow_three_pos (-(k0.val + 2 : ℤ))]
  have hlead : |(s k0 : ℝ) * (3 : ℝ) ^ (-(k0.val + 2 : ℤ))| = (3 : ℝ) ^ (-(k0.val + 2 : ℤ)) := by
    rw [abs_mul, abs_of_pos (zpow_three_pos _)]; rcases hs k0 with h | h | h <;> [simp [h]; exact absurd h hk0_ne; simp [h]]
  rw [hsplit]; intro hzero
  have := congrArg abs (show (s k0 : ℝ) * (3 : ℝ) ^ (-(k0.val + 2 : ℤ)) = -∑ k ∈ univ.filter (fun k : Fin M => k0.val < k.val),
      (s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ)) by linarith)
  rw [hlead, abs_neg] at this; linarith

lemma balanced_ternary_inv_not_int {M : ℕ} (s : Fin M → ℤ)
    (hs : ∀ k, s k = -1 ∨ s k = 0 ∨ s k = 1) (hne : ∃ k, s k ≠ 0) (z : ℤ) :
    ∑ k : Fin M, (s k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ)) ≠ (z : ℝ) := fun heq => by
  have hlt := balanced_ternary_inv_lt s hs; have hne0 := balanced_ternary_inv_ne_zero s hs hne
  rw [heq] at hlt hne0
  have hge1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs (fun h => hne0 (by simp [h]))
  linarith

lemma balanced_ternary_nat_bound (n : ℕ) (s : Fin n → ℤ) (hs : ∀ k, s k = -1 ∨ s k = 0 ∨ s k = 1) :
    2 * |∑ k : Fin n, s k * (3 : ℤ) ^ k.val| ≤ (3 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hsub := ih (fun k => s k.castSucc) (fun k => hs k.castSucc)
    have hlast : |s (Fin.last n)| ≤ 1 := by rcases hs (Fin.last n) with h | h | h <;> simp [h]
    have h3 : (0 : ℤ) ≤ (3 : ℤ) ^ n := by positivity
    have htri := abs_add_le (∑ k : Fin n, s k.castSucc * (3 : ℤ) ^ k.val) (s (Fin.last n) * (3 : ℤ) ^ n)
    have hlast' : |s (Fin.last n) * (3 : ℤ) ^ n| ≤ (3 : ℤ) ^ n := by rw [abs_mul, abs_of_nonneg h3]; nlinarith
    have : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by ring
    simp only [Fin.val_castSucc, Fin.val_last] at htri ⊢; linarith

lemma balanced_ternary_nat_ne_zero {n : ℕ} (s : Fin n → ℤ)
    (hs : ∀ k, s k = -1 ∨ s k = 0 ∨ s k = 1) (hne : ∃ k, s k ≠ 0) :
    ∑ k : Fin n, s k * (3 : ℤ) ^ k.val ≠ 0 := by
  let nz := univ.filter (fun k : Fin n => s k ≠ 0)
  have hnz : nz.Nonempty := let ⟨k, hk⟩ := hne; ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  let k0 := nz.max' hnz
  have hk0_ne : s k0 ≠ 0 := (mem_filter.mp (max'_mem nz hnz)).2
  have hk0_max : ∀ k : Fin n, k0.val < k.val → s k = 0 := fun k hgt => by
    by_contra h; exact absurd (le_max' nz k (mem_filter.mpr ⟨mem_univ _, h⟩)) (not_le_of_gt hgt)
  have hsplit : ∑ k : Fin n, s k * (3 : ℤ) ^ k.val =
      s k0 * (3 : ℤ) ^ k0.val + ∑ k : Fin k0.val, s ⟨k.val, lt_trans k.isLt k0.isLt⟩ * (3 : ℤ) ^ k.val := by
    rw [← add_sum_erase _ _ (mem_univ k0)]; congr 1
    rw [show ∑ k ∈ univ.erase k0, s k * (3 : ℤ) ^ k.val = ∑ k ∈ univ.filter (fun k : Fin n => k.val < k0.val), s k * (3 : ℤ) ^ k.val from
      (sum_subset (fun k hk => mem_erase.mpr ⟨fun heq => by subst heq; exact lt_irrefl _ (mem_filter.mp hk).2, mem_univ _⟩)
        fun k hk hnot => by simp [hk0_max k (lt_of_le_of_ne (by by_contra h; push Not at h; exact hnot (mem_filter.mpr ⟨mem_univ _, h⟩))
          (fun h => (mem_erase.mp hk).1 (Fin.ext h.symm)))]).symm]
    exact (sum_bij (fun (k : Fin k0.val) _ => (⟨k.val, lt_trans k.isLt k0.isLt⟩ : Fin n))
      (fun k _ => mem_filter.mpr ⟨mem_univ _, k.isLt⟩) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk => ⟨⟨k.val, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)).symm
  have htail := balanced_ternary_nat_bound k0.val (fun k => s ⟨k.val, lt_trans k.isLt k0.isLt⟩) (fun _ => hs _)
  have hlead : |s k0 * (3 : ℤ) ^ k0.val| = (3 : ℤ) ^ k0.val := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ k0.val)]
    rcases hs k0 with h | h | h <;> [simp [h]; exact absurd h hk0_ne; simp [h]]
  rw [hsplit]; intro hzero
  have := congrArg abs (show s k0 * (3 : ℤ) ^ k0.val = -(∑ k : Fin k0.val, s ⟨k.val, lt_trans k.isLt k0.isLt⟩ * (3 : ℤ) ^ k.val) by linarith)
  rw [hlead, abs_neg] at this
  have : (0 : ℤ) < (3 : ℤ) ^ k0.val := by positivity
  linarith

def cVec (d : ℕ) : Fin d → ℤ := fun x => (3 : ℤ) ^ x.val

def lamVec (d : ℕ) : Fin d → ℤ := fun x => if x.val < d - 1 then (3 : ℤ) ^ x.val else 0

lemma cVec_dot_pos_of_last (hd : 1 ≤ d) (ρ : Fin d → ℤ)
    (hρ : ∀ x, ρ x = -1 ∨ ρ x = 0 ∨ ρ x = 1) (hlast : ρ ⟨d - 1, by omega⟩ = 1) :
    0 < ∑ x : Fin d, cVec d x * ρ x := by
  have hsplit : ∑ x : Fin d, cVec d x * ρ x =
      (3 : ℤ) ^ (d - 1) + ∑ x : Fin (d - 1), ρ ⟨x.val, by omega⟩ * (3 : ℤ) ^ x.val := by
    rw [sum_congr rfl fun x _ => show cVec d x * ρ x = ρ x * (3 : ℤ) ^ x.val by simp only [cVec, mul_comm],
        ← add_sum_erase _ _ (mem_univ (⟨d - 1, by omega⟩ : Fin d))]
    simp only [hlast, one_mul]; congr 1
    exact (sum_bij (fun (x : Fin (d - 1)) _ => (⟨x.val, by omega⟩ : Fin d))
      (fun x _ => mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, mem_univ _⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun x hx => ⟨⟨x.val, by have : x.val ≠ d - 1 := fun h => (mem_erase.mp hx).1 (Fin.ext h); omega⟩, mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  have hb := balanced_ternary_nat_bound (d - 1) (fun x => ρ ⟨x.val, by omega⟩) (fun _ => hρ _)
  have : (0 : ℤ) < (3 : ℤ) ^ (d - 1) := by positivity
  rw [hsplit]
  linarith [abs_le.mp (show |∑ x : Fin (d - 1), ρ ⟨x.val, by omega⟩ * (3 : ℤ) ^ x.val| ≤ (3 : ℤ) ^ (d - 1) - 1 by linarith)]

lemma cVec_dot_neg_of_last (hd : 1 ≤ d) (ρ : Fin d → ℤ)
    (hρ : ∀ x, ρ x = -1 ∨ ρ x = 0 ∨ ρ x = 1) (hlast : ρ ⟨d - 1, by omega⟩ = -1) :
    ∑ x : Fin d, cVec d x * ρ x < 0 := by
  have h := cVec_dot_pos_of_last hd (fun x => -ρ x) (fun x => by rcases hρ x with h | h | h <;> simp [h]) (by simp [hlast])
  simp only [mul_neg, sum_neg_distrib] at h; linarith

lemma cVec_dot_eq_lam_of_last_zero (hd : 1 ≤ d) (ρ : Fin d → ℤ)
    (hlast : ρ ⟨d - 1, by omega⟩ = 0) : ∑ x : Fin d, cVec d x * ρ x = ∑ x : Fin d, lamVec d x * ρ x :=
  sum_congr rfl fun x _ => by
    by_cases hlt : x.val < d - 1
    · simp [cVec, lamVec, hlt]
    · rw [show x = ⟨d - 1, by omega⟩ from Fin.ext (by change x.val = d - 1; omega)]; simp [lamVec, hlast]

/-! ### Directed & Undirected Walks, Acyclicity (`NoCycle`), Dual Basis `rhoTree`, and Simple Paths -/

inductive DReach {n M : ℕ} (src dst : Fin M → Fin n) : Fin n → Fin n → Prop
  | refl (u : Fin n) : DReach src dst u u
  | step {u v w : Fin n} (e : Fin M) (hs : src e = u) (hd : dst e = v) :
      DReach src dst v w → DReach src dst u w

lemma DReach.bound {n M : ℕ} {src dst : Fin M → Fin n} (wt : Fin M → ℤ)
    {u v : Fin n} (hr : DReach src dst u v) :
    ∃ L : ℤ, ∀ z : Fin n → ℝ, (∀ e : Fin M, (wt e : ℝ) - 1 ≤ z (dst e) - z (src e)) → (L : ℝ) ≤ z v - z u := by
  induction hr with
  | refl _ => exact ⟨0, fun _ _ => by simp⟩
  | step e hs hd _ ih =>
    rcases ih with ⟨L, hL⟩
    exact ⟨wt e - 1 + L, fun z hz => by have h1 := hz e; rw [hs, hd] at h1; have := hL z hz; push_cast; linarith⟩

def zExt {R : Type*} [Zero R] (z : Fin d → R) (u : Fin (d + 1)) : R :=
  if h : u.val = 0 then 0 else z ⟨u.val - 1, by omega⟩

lemma zExt_zero {R : Type*} [Zero R] (z : Fin d → R) : zExt z 0 = 0 := by simp [zExt]

lemma zExt_succ {R : Type*} [Zero R] (z : Fin d → R) (x : Fin d) : zExt z x.succ = z x := by simp [zExt]

lemma sum_ite_eq_zExt {R : Type*} [CommRing R] (z : Fin d → R) (u : Fin (d + 1)) :
    ∑ x : Fin d, (if u = x.succ then (1 : R) else 0) * z x = zExt z u := by
  by_cases hu : u.val = 0
  · obtain rfl : u = 0 := Fin.ext hu; rw [zExt_zero]
    exact sum_eq_zero fun x _ => by simp [(Fin.succ_ne_zero x).symm]
  · let x0 : Fin d := ⟨u.val - 1, by omega⟩
    rw [show u = x0.succ from Fin.ext (by simp [x0]; omega), zExt_succ, sum_eq_single x0]
    · simp
    · intro x _ hne; simp [show x0.succ ≠ x.succ from fun h => hne (Fin.succ_injective _ h).symm]
    · intro h; exact absurd (mem_univ x0) h

def edgeVecZ {d M : ℕ} (src dst : Fin M → Fin (d + 1)) (k : Fin M) : Fin d → ℤ :=
  fun x => (if dst k = x.succ then 1 else 0) - (if src k = x.succ then 1 else 0)

def edgeVecR {d M : ℕ} (src dst : Fin M → Fin (d + 1)) (k : Fin M) : Fin d → ℝ :=
  fun x => (edgeVecZ src dst k x : ℝ)

lemma sum_edgeVecZ_mul {d M : ℕ} (src dst : Fin M → Fin (d + 1)) (k : Fin M) (z : Fin d → ℤ) :
    ∑ x : Fin d, edgeVecZ src dst k x * z x = zExt z (dst k) - zExt z (src k) := by
  unfold edgeVecZ; simp only [sub_mul, sum_sub_distrib, sum_ite_eq_zExt]

lemma vdot_edgeVecR {d M : ℕ} (src dst : Fin M → Fin (d + 1)) (k : Fin M) (z : Fin d → ℝ) :
    vdot (edgeVecR src dst k) z = zExt z (dst k) - zExt z (src k) := by
  unfold vdot edgeVecR edgeVecZ
  simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul, sum_sub_distrib, sum_ite_eq_zExt]

lemma vdot_edgeVecR_intCast {d M : ℕ} (src dst : Fin M → Fin (d + 1)) (k : Fin M) (z : Fin d → ℤ) :
    vdot (edgeVecR src dst k) (fun x => (z x : ℝ)) = ((∑ x : Fin d, edgeVecZ src dst k x * z x : ℤ) : ℝ) :=
  vdot_intCast _ _

def IsUWalk {n M : ℕ} (src dst : Fin M → Fin n) (S : Finset (Fin M)) :
    Fin n → Fin n → List (Fin M × Bool) → Prop
  | u, v, [] => u = v
  | u, v, (k, true) :: rest => k ∈ S ∧ src k = u ∧ IsUWalk src dst S (dst k) v rest
  | u, v, (k, false) :: rest => k ∈ S ∧ dst k = u ∧ IsUWalk src dst S (src k) v rest

lemma IsUWalk.append {n M : ℕ} {src dst : Fin M → Fin n} {S : Finset (Fin M)}
    {u v w0 : Fin n} {p q : List (Fin M × Bool)}
    (hp : IsUWalk src dst S u v p) (hq : IsUWalk src dst S v w0 q) :
    IsUWalk src dst S u w0 (p ++ q) := by
  induction p generalizing u with
  | nil => subst hp; exact hq
  | cons hd tl ih => rcases hd with ⟨k, b⟩; cases b <;> exact ⟨hp.1, hp.2.1, ih hp.2.2⟩

lemma IsUWalk.split_append {n M : ℕ} {src dst : Fin M → Fin n} {S : Finset (Fin M)}
    {u w0 : Fin n} {p q : List (Fin M × Bool)} (hpq : IsUWalk src dst S u w0 (p ++ q)) :
    ∃ v, IsUWalk src dst S u v p ∧ IsUWalk src dst S v w0 q := by
  induction p generalizing u with
  | nil => exact ⟨u, rfl, hpq⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, b⟩; cases b <;>
      · rcases ih hpq.2.2 with ⟨v, hp, hq⟩; exact ⟨v, ⟨hpq.1, hpq.2.1, hp⟩, hq⟩

lemma IsUWalk.reverse {n M : ℕ} {src dst : Fin M → Fin n} {S : Finset (Fin M)}
    {u v : Fin n} {w : List (Fin M × Bool)} (hw : IsUWalk src dst S u v w) :
    IsUWalk src dst S v u (w.reverse.map fun p => (p.1, !p.2)) := by
  induction w generalizing u with
  | nil => exact hw.symm
  | cons hd tl ih =>
    rcases hd with ⟨k, b⟩; cases b <;>
      · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, Bool.not_false, Bool.not_true]
        exact (ih hw.2.2).append ⟨hw.1, rfl, hw.2.1⟩

lemma IsUWalk.mem_S {n M : ℕ} {src dst : Fin M → Fin n} {S : Finset (Fin M)}
    {u v : Fin n} {w : List (Fin M × Bool)} (hw : IsUWalk src dst S u v w) : ∀ p ∈ w, p.1 ∈ S := by
  induction w generalizing u with
  | nil => intro p hp; simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨k, b⟩; intro p hp
    rcases List.mem_cons.mp hp with rfl | htl <;> cases b <;> [exact hw.1; exact hw.1; exact ih hw.2.2 p htl; exact ih hw.2.2 p htl]

lemma IsUWalk.erase_of_not_mem {n M : ℕ} {src dst : Fin M → Fin n} {S : Finset (Fin M)}
    {u v : Fin n} {w : List (Fin M × Bool)} (hw : IsUWalk src dst S u v w)
    {k : Fin M} (hk : k ∉ w.map Prod.fst) : IsUWalk src dst (S.erase k) u v w := by
  induction w generalizing u with
  | nil => exact hw
  | cons hd tl ih =>
    rcases hd with ⟨e, b⟩; simp only [List.map_cons, List.mem_cons, not_or] at hk
    cases b <;> exact ⟨mem_erase.mpr ⟨Ne.symm hk.1, hw.1⟩, hw.2.1, ih hw.2.2 hk.2⟩

lemma IsUWalk.telescope {d M : ℕ} {src dst : Fin M → Fin (d + 1)} {S : Finset (Fin M)}
    {u v : Fin (d + 1)} {w : List (Fin M × Bool)} (hw : IsUWalk src dst S u v w) (z : Fin d → ℝ) :
    (w.map fun p => (if p.2 then (1 : ℝ) else -1) * vdot (edgeVecR src dst p.1) z).sum = zExt z v - zExt z u := by
  induction w generalizing u with
  | nil => subst hw; simp
  | cons hd tl ih =>
    rcases hd with ⟨k, b⟩; cases b <;>
      · rw [List.map_cons, List.sum_cons, ih hw.2.2]; simp only [Bool.false_eq_true, ↓reduceIte, vdot_edgeVecR, hw.2.1]; ring

def UReach {n M : ℕ} (src dst : Fin M → Fin n) (S : Finset (Fin M)) (u v : Fin n) : Prop :=
  ∃ w, IsUWalk src dst S u v w

lemma UReach.refl {n M : ℕ} (src dst : Fin M → Fin n) (S : Finset (Fin M)) (u : Fin n) :
    UReach src dst S u u := ⟨[], rfl⟩

lemma UReach.symm {n M : ℕ} {src dst : Fin M → Fin n} {S : Finset (Fin M)} {u v : Fin n}
    (h : UReach src dst S u v) : UReach src dst S v u := let ⟨_, hw⟩ := h; ⟨_, hw.reverse⟩

lemma UReach.trans {n M : ℕ} {src dst : Fin M → Fin n} {S : Finset (Fin M)} {u v w0 : Fin n}
    (h1 : UReach src dst S u v) (h2 : UReach src dst S v w0) : UReach src dst S u w0 :=
  let ⟨p, hp⟩ := h1; let ⟨q, hq⟩ := h2; ⟨p ++ q, hp.append hq⟩

lemma UReach.edge {n M : ℕ} {src dst : Fin M → Fin n} {S : Finset (Fin M)} {k : Fin M}
    (hk : k ∈ S) : UReach src dst S (src k) (dst k) := ⟨[(k, true)], hk, rfl, rfl⟩

lemma exists_nodup_uwalk {n M : ℕ} {src dst : Fin M → Fin n} {S : Finset (Fin M)} {u v : Fin n}
    (hr : UReach src dst S u v) : ∃ w, IsUWalk src dst S u v w ∧ (w.map Prod.fst).Nodup := by
  have hex : ∃ len : ℕ, ∃ w, w.length = len ∧ IsUWalk src dst S u v w := let ⟨w, hw⟩ := hr; ⟨w.length, w, rfl, hw⟩
  rcases Nat.find_spec hex with ⟨w, hlen, hw⟩
  refine ⟨w, hw, ?_⟩; by_contra hnot
  have haux : ∀ l : List (Fin M × Bool), ¬ (l.map Prod.fst).Nodup →
      ∃ k b1 b2 p q r, l = p ++ (k, b1) :: (q ++ (k, b2) :: r) := fun l => by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      intro hnd; rw [List.map_cons, List.nodup_cons] at hnd
      by_cases hmem : hd.1 ∈ tl.map Prod.fst
      · rcases List.mem_map.mp hmem with ⟨⟨k2, b2⟩, hmem2, heq⟩; dsimp at heq; subst heq
        rcases List.append_of_mem hmem2 with ⟨q, r, htl⟩; exact ⟨hd.1, hd.2, b2, [], q, r, by simp [htl]⟩
      · rcases ih (fun h => hnd ⟨hmem, h⟩) with ⟨k, b1, b2, p, q, r, htl⟩
        exact ⟨k, b1, b2, hd :: p, q, r, by simp [htl]⟩
  rcases haux w hnot with ⟨k, b1, b2, p, q, r, hw_eq⟩
  rw [hw_eq] at hw; rcases hw.split_append with ⟨v1, hp, hrest⟩
  cases b1 <;> rcases hrest.2.2.split_append with ⟨v2, _, htail⟩ <;> cases b2
  · exact Nat.find_min hex (by rw [← hlen, hw_eq]; simp) ⟨p ++ (k, false) :: r, rfl, hp.append ⟨htail.1, hrest.2.1, htail.2.2⟩⟩
  · exact Nat.find_min hex (by rw [← hlen, hw_eq]; simp; omega) ⟨p ++ r, rfl, hp.append (hrest.2.1 ▸ htail.2.2)⟩
  · exact Nat.find_min hex (by rw [← hlen, hw_eq]; simp; omega) ⟨p ++ r, rfl, hp.append (hrest.2.1 ▸ htail.2.2)⟩
  · exact Nat.find_min hex (by rw [← hlen, hw_eq]; simp) ⟨p ++ (k, true) :: r, rfl, hp.append ⟨htail.1, hrest.2.1, htail.2.2⟩⟩

def NoCycle {n M : ℕ} (src dst : Fin M → Fin n) (S : Finset (Fin M)) : Prop :=
  ∀ k ∈ S, ¬ UReach src dst (S.erase k) (src k) (dst k)

lemma exists_cycle_coeffs_of_not_noCycle {d M : ℕ} {src dst : Fin M → Fin (d + 1)} {S : Finset (Fin M)}
    (hnot : ¬ NoCycle src dst S) :
    ∃ α : Fin M → ℤ, (∀ k, α k = -1 ∨ α k = 0 ∨ α k = 1) ∧ (∀ k, k ∉ S → α k = 0) ∧
      (∃ k ∈ S, α k ≠ 0) ∧ (∀ z : Fin d → ℝ, ∑ k : Fin M, (α k : ℝ) * vdot (edgeVecR src dst k) z = 0) := by
  unfold NoCycle at hnot; push Not at hnot; rcases hnot with ⟨k0, hk0S, hr⟩
  rcases exists_nodup_uwalk hr with ⟨w, hw, hnd⟩
  have hk0_not : k0 ∉ w.map Prod.fst := fun hm => by
    rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
    exact (mem_erase.mp (hpeq ▸ hw.mem_S p hp)).1 rfl
  let α : Fin M → ℤ := fun k => if k = k0 then -1 else if (k, true) ∈ w then 1 else if (k, false) ∈ w then -1 else 0
  refine ⟨α, fun k => by dsimp only [α]; split_ifs <;> simp, fun k hk => by
      simp [α, show k ≠ k0 from fun h => hk (h ▸ hk0S),
        show (k, true) ∉ w from fun hm => hk (mem_of_mem_erase (hw.mem_S _ hm)),
        show (k, false) ∉ w from fun hm => hk (mem_of_mem_erase (hw.mem_S _ hm))],
    ⟨k0, hk0S, by simp [α]⟩, fun z => ?_⟩
  have hno_both : ∀ k, (k, true) ∈ w → (k, false) ∉ w := fun k h1 h2 => by
    have : ∀ l : List (Fin M × Bool), (l.map Prod.fst).Nodup → (k, true) ∈ l → (k, false) ∈ l → False := fun l => by
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.map_cons, List.nodup_cons]; rintro ⟨hnotm, hnd'⟩ h1' h2'
        rcases List.mem_cons.mp h1' with rfl | h1t
        · rcases List.mem_cons.mp h2' with h | h2t
          · cases h
          · exact hnotm (List.mem_map.mpr ⟨(k, false), h2t, rfl⟩)
        · rcases List.mem_cons.mp h2' with rfl | h2t
          · exact hnotm (List.mem_map.mpr ⟨(k, true), h1t, rfl⟩)
          · exact ih hnd' h1t h2t
    exact this w hnd h1 h2
  have hlist : ∀ l : List (Fin M × Bool), (l.map Prod.fst).Nodup → (∀ p ∈ l, p.1 ≠ k0) →
      (∀ p ∈ l, (p.1, true) ∈ w ↔ p.2 = true) → (∀ p ∈ l, (p.1, false) ∈ w ↔ p.2 = false) →
      ∑ k ∈ (l.map Prod.fst).toFinset, (α k : ℝ) * vdot (edgeVecR src dst k) z =
        (l.map fun p => (if p.2 then (1 : ℝ) else -1) * vdot (edgeVecR src dst p.1) z).sum := fun l => by
    induction l with
    | nil => simp
    | cons hd tl ih =>
      intro hnd_l hne_l ht_l hf_l
      rw [List.map_cons, List.nodup_cons] at hnd_l
      rw [List.map_cons, List.toFinset_cons, sum_insert (by rw [List.mem_toFinset]; exact hnd_l.1), List.map_cons, List.sum_cons]
      congr 1
      · have hne0 := hne_l hd (List.mem_cons_self ..); have ht0 := ht_l hd (List.mem_cons_self ..); have hf0 := hf_l hd (List.mem_cons_self ..)
        rcases hd with ⟨e, b⟩; cases b <;> simp only [α, hne0, ↓reduceIte, ht0, hf0, Bool.false_eq_true, Int.cast_neg, Int.cast_one]
      · exact ih hnd_l.2 (fun p hp => hne_l p (List.mem_cons_of_mem _ hp))
          (fun p hp => ht_l p (List.mem_cons_of_mem _ hp)) (fun p hp => hf_l p (List.mem_cons_of_mem _ hp))
  have hsum_w : ∑ k ∈ univ.erase k0, (α k : ℝ) * vdot (edgeVecR src dst k) z =
      (w.map fun p => (if p.2 then (1 : ℝ) else -1) * vdot (edgeVecR src dst p.1) z).sum := by
    rw [(sum_subset (fun k hk => mem_erase.mpr ⟨fun h => hk0_not (by rw [← h]; exact List.mem_toFinset.mp hk), mem_univ _⟩)
      fun k hk hnotm => by
        rw [List.mem_toFinset] at hnotm
        have h1 : (k, true) ∉ w := fun h => hnotm (List.mem_map.mpr ⟨(k, true), h, rfl⟩)
        have h2 : (k, false) ∉ w := fun h => hnotm (List.mem_map.mpr ⟨(k, false), h, rfl⟩)
        simp only [α, (mem_erase.mp hk).1, h1, h2, ↓reduceIte, Int.cast_zero, zero_mul]).symm]
    exact hlist w hnd (fun p hp h => hk0_not (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
      (fun ⟨e, b⟩ hp => ⟨fun h => by cases b; exact absurd hp (hno_both e h); rfl, fun h => by dsimp at h; subst h; exact hp⟩)
      (fun ⟨e, b⟩ hp => ⟨fun h => by cases b; rfl; exact absurd h (hno_both e hp), fun h => by dsimp at h; subst h; exact hp⟩)
  rw [← add_sum_erase _ _ (mem_univ k0), hsum_w, hw.telescope z]
  simp only [α, ↓reduceIte, Int.cast_neg, Int.cast_one, vdot_edgeVecR]; ring

def rhoTree {d M : ℕ} (src dst : Fin M → Fin (d + 1)) (S : Finset (Fin M)) (k : Fin M) : Fin d → ℤ :=
  fun x => if UReach src dst (S.erase k) (src k) 0 then if UReach src dst (S.erase k) (src k) x.succ then 0 else 1
           else if UReach src dst (S.erase k) (src k) x.succ then -1 else 0

lemma rhoTree_vals {d M : ℕ} (src dst : Fin M → Fin (d + 1)) (S : Finset (Fin M)) (k : Fin M) (x : Fin d) :
    rhoTree src dst S k x = -1 ∨ rhoTree src dst S k x = 0 ∨ rhoTree src dst S k x = 1 := by
  unfold rhoTree; split_ifs <;> simp

lemma zExt_rhoTree {d M : ℕ} (src dst : Fin M → Fin (d + 1)) (S : Finset (Fin M)) (k : Fin M) (u : Fin (d + 1)) :
    zExt (rhoTree src dst S k) u =
      if UReach src dst (S.erase k) (src k) 0 then if UReach src dst (S.erase k) (src k) u then 0 else 1
      else if UReach src dst (S.erase k) (src k) u then -1 else 0 := by
  by_cases hu : u.val = 0
  · obtain rfl : u = 0 := Fin.ext hu; rw [zExt_zero]; split_ifs <;> simp
  · rw [show u = (⟨u.val - 1, by omega⟩ : Fin d).succ from Fin.ext (by simp; omega), zExt_succ]; rfl

lemma rhoTree_dualZ {d M : ℕ} {src dst : Fin M → Fin (d + 1)} {S : Finset (Fin M)}
    (hnc : NoCycle src dst S) {k : Fin M} (hk : k ∈ S) {j : Fin M} (hj : j ∈ S) :
    ∑ x : Fin d, edgeVecZ src dst j x * rhoTree src dst S k x = if j = k then 1 else 0 := by
  rw [sum_edgeVecZ_mul, zExt_rhoTree, zExt_rhoTree]
  by_cases hjk : j = k
  · subst hjk; simp only [UReach.refl, hnc j hj, ↓reduceIte]; split_ifs <;> norm_num
  · have hedge := UReach.edge (src := src) (dst := dst) (mem_erase.mpr ⟨hjk, hj⟩)
    have hiff : UReach src dst (S.erase k) (src k) (dst j) ↔ UReach src dst (S.erase k) (src k) (src j) :=
      ⟨fun h => h.trans hedge.symm, fun h => h.trans hedge⟩
    simp only [hjk, ↓reduceIte, hiff]; split_ifs <;> ring

lemma rhoTree_dualR {d M : ℕ} {src dst : Fin M → Fin (d + 1)} {S : Finset (Fin M)}
    (hnc : NoCycle src dst S) {k : Fin M} (hk : k ∈ S) {j : Fin M} (hj : j ∈ S) :
    vdot (edgeVecR src dst j) (fun x => (rhoTree src dst S k x : ℝ)) = if j = k then 1 else 0 := by
  rw [vdot_edgeVecR_intCast, rhoTree_dualZ hnc hk hj]; split_ifs <;> simp

lemma edgeVecR_linearIndependent_of_noCycle {d M : ℕ} {src dst : Fin M → Fin (d + 1)} {S : Finset (Fin M)}
    (hnc : NoCycle src dst S) : LinearIndependent ℝ (fun k : {k : Fin M // k ∈ S} => edgeVecR src dst k.1) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  have hdot : vdot (∑ i : {k : Fin M // k ∈ S}, g i • edgeVecR src dst i.1) (fun x => (rhoTree src dst S j.1 x : ℝ)) = 0 := by
    rw [hg]; simp [vdot]
  rw [vdot_sum_left, sum_eq_single j] at hdot
  · rw [vdot_smul_left, rhoTree_dualR hnc j.2 j.2] at hdot; simp at hdot; exact hdot
  · intro i _ hne; rw [vdot_smul_left, rhoTree_dualR hnc j.2 i.2]; simp [show i.1 ≠ j.1 from fun h => hne (Subtype.ext h)]
  · intro h; exact absurd (mem_univ j) h

lemma ureach_of_spanningTree {d M : ℕ} {src dst : Fin M → Fin (d + 1)} {S : Finset (Fin M)}
    (hnc : NoCycle src dst S) (hcard : S.card = d) : ∀ u : Fin (d + 1), UReach src dst S 0 u := by
  have hsp : Submodule.span ℝ (Set.range fun k : {k : Fin M // k ∈ S} => edgeVecR src dst k.1) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card (edgeVecR_linearIndependent_of_noCycle hnc), Fintype.card_coe, hcard, Module.finrank_fin_fun])
  let χ : Fin d → ℝ := fun x => if UReach src dst S 0 x.succ then 0 else 1
  have horth : ∀ k ∈ S, vdot (edgeVecR src dst k) χ = 0 := fun k hk => by
    rw [vdot_edgeVecR]
    have hz : ∀ u : Fin (d + 1), zExt χ u = if UReach src dst S 0 u then 0 else 1 := fun u => by
      by_cases hu : u.val = 0
      · obtain rfl : u = 0 := Fin.ext hu; rw [zExt_zero]; simp [UReach.refl]
      · rw [show u = (⟨u.val - 1, by omega⟩ : Fin d).succ from Fin.ext (by simp; omega), zExt_succ]
    have hedge := UReach.edge (src := src) (dst := dst) hk
    rw [hz, hz]; simp [show UReach src dst S 0 (dst k) ↔ UReach src dst S 0 (src k) from ⟨fun h => h.trans hedge.symm, fun h => h.trans hedge⟩]
  have hχ0 : χ = 0 := by
    by_contra hne
    have hdot0 : ∀ y ∈ Submodule.span ℝ (Set.range fun k : {k : Fin M // k ∈ S} => edgeVecR src dst k.1), vdot y χ = 0 :=
      fun y hy => Submodule.span_induction (by rintro _ ⟨⟨k, hk⟩, rfl⟩; exact horth k hk) (by simp [vdot])
        (fun _ _ _ _ ha hb => by rw [vdot_add_left, ha, hb, add_zero])
        (fun _ _ _ ha => by rw [vdot_smul_left, ha, mul_zero]) hy
    exact ne_of_gt (vdot_self_pos hne) (hdot0 χ (hsp.symm ▸ trivial))
  intro u; by_cases hu : u.val = 0
  · obtain rfl : u = 0 := Fin.ext hu; exact UReach.refl src dst S 0
  · let x : Fin d := ⟨u.val - 1, by omega⟩
    rw [show u = x.succ from Fin.ext (by simp [x]; omega)]
    have hx0 := congrFun hχ0 x; dsimp only [χ, Pi.zero_apply] at hx0
    by_contra hnot; simp [hnot] at hx0

lemma exists_simple_path_of_spanningTree {d M : ℕ} (hd : 1 ≤ d)
    {src dst : Fin M → Fin (d + 1)} {S : Finset (Fin M)} (hnc : NoCycle src dst S) (hcard : S.card = d) :
    ∃ w : List (Fin M × Bool), IsUWalk src dst S 0 (Fin.last d) w ∧ (w.map Prod.fst).Nodup ∧
      (∀ k ∈ S, ((k, true) ∈ w ↔ rhoTree src dst S k ⟨d - 1, by omega⟩ = 1) ∧
                ((k, false) ∈ w ↔ rhoTree src dst S k ⟨d - 1, by omega⟩ = -1)) ∧
      (w.filter (fun p => p.2 = true)).length = (S.filter (fun k => rhoTree src dst S k ⟨d - 1, by omega⟩ = 1)).card := by
  rcases exists_nodup_uwalk (ureach_of_spanningTree hnc hcard (Fin.last d)) with ⟨w, hw, hnd⟩
  have hlast_eq : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
  have hchar : ∀ k ∈ S, ((k, true) ∈ w ↔ rhoTree src dst S k ⟨d - 1, by omega⟩ = 1) ∧
      ((k, false) ∈ w ↔ rhoTree src dst S k ⟨d - 1, by omega⟩ = -1) := by
    intro k hk
    have hsplit_mem : ∀ (b : Bool), (k, b) ∈ w →
        UReach src dst (S.erase k) 0 (if b then src k else dst k) ∧
        UReach src dst (S.erase k) (if b then dst k else src k) (Fin.last d) := fun b hmem => by
      rcases List.append_of_mem hmem with ⟨p, q, hw_eq⟩; rw [hw_eq] at hw hnd
      rcases hw.split_append with ⟨_, hp, hrest⟩
      rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
      have hkp : k ∉ p.map Prod.fst := fun hm => hnd.2.2 k hm k (List.mem_cons_self ..) rfl
      cases b <;> exact ⟨⟨p, hrest.2.1 ▸ hp.erase_of_not_mem hkp⟩, ⟨q, hrest.2.2.erase_of_not_mem hnd.2.1.1⟩⟩
    have hfwd : (k, true) ∈ w → rhoTree src dst S k ⟨d - 1, by omega⟩ = 1 := fun hm => by
      rcases hsplit_mem true hm with ⟨hp', hq'⟩; simp only [↓reduceIte] at hp' hq'
      have hnl : ¬ UReach src dst (S.erase k) (src k) (Fin.last d) := fun h => hnc k hk (h.trans hq'.symm)
      unfold rhoTree; rw [hlast_eq]; simp [hp'.symm, hnl]
    have hbwd : (k, false) ∈ w → rhoTree src dst S k ⟨d - 1, by omega⟩ = -1 := fun hm => by
      rcases hsplit_mem false hm with ⟨hp', hq'⟩; simp only [Bool.false_eq_true, ↓reduceIte] at hp' hq'
      have hn0 : ¬ UReach src dst (S.erase k) (src k) 0 := fun h => hnc k hk (h.trans hp')
      unfold rhoTree; rw [hlast_eq]; simp [hn0, hq']
    have hzero : k ∉ w.map Prod.fst → rhoTree src dst S k ⟨d - 1, by omega⟩ = 0 := fun hnotm => by
      have hw' : UReach src dst (S.erase k) 0 (Fin.last d) := ⟨w, hw.erase_of_not_mem hnotm⟩
      unfold rhoTree; rw [hlast_eq]
      simp only [show UReach src dst (S.erase k) (src k) (Fin.last d) ↔ UReach src dst (S.erase k) (src k) 0 from
        ⟨fun h => h.trans hw'.symm, fun h => h.trans hw'⟩]; split_ifs <;> rfl
    refine ⟨⟨hfwd, fun h1 => ?_⟩, ⟨hbwd, fun hm1 => ?_⟩⟩
    · by_cases hm : k ∈ w.map Prod.fst
      · rcases List.mem_map.mp hm with ⟨⟨k', b⟩, hmb, hkeq⟩; dsimp at hkeq; subst hkeq
        cases b <;> [have := hbwd hmb; exact hmb]; omega
      · have := hzero hm; omega
    · by_cases hm : k ∈ w.map Prod.fst
      · rcases List.mem_map.mp hm with ⟨⟨k', b⟩, hmb, hkeq⟩; dsimp at hkeq; subst hkeq
        cases b <;> [exact hmb; have := hfwd hmb]; omega
      · have := hzero hm; omega
  refine ⟨w, hw, hnd, hchar, ?_⟩
  have hset : ((w.filter fun p => p.2 = true).map Prod.fst).toFinset = S.filter (fun k => rhoTree src dst S k ⟨d - 1, by omega⟩ = 1) := by
    ext k; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_filter]
    exact ⟨fun ⟨⟨k', b⟩, ⟨hmem, hb⟩, hkeq⟩ => by dsimp at hb hkeq; subst hb; subst hkeq; exact ⟨hw.mem_S _ hmem, (hchar k' (hw.mem_S _ hmem)).1.mp hmem⟩,
           fun ⟨hkS, h1⟩ => ⟨(k, true), ⟨(hchar k hkS).1.mpr h1, rfl⟩, rfl⟩⟩
  rw [← hset, List.toFinset_card_of_nodup (hnd.sublist (List.filter_sublist.map Prod.fst)), List.length_map]

/-! ## Section 3.3: 2D Finite Differences, Cone Annihilation, and Theorem B -/

def bdiffZ (f : ℤ → ℤ) (N : ℤ) : ℤ := f N - f (N - 1)
def diff2D (α : ℤ) (f : ℤ → ℤ → ℤ) (N L : ℤ) : ℤ := f N L - f (N - 1) (L - α)

def applyDiffs : List ℤ → (ℤ → ℤ → ℤ) → (ℤ → ℤ → ℤ)
  | [], f => f
  | α :: rest, f => applyDiffs rest (diff2D α f)

lemma diff2D_comm (α β : ℤ) (f : ℤ → ℤ → ℤ) : diff2D α (diff2D β f) = diff2D β (diff2D α f) := by
  funext N L; simp only [diff2D, sub_sub]; rw [add_comm α β]; ring

lemma diff2D_smul (α c : ℤ) (f : ℤ → ℤ → ℤ) : diff2D α (fun N L => c * f N L) = fun N L => c * diff2D α f N L := by
  funext N L; simp only [diff2D]; ring

lemma diff2D_sum {ι : Type*} (s : Finset ι) (α : ℤ) (f : ι → ℤ → ℤ → ℤ) :
    diff2D α (fun N L => ∑ i ∈ s, f i N L) = fun N L => ∑ i ∈ s, diff2D α (f i) N L := by
  funext N L; simp only [diff2D, sum_sub_distrib]

lemma applyDiffs_append (l1 l2 : List ℤ) (f : ℤ → ℤ → ℤ) : applyDiffs (l1 ++ l2) f = applyDiffs l2 (applyDiffs l1 f) := by
  induction l1 generalizing f with | nil => rfl | cons a _ ih => exact ih (diff2D a f)

lemma applyDiffs_perm {l1 l2 : List ℤ} (hp : l1.Perm l2) (f : ℤ → ℤ → ℤ) : applyDiffs l1 f = applyDiffs l2 f := by
  induction hp generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih (diff2D a f)
  | swap a b _ => simp only [applyDiffs, diff2D_comm a b f]
  | trans _ _ ih1 ih2 => rw [ih1 f, ih2 f]

lemma applyDiffs_smul (ls : List ℤ) (c : ℤ) (f : ℤ → ℤ → ℤ) :
    applyDiffs ls (fun N L => c * f N L) = fun N L => c * applyDiffs ls f N L := by
  induction ls generalizing f with | nil => rfl | cons _ _ ih => simp only [applyDiffs, diff2D_smul, ih]

lemma applyDiffs_sum {ι : Type*} (s : Finset ι) (ls : List ℤ) (f : ι → ℤ → ℤ → ℤ) :
    applyDiffs ls (fun N L => ∑ i ∈ s, f i N L) = fun N L => ∑ i ∈ s, applyDiffs ls (f i) N L := by
  induction ls generalizing f with | nil => rfl | cons _ _ ih => simp only [applyDiffs, diff2D_sum, ih]

lemma applyDiffs_eq_zero_of_upper (ls : List ℤ) (f : ℤ → ℤ → ℤ) (B : ℤ)
    (hf : ∀ N L, B < N → f N L = 0) : ∀ N L, B + (ls.length : ℤ) < N → applyDiffs ls f N L = 0 := by
  induction ls generalizing f B with
  | nil => intro N L hN; simp only [List.length_nil, Nat.cast_zero, add_zero] at hN; exact hf N L hN
  | cons a _ ih =>
    intro N L hN; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hN
    exact ih (diff2D a f) (B + 1) (fun N' L' hN' => by simp only [diff2D, hf N' L' (by linarith), hf (N' - 1) (L' - a) (by linarith), sub_self]) N L (by linarith)

lemma applyDiffs_eq_zero_of_lower (ls : List ℤ) (f : ℤ → ℤ → ℤ) (M : ℤ)
    (hf : ∀ N L, N ≤ M → f N L = 0) : ∀ N L, N ≤ M → applyDiffs ls f N L = 0 := by
  induction ls generalizing f with
  | nil => exact hf
  | cons a _ ih => exact ih (diff2D a f) fun N' L' hN' => by simp only [diff2D, hf N' L' hN', hf (N' - 1) (L' - a) (by linarith), sub_self]

lemma applyDiffs_eq_of_eq_le (ls : List ℤ) (f g : ℤ → ℤ → ℤ) (M : ℤ)
    (hfg : ∀ N L, N ≤ M → f N L = g N L) : ∀ N L, N ≤ M → applyDiffs ls f N L = applyDiffs ls g N L := by
  induction ls generalizing f g with
  | nil => exact hfg
  | cons a _ ih => exact ih (diff2D a f) (diff2D a g) fun N' L' hN' => by simp only [diff2D, hfg N' L' hN', hfg (N' - 1) (L' - a) (by linarith)]

def SumsTo (f : ℤ → ℤ → ℤ) (g : ℤ → ℤ) : Prop :=
  ∀ N : ℤ, ∃ B : ℤ, 0 ≤ B ∧ (∀ L : ℤ, B < |L| → f N L = 0) ∧ g N = ∑ L ∈ Icc (-B) B, f N L

lemma sumsTo_diff2D {f : ℤ → ℤ → ℤ} {g : ℤ → ℤ} (hs : SumsTo f g) (α : ℤ) : SumsTo (diff2D α f) (bdiffZ g) := by
  intro N; rcases hs N with ⟨B1, hB1_0, hB1_s, hB1_eq⟩; rcases hs (N - 1) with ⟨B2, _, hB2_s, hB2_eq⟩
  let B := max B1 (B2 + |α|)
  have hB1 : B1 ≤ B := le_max_left _ _; have hB2 : B2 + |α| ≤ B := le_max_right _ _
  refine ⟨B, le_trans hB1_0 hB1, fun L hL => by
      simp only [diff2D, hB1_s L (lt_of_le_of_lt hB1 hL), hB2_s (L - α) (by linarith [abs_sub_abs_le_abs_sub L α]), sub_self], ?_⟩
  simp only [bdiffZ, diff2D, sum_sub_distrib]
  have h1 : ∑ L ∈ Icc (-B) B, f N L = g N := by
    rw [hB1_eq]; exact (sum_subset (fun L hL => by rw [mem_Icc] at hL ⊢; constructor <;> linarith)
      fun L _ hnot => hB1_s L (by by_contra h; push Not at h; exact hnot (mem_Icc.mpr (abs_le.mp h)))).symm
  have h2 : ∑ L ∈ Icc (-B) B, f (N - 1) (L - α) = g (N - 1) := by
    have hshift : ∑ L ∈ Icc (-B) B, f (N - 1) (L - α) = ∑ L ∈ Icc (-B - α) (B - α), f (N - 1) L :=
      sum_bij (fun L _ => L - α) (fun L hL => by rw [mem_Icc] at hL ⊢; constructor <;> linarith)
        (fun _ _ _ _ h => by linarith) (fun L hL => ⟨L + α, by rw [mem_Icc] at hL ⊢; constructor <;> linarith, by ring⟩) (fun _ _ => rfl)
    rw [hshift, hB2_eq]
    exact (sum_subset (fun L hL => by rw [mem_Icc] at hL ⊢; constructor <;> linarith [le_abs_self α, neg_le_abs α])
      fun L _ hnot => hB2_s L (by by_contra h; push Not at h; exact hnot (mem_Icc.mpr (abs_le.mp h)))).symm
  rw [h1, h2]

lemma sumsTo_applyDiffs (ls : List ℤ) {f : ℤ → ℤ → ℤ} {g : ℤ → ℤ} (hs : SumsTo f g) :
    SumsTo (applyDiffs ls f) (bdiffZ^[ls.length] g) := by
  induction ls generalizing f g with
  | nil => exact hs
  | cons a _ ih => simp only [applyDiffs, List.length_cons, Function.iterate_succ_apply]; exact ih (sumsTo_diff2D hs a)

/-! ### Abstract Half-Open Cone Fiber Count & Vertical Ray Annihilation -/

def coneFib {ι : Type*} (dN dL : ι → ℤ) (N0 L0 : ℤ) (T : Finset ι) (N L : ℤ) : Set ({k : ι // k ∈ T} → ℕ) :=
  {a | N0 + ∑ k : {k : ι // k ∈ T}, (a k : ℤ) * dN k.1 = N ∧ L0 + ∑ k : {k : ι // k ∈ T}, (a k : ℤ) * dL k.1 = L}

lemma coneFib_finite {ι : Type*} {dN dL : ι → ℤ} (N0 L0 : ℤ) {T : Finset ι}
    (hdN : ∀ k ∈ T, dN k = 0 ∨ dN k = 1) (hdL : ∀ k ∈ T, dN k = 0 → 1 ≤ dL k) (N L : ℤ) :
    (coneFib dN dL N0 L0 T N L).Finite := by
  let Sabs : ℤ := ∑ k ∈ T, |dL k|
  let B : ℕ := max (N - N0).toNat (L - L0 + (N - N0).toNat * Sabs).toNat
  refine Set.Finite.subset (Fintype.piFinset (fun _ : {k : ι // k ∈ T} => range (B + 1))).finite_toSet fun a ⟨hN, hL⟩ => ?_
  rw [mem_coe, Fintype.mem_piFinset]; intro k; rw [mem_range]; suffices a k ≤ B by omega
  have hnn : ∀ j : {j : ι // j ∈ T}, 0 ≤ (a j : ℤ) * dN j.1 := fun j => by
    rcases hdN j.1 j.2 with h0 | h1 <;> [simp [h0]; exact by rw [h1, mul_one]; exact Nat.cast_nonneg _]
  have hN_ge : N0 ≤ N := by linarith [sum_nonneg fun j (_ : j ∈ univ) => hnn j]
  have hvert_le : ∀ j : {j : ι // j ∈ T}, dN j.1 = 1 → (a j : ℤ) ≤ N - N0 := fun j hj => by
    have := single_le_sum (f := fun i : {i : ι // i ∈ T} => (a i : ℤ) * dN i.1) (fun i _ => hnn i) (mem_univ j)
    rw [hj, mul_one] at this; linarith
  rcases hdN k.1 k.2 with h0 | h1
  · have hterm : ∀ j : {j : ι // j ∈ T}, (if j = k then (a k : ℤ) else 0) - (N - N0) * |dL j.1| ≤ (a j : ℤ) * dL j.1 := fun j => by
      rcases hdN j.1 j.2 with hj0 | hj1
      · have hge1 := hdL j.1 j.2 hj0
        have := mul_nonneg (show 0 ≤ N - N0 by omega) (abs_nonneg (dL j.1))
        split_ifs with hjk <;> [subst hjk; skip] <;> nlinarith [Nat.cast_nonneg (α := ℤ) (a j)]
      · simp only [show j ≠ k from fun h => by subst h; omega, ↓reduceIte, zero_sub]
        have := hvert_le j hj1
        have := mul_le_mul_of_nonneg_left (neg_abs_le (dL j.1)) (Nat.cast_nonneg (α := ℤ) (a j))
        nlinarith [abs_nonneg (dL j.1)]
    have hsum_le := sum_le_sum (s := (univ : Finset {j : ι // j ∈ T})) fun j _ => hterm j
    simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum] at hsum_le
    rw [show ∑ j : {j : ι // j ∈ T}, |dL j.1| = Sabs by dsimp only [Sabs]; rw [univ_eq_attach]; exact sum_attach T (fun j => |dL j|)] at hsum_le
    have htoN : ((N - N0).toNat : ℤ) = N - N0 := Int.toNat_of_nonneg (by omega)
    have hleZ : (a k : ℤ) ≤ L - L0 + ((N - N0).toNat : ℤ) * Sabs := by rw [htoN]; linarith
    exact le_trans (by omega : a k ≤ (L - L0 + ((N - N0).toNat : ℤ) * Sabs).toNat) (le_max_right _ _)
  · have := hvert_le k h1; exact le_trans (show a k ≤ (N - N0).toNat by omega) (le_max_left _ _)

def coneCount {ι : Type*} (dN dL : ι → ℤ) (N0 L0 : ℤ) (T : Finset ι)
    (hdN : ∀ k ∈ T, dN k = 0 ∨ dN k = 1) (hdL : ∀ k ∈ T, dN k = 0 → 1 ≤ dL k) (N L : ℤ) : ℤ :=
  ((coneFib_finite N0 L0 hdN hdL N L).toFinset.card : ℤ)

lemma diff2D_coneCount {ι : Type*} {dN dL : ι → ℤ} {N0 L0 : ℤ} {T : Finset ι}
    (hdN : ∀ k ∈ T, dN k = 0 ∨ dN k = 1) (hdL : ∀ k ∈ T, dN k = 0 → 1 ≤ dL k)
    {k0 : ι} (hk0 : k0 ∈ T) (hdN0 : dN k0 = 1) :
    diff2D (dL k0) (coneCount dN dL N0 L0 T hdN hdL) =
      coneCount dN dL N0 L0 (T.erase k0) (fun k hk => hdN k (mem_of_mem_erase hk)) (fun k hk => hdL k (mem_of_mem_erase hk)) := by
  funext N L
  let hdN' := fun k (hk : k ∈ T.erase k0) => hdN k (mem_of_mem_erase hk)
  let hdL' := fun k (hk : k ∈ T.erase k0) => hdL k (mem_of_mem_erase hk)
  let S_all := (coneFib_finite N0 L0 hdN hdL N L).toFinset
  let S_zero := S_all.filter (fun a => a ⟨k0, hk0⟩ = 0)
  let S_pos := S_all.filter (fun a => a ⟨k0, hk0⟩ ≠ 0)
  have hpart : S_all.card = S_zero.card + S_pos.card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by dsimp only [S_zero, S_pos] at h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2)]
    congr 1; ext a; simp [S_zero, S_pos]; tauto
  have hsum_split : ∀ (f : ι → ℤ) (a : {k : ι // k ∈ T} → ℕ),
      ∑ k : {k : ι // k ∈ T}, (a k : ℤ) * f k.1 =
      (a ⟨k0, hk0⟩ : ℤ) * f k0 + ∑ k : {k : ι // k ∈ T.erase k0}, (a ⟨k.1, mem_of_mem_erase k.2⟩ : ℤ) * f k.1 := fun f a => by
    rw [← add_sum_erase _ _ (mem_univ (⟨k0, hk0⟩ : {k : ι // k ∈ T}))]; congr 1
    exact sum_bij (fun k hk => ⟨k.1, mem_erase.mpr ⟨fun h => (mem_erase.mp hk).1 (Subtype.ext h), k.2⟩⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      (fun k _ => ⟨⟨k.1, mem_of_mem_erase k.2⟩, mem_erase.mpr ⟨fun h => (mem_erase.mp k.2).1 (congrArg Subtype.val h), mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  have hcard_zero : S_zero.card = (coneFib_finite N0 L0 hdN' hdL' N L).toFinset.card :=
    card_bij (fun a _ k => a ⟨k.1, mem_of_mem_erase k.2⟩)
      (fun a ha => by
        rw [mem_filter, Set.Finite.mem_toFinset] at ha; rw [Set.Finite.mem_toFinset]
        rcases ha with ⟨⟨hN, hL⟩, h0⟩; rw [hsum_split dN a, h0] at hN; rw [hsum_split dL a, h0] at hL
        simp only [Nat.cast_zero, zero_mul, zero_add] at hN hL; exact ⟨hN, hL⟩)
      (fun _ ha1 _ ha2 heq => funext fun k => if hk : k.1 = k0 then by
        have hk' : k = ⟨k0, hk0⟩ := Subtype.ext hk; subst hk'
        dsimp only [S_zero] at ha1 ha2; rw [(mem_filter.mp ha1).2, (mem_filter.mp ha2).2]
        else congrFun heq ⟨k.1, mem_erase.mpr ⟨hk, k.2⟩⟩)
      (fun b hb => by
        rw [Set.Finite.mem_toFinset] at hb
        let a : {k : ι // k ∈ T} → ℕ := fun k => if h : k.1 = k0 then 0 else b ⟨k.1, mem_erase.mpr ⟨h, k.2⟩⟩
        have hsum_a : ∀ f : ι → ℤ, ∑ k : {k : ι // k ∈ T}, (a k : ℤ) * f k.1 = ∑ k : {k : ι // k ∈ T.erase k0}, (b k : ℤ) * f k.1 := fun f => by
          rw [hsum_split f a]; simp only [a, ↓reduceDIte, Nat.cast_zero, zero_mul, zero_add]
          exact sum_congr rfl fun k _ => by simp [(mem_erase.mp k.2).1]
        exact ⟨a, mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨by rw [hsum_a]; exact hb.1, by rw [hsum_a]; exact hb.2⟩, by simp [a]⟩,
          funext fun k => by simp [a, (mem_erase.mp k.2).1]⟩)
  have hcard_pos : S_pos.card = (coneFib_finite N0 L0 hdN hdL (N - 1) (L - dL k0)).toFinset.card :=
    card_bij (fun a _ k => if k.1 = k0 then a k - 1 else a k)
      (fun a ha => by
        rw [mem_filter, Set.Finite.mem_toFinset] at ha; rw [Set.Finite.mem_toFinset]
        rcases ha with ⟨⟨hN, hL⟩, hne0⟩; have hge1 : 1 ≤ a ⟨k0, hk0⟩ := Nat.pos_of_ne_zero hne0
        have hsum_dec : ∀ f : ι → ℤ, ∑ k : {k : ι // k ∈ T}, ((if k.1 = k0 then a k - 1 else a k : ℕ) : ℤ) * f k.1 =
            (∑ k : {k : ι // k ∈ T}, (a k : ℤ) * f k.1) - f k0 := fun f => by
          rw [hsum_split f, hsum_split f]; simp only [↓reduceIte, Nat.cast_sub hge1, Nat.cast_one]
          have hrest : ∑ k : {k : ι // k ∈ T.erase k0}, ((if k.1 = k0 then a ⟨k.1, mem_of_mem_erase k.2⟩ - 1 else a ⟨k.1, mem_of_mem_erase k.2⟩ : ℕ) : ℤ) * f k.1 =
              ∑ k : {k : ι // k ∈ T.erase k0}, (a ⟨k.1, mem_of_mem_erase k.2⟩ : ℤ) * f k.1 :=
            sum_congr rfl fun k _ => by simp [(mem_erase.mp k.2).1]
          rw [hrest]; ring
        exact ⟨by rw [hsum_dec, hdN0]; linarith, by rw [hsum_dec]; linarith⟩)
      (fun a1 ha1 a2 ha2 heq => funext fun k => by
        have hk := congrFun heq k
        by_cases h : k.1 = k0
        · obtain rfl : k = ⟨k0, hk0⟩ := Subtype.ext h; simp only [↓reduceIte] at hk
          have := Nat.pos_of_ne_zero (mem_filter.mp ha1).2; have := Nat.pos_of_ne_zero (mem_filter.mp ha2).2; omega
        · simp only [h, ↓reduceIte] at hk; exact hk)
      (fun b hb => by
        rw [Set.Finite.mem_toFinset] at hb
        let a : {k : ι // k ∈ T} → ℕ := fun k => if k.1 = k0 then b k + 1 else b k
        have hsum_inc : ∀ f : ι → ℤ, ∑ k : {k : ι // k ∈ T}, (a k : ℤ) * f k.1 =
            (∑ k : {k : ι // k ∈ T}, (b k : ℤ) * f k.1) + f k0 := fun f => by
          rw [hsum_split f, hsum_split f]; simp only [a, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          have hrest : ∑ k : {k : ι // k ∈ T.erase k0}, (a ⟨k.1, mem_of_mem_erase k.2⟩ : ℤ) * f k.1 =
              ∑ k : {k : ι // k ∈ T.erase k0}, (b ⟨k.1, mem_of_mem_erase k.2⟩ : ℤ) * f k.1 :=
            sum_congr rfl fun k _ => by simp [a, (mem_erase.mp k.2).1]
          rw [hrest]; ring
        exact ⟨a, mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨by rw [hsum_inc, hdN0]; linarith [hb.1], by rw [hsum_inc]; linarith [hb.2]⟩,
          by simp [a]⟩, funext fun k => by by_cases h : k.1 = k0 <;> simp [a, h]⟩)
  simp only [diff2D, coneCount]
  change (S_all.card : ℤ) - ((coneFib_finite N0 L0 hdN hdL (N - 1) (L - dL k0)).toFinset.card : ℤ) =
    ((coneFib_finite N0 L0 hdN' hdL' N L).toFinset.card : ℤ); omega

lemma coneCount_congr {ι : Type*} {dN dL : ι → ℤ} {N0 L0 : ℤ} {T1 T2 : Finset ι}
    (hT : T1 = T2) (hdN1 : ∀ k ∈ T1, dN k = 0 ∨ dN k = 1) (hdL1 : ∀ k ∈ T1, dN k = 0 → 1 ≤ dL k)
    (hdN2 : ∀ k ∈ T2, dN k = 0 ∨ dN k = 1) (hdL2 : ∀ k ∈ T2, dN k = 0 → 1 ≤ dL k) :
    coneCount dN dL N0 L0 T1 hdN1 hdL1 = coneCount dN dL N0 L0 T2 hdN2 hdL2 := by subst hT; rfl

lemma applyDiffs_coneCount_vert {ι : Type*} {dN dL : ι → ℤ} {N0 L0 : ℤ}
    (T : Finset ι) (hdN : ∀ k ∈ T, dN k = 0 ∨ dN k = 1) (hdL : ∀ k ∈ T, dN k = 0 → 1 ≤ dL k)
    (l : List ι) (hl_nd : l.Nodup) (hl_sub : ∀ k ∈ l, k ∈ T ∧ dN k = 1) :
    applyDiffs (l.map dL) (coneCount dN dL N0 L0 T hdN hdL) =
      coneCount dN dL N0 L0 (T \ l.toFinset) (fun k hk => hdN k (sdiff_subset hk)) (fun k hk => hdL k (sdiff_subset hk)) := by
  induction l generalizing T with
  | nil => simp only [List.map_nil, applyDiffs]; exact coneCount_congr (by simp) _ _ _ _
  | cons k0 rest ih =>
    rw [List.nodup_cons] at hl_nd
    have hk0 := hl_sub k0 (List.mem_cons_self ..)
    simp only [List.map_cons, applyDiffs]; rw [diff2D_coneCount hdN hdL hk0.1 hk0.2]
    rw [ih (T.erase k0) _ _ hl_nd.2 fun k hk =>
      ⟨mem_erase.mpr ⟨fun h => hl_nd.1 (h ▸ hk), (hl_sub k (List.mem_cons_of_mem _ hk)).1⟩, (hl_sub k (List.mem_cons_of_mem _ hk)).2⟩]
    exact coneCount_congr (by ext k; simp only [mem_sdiff, mem_erase, List.toFinset_cons, mem_insert, not_or]; tauto) _ _ _ _

lemma coneCount_horiz_eq_zero {ι : Type*} {dN dL : ι → ℤ} {N0 L0 : ℤ} {T : Finset ι}
    (hdN : ∀ k ∈ T, dN k = 0 ∨ dN k = 1) (hdL : ∀ k ∈ T, dN k = 0 → 1 ≤ dL k)
    (hhoriz : ∀ k ∈ T, dN k = 0) {N L : ℤ} (hN : N0 < N) : coneCount dN dL N0 L0 T hdN hdL N L = 0 := by
  unfold coneCount
  have hem : (coneFib_finite N0 L0 hdN hdL N L).toFinset = ∅ := by
    ext a; simp only [Set.Finite.mem_toFinset, notMem_empty, iff_false]
    rintro ⟨hsum, _⟩; rw [sum_eq_zero fun k _ => by simp [hhoriz k.1 k.2]] at hsum; linarith
  simp [hem]

lemma coneCount_eq_zero_of_lt {ι : Type*} {dN dL : ι → ℤ} {N0 L0 : ℤ} {T : Finset ι}
    (hdN : ∀ k ∈ T, dN k = 0 ∨ dN k = 1) (hdL : ∀ k ∈ T, dN k = 0 → 1 ≤ dL k)
    {N L : ℤ} (hN : N < N0) : coneCount dN dL N0 L0 T hdN hdL N L = 0 := by
  unfold coneCount
  have hem : (coneFib_finite N0 L0 hdN hdL N L).toFinset = ∅ := by
    ext a; simp only [Set.Finite.mem_toFinset, notMem_empty, iff_false]
    rintro ⟨hsum, _⟩
    have hnn : 0 ≤ ∑ k : {k : ι // k ∈ T}, (a k : ℤ) * dN k.1 := sum_nonneg fun k _ => by
      rcases hdN k.1 k.2 with h0 | h1 <;> [simp [h0]; exact by rw [h1, mul_one]; exact Nat.cast_nonneg _]
    linarith
  simp [hem]

/-! ### Perturbed Cap-Truncated DAG Polytope & Theorem B -/

def augSrc {d m : ℕ} (src : Fin m → Fin (d + 1)) : Fin (m + 1) → Fin (d + 1) := Fin.lastCases (Fin.last d) src
def augDst {d m : ℕ} (dst : Fin m → Fin (d + 1)) : Fin (m + 1) → Fin (d + 1) := Fin.lastCases 0 dst
def augWt {m : ℕ} (wt : Fin m → ℤ) (M : ℤ) : Fin (m + 1) → ℤ := Fin.lastCases (-M) wt

def dagPolySys {d m : ℕ} (src dst : Fin m → Fin (d + 1)) (wt : Fin m → ℤ) (M : ℤ) : PolySys d (Fin (m + 1)) where
  a k := edgeVecR (augSrc src) (augDst dst) k
  b k := (augWt wt M k : ℝ) - (3 : ℝ) ^ (-(k.val + 2 : ℤ))

def dagSlice {d m : ℕ} (hd : 1 ≤ d) (src dst : Fin m → Fin (d + 1)) (wt : Fin m → ℤ) (N : ℤ) : Set (Fin d → ℤ) :=
  {z | (∀ e : Fin m, wt e ≤ ∑ x : Fin d, edgeVecZ src dst e x * z x) ∧ z ⟨d - 1, by omega⟩ = N}

lemma dagSlice_finite {d m : ℕ} (hd : 1 ≤ d) {src dst : Fin m → Fin (d + 1)} (wt : Fin m → ℤ)
    (hreach : ∀ v : Fin (d + 1), DReach src dst 0 v ∧ DReach src dst v (Fin.last d)) (N : ℤ) :
    (dagSlice hd src dst wt N).Finite := by
  have hcoord : ∀ x : Fin d, ∃ L U : ℤ, ∀ z ∈ dagSlice hd src dst wt N, L ≤ z x ∧ z x ≤ U := fun x => by
    rcases (hreach x.succ).1.bound wt with ⟨L, hL⟩; rcases (hreach x.succ).2.bound wt with ⟨U, hU⟩
    refine ⟨L, N - U, fun z ⟨hz, hzB⟩ => ?_⟩
    let zR : Fin (d + 1) → ℝ := fun u => ((zExt z u : ℤ) : ℝ)
    have hzR : ∀ e : Fin m, (wt e : ℝ) - 1 ≤ zR (dst e) - zR (src e) := fun e => by
      have he := hz e; rw [sum_edgeVecZ_mul] at he
      have : (wt e : ℝ) ≤ ((zExt z (dst e) : ℤ) : ℝ) - ((zExt z (src e) : ℤ) : ℝ) := by exact_mod_cast he
      linarith
    have h1 := hL zR hzR; have h2 := hU zR hzR
    have hlast : zExt z (Fin.last d) = N := by
      rw [show Fin.last d = (⟨d - 1, by omega⟩ : Fin d).succ from Fin.ext (by simp; omega), zExt_succ, hzB]
    simp only [zR, zExt_zero, zExt_succ, hlast, Int.cast_zero, sub_zero] at h1 h2
    have h1' : L ≤ z x := by exact_mod_cast h1
    have h2' : U ≤ N - z x := by exact_mod_cast h2
    exact ⟨h1', by omega⟩
  choose L U hLU using hcoord
  exact (Fintype.piFinset (fun x => Icc (L x) (U x))).finite_toSet.subset fun z hz => by
    rw [mem_coe, Fintype.mem_piFinset]; exact fun x => mem_Icc.mpr (hLU x z hz)

def dagCountZ {d m : ℕ} (hd : 1 ≤ d) (src dst : Fin m → Fin (d + 1)) (wt : Fin m → ℤ)
    (hreach : ∀ v : Fin (d + 1), DReach src dst 0 v ∧ DReach src dst v (Fin.last d)) (N : ℤ) : ℤ :=
  ((dagSlice_finite hd wt hreach N).toFinset.card : ℤ)

lemma dagPolySys_isBounded {d m : ℕ} (_hd : 1 ≤ d) {src dst : Fin m → Fin (d + 1)} (wt : Fin m → ℤ)
    (hreach : ∀ v : Fin (d + 1), DReach src dst 0 v ∧ DReach src dst v (Fin.last d)) (M : ℤ) :
    (dagPolySys src dst wt M).IsBounded := by
  have hcoord : ∀ x : Fin d, ∃ L U : ℝ, ∀ z ∈ (dagPolySys src dst wt M).P, L ≤ z x ∧ z x ≤ U := fun x => by
    rcases (hreach x.succ).1.bound wt with ⟨L, hL⟩; rcases (hreach x.succ).2.bound wt with ⟨U, hU⟩
    refine ⟨L, (M : ℝ) + 1 - U, fun z hz => ?_⟩
    have hz_edges : ∀ e : Fin m, (wt e : ℝ) - 1 ≤ zExt z (dst e) - zExt z (src e) := fun e => by
      have he := hz e.castSucc
      simp only [dagPolySys, augSrc, augDst, augWt, Fin.lastCases_castSucc, vdot_edgeVecR] at he
      linarith [lt_of_le_of_lt (zpow_three_neg_le_one_ninth e.castSucc.val) (by norm_num : (1 : ℝ) / 9 < 1)]
    have hcap := hz (Fin.last m)
    simp only [dagPolySys, augSrc, augDst, augWt, Fin.lastCases_last, vdot_edgeVecR, zExt_zero, zero_sub, Int.cast_neg] at hcap
    have h1 := hL (zExt z) hz_edges; have h2 := hU (zExt z) hz_edges
    rw [zExt_zero, zExt_succ, sub_zero] at h1; rw [zExt_succ] at h2
    exact ⟨h1, by linarith [lt_of_le_of_lt (zpow_three_neg_le_one_ninth (Fin.last m).val) (by norm_num : (1 : ℝ) / 9 < 1)]⟩
  choose L U hLU using hcoord
  refine ⟨∑ x : Fin d, (|L x| + |U x|), fun z hz x => le_trans (abs_le.mpr ?_)
    (single_le_sum (f := fun y : Fin d => |L y| + |U y|) (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ x))⟩
  have := hLU x z hz; constructor <;> linarith [neg_abs_le (L x), le_abs_self (U x), abs_nonneg (L x), abs_nonneg (U x)]

lemma dagPolySys_noCycle_Iact {d m : ℕ} (src dst : Fin m → Fin (d + 1)) (wt : Fin m → ℤ) (M : ℤ)
    {x : Fin d → ℝ} (_hx : x ∈ (dagPolySys src dst wt M).P) :
    NoCycle (augSrc src) (augDst dst) ((dagPolySys src dst wt M).Iact x) := by
  by_contra hnot
  rcases exists_cycle_coeffs_of_not_noCycle hnot with ⟨α, hα_vals, hα_supp, ⟨k0, _, hk0_ne⟩, hα_zero⟩
  have h0 := hα_zero x
  have hterm : ∀ k : Fin (m + 1), (α k : ℝ) * vdot (edgeVecR (augSrc src) (augDst dst) k) x =
      (α k : ℝ) * (augWt wt M k : ℝ) - (α k : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ)) := fun k => by
    by_cases hk : k ∈ (dagPolySys src dst wt M).Iact x
    · have heq : vdot (edgeVecR (augSrc src) (augDst dst) k) x = (augWt wt M k : ℝ) - (3 : ℝ) ^ (-(k.val + 2 : ℤ)) := (mem_filter.mp hk).2
      rw [heq]; ring
    · simp [hα_supp k hk]
  simp_rw [hterm] at h0; rw [sum_sub_distrib] at h0
  exact balanced_ternary_inv_not_int α hα_vals ⟨k0, hk0_ne⟩ (∑ k, α k * augWt wt M k)
    (by rw [Int.cast_sum]; simp only [Int.cast_mul]; linarith)

lemma dagPolySys_isSimple {d m : ℕ} (src dst : Fin m → Fin (d + 1)) (wt : Fin m → ℤ) (M : ℤ) :
    (dagPolySys src dst wt M).IsSimple :=
  fun _ hx => edgeVecR_linearIndependent_of_noCycle (dagPolySys_noCycle_Iact src dst wt M hx)

lemma dagPolySys_rho_eq {d m : ℕ} (src dst : Fin m → Fin (d + 1)) (wt : Fin m → ℤ) (M : ℤ)
    {v : Fin d → ℝ} (hv : (dagPolySys src dst wt M).IsVert v) {k : Fin (m + 1)} (hk : k ∈ (dagPolySys src dst wt M).Iact v) :
    (dagPolySys src dst wt M).rho (dagPolySys_isSimple src dst wt M) v k =
      fun x => (rhoTree (augSrc src) (augDst dst) ((dagPolySys src dst wt M).Iact v) k x : ℝ) :=
  ((dagPolySys src dst wt M).rho_unique (dagPolySys_isSimple src dst wt M) hv hk fun _ hj => by
    change vdot (edgeVecR (augSrc src) (augDst dst) _) _ = _
    convert rhoTree_dualR (dagPolySys_noCycle_Iact src dst wt M hv.1) hk hj).symm

lemma dagPolySys_isGeneric {d m : ℕ} (src dst : Fin m → Fin (d + 1)) (wt : Fin m → ℤ) (M : ℤ) :
    (dagPolySys src dst wt M).IsGeneric (dagPolySys_isSimple src dst wt M) (fun x => (cVec d x : ℝ)) := by
  intro v hv k hk; rw [dagPolySys_rho_eq src dst wt M hv hk]
  have hne : ∃ x : Fin d, rhoTree (augSrc src) (augDst dst) ((dagPolySys src dst wt M).Iact v) k x ≠ 0 := by
    by_contra h0; push Not at h0
    have hdual := rhoTree_dualZ (dagPolySys_noCycle_Iact src dst wt M hv.1) hk hk
    simp only [↓reduceIte, h0, mul_zero, sum_const_zero] at hdual; omega
  have hnz := balanced_ternary_nat_ne_zero _ (rhoTree_vals _ _ _ _) hne
  rw [vdot_intCast, show ∑ x : Fin d, cVec d x * rhoTree (augSrc src) (augDst dst) ((dagPolySys src dst wt M).Iact v) k x =
      ∑ x : Fin d, rhoTree (augSrc src) (augDst dst) ((dagPolySys src dst wt M).Iact v) k x * (3 : ℤ) ^ x.val from
    sum_congr rfl fun _ _ => by simp only [cVec, mul_comm]]
  exact_mod_cast hnz

lemma dagPolySys_int_off_hyperplanes {d m : ℕ} {src dst : Fin m → Fin (d + 1)} (wt : Fin m → ℤ) (M : ℤ)
    (z : Fin d → ℤ) (k : Fin (m + 1)) :
    vdot ((dagPolySys src dst wt M).a k) (fun x => (z x : ℝ)) ≠ (dagPolySys src dst wt M).b k := by
  simp only [dagPolySys, vdot_edgeVecR_intCast]; intro heq
  set n : ℤ := augWt wt M k - ∑ x : Fin d, edgeVecZ (augSrc src) (augDst dst) k x * z x
  have hint : (n : ℝ) = (3 : ℝ) ^ (-(k.val + 2 : ℤ)) := by simp only [n, Int.cast_sub]; linarith
  have h1 : (0 : ℤ) < n := by exact_mod_cast (hint.symm ▸ zpow_three_pos (-(k.val + 2 : ℤ)))
  have h2 : n < 1 := by exact_mod_cast (hint.symm ▸ lt_of_le_of_lt (zpow_three_neg_le_one_ninth k.val) (by norm_num : (1 : ℝ) / 9 < 1))
  omega

lemma dagPolySys_int_mem_P_iff {d m : ℕ} (hd : 1 ≤ d) {src dst : Fin m → Fin (d + 1)} (wt : Fin m → ℤ) (M : ℤ)
    (z : Fin d → ℤ) :
    (fun x => (z x : ℝ)) ∈ (dagPolySys src dst wt M).P ↔
      (∀ e : Fin m, wt e ≤ ∑ x : Fin d, edgeVecZ src dst e x * z x) ∧ z ⟨d - 1, by omega⟩ ≤ M := by
  have hedge : ∀ e : Fin m, edgeVecZ (augSrc src) (augDst dst) e.castSucc = edgeVecZ src dst e := fun e =>
    funext fun _ => by simp [edgeVecZ, augSrc, augDst]
  have hlast : zExt z (Fin.last d) = z ⟨d - 1, by omega⟩ := by
    rw [show Fin.last d = (⟨d - 1, by omega⟩ : Fin d).succ from Fin.ext (by simp; omega), zExt_succ]
  constructor
  · intro hz; refine ⟨fun e => ?_, ?_⟩
    · have he := hz e.castSucc
      simp only [dagPolySys, vdot_edgeVecR_intCast, augWt, Fin.lastCases_castSucc, hedge] at he
      exact (int_ge_sub_pow3_iff _ _ _).mp he
    · have hcap := hz (Fin.last m)
      simp only [dagPolySys, vdot_edgeVecR_intCast, augWt, Fin.lastCases_last] at hcap
      have hle := (int_ge_sub_pow3_iff _ _ _).mp hcap
      rw [sum_edgeVecZ_mul, augSrc, augDst, Fin.lastCases_last, Fin.lastCases_last, zExt_zero, hlast] at hle; omega
  · rintro ⟨he, hcap⟩ k; refine Fin.lastCases ?_ (fun e => ?_) k
    · simp only [dagPolySys, vdot_edgeVecR_intCast, augWt, Fin.lastCases_last]
      rw [int_ge_sub_pow3_iff, sum_edgeVecZ_mul, augSrc, augDst, Fin.lastCases_last, Fin.lastCases_last, zExt_zero, hlast]; omega
    · simp only [dagPolySys, vdot_edgeVecR_intCast, augWt, Fin.lastCases_castSucc, hedge]
      rw [int_ge_sub_pow3_iff]; exact he e

lemma ureach_aug_image_iff {d m : ℕ} (src dst : Fin m → Fin (d + 1)) (T : Finset (Fin m)) (u w : Fin (d + 1)) :
    UReach (augSrc src) (augDst dst) (T.image Fin.castSucc) u w ↔ UReach src dst T u w := by
  constructor
  · rintro ⟨wk, hwk⟩
    suffices ∀ u0 l, IsUWalk (augSrc src) (augDst dst) (T.image Fin.castSucc) u0 w l → UReach src dst T u0 w from this u wk hwk
    intro u0 l; induction l generalizing u0 with
    | nil => intro h; subst h; exact UReach.refl src dst T u0
    | cons hd_l _ ih =>
      rcases hd_l with ⟨k, b⟩; intro hs
      rcases mem_image.mp (by cases b <;> exact hs.1 : k ∈ T.image Fin.castSucc) with ⟨e, heT, rfl⟩
      have hsrc : augSrc src e.castSucc = src e := by simp [augSrc]
      have hdst : augDst dst e.castSucc = dst e := by simp [augDst]
      cases b <;>
        · rcases ih _ hs.2.2 with ⟨tl', htl'⟩
          first
          | exact ⟨(e, false) :: tl', heT, hdst ▸ hs.2.1, hsrc ▸ htl'⟩
          | exact ⟨(e, true) :: tl', heT, hsrc ▸ hs.2.1, hdst ▸ htl'⟩
  · rintro ⟨wk, hwk⟩; refine ⟨wk.map fun p => (p.1.castSucc, p.2), ?_⟩
    induction wk generalizing u with
    | nil => exact hwk
    | cons hd_l _ ih =>
      rcases hd_l with ⟨e, b⟩
      have hsrc : augSrc src e.castSucc = src e := by simp [augSrc]
      have hdst : augDst dst e.castSucc = dst e := by simp [augDst]
      cases b <;>
        first
        | exact ⟨mem_image_of_mem _ hwk.1, hdst.symm ▸ hwk.2.1, hsrc.symm ▸ ih _ hwk.2.2⟩
        | exact ⟨mem_image_of_mem _ hwk.1, hsrc.symm ▸ hwk.2.1, hdst.symm ▸ ih _ hwk.2.2⟩

lemma theoremB {d m : ℕ} (hd : 1 ≤ d)
    (src dst : Fin m → Fin (d + 1)) (wt : Fin m → ℤ)
    (hreach : ∀ v : Fin (d + 1), DReach src dst 0 v ∧ DReach src dst v (Fin.last d))
    (K : ℤ)
    (hK : ∀ (z : Fin d → ℤ), (∀ e : Fin m, wt e ≤ ∑ x : Fin d, edgeVecZ src dst e x * z x) →
      ∀ (S : Finset (Fin m)), NoCycle src dst S → S.card = d →
        (∀ e ∈ S, ∑ x : Fin d, edgeVecZ src dst e x * z x = wt e) →
        z ⟨d - 1, by omega⟩ - ((S.filter fun e => rhoTree src dst S e ⟨d - 1, by omega⟩ = 1).card : ℤ) ≤ K) :
    ∃ R : ℕ, ∀ N : ℤ, (R : ℤ) + K < N → bdiffZ^[R] (dagCountZ hd src dst wt hreach) N = 0 := by
  let idxB : Fin d := ⟨d - 1, by omega⟩
  let cR : Fin d → ℝ := fun x => (cVec d x : ℝ)
  let asrc := augSrc src; let adst := augDst dst
  let vTree (S : Finset (Fin m)) : Fin d → ℝ :=
    fun x => ∑ k ∈ S, (rhoTree src dst S k x : ℝ) * ((wt k : ℝ) - (3 : ℝ) ^ (-(k.val + 2 : ℤ)))
  let oldTrees : Finset (Finset (Fin m)) := univ.filter fun S =>
    NoCycle src dst S ∧ S.card = d ∧ ∀ e : Fin m, (wt e : ℝ) - (3 : ℝ) ^ (-(e.val + 2 : ℤ)) ≤ vdot (edgeVecR src dst e) (vTree S)
  let flipRho {M : ℕ} (s d' : Fin M → Fin (d + 1)) (S : Finset (Fin M)) (k : Fin M) : Fin d → ℤ :=
    if 0 < ∑ x : Fin d, cVec d x * rhoTree s d' S k x then rhoTree s d' S k else fun x => -rhoTree s d' S k x
  let vertShifts (S : Finset (Fin m)) : List ℤ :=
    ((S.filter fun k => rhoTree src dst S k idxB ≠ 0).toList).map fun k => ∑ x : Fin d, lamVec d x * flipRho src dst S k x
  let ls : List ℤ := oldTrees.toList.flatMap vertShifts
  refine ⟨ls.length, fun N hN => ?_⟩
  let pK : ℤ → ℤ → ℤ := fun N' L' => (((dagSlice_finite hd wt hreach N').toFinset.filter fun z => ∑ x : Fin d, lamVec d x * z x = L').card : ℤ)
  have hpK_sums : SumsTo pK (dagCountZ hd src dst wt hreach) := fun N' => by
    let sl := (dagSlice_finite hd wt hreach N').toFinset
    let B : ℤ := ∑ z ∈ sl, |∑ x : Fin d, lamVec d x * z x|
    refine ⟨B, sum_nonneg fun _ _ => abs_nonneg _, fun L' hL' => by
      have hem : sl.filter (fun z => ∑ x : Fin d, lamVec d x * z x = L') = ∅ := by
        ext z; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hz, rfl⟩
        linarith [single_le_sum (f := fun w : Fin d → ℤ => |∑ x : Fin d, lamVec d x * w x|) (fun _ _ => abs_nonneg _) hz]
      simp only [pK, sl, hem, card_empty, Nat.cast_zero], ?_⟩
    simp only [dagCountZ, pK]; rw [← Nat.cast_sum]; congr 1
    rw [← card_biUnion (fun _ _ _ _ hab => disjoint_left.mpr fun _ h1 h2 => hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
    congr 1; ext z; simp only [mem_biUnion, mem_Icc, mem_filter]
    exact ⟨fun hz => ⟨_, abs_le.mp (single_le_sum (f := fun w : Fin d → ℤ => |∑ x : Fin d, lamVec d x * w x|) (fun _ _ => abs_nonneg _) hz), hz, rfl⟩,
           fun ⟨_, _, hz, _⟩ => hz⟩
  rcases sumsTo_applyDiffs ls hpK_sums N with ⟨_, _, _, hsum_N⟩
  rw [hsum_N]; refine sum_eq_zero fun L_fin _ => ?_
  let Psys := dagPolySys src dst wt N
  have hbdd := dagPolySys_isBounded hd wt hreach N
  have hsimp := dagPolySys_isSimple src dst wt N
  have hgen := dagPolySys_isGeneric src dst wt N
  let zStar (v : Fin d → ℝ) : Fin d → ℤ := fun x => ∑ k ∈ Psys.Iact v, rhoTree asrc adst (Psys.Iact v) k x * augWt wt N k
  let dNv (v : Fin d → ℝ) (k : Fin (m + 1)) : ℤ := flipRho asrc adst (Psys.Iact v) k idxB
  let dLv (v : Fin d → ℝ) (k : Fin (m + 1)) : ℤ := ∑ x : Fin d, lamVec d x * flipRho asrc adst (Psys.Iact v) k x
  let z0v (v : Fin d → ℝ) : Fin d → ℤ := fun x => zStar v x + ∑ k ∈ Psys.Ineg hsimp cR v, flipRho asrc adst (Psys.Iact v) k x
  have hpos_iff : ∀ v (hv : Psys.IsVert v), ∀ k ∈ Psys.Iact v,
      k ∈ Psys.Ipos hsimp cR v ↔ 0 < ∑ x : Fin d, cVec d x * rhoTree asrc adst (Psys.Iact v) k x := fun v hv k hk => by
    simp only [PolySys.Ipos, mem_filter, hk, true_and]
    rw [show Psys.rho hsimp v k = _ from dagPolySys_rho_eq src dst wt N hv hk, show cR = _ from rfl, vdot_intCast]; exact_mod_cast Iff.rfl
  have hneg_iff : ∀ v (hv : Psys.IsVert v), ∀ k ∈ Psys.Iact v,
      k ∈ Psys.Ineg hsimp cR v ↔ ¬ (0 < ∑ x : Fin d, cVec d x * rhoTree asrc adst (Psys.Iact v) k x) := fun v hv k hk => by
    simp only [PolySys.Ineg, mem_filter, hk, true_and]
    have hne := hgen v hv k hk
    rw [show Psys.rho hsimp v k = _ from dagPolySys_rho_eq src dst wt N hv hk, vdot_intCast] at hne
    rw [show Psys.rho hsimp v k = _ from dagPolySys_rho_eq src dst wt N hv hk, show cR = _ from rfl, vdot_intCast]
    have hneZ : ∑ x : Fin d, cVec d x * rhoTree asrc adst (Psys.Iact v) k x ≠ 0 := by exact_mod_cast hne
    have hlt : ((∑ x : Fin d, cVec d x * rhoTree asrc adst (Psys.Iact v) k x : ℤ) : ℝ) < 0 ↔
        ∑ x : Fin d, cVec d x * rhoTree asrc adst (Psys.Iact v) k x < 0 := by exact_mod_cast Iff.rfl
    rw [hlt]; omega
  have hv_props : ∀ v ∈ Psys.vertSet hsimp,
      (∀ k ∈ Psys.Iact v, dNv v k = 0 ∨ dNv v k = 1) ∧ (∀ k ∈ Psys.Iact v, dNv v k = 0 → 1 ≤ dLv v k) := by
    intro v hv_mem; have hv := (Psys.mem_vertSet hsimp v).mp hv_mem
    refine ⟨fun k _ => ?_, fun k hk hd0 => ?_⟩
    · have hvals := rhoTree_vals asrc adst (Psys.Iact v) k
      rcases hvals idxB with hm1 | h0 | h1
      · exact Or.inr (by simp [dNv, flipRho, not_lt.mpr (le_of_lt (cVec_dot_neg_of_last hd _ hvals hm1)), hm1])
      · exact Or.inl (by simp only [dNv, flipRho]; split_ifs <;> simp [h0])
      · exact Or.inr (by simp [dNv, flipRho, cVec_dot_pos_of_last hd _ hvals h1, h1])
    · have hlast0 : rhoTree asrc adst (Psys.Iact v) k idxB = 0 := by
        simp only [dNv, flipRho] at hd0; split_ifs at hd0 <;> [exact hd0; (dsimp at hd0; omega)]
      have heq_lam := cVec_dot_eq_lam_of_last_zero hd _ hlast0
      have hne0 : ∑ x : Fin d, cVec d x * rhoTree asrc adst (Psys.Iact v) k x ≠ 0 := by
        have h := hgen v hv k hk; rw [dagPolySys_rho_eq src dst wt N hv hk, vdot_intCast] at h; exact_mod_cast h
      simp only [dLv, flipRho]; split_ifs with hpos
      · rw [← heq_lam]; omega
      · simp only [mul_neg, sum_neg_distrib]; rw [← heq_lam]; omega
  let aVert (v : Fin d → ℝ) (N' L' : ℤ) : ℤ :=
    if hv : v ∈ Psys.vertSet hsimp then
      coneCount (dNv v) (dLv v) (z0v v idxB) (∑ x : Fin d, lamVec d x * z0v v x) (Psys.Iact v) (hv_props v hv).1 (hv_props v hv).2 N' L'
    else 0
  have hdot_zStar_all : ∀ v (hv_mem : v ∈ Psys.vertSet hsimp), ∀ k ∈ Psys.Iact v,
      ∑ x : Fin d, edgeVecZ asrc adst k x * zStar v x = augWt wt N k := fun v hv_mem k hk => by
    have hnc := dagPolySys_noCycle_Iact src dst wt N ((Psys.mem_vertSet hsimp v).mp hv_mem).1
    have hfac : ∀ j, ∑ x : Fin d, edgeVecZ asrc adst k x * (rhoTree asrc adst (Psys.Iact v) j x * augWt wt N j) =
        (∑ x : Fin d, edgeVecZ asrc adst k x * rhoTree asrc adst (Psys.Iact v) j x) * augWt wt N j := fun _ => by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    simp only [zStar, mul_sum]; rw [sum_comm, sum_eq_single k]
    · rw [hfac, rhoTree_dualZ hnc hk hk]; simp
    · intro j hj hjk; rw [hfac, rhoTree_dualZ hnc hj hk]; simp [Ne.symm hjk]
    · exact fun h => absurd hk h
  have hv_cone_bij : ∀ v (hv_mem : v ∈ Psys.vertSet hsimp) (N' L' : ℤ),
      ∃ Fv : Finset (Fin d → ℤ),
        (∀ z : Fin d → ℤ, z ∈ Fv ↔ (fun x => (z x : ℝ)) ∈ Psys.Ksharp hsimp cR v ∧ z idxB = N' ∧ ∑ x : Fin d, lamVec d x * z x = L') ∧
        (Fv.card : ℤ) = aVert v N' L' := by
    intro v hv_mem N' L'; have hv := (Psys.mem_vertSet hsimp v).mp hv_mem
    have hnc := dagPolySys_noCycle_Iact src dst wt N hv.1
    let mkZ (a : {k : Fin (m + 1) // k ∈ Psys.Iact v} → ℕ) : Fin d → ℤ :=
      fun x => z0v v x + ∑ k : {k : Fin (m + 1) // k ∈ Psys.Iact v}, (a k : ℤ) * flipRho asrc adst (Psys.Iact v) k.1 x
    have hL_eq : ∀ a, ∑ x : Fin d, lamVec d x * mkZ a x =
        (∑ x : Fin d, lamVec d x * z0v v x) + ∑ k : {k : Fin (m + 1) // k ∈ Psys.Iact v}, (a k : ℤ) * dLv v k.1 := fun a => by
      simp only [mkZ, mul_add, sum_add_distrib]; congr 1; simp only [mul_sum, dLv]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have hdot_mkZ : ∀ a (j : Fin (m + 1)) (hj : j ∈ Psys.Iact v),
        ∑ x : Fin d, edgeVecZ asrc adst j x * mkZ a x =
          if j ∈ Psys.Ipos hsimp cR v then augWt wt N j + (a ⟨j, hj⟩ : ℤ) else augWt wt N j - 1 - (a ⟨j, hj⟩ : ℤ) := by
      intro a j hj
      have hdot_flip : ∀ k ∈ Psys.Iact v, ∑ x : Fin d, edgeVecZ asrc adst j x * flipRho asrc adst (Psys.Iact v) k x =
          if j = k then (if k ∈ Psys.Ipos hsimp cR v then 1 else -1) else 0 := fun k hk => by
        simp only [flipRho, ← hpos_iff v hv k hk]; by_cases hpos : k ∈ Psys.Ipos hsimp cR v
        · simp only [hpos, ↓reduceIte]; exact rhoTree_dualZ hnc hk hj
        · simp only [hpos, ↓reduceIte, mul_neg, sum_neg_distrib]; rw [rhoTree_dualZ hnc hk hj]; split_ifs <;> ring
      have h1 : ∑ x : Fin d, edgeVecZ asrc adst j x * z0v v x = augWt wt N j + (if j ∈ Psys.Ineg hsimp cR v then -1 else 0) := by
        simp only [z0v, mul_add, sum_add_distrib, hdot_zStar_all v hv_mem j hj]; congr 1; simp only [mul_sum]; rw [sum_comm]
        have hcongr : ∑ k ∈ Psys.Ineg hsimp cR v, ∑ x : Fin d, edgeVecZ asrc adst j x * flipRho asrc adst (Psys.Iact v) k x =
            ∑ k ∈ Psys.Ineg hsimp cR v, (if j = k then (-1 : ℤ) else 0) := sum_congr rfl fun k hk => by
          have hkI := (mem_filter.mp hk).1; rw [hdot_flip k hkI]
          simp [show k ∉ Psys.Ipos hsimp cR v from by rw [hpos_iff v hv k hkI]; exact (hneg_iff v hv k hkI).mp hk]
        rw [hcongr]; simp
      have h2 : ∑ x : Fin d, edgeVecZ asrc adst j x * ∑ k : {k : Fin (m + 1) // k ∈ Psys.Iact v}, (a k : ℤ) * flipRho asrc adst (Psys.Iact v) k.1 x =
          (a ⟨j, hj⟩ : ℤ) * (if j ∈ Psys.Ipos hsimp cR v then 1 else -1) := by
        have hfac : ∀ k : {k : Fin (m + 1) // k ∈ Psys.Iact v},
            ∑ x : Fin d, edgeVecZ asrc adst j x * ((a k : ℤ) * flipRho asrc adst (Psys.Iact v) k.1 x) =
            (a k : ℤ) * ∑ x : Fin d, edgeVecZ asrc adst j x * flipRho asrc adst (Psys.Iact v) k.1 x := fun _ => by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        simp only [mul_sum]; rw [sum_comm, sum_eq_single ⟨j, hj⟩]
        · rw [hfac, hdot_flip j hj]; simp
        · intro k _ hne; rw [hfac, hdot_flip k.1 k.2]; simp [show j ≠ k.1 from fun h => hne (Subtype.ext h.symm)]
        · exact fun h => absurd (mem_univ _) h
      simp only [mkZ, mul_add, sum_add_distrib, h1, h2]
      by_cases hp : j ∈ Psys.Ipos hsimp cR v
      · simp [hp, show j ∉ Psys.Ineg hsimp cR v from by rw [hneg_iff v hv j hj]; exact not_not.mpr ((hpos_iff v hv j hj).mp hp)]
      · simp [hp, (hneg_iff v hv j hj).mpr (mt (hpos_iff v hv j hj).mpr hp)]; ring
    let Sfin := (coneFib_finite (z0v v idxB) (∑ x : Fin d, lamVec d x * z0v v x) (hv_props v hv_mem).1 (hv_props v hv_mem).2 N' L').toFinset
    refine ⟨Sfin.image mkZ, fun z => ?_, ?_⟩
    · rw [mem_image]; constructor
      · rintro ⟨a, ha, rfl⟩; rw [Set.Finite.mem_toFinset] at ha
        refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, by simpa [mkZ, dNv] using ha.1, by rw [hL_eq]; exact ha.2⟩
        · have hjI := (mem_filter.mp hj).1; simp only [Psys, dagPolySys, vdot_edgeVecR_intCast]
          rw [int_ge_sub_pow3_iff, hdot_mkZ a j hjI]; simp [hj]
        · have hjI := (mem_filter.mp hj).1
          have hnp : j ∉ Psys.Ipos hsimp cR v := by rw [hpos_iff v hv j hjI]; exact (hneg_iff v hv j hjI).mp hj
          simp only [Psys, dagPolySys, vdot_edgeVecR_intCast]
          rw [int_lt_sub_pow3_iff, hdot_mkZ a j hjI]; simp [hnp]; omega
      · rintro ⟨⟨hKp, hKn⟩, hzN, hzL⟩
        let a : {k : Fin (m + 1) // k ∈ Psys.Iact v} → ℕ := fun k =>
          if k.1 ∈ Psys.Ipos hsimp cR v then ((∑ x : Fin d, edgeVecZ asrc adst k.1 x * z x) - augWt wt N k.1).toNat
          else (augWt wt N k.1 - 1 - ∑ x : Fin d, edgeVecZ asrc adst k.1 x * z x).toNat
        have hmk : mkZ a = z := by
          have hR : (fun x => (mkZ a x : ℝ)) - (fun x => (z x : ℝ)) = 0 :=
            Psys.vec_eq_zero_of_orth_Iact hsimp hv fun j hj => by
              rw [vdot_sub_right]; simp only [Psys, dagPolySys, vdot_edgeVecR_intCast]; rw [hdot_mkZ a j hj]
              by_cases hp : j ∈ Psys.Ipos hsimp cR v
              · have hge := hKp j hp; simp only [Psys, dagPolySys, vdot_edgeVecR_intCast] at hge
                have := (int_ge_sub_pow3_iff _ _ _).mp hge; simp only [hp, ↓reduceIte, a]
                rw [Int.toNat_of_nonneg (by dsimp only [asrc, adst]; omega)]; push_cast; ring
              · have hlt := hKn j ((hneg_iff v hv j hj).mpr (mt (hpos_iff v hv j hj).mpr hp))
                simp only [Psys, dagPolySys, vdot_edgeVecR_intCast] at hlt
                have := (int_lt_sub_pow3_iff _ _ _).mp hlt; simp only [hp, ↓reduceIte, a]
                rw [Int.toNat_of_nonneg (by dsimp only [asrc, adst]; omega)]; push_cast; ring
          exact funext fun x => by have := congrFun hR x; simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this; exact_mod_cast this
        exact ⟨a, (Set.Finite.mem_toFinset _).mpr ⟨by simpa [mkZ, dNv, hzN] using congrFun hmk idxB, by rw [← hL_eq, hmk]; exact hzL⟩, hmk⟩
    · simp only [aVert, hv_mem, ↓reduceDIte, coneCount]; congr 1
      refine card_image_of_injective Sfin fun a1 a2 heq => funext fun ⟨k, hkI⟩ => ?_
      have hk := hdot_mkZ a1 k hkI; rw [heq, hdot_mkZ a2 k hkI] at hk
      split_ifs at hk <;> exact_mod_cast (by omega : (a1 ⟨k, hkI⟩ : ℤ) = (a2 ⟨k, hkI⟩ : ℤ))
  let pN : ℤ → ℤ → ℤ := fun N' L' => if N' ≤ N then pK N' L' else 0
  have hpN_eq : ∀ N' L', pN N' L' = ∑ v ∈ Psys.vertSet hsimp, (-1 : ℤ) ^ (Psys.Ineg hsimp cR v).card * aVert v N' L' := by
    intro N' L'
    choose Fv hFv_mem hFv_card using fun v (hv : v ∈ Psys.vertSet hsimp) => hv_cone_bij v hv N' L'
    let Fp : Finset (Fin d → ℤ) := if N' ≤ N then (dagSlice_finite hd wt hreach N').toFinset.filter fun z => ∑ x : Fin d, lamVec d x * z x = L' else ∅
    have hFp_mem : ∀ z : Fin d → ℤ, z ∈ Fp ↔ (fun x => (z x : ℝ)) ∈ Psys.P ∧ z idxB = N' ∧ ∑ x : Fin d, lamVec d x * z x = L' := fun z => by
      rw [dagPolySys_int_mem_P_iff hd wt N z]
      by_cases hle : N' ≤ N
      · simp only [Fp, hle, ↓reduceIte, mem_filter, Set.Finite.mem_toFinset, dagSlice]
        exact ⟨fun ⟨⟨he, hB⟩, hL⟩ => ⟨⟨he, hB.symm ▸ hle⟩, hB, hL⟩, fun ⟨⟨he, _⟩, hB, hL⟩ => ⟨⟨he, hB⟩, hL⟩⟩
      · simp only [Fp, hle, ↓reduceIte, notMem_empty, false_iff]; rintro ⟨⟨_, hle'⟩, hB, _⟩; exact hle (hB ▸ hle')
    let Fall : Finset (Fin d → ℤ) := Fp ∪ (Psys.vertSet hsimp).attach.biUnion fun v => Fv v.1 v.2
    have hfib_all : ∀ z ∈ Fall, z idxB = N' ∧ ∑ x : Fin d, lamVec d x * z x = L' := fun z hz => by
      rcases mem_union.mp hz with h1 | h2
      · exact ((hFp_mem z).mp h1).2
      · rcases mem_biUnion.mp h2 with ⟨w, _, hwz⟩; exact ((hFv_mem w.1 w.2 z).mp hwz).2
    have hsum_ind := sum_congr (s₁ := Fall) rfl fun z _ =>
      lawrence_indicator Psys cR hbdd hsimp hgen (fun x => (z x : ℝ)) (dagPolySys_int_off_hyperplanes wt N z)
    have hLHS : ∑ z ∈ Fall, (if (fun x => (z x : ℝ)) ∈ Psys.P then (1 : ℤ) else 0) = pN N' L' := by
      rw [← (show (Fp.card : ℤ) = pN N' L' by by_cases hle : N' ≤ N <;> simp [Fp, pN, pK, hle]),
          show (Fp.card : ℤ) = ∑ _z ∈ Fp, (1 : ℤ) by simp]
      exact (sum_subset subset_union_left fun z hz hnot => by
        simp [show (fun x => (z x : ℝ)) ∉ Psys.P from fun hP => hnot ((hFp_mem z).mpr ⟨hP, (hfib_all z hz).1, (hfib_all z hz).2⟩)]).symm.trans
        (sum_congr rfl fun z hz => by simp [((hFp_mem z).mp hz).1])
    have hRHS : ∑ z ∈ Fall, ∑ v ∈ Psys.vertSet hsimp, (-1 : ℤ) ^ (Psys.Ineg hsimp cR v).card *
          (if (fun x => (z x : ℝ)) ∈ Psys.Ksharp hsimp cR v then 1 else 0) =
        ∑ v ∈ Psys.vertSet hsimp, (-1 : ℤ) ^ (Psys.Ineg hsimp cR v).card * aVert v N' L' := by
      rw [sum_comm]; refine sum_congr rfl fun v hv => ?_
      rw [← mul_sum, ← hFv_card v hv]; congr 1
      rw [show ((Fv v hv).card : ℤ) = ∑ _z ∈ Fv v hv, (1 : ℤ) by simp]
      exact (sum_subset (fun z hz => mem_union_right _ (mem_biUnion.mpr ⟨⟨v, hv⟩, mem_attach _ _, hz⟩)) fun z hz hnot => by
        simp [show (fun x => (z x : ℝ)) ∉ Psys.Ksharp hsimp cR v from fun hK' => hnot ((hFv_mem v hv z).mpr ⟨hK', (hfib_all z hz).1, (hfib_all z hz).2⟩)]).symm.trans
        (sum_congr rfl fun z hz => by simp [((hFv_mem v hv z).mp hz).1])
    rw [← hLHS, hsum_ind, hRHS]
  rw [applyDiffs_eq_of_eq_le ls pK pN N (fun _ _ hle => by simp [pN, hle]) N L_fin (le_refl N),
      show pN = fun N' L' => ∑ v ∈ Psys.vertSet hsimp, (-1 : ℤ) ^ (Psys.Ineg hsimp cR v).card * aVert v N' L' from funext fun _ => funext fun _ => hpN_eq _ _,
      applyDiffs_sum]
  refine sum_eq_zero fun v hv_mem => ?_; rw [applyDiffs_smul]; dsimp only
  suffices applyDiffs ls (aVert v) N L_fin = 0 by rw [this, mul_zero]
  have hv := (Psys.mem_vertSet hsimp v).mp hv_mem
  have hnc := dagPolySys_noCycle_Iact src dst wt N hv.1
  rw [show aVert v = coneCount (dNv v) (dLv v) (z0v v idxB) (∑ x : Fin d, lamVec d x * z0v v x) (Psys.Iact v) (hv_props v hv_mem).1 (hv_props v hv_mem).2 from
    funext fun _ => funext fun _ => by simp [aVert, hv_mem]]
  have hlast_eq : idxB.succ = Fin.last d := Fin.ext (by simp [idxB]; omega)
  by_cases hcap : Fin.last m ∈ Psys.Iact v
  · have hdot_cap : ∑ x : Fin d, edgeVecZ asrc adst (Fin.last m) x * zStar v x = -N := by
      simpa [augWt] using hdot_zStar_all v hv_mem (Fin.last m) hcap
    have hzStar_N : zStar v idxB = N := by
      rw [sum_edgeVecZ_mul, show asrc (Fin.last m) = Fin.last d by simp [asrc, augSrc],
          show adst (Fin.last m) = 0 by simp [adst, augDst], zExt_zero, ← hlast_eq, zExt_succ] at hdot_cap; omega
    have hrho_cap : rhoTree asrc adst (Psys.Iact v) (Fin.last m) idxB = -1 := by
      have hnot : ¬ UReach asrc adst ((Psys.Iact v).erase (Fin.last m)) (Fin.last d) 0 := by simpa [asrc, adst, augSrc, augDst] using hnc (Fin.last m) hcap
      unfold rhoTree; simp only [asrc, augSrc, Fin.lastCases_last, hlast_eq, hnot, ↓reduceIte, UReach.refl]
    have hcap_neg : Fin.last m ∈ Psys.Ineg hsimp cR v := (hneg_iff v hv (Fin.last m) hcap).mpr
      (not_lt.mpr (le_of_lt (cVec_dot_neg_of_last hd _ (rhoTree_vals _ _ _ _) hrho_cap)))
    have hrho_other : ∀ k ∈ Psys.Iact v, k ≠ Fin.last m → rhoTree asrc adst (Psys.Iact v) k idxB = 0 := fun k _ hne => by
      have hlink : UReach asrc adst ((Psys.Iact v).erase k) (Fin.last d) 0 := by
        simpa [asrc, adst, augSrc, augDst] using UReach.edge (src := asrc) (dst := adst) (mem_erase.mpr ⟨hne.symm, hcap⟩)
      unfold rhoTree; rw [hlast_eq]
      simp only [show UReach asrc adst ((Psys.Iact v).erase k) (asrc k) (Fin.last d) ↔ UReach asrc adst ((Psys.Iact v).erase k) (asrc k) 0 from
        ⟨fun h => h.trans hlink, fun h => h.trans hlink.symm⟩]; split_ifs <;> rfl
    have hz0_eq : z0v v idxB = N + 1 := by
      simp only [z0v, hzStar_N]; rw [sum_eq_single (Fin.last m)]
      · simp [flipRho, not_lt.mpr (le_of_lt (cVec_dot_neg_of_last hd _ (rhoTree_vals _ _ _ _) hrho_cap)), hrho_cap]
      · intro k hk hne; have h0 := hrho_other k (mem_filter.mp hk).1 hne; simp only [flipRho]; split_ifs <;> simp [h0]
      · exact fun h => absurd hcap_neg h
    exact applyDiffs_eq_zero_of_lower ls _ N (fun _ _ _ => coneCount_eq_zero_of_lt _ _ (by omega)) N L_fin (le_refl N)
  · let S : Finset (Fin m) := univ.filter fun e => e.castSucc ∈ Psys.Iact v
    have hIact_eq : Psys.Iact v = S.image Fin.castSucc := by
      ext k; refine Fin.lastCases ?_ (fun e => ?_) k
      · simp only [hcap, mem_image, false_iff, not_exists, not_and]; exact fun e _ => Fin.castSucc_ne_last e
      · simp only [S, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨e, h, rfl⟩, fun ⟨_, he', heq⟩ => Fin.castSucc_injective m heq ▸ he'⟩
    have hS_card : S.card = d := by have := hv.2; rwa [hIact_eq, card_image_of_injective _ (Fin.castSucc_injective m)] at this
    have herase : ∀ e : Fin m, (Psys.Iact v).erase e.castSucc = (S.erase e).image Fin.castSucc := fun e => by
      rw [hIact_eq]; ext k; simp only [mem_erase, mem_image]; constructor
      · rintro ⟨hne, e', he', rfl⟩; exact ⟨e', ⟨fun h => hne (by subst h; rfl), he'⟩, rfl⟩
      · rintro ⟨e', ⟨hne, he'⟩, rfl⟩; exact ⟨fun h => hne (Fin.castSucc_injective m h), e', he', rfl⟩
    have hS_nc : NoCycle src dst S := fun e he hr =>
      hnc e.castSucc (hIact_eq ▸ mem_image_of_mem _ he) (by
        rw [herase]; simpa [asrc, adst, augSrc, augDst] using (ureach_aug_image_iff src dst (S.erase e) (src e) (dst e)).mpr hr)
    have hrho_S : ∀ e : Fin m, rhoTree asrc adst (Psys.Iact v) e.castSucc = rhoTree src dst S e := fun e => funext fun x => by
      unfold rhoTree; rw [herase]; simp only [asrc, adst, augSrc, Fin.lastCases_castSucc, ureach_aug_image_iff]
    have ha_cast : ∀ e : Fin m, edgeVecR (augSrc src) (augDst dst) e.castSucc = edgeVecR src dst e := fun e =>
      funext fun _ => by simp [edgeVecR, edgeVecZ, augSrc, augDst]
    have hv_eq_vTree : v = vTree S := by
      rw [← sub_eq_zero]; refine Psys.vec_eq_zero_of_orth_Iact hsimp hv fun k hk => ?_
      rw [hIact_eq] at hk; rcases mem_image.mp hk with ⟨e, he, rfl⟩; rw [vdot_sub_right]
      have heI : e.castSucc ∈ Psys.Iact v := hIact_eq ▸ mem_image_of_mem Fin.castSucc he
      have hvk : vdot (Psys.a e.castSucc) v = (wt e : ℝ) - (3 : ℝ) ^ (-(e.val + 2 : ℤ)) := by
        simpa [Psys, dagPolySys, augWt] using (mem_filter.mp heI).2
      have hvt : vdot (Psys.a e.castSucc) (vTree S) = (wt e : ℝ) - (3 : ℝ) ^ (-(e.val + 2 : ℤ)) := by
        change vdot (edgeVecR (augSrc src) (augDst dst) e.castSucc) (vTree S) = _; rw [ha_cast]
        rw [show vTree S = ∑ j ∈ S, ((wt j : ℝ) - (3 : ℝ) ^ (-(j.val + 2 : ℤ))) • (fun x => (rhoTree src dst S j x : ℝ)) from
          funext fun _ => by simp only [vTree, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact sum_congr rfl fun _ _ => mul_comm _ _,
          vdot_sum_right, sum_eq_single e]
        · rw [vdot_smul_right, rhoTree_dualR hS_nc he he]; simp
        · intro j hj hje; rw [vdot_smul_right, rhoTree_dualR hS_nc hj he]; simp [Ne.symm hje]
        · exact fun h => absurd he h
      rw [hvk, hvt, sub_self]
    have hS_old : S ∈ oldTrees := mem_filter.mpr ⟨mem_univ _, hS_nc, hS_card, fun e => by
      rw [← hv_eq_vTree]; simpa [Psys, dagPolySys, augWt, ha_cast] using hv.1 e.castSucc⟩
    have hzStar_diff : ∀ x : Fin d, |v x - (zStar v x : ℝ)| < (1 : ℝ) / 6 := fun x => by
      have hexp := congrFun (Psys.expand_in_rho hsimp hv (v - fun y => (zStar v y : ℝ))) x
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp
      have hsum_eq : v x - (zStar v x : ℝ) = ∑ k : Fin (m + 1),
          ((if k ∈ Psys.Iact v then -rhoTree asrc adst (Psys.Iact v) k x else 0 : ℤ) : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ)) := by
        rw [hexp, show ∑ k ∈ Psys.Iact v, vdot (Psys.a k) (v - fun y => (zStar v y : ℝ)) * Psys.rho hsimp v k x =
            ∑ k ∈ Psys.Iact v, ((if k ∈ Psys.Iact v then -rhoTree asrc adst (Psys.Iact v) k x else 0 : ℤ) : ℝ) * (3 : ℝ) ^ (-(k.val + 2 : ℤ)) from
          sum_congr rfl fun k hk => by
            have h1 : vdot (Psys.a k) v = (augWt wt N k : ℝ) - (3 : ℝ) ^ (-(k.val + 2 : ℤ)) := (mem_filter.mp hk).2
            have h2 : vdot (Psys.a k) (fun y => (zStar v y : ℝ)) = (augWt wt N k : ℝ) := by
              simp only [Psys, dagPolySys, vdot_edgeVecR_intCast]; exact_mod_cast hdot_zStar_all v hv_mem k hk
            rw [vdot_sub_right, h1, h2, show Psys.rho hsimp v k = _ from dagPolySys_rho_eq src dst wt N hv hk]
            simp only [hk, ↓reduceIte, Int.cast_neg]; ring]
        exact sum_subset (subset_univ _) fun k _ hk => by simp [hk]
      rw [hsum_eq]; exact balanced_ternary_inv_lt _ fun k => by
        split_ifs <;> [rcases rhoTree_vals asrc adst (Psys.Iact v) k x with h | h | h <;> simp [h]; simp]
    have hzStar_feas : ∀ e : Fin m, wt e ≤ ∑ x : Fin d, edgeVecZ src dst e x * zStar v x := fun e => by
      have hve' : (wt e : ℝ) - (3 : ℝ) ^ (-(e.val + 2 : ℤ)) ≤ vdot (edgeVecR src dst e) v := by
        simpa [Psys, dagPolySys, augWt, ha_cast] using hv.1 e.castSucc
      have hbd : ∀ u : Fin (d + 1), |zExt (v - fun x => (zStar v x : ℝ)) u| < (1 : ℝ) / 6 := fun u => by
        by_cases hu : u.val = 0
        · obtain rfl : u = 0 := Fin.ext hu; rw [zExt_zero, abs_zero]; norm_num
        · rw [show u = (⟨u.val - 1, by omega⟩ : Fin d).succ from Fin.ext (by simp; omega), zExt_succ]; exact hzStar_diff _
      have hdiff : |vdot (edgeVecR src dst e) v - ((∑ x : Fin d, edgeVecZ src dst e x * zStar v x : ℤ) : ℝ)| < (1 : ℝ) / 3 := by
        rw [← vdot_edgeVecR_intCast, ← vdot_sub_right, vdot_edgeVecR]
        linarith [abs_sub (zExt (v - fun x => (zStar v x : ℝ)) (dst e)) (zExt (v - fun x => (zStar v x : ℝ)) (src e)), hbd (dst e), hbd (src e)]
      have hpow : (3 : ℝ) ^ (-(e.val + 2 : ℤ)) < (1 : ℝ) / 6 := lt_of_le_of_lt (zpow_three_neg_le_one_ninth e.val) (by norm_num)
      have hgt : ((wt e - 1 : ℤ) : ℝ) < ((∑ x : Fin d, edgeVecZ src dst e x * zStar v x : ℤ) : ℝ) := by
        rw [Int.cast_sub, Int.cast_one]; linarith [abs_lt.mp hdiff]
      have : wt e - 1 < ∑ x : Fin d, edgeVecZ src dst e x * zStar v x := by exact_mod_cast hgt
      omega
    have hzStar_tight : ∀ e ∈ S, ∑ x : Fin d, edgeVecZ src dst e x * zStar v x = wt e := fun e he => by
      simpa [edgeVecZ, asrc, adst, augSrc, augDst, augWt] using hdot_zStar_all v hv_mem e.castSucc (hIact_eq ▸ mem_image_of_mem _ he)
    have hK_v := hK (zStar v) hzStar_feas S hS_nc hS_card hzStar_tight
    rcases List.append_of_mem (mem_toList.mpr hS_old) with ⟨pL, qL, hlist_eq⟩
    let restL : List ℤ := (pL ++ qL).flatMap vertShifts
    have hperm_ls : ls.Perm (vertShifts S ++ restL) := by
      have hp1 : oldTrees.toList.Perm (S :: (pL ++ qL)) := by rw [hlist_eq]; exact List.perm_middle
      simpa [ls, restL] using hp1.flatMap (fun _ _ => List.Perm.refl _)
    let lVert : List (Fin (m + 1)) := ((S.filter fun e => rhoTree src dst S e idxB ≠ 0).toList).map Fin.castSucc
    have hmap_eq : lVert.map (dLv v) = vertShifts S := by
      simp only [lVert, List.map_map, vertShifts]; exact List.map_congr_left fun e _ => by simp [dLv, flipRho, hrho_S e]
    rw [applyDiffs_perm hperm_ls, applyDiffs_append, ← hmap_eq, applyDiffs_coneCount_vert (Psys.Iact v) _ _ lVert
      ((nodup_toList _).map (Fin.castSucc_injective m)) fun k hk => by
        rcases List.mem_map.mp hk with ⟨e, he, rfl⟩; rw [mem_toList, mem_filter] at he
        have heI : e.castSucc ∈ Psys.Iact v := hIact_eq ▸ mem_image_of_mem _ he.1
        refine ⟨heI, (hv_props v hv_mem).1 e.castSucc heI |>.resolve_left fun h0 => ?_⟩
        simp only [dNv, flipRho, hrho_S e] at h0; split_ifs at h0 <;> [exact he.2 h0; (dsimp at h0; exact he.2 (by omega))]]
    have hhoriz : ∀ k ∈ (Psys.Iact v) \ lVert.toFinset, dNv v k = 0 := fun k hk => by
      rw [mem_sdiff] at hk; rcases mem_image.mp (hIact_eq ▸ hk.1) with ⟨e, heS, rfl⟩
      have hnot : rhoTree src dst S e idxB = 0 := by
        by_contra hne0; exact hk.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, mem_toList.mpr (mem_filter.mpr ⟨heS, hne0⟩), rfl⟩))
      simp only [dNv, flipRho, hrho_S e]; split_ifs <;> simp [hnot]
    have hlen_eq : (ls.length : ℤ) = (lVert.length : ℤ) + (restL.length : ℤ) := by
      have h1 := hperm_ls.length_eq; rw [List.length_append, ← hmap_eq, List.length_map] at h1; exact_mod_cast h1
    have hcard_vert : lVert.length = (S.filter fun e => rhoTree src dst S e idxB = 1).card + (S.filter fun e => rhoTree src dst S e idxB = -1).card := by
      simp only [lVert, List.length_map, length_toList]
      rw [← card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
      congr 1; ext e; simp only [mem_filter, mem_union]
      exact ⟨fun ⟨he, hne⟩ => by rcases rhoTree_vals src dst S e idxB with hm1 | h0 | h1 <;> [exact Or.inr ⟨he, hm1⟩; exact absurd h0 hne; exact Or.inl ⟨he, h1⟩],
             fun h => by rcases h with ⟨he, h1⟩ | ⟨he, hm1⟩ <;> exact ⟨he, by omega⟩⟩
    have hz0_B : z0v v idxB = zStar v idxB + ((S.filter fun e => rhoTree src dst S e idxB = -1).card : ℤ) := by
      simp only [z0v]; congr 1
      have hsum_eq : ∑ k ∈ Psys.Ineg hsimp cR v, flipRho asrc adst (Psys.Iact v) k idxB =
          ∑ k ∈ (Psys.Ineg hsimp cR v).filter (fun k => rhoTree asrc adst (Psys.Iact v) k idxB = -1), (1 : ℤ) := by
        rw [← sum_filter_add_sum_filter_not (Psys.Ineg hsimp cR v) (fun k => rhoTree asrc adst (Psys.Iact v) k idxB = -1)]
        have hsum_not : ∑ k ∈ (Psys.Ineg hsimp cR v).filter (fun k => ¬ rhoTree asrc adst (Psys.Iact v) k idxB = -1),
            flipRho asrc adst (Psys.Iact v) k idxB = 0 := sum_eq_zero fun k hk => by
          rw [mem_filter] at hk; have hkI := (mem_filter.mp hk.1).1
          have hnegZ : ¬ (0 < ∑ x : Fin d, cVec d x * rhoTree asrc adst (Psys.Iact v) k x) := (hneg_iff v hv k hkI).mp hk.1
          rcases rhoTree_vals asrc adst (Psys.Iact v) k idxB with hm1 | h0 | h1
          · exact absurd hm1 hk.2
          · simp [flipRho, hnegZ, h0]
          · exact absurd (cVec_dot_pos_of_last hd _ (rhoTree_vals _ _ _ _) h1) hnegZ
        rw [hsum_not, add_zero]
        exact sum_congr rfl fun k hk => by
          rw [mem_filter] at hk
          simp [flipRho, not_lt.mpr (le_of_lt (cVec_dot_neg_of_last hd _ (rhoTree_vals _ _ _ _) hk.2)), hk.2]
      rw [hsum_eq, sum_const, nsmul_eq_mul, mul_one]; congr 1; symm
      exact card_bij (fun e _ => e.castSucc)
        (fun e he => by
          rw [mem_filter] at he; have heI : e.castSucc ∈ Psys.Iact v := hIact_eq ▸ mem_image_of_mem _ he.1
          have hrm1 : rhoTree asrc adst (Psys.Iact v) e.castSucc idxB = -1 := by rw [hrho_S e]; exact he.2
          exact mem_filter.mpr ⟨(hneg_iff v hv e.castSucc heI).mpr (not_lt.mpr (le_of_lt (cVec_dot_neg_of_last hd _ (rhoTree_vals _ _ _ _) hrm1))), hrm1⟩)
        (fun _ _ _ _ h => Fin.castSucc_injective m h)
        (fun k hk => by
          rw [mem_filter] at hk; rcases mem_image.mp (hIact_eq ▸ (mem_filter.mp hk.1).1) with ⟨e, heS, rfl⟩
          exact ⟨e, mem_filter.mpr ⟨heS, by rw [← hrho_S e]; exact hk.2⟩, rfl⟩)
    refine applyDiffs_eq_zero_of_upper restL _ (z0v v idxB) (fun _ _ hgt => coneCount_horiz_eq_zero _ _ (by convert hhoriz) hgt) N L_fin ?_
    change zStar v idxB - ((S.filter fun e => rhoTree src dst S e idxB = 1).card : ℤ) ≤ K at hK_v; omega

end Block3

/-!
# Block 4: Uncontracted Theorem U (`C(g) + m ≤ d(g) + D(g)`)
-/

section Block4

open Finset
open scoped BigOperators Classical

variable {m n : ℕ}

variable (g : HGrid m n)

/-! ## Section 4.1: Dual Graph `G*(g)`, Shortest Distance `π`, Level `Y`, `η̃`, `ṽ`, `fl_t` -/

abbrev DV (m n : ℕ) := Fin m × Fin (n + 1)

def canHoriz (g : HGrid m n) (i c : ℕ) : Prop :=
  i = 0 ∨ i = m - 1 ∨ g.isVTP i c

def vDownWt (g : HGrid m n) (i x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x < n ∧ g.isFlip i (x - 1) then 0 else 1

def DStep (g : HGrid m n) (u v : DV m n) (w : ℕ) : Prop :=
  (u.1 = v.1 ∧ u.2.val + 1 = v.2.val ∧ canHoriz g u.1.val u.2.val ∧ w = 0) ∨
  (u.1 = v.1 ∧ v.2.val + 1 = u.2.val ∧ canHoriz g u.1.val v.2.val ∧ w = 0) ∨
  (u.1.val + 1 = v.1.val ∧ u.2 = v.2 ∧ w = vDownWt g u.1.val u.2.val) ∨
  (v.1.val + 1 = u.1.val ∧ u.2 = v.2 ∧ w = 0)

lemma HGrid.neg_isVTP (i c : ℕ) : g.neg.isVTP i c ↔ g.isVTP i c := by
  simp only [HGrid.isVTP, g.neg_vv]
  exact ⟨fun ⟨h1, h2, h3, hne⟩ => ⟨h1, h2, h3, fun h => hne (by rw [h])⟩,
         fun ⟨h1, h2, h3, hne⟩ => ⟨h1, h2, h3, fun h => hne (by omega)⟩⟩

lemma canHoriz_neg (i c : ℕ) : canHoriz g.neg i c ↔ canHoriz g i c := by
  simp only [canHoriz, g.neg_isVTP]

lemma vDownWt_neg (i x : ℕ) : vDownWt g.neg i x = vDownWt g i x := by
  simp only [vDownWt, g.neg_isFlip]

lemma DStep_neg (u v : DV m n) (w : ℕ) : DStep g.neg u v w ↔ DStep g u v w := by
  simp only [DStep, canHoriz_neg, vDownWt_neg]

def IsDWalk (g : HGrid m n) : List (DV m n) → ℕ → Prop
  | [], _ => False
  | [_], w => w = 0
  | u :: v :: rest, w => ∃ w1 w2, DStep g u v w1 ∧ IsDWalk g (v :: rest) w2 ∧ w = w1 + w2

lemma IsDWalk_neg (p : List (DV m n)) (w : ℕ) :
    IsDWalk g.neg p w ↔ IsDWalk g p w := by
  induction p generalizing w with
  | nil => rfl
  | cons u tl ih => cases tl with | nil => rfl | cons v rest => simp only [IsDWalk, DStep_neg, ih]

lemma IsDWalk.ne_nil {g : HGrid m n} {p : List (DV m n)} {w : ℕ} (hp : IsDWalk g p w) : p ≠ [] := by
  cases p <;> simp [IsDWalk] at hp ⊢

lemma IsDWalk.append {g : HGrid m n} {p q : List (DV m n)} {u : DV m n} {w1 w2 : ℕ}
    (hp : IsDWalk g (p ++ [u]) w1) (hq : IsDWalk g (u :: q) w2) : IsDWalk g (p ++ u :: q) (w1 + w2) := by
  induction p generalizing w1 with
  | nil => simp only [List.nil_append, IsDWalk] at hp ⊢; subst hp; simpa using hq
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsDWalk] at hp ⊢
      rcases hp with ⟨wa, wb, hstep, h0, rfl⟩; subst h0; exact ⟨wa, w2, hstep, hq, by omega⟩
    | cons b tl' =>
      simp only [List.cons_append, IsDWalk] at hp ⊢
      rcases hp with ⟨wa, wb, hstep, hrest, rfl⟩; exact ⟨wa, wb + w2, hstep, ih hrest, by omega⟩

lemma IsDWalk.split_at {g : HGrid m n} {p q : List (DV m n)} {u : DV m n} {w : ℕ}
    (hpq : IsDWalk g (p ++ u :: q) w) :
    ∃ w1 w2, IsDWalk g (p ++ [u]) w1 ∧ IsDWalk g (u :: q) w2 ∧ w = w1 + w2 := by
  induction p generalizing w with
  | nil => exact ⟨0, w, rfl, hpq, by omega⟩
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsDWalk] at hpq ⊢
      rcases hpq with ⟨wa, wb, hstep, hrest, rfl⟩; exact ⟨wa, wb, ⟨wa, 0, hstep, rfl, by omega⟩, hrest, rfl⟩
    | cons b tl' =>
      simp only [List.cons_append, IsDWalk] at hpq ⊢
      rcases hpq with ⟨wa, wb, hstep, hrest, rfl⟩
      rcases ih hrest with ⟨w1, w2, h1, h2, rfl⟩; exact ⟨wa + w1, w2, ⟨wa, w1, hstep, h1, rfl⟩, h2, by omega⟩

def DReachW (g : HGrid m n) (u v : DV m n) (w : ℕ) : Prop :=
  ∃ p, p.head? = some u ∧ p.getLast? = some v ∧ IsDWalk g p w

lemma DReachW_neg (u v : DV m n) (w : ℕ) : DReachW g.neg u v w ↔ DReachW g u v w := by
  simp only [DReachW, IsDWalk_neg]

lemma DReachW.refl (u : DV m n) : DReachW g u u 0 := ⟨[u], rfl, rfl, rfl⟩

lemma DReachW.trans {g : HGrid m n} {u v z : DV m n} {w1 w2 : ℕ}
    (h1 : DReachW g u v w1) (h2 : DReachW g v z w2) : DReachW g u z (w1 + w2) := by
  rcases h1 with ⟨p, hpH, hpL, hpW⟩; rcases h2 with ⟨q, hqH, hqL, hqW⟩
  cases q with
  | nil => simp at hqH
  | cons v' q' =>
    simp only [List.head?_cons, Option.some.injEq] at hqH; subst v'
    have hp_ne := hpW.ne_nil
    have hsplit : p = p.dropLast ++ [v] := by
      have hlast : p.getLast hp_ne = v := by rw [List.getLast?_eq_some_getLast hp_ne] at hpL; exact Option.some.inj hpL
      rw [← hlast]; exact (List.dropLast_append_getLast hp_ne).symm
    rw [hsplit] at hpW hpH
    refine ⟨p.dropLast ++ v :: q', ?_, by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hqL, hpW.append hqW⟩
    cases hp' : p.dropLast <;> simp only [hp', List.nil_append, List.cons_append, List.head?_cons] at hpH ⊢ <;> exact hpH

lemma DReachW.step {g : HGrid m n} {u v : DV m n} {w : ℕ} (h : DStep g u v w) : DReachW g u v w :=
  ⟨[u, v], rfl, rfl, ⟨w, 0, h, rfl, by omega⟩⟩

lemma DReachW_row_horiz {i : Fin m}
    (hrow : i.val = 0 ∨ i.val = m - 1) (x1 x2 : Fin (n + 1)) : DReachW g (i, x1) (i, x2) 0 := by
  have hcan : ∀ c, canHoriz g i.val c := fun _ => hrow.elim Or.inl (Or.inr ∘ Or.inl)
  suffices h : ∀ (d : ℕ) (a b : Fin (n + 1)), (a.val : ℤ) - b.val = d ∨ (b.val : ℤ) - a.val = d →
      DReachW g (i, a) (i, b) 0 by
    rcases le_total x1.val x2.val with hle | hle
    · exact h (x2.val - x1.val) x1 x2 (Or.inr (by omega))
    · exact h (x1.val - x2.val) x1 x2 (Or.inl (by omega))
  intro d; induction d with
  | zero => intro a b hab; obtain rfl : a = b := Fin.ext (by omega); exact DReachW.refl g _
  | succ d ih =>
    rintro a b (h1 | h2)
    · let a' : Fin (n + 1) := ⟨a.val - 1, by omega⟩
      simpa using (DReachW.step (Or.inr (Or.inl ⟨rfl, by simp [a']; omega, hcan _, rfl⟩) : DStep g (i, a) (i, a') 0)).trans
        (ih a' b (Or.inl (by simp [a']; omega)))
    · let a' : Fin (n + 1) := ⟨a.val + 1, by omega⟩
      simpa using (DReachW.step (Or.inl ⟨rfl, by simp [a'], hcan _, rfl⟩ : DStep g (i, a) (i, a') 0)).trans
        (ih a' b (Or.inr (by simp [a']; omega)))

lemma DReachW_col_down (x : Fin (n + 1)) (i1 i2 : Fin m) (hle : i1.val ≤ i2.val) :
    ∃ w ≤ i2.val - i1.val, DReachW g (i1, x) (i2, x) w := by
  suffices h : ∀ (d : ℕ) (a b : Fin m), a.val + d = b.val → ∃ w ≤ d, DReachW g (a, x) (b, x) w from
    h (i2.val - i1.val) i1 i2 (by omega)
  intro d; induction d with
  | zero => intro a b hab; obtain rfl : a = b := Fin.ext (by omega); exact ⟨0, le_refl 0, DReachW.refl g _⟩
  | succ d ih =>
    intro a b hab; let a' : Fin m := ⟨a.val + 1, by omega⟩
    rcases ih a' b (by simp [a']; omega) with ⟨w', hw', hr'⟩
    have hw1 : vDownWt g a.val x.val ≤ 1 := by unfold vDownWt; split_ifs <;> omega
    exact ⟨vDownWt g a.val x.val + w', by omega,
      (DReachW.step (Or.inr (Or.inr (Or.inl ⟨by simp [a'], rfl, rfl⟩)) : DStep g (a, x) (a', x) _)).trans hr'⟩

lemma dreach_from_top_exists (hm : 1 ≤ m) (v : DV m n) :
    ∃ w, DReachW g (⟨0, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩) v w := by
  have h1 := DReachW_row_horiz g (i := ⟨0, by omega⟩) (Or.inl rfl) ⟨0, Nat.zero_lt_succ n⟩ v.2
  rcases DReachW_col_down g v.2 ⟨0, by omega⟩ v.1 (Nat.zero_le _) with ⟨w, _, h2⟩
  exact ⟨w, by simpa using h1.trans h2⟩

def dualPi (g : HGrid m n) (hm : 1 ≤ m) (v : DV m n) : ℕ :=
  Nat.find (dreach_from_top_exists g hm v)

lemma dualPi_neg (hm : 1 ≤ m) (v : DV m n) : dualPi g.neg hm v = dualPi g hm v := by
  unfold dualPi; congr 1; funext w; exact propext (DReachW_neg g _ v w)

lemma dualPi_spec (hm : 1 ≤ m) (v : DV m n) :
    DReachW g (⟨0, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩) v (dualPi g hm v) :=
  Nat.find_spec (dreach_from_top_exists g hm v)

lemma dualPi_le (hm : 1 ≤ m) {v : DV m n} {w : ℕ}
    (hr : DReachW g (⟨0, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩) v w) : dualPi g hm v ≤ w :=
  Nat.find_min' (dreach_from_top_exists g hm v) hr

lemma dualPi_le_from_row0 (hm : 1 ≤ m)
    {x0 : Fin (n + 1)} {v : DV m n} {w : ℕ} (hr : DReachW g (⟨0, by omega⟩, x0) v w) : dualPi g hm v ≤ w :=
  dualPi_le g hm (by simpa using (DReachW_row_horiz g (i := ⟨0, by omega⟩) (Or.inl rfl) ⟨0, Nat.zero_lt_succ n⟩ x0).trans hr)

lemma dualPi_le_row (hm : 1 ≤ m) (v : DV m n) : dualPi g hm v ≤ v.1.val := by
  rcases DReachW_col_down g v.2 ⟨0, by omega⟩ v.1 (Nat.zero_le _) with ⟨w, hw, h2⟩
  have hle := dualPi_le_from_row0 g hm h2; change dualPi g hm v ≤ w at hle; omega

lemma dualPi_tri (hm : 1 ≤ m) {u v : DV m n} {w : ℕ}
    (hs : DStep g u v w) : dualPi g hm v ≤ dualPi g hm u + w :=
  dualPi_le g hm ((dualPi_spec g hm u).trans (DReachW.step hs))

lemma dualPi_row0 (hm : 1 ≤ m) (x : Fin (n + 1)) : dualPi g hm (⟨0, by omega⟩, x) = 0 :=
  Nat.eq_zero_of_le_zero (dualPi_le_row g hm _)

def dualDist (g : HGrid m n) (hm : 1 ≤ m) : ℕ :=
  dualPi g hm (⟨m - 1, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩)

lemma dualDist_neg (hm : 1 ≤ m) : dualDist g.neg hm = dualDist g hm := dualPi_neg g hm _

lemma dualPi_rowLast (hm : 1 ≤ m) (x : Fin (n + 1)) :
    dualPi g hm (⟨m - 1, by omega⟩, x) = dualDist g hm := by
  have hle1 : dualPi g hm (⟨m - 1, by omega⟩, x) ≤ dualDist g hm := by
    simpa [dualDist] using dualPi_le g hm ((dualPi_spec g hm (⟨m - 1, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩)).trans
      (DReachW_row_horiz g (i := ⟨m - 1, by omega⟩) (Or.inr rfl) ⟨0, Nat.zero_lt_succ n⟩ x))
  have hle2 : dualDist g hm ≤ dualPi g hm (⟨m - 1, by omega⟩, x) := by
    simpa [dualDist] using dualPi_le g hm ((dualPi_spec g hm (⟨m - 1, by omega⟩, x)).trans
      (DReachW_row_horiz g (i := ⟨m - 1, by omega⟩) (Or.inr rfl) x ⟨0, Nat.zero_lt_succ n⟩))
  omega

lemma dualDist_lt_m (hm : 1 ≤ m) : dualDist g hm < m := by
  have := dualPi_le_row g hm (⟨m - 1, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩); dsimp [dualDist] at *; omega

def dualY (g : HGrid m n) (hm : 1 ≤ m) (v : DV m n) : ℕ := v.1.val - dualPi g hm v
lemma dualY_neg (hm : 1 ≤ m) (v : DV m n) : dualY g.neg hm v = dualY g hm v := by simp [dualY, dualPi_neg]

def dualL (g : HGrid m n) (hm : 1 ≤ m) : ℕ := m - dualDist g hm
lemma dualL_neg (hm : 1 ≤ m) : dualL g.neg hm = dualL g hm := by simp [dualL, dualDist_neg]
lemma dualL_pos (hm : 1 ≤ m) : 1 ≤ dualL g hm := by have := dualDist_lt_m g hm; unfold dualL; omega
lemma dualY_row0 (hm : 1 ≤ m) (x : Fin (n + 1)) : dualY g hm (⟨0, by omega⟩, x) = 0 := by simp [dualY, dualPi_row0]
lemma dualY_rowLast (hm : 1 ≤ m) (x : Fin (n + 1)) :
    dualY g hm (⟨m - 1, by omega⟩, x) = dualL g hm - 1 := by
  have := dualDist_lt_m g hm; simp only [dualY, dualPi_rowLast, dualL]; omega

lemma dualY_horiz_eq (hm : 1 ≤ m) {i c : ℕ}
    (hi : i < m) (hc : c < n) (hh : canHoriz g i c) :
    dualY g hm (⟨i, hi⟩, ⟨c, by omega⟩) = dualY g hm (⟨i, hi⟩, ⟨c + 1, by omega⟩) := by
  have hp1 := dualPi_tri g hm (Or.inl ⟨rfl, rfl, hh, rfl⟩ : DStep g (⟨i, hi⟩, ⟨c, by omega⟩) (⟨i, hi⟩, ⟨c + 1, by omega⟩) 0)
  have hp2 := dualPi_tri g hm (Or.inr (Or.inl ⟨rfl, rfl, hh, rfl⟩) : DStep g (⟨i, hi⟩, ⟨c + 1, by omega⟩) (⟨i, hi⟩, ⟨c, by omega⟩) 0)
  simp only [dualY]; omega

lemma dualY_step_bounds (hm : 1 ≤ m) {i : ℕ} (hi : i + 1 < m) (x : Fin (n + 1)) :
    dualY g hm (⟨i, by omega⟩, x) ≤ dualY g hm (⟨i + 1, hi⟩, x) ∧
    dualY g hm (⟨i + 1, hi⟩, x) ≤ dualY g hm (⟨i, by omega⟩, x) + 1 := by
  have h1 := dualPi_tri g hm (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) : DStep g (⟨i, by omega⟩, x) (⟨i + 1, hi⟩, x) (vDownWt g i x.val))
  have h2 := dualPi_tri g hm (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) : DStep g (⟨i + 1, hi⟩, x) (⟨i, by omega⟩, x) 0)
  have hle1 := dualPi_le_row g hm (⟨i, by omega⟩, x); have hle2 := dualPi_le_row g hm (⟨i + 1, hi⟩, x)
  have hw : vDownWt g i x.val ≤ 1 := by unfold vDownWt; split_ifs <;> omega
  simp only [dualY] at *; omega

lemma dualY_step_flip (hm : 1 ≤ m) {i j : ℕ} (hf : g.isFlip i j) :
    dualY g hm (⟨i + 1, hf.1⟩, ⟨j + 1, by have := hf.2.1; omega⟩) =
      dualY g hm (⟨i, by have := hf.1; omega⟩, ⟨j + 1, by have := hf.2.1; omega⟩) + 1 := by
  have hdn : DStep g (⟨i, by have := hf.1; omega⟩, ⟨j + 1, by have := hf.2.1; omega⟩)
      (⟨i + 1, hf.1⟩, ⟨j + 1, by have := hf.2.1; omega⟩) 0 :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp only [vDownWt]; rw [if_pos ⟨by omega, hf.2.1, by simpa using hf⟩]⟩))
  have h1 := dualPi_tri g hm hdn
  have h2 := dualPi_tri g hm (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) : DStep g (⟨i + 1, hf.1⟩, ⟨j + 1, by have := hf.2.1; omega⟩) (⟨i, by have := hf.1; omega⟩, ⟨j + 1, by have := hf.2.1; omega⟩) 0)
  have hle1 := dualPi_le_row g hm (⟨i, by have := hf.1; omega⟩, ⟨j + 1, by have := hf.2.1; omega⟩)
  simp only [dualY] at *; omega

lemma dualY_mono (hm : 1 ≤ m) (x : Fin (n + 1)) {i1 i2 : ℕ} (h1 : i1 ≤ i2) (h2 : i2 < m) :
    dualY g hm (⟨i1, by omega⟩, x) ≤ dualY g hm (⟨i2, h2⟩, x) := by
  induction i2 with
  | zero =>
    obtain rfl : i1 = 0 := by omega
    exact le_refl _
  | succ k ih => rcases eq_or_lt_of_le h1 with rfl | _ <;>
      [exact le_refl _; exact le_trans (ih (by omega) (by omega)) (dualY_step_bounds g hm h2 x).1]

lemma dualY_lt_L (hm : 1 ≤ m) (v : DV m n) : dualY g hm v < dualL g hm := by
  have hle := dualY_mono g hm v.2 (show v.1.val ≤ m - 1 by omega) (by omega)
  change dualY g hm v ≤ _ at hle; rw [dualY_rowLast] at hle; have := dualL_pos g hm; omega

def lvlRow (g : HGrid m n) (hm : 1 ≤ m) (x : Fin (n + 1)) (y : ℕ) : ℕ :=
  let S := (range m).filter fun i => if hi : i < m then dualY g hm (⟨i, hi⟩, x) ≤ y else False
  if hS : S.Nonempty then S.max' hS else 0

lemma lvlRow_neg (hm : 1 ≤ m) (x : Fin (n + 1)) (y : ℕ) :
    lvlRow g.neg hm x y = lvlRow g hm x y := by unfold lvlRow; simp only [dualY_neg]

lemma lvlRow_spec (hm : 1 ≤ m) (x : Fin (n + 1)) {y : ℕ} (hy : y + 1 < dualL g hm) :
    ∃ _hlt : lvlRow g hm x y + 1 < m,
      dualY g hm (⟨lvlRow g hm x y, by omega⟩, x) = y ∧
      ∀ (i : ℕ) (hi : i < m), i ≤ lvlRow g hm x y ↔ dualY g hm (⟨i, hi⟩, x) ≤ y := by
  let S := (range m).filter fun i => if hi : i < m then dualY g hm (⟨i, hi⟩, x) ≤ y else False
  have hSne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by simp only [show (0 : ℕ) < m by omega, ↓reduceDIte, dualY_row0]; omega⟩⟩
  have hlr : lvlRow g hm x y = S.max' hSne := by unfold lvlRow; dsimp only [S]; rw [dif_pos hSne]
  have hmem := max'_mem S hSne
  have hlt_m : S.max' hSne < m := mem_range.mp (mem_filter.mp hmem).1
  have hle_y : dualY g hm (⟨S.max' hSne, hlt_m⟩, x) ≤ y := by simpa [hlt_m] using (mem_filter.mp hmem).2
  have hne_last : S.max' hSne ≠ m - 1 := fun heq => by
    have hlast : dualY g hm (⟨m - 1, by omega⟩, x) ≤ y := by rwa [← show (⟨S.max' hSne, hlt_m⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext heq]
    rw [dualY_rowLast] at hlast; omega
  have hsucc_lt : S.max' hSne + 1 < m := by omega
  have hsucc_gt : y < dualY g hm (⟨S.max' hSne + 1, hsucc_lt⟩, x) := by
    by_contra hnot; push Not at hnot
    have := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr hsucc_lt, by simp only [hsucc_lt, ↓reduceDIte]; exact hnot⟩); omega
  have hstep := (dualY_step_bounds g hm hsucc_lt x).2
  refine ⟨by rw [hlr]; exact hsucc_lt, ?_, fun i hi => by
    rw [hlr]; exact ⟨fun hle => le_trans (dualY_mono g hm x hle hlt_m) hle_y,
      fun hdy => le_max' S i (mem_filter.mpr ⟨mem_range.mpr hi, by simp [hi, hdy]⟩)⟩⟩
  rw [show (⟨lvlRow g hm x y, by rw [hlr]; omega⟩ : Fin m) = ⟨S.max' hSne, hlt_m⟩ from Fin.ext hlr]; omega

lemma lvlRow_lt (hm : 1 ≤ m) (x : Fin (n + 1)) {y : ℕ} (hy : y + 1 < dualL g hm) :
    lvlRow g hm x y + 1 < m := (lvlRow_spec g hm x hy).1

lemma dualY_lvlRow (hm : 1 ≤ m) (x : Fin (n + 1)) {y : ℕ} (hy : y + 1 < dualL g hm) :
    dualY g hm (⟨lvlRow g hm x y, by have := lvlRow_lt g hm x hy; omega⟩, x) = y := (lvlRow_spec g hm x hy).2.1

lemma le_lvlRow_iff (hm : 1 ≤ m) (x : Fin (n + 1))
    {y : ℕ} (hy : y + 1 < dualL g hm) {i : ℕ} (hi : i < m) :
    i ≤ lvlRow g hm x y ↔ dualY g hm (⟨i, hi⟩, x) ≤ y := (lvlRow_spec g hm x hy).2.2 i hi

lemma dualY_lvlRow_succ (hm : 1 ≤ m) (x : Fin (n + 1)) {y : ℕ} (hy : y + 1 < dualL g hm) :
    dualY g hm (⟨lvlRow g hm x y + 1, lvlRow_lt g hm x hy⟩, x) = y + 1 := by
  have h1 := dualY_lvlRow g hm x hy
  have h2 := (le_lvlRow_iff g hm x hy (lvlRow_lt g hm x hy)).not.mp (by omega)
  have h4 := (dualY_step_bounds g hm (lvlRow_lt g hm x hy) x).2; omega

lemma eta_eq_of_dualY_eq (hm : 1 ≤ m) {j : ℕ} (hj : j + 1 < n)
    {i1 i2 : ℕ} (h1 : i1 < m) (h2 : i2 < m)
    (heq : dualY g hm (⟨i1, h1⟩, ⟨j + 1, by omega⟩) = dualY g hm (⟨i2, h2⟩, ⟨j + 1, by omega⟩)) :
    g.eta i1 j = g.eta i2 j := by
  suffices h : ∀ (a b : ℕ) (_hab : a ≤ b) (hbm : b < m),
      dualY g hm (⟨a, by omega⟩, ⟨j + 1, by omega⟩) = dualY g hm (⟨b, hbm⟩, ⟨j + 1, by omega⟩) → g.eta a j = g.eta b j by
    rcases le_total i1 i2 with hle | hle
    · exact h i1 i2 hle h2 heq
    · exact (h i2 i1 hle h1 heq.symm).symm
  intro a b hab hbm hyeq; induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | _
    · rfl
    · have hmono1 := dualY_mono g hm ⟨j + 1, by omega⟩ (show a ≤ k by omega) (by omega)
      have hmono2 := dualY_mono g hm ⟨j + 1, by omega⟩ (show k ≤ k + 1 by omega) hbm
      have hnotflip : ¬ g.isFlip k j := fun hf => by have := dualY_step_flip g hm hf; omega
      have heta_eq : g.eta k j = g.eta (k + 1) j := by by_contra hne; exact hnotflip ⟨hbm, hj, hne⟩
      rw [ih (by omega) (by omega) (by omega), heta_eq]

def repRow (g : HGrid m n) (hm : 1 ≤ m) (x : Fin (n + 1)) (y : ℕ) : ℕ :=
  if y = 0 then 0 else lvlRow g hm x (y - 1) + 1

lemma repRow_lt (hm : 1 ≤ m) (x : Fin (n + 1)) {y : ℕ} (hy : y < dualL g hm) :
    repRow g hm x y < m := by unfold repRow; split_ifs <;> [omega; exact lvlRow_lt g hm x (by omega)]

lemma dualY_repRow (hm : 1 ≤ m) (x : Fin (n + 1)) {y : ℕ} (hy : y < dualL g hm) :
    dualY g hm (⟨repRow g hm x y, repRow_lt g hm x hy⟩, x) = y := by
  by_cases h0 : y = 0
  · subst h0; simp [repRow, dualY_row0]
  · have h := dualY_lvlRow_succ g hm x (by omega : (y - 1) + 1 < dualL g hm)
    rw [show (⟨repRow g hm x y, repRow_lt g hm x hy⟩ : Fin m) = ⟨lvlRow g hm x (y - 1) + 1, lvlRow_lt g hm x (by omega)⟩ from
      Fin.ext (by simp [repRow, h0]), h]; omega

def etaTilde (g : HGrid m n) (hm : 1 ≤ m) (y j : ℕ) : ℤ :=
  if hj : j + 1 < n then g.eta (repRow g hm ⟨j + 1, by omega⟩ y) j else 0

lemma etaTilde_eq (hm : 1 ≤ m) {i j y : ℕ}
    (hi : i < m) (hj : j + 1 < n) (hy : y < dualL g hm)
    (hY : dualY g hm (⟨i, hi⟩, ⟨j + 1, by omega⟩) = y) : etaTilde g hm y j = g.eta i j := by
  simp only [etaTilde, hj, ↓reduceDIte]
  exact eta_eq_of_dualY_eq g hm hj (repRow_lt g hm _ hy) hi (by rw [dualY_repRow g hm _ hy, hY])

lemma etaTilde_pm (hm : 1 ≤ m) {y j : ℕ} (hy : y < dualL g hm) (hj : j + 1 < n) :
    etaTilde g hm y j = 1 ∨ etaTilde g hm y j = -1 := by
  simp only [etaTilde, hj, ↓reduceDIte]; exact g.eta_pm (repRow_lt g hm _ hy) hj

lemma etaTilde_neg (hm : 1 ≤ m) {y j : ℕ} (_hy : y < dualL g hm) (hj : j + 1 < n) :
    etaTilde g.neg hm y j = -etaTilde g hm y j := by
  simp only [etaTilde, hj, ↓reduceDIte, repRow, lvlRow_neg]; exact g.neg_eta _ _

lemma vv_eq_of_no_vtp {c a b : ℕ} (hab : a ≤ b) (hb : b + 1 < m) (hc : c < n)
    (hno : ∀ i, a < i → i ≤ b → ¬ g.isVTP i c) : g.vv a c = g.vv b c := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | _
    · rfl
    · have heq : g.vv k c = g.vv (k + 1) c := by
        by_contra hne; exact hno (k + 1) (by omega) (le_refl _) ⟨by omega, hb, hc, by simpa using hne⟩
      rw [ih (by omega) (by omega) (fun i h1 h2 => hno i h1 (by omega)), heq]

lemma vv_eq_between_lvlRows (hm : 1 ≤ m) {c y : ℕ}
    (hc : c < n) (hy : y + 1 < dualL g hm) :
    g.vv (lvlRow g hm ⟨c, by omega⟩ y) c = g.vv (lvlRow g hm ⟨c + 1, by omega⟩ y) c := by
  let a := lvlRow g hm ⟨c, by omega⟩ y; let b := lvlRow g hm ⟨c + 1, by omega⟩ y
  have ha := lvlRow_lt g hm ⟨c, by omega⟩ hy; have hb := lvlRow_lt g hm ⟨c + 1, by omega⟩ hy
  rcases le_total a b with hle | hle
  · refine vv_eq_of_no_vtp g hle hb hc fun i hi1 hi2 hvtp => ?_
    have hYeq := dualY_horiz_eq g hm (by omega) hc (Or.inr (Or.inr hvtp))
    have h1 := (le_lvlRow_iff g hm ⟨c, by omega⟩ hy (by omega : i < m)).not.mp (by omega)
    have h2 := (le_lvlRow_iff g hm ⟨c + 1, by omega⟩ hy (by omega : i < m)).mp hi2; omega
  · refine (vv_eq_of_no_vtp g hle ha hc fun i hi1 hi2 hvtp => ?_).symm
    have hYeq := dualY_horiz_eq g hm (by omega) hc (Or.inr (Or.inr hvtp))
    have h1 := (le_lvlRow_iff g hm ⟨c + 1, by omega⟩ hy (by omega : i < m)).not.mp (by omega)
    have h2 := (le_lvlRow_iff g hm ⟨c, by omega⟩ hy (by omega : i < m)).mp hi2; omega

def vvTilde (g : HGrid m n) (hm : 1 ≤ m) (y c : ℕ) : ℤ :=
  if hc : c < n then g.vv (lvlRow g hm ⟨c, by omega⟩ y) c else 0

lemma vvTilde_eq_left (hm : 1 ≤ m) {y c : ℕ} (hc : c < n) :
    vvTilde g hm y c = g.vv (lvlRow g hm ⟨c, by omega⟩ y) c := by simp [vvTilde, hc]

lemma vvTilde_eq_right (hm : 1 ≤ m) {y c : ℕ} (hc : c < n) (hy : y + 1 < dualL g hm) :
    vvTilde g hm y c = g.vv (lvlRow g hm ⟨c + 1, by omega⟩ y) c := by
  rw [vvTilde_eq_left g hm hc, vv_eq_between_lvlRows g hm hc hy]

lemma vvTilde_pm (hm : 1 ≤ m) {y c : ℕ} (hc : c < n) (hy : y + 1 < dualL g hm) :
    vvTilde g hm y c = 1 ∨ vvTilde g hm y c = -1 := by
  rw [vvTilde_eq_left g hm hc]; exact g.vv_pm (lvlRow_lt g hm ⟨c, by omega⟩ hy) hc

lemma vvTilde_neg (hm : 1 ≤ m) {y c : ℕ} (hc : c < n) (_hy : y + 1 < dualL g hm) :
    vvTilde g.neg hm y c = -vvTilde g hm y c := by
  rw [vvTilde_eq_left g.neg hm hc, vvTilde_eq_left g hm hc, lvlRow_neg]; exact g.neg_vv _ _

def flT (g : HGrid m n) (hm : 1 ≤ m) (y j : ℕ) : Prop :=
  j + 1 < n ∧ y + 1 < dualL g hm ∧ vvTilde g hm y j ≠ vvTilde g hm y (j + 1)

lemma flT_neg (hm : 1 ≤ m) (y j : ℕ) : flT g.neg hm y j ↔ flT g hm y j := by
  simp only [flT, dualL_neg]; constructor <;> rintro ⟨hj, hy, hne⟩ <;> refine ⟨hj, hy, fun h => hne ?_⟩
  · rw [vvTilde_neg g hm (by omega) hy, vvTilde_neg g hm hj hy, h]
  · rw [vvTilde_neg g hm (by omega) hy, vvTilde_neg g hm hj hy] at h; omega

lemma flT_iff_isFlip (hm : 1 ≤ m) {y j : ℕ} (hj : j + 1 < n) (hy : y + 1 < dualL g hm) :
    flT g hm y j ↔ g.isFlip (lvlRow g hm ⟨j + 1, by omega⟩ y) j := by
  rw [flT, g.isFlip_iff_vv, vvTilde_eq_right g hm (by omega) hy, vvTilde_eq_left g hm hj]
  exact ⟨fun ⟨_, _, h⟩ => ⟨lvlRow_lt g hm _ hy, hj, h⟩, fun ⟨_, _, h⟩ => ⟨hj, hy, h⟩⟩

lemma flT_rule (hm : 1 ≤ m) {y j : ℕ} (hf : flT g hm y j) :
    vvTilde g hm y j = etaTilde g hm y j ∧
    vvTilde g hm y (j + 1) = -vvTilde g hm y j ∧
    etaTilde g hm (y + 1) j = -etaTilde g hm y j := by
  have hj := hf.1; have hy := hf.2.1; have hfr := g.flip_rule ((flT_iff_isFlip g hm hj hy).mp hf)
  have hlt := lvlRow_lt g hm ⟨j + 1, by omega⟩ hy
  have he1 : etaTilde g hm y j = g.eta (lvlRow g hm ⟨j + 1, by omega⟩ y) j :=
    etaTilde_eq g hm (by omega) hj (by omega) (dualY_lvlRow g hm _ hy)
  have he2 : etaTilde g hm (y + 1) j = g.eta (lvlRow g hm ⟨j + 1, by omega⟩ y + 1) j :=
    etaTilde_eq g hm hlt hj hy (dualY_lvlRow_succ g hm _ hy)
  rw [vvTilde_eq_right g hm (by omega) hy, vvTilde_eq_left g hm hj, he1, he2]
  exact ⟨hfr.1.symm, hfr.2.1, hfr.2.2⟩

lemma etaTilde_succ_eq_of_not_flT (hm : 1 ≤ m) {y j : ℕ}
    (hj : j + 1 < n) (hy : y + 1 < dualL g hm) (hnot : ¬ flT g hm y j) :
    etaTilde g hm (y + 1) j = etaTilde g hm y j := by
  have hlt := lvlRow_lt g hm ⟨j + 1, by omega⟩ hy
  have heq : g.eta (lvlRow g hm ⟨j + 1, by omega⟩ y) j = g.eta (lvlRow g hm ⟨j + 1, by omega⟩ y + 1) j := by
    by_contra hne; exact hnot ((flT_iff_isFlip g hm hj hy).mpr ⟨hlt, hj, hne⟩)
  rw [etaTilde_eq g hm hlt hj hy (dualY_lvlRow_succ g hm ⟨j + 1, by omega⟩ hy),
      etaTilde_eq g hm (by omega) hj (by omega) (dualY_lvlRow g hm ⟨j + 1, by omega⟩ hy), heq]

/-! ## Section 4.2: Minimum-Length Shortest Path `W*` & Mod-2 Discrete Jordan Winding Theorem -/

structure OptWalk (g : HGrid m n) (hm : 2 ≤ m) where
  W : List (DV m n)
  hwalk : IsDWalk g W (dualDist g (by omega))
  hnodup : W.Nodup
  hlen : 2 ≤ W.length
  hhead : ∀ u, W.head? = some u → u.1.val = 0
  hlast : ∀ u, W.getLast? = some u → u.1.val = m - 1
  hint : ∀ k, 0 < k → k + 1 < W.length → ∀ u, W[k]? = some u → 0 < u.1.val ∧ u.1.val < m - 1
  hgeo : ∀ k, k + 1 < W.length → ∀ u v, W[k]? = some u → W[k + 1]? = some v →
    ∃ w, DStep g u v w ∧ dualPi g (by omega) v = dualPi g (by omega) u + w

def OptWalk.neg {g : HGrid m n} {hm : 2 ≤ m} (ow : OptWalk g hm) : OptWalk g.neg hm where
  W := ow.W
  hwalk := by rw [IsDWalk_neg, dualDist_neg]; exact ow.hwalk
  hnodup := ow.hnodup
  hlen := ow.hlen
  hhead := ow.hhead
  hlast := ow.hlast
  hint := ow.hint
  hgeo := fun k hk u v hu hv => let ⟨w, hst, hpi⟩ := ow.hgeo k hk u v hu hv
    ⟨w, (DStep_neg g u v w).mpr hst, by simp only [dualPi_neg]; exact hpi⟩

lemma IsDWalk.geodesic_steps {g : HGrid m n} (hm : 1 ≤ m)
    {p : List (DV m n)} {w : ℕ} (hp : IsDWalk g p w)
    {u0 u1 : DV m n} (hh : p.head? = some u0) (hl : p.getLast? = some u1)
    (heq : dualPi g hm u1 = dualPi g hm u0 + w) :
    ∀ k, k + 1 < p.length → ∀ u v, p[k]? = some u → p[k + 1]? = some v →
      ∃ wk, DStep g u v wk ∧ dualPi g hm v = dualPi g hm u + wk := by
  have htri_all : ∀ q wq v0 v1, IsDWalk g q wq → q.head? = some v0 → q.getLast? = some v1 →
      dualPi g hm v1 ≤ dualPi g hm v0 + wq := fun q => by
    induction q with
    | nil => intro _ _ _ h; simp [IsDWalk] at h
    | cons x l ihl =>
      cases l with
      | nil =>
        intro wq v0 v1 hq h0 h1; simp only [IsDWalk] at hq; subst hq
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h0 h1; subst h0; subst h1; omega
      | cons y l' =>
        intro wq v0 v1 hq h0 h1; simp only [List.head?_cons, Option.some.injEq] at h0; subst h0
        rcases hq with ⟨wa, wb, hsa, hsb, rfl⟩
        have := dualPi_tri g hm hsa; have := ihl wb y v1 hsb rfl (by simpa using h1); omega
  induction p generalizing w u0 with
  | nil => simp [IsDWalk] at hp
  | cons a tl ih =>
    cases tl with
    | nil => intro k hk; simp at hk
    | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      rcases hp with ⟨w1, w2, hst, hrest, rfl⟩
      have htri1 := dualPi_tri g hm hst
      have htri2 := htri_all (b :: rest) w2 b u1 hrest rfl (by simpa using hl)
      intro k hk u v hu hv
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hu hv
        subst hu; subst hv; exact ⟨w1, hst, by omega⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hu hv
        exact ih hrest rfl (by simpa using hl) (by omega) k' (by simp at hk ⊢; omega) u v hu hv

lemma exists_optWalk (hm : 2 ≤ m) : Nonempty (OptWalk g hm) := by
  have hm1 : 1 ≤ m := by omega
  let P (len : ℕ) : Prop := ∃ W : List (DV m n), W.length = len ∧ IsDWalk g W (dualDist g hm1) ∧
    (∃ u, W.head? = some u ∧ u.1.val = 0) ∧ (∃ v, W.getLast? = some v ∧ v.1.val = m - 1)
  have hPex : ∃ len, P len := by
    rcases dualPi_spec g hm1 (⟨m - 1, by omega⟩, ⟨0, Nat.zero_lt_succ n⟩) with ⟨W, hH, hL, hW⟩
    exact ⟨W.length, W, rfl, hW, ⟨_, hH, rfl⟩, ⟨_, hL, rfl⟩⟩
  let len0 := Nat.find hPex
  rcases Nat.find_spec hPex with ⟨W, hlen, hwalk, ⟨u0, hH0, hu0⟩, ⟨u1, hL1, hu1⟩⟩
  have hmin : ∀ W' w', IsDWalk g W' w' → (∃ u, W'.head? = some u ∧ u.1.val = 0) →
      (∃ v, W'.getLast? = some v ∧ v.1.val = m - 1) → w' ≤ dualDist g hm1 → len0 ≤ W'.length := by
    rintro W' w' hW' ⟨a, haH, ha0⟩ ⟨b, hbL, hbLast⟩ hwle
    have hge : dualDist g hm1 ≤ w' := by
      have ha_eq : a = (⟨0, by omega⟩, a.2) := Prod.ext (Fin.ext ha0) rfl
      have hb_eq : b = (⟨m - 1, by omega⟩, b.2) := Prod.ext (Fin.ext hbLast) rfl
      have hle := dualPi_le_from_row0 g hm1
        (⟨W', ha_eq ▸ haH, hb_eq ▸ hbL, hW'⟩ : DReachW g (⟨0, by omega⟩, a.2) (⟨m - 1, by omega⟩, b.2) w')
      rwa [dualPi_rowLast] at hle
    exact Nat.find_min' hPex ⟨W', rfl, (show w' = dualDist g hm1 by omega) ▸ hW', ⟨a, haH, ha0⟩, ⟨b, hbL, hbLast⟩⟩
  have hnodup : W.Nodup := by
    by_contra hnot
    have hdup : ∀ l : List (DV m n), ¬ l.Nodup → ∃ u p q r, l = p ++ u :: (q ++ u :: r) := fun l => by
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons]; intro h
        by_cases hm' : a ∈ tl
        · rcases List.append_of_mem hm' with ⟨q, r, rfl⟩; exact ⟨a, [], q, r, rfl⟩
        · rcases ih (fun hnd => h ⟨hm', hnd⟩) with ⟨u, p, q, r, rfl⟩; exact ⟨u, a :: p, q, r, rfl⟩
    rcases hdup W hnot with ⟨u, p, q, r, hWeq⟩; rw [hWeq] at hwalk hH0 hL1
    rcases hwalk.split_at with ⟨w1, w23, h1, h23, _⟩
    rcases (by simpa using h23 : IsDWalk g ((u :: q) ++ u :: r) w23).split_at with ⟨_, w3, _, h3, _⟩
    have hH' : (p ++ u :: r).head? = some u0 := by cases p <;> simp at hH0 ⊢ <;> exact hH0
    have hL' : (p ++ u :: r).getLast? = some u1 := by
      rw [show p ++ u :: (q ++ u :: r) = (p ++ u :: q) ++ u :: r by simp [List.append_assoc],
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hL1
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hL1
    have hge := hmin _ _ (h1.append h3) ⟨u0, hH', hu0⟩ ⟨u1, hL', hu1⟩ (by omega)
    dsimp only [len0] at hge; rw [← hlen, hWeq] at hge; simp at hge; omega
  have hlen2 : 2 ≤ W.length := by
    cases W with | nil => simp at hH0 | cons a tl => cases tl with
      | nil => simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hH0 hL1; subst hH0; subst hL1; omega
      | cons _ _ => simp
  have hint : ∀ k, 0 < k → k + 1 < W.length → ∀ u, W[k]? = some u → 0 < u.1.val ∧ u.1.val < m - 1 := by
    intro k hk1 hk2 u huk
    have hsplit : W = W.take k ++ u :: W.drop (k + 1) := by
      have hget : W[k] = u := by rw [List.getElem?_eq_getElem (by omega)] at huk; exact Option.some.inj huk
      have h1 := List.take_append_drop k W
      rw [List.drop_eq_getElem_cons (by omega), hget] at h1; exact h1.symm
    rcases (hsplit ▸ hwalk).split_at with ⟨w1, w2, hw1, hw2, _⟩
    constructor
    · by_contra h0
      have hL' : (u :: W.drop (k + 1)).getLast? = some u1 := by
        rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hL1; exact hL1
      have hge := hmin _ _ hw2 ⟨u, rfl, by omega⟩ ⟨u1, hL', hu1⟩ (by omega)
      dsimp only [len0] at hge; rw [← hlen] at hge; simp at hge; omega
    · by_contra hlast
      have hne : W.take k ≠ [] := fun h => by have := List.length_take_of_le (l := W) (show k ≤ W.length by omega); rw [h] at this; simp at this; omega
      have hH' : (W.take k ++ [u]).head? = some u0 := by
        rw [List.head?_append_of_ne_nil _ hne]; rw [hsplit, List.head?_append_of_ne_nil _ hne] at hH0; exact hH0
      have hge := hmin _ _ hw1 ⟨u0, hH', hu0⟩ ⟨u, by simp, by have := u.1.isLt; omega⟩ (by omega)
      dsimp only [len0] at hge; rw [← hlen] at hge; simp at hge; omega
  have hgeo := hwalk.geodesic_steps hm1 hH0 hL1 (by
    rw [show u0 = (⟨0, by omega⟩, u0.2) from Prod.ext (Fin.ext hu0) rfl,
        show u1 = (⟨m - 1, by omega⟩, u1.2) from Prod.ext (Fin.ext hu1) rfl, dualPi_row0, dualPi_rowLast, zero_add])
  exact ⟨⟨W, hwalk, hnodup, hlen2, fun u h => by rw [hH0] at h; cases h; exact hu0,
    fun u h => by rw [hL1] at h; cases h; exact hu1, hint, hgeo⟩⟩

/-! ### Generalized Walk Cut Telescoping (`walk_cut_sum`), `vdir`, `hdir`, Winding `w` -/

lemma walk_cut_sum {α : Type*} (W : List α) (hW : 1 ≤ W.length) (f : α → ℤ) :
    ∑ k ∈ range (W.length - 1), ((W[k + 1]?).elim 0 f - (W[k]?).elim 0 f) =
      (W.getLast?.elim 0 f) - (W.head?.elim 0 f) := by
  induction W with
  | nil => simp at hW
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      rw [show (a :: b :: rest).length - 1 = (b :: rest).length - 1 + 1 by simp, sum_range_succ']
      have hstep : ∑ k ∈ range ((b :: rest).length - 1),
          (((a :: b :: rest)[k + 1 + 1]?).elim 0 f - ((a :: b :: rest)[k + 1]?).elim 0 f) =
          ∑ k ∈ range ((b :: rest).length - 1), (((b :: rest)[k + 1]?).elim 0 f - ((b :: rest)[k]?).elim 0 f) :=
        sum_congr rfl fun _ _ => rfl
      rw [hstep, ih (by simp)]; simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.head?_cons, List.getLast?_cons_cons, Option.elim_some]; ring

lemma OptWalk.cut_sum {g : HGrid m n} {hm : 2 ≤ m} (ow : OptWalk g hm) (f : DV m n → ℤ)
    (c0 c1 : ℤ) (h0 : ∀ u, u.1.val = 0 → f u = c0) (h1 : ∀ u, u.1.val = m - 1 → f u = c1) :
    ∑ k ∈ range (ow.W.length - 1), ((ow.W[k + 1]?).elim 0 f - (ow.W[k]?).elim 0 f) = c1 - c0 := by
  have htel := walk_cut_sum ow.W (by have := ow.hlen; omega) f
  have hne : ow.W ≠ [] := List.ne_nil_of_length_pos (by have := ow.hlen; omega)
  have hu0 : ow.W.head? = some (ow.W.head hne) := List.head?_eq_some_head hne
  have hu1 : ow.W.getLast? = some (ow.W.getLast hne) := List.getLast?_eq_some_getLast hne
  rw [hu0, hu1, Option.elim_some, Option.elim_some, h0 _ (ow.hhead _ hu0), h1 _ (ow.hlast _ hu1)] at htel
  exact htel

def vdir (W : List (DV m n)) (i x : ℕ) : ℤ :=
  ∑ k ∈ range (W.length - 1),
    ((if (W[k]?).map (fun u => (u.1.val, u.2.val)) = some (i, x) ∧ (W[k + 1]?).map (fun u => (u.1.val, u.2.val)) = some (i + 1, x) then (1 : ℤ) else 0) -
     (if (W[k]?).map (fun u => (u.1.val, u.2.val)) = some (i + 1, x) ∧ (W[k + 1]?).map (fun u => (u.1.val, u.2.val)) = some (i, x) then (1 : ℤ) else 0))

def hdir (W : List (DV m n)) (i c : ℕ) : ℤ :=
  ∑ k ∈ range (W.length - 1),
    ((if (W[k]?).map (fun u => (u.1.val, u.2.val)) = some (i, c) ∧ (W[k + 1]?).map (fun u => (u.1.val, u.2.val)) = some (i, c + 1) then (1 : ℤ) else 0) -
     (if (W[k]?).map (fun u => (u.1.val, u.2.val)) = some (i, c + 1) ∧ (W[k + 1]?).map (fun u => (u.1.val, u.2.val)) = some (i, c) then (1 : ℤ) else 0))

def winding (W : List (DV m n)) (i : ℕ) (c : ℤ) : ℤ :=
  ∑ x ∈ range (n + 1), if (x : ℤ) ≤ c then vdir W i x else 0

lemma winding_neg_one (W : List (DV m n)) (i : ℕ) : winding W i (-1) = 0 :=
  sum_eq_zero fun _ _ => by split_ifs <;> omega

lemma winding_step_right (W : List (DV m n)) (i c : ℕ) (hc : c ≤ n) :
    winding W i c - winding W i ((c : ℤ) - 1) = vdir W i c := by
  unfold winding; rw [← sum_sub_distrib, sum_eq_single c]
  · simp
  · intro _ _ _; split_ifs <;> omega
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma sum_vdir_cut (W : List (DV m n)) (r : Fin (n + 1) → ℕ) (c : ℤ) :
    (∑ x ∈ range (n + 1), if hx : x < n + 1 then (if (x : ℤ) ≤ c then vdir W (r ⟨x, hx⟩) x else 0) else 0) =
    ∑ k ∈ range (W.length - 1),
      match W[k]?, W[k + 1]? with
      | some u, some v =>
        if u.2 = v.2 ∧ (u.2.val : ℤ) ≤ c then
          (if u.1.val = r u.2 ∧ v.1.val = r u.2 + 1 then (1 : ℤ) else 0) -
          (if u.1.val = r u.2 + 1 ∧ v.1.val = r u.2 then (1 : ℤ) else 0)
        else 0
      | _, _ => 0 := by
  have h1 : ∀ x ∈ range (n + 1),
      (if hx : x < n + 1 then (if (x : ℤ) ≤ c then vdir W (r ⟨x, hx⟩) x else 0) else 0) =
      ∑ k ∈ range (W.length - 1),
        if hx : x < n + 1 then if (x : ℤ) ≤ c then
          ((if (W[k]?).map (fun u => (u.1.val, u.2.val)) = some (r ⟨x, hx⟩, x) ∧ (W[k + 1]?).map (fun u => (u.1.val, u.2.val)) = some (r ⟨x, hx⟩ + 1, x) then (1 : ℤ) else 0) -
           (if (W[k]?).map (fun u => (u.1.val, u.2.val)) = some (r ⟨x, hx⟩ + 1, x) ∧ (W[k + 1]?).map (fun u => (u.1.val, u.2.val)) = some (r ⟨x, hx⟩, x) then (1 : ℤ) else 0))
        else 0 else 0 := fun x hx => by
    have hx' := mem_range.mp hx
    by_cases hxc : (x : ℤ) ≤ c
    · rw [dif_pos hx', if_pos hxc]; exact sum_congr rfl fun _ _ => by rw [dif_pos hx', if_pos hxc]
    · rw [dif_pos hx', if_neg hxc]; exact (sum_eq_zero fun _ _ => by rw [dif_pos hx', if_neg hxc]).symm
  rw [sum_congr rfl h1, sum_comm]; refine sum_congr rfl fun k _ => ?_
  cases hku : W[k]? with
  | none => exact sum_eq_zero fun x _ => by by_cases hx : x < n + 1 <;> [by_cases hxc : (x : ℤ) ≤ c <;> simp [hx, hxc]; simp [hx]]
  | some u =>
    cases hkv : W[k + 1]? with
    | none => exact sum_eq_zero fun x _ => by by_cases hx : x < n + 1 <;> [by_cases hxc : (x : ℤ) ≤ c <;> simp [hx, hxc]; simp [hx]]
    | some v =>
      rw [sum_eq_single u.2.val]
      · rw [dif_pos u.2.isLt]; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        by_cases huc : (u.2.val : ℤ) ≤ c
        · rw [if_pos huc]
          by_cases huv : u.2 = v.2
          · simp [huv, huc, congrArg Fin.val huv.symm]
          · simp [huv, show v.2.val ≠ u.2.val from fun h => huv (Fin.ext h.symm)]
        · simp [huc]
      · intro x _ hne
        by_cases hx : x < n + 1
        · rw [dif_pos hx]; by_cases hxc : (x : ℤ) ≤ c
          · rw [if_pos hxc]; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
            rw [if_neg (by omega), if_neg (by omega), sub_self]
          · rw [if_neg hxc]
        · rw [dif_neg hx]
      · intro hm'; exact absurd (mem_range.mpr u.2.isLt) hm'

lemma winding_eq_steps (W : List (DV m n)) (i : ℕ) (c : ℤ) :
    winding W i c = ∑ k ∈ range (W.length - 1),
      match W[k]?, W[k + 1]? with
      | some u, some v =>
        if u.2 = v.2 ∧ (u.2.val : ℤ) ≤ c then
          (if u.1.val = i ∧ v.1.val = i + 1 then (1 : ℤ) else 0) -
          (if u.1.val = i + 1 ∧ v.1.val = i then (1 : ℤ) else 0)
        else 0
      | _, _ => 0 := by
  rw [← sum_vdir_cut W (fun _ => i) c]; exact sum_congr rfl fun x hx => by rw [dif_pos (mem_range.mp hx)]

lemma winding_right_edge {g : HGrid m n} {hm : 2 ≤ m} (ow : OptWalk g hm)
    {i : ℕ} (hi : i + 1 < m) : winding ow.W i n = 1 := by
  let f : DV m n → ℤ := fun u => if i < u.1.val then 1 else 0
  have htel := ow.cut_sum f 0 1 (fun _ h => by simp [f, h]) (fun _ h => by simp only [f, h]; rw [if_pos (by omega)])
  rw [sub_zero] at htel; rw [← htel, winding_eq_steps]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k + 1 < ow.W.length := by have := mem_range.mp hk; have := ow.hlen; omega
  have hku : ow.W[k]? = some ow.W[k] := List.getElem?_eq_getElem (by omega)
  have hkv : ow.W[k + 1]? = some ow.W[k + 1] := List.getElem?_eq_getElem hk'
  rcases ow.hgeo k hk' _ _ hku hkv with ⟨_, hst, _⟩
  rw [hku, hkv]; simp only [Option.elim_some, Nat.cast_le]
  set u := ow.W[k]; set v := ow.W[k + 1]
  have hu_le : u.2.val ≤ n := by have := u.2.isLt; omega
  rcases hst with ⟨he, hr, _, _⟩ | ⟨he, hl, _, _⟩ | ⟨hd, hx, _⟩ | ⟨hu, hx, _⟩
  · have : u.1.val = v.1.val := congrArg Fin.val he
    simp only [f, show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega, false_and, ↓reduceIte]; split_ifs <;> omega
  · have : u.1.val = v.1.val := congrArg Fin.val he
    simp only [f, show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega, false_and, ↓reduceIte]; split_ifs <;> omega
  · simp only [f, ← hx, hu_le, and_self, ↓reduceIte]; split_ifs <;> omega
  · simp only [f, ← hx, hu_le, and_self, ↓reduceIte]; split_ifs <;> omega

lemma winding_kirchhoff {g : HGrid m n} {hm : 2 ≤ m} (ow : OptWalk g hm)
    {i c : ℕ} (hi1 : 0 < i) (hi2 : i + 1 < m) (_hc : c < n) :
    winding ow.W i c - winding ow.W (i - 1) c = -hdir ow.W i c := by
  let f : DV m n → ℤ := fun u => if u.1.val = i ∧ u.2.val ≤ c then 1 else 0
  have htel := ow.cut_sum f 0 0 (fun _ h => by simp only [f, h]; rw [if_neg (by omega)]) (fun _ h => by simp only [f, h]; rw [if_neg (by omega)])
  rw [sub_self] at htel
  suffices hsum : winding ow.W (i - 1) c - winding ow.W i c - hdir ow.W i c =
      ∑ k ∈ range (ow.W.length - 1), ((ow.W[k + 1]?).elim 0 f - (ow.W[k]?).elim 0 f) by omega
  rw [winding_eq_steps, winding_eq_steps]; unfold hdir; rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k + 1 < ow.W.length := by have := mem_range.mp hk; have := ow.hlen; omega
  have hku : ow.W[k]? = some ow.W[k] := List.getElem?_eq_getElem (by omega)
  have hkv : ow.W[k + 1]? = some ow.W[k + 1] := List.getElem?_eq_getElem hk'
  rcases ow.hgeo k hk' _ _ hku hkv with ⟨_, hst, _⟩
  rw [hku, hkv]; simp only [Option.elim_some, Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.cast_le]
  set u := ow.W[k]; set v := ow.W[k + 1]
  rcases hst with ⟨he, hr, _, _⟩ | ⟨he, hl, _, _⟩ | ⟨hd, hx, _⟩ | ⟨hu, hx, _⟩
  · have := congrArg Fin.val he
    simp only [f, show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega, false_and, ↓reduceIte]; split_ifs <;> omega
  · have := congrArg Fin.val he
    simp only [f, show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega, false_and, ↓reduceIte]; split_ifs <;> omega
  · have := congrArg Fin.val hx
    rw [if_neg (by omega : ¬ ((u.1.val = i ∧ u.2.val = c) ∧ v.1.val = i ∧ v.2.val = c + 1)),
        if_neg (by omega : ¬ ((u.1.val = i ∧ u.2.val = c + 1) ∧ v.1.val = i ∧ v.2.val = c))]
    by_cases huc : u.2.val ≤ c
    · simp only [f, ← hx, huc, and_true]; split_ifs <;> omega
    · simp only [f, ← hx, huc, and_false, ↓reduceIte]; omega
  · have := congrArg Fin.val hx
    rw [if_neg (by omega : ¬ ((u.1.val = i ∧ u.2.val = c) ∧ v.1.val = i ∧ v.2.val = c + 1)),
        if_neg (by omega : ¬ ((u.1.val = i ∧ u.2.val = c + 1) ∧ v.1.val = i ∧ v.2.val = c))]
    by_cases huc : u.2.val ≤ c
    · simp only [f, ← hx, huc, and_true]; split_ifs <;> omega
    · simp only [f, ← hx, huc, and_false, ↓reduceIte]; omega

/-! ### Discrete Jordan Winding Theorem (`winding ow.W i c ∈ {0, 1}`) via Mod-2 Boundary & Tree Depth -/

inductive GEdge (m n : ℕ) where
  | h (i : Fin m) (c : Fin n) : GEdge m n
  | v (i : Fin (m - 1)) (x : Fin (n + 1)) : GEdge m n
  deriving DecidableEq

instance instFintypeGEdge (m n : ℕ) : Fintype (GEdge m n) :=
  Fintype.ofEquiv ((Fin m × Fin n) ⊕ (Fin (m - 1) × Fin (n + 1)))
    { toFun := Sum.elim (fun p => GEdge.h p.1 p.2) (fun p => GEdge.v p.1 p.2)
      invFun := fun | GEdge.h i c => Sum.inl (i, c) | GEdge.v i x => Sum.inr (i, x)
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun e => by cases e <;> rfl }

def edgeInW (W : List (DV m n)) (u v : DV m n) : Prop :=
  ∃ k, k + 1 < W.length ∧ ((W[k]? = some u ∧ W[k + 1]? = some v) ∨ (W[k]? = some v ∧ W[k + 1]? = some u))

def inT0 (W : List (DV m n)) : GEdge m n → Prop
  | GEdge.h i c => i.val = 0 ∨ i.val = m - 1 ∨ edgeInW W (i, ⟨c.val, by omega⟩) (i, ⟨c.val + 1, by omega⟩)
  | GEdge.v i x => edgeInW W (⟨i.val, by omega⟩, x) (⟨i.val + 1, by omega⟩, x)

lemma walk_step_ne_of_not_edgeInW (W : List (DV m n)) {u v : DV m n} (hnot : ¬ edgeInW W u v)
    {k : ℕ} (hk : k ∈ range (W.length - 1)) :
    ¬ ((W[k]?).map (fun p => (p.1.val, p.2.val)) = some (u.1.val, u.2.val) ∧
       (W[k + 1]?).map (fun p => (p.1.val, p.2.val)) = some (v.1.val, v.2.val)) := by
  have hk' : k + 1 < W.length := by have := mem_range.mp hk; cases h0 : W.length <;> [simp [h0] at this; omega]
  have hku : W[k]? = some W[k] := List.getElem?_eq_getElem (by omega)
  have hkv : W[k + 1]? = some W[k + 1] := List.getElem?_eq_getElem hk'
  rintro ⟨ha, hb⟩; rw [hku] at ha; rw [hkv] at hb
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha hb
  exact hnot ⟨k, hk', Or.inl ⟨by rw [hku]; exact congrArg some (Prod.ext (Fin.ext ha.1) (Fin.ext ha.2)),
    by rw [hkv]; exact congrArg some (Prod.ext (Fin.ext hb.1) (Fin.ext hb.2))⟩⟩

lemma edgeInW_symm {W : List (DV m n)} {u v : DV m n} (h : edgeInW W u v) : edgeInW W v u :=
  let ⟨k, hk, h0⟩ := h; ⟨k, hk, h0.symm⟩

lemma vdir_eq_zero_of_not_edgeInW (W : List (DV m n)) {i x : ℕ} (hi : i + 1 < m) (hx : x ≤ n)
    (hnot : ¬ edgeInW W (⟨i, by omega⟩, ⟨x, by omega⟩) (⟨i + 1, hi⟩, ⟨x, by omega⟩)) : vdir W i x = 0 :=
  sum_eq_zero fun k hk => by
    rw [if_neg (walk_step_ne_of_not_edgeInW W hnot hk),
        if_neg (walk_step_ne_of_not_edgeInW W (mt edgeInW_symm hnot) hk), sub_self]

lemma hdir_eq_zero_of_not_edgeInW (W : List (DV m n)) {i c : ℕ} (hi : i < m) (hc : c < n)
    (hnot : ¬ edgeInW W (⟨i, hi⟩, ⟨c, by omega⟩) (⟨i, hi⟩, ⟨c + 1, by omega⟩)) : hdir W i c = 0 :=
  sum_eq_zero fun k hk => by
    rw [if_neg (walk_step_ne_of_not_edgeInW W hnot hk),
        if_neg (walk_step_ne_of_not_edgeInW W (mt edgeInW_symm hnot) hk), sub_self]

abbrev Sq (m n : ℕ) := Fin (m - 1) × Fin n

def sqBorders (Q : Sq m n) : GEdge m n → Prop
  | GEdge.h i c => c = Q.2 ∧ (i.val = Q.1.val ∨ i.val = Q.1.val + 1)
  | GEdge.v i x => i = Q.1 ∧ (x.val = Q.2.val ∨ x.val = Q.2.val + 1)

def edgeEndpoints (hm : 2 ≤ m) : GEdge m n → DV m n × DV m n
  | GEdge.h i c => ((i, ⟨c.val, by omega⟩), (i, ⟨c.val + 1, by omega⟩))
  | GEdge.v i x => ((⟨i.val, by omega⟩, x), (⟨i.val + 1, by omega⟩, x))

def edgeInc (hm : 2 ≤ m) (u : DV m n) (e : GEdge m n) : Prop :=
  (edgeEndpoints hm e).1 = u ∨ (edgeEndpoints hm e).2 = u

lemma GEdge.eq_of_edgeEndpoints {hm : 2 ≤ m} {e1 e2 : GEdge m n} {u v : DV m n}
    (h1 : ((edgeEndpoints hm e1).1 = u ∧ (edgeEndpoints hm e1).2 = v) ∨
          ((edgeEndpoints hm e1).1 = v ∧ (edgeEndpoints hm e1).2 = u))
    (h2 : ((edgeEndpoints hm e2).1 = u ∧ (edgeEndpoints hm e2).2 = v) ∨
          ((edgeEndpoints hm e2).1 = v ∧ (edgeEndpoints hm e2).2 = u)) : e1 = e2 := by
  cases e1 <;> cases e2
  all_goals rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
    simp only [edgeEndpoints, Prod.ext_iff, Fin.ext_iff] at a1 b1 a2 b2
  all_goals first | (exfalso; omega) | (congr 1 <;> exact Fin.ext (by omega))

lemma sq_deg_even (hm : 2 ≤ m) (Q : Sq m n) (u : DV m n) :
    Even ((univ : Finset (GEdge m n)).filter fun e => edgeInc hm u e ∧ sqBorders Q e).card := by
  let eTop : GEdge m n := GEdge.h ⟨Q.1.val, by omega⟩ Q.2
  let eBot : GEdge m n := GEdge.h ⟨Q.1.val + 1, by omega⟩ Q.2
  let eL : GEdge m n := GEdge.v Q.1 ⟨Q.2.val, by omega⟩
  let eR : GEdge m n := GEdge.v Q.1 ⟨Q.2.val + 1, by omega⟩
  have hset : (univ.filter fun e => edgeInc hm u e ∧ sqBorders Q e) = ({eTop, eBot, eL, eR} : Finset (GEdge m n)).filter (edgeInc hm u) := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; constructor
    · rintro ⟨hi, hb⟩; refine ⟨?_, hi⟩
      cases e with
      | h i c => rcases hb with ⟨rfl, h1 | h2⟩ <;> [exact Or.inl (by simp [eTop]; exact Fin.ext h1); exact Or.inr (Or.inl (by simp [eBot]; exact Fin.ext h2))]
      | v i x => rcases hb with ⟨rfl, h1 | h2⟩ <;> [exact Or.inr (Or.inr (Or.inl (by simp [eL]; exact Fin.ext h1))); exact Or.inr (Or.inr (Or.inr (by simp [eR]; exact Fin.ext h2)))]
    · rintro ⟨hm', hi⟩; refine ⟨hi, ?_⟩; rcases hm' with rfl | rfl | rfl | rfl <;> simp [sqBorders, eTop, eBot, eL, eR]
  rw [hset, card_filter]
  have hd1 : eTop ∉ ({eBot, eL, eR} : Finset (GEdge m n)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => by have := congrArg (fun | GEdge.h i _ => i.val | _ => 0) h; simp [eTop, eBot] at this, by simp [eTop, eL], by simp [eTop, eR]⟩
  have hd2 : eBot ∉ ({eL, eR} : Finset (GEdge m n)) := by simp [eBot, eL, eR]
  have hd3 : eL ∉ ({eR} : Finset (GEdge m n)) := by
    simp only [mem_singleton]; intro h; have := congrArg (fun | GEdge.v _ y => y.val | _ => 0) h; simp [eL, eR] at this
  rw [sum_insert hd1, sum_insert hd2, sum_insert hd3, sum_singleton]
  have h1 : edgeInc hm u eTop ↔ u.1.val = Q.1.val ∧ (u.2.val = Q.2.val ∨ u.2.val = Q.2.val + 1) := by simp only [edgeInc, edgeEndpoints, eTop, Prod.ext_iff, Fin.ext_iff]; omega
  have h2 : edgeInc hm u eBot ↔ u.1.val = Q.1.val + 1 ∧ (u.2.val = Q.2.val ∨ u.2.val = Q.2.val + 1) := by simp only [edgeInc, edgeEndpoints, eBot, Prod.ext_iff, Fin.ext_iff]; omega
  have h3 : edgeInc hm u eL ↔ (u.1.val = Q.1.val ∨ u.1.val = Q.1.val + 1) ∧ u.2.val = Q.2.val := by simp only [edgeInc, edgeEndpoints, eL, Prod.ext_iff, Fin.ext_iff]; omega
  have h4 : edgeInc hm u eR ↔ (u.1.val = Q.1.val ∨ u.1.val = Q.1.val + 1) ∧ u.2.val = Q.2.val + 1 := by simp only [edgeInc, edgeEndpoints, eR, Prod.ext_iff, Fin.ext_iff]; omega
  simp only [h1, h2, h3, h4, Nat.even_iff]; split_ifs <;> omega

lemma sq_linked_winding_eq {g : HGrid m n} {hm : 2 ≤ m} (ow : OptWalk g hm)
    {Q1 Q2 : Sq m n} {e : GEdge m n} (hnotT0 : ¬ inT0 ow.W e) (hb1 : sqBorders Q1 e) (hb2 : sqBorders Q2 e) :
    winding ow.W Q1.1.val Q1.2.val = winding ow.W Q2.1.val Q2.2.val := by
  cases e with
  | h r j =>
    rcases hb1 with ⟨rfl, h1 | h1⟩ <;> rcases hb2 with ⟨hc2, h2 | h2⟩
    · rw [(Prod.ext (Fin.ext (by omega)) hc2 : Q1 = Q2)]
    · have hk := winding_kirchhoff ow (by omega : 0 < r.val) (by have := Q1.1.isLt; omega) Q1.2.isLt
      have hhd := hdir_eq_zero_of_not_edgeInW ow.W r.isLt Q1.2.isLt (fun hw => hnotT0 (Or.inr (Or.inr hw)))
      rw [← hc2, show Q1.1.val = r.val by omega, show Q2.1.val = r.val - 1 by omega]; omega
    · have hk := winding_kirchhoff ow (by omega : 0 < r.val) (by have := Q2.1.isLt; omega) Q1.2.isLt
      have hhd := hdir_eq_zero_of_not_edgeInW ow.W r.isLt Q1.2.isLt (fun hw => hnotT0 (Or.inr (Or.inr hw)))
      rw [← hc2, show Q2.1.val = r.val by omega, show Q1.1.val = r.val - 1 by omega]; omega
    · rw [(Prod.ext (Fin.ext (by omega)) hc2 : Q1 = Q2)]
  | v r x =>
    rcases hb1 with ⟨rfl, h1 | h1⟩ <;> rcases hb2 with ⟨hi2, h2 | h2⟩
    · rw [(Prod.ext hi2 (Fin.ext (by omega)) : Q1 = Q2)]
    · have hvd := vdir_eq_zero_of_not_edgeInW ow.W (i := Q1.1.val) (x := x.val) (by omega) (by omega) hnotT0
      have hstep := winding_step_right ow.W Q1.1.val Q1.2.val (by omega)
      rw [← hi2, show (Q2.2.val : ℤ) = (Q1.2.val : ℤ) - 1 by omega]; rw [h1] at hvd; omega
    · have hvd := vdir_eq_zero_of_not_edgeInW ow.W (i := Q1.1.val) (x := x.val) (by omega) (by omega) hnotT0
      have hstep := winding_step_right ow.W Q1.1.val Q2.2.val (by omega)
      rw [← hi2, show (Q1.2.val : ℤ) = (Q2.2.val : ℤ) - 1 by omega]; rw [h2] at hvd; omega
    · rw [(Prod.ext hi2 (Fin.ext (by omega)) : Q1 = Q2)]

lemma t0_no_nonempty_even_subgraph {g : HGrid m n} {hm : 2 ≤ m} (ow : OptWalk g hm)
    {inC : GEdge m n → Prop} (hC_sub : ∀ e, inC e → inT0 ow.W e) (hC_ne : ∃ e, inC e)
    (hC_even : ∀ u : DV m n, Even (univ.filter fun e => edgeInc hm u e ∧ inC e).card) : False := by
  have hneW : ow.W ≠ [] := List.ne_nil_of_length_pos (by have := ow.hlen; omega)
  let u0 : DV m n := ow.W.head hneW; let u1 : DV m n := ow.W.getLast hneW
  have hu0 : ow.W.head? = some u0 := List.head?_eq_some_head hneW
  have hu1 : ow.W.getLast? = some u1 := List.getLast?_eq_some_getLast hneW
  let K := ow.W.length - 1
  let depth (u : DV m n) : ℕ :=
    if u.1.val = 0 then Int.natAbs ((u.2.val : ℤ) - u0.2.val)
    else if u.1.val = m - 1 then K + Int.natAbs ((u.2.val : ℤ) - u1.2.val)
    else ow.W.idxOf u
  have hW_0 : ow.W[0]'(by have := ow.hlen; omega) = u0 := by
    have h1 : ow.W[0]? = some (ow.W[0]'(by have := ow.hlen; omega)) := List.getElem?_eq_getElem _
    rw [← List.head?_eq_getElem?, hu0] at h1; exact Option.some.inj h1.symm
  have hW_K : ow.W[K]'(by have := ow.hlen; omega) = u1 := by
    have h1 : ow.W[K]? = some (ow.W[K]'(by have := ow.hlen; omega)) := List.getElem?_eq_getElem _
    rw [← List.getLast?_eq_getElem?, hu1] at h1; exact Option.some.inj h1.symm
  have hW_depth : ∀ k (hk : k < ow.W.length), depth ow.W[k] = k := fun k hk => by
    by_cases hk0 : k = 0
    · subst hk0; rw [hW_0]; simp [depth, ow.hhead u0 hu0]
    · by_cases hkK : k = K
      · subst hkK; rw [hW_K]; simp only [depth, ow.hlast u1 hu1, show m - 1 ≠ 0 by omega, ↓reduceIte, sub_self, Int.natAbs_zero, add_zero]
      · have hint_k := ow.hint k (by omega) (by omega) ow.W[k] (List.getElem?_eq_getElem hk)
        simp only [depth, show ow.W[k].1.val ≠ 0 by omega, show ow.W[k].1.val ≠ m - 1 by omega, ↓reduceIte]
        exact List.Nodup.idxOf_getElem ow.hnodup k hk
  have hedge_W : ∀ (e : GEdge m n) (u v : DV m n), edgeInW ow.W (edgeEndpoints hm e).1 (edgeEndpoints hm e).2 →
      ((edgeEndpoints hm e).1 = u ∧ (edgeEndpoints hm e).2 = v ∨ (edgeEndpoints hm e).1 = v ∧ (edgeEndpoints hm e).2 = u) →
      ∃ k, ∃ hk : k + 1 < ow.W.length, (ow.W[k]'(by omega) = u ∧ ow.W[k + 1]'hk = v) ∨ (ow.W[k]'(by omega) = v ∧ ow.W[k + 1]'hk = u) := by
    rintro e u v ⟨k, hk, hkv⟩ huv
    have hkv' : (ow.W[k]'(by omega) = (edgeEndpoints hm e).1 ∧ ow.W[k + 1]'hk = (edgeEndpoints hm e).2) ∨
        (ow.W[k]'(by omega) = (edgeEndpoints hm e).2 ∧ ow.W[k + 1]'hk = (edgeEndpoints hm e).1) := by
      rcases hkv with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at ha <;>
        rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hb <;>
        [exact Or.inl ⟨ha, hb⟩; exact Or.inr ⟨ha, hb⟩]
    refine ⟨k, hk, ?_⟩
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hkv' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨ha.trans h1, hb.trans h2⟩
    · exact Or.inr ⟨ha.trans h2, hb.trans h1⟩
    · exact Or.inr ⟨ha.trans h1, hb.trans h2⟩
    · exact Or.inl ⟨ha.trans h2, hb.trans h1⟩
  have hhoriz_uv : ∀ (r : Fin m) (j : Fin n) (u v : DV m n),
      ((edgeEndpoints hm (GEdge.h r j)).1 = u ∧ (edgeEndpoints hm (GEdge.h r j)).2 = v ∨
       (edgeEndpoints hm (GEdge.h r j)).1 = v ∧ (edgeEndpoints hm (GEdge.h r j)).2 = u) →
      (u.1 = r ∧ v.1 = r) ∧ ((u.2.val = j.val ∧ v.2.val = j.val + 1) ∨ (v.2.val = j.val ∧ u.2.val = j.val + 1)) := by
    rintro r j u v (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only [edgeEndpoints] at h1 h2
    · exact ⟨⟨congrArg Prod.fst h1.symm, congrArg Prod.fst h2.symm⟩, Or.inl ⟨congrArg (fun q => q.2.val) h1.symm, congrArg (fun q => q.2.val) h2.symm⟩⟩
    · exact ⟨⟨congrArg Prod.fst h2.symm, congrArg Prod.fst h1.symm⟩, Or.inr ⟨congrArg (fun q => q.2.val) h1.symm, congrArg (fun q => q.2.val) h2.symm⟩⟩
  have hT0_parent : ∀ u : DV m n, ∃ p : DV m n, ∀ e : GEdge m n, inT0 ow.W e → ∀ v : DV m n,
      ((edgeEndpoints hm e).1 = u ∧ (edgeEndpoints hm e).2 = v ∨ (edgeEndpoints hm e).1 = v ∧ (edgeEndpoints hm e).2 = u) →
      depth v ≠ depth u ∧ (depth v < depth u → v = p) := by
    intro u
    by_cases hu0r : u.1.val = 0
    · let p : DV m n := (u.1, if hlt : u.2.val < u0.2.val then ⟨u.2.val + 1, by have := u0.2.isLt; omega⟩
        else if hgt : u0.2.val < u.2.val then ⟨u.2.val - 1, by omega⟩ else u.2)
      refine ⟨p, fun e heT v huv => ?_⟩
      cases e with
      | h r j =>
        rcases hhoriz_uv r j u v huv with ⟨⟨hu1', hv1'⟩, ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩⟩ <;>
        · have hv0 : v.1.val = 0 := by rw [hv1', ← hu1']; exact hu0r
          simp only [depth, hu0r, hv0, ↓reduceIte]; refine ⟨by omega, fun _ => ?_⟩
          exact Prod.ext (by rw [hv1', ← hu1']) (Fin.ext (by dsimp only [p]; split_ifs <;> (try dsimp) <;> omega))
      | v r x =>
        rcases hedge_W (GEdge.v r x) u v heT huv with ⟨k, hk, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · rw [← ha, ← hb, hW_depth k (by omega), hW_depth (k + 1) hk]; exact ⟨by omega, fun h => by omega⟩
        · have hk1_0 : ow.W[k + 1].1.val = 0 := by rw [hb]; exact hu0r
          have hk_lt : k + 1 < K := by
            by_contra hge
            have hweq : ow.W[k + 1] = ow.W[K]'(by have := ow.hlen; omega) := by congr 1; omega
            have := ow.hlast u1 hu1; rw [hweq, hW_K] at hk1_0; omega
          have := (ow.hint (k + 1) (by omega) (by omega) ow.W[k + 1] (List.getElem?_eq_getElem hk)).1; omega
    · by_cases huLast : u.1.val = m - 1
      · let p : DV m n :=
          if hlt : u.2.val < u1.2.val then (u.1, ⟨u.2.val + 1, by have := u1.2.isLt; omega⟩)
          else if hgt : u1.2.val < u.2.val then (u.1, ⟨u.2.val - 1, by omega⟩)
          else ow.W[K - 1]'(by have := ow.hlen; omega)
        refine ⟨p, fun e heT v huv => ?_⟩
        cases e with
        | h r j =>
          rcases hhoriz_uv r j u v huv with ⟨⟨hu1', hv1'⟩, ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩⟩ <;>
          · have hvLast : v.1.val = m - 1 := by rw [hv1', ← hu1']; exact huLast
            simp only [depth, huLast, hvLast, show m - 1 ≠ 0 by omega, ↓reduceIte]; refine ⟨by omega, fun _ => ?_⟩
            dsimp only [p]; split_ifs <;> first | omega | exact Prod.ext (by rw [hv1', ← hu1']) (Fin.ext (by dsimp; omega))
        | v r x =>
          rcases hedge_W (GEdge.v r x) u v heT huv with ⟨k, hk, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
          · have hk_row : ow.W[k].1.val = m - 1 := by rw [ha]; exact huLast
            by_cases hk0 : k = 0
            · subst hk0; rw [hW_0] at hk_row; have := ow.hhead u0 hu0; omega
            · have := (ow.hint k (by omega) hk ow.W[k] (List.getElem?_eq_getElem (by omega))).2; omega
          · have hk1_row : ow.W[k + 1].1.val = m - 1 := by rw [hb]; exact huLast
            have hk1_K : k + 1 = K := by
              by_contra hne; have := (ow.hint (k + 1) (by omega) (by omega) ow.W[k + 1] (List.getElem?_eq_getElem hk)).2; omega
            have hu_eq : u = u1 := by
              have hweq : ow.W[k + 1] = ow.W[K]'(by have := ow.hlen; omega) := by congr 1
              rw [← hb, hweq, hW_K]
            rw [← ha, ← hb, hW_depth k (by omega), hW_depth (k + 1) hk]
            refine ⟨by omega, fun _ => ?_⟩; simp only [p, hu_eq, lt_irrefl, ↓reduceDIte]; congr 1; omega
      · let t := ow.W.idxOf u
        let p : DV m n := if h : 0 < t ∧ t < ow.W.length then ow.W[t - 1]'(by omega) else u
        refine ⟨p, fun e heT v huv => ?_⟩
        have hedW : edgeInW ow.W (edgeEndpoints hm e).1 (edgeEndpoints hm e).2 := by
          cases e with
          | h r j =>
            have hr : r = u.1 := huv.elim (fun h => congrArg Prod.fst h.1) (fun h => congrArg Prod.fst h.2)
            rcases heT with h0 | hl | hw <;> [exact absurd (hr ▸ h0) hu0r; exact absurd (hr ▸ hl) huLast; exact hw]
          | v _ _ => exact heT
        rcases hedge_W e u v hedW huv with ⟨k, hk, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · rw [← ha, ← hb, hW_depth k (by omega), hW_depth (k + 1) hk]; exact ⟨by omega, fun h => by omega⟩
        · have ht_eq : t = k + 1 := by dsimp only [t]; rw [← hb, List.Nodup.idxOf_getElem ow.hnodup (k + 1) hk]
          rw [← ha, ← hb, hW_depth k (by omega), hW_depth (k + 1) hk]
          refine ⟨by omega, fun _ => ?_⟩; dsimp only [p]; rw [dif_pos (show 0 < t ∧ t < ow.W.length by omega)]; congr 1; omega
  let V_C : Finset (DV m n) := univ.filter fun u => ∃ e, edgeInc hm u e ∧ inC e
  have hVC_ne : V_C.Nonempty := let ⟨e, he⟩ := hC_ne; ⟨(edgeEndpoints hm e).1, mem_filter.mpr ⟨mem_univ _, e, Or.inl rfl, he⟩⟩
  rcases mem_image.mp (max'_mem (V_C.image depth) (hVC_ne.image _)) with ⟨u_max, hu_mem, hu_d⟩
  rcases (mem_filter.mp hu_mem).2 with ⟨e0, he0_inc, he0_C⟩
  rcases hT0_parent u_max with ⟨p_max, hp_max⟩
  have hget : ∀ e, edgeInc hm u_max e → inC e →
      ((edgeEndpoints hm e).1 = u_max ∧ (edgeEndpoints hm e).2 = p_max) ∨
      ((edgeEndpoints hm e).1 = p_max ∧ (edgeEndpoints hm e).2 = u_max) := by
    intro e hi' hc'; have hT' := hC_sub e hc'
    rcases hi' with h1 | h2
    · have hle := le_max' (V_C.image depth) _ (mem_image_of_mem depth (mem_filter.mpr ⟨mem_univ _, e, Or.inr rfl, hc'⟩))
      have hp := hp_max e hT' (edgeEndpoints hm e).2 (Or.inl ⟨h1, rfl⟩)
      exact Or.inl ⟨h1, hp.2 (by omega)⟩
    · have hle := le_max' (V_C.image depth) _ (mem_image_of_mem depth (mem_filter.mpr ⟨mem_univ _, e, Or.inl rfl, hc'⟩))
      have hp := hp_max e hT' (edgeEndpoints hm e).1 (Or.inr ⟨rfl, h2⟩)
      exact Or.inr ⟨hp.2 (by omega), h2⟩
  have hfilt : (univ.filter fun e => edgeInc hm u_max e ∧ inC e) = {e0} := by
    ext e; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => GEdge.eq_of_edgeEndpoints (hget e h1 h2) (hget e0 he0_inc he0_C), fun h => h ▸ ⟨he0_inc, he0_C⟩⟩
  have hev := hC_even u_max; rw [hfilt, card_singleton] at hev; exact Nat.not_even_one hev

lemma discrete_jordan_winding {g : HGrid m n} {hm : 2 ≤ m} (hn : 1 ≤ n)
    (ow : OptWalk g hm) {i c : ℕ} (hi : i + 1 < m) (hc : c < n) :
    winding ow.W i c = 0 ∨ winding ow.W i c = 1 := by
  let linked (Q1 Q2 : Sq m n) : Prop := ∃ e : GEdge m n, ¬ inT0 ow.W e ∧ sqBorders Q1 e ∧ sqBorders Q2 e
  let Q0 : Sq m n := (⟨i, by omega⟩, ⟨c, hc⟩)
  let S : Finset (Sq m n) := univ.filter fun Q => Relation.ReflTransGen linked Q0 Q
  have hQ0S : Q0 ∈ S := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  have hS_const : ∀ Q ∈ S, winding ow.W Q.1.val Q.2.val = winding ow.W i c := fun Q hQ => by
    have hr := (mem_filter.mp hQ).2; clear hQ
    induction hr with
    | refl => rfl
    | tail _ hstep ih => rcases hstep with ⟨e, hnot, hb1, hb2⟩; rw [← sq_linked_winding_eq ow hnot hb1 hb2]; exact ih
  let exitSq (Q : Sq m n) : Prop :=
    (Q.2.val = 0 ∧ ¬ inT0 ow.W (GEdge.v Q.1 ⟨0, Nat.zero_lt_succ n⟩)) ∨
    (Q.2.val = n - 1 ∧ ¬ inT0 ow.W (GEdge.v Q.1 ⟨n, Nat.lt_succ_self n⟩))
  by_cases hex : ∃ Q ∈ S, exitSq Q
  · rcases hex with ⟨Q, hQS, ⟨h0, hnot⟩ | ⟨hn1, hnot⟩⟩
    · rw [← hS_const Q hQS, h0]
      have hvd := vdir_eq_zero_of_not_edgeInW ow.W (i := Q.1.val) (x := 0) (by omega) (by omega) hnot
      have hstep := winding_step_right ow.W Q.1.val 0 (Nat.zero_le n)
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by omega, winding_neg_one] at hstep; left; omega
    · rw [← hS_const Q hQS]
      have hvd := vdir_eq_zero_of_not_edgeInW ow.W (i := Q.1.val) (x := n) (by omega) (le_refl n) hnot
      have hstep := winding_step_right ow.W Q.1.val n (le_refl n)
      have hre := winding_right_edge ow (i := Q.1.val) (by omega)
      rw [hn1, show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega]; right; omega
  · exfalso; push Not at hex
    let inC (e : GEdge m n) : Prop := Odd (S.filter fun Q => sqBorders Q e).card
    have hC_sub_T0 : ∀ e, inC e → inT0 ow.W e := by
      intro e heC; by_contra hnotT0
      have hne : (S.filter fun Q => sqBorders Q e).Nonempty := by
        by_contra hem; rw [not_nonempty_iff_eq_empty] at hem; simp [inC, hem] at heC
      rcases hne with ⟨Q1, hQ1⟩; rw [mem_filter] at hQ1
      have hpair_absurd : ∀ Qa Qb : Sq m n, Qa ≠ Qb → sqBorders Qa e → sqBorders Qb e →
          (∀ Q, sqBorders Q e → Q = Qa ∨ Q = Qb) → False := fun Qa Qb hne_ab hba hbb hall => by
        have hboth : Qa ∈ S ∧ Qb ∈ S := by
          rcases hall Q1 hQ1.2 with rfl | rfl
          · exact ⟨hQ1.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hQ1.1).2.tail ⟨e, hnotT0, hba, hbb⟩⟩⟩
          · exact ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hQ1.1).2.tail ⟨e, hnotT0, hbb, hba⟩⟩, hQ1.1⟩
        have hfilt : S.filter (fun Q => sqBorders Q e) = {Qa, Qb} := by
          ext Q; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨_, h⟩ => hall Q h, fun h => h.elim (fun h => h ▸ ⟨hboth.1, hba⟩) (fun h => h ▸ ⟨hboth.2, hbb⟩)⟩
        dsimp only [inC] at heC; rw [hfilt, card_pair hne_ab] at heC
        exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ heC
      cases e with
      | h r j =>
        have hr0 : r.val ≠ 0 := fun h => hnotT0 (Or.inl h)
        have hrl : r.val ≠ m - 1 := fun h => hnotT0 (Or.inr (Or.inl h))
        exact hpair_absurd (⟨r.val - 1, by omega⟩, j) (⟨r.val, by omega⟩, j)
          (fun h => by have := congrArg (fun q : Sq m n => q.1.val) h; dsimp at this; omega)
          ⟨rfl, Or.inr (by dsimp; omega)⟩ ⟨rfl, Or.inl rfl⟩
          fun Q ⟨hcQ, h1⟩ => h1.elim (fun h1 => Or.inr (Prod.ext (Fin.ext (by dsimp; omega)) hcQ.symm))
            (fun h1 => Or.inl (Prod.ext (Fin.ext (by dsimp; omega)) hcQ.symm))
      | v r x =>
        have hx0 : x.val ≠ 0 := fun h0 => by
          rcases hQ1.2 with ⟨rfl, h1 | h1⟩ <;> [exact hex Q1 hQ1.1 (Or.inl ⟨by omega, (Fin.ext h0 : x = ⟨0, Nat.zero_lt_succ n⟩) ▸ hnotT0⟩); omega]
        have hxn : x.val ≠ n := fun hnn => by
          rcases hQ1.2 with ⟨rfl, h1 | h1⟩ <;> [have := Q1.2.isLt; exact hex Q1 hQ1.1 (Or.inr ⟨by omega, (Fin.ext hnn : x = ⟨n, Nat.lt_succ_self n⟩) ▸ hnotT0⟩)]; omega
        exact hpair_absurd (r, ⟨x.val - 1, by omega⟩) (r, ⟨x.val, by omega⟩)
          (fun h => by have := congrArg (fun q : Sq m n => q.2.val) h; dsimp at this; omega)
          ⟨rfl, Or.inr (by dsimp; omega)⟩ ⟨rfl, Or.inl rfl⟩
          fun Q ⟨hiQ, h1⟩ => h1.elim (fun h1 => Or.inr (Prod.ext hiQ.symm (Fin.ext (by dsimp; omega))))
            (fun h1 => Or.inl (Prod.ext hiQ.symm (Fin.ext (by dsimp; omega))))
    have hC_ne : ∃ e : GEdge m n, inC e := by
      have hSne : S.Nonempty := ⟨Q0, hQ0S⟩
      rcases mem_image.mp (min'_mem (S.image fun Q => Q.1.val) (hSne.image _)) with ⟨Qmin, hQminS, hQmin_r⟩
      let eTop : GEdge m n := GEdge.h ⟨Qmin.1.val, by omega⟩ Qmin.2
      refine ⟨eTop, ?_⟩
      have hfilt : S.filter (fun Q => sqBorders Q eTop) = {Qmin} := by
        ext Q; simp only [mem_filter, mem_singleton]; constructor
        · rintro ⟨hQS, hcQ, hrQ | hrQ⟩
          · exact Prod.ext (Fin.ext hrQ.symm) hcQ.symm
          · have hle := min'_le (S.image fun q => q.1.val) Q.1.val (mem_image_of_mem _ hQS)
            dsimp only [eTop] at hrQ; rw [← hQmin_r] at hle; omega
        · rintro rfl; exact ⟨hQminS, rfl, Or.inl rfl⟩
      dsimp only [inC]; rw [hfilt, card_singleton]; exact ⟨0, rfl⟩
    have hC_even : ∀ u : DV m n, Even (univ.filter fun e => edgeInc hm u e ∧ inC e).card := fun u => by
      have hmod2 : ∀ s : Finset (GEdge m n), (s.filter inC).card % 2 = (∑ e ∈ s, (S.filter fun Q => sqBorders Q e).card) % 2 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [filter_insert, sum_insert ha]
          by_cases hac : inC a
          · rw [if_pos hac, card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]; have := Nat.odd_iff.mp hac; omega
          · rw [if_neg hac]; have := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hac); omega
      rw [Nat.even_iff, show (univ.filter fun e => edgeInc hm u e ∧ inC e) = (univ.filter (edgeInc hm u)).filter inC by ext; simp, hmod2]
      have hswap : ∑ e ∈ univ.filter (edgeInc hm u), (S.filter fun Q => sqBorders Q e).card =
          ∑ Q ∈ S, (univ.filter fun e => edgeInc hm u e ∧ sqBorders Q e).card := by
        simp_rw [card_filter]; rw [sum_comm]; refine sum_congr rfl fun Q _ => ?_
        rw [sum_filter]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp_all
      rw [hswap]
      have hsum_even : ∀ T : Finset (Sq m n), Even (∑ Q ∈ T, (univ.filter fun e => edgeInc hm u e ∧ sqBorders Q e).card) := fun T => by
        induction T using Finset.induction_on with
        | empty => simp
        | insert Q T hQT ihT => rw [sum_insert hQT]; exact Even.add (sq_deg_even hm Q u) ihT
      exact Nat.even_iff.mp (hsum_even S)
    exact t0_no_nonempty_even_subgraph ow hC_sub_T0 hC_ne (fun u => by convert hC_even u)

/-! ## Section 4.3: Level-Boundary Winding `w̃`, Corollaries 1 & 3, Lemma 1, Lemma A, Lemma 2, Theorem U -/

def wTilde (g : HGrid m n) (hm : 1 ≤ m) (W : List (DV m n)) (y : ℕ) (c : ℤ) : ℤ :=
  ∑ x ∈ range (n + 1), if hx : x < n + 1 then (if (x : ℤ) ≤ c then vdir W (lvlRow g hm ⟨x, hx⟩ y) x else 0) else 0

lemma wTilde_neg (hm : 1 ≤ m) (W : List (DV m n)) (y : ℕ) (c : ℤ) :
    wTilde g.neg hm W y c = wTilde g hm W y c := by unfold wTilde; simp only [lvlRow_neg]

lemma wTilde_neg_one (hm : 1 ≤ m) (W : List (DV m n)) (y : ℕ) :
    wTilde g hm W y (-1) = 0 := sum_eq_zero fun _ _ => by split_ifs <;> omega

lemma wTilde_step_right (hm : 1 ≤ m) (W : List (DV m n)) (y c : ℕ) (hc : c ≤ n) :
    wTilde g hm W y c - wTilde g hm W y ((c : ℤ) - 1) = vdir W (lvlRow g hm ⟨c, by omega⟩ y) c := by
  unfold wTilde; rw [← sum_sub_distrib, sum_eq_single c]
  · simp [show c < n + 1 by omega]
  · intro _ _ _; split_ifs <;> omega
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma step_cross_lvlRow_down (hm : 1 ≤ m)
    {u v : DV m n} (hd : u.1.val + 1 = v.1.val) (hx : u.2 = v.2) {y : ℕ} (hy : y + 1 < dualL g hm) :
    (if u.1.val = lvlRow g hm u.2 y ∧ v.1.val = lvlRow g hm u.2 y + 1 then (1 : ℤ) else 0) =
      (if y < dualY g hm v then 1 else 0) - (if y < dualY g hm u then 1 else 0) := by
  have h1 := le_lvlRow_iff g hm u.2 hy u.1.isLt
  have h2 := le_lvlRow_iff g hm u.2 hy v.1.isLt
  change u.1.val ≤ lvlRow g hm u.2 y ↔ dualY g hm u ≤ y at h1
  rw [show (⟨v.1.val, v.1.isLt⟩, u.2) = v from Prod.ext rfl hx] at h2
  split_ifs <;> omega

lemma step_cross_lvlRow_up (hm : 1 ≤ m)
    {u v : DV m n} (hu : v.1.val + 1 = u.1.val) (hx : u.2 = v.2) {y : ℕ} (hy : y + 1 < dualL g hm) :
    -(if u.1.val = lvlRow g hm u.2 y + 1 ∧ v.1.val = lvlRow g hm u.2 y then (1 : ℤ) else 0) =
      (if y < dualY g hm v then 1 else 0) - (if y < dualY g hm u then 1 else 0) := by
  have h := step_cross_lvlRow_down g hm hu hx.symm hy; rw [← hx] at h
  have : (if u.1.val = lvlRow g hm u.2 y + 1 ∧ v.1.val = lvlRow g hm u.2 y then (1 : ℤ) else 0) =
      (if v.1.val = lvlRow g hm u.2 y ∧ u.1.val = lvlRow g hm u.2 y + 1 then 1 else 0) := by split_ifs <;> omega
  omega

lemma dualY_horiz_step (hm : 1 ≤ m) {u v : DV m n}
    (h1 : u.1 = v.1) (h2 : u.2.val + 1 = v.2.val) (hh : canHoriz g u.1.val u.2.val) :
    dualY g hm u = dualY g hm v := by
  have h := dualY_horiz_eq g hm u.1.isLt (by have := v.2.isLt; omega) hh
  rwa [show (⟨u.1.val, u.1.isLt⟩, (⟨u.2.val, by omega⟩ : Fin (n + 1))) = u from rfl,
       show (⟨u.1.val, u.1.isLt⟩, (⟨u.2.val + 1, by omega⟩ : Fin (n + 1))) = v from Prod.ext h1 (Fin.ext h2)] at h

lemma wTilde_n {g : HGrid m n} {hm : 2 ≤ m} (ow : OptWalk g hm)
    {y : ℕ} (hy : y + 1 < dualL g (by omega)) : wTilde g (by omega) ow.W y n = 1 := by
  have hm1 : 1 ≤ m := by omega
  let f : DV m n → ℤ := fun u => if y < dualY g hm1 u then 1 else 0
  have htel := ow.cut_sum f 0 1
    (fun u hu => by rw [show u = (⟨0, by omega⟩, u.2) from Prod.ext (Fin.ext hu) rfl]; simp [f, dualY_row0])
    (fun u hu => by rw [show u = (⟨m - 1, by omega⟩, u.2) from Prod.ext (Fin.ext hu) rfl]; simp only [f, dualY_rowLast]; rw [if_pos (by omega)])
  rw [sub_zero] at htel; rw [← htel, show wTilde g hm1 ow.W y n = _ from sum_vdir_cut ow.W (fun x => lvlRow g hm1 x y) n]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k + 1 < ow.W.length := by have := mem_range.mp hk; have := ow.hlen; omega
  have hku : ow.W[k]? = some ow.W[k] := List.getElem?_eq_getElem (by omega)
  have hkv : ow.W[k + 1]? = some ow.W[k + 1] := List.getElem?_eq_getElem hk'
  rcases ow.hgeo k hk' _ _ hku hkv with ⟨_, hst, _⟩
  rw [hku, hkv]; simp only [Option.elim_some, Nat.cast_le]
  set u := ow.W[k]; set v := ow.W[k + 1]
  have hu_le : u.2.val ≤ n := by have := u.2.isLt; omega
  rcases hst with ⟨he, hr, hh, _⟩ | ⟨he, hl, hh, _⟩ | ⟨hd, hx, _⟩ | ⟨hu, hx, _⟩
  · simp [f, show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega, dualY_horiz_step g hm1 he hr hh]
  · simp [f, show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega,
      dualY_horiz_step g hm1 he.symm hl (by rw [← congrArg Fin.val he]; exact hh)]
  · simp only [f, ← hx, hu_le, and_self, ↓reduceIte, if_neg (by omega : ¬ (u.1.val = lvlRow g hm1 u.2 y + 1 ∧ v.1.val = lvlRow g hm1 u.2 y)), sub_zero]
    exact step_cross_lvlRow_down g hm1 hd hx hy
  · simp only [f, ← hx, hu_le, and_self, ↓reduceIte, if_neg (by omega : ¬ (u.1.val = lvlRow g hm1 u.2 y ∧ v.1.val = lvlRow g hm1 u.2 y + 1)), zero_sub]
    exact step_cross_lvlRow_up g hm1 hu hx hy

lemma wTilde_eq_winding {g : HGrid m n} {hm : 2 ≤ m} (ow : OptWalk g hm)
    {y c : ℕ} (hy : y + 1 < dualL g (by omega)) (hc : c ≤ n) :
    wTilde g (by omega) ow.W y c = winding ow.W (lvlRow g (by omega) ⟨c, by omega⟩ y) c := by
  have hm1 : 1 ≤ m := by omega
  let r0 := lvlRow g hm1 ⟨c, by omega⟩ y
  let f : DV m n → ℤ := fun u => (if u.2.val ≤ c ∧ y < dualY g hm1 u then 1 else 0) - (if u.2.val ≤ c ∧ r0 < u.1.val then 1 else 0)
  have hr0_lt : r0 + 1 < m := lvlRow_lt g hm1 ⟨c, by omega⟩ hy
  have htel := ow.cut_sum f 0 0
    (fun u hu => by rw [show u = (⟨0, by omega⟩, u.2) from Prod.ext (Fin.ext hu) rfl]; simp [f, dualY_row0])
    (fun u hu => by rw [show u = (⟨m - 1, by omega⟩, u.2) from Prod.ext (Fin.ext hu) rfl]; simp only [f, dualY_rowLast]; split_ifs <;> omega)
  rw [sub_self] at htel
  suffices hdiff : wTilde g hm1 ow.W y c - winding ow.W r0 c =
      ∑ k ∈ range (ow.W.length - 1), ((ow.W[k + 1]?).elim 0 f - (ow.W[k]?).elim 0 f) by
    change wTilde g hm1 ow.W y c = winding ow.W r0 c; omega
  rw [show wTilde g hm1 ow.W y c = _ from sum_vdir_cut ow.W (fun x => lvlRow g hm1 x y) c, winding_eq_steps, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k + 1 < ow.W.length := by have := mem_range.mp hk; have := ow.hlen; omega
  have hku : ow.W[k]? = some ow.W[k] := List.getElem?_eq_getElem (by omega)
  have hkv : ow.W[k + 1]? = some ow.W[k + 1] := List.getElem?_eq_getElem hk'
  rcases ow.hgeo k hk' _ _ hku hkv with ⟨_, hst, _⟩
  rw [hku, hkv]; simp only [Option.elim_some, Nat.cast_le]
  set u := ow.W[k]; set v := ow.W[k + 1]
  have hcol_c : ∀ a : DV m n, a.2.val = c → f a = 0 := fun a ha => by
    have hiff := le_lvlRow_iff g hm1 ⟨c, by omega⟩ hy a.1.isLt
    rw [show (⟨a.1.val, a.1.isLt⟩, (⟨c, by omega⟩ : Fin (n + 1))) = a from Prod.ext rfl (Fin.ext ha.symm)] at hiff
    simp only [f, r0]; split_ifs <;> omega
  rcases hst with ⟨he, hr, hh, _⟩ | ⟨he, hl, hh, _⟩ | ⟨hd, hx, _⟩ | ⟨hu, hx, _⟩
  · simp only [show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega, false_and, ↓reduceIte, sub_self]
    have hYeq := dualY_horiz_step g hm1 he hr hh; have hrw : u.1.val = v.1.val := congrArg Fin.val he
    by_cases huc : u.2.val < c
    · simp [f, show u.2.val ≤ c by omega, show v.2.val ≤ c by omega, hYeq, hrw]
    · by_cases heq : u.2.val = c
      · rw [hcol_c u heq]; simp [f, show ¬ v.2.val ≤ c by omega]
      · simp [f, show ¬ u.2.val ≤ c by omega, show ¬ v.2.val ≤ c by omega]
  · simp only [show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega, false_and, ↓reduceIte, sub_self]
    have hYeq := dualY_horiz_step g hm1 he.symm hl (by rw [← congrArg Fin.val he]; exact hh); have hrw : u.1.val = v.1.val := congrArg Fin.val he
    by_cases hvc : v.2.val < c
    · simp [f, show u.2.val ≤ c by omega, show v.2.val ≤ c by omega, hYeq, hrw]
    · by_cases heq : v.2.val = c
      · rw [hcol_c v heq]; simp [f, show ¬ u.2.val ≤ c by omega]
      · simp [f, show ¬ u.2.val ≤ c by omega, show ¬ v.2.val ≤ c by omega]
  · by_cases huc : u.2.val ≤ c
    · have hvc : v.2.val ≤ c := hx ▸ huc
      simp only [show (u.2 = v.2 ∧ u.2.val ≤ c) = True from propext (iff_true_intro ⟨hx, huc⟩), ↓reduceIte,
        if_neg (by omega : ¬ (u.1.val = lvlRow g hm1 u.2 y + 1 ∧ v.1.val = lvlRow g hm1 u.2 y)),
        if_neg (by omega : ¬ (u.1.val = r0 + 1 ∧ v.1.val = r0)), sub_zero]
      rw [step_cross_lvlRow_down g hm1 hd hx hy, show (if u.1.val = r0 ∧ v.1.val = r0 + 1 then (1 : ℤ) else 0) =
        (if r0 < v.1.val then 1 else 0) - (if r0 < u.1.val then 1 else 0) by split_ifs <;> omega]
      simp only [f, huc, hvc, true_and]; ring
    · simp [f, huc, show ¬ v.2.val ≤ c from hx ▸ huc]
  · by_cases huc : u.2.val ≤ c
    · have hvc : v.2.val ≤ c := hx ▸ huc
      simp only [show (u.2 = v.2 ∧ u.2.val ≤ c) = True from propext (iff_true_intro ⟨hx, huc⟩), ↓reduceIte,
        if_neg (by omega : ¬ (u.1.val = lvlRow g hm1 u.2 y ∧ v.1.val = lvlRow g hm1 u.2 y + 1)),
        if_neg (by omega : ¬ (u.1.val = r0 ∧ v.1.val = r0 + 1)), zero_sub]
      rw [step_cross_lvlRow_up g hm1 hu hx hy, show -(if u.1.val = r0 + 1 ∧ v.1.val = r0 then (1 : ℤ) else 0) =
        (if r0 < v.1.val then 1 else 0) - (if r0 < u.1.val then 1 else 0) by split_ifs <;> omega]
      simp only [f, huc, hvc, true_and]; ring
    · simp [f, huc, show ¬ v.2.val ≤ c from hx ▸ huc]

lemma wTilde_zero_or_one {g : HGrid m n} {hm : 2 ≤ m} (hn : 1 ≤ n)
    (ow : OptWalk g hm) {y c : ℕ} (hy : y + 1 < dualL g (by omega)) (hc : c < n) :
    wTilde g (by omega) ow.W y c = 0 ∨ wTilde g (by omega) ow.W y c = 1 := by
  rw [wTilde_eq_winding ow hy (by omega)]; exact discrete_jordan_winding hn ow (lvlRow_lt g (by omega) ⟨c, by omega⟩ hy) hc

lemma vdir_lvlRow_le_zero_of_not_flT {g : HGrid m n} {hm : 2 ≤ m}
    (ow : OptWalk g hm) {y x : ℕ} (hy : y + 1 < dualL g (by omega)) (hx : x ≤ n)
    (hnot : ¬ (1 ≤ x ∧ x < n ∧ flT g (by omega) y (x - 1))) :
    vdir ow.W (lvlRow g (by omega) ⟨x, by omega⟩ y) x ≤ 0 := by
  have hm1 : 1 ≤ m := by omega
  refine sum_nonpos fun k hk => ?_
  have hk' : k + 1 < ow.W.length := by have := mem_range.mp hk; have := ow.hlen; omega
  have hku : ow.W[k]? = some ow.W[k] := List.getElem?_eq_getElem (by omega)
  have hkv : ow.W[k + 1]? = some ow.W[k + 1] := List.getElem?_eq_getElem hk'
  have hno_down : ¬ ((ow.W[k]?).map (fun u => (u.1.val, u.2.val)) = some (lvlRow g hm1 ⟨x, by omega⟩ y, x) ∧
      (ow.W[k + 1]?).map (fun u => (u.1.val, u.2.val)) = some (lvlRow g hm1 ⟨x, by omega⟩ y + 1, x)) := by
    rintro ⟨ha, hb⟩; rw [hku] at ha; rw [hkv] at hb; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha hb
    rcases ow.hgeo k hk' _ _ hku hkv with ⟨w, hst, hpi⟩
    have hlt := lvlRow_lt g hm1 ⟨x, by omega⟩ hy
    have hY1 := dualY_lvlRow g hm1 ⟨x, by omega⟩ hy; have hY2 := dualY_lvlRow_succ g hm1 ⟨x, by omega⟩ hy
    have hpi1 := dualPi_le_row g hm1 ow.W[k]; have hpi2 := dualPi_le_row g hm1 ow.W[k + 1]
    have hw0 : w = 0 := by
      simp only [dualY] at hY1 hY2
      rw [← show ow.W[k] = (⟨lvlRow g hm1 ⟨x, by omega⟩ y, by omega⟩, ⟨x, by omega⟩) from Prod.ext (Fin.ext ha.1) (Fin.ext ha.2)] at hY1
      rw [← show ow.W[k + 1] = (⟨lvlRow g hm1 ⟨x, by omega⟩ y + 1, hlt⟩, ⟨x, by omega⟩) from Prod.ext (Fin.ext hb.1) (Fin.ext hb.2)] at hY2; omega
    have hvd0 : vDownWt g (lvlRow g hm1 ⟨x, by omega⟩ y) x = 0 := by
      rcases hst with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ | ⟨_, _, hweq⟩ | ⟨h1, _, _⟩
      · have := congrArg Fin.val h1; omega
      · have := congrArg Fin.val h1; omega
      · rw [ha.1, ha.2] at hweq; omega
      · omega
    unfold vDownWt at hvd0
    by_cases hfl : 1 ≤ x ∧ x < n ∧ g.isFlip (lvlRow g hm1 ⟨x, by omega⟩ y) (x - 1)
    · refine hnot ⟨hfl.1, hfl.2.1, (flT_iff_isFlip g hm1 (by omega) hy).mpr ?_⟩
      rw [show (⟨x - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨x, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hfl.2.2
    · rw [if_neg hfl] at hvd0; omega
  rw [if_neg hno_down]; split_ifs <;> omega

def sigTilde (g : HGrid m n) (hm : 1 ≤ m) (W : List (DV m n)) (y : ℕ) (c : ℤ) : ℤ := 1 - 2 * wTilde g hm W y c
def pTilde (g : HGrid m n) (hm : 1 ≤ m) (W : List (DV m n)) (y c : ℕ) : ℤ := sigTilde g hm W y c * vvTilde g hm y c

lemma sigTilde_pm {g : HGrid m n} {hm : 2 ≤ m} (hn : 1 ≤ n)
    (ow : OptWalk g hm) {y c : ℕ} (hy : y + 1 < dualL g (by omega)) (hc : c < n) :
    sigTilde g (by omega) ow.W y c = 1 ∨ sigTilde g (by omega) ow.W y c = -1 := by
  unfold sigTilde; rcases wTilde_zero_or_one hn ow hy hc with h | h <;> simp [h]

lemma pTilde_pm {g : HGrid m n} {hm : 2 ≤ m} (hn : 1 ≤ n)
    (ow : OptWalk g hm) {y c : ℕ} (hy : y + 1 < dualL g (by omega)) (hc : c < n) :
    pTilde g (by omega) ow.W y c = 1 ∨ pTilde g (by omega) ow.W y c = -1 := by
  unfold pTilde; rcases sigTilde_pm hn ow hy hc with h1 | h1 <;> rcases vvTilde_pm g (by omega) hc hy with h2 | h2 <;> simp [h1, h2]

lemma sigTilde_neg (hm : 1 ≤ m) (W : List (DV m n)) (y : ℕ) (c : ℤ) :
    sigTilde g.neg hm W y c = sigTilde g hm W y c := by simp [sigTilde, wTilde_neg]

lemma pTilde_neg (hm : 1 ≤ m) (W : List (DV m n)) {y c : ℕ} (hc : c < n) (hy : y + 1 < dualL g hm) :
    pTilde g.neg hm W y c = -pTilde g hm W y c := by simp only [pTilde, sigTilde_neg, vvTilde_neg g hm hc hy]; ring

lemma cor3_sigTilde_mono {g : HGrid m n} {hm : 2 ≤ m}
    (ow : OptWalk g hm) {y a b : ℕ} (hy : y + 1 < dualL g (by omega))
    (hab : a ≤ b) (hb : b ≤ n) (hno : ∀ j, a ≤ j → j < b → ¬ flT g (by omega) y j) :
    sigTilde g (by omega) ow.W y a ≤ sigTilde g (by omega) ow.W y b := by
  suffices hw : wTilde g (by omega) ow.W y b ≤ wTilde g (by omega) ow.W y a by unfold sigTilde; omega
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_refl _
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | _
    · exact le_refl _
    · have hprev := ih (by omega) (by omega) (fun j h1 h2 => hno j h1 (by omega))
      have hstep := wTilde_step_right g (by omega) ow.W y (k + 1) hb
      have hle0 := vdir_lvlRow_le_zero_of_not_flT ow hy hb fun ⟨_, _, hfl⟩ => hno k (by omega) (by omega) (by simpa using hfl)
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] at hstep; omega

lemma cor1_sigTilde_left {g : HGrid m n} {hm : 2 ≤ m} (hn : 1 ≤ n)
    (ow : OptWalk g hm) {y c : ℕ} (hy : y + 1 < dualL g (by omega)) (hc : c < n)
    (hno : ∀ j < c, ¬ flT g (by omega) y j) : sigTilde g (by omega) ow.W y c = 1 := by
  have hstep := wTilde_step_right g (by omega) ow.W y 0 (Nat.zero_le n)
  have hle0 := vdir_lvlRow_le_zero_of_not_flT ow hy (Nat.zero_le n) (fun ⟨h, _⟩ => by omega)
  rw [Nat.cast_zero, show (0 : ℤ) - 1 = -1 by omega, wTilde_neg_one] at hstep
  have hs0 : 1 ≤ sigTilde g (by omega) ow.W y 0 := by unfold sigTilde; omega
  have hmono := cor3_sigTilde_mono ow hy (Nat.zero_le c) (by omega) (fun j _ hlt => hno j hlt)
  rw [Nat.cast_zero] at hmono; rcases sigTilde_pm hn ow hy hc with h | h <;> omega

lemma cor1_sigTilde_right {g : HGrid m n} {hm : 2 ≤ m} (hn : 1 ≤ n)
    (ow : OptWalk g hm) {y c : ℕ} (hy : y + 1 < dualL g (by omega)) (hc : c < n)
    (hno : ∀ j, c ≤ j → ¬ flT g (by omega) y j) : sigTilde g (by omega) ow.W y c = -1 := by
  have hmono := cor3_sigTilde_mono ow hy (show c ≤ n by omega) (le_refl n) (fun j h1 _ => hno j h1)
  have hsn : sigTilde g (by omega) ow.W y n = -1 := by unfold sigTilde; rw [wTilde_n ow hy]; ring
  rcases sigTilde_pm hn ow hy hc with h | h <;> omega

lemma exists_flT {g : HGrid m n} {hm : 2 ≤ m} (hn : 1 ≤ n)
    (ow : OptWalk g hm) {y : ℕ} (hy : y + 1 < dualL g (by omega)) : ∃ j, j + 1 < n ∧ flT g (by omega) y j := by
  by_contra hnot; push Not at hnot
  have h1 := cor1_sigTilde_left hn ow hy (by omega : 0 < n) (fun _ _ => by omega)
  have h2 := cor1_sigTilde_right hn ow hy (by omega : 0 < n) (fun j _ hfl => hnot j hfl.1 hfl); omega

/-! ### Predicate `flipS`, Lemma 1, and Block Count Bound `|ℬ_-| + |ℬ_+| ≥ C(g)` -/

def flipS (g : HGrid m n) (hm : 1 ≤ m) (W : List (DV m n)) (s : ℤ) (y j : ℕ) : Prop :=
  etaTilde g hm y j = s ∧
  (y = 0 ∨ flT g hm (y - 1) j ∨ pTilde g hm W (y - 1) j = -s) ∧
  (y + 1 = dualL g hm ∨ flT g hm y j ∨ pTilde g hm W y j = s)

lemma flipS_neg (hm : 1 ≤ m) (W : List (DV m n))
    {s : ℤ} {y j : ℕ} (hy : y < dualL g hm) (hj : j + 1 < n) :
    flipS g.neg hm W (-s) y j ↔ flipS g hm W s y j := by
  unfold flipS; rw [etaTilde_neg g hm hy hj, dualL_neg, flT_neg, flT_neg]
  have h1 : (y = 0 ∨ flT g hm (y - 1) j ∨ pTilde g.neg hm W (y - 1) j = - -s) ↔
      (y = 0 ∨ flT g hm (y - 1) j ∨ pTilde g hm W (y - 1) j = -s) := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [pTilde_neg g hm W (by omega) (by omega)]; constructor <;> rintro (h | h | h) <;>
        [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega));
         exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))]
  have h2 : (y + 1 = dualL g hm ∨ flT g hm y j ∨ pTilde g.neg hm W y j = -s) ↔
      (y + 1 = dualL g hm ∨ flT g hm y j ∨ pTilde g hm W y j = s) := by
    by_cases hyl : y + 1 = dualL g hm
    · simp [hyl]
    · rw [pTilde_neg g hm W (by omega) (by omega)]; constructor <;> rintro (h | h | h) <;>
        [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega));
         exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega))]
  exact ⟨fun ⟨he, ha, hb⟩ => ⟨by omega, h1.mp ha, h2.mp hb⟩, fun ⟨he, ha, hb⟩ => ⟨by omega, h1.mpr ha, h2.mpr hb⟩⟩

lemma lemma1_exists_flipS {g : HGrid m n} {hm : 2 ≤ m} (hn : 1 ≤ n)
    (ow : OptWalk g hm) {s : ℤ} (hs : s = 1 ∨ s = -1) {j : ℕ} (hj : j + 1 < n)
    (hnot : ¬ g.isUnifColGap j (-s)) : ∃ y < dualL g (by omega), flipS g (by omega) ow.W s y j := by
  have hm1 : 1 ≤ m := by omega
  have hex_i : ∃ i < m, g.eta i j = s := by
    by_contra hall; push Not at hall
    refine hnot ⟨hj, by rcases hs with rfl | rfl <;> simp, fun i hi => ?_⟩
    rcases g.eta_pm hi hj with h | h <;> rcases hs with rfl | rfl <;> first | exact absurd h (hall i hi) | exact h
  rcases hex_i with ⟨i0, hi0, heta0⟩
  let y0 := dualY g hm1 (⟨i0, hi0⟩, ⟨j + 1, by omega⟩)
  have hy0_lt : y0 < dualL g hm1 := dualY_lt_L g hm1 _
  have heta_y0 : etaTilde g hm1 y0 j = s := (etaTilde_eq g hm1 hi0 hj hy0_lt rfl).trans heta0
  let S1 := (range (y0 + 1)).filter fun a => ∀ y, a ≤ y → y ≤ y0 → etaTilde g hm1 y j = s
  have hy0S1 : y0 ∈ S1 := mem_filter.mpr ⟨mem_range.mpr (by omega), fun y h1 h2 => by rw [show y = y0 by omega]; exact heta_y0⟩
  let y1 := S1.min' ⟨y0, hy0S1⟩
  have hy1_mem := min'_mem S1 ⟨y0, hy0S1⟩
  have hy1_le : y1 ≤ y0 := by have := mem_range.mp (mem_filter.mp hy1_mem).1; omega
  have hy1_all : ∀ y, y1 ≤ y → y ≤ y0 → etaTilde g hm1 y j = s := (mem_filter.mp hy1_mem).2
  have hy1_left : y1 = 0 ∨ flT g hm1 (y1 - 1) j := by
    by_cases h0 : y1 = 0
    · exact Or.inl h0
    · right; by_contra hnfl
      have hprev := etaTilde_succ_eq_of_not_flT g hm1 hj (by omega : y1 - 1 + 1 < dualL g hm1) hnfl
      rw [show y1 - 1 + 1 = y1 by omega] at hprev
      have := min'_le S1 (y1 - 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), fun y ha hb =>
        if he : y = y1 - 1 then by subst he; rw [← hprev]; exact hy1_all y1 (le_refl _) hy1_le else hy1_all y (by omega) hb⟩)
      omega
  let S2 := (range (dualL g hm1)).filter fun b => y0 ≤ b ∧ ∀ y, y0 ≤ y → y ≤ b → etaTilde g hm1 y j = s
  have hy0S2 : y0 ∈ S2 := mem_filter.mpr ⟨mem_range.mpr hy0_lt, le_refl _, fun y h1 h2 => by rw [show y = y0 by omega]; exact heta_y0⟩
  let y2 := S2.max' ⟨y0, hy0S2⟩
  have hy2_mem := max'_mem S2 ⟨y0, hy0S2⟩
  have hy2_lt : y2 < dualL g hm1 := mem_range.mp (mem_filter.mp hy2_mem).1
  have hy2_ge : y0 ≤ y2 := (mem_filter.mp hy2_mem).2.1
  have hy2_all : ∀ y, y0 ≤ y → y ≤ y2 → etaTilde g hm1 y j = s := (mem_filter.mp hy2_mem).2.2
  have hy2_right : y2 + 1 = dualL g hm1 ∨ flT g hm1 y2 j := by
    by_cases hl : y2 + 1 = dualL g hm1
    · exact Or.inl hl
    · right; by_contra hnfl
      have hnext := etaTilde_succ_eq_of_not_flT g hm1 hj (by omega) hnfl
      have := le_max' S2 (y2 + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, fun y ha hb =>
        if he : y = y2 + 1 then by subst he; rw [hnext]; exact hy2_all y2 hy2_ge (le_refl _) else hy2_all y ha (by omega)⟩)
      omega
  let A := (Icc y1 y2).filter fun y => y = y1 ∨ pTilde g hm1 ow.W (y - 1) j = -s
  have hy1A : y1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_refl _, by omega⟩, Or.inl rfl⟩
  let ystar := A.max' ⟨y1, hy1A⟩
  have hystar_mem := max'_mem A ⟨y1, hy1A⟩
  have hystar_icc := mem_Icc.mp (mem_filter.mp hystar_mem).1
  refine ⟨ystar, by omega, if hle : ystar ≤ y0 then hy1_all ystar hystar_icc.1 hle else hy2_all ystar (by omega) hystar_icc.2, ?_, ?_⟩
  · rcases (mem_filter.mp hystar_mem).2 with h1 | hp
    · dsimp only [ystar]; rw [h1]; exact hy1_left.elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr hp)
  · by_cases heq : ystar = y2
    · change ystar + 1 = dualL g hm1 ∨ flT g hm1 ystar j ∨ pTilde g hm1 ow.W ystar j = s
      rw [heq]; exact hy2_right.elim Or.inl (Or.inr ∘ Or.inl)
    · right; right
      have hne : pTilde g hm1 ow.W ystar j ≠ -s := fun hp => by
        have := le_max' A (ystar + 1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr (by simpa using hp)⟩); omega
      rcases pTilde_pm hn ow (by omega : ystar + 1 < dualL g hm1) (by omega : j < n) with h1 | h1 <;> rcases hs with rfl | rfl <;> omega

def compLefts (S : Finset ℕ) : Finset ℕ := S.filter fun j => j = 0 ∨ j - 1 ∉ S

lemma card_compLefts_bound {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℕ}
    (hA : A ⊆ range N) (hB : B ⊆ range N) (hdisj : Disjoint A B)
    (hA_ind : ∀ j, ¬ (j ∈ A ∧ j + 1 ∈ A)) (hB_ind : ∀ j, ¬ (j ∈ B ∧ j + 1 ∈ B)) :
    A.card + B.card ≤ (compLefts (range N \ A)).card + (compLefts (range N \ B)).card := by
  have hsingle : ∀ X : Finset ℕ, X ⊆ range N → (∀ j, ¬ (j ∈ X ∧ j + 1 ∈ X)) →
      X.card + (if 0 ∉ X then 1 else 0) ≤ (compLefts (range N \ X)).card + (if N - 1 ∈ X then 1 else 0) := by
    intro X hX hXind; let X' := X.erase (N - 1)
    have himg : X'.image (· + 1) ⊆ compLefts (range N \ X) := fun k hk => by
      rcases mem_image.mp hk with ⟨j, hj, rfl⟩
      have hj1 := (mem_erase.mp hj).1; have hjX := (mem_erase.mp hj).2; have hjN := mem_range.mp (hX hjX)
      rw [compLefts, mem_filter, mem_sdiff, mem_range]
      exact ⟨⟨by omega, fun h => hXind j ⟨hjX, h⟩⟩, Or.inr (by simp [hjX])⟩
    have hcard_img : (X'.image (· + 1)).card = X'.card := card_image_of_injective _ fun _ _ h => by omega
    have hX'_card : X.card = X'.card + (if N - 1 ∈ X then 1 else 0) := by
      dsimp only [X']; by_cases hm : N - 1 ∈ X
      · rw [if_pos hm, card_erase_of_mem hm]; have := card_pos.mpr ⟨_, hm⟩; omega
      · rw [if_neg hm, erase_eq_of_notMem hm]; omega
    by_cases h0 : 0 ∈ X
    · rw [if_neg (not_not.mpr h0), add_zero]; have := card_le_card himg; rw [hcard_img] at this; omega
    · rw [if_pos h0]
      have h0_mem : 0 ∈ compLefts (range N \ X) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega), h0⟩, Or.inl rfl⟩
      have h0_not : 0 ∉ X'.image (· + 1) := fun h => by rcases mem_image.mp h with ⟨_, _, hj⟩; omega
      have := card_le_card (insert_subset h0_mem himg); rw [card_insert_of_notMem h0_not, hcard_img] at this; omega
  have h1 := hsingle A hA hA_ind; have h2 := hsingle B hB hB_ind
  have hnot0 : ¬ (0 ∈ A ∧ 0 ∈ B) := fun ⟨ha, hb⟩ => disjoint_left.mp hdisj ha hb
  have hnotN : ¬ (N - 1 ∈ A ∧ N - 1 ∈ B) := fun ⟨ha, hb⟩ => disjoint_left.mp hdisj ha hb
  have h0_sum : (if 0 ∉ A then 1 else 0) + (if 0 ∉ B then 1 else 0) ≥ 1 := by
    by_cases h0A : 0 ∈ A
    · simp [h0A, show 0 ∉ B from fun h => hnot0 ⟨h0A, h⟩]
    · simp [h0A]
  have hN_sum : (if N - 1 ∈ A then 1 else 0) + (if N - 1 ∈ B then 1 else 0) ≤ 1 := by
    by_cases hNA : N - 1 ∈ A
    · simp [hNA, show N - 1 ∉ B from fun h => hnotN ⟨hNA, h⟩]
    · by_cases hNB : N - 1 ∈ B <;> simp [hNA, hNB]
  omega

/-! ### Zero-Extremum Condition, Monotonicity on Constant-Sign Runs, and Lemma A -/

lemma exists_col_vMax_on_Icc {c a b : ℕ} (hab : a ≤ b) (hb : b < m) (hc : c < n)
    (hleft : a = 0 ∨ g.vv (a - 1) c = 1) (hright : b + 1 = m ∨ g.vv b c = -1) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ g.isVMax i c := by
  let S := Icc a b; have hSne : S.Nonempty := ⟨a, mem_Icc.mpr ⟨le_refl _, hab⟩⟩
  rcases mem_image.mp (max'_mem (S.image fun i => g.val i c) (hSne.image _)) with ⟨i0, hi0S, hi0M⟩
  have hi0 := mem_Icc.mp hi0S; refine ⟨i0, hi0.1, hi0.2, fun hi0_pos => ?_, fun hi0_lt => ?_⟩
  · by_cases heq : i0 = a
    · subst heq; exact hleft.resolve_left (by omega)
    · have hle := le_max' (S.image fun i => g.val i c) (g.val (i0 - 1) c) (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      have hveq := g.vv_eq (by omega : i0 - 1 + 1 < m) hc; rw [show i0 - 1 + 1 = i0 by omega] at hveq
      rcases g.vv_pm (by omega : i0 - 1 + 1 < m) hc with hv | hv <;> [exact hv; (rw [← hi0M] at hle; omega)]
  · by_cases heq : i0 = b
    · subst heq; exact hright.resolve_left (by omega)
    · have hle := le_max' (S.image fun i => g.val i c) (g.val (i0 + 1) c) (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega, by omega⟩))
      have hveq := g.vv_eq hi0_lt hc
      rcases g.vv_pm hi0_lt hc with hv | hv <;> [(rw [← hi0M] at hle; omega); exact hv]

lemma vvTilde_eq_min (hm : 1 ≤ m) {y c : ℕ} (hc : c < n) (hy : y + 1 < dualL g hm) :
    vvTilde g hm y c = g.vv (min (lvlRow g hm ⟨c, by omega⟩ y) (lvlRow g hm ⟨c + 1, by omega⟩ y)) c := by
  rcases min_choice (lvlRow g hm ⟨c, by omega⟩ y) (lvlRow g hm ⟨c + 1, by omega⟩ y) with h | h <;>
    rw [h, vvTilde_eq_left g hm hc]
  exact vv_eq_between_lvlRows g hm hc hy

lemma vvTilde_eq_max (hm : 1 ≤ m) {y c : ℕ} (hc : c < n) (hy : y + 1 < dualL g hm) :
    vvTilde g hm y c = g.vv (max (lvlRow g hm ⟨c, by omega⟩ y) (lvlRow g hm ⟨c + 1, by omega⟩ y)) c := by
  rcases max_choice (lvlRow g hm ⟨c, by omega⟩ y) (lvlRow g hm ⟨c + 1, by omega⟩ y) with h | h <;>
    rw [h, vvTilde_eq_left g hm hc]
  exact vv_eq_between_lvlRows g hm hc hy

lemma zero_ext_hMax {g : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {y c : ℕ} (hy : y < dualL g (by omega)) (hc : c < n)
    (hhMax : (0 < c → etaTilde g (by omega) y (c - 1) = 1) ∧ (c + 1 < n → etaTilde g (by omega) y c = -1))
    (hnoExt : ∀ i (hi : i < m), dualY g (by omega) (⟨i, hi⟩, ⟨c, by omega⟩) = y → ¬ g.isExt (⟨i, hi⟩, ⟨c, hc⟩)) :
    2 ≤ dualL g (by omega) ∧
    (y = 0 → vvTilde g (by omega) 0 c = 1) ∧
    (y + 1 = dualL g (by omega) → vvTilde g (by omega) (y - 1) c = -1) ∧
    (0 < y → y + 1 < dualL g (by omega) → ¬ (vvTilde g (by omega) (y - 1) c = 1 ∧ vvTilde g (by omega) y c = -1)) := by
  have hm1 : 1 ≤ m := by omega
  have hnoVMax : ∀ i (hi : i < m), dualY g hm1 (⟨i, hi⟩, ⟨c, by omega⟩) = y →
      dualY g hm1 (⟨i, hi⟩, ⟨c + 1, by omega⟩) = y → ¬ g.isVMax i c := fun i hi hY1 hY2 hvM => by
    apply hnoExt i hi hY1; rw [g.isExt_iff hm hn hi hc]; right
    refine ⟨⟨fun hc0 => ?_, fun hcn => by rw [← etaTilde_eq g hm1 hi hcn hy hY2]; exact hhMax.2 hcn⟩, hvM⟩
    have hpt : ((⟨i, hi⟩ : Fin m), (⟨c - 1 + 1, by omega⟩ : Fin (n + 1))) = (⟨i, hi⟩, ⟨c, by omega⟩) := Prod.ext rfl (Fin.ext (by dsimp; omega))
    rw [← etaTilde_eq g hm1 hi (by omega : c - 1 + 1 < n) hy (hpt.symm ▸ hY1)]; exact hhMax.1 hc0
  have hL2 : 2 ≤ dualL g hm1 := by
    by_contra hlt; have hL1 : dualL g hm1 = 1 := by have := dualL_pos g hm1; omega
    rcases exists_col_vMax_on_Icc g (Nat.zero_le (m - 1)) (by omega) hc (Or.inl rfl) (Or.inl (by omega)) with ⟨i, _, _, hvM⟩
    exact hnoVMax i (by omega) (by have := dualY_lt_L g hm1 (⟨i, by omega⟩, ⟨c, by omega⟩); omega)
      (by have := dualY_lt_L g hm1 (⟨i, by omega⟩, ⟨c + 1, by omega⟩); omega) hvM
  refine ⟨hL2, ?_, ?_, ?_⟩
  · intro hy0; subst hy0
    let b := min (lvlRow g hm1 ⟨c, by omega⟩ 0) (lvlRow g hm1 ⟨c + 1, by omega⟩ 0)
    have hb_lt : b + 1 < m := by have := lvlRow_lt g hm1 ⟨c, by omega⟩ (by omega : 0 + 1 < dualL g hm1); have := lvlRow_lt g hm1 ⟨c + 1, by omega⟩ (by omega : 0 + 1 < dualL g hm1); omega
    rw [vvTilde_eq_min g hm1 hc (by omega)]; rcases g.vv_pm hb_lt hc with h1 | hm1'
    · exact h1
    · exfalso; rcases exists_col_vMax_on_Icc g (Nat.zero_le b) (by omega) hc (Or.inl rfl) (Or.inr hm1') with ⟨i, _, hib, hvM⟩
      have h1 := (le_lvlRow_iff g hm1 ⟨c, by omega⟩ (by omega : 0 + 1 < dualL g hm1) (by omega)).mp (le_trans hib (min_le_left _ _))
      have h2 := (le_lvlRow_iff g hm1 ⟨c + 1, by omega⟩ (by omega : 0 + 1 < dualL g hm1) (by omega)).mp (le_trans hib (min_le_right _ _))
      exact hnoVMax i (by omega) (by omega) (by omega) hvM
  · intro hyl
    let p := max (lvlRow g hm1 ⟨c, by omega⟩ (y - 1)) (lvlRow g hm1 ⟨c + 1, by omega⟩ (y - 1))
    have hp_lt : p + 1 < m := by have := lvlRow_lt g hm1 ⟨c, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1); have := lvlRow_lt g hm1 ⟨c + 1, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1); omega
    rw [vvTilde_eq_max g hm1 hc (by omega)]; rcases g.vv_pm hp_lt hc with h1 | hm1'
    · exfalso; rcases exists_col_vMax_on_Icc g (show p + 1 ≤ m - 1 by omega) (by omega) hc (Or.inr (by simpa using h1)) (Or.inl (by omega)) with ⟨i, hi1, _, hvM⟩
      have hp1 : lvlRow g hm1 ⟨c, by omega⟩ (y - 1) ≤ p := le_max_left _ _
      have hp2 : lvlRow g hm1 ⟨c + 1, by omega⟩ (y - 1) ≤ p := le_max_right _ _
      have h1 := (le_lvlRow_iff g hm1 ⟨c, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1) (i := i) (by omega)).not.mp (by omega)
      have h2 := (le_lvlRow_iff g hm1 ⟨c + 1, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1) (i := i) (by omega)).not.mp (by omega)
      exact hnoVMax i (by omega) (by have := dualY_lt_L g hm1 (⟨i, by omega⟩, ⟨c, by omega⟩); omega)
        (by have := dualY_lt_L g hm1 (⟨i, by omega⟩, ⟨c + 1, by omega⟩); omega) hvM
    · exact hm1'
  · intro hy0 hyl ⟨hvtop, hvbot⟩
    let p := max (lvlRow g hm1 ⟨c, by omega⟩ (y - 1)) (lvlRow g hm1 ⟨c + 1, by omega⟩ (y - 1))
    let q := min (lvlRow g hm1 ⟨c, by omega⟩ y) (lvlRow g hm1 ⟨c + 1, by omega⟩ y)
    have hp_lt : p + 1 < m := by have := lvlRow_lt g hm1 ⟨c, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1); have := lvlRow_lt g hm1 ⟨c + 1, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1); omega
    have hq_lt : q + 1 < m := by have := lvlRow_lt g hm1 ⟨c, by omega⟩ hyl; have := lvlRow_lt g hm1 ⟨c + 1, by omega⟩ hyl; omega
    have hvp : g.vv p c = 1 := by rw [← vvTilde_eq_max g hm1 hc (by omega), hvtop]
    have hvq : g.vv q c = -1 := by rw [← vvTilde_eq_min g hm1 hc hyl, hvbot]
    by_cases hpq : p < q
    · rcases exists_col_vMax_on_Icc g (show p + 1 ≤ q by omega) (by omega) hc (Or.inr (by simpa using hvp)) (Or.inr hvq) with ⟨i, hi1, hi2, hvM⟩
      have hp1 : lvlRow g hm1 ⟨c, by omega⟩ (y - 1) ≤ p := le_max_left _ _
      have hp2 : lvlRow g hm1 ⟨c + 1, by omega⟩ (y - 1) ≤ p := le_max_right _ _
      have h1 := (le_lvlRow_iff g hm1 ⟨c, by omega⟩ hyl (i := i) (by omega)).mp (le_trans hi2 (min_le_left _ _))
      have h2 := (le_lvlRow_iff g hm1 ⟨c, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1) (i := i) (by omega)).not.mp (by omega)
      have h3 := (le_lvlRow_iff g hm1 ⟨c + 1, by omega⟩ hyl (i := i) (by omega)).mp (le_trans hi2 (min_le_right _ _))
      have h4 := (le_lvlRow_iff g hm1 ⟨c + 1, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1) (i := i) (by omega)).not.mp (by omega)
      exact hnoVMax i (by omega) (by omega) (by omega) hvM
    · have hveq : g.vv q c = g.vv p c := vv_eq_of_no_vtp g (by omega) hp_lt hc fun i hi1 hi2 hvtp => by
        have hYeq := dualY_horiz_eq g hm1 (by omega) hc (Or.inr (Or.inr hvtp))
        dsimp only [p, q] at hi1 hi2
        have hgt : y < dualY g hm1 (⟨i, by omega⟩, ⟨c, by omega⟩) := by
          rcases min_choice (lvlRow g hm1 ⟨c, by omega⟩ y) (lvlRow g hm1 ⟨c + 1, by omega⟩ y) with h | h
          · have := (le_lvlRow_iff g hm1 ⟨c, by omega⟩ hyl (i := i) (by omega)).not.mp (by omega); omega
          · have := (le_lvlRow_iff g hm1 ⟨c + 1, by omega⟩ hyl (i := i) (by omega)).not.mp (by omega); omega
        have hle : dualY g hm1 (⟨i, by omega⟩, ⟨c, by omega⟩) ≤ y - 1 := by
          rcases max_choice (lvlRow g hm1 ⟨c, by omega⟩ (y - 1)) (lvlRow g hm1 ⟨c + 1, by omega⟩ (y - 1)) with h | h
          · exact (le_lvlRow_iff g hm1 ⟨c, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1) (i := i) (by omega)).mp (by omega)
          · rw [hYeq]; exact (le_lvlRow_iff g hm1 ⟨c + 1, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1) (i := i) (by omega)).mp (by omega)
        omega
      omega

lemma zero_ext_hMin {g : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {y c : ℕ} (hy : y < dualL g (by omega)) (hc : c < n)
    (hhMin : (0 < c → etaTilde g (by omega) y (c - 1) = -1) ∧ (c + 1 < n → etaTilde g (by omega) y c = 1))
    (hnoExt : ∀ i (hi : i < m), dualY g (by omega) (⟨i, hi⟩, ⟨c, by omega⟩) = y → ¬ g.isExt (⟨i, hi⟩, ⟨c, hc⟩)) :
    2 ≤ dualL g (by omega) ∧
    (y = 0 → vvTilde g (by omega) 0 c = -1) ∧
    (y + 1 = dualL g (by omega) → vvTilde g (by omega) (y - 1) c = 1) ∧
    (0 < y → y + 1 < dualL g (by omega) → ¬ (vvTilde g (by omega) (y - 1) c = -1 ∧ vvTilde g (by omega) y c = 1)) := by
  have h := zero_ext_hMax (g := g.neg) hm hn (by rw [dualL_neg]; exact hy) hc
    ⟨fun hc0 => by rw [etaTilde_neg g (by omega) hy (by omega), hhMin.1 hc0]; ring,
     fun hcn => by rw [etaTilde_neg g (by omega) hy hcn, hhMin.2 hcn]⟩
    (fun i hi hY => by rw [g.neg_isExt]; exact hnoExt i hi (by rwa [dualY_neg] at hY))
  rw [dualL_neg] at h
  refine ⟨h.1, fun h0 => by have h' := h.2.1 h0; rw [vvTilde_neg g (by omega) hc (by omega)] at h'; omega,
    fun hl => by have h' := h.2.2.1 hl; rw [vvTilde_neg g (by omega) hc (by omega)] at h'; omega,
    fun hy0 hyl ⟨ht, hb⟩ => h.2.2.2 hy0 hyl (by rw [vvTilde_neg g (by omega) hc (by omega), vvTilde_neg g (by omega) hc hyl]; exact ⟨by omega, by omega⟩)⟩

lemma zero_ext_hMax_disj {g : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {y c : ℕ} (hy : y < dualL g (by omega)) (hc : c < n)
    (hhMax : (0 < c → etaTilde g (by omega) y (c - 1) = 1) ∧ (c + 1 < n → etaTilde g (by omega) y c = -1))
    (hnoExt : ∀ i (hi : i < m), dualY g (by omega) (⟨i, hi⟩, ⟨c, by omega⟩) = y → ¬ g.isExt (⟨i, hi⟩, ⟨c, hc⟩)) :
    (0 < y ∧ vvTilde g (by omega) (y - 1) c = -1) ∨ (y + 1 < dualL g (by omega) ∧ vvTilde g (by omega) y c = 1) := by
  have hm1 : 1 ≤ m := by omega
  have hze := zero_ext_hMax hm hn hy hc hhMax hnoExt
  by_cases hy0 : y = 0
  · exact Or.inr ⟨by omega, by have := hze.2.1 hy0; convert this⟩
  · by_cases hyl : y + 1 = dualL g hm1
    · exact Or.inl ⟨by omega, hze.2.2.1 hyl⟩
    · rcases vvTilde_pm g hm1 hc (by omega : y - 1 + 1 < dualL g hm1) with ht | ht <;>
      rcases vvTilde_pm g hm1 hc (by omega : y + 1 < dualL g hm1) with hb | hb
      · exact Or.inr ⟨by omega, hb⟩
      · exact absurd ⟨ht, hb⟩ (hze.2.2.2 (by omega) (by omega))
      · exact Or.inl ⟨by omega, ht⟩
      · exact Or.inl ⟨by omega, ht⟩

lemma zero_ext_hMin_disj {g : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {y c : ℕ} (hy : y < dualL g (by omega)) (hc : c < n)
    (hhMin : (0 < c → etaTilde g (by omega) y (c - 1) = -1) ∧ (c + 1 < n → etaTilde g (by omega) y c = 1))
    (hnoExt : ∀ i (hi : i < m), dualY g (by omega) (⟨i, hi⟩, ⟨c, by omega⟩) = y → ¬ g.isExt (⟨i, hi⟩, ⟨c, hc⟩)) :
    (0 < y ∧ vvTilde g (by omega) (y - 1) c = 1) ∨ (y + 1 < dualL g (by omega) ∧ vvTilde g (by omega) y c = -1) := by
  have hm1 : 1 ≤ m := by omega
  have hze := zero_ext_hMin hm hn hy hc hhMin hnoExt
  by_cases hy0 : y = 0
  · exact Or.inr ⟨by omega, by have := hze.2.1 hy0; convert this⟩
  · by_cases hyl : y + 1 = dualL g hm1
    · exact Or.inl ⟨by omega, hze.2.2.1 hyl⟩
    · rcases vvTilde_pm g hm1 hc (by omega : y - 1 + 1 < dualL g hm1) with ht | ht <;>
      rcases vvTilde_pm g hm1 hc (by omega : y + 1 < dualL g hm1) with hb | hb
      · exact Or.inl ⟨by omega, ht⟩
      · exact Or.inl ⟨by omega, ht⟩
      · exact absurd ⟨ht, hb⟩ (hze.2.2.2 (by omega) (by omega))
      · exact Or.inr ⟨by omega, hb⟩

lemma vvTilde_mono_neg_run {g : HGrid m n} (hm : 1 ≤ m)
    {y a b : ℕ} (hy : y < dualL g hm) (hab : a ≤ b) (hb : b < n)
    (hrun : ∀ j, a ≤ j → j < b → etaTilde g hm y j = -1) :
    (0 < y → vvTilde g hm (y - 1) b ≤ vvTilde g hm (y - 1) a ∧
      (vvTilde g hm (y - 1) b = vvTilde g hm (y - 1) a → ∀ j, a ≤ j → j < b → ¬ flT g hm (y - 1) j)) ∧
    (y + 1 < dualL g hm → vvTilde g hm y a ≤ vvTilde g hm y b ∧
      (vvTilde g hm y a = vvTilde g hm y b → ∀ j, a ≤ j → j < b → ¬ flT g hm y j)) := by
  have hchain : ∀ (f : ℕ → ℤ) (P : ℕ → Prop) (x1 x2 : ℕ), x1 ≤ x2 →
      (∀ j, x1 ≤ j → j < x2 → f j ≤ f (j + 1) ∧ (P j → f j < f (j + 1))) →
      f x1 ≤ f x2 ∧ (f x1 = f x2 → ∀ j, x1 ≤ j → j < x2 → ¬ P j) := fun f P x1 x2 hle hst => by
    induction x2 with
    | zero =>
      obtain rfl : x1 = 0 := by omega
      exact ⟨le_refl _, fun _ _ _ _ => by omega⟩
    | succ k ih =>
      rcases eq_or_lt_of_le hle with rfl | _
      · exact ⟨le_refl _, fun _ _ _ _ => by omega⟩
      · have hp := ih (by omega) (fun j h1 h2 => hst j h1 (by omega)); have hs := hst k (by omega) (by omega)
        refine ⟨le_trans hp.1 hs.1, fun heq j hj1 hj2 hPj => ?_⟩
        by_cases hjk : j = k
        · subst hjk; have := hs.2 hPj; omega
        · exact hp.2 (by omega) j hj1 (by omega) hPj
  constructor
  · intro hy0
    have h := hchain (fun c => -vvTilde g hm (y - 1) c) (fun j => flT g hm (y - 1) j) a b hab fun j hj1 hj2 => by
      by_cases hfl : flT g hm (y - 1) j
      · have hfr := flT_rule g hm hfl; rw [show y - 1 + 1 = y by omega, hrun j hj1 hj2] at hfr; omega
      · have : vvTilde g hm (y - 1) j = vvTilde g hm (y - 1) (j + 1) := by by_contra hne; exact hfl ⟨by omega, by omega, hne⟩
        exact ⟨by omega, fun h => absurd h hfl⟩
    exact ⟨by omega, fun heq => h.2 (by omega)⟩
  · intro hyl
    exact hchain (fun c => vvTilde g hm y c) (fun j => flT g hm y j) a b hab fun j hj1 hj2 => by
      by_cases hfl : flT g hm y j
      · have hfr := flT_rule g hm hfl; rw [hrun j hj1 hj2] at hfr; omega
      · have : vvTilde g hm y j = vvTilde g hm y (j + 1) := by by_contra hne; exact hfl ⟨by omega, hyl, hne⟩
        exact ⟨by omega, fun h => absurd h hfl⟩

lemma vvTilde_mono_pos_run {g : HGrid m n} (hm : 1 ≤ m)
    {y a b : ℕ} (hy : y < dualL g hm) (hab : a ≤ b) (hb : b < n)
    (hrun : ∀ j, a ≤ j → j < b → etaTilde g hm y j = 1) :
    (0 < y → vvTilde g hm (y - 1) a ≤ vvTilde g hm (y - 1) b ∧
      (vvTilde g hm (y - 1) a = vvTilde g hm (y - 1) b → ∀ j, a ≤ j → j < b → ¬ flT g hm (y - 1) j)) ∧
    (y + 1 < dualL g hm → vvTilde g hm y b ≤ vvTilde g hm y a ∧
      (vvTilde g hm y b = vvTilde g hm y a → ∀ j, a ≤ j → j < b → ¬ flT g hm y j)) := by
  have h := vvTilde_mono_neg_run (g := g.neg) hm (by rw [dualL_neg]; exact hy) hab hb
    (fun j h1 h2 => by rw [etaTilde_neg g hm hy (by omega), hrun j h1 h2])
  rw [dualL_neg] at h; constructor
  · intro hy0; have h1 := h.1 hy0
    rw [vvTilde_neg g hm hb (by omega), vvTilde_neg g hm (by omega) (by omega)] at h1
    exact ⟨by omega, fun heq j hj1 hj2 => by rw [← flT_neg]; exact h1.2 (by omega) j hj1 hj2⟩
  · intro hyl; have h2 := h.2 hyl
    rw [vvTilde_neg g hm hb hyl, vvTilde_neg g hm (by omega) hyl] at h2
    exact ⟨by omega, fun heq j hj1 hj2 => by rw [← flT_neg]; exact h2.2 (by omega) j hj1 hj2⟩

lemma lemmaA_neg_run {g : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ow : OptWalk g hm) {y cL cR : ℕ} (hy : y < dualL g (by omega)) (hLR : cL < cR) (hcR : cR < n)
    (hrun : ∀ j, cL ≤ j → j < cR → etaTilde g (by omega) y j = -1)
    (hL_left : 0 < cL → etaTilde g (by omega) y (cL - 1) = 1)
    (hR_right : cR + 1 < n → etaTilde g (by omega) y cR = 1)
    (heL : ∀ i (hi : i < m), dualY g (by omega) (⟨i, hi⟩, ⟨cL, by omega⟩) = y → ¬ g.isExt (⟨i, hi⟩, ⟨cL, by omega⟩))
    (heR : ∀ i (hi : i < m), dualY g (by omega) (⟨i, hi⟩, ⟨cR, by omega⟩) = y → ¬ g.isExt (⟨i, hi⟩, ⟨cR, hcR⟩)) :
    (0 < y ∧ y + 1 < dualL g (by omega)) ∧
    (∀ c, cL ≤ c → c ≤ cR → vvTilde g (by omega) (y - 1) c = vvTilde g (by omega) (y - 1) cL ∧ vvTilde g (by omega) y c = vvTilde g (by omega) (y - 1) cL) ∧
    (∀ j, cL ≤ j → j < cR → ¬ flT g (by omega) (y - 1) j ∧ ¬ flT g (by omega) y j) ∧
    (∀ c, cL ≤ c → c ≤ cR → sigTilde g (by omega) ow.W (y - 1) c = sigTilde g (by omega) ow.W y c) := by
  have hm1 : 1 ≤ m := by omega
  have hzeL := zero_ext_hMax hm hn hy (by omega : cL < n) ⟨hL_left, fun _ => hrun cL (le_refl _) hLR⟩ heL
  have hzeR := zero_ext_hMin hm hn hy hcR ⟨fun _ => hrun (cR - 1) (by omega) (by omega), hR_right⟩ heR
  have hmono := vvTilde_mono_neg_run hm1 hy (le_of_lt hLR) hcR hrun
  have hy_int : 0 < y ∧ y + 1 < dualL g hm1 :=
    ⟨by by_contra hy0; have hy0' : y = 0 := by omega
        have := hzeL.2.1 hy0'; have := hzeR.2.1 hy0'; have h3 := (hmono.2 (by omega)).1; rw [hy0'] at h3; omega,
     by by_contra hyl; have hyl' : y + 1 = dualL g hm1 := by omega
        have := hzeL.2.2.1 hyl'; have := hzeR.2.2.1 hyl'; have := (hmono.1 (by omega)).1; omega⟩
  have hv_top_mono := (hmono.1 hy_int.1).1; have hv_bot_mono := (hmono.2 hy_int.2).1
  have hv_const_ends : vvTilde g hm1 (y - 1) cL = vvTilde g hm1 (y - 1) cR ∧
      vvTilde g hm1 y cL = vvTilde g hm1 (y - 1) cL ∧ vvTilde g hm1 y cR = vvTilde g hm1 (y - 1) cL := by
    have := hzeL.2.2.2 hy_int.1 hy_int.2; have := hzeR.2.2.2 hy_int.1 hy_int.2
    rcases vvTilde_pm g hm1 (by omega : cL < n) (by omega : y - 1 + 1 < dualL g hm1) with _ | _ <;>
    rcases vvTilde_pm g hm1 (by omega : cL < n) hy_int.2 with _ | _ <;>
    rcases vvTilde_pm g hm1 hcR (by omega : y - 1 + 1 < dualL g hm1) with _ | _ <;>
    rcases vvTilde_pm g hm1 hcR hy_int.2 with _ | _ <;> omega
  have hno_flT : ∀ j, cL ≤ j → j < cR → ¬ flT g hm1 (y - 1) j ∧ ¬ flT g hm1 y j := fun j hj1 hj2 =>
    ⟨(hmono.1 hy_int.1).2 hv_const_ends.1.symm j hj1 hj2, (hmono.2 hy_int.2).2 (by omega) j hj1 hj2⟩
  have hv_const : ∀ c, cL ≤ c → c ≤ cR →
      vvTilde g hm1 (y - 1) c = vvTilde g hm1 (y - 1) cL ∧ vvTilde g hm1 y c = vvTilde g hm1 (y - 1) cL := fun c hc1 hc2 => by
    have hm1' := vvTilde_mono_neg_run hm1 hy hc1 (by omega) (fun j a b => hrun j a (by omega))
    have hm2' := vvTilde_mono_neg_run hm1 hy hc2 hcR (fun j a b => hrun j (by omega) b)
    have := (hm1'.1 hy_int.1).1; have := (hm2'.1 hy_int.1).1; have := (hm1'.2 hy_int.2).1; have := (hm2'.2 hy_int.2).1; omega
  have hnoVTP : ∀ (c : ℕ) (_hc1 : cL ≤ c) (_hc2 : c ≤ cR), ∀ i (hi : i < m), dualY g hm1 (⟨i, hi⟩, ⟨c, by omega⟩) = y → ¬ g.isVTP i c := by
    have hprop_step : ∀ (j : ℕ) (_hj1 : cL ≤ j) (_hj2 : j < cR), ∀ i (hi : i < m), dualY g hm1 (⟨i, hi⟩, ⟨j + 1, by omega⟩) = y → 0 < i → i + 1 < m →
        g.vv (i - 1) j = g.vv (i - 1) (j + 1) ∧ g.vv i j = g.vv i (j + 1) := fun j hj1 hj2 i hi hY hi0 hil => by
      have hnf_top : ¬ g.isFlip (i - 1) j := fun hfl => by
        have hstep := dualY_step_flip g hm1 hfl
        rw [show (⟨i - 1 + 1, hfl.1⟩ : Fin m) = ⟨i, hi⟩ from Fin.ext (by dsimp; omega)] at hstep
        have h1 := (le_lvlRow_iff g hm1 ⟨j + 1, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1) (by omega : i - 1 < m)).mpr (by omega)
        have h2 := (le_lvlRow_iff g hm1 ⟨j + 1, by omega⟩ (by omega : y - 1 + 1 < dualL g hm1) hi).not.mpr (by omega)
        exact (hno_flT j hj1 hj2).1 ((flT_iff_isFlip g hm1 (by omega) (by omega)).mpr ((show i - 1 = lvlRow g hm1 ⟨j + 1, by omega⟩ (y - 1) by omega) ▸ hfl))
      have hnf_bot : ¬ g.isFlip i j := fun hfl => by
        have hstep := dualY_step_flip g hm1 hfl
        have h1 := (le_lvlRow_iff g hm1 ⟨j + 1, by omega⟩ hy_int.2 hi).mpr (by omega)
        have h2 := (le_lvlRow_iff g hm1 ⟨j + 1, by omega⟩ hy_int.2 hil).not.mpr (by omega)
        exact (hno_flT j hj1 hj2).2 ((flT_iff_isFlip g hm1 (by omega) hy_int.2).mpr ((show i = lvlRow g hm1 ⟨j + 1, by omega⟩ y by omega) ▸ hfl))
      exact ⟨by by_contra hne; exact hnf_top (g.isFlip_iff_vv.mpr ⟨by omega, by omega, hne⟩),
             by by_contra hne; exact hnf_bot (g.isFlip_iff_vv.mpr ⟨hil, by omega, hne⟩)⟩
    intro c hc1 hc2 i hi hYc hvtp
    have hprop_right : ∀ d (hd : c + d ≤ cR), dualY g hm1 (⟨i, hi⟩, ⟨c + d, by omega⟩) = y ∧
        g.vv (i - 1) (c + d) = g.vv (i - 1) c ∧ g.vv i (c + d) = g.vv i c := fun d => by
      induction d with
      | zero => intro _; exact ⟨hYc, rfl, rfl⟩
      | succ d ih =>
        intro hd; rcases ih (by omega) with ⟨hYd, hv1, hv2⟩
        have hYd1 : dualY g hm1 (⟨i, hi⟩, ⟨c + d + 1, by omega⟩) = y := by
          rw [← hYd]; exact (dualY_horiz_eq g hm1 hi (by omega) (Or.inr (Or.inr ⟨hvtp.1, hvtp.2.1, by omega, by rw [hv1, hv2]; exact hvtp.2.2.2⟩))).symm
        have hst := hprop_step (c + d) (by omega) (by omega) i hi hYd1 hvtp.1 hvtp.2.1
        have hadd : c + (d + 1) = c + d + 1 := by omega
        exact ⟨hYd1, by rw [hadd, ← hst.1, hv1], by rw [hadd, ← hst.2, hv2]⟩
    have hprop_left : ∀ d (hd : cL + d ≤ c), dualY g hm1 (⟨i, hi⟩, ⟨c - d, by omega⟩) = y ∧
        g.vv (i - 1) (c - d) = g.vv (i - 1) c ∧ g.vv i (c - d) = g.vv i c := fun d => by
      induction d with
      | zero => intro _; exact ⟨hYc, rfl, rfl⟩
      | succ d ih =>
        intro hd; rcases ih (by omega) with ⟨hYd, hv1, hv2⟩; have hsub : c - (d + 1) + 1 = c - d := by omega
        have hYd' : dualY g hm1 (⟨i, hi⟩, ⟨c - (d + 1) + 1, by omega⟩) = y := by convert hYd using 2; exact Prod.ext rfl (Fin.ext hsub)
        have hst := hprop_step (c - (d + 1)) (by omega) (by omega) i hi hYd' hvtp.1 hvtp.2.1
        have hvtp_p : g.isVTP i (c - (d + 1)) := ⟨hvtp.1, hvtp.2.1, by omega, by rw [hst.1, hst.2, hsub, hv1, hv2]; exact hvtp.2.2.2⟩
        exact ⟨(dualY_horiz_eq g hm1 hi (by omega : c - (d + 1) < n) (Or.inr (Or.inr hvtp_p))).trans hYd',
               by rw [hst.1, hsub, hv1], by rw [hst.2, hsub, hv2]⟩
    rcases hprop_left (c - cL) (by omega) with ⟨hYL, hvL1, hvL2⟩
    rcases hprop_right (cR - c) (by omega) with ⟨hYR, hvR1, hvR2⟩
    have hsubL : c - (c - cL) = cL := by omega
    have hsubR : c + (cR - c) = cR := by omega
    rw [hsubL] at hvL1 hvL2; rw [hsubR] at hvR1 hvR2
    have hYL' : dualY g hm1 (⟨i, hi⟩, ⟨cL, by omega⟩) = y := by convert hYL using 2; exact Prod.ext rfl (Fin.ext hsubL.symm)
    have hYR' : dualY g hm1 (⟨i, hi⟩, ⟨cR, by omega⟩) = y := by convert hYR using 2; exact Prod.ext rfl (Fin.ext hsubR.symm)
    have hYL1 : dualY g hm1 (⟨i, hi⟩, ⟨cL + 1, by omega⟩) = y := by
      rw [← hYL']; exact (dualY_horiz_eq g hm1 hi (by omega) (Or.inr (Or.inr ⟨hvtp.1, hvtp.2.1, by omega, by rw [hvL1, hvL2]; exact hvtp.2.2.2⟩))).symm
    have hYR1 : dualY g hm1 (⟨i, hi⟩, ⟨cR + 1, by omega⟩) = y := by
      rw [← hYR']; exact (dualY_horiz_eq g hm1 hi hcR (Or.inr (Or.inr ⟨hvtp.1, hvtp.2.1, hcR, by rw [hvR1, hvR2]; exact hvtp.2.2.2⟩))).symm
    rcases g.vv_pm (by omega : i - 1 + 1 < m) (by omega : c < n) with _ | _ <;>
    rcases g.vv_pm hvtp.2.1 (by omega : c < n) with _ | _
    · exact hvtp.2.2.2 (by omega)
    · apply heL i hi hYL'; rw [g.isExt_iff hm hn hi (by omega)]; right
      refine ⟨⟨fun hc0 => ?_, fun hcn => by rw [← etaTilde_eq g hm1 hi hcn hy hYL1]; exact hrun cL (le_refl _) hLR⟩, fun _ => by omega, fun _ => by omega⟩
      have hpt : ((⟨i, hi⟩ : Fin m), (⟨cL - 1 + 1, by omega⟩ : Fin (n + 1))) = (⟨i, hi⟩, ⟨cL, by omega⟩) := Prod.ext rfl (Fin.ext (by dsimp; omega))
      rw [← etaTilde_eq g hm1 hi (by omega : cL - 1 + 1 < n) hy (hpt.symm ▸ hYL')]; exact hL_left hc0
    · apply heR i hi hYR'; rw [g.isExt_iff hm hn hi hcR]; left
      refine ⟨⟨fun hc0 => ?_, fun hcn => by rw [← etaTilde_eq g hm1 hi hcn hy hYR1]; exact hR_right hcn⟩, fun _ => by omega, fun _ => by omega⟩
      have hpt : ((⟨i, hi⟩ : Fin m), (⟨cR - 1 + 1, by omega⟩ : Fin (n + 1))) = (⟨i, hi⟩, ⟨cR, by omega⟩) := Prod.ext rfl (Fin.ext (by dsimp; omega))
      rw [← etaTilde_eq g hm1 hi (by omega : cR - 1 + 1 < n) hy (hpt.symm ▸ hYR')]; exact hrun (cR - 1) (by omega) (by omega)
    · exact hvtp.2.2.2 (by omega)
  refine ⟨hy_int, hv_const, hno_flT, fun c hc1 hc2 => ?_⟩
  suffices hwt : wTilde g hm1 ow.W (y - 1) c = wTilde g hm1 ow.W y c by unfold sigTilde; rw [hwt]
  let f : DV m n → ℤ := fun u => if u.2.val ≤ c ∧ dualY g hm1 u = y then 1 else 0
  have htel := ow.cut_sum f 0 0
    (fun u hu => by rw [show u = (⟨0, by omega⟩, u.2) from Prod.ext (Fin.ext hu) rfl]; simp only [f, dualY_row0]; rw [if_neg (by omega)])
    (fun u hu => by rw [show u = (⟨m - 1, by omega⟩, u.2) from Prod.ext (Fin.ext hu) rfl]; simp only [f, dualY_rowLast]; rw [if_neg (by omega)])
  rw [sub_self] at htel
  suffices hdiff : wTilde g hm1 ow.W (y - 1) c - wTilde g hm1 ow.W y c =
      ∑ k ∈ range (ow.W.length - 1), ((ow.W[k + 1]?).elim 0 f - (ow.W[k]?).elim 0 f) by omega
  rw [show wTilde g hm1 ow.W (y - 1) c = _ from sum_vdir_cut ow.W (fun x => lvlRow g hm1 x (y - 1)) c,
      show wTilde g hm1 ow.W y c = _ from sum_vdir_cut ow.W (fun x => lvlRow g hm1 x y) c, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k + 1 < ow.W.length := by have := mem_range.mp hk; have := ow.hlen; omega
  have hku : ow.W[k]? = some ow.W[k] := List.getElem?_eq_getElem (by omega)
  have hkv : ow.W[k + 1]? = some ow.W[k + 1] := List.getElem?_eq_getElem hk'
  rcases ow.hgeo k hk' _ _ hku hkv with ⟨_, hst, _⟩
  rw [hku, hkv]; simp only [Option.elim_some, Nat.cast_le]
  set u := ow.W[k]; set v := ow.W[k + 1]
  have hhoriz_f : ∀ a b : DV m n, a.1 = b.1 → a.2.val + 1 = b.2.val → canHoriz g a.1.val a.2.val → f b = f a := fun a b h1 h2 hh => by
    have hYeq := dualY_horiz_step g hm1 h1 h2 hh
    by_cases hac : a.2.val = c
    · have hnotY : dualY g hm1 a ≠ y := fun hYa => by
        rcases hh with h0 | hlast | hvtp
        · rw [show a = (⟨0, by omega⟩, a.2) from Prod.ext (Fin.ext h0) rfl, dualY_row0] at hYa; omega
        · rw [show a = (⟨m - 1, by omega⟩, a.2) from Prod.ext (Fin.ext hlast) rfl, dualY_rowLast] at hYa; omega
        · exact hnoVTP c hc1 hc2 a.1.val a.1.isLt ((Prod.ext rfl (Fin.ext hac.symm) : (⟨a.1.val, a.1.isLt⟩, (⟨c, by omega⟩ : Fin (n + 1))) = a).symm ▸ hYa) (hac ▸ hvtp)
      simp [f, hnotY, ← hYeq]
    · simp only [f, ← hYeq, show a.2.val ≤ c ↔ b.2.val ≤ c by omega]
  have hfy : ∀ z : DV m n, (if dualY g hm1 z = y then (1 : ℤ) else 0) = (if y - 1 < dualY g hm1 z then 1 else 0) - (if y < dualY g hm1 z then 1 else 0) :=
    fun _ => by split_ifs <;> omega
  rcases hst with ⟨he, hr, hh, _⟩ | ⟨he, hl, hh, _⟩ | ⟨hd, hx, _⟩ | ⟨hu, hx, _⟩
  · simp [show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega, hhoriz_f u v he hr hh]
  · simp [show u.2 ≠ v.2 from fun h => by have := congrArg Fin.val h; omega, hhoriz_f v u he.symm hl (by rw [← congrArg Fin.val he]; exact hh)]
  · by_cases huc : u.2.val ≤ c
    · have hvc : v.2.val ≤ c := hx ▸ huc
      simp only [show (u.2 = v.2 ∧ u.2.val ≤ c) = True from propext (iff_true_intro ⟨hx, huc⟩), ↓reduceIte,
        if_neg (by omega : ¬ (u.1.val = lvlRow g hm1 u.2 (y - 1) + 1 ∧ v.1.val = lvlRow g hm1 u.2 (y - 1))),
        if_neg (by omega : ¬ (u.1.val = lvlRow g hm1 u.2 y + 1 ∧ v.1.val = lvlRow g hm1 u.2 y)), sub_zero]
      rw [step_cross_lvlRow_down g hm1 hd hx (by omega : y - 1 + 1 < dualL g hm1), step_cross_lvlRow_down g hm1 hd hx hy_int.2]
      simp only [f, huc, hvc, true_and, hfy]; ring
    · simp [f, huc, show ¬ v.2.val ≤ c from hx ▸ huc]
  · by_cases huc : u.2.val ≤ c
    · have hvc : v.2.val ≤ c := hx ▸ huc
      simp only [show (u.2 = v.2 ∧ u.2.val ≤ c) = True from propext (iff_true_intro ⟨hx, huc⟩), ↓reduceIte,
        if_neg (by omega : ¬ (u.1.val = lvlRow g hm1 u.2 (y - 1) ∧ v.1.val = lvlRow g hm1 u.2 (y - 1) + 1)),
        if_neg (by omega : ¬ (u.1.val = lvlRow g hm1 u.2 y ∧ v.1.val = lvlRow g hm1 u.2 y + 1)), zero_sub]
      rw [step_cross_lvlRow_up g hm1 hu hx (by omega : y - 1 + 1 < dualL g hm1), step_cross_lvlRow_up g hm1 hu hx hy_int.2]
      simp only [f, huc, hvc, true_and, hfy]; ring
    · simp [f, huc, show ¬ v.2.val ≤ c from hx ▸ huc]

lemma lemmaA_any_run {g : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ow : OptWalk g hm) {s : ℤ} (hs : s = 1 ∨ s = -1) {y cL cR : ℕ} (hy : y < dualL g (by omega))
    (hLR : cL < cR) (hcR : cR < n)
    (hrun : ∀ j, cL ≤ j → j < cR → etaTilde g (by omega) y j = s)
    (hL_left : 0 < cL → etaTilde g (by omega) y (cL - 1) = -s)
    (hR_right : cR + 1 < n → etaTilde g (by omega) y cR = -s)
    (heL : ∀ i (hi : i < m), dualY g (by omega) (⟨i, hi⟩, ⟨cL, by omega⟩) = y → ¬ g.isExt (⟨i, hi⟩, ⟨cL, by omega⟩))
    (heR : ∀ i (hi : i < m), dualY g (by omega) (⟨i, hi⟩, ⟨cR, by omega⟩) = y → ¬ g.isExt (⟨i, hi⟩, ⟨cR, hcR⟩)) :
    (0 < y ∧ y + 1 < dualL g (by omega)) ∧
    (∀ c, cL ≤ c → c ≤ cR → vvTilde g (by omega) (y - 1) c = vvTilde g (by omega) (y - 1) cL ∧ vvTilde g (by omega) y c = vvTilde g (by omega) (y - 1) cL) ∧
    (∀ j, cL ≤ j → j < cR → ¬ flT g (by omega) (y - 1) j ∧ ¬ flT g (by omega) y j) ∧
    (∀ c, cL ≤ c → c ≤ cR → sigTilde g (by omega) ow.W (y - 1) c = sigTilde g (by omega) ow.W y c) := by
  rcases hs with rfl | rfl
  · have h := lemmaA_neg_run (g := g.neg) hm hn ow.neg (by rw [dualL_neg]; exact hy) hLR hcR
      (fun j a b => by rw [etaTilde_neg g (by omega) hy (by omega), hrun j a b])
      (fun hc0 => by rw [etaTilde_neg g (by omega) hy (by omega), hL_left hc0]; ring)
      (fun hcn => by rw [etaTilde_neg g (by omega) hy hcn, hR_right hcn]; ring)
      (fun i hi hY => by rw [g.neg_isExt]; exact heL i hi (by rwa [dualY_neg] at hY))
      (fun i hi hY => by rw [g.neg_isExt]; exact heR i hi (by rwa [dualY_neg] at hY))
    rw [dualL_neg] at h
    refine ⟨h.1, fun c a b => ?_, fun j a b => by have := h.2.2.1 j a b; rwa [flT_neg, flT_neg] at this,
      fun c a b => by simpa [OptWalk.neg, sigTilde_neg] using h.2.2.2 c a b⟩
    have hc := h.2.1 c a b
    rw [vvTilde_neg g (by omega) (by omega) (by omega), vvTilde_neg g (by omega) (by omega) (by omega),
        vvTilde_neg g (by omega) (by omega) h.1.2] at hc; exact ⟨by omega, by omega⟩
  · exact lemmaA_neg_run hm hn ow hy hLR hcR hrun (by simpa using hL_left) (by simpa using hR_right) heL heR

/-! ### Runs, Lemma 2 (Zero-Gap Isolation), and Theorem U -/

def bCols (g : HGrid m n) (hm : 1 ≤ m) (y : ℕ) : Finset ℕ :=
  (range n).filter fun c => c = 0 ∨ c = n - 1 ∨ etaTilde g hm y (c - 1) ≠ etaTilde g hm y c

lemma bCols_neg (hm : 1 ≤ m) {y : ℕ} (hy : y < dualL g hm) : bCols g.neg hm y = bCols g hm y := by
  ext c; simp only [bCols, mem_filter, mem_range]; refine and_congr_right fun hc => ?_
  by_cases h0 : c = 0
  · simp [h0]
  · by_cases h1 : c = n - 1
    · simp [h1]
    · simp only [h0, h1, false_or]; rw [etaTilde_neg g hm hy (by omega), etaTilde_neg g hm hy (by omega)]
      exact ⟨fun h heq => h (by omega), fun h heq => h (by omega)⟩

lemma bCols_card_ge_two (hm : 1 ≤ m) (hn : 2 ≤ n) (y : ℕ) : 2 ≤ (bCols g hm y).card := by
  have := card_le_card (insert_subset (mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr (Or.inl rfl)⟩)) : ({0, n - 1} : Finset ℕ) ⊆ bCols g hm y)
  rwa [card_pair (by omega)] at this

lemma bCols_card_eq (hm : 1 ≤ m) (hn : 2 ≤ n) (y : ℕ) :
    (bCols g hm y).card = ((bCols g hm y).card - 1) + 1 := by have := bCols_card_ge_two g hm hn y; omega

def bColEmb (hm : 1 ≤ m) (hn : 2 ≤ n) (y : ℕ) : Fin (((bCols g hm y).card - 1) + 1) ↪o ℕ :=
  (bCols g hm y).orderEmbOfFin (bCols_card_eq g hm hn y)

lemma bColEmb_mem (hm : 1 ≤ m) (hn : 2 ≤ n) (y : ℕ)
    (t : Fin (((bCols g hm y).card - 1) + 1)) : bColEmb g hm hn y t ∈ bCols g hm y :=
  (bCols g hm y).orderEmbOfFin_mem (bCols_card_eq g hm hn y) t

lemma bColEmb_lt (hm : 1 ≤ m) (hn : 2 ≤ n) (y : ℕ)
    (t : Fin (((bCols g hm y).card - 1) + 1)) : bColEmb g hm hn y t < n :=
  mem_range.mp (mem_filter.mp (bColEmb_mem g hm hn y t)).1

lemma bColEmb_lt_succ (hm : 1 ≤ m) (hn : 2 ≤ n) (y : ℕ)
    (t : Fin (((bCols g hm y).card - 1) + 1)) : bColEmb g hm hn y t < n + 1 :=
  Nat.lt_succ_of_lt (bColEmb_lt g hm hn y t)

lemma bColEmb_neg (hm : 1 ≤ m) (hn : 2 ≤ n)
    {y : ℕ} (hy : y < dualL g hm) (t : Fin (((bCols g.neg hm y).card - 1) + 1)) :
    bColEmb g.neg hm hn y t = bColEmb g hm hn y ⟨t.val, by rw [← bCols_neg g hm hy]; exact t.isLt⟩ := by
  have hfe : ∀ (s1 s2 : Finset ℕ), s1 = s2 → ∀ (k1 k2 : ℕ) (hk1 : s1.card = k1) (hk2 : s2.card = k2)
      (i1 : Fin k1) (i2 : Fin k2), i1.val = i2.val → s1.orderEmbOfFin hk1 i1 = s2.orderEmbOfFin hk2 i2 := by
    intro s1 s2 hs; subst hs; intro k1 k2 hk1 hk2; subst hk1; subst hk2; intro i1 i2 hi; congr 1; exact Fin.ext hi
  exact hfe _ _ (bCols_neg g hm hy) _ _ (bCols_card_eq g.neg hm hn y) (bCols_card_eq g hm hn y) t _ rfl

def runAct (g : HGrid m n) (hm : 1 ≤ m) (W : List (DV m n)) (y : ℕ) (s : ℤ) : Finset ℕ :=
  (range (n - 1)).filter fun a => (a = 0 ∨ etaTilde g hm y (a - 1) ≠ etaTilde g hm y a) ∧ etaTilde g hm y a = s ∧
    ∃ j, a ≤ j ∧ j + 1 < n ∧ (∀ k, a ≤ k → k ≤ j → etaTilde g hm y k = s) ∧ flipS g hm W s y j

def zeroAtBCol (hm : 1 ≤ m) (hn : 2 ≤ n) (y : ℕ)
    (t : Fin (((bCols g hm y).card - 1) + 1)) : Prop :=
  ∀ i (hi : i < m), dualY g hm (⟨i, hi⟩, ⟨bColEmb g hm hn y t, bColEmb_lt_succ g hm hn y t⟩) = y →
    ¬ g.isExt (⟨i, hi⟩, ⟨bColEmb g hm hn y t, bColEmb_lt g hm hn y t⟩)

lemma bColEmb_props (h : HGrid m n) (hm : 1 ≤ m) (hn : 2 ≤ n) {y : ℕ} (hyh : y < dualL h hm) :
    bColEmb h hm hn y ⟨0, by omega⟩ = 0 ∧
    bColEmb h hm hn y (Fin.last ((bCols h hm y).card - 1)) = n - 1 ∧
    (∀ t : Fin ((bCols h hm y).card - 1), bColEmb h hm hn y t.castSucc < bColEmb h hm hn y t.succ) ∧
    (∀ (t : Fin ((bCols h hm y).card - 1)) (j : ℕ), bColEmb h hm hn y t.castSucc ≤ j → j < bColEmb h hm hn y t.succ →
      etaTilde h hm y j = etaTilde h hm y (bColEmb h hm hn y t.castSucc)) ∧
    (∀ t : Fin ((bCols h hm y).card - 1), 0 < bColEmb h hm hn y t.castSucc →
      etaTilde h hm y (bColEmb h hm hn y t.castSucc - 1) = -etaTilde h hm y (bColEmb h hm hn y t.castSucc)) ∧
    (∀ t : Fin ((bCols h hm y).card - 1), bColEmb h hm hn y t.succ + 1 < n →
      etaTilde h hm y (bColEmb h hm hn y t.succ) = -etaTilde h hm y (bColEmb h hm hn y t.castSucc)) ∧
    (∀ j, j + 1 < n → ∃ t : Fin ((bCols h hm y).card - 1), bColEmb h hm hn y t.castSucc ≤ j ∧ j < bColEmb h hm hn y t.succ) := by
  have hrange : Set.range (bColEmb h hm hn y) = (bCols h hm y : Set ℕ) :=
    range_orderEmbOfFin (bCols h hm y) (bCols_card_eq h hm hn y)
  have h0 : bColEmb h hm hn y ⟨0, by omega⟩ = 0 := by
    have h0m : (0 : ℕ) ∈ Set.range (bColEmb h hm hn y) := by rw [hrange]; exact mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩
    rcases h0m with ⟨t, ht⟩
    have := (bColEmb h hm hn y).monotone (show (⟨0, by omega⟩ : Fin _) ≤ t from Fin.zero_le t); omega
  have hN : bColEmb h hm hn y (Fin.last ((bCols h hm y).card - 1)) = n - 1 := by
    have hNm : n - 1 ∈ Set.range (bColEmb h hm hn y) := by rw [hrange]; exact mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr (Or.inl rfl)⟩
    rcases hNm with ⟨t, ht⟩
    have := (bColEmb h hm hn y).monotone (show t ≤ Fin.last _ from Fin.le_last t)
    have := bColEmb_lt h hm hn y (Fin.last ((bCols h hm y).card - 1)); omega
  have hst : ∀ t : Fin ((bCols h hm y).card - 1), bColEmb h hm hn y t.castSucc < bColEmb h hm hn y t.succ := fun t =>
    (bColEmb h hm hn y).strictMono (show t.castSucc < t.succ by change t.val < t.val + 1; omega)
  have hconst : ∀ (t : Fin ((bCols h hm y).card - 1)) (j : ℕ), bColEmb h hm hn y t.castSucc ≤ j → j < bColEmb h hm hn y t.succ →
      etaTilde h hm y j = etaTilde h hm y (bColEmb h hm hn y t.castSucc) := fun t j hj1 hj2 => by
    induction j with
    | zero => rw [show bColEmb h hm hn y t.castSucc = 0 by omega]
    | succ k ih =>
      rcases eq_or_lt_of_le hj1 with heq | hlt
      · rw [← heq]
      · have hnot : k + 1 ∉ bCols h hm y := fun hcm => by
          have hcm' : k + 1 ∈ Set.range (bColEmb h hm hn y) := by rw [hrange]; exact hcm
          rcases hcm' with ⟨r, hr⟩
          have h1 : t.castSucc < r := (bColEmb h hm hn y).lt_iff_lt.mp (by rw [hr]; omega)
          have h2 : r < t.succ := (bColEmb h hm hn y).lt_iff_lt.mp (by rw [hr]; exact hj2)
          change t.val < r.val at h1; change r.val < t.val + 1 at h2; omega
        have heq_step : etaTilde h hm y k = etaTilde h hm y (k + 1) := by
          by_contra hne; exact hnot (mem_filter.mpr ⟨mem_range.mpr (by have := bColEmb_lt h hm hn y t.succ; omega), Or.inr (Or.inr (by simpa using hne))⟩)
        rw [← heq_step, ih (by omega) (by omega)]
  have hleft : ∀ t : Fin ((bCols h hm y).card - 1), 0 < bColEmb h hm hn y t.castSucc →
      etaTilde h hm y (bColEmb h hm hn y t.castSucc - 1) = -etaTilde h hm y (bColEmb h hm hn y t.castSucc) := fun t ht0 => by
    have hlt1 : bColEmb h hm hn y t.castSucc < n - 1 := by have := hst t; have := bColEmb_lt h hm hn y t.succ; omega
    have hne : etaTilde h hm y (bColEmb h hm hn y t.castSucc - 1) ≠ etaTilde h hm y (bColEmb h hm hn y t.castSucc) := by
      rcases (mem_filter.mp (bColEmb_mem h hm hn y t.castSucc)).2 with h' | h' | h' <;> [omega; omega; exact h']
    rcases etaTilde_pm h hm hyh (by omega : bColEmb h hm hn y t.castSucc - 1 + 1 < n) with _ | _ <;>
    rcases etaTilde_pm h hm hyh (by omega : bColEmb h hm hn y t.castSucc + 1 < n) with _ | _ <;> omega
  have hright : ∀ t : Fin ((bCols h hm y).card - 1), bColEmb h hm hn y t.succ + 1 < n →
      etaTilde h hm y (bColEmb h hm hn y t.succ) = -etaTilde h hm y (bColEmb h hm hn y t.castSucc) := fun t htn => by
    have hst_t := hst t
    have hne : etaTilde h hm y (bColEmb h hm hn y t.succ - 1) ≠ etaTilde h hm y (bColEmb h hm hn y t.succ) := by
      rcases (mem_filter.mp (bColEmb_mem h hm hn y t.succ)).2 with h' | h' | h' <;> [omega; omega; exact h']
    rw [hconst t (bColEmb h hm hn y t.succ - 1) (by omega) (by omega)] at hne
    rcases etaTilde_pm h hm hyh (by omega : bColEmb h hm hn y t.castSucc + 1 < n) with _ | _ <;>
    rcases etaTilde_pm h hm hyh htn with _ | _ <;> omega
  have hcover : ∀ j, j + 1 < n → ∃ t : Fin ((bCols h hm y).card - 1), bColEmb h hm hn y t.castSucc ≤ j ∧ j < bColEmb h hm hn y t.succ := fun j hj => by
    let T := (univ : Finset (Fin (((bCols h hm y).card - 1) + 1))).filter fun r => bColEmb h hm hn y r ≤ j
    have hTne : T.Nonempty := ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, by rw [h0]; omega⟩⟩
    let r := T.max' hTne; have hr_le : bColEmb h hm hn y r ≤ j := (mem_filter.mp (max'_mem T hTne)).2
    have hr_lt : r.val < (bCols h hm y).card - 1 := by
      by_contra hge
      rw [show r = Fin.last ((bCols h hm y).card - 1) from Fin.ext (by simp only [Fin.val_last]; omega), hN] at hr_le; omega
    refine ⟨⟨r.val, hr_lt⟩, hr_le, ?_⟩
    by_contra hle; push Not at hle
    have : r.val + 1 ≤ r.val := le_max' T (⟨r.val + 1, by omega⟩ : Fin _) (mem_filter.mpr ⟨mem_univ _, hle⟩); omega
  exact ⟨h0, hN, hst, hconst, hleft, hright, hcover⟩

lemma vvTilde_eq_one (hm : 1 ≤ m) (y c : ℕ) (hc : c < n) (hy : y + 1 < dualL g hm)
    (h : 1 ≤ vvTilde g hm y c) : vvTilde g hm y c = 1 := by rcases vvTilde_pm g hm hc hy with _ | _ <;> omega

lemma vvTilde_eq_neg_one (hm : 1 ≤ m) (y c : ℕ) (hc : c < n) (hy : y + 1 < dualL g hm)
    (h : vvTilde g hm y c ≤ -1) : vvTilde g hm y c = -1 := by rcases vvTilde_pm g hm hc hy with _ | _ <;> omega

lemma sigTilde_eq_one {g : HGrid m n} {hm : 2 ≤ m} (hn : 1 ≤ n) (ow : OptWalk g hm) (y c : ℕ)
    (hy : y + 1 < dualL g (by omega)) (hc : c < n) (h : 1 ≤ sigTilde g (by omega) ow.W y c) :
    sigTilde g (by omega) ow.W y c = 1 := by rcases sigTilde_pm hn ow hy hc with _ | _ <;> omega

lemma lemmaA_on_bColRun {h : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n) (owh : OptWalk h hm)
    {y : ℕ} (hyh : y < dualL h (by omega)) (r : Fin ((bCols h (by omega) y).card - 1))
    (hzL : zeroAtBCol h (by omega) hn y r.castSucc) (hzR : zeroAtBCol h (by omega) hn y r.succ) :
    (0 < y ∧ y + 1 < dualL h (by omega)) ∧
    (∀ c, bColEmb h (by omega) hn y r.castSucc ≤ c → c ≤ bColEmb h (by omega) hn y r.succ →
      vvTilde h (by omega) (y - 1) c = vvTilde h (by omega) (y - 1) (bColEmb h (by omega) hn y r.castSucc) ∧
      vvTilde h (by omega) y c = vvTilde h (by omega) (y - 1) (bColEmb h (by omega) hn y r.castSucc)) ∧
    (∀ j, bColEmb h (by omega) hn y r.castSucc ≤ j → j < bColEmb h (by omega) hn y r.succ →
      ¬ flT h (by omega) (y - 1) j ∧ ¬ flT h (by omega) y j) ∧
    (∀ c, bColEmb h (by omega) hn y r.castSucc ≤ c → c ≤ bColEmb h (by omega) hn y r.succ →
      sigTilde h (by omega) owh.W (y - 1) c = sigTilde h (by omega) owh.W y c) := by
  have hm1 : 1 ≤ m := by omega
  rcases bColEmb_props h hm1 hn hyh with ⟨_, _, hst, hconst, hleft, hright, _⟩
  exact lemmaA_any_run hm hn owh (etaTilde_pm h hm1 hyh (by have := hst r; have := bColEmb_lt h hm1 hn y r.succ; omega))
    hyh (hst r) (bColEmb_lt h hm1 hn y r.succ) (hconst r) (hleft r) (hright r) hzL hzR

lemma lemma2_item1_neg {h : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (owh : OptWalk h hm) {y : ℕ} (hyh : y < dualL h (by omega))
    (p : Fin ((bCols h (by omega) y).card - 1))
    (hsp : etaTilde h (by omega) y (bColEmb h (by omega) hn y p.castSucc) = -1)
    (hact : ∃ j, bColEmb h (by omega) hn y p.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y p.succ ∧ flipS h (by omega) owh.W (-1) y j)
    (hzero : ∀ t : Fin (((bCols h (by omega) y).card - 1) + 1), t.val ≤ p.val → zeroAtBCol h (by omega) hn y t) : False := by
  have hm1 : 1 ≤ m := by omega
  rcases bColEmb_props h hm1 hn hyh with ⟨_, _, hst, hconst, hleft, _, hcover⟩
  rcases hact with ⟨j1, hj1L, hj1R, hfl1⟩
  have hno_before : ∀ j < bColEmb h hm1 hn y p.castSucc, ¬ flT h hm1 (y - 1) j ∧ ¬ flT h hm1 y j := fun j hj => by
    rcases hcover j (by have := bColEmb_lt h hm1 hn y p.castSucc; omega) with ⟨r, hrL, hrR⟩
    have hr_lt : r.val < p.val := (bColEmb h hm1 hn y).lt_iff_lt.mp (by omega : bColEmb h hm1 hn y r.castSucc < bColEmb h hm1 hn y p.castSucc)
    exact (lemmaA_on_bColRun hm hn owh hyh r (hzero r.castSucc (by change r.val ≤ p.val; omega)) (hzero r.succ (by change r.val + 1 ≤ p.val; omega))).2.2.1 j hrL hrR
  have hmono := vvTilde_mono_neg_run hm1 hyh (le_of_lt (hst p)) (bColEmb_lt h hm1 hn y p.succ) (fun j a b => (hconst p j a b).trans hsp)
  have hmono' := vvTilde_mono_neg_run hm1 hyh hj1L (by have := bColEmb_lt h hm1 hn y p.succ; omega) (fun j a b => (hconst p j a (by omega)).trans hsp)
  rcases zero_ext_hMax_disj hm hn hyh (bColEmb_lt h hm1 hn y p.castSucc) ⟨fun hc0 => by rw [hleft p hc0, hsp]; ring, fun _ => hsp⟩ (hzero p.castSucc (le_refl _)) with ⟨hy0, hvt⟩ | ⟨hyl, hvb⟩
  · have := (hmono.1 hy0).1; have := (hmono'.1 hy0).1
    have heq := vvTilde_eq_neg_one h hm1 (y - 1) (bColEmb h hm1 hn y p.succ) (bColEmb_lt h hm1 hn y p.succ) (by omega) (by omega)
    have hvj1 := vvTilde_eq_neg_one h hm1 (y - 1) j1 (by have := bColEmb_lt h hm1 hn y p.succ; omega) (by omega) (by omega)
    have hno_in := (hmono.1 hy0).2 (by omega)
    have hsig := cor1_sigTilde_left (by omega) owh (by omega) (c := j1) (by have := bColEmb_lt h hm1 hn y p.succ; omega)
      fun j hj => if hjb : j < bColEmb h hm1 hn y p.castSucc then (hno_before j hjb).1 else hno_in j (by omega) (by omega)
    have : pTilde h hm1 owh.W (y - 1) j1 = -1 := by unfold pTilde; rw [hsig, hvj1]; ring
    rcases hfl1.2.1 with _ | hfl' | _ <;> [omega; exact hno_in j1 hj1L hj1R hfl'; omega]
  · have := (hmono.2 hyl).1; have := (hmono'.2 hyl).1
    have heq := vvTilde_eq_one h hm1 y (bColEmb h hm1 hn y p.succ) (bColEmb_lt h hm1 hn y p.succ) hyl (by omega)
    have hvj1 := vvTilde_eq_one h hm1 y j1 (by have := bColEmb_lt h hm1 hn y p.succ; omega) hyl (by omega)
    have hno_in := (hmono.2 hyl).2 (by omega)
    have hsig := cor1_sigTilde_left (by omega) owh hyl (c := j1) (by have := bColEmb_lt h hm1 hn y p.succ; omega)
      fun j hj => if hjb : j < bColEmb h hm1 hn y p.castSucc then (hno_before j hjb).2 else hno_in j (by omega) (by omega)
    have : pTilde h hm1 owh.W y j1 = 1 := by unfold pTilde; rw [hsig, hvj1]; ring
    rcases hfl1.2.2 with _ | hfl' | _ <;> [omega; exact hno_in j1 hj1L hj1R hfl'; omega]

lemma lemma2_item2_neg {h : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (owh : OptWalk h hm) {y : ℕ} (hyh : y < dualL h (by omega))
    (q : Fin ((bCols h (by omega) y).card - 1))
    (hsq : etaTilde h (by omega) y (bColEmb h (by omega) hn y q.castSucc) = -1)
    (hact : ∃ j, bColEmb h (by omega) hn y q.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y q.succ ∧ flipS h (by omega) owh.W (-1) y j)
    (hzero : ∀ t : Fin (((bCols h (by omega) y).card - 1) + 1), q.val < t.val → zeroAtBCol h (by omega) hn y t) : False := by
  have hm1 : 1 ≤ m := by omega
  rcases bColEmb_props h hm1 hn hyh with ⟨_, _, hst, hconst, _, hright, hcover⟩
  rcases hact with ⟨j2, hj2L, hj2R, hfl2⟩
  have hno_after : ∀ j, bColEmb h hm1 hn y q.succ ≤ j → ¬ flT h hm1 (y - 1) j ∧ ¬ flT h hm1 y j := fun j hj => by
    by_cases hjn : j + 1 < n
    · rcases hcover j hjn with ⟨r, hrL, hrR⟩
      have hr_gt : q.val < r.val := by
        by_contra hle; push Not at hle
        have := (bColEmb h hm1 hn y).monotone (show r.succ ≤ q.succ by change r.val + 1 ≤ q.val + 1; omega); omega
      exact (lemmaA_on_bColRun hm hn owh hyh r (hzero r.castSucc hr_gt) (hzero r.succ (by change q.val < r.val + 1; omega))).2.2.1 j hrL hrR
    · exact ⟨fun hfl => hjn hfl.1, fun hfl => hjn hfl.1⟩
  have hmono := vvTilde_mono_neg_run hm1 hyh (le_of_lt hj2R) (bColEmb_lt h hm1 hn y q.succ) (fun j a b => (hconst q j (by omega) b).trans hsq)
  rcases zero_ext_hMin_disj hm hn hyh (bColEmb_lt h hm1 hn y q.succ)
      ⟨fun _ => (hconst q (bColEmb h hm1 hn y q.succ - 1) (by have := hst q; omega) (by have := hst q; omega)).trans hsq,
       fun hcn => by rw [hright q hcn, hsq]; ring⟩ (hzero q.succ (by change q.val < q.val + 1; omega)) with ⟨hy0, hvt⟩ | ⟨hyl, hvb⟩
  · have := (hmono.1 hy0).1
    have hvj2 := vvTilde_eq_one h hm1 (y - 1) j2 (by have := bColEmb_lt h hm1 hn y q.succ; omega) (by omega) (by omega)
    have hno_in := (hmono.1 hy0).2 (by omega)
    have hsig := cor1_sigTilde_right (by omega) owh (by omega) (c := j2) (by have := bColEmb_lt h hm1 hn y q.succ; omega)
      fun j hj => if hjb : j < bColEmb h hm1 hn y q.succ then hno_in j hj hjb else (hno_after j (by omega)).1
    have : pTilde h hm1 owh.W (y - 1) j2 = -1 := by unfold pTilde; rw [hsig, hvj2]; ring
    rcases hfl2.2.1 with _ | hfl' | _ <;> [omega; exact hno_in j2 (le_refl _) hj2R hfl'; omega]
  · have := (hmono.2 hyl).1
    have hvj2 := vvTilde_eq_neg_one h hm1 y j2 (by have := bColEmb_lt h hm1 hn y q.succ; omega) hyl (by omega)
    have hno_in := (hmono.2 hyl).2 (by omega)
    have hsig := cor1_sigTilde_right (by omega) owh hyl (c := j2) (by have := bColEmb_lt h hm1 hn y q.succ; omega)
      fun j hj => if hjb : j < bColEmb h hm1 hn y q.succ then hno_in j hj hjb else (hno_after j (by omega)).2
    have : pTilde h hm1 owh.W y j2 = 1 := by unfold pTilde; rw [hsig, hvj2]; ring
    rcases hfl2.2.2 with _ | hfl' | _ <;> [omega; exact hno_in j2 (le_refl _) hj2R hfl'; omega]

lemma lemma2_item3A_neg {h : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (owh : OptWalk h hm) {y : ℕ} (hyh : y < dualL h (by omega))
    (p q : Fin ((bCols h (by omega) y).card - 1)) (hqp : q.val = p.val + 1)
    (hsp : etaTilde h (by omega) y (bColEmb h (by omega) hn y p.castSucc) = -1)
    (hact1 : ∃ j, bColEmb h (by omega) hn y p.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y p.succ ∧ flipS h (by omega) owh.W (-1) y j)
    (hact2 : ∃ j, bColEmb h (by omega) hn y q.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y q.succ ∧ flipS h (by omega) owh.W 1 y j)
    (hzero : zeroAtBCol h (by omega) hn y p.succ) : False := by
  have hm1 : 1 ≤ m := by omega
  rcases bColEmb_props h hm1 hn hyh with ⟨_, _, hst, hconst, _, hright, _⟩
  rcases hact1 with ⟨j1, hj1L, hj1R, hfl1⟩; rcases hact2 with ⟨j2, hj2L, hj2R, hfl2⟩
  have hbc_eq : bColEmb h hm1 hn y q.castSucc = bColEmb h hm1 hn y p.succ := congrArg (bColEmb h hm1 hn y) (Fin.ext hqp)
  have hsq : etaTilde h hm1 y (bColEmb h hm1 hn y q.castSucc) = 1 := by
    rw [hbc_eq, hright p (by rw [← hbc_eq]; have := hst q; have := bColEmb_lt h hm1 hn y q.succ; omega), hsp]; ring
  have hmono1 := vvTilde_mono_neg_run hm1 hyh (le_of_lt hj1R) (bColEmb_lt h hm1 hn y p.succ) (fun j a b => (hconst p j (by omega) b).trans hsp)
  have hmono2 := vvTilde_mono_pos_run hm1 hyh (le_of_lt (hst q)) (bColEmb_lt h hm1 hn y q.succ) (fun j a b => (hconst q j a b).trans hsq)
  have hm2' := vvTilde_mono_pos_run hm1 hyh hj2L (by have := bColEmb_lt h hm1 hn y q.succ; omega) (fun j a b => (hconst q j a (by omega)).trans hsq)
  rcases zero_ext_hMin_disj hm hn hyh (bColEmb_lt h hm1 hn y p.succ)
      ⟨fun _ => (hconst p (bColEmb h hm1 hn y p.succ - 1) (by have := hst p; omega) (by have := hst p; omega)).trans hsp,
       fun hcn => by rw [hright p hcn, hsp]; ring⟩ hzero with ⟨hy0, hvt⟩ | ⟨hyl, hvb⟩
  · have := (hmono1.1 hy0).1; have h2a := (hmono2.1 hy0).1; rw [hbc_eq] at h2a; have h2b := (hm2'.1 hy0).1; rw [hbc_eq] at h2b
    have hvj1 := vvTilde_eq_one h hm1 (y - 1) j1 (by have := bColEmb_lt h hm1 hn y p.succ; omega) (by omega) (by omega)
    have hvqR := vvTilde_eq_one h hm1 (y - 1) (bColEmb h hm1 hn y q.succ) (bColEmb_lt h hm1 hn y q.succ) (by omega) (by omega)
    have hvj2 := vvTilde_eq_one h hm1 (y - 1) j2 (by have := bColEmb_lt h hm1 hn y q.succ; omega) (by omega) (by omega)
    have hno1 := (hmono1.1 hy0).2 (by omega); have hno2 := (hmono2.1 hy0).2 (by rw [hbc_eq]; omega)
    have hp1 : pTilde h hm1 owh.W (y - 1) j1 = 1 := by rcases hfl1.2.1 with _ | hfl' | hp' <;> [omega; exact absurd hfl' (hno1 j1 (le_refl _) hj1R); exact hp']
    have hp2 : pTilde h hm1 owh.W (y - 1) j2 = -1 := by rcases hfl2.2.1 with _ | hfl' | hp' <;> [omega; exact absurd hfl' (hno2 j2 hj2L hj2R); exact hp']
    have : sigTilde h hm1 owh.W (y - 1) j1 = 1 := by unfold pTilde at hp1; rw [hvj1] at hp1; omega
    have : sigTilde h hm1 owh.W (y - 1) j2 = -1 := by unfold pTilde at hp2; rw [hvj2] at hp2; omega
    have := cor3_sigTilde_mono owh (by omega) (show j1 ≤ j2 by omega) (by have := bColEmb_lt h hm1 hn y q.succ; omega)
      fun j ha hb => if hjp : j < bColEmb h hm1 hn y p.succ then hno1 j ha hjp else hno2 j (by omega) (by omega)
    omega
  · have := (hmono1.2 hyl).1; have h2a := (hmono2.2 hyl).1; rw [hbc_eq] at h2a; have h2b := (hm2'.2 hyl).1; rw [hbc_eq] at h2b
    have hvj1 := vvTilde_eq_neg_one h hm1 y j1 (by have := bColEmb_lt h hm1 hn y p.succ; omega) hyl (by omega)
    have hvqR := vvTilde_eq_neg_one h hm1 y (bColEmb h hm1 hn y q.succ) (bColEmb_lt h hm1 hn y q.succ) hyl (by omega)
    have hvj2 := vvTilde_eq_neg_one h hm1 y j2 (by have := bColEmb_lt h hm1 hn y q.succ; omega) hyl (by omega)
    have hno1 := (hmono1.2 hyl).2 (by omega); have hno2 := (hmono2.2 hyl).2 (by rw [hbc_eq]; omega)
    have hp1 : pTilde h hm1 owh.W y j1 = -1 := by rcases hfl1.2.2 with _ | hfl' | hp' <;> [omega; exact absurd hfl' (hno1 j1 (le_refl _) hj1R); exact hp']
    have hp2 : pTilde h hm1 owh.W y j2 = 1 := by rcases hfl2.2.2 with _ | hfl' | hp' <;> [omega; exact absurd hfl' (hno2 j2 hj2L hj2R); exact hp']
    have : sigTilde h hm1 owh.W y j1 = 1 := by unfold pTilde at hp1; rw [hvj1] at hp1; omega
    have : sigTilde h hm1 owh.W y j2 = -1 := by unfold pTilde at hp2; rw [hvj2] at hp2; omega
    have := cor3_sigTilde_mono owh hyl (show j1 ≤ j2 by omega) (by have := bColEmb_lt h hm1 hn y q.succ; omega)
      fun j ha hb => if hjp : j < bColEmb h hm1 hn y p.succ then hno1 j ha hjp else hno2 j (by omega) (by omega)
    omega

lemma lemma2_item3B_pos {h : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (owh : OptWalk h hm) {y : ℕ} (hyh : y < dualL h (by omega))
    (p q : Fin ((bCols h (by omega) y).card - 1)) (hpq : p.val + 2 ≤ q.val)
    (hy0 : 0 < y) (hyl : y + 1 < dualL h (by omega))
    (hvmid : vvTilde h (by omega) (y - 1) (bColEmb h (by omega) hn y p.succ) = 1)
    (hmid : ∀ r : Fin ((bCols h (by omega) y).card - 1), p.val < r.val → r.val < q.val →
      (∀ c, bColEmb h (by omega) hn y r.castSucc ≤ c → c ≤ bColEmb h (by omega) hn y r.succ →
        vvTilde h (by omega) (y - 1) c = vvTilde h (by omega) (y - 1) (bColEmb h (by omega) hn y r.castSucc) ∧
        vvTilde h (by omega) y c = vvTilde h (by omega) (y - 1) (bColEmb h (by omega) hn y r.castSucc)) ∧
      (∀ j, bColEmb h (by omega) hn y r.castSucc ≤ j → j < bColEmb h (by omega) hn y r.succ →
        ¬ flT h (by omega) (y - 1) j ∧ ¬ flT h (by omega) y j) ∧
      (∀ c, bColEmb h (by omega) hn y r.castSucc ≤ c → c ≤ bColEmb h (by omega) hn y r.succ →
        sigTilde h (by omega) owh.W (y - 1) c = sigTilde h (by omega) owh.W y c))
    (hact1 : ∃ j, bColEmb h (by omega) hn y p.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y p.succ ∧
      flipS h (by omega) owh.W (etaTilde h (by omega) y (bColEmb h (by omega) hn y p.castSucc)) y j)
    (hact2 : ∃ j, bColEmb h (by omega) hn y q.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y q.succ ∧
      flipS h (by omega) owh.W (etaTilde h (by omega) y (bColEmb h (by omega) hn y q.castSucc)) y j) : False := by
  have hm1 : 1 ≤ m := by omega
  rcases bColEmb_props h hm1 hn hyh with ⟨_, _, hst, hconst, _, _, hcover⟩
  rcases hact1 with ⟨j1, hj1L, hj1R, hfl1⟩; rcases hact2 with ⟨j2, hj2L, hj2R, hfl2⟩
  have hprop_mid : ∀ k (hk : p.val + 1 + k ≤ q.val),
      vvTilde h hm1 (y - 1) (bColEmb h hm1 hn y ⟨p.val + 1 + k, by omega⟩) = 1 ∧
      vvTilde h hm1 y (bColEmb h hm1 hn y ⟨p.val + 1 + k, by omega⟩) = 1 := fun k => by
    induction k with
    | zero =>
      intro _; let r0 : Fin ((bCols h hm1 y).card - 1) := ⟨p.val + 1, by omega⟩
      have h1 := (hmid r0 (by dsimp [r0]; omega) (by dsimp [r0]; omega)).1 (bColEmb h hm1 hn y r0.castSucc) (le_refl _) (le_of_lt (hst r0))
      rw [show bColEmb h hm1 hn y r0.castSucc = bColEmb h hm1 hn y p.succ from congrArg _ (Fin.ext rfl)] at h1
      rw [show bColEmb h hm1 hn y ⟨p.val + 1 + 0, by omega⟩ = bColEmb h hm1 hn y p.succ from congrArg _ (Fin.ext (by simp))]
      exact ⟨hvmid, h1.2.trans hvmid⟩
    | succ k ih =>
      intro hk; have hprev := ih (by omega); let r : Fin ((bCols h hm1 y).card - 1) := ⟨p.val + 1 + k, by omega⟩
      have h1 := (hmid r (by dsimp [r]; omega) (by dsimp [r]; omega)).1 (bColEmb h hm1 hn y r.succ) (le_of_lt (hst r)) (le_refl _)
      rw [show bColEmb h hm1 hn y r.succ = bColEmb h hm1 hn y ⟨p.val + 1 + (k + 1), by omega⟩ from congrArg _ (Fin.ext (by dsimp [r]; omega)),
          show bColEmb h hm1 hn y r.castSucc = bColEmb h hm1 hn y ⟨p.val + 1 + k, by omega⟩ from congrArg _ (Fin.ext rfl)] at h1
      rw [h1.1, h1.2, hprev.1]; exact ⟨rfl, rfl⟩
  have hmid_L := hprop_mid 0 (by omega); have hmid_R := hprop_mid (q.val - (p.val + 1)) (by omega)
  rw [show bColEmb h hm1 hn y ⟨p.val + 1 + 0, by omega⟩ = bColEmb h hm1 hn y p.succ from congrArg _ (Fin.ext (by simp))] at hmid_L
  rw [show bColEmb h hm1 hn y ⟨p.val + 1 + (q.val - (p.val + 1)), by omega⟩ = bColEmb h hm1 hn y q.castSucc from congrArg _ (Fin.ext (by simp; omega))] at hmid_R
  have hsig_eq_L : sigTilde h hm1 owh.W (y - 1) (bColEmb h hm1 hn y p.succ) = sigTilde h hm1 owh.W y (bColEmb h hm1 hn y p.succ) := by
    let r0 : Fin ((bCols h hm1 y).card - 1) := ⟨p.val + 1, by omega⟩
    have h1 := (hmid r0 (by dsimp [r0]; omega) (by dsimp [r0]; omega)).2.2 (bColEmb h hm1 hn y r0.castSucc) (le_refl _) (le_of_lt (hst r0))
    rwa [show bColEmb h hm1 hn y r0.castSucc = bColEmb h hm1 hn y p.succ from congrArg _ (Fin.ext rfl)] at h1
  have hno_mid : ∀ j, bColEmb h hm1 hn y p.succ ≤ j → j < bColEmb h hm1 hn y q.castSucc → ¬ flT h hm1 (y - 1) j ∧ ¬ flT h hm1 y j := fun j hj1 hj2 => by
    rcases hcover j (by have := bColEmb_lt h hm1 hn y q.castSucc; omega) with ⟨r, hrL, hrR⟩
    have hr1 : p.val < r.val := by
      by_contra hle; push Not at hle
      have := (bColEmb h hm1 hn y).monotone (show r.succ ≤ p.succ by change r.val + 1 ≤ p.val + 1; omega); omega
    have hr2 : r.val < q.val := (bColEmb h hm1 hn y).lt_iff_lt.mp (by omega : bColEmb h hm1 hn y r.castSucc < bColEmb h hm1 hn y q.castSucc)
    exact (hmid r hr1 hr2).2.1 j hrL hrR
  have hsig_L_pos : sigTilde h hm1 owh.W (y - 1) (bColEmb h hm1 hn y p.succ) = 1 ∧ sigTilde h hm1 owh.W y (bColEmb h hm1 hn y p.succ) = 1 := by
    rcases etaTilde_pm h hm1 hyh (j := bColEmb h hm1 hn y p.castSucc) (by have := hst p; have := bColEmb_lt h hm1 hn y p.succ; omega) with hsp | hsp
    · have hmono := vvTilde_mono_pos_run hm1 hyh (le_of_lt hj1R) (bColEmb_lt h hm1 hn y p.succ) (fun j a b => (hconst p j (by omega) b).trans hsp)
      have := (hmono.2 hyl).1
      have hvj1 := vvTilde_eq_one h hm1 y j1 (by have := bColEmb_lt h hm1 hn y p.succ; omega) hyl (by omega)
      have hno1 := (hmono.2 hyl).2 (by omega)
      have hp1 : pTilde h hm1 owh.W y j1 = 1 := by rw [hsp] at hfl1; rcases hfl1.2.2 with _ | hfl' | hp' <;> [omega; exact absurd hfl' (hno1 j1 (le_refl _) hj1R); exact hp']
      have : sigTilde h hm1 owh.W y j1 = 1 := by unfold pTilde at hp1; rw [hvj1] at hp1; omega
      have := cor3_sigTilde_mono owh hyl (le_of_lt hj1R) (by have := bColEmb_lt h hm1 hn y p.succ; omega) hno1
      have hsy := sigTilde_eq_one (by omega) owh y (bColEmb h hm1 hn y p.succ) hyl (bColEmb_lt h hm1 hn y p.succ) (by omega)
      exact ⟨by rw [hsig_eq_L, hsy], hsy⟩
    · have hmono := vvTilde_mono_neg_run hm1 hyh (le_of_lt hj1R) (bColEmb_lt h hm1 hn y p.succ) (fun j a b => (hconst p j (by omega) b).trans hsp)
      have := (hmono.1 hy0).1
      have hvj1 := vvTilde_eq_one h hm1 (y - 1) j1 (by have := bColEmb_lt h hm1 hn y p.succ; omega) (by omega) (by omega)
      have hno1 := (hmono.1 hy0).2 (by omega)
      have hp1 : pTilde h hm1 owh.W (y - 1) j1 = 1 := by rw [hsp] at hfl1; rcases hfl1.2.1 with _ | hfl' | hp' <;> [omega; exact absurd hfl' (hno1 j1 (le_refl _) hj1R); exact hp']
      have : sigTilde h hm1 owh.W (y - 1) j1 = 1 := by unfold pTilde at hp1; rw [hvj1] at hp1; omega
      have := cor3_sigTilde_mono owh (by omega) (le_of_lt hj1R) (by have := bColEmb_lt h hm1 hn y p.succ; omega) hno1
      have hst1 := sigTilde_eq_one (by omega) owh (y - 1) (bColEmb h hm1 hn y p.succ) (by omega) (bColEmb_lt h hm1 hn y p.succ) (by omega)
      exact ⟨hst1, by rw [← hsig_eq_L, hst1]⟩
  have hbc_LR : bColEmb h hm1 hn y p.succ ≤ bColEmb h hm1 hn y q.castSucc :=
    (bColEmb h hm1 hn y).monotone (show p.succ ≤ q.castSucc by change p.val + 1 ≤ q.val; omega)
  have hsig_R_pos : sigTilde h hm1 owh.W (y - 1) (bColEmb h hm1 hn y q.castSucc) = 1 ∧ sigTilde h hm1 owh.W y (bColEmb h hm1 hn y q.castSucc) = 1 := by
    have := cor3_sigTilde_mono owh (by omega) hbc_LR (by have := bColEmb_lt h hm1 hn y q.castSucc; omega) (fun j a b => (hno_mid j a b).1)
    have := cor3_sigTilde_mono owh hyl hbc_LR (by have := bColEmb_lt h hm1 hn y q.castSucc; omega) (fun j a b => (hno_mid j a b).2)
    exact ⟨sigTilde_eq_one (by omega) owh (y - 1) (bColEmb h hm1 hn y q.castSucc) (by omega) (bColEmb_lt h hm1 hn y q.castSucc) (by omega),
           sigTilde_eq_one (by omega) owh y (bColEmb h hm1 hn y q.castSucc) hyl (bColEmb_lt h hm1 hn y q.castSucc) (by omega)⟩
  rcases etaTilde_pm h hm1 hyh (j := bColEmb h hm1 hn y q.castSucc) (by have := hst q; have := bColEmb_lt h hm1 hn y q.succ; omega) with hsq | hsq
  · have hmono := vvTilde_mono_pos_run hm1 hyh (le_of_lt (hst q)) (bColEmb_lt h hm1 hn y q.succ) (fun j a b => (hconst q j a b).trans hsq)
    have hm2' := vvTilde_mono_pos_run hm1 hyh hj2L (by have := bColEmb_lt h hm1 hn y q.succ; omega) (fun j a b => (hconst q j a (by omega)).trans hsq)
    have := (hmono.1 hy0).1; have := (hm2'.1 hy0).1
    have hvR := vvTilde_eq_one h hm1 (y - 1) (bColEmb h hm1 hn y q.succ) (bColEmb_lt h hm1 hn y q.succ) (by omega) (by omega)
    have hvj2 := vvTilde_eq_one h hm1 (y - 1) j2 (by have := bColEmb_lt h hm1 hn y q.succ; omega) (by omega) (by omega)
    have hnoq := (hmono.1 hy0).2 (by omega)
    have hp2 : pTilde h hm1 owh.W (y - 1) j2 = -1 := by rw [hsq] at hfl2; rcases hfl2.2.1 with _ | hfl' | hp' <;> [omega; exact absurd hfl' (hnoq j2 hj2L hj2R); exact hp']
    have : sigTilde h hm1 owh.W (y - 1) j2 = -1 := by unfold pTilde at hp2; rw [hvj2] at hp2; omega
    have := cor3_sigTilde_mono owh (by omega) hj2L (by have := bColEmb_lt h hm1 hn y q.succ; omega) (fun j a b => hnoq j a (by omega)); omega
  · have hmono := vvTilde_mono_neg_run hm1 hyh (le_of_lt (hst q)) (bColEmb_lt h hm1 hn y q.succ) (fun j a b => (hconst q j a b).trans hsq)
    have hm2' := vvTilde_mono_neg_run hm1 hyh hj2L (by have := bColEmb_lt h hm1 hn y q.succ; omega) (fun j a b => (hconst q j a (by omega)).trans hsq)
    have := (hmono.2 hyl).1; have := (hm2'.2 hyl).1
    have hvR := vvTilde_eq_one h hm1 y (bColEmb h hm1 hn y q.succ) (bColEmb_lt h hm1 hn y q.succ) hyl (by omega)
    have hvj2 := vvTilde_eq_one h hm1 y j2 (by have := bColEmb_lt h hm1 hn y q.succ; omega) hyl (by omega)
    have hnoq := (hmono.2 hyl).2 (by omega)
    have hp2 : pTilde h hm1 owh.W y j2 = -1 := by rw [hsq] at hfl2; rcases hfl2.2.2 with _ | hfl' | hp' <;> [omega; exact absurd hfl' (hnoq j2 hj2L hj2R); exact hp']
    have : sigTilde h hm1 owh.W y j2 = -1 := by unfold pTilde at hp2; rw [hvj2] at hp2; omega
    have := cor3_sigTilde_mono owh hyl hj2L (by have := bColEmb_lt h hm1 hn y q.succ; omega) (fun j a b => hnoq j a (by omega)); omega

lemma zeroAtBCol_neg {h : HGrid m n} (hm : 1 ≤ m) (hn : 2 ≤ n) {y : ℕ} (hyh : y < dualL h hm)
    (t : Fin (((bCols h.neg hm y).card - 1) + 1))
    (hz : zeroAtBCol h hm hn y ⟨t.val, by rw [← bCols_neg h hm hyh]; exact t.isLt⟩) :
    zeroAtBCol h.neg hm hn y t := fun i hi hY hext => by
  rw [h.neg_isExt] at hext; rw [dualY_neg] at hY; have htv := bColEmb_neg h hm hn hyh t
  exact hz i hi (by convert hY using 2; exact Prod.ext rfl (Fin.ext htv.symm))
    (by convert hext using 1; exact Prod.ext rfl (Fin.ext htv.symm))

lemma etaTilde_bColEmb_neg {h : HGrid m n} (hm : 1 ≤ m) (hn : 2 ≤ n) {y : ℕ} (hyh : y < dualL h hm)
    (r : Fin ((bCols h hm y).card - 1)) :
    etaTilde h.neg hm y (bColEmb h.neg hm hn y (⟨r.val, by rw [bCols_neg h hm hyh]; exact r.isLt⟩ : Fin _).castSucc) =
      -etaTilde h hm y (bColEmb h hm hn y r.castSucc) := by
  have hst := (bColEmb_props h hm hn hyh).2.2.1 r
  let r' : Fin ((bCols h.neg hm y).card - 1) := ⟨r.val, by rw [bCols_neg h hm hyh]; exact r.isLt⟩
  rw [bColEmb_neg h hm hn hyh r'.castSucc, show (⟨r'.castSucc.val, _⟩ : Fin _) = r.castSucc from Fin.ext rfl]
  exact etaTilde_neg h hm hyh (by have := bColEmb_lt h hm hn y r.succ; omega)

lemma actRun_neg {h : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n) (owh : OptWalk h hm) {y : ℕ} (hyh : y < dualL h (by omega))
    (r : Fin ((bCols h (by omega) y).card - 1)) (s : ℤ)
    (hact : ∃ j, bColEmb h (by omega) hn y r.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y r.succ ∧ flipS h (by omega) owh.W s y j) :
    let r' : Fin ((bCols h.neg (by omega) y).card - 1) := ⟨r.val, by rw [bCols_neg h (by omega) hyh]; exact r.isLt⟩
    ∃ j, bColEmb h.neg (by omega) hn y r'.castSucc ≤ j ∧ j < bColEmb h.neg (by omega) hn y r'.succ ∧ flipS h.neg (by omega) owh.neg.W (-s) y j := by
  have hm1 : 1 ≤ m := by omega
  rcases hact with ⟨j, hjL, hjR, hfl⟩
  exact ⟨j, by rw [bColEmb_neg h hm1 hn hyh]; exact hjL, by rw [bColEmb_neg h hm1 hn hyh]; exact hjR,
    by simpa [OptWalk.neg] using (flipS_neg h hm1 owh.W hyh (j := j) (by have := bColEmb_lt h hm1 hn y r.succ; omega)).mpr hfl⟩

lemma lemma2_core_between {h : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (owh : OptWalk h hm) {y : ℕ} (hyh : y < dualL h (by omega))
    (p q : Fin ((bCols h (by omega) y).card - 1)) (hpq : p.val < q.val)
    (hactp : ∃ j, bColEmb h (by omega) hn y p.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y p.succ ∧
      flipS h (by omega) owh.W (etaTilde h (by omega) y (bColEmb h (by omega) hn y p.castSucc)) y j)
    (hactq : ∃ j, bColEmb h (by omega) hn y q.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y q.succ ∧
      flipS h (by omega) owh.W (etaTilde h (by omega) y (bColEmb h (by omega) hn y q.castSucc)) y j)
    (hzero : ∀ t : Fin (((bCols h (by omega) y).card - 1) + 1), p.val < t.val → t.val ≤ q.val → zeroAtBCol h (by omega) hn y t) :
    False := by
  have hm1 : 1 ≤ m := by omega
  rcases bColEmb_props h hm1 hn hyh with ⟨_, _, hst, hconst, hleft, hright, _⟩
  have hbc_neg_eq : bCols h.neg hm1 y = bCols h hm1 y := bCols_neg h hm1 hyh
  have hyh' : y < dualL h.neg hm1 := by rw [dualL_neg]; exact hyh
  let castRun (r : Fin ((bCols h hm1 y).card - 1)) : Fin ((bCols h.neg hm1 y).card - 1) := ⟨r.val, by rw [hbc_neg_eq]; exact r.isLt⟩
  rcases hactp with ⟨j1, hj1L, hj1R, hfl1⟩; rcases hactq with ⟨j2, hj2L, hj2R, hfl2⟩
  by_cases hadj : q.val = p.val + 1
  · have hbc_eq : bColEmb h hm1 hn y q.castSucc = bColEmb h hm1 hn y p.succ := congrArg (bColEmb h hm1 hn y) (Fin.ext hadj)
    have hsq_opp : etaTilde h hm1 y (bColEmb h hm1 hn y q.castSucc) = -etaTilde h hm1 y (bColEmb h hm1 hn y p.castSucc) := by
      rw [hbc_eq]; exact hright p (by rw [← hbc_eq]; have := hst q; have := bColEmb_lt h hm1 hn y q.succ; omega)
    rcases etaTilde_pm h hm1 hyh (j := bColEmb h hm1 hn y p.castSucc) (by have := hst p; have := bColEmb_lt h hm1 hn y p.succ; omega) with hsp | hsp
    · have hsq : etaTilde h hm1 y (bColEmb h hm1 hn y q.castSucc) = -1 := by rw [hsq_opp, hsp]
      have hactq' := actRun_neg hm hn owh hyh q (-1) ⟨j2, hj2L, hj2R, by rwa [hsq] at hfl2⟩
      rw [neg_neg] at hactq'
      exact lemma2_item3A_neg hm hn owh.neg hyh' (castRun p) (castRun q) hadj (by rw [etaTilde_bColEmb_neg hm1 hn hyh p, hsp])
        (actRun_neg hm hn owh hyh p 1 ⟨j1, hj1L, hj1R, by rwa [hsp] at hfl1⟩) hactq'
        (zeroAtBCol_neg hm1 hn hyh (castRun p).succ (hzero p.succ (by change p.val < p.val + 1; omega) (by change p.val + 1 ≤ q.val; omega)))
    · have hsq : etaTilde h hm1 y (bColEmb h hm1 hn y q.castSucc) = 1 := by rw [hsq_opp, hsp]; ring
      exact lemma2_item3A_neg hm hn owh hyh p q hadj hsp ⟨j1, hj1L, hj1R, by rwa [hsp] at hfl1⟩ ⟨j2, hj2L, hj2R, by rwa [hsq] at hfl2⟩
        (hzero p.succ (by change p.val < p.val + 1; omega) (by change p.val + 1 ≤ q.val; omega))
  · have hpq2 : p.val + 2 ≤ q.val := by omega
    let r0 : Fin ((bCols h hm1 y).card - 1) := ⟨p.val + 1, by omega⟩
    have hr0A := lemmaA_on_bColRun hm hn owh hyh r0
      (hzero r0.castSucc (by change p.val < p.val + 1; omega) (by change p.val + 1 ≤ q.val; omega))
      (hzero r0.succ (by change p.val < p.val + 1 + 1; omega) (by change p.val + 1 + 1 ≤ q.val; omega))
    have hmid_all : ∀ r : Fin ((bCols h hm1 y).card - 1), p.val < r.val → r.val < q.val →
        (∀ c, bColEmb h hm1 hn y r.castSucc ≤ c → c ≤ bColEmb h hm1 hn y r.succ →
          vvTilde h hm1 (y - 1) c = vvTilde h hm1 (y - 1) (bColEmb h hm1 hn y r.castSucc) ∧ vvTilde h hm1 y c = vvTilde h hm1 (y - 1) (bColEmb h hm1 hn y r.castSucc)) ∧
        (∀ j, bColEmb h hm1 hn y r.castSucc ≤ j → j < bColEmb h hm1 hn y r.succ → ¬ flT h hm1 (y - 1) j ∧ ¬ flT h hm1 y j) ∧
        (∀ c, bColEmb h hm1 hn y r.castSucc ≤ c → c ≤ bColEmb h hm1 hn y r.succ → sigTilde h hm1 owh.W (y - 1) c = sigTilde h hm1 owh.W y c) := fun r hr1 hr2 =>
      (lemmaA_on_bColRun hm hn owh hyh r (hzero r.castSucc (by change p.val < r.val; omega) (by change r.val ≤ q.val; omega))
        (hzero r.succ (by change p.val < r.val + 1; omega) (by change r.val + 1 ≤ q.val; omega))).2
    rcases vvTilde_pm h hm1 (bColEmb_lt h hm1 hn y p.succ) (by omega : y - 1 + 1 < dualL h hm1) with hvm | hvm
    · exact lemma2_item3B_pos hm hn owh hyh p q hpq2 hr0A.1.1 hr0A.1.2 hvm hmid_all ⟨j1, hj1L, hj1R, hfl1⟩ ⟨j2, hj2L, hj2R, hfl2⟩
    · have hactp_neg : ∃ j, bColEmb h.neg hm1 hn y (castRun p).castSucc ≤ j ∧ j < bColEmb h.neg hm1 hn y (castRun p).succ ∧
          flipS h.neg hm1 owh.neg.W (etaTilde h.neg hm1 y (bColEmb h.neg hm1 hn y (castRun p).castSucc)) y j := by
        rw [etaTilde_bColEmb_neg hm1 hn hyh p]; exact actRun_neg hm hn owh hyh p (etaTilde h hm1 y (bColEmb h hm1 hn y p.castSucc)) ⟨j1, hj1L, hj1R, hfl1⟩
      have hactq_neg : ∃ j, bColEmb h.neg hm1 hn y (castRun q).castSucc ≤ j ∧ j < bColEmb h.neg hm1 hn y (castRun q).succ ∧
          flipS h.neg hm1 owh.neg.W (etaTilde h.neg hm1 y (bColEmb h.neg hm1 hn y (castRun q).castSucc)) y j := by
        rw [etaTilde_bColEmb_neg hm1 hn hyh q]; exact actRun_neg hm hn owh hyh q (etaTilde h hm1 y (bColEmb h hm1 hn y q.castSucc)) ⟨j2, hj2L, hj2R, hfl2⟩
      have hvm_neg : vvTilde h.neg hm1 (y - 1) (bColEmb h.neg hm1 hn y (castRun p).succ) = 1 := by
        rw [bColEmb_neg h hm1 hn hyh (castRun p).succ, show (⟨(castRun p).succ.val, _⟩ : Fin _) = p.succ from Fin.ext rfl,
            vvTilde_neg h hm1 (bColEmb_lt h hm1 hn y p.succ) (by omega), hvm]; ring
      refine lemma2_item3B_pos hm hn owh.neg hyh' (castRun p) (castRun q) hpq2 hr0A.1.1 (by rw [dualL_neg]; exact hr0A.1.2) hvm_neg ?_ hactp_neg hactq_neg
      intro r hr1 hr2; let r' : Fin ((bCols h hm1 y).card - 1) := ⟨r.val, by rw [← hbc_neg_eq]; exact r.isLt⟩
      have hA := hmid_all r' hr1 hr2
      have hrc : bColEmb h.neg hm1 hn y r.castSucc = bColEmb h hm1 hn y r'.castSucc := by rw [bColEmb_neg h hm1 hn hyh r.castSucc]; rfl
      have hrs : bColEmb h.neg hm1 hn y r.succ = bColEmb h hm1 hn y r'.succ := by rw [bColEmb_neg h hm1 hn hyh r.succ]; rfl
      refine ⟨fun c hc1 hc2 => ?_, fun j hj1 hj2 => by rw [hrc] at hj1; rw [hrs] at hj2; rw [flT_neg, flT_neg]; exact hA.2.1 j hj1 hj2,
        fun c hc1 hc2 => by rw [hrc] at hc1; rw [hrs] at hc2; simpa [OptWalk.neg, sigTilde_neg] using hA.2.2 c hc1 hc2⟩
      rw [hrc] at hc1 ⊢; rw [hrs] at hc2; have hv := hA.1 c hc1 hc2
      rw [vvTilde_neg h hm1 (by have := bColEmb_lt h hm1 hn y r'.succ; omega) (by omega),
          vvTilde_neg h hm1 (bColEmb_lt h hm1 hn y r'.castSucc) (by omega),
          vvTilde_neg h hm1 (by have := bColEmb_lt h hm1 hn y r'.succ; omega) hr0A.1.2]
      exact ⟨by rw [hv.1], by rw [hv.2]⟩

lemma lemma2_core_item0 {h : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (owh : OptWalk h hm) {y : ℕ} (hyh : y < dualL h (by omega)) :
    ∃ t : Fin (((bCols h (by omega) y).card - 1) + 1), ¬ zeroAtBCol h (by omega) hn y t := by
  have hm1 : 1 ≤ m := by omega
  rcases bColEmb_props h hm1 hn hyh with ⟨_, _, _, _, _, _, hcover⟩
  have hK1 : 1 ≤ (bCols h hm1 y).card - 1 := by have := bCols_card_ge_two h hm1 hn y; omega
  by_contra hall; push Not at hall
  have h0A := lemmaA_on_bColRun hm hn owh hyh ⟨0, by omega⟩ (hall _) (hall _)
  rcases exists_flT (by omega) owh h0A.1.2 with ⟨j, hjn, hfl⟩; rcases hcover j hjn with ⟨r, hrL, hrR⟩
  exact ((lemmaA_on_bColRun hm hn owh hyh r (hall _) (hall _)).2.2.1 j hrL hrR).2 hfl

lemma lemma2_core_ends {h : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (owh : OptWalk h hm) {y : ℕ} (hyh : y < dualL h (by omega)) :
    (∀ p : Fin ((bCols h (by omega) y).card - 1),
      (∃ j, bColEmb h (by omega) hn y p.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y p.succ ∧
        flipS h (by omega) owh.W (etaTilde h (by omega) y (bColEmb h (by omega) hn y p.castSucc)) y j) →
      (∀ t : Fin (((bCols h (by omega) y).card - 1) + 1), t.val ≤ p.val → zeroAtBCol h (by omega) hn y t) → False) ∧
    (∀ q : Fin ((bCols h (by omega) y).card - 1),
      (∃ j, bColEmb h (by omega) hn y q.castSucc ≤ j ∧ j < bColEmb h (by omega) hn y q.succ ∧
        flipS h (by omega) owh.W (etaTilde h (by omega) y (bColEmb h (by omega) hn y q.castSucc)) y j) →
      (∀ t : Fin (((bCols h (by omega) y).card - 1) + 1), q.val < t.val → zeroAtBCol h (by omega) hn y t) → False) := by
  have hm1 : 1 ≤ m := by omega
  rcases bColEmb_props h hm1 hn hyh with ⟨_, _, hst, _, _, _, _⟩
  have hbc_neg_eq : bCols h.neg hm1 y = bCols h hm1 y := bCols_neg h hm1 hyh
  have hyh' : y < dualL h.neg hm1 := by rw [dualL_neg]; exact hyh
  let castRun (p : Fin ((bCols h hm1 y).card - 1)) : Fin ((bCols h.neg hm1 y).card - 1) := ⟨p.val, by rw [hbc_neg_eq]; exact p.isLt⟩
  constructor
  · intro p ⟨j1, hj1L, hj1R, hfl1⟩ hzero
    rcases etaTilde_pm h hm1 hyh (j := bColEmb h hm1 hn y p.castSucc) (by have := hst p; have := bColEmb_lt h hm1 hn y p.succ; omega) with hsp | hsp
    · have hz' : ∀ t : Fin (((bCols h.neg hm1 y).card - 1) + 1), t.val ≤ (castRun p).val → zeroAtBCol h.neg hm1 hn y t := fun t ht => by
        have ht_lt : t.val < (bCols h hm1 y).card - 1 + 1 := by rw [← hbc_neg_eq]; exact t.isLt
        exact zeroAtBCol_neg hm1 hn hyh t (hzero ⟨t.val, ht_lt⟩ ht)
      exact lemma2_item1_neg hm hn owh.neg hyh' (castRun p) (by rw [etaTilde_bColEmb_neg hm1 hn hyh p, hsp])
        (actRun_neg hm hn owh hyh p 1 ⟨j1, hj1L, hj1R, by rwa [hsp] at hfl1⟩) hz'
    · exact lemma2_item1_neg hm hn owh hyh p hsp ⟨j1, hj1L, hj1R, by rwa [hsp] at hfl1⟩ hzero
  · intro q ⟨j2, hj2L, hj2R, hfl2⟩ hzero
    rcases etaTilde_pm h hm1 hyh (j := bColEmb h hm1 hn y q.castSucc) (by have := hst q; have := bColEmb_lt h hm1 hn y q.succ; omega) with hsq | hsq
    · have hz' : ∀ t : Fin (((bCols h.neg hm1 y).card - 1) + 1), (castRun q).val < t.val → zeroAtBCol h.neg hm1 hn y t := fun t ht => by
        have ht_lt : t.val < (bCols h hm1 y).card - 1 + 1 := by rw [← hbc_neg_eq]; exact t.isLt
        exact zeroAtBCol_neg hm1 hn hyh t (hzero ⟨t.val, ht_lt⟩ ht)
      exact lemma2_item2_neg hm hn owh.neg hyh' (castRun q) (by rw [etaTilde_bColEmb_neg hm1 hn hyh q, hsq])
        (actRun_neg hm hn owh hyh q 1 ⟨j2, hj2L, hj2R, by rwa [hsq] at hfl2⟩) hz'
    · exact lemma2_item2_neg hm hn owh hyh q hsq ⟨j2, hj2L, hj2R, by rwa [hsq] at hfl2⟩ hzero

lemma lemma2_level_bound {g : HGrid m n} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (ow : OptWalk g hm) {y : ℕ} (hy : y < dualL g (by omega)) :
    1 + (runAct g (by omega) ow.W y (-1)).card + (runAct g (by omega) ow.W y 1).card ≤
      (univ.filter fun u : Fin m × Fin n => g.isExt u ∧ dualY g (by omega) (u.1, ⟨u.2.val, by omega⟩) = y).card := by
  have hm1 : 1 ≤ m := by omega
  have hI0 := lemma2_core_item0 hm hn ow hy
  rcases lemma2_core_ends hm hn ow hy with ⟨hI1, hI2⟩
  have hI3 := fun p q hpq hp hq hz => lemma2_core_between hm hn ow hy p q hpq hp hq hz
  let K := (bCols g hm1 y).card - 1; have hK1 : 1 ≤ K := by have := bCols_card_ge_two g hm1 hn y; omega
  let bc := bColEmb g hm1 hn y
  let actSet : Finset (Fin K) := univ.filter fun t => ∃ j, bc t.castSucc ≤ j ∧ j < bc t.succ ∧ flipS g hm1 ow.W (etaTilde g hm1 y (bc t.castSucc)) y j
  have hact_ge : (runAct g hm1 ow.W y (-1)).card + (runAct g hm1 ow.W y 1).card ≤ actSet.card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun a h1 h2 => by have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.2.1; omega)]
    refine le_trans (card_le_card (t := actSet.image (fun t : Fin K => bc t.castSucc)) fun a ha => ?_) card_image_le
    have ha' : a < n - 1 ∧ (a = 0 ∨ etaTilde g hm1 y (a - 1) ≠ etaTilde g hm1 y a) ∧
        ∃ j, a ≤ j ∧ j + 1 < n ∧ (∀ k, a ≤ k → k ≤ j → etaTilde g hm1 y k = etaTilde g hm1 y a) ∧ flipS g hm1 ow.W (etaTilde g hm1 y a) y j := by
      rcases mem_union.mp ha with h1 | h1 <;>
      · rcases mem_filter.mp h1 with ⟨hlt, hst, hs, j, hj1, hj2, hconst, hfl⟩
        exact ⟨mem_range.mp hlt, hst, j, hj1, hj2, fun k a1 a2 => (hconst k a1 a2).trans hs.symm, hs.symm ▸ hfl⟩
    have hrange : Set.range bc = (bCols g hm1 y : Set ℕ) := range_orderEmbOfFin _ _
    have ha_mem : a ∈ bCols g hm1 y := mem_filter.mpr ⟨mem_range.mpr (by omega), ha'.2.1.elim Or.inl (Or.inr ∘ Or.inr)⟩
    have ha_rg : a ∈ Set.range bc := by rw [hrange]; exact ha_mem
    rcases ha_rg with ⟨r, hr⟩
    have hr_lt : r.val < K := by
      by_contra hge
      have hn1_rg : n - 1 ∈ Set.range bc := by rw [hrange]; exact mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr (Or.inl rfl)⟩
      rcases hn1_rg with ⟨rN, hrN⟩
      have hle := bc.monotone (show rN ≤ Fin.last K from Fin.le_last rN)
      rw [hrN, ← show r = Fin.last K from Fin.ext (by simp only [Fin.val_last]; omega), hr] at hle; omega
    let t : Fin K := ⟨r.val, hr_lt⟩; have hbt : bc t.castSucc = a := hr
    rcases ha'.2.2 with ⟨j, hj1, hj2, hconst, hfl⟩
    refine mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, j, hbt.symm ▸ hj1, ?_, hbt.symm ▸ hfl⟩, hbt⟩
    by_contra hge; push Not at hge
    have hstep : bc t.castSucc < bc t.succ := bc.strictMono (show t.castSucc < t.succ by change t.val < t.val + 1; omega)
    have hne : etaTilde g hm1 y (bc t.succ - 1) ≠ etaTilde g hm1 y (bc t.succ) := by
      dsimp only [bc] at hstep hge ⊢
      rcases (mem_filter.mp (bColEmb_mem g hm1 hn y t.succ)).2 with h | h | h <;> [omega; omega; exact h]
    exact hne ((hconst (bc t.succ - 1) (by omega) (by omega)).trans (hconst (bc t.succ) (by omega) hge).symm)
  let nzCols : Finset (Fin (K + 1)) := univ.filter fun t =>
    ∃ (i : ℕ) (hi : i < m), dualY g hm1 (⟨i, hi⟩, ⟨bc t, bColEmb_lt_succ g hm1 hn y t⟩) = y ∧ g.isExt (⟨i, hi⟩, ⟨bc t, bColEmb_lt g hm1 hn y t⟩)
  have hnz_le : nzCols.card ≤ (univ.filter fun u : Fin m × Fin n => g.isExt u ∧ dualY g hm1 (u.1, ⟨u.2.val, by omega⟩) = y).card := by
    let pick (t : Fin (K + 1)) : Fin m × Fin n :=
      if ht : t ∈ nzCols then let h := (mem_filter.mp ht).2; (⟨h.choose, h.choose_spec.choose⟩, ⟨bc t, bColEmb_lt g hm1 hn y t⟩) else (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [← card_image_of_injOn (s := nzCols) (f := pick) fun t1 ht1 t2 ht2 heq => by
      rw [mem_coe] at ht1 ht2; have hcol := congrArg (fun u : Fin m × Fin n => u.2.val) heq
      dsimp only [pick] at hcol; rw [dif_pos ht1, dif_pos ht2] at hcol; exact bc.injective hcol]
    refine card_le_card fun u hu => by
      rcases mem_image.mp hu with ⟨t, ht, rfl⟩; simp only [pick, ht, ↓reduceDIte, mem_filter, mem_univ, true_and]
      have hsp := ((mem_filter.mp ht).2).choose_spec.choose_spec; exact ⟨hsp.2, hsp.1⟩
  have hact_le_nz : 1 + actSet.card ≤ nzCols.card := by
    by_cases hA0 : actSet.card = 0
    · rw [hA0, add_zero]; rcases hI0 with ⟨t, ht⟩; unfold zeroAtBCol at ht; push Not at ht
      exact card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
    · let A := actSet.card; let ps : Fin A ↪o Fin K := actSet.orderEmbOfFin rfl; have hA1 : 1 ≤ A := by omega
      let ivl (k : Fin (A + 1)) : Finset (Fin (K + 1)) :=
        if hk0 : k.val = 0 then univ.filter fun t => t.val ≤ (ps ⟨0, by omega⟩).val
        else if hkl : k.val = A then univ.filter fun t => (ps ⟨A - 1, by omega⟩).val < t.val
        else univ.filter fun t => (ps ⟨k.val - 1, by omega⟩).val < t.val ∧ t.val ≤ (ps ⟨k.val, by omega⟩).val
      have hivl_ne : ∀ k : Fin (A + 1), (ivl k ∩ nzCols).Nonempty := fun k => by
        by_contra hem
        by_cases hk0 : k.val = 0
        · exact hI1 (ps ⟨0, by omega⟩) (mem_filter.mp (actSet.orderEmbOfFin_mem rfl _)).2 fun t ht i hi hY hext =>
            hem ⟨t, mem_inter.mpr ⟨by simp only [ivl, hk0, ↓reduceDIte, mem_filter, mem_univ, true_and]; exact ht, mem_filter.mpr ⟨mem_univ _, i, hi, hY, hext⟩⟩⟩
        · by_cases hkl : k.val = A
          · exact hI2 (ps ⟨A - 1, by omega⟩) (mem_filter.mp (actSet.orderEmbOfFin_mem rfl _)).2 fun t ht i hi hY hext =>
              hem ⟨t, mem_inter.mpr ⟨by dsimp only [ivl]; rw [dif_neg hk0, dif_pos hkl]; exact mem_filter.mpr ⟨mem_univ _, ht⟩, mem_filter.mpr ⟨mem_univ _, i, hi, hY, hext⟩⟩⟩
          · exact hI3 (ps ⟨k.val - 1, by omega⟩) (ps ⟨k.val, by omega⟩)
              (ps.strictMono (show (⟨k.val - 1, by omega⟩ : Fin A) < ⟨k.val, by omega⟩ by change k.val - 1 < k.val; omega))
              (mem_filter.mp (actSet.orderEmbOfFin_mem rfl _)).2 (mem_filter.mp (actSet.orderEmbOfFin_mem rfl _)).2 fun t ht1 ht2 i hi hY hext =>
                hem ⟨t, mem_inter.mpr ⟨by dsimp only [ivl]; rw [dif_neg hk0, dif_neg hkl]; exact mem_filter.mpr ⟨mem_univ _, ht1, ht2⟩, mem_filter.mpr ⟨mem_univ _, i, hi, hY, hext⟩⟩⟩
      have hivl_disj : ∀ k1 k2 : Fin (A + 1), k1 ≠ k2 → Disjoint (ivl k1) (ivl k2) := by
        suffices hlt : ∀ k1 k2 : Fin (A + 1), k1.val < k2.val → Disjoint (ivl k1) (ivl k2) from
          fun k1 k2 hne => (lt_or_gt_of_ne (fun h => hne (Fin.ext h))).elim (hlt k1 k2) (fun h => (hlt k2 k1 h).symm)
        intro k1 k2 h12; refine disjoint_left.mpr fun t ht1 ht2 => ?_
        have hup1 : t.val ≤ (ps ⟨k1.val, by omega⟩).val := by
          dsimp only [ivl] at ht1; by_cases h0 : k1.val = 0
          · rw [dif_pos h0] at ht1; rw [show (⟨k1.val, by omega⟩ : Fin A) = ⟨0, by omega⟩ from Fin.ext h0]; exact (mem_filter.mp ht1).2
          · rw [dif_neg h0, dif_neg (by omega)] at ht1; exact (mem_filter.mp ht1).2.2
        have hlo2 : (ps ⟨k2.val - 1, by omega⟩).val < t.val := by
          dsimp only [ivl] at ht2; rw [dif_neg (by omega)] at ht2; by_cases hl : k2.val = A
          · rw [dif_pos hl] at ht2; rw [show (⟨k2.val - 1, by omega⟩ : Fin A) = ⟨A - 1, by omega⟩ from Fin.ext (by simp [hl])]; exact (mem_filter.mp ht2).2
          · rw [dif_neg hl] at ht2; exact (mem_filter.mp ht2).2.1
        have := ps.monotone (show (⟨k1.val, by omega⟩ : Fin A) ≤ ⟨k2.val - 1, by omega⟩ by change k1.val ≤ k2.val - 1; omega); omega
      let rep (k : Fin (A + 1)) : Fin (K + 1) := (hivl_ne k).choose
      have hle := card_le_card (show univ.image rep ⊆ nzCols from fun t ht => by
        rcases mem_image.mp ht with ⟨k, _, rfl⟩; exact (mem_inter.mp (hivl_ne k).choose_spec).2)
      rw [card_image_of_injective _ (fun k1 k2 heq => by
        by_contra hne
        have h1 : rep k1 ∈ ivl k1 := (mem_inter.mp (hivl_ne k1).choose_spec).1
        have h2 : rep k2 ∈ ivl k2 := (mem_inter.mp (hivl_ne k2).choose_spec).1
        rw [← heq] at h2
        exact disjoint_left.mp (hivl_disj k1 k2 hne) h1 h2),
        card_univ, Fintype.card_fin] at hle; dsimp only [A] at hle; omega
  omega

theorem theoremU (hm : 2 ≤ m) (hn : 2 ≤ n) (hp : g.isColPrim) :
    g.unifColGaps.card + m ≤ g.extCount + dualDist g (by omega) := by
  have hm1 : 1 ≤ m := by omega
  rcases exists_optWalk g hm with ⟨ow⟩; let L := dualL g hm1
  have hext_sum : g.extCount = ∑ y ∈ range L, (univ.filter fun u : Fin m × Fin n => g.isExt u ∧ dualY g hm1 (u.1, ⟨u.2.val, by omega⟩) = y).card := by
    unfold HGrid.extCount
    rw [← card_biUnion fun _ _ _ _ hne => disjoint_left.mpr fun _ h1 h2 => hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)]
    congr 1; ext u; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    exact ⟨fun hu => ⟨dualY g hm1 (u.1, ⟨u.2.val, by omega⟩), dualY_lt_L g hm1 _, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
  have hsum_lvl : L + (∑ y ∈ range L, (runAct g hm1 ow.W y (-1)).card) + (∑ y ∈ range L, (runAct g hm1 ow.W y 1).card) ≤ g.extCount := by
    rw [hext_sum]; have h1 := sum_le_sum fun y (hy : y ∈ range L) => lemma2_level_bound hm hn ow (mem_range.mp hy)
    simpa only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] using h1
  let Up : Finset ℕ := (range (n - 1)).filter fun j => g.isUnifColGap j 1
  let Um : Finset ℕ := (range (n - 1)).filter fun j => g.isUnifColGap j (-1)
  have hinj_s : ∀ s : ℤ, s = 1 ∨ s = -1 →
      (compLefts (range (n - 1) \ (range (n - 1)).filter fun j => g.isUnifColGap j (-s))).card ≤ ∑ y ∈ range L, (runAct g hm1 ow.W y s).card := by
    intro s hs; let Bset := compLefts (range (n - 1) \ (range (n - 1)).filter fun j => g.isUnifColGap j (-s))
    have hmap_ex : ∀ b ∈ Bset, ∃ y < L, ∃ a ∈ runAct g hm1 ow.W y s, a ≤ b ∧ ∀ k, a ≤ k → k ≤ b → etaTilde g hm1 y k = s := fun b hb => by
      have hb_mem := (mem_filter.mp hb).1; have hb_lt : b < n - 1 := mem_range.mp (mem_sdiff.mp hb_mem).1
      rcases lemma1_exists_flipS (by omega) ow hs (by omega : b + 1 < n)
        (fun hu => (mem_sdiff.mp hb_mem).2 (mem_filter.mpr ⟨mem_range.mpr hb_lt, hu⟩)) with ⟨y, hyL, hfl⟩
      let S_a := (range (b + 1)).filter fun a => ∀ k, a ≤ k → k ≤ b → etaTilde g hm1 y k = s
      have hbSa : b ∈ S_a := mem_filter.mpr ⟨mem_range.mpr (by omega), fun k h1 h2 => by rw [show k = b by omega]; exact hfl.1⟩
      let a := S_a.min' ⟨b, hbSa⟩; have ha_mem := min'_mem S_a ⟨b, hbSa⟩
      have ha_le : a ≤ b := by have := mem_range.mp (mem_filter.mp ha_mem).1; omega
      have ha_all : ∀ k, a ≤ k → k ≤ b → etaTilde g hm1 y k = s := (mem_filter.mp ha_mem).2
      have ha_start : a = 0 ∨ etaTilde g hm1 y (a - 1) ≠ etaTilde g hm1 y a := by
        by_cases h0 : a = 0
        · exact Or.inl h0
        · right; intro heq
          have := min'_le S_a (a - 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), fun k hk1 hk2 =>
            if hka : k = a - 1 then by rw [hka, heq]; exact ha_all a (le_refl _) ha_le else ha_all k (by omega) hk2⟩); omega
      exact ⟨y, hyL, a, mem_filter.mpr ⟨mem_range.mpr (by omega), ha_start, ha_all a (le_refl _) ha_le, b, ha_le, by omega, ha_all, hfl⟩, ha_le, ha_all⟩
    let target : Finset (ℕ × ℕ) := (range L).biUnion fun y => (runAct g hm1 ow.W y s).image fun a => (y, a)
    have htarg_card : target.card = ∑ y ∈ range L, (runAct g hm1 ow.W y s).card := by
      rw [card_biUnion fun _ _ _ _ hne => disjoint_left.mpr fun _ h1 h2 => by
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm]
      exact sum_congr rfl fun _ _ => card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    let f (b : ℕ) : ℕ × ℕ := if hb : b ∈ Bset then ((hmap_ex b hb).choose, ((hmap_ex b hb).choose_spec.2).choose) else (0, 0)
    have hf_sub : Bset.image f ⊆ target := fun p hp => by
      rcases mem_image.mp hp with ⟨b, hb, rfl⟩; simp only [f, hb, ↓reduceDIte]
      exact mem_biUnion.mpr ⟨_, mem_range.mpr (hmap_ex b hb).choose_spec.1, mem_image_of_mem _ ((hmap_ex b hb).choose_spec.2).choose_spec.1⟩
    have hf_inj : Set.InjOn f Bset := fun b1 hb1 b2 hb2 heq => by
      by_contra hne
      suffices hlt : ∀ x1 x2, x1 ∈ Bset → x2 ∈ Bset → x1 < x2 → f x1 = f x2 → False from
        (lt_or_gt_of_ne hne).elim (hlt b1 b2 hb1 hb2 · heq) (hlt b2 b1 hb2 hb1 · heq.symm)
      intro x1 x2 hx1 hx2 h12 hfeq; simp only [f, hx1, hx2, ↓reduceDIte, Prod.mk.injEq] at hfeq
      have hy2_lt : (hmap_ex x2 hx2).choose < L := (hmap_ex x2 hx2).choose_spec.1
      have ha1_le : ((hmap_ex x1 hx1).choose_spec.2).choose ≤ x1 := ((hmap_ex x1 hx1).choose_spec.2).choose_spec.2.1
      have ha2_all := ((hmap_ex x2 hx2).choose_spec.2).choose_spec.2.2
      have hx2_lt : x2 < n - 1 := mem_range.mp (mem_sdiff.mp (mem_filter.mp hx2).1).1
      have hsep : g.isUnifColGap (x2 - 1) (-s) := by
        rcases (mem_filter.mp hx2).2 with h0 | hnot
        · omega
        · rw [mem_sdiff, not_and, not_not] at hnot; exact (mem_filter.mp (hnot (mem_range.mpr (by omega)))).2
      have heta_sep : etaTilde g hm1 (hmap_ex x2 hx2).choose (x2 - 1) = -s := by
        simp only [etaTilde, show x2 - 1 + 1 < n by omega, ↓reduceDIte]
        exact hsep.2.2 (repRow g hm1 ⟨x2 - 1 + 1, by omega⟩ _) (repRow_lt g hm1 _ hy2_lt)
      have heta_s := ha2_all (x2 - 1) (by omega) (by omega); rcases hs with rfl | rfl <;> omega
    rw [← htarg_card, ← card_image_of_injOn hf_inj]; exact card_le_card hf_sub
  have hinj_m := hinj_s (-1) (Or.inr rfl); have hinj_p := hinj_s 1 (Or.inl rfl); simp only [neg_neg] at hinj_m
  have hdisj : Disjoint Up Um := disjoint_left.mpr fun j h1 h2 => by
    have := (mem_filter.mp h1).2.2.2 0 (by omega); have := (mem_filter.mp h2).2.2.2 0 (by omega); omega
  have hC_eq : g.unifColGaps.card = Up.card + Um.card := by
    rw [← card_union_of_disjoint hdisj]; congr 1; ext j; simp [HGrid.unifColGaps, Up, Um, and_or_left]
  have hC_le := card_compLefts_bound (by omega : 1 ≤ n - 1) (filter_subset _ _) (filter_subset _ _) hdisj
    (fun j ⟨h1, h2⟩ => hp j (by have := (mem_filter.mp h2).2.1; omega) 1 ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
    (fun j ⟨h1, h2⟩ => hp j (by have := (mem_filter.mp h2).2.1; omega) (-1) ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
  have := dualDist_lt_m g hm1
  change (compLefts (range (n - 1) \ Up)).card ≤ _ at hinj_m; change (compLefts (range (n - 1) \ Um)).card ≤ _ at hinj_p
  dsimp only [L, dualL, Up, Um] at hsum_lvl hinj_m hinj_p hC_eq hC_le; omega

end Block4

/-!
# Block 2: Turning-Point Decomposition, Tight-Path Bound, and Main Theorem Assembly
-/

section Block2

open Finset Block3
open scoped BigOperators Classical

variable {d n0 : ℕ}

/-! ## Section 2.1: Turning-Point Atoms, Combinatorial Types, and `Realizes` -/

abbrev Atom (τ : Fin n0 → Fin (d + 1)) : Type :=
  Option (Option (Σ c : Fin n0, Fin (τ c).val))

abbrev aTop {τ : Fin n0 → Fin (d + 1)} : Atom τ := none
abbrev aBot {τ : Fin n0 → Fin (d + 1)} : Atom τ := some none
abbrev aTP {τ : Fin n0 → Fin (d + 1)} (c : Fin n0) (k : Fin (τ c).val) : Atom τ :=
  some (some ⟨c, k⟩)

def inGap {τ : Fin n0 → Fin (d + 1)} (j : Fin (n0 - 1)) : Atom τ → Bool
  | none => true
  | some none => true
  | some (some ⟨c, _⟩) => decide (c.val = j.val ∨ c.val = j.val + 1)

abbrev GapAtom (τ : Fin n0 → Fin (d + 1)) (j : Fin (n0 - 1)) : Type :=
  {a : Atom τ // inGap j a = true}

structure CombType (d n0 : ℕ) where
  η0 : Fin (n0 - 1) → Bool
  v0 : Fin n0 → Bool
  τ : Fin n0 → Fin (d + 1)
  ord : ∀ j : Fin (n0 - 1), GapAtom τ j → GapAtom τ j → Bool

instance instFintypeCombType (d n0 : ℕ) : Fintype (CombType d n0) := by
  classical
  let P := (Fin (n0 - 1) → Bool) × (Fin n0 → Bool) × (Fin n0 → Fin (d + 1))
  haveI : Fintype P := inferInstance
  haveI : ∀ p : P, Fintype (∀ j : Fin (n0 - 1), GapAtom p.2.2 j → GapAtom p.2.2 j → Bool) := fun p => by
    haveI : ∀ j, Fintype (GapAtom p.2.2 j) := fun j => Subtype.fintype _
    haveI : ∀ j, Fintype (GapAtom p.2.2 j → Bool) := fun j => Pi.instFintype
    haveI : ∀ j, Fintype (GapAtom p.2.2 j → GapAtom p.2.2 j → Bool) := fun j => Pi.instFintype
    exact Pi.instFintype
  exact Fintype.ofEquiv (Σ p : P, ∀ j : Fin (n0 - 1), GapAtom p.2.2 j → GapAtom p.2.2 j → Bool)
    { toFun := fun s => ⟨s.1.1, s.1.2.1, s.1.2.2, s.2⟩
      invFun := fun T => ⟨(T.η0, T.v0, T.τ), T.ord⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

def boolSign (b : Bool) : ℤ := if b then 1 else -1

lemma boolSign_pm (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by cases b <;> simp [boolSign]

lemma boolSign_inj {b1 b2 : Bool} (h : boolSign b1 = boolSign b2) : b1 = b2 := by
  cases b1 <;> cases b2 <;> simp [boolSign] at h ⊢

def vtpSet {m n0 : ℕ} (g : HGrid m n0) (c : Fin n0) : Finset ℕ :=
  (Ioo 0 (m - 1)).filter fun i => g.vv (i - 1) c.val ≠ g.vv i c.val

def τOf {m n0 d : ℕ} (g : HGrid m n0) (hm : 2 ≤ m) (hn : 2 ≤ n0) (hd : g.extCount = d) (c : Fin n0) : Fin (d + 1) :=
  ⟨(vtpSet g c).card, by unfold vtpSet; have := g.vtp_count_le_extCount hm hn c.isLt; omega⟩

def yOf {m n0 d : ℕ} (g : HGrid m n0) (hm : 2 ≤ m) (hn : 2 ≤ n0) (hd : g.extCount = d) : Atom (τOf g hm hn hd) → ℤ
  | none => 0
  | some none => (m - 1 : ℤ)
  | some (some ⟨c, k⟩) => (((vtpSet g c).orderEmbOfFin rfl k : ℕ) : ℤ)

def typeOf {m n0 d : ℕ} (g : HGrid m n0) (hm : 2 ≤ m) (hn : 2 ≤ n0) (hd : g.extCount = d) : CombType d n0 where
  η0 j := decide (g.eta 0 j.val = 1)
  v0 c := decide (g.vv 0 c.val = 1)
  τ := τOf g hm hn hd
  ord _j a b := decide (yOf g hm hn hd a.1 ≤ yOf g hm hn hd b.1)

structure Realizes {m : ℕ} (T : CombType d n0) (g : HGrid m n0) (y : Atom T.τ → ℤ) : Prop where
  top : y aTop = 0
  bot : y aBot = (m - 1 : ℤ)
  eta0 : ∀ j : Fin (n0 - 1), g.eta 0 j.val = boolSign (T.η0 j)
  v0 : ∀ c : Fin n0, g.vv 0 c.val = boolSign (T.v0 c)
  tpBd : ∀ c : Fin n0, ∀ k : Fin (T.τ c).val, 0 < y (aTP c k) ∧ y (aTP c k) < (m - 1 : ℤ)
  tpMono : ∀ c : Fin n0, StrictMono (fun k : Fin (T.τ c).val => y (aTP c k))
  vtpIff : ∀ c : Fin n0, ∀ i : ℕ, 0 < i → i + 1 < m →
    (g.vv (i - 1) c.val ≠ g.vv i c.val ↔ ∃ k : Fin (T.τ c).val, y (aTP c k) = (i : ℤ))
  ordIff : ∀ j : Fin (n0 - 1), ∀ a b : GapAtom T.τ j, T.ord j a b = true ↔ y a.1 ≤ y b.1

lemma realizes_typeOf {m n0 d : ℕ} (g : HGrid m n0) (hm : 2 ≤ m) (hn : 2 ≤ n0) (hd : g.extCount = d) :
    Realizes (typeOf g hm hn hd) g (yOf g hm hn hd) := by
  refine ⟨rfl, rfl, fun j => ?_, fun c => ?_, fun c k => ?_, fun c k1 k2 hlt => ?_, fun c i hi1 hi2 => ?_, fun j a b => by simp [typeOf]⟩
  · simp only [typeOf, boolSign]; rcases g.eta_pm (by omega : 0 < m) (by omega : j.val + 1 < n0) with h | h <;> simp [h]
  · simp only [typeOf, boolSign]; rcases g.vv_pm (by omega : 0 + 1 < m) c.isLt with h | h <;> simp [h]
  · have hioo := mem_Ioo.mp (mem_filter.mp ((vtpSet g c).orderEmbOfFin_mem rfl k)).1; simp only [yOf]; omega
  · simp only [yOf]; exact Int.ofNat_lt.mpr (((vtpSet g c).orderEmbOfFin rfl).strictMono hlt)
  · simp only [yOf]; constructor
    · intro hne
      have hrg : i ∈ Set.range ((vtpSet g c).orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hi1, by omega⟩, hne⟩
      rcases hrg with ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
    · rintro ⟨k, hk⟩; have hnat : ((vtpSet g c).orderEmbOfFin rfl k : ℕ) = i := by exact_mod_cast hk
      have hmem := (vtpSet g c).orderEmbOfFin_mem rfl k; rw [hnat] at hmem; exact (mem_filter.mp hmem).2

lemma strictMono_fin_eq_of_range_eq {k1 k2 : ℕ} (f1 : Fin k1 → ℤ) (f2 : Fin k2 → ℤ)
    (h1 : StrictMono f1) (h2 : StrictMono f2) (hrg : Set.range f1 = Set.range f2) :
    ∃ h : k1 = k2, ∀ i : Fin k1, f1 i = f2 ⟨i.val, h ▸ i.isLt⟩ := by
  have hcard : k1 = k2 := by
    have h1' : (univ.image f1).card = k1 := by rw [card_image_of_injective _ h1.injective, card_univ, Fintype.card_fin]
    have h2' : (univ.image f2).card = k2 := by rw [card_image_of_injective _ h2.injective, card_univ, Fintype.card_fin]
    have heq : univ.image f1 = univ.image f2 := by
      ext x; simp only [mem_image, mem_univ, true_and]; change x ∈ Set.range f1 ↔ x ∈ Set.range f2; rw [hrg]
    rw [← h1', ← h2', heq]
  subst hcard; refine ⟨rfl, fun i => ?_⟩
  have hind : ∀ n (hn : n < k1), f1 ⟨n, hn⟩ = f2 ⟨n, hn⟩ := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn; rcases (hrg ▸ ⟨⟨n, hn⟩, rfl⟩ : f1 ⟨n, hn⟩ ∈ Set.range f2) with ⟨j, hj⟩
      rcases (hrg.symm ▸ ⟨⟨n, hn⟩, rfl⟩ : f2 ⟨n, hn⟩ ∈ Set.range f1) with ⟨i', hi'⟩
      have hj_ge : n ≤ j.val := by
        by_contra hlt; push Not at hlt
        have := congrArg Fin.val (h1.injective ((ih j.val hlt j.isLt).trans hj)); dsimp only at this; omega
      have hi'_ge : n ≤ i'.val := by
        by_contra hlt; push Not at hlt
        have := congrArg Fin.val (h2.injective ((ih i'.val hlt i'.isLt).symm.trans hi')); dsimp only at this; omega
      have hle1 : f2 ⟨n, hn⟩ ≤ f1 ⟨n, hn⟩ := by rw [← hj]; exact h2.monotone (show (⟨n, hn⟩ : Fin k1) ≤ j from hj_ge)
      have hle2 : f1 ⟨n, hn⟩ ≤ f2 ⟨n, hn⟩ := by rw [← hi']; exact h1.monotone (show (⟨n, hn⟩ : Fin k1) ≤ i' from hi'_ge)
      omega
  exact hind i.val i.isLt

lemma realizes_range_eq {m : ℕ} {T1 T2 : CombType d n0} {g : HGrid m n0}
    {y1 : Atom T1.τ → ℤ} {y2 : Atom T2.τ → ℤ} (h1 : Realizes T1 g y1) (h2 : Realizes T2 g y2) (c : Fin n0) :
    Set.range (fun r : Fin (T1.τ c).val => y1 (aTP c r)) = Set.range (fun r : Fin (T2.τ c).val => y2 (aTP c r)) := by
  have hsub : ∀ {Ta Tb : CombType d n0} {ya : Atom Ta.τ → ℤ} {yb : Atom Tb.τ → ℤ},
      Realizes Ta g ya → Realizes Tb g yb → ∀ r : Fin (Ta.τ c).val, ∃ r' : Fin (Tb.τ c).val, yb (aTP c r') = ya (aTP c r) :=
    fun {Ta Tb ya yb} ha hb r => by
      have hbd := ha.tpBd c r; have hnat : (ya (aTP c r)).toNat = ya (aTP c r) := Int.toNat_of_nonneg (by omega)
      have hne := (ha.vtpIff c (ya (aTP c r)).toNat (by omega) (by omega)).mpr ⟨r, hnat.symm⟩
      rcases (hb.vtpIff c (ya (aTP c r)).toNat (by omega) (by omega)).mp hne with ⟨r', hr'⟩; exact ⟨r', by omega⟩
  ext z; simp only [Set.mem_range]
  exact ⟨fun ⟨r, hr⟩ => hr ▸ hsub h1 h2 r, fun ⟨r, hr⟩ => hr ▸ hsub h2 h1 r⟩

lemma realizes_unique_y {m : ℕ} {T : CombType d n0} {g : HGrid m n0}
    {y1 y2 : Atom T.τ → ℤ} (h1 : Realizes T g y1) (h2 : Realizes T g y2) : y1 = y2 := by
  funext a; rcases a with _ | (_ | ⟨c, k⟩)
  · rw [h1.top, h2.top]
  · rw [h1.bot, h2.bot]
  · exact (strictMono_fin_eq_of_range_eq _ _ (h1.tpMono c) (h2.tpMono c) (realizes_range_eq h1 h2 c)).2 k

lemma realizes_unique_T {m : ℕ} {T1 T2 : CombType d n0} {g : HGrid m n0}
    {y1 : Atom T1.τ → ℤ} {y2 : Atom T2.τ → ℤ} (h1 : Realizes T1 g y1) (h2 : Realizes T2 g y2) : T1 = T2 := by
  have hη : T1.η0 = T2.η0 := funext fun j => boolSign_inj ((h1.eta0 j).symm.trans (h2.eta0 j))
  have hv : T1.v0 = T2.v0 := funext fun c => boolSign_inj ((h1.v0 c).symm.trans (h2.v0 c))
  have hτ : T1.τ = T2.τ := funext fun c =>
    Fin.ext (strictMono_fin_eq_of_range_eq _ _ (h1.tpMono c) (h2.tpMono c) (realizes_range_eq h1 h2 c)).1
  cases T1 with | mk η1 v1 τ1 ord1 =>
  cases T2 with | mk η2 v2 τ2 ord2 =>
  dsimp only at hη hv hτ; subst hη; subst hv; subst hτ; congr 1
  have hy : y1 = y2 := by
    funext a; rcases a with _ | (_ | ⟨c, k⟩)
    · rw [h1.top, h2.top]
    · rw [h1.bot, h2.bot]
    · exact (strictMono_fin_eq_of_range_eq _ _ (h1.tpMono c) (h2.tpMono c) (realizes_range_eq h1 h2 c)).2 k
  funext j a b; rw [Bool.eq_iff_iff, h1.ordIff j a b, h2.ordIff j a b, hy]

lemma realizes_vv_formula {m : ℕ} {T : CombType d n0} {g : HGrid m n0}
    {y : Atom T.τ → ℤ} (hr : Realizes T g y) (c : Fin n0) {i : ℕ} (hi : i + 1 < m) :
    g.vv i c.val = boolSign (T.v0 c) * (-1 : ℤ) ^ ((univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ (i : ℤ)).card) := by
  induction i with
  | zero =>
    have hem : (univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ ((0 : ℕ) : ℤ)) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; have := (hr.tpBd c k).1; omega
    rw [hem, card_empty, pow_zero, mul_one]; exact hr.v0 c
  | succ i ih =>
    have hprev := ih (by omega)
    let S0 := univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ (i : ℤ)
    let S1 := univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ ((i + 1 : ℕ) : ℤ)
    by_cases hex : ∃ k : Fin (T.τ c).val, y (aTP c k) = ((i + 1 : ℕ) : ℤ)
    · rcases hex with ⟨k0, hk0⟩
      have hne : g.vv i c.val ≠ g.vv (i + 1) c.val := (hr.vtpIff c (i + 1) (by omega) hi).mpr ⟨k0, hk0⟩
      have hflip : g.vv (i + 1) c.val = -g.vv i c.val := by
        rcases g.vv_pm (by omega : i + 1 < m) c.isLt with h1 | h1 <;> rcases g.vv_pm hi c.isLt with h2 | h2 <;> omega
      have hS1 : S1 = insert k0 S0 := by
        ext k; simp only [S1, S0, mem_filter, mem_univ, true_and, mem_insert]
        exact ⟨fun hle => (eq_or_lt_of_le hle).elim (fun heq => Or.inl ((hr.tpMono c).injective (heq.trans hk0.symm))) (fun _ => Or.inr (by omega)),
               fun h => h.elim (fun h => h ▸ by omega) (fun _ => by omega)⟩
      rw [hflip, hprev, show (univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ ((i + 1 : ℕ) : ℤ)) = S1 from rfl,
          hS1, card_insert_of_notMem (by simp [S0, hk0]), pow_succ]; ring
    · have heq : g.vv i c.val = g.vv (i + 1) c.val := by_contra fun hne => hex ((hr.vtpIff c (i + 1) (by omega) hi).mp hne)
      have hS1 : S1 = S0 := by
        ext k; simp only [S1, S0, mem_filter, mem_univ, true_and]
        exact ⟨fun hle => by_contra fun hgt => hex ⟨k, by omega⟩, fun hle => by omega⟩
      rw [← heq, hprev]; change _ = boolSign (T.v0 c) * (-1 : ℤ) ^ S1.card; rw [hS1]

lemma realizes_unique_g {m : ℕ} {T : CombType d n0} {g1 g2 : HGrid m n0}
    {y : Atom T.τ → ℤ} (h1 : Realizes T g1 y) (h2 : Realizes T g2 y) : g1 = g2 := by
  have hvv : ∀ i c, i + 1 < m → c < n0 → g1.vv i c = g2.vv i c := fun i c hi hc => by
    rw [realizes_vv_formula h1 ⟨c, hc⟩ hi, realizes_vv_formula h2 ⟨c, hc⟩ hi]
  have heta : ∀ i j, i < m → j + 1 < n0 → g1.eta i j = g2.eta i j := fun i => by
    induction i with
    | zero => intro j _ hj; rw [h1.eta0 ⟨j, by omega⟩, h2.eta0 ⟨j, by omega⟩]
    | succ i ih =>
      intro j hi hj; have := g1.face_sum (by omega : i + 1 < m) hj; have := g2.face_sum (by omega : i + 1 < m) hj
      have := ih j (by omega) hj; have := hvv i j (by omega) (by omega); have := hvv i (j + 1) (by omega) hj; omega
  apply HGrid.ext; funext ⟨⟨i, hi⟩, ⟨c, hc⟩⟩
  have hcol : ∀ r (hr : r < m), g1.val r 0 = g2.val r 0 := fun r => by
    induction r with
    | zero => intro hr; simp [HGrid.val, hr, show 0 < n0 by omega, g1.h0 (⟨0, hr⟩, ⟨0, by omega⟩) rfl rfl, g2.h0 (⟨0, hr⟩, ⟨0, by omega⟩) rfl rfl]
    | succ r ih => intro hr; have := ih (by omega); have hv := hvv r 0 hr (by omega); rw [g1.vv_eq hr (by omega), g2.vv_eq hr (by omega)] at hv; omega
  have hrow : ∀ k (hk : k < n0), g1.val i k = g2.val i k := fun k => by
    induction k with
    | zero => intro _; exact hcol i hi
    | succ k ih => intro hk; have := ih (by omega); have he := heta i k hi hk; rw [g1.eta_eq hi hk, g2.eta_eq hi hk] at he; omega
  simpa [HGrid.val, hi, hc] using hrow c hc

/-! ## Section 2.2: Gap Constraints (`EdgeIdx`), Inverse Construction (`gridOfY`), and Invariants -/

def vSign (T : CombType d n0) (j : Fin (n0 - 1)) (c : Fin n0)
    (hc : c.val = j.val ∨ c.val = j.val + 1) (a : GapAtom T.τ j) : ℤ :=
  boolSign (T.v0 c) * (-1 : ℤ) ^ ((univ.filter fun k : Fin (T.τ c).val => T.ord j ⟨aTP c k, by simp [inGap, hc]⟩ a = true).card)

def isConsec (T : CombType d n0) (j : Fin (n0 - 1)) (a b : GapAtom T.τ j) : Prop :=
  T.ord j a b = true ∧ T.ord j b a = false ∧
  ∀ x : GapAtom T.τ j, T.ord j a x = true → T.ord j x b = true → T.ord j x a = true ∨ T.ord j b x = true

def isFlipConsec (T : CombType d n0) (j : Fin (n0 - 1)) (a : GapAtom T.τ j) : Prop :=
  vSign T j ⟨j.val, by omega⟩ (Or.inl rfl) a ≠ vSign T j ⟨j.val + 1, by omega⟩ (Or.inr rfl) a

abbrev EdgeCand (T : CombType d n0) : Type :=
  Σ (_kind : Fin 3) (j : Fin (n0 - 1)), GapAtom T.τ j × GapAtom T.τ j

def edgeValid (T : CombType d n0) : EdgeCand T → Prop
  | ⟨⟨0, _⟩, j, a, b⟩ => a.1 ≠ b.1 ∧ T.ord j a b = true ∧ T.ord j b a = true
  | ⟨⟨1, _⟩, j, a, b⟩ => isConsec T j a b ∧ isFlipConsec T j a
  | ⟨⟨2, _⟩, j, a, b⟩ => isConsec T j a b

def edgeSrc (T : CombType d n0) : EdgeCand T → Atom T.τ
  | ⟨⟨0, _⟩, _, a, _⟩ => a.1
  | ⟨⟨1, _⟩, _, _, b⟩ => b.1
  | ⟨⟨2, _⟩, _, a, _⟩ => a.1

def edgeDst (T : CombType d n0) : EdgeCand T → Atom T.τ
  | ⟨⟨0, _⟩, _, _, b⟩ => b.1
  | ⟨⟨1, _⟩, _, a, _⟩ => a.1
  | ⟨⟨2, _⟩, _, _, b⟩ => b.1

def edgeWt (T : CombType d n0) : EdgeCand T → ℤ
  | ⟨⟨0, _⟩, _, _, _⟩ => 0
  | ⟨⟨1, _⟩, _, _, _⟩ => -1
  | ⟨⟨2, _⟩, _, _, _⟩ => 1

abbrev EdgeIdx (T : CombType d n0) : Type := {e : EdgeCand T // edgeValid T e}

def ValidY (T : CombType d n0) (m : ℕ) (y : Atom T.τ → ℤ) : Prop :=
  y aTop = 0 ∧ y aBot = (m - 1 : ℤ) ∧ ∀ e : EdgeIdx T, edgeWt T e.1 ≤ y (edgeDst T e.1) - y (edgeSrc T e.1)

lemma isConsec_lt {m : ℕ} {T : CombType d n0} {g : HGrid m n0} {y : Atom T.τ → ℤ}
    (hr : Realizes T g y) {j : Fin (n0 - 1)} {a b : GapAtom T.τ j} (hc : isConsec T j a b) : y a.1 < y b.1 := by
  have h1 := (hr.ordIff j a b).mp hc.1
  have h2 : ¬ y b.1 ≤ y a.1 := fun h => by have := (hr.ordIff j b a).mpr h; rw [hc.2.1] at this; exact Bool.false_ne_true this
  omega

lemma realizes_vv_on_consec {m : ℕ} {T : CombType d n0} {g : HGrid m n0}
    {y : Atom T.τ → ℤ} (hr : Realizes T g y) {j : Fin (n0 - 1)} {a b : GapAtom T.τ j}
    (hc_ab : isConsec T j a b) {c : Fin n0} (hc : c.val = j.val ∨ c.val = j.val + 1)
    {i : ℕ} (hi1 : y a.1 ≤ (i : ℤ)) (hi2 : (i : ℤ) < y b.1) (him : i + 1 < m) :
    g.vv i c.val = vSign T j c hc a := by
  rw [realizes_vv_formula hr c him]; unfold vSign; congr 3
  ext k; simp only [mem_filter, mem_univ, true_and, hr.ordIff j]
  refine ⟨fun hle => by_contra fun hgt => ?_, fun hle => by omega⟩
  rcases hc_ab.2.2 ⟨aTP c k, by simp [inGap, hc]⟩ ((hr.ordIff j _ _).mpr (by dsimp; omega))
    ((hr.ordIff j _ _).mpr (by dsimp; omega)) with h1 | h2
  · have := (hr.ordIff j _ _).mp h1; dsimp at this; omega
  · have := (hr.ordIff j _ _).mp h2; dsimp at this; omega

lemma realizes_atom_bounds {m : ℕ} {T : CombType d n0} {g : HGrid m n0}
    {y : Atom T.τ → ℤ} (hr : Realizes T g y) (hm : 2 ≤ m) (a : Atom T.τ) : 0 ≤ y a ∧ y a ≤ (m - 1 : ℤ) := by
  rcases a with _ | (_ | ⟨c, k⟩)
  · rw [hr.top]; omega
  · rw [hr.bot]; omega
  · have := hr.tpBd c k; change 0 ≤ y (aTP c k) ∧ y (aTP c k) ≤ (m - 1 : ℤ); omega

lemma realizes_flip_diff_one {m : ℕ} {T : CombType d n0} {g : HGrid m n0}
    {y : Atom T.τ → ℤ} (hr : Realizes T g y) (hm : 2 ≤ m) {j : Fin (n0 - 1)} {a b : GapAtom T.τ j}
    (hc_ab : isConsec T j a b) (hfl : isFlipConsec T j a) : y b.1 - y a.1 = 1 := by
  have hab_lt := isConsec_lt hr hc_ab
  have ha_nn := (realizes_atom_bounds hr hm a.1).1; have hb_le := (realizes_atom_bounds hr hm b.1).2
  by_contra hne; let i0 := (y a.1).toNat
  have hv0L := realizes_vv_on_consec hr hc_ab (c := ⟨j.val, by omega⟩) (Or.inl rfl) (i := i0) (by omega) (by omega) (by omega)
  have hv0R := realizes_vv_on_consec hr hc_ab (c := ⟨j.val + 1, by omega⟩) (Or.inr rfl) (i := i0) (by omega) (by omega) (by omega)
  have hv1L := realizes_vv_on_consec hr hc_ab (c := ⟨j.val, by omega⟩) (Or.inl rfl) (i := i0 + 1) (by omega) (by omega) (by omega)
  have hv1R := realizes_vv_on_consec hr hc_ab (c := ⟨j.val + 1, by omega⟩) (Or.inr rfl) (i := i0 + 1) (by omega) (by omega) (by omega)
  have hfl0 : g.isFlip i0 j.val := g.isFlip_iff_vv.mpr ⟨by omega, by omega, by rw [hv0L, hv0R]; exact hfl⟩
  have hfl1 : g.isFlip (i0 + 1) j.val := g.isFlip_iff_vv.mpr ⟨by omega, by omega, by rw [hv1L, hv1R]; exact hfl⟩
  have hr0 := g.flip_rule hfl0; have hr1 := g.flip_rule hfl1
  have hpm := g.vv_pm (by omega : i0 + 1 < m) (by omega : j.val < n0)
  rw [hv0L] at hr0 hpm; rw [hv1L] at hr1; rcases hpm with h | h <;> omega

lemma realizes_imp_validY {m : ℕ} {T : CombType d n0} {g : HGrid m n0}
    {y : Atom T.τ → ℤ} (hr : Realizes T g y) (hm : 2 ≤ m) : ValidY T m y := by
  refine ⟨hr.top, hr.bot, fun ⟨⟨⟨k, hk⟩, j, a, b⟩, he⟩ => ?_⟩
  match k, hk with
  | 0, _ => have := (hr.ordIff j a b).mp he.2.1; simp only [edgeWt, edgeSrc, edgeDst]; omega
  | 1, _ => have := realizes_flip_diff_one hr hm he.1 he.2; simp only [edgeWt, edgeSrc, edgeDst]; omega
  | 2, _ => have := isConsec_lt hr he; simp only [edgeWt, edgeSrc, edgeDst]; omega

lemma gap_exists_consec_pred {m0 : ℕ} {T : CombType d n0} {g0 : HGrid m0 n0}
    {y0 : Atom T.τ → ℤ} (hr0 : Realizes T g0 y0) {j : Fin (n0 - 1)} {a b : GapAtom T.τ j} (hlt : y0 a.1 < y0 b.1) :
    ∃ x : GapAtom T.τ j, y0 a.1 ≤ y0 x.1 ∧ isConsec T j x b := by
  let S : Finset (GapAtom T.τ j) := univ.filter fun x => y0 x.1 < y0 b.1
  rcases exists_max_image S (fun x => y0 x.1) ⟨a, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩ with ⟨x, hxS, hxmax⟩
  have hxb : y0 x.1 < y0 b.1 := (mem_filter.mp hxS).2
  refine ⟨x, hxmax a (mem_filter.mpr ⟨mem_univ _, hlt⟩), (hr0.ordIff j x b).mpr (by omega), ?_, fun z hxz hzb => ?_⟩
  · cases hb : T.ord j b x
    · rfl
    · have := (hr0.ordIff j b x).mp hb; omega
  · have h1 := (hr0.ordIff j x z).mp hxz; have h2 := (hr0.ordIff j z b).mp hzb
    by_cases hltz : y0 z.1 < y0 b.1
    · left; have := hxmax z (mem_filter.mpr ⟨mem_univ _, hltz⟩); exact (hr0.ordIff j z x).mpr (by omega)
    · right; exact (hr0.ordIff j b z).mpr (by omega)

lemma edges_preserve_strict {m0 : ℕ} {T : CombType d n0} {g0 : HGrid m0 n0}
    {y0 : Atom T.τ → ℤ} (hr0 : Realizes T g0 y0) {y : Atom T.τ → ℤ}
    (he : ∀ e : EdgeIdx T, edgeWt T e.1 ≤ y (edgeDst T e.1) - y (edgeSrc T e.1))
    {j : Fin (n0 - 1)} {a b : GapAtom T.τ j} (hlt : y0 a.1 < y0 b.1) : y a.1 + 1 ≤ y b.1 := by
  have hnat : ∀ (n : ℕ) (a b : GapAtom T.τ j), (y0 b.1 - y0 a.1).toNat = n → y0 a.1 < y0 b.1 → y a.1 + 1 ≤ y b.1 := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hdiff hlt'; rcases gap_exists_consec_pred hr0 hlt' with ⟨x, hax, hcon⟩
      have hxb_step : y x.1 + 1 ≤ y b.1 := by have h1 := he ⟨⟨⟨2, by omega⟩, j, x, b⟩, hcon⟩; simp only [edgeWt, edgeSrc, edgeDst] at h1; omega
      rcases eq_or_lt_of_le hax with heq | hlt_ax
      · by_cases hax_eq : a.1 = x.1
        · rw [hax_eq]; exact hxb_step
        · have h1 := he ⟨⟨⟨0, by omega⟩, j, a, x⟩, hax_eq, (hr0.ordIff j a x).mpr (by omega), (hr0.ordIff j x a).mpr (by omega)⟩
          simp only [edgeWt, edgeSrc, edgeDst] at h1; omega
      · have hxb_lt := isConsec_lt hr0 hcon; have := ih (y0 x.1 - y0 a.1).toNat (by omega) a x rfl hlt_ax; omega
  exact hnat (y0 b.1 - y0 a.1).toNat a b rfl hlt

lemma edges_preserve_ord {m0 : ℕ} {T : CombType d n0} {g0 : HGrid m0 n0}
    {y0 : Atom T.τ → ℤ} (hr0 : Realizes T g0 y0) {y : Atom T.τ → ℤ}
    (he : ∀ e : EdgeIdx T, edgeWt T e.1 ≤ y (edgeDst T e.1) - y (edgeSrc T e.1))
    (j : Fin (n0 - 1)) (a b : GapAtom T.τ j) : T.ord j a b = true ↔ y a.1 ≤ y b.1 := by
  rw [hr0.ordIff j a b]; constructor
  · intro hle; rcases eq_or_lt_of_le hle with heq | hlt
    · by_cases hab : a.1 = b.1
      · rw [hab]
      · have h1 := he ⟨⟨⟨0, by omega⟩, j, a, b⟩, hab, (hr0.ordIff j a b).mpr (by omega), (hr0.ordIff j b a).mpr (by omega)⟩
        simp only [edgeWt, edgeSrc, edgeDst] at h1; omega
    · have := edges_preserve_strict hr0 he hlt; omega
  · intro hle; by_contra hgt; push Not at hgt; have := edges_preserve_strict hr0 he hgt; omega

lemma edges_dreach_gap {m0 M dv : ℕ} {T : CombType d n0} {g0 : HGrid m0 n0}
    {y0 : Atom T.τ → ℤ} (hr0 : Realizes T g0 y0) (vEq : Atom T.τ ≃ Fin (dv + 1)) (eEq : EdgeIdx T ≃ Fin M)
    {j : Fin (n0 - 1)} {a b : GapAtom T.τ j} (hle : y0 a.1 ≤ y0 b.1) :
    DReach (fun k => vEq (edgeSrc T (eEq.symm k).1)) (fun k => vEq (edgeDst T (eEq.symm k).1)) (vEq a.1) (vEq b.1) := by
  have htrans : ∀ {u v w : Fin (dv + 1)},
      DReach (fun k => vEq (edgeSrc T (eEq.symm k).1)) (fun k => vEq (edgeDst T (eEq.symm k).1)) u v →
      DReach (fun k => vEq (edgeSrc T (eEq.symm k).1)) (fun k => vEq (edgeDst T (eEq.symm k).1)) v w →
      DReach (fun k => vEq (edgeSrc T (eEq.symm k).1)) (fun k => vEq (edgeDst T (eEq.symm k).1)) u w := fun h1 h2 => by
    induction h1 with
    | refl _ => exact h2
    | step k hs hd _ ih' => exact DReach.step k hs hd (ih' h2)
  have hnat : ∀ (n : ℕ) (a b : GapAtom T.τ j), (y0 b.1 - y0 a.1).toNat = n → y0 a.1 ≤ y0 b.1 →
      DReach (fun k => vEq (edgeSrc T (eEq.symm k).1)) (fun k => vEq (edgeDst T (eEq.symm k).1)) (vEq a.1) (vEq b.1) := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hdiff hle'; rcases eq_or_lt_of_le hle' with heq | hlt
      · by_cases hab : a.1 = b.1
        · rw [hab]; exact DReach.refl _
        · let e : EdgeIdx T := ⟨⟨⟨0, by omega⟩, j, a, b⟩, hab, (hr0.ordIff j a b).mpr (by omega), (hr0.ordIff j b a).mpr (by omega)⟩
          exact DReach.step (eEq e) (by simp [e, edgeSrc]) (by simp [e, edgeDst]) (DReach.refl _)
      · rcases gap_exists_consec_pred hr0 hlt with ⟨x, hax, hcon⟩
        have hxb_lt := isConsec_lt hr0 hcon; have hprev := ih (y0 x.1 - y0 a.1).toNat (by omega) a x rfl hax
        let e : EdgeIdx T := ⟨⟨⟨2, by omega⟩, j, x, b⟩, hcon⟩
        exact htrans hprev (DReach.step (eEq e) (by simp [e, edgeSrc]) (by simp [e, edgeDst]) (DReach.refl _))
  exact hnat (y0 b.1 - y0 a.1).toNat a b rfl hle

lemma atom_in_some_gap (hn : 2 ≤ n0) {τ : Fin n0 → Fin (d + 1)} (a : Atom τ) :
    ∃ j : Fin (n0 - 1), inGap j a = true := by
  rcases a with _ | (_ | ⟨c, k⟩)
  · exact ⟨⟨0, by omega⟩, rfl⟩
  · exact ⟨⟨0, by omega⟩, rfl⟩
  · by_cases hlt : c.val < n0 - 1
    · exact ⟨⟨c.val, hlt⟩, by simp [inGap]⟩
    · exact ⟨⟨n0 - 2, by omega⟩, by simp [inGap]; omega⟩

lemma exists_gridOfY {m0 m : ℕ} {T : CombType d n0} {g0 : HGrid m0 n0}
    {y0 : Atom T.τ → ℤ} (hr0 : Realizes T g0 y0) (hm0 : 2 ≤ m0) (hn : 2 ≤ n0)
    (hm : 2 ≤ m) {y : Atom T.τ → ℤ} (hvy : ValidY T m y) : ∃ g : HGrid m n0, Realizes T g y := by
  have hord := edges_preserve_ord hr0 hvy.2.2
  have htp_bd : ∀ (c : Fin n0) (k : Fin (T.τ c).val), 0 < y (aTP c k) ∧ y (aTP c k) < (m - 1 : ℤ) := fun c k => by
    rcases atom_in_some_gap hn (aTP c k) with ⟨j, hj⟩; have hb0 := hr0.tpBd c k
    have h1 := edges_preserve_strict hr0 hvy.2.2 (j := j) (a := ⟨aTop, rfl⟩) (b := ⟨aTP c k, hj⟩) (by dsimp; rw [hr0.top]; omega)
    have h2 := edges_preserve_strict hr0 hvy.2.2 (j := j) (a := ⟨aTP c k, hj⟩) (b := ⟨aBot, rfl⟩) (by dsimp; rw [hr0.bot]; omega)
    dsimp at h1 h2; rw [hvy.1] at h1; rw [hvy.2.1] at h2; omega
  have htp_mono : ∀ c : Fin n0, StrictMono (fun k : Fin (T.τ c).val => y (aTP c k)) := fun c k1 k2 hlt => by
    rcases atom_in_some_gap hn (aTP c k1) with ⟨j, hj1⟩
    have h1 := edges_preserve_strict hr0 hvy.2.2 (j := j) (a := ⟨aTP c k1, hj1⟩) (b := ⟨aTP c k2, hj1⟩) (hr0.tpMono c hlt)
    dsimp at h1 ⊢; omega
  let vvY (i : ℕ) (c : Fin n0) : ℤ :=
    boolSign (T.v0 c) * (-1 : ℤ) ^ ((univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ (i : ℤ)).card)
  have hvvY_pm : ∀ i c, vvY i c = 1 ∨ vvY i c = -1 := fun i c => by
    unfold vvY
    rcases boolSign_pm (T.v0 c) with h | h <;>
    rcases neg_one_pow_eq_or ℤ ((univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ (i : ℤ)).card) with h2 | h2 <;> simp [h, h2]
  have hvvY_on_consec : ∀ (j : Fin (n0 - 1)) (a b : GapAtom T.τ j), isConsec T j a b →
      ∀ (c : Fin n0) (hc : c.val = j.val ∨ c.val = j.val + 1) (i : ℕ), y a.1 ≤ (i : ℤ) → (i : ℤ) < y b.1 → vvY i c = vSign T j c hc a := by
    intro j a b hcon c hc i hi1 hi2; unfold vvY vSign; congr 3
    ext k; simp only [mem_filter, mem_univ, true_and, hord j]
    refine ⟨fun hle => by_contra fun hgt => ?_, fun hle => by omega⟩
    rcases hcon.2.2 ⟨aTP c k, by simp [inGap, hc]⟩ ((hord j _ _).mpr (by dsimp; omega)) ((hord j _ _).mpr (by dsimp; omega)) with h1 | h2
    · have := (hord j _ _).mp h1; dsimp at this; omega
    · have := (hord j _ _).mp h2; dsimp at this; omega
  let etaY : ℕ → Fin (n0 - 1) → ℤ := fun i j =>
    Nat.rec (boolSign (T.η0 j)) (fun r prev => prev + vvY r ⟨j.val + 1, by omega⟩ - vvY r ⟨j.val, by omega⟩) i
  have hetaY_agree : ∀ (j : Fin (n0 - 1)) (n : ℕ) (a : GapAtom T.τ j), (y0 a.1).toNat = n →
      etaY (y a.1).toNat j = g0.eta (y0 a.1).toNat j.val ∧ ∀ i, i ≤ (y a.1).toNat → etaY i j = 1 ∨ etaY i j = -1 := fun j n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha_n; have ha_bd0 := realizes_atom_bounds hr0 hm0 a.1
      have ha_nn : 0 ≤ y a.1 := by have := (hord j ⟨aTop, rfl⟩ a).mp ((hr0.ordIff j ⟨aTop, rfl⟩ a).mpr (by rw [hr0.top]; omega)); rwa [hvy.1] at this
      by_cases h0 : y0 a.1 = 0
      · have hya0 : y a.1 = 0 := by
          have h1 := (hord j ⟨aTop, rfl⟩ a).mp ((hr0.ordIff j ⟨aTop, rfl⟩ a).mpr (by rw [hr0.top, h0]))
          have h2 := (hord j a ⟨aTop, rfl⟩).mp ((hr0.ordIff j a ⟨aTop, rfl⟩).mpr (by rw [hr0.top, h0]))
          rw [hvy.1] at h1 h2; omega
        rw [hya0, h0]; exact ⟨by simpa [etaY] using (hr0.eta0 j).symm, fun i hi => by have hi0 : i = 0 := (by omega); subst hi0; exact boolSign_pm (T.η0 j)⟩
      · rcases gap_exists_consec_pred hr0 (a := ⟨aTop, rfl⟩) (b := a) (by rw [hr0.top]; omega) with ⟨x, _, hcon⟩
        have hx_bd0 := realizes_atom_bounds hr0 hm0 x.1; have hxa_lt0 := isConsec_lt hr0 hcon
        have hx_nn : 0 ≤ y x.1 := by have := (hord j ⟨aTop, rfl⟩ x).mp ((hr0.ordIff j ⟨aTop, rfl⟩ x).mpr (by rw [hr0.top]; omega)); rwa [hvy.1] at this
        have hxa_lt : y x.1 + 1 ≤ y a.1 := by have h1 := hvy.2.2 ⟨⟨⟨2, by omega⟩, j, x, a⟩, hcon⟩; simp only [edgeWt, edgeSrc, edgeDst] at h1; omega
        rcases ih (y0 x.1).toNat (by omega) x rfl with ⟨hprev_eq, hprev_pm⟩
        by_cases hfl : isFlipConsec T j x
        · have hdiff0 := realizes_flip_diff_one hr0 hm0 hcon hfl
          have hdiff : y a.1 - y x.1 = 1 := by have hup := hvy.2.2 ⟨⟨⟨1, by omega⟩, j, x, a⟩, hcon, hfl⟩; simp only [edgeWt, edgeSrc, edgeDst] at hup; omega
          have htoNat : (y a.1).toNat = (y x.1).toNat + 1 := by omega
          have htoNat0 : (y0 a.1).toNat = (y0 x.1).toNat + 1 := by omega
          have hstep_eq : etaY ((y x.1).toNat + 1) j = g0.eta ((y0 x.1).toNat + 1) j.val := by
            change etaY (y x.1).toNat j + vvY (y x.1).toNat ⟨j.val + 1, by omega⟩ - vvY (y x.1).toNat ⟨j.val, by omega⟩ = _
            rw [hprev_eq, hvvY_on_consec j x a hcon ⟨j.val, by omega⟩ (Or.inl rfl) (y x.1).toNat (by omega) (by omega),
                hvvY_on_consec j x a hcon ⟨j.val + 1, by omega⟩ (Or.inr rfl) (y x.1).toNat (by omega) (by omega)]
            have hf0 := g0.face_sum (i := (y0 x.1).toNat) (j := j.val) (by omega) (by omega)
            rw [realizes_vv_on_consec hr0 hcon (c := ⟨j.val, by omega⟩) (Or.inl rfl) (i := (y0 x.1).toNat) (by omega) (by omega) (by omega),
                realizes_vv_on_consec hr0 hcon (c := ⟨j.val + 1, by omega⟩) (Or.inr rfl) (i := (y0 x.1).toNat) (by omega) (by omega) (by omega)] at hf0; omega
          refine ⟨by rw [htoNat, htoNat0]; exact hstep_eq, fun i hi => if hle : i ≤ (y x.1).toNat then hprev_pm i hle
            else by rw [show i = (y a.1).toNat by omega, htoNat, hstep_eq, ← htoNat0]; exact g0.eta_pm (by omega) (by omega)⟩
        · have hveq : vSign T j ⟨j.val, by omega⟩ (Or.inl rfl) x = vSign T j ⟨j.val + 1, by omega⟩ (Or.inr rfl) x := by_contra hfl
          have hconst_y : ∀ k, (y x.1).toNat ≤ k → k ≤ (y a.1).toNat → etaY k j = etaY (y x.1).toNat j := fun k hk1 hk2 => by
            induction k with
            | zero => rw [show (y x.1).toNat = 0 by omega]
            | succ k ihk =>
              rcases eq_or_lt_of_le hk1 with heq | hlt
              · rw [← heq]
              · change etaY k j + vvY k ⟨j.val + 1, by omega⟩ - vvY k ⟨j.val, by omega⟩ = _
                rw [ihk (by omega) (by omega), hvvY_on_consec j x a hcon ⟨j.val, by omega⟩ (Or.inl rfl) k (by omega) (by omega),
                    hvvY_on_consec j x a hcon ⟨j.val + 1, by omega⟩ (Or.inr rfl) k (by omega) (by omega), hveq]; ring
          have hconst_0 : ∀ k, (y0 x.1).toNat ≤ k → k ≤ (y0 a.1).toNat → g0.eta k j.val = g0.eta (y0 x.1).toNat j.val := fun k hk1 hk2 => by
            induction k with
            | zero => rw [show (y0 x.1).toNat = 0 by omega]
            | succ k ihk =>
              rcases eq_or_lt_of_le hk1 with heq | hlt
              · rw [← heq]
              · have hf0 := g0.face_sum (i := k) (j := j.val) (by omega) (by omega)
                have hprev0 := ihk (by omega) (by omega)
                rw [realizes_vv_on_consec hr0 hcon (c := ⟨j.val, by omega⟩) (Or.inl rfl) (i := k) (by omega) (by omega) (by omega),
                    realizes_vv_on_consec hr0 hcon (c := ⟨j.val + 1, by omega⟩) (Or.inr rfl) (i := k) (by omega) (by omega) (by omega), hveq] at hf0; omega
          refine ⟨by rw [hconst_y _ (by omega) (le_refl _), hconst_0 _ (by omega) (le_refl _), hprev_eq],
            fun i hi => if hle : i ≤ (y x.1).toNat then hprev_pm i hle else by rw [hconst_y i (by omega) hi]; exact hprev_pm _ (le_refl _)⟩
  have hetaY_pm : ∀ (i : ℕ) (j : Fin (n0 - 1)), i < m → etaY i j = 1 ∨ etaY i j = -1 := fun i j hi => by
    have hbot := (hetaY_agree j (y0 aBot).toNat ⟨aBot, rfl⟩ rfl).2; rw [hvy.2.1] at hbot; exact hbot i (by omega)
  let hf : Fin m × Fin n0 → ℤ := fun u =>
    (∑ r : Fin u.1.val, vvY r.val ⟨0, by omega⟩) + (∑ j : Fin u.2.val, etaY u.1.val ⟨j.val, by have := u.2.isLt; omega⟩)
  have hhoriz : ∀ (i : Fin m) (j : ℕ) (hj : j + 1 < n0), hf (i, ⟨j + 1, hj⟩) - hf (i, ⟨j, by omega⟩) = etaY i.val ⟨j, by omega⟩ :=
    fun i j hj => by simp only [hf, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; ring
  have hvert : ∀ (i : ℕ) (hi : i + 1 < m) (c : ℕ) (hc : c < n0), hf (⟨i + 1, hi⟩, ⟨c, hc⟩) - hf (⟨i, by omega⟩, ⟨c, hc⟩) = vvY i ⟨c, hc⟩ :=
    fun i hi c hc => by
      induction c with
      | zero => simp only [hf, univ_eq_empty, sum_empty, add_zero, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]; ring
      | succ c ih =>
        have := ih (by omega); have := hhoriz ⟨i, by omega⟩ c hc; have := hhoriz ⟨i + 1, hi⟩ c hc
        have : etaY (i + 1) ⟨c, by omega⟩ = etaY i ⟨c, by omega⟩ + vvY i ⟨c + 1, hc⟩ - vvY i ⟨c, by omega⟩ := rfl; linarith
  let g : HGrid m n0 := HGrid.ofSteps hf
    (fun ⟨⟨i, hi⟩, ⟨c, hc⟩⟩ h1 h2 => by simp only at h1 h2; subst h1; subst h2; simp [hf])
    (fun i j hj => by rw [hhoriz i j hj]; exact hetaY_pm i.val ⟨j, by omega⟩ i.isLt)
    (fun i hi c => by rw [hvert i hi c.val c.isLt]; exact hvvY_pm i c)
  have hg_eta : ∀ (i : ℕ) (j : Fin (n0 - 1)), i < m → g.eta i j.val = etaY i j := fun i j hi => by
    rw [g.eta_eq hi (by omega : j.val + 1 < n0)]
    simpa [HGrid.val, g, HGrid.ofSteps, hi, show j.val < n0 by omega, show j.val + 1 < n0 by omega] using hhoriz ⟨i, hi⟩ j.val (by omega)
  have hg_vv : ∀ (i : ℕ) (c : Fin n0), i + 1 < m → g.vv i c.val = vvY i c := fun i c hi => by
    rw [g.vv_eq hi c.isLt]; simpa [HGrid.val, g, HGrid.ofSteps, hi, show i < m by omega, c.isLt] using hvert i hi c.val c.isLt
  refine ⟨g, hvy.1, hvy.2.1, fun j => by rw [hg_eta 0 j (by omega)]; rfl, fun c => ?_, htp_bd, htp_mono, fun c i hi1 hi2 => ?_, hord⟩
  · rw [hg_vv 0 c (by omega)]
    have hem : (univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ (0 : ℤ)) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; have := (htp_bd c k).1; omega
    simp [vvY, hem]
  · rw [hg_vv (i - 1) c (by omega), hg_vv i c hi2]
    let S0 := univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ ((i - 1 : ℕ) : ℤ)
    let S1 := univ.filter fun k : Fin (T.τ c).val => y (aTP c k) ≤ (i : ℤ)
    constructor
    · intro hne; by_contra hno; push Not at hno
      have hSe : S1 = S0 := by ext k; simp only [S1, S0, mem_filter, mem_univ, true_and]; exact ⟨fun h => by_contra fun _ => hno k (by omega), fun _ => by omega⟩
      apply hne; unfold vvY; change _ * (-1 : ℤ) ^ S0.card = _ * (-1 : ℤ) ^ S1.card; rw [hSe]
    · rintro ⟨k0, hk0⟩
      have hS1 : S1 = insert k0 S0 := by
        ext k; simp only [S1, S0, mem_filter, mem_univ, true_and, mem_insert]
        exact ⟨fun hle => (eq_or_lt_of_le hle).elim (fun heq => Or.inl ((htp_mono c).injective (heq.trans hk0.symm))) (fun _ => Or.inr (by omega)),
               fun h => h.elim (fun h => h ▸ by omega) (fun _ => by omega)⟩
      unfold vvY; change boolSign (T.v0 c) * (-1 : ℤ) ^ S0.card ≠ boolSign (T.v0 c) * (-1 : ℤ) ^ S1.card
      rw [hS1, card_insert_of_notMem (by simp only [S0, mem_filter, mem_univ, true_and, hk0]; omega), pow_succ]
      rcases boolSign_pm (T.v0 c) with h | h <;> rcases neg_one_pow_eq_or ℤ S0.card with h2 | h2 <;> simp [h, h2]

lemma realizes_eta_agree {m0 m : ℕ} {T : CombType d n0} {g0 : HGrid m0 n0} {g : HGrid m n0}
    {y0 y : Atom T.τ → ℤ} (hr0 : Realizes T g0 y0) (hr : Realizes T g y)
    (hm0 : 2 ≤ m0) (hm : 2 ≤ m) (j : Fin (n0 - 1)) (a : GapAtom T.τ j) :
    g.eta (y a.1).toNat j.val = g0.eta (y0 a.1).toNat j.val := by
  have hind : ∀ (n : ℕ) (a : GapAtom T.τ j), (y0 a.1).toNat = n → g.eta (y a.1).toNat j.val = g0.eta (y0 a.1).toNat j.val := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha_n; have ha_bd0 := realizes_atom_bounds hr0 hm0 a.1; have ha_bd := realizes_atom_bounds hr hm a.1
      by_cases h0 : y0 a.1 = 0
      · have hya0 : y a.1 = 0 := by
          have h1 := (hr.ordIff j ⟨aTop, rfl⟩ a).mp ((hr0.ordIff j ⟨aTop, rfl⟩ a).mpr (by rw [hr0.top, h0]))
          have h2 := (hr.ordIff j a ⟨aTop, rfl⟩).mp ((hr0.ordIff j a ⟨aTop, rfl⟩).mpr (by rw [hr0.top, h0]))
          rw [hr.top] at h1 h2; omega
        rw [hya0, h0, Int.toNat_zero, hr.eta0 j, hr0.eta0 j]
      · rcases gap_exists_consec_pred hr0 (a := ⟨aTop, rfl⟩) (b := a) (by rw [hr0.top]; omega) with ⟨x, _, hcon⟩
        have hx_bd0 := realizes_atom_bounds hr0 hm0 x.1; have hx_bd := realizes_atom_bounds hr hm x.1
        have hxa_lt0 := isConsec_lt hr0 hcon; have hxa_lt := isConsec_lt hr hcon
        have hprev := ih (y0 x.1).toNat (by omega) x rfl
        by_cases hfl : isFlipConsec T j x
        · have hd0 := realizes_flip_diff_one hr0 hm0 hcon hfl; have hd := realizes_flip_diff_one hr hm hcon hfl
          have ht0 : (y0 a.1).toNat = (y0 x.1).toNat + 1 := by omega
          have ht : (y a.1).toNat = (y x.1).toNat + 1 := by omega
          have hf0 := g0.face_sum (i := (y0 x.1).toNat) (j := j.val) (by omega) (by omega)
          have hf := g.face_sum (i := (y x.1).toNat) (j := j.val) (by omega) (by omega)
          rw [realizes_vv_on_consec hr hcon (c := ⟨j.val, by omega⟩) (Or.inl rfl) (i := (y x.1).toNat) (by omega) (by omega) (by omega),
              realizes_vv_on_consec hr hcon (c := ⟨j.val + 1, by omega⟩) (Or.inr rfl) (i := (y x.1).toNat) (by omega) (by omega) (by omega)] at hf
          rw [realizes_vv_on_consec hr0 hcon (c := ⟨j.val, by omega⟩) (Or.inl rfl) (i := (y0 x.1).toNat) (by omega) (by omega) (by omega),
              realizes_vv_on_consec hr0 hcon (c := ⟨j.val + 1, by omega⟩) (Or.inr rfl) (i := (y0 x.1).toNat) (by omega) (by omega) (by omega)] at hf0
          rw [ht, ht0]; omega
        · have hveq : vSign T j ⟨j.val, by omega⟩ (Or.inl rfl) x = vSign T j ⟨j.val + 1, by omega⟩ (Or.inr rfl) x := by_contra hfl
          have hconst : ∀ {m' : ℕ} (g' : HGrid m' n0) (y' : Atom T.τ → ℤ), Realizes T g' y' →
              y' x.1 < y' a.1 → 0 ≤ y' x.1 → y' a.1 ≤ (m' - 1 : ℤ) → g'.eta (y' a.1).toNat j.val = g'.eta (y' x.1).toNat j.val :=
            fun g' y' hr' hlt' hnn' hle' => by
              suffices ∀ k, (y' x.1).toNat ≤ k → k ≤ (y' a.1).toNat → g'.eta k j.val = g'.eta (y' x.1).toNat j.val from this _ (by omega) (le_refl _)
              intro k hk1 hk2; induction k with
              | zero => rw [show (y' x.1).toNat = 0 by omega]
              | succ k ihk =>
                rcases eq_or_lt_of_le hk1 with heq | hlt
                · rw [← heq]
                · have hf' := g'.face_sum (i := k) (j := j.val) (by omega) (by omega); have hpr := ihk (by omega) (by omega)
                  rw [realizes_vv_on_consec hr' hcon (c := ⟨j.val, by omega⟩) (Or.inl rfl) (i := k) (by omega) (by omega) (by omega),
                      realizes_vv_on_consec hr' hcon (c := ⟨j.val + 1, by omega⟩) (Or.inr rfl) (i := k) (by omega) (by omega) (by omega), hveq] at hf'; omega
          rw [hconst g y hr hxa_lt hx_bd.1 ha_bd.2, hconst g0 y0 hr0 hxa_lt0 hx_bd0.1 ha_bd0.2, hprev]
  exact hind (y0 a.1).toNat a rfl

lemma realizes_unifColGap_iff {m0 m : ℕ} {T : CombType d n0}
    {g0 : HGrid m0 n0} {g : HGrid m n0} {y0 y : Atom T.τ → ℤ}
    (hr0 : Realizes T g0 y0) (hr : Realizes T g y) (hm0 : 2 ≤ m0) (hm : 2 ≤ m) (j : ℕ) (s : ℤ) :
    g.isUnifColGap j s ↔ g0.isUnifColGap j s := by
  have hchar : ∀ {m' : ℕ} (g' : HGrid m' n0) (y' : Atom T.τ → ℤ), Realizes T g' y' → 2 ≤ m' →
      (g'.isUnifColGap j s ↔ ∃ hj : j + 1 < n0, (s = 1 ∨ s = -1) ∧ boolSign (T.η0 ⟨j, by omega⟩) = s ∧
        ∀ a b : GapAtom T.τ ⟨j, by omega⟩, isConsec T ⟨j, by omega⟩ a b → ¬ isFlipConsec T ⟨j, by omega⟩ a) :=
    fun g' y' hr' hm' => ⟨fun ⟨hj, hs, hall⟩ =>
      ⟨hj, hs, by rw [← hr'.eta0 ⟨j, by omega⟩]; exact hall 0 (by omega), fun a b hcon hfl => by
        have hab_lt := isConsec_lt hr' hcon; have hab_bd := realizes_atom_bounds hr' hm' a.1; have hbb_bd := realizes_atom_bounds hr' hm' b.1
        have hf := g'.face_sum (i := (y' a.1).toNat) (j := j) (by omega) hj
        rw [hall (y' a.1).toNat (by omega), hall ((y' a.1).toNat + 1) (by omega),
            realizes_vv_on_consec hr' hcon (c := ⟨j, by omega⟩) (Or.inl rfl) (i := (y' a.1).toNat) (by omega) (by omega) (by omega),
            realizes_vv_on_consec hr' hcon (c := ⟨j + 1, hj⟩) (Or.inr rfl) (i := (y' a.1).toNat) (by omega) (by omega) (by omega)] at hf
        apply hfl; dsimp only [isFlipConsec]; omega⟩,
      fun ⟨hj, hs, h0, hnofl⟩ => ⟨hj, hs, fun i hi => by
        induction i with
        | zero => rw [hr'.eta0 ⟨j, by omega⟩, h0]
        | succ i ih =>
          have hprev := ih (by omega); have hf := g'.face_sum (i := i) (j := j) hi hj
          let S : Finset (GapAtom T.τ ⟨j, by omega⟩) := univ.filter fun a => y' a.1 ≤ (i : ℤ)
          rcases exists_max_image S (fun a => y' a.1) ⟨⟨aTop, rfl⟩, mem_filter.mpr ⟨mem_univ _, by rw [hr'.top]; omega⟩⟩ with ⟨a, haS, hamax⟩
          have ha_le : y' a.1 ≤ (i : ℤ) := (mem_filter.mp haS).2
          let Tset : Finset (GapAtom T.τ ⟨j, by omega⟩) := univ.filter fun b => y' a.1 < y' b.1
          rcases exists_min_image Tset (fun b => y' b.1) ⟨⟨aBot, rfl⟩, mem_filter.mpr ⟨mem_univ _, by rw [hr'.bot]; omega⟩⟩ with ⟨b, hbT, hbmin⟩
          have hab : y' a.1 < y' b.1 := (mem_filter.mp hbT).2
          have hib : (i : ℤ) < y' b.1 := by_contra fun hle => by have := hamax b (mem_filter.mpr ⟨mem_univ _, by omega⟩); omega
          have hcon : isConsec T ⟨j, by omega⟩ a b := by
            refine ⟨(hr'.ordIff _ a b).mpr (by omega), ?_, fun x hax hxb => ?_⟩
            · cases hord : T.ord ⟨j, by omega⟩ b a
              · rfl
              · have := (hr'.ordIff _ b a).mp hord; omega
            · have h1 := (hr'.ordIff _ a x).mp hax; have h2 := (hr'.ordIff _ x b).mp hxb
              by_cases hgt : y' a.1 < y' x.1
              · right; have := hbmin x (mem_filter.mpr ⟨mem_univ _, hgt⟩); exact (hr'.ordIff _ b x).mpr (by omega)
              · left; exact (hr'.ordIff _ x a).mpr (by omega)
          have hveq : vSign T ⟨j, by omega⟩ ⟨j, by omega⟩ (Or.inl rfl) a = vSign T ⟨j, by omega⟩ ⟨j + 1, hj⟩ (Or.inr rfl) a := by_contra (hnofl a b hcon)
          rw [realizes_vv_on_consec hr' hcon (c := ⟨j, by omega⟩) (Or.inl rfl) (i := i) ha_le hib hi,
              realizes_vv_on_consec hr' hcon (c := ⟨j + 1, hj⟩) (Or.inr rfl) (i := i) ha_le hib hi, hveq, hprev] at hf; omega⟩⟩
  rw [hchar g y hr hm, hchar g0 y0 hr0 hm0]

lemma realizes_extCount_eq {m0 m : ℕ} {T : CombType d n0}
    {g0 : HGrid m0 n0} {g : HGrid m n0} {y0 y : Atom T.τ → ℤ}
    (hr0 : Realizes T g0 y0) (hr : Realizes T g y) (hm0 : 2 ≤ m0) (hm : 2 ≤ m) (hn : 2 ≤ n0) :
    g.extCount = g0.extCount := by
  let Tag (c : Fin n0) := Option (Option (Fin (T.τ c).val))
  let rowOf {m' : ℕ} (y' : Atom T.τ → ℤ) (c : Fin n0) : Tag c → ℕ
    | none => 0
    | some none => m' - 1
    | some (some k) => (y' (aTP c k)).toNat
  have hrow_lt : ∀ {m' : ℕ} (g' : HGrid m' n0) (y' : Atom T.τ → ℤ), Realizes T g' y' → 2 ≤ m' → ∀ c t, rowOf (m' := m') y' c t < m' :=
    fun _ _ hr' hm' c t => by rcases t with _ | (_ | k) <;> dsimp [rowOf] <;> [omega; omega; (have := hr'.tpBd c k; omega)]
  have hrow_inj : ∀ {m' : ℕ} (g' : HGrid m' n0) (y' : Atom T.τ → ℤ), Realizes T g' y' → 2 ≤ m' → ∀ c, Function.Injective (rowOf (m' := m') y' c) :=
    fun _ _ hr' hm' c t1 t2 heq => by
      rcases t1 with _ | (_ | k1) <;> rcases t2 with _ | (_ | k2) <;> dsimp [rowOf] at heq
      · rfl
      · omega
      · have := hr'.tpBd c k2; omega
      · omega
      · rfl
      · have := hr'.tpBd c k2; omega
      · have := hr'.tpBd c k1; omega
      · have := hr'.tpBd c k1; omega
      · have := hr'.tpBd c k1; have := hr'.tpBd c k2
        exact congrArg (some ∘ some) ((hr'.tpMono c).injective (by omega))
  have hrow_cover : ∀ {m' : ℕ} (g' : HGrid m' n0) (y' : Atom T.τ → ℤ), Realizes T g' y' → 2 ≤ m' →
      ∀ u : Fin m' × Fin n0, g'.isExt u → ∃ t : Tag u.2, rowOf (m' := m') y' u.2 t = u.1.val := fun {m'} g' y' hr' hm' ⟨⟨i, hi⟩, c⟩ hext => by
    by_cases h0 : i = 0
    · exact ⟨none, h0.symm⟩
    · by_cases hlast : i = m' - 1
      · exact ⟨some none, hlast.symm⟩
      · have hne : g'.vv (i - 1) c.val ≠ g'.vv i c.val := by
          rcases (g'.isExt_iff hm' hn hi c.isLt).mp hext with ⟨_, hvm⟩ | ⟨_, hvm⟩ <;> rw [hvm.1 (by omega), hvm.2 (by omega)] <;> norm_num
        rcases (hr'.vtpIff c i (by omega) (by omega)).mp hne with ⟨k, hk⟩; exact ⟨some (some k), by dsimp [rowOf]; omega⟩
  have htag_ext_iff : ∀ (c : Fin n0) (t : Tag c),
      g.isExt (⟨rowOf (m' := m) y c t, hrow_lt g y hr hm c t⟩, c) ↔ g0.isExt (⟨rowOf (m' := m0) y0 c t, hrow_lt g0 y0 hr0 hm0 c t⟩, c) := by
    intro c t; rw [g.isExt_iff hm hn (hrow_lt g y hr hm c t) c.isLt, g0.isExt_iff hm0 hn (hrow_lt g0 y0 hr0 hm0 c t) c.isLt]
    have heta_eq : ∀ (j : Fin (n0 - 1)), c.val = j.val ∨ c.val = j.val + 1 →
        g.eta (rowOf (m' := m) y c t) j.val = g0.eta (rowOf (m' := m0) y0 c t) j.val := fun j hcj => by
      rcases t with _ | (_ | k)
      · exact (hr.eta0 j).trans (hr0.eta0 j).symm
      · have h := realizes_eta_agree hr0 hr hm0 hm j ⟨aBot, rfl⟩; rw [hr.bot, hr0.bot] at h; simpa [rowOf] using h
      · simpa [rowOf] using realizes_eta_agree hr0 hr hm0 hm j ⟨aTP c k, by simp [inGap, hcj]⟩
    have hHMin : g.isHMin (rowOf (m' := m) y c t) c.val ↔ g0.isHMin (rowOf (m' := m0) y0 c t) c.val :=
      and_congr (forall_congr' fun hc0 => by rw [heta_eq ⟨c.val - 1, by omega⟩ (Or.inr (by dsimp; omega))])
        (forall_congr' fun hcn => by rw [heta_eq ⟨c.val, by omega⟩ (Or.inl rfl)])
    have hHMax : g.isHMax (rowOf (m' := m) y c t) c.val ↔ g0.isHMax (rowOf (m' := m0) y0 c t) c.val :=
      and_congr (forall_congr' fun hc0 => by rw [heta_eq ⟨c.val - 1, by omega⟩ (Or.inr (by dsimp; omega))])
        (forall_congr' fun hcn => by rw [heta_eq ⟨c.val, by omega⟩ (Or.inl rfl)])
    have hVMin_Max : (g.isVMin (rowOf (m' := m) y c t) c.val ↔ g0.isVMin (rowOf (m' := m0) y0 c t) c.val) ∧
        (g.isVMax (rowOf (m' := m) y c t) c.val ↔ g0.isVMax (rowOf (m' := m0) y0 c t) c.val) := by
      rcases t with _ | (_ | k)
      · simp only [rowOf, HGrid.isVMin, HGrid.isVMax, Nat.not_lt_zero, IsEmpty.forall_iff, true_and,
          show 0 + 1 < m by omega, show 0 + 1 < m0 by omega, forall_true_left, hr.v0 c, hr0.v0 c, and_self]
      · have hv_last : ∀ {m' : ℕ} (g' : HGrid m' n0) (y' : Atom T.τ → ℤ), Realizes T g' y' → 2 ≤ m' →
            g'.vv (m' - 2) c.val = boolSign (T.v0 c) * (-1 : ℤ) ^ (T.τ c).val := fun {m'} g' y' hr' hm' => by
          rw [realizes_vv_formula hr' c (by omega : m' - 2 + 1 < m')]
          have hall : (univ.filter fun k : Fin (T.τ c).val => y' (aTP c k) ≤ ((m' - 2 : ℕ) : ℤ)) = univ := by
            ext k; simp only [mem_filter, mem_univ, true_and, iff_true]; have := (hr'.tpBd c k).2; omega
          rw [hall, card_univ, Fintype.card_fin]
        simp only [rowOf, HGrid.isVMin, HGrid.isVMax, show 0 < m - 1 by omega, show 0 < m0 - 1 by omega, forall_true_left,
          show ¬ (m - 1 + 1 < m) by omega, show ¬ (m0 - 1 + 1 < m0) by omega, IsEmpty.forall_iff, and_true,
          show m - 1 - 1 = m - 2 by omega, show m0 - 1 - 1 = m0 - 2 by omega, hv_last g y hr hm, hv_last g0 y0 hr0 hm0, and_self]
      · have hcard_lt : ∀ s ≤ (T.τ c).val, (univ.filter fun r : Fin (T.τ c).val => r.val < s).card = s := fun s hs =>
          (card_bij (t := range s) (fun r _ => r.val) (fun r hr => mem_range.mpr (mem_filter.mp hr).2)
            (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, by have := mem_range.mp hi; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)).trans (card_range _)
        have hv_tp : ∀ {m' : ℕ} (g' : HGrid m' n0) (y' : Atom T.τ → ℤ), Realizes T g' y' → 2 ≤ m' →
            g'.vv ((y' (aTP c k)).toNat - 1) c.val = boolSign (T.v0 c) * (-1 : ℤ) ^ k.val ∧
            g'.vv (y' (aTP c k)).toNat c.val = boolSign (T.v0 c) * (-1 : ℤ) ^ (k.val + 1) := fun {m'} g' y' hr' hm' => by
          have hb := hr'.tpBd c k
          have heq1 : (univ.filter fun r : Fin (T.τ c).val => y' (aTP c r) ≤ (((y' (aTP c k)).toNat - 1 : ℕ) : ℤ)) =
              univ.filter fun r : Fin (T.τ c).val => r.val < k.val := by
            ext r; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun hle => by_contra fun hge => by have := (hr'.tpMono c).monotone (show k ≤ r by change k.val ≤ r.val; omega); omega,
                   fun hlt => by have := hr'.tpMono c (show r < k from hlt); dsimp at this; omega⟩
          have heq2 : (univ.filter fun r : Fin (T.τ c).val => y' (aTP c r) ≤ ((y' (aTP c k)).toNat : ℤ)) =
              univ.filter fun r : Fin (T.τ c).val => r.val < k.val + 1 := by
            ext r; simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun hle => by_contra fun hge => by have := hr'.tpMono c (show k < r by change k.val < r.val; omega); dsimp at this; omega,
                   fun hlt => by have := (hr'.tpMono c).monotone (show r ≤ k by change r.val ≤ k.val; omega); omega⟩
          exact ⟨by rw [realizes_vv_formula hr' c (by omega), heq1, hcard_lt k.val (by omega)],
                 by rw [realizes_vv_formula hr' c (by omega), heq2, hcard_lt (k.val + 1) (by omega)]⟩
        have hb1 := hr.tpBd c k; have hb0 := hr0.tpBd c k; have h1 := hv_tp g y hr hm; have h0 := hv_tp g0 y0 hr0 hm0
        simp only [rowOf, HGrid.isVMin, HGrid.isVMax, show 0 < (y (aTP c k)).toNat by omega, show 0 < (y0 (aTP c k)).toNat by omega,
          show (y (aTP c k)).toNat + 1 < m by omega, show (y0 (aTP c k)).toNat + 1 < m0 by omega, forall_true_left, h1.1, h1.2, h0.1, h0.2, and_self]
    rw [hHMin, hHMax, hVMin_Max.1, hVMin_Max.2]
  have hcard_eq : ∀ {m' : ℕ} (g' : HGrid m' n0) (y' : Atom T.τ → ℤ) (hr' : Realizes T g' y') (hm' : 2 ≤ m'),
      g'.extCount = (univ.filter fun p : Σ c : Fin n0, Tag c => g'.isExt (⟨rowOf (m' := m') y' p.1 p.2, hrow_lt g' y' hr' hm' p.1 p.2⟩, p.1)).card :=
    fun {m'} g' y' hr' hm' => by
      unfold HGrid.extCount; symm
      refine card_bij (fun p _ => (⟨rowOf (m' := m') y' p.1 p.2, hrow_lt g' y' hr' hm' p.1 p.2⟩, p.1))
        (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩) (fun ⟨c1, t1⟩ _ ⟨c2, t2⟩ _ heq => ?_) (fun u hu => ?_)
      · have hc : c1 = c2 := congrArg Prod.snd heq; subst hc
        exact Sigma.ext rfl (heq_of_eq (hrow_inj g' y' hr' hm' c1 (by simpa using congrArg (fun u : Fin _ × Fin n0 => u.1.val) heq)))
      · rcases hrow_cover g' y' hr' hm' u (mem_filter.mp hu).2 with ⟨t, ht⟩
        exact ⟨⟨u.2, t⟩, mem_filter.mpr ⟨mem_univ _, by convert (mem_filter.mp hu).2 using 1; exact Prod.ext (Fin.ext ht) rfl⟩, Prod.ext (Fin.ext ht) rfl⟩
  rw [hcard_eq g y hr hm, hcard_eq g0 y0 hr0 hm0]; congr 1; ext ⟨c, t⟩; simp only [mem_filter, mem_univ, true_and]; exact htag_ext_iff c t

/-! ## Section 2.3: Dual-Graph Tight-Path Bound, `theoremB` + `theoremU`, and Final Assembly -/

lemma DReachW_col_up {m n : ℕ} (g : HGrid m n) (x : Fin (n + 1)) (i1 i2 : Fin m) (hle : i1.val ≤ i2.val) :
    DReachW g (i2, x) (i1, x) 0 := by
  suffices h : ∀ (d : ℕ) (a b : Fin m), a.val + d = b.val → DReachW g (b, x) (a, x) 0 from h (i2.val - i1.val) i1 i2 (by omega)
  intro d; induction d with
  | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; exact DReachW.refl g _
  | succ d ih =>
    intro a b hab; let b' : Fin m := ⟨b.val - 1, by omega⟩
    have hst : DStep g (b, x) (b', x) 0 := Or.inr (Or.inr (Or.inr ⟨by simp [b']; omega, rfl, rfl⟩))
    simpa using (DReachW.step hst).trans (ih a b' (by simp [b']; omega))

def dualPt {m : ℕ} {T : CombType d n0} {g : HGrid m n0} {y : Atom T.τ → ℤ} (hr : Realizes T g y) (hm : 2 ≤ m) (hn : 2 ≤ n0) : Atom T.τ → DV m n0
  | none => (⟨0, by omega⟩, ⟨0, by omega⟩)
  | some none => (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
  | some (some ⟨c, k⟩) => (⟨(y (aTP c k)).toNat, by have := hr.tpBd c k; omega⟩, ⟨c.val, by omega⟩)

lemma dualPt_gap_bridge {m : ℕ} {T : CombType d n0} {g : HGrid m n0} {y : Atom T.τ → ℤ}
    (hr : Realizes T g y) (hm : 2 ≤ m) (hn : 2 ≤ n0) (j : Fin (n0 - 1)) (a : GapAtom T.τ j) :
    let pt : DV m n0 := (⟨(y a.1).toNat, by have := realizes_atom_bounds hr hm a.1; omega⟩, ⟨j.val + 1, by omega⟩)
    DReachW g (dualPt hr hm hn a.1) pt 0 ∧ DReachW g pt (dualPt hr hm hn a.1) 0 := by
  rcases a with ⟨_ | (_ | ⟨c, k⟩), ha⟩
  · simp only [dualPt, hr.top, Int.toNat_zero]; exact ⟨DReachW_row_horiz g (Or.inl rfl) _ _, DReachW_row_horiz g (Or.inl rfl) _ _⟩
  · simp only [dualPt, hr.bot, show (m - 1 : ℤ).toNat = m - 1 by omega]; exact ⟨DReachW_row_horiz g (Or.inr rfl) _ _, DReachW_row_horiz g (Or.inr rfl) _ _⟩
  · have hb := hr.tpBd c k
    have hvtp : g.isVTP (y (aTP c k)).toNat c.val := ⟨by omega, by omega, c.isLt, (hr.vtpIff c (y (aTP c k)).toNat (by omega) (by omega)).mpr ⟨k, by omega⟩⟩
    rcases of_decide_eq_true ha with hL | hR
    · exact ⟨DReachW.step (Or.inl ⟨rfl, by simp [dualPt, hL], Or.inr (Or.inr (by simp [dualPt]; exact hvtp)), rfl⟩),
             DReachW.step (Or.inr (Or.inl ⟨rfl, by simp [dualPt, hL], Or.inr (Or.inr (by simp [dualPt]; exact hvtp)), rfl⟩))⟩
    · rw [show dualPt hr hm hn (aTP c k) = (⟨(y (aTP c k)).toNat, by omega⟩, ⟨j.val + 1, by omega⟩) from Prod.ext rfl (Fin.ext hR)]
      exact ⟨DReachW.refl g _, DReachW.refl g _⟩

lemma edge_bwd_zero {m : ℕ} {T : CombType d n0} {g : HGrid m n0} {y : Atom T.τ → ℤ}
    (hr : Realizes T g y) (hm : 2 ≤ m) (hn : 2 ≤ n0) (e : EdgeIdx T) :
    DReachW g (dualPt hr hm hn (edgeDst T e.1)) (dualPt hr hm hn (edgeSrc T e.1)) 0 := by
  rcases e with ⟨⟨⟨k, hk⟩, j, a, b⟩, he⟩
  have hba := dualPt_gap_bridge hr hm hn j a; have hbb := dualPt_gap_bridge hr hm hn j b
  have ha_bd := realizes_atom_bounds hr hm a.1; have hb_bd := realizes_atom_bounds hr hm b.1
  match k, hk with
  | 0, _ =>
    have := (hr.ordIff j a b).mp he.2.1; have := (hr.ordIff j b a).mp he.2.2
    have heq : (y a.1).toNat = (y b.1).toNat := by omega
    have hpt : ((⟨(y b.1).toNat, by omega⟩, ⟨j.val + 1, by omega⟩) : DV m n0) = (⟨(y a.1).toNat, by omega⟩, ⟨j.val + 1, by omega⟩) := Prod.ext (Fin.ext heq.symm) rfl
    simpa [edgeSrc, edgeDst] using hbb.1.trans (hpt ▸ hba.2)
  | 1, _ =>
    have hdiff := realizes_flip_diff_one hr hm he.1 he.2
    have hfl : g.isFlip (y a.1).toNat j.val := g.isFlip_iff_vv.mpr ⟨by omega, by omega, by
      rw [realizes_vv_on_consec hr he.1 (c := ⟨j.val, by omega⟩) (Or.inl rfl) (i := (y a.1).toNat) (by omega) (by omega) (by omega),
          realizes_vv_on_consec hr he.1 (c := ⟨j.val + 1, by omega⟩) (Or.inr rfl) (i := (y a.1).toNat) (by omega) (by omega) (by omega)]; exact he.2⟩
    have hwt0 : vDownWt g (y a.1).toNat (j.val + 1) = 0 := by unfold vDownWt; simp [hfl, show 1 ≤ j.val + 1 by omega, show j.val + 1 < n0 by omega]
    have hst : DStep g (⟨(y a.1).toNat, by omega⟩, ⟨j.val + 1, by omega⟩) (⟨(y b.1).toNat, by omega⟩, ⟨j.val + 1, by omega⟩) 0 :=
      Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, rfl, hwt0.symm⟩))
    simpa [edgeSrc, edgeDst] using (hba.1.trans (DReachW.step hst)).trans hbb.2
  | 2, _ =>
    have := (hr.ordIff j a b).mp he.1
    simpa [edgeSrc, edgeDst] using (hbb.1.trans (DReachW_col_up g ⟨j.val + 1, by omega⟩ ⟨(y a.1).toNat, by omega⟩ ⟨(y b.1).toNat, by omega⟩ (by dsimp; omega))).trans hba.2

lemma edge_fwd_tight_le_one {m : ℕ} {T : CombType d n0} {g : HGrid m n0} {y : Atom T.τ → ℤ}
    (hr : Realizes T g y) (hm : 2 ≤ m) (hn : 2 ≤ n0) (e : EdgeIdx T)
    (htight : y (edgeDst T e.1) - y (edgeSrc T e.1) = edgeWt T e.1) :
    ∃ w ≤ 1, DReachW g (dualPt hr hm hn (edgeSrc T e.1)) (dualPt hr hm hn (edgeDst T e.1)) w := by
  rcases e with ⟨⟨⟨k, hk⟩, j, a, b⟩, he⟩
  have hba := dualPt_gap_bridge hr hm hn j a; have hbb := dualPt_gap_bridge hr hm hn j b
  have ha_bd := realizes_atom_bounds hr hm a.1; have hb_bd := realizes_atom_bounds hr hm b.1
  match k, hk with
  | 0, _ =>
    simp only [edgeSrc, edgeDst, edgeWt] at htight ⊢
    have hpt : ((⟨(y a.1).toNat, by omega⟩, ⟨j.val + 1, by omega⟩) : DV m n0) = (⟨(y b.1).toNat, by omega⟩, ⟨j.val + 1, by omega⟩) := Prod.ext (Fin.ext (by dsimp; omega)) rfl
    exact ⟨0, by omega, by simpa using hba.1.trans (hpt ▸ hbb.2)⟩
  | 1, _ =>
    simp only [edgeSrc, edgeDst, edgeWt] at htight ⊢
    exact ⟨0, by omega, by simpa using (hbb.1.trans (DReachW_col_up g ⟨j.val + 1, by omega⟩ ⟨(y a.1).toNat, by omega⟩ ⟨(y b.1).toNat, by omega⟩ (by dsimp; omega))).trans hba.2⟩
  | 2, _ =>
    simp only [edgeSrc, edgeDst, edgeWt] at htight ⊢
    have hst : DStep g (⟨(y a.1).toNat, by omega⟩, ⟨j.val + 1, by omega⟩) (⟨(y b.1).toNat, by omega⟩, ⟨j.val + 1, by omega⟩) (vDownWt g (y a.1).toNat (j.val + 1)) :=
      Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, rfl, rfl⟩))
    exact ⟨vDownWt g (y a.1).toNat (j.val + 1), by unfold vDownWt; split_ifs <;> omega, by simpa using (hba.1.trans (DReachW.step hst)).trans hbb.2⟩

lemma combType_bdiff_vanish (hn : 2 ≤ n0) (sig : ColSig n0) (T : CombType d n0)
    (hwit : ∃ m0, 2 ≤ m0 ∧ ∃ (g0 : HGrid m0 n0) (y0 : Atom T.τ → ℤ),
      Realizes T g0 y0 ∧ ∃ hp0 : g0.isColPrim, g0.extCount = d ∧ g0.colSigOf hp0 = sig) :
    ∃ R : ℕ, ∀ m : ℤ, (R : ℤ) + ((d : ℤ) - (sig.U.card : ℤ)) < m →
      bdiff^[R] (fun m' : ℤ => if 2 ≤ m' then (Fintype.card {g : HGrid m'.toNat n0 // ∃ y : Atom T.τ → ℤ, Realizes T g y} : ℚ) else 0) m = 0 := by
  rcases hwit with ⟨m0, hm0, g0, y0, hr0, hp0, hext0, hsig0⟩
  have hcard_ge2 : 2 ≤ Fintype.card (Atom T.τ) := by
    have := card_le_card (subset_univ ({aTop, aBot} : Finset (Atom T.τ)))
    rw [card_pair (show (aTop : Atom T.τ) ≠ aBot by intro h; cases h), card_univ] at this; exact this
  set dv := Fintype.card (Atom T.τ) - 1; have hdv : 1 ≤ dv := by omega
  let e0 : Atom T.τ ≃ Fin (dv + 1) := (Fintype.equivFin (Atom T.τ)).trans (finCongr (by omega))
  let e1 : Atom T.τ ≃ Fin (dv + 1) := e0.trans (Equiv.swap (e0 aTop) 0)
  have he1_top : e1 aTop = 0 := by simp [e1]
  have he1_bot_ne0 : e1 aBot ≠ 0 := fun h => by rw [← he1_top] at h; exact (show (aBot : Atom T.τ) ≠ aTop by intro h'; cases h') (e1.injective h)
  let vEq : Atom T.τ ≃ Fin (dv + 1) := e1.trans (Equiv.swap (e1 aBot) (Fin.last dv))
  have hvEq_top : vEq aTop = 0 := by
    simp only [vEq, Equiv.trans_apply, he1_top]
    exact Equiv.swap_apply_of_ne_of_ne he1_bot_ne0.symm (Fin.ext_iff.not.mpr (by simp; omega))
  have hvEq_bot : vEq aBot = Fin.last dv := by simp [vEq]
  let M := Fintype.card (EdgeIdx T); let eEq : EdgeIdx T ≃ Fin M := Fintype.equivFin (EdgeIdx T)
  let src : Fin M → Fin (dv + 1) := fun k => vEq (edgeSrc T (eEq.symm k).1)
  let dst : Fin M → Fin (dv + 1) := fun k => vEq (edgeDst T (eEq.symm k).1)
  let wt : Fin M → ℤ := fun k => edgeWt T (eEq.symm k).1
  have hlast_succ : Fin.last dv = (⟨dv - 1, by omega⟩ : Fin dv).succ := Fin.ext (by simp; omega)
  have hreach : ∀ v : Fin (dv + 1), DReach src dst 0 v ∧ DReach src dst v (Fin.last dv) := fun v => by
    let a := vEq.symm v; rw [(vEq.apply_symm_apply v).symm, ← hvEq_top, ← hvEq_bot]
    rcases atom_in_some_gap hn a with ⟨j, hj⟩; have hab := realizes_atom_bounds hr0 hm0 a
    exact ⟨edges_dreach_gap hr0 vEq eEq (j := j) (a := ⟨aTop, rfl⟩) (b := ⟨a, hj⟩) (by rw [hr0.top]; exact hab.1),
           edges_dreach_gap hr0 vEq eEq (j := j) (a := ⟨a, hj⟩) (b := ⟨aBot, rfl⟩) (by rw [hr0.bot]; exact hab.2)⟩
  have hK : ∀ (z : Fin dv → ℤ), (∀ e : Fin M, wt e ≤ ∑ x : Fin dv, edgeVecZ src dst e x * z x) →
      ∀ (S : Finset (Fin M)), NoCycle src dst S → S.card = dv → (∀ e ∈ S, ∑ x : Fin dv, edgeVecZ src dst e x * z x = wt e) →
        z ⟨dv - 1, by omega⟩ - ((S.filter fun e => rhoTree src dst S e ⟨dv - 1, by omega⟩ = 1).card : ℤ) ≤ (d : ℤ) - (sig.U.card : ℤ) - 1 := by
    intro z hz_feas S hS_nc hS_card hS_tight
    let y : Atom T.τ → ℤ := fun a => zExt z (vEq a)
    have hy_top : y aTop = 0 := by simp [y, hvEq_top, zExt_zero]
    have hy_bot : y aBot = z ⟨dv - 1, by omega⟩ := by simp only [y, hvEq_bot, hlast_succ, zExt_succ]
    have hy_edges : ∀ e : EdgeIdx T, edgeWt T e.1 ≤ y (edgeDst T e.1) - y (edgeSrc T e.1) := fun e => by
      have h := hz_feas (eEq e); rw [sum_edgeVecZ_mul] at h; simpa [y, src, dst, wt] using h
    have hy_bot_ge1 : 1 ≤ y aBot := by
      have h := edges_preserve_strict hr0 hy_edges (j := ⟨0, by omega⟩) (a := ⟨aTop, rfl⟩) (b := ⟨aBot, rfl⟩) (by dsimp; rw [hr0.top, hr0.bot]; omega)
      dsimp at h; rw [hy_top] at h; omega
    set ms : ℕ := (y aBot + 1).toNat; have hms2 : 2 ≤ ms := by omega
    rcases exists_gridOfY hr0 hm0 hn hms2 ⟨hy_top, by omega, hy_edges⟩ with ⟨gs, hrs⟩
    have hgs_prim : gs.isColPrim := fun j hj s ⟨h1, h2⟩ =>
      hp0 j hj s ⟨(realizes_unifColGap_iff hr0 hrs hm0 hms2 j s).mp h1, (realizes_unifColGap_iff hr0 hrs hm0 hms2 (j + 1) s).mp h2⟩
    have hgs_ext : gs.extCount = d := (realizes_extCount_eq hr0 hrs hm0 hms2 hn).trans hext0
    have hgs_unif : gs.unifColGaps.card = sig.U.card := by
      rw [show gs.unifColGaps = g0.unifColGaps by ext j; simp only [HGrid.unifColGaps, mem_filter, mem_range, realizes_unifColGap_iff hr0 hrs hm0 hms2],
          ← g0.colSigOf_card hp0, hsig0]
    rcases exists_simple_path_of_spanningTree hdv hS_nc hS_card with ⟨w, hw, _, _, hw_len⟩
    have hwalk_bound : ∀ (u v : Fin (dv + 1)) (l : List (Fin M × Bool)), IsUWalk src dst S u v l →
        ∃ W ≤ (l.filter fun p => p.2 = true).length, DReachW gs (dualPt hrs hms2 hn (vEq.symm u)) (dualPt hrs hms2 hn (vEq.symm v)) W := by
      intro u v l; induction l generalizing u with
      | nil => intro hl; dsimp [IsUWalk] at hl; subst hl; exact ⟨0, le_refl 0, DReachW.refl gs _⟩
      | cons hd tl ih =>
        rcases hd with ⟨k, b⟩; cases b
        · rintro ⟨hkS, hdst_eq, hrest⟩; rcases ih (src k) hrest with ⟨W2, hW2, hR2⟩
          rw [show vEq.symm u = edgeDst T (eEq.symm k).1 by rw [← hdst_eq]; exact vEq.symm_apply_apply _]
          rw [show vEq.symm (src k) = edgeSrc T (eEq.symm k).1 from vEq.symm_apply_apply _] at hR2
          exact ⟨0 + W2, by simpa using hW2, (edge_bwd_zero hrs hms2 hn (eEq.symm k)).trans hR2⟩
        · rintro ⟨hkS, hsrc_eq, hrest⟩; rcases ih (dst k) hrest with ⟨W2, hW2, hR2⟩
          have htight : y (edgeDst T (eEq.symm k).1) - y (edgeSrc T (eEq.symm k).1) = edgeWt T (eEq.symm k).1 := by
            have ht := hS_tight k hkS; rw [sum_edgeVecZ_mul] at ht; simpa [y, src, dst, wt] using ht
          rcases edge_fwd_tight_le_one hrs hms2 hn (eEq.symm k) htight with ⟨W1, hW1, hR1⟩
          rw [show vEq.symm u = edgeSrc T (eEq.symm k).1 by rw [← hsrc_eq]; exact vEq.symm_apply_apply _]
          rw [show vEq.symm (dst k) = edgeDst T (eEq.symm k).1 from vEq.symm_apply_apply _] at hR2
          exact ⟨W1 + W2, by simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]; omega, hR1.trans hR2⟩
    rcases hwalk_bound 0 (Fin.last dv) w hw with ⟨W, hW_le, hR⟩
    rw [show vEq.symm 0 = aTop by rw [← hvEq_top, vEq.symm_apply_apply],
        show vEq.symm (Fin.last dv) = aBot by rw [← hvEq_bot, vEq.symm_apply_apply]] at hR
    have hdist_le : dualDist gs (by omega) ≤ W := dualPi_le gs (by omega) hR
    have hU := theoremU gs hms2 hn hgs_prim; rw [hgs_ext, hgs_unif] at hU; omega
  rcases theoremB hdv src dst wt hreach ((d : ℤ) - (sig.U.card : ℤ) - 1) hK with ⟨R, hR⟩
  have hcount_eq : ∀ m' : ℤ, (if 2 ≤ m' then (Fintype.card {g : HGrid m'.toNat n0 // ∃ y : Atom T.τ → ℤ, Realizes T g y} : ℚ) else 0) =
      ((dagCountZ hdv src dst wt hreach (m' - 1) : ℤ) : ℚ) := fun m' => by
    by_cases hm2 : 2 ≤ m'
    · simp only [hm2, ↓reduceIte, dagCountZ, Int.cast_natCast]; congr 1
      have hfin := dagSlice_finite hdv wt hreach (m' - 1); rw [← Fintype.card_coe]
      have hzExt_eq : ∀ (y : Atom T.τ → ℤ), y aTop = 0 → (fun a => zExt (fun x : Fin dv => y (vEq.symm x.succ)) (vEq a)) = y := fun y hy0 => by
        funext a; by_cases h0 : (vEq a).val = 0
        · have ha0 : vEq a = 0 := Fin.ext h0; rw [ha0, zExt_zero, show a = aTop from vEq.injective (ha0.trans hvEq_top.symm), hy0]
        · let x : Fin dv := ⟨(vEq a).val - 1, by omega⟩; have hax : vEq a = x.succ := Fin.ext (by simp [x]; omega)
          rw [hax, zExt_succ, ← hax, vEq.symm_apply_apply]
      have hz_valid : ∀ z ∈ hfin.toFinset, ValidY T m'.toNat (fun a => zExt z (vEq a)) := fun z hz =>
        ⟨by simp [hvEq_top, zExt_zero], by simp only [hvEq_bot, hlast_succ, zExt_succ, (hfin.mem_toFinset.mp hz).2]; omega,
         fun e => by have h := (hfin.mem_toFinset.mp hz).1 (eEq e); rw [sum_edgeVecZ_mul] at h; simpa [src, dst, wt] using h⟩
      have htoZ_mem : ∀ (g : HGrid m'.toNat n0) (hg : ∃ y : Atom T.τ → ℤ, Realizes T g y),
          (fun x : Fin dv => hg.choose (vEq.symm x.succ)) ∈ hfin.toFinset := fun g hg =>
        hfin.mem_toFinset.mpr ⟨fun k => by
          have hvy := realizes_imp_validY hg.choose_spec (by omega); rw [sum_edgeVecZ_mul]; dsimp only [src, dst, wt]
          rw [congrFun (hzExt_eq hg.choose hg.choose_spec.top) (edgeDst T (eEq.symm k).1),
              congrFun (hzExt_eq hg.choose hg.choose_spec.top) (edgeSrc T (eEq.symm k).1)]
          exact hvy.2.2 (eEq.symm k),
          by dsimp only; rw [← hlast_succ, ← hvEq_bot, vEq.symm_apply_apply, hg.choose_spec.bot]; omega⟩
      refine Fintype.card_congr
        { toFun := fun ⟨g, hg⟩ => ⟨fun x => hg.choose (vEq.symm x.succ), htoZ_mem g hg⟩
          invFun := fun ⟨z, hz⟩ => let hex := exists_gridOfY hr0 hm0 hn (by omega : 2 ≤ m'.toNat) (hz_valid z hz); ⟨hex.choose, fun a => zExt z (vEq a), hex.choose_spec⟩
          left_inv := fun ⟨g, hg⟩ => by
            apply Subtype.ext
            set g' := (exists_gridOfY hr0 hm0 hn (by omega : 2 ≤ m'.toNat) (hz_valid (fun x => hg.choose (vEq.symm x.succ)) (htoZ_mem g hg))).choose
            have hspec : Realizes T g' (fun a => zExt (fun x => hg.choose (vEq.symm x.succ)) (vEq a)) :=
              (exists_gridOfY hr0 hm0 hn (by omega : 2 ≤ m'.toNat) (hz_valid (fun x => hg.choose (vEq.symm x.succ)) (htoZ_mem g hg))).choose_spec
            rw [hzExt_eq hg.choose hg.choose_spec.top] at hspec; exact realizes_unique_g hspec hg.choose_spec
          right_inv := fun ⟨z, hz⟩ => by
            apply Subtype.ext; funext x
            let hex := exists_gridOfY hr0 hm0 hn (by omega : 2 ≤ m'.toNat) (hz_valid z hz)
            have hch := Exists.choose_spec (⟨fun a => zExt z (vEq a), hex.choose_spec⟩ : ∃ y, Realizes T hex.choose y)
            change (Exists.choose (⟨fun a => zExt z (vEq a), hex.choose_spec⟩ : ∃ y, Realizes T hex.choose y)) (vEq.symm x.succ) = z x
            rw [realizes_unique_y hch hex.choose_spec]; dsimp only; rw [vEq.apply_symm_apply, zExt_succ] }
    · simp only [hm2, ↓reduceIte, dagCountZ]
      have hem : (dagSlice_finite hdv wt hreach (m' - 1)).toFinset = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
        rw [Set.Finite.mem_toFinset] at hz; let y : Atom T.τ → ℤ := fun a => zExt z (vEq a)
        have hlt := edges_preserve_strict hr0 (y := y)
          (fun e => by have h := hz.1 (eEq e); rw [sum_edgeVecZ_mul] at h; simpa [y, src, dst, wt] using h)
          (j := ⟨0, by omega⟩) (a := ⟨aTop, rfl⟩) (b := ⟨aBot, rfl⟩) (by dsimp; rw [hr0.top, hr0.bot]; omega)
        dsimp at hlt; have hyT : y aTop = 0 := by simp [y, hvEq_top, zExt_zero]
        have hyB : y aBot = m' - 1 := by simp only [y, hvEq_bot, hlast_succ, zExt_succ, hz.2]
        omega
      rw [hem, card_empty]; simp
  refine ⟨R, fun m hm => ?_⟩
  rw [show (fun m' : ℤ => if 2 ≤ m' then (Fintype.card {g : HGrid m'.toNat n0 // ∃ y : Atom T.τ → ℤ, Realizes T g y} : ℚ) else 0) =
      fun m' : ℤ => ((dagCountZ hdv src dst wt hreach (m' - 1) : ℤ) : ℚ) from funext hcount_eq]
  have hshift : ∀ (k : ℕ) (f : ℤ → ℤ) (x : ℤ), bdiff^[k] (fun z : ℤ => (f (z - 1) : ℚ)) x = ((bdiffZ^[k] f (x - 1) : ℤ) : ℚ) := fun k f => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; simp only [bdiff, bdiffZ, ih x, ih (x - 1), Int.cast_sub]
  rw [hshift R _ m, hR (m - 1) (by omega)]; simp

theorem main_proved :
    ∀ d : ℕ, 4 ≤ d →
      ∃ p : Polynomial (Polynomial ℚ), IsHighPolynomial d p ∧
        ∀ s : ℕ, 2 ≤ s → s ≤ d - 2 →
          ∃ correction : Polynomial ℚ, correction.natDegree ≤ d - s - 1 ∧
            ∀ n : ℕ, d - 1 ≤ n →
              correction.eval (n : ℚ) = (degreeCount d s n : ℚ) - (p.eval (Polynomial.C (s : ℚ))).eval (n : ℚ) := by
  intro d hd4
  refine theoremA_master_reduction d hd4 fun n0 hn2 _ sig _ => ?_
  let validTypes : Finset (CombType d n0) := univ.filter fun T =>
    ∃ m0, 2 ≤ m0 ∧ ∃ (g0 : HGrid m0 n0) (y0 : Atom T.τ → ℤ),
      Realizes T g0 y0 ∧ ∃ hp0 : g0.isColPrim, g0.extCount = d ∧ g0.colSigOf hp0 = sig
  let typeCnt (T : CombType d n0) (m : ℤ) : ℚ :=
    if 2 ≤ m then (Fintype.card {g : HGrid m.toNat n0 // ∃ y : Atom T.τ → ℤ, Realizes T g y} : ℚ) else 0
  have hsum_eq : ∀ m : ℤ, colPrimCountZ d n0 sig m = ∑ T ∈ validTypes, typeCnt T m := fun m => by
    by_cases hm2 : 2 ≤ m
    · simp only [colPrimCountZ, typeCnt, hm2, ↓reduceIte]; rw [← Nat.cast_sum]; congr 1
      rw [show ∑ T ∈ validTypes, Fintype.card {g : HGrid m.toNat n0 // ∃ y : Atom T.τ → ℤ, Realizes T g y} =
            Fintype.card (Σ T : {T // T ∈ validTypes}, {g : HGrid m.toNat n0 // ∃ y : Atom T.1.τ → ℤ, Realizes T.1 g y}) by
          rw [Fintype.card_sigma]; exact (sum_coe_sort validTypes _).symm]
      exact Fintype.card_congr
        { toFun := fun ⟨g, hg⟩ =>
            let T := typeOf g (by omega) hn2 hg.choose_spec.1
            ⟨⟨T, mem_filter.mpr ⟨mem_univ _, m.toNat, by omega, g, yOf g (by omega) hn2 hg.choose_spec.1,
                realizes_typeOf g (by omega) hn2 hg.choose_spec.1, hg.choose, hg.choose_spec.1, hg.choose_spec.2⟩⟩,
              ⟨g, yOf g (by omega) hn2 hg.choose_spec.1, realizes_typeOf g (by omega) hn2 hg.choose_spec.1⟩⟩
          invFun := fun ⟨⟨T, hT⟩, ⟨g, hg⟩⟩ =>
            let hwit := (mem_filter.mp hT).2
            have hm0 := hwit.choose_spec.1; let g0 := hwit.choose_spec.2.choose; let y0 := hwit.choose_spec.2.choose_spec.choose
            have hr0 := hwit.choose_spec.2.choose_spec.choose_spec.1; have hp0 := hwit.choose_spec.2.choose_spec.choose_spec.2.choose
            have hrest := hwit.choose_spec.2.choose_spec.choose_spec.2.choose_spec; have hr := hg.choose_spec
            have hp : g.isColPrim := fun j hj s ⟨h1, h2⟩ =>
              hp0 j hj s ⟨(realizes_unifColGap_iff hr0 hr hm0 (by omega) j s).mp h1, (realizes_unifColGap_iff hr0 hr hm0 (by omega) (j + 1) s).mp h2⟩
            have hsig : g.colSigOf hp = sig := by
              rw [← hrest.2]; apply ColSig.ext
              · ext j; change j ∈ (g.colSigOf hp).U ↔ j ∈ (g0.colSigOf hp0).U
                unfold HGrid.colSigOf; simp only [mem_filter, mem_univ, true_and]
                exact or_congr (realizes_unifColGap_iff hr0 hr hm0 (by omega) j.val 1) (realizes_unifColGap_iff hr0 hr hm0 (by omega) j.val (-1))
              · funext j; change decide (g.isUnifColGap j.val 1) = decide (g0.isUnifColGap j.val 1)
                exact decide_eq_decide.mpr (realizes_unifColGap_iff hr0 hr hm0 (by omega) j.val 1)
            ⟨g, hp, (realizes_extCount_eq hr0 hr hm0 (by omega) hn2).trans hrest.1, hsig⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨T, hT⟩, ⟨g, hg⟩⟩ => by
            dsimp only
            have hsigma : ∀ (T1 T2 : CombType d n0) (h1 : T1 ∈ validTypes) (h2 : T2 ∈ validTypes) (h : T1 = T2)
                (x1 : {g' : HGrid m.toNat n0 // ∃ y, Realizes T1 g' y}) (x2 : {g' : HGrid m.toNat n0 // ∃ y, Realizes T2 g' y}),
                x1.1 = x2.1 → (⟨⟨T1, h1⟩, x1⟩ : Σ T : {T // T ∈ validTypes}, {g' : HGrid m.toNat n0 // ∃ y, Realizes T.1 g' y}) = ⟨⟨T2, h2⟩, x2⟩ :=
              fun T1 T2 h1 h2 h => by subst h; intro x1 x2 hx; congr 1; exact Subtype.ext hx
            exact hsigma _ _ _ _ (realizes_unique_T (realizes_typeOf g (by omega) hn2 _) hg.choose_spec) _ _ rfl }
    · simp [colPrimCountZ, typeCnt, hm2]
  have hvan : ∀ T ∈ validTypes, ∃ R : ℕ, ∀ m : ℤ, (R : ℤ) + ((d : ℤ) - (sig.U.card : ℤ)) < m → bdiff^[R] (typeCnt T) m = 0 :=
    fun T hT => combType_bdiff_vanish hn2 sig T (mem_filter.mp hT).2
  let Rfn (T : CombType d n0) : ℕ := if hT : T ∈ validTypes then (hvan T hT).choose else 0
  let R := validTypes.sup Rfn
  refine ⟨R, fun m hm => ?_⟩
  rw [show colPrimCountZ d n0 sig = fun m' => ∑ T ∈ validTypes, typeCnt T m' from funext hsum_eq, bdiff_iter_sum]
  exact sum_eq_zero fun T hT => bdiff_iter_mono_R (by simpa [Rfn, hT] using le_sup (f := Rfn) hT) (hvan T hT).choose_spec m hm

end Block2

end OMA.P_arxiv_2606_22614

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_22614.main :=
  OMA.P_arxiv_2606_22614.main_proved
