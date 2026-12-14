import OMAStatements.S_arxiv_2605_11539
import Mathlib

/-!
Problem arxiv-2605.11539 (Angel, Ray, Spinka, A noisy min-max game on trees, Problem 6.1):
for d = 2 the value V_n converges in distribution. Credit: @tatashbar

Proof. Let c_r(k) be the distribution function of the value on trees of depth r. Counting gives
c_(r+1) = ((c_r(k-1) + c_r(k+1))/2)^2 at a max step and 1 - (1 - (c_r(k-1) + c_r(k+1))/2)^2 at a min
step. For E_n = c_(2n) define the defect D_n(i) = ((E_n(i) + E_n(i+2))/2)^2 - E_n(i). An exact
polynomial identity (`defect_id`) shows that after one round the defect is a combination, with
nonnegative coefficients, of neighbouring defects, and the coefficients add up to at most 4/5
(`key_bound`, `poly_bound`). Since D_0 takes values in [0, 1/4], 0 <= D_n <= (1/4)(4/5)^n, and
|E_(n+1) - E_n| <= 2 sup D_n (`incr_step`). So E_n(k) is a Cauchy sequence for every k, uniformly in
k; the limit is nondecreasing, and tends to 0 and 1 at the two ends because E_n(k) = 0 for k < -2n and
E_n(k) = 1 for k >= 2n.
-/

open OMA.S_arxiv_2605_11539

namespace OMA.Cookie

open OMA.S_arxiv_2605_11539

/-! ### Counting -/

noncomputable def cdfOf {α : Type} [Fintype α] (f : α → ℤ) (k : ℤ) : ℝ :=
  ((Finset.univ.filter (fun a => f a ≤ k)).card : ℝ) / (Fintype.card α : ℝ)

lemma cdfOf_cookie {α : Type} [Fintype α] (f : α → ℤ) (k : ℤ) :
    cdfOf (fun x : Bool × α => cookie x.1 + f x.2) k = (cdfOf f (k - 1) + cdfOf f (k + 1)) / 2 := by
  unfold cdfOf
  have e1 : ∀ a, (cookie true + f a ≤ k) ↔ (f a ≤ k - 1) := by
    intro a
    show (1 : ℤ) + f a ≤ k ↔ _
    constructor <;> intro h <;> omega
  have e2 : ∀ a, (cookie false + f a ≤ k) ↔ (f a ≤ k + 1) := by
    intro a
    show (-1 : ℤ) + f a ≤ k ↔ _
    constructor <;> intro h <;> omega
  have h : (Finset.univ.filter (fun x : Bool × α => cookie x.1 + f x.2 ≤ k)).card
      = (Finset.univ.filter (fun a => f a ≤ k - 1)).card + (Finset.univ.filter (fun a => f a ≤ k + 1)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e1, e2]
  rw [h, Fintype.card_prod, Fintype.card_bool]
  push_cast
  ring

lemma cdfOf_max {β : Type} [Fintype β] (g : β → ℤ) (k : ℤ) :
    cdfOf (fun x : β × β => max (g x.1) (g x.2)) k = (cdfOf g k) ^ 2 := by
  unfold cdfOf
  have h : (Finset.univ.filter (fun x : β × β => max (g x.1) (g x.2) ≤ k))
      = (Finset.univ.filter (fun b => g b ≤ k)) ×ˢ (Finset.univ.filter (fun b => g b ≤ k)) := by
    ext ⟨x, y⟩
    simp
  rw [h, Finset.card_product, Fintype.card_prod]
  push_cast
  ring

lemma cdfOf_min {β : Type} [Fintype β] [Nonempty β] (g : β → ℤ) (k : ℤ) :
    cdfOf (fun x : β × β => min (g x.1) (g x.2)) k = 1 - (1 - cdfOf g k) ^ 2 := by
  have hn : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (β × β)))
    (fun x : β × β => min (g x.1) (g x.2) ≤ k)
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
    (fun b => g b ≤ k)
  have h3 : (Finset.univ.filter (fun x : β × β => ¬ min (g x.1) (g x.2) ≤ k))
      = (Finset.univ.filter (fun b => ¬ g b ≤ k)) ×ˢ (Finset.univ.filter (fun b => ¬ g b ≤ k)) := by
    ext ⟨x, y⟩
    simp [not_or]
  rw [h3, Finset.card_product] at h1
  simp only [Finset.card_univ, Fintype.card_prod] at h1 h2
  have h1' : ((Finset.univ.filter (fun x : β × β => min (g x.1) (g x.2) ≤ k)).card : ℝ)
      + ((Finset.univ.filter (fun b => ¬ g b ≤ k)).card : ℝ) * ((Finset.univ.filter (fun b => ¬ g b ≤ k)).card : ℝ)
      = (Fintype.card β : ℝ) * (Fintype.card β : ℝ) := by exact_mod_cast h1
  have h2' : ((Finset.univ.filter (fun b => g b ≤ k)).card : ℝ)
      + ((Finset.univ.filter (fun b => ¬ g b ≤ k)).card : ℝ) = (Fintype.card β : ℝ) := by exact_mod_cast h2
  unfold cdfOf
  rw [Fintype.card_prod]
  push_cast
  have hB : ((Finset.univ.filter (fun b => ¬ g b ≤ k)).card : ℝ)
      = (Fintype.card β : ℝ) - ((Finset.univ.filter (fun b => g b ≤ k)).card : ℝ) := by linarith
  have hA : ((Finset.univ.filter (fun x : β × β => min (g x.1) (g x.2) ≤ k)).card : ℝ)
      = (Fintype.card β : ℝ) * (Fintype.card β : ℝ)
        - ((Fintype.card β : ℝ) - ((Finset.univ.filter (fun b => g b ≤ k)).card : ℝ))
          * ((Fintype.card β : ℝ) - ((Finset.univ.filter (fun b => g b ≤ k)).card : ℝ)) := by
    rw [← hB]; linarith
  rw [hA]
  field_simp

lemma cdfOf_nonneg {α : Type} [Fintype α] (f : α → ℤ) (k : ℤ) : 0 ≤ cdfOf f k := by
  unfold cdfOf; positivity

lemma cdfOf_le_one {α : Type} [Fintype α] (f : α → ℤ) (k : ℤ) : cdfOf f k ≤ 1 := by
  unfold cdfOf
  apply div_le_one_of_le₀
  · exact_mod_cast Finset.card_le_univ _
  · positivity

lemma cdfOf_mono {α : Type} [Fintype α] (f : α → ℤ) {k k' : ℤ} (h : k ≤ k') : cdfOf f k ≤ cdfOf f k' := by
  unfold cdfOf
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter (fun a => f a ≤ k)).card ≤ (Finset.univ.filter (fun a => f a ≤ k')).card := by
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, le_trans ha.2 h⟩
  exact_mod_cast this

/-! ### The trees -/

noncomputable instance ctreeFintype : (r : ℕ) → Fintype (CTree r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 => by
      haveI := ctreeFintype r
      exact inferInstanceAs (Fintype ((Bool × CTree r) × (Bool × CTree r)))

instance ctreeNonempty : (r : ℕ) → Nonempty (CTree r)
  | 0 => inferInstanceAs (Nonempty Unit)
  | r + 1 => by
      have := ctreeNonempty r
      exact inferInstanceAs (Nonempty ((Bool × CTree r) × (Bool × CTree r)))

noncomputable def cdf (r : ℕ) (k : ℤ) : ℝ := cdfOf (val r) k

lemma cdf_zero (k : ℤ) : cdf 0 k = if 0 ≤ k then 1 else 0 := by
  unfold cdf cdfOf
  by_cases h : (0 : ℤ) ≤ k
  · have : (Finset.univ.filter (fun a : CTree 0 => val 0 a ≤ k)) = Finset.univ := by
      ext a; simp [val, h]
    rw [this, if_pos h, Finset.card_univ]
    have hn : (0 : ℝ) < (Fintype.card (CTree 0) : ℝ) := by exact_mod_cast Fintype.card_pos
    exact div_self hn.ne'
  · have : (Finset.univ.filter (fun a : CTree 0 => val 0 a ≤ k)) = ∅ := by
      ext a; simp [val, h]
    rw [this, if_neg h]
    simp

lemma cdf_succ_even (r : ℕ) (h : Even (r + 1)) (k : ℤ) :
    cdf (r + 1) k = ((cdf r (k - 1) + cdf r (k + 1)) / 2) ^ 2 := by
  have h1 := cdfOf_max (fun y : Bool × CTree r => cookie y.1 + val r y.2) k
  rw [cdfOf_cookie] at h1
  have hv : val (r + 1) = fun x : (Bool × CTree r) × (Bool × CTree r) =>
      max (cookie x.1.1 + val r x.1.2) (cookie x.2.1 + val r x.2.2) := by
    funext x
    obtain ⟨⟨c₁, t₁⟩, ⟨c₂, t₂⟩⟩ := x
    simp [val, h]
  unfold cdf
  rw [hv]
  exact h1

lemma cdf_succ_odd (r : ℕ) (h : ¬ Even (r + 1)) (k : ℤ) :
    cdf (r + 1) k = 1 - (1 - (cdf r (k - 1) + cdf r (k + 1)) / 2) ^ 2 := by
  have h1 := cdfOf_min (fun y : Bool × CTree r => cookie y.1 + val r y.2) k
  rw [cdfOf_cookie] at h1
  have hv : val (r + 1) = fun x : (Bool × CTree r) × (Bool × CTree r) =>
      min (cookie x.1.1 + val r x.1.2) (cookie x.2.1 + val r x.2.2) := by
    funext x
    obtain ⟨⟨c₁, t₁⟩, ⟨c₂, t₂⟩⟩ := x
    simp [val, h]
  unfold cdf
  rw [hv]
  exact h1

lemma cdf_top : ∀ (r : ℕ) (k : ℤ), (r : ℤ) ≤ k → cdf r k = 1 := by
  intro r
  induction r with
  | zero =>
    intro k hk
    rw [cdf_zero, if_pos (by exact_mod_cast hk)]
  | succ r ih =>
    intro k hk
    have a1 : cdf r (k - 1) = 1 := ih _ (by push_cast at hk; omega)
    have a2 : cdf r (k + 1) = 1 := ih _ (by push_cast at hk; omega)
    by_cases h : Even (r + 1)
    · rw [cdf_succ_even r h, a1, a2]; norm_num
    · rw [cdf_succ_odd r h, a1, a2]; norm_num

lemma cdf_bot : ∀ (r : ℕ) (k : ℤ), k < -(r : ℤ) → cdf r k = 0 := by
  intro r
  induction r with
  | zero =>
    intro k hk
    rw [cdf_zero, if_neg (by push_cast at hk; omega)]
  | succ r ih =>
    intro k hk
    have a1 : cdf r (k - 1) = 0 := ih _ (by push_cast at hk; omega)
    have a2 : cdf r (k + 1) = 0 := ih _ (by push_cast at hk; omega)
    by_cases h : Even (r + 1)
    · rw [cdf_succ_even r h, a1, a2]; norm_num
    · rw [cdf_succ_odd r h, a1, a2]; norm_num

/-! ### One round on distribution functions -/

/-- The distribution function after one round at a point, from the values two below, at, and two above. -/
noncomputable def PP (u v w : ℝ) : ℝ :=
  (((1 - (1 - (u + v) / 2) ^ 2) + (1 - (1 - (v + w) / 2) ^ 2)) / 2) ^ 2

lemma cdf_round (n : ℕ) (k : ℤ) :
    cdf (2 * (n + 1)) k = PP (cdf (2 * n) (k - 2)) (cdf (2 * n) k) (cdf (2 * n) (k + 2)) := by
  have he : Even (2 * n + 1 + 1) := ⟨n + 1, by ring⟩
  have ho : ¬ Even (2 * n + 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
  have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
  rw [e, cdf_succ_even _ he, cdf_succ_odd _ ho, cdf_succ_odd _ ho]
  have i1 : k - 1 - 1 = k - 2 := by ring
  have i2 : k - 1 + 1 = k := by ring
  have i3 : k + 1 - 1 = k := by ring
  have i4 : k + 1 + 1 = k + 2 := by ring
  rw [i1, i2, i3, i4]
  rfl

lemma poly_bound (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (p + (p ^ 2 + q ^ 2) / 2) * (2 - p - q) ≤ 4 / 5 := by
  have hs0 : 0 ≤ (p + q) / 2 := by linarith
  have hs1 : (p + q) / 2 ≤ 1 := by linarith
  have he0 : 0 ≤ (q - p) / 2 := by linarith
  have he1 : (q - p) / 2 ≤ 1 := by linarith
  have h1 : p + (p ^ 2 + q ^ 2) / 2 ≤ (p + q) / 2 + ((p + q) / 2) ^ 2 := by
    nlinarith [mul_nonneg he0 (sub_nonneg.mpr he1)]
  have h2 : 0 ≤ 2 - p - q := by linarith
  have h3 : ((p + q) / 2 + ((p + q) / 2) ^ 2) * (2 - p - q) ≤ 4 / 5 := by
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (p + q) / 2 := ⟨_, rfl⟩
    have e : 2 - p - q = 2 - 2 * s := by rw [hs]; ring
    rw [e, ← hs]
    rw [← hs] at hs0 hs1
    nlinarith [mul_nonneg hs0 (sq_nonneg (s - 29 / 50)), sq_nonneg (s - 29 / 50), sq_nonneg (s - 1 / 2)]
  calc (p + (p ^ 2 + q ^ 2) / 2) * (2 - p - q)
      ≤ ((p + q) / 2 + ((p + q) / 2) ^ 2) * (2 - p - q) := mul_le_mul_of_nonneg_right h1 h2
    _ ≤ 4 / 5 := h3

lemma g_bounds (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : 0 ≤ 2 * a - a ^ 2 ∧ 2 * a - a ^ 2 ≤ 1 := by
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  · nlinarith [sq_nonneg (1 - a)]

lemma g_mono (a b : ℝ) (hab : a ≤ b) (hb : b ≤ 1) : 2 * a - a ^ 2 ≤ 2 * b - b ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show (0 : ℝ) ≤ 2 - a - b by linarith)]

/-- The defect identity (Lemma 1 of the notes). -/
lemma defect_id (a2 a3 s1 s2 p q : ℝ) (hp : p = a2 - s1) (hq : q = a3 - s2)
    (h : a3 ^ 2 = 2 * a2 - a2 ^ 2 + 2 * s2) :
    ((p ^ 2 + q ^ 2) / 2) ^ 2 - p ^ 2
      = ((p ^ 2 + q ^ 2) / 2 + p) * ((s1 * (2 - a2 - p) + s2 * (2 - a3 - q)) / 2) := by
  subst hp hq
  linear_combination ((((a2 - s1) ^ 2 + (a3 - s2) ^ 2) / 2 + (a2 - s1)) / 2) * h

lemma key_bound (p q a2 a3 s1 s2 δ : ℝ) (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1)
    (hpa : p ≤ a2) (hqa : q ≤ a3) (ha2b : a2 ≤ 1) (ha3b : a3 ≤ 1)
    (hs1a : 0 ≤ s1) (hs1b : s1 ≤ δ) (hs2a : 0 ≤ s2) (hs2b : s2 ≤ δ) :
    0 ≤ ((p ^ 2 + q ^ 2) / 2 + p) * ((s1 * (2 - a2 - p) + s2 * (2 - a3 - q)) / 2) ∧
      ((p ^ 2 + q ^ 2) / 2 + p) * ((s1 * (2 - a2 - p) + s2 * (2 - a3 - q)) / 2) ≤ 4 / 5 * δ := by
  have hδ : 0 ≤ δ := le_trans hs1a hs1b
  have hM : 0 ≤ (p ^ 2 + q ^ 2) / 2 + p := by positivity
  have hT1 : 0 ≤ s1 * (2 - a2 - p) := mul_nonneg hs1a (by linarith)
  have hT2 : 0 ≤ s2 * (2 - a3 - q) := mul_nonneg hs2a (by linarith)
  have hT1' : s1 * (2 - a2 - p) ≤ δ * (2 - 2 * p) := by
    have i1 : s1 * (2 - a2 - p) ≤ δ * (2 - a2 - p) := mul_le_mul_of_nonneg_right hs1b (by linarith)
    have i2 : δ * (2 - a2 - p) ≤ δ * (2 - 2 * p) := mul_le_mul_of_nonneg_left (by linarith) hδ
    linarith
  have hT2' : s2 * (2 - a3 - q) ≤ δ * (2 - 2 * q) := by
    have i1 : s2 * (2 - a3 - q) ≤ δ * (2 - a3 - q) := mul_le_mul_of_nonneg_right hs2b (by linarith)
    have i2 : δ * (2 - a3 - q) ≤ δ * (2 - 2 * q) := mul_le_mul_of_nonneg_left (by linarith) hδ
    linarith
  constructor
  · exact mul_nonneg hM (by linarith)
  · have hb := poly_bound p q hp0 hpq hq1
    have h5 : (s1 * (2 - a2 - p) + s2 * (2 - a3 - q)) / 2 ≤ δ * (2 - p - q) := by linarith
    calc ((p ^ 2 + q ^ 2) / 2 + p) * ((s1 * (2 - a2 - p) + s2 * (2 - a3 - q)) / 2)
        ≤ ((p ^ 2 + q ^ 2) / 2 + p) * (δ * (2 - p - q)) := mul_le_mul_of_nonneg_left h5 hM
      _ = ((p + (p ^ 2 + q ^ 2) / 2) * (2 - p - q)) * δ := by ring
      _ ≤ 4 / 5 * δ := mul_le_mul_of_nonneg_right hb hδ

lemma PP_eq (u v w : ℝ) :
    PP u v w = ((v + w) / 2 - ((((u + v) / 2) ^ 2 - u) + (((v + w) / 2) ^ 2 - v)) / 2) ^ 2 := by
  unfold PP; ring

lemma p_eq (u v w : ℝ) :
    (v + w) / 2 - ((((u + v) / 2) ^ 2 - u) + (((v + w) / 2) ^ 2 - v)) / 2
      = ((2 * ((u + v) / 2) - ((u + v) / 2) ^ 2) + (2 * ((v + w) / 2) - ((v + w) / 2) ^ 2)) / 2 := by
  ring

/-- Positivity and contraction of the defect. -/
lemma key_step (u v w z δ : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwz : w ≤ z) (hz : z ≤ 1)
    (d1 : 0 ≤ ((u + v) / 2) ^ 2 - u) (d1' : ((u + v) / 2) ^ 2 - u ≤ δ)
    (d2 : 0 ≤ ((v + w) / 2) ^ 2 - v) (d2' : ((v + w) / 2) ^ 2 - v ≤ δ)
    (d3 : 0 ≤ ((w + z) / 2) ^ 2 - w) (d3' : ((w + z) / 2) ^ 2 - w ≤ δ) :
    0 ≤ ((PP u v w + PP v w z) / 2) ^ 2 - PP u v w ∧
      ((PP u v w + PP v w z) / 2) ^ 2 - PP u v w ≤ 4 / 5 * δ := by
  have hg1 := g_bounds ((u + v) / 2) (by linarith) (by linarith)
  have hg2 := g_bounds ((v + w) / 2) (by linarith) (by linarith)
  have hg3 := g_bounds ((w + z) / 2) (by linarith) (by linarith)
  have hm := g_mono ((u + v) / 2) ((w + z) / 2) (by linarith) (by linarith)
  have hp1 := p_eq u v w
  have hp2 := p_eq v w z
  have hrel : ((w + z) / 2) ^ 2 = 2 * ((v + w) / 2) - ((v + w) / 2) ^ 2
      + 2 * (((((v + w) / 2) ^ 2 - v) + (((w + z) / 2) ^ 2 - w)) / 2) := by ring
  have hs1a : 0 ≤ ((((u + v) / 2) ^ 2 - u) + (((v + w) / 2) ^ 2 - v)) / 2 := by linarith
  have hs1b : ((((u + v) / 2) ^ 2 - u) + (((v + w) / 2) ^ 2 - v)) / 2 ≤ δ := by linarith
  have hs2a : 0 ≤ ((((v + w) / 2) ^ 2 - v) + (((w + z) / 2) ^ 2 - w)) / 2 := by linarith
  have hs2b : ((((v + w) / 2) ^ 2 - v) + (((w + z) / 2) ^ 2 - w)) / 2 ≤ δ := by linarith
  rw [PP_eq u v w, PP_eq v w z]
  rw [defect_id ((v + w) / 2) ((w + z) / 2) _ _ _ _ rfl rfl hrel]
  exact key_bound _ _ ((v + w) / 2) ((w + z) / 2) _ _ δ (by rw [hp1]; linarith [hg1.1, hg2.1])
    (by rw [hp1, hp2]; linarith) (by rw [hp2]; linarith [hg2.2, hg3.2]) (by linarith) (by linarith)
    (by linarith) (by linarith) hs1a hs1b hs2a hs2b

/-- The distribution function moves by at most twice the defect. -/
lemma incr_step (u v w δ : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w ≤ 1)
    (d1 : 0 ≤ ((u + v) / 2) ^ 2 - u) (d1' : ((u + v) / 2) ^ 2 - u ≤ δ)
    (d2 : 0 ≤ ((v + w) / 2) ^ 2 - v) (d2' : ((v + w) / 2) ^ 2 - v ≤ δ) :
    |PP u v w - v| ≤ 2 * δ := by
  have hδ : 0 ≤ δ := le_trans d1 d1'
  have hg1 := g_bounds ((u + v) / 2) (by linarith) (by linarith)
  have hg2 := g_bounds ((v + w) / 2) (by linarith) (by linarith)
  have hp1 := p_eq u v w
  have hs1a : 0 ≤ ((((u + v) / 2) ^ 2 - u) + (((v + w) / 2) ^ 2 - v)) / 2 := by linarith
  have hs1b : ((((u + v) / 2) ^ 2 - u) + (((v + w) / 2) ^ 2 - v)) / 2 ≤ δ := by linarith
  rw [PP_eq u v w]
  obtain ⟨a2, ha2⟩ : ∃ a : ℝ, a = (v + w) / 2 := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s : ℝ, s = ((((u + v) / 2) ^ 2 - u) + (((v + w) / 2) ^ 2 - v)) / 2 := ⟨_, rfl⟩
  rw [← hs1] at hs1a hs1b hp1
  rw [← ha2] at d2 d2' hp1 hg2
  rw [← hs1, ← ha2]
  have ha2a : 0 ≤ a2 := by rw [ha2]; linarith
  have ha2b : a2 ≤ 1 := by rw [ha2]; linarith
  have hp0 : 0 ≤ a2 - s1 := by rw [hp1]; linarith [hg1.1, hg2.1]
  have hid : (a2 - s1) ^ 2 - v = (a2 ^ 2 - v) - s1 * (a2 + (a2 - s1)) := by ring
  rw [hid, abs_le]
  have h1 : 0 ≤ s1 * (a2 + (a2 - s1)) := mul_nonneg hs1a (by linarith)
  have h2 : s1 * (a2 + (a2 - s1)) ≤ δ * 2 := by
    have i1 : s1 * (a2 + (a2 - s1)) ≤ δ * (a2 + (a2 - s1)) := mul_le_mul_of_nonneg_right hs1b (by linarith)
    have i2 : δ * (a2 + (a2 - s1)) ≤ δ * 2 := mul_le_mul_of_nonneg_left (by linarith) hδ
    linarith
  constructor <;> linarith

/-! ### The sequence of distribution functions of `V_n` -/

lemma cdf_nonneg (r : ℕ) (k : ℤ) : 0 ≤ cdf r k := cdfOf_nonneg _ _
lemma cdf_le_one (r : ℕ) (k : ℤ) : cdf r k ≤ 1 := cdfOf_le_one _ _
lemma cdf_mono (r : ℕ) {k k' : ℤ} (h : k ≤ k') : cdf r k ≤ cdf r k' := cdfOf_mono _ h

lemma defect_bound : ∀ (n : ℕ) (i : ℤ),
    0 ≤ ((cdf (2 * n) i + cdf (2 * n) (i + 2)) / 2) ^ 2 - cdf (2 * n) i ∧
      ((cdf (2 * n) i + cdf (2 * n) (i + 2)) / 2) ^ 2 - cdf (2 * n) i ≤ 1 / 4 * (4 / 5) ^ n := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [Nat.mul_zero, pow_zero, mul_one]
    rw [cdf_zero, cdf_zero]
    by_cases h1 : (0 : ℤ) ≤ i
    · have h2 : (0 : ℤ) ≤ i + 2 := by omega
      rw [if_pos h1, if_pos h2]; norm_num
    · by_cases h2 : (0 : ℤ) ≤ i + 2
      · rw [if_neg h1, if_pos h2]; norm_num
      · rw [if_neg h1, if_neg h2]; norm_num
  | succ n ih =>
    intro i
    have e1 : i - 2 + 2 = i := by ring
    have e2 : i + 2 - 2 = i := by ring
    have e3 : i + 2 + 2 = i + 4 := by ring
    have hA := ih (i - 2)
    rw [e1] at hA
    have hB := ih i
    have hC := ih (i + 2)
    rw [e3] at hC
    have hk := key_step (cdf (2 * n) (i - 2)) (cdf (2 * n) i) (cdf (2 * n) (i + 2)) (cdf (2 * n) (i + 4))
      (1 / 4 * (4 / 5) ^ n) (cdf_nonneg _ _) (cdf_mono _ (by omega)) (cdf_mono _ (by omega)) (cdf_mono _ (by omega))
      (cdf_le_one _ _) hA.1 hA.2 hB.1 hB.2 hC.1 hC.2
    rw [cdf_round n i, cdf_round n (i + 2), e2, e3]
    refine ⟨hk.1, le_trans hk.2 (le_of_eq ?_)⟩
    rw [pow_succ]; ring

lemma round_dist (n : ℕ) (k : ℤ) : |cdf (2 * (n + 1)) k - cdf (2 * n) k| ≤ 1 / 2 * (4 / 5) ^ n := by
  have e1 : k - 2 + 2 = k := by ring
  have hA := defect_bound n (k - 2)
  rw [e1] at hA
  have hB := defect_bound n k
  have h := incr_step (cdf (2 * n) (k - 2)) (cdf (2 * n) k) (cdf (2 * n) (k + 2)) (1 / 4 * (4 / 5) ^ n)
    (cdf_nonneg _ _) (cdf_mono _ (by omega)) (cdf_mono _ (by omega)) (cdf_le_one _ _) hA.1 hA.2 hB.1 hB.2
  rw [cdf_round n k]
  refine le_trans h (le_of_eq ?_)
  ring

lemma card_eq_cdf (n : ℕ) (k : ℤ) :
    (Nat.card {t : CTree (2 * n) // val (2 * n) t ≤ k} : ℝ) / (Nat.card (CTree (2 * n)) : ℝ) = cdf (2 * n) k := by
  unfold cdf cdfOf
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem main_proof : ∃ F : ℤ → ℝ, Monotone F ∧
    Filter.Tendsto F Filter.atBot (nhds 0) ∧ Filter.Tendsto F Filter.atTop (nhds 1) ∧
    ∀ k : ℤ, Filter.Tendsto
      (fun n : ℕ => (Nat.card {t : CTree (2 * n) // val (2 * n) t ≤ k} : ℝ) / (Nat.card (CTree (2 * n)) : ℝ))
      Filter.atTop (nhds (F k)) := by
  have hgeo : ∀ k : ℤ, ∀ n : ℕ, dist (cdf (2 * n) k) (cdf (2 * (n + 1)) k) ≤ 1 / 2 * (4 / 5) ^ n := by
    intro k n
    rw [Real.dist_eq, abs_sub_comm]
    exact round_dist n k
  have hr : (4 / 5 : ℝ) < 1 := by norm_num
  have hc : ∀ k : ℤ, ∃ x : ℝ, Filter.Tendsto (fun n : ℕ => cdf (2 * n) k) Filter.atTop (nhds x) := by
    intro k
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (4 / 5) (1 / 2) hr (hgeo k))
  choose F hF using hc
  have hclose : ∀ (k : ℤ) (n : ℕ), dist (cdf (2 * n) k) (F k) ≤ 5 / 2 * (4 / 5) ^ n := by
    intro k n
    have h := dist_le_of_le_geometric_of_tendsto (4 / 5) (1 / 2) hr (hgeo k) (hF k) n
    refine le_trans h (le_of_eq ?_)
    ring
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 5 / 2 * (4 / 5 : ℝ) ^ n < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 2 / 5 * ε by positivity) hr
    exact ⟨n, by linarith⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro k k' hkk
    exact le_of_tendsto_of_tendsto' (hF k) (hF k') (fun n => cdf_mono (2 * n) hkk)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := hsmall ε hε
    filter_upwards [Filter.eventually_le_atBot (-((2 * n : ℕ) : ℤ) - 1)] with k hk
    have h0 : cdf (2 * n) k = 0 := cdf_bot (2 * n) k (by omega)
    have h := hclose k n
    rw [h0, dist_comm] at h
    exact lt_of_le_of_lt h hn
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := hsmall ε hε
    refine ⟨((2 * n : ℕ) : ℤ), ?_⟩
    intro k hk
    have h1 : cdf (2 * n) k = 1 := cdf_top (2 * n) k hk
    have h := hclose k n
    rw [h1, dist_comm] at h
    exact lt_of_le_of_lt h hn
  · intro k
    have : (fun n : ℕ => (Nat.card {t : CTree (2 * n) // val (2 * n) t ≤ k} : ℝ) / (Nat.card (CTree (2 * n)) : ℝ))
        = fun n : ℕ => cdf (2 * n) k := by
      funext n
      exact card_eq_cdf n k
    rw [this]
    exact hF k

end OMA.Cookie

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_11539.main := OMA.Cookie.main_proof
