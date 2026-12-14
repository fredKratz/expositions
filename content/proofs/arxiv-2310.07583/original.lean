import OMAStatements.S_arxiv_2310_07583
import Mathlib

open OMA.S_arxiv_2310_07583

def q1 : List ℤ := [0, 48, 100, 152, 204, 256, 308, 360, 412, 464, 516, 568, 620, 672, 724, 776, 828, 880, 932, 958, 958, 932, 880, 828, 776, 724, 672, 620, 568, 516, 464, 412, 360, 308, 256, 204, 152, 100, 152, 204, 256, 308, 360, 412, 464, 516, 568, 620, 672, 724, 776, 828, 880, 932, 958, 958, 932, 880, 828, 776, 724, 672, 620, 568, 516, 464, 412, 360, 308, 256, 204, 152, 100, 48, 0]
def q2 : List ℤ := [0, 266, 171, 122, 92, 73, 59, 50, 42, 36, 32, 28, 25, 4, 0, 0, 0]

def c (i : ℕ) : ℚ := (q1[i]?.getD 0 : ℤ) / (100 : ℚ)
def m (i : ℕ) : ℚ := (q2[i]?.getD 0 : ℤ) / (1000 : ℚ)
def l (i : ℕ) : ℚ := if i=37 then -1 else m (37-i)
def r (i : ℕ) : ℚ := if i=37 then -1 else m (i-37)
def q3 (i : ℕ) : ℝ := c i

lemma q4 :
    c 0 = 0 ∧ c 74 = 0 ∧ c 37 = 1 ∧ c 36 = 38/25 ∧ c 38 = 38/25 ∧
    (∀ i : Fin 74, |c (i.val+1)-c i| ≤ 13/25) ∧
    (∀ j : Fin 73, let i := j.val + 1
      0 < c i ∧ (i ≠ 37 →
        0 ≤ l i ∧ 0 ≤ r i ∧ (2*(l i+r i))^2*(c i)^3 ≤ 1 ∧
        ((l i > 0) → i ≤ 36 ∧ c i = c 36 + (36-(i:ℚ))*(13/25)) ∧
        ((r i > 0) → 38 ≤ i ∧ c i = c 38 + ((i:ℚ)-38)*(13/25)) ∧
        (∀ ρ ∈ ([0, 1/1000] : List ℚ),
          (c (i-1)-(2+ρ)*c i+c (i+1))^2*c i ≤ 1))) ∧
    (∑ i ∈ grid 73, l i) = 0 ∧ (∑ i ∈ grid 73, r i) = 0 := by
  decide +kernel

noncomputable def q5 (ρ : ℝ) (i : ℕ) := if i=37 then jerk ρ q3 i else 1/Real.sqrt (q3 i)

lemma q6 (ρ : ℝ) : jerk ρ q3 37 = 26/25 - ρ := by
  obtain ⟨_,_,a,b,c',_⟩ := q4
  unfold jerk q3
  change (c 36 : ℝ)-(2+ρ)*(c 37 : ℝ)+(c 38 : ℝ) = _
  rw [a,b,c']
  push_cast
  ring

lemma q7 {x y k : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hk : 0 ≤ k)
    (h : (2*k)^2*y^3 ≤ 1) : 1/Real.sqrt y + k*(y-x) ≤ 1/Real.sqrt x := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have hb : 0 < b := Real.sqrt_pos.mpr (hx.trans_le hxy)
  have ha2 : a^2 = x := Real.sq_sqrt hx.le
  have hb2 : b^2 = y := Real.sq_sqrt (hx.le.trans hxy)
  have hab : a ≤ b := Real.sqrt_le_sqrt hxy
  have hu : 2*k*b^3 ≤ 1 := by
    have hs : (2*k*b^3)^2 ≤ 1^2 := by
      calc
        (2*k*b^3)^2 = (2*k)^2*(b^2)^3 := by ring
        _ ≤ 1^2 := by simpa [hb2] using h
    exact le_of_sq_le_sq hs (by norm_num)
  have hv : k*(a*b*(b+a)) ≤ 1 := by
    apply le_trans _ hu
    have h1 := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ k*b*(2*b+a) by positivity)
    nlinarith
  change 1/b + k*(y-x) ≤ 1/a
  rw [← hb2, ← ha2]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hv)]

lemma q8 {x : ℕ → ℝ} {A : ℝ} {first n : ℕ} (h : ∀ i, first ≤ i → i ≤ n → |x (i+1)-x i| ≤ A)
    {i j : ℕ} (hfirst : first ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    |x j - x i| ≤ ((j:ℝ)-(i:ℝ))*A := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hle ih =>
    have hh := ih (by omega)
    have ha := h j (by omega) (by omega)
    rw [Nat.cast_succ]
    calc
      |x (j+1)-x i| ≤ |x (j+1)-x j| + |x j-x i| := abs_sub_le _ _ _
      _ ≤ _ := by linarith


lemma q9 (ρ : ℝ) (hρ : ρ ∈ ({0,1/1000} : Set ℝ)) (i : ℕ) (hi : i ∈ grid 73) :
    0 < q3 i ∧ (i ≠ 37 → 0 ≤ (l i : ℝ) ∧ 0 ≤ (r i : ℝ) ∧
      (2*((l i : ℝ)+(r i : ℝ)))^2*(q3 i)^3 ≤ 1 ∧
      (0 < (l i : ℝ) → i ≤ 36 ∧ q3 i = q3 36 + (36-(i:ℝ))*(13/25)) ∧
      (0 < (r i : ℝ) → 38 ≤ i ∧ q3 i = q3 38 + ((i:ℝ)-38)*(13/25)) ∧
      (jerk ρ q3 i)^2*q3 i ≤ 1) := by
  have hi' := Finset.mem_Icc.mp hi
  obtain ⟨_,_,_,_,_,_,hf,_⟩ := q4
  have H := hf ⟨i-1, by omega⟩
  dsimp only at H
  rw [Nat.sub_add_cancel hi'.1] at H
  obtain ⟨hc,hh⟩ := H
  simp only [jerk, q3]
  refine ⟨by exact_mod_cast hc, fun h => ?_⟩
  obtain ⟨hl,hr,hder,ha,hb,hj⟩ := hh h
  refine ⟨by exact_mod_cast hl, by exact_mod_cast hr, by exact_mod_cast hder, ?_, ?_, ?_⟩
  · intro hpos
    obtain ⟨h1,h2⟩ := ha (by exact_mod_cast hpos)
    exact ⟨h1, by rw [h2]; push_cast; ring⟩
  · intro hpos
    obtain ⟨h1,h2⟩ := hb (by exact_mod_cast hpos)
    exact ⟨h1, by rw [h2]; push_cast; ring⟩
  · rcases Set.mem_insert_iff.mp hρ with rfl|hs
    · exact_mod_cast hj 0 (by simp)
    · obtain rfl := Set.mem_singleton_iff.mp hs
      have H := (Rat.cast_le (K := ℝ)).mpr (hj (1/1000) (by simp))
      push_cast at H
      exact H

lemma q10 (ρ : ℝ) (hρ : ρ ∈ ({0,1/1000} : Set ℝ)) :
    1 < jerk ρ q3 37 := by
  rw [q6]
  rcases Set.mem_insert_iff.mp hρ with rfl | hs
  · norm_num
  · rw [Set.mem_singleton_iff.mp hs]
    norm_num

lemma q11 (first : ℕ) (ρ : ℝ) (hρ : ρ ∈ ({0,1/1000} : Set ℝ)) :
    relaxed ρ first 73 (13/25) q3 q3 (q5 ρ) := by
  obtain ⟨h0,h74,h37,_,_,ha,_⟩ := q4
  refine ⟨⟨by unfold q3; exact_mod_cast h0, by unfold q3; exact_mod_cast h74, ?_, ?_⟩, ?_⟩
  · exact fun i hi => ⟨(q9 ρ hρ i hi).1, le_rfl⟩
  · intro i _ hi
    unfold q3
    have H := (Rat.cast_le (K := ℝ)).mpr (ha ⟨i, by omega⟩)
    push_cast at H
    exact H
  · intro i hi
    by_cases he : i = 37
    · subst i
      have hc : q3 37 = 1 := by unfold q3; exact_mod_cast h37
      have hj := q10 ρ hρ
      simp [q5,hc,abs_of_pos (by linarith : 0 < jerk ρ q3 37),hj.le]
    · obtain ⟨hc, hh⟩ := q9 ρ hρ i hi
      obtain ⟨_,_,_,_,_,hj⟩ := hh he
      simp only [q5, if_neg he, le_refl, true_and]
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hc)).mpr
      apply le_of_sq_le_sq _ (by norm_num)
      simpa [mul_pow, sq_abs, Real.sq_sqrt hc.le] using hj

lemma q12 (first : ℕ) (hfirst : first ≤ 1) (ρ : ℝ) (hρ : ρ ∈ ({0,1/1000} : Set ℝ)) (x s : ℕ → ℝ)
    (hf : relaxed ρ first 73 (13/25) q3 x s) (i : ℕ) (hi : i ∈ grid 73) :
    q5 ρ i + (l i : ℝ)*(q3 36-x 36) + (r i : ℝ)*(q3 38-x 38) ≤ s i := by
  have hc := (q9 ρ hρ i hi).1
  have hw := hf.1.2.2.1 i hi
  have hs := hf.2 i hi
  by_cases he : i = 37
  · subst i
    have hl : l 37 = -1 := rfl
    have hr : r 37 = -1 := rfl
    have hj := (le_abs_self (jerk ρ x 37)).trans hs.2
    have hrho : 0 ≤ ρ := by
      rcases Set.mem_insert_iff.mp hρ with rfl|h
      · rfl
      · rw [Set.mem_singleton_iff.mp h]
        norm_num
    simp only [q5, if_pos rfl, hl, hr, Rat.cast_neg, Rat.cast_one, neg_one_mul]
    unfold jerk at hj ⊢
    norm_num only [if_true] at hj ⊢
    nlinarith [mul_nonneg hrho (sub_nonneg.mpr hw.2)]
  · obtain ⟨hl,hr,hder,ha,hb,_⟩ := (q9 ρ hρ i hi).2 he
    have hh := (q7 hw.1 hw.2 (add_nonneg hl hr) hder).trans hs.1
    have al : (l i : ℝ)*(q3 36-x 36) ≤ (l i : ℝ)*(q3 i-x i) := by
      rcases hl.eq_or_lt with h|h
      · simp [← h]
      · obtain ⟨h1,h2⟩ := ha h
        have h3 := (abs_le.mp (q8 hf.1.2.2.2 (hfirst.trans (Finset.mem_Icc.mp hi).1) h1 (by decide))).1
        apply mul_le_mul_of_nonneg_left _ hl
        rw [h2]
        push_cast at h3
        linarith
    have ar : (r i : ℝ)*(q3 38-x 38) ≤ (r i : ℝ)*(q3 i-x i) := by
      rcases hr.eq_or_lt with h|h
      · simp [← h]
      · obtain ⟨h1,h2⟩ := hb h
        have h3 := (abs_le.mp (q8 hf.1.2.2.2 (by omega) h1 (Finset.mem_Icc.mp hi).2)).2
        apply mul_le_mul_of_nonneg_left _ hr
        rw [h2]
        push_cast at h3
        linarith
    rw [q5, if_neg he]
    linarith



theorem OMA.solution : type_of% @OMA.S_arxiv_2310_07583.main := by
  refine ⟨73, 13/25, q3, by decide, by norm_num, ?_⟩
  intro first hfirst ρ hρ
  refine ⟨q3, q5 ρ, q11 first ρ hρ, ?_, ?_⟩
  · intro x s hf
    have H := Finset.sum_le_sum (fun i hi => q12 first hfirst ρ hρ x s hf i hi)
    obtain ⟨_,_,_,_,_,_,_,hl,hr⟩ := q4
    have hl' : (∑ i ∈ grid 73, (l i : ℝ)) = 0 := by exact_mod_cast hl
    have hr' : (∑ i ∈ grid 73, (r i : ℝ)) = 0 := by exact_mod_cast hr
    simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, hl',hr',zero_mul,add_zero] using H
  · intro hf
    have h := hf.2 37 (by decide)
    have hc : q3 37 = 1 := by unfold q3; exact_mod_cast q4.2.2.1
    have hj := q10 ρ hρ
    rw [hc, Real.sqrt_one, div_one, abs_of_pos (by linarith)] at h
    linarith
