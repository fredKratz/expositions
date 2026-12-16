import OMAStatements.S_oeis_a014176

/-!
# The silver-ratio limit for A179807

The defining triangle recurrence gives a Pell recurrence for the antidiagonal
sum with a nonnegative correction. The correction grows at most as (9/4)^n.
The columns of width at least five yield a lower bound proportional to (7/3)^n,
so the relative correction tends to zero. The successive ratios satisfy a
perturbed contraction around the positive fixed point 1 + sqrt 2.
-/

section

namespace A014176
open Finset

theorem triangle_zero (k : ℕ) : OMA.S_oeis_a014176.triangle 0 k = 0 := by rw [OMA.S_oeis_a014176.triangle]; simp

theorem triangle_col_one (n : ℕ) (hn : 0  <  n) : OMA.S_oeis_a014176.triangle n 1 = 1 := by
  rw [OMA.S_oeis_a014176.triangle]
  simp [hn.ne']

theorem triangle_eq_zero_of_lt {n k : ℕ} (h : n  <  k) : OMA.S_oeis_a014176.triangle n k = 0 := by
  rw [OMA.S_oeis_a014176.triangle]
  by_cases hn : n = 0
  · simp [hn]
  · have hk : k ≠ 1 := by omega
    simp [hn,hk,not_le_of_gt h]

theorem triangle_sum (n d : ℕ) : OMA.S_oeis_a014176.triangle n (d+2) =
    ∑ j ∈ range (d+1), (OMA.S_oeis_a014176.triangle (n-(j+1)) (d+1) + OMA.S_oeis_a014176.triangle (n-(j+1)) (d+2)) := by
  by_cases h : d+2 ≤ n
  · rw [OMA.S_oeis_a014176.triangle]
    simp [show n ≠ 0 by omega, show d+2 ≠ 1 by omega, h]
  · rw [triangle_eq_zero_of_lt (by omega : n  <  d+2)]
    symm
    apply sum_eq_zero
    intro j hj
    by_cases hn : n = 0
    · simp [hn, triangle_zero]
    · rw [triangle_eq_zero_of_lt (by omega : n-(j+1) < d+1),
        triangle_eq_zero_of_lt (by omega : n-(j+1) < d+2)]
      rfl

theorem triangle_successor (n d : ℕ) :
    OMA.S_oeis_a014176.triangle (n+1) (d+2) + (OMA.S_oeis_a014176.triangle (n+1-(d+2)) (d+1)+OMA.S_oeis_a014176.triangle (n+1-(d+2)) (d+2)) =
      2*OMA.S_oeis_a014176.triangle n (d+2) + OMA.S_oeis_a014176.triangle n (d+1) := by
  have h := triangle_sum (n+1) d
  rw [sum_range_succ'] at h
  simp only [Nat.add_sub_cancel] at h
  have he (j : ℕ) : n+1-(j+1+1)=n-(j+1) := by omega
  simp only [he] at h
  have hh := triangle_sum n d
  rw [sum_range_succ] at hh
  have hq : n+1-(d+2)=n-(d+1) := by omega
  rw [hq]
  omega

theorem a_succ_sum (n : ℕ) :
    OMA.S_oeis_a014176.a179807 (n+1) = 1 + ∑ j ∈ range n, OMA.S_oeis_a014176.triangle (n-j) (j+2) := by
  unfold OMA.S_oeis_a014176.a179807
  rw [sum_range_succ']
  simp only [Nat.sub_zero]
  rw [triangle_col_one (n+1) (by omega), add_comm]
  apply congrArg (1 + ·)
  apply sum_congr rfl
  intro j hj
  rw [show n+1-(j+1)=n-j by omega]

def error (n : ℕ) : ℕ :=
  ∑ j ∈ range (n+1), (OMA.S_oeis_a014176.triangle (n+1-j-(j+2)) (j+1) + OMA.S_oeis_a014176.triangle (n+1-j-(j+2)) (j+2))

theorem diagonal_rec (n : ℕ) :
    OMA.S_oeis_a014176.a179807 (n+2)+error n+1 = 2*OMA.S_oeis_a014176.a179807 (n+1)+OMA.S_oeis_a014176.a179807 n := by
  have ha0 : OMA.S_oeis_a014176.a179807 n = ∑ j ∈ range (n+1), OMA.S_oeis_a014176.triangle (n-j) (j+1) := by
    unfold OMA.S_oeis_a014176.a179807
    rw [sum_range_succ, Nat.sub_self, triangle_zero, add_zero]
  have ha1 : OMA.S_oeis_a014176.a179807 (n+1)=1+∑ j ∈ range (n+1), OMA.S_oeis_a014176.triangle (n-j) (j+2) := by
    rw [a_succ_sum, sum_range_succ, Nat.sub_self, triangle_zero, add_zero]
  have ha2 := a_succ_sum (n+1)
  have hs : ∑ j ∈ range (n+1),
      (OMA.S_oeis_a014176.triangle (n+1-j) (j+2)+(OMA.S_oeis_a014176.triangle (n+1-j-(j+2)) (j+1)+OMA.S_oeis_a014176.triangle (n+1-j-(j+2)) (j+2))) =
      ∑ j ∈ range (n+1), (2*OMA.S_oeis_a014176.triangle (n-j) (j+2)+OMA.S_oeis_a014176.triangle (n-j) (j+1)) := by
    apply sum_congr rfl
    intro j hj
    have hl := mem_range.mp hj
    simpa only [show n-j+1=n+1-j by omega] using triangle_successor (n-j) j
  unfold error
  rw [ha2, ha1, ha0]
  simp only [sum_add_distrib, ← mul_sum] at hs
  simp only [sum_add_distrib]
  omega

end A014176

end

section

namespace A014176
open Finset

theorem finite_geometric_bound {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ j ∈ range m, x^j ≤ 1/(1-x) := by
  have hi : (∑ j ∈ range m, x^j)*(1-x) = 1-x^m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [sum_range_succ, add_mul, ih, pow_succ]
        ring
  apply (le_div_iff₀ (sub_pos.mpr hx1)).mpr
  rw [hi]
  exact sub_le_self _ (pow_nonneg hx _)

private theorem gamma_sub {n j : ℕ} (hj : j ≤ n) :
    (9/4 : ℝ)^(n-j) = (9/4 : ℝ)^n*(4/9 : ℝ)^j := by
  rw [show (4/9 : ℝ)=(9/4 : ℝ)⁻¹ by norm_num, inv_pow]
  field_simp
  rw [← pow_add, Nat.sub_add_cancel hj]

theorem triangle_upper (n k : ℕ) : (OMA.S_oeis_a014176.triangle n k : ℝ) ≤ (9/4 : ℝ)^n*4^k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      simp only [triangle_zero, Nat.cast_zero, pow_zero, one_mul]
      positivity
    by_cases hkn : n < k
    · rw [triangle_eq_zero_of_lt hkn, Nat.cast_zero]
      positivity
    cases k with
    | zero =>
      rw [OMA.S_oeis_a014176.triangle]
      simp only [hn, if_false, Nat.zero_ne_one, show ¬2 ≤ 0 by decide, false_and, Nat.cast_zero]
      positivity
    | succ k =>
      cases k with
      | zero =>
        rw [show 0+1=1 by rfl, triangle_col_one n (by omega), Nat.cast_one]
        have h1 : 1 ≤ (9/4 : ℝ)^n := one_le_pow₀ (by norm_num)
        norm_num
        linarith
      | succ d =>
        change (OMA.S_oeis_a014176.triangle n (d+2) : ℝ) ≤ _
        rw [triangle_sum, Nat.cast_sum]
        push_cast
        have he (j : ℕ) (hj : j ∈ range (d+1)) :
            (9/4 : ℝ)^(n-(j+1))*4^(d+1) + (9/4 : ℝ)^(n-(j+1))*4^(d+2) =
              ((9/4 : ℝ)^n*4^(d+2))*(5/4 : ℝ)*(4/9 : ℝ)^(j+1) := by
          have hh := mem_range.mp hj
          rw [gamma_sub (by omega : j+1 ≤ n), show d+2=(d+1)+1 by omega, pow_succ (4:ℝ)]
          ring
        calc
          _ ≤ ∑ j ∈ range (d+1),
              ((9/4 : ℝ)^n*4^(d+2))*(5/4 : ℝ)*(4/9 : ℝ)^(j+1) := by
            apply sum_le_sum
            intro j hj
            rw [← he j hj]
            have hl := mem_range.mp hj
            exact add_le_add (ih (n-(j+1)) (by omega) _) (ih (n-(j+1)) (by omega) _)
          _ = ((9/4 : ℝ)^n*4^(d+2))*(5/4 : ℝ)*(4/9 : ℝ)*
              (∑ j ∈ range (d+1), (4/9 : ℝ)^j) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro j hj
            rw [pow_succ (4/9 : ℝ) j]
            ring
          _ ≤ _ := by
            have h := finite_geometric_bound (x := (4/9 : ℝ)) (by norm_num) (by norm_num) (d+1)
            have hc : 0 ≤ ((9/4 : ℝ)^n*4^(d+2))*(5/4 : ℝ)*(4/9 : ℝ) := by positivity
            calc
              _ ≤ (((9/4 : ℝ)^n*4^(d+2))*(5/4 : ℝ)*(4/9 : ℝ)) * (1/(1-(4/9:ℝ))) :=
                mul_le_mul_of_nonneg_left h hc
              _ = _ := by ring

theorem error_upper (n : ℕ) : (error n : ℝ) ≤ 100*(9/4 : ℝ)^n := by
  unfold error
  push_cast
  have he (j : ℕ) :
      (OMA.S_oeis_a014176.triangle (n+1-j-(j+2)) (j+1) : ℝ)+(OMA.S_oeis_a014176.triangle (n+1-j-(j+2)) (j+2) : ℝ) ≤ 
        (20*(9/4 : ℝ)^n)*(64/81 : ℝ)^j := by
    by_cases hj : 2*j ≤ n
    · have ht : n+1-j-(j+2) ≤ n-2*j := by omega
      have hγ : (9/4 : ℝ)^(n+1-j-(j+2)) ≤ (9/4 : ℝ)^(n-2*j) :=
        pow_le_pow_right₀ (by norm_num) ht
      calc
        _ ≤ (9/4 : ℝ)^(n-2*j)*4^(j+1)+(9/4 : ℝ)^(n-2*j)*4^(j+2) := by
          refine add_le_add ((triangle_upper _ _).trans ?_) ((triangle_upper _ _).trans ?_)
          all_goals exact mul_le_mul_of_nonneg_right hγ (by positivity)
        _ = _ := by
          rw [gamma_sub hj, pow_mul, show (4/9 : ℝ)^2=16/81 by norm_num,
            show (64/81 : ℝ)=4*(16/81) by norm_num, mul_pow]
          rw [show j+2=(j+1)+1 by omega]
          simp only [pow_succ]
          ring
    · have hz : n+1-j-(j+2)=0 := by omega
      simp only [hz, triangle_zero, Nat.cast_zero, zero_add]
      positivity
  calc
    _ ≤ ∑ j ∈ range (n+1), (20*(9/4 : ℝ)^n)*(64/81 : ℝ)^j :=
      sum_le_sum (fun j _ => he j)
    _ = _ * ∑ j ∈ range (n+1), (64/81 : ℝ)^j := by rw [mul_sum]
    _ ≤ _ := by
      have h := finite_geometric_bound (x := (64/81 : ℝ)) (by norm_num) (by norm_num) (n+1)
      calc
        _ ≤ (20*(9/4 : ℝ)^n)*(1/(1-(64/81 : ℝ))) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (20*(1/(1-(64/81 : ℝ))))*(9/4 : ℝ)^n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end A014176

end

section

namespace A014176
open Finset

def wide (n : ℕ) : ℕ := ∑ i ∈ range n, OMA.S_oeis_a014176.triangle (n-(i+4)) (i+5)

theorem wide_pad {n L : ℕ} (h : n ≤ L) :
    wide n = ∑ i ∈ range L, OMA.S_oeis_a014176.triangle (n-(i+4)) (i+5) := by
  unfold wide
  apply sum_subset (range_mono h)
  intro i hi hm
  have he : n-(i+4)=0 := by simp only [mem_range,not_lt] at hm; omega
  rw [he,triangle_zero]

private theorem diag_pad {n L : ℕ} (h : n ≤ L) :
    OMA.S_oeis_a014176.a179807 n = ∑ i ∈ range L, OMA.S_oeis_a014176.triangle (n-i) (i+1) := by
  unfold OMA.S_oeis_a014176.a179807
  apply sum_subset (range_mono h)
  intro i hi hm
  have he : n-i=0 := by simp only [mem_range,not_lt] at hm; omega
  rw [he,triangle_zero]

theorem wide_le_a (n : ℕ) : wide n ≤ OMA.S_oeis_a014176.a179807 n := by
  rw [diag_pad (L:=4+n) (by omega), sum_range_add]
  unfold wide
  have he : (∑ i ∈ range n, OMA.S_oeis_a014176.triangle (n-(4+i)) (4+i+1)) = wide n := by
    unfold wide
    apply sum_congr rfl
    intro i hi
    rw [show 4+i=i+4 by omega, show i+4+1=i+5 by omega]
  rw [he]
  exact Nat.le_add_left _ _

private theorem wide_cross {m L : ℕ} (h : m ≤ L) :
    wide (m-1) ≤ ∑ i ∈ range L, OMA.S_oeis_a014176.triangle (m-(i+4)) (i+4) := by
  cases L with
  | zero =>
    have hm : m=0 := by omega
    subst m
    simp [wide]
  | succ L =>
    rw [wide_pad (L:=L) (by omega : m-1 ≤ L), sum_range_succ']
    have he : (∑ i ∈ range L, OMA.S_oeis_a014176.triangle (m-(i+1+4)) (i+1+4)) =
        ∑ i ∈ range L, OMA.S_oeis_a014176.triangle (m-1-(i+4)) (i+5) := by
      apply sum_congr rfl
      intro i hi
      rw [show m-(i+1+4)=m-1-(i+4) by omega, show i+1+4=i+5 by omega]
    rw [he]
    exact Nat.le_add_right _ _

theorem wide_rec_le (n : ℕ) :
    ∑ j ∈ range 4, (wide (n-(j+1))+wide (n-(j+2))) ≤ wide n := by
  calc
    _ ≤ ∑ j ∈ range 4, ∑ i ∈ range n,
        (OMA.S_oeis_a014176.triangle (n-(i+4)-(j+1)) (i+5)+OMA.S_oeis_a014176.triangle (n-(i+4)-(j+1)) (i+4)) := by
      apply sum_le_sum
      intro j hj
      simp only [sum_add_distrib]
      have he (i : ℕ) : n-(i+4)-(j+1)=n-(j+1)-(i+4) := by omega
      simp only [he]
      rw [← wide_pad (by omega : n-(j+1) ≤ n)]
      exact add_le_add_right (by
        have h := wide_cross (m:=n-(j+1)) (L:=n) (by omega)
        simpa only [show n-(j+1)-1=n-(j+2) by omega] using h) _
    _ = ∑ i ∈ range n, ∑ j ∈ range 4,
        (OMA.S_oeis_a014176.triangle (n-(i+4)-(j+1)) (i+5)+OMA.S_oeis_a014176.triangle (n-(i+4)-(j+1)) (i+4)) := sum_comm
    _ ≤ _ := by
      unfold wide
      apply sum_le_sum
      intro i hi
      rw [show i+5=(i+3)+2 by omega, triangle_sum]
      simp only [show i+3+1=i+4 by omega, show i+3+2=i+5 by omega, add_comm]
      exact sum_le_sum_of_subset (range_mono (by omega : 4 ≤ i+4))

private theorem triangle_pos {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) : 0 < OMA.S_oeis_a014176.triangle n k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [triangle_col_one n (by omega)]; decide
    | succ d =>
      change 0 < OMA.S_oeis_a014176.triangle n (d+2)
      rw [triangle_sum]
      have h0 : 0 ∈ range (d+1) := mem_range.mpr (by omega)
      have hsingle := single_le_sum (f:=fun j => OMA.S_oeis_a014176.triangle (n-(j+1)) (d+1)+OMA.S_oeis_a014176.triangle (n-(j+1)) (d+2))
        (fun _ _ => Nat.zero_le _) h0
      have hpos := ih (n:=n-1) (by omega) (by omega)
      simpa only [zero_add] using lt_of_lt_of_le (show 0 < OMA.S_oeis_a014176.triangle (n-1) (d+1)+OMA.S_oeis_a014176.triangle (n-1) (d+2) by omega) hsingle

theorem wide_pos {n : ℕ} (hn : 9 ≤ n) : 0 < wide n := by
  have h0 : 0 ∈ range n := mem_range.mpr (by omega)
  have hs := single_le_sum (f:=fun i => OMA.S_oeis_a014176.triangle (n-(i+4)) (i+5)) (fun _ _ => Nat.zero_le _) h0
  exact (triangle_pos (by omega : 0 < 0+5) (by omega : 0+5 ≤ n-(0+4))).trans_le hs

private theorem beta_sub {n j : ℕ} (hj : j ≤ n) :
    (7/3 : ℝ)^(n-j)=(7/3 : ℝ)^n*(3/7 : ℝ)^j := by
  rw [show (3/7 : ℝ)=(7/3 : ℝ)⁻¹ by norm_num, inv_pow]
  field_simp
  rw [← pow_add,Nat.sub_add_cancel hj]

theorem wide_lower (n : ℕ) (hn : 9 ≤ n) :
    (3/7 : ℝ)^13*(7/3 : ℝ)^n ≤ (wide n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hh : n ≤ 13
    · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7/3) hh
      have h1 : (3/7 : ℝ)^13*(7/3 : ℝ)^13=1 := by norm_num
      have hpos := wide_pos hn
      exact (le_of_eq_of_le h1 (by exact_mod_cast hpos)).trans' (mul_le_mul_of_nonneg_left hp (by positivity))
    · have hrec := wide_rec_le n
      have hr : (∑ j ∈ range 4, ((wide (n-(j+1)) : ℝ)+(wide (n-(j+2)) : ℝ))) ≤ 
          (wide n : ℝ) := by exact_mod_cast hrec
      let C : ℝ := (3/7 : ℝ)^13*(7/3 : ℝ)^n
      have ht : ∑ j ∈ range 4, (C*((3/7 : ℝ)^(j+1)+(3/7 : ℝ)^(j+2))) ≤ 
          ∑ j ∈ range 4, ((wide (n-(j+1)) : ℝ)+(wide (n-(j+2)) : ℝ)) := by
        apply sum_le_sum
        intro j hj
        have hj4 := mem_range.mp hj
        have h1 := ih (n-(j+1)) (by omega) (by omega)
        have h2 := ih (n-(j+2)) (by omega) (by omega)
        rw [beta_sub (by omega : j+1 ≤ n)] at h1
        rw [beta_sub (by omega : j+2 ≤ n)] at h2
        simpa only [C,mul_add,mul_assoc] using add_le_add h1 h2
      have hb : C ≤ ∑ j ∈ range 4, C*((3/7 : ℝ)^(j+1)+(3/7 : ℝ)^(j+2)) := by
        rw [← mul_sum]
        have hcoef : (1:ℝ) ≤ ∑ j ∈ range 4, ((3/7 : ℝ)^(j+1)+(3/7 : ℝ)^(j+2)) := by
          norm_num [sum_range_succ]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hcoef (show 0 ≤ C by dsimp [C]; positivity)
      exact hb.trans (ht.trans hr)

end A014176

end

section

namespace A014176
open Filter
open scoped Topology

noncomputable def ratio (n : ℕ) : ℝ := (OMA.S_oeis_a014176.a179807 (n+2) : ℝ)/OMA.S_oeis_a014176.a179807 (n+1)
noncomputable def relError (n : ℕ) : ℝ := ((error (n+1) : ℝ)+1)/OMA.S_oeis_a014176.a179807 (n+2)

theorem a_pos (n : ℕ) : 0  <  OMA.S_oeis_a014176.a179807 (n+1) := by
  rw [a_succ_sum]
  omega

theorem ratio_pos (n : ℕ) : 0  <  ratio n := by
  unfold ratio
  exact div_pos (by exact_mod_cast a_pos (n+1)) (by exact_mod_cast a_pos n)

theorem error_nonneg (n : ℕ) : 0 ≤ relError n := by unfold relError; positivity

theorem ratio_rec (n : ℕ) : ratio (n+1)=2+1/ratio n-relError n := by
  have h : (OMA.S_oeis_a014176.a179807 (n+3) : ℝ)+(error (n+1) : ℝ)+1=2*(OMA.S_oeis_a014176.a179807 (n+2) : ℝ)+OMA.S_oeis_a014176.a179807 (n+1) := by
    exact_mod_cast diagonal_rec (n+1)
  have hA : (OMA.S_oeis_a014176.a179807 (n+2) : ℝ) ≠ 0 := by exact_mod_cast (a_pos (n+1)).ne'
  unfold ratio relError
  rw [one_div, inv_div]
  field_simp
  linarith

theorem relError_limit : Tendsto relError atTop (𝓝 0) := by
  let C : ℝ := (3/7 : ℝ)^13
  let K : ℝ := 101*(9/4)/(C*(7/3)^2)
  have hg : Tendsto (fun n : ℕ => K*(27/28 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (27/28 : ℝ)) (by norm_num)).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall error_nonneg) ?_
  filter_upwards [eventually_ge_atTop (7 : ℕ)] with n hn
  have h1 : (error (n+1) : ℝ)+1 ≤ 101*(9/4 : ℝ)^(n+1) := by
    have ha := error_upper (n+1)
    have hb : 1 ≤ (9/4 : ℝ)^(n+1) := one_le_pow₀ (by norm_num)
    linarith
  have h2 : C*(7/3 : ℝ)^(n+2) ≤ (OMA.S_oeis_a014176.a179807 (n+2) : ℝ) :=
    (wide_lower (n+2) (by omega)).trans (by exact_mod_cast wide_le_a (n+2))
  have hpos : 0  <  C*(7/3 : ℝ)^(n+2) := by dsimp only [C]; positivity
  calc
    _ ≤ ((error (n+1) : ℝ)+1)/(C*(7/3 : ℝ)^(n+2)) :=
      div_le_div_of_nonneg_left (by positivity) hpos h2
    _ ≤ (101*(9/4 : ℝ)^(n+1))/(C*(7/3 : ℝ)^(n+2)) :=
      div_le_div_of_nonneg_right h1 hpos.le
    _ = _ := by
      have hpow : (27/28 : ℝ)^n=(9/4 : ℝ)^n/(7/3 : ℝ)^n := by
        rw [show (27/28 : ℝ)=(9/4)/(7/3) by norm_num]
        exact div_pow _ _ _
      rw [hpow]
      dsimp only [K]
      rw [pow_succ (9/4 : ℝ), pow_add (7/3 : ℝ)]
      have hC : C≠0 := by dsimp only [C]; positivity
      field_simp

private theorem perturbed_contraction (d e : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n) (he0 : ∀ n, 0 ≤ e n)
    (he : Tendsto e atTop (𝓝 0))
    (M : ℕ) (hstep : ∀ n, M ≤ n → d (n+1) ≤ (1/2 : ℝ)*d n+e n) :
    Tendsto d atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.mp he (ε/4) (by positivity)
  let N := max N' M
  have htail (k : ℕ) : e (N+k) ≤ ε/4 := by
    have hh := hN' (N+k) (by dsimp only [N]; omega)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (he0 _)] using hh.le
  have hi (k : ℕ) : d (N+k) ≤ (1/2 : ℝ)^k*d N+ε/2 := by
    induction k with
    | zero => simp only [add_zero,pow_zero,one_mul]; linarith
    | succ k ih =>
      have hh := hstep (N+k) (by dsimp only [N]; omega)
      have h := mul_le_mul_of_nonneg_left ih (by norm_num : 0 ≤ (1/2:ℝ))
      rw [pow_succ]
      have he' := htail k
      change d (N+k+1) ≤ _
      linarith
  have hg : Tendsto (fun k : ℕ => (1/2 : ℝ)^k*d N) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_const (d N)
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hg (ε/2) (by positivity)
  refine ⟨N+K, ?_⟩
  intro n hn
  let k := n-N
  have hk : K ≤ k := by dsimp only [k]; omega
  have hnk : N+k=n := by dsimp only [k]; omega
  have hT := hi k
  have hv := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (pow_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)) _) (hd N))] at hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd _), ← hnk]
  linarith

theorem ratio_limit : Tendsto ratio atTop (𝓝 (1+Real.sqrt 2)) := by
  let L : ℝ := 1+Real.sqrt 2
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg (2:ℝ)
  have hL : 2  <  L := by dsimp only [L]; nlinarith
  have hLp : 0  <  L := by linarith
  have hfix : L=2+1/L := by
    field_simp
    dsimp only [L]
    nlinarith
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp relError_limit 1 (by norm_num)
  have hlower : ∀ n, N+1 ≤ n → 1 ≤ ratio n := by
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have he := hN k (by omega)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (error_nonneg _)] at he
    rw [ratio_rec]
    have hq := div_nonneg (by norm_num : 0 ≤ (1:ℝ)) (ratio_pos k).le
    linarith
  let d := fun n => |ratio n-L|
  have hd (n : ℕ) : 0 ≤ d n := abs_nonneg _
  have hstep (n : ℕ) (hn : N+1 ≤ n) : d (n+1) ≤ (1/2:ℝ)*d n+relError n := by
    have h1 : 1 ≤ ratio n := hlower n hn
    have hden : 0  <  ratio n*L := mul_pos (ratio_pos n) hLp
    have ht : 2 ≤ ratio n*L := by nlinarith
    have heq : 1/ratio n-1/L=(L-ratio n)/(ratio n*L) := by
      field_simp
    have ha : |1/ratio n-1/L| ≤ (1/2:ℝ)*|ratio n-L| := by
      rw [heq, abs_div, abs_of_nonneg hden.le, abs_sub_comm L (ratio n)]
      apply (div_le_iff₀ hden).mpr
      have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ (1/2:ℝ)*|ratio n-L| by positivity)
      linarith
    have hh : ratio (n+1)-L=(1/ratio n-1/L)-relError n := by
      rw [ratio_rec]
      linarith
    change |ratio (n+1)-L| ≤ (1/2:ℝ)*|ratio n-L|+relError n
    rw [hh]
    calc
      _ ≤ |1/ratio n-1/L|+relError n := by
        simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg (error_nonneg _)] using
          (abs_add_le (1/ratio n-1/L) (-relError n))
      _ ≤ _ := add_le_add_left ha _
  have ht := perturbed_contraction d relError hd error_nonneg relError_limit (N+1) hstep
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨M, fun n hn => ?_⟩
  simpa only [Real.dist_eq, d, sub_zero, abs_abs] using hM n hn

end A014176

end

theorem OMA.solution : type_of% @OMA.S_oeis_a014176.main := A014176.ratio_limit
