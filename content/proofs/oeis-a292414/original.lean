import OMAStatements.S_oeis_a292414

/-! # Weighted distinct-part partitions in OEIS A292414 -/

namespace A292414
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

/-- The first N factors. The coefficient of degree n stabilizes when N reaches n. -/
def product (n N : ℕ) : ℕ⟦X⟧ :=
  ∏ i ∈ range N, (1+C (2^n : ℕ)*X^(i+1))

def a (n : ℕ) : ℕ := coeff n (product n n)

theorem stabilizes (n N : ℕ) (h : n ≤ N) : coeff n (product n N)=a n := by
  induction N,h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [product,prod_range_succ,mul_add,mul_one,map_add,← mul_assoc,coeff_mul_X_pow']
    simp only [if_neg (show ¬ N+1 ≤ n by omega),add_zero]
    exact ih

private def weight (s : Finset ℕ) := ∑ i ∈ s, (i+1)

private theorem expansion (n : ℕ) :
    a n = ∑ s ∈ (range n).powerset, if n=weight s then 2^(n*s.card) else 0 := by
  rw [a,product,prod_one_add,map_sum]
  apply sum_congr rfl
  intro s hs
  rw [prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,← map_pow,coeff_C_mul_X_pow,
    ← pow_mul]
  rfl

private theorem min_weight (s : Finset ℕ) : s.card*(s.card+1) ≤ 2*weight s := by
  induction s using Finset.induction_on_max with
  | empty => simp [weight]
  | insert i s hi ih =>
    have hni : i∉s := fun h => Nat.lt_irrefl _ (hi i h)
    have hcard : s.card ≤ i := by
      have sub : s ⊆ range i := fun x hx => mem_range.mpr (hi x hx)
      simpa using card_le_card sub
    rw [card_insert_of_notMem hni]
    simp only [weight,sum_insert hni] at *
    nlinarith

private theorem weight_range (k : ℕ) : 2*weight (range k)=k*(k+1) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    simp only [weight,sum_range_succ] at *
    nlinarith

private theorem witness {n k : ℕ} (h : weight (range (k+1)) ≤ n) :
    ∃ s ∈ (range n).powerset, weight s=n ∧ s.card=k+1 := by
  have hle : weight (range k)+k+1 ≤ n := by
    simpa only [weight,sum_range_succ,add_assoc] using h
  let i := n-weight (range k)-1
  have hik : k ≤ i := by dsimp [i]; omega
  have hin : i<n := by dsimp [i]; omega
  have hi : i∉range k := by simpa using hik
  refine ⟨insert i (range k),mem_powerset.mpr ?_,?_,?_⟩
  · exact insert_subset (mem_range.mpr hin) (range_mono (by omega))
  · simp only [weight,sum_insert hi]
    change i+1+weight (range k)=n
    dsimp [i]; omega
  · simp [hi]

/-- The maximum possible number of distinct parts is within one of √(2n).
These two powers of two suffice to determine the logarithmic asymptotic. -/
theorem bounds (n : ℕ) (hn : 2 ≤ n) :
    2^(n*((2*n).sqrt-1)) ≤ a n ∧ a n ≤ 2^(n*((2*n).sqrt+1)) := by
  have hm : 2 ≤ (2*n).sqrt := Nat.le_sqrt.mpr (by omega)
  have hlo := Nat.sqrt_le' (2*n)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hk
  have hw := weight_range (k+1)
  have hl : weight (range (k+1)) ≤ n := by rw [hk] at hlo; nlinarith
  obtain ⟨s,hs,hw',hcard⟩ := witness hl
  rw [expansion]
  constructor
  · have hterm := Finset.single_le_sum (f := fun u : Finset ℕ =>
        if n=weight u then 2^(n*u.card) else 0) (fun _ _ => Nat.zero_le _) hs
    simpa only [hw',if_pos rfl,if_true,hcard,hk,show k+2-1=k+1 by omega] using hterm
  · calc
      _ ≤ ∑ _s ∈ (range n).powerset, 2^(n*(2*n).sqrt) := by
        apply sum_le_sum
        intro s hs
        split_ifs with he
        · have hmin := min_weight s
          rw [← he] at hmin
          have h : s.card ≤ (2*n).sqrt := Nat.le_sqrt.mpr (by nlinarith)
          exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)
        · exact Nat.zero_le _
      _ = 2^(n*((2*n).sqrt+1)) := by
        simp only [sum_const,card_powerset,card_range,nsmul_eq_mul]
        change 2^n * 2^(n*(2*n).sqrt) = 2^(n*((2*n).sqrt+1))
        rw [← pow_add]
        congr 1
        ring

end
end A292414

/-! # Kotesovec’s logarithmic asymptotic for weighted distinct partitions -/

namespace A292414
open Filter Asymptotics
open scoped Topology Asymptotics

private theorem log_bounds (n : ℕ) (hn : 2 ≤ n) :
    (n:ℝ)*(Real.sqrt (2*n)-2)*Real.log 2 ≤ Real.log (a n) ∧
    Real.log (a n) ≤ n*(Real.sqrt (2*n)+2)*Real.log 2 := by
  obtain ⟨hl,hu⟩ := bounds n hn
  let m := (2*n).sqrt
  have hm : 1 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hmle : (m:ℝ) ≤ Real.sqrt (2*n) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' (2*n)
  have hmlt : Real.sqrt (2*n)<(m:ℝ)+1 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' (2*n)
  have hL : (2:ℝ)^(n*(m-1)) ≤ (a n:ℝ) := by exact_mod_cast hl
  have hU : (a n:ℝ) ≤ (2:ℝ)^(n*(m+1)) := by exact_mod_cast hu
  have hl' := Real.log_le_log (by positivity) hL
  have hu' := Real.log_le_log (lt_of_lt_of_le (by positivity) hL) hU
  rw [Real.log_pow] at hl' hu'
  simp only [Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,Nat.cast_add] at hl' hu'
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  constructor
  · refine le_trans ?_ hl'
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hlog
  · refine le_trans hu' ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hlog

private theorem main_term (n : ℕ) (hn : 0<n) :
    Real.sqrt 2 * Real.log 2 * (n:ℝ)^(3/2:ℝ) =
      (n:ℝ)*Real.sqrt (2*n)*Real.log 2 := by
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,
    ← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num)]
  ring

/-- The quotient converges to one from the actual generating-product coefficients. -/
theorem ratio_limit : Tendsto
    (fun n : ℕ => Real.log (a n)/(Real.sqrt 2 * Real.log 2 * (n:ℝ)^(3/2:ℝ)))
    atTop (𝓝 1) := by
  let e := fun n : ℕ => 2/Real.sqrt (2*(n:ℝ))
  have he : Tendsto e atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)
    simpa only [e,div_eq_mul_inv,mul_zero,Function.comp_def] using hi.const_mul 2
  have below : Tendsto (fun n => 1-e n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
  have above : Tendsto (fun n => 1+e n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add he
  have hb (n : ℕ) (hn : 2 ≤ n) :
      1-e n ≤ Real.log (a n)/(Real.sqrt 2*Real.log 2*(n:ℝ)^(3/2:ℝ)) ∧
      Real.log (a n)/(Real.sqrt 2*Real.log 2*(n:ℝ)^(3/2:ℝ)) ≤ 1+e n := by
    obtain ⟨hl,hu⟩ := log_bounds n hn
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hs : 0 < Real.sqrt (2*(n:ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hg : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hd : 0 < (n:ℝ)*Real.sqrt (2*n)*Real.log 2 := by positivity
    rw [main_term n (by omega),le_div_iff₀ hd,div_le_iff₀ hd]
    dsimp only [e]
    constructor
    · calc
        (1-2/Real.sqrt (2*(n:ℝ)))*(n*Real.sqrt (2*n)*Real.log 2) =
            n*(Real.sqrt (2*n)-2)*Real.log 2 := by field_simp [hs.ne']
        _ ≤ _ := hl
    · calc
        _ ≤ n*(Real.sqrt (2*n)+2)*Real.log 2 := hu
        _ = (1+2/Real.sqrt (2*(n:ℝ)))*(n*Real.sqrt (2*n)*Real.log 2) := by
          field_simp [hs.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' below above
  · filter_upwards [eventually_ge_atTop 2] with n hn using (hb n hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn using (hb n hn).2

theorem asymptotic :
    (fun n : ℕ => Real.log (a n)) ~[atTop]
      (fun n : ℕ => Real.sqrt 2 * Real.log 2 * (n:ℝ)^(3/2:ℝ)) :=
  isEquivalent_of_tendsto_one ratio_limit

end A292414

/-! # The literal infinite product defining A292414 -/

namespace A292414
open PowerSeries Filter Finset
open scoped PowerSeries PowerSeries.WithPiTopology Topology Asymptotics
noncomputable section

/-- The formal generating product for the fixed parameter n. -/
def infiniteProduct (n : ℕ) : ℕ⟦X⟧ := ∏' i : ℕ, (1+C (2^n:ℕ)*X^(i+1))

theorem multipliable (n : ℕ) : Multipliable (fun i : ℕ => (1+C (2^n:ℕ)*X^(i+1) : ℕ⟦X⟧)) := by
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with i hi
  have h : (b:ℕ∞)<(i+1:ℕ) := by exact_mod_cast (Nat.lt_succ_of_le hi)
  apply lt_of_lt_of_le h
  calc
    ((i+1:ℕ):ℕ∞) = order ((X:ℕ⟦X⟧)^(i+1)) := (order_X_pow _).symm
    _ ≤ order (C (2^n:ℕ)) + order ((X:ℕ⟦X⟧)^(i+1)) := le_add_self
    _ ≤ _ := le_order_mul _ _

theorem coeff_infinite_product (n : ℕ) : coeff n (infiniteProduct n)=a n := by
  have h := (multipliable n).hasProd.tendsto_prod_nat
  have hc := (WithPiTopology.continuous_coeff ℕ n).continuousAt.tendsto.comp h
  have he : Tendsto (fun N => coeff n (product n N)) atTop (𝓝 (a n)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop n] with N hN using (stabilizes n N hN).symm)
  exact tendsto_nhds_unique hc he

/-- Kotesovec’s conjecture expressed directly in terms of the original infinite product. -/
theorem infinite_product_asymptotic :
    (fun n : ℕ => Real.log ((coeff n (infiniteProduct n) : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ => Real.sqrt 2*Real.log 2*(n:ℝ)^(3/2:ℝ)) := by
  simpa only [coeff_infinite_product] using asymptotic

end
end A292414

theorem OMA.solution : type_of% @OMA.S_oeis_a292414.main :=
  A292414.infinite_product_asymptotic
