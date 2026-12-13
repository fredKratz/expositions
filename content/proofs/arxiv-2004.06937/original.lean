import OMAStatements.S_arxiv_2004_06937

open Set MeasureTheory Complex Filter Topology

namespace OMAAux

theorem Lid (c m ε : ℝ) (v : ℕ → ℂ)
    (heq : ∀ N : ℕ, (((c:ℂ)*((N:ℂ)+1)^2 + ((N:ℂ)+1)*(m:ℂ) - (ε:ℂ)*I) * v (N+1) =
      ((N:ℂ)+1)*(N:ℂ)/2 * v N + ((N:ℂ)+1)*((N:ℂ)+2)/2 * v (N+2))) :
    ∀ N : ℕ, ((N:ℝ)*(N+1)/2) * (starRingEnd ℂ (v N) * v (N+1)).im
      = -ε * ∑ n ∈ Finset.range N, ‖v (n+1)‖^2 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add (-ε), ← ih]
    have h := congrArg (fun z => (starRingEnd ℂ (v (N+1)) * z).im) (heq N)
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.div_re,
      Complex.div_im, pow_two, Complex.one_re, Complex.one_im] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    push_cast
    norm_num at h
    rw [show N + 1 + 1 = N + 2 from rfl]
    linear_combination (-1:ℝ) * h

theorem Aineq (c m ε : ℝ) (v : ℕ → ℂ)
    (heq : ∀ N : ℕ, (((c:ℂ)*((N:ℂ)+1)^2 + ((N:ℂ)+1)*(m:ℂ) - (ε:ℂ)*I) * v (N+1) =
      ((N:ℂ)+1)*(N:ℂ)/2 * v N + ((N:ℂ)+1)*((N:ℂ)+2)/2 * v (N+2))) (N : ℕ) :
    2*(c*((N:ℝ)+1)+m) * (((N:ℝ)+1) * ‖v (N+1)‖) ≤
      ((N:ℝ)+1) * ((N:ℝ) * ‖v N‖ + ((N:ℝ)+2) * ‖v (N+2)‖) := by
  have h := congrArg (fun z => ‖2 * z‖) (heq N)
  have e1 : 2 * (((N:ℂ)+1)*(N:ℂ)/2 * v N + ((N:ℂ)+1)*((N:ℂ)+2)/2 * v (N+2))
      = ((N:ℂ)+1) * ((N:ℂ) * v N + ((N:ℂ)+2) * v (N+2)) := by ring
  rw [e1] at h
  have hre : ((((c:ℂ)*((N:ℂ)+1)^2 + ((N:ℂ)+1)*(m:ℂ) - (ε:ℂ)*I))).re
      = c*((N:ℝ)+1)^2 + ((N:ℝ)+1)*m := by
    simp [pow_two]
  have hle := Complex.re_le_norm (((c:ℂ)*((N:ℂ)+1)^2 + ((N:ℂ)+1)*(m:ℂ) - (ε:ℂ)*I))
  rw [hre] at hle
  rw [norm_mul, norm_mul, norm_mul] at h
  have n1 : ‖((N:ℂ)+1)‖ = (N:ℝ)+1 := by
    rw [show ((N:ℂ)+1) = ((N+1:ℕ):ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring
  have n2 : ‖((N:ℂ)+2)‖ = (N:ℝ)+2 := by
    rw [show ((N:ℂ)+2) = ((N+2:ℕ):ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring
  have tri := norm_add_le ((N:ℂ) * v N) (((N:ℂ)+2) * v (N+2))
  rw [norm_mul, norm_mul, n2, Complex.norm_natCast] at tri
  rw [n1] at h
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h2] at h
  have hv := norm_nonneg (v (N+1))
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_right hle hv]

theorem core (c m ε : ℝ) (hc : 1 < c) (hε : ε = 1 ∨ ε = -1) (v : ℕ → ℂ) (v0 : v 0 = 0)
    (htend : Tendsto (fun n => ‖v n‖) atTop (𝓝 0))
    (heq : ∀ N : ℕ, (((c:ℂ)*((N:ℂ)+1)^2 + ((N:ℂ)+1)*(m:ℂ) - (ε:ℂ)*I) * v (N+1) =
      ((N:ℂ)+1)*(N:ℂ)/2 * v N + ((N:ℂ)+1)*((N:ℂ)+2)/2 * v (N+2))) :
    ∀ k, v k = 0 := by
  intro k
  by_contra hk
  have hk0 : k ≠ 0 := by rintro rfl; exact hk v0
  have hvk : 0 < ‖v k‖ := norm_pos_iff.mpr hk
  set x : ℕ → ℝ := fun n => (n:ℝ) * ‖v n‖ with hx
  have xnn : ∀ n, 0 ≤ x n := fun n => mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)
  -- (B)
  have hB : ∀ N, k ≤ N → 2 * ‖v k‖^2 ≤ x N * x (N+1) := by
    intro N hN
    have hL := Lid c m ε v heq N
    have hS : ‖v k‖^2 ≤ ∑ n ∈ Finset.range N, ‖v (n+1)‖^2 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk0
      exact Finset.single_le_sum (f := fun n => ‖v (n+1)‖^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr (by omega))
    have him := Complex.abs_im_le_norm (starRingEnd ℂ (v N) * v (N+1))
    rw [norm_mul, Complex.norm_conj] at him
    have hN0 : (0:ℝ) ≤ (N:ℝ)*(N+1)/2 := by positivity
    have h1 : |(N:ℝ)*(N+1)/2 * (starRingEnd ℂ (v N) * v (N+1)).im| ≤
        (N:ℝ)*(N+1)/2 * (‖v N‖ * ‖v (N+1)‖) := by
      rw [abs_mul, abs_of_nonneg hN0]; exact mul_le_mul_of_nonneg_left him hN0
    rw [hL] at h1
    have h2 : |-ε * ∑ n ∈ Finset.range N, ‖v (n+1)‖^2| = ∑ n ∈ Finset.range N, ‖v (n+1)‖^2 := by
      have hnn : 0 ≤ ∑ n ∈ Finset.range N, ‖v (n+1)‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      rcases hε with rfl | rfl <;> simp [abs_of_nonneg hnn]
    rw [h2] at h1
    simp only [hx]; push_cast
    nlinarith
  -- (A)
  set c' := (c+1)/2 with hc'
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2*|m|/(c-1))
  have hA : ∀ N, N0 ≤ N → 2 * c' * x (N+1) ≤ x N + x (N+2) := by
    intro N hN
    have h := Aineq c m ε v heq N
    have hNr : (N0:ℝ) ≤ N := by exact_mod_cast hN
    have hm : 2*|m| < (c-1) * ((N:ℝ)+1) := by
      rw [div_lt_iff₀ (by linarith)] at hN0; nlinarith
    have hm2 : c' * ((N:ℝ)+1) ≤ c*((N:ℝ)+1)+m := by
      rw [hc']; nlinarith [neg_abs_le m]
    simp only [hx]; push_cast
    have hp : (0:ℝ) < (N:ℝ)+1 := by positivity
    have hv := norm_nonneg (v (N+1))
    have : 2 * c' * (((N:ℝ)+1) * (((N:ℝ)+1) * ‖v (N+1)‖)) ≤
        ((N:ℝ)+1) * ((N:ℝ) * ‖v N‖ + ((N:ℝ)+2) * ‖v (N+2)‖) := by
      nlinarith [mul_le_mul_of_nonneg_right hm2 (mul_nonneg hp.le hv)]
    refine le_of_mul_le_mul_left ?_ hp
    linarith [this]
  -- constants
  set σ := 2 * ‖v k‖ with hσ
  set β := (c-1) * σ with hβ
  have hβp : 0 < β := by rw [hβ, hσ]; nlinarith
  have hs : ∀ N, k ≤ N → σ ≤ x N + x (N+1) := by
    intro N hN
    have := hB N hN
    nlinarith [xnn N, xnn (N+1), sq_nonneg (x N - x (N+1))]
  obtain ⟨K1, hK1⟩ : ∃ K1, ∀ n, K1 ≤ n → ‖v n‖ ≤ β/8 := by
    have := (htend.eventually (ge_mem_nhds (show (0:ℝ) < β/8 by linarith)))
    simpa using this
  set K := k + N0 + K1 with hK
  set D : ℕ → ℝ := fun j => (x (K+j+1) + x (K+j+2)) - (x (K+j) + x (K+j+1)) with hD
  have hDj : ∀ j:ℕ, D 0 + j * β ≤ D j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have a1 := hA (K+j) (by omega)
      have a2 := hA (K+j+1) (by omega)
      have s1 := hs (K+j+1) (by omega)
      simp only [hD] at ih ⊢
      push_cast
      simp only [show K+j+1+1 = K+j+2 by omega, show K+j+1+2 = K+j+3 by omega,
        show K + (j+1) = K+j+1 by omega] at a1 a2 s1 ih ⊢
      rw [hc'] at a1 a2
      rw [hβ]
      nlinarith
  obtain ⟨j, hj⟩ := exists_nat_gt (2*(K:ℝ)+3 + 8*|D 0|/β)
  have h1 := hDj j
  have hb1 := hK1 (K+j+1) (by omega)
  have hb2 := hK1 (K+j+2) (by omega)
  have hx0 := xnn (K+j)
  have hx1 := xnn (K+j+1)
  have hup : x (K+j+1) + x (K+j+2) ≤ β/8 * (2*((K:ℝ)+j) + 3) := by
    simp only [hx]; push_cast
    have p1 : (0:ℝ) ≤ (K:ℝ)+j+1 := by positivity
    have p2 : (0:ℝ) ≤ (K:ℝ)+j+2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb1 p1, mul_le_mul_of_nonneg_left hb2 p2]
  have hjb : (2*(K:ℝ)+3 + 8*|D 0|/β) * β < j * β := mul_lt_mul_of_pos_right hj hβp
  have e : (2*(K:ℝ)+3 + 8*|D 0|/β) * β = (2*(K:ℝ)+3)*β + 8*|D 0| := by
    field_simp
  rw [e] at hjb
  simp only [hD] at h1
  nlinarith [neg_abs_le (D 0), le_abs_self (D 0)]

open OMA.S_arxiv_2004_06937 in
theorem not_classical : ¬ ClassicalComplete := by
  intro hC
  have half : ∀ t : ℝ, 1 - Real.cos t = 2 * Real.sin (t/2)^2 := by
    intro t
    have := Real.sin_sq_eq_half_sub (t/2)
    rw [show 2 * (t/2) = t by ring] at this
    linarith
  let p : Path := ⟨(fun t => t), (fun _ => 0), (fun t => -(Real.cos (t/2) / Real.sin (t/2))),
    (fun t => 1 / (1 - Real.cos t)), (fun _ => 0), (fun _ => -1)⟩
  have hp : Integrates p (Ioo 0 1) := by
    intro t ht
    have hs : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
      (by linarith [ht.2, Real.pi_gt_three])
    have hc : 0 < 1 - Real.cos t := by rw [half]; positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hasDerivAt_id t).congr_deriv ?_
      simp only [p, coefficient, Real.cos_zero]
      field_simp
      ring
    · exact hasDerivAt_const t 0
    · have h1 : HasDerivAt (fun t => Real.cos (t/2)) (-Real.sin (t/2) * (1/2)) t := by
        have := (Real.hasDerivAt_cos (t/2)).comp t ((hasDerivAt_id t).div_const 2)
        simpa [Function.comp_def] using this
      have h2 : HasDerivAt (fun t => Real.sin (t/2)) (Real.cos (t/2) * (1/2)) t := by
        have := (Real.hasDerivAt_sin (t/2)).comp t ((hasDerivAt_id t).div_const 2)
        simpa [Function.comp_def] using this
      refine ((h1.div h2 hs.ne').neg).congr_deriv ?_
      simp only [p]
      rw [half]
      have := Real.sin_sq_add_cos_sq (t/2)
      field_simp
      linear_combination this
    · have h1 : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_sub 1
      refine ((hasDerivAt_const t (1:ℝ)).div h1 hc.ne').congr_deriv ?_
      simp only [p]
      field_simp
      ring
    · refine (hasDerivAt_const t (0:ℝ)).congr_deriv ?_
      simp [p]
    · exact hasDerivAt_const t _
  obtain ⟨q, hq, -, -, -, hξ, -, -⟩ := hC 0 1 p one_pos hp
  have hcont : ContinuousAt q.ξ 0 := ((hq 0 (mem_univ _)).2.2.2.1).continuousAt
  have hT : Tendsto (fun t => q.ξ t * (1 - Real.cos t)) (𝓝[>] 0) (𝓝 (q.ξ 0 * (1 - Real.cos 0))) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).mul
      ((Real.continuous_cos.tendsto 0).const_sub 1 |>.mono_left nhdsWithin_le_nhds)
  have hev : (fun t => q.ξ t * (1 - Real.cos t)) =ᶠ[𝓝[>] 0] fun _ => 1 := by
    have : Ioo (0:ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT one_pos
    filter_upwards [this] with t ht
    rw [← hξ ht]
    have hs : 0 < Real.sin (t/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
      (by linarith [ht.2, Real.pi_gt_three])
    have hc : 0 < 1 - Real.cos t := by rw [half]; positivity
    simp only [p]
    field_simp
  have h1 := tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds
  simp at h1

open OMA.S_arxiv_2004_06937 in
theorem quantum : QuantumComplete := by
  intro ε u hε hsq heq
  have hmem : ∀ᵐ y ∂transverseMeasure, y ∈ Ioo 0 (2 * Real.pi) :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hsq.2.1, heq, hmem] with y hs he hy
  have hcos : Real.cos y < 1 := by
    rcases (Real.cos_le_one y).lt_or_eq with h | h
    · exact h
    · exfalso
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hy.1, Real.pi_pos]) hy.2).mp h
      linarith [hy.1]
  have hc : 1 < 2 - Real.cos y := by linarith
  have hε0 : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  funext m
  have h0 : u y m 0 = 0 := by
    have := he m 0
    simp only [FourierEquation] at this
    push_cast at this
    simp at this
    rcases this with h | h
    · exact absurd h (by exact_mod_cast hε0)
    · exact h
  have tend : ∀ f : ℕ → ℤ, Function.Injective f →
      Tendsto (fun N => ‖u y m (f N)‖) atTop (𝓝 0) := by
    intro f hf
    have hsum : Summable (fun N : ℕ => ‖u y m (f N)‖^2) :=
      hs.comp_injective (i := fun N => (m, f N)) (by
        intro a b hab; exact hf (Prod.ext_iff.mp hab).2)
    have := hsum.tendsto_atTop_zero.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have pos := core (2 - Real.cos y) (m:ℝ) ε hc hε (fun N => u y m (N:ℤ)) (by simpa using h0)
    (tend _ Nat.cast_injective) (by
      intro N
      have := he m ((N:ℤ)+1)
      simp only [FourierEquation] at this
      rw [show (N:ℤ)+1-1 = N by ring, show (N:ℤ)+1+1 = ((N+2:ℕ):ℤ) by push_cast; ring] at this
      rw [show ((N+1:ℕ):ℤ) = (N:ℤ)+1 by push_cast; ring]
      push_cast at this ⊢
      linear_combination this)
  have neg := core (2 - Real.cos y) (-(m:ℝ)) ε hc hε (fun N => u y m (-(N:ℤ))) (by simpa using h0)
    (tend _ (fun a b h => by simpa using h)) (by
      intro N
      have := he m (-((N:ℤ)+1))
      simp only [FourierEquation] at this
      rw [show -((N:ℤ)+1)-1 = -((N+2:ℕ):ℤ) by push_cast; ring,
        show -((N:ℤ)+1)+1 = -(N:ℤ) by ring] at this
      rw [show ((N+1:ℕ):ℤ) = (N:ℤ)+1 by push_cast; ring]
      push_cast at this ⊢
      linear_combination this)
  funext n
  rcases Int.natAbs_eq n with h | h
  · rw [h]; exact pos _
  · rw [h]; exact neg _

end OMAAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_06937.main) := by
  intro h
  exact OMAAux.not_classical (h.mp OMAAux.quantum)
