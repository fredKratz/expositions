import OMAStatements.S_arxiv_2107_09776

open Set
open OMA.S_arxiv_2107_09776

namespace OMA.ArXiv210709776

private noncomputable def parameters : Parameters := ⟨1, 0, 0, 0, -(1 / 2)⟩

private noncomputable def critical : ℝ := 4 / Real.sqrt 11

private theorem critical_pos : 0 < critical := by
  unfold critical
  positivity

private theorem critical_sq : critical ^ 2 = 16 / 11 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 11 by norm_num)
  unfold critical
  rw [div_pow, h]
  norm_num

private theorem critical_bounds : 1 < critical ∧ critical < 5 / 4 := by
  constructor
  · by_contra! h
    have h' := mul_nonneg critical_pos.le (sub_nonneg.mpr h)
    nlinarith [critical_sq]
  · by_contra! h
    have h' := mul_nonneg critical_pos.le (sub_nonneg.mpr h)
    nlinarith [critical_sq]

private def cycle (a b c d : ℝ) (i : ℤ) : ℝ :=
  if i % 4 = 0 then a else if i % 4 = 1 then b else if i % 4 = 2 then c else d

private theorem cycle_period (a b c d : ℝ) : Period 4 (cycle a b c d) := by
  intro i
  change cycle a b c d (i + 4) = cycle a b c d i
  have h : (i + 4) % 4 = i % 4 := by omega
  simp only [cycle, h]

private noncomputable def parent (e : ℝ) : State :=
  let d := Real.sqrt (1 - 7 * e ^ 2 / 16)
  cycle (-e / 4 - d) (-e / 4 + d) (-e / 4 - d) (-e / 4 + d)

private noncomputable def childWith (e v : ℝ) : State :=
  cycle (-3 * e / 4 - v) (e / 4 + v) (-3 * e / 4 + v) (e / 4 - v)

private noncomputable def child (e : ℝ) : State :=
  childWith e (Real.sqrt (1 - 11 * e ^ 2 / 16))

private theorem parent_period (e : ℝ) : Period 2 (parent e) := by
  intro i
  have h0 : 0 ≤ i % 4 := Int.emod_nonneg _ (by decide)
  have h4 : i % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  change parent e (i + 2) = parent e i
  have h₂ : (i + 2) % 4 = ((i % 4) + 2) % 4 := by omega
  interval_cases h : i % 4 <;> simp only [parent, cycle, h₂, h] <;> norm_num

private theorem parent_least {e : ℝ} (h : 0 < 1 - 7 * e ^ 2 / 16) :
    LeastPeriod 2 (parent e) := by
  refine ⟨by decide, parent_period _, ?_⟩
  intro m hm hml hp
  have h1 : m = 1 := by omega
  subst m
  have hEq := hp 0
  have hSqrt := Real.sqrt_pos.2 h
  norm_num [parent, cycle] at hEq
  linarith

private theorem child_least {e v : ℝ} (hv : v ≠ 0) :
    LeastPeriod 4 (childWith e v) := by
  refine ⟨by decide, cycle_period _ _ _ _, ?_⟩
  intro m hm hml hp
  have h02 : childWith e v 0 ≠ childWith e v 2 := by
    simp [childWith, cycle]
    intro h
    apply hv
    linarith
  interval_cases m
  · exact h02 (by
      have h0 := hp 0
      have h1 := hp 1
      norm_num at h0 h1
      exact (h1.trans h0).symm)
  · exact h02 (by simpa using (hp 0).symm)
  · have h1 := hp 1
    have h3 := hp 3
    have h6 : childWith e v 6 = childWith e v 2 :=
      cycle_period _ _ _ _ 2
    have h03 : childWith e v 0 = childWith e v 3 := by simpa using (hp 0).symm
    exact h02 (h03.trans ((by simpa using h3.symm : childWith e v 3 = childWith e v 6).trans h6))

private theorem parent_orbit {e : ℝ} (he : 0 ≤ 1 - 7 * e ^ 2 / 16) :
    Orbit parameters e 2 (parent e) := by
  refine ⟨parent_period _, ?_⟩
  intro i
  have hs := Real.sq_sqrt he
  have h0 : 0 ≤ i % 4 := Int.emod_nonneg _ (by decide)
  have h4 : i % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  have hNext : (i + 1) % 4 = ((i % 4) + 1) % 4 := by omega
  have hPrev : (i - 2) % 4 = ((i % 4) + 2) % 4 := by omega
  interval_cases h : i % 4 <;>
    simp only [parameters, parent, cycle, hNext, hPrev, h] <;> norm_num <;>
    nlinarith only [hs]

private theorem child_orbit {e v : ℝ} (hv : v ^ 2 = 1 - 11 * e ^ 2 / 16) :
    Orbit parameters e 4 (childWith e v) := by
  refine ⟨cycle_period _ _ _ _, ?_⟩
  intro i
  have h0 : 0 ≤ i % 4 := Int.emod_nonneg _ (by decide)
  have h4 : i % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  have hNext : (i + 1) % 4 = ((i % 4) + 1) % 4 := by omega
  have hPrev : (i - 2) % 4 = ((i % 4) + 2) % 4 := by omega
  interval_cases h : i % 4 <;>
    simp only [parameters, childWith, cycle, hNext, hPrev, h] <;> norm_num <;>
    nlinarith only [hv]

private theorem child_shift (e v : ℝ) (i : ℤ) :
    childWith e (-v) i = childWith e v (i + 2) := by
  have h0 : 0 ≤ i % 4 := Int.emod_nonneg _ (by decide)
  have h4 : i % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  have h₂ : (i + 2) % 4 = ((i % 4) + 2) % 4 := by omega
  interval_cases h : i % 4 <;>
    simp only [childWith, cycle, h₂, h] <;> norm_num <;> ring

private theorem child_at_critical :
    childWith critical 0 = parent critical := by
  have hs : Real.sqrt (1 - 7 * critical ^ 2 / 16) = critical / 2 := by
    rw [show 1 - 7 * critical ^ 2 / 16 = (critical / 2) ^ 2 by nlinarith [critical_sq]]
    exact Real.sqrt_sq (by linarith [critical_pos])
  funext i
  unfold parent
  rw [hs]
  unfold childWith cycle
  split_ifs <;> ring

private theorem child_radicand {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e ≤ critical) :
    0 ≤ 1 - 11 * e ^ 2 / 16 := by
  have h := mul_nonneg (sub_nonneg.mpr h₁) (add_nonneg critical_pos.le h₀)
  nlinarith [critical_sq]

private theorem child_radicand_pos {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e < critical) :
    0 < 1 - 11 * e ^ 2 / 16 := by
  have h := mul_pos (sub_pos.mpr h₁) (add_pos_of_pos_of_nonneg critical_pos h₀)
  nlinarith [critical_sq]

private theorem parent_radicand_pos {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e < 3 / 2) :
    0 < 1 - 7 * e ^ 2 / 16 := by
  have h := mul_pos (sub_pos.mpr h₁) (show 0 < (3 : ℝ) / 2 + e by positivity)
  nlinarith

private theorem scale_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ critical * t ∧ critical * t ≤ critical :=
  ⟨mul_nonneg critical_pos.le ht.1, by simpa using
    (mul_le_mul_of_nonneg_left ht.2 critical_pos.le)⟩

private noncomputable def parentPath : Continuation parameters 2 critical where
  parameter := (critical * ·)
  state t := parent (critical * t)
  continuousParameter := by fun_prop
  continuousState i := by
    unfold parent cycle
    split_ifs <;> fun_prop
  startParameter := mul_zero _
  endParameter := mul_one _
  positiveParameter t ht := mul_pos critical_pos ht.1
  orbit t ht := parent_orbit (parent_radicand_pos (scale_bounds ht).1
    (lt_of_le_of_lt (scale_bounds ht).2 (by linarith [critical_bounds.2]))).le
  leastPeriod t ht := by
    have hb := scale_bounds (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩)
    exact parent_least (parent_radicand_pos hb.1 (lt_of_le_of_lt hb.2 (by linarith [critical_bounds.2])))
  distinctRoots i := by
    simp [BranchSeparator, parameters, parent, cycle]
    split_ifs <;> norm_num

private noncomputable def childPath : Continuation parameters (2 * 2) critical where
  parameter := (critical * ·)
  state t := child (critical * t)
  continuousParameter := by fun_prop
  continuousState i := by
    unfold child childWith cycle
    split_ifs <;> fun_prop
  startParameter := mul_zero _
  endParameter := mul_one _
  positiveParameter t ht := mul_pos critical_pos ht.1
  orbit t ht := by
    have hb := scale_bounds ht
    exact child_orbit (Real.sq_sqrt (child_radicand hb.1 hb.2))
  leastPeriod t ht := by
    have he := mul_nonneg critical_pos.le ht.1
    have hel : critical * t < critical := by simpa using
      (mul_lt_mul_of_pos_left ht.2 critical_pos)
    exact child_least (Real.sqrt_pos.2 (child_radicand_pos he hel)).ne'
  distinctRoots i := by
    simp [BranchSeparator, parameters, child, childWith, cycle]
    split_ifs <;> norm_num

private theorem child_at_end : childPath.state 1 = parentPath.state 1 := by
  change child (critical * 1) = parent (critical * 1)
  rw [mul_one, child]
  rw [show 1 - 11 * critical ^ 2 / 16 = 0 by nlinarith [critical_sq], Real.sqrt_zero]
  exact child_at_critical

private theorem two_steps (e x y u v : ℝ) :
    linearization parameters e y v * linearization parameters e x u =
      !![4 * y * x / e ^ 2, -(1 / 2), -y / e;
         2 * x / e, 0, -(1 / 2);
         1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [linearization, parameters, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ] <;> ring

private theorem char_two (e x y u v : ℝ) (z : ℂ) :
    characteristic (linearization parameters e y v * linearization parameters e x u) z =
      z ^ 3 - ((4 * y * x / e ^ 2 : ℝ) : ℂ) * z ^ 2 + (((x + y) / e : ℝ) : ℂ) * z - 1 / 4 := by
  rw [two_steps]
  simp [characteristic, Matrix.det_fin_three]
  ring

private theorem parent_char {e : ℝ} (he : 0 < e) (h : 0 ≤ 1 - 7 * e ^ 2 / 16) (z : ℂ) :
    characteristic (monodromy parameters e (parent e) 2) z =
      z ^ 3 - ((2 - 4 / e ^ 2 : ℝ) : ℂ) * z ^ 2 - z / 2 - 1 / 4 := by
  simp only [monodromy, mul_one, Nat.cast_zero, Nat.cast_one]
  rw [char_two]
  have hs : parent e 0 + parent e 1 = -(e / 2) := by
    norm_num [parent, cycle]
    ring
  have hp : parent e 1 * parent e 0 = e ^ 2 / 2 - 1 := by
    norm_num [parent, cycle]
    nlinarith only [Real.sq_sqrt h]
  have h₁ : 4 * parent e 1 * parent e 0 / e ^ 2 = 2 - 4 / e ^ 2 := by
    field_simp
    nlinarith only [hp]
  have h₂ : (parent e 0 + parent e 1) / e = -(1 / 2) := by
    rw [hs]
    field_simp
  rw [h₁, h₂]
  push_cast
  ring

private theorem critical_char (z : ℂ) :
    characteristic (monodromy parameters critical (parent critical) 2) z =
      (z + 1) * (z ^ 2 - z / 4 - 1 / 4) := by
  rw [parent_char critical_pos (by nlinarith [critical_sq]), critical_sq]
  push_cast
  ring

private theorem simple_flip :
    SimpleCriticalMultiplier (monodromy parameters critical (parent critical) 2) (-1) := by
  constructor
  · refine ⟨Polynomial.X ^ 2 - Polynomial.C ((1 : ℂ) / 4) * Polynomial.X -
      Polynomial.C ((1 : ℂ) / 4), ?_, ?_⟩
    · norm_num
    · intro z
      rw [critical_char]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      ring
  · intro z hz hzroot
    rw [critical_char, mul_eq_zero] at hzroot
    rcases hzroot with h | h
    · linear_combination h
    · exfalso
      have h' : z ^ 2 = z / 4 + 1 / 4 := by linear_combination h
      have hn := norm_add_le (z / 4) (1 / 4 : ℂ)
      rw [← h', norm_pow, norm_div, norm_div, hz] at hn
      norm_num at hn

private theorem local_parameter_bounds {t : ℝ} (ht : t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    t ^ 2 < 1 / 16 ∧ 0 < critical - t ^ 2 := by
  have h₁ : 0 < (1 / 4 - t) * (1 / 4 + t) := mul_pos (by linarith [ht.2]) (by linarith [ht.1])
  exact ⟨by linarith only [show 0 < 1 / 16 - t ^ 2 by nlinarith only [h₁]],
    by nlinarith only [critical_bounds.1, h₁]⟩

private noncomputable def localAmplitude (t : ℝ) : ℝ :=
  t * Real.sqrt (11 / 16 * (2 * critical - t ^ 2))

private noncomputable def localChild (t : ℝ) : State :=
  childWith (critical - t ^ 2) (localAmplitude t)

private theorem local_amplitude_radicand {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    0 < 11 / 16 * (2 * critical - t ^ 2) := by
  linarith [(local_parameter_bounds ht).1, critical_bounds.1]

private theorem local_amplitude_sq {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    localAmplitude t ^ 2 = 1 - 11 * (critical - t ^ 2) ^ 2 / 16 := by
  unfold localAmplitude
  rw [mul_pow, Real.sq_sqrt (local_amplitude_radicand ht).le]
  nlinarith only [critical_sq]

private theorem local_amplitude_nonzero {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)) (hne : t ≠ 0) :
    localAmplitude t ≠ 0 := mul_ne_zero hne (Real.sqrt_pos.2 (local_amplitude_radicand ht)).ne'

private theorem local_child_arc :
    QuadraticArc parameters critical 4 (parent critical) (1 / 4) (-1) localChild := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [localChild, localAmplitude] using child_at_critical
  · intro i
    have hs : ContDiffOn ℝ 2 (fun t : ℝ => Real.sqrt (11 / 16 * (2 * critical - t ^ 2)))
        (Ioo (-(1 / 4 : ℝ)) (1 / 4)) :=
      ContDiffOn.sqrt (by fun_prop) (fun _ ht => (local_amplitude_radicand ht).ne')
    unfold localChild localAmplitude childWith cycle
    split_ifs <;> fun_prop
  · let f : ℝ → ℝ := fun t => 11 / 16 * (2 * critical - t ^ 2)
    have hf : HasDerivAt f 0 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).pow 2).const_sub (2 * critical)).const_mul
        (11 / 16 : ℝ)
      simpa [f] using h
    have hf0 : 0 < f 0 := local_amplitude_radicand (by norm_num)
    have hs := (hasDerivAt_id (0 : ℝ)).mul (hf.sqrt hf0.ne')
    have hv : HasDerivAt localAmplitude (Real.sqrt (f 0)) 0 := by
      change HasDerivAt (fun x : ℝ => x * Real.sqrt (f x)) _ _
      simpa only [Pi.mul_def, id_eq, one_mul, zero_mul, add_zero] using hs
    refine ⟨0, -Real.sqrt (f 0), neg_ne_zero.mpr (Real.sqrt_pos.2 hf0).ne', ?_⟩
    have h := (((((hasDerivAt_id (0 : ℝ)).pow 2).const_sub critical).const_mul
      (-3 : ℝ)).div_const 4).sub hv
    have heq : (fun t => localChild t 0) =
        (fun t => -3 * (critical - t ^ 2) / 4) - localAmplitude := by
      funext t
      norm_num [localChild, childWith, cycle, Pi.sub_def]
    rw [heq]
    simpa using h
  · intro t ht
    simpa [localChild, sub_eq_add_neg] using child_orbit (local_amplitude_sq ht)
  · intro t ht hne
    exact child_least (local_amplitude_nonzero ht hne)

private theorem near_critical {e : ℝ}
    (he : e ∈ Ioo (critical - (1 / 4) ^ 2) (critical + (1 / 4) ^ 2)) :
    0 < e ∧ e < 3 / 2 := by
  exact ⟨by linarith [critical_bounds.1, he.1], by linarith [critical_bounds.2, he.2]⟩

private theorem parent_smooth (i : ℤ) :
    ContDiffOn ℝ 2 (fun e => parent e i)
      (Ioo (critical - (1 / 4) ^ 2) (critical + (1 / 4) ^ 2)) := by
  have hs : ContDiffOn ℝ 2 (fun e : ℝ => Real.sqrt (1 - 7 * e ^ 2 / 16))
      (Ioo (critical - (1 / 4) ^ 2) (critical + (1 / 4) ^ 2)) :=
    ContDiffOn.sqrt (by fun_prop)
      (fun _ he => (parent_radicand_pos (near_critical he).1.le (near_critical he).2).ne')
  unfold parent cycle
  split_ifs <;> fun_prop

private theorem transverse_flip :
    HasDerivAt (fun e => (characteristic (monodromy parameters e (parent e) 2) (-1)).re)
      (-8 / critical ^ 3) critical := by
  have h := ((hasDerivAt_const critical (4 : ℝ)).div
    ((hasDerivAt_id critical).pow 2) (pow_ne_zero 2 critical_pos.ne')).sub_const (11 / 4)
  have hh : HasDerivAt (fun e : ℝ => 4 / e ^ 2 - 11 / 4) (-8 / critical ^ 3) critical := by
    convert h using 1 <;> try rfl
    dsimp [id]
    field_simp [critical_pos.ne']
    ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show critical - (1 / 4) ^ 2 < critical by linarith)
    (show critical < critical + (1 / 4) ^ 2 by linarith)] with e he
  have hb := near_critical he
  have hchar : characteristic (monodromy parameters e (parent e) 2) (-1) =
      ((4 / e ^ 2 - 11 / 4 : ℝ) : ℂ) := by
    rw [parent_char hb.1 (parent_radicand_pos hb.1.le hb.2).le]
    push_cast
    ring
  rw [hchar, Complex.ofReal_re]

private theorem tail_coordinate {e : ℝ} (he : e ∈ Ioo (0 : ℝ) critical) :
    e / critical ∈ Ioo (0 : ℝ) 1 ∧ critical * (e / critical) = e := by
  exact ⟨⟨div_pos he.1 critical_pos, (div_lt_one critical_pos).2 he.2⟩,
    by field_simp [critical_pos.ne']⟩

private theorem certified_flip : PeriodDoubling parentPath childPath := by
  have ph : parentPath.state 1 = parent critical := by simp [parentPath]
  refine ⟨critical_pos, ?_, child_at_end.symm, ?_, ?_⟩
  · rw [ph]
    exact parent_least (by nlinarith [critical_sq])
  · simpa only [ph] using simple_flip
  · refine ⟨1 / 4, -1, localChild, parent, -8 / critical ^ 3, ?_, ph.symm, parent_smooth,
      ?_, by exact div_ne_zero (by norm_num) (pow_ne_zero _ critical_pos.ne'),
      transverse_flip, ?_⟩
    · simpa only [ph] using local_child_arc
    · intro e he
      have hb := near_critical he
      have h := parent_radicand_pos hb.1.le hb.2
      exact ⟨parent_orbit h.le, parent_least h⟩
    · let time : ℝ → ℝ := fun t => (critical + (-1) * t ^ 2) / critical
      have hcont : ContinuousAt time 0 := by
        unfold time
        fun_prop
      have hstart : time 0 = 1 := by
        simp [time, critical_pos.ne']
      have htime (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) :
          time t ∈ Ioo (0 : ℝ) 1 ∧ critical * time t = critical + (-1) * t ^ 2 := by
        have ht' : t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4) := ⟨by linarith [ht.1], ht.2⟩
        have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht.1
        exact tail_coordinate ⟨by linarith [(local_parameter_bounds ht').2], by linarith⟩
      refine ⟨⟨time, hcont, hstart, ?_⟩, ⟨time, hcont, hstart, ?_⟩, ?_⟩
      · intro t ht
        obtain ⟨htime', hscale⟩ := htime t ht
        exact ⟨htime', hscale, congrArg parent hscale⟩
      · intro t ht
        obtain ⟨htime', hscale⟩ := htime t ht
        refine ⟨htime', hscale, ?_⟩
        have ht' : t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4) := ⟨by linarith [ht.1], ht.2⟩
        change child (critical * time t) = localChild t
        rw [hscale]
        simp only [child, localChild, neg_one_mul, ← sub_eq_add_neg]
        rw [← local_amplitude_sq ht', Real.sqrt_sq]
        exact mul_nonneg ht.1.le (Real.sqrt_nonneg _)
      · intro t _ i
        have hv : localAmplitude (-t) = -localAmplitude t := by
          simp [localAmplitude]
        simpa [localChild, hv] using child_shift (critical - t ^ 2) (localAmplitude t) i

private theorem two_differences (k : ℤ) :
    DifferenceCount parameters 4 (parentPath.state 0) (childPath.state 0) k = 2 := by
  have h0 : 0 ≤ k % 4 := Int.emod_nonneg _ (by decide)
  have h4 : k % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  have hA : (0 + k) % 4 = (0 + k % 4) % 4 := by omega
  have hB : (1 + k) % 4 = (1 + k % 4) % 4 := by omega
  have hC : (2 + k) % 4 = (2 + k % 4) % 4 := by omega
  have hD : (3 + k) % 4 = (3 + k % 4) % 4 := by omega
  unfold DifferenceCount
  rw [Finset.card_filter, Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 2,
    Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0, Finset.sum_range_zero]
  interval_cases h : k % 4 <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, BranchSeparator, parameters,
      parentPath, childPath, parent, child, childWith, cycle, hA, hB, hC, hD, h] <;> norm_num

end OMA.ArXiv210709776

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2107_09776.main) := by
  intro h
  open OMA.ArXiv210709776 in
  obtain ⟨k, hk⟩ := (h parameters (by norm_num [parameters]) (by norm_num [parameters])
    2 critical parentPath).2 childPath certified_flip
  open OMA.ArXiv210709776 in
  have htwo := two_differences k
  change DifferenceCount parameters 4 (parentPath.state 0) (childPath.state 0) k = 1 at hk
  exact (by decide : (2 : ℕ) ≠ 1) (htwo.symm.trans hk)
