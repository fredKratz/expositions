import OMAStatements.S_arxiv_1906_01229
import Mathlib

open OMA.S_arxiv_1906_01229 Real Set

-- The change in angle across a fixed jump is largest when the two
-- normalized logarithmic derivatives are opposite.
theorem q1 (d : ℝ) (hd : 0 < d) (x : ℝ) :
    arctan (x+d) - arctan x ≤ 2*arctan (d/2) ∧
    (arctan (x+d) - arctan x = 2*arctan (d/2) → x = -(d/2)) := by
  let f (y : ℝ) := arctan (y+d) - arctan y
  have hc : Continuous f := by dsimp [f]; fun_prop
  have z0 (y : ℝ) : deriv f y = 1/(1+(y+d)^2) - 1/(1+y^2) := by
    simpa [f,Function.comp_def,Pi.sub_def] using (((hasDerivAt_arctan (y+d)).comp y
      ((hasDerivAt_id y).add_const d)).sub (hasDerivAt_arctan y)).deriv
  have z1 : f (-(d/2)) = 2*arctan (d/2) := by
    simp [f,show -(d/2) + d = d/2 by ring, arctan_neg]; ring
  have z5 : StrictMonoOn f (Iic (-(d/2))) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
    intro y hy
    rw [interior_Iic] at hy
    change y < -(d/2) at hy
    rw [z0,sub_pos]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [mul_pos hd (show 0 < -2*y-d by linarith)])
  have z4 : StrictAntiOn f (Ici (-(d/2))) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
    intro y hy
    rw [interior_Ici] at hy
    change -(d/2) < y at hy
    rw [z0,sub_neg]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [mul_pos hd (show 0 < 2*y+d by linarith)])
  change f x ≤ _ ∧ (f x = _ → _)
  rw [← z1]
  rcases lt_trichotomy x (-(d/2)) with hl|he|hr
  · have h := z5 (mem_Iic.mpr hl.le) (mem_Iic.mpr (le_refl _)) hl
    exact ⟨h.le,fun e => False.elim (h.ne e)⟩
  · simp [he]
  · have h := z4 (mem_Ici.mpr (le_refl _)) (mem_Ici.mpr hr.le) hr
    exact ⟨h.le,fun e => False.elim (h.ne e)⟩

theorem q2 {n : ℕ} (hn : 0 < n) {α : ℝ} (ha : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ π*K/n = arctan (α/(2*K)) := by
  have z2 : 0 < (n : ℝ) := by exact_mod_cast hn
  let f (x : ℝ) := π*x/n + arctan (2*x/α)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hb : π/2 ≤ f n := by
    dsimp [f]
    rw [mul_div_cancel_right₀ _ z2.ne']
    linarith [arctan_nonneg.mpr (show 0 ≤ 2*(n:ℝ)/α by positivity),pi_pos]
  obtain ⟨K,hK,hv⟩ := intermediate_value_Icc z2.le hf.continuousOn
    (show π/2 ∈ Icc (f 0) (f n) from ⟨by simp [f]; positivity,hb⟩)
  have hk : 0 < K := lt_of_le_of_ne hK.1 (by rintro rfl; simp [f] at hv; linarith [pi_pos])
  refine ⟨K,hk,?_⟩
  have z3 := arctan_inv_of_pos (show 0 < 2*K/α by positivity)
  rw [inv_div] at z3
  dsimp [f] at hv
  linarith


theorem OMA.solution : type_of% @OMA.S_arxiv_1906_01229.main := by
  intro n hn α ha
  have z10 : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨K,hK,hroot⟩ := q2 hn ha
  let q := arctan (α/(2*K))
  have z17 : K*(2*π/n) = 2*q := by dsimp [q]; rw [← hroot]; ring
  have z7 : q-K*(2*π/n) = -q := by linarith
  refine ⟨K,⟨hK,fun _ => 1,fun _ => q,fun i => ?_⟩,?_⟩
  · rw [z7]
    refine ⟨zero_lt_one,neg_lt_neg (arctan_lt_pi_div_two _),arctan_lt_pi_div_two _,by simp,?_⟩
    simp [q,tan_arctan]
    ring
  intro z9 hg z13 z11 k hk
  obtain ⟨hk,A,θ,hw⟩ := hk
  let δ := α/k
  have hd : 0 < δ := div_pos ha hk
  let e (i : Fin n) := θ i-k*z9 i
  let z2 (i : Fin n) := θ (finRotate n i)-e i
  let z0 := 2*arctan (δ/2)
  have ex (i : Fin n) : arctan (tan (e i)) = e i := by
    exact arctan_tan (hw i).2.1 (by dsimp [e]; linarith [(hw i).2.2.1,mul_pos hk (hg i)])
  have en (i : Fin n) : arctan (tan (θ i)) = θ i := by
    exact arctan_tan (by linarith [(hw i).2.1,mul_pos hk (hg i)]) (hw i).2.2.1
  have z1 (i : Fin n) : z2 i = arctan (tan (e i)+δ)-arctan (tan (e i)) := by
    rw [← (hw i).2.2.2.2, en, ex]
  have le (i : Fin n) : z2 i ≤ z0 := by
    rw [z1]; exact (q1 δ hd _).1
  have z5 : ∑ i, z2 i = k*(2*π) := by
    simp only [z2,e,Finset.sum_sub_distrib,← Finset.mul_sum,z13]
    rw [Equiv.sum_comp (finRotate n) θ]
    ring
  have z16 : k*(2*π) < (n:ℝ)*z0 := by
    have z14 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
    have z8 : ∑ i, z2 i ≤ (n:ℝ)*z0 := by simpa using z14
    rw [← z5]
    apply lt_of_le_of_ne z8
    intro he
    have z4 : ∀ i, z2 i = z0 := fun i =>
      (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => le j)).mp
        (by simpa using he) i (Finset.mem_univ i)
    have z3 (i : Fin n) : e i = -arctan (δ/2) := by
      have hh := (q1 δ hd (tan (e i))).2 ((z1 i).symm.trans (z4 i))
      rw [← ex i,hh,arctan_neg]
    have z6 (i : Fin n) : θ i = arctan (δ/2) := by
      obtain ⟨j,rfl⟩ := (finRotate n).surjective i
      have hh := z4 j
      dsimp [z2,z0] at hh
      linarith [z3 j]
    obtain ⟨i,hi⟩ := z11
    apply hi
    apply (eq_div_iff z10.ne').mpr
    have hx := z3 i
    dsimp [e] at hx
    rw [z6 i] at hx
    dsimp [z0] at he
    rw [z5] at he
    apply (mul_left_cancel₀ hk.ne' (b := z9 i * (n:ℝ)) (c := 2*π))
    linear_combination -(n:ℝ) * hx - he
  have z15 : k < K := by
    by_contra! z8
    have hb : z0 ≤ 2*q := by
      have z12 : δ/2 ≤ α/(2*K) := by
        dsimp [δ]; rw [div_div]; apply div_le_div_of_nonneg_left ha.le (by positivity); nlinarith
      exact mul_le_mul_of_nonneg_left (arctan_mono z12) (by norm_num)
    have h0 : (n:ℝ)*(2*q) = K*(2*π) := by
      dsimp [q]; rw [← hroot]; field_simp <;> ring
    linarith [mul_le_mul_of_nonneg_left hb z10.le,mul_le_mul_of_nonneg_right z8 (show 0 ≤ 2*π by positivity)]
  nlinarith [sq_lt_sq' (by linarith : -K < k) z15]
