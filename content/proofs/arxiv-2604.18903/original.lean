import OMAStatements.S_arxiv_2604_18903

/-! Shorter proof based on the energy identity of @marcusbuffett (#65999).
At a zero substrate minimum the input vanishes. At the substrate maximum,
positivity of both consumption terms then forces zero substrate throughout. -/

open OMA.S_arxiv_2604_18903 Set MeasureTheory
namespace AM2Proof

private lemma extrema {f v : ℝ → ℝ} {T : ℝ} (h : Function.Periodic f T) (hT : 0 < T)
    (hd : ∀ t, HasDerivAt f (v t) t) :
    ∃ a b, v a = 0 ∧ v b = 0 ∧ ∀ t, f a ≤ f t ∧ f t ≤ f b := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hh : IsCompact (range f) := by rw [← h.image_Icc hT 0]; exact isCompact_Icc.image hc
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hh.exists_isMinOn (range_nonempty _) continuous_id.continuousOn
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := hh.exists_isMaxOn (range_nonempty _) continuous_id.continuousOn
  have hmin : IsMinOn f univ a := fun t _ => ha (mem_range_self t)
  have hmax : IsMaxOn f univ b := fun t _ => hb (mem_range_self t)
  exact ⟨a,b,(hd a).deriv.symm.trans (hmin.isLocalMin (by simp)).deriv_eq_zero,
    (hd b).deriv.symm.trans (hmax.isLocalMax (by simp)).deriv_eq_zero,
    fun t => ⟨hmin (mem_univ t),hmax (mem_univ t)⟩⟩

private lemma periodic_const {f : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic f T) (hT : 0 < T)
    (hm : Monotone f) : ∀ t, f t = f 0 := by
  have h : ∀ a b, f a ≤ f b := by
    intro a b
    obtain ⟨n,hn⟩ := exists_nat_gt ((a-b)/T)
    have hstep := (div_lt_iff₀ hT).mp hn
    have hab : a ≤ b+n*T := by linarith
    exact (hm hab).trans_eq ((hp.nat_mul n) b)
  intro t; exact le_antisymm (h _ _) (h _ _)

private lemma constant_block {D α k A B T : ℝ} {m s x : ℝ → ℝ}
    (hD : 0 < D) (hα : α ∈ Ioo 0 1) (hk : 0 < k) (hT : 0 < T)
    (hm0 : m 0 = 0) (hmc : ContinuousOn m (Ici 0)) (hmp : ∀ u > 0, 0 < m u)
    (ps : Function.Periodic s T) (px : Function.Periodic x T)
    (hn : ∀ t, 0 ≤ s t ∧ 0 ≤ x t)
    (hb : Block D α k m (fun _ => A) (fun _ => B) s x) :
    (∀ t, s t = s 0) ∧ (∀ t, x t = x 0) := by
  let v := fun t => A-D*s t-k*m (s t)*x t
  let w := fun t => B+(m (s t)-α*D)*x t
  have ds (t) : HasDerivAt s (v t) t := (hb t).1
  have dx (t) : HasDerivAt x (w t) t := (hb t).2
  obtain ⟨a,b,va,vb,hsb⟩ := extrema ps hT ds
  have ha (t) := (hsb t).1
  by_cases ha0 : s a = 0
  · have hA : A = 0 := by simpa [v,ha0,hm0] using va
    have hb0 : s b = 0 := by
      by_contra! h
      have hpos := lt_of_le_of_ne (hn b).1 (Ne.symm h)
      have hc := mul_nonneg (mul_nonneg hk.le (hmp _ hpos).le) (hn b).2
      dsimp [v] at vb
      nlinarith [mul_pos hD hpos]
    have hz (t) : s t = 0 := le_antisymm (hb0 ▸ (hsb t).2) (hn t).1
    obtain ⟨i,j,wi,wj,hij⟩ := extrema px hT dx
    simp [w,hz,hm0] at wi wj
    have he : x i = x j := by
      apply mul_left_cancel₀ (mul_ne_zero hα.1.ne' hD.ne')
      linarith
    exact ⟨fun t => (hz t).trans (hz 0).symm,fun t => by
      have := hij t
      have := hij 0
      grind⟩
  have ha' : 0 < s a := lt_of_le_of_ne (hn a).1 (Ne.symm ha0)
  let m₀ := fun u : ℝ => m (max u (s a))
  have hm₀ (u) : 0 < m₀ u := hmp _ (ha'.trans_le (le_max_right _ _))
  have cm₀ : Continuous m₀ := hmc.comp_continuous (by fun_prop)
    (fun u => (hn a).1.trans (le_max_right _ _))
  let H := fun u : ℝ => (A-D*u)/m₀ u+u
  have ch : Continuous H := ((continuous_const.sub (continuous_const.mul continuous_id)).div cm₀
    (fun u => (hm₀ u).ne')).add continuous_id
  let F := fun u : ℝ => ∫ z in (0:ℝ)..u, H z
  have dF (u) : HasDerivAt F (H u) u := (ch.integral_hasStrictDerivAt 0 u).hasDerivAt
  let z := fun t => s t + k*x t
  let q := (1-α)*D
  let C := A+k*B
  let g := fun t => C-α*D*z t-q*s t
  have dz (t) : HasDerivAt z (g t) t := by
    apply ((ds t).add ((dx t).const_mul k)).congr_deriv
    dsimp [v,w,g,z,q,C]; ring
  let U := fun t => q*F (s t)-q*s t*z t+C*z t-(α*D/2)*(z t)^2
  let e := fun t => q*(v t)^2/m₀ (s t)+(g t)^2
  have du (t) : HasDerivAt U (e t) t := by
    have hm : m₀ (s t) = m (s t) := by dsimp [m₀]; rw [max_eq_left (ha t)]
    have hm' : m (s t) ≠ 0 := hm ▸ (hm₀ (s t)).ne'
    apply ((((((dF (s t)).comp t (ds t)).const_mul q).sub (((ds t).const_mul q).mul (dz t))).add
      ((dz t).const_mul C)).sub (((dz t).pow 2).const_mul (α*D/2))).congr_deriv
    dsimp [e,H,v,g,C,z,q]
    rw [hm]; field_simp; ring
  have hq : 0 < q := mul_pos (sub_pos.mpr hα.2) hD
  have enn (t) : 0 ≤ e t := by dsimp [e]; positivity [hm₀ (s t)]
  have pU : Function.Periodic U T := by intro t; simp [U,z,ps t,px t]
  have hU := periodic_const pU hT (monotone_of_hasDerivAt_nonneg du enn)
  have hv (t) : v t = 0 ∧ g t = 0 := by
    have he := (du t).deriv
    rw [show U = fun _ => U 0 from funext hU, deriv_const] at he
    have hn₁ := div_nonneg (mul_nonneg hq.le (sq_nonneg (v t))) (hm₀ (s t)).le
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg hn₁ (sq_nonneg (g t))).mp he.symm
    simpa [hq.ne', (hm₀ (s t)).ne'] using And.intro h₁ h₂
  have flat {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) t 0
  have hs := flat (fun t => (hv t).1 ▸ ds t)
  have hz := flat (fun t => (hv t).2 ▸ dz t)
  refine ⟨hs,fun t => ?_⟩
  have h := hz t
  dsimp [z] at h
  rw [hs t] at h
  exact mul_left_cancel₀ hk.ne' (by linarith)

end AM2Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2604_18903.main) := by
  rintro ⟨D,r,α,k₁,k₂,k₃,S₁,S₂,T,m₁,m₂,s,x,hD,hr,hα,hk₁,_,hk₃,_,_,hT,hg,hp,
    ⟨b₀,b₁,b₂,b₃⟩,i,t,hi⟩
  have hm₁ := hg.1 m₁ (by simp)
  have hm₂ := hg.1 m₂ (by simp)
  have hd₁ := div_pos hD hr.1
  have hd₂ := div_pos hD (sub_pos.mpr hr.2)
  have c₀ := AM2Proof.constant_block hd₁ hα hk₁ hT hm₁.1 hm₁.2.1.continuousOn hm₁.2.2
    (hp 0).1 (hp 0).2.1 (hp 0).2.2 b₀
  have c₁ := AM2Proof.constant_block hd₁ hα hk₃ hT hm₂.1 hm₂.2.1.continuousOn hm₂.2.2
    (hp 1).1 (hp 1).2.1 (hp 1).2.2 (A := D/r*S₂+k₂*m₁ (s 0 0)*x 0 0) (B := 0)
    (by intro u; simpa only [c₀.1 u,c₀.2 u] using b₁ u)
  have c₂ := AM2Proof.constant_block hd₂ hα hk₁ hT hm₁.1 hm₁.2.1.continuousOn hm₁.2.2
    (hp 2).1 (hp 2).2.1 (hp 2).2.2 (A := D/(1-r)*s 0 0) (B := α*(D/(1-r))*x 0 0)
    (by intro u; simpa only [c₀.1 u,c₀.2 u] using b₂ u)
  have c₃ := AM2Proof.constant_block hd₂ hα hk₃ hT hm₂.1 hm₂.2.1.continuousOn hm₂.2.2
    (hp 3).1 (hp 3).2.1 (hp 3).2.2 (A := D/(1-r)*s 1 0+k₂*m₁ (s 2 0)*x 2 0)
    (B := α*(D/(1-r))*x 1 0)
    (by intro u; simpa only [c₁.1 u,c₁.2 u,c₂.1 u,c₂.2 u] using b₃ u)
  fin_cases i <;> simp_all
