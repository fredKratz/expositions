import OMAStatements.S_arxiv_1901_09258
import Mathlib

open Real Set OMA.S_arxiv_1901_09258

private def q1 (k : ℕ) (t : ℝ) := ∑ j ∈ Finset.range k, t^j

private theorem q2 (m : ℕ) {x : ℝ} (hx : 0 < x) (h : x < 1) :
    (m+2:ℝ)*x^(m+1)*(1-x^2) < 1-(x^(m+2))^2 := by
  induction m with
  | zero =>
    norm_num
    nlinarith [mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr h)) (show 0 < 1-x^2 by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+x by positivity)])]
  | succ m ih =>
    have q8 := mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr (pow_lt_one₀ hx.le h (by omega : m+2 ≠ 0))))
      (sub_pos.mpr (pow_lt_one₀ hx.le h (by omega : m+3 ≠ 0)))
    push_cast
    simp only [pow_succ] at q8 ih ⊢
    nlinarith [mul_lt_mul_of_pos_left ih hx]

private theorem q3 (m : ℕ) {x : ℝ} (hx : 0 < x) (h : x < 1) :
    ((m+2:ℝ)^2 * x^(m+1))*(1-x)^2 ≤ (1-x^(m+2))^2 := by
  let s := sqrt x
  have hs : 0 < s := sqrt_pos.mpr hx
  have z19 : s < 1 := by dsimp [s]; exact (sqrt_lt' (by norm_num)).mpr (by simpa using h)
  have z9 : s^2 = x := sq_sqrt hx.le
  have h₁ := q2 m hs z19
  rw [z9,← pow_mul, Nat.mul_comm (m+2) 2,pow_mul,z9] at h₁
  have hL : 0 ≤ (m+2:ℝ)*s^(m+1)*(1-x) := by positivity
  have h₂ := mul_self_le_mul_self hL h₁.le
  have hp : (s^(m+1))^2 = x^(m+1) := by rw [← pow_mul, Nat.mul_comm,pow_mul,z9]
  nlinarith [show ((m+2:ℝ)*s^(m+1)*(1-x))^2 = ((m+2:ℝ)^2*x^(m+1))*(1-x)^2 by rw [← hp]; ring]

private noncomputable def q4 (m : ℕ) (x : ℝ) := (x-x^(m+2))/(1-x^(m+3))
private noncomputable def q5 (m : ℕ) (x : ℝ) :=
  log (1-x) + (m+1:ℝ)*log (1-x^(m+3)) - (m+2:ℝ)*log (1-x^(m+2))

private theorem q6 (m : ℕ) :
    StrictMonoOn (q4 m) (Ioo 0 1) ∧ AntitoneOn (q5 m) (Ioo 0 1) := by
  have z0 (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (j : ℕ) (hj : j ≠ 0) :
      0 < 1-x^j := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hj)
  have pd (x : ℝ) (j : ℕ) : HasDerivAt (fun t : ℝ => t^(j+1)) ((j+1:ℝ)*x^j) x := by
    simpa using hasDerivAt_pow (j+1) x
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      exact (z0 x hx _ (by omega)).ne'
    intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    have hD := ((hasDerivAt_id x).sub (pd x (m+1))).div
      ((hasDerivAt_const x (1:ℝ)).sub (pd x (m+2))) (z0 x hx _ (by omega)).ne'
    change 0 < deriv (fun t : ℝ => (t-t^(m+2))/(1-t^(m+3))) x
    rw [show deriv (fun t : ℝ => (t-t^(m+2))/(1-t^(m+3))) x = _ from hD.deriv]
    apply div_pos _ (sq_pos_of_pos (z0 x hx _ (by omega)))
    have H := q2 m hx.1 hx.2
    simp only [id_eq,Pi.sub_apply,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ] at H ⊢
    nlinarith
  · apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    · unfold q5
      fun_prop (disch := intros; first | positivity | exact (z0 _ ‹_› _ (by omega)).ne' | exact (sub_pos.mpr (show _ < _ from (‹_ ∈ Ioo _ _›).2)).ne')
    all_goals
      intro x hx
      rw [isOpen_Ioo.interior_eq] at hx
    all_goals
      have hl := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log (sub_pos.mpr hx.2).ne'
      have hp (j : ℕ) := ((hasDerivAt_const x (1:ℝ)).sub (pd x j)).log (z0 x hx (j+1) (by omega)).ne'
      have hD := (hl.add ((hp (m+2)).const_mul (m+1:ℝ))).sub ((hp (m+1)).const_mul (m+2:ℝ))
      try exact hD.differentiableAt.differentiableWithinAt
    change deriv (fun t : ℝ => log (1-t)+(m+1:ℝ)*log (1-t^(m+3))-(m+2:ℝ)*log (1-t^(m+2))) x ≤ 0
    rw [show deriv (fun t : ℝ => log (1-t)+(m+1:ℝ)*log (1-t^(m+3))-(m+2:ℝ)*log (1-t^(m+2))) x = _ from hD.deriv]
    simp only [Pi.sub_apply,id_eq,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,zero_sub]
    have H := q3 m hx.1 hx.2
    have h1 := sub_pos.mpr hx.2
    have h2 := z0 x hx (m+2) (by omega)
    have h3 := z0 x hx (m+3) (by omega)
    field_simp [h1.ne',h2.ne',h3.ne',h1,h2,h3]
    simp only [pow_succ] at H ⊢
    nlinarith

private theorem q7 (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < q1 (j+1) t := by
  induction j with
  | zero => simp [q1]
  | succ j ih =>
    unfold q1 at *
    rw [Finset.sum_range_succ]
    positivity

private noncomputable def q8 (m : ℕ) (t : ℝ) :=
  q1 (m+3) t ^ (m+1) / q1 (m+2) t ^ (m+2)

private noncomputable def curve (m : ℕ) (a t : ℝ) :=
  t * q1 (m+1) t / q1 (m+3) t - q8 m t / a^(m+2)

private theorem q9 (m : ℕ) (a : ℝ) :
    ContinuousOn (curve m a) (Icc 0 1) := by
  have cg (j : ℕ) : Continuous (q1 j) := by unfold q1; fun_prop
  unfold curve q8
  exact ((continuousOn_id.mul (cg _).continuousOn).div (cg _).continuousOn
    (fun x hx => (q7 _ hx.1).ne')).sub
      ((((cg _).continuousOn.pow _).div ((cg _).continuousOn.pow _)
        (fun x hx => (pow_pos (q7 _ hx.1) _).ne')).div_const _)

private theorem q10 (m : ℕ) {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (curve m a) (Ioo 0 1) := by
  have z3 (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (j : ℕ) :
      q1 j t = (1-t^j)/(1-t) :=
    (eq_div_iff (sub_pos.mpr ht.2).ne').2 (geom_sum_mul_of_le_one ht.2.le j)
  have g (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      t * q1 (m+1) t / q1 (m+3) t = q4 m t := by
    rw [z3 _ ht,z3 _ ht]
    unfold q4
    field_simp [sub_ne_zero.mpr ht.2.ne',sub_ne_zero.mpr (pow_lt_one₀ ht.1.le ht.2 (by omega : m+3 ≠ 0)).ne']
    ring
  have lg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : log (q8 m t) = q5 m t := by
    have hn (j : ℕ) : 1-t^(j+1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by omega))).ne'
    have z11 (j : ℕ) := q7 j ht.1.le
    unfold q8 q5
    rw [log_div (pow_pos (z11 _) _).ne' (pow_pos (z11 _) _).ne',log_pow,log_pow,
      z3 _ ht,z3 _ ht,log_div (hn _) (sub_pos.mpr ht.2).ne',
      log_div (hn _) (sub_pos.mpr ht.2).ne']
    push_cast
    ring
  intro x hx y hy z4
  have z1 (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < q8 m t := by
    unfold q8; exact div_pos (pow_pos (q7 _ ht.1.le) _) (pow_pos (q7 _ ht.1.le) _)
  have hf : q8 m y ≤ q8 m x := by
    apply (log_le_log_iff (z1 _ hy) (z1 _ hx)).mp
    rw [lg _ hy,lg _ hx]
    exact (q6 m).2 hx hy z4.le
  unfold curve
  rw [g _ hx,g _ hy]
  linarith [(q6 m).1 hx hy z4, div_le_div_of_nonneg_right hf (pow_pos ha (m+2)).le]

private theorem q11 (m : ℕ) {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (0:ℝ) 1) :
    curve m a x < curve m a 1 := by
  let y := (x+1)/2
  have z4 : x < y := by dsimp [y]; linarith [hx.2]
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨lt_trans hx.1 z4,by dsimp [y]; linarith [hx.2]⟩
  apply lt_of_lt_of_le (q10 m ha hx hy z4)
  have z14 : (1:ℝ) ∈ closure (Ioo y 1) := by rw [closure_Ioo hy.2.ne]; exact ⟨hy.2.le,le_rfl⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp z14
  have z10 := (q9 m a 1 (show (1:ℝ) ∈ Icc 0 1 by simp)).mono
    (show Ioo y 1 ⊆ Icc 0 1 from fun t ht => ⟨(hy.1.trans ht.1).le,ht.2.le⟩)
  apply ge_of_tendsto z10
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ((q10 m ha) hy ⟨hy.1.trans ht.1,ht.2⟩ ht.1).le

-- Solve (4.28) as a two-by-two linear system in a and aθ.
private theorem q12 {a b c d u v X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (hlt : Y < X)
    (h₁ : (1+X)*a+Y*b = u*(1+X+Y)) (h₂ : (1+Y)*a+X*b = v*(1+X+Y))
    (h₃ : (1+X)*c+Y*d = u*(1+X+Y)) (h₄ : (1+Y)*c+X*d = v*(1+X+Y)) :
    a = c ∧ b = d := by
  have z12 : (X-Y)*(1+X+Y) ≠ 0 := (mul_pos (sub_pos.mpr hlt) (by positivity)).ne'
  have eq : a = c := by
    apply mul_left_cancel₀ z12
    linear_combination X*(h₁-h₃)-Y*(h₂-h₄)
  refine ⟨eq,?_⟩
  apply mul_left_cancel₀ hY.ne'
  rw [eq] at h₁
  linarith

private theorem q13 (m : ℕ) {a θ u t : ℝ} (hu : 0 < u) (ht : t ∈ Ioo (0:ℝ) 1) :
    asymmetric (m+2) a θ (u,t) ↔
      u * q1 (m+3) t = a * q1 (m+2) t ∧
      a*θ*q1 (m+2) t = u*t*q1 (m+1) t - 1/u^(m+1) := by
  let J := q1 (m+1) t
  let G := q1 (m+2) t
  let H := q1 (m+3) t
  let C := u*H/G
  let D := (u*t*J - 1/u^(m+1))/G
  have hG : G ≠ 0 := (q7 (m+1) ht.1.le).ne'
  have z2 (j : ℕ) : q1 (j+1) t = 1+t*q1 j t := by
    simp [q1,Finset.sum_range_succ',pow_succ',Finset.mul_sum,add_comm]
  have z17 : G = 1+t*J := z2 _
  have z18 : H = 1+t*G := z2 _
  have z20 : t^(m+1) = 1-(1-t)*J := by
    have hh := geom_sum_mul_of_le_one ht.2.le (m+1)
    change J*(1-t) = _ at hh
    linarith
  have z5 : (1+u^(m+2))*C+(u*t)^(m+2)*D = u*(1+u^(m+2)+(u*t)^(m+2)) ∧
      (1+(u*t)^(m+2))*C+u^(m+2)*D = (u*t)*(1+u^(m+2)+(u*t)^(m+2)) := by
    dsimp only [C,D]
    constructor <;>
      simp only [mul_pow,pow_succ u (m+1),pow_succ t (m+1),z20] <;>
      field_simp [hG,(pow_pos hu (m+1)).ne'] <;> rw [z18,z17] <;> ring
  constructor
  · rintro ⟨_,_,_,h₁,h₂⟩
    obtain ⟨z13,eq₂⟩ := q12 (pow_pos hu _) (pow_pos (mul_pos hu ht.1) _)
      (pow_lt_pow_left₀ (show u*t < u by nlinarith [mul_pos hu (sub_pos.mpr ht.2)]) (mul_pos hu ht.1).le (by omega)) h₁ h₂ z5.1 z5.2
    exact ⟨((eq_div_iff hG).mp z13).symm,(eq_div_iff hG).mp eq₂⟩
  · rintro ⟨z15,z16⟩
    have hC : a = C := (eq_div_iff hG).mpr z15.symm
    have hD : a*θ = D := (eq_div_iff hG).mpr z16
    rw [← hD,← hC] at z5
    exact ⟨hu,ht.1,ht.2,z5.1,z5.2⟩

private theorem q14 (m : ℕ) {a θ u t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (0:ℝ) 1) :
    asymmetric (m+2) a θ (u,t) ↔
      u = a*q1 (m+2) t / q1 (m+3) t ∧ θ = curve m a t := by
  let U := a*q1 (m+2) t / q1 (m+3) t
  have z6 := q7 (m+1) ht.1.le
  have z7 := q7 (m+2) ht.1.le
  have hu : 0 < U := div_pos (mul_pos ha z6) z7
  have z8 : (U*t*q1 (m+1) t - 1/U^(m+1))/(a*q1 (m+2) t) = curve m a t := by
    dsimp [U,curve,q8]
    rw [div_pow,mul_pow]
    field_simp [z6.ne',z7.ne',ha.ne']
    ring
  rw [← z8]
  constructor
  · intro hz
    obtain ⟨hh,hθ⟩ := (q13 m hz.1 ht).mp hz
    have eq : u = U := (eq_div_iff z7.ne').mpr hh
    refine ⟨eq,(eq_div_iff (mul_pos ha z6).ne').mpr ?_⟩
    rw [← eq]; linarith
  · rintro ⟨rfl,hθ⟩
    apply (q13 m hu ht).mpr
    refine ⟨(eq_div_iff z7.ne').mp rfl,?_⟩
    have HH := (eq_div_iff (mul_pos ha z6).ne').mp hθ
    linarith

private theorem q15 (m : ℕ) (a : ℝ) (ha : 0 < a) : curve m a 0 < 0 := by
  simp [curve,q8,q1,ha,Finset.sum_range_succ',pow_succ]

private theorem q16 (m : ℕ) {a θ : ℝ} (ha : 0 < a) :
    θ < curve m a 1 ↔ (m+3:ℝ)^(m+2) < a^(m+2)*(m+2:ℝ)^(m+2)*((m+1:ℝ)-(m+3:ℝ)*θ) := by
  simp only [curve,q8,q1,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,one_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have h2 : 0 < (m+2:ℝ) := by positivity
  have h3 : 0 < (m+3:ℝ) := by positivity
  field_simp [ha,h2,h3]
  ring_nf
  constructor <;> intro h <;> linarith


theorem OMA.solution : type_of% @OMA.S_arxiv_1901_09258.main := by
  intro k h4 a θ ha hθ _
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  push_cast
  have z0 : θ < curve m a 1 ↔ ((m:ℝ) + 2 + 1)^(m+2) <
      a^(m+2) * ((m:ℝ)+2)^(m+2)*((m:ℝ)+2-1-((m:ℝ)+2+1)*θ) := by
    convert q16 m (θ := θ) ha using 1 <;> ring_nf
  split_ifs with hc
  · have z4 := z0.mpr hc
    have z1 := (q15 m a ha).trans hθ
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
      (q9 m a) (show θ ∈ Icc (curve m a 0) (curve m a 1) from ⟨z1.le,z4.le⟩)
    have z3 : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (by rintro rfl; linarith),
      lt_of_le_of_ne ht.2 (by rintro rfl; linarith)⟩
    refine ⟨(_,t),(q14 m ha z3).mpr ⟨rfl,he.symm⟩,?_⟩
    rintro ⟨v,s⟩ hs
    have z2 : s ∈ Ioo (0:ℝ) 1 := ⟨hs.2.1,hs.2.2.1⟩
    obtain ⟨hv,hsθ⟩ := (q14 m ha z2).mp hs
    have z6 := (q10 m ha).injOn z2 z3 (hsθ.symm.trans he.symm)
    subst s
    exact Prod.ext hv rfl
  · rintro ⟨⟨u,t⟩,hz⟩
    have ht : t ∈ Ioo (0:ℝ) 1 := ⟨hz.2.1,hz.2.2.1⟩
    have z5 := ((q14 m ha ht).mp hz).2
    exact hc (z0.mp (z5 ▸ q11 m ha ht))
