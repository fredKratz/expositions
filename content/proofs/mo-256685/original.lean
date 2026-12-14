import OMAStatements.S_mo_256685

-- Credit: @AgenticEdge-CA
-- The two differences, after clearing denominators, belong to finite
-- families of holomorphic functions permuted by T z = z+1 and J z = -1/(2z).
-- Each family vanishes at infinity. The maximum modulus principle then
-- forces every member to vanish on the upper half plane.
open Complex Filter Set ModularForm OMA.S_mo_256685
open scoped Topology Real
noncomputable section
namespace EtaOrbit

def J (z : ℂ) := -1 / (2*z)
abbrev High := comap Complex.im atTop
abbrev U := {z : ℂ | 0 < z.im}

lemma nz {z : ℂ} (h : 0 < z.im) : z ≠ 0 := by
  intro e
  simp [e] at h

lemma ji (z : ℂ) : (J z).im = z.im / (2 * normSq z) := by
  rw [show J z = -z⁻¹ / 2 by unfold J; ring]
  simp [div_ofNat_im, inv_im]
  ring

lemma jp {z : ℂ} (h : 0 < z.im) : 0 < (J z).im := by
  rw [ji]
  have := normSq_pos.mpr (nz h)
  positivity

lemma jj {z : ℂ} (h : 0 < z.im) : J (J z) = z := by
  unfold J
  field_simp [nz h]

-- Reduce to a strip by translations and the Fricke involution.
lemma strip (P : ℂ → Prop) (ht : Function.Periodic P 1)
    (hj : ∀ z : ℂ, 0 < z.im → P z → P (J z))
    (z : ℂ) (hz : 0 < z.im) (hp : P z) :
    ∃ w : ℂ, 1/4 ≤ w.im ∧ |w.re| ≤ 1/2 ∧ P w := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hz (show (3:ℝ)/4 < 1 by norm_num)
  induction n generalizing z with
  | zero => simp at hn; exact ⟨z - (round z.re : ℂ), by simp; linarith, by simpa using abs_sub_round z.re, by have he := ht.sub_int_mul_eq (round z.re) (x := z); simp only [mul_one] at he; exact he.symm ▸ hp⟩
  | succ m ih =>
    let w := z - (round z.re : ℂ)
    have hi : w.im = z.im := by simp [w]
    have hr : |w.re| ≤ 1/2 := by simpa [w] using abs_sub_round z.re
    have hw : P w := by
      have he : P w = P z := by simpa [w] using ht.sub_int_mul_eq (round z.re) (x := z)
      exact he.symm ▸ hp
    by_cases e : 1/4 ≤ w.im
    · exact ⟨w,e,hr,hw⟩

    have h : 0 < w.im := hi.symm ▸ hz
    have b : 2 * normSq w < 3/4 := by
      rw [normSq_apply]
      obtain ⟨h₁,h₂⟩ := abs_le.mp hr
      nlinarith

    apply ih (J w) (jp h) (hj _ h hw)
    rw [ji, lt_div_iff₀ (by have := normSq_pos.mpr (nz h); positivity)]
    rw [pow_succ] at hn
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left b.le (by positivity)) (hi.symm ▸ hn)

lemma vanish (f : Fin 12 → ℂ → ℂ) (t j : Fin 12 → Fin 12)
    (ts : Function.Surjective t)
    (tr : ∀ i z, z ∈ U → ‖f i (z+1)‖ = ‖f (t i) z‖)
    (jr : ∀ i z, z ∈ U → f i (J z) = f (j i) z)
    (js : ∀ i, j (j i) = i)
    (df : ∀ i, DifferentiableOn ℂ (f i) U)
    (lim : ∀ i, Tendsto (f i) High (𝓝 0)) (i : Fin 12) (z : ℂ) (hz : z ∈ U) :
    f i z = 0 := by
  by_contra h
  let a := ‖f i z‖
  have ha : 0 < a := norm_pos_iff.mpr h
  have tail : ∀ᶠ w in High, ∀ k, ‖f k w‖ < a :=
    eventually_all.mpr fun k => (lim k).norm.eventually (gt_mem_nhds (by simpa using ha))
  obtain ⟨R,hR⟩ := eventually_atTop.1 (eventually_comap.1 tail)
  let K := Metric.closedBall (0:ℂ) (R+1) ∩ {w : ℂ | 1/4 ≤ w.im}
  have ck : IsCompact K := (isCompact_closedBall ..).inter_right
    (isClosed_le continuous_const continuous_im)
  have ku : K ⊆ U := fun w hw => show 0 < w.im by linarith [show 1/4 ≤ w.im from hw.2]
  let V := ⋃ k, (fun w => ‖f k w‖) '' K
  have cv : IsCompact V := isCompact_iUnion fun k =>
    ck.image_of_continuousOn ((df k).continuousOn.norm.mono ku)
  have big (k) (x : ℂ) (hx : x ∈ U) (ax : a ≤ ‖f k x‖) : ‖f k x‖ ∈ V := by
    let P := fun w : ℂ => w ∈ U ∧ ∃ l, ‖f l w‖ = ‖f k x‖
    have ht : Function.Periodic P 1 := by
      intro w
      have e : w+1 ∈ U ↔ w ∈ U := by simp [U]
      apply propext
      constructor
      · rintro ⟨hw,l,hl⟩
        exact ⟨e.mp hw,t l,(tr l w (e.mp hw)).symm.trans hl⟩
      · rintro ⟨hw,l,hl⟩
        obtain ⟨m,rfl⟩ := ts l
        exact ⟨e.mpr hw,m,(tr m w hw).trans hl⟩
    have hj : ∀ w : ℂ, 0 < w.im → P w → P (J w) := by
      rintro w hw ⟨_,l,hl⟩
      exact ⟨jp hw,j l,by rw [jr _ _ hw,js,hl]⟩
    obtain ⟨w,lo,hr,_,l,hl⟩ := strip P ht hj x hx ⟨hx,k,rfl⟩
    have hi : w.im < R := lt_of_not_ge fun b => (hR _ b w rfl l).not_ge (hl.symm ▸ ax)
    refine mem_iUnion.mpr ⟨l,w,⟨?_,lo⟩,hl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    have := norm_le_abs_re_add_abs_im w
    rw [abs_of_pos (by linarith : 0 < w.im)] at this
    linarith
  obtain ⟨b,hb,hm⟩ := cv.exists_isGreatest ⟨_,big i z hz le_rfl⟩
  have ab : a ≤ b := hm (big i z hz le_rfl)
  obtain ⟨l,w,hw,rfl⟩ := mem_iUnion.mp hb
  have mx : IsMaxOn (norm ∘ f l) U w := by
    intro x hx
    rcases le_total a ‖f l x‖ with hax|hax
    · exact hm (big l x hx hax)
    · exact hax.trans ab
  have c := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_halfSpace_im_gt 0).isPreconnected (isOpen_lt continuous_const continuous_im)
    (df l) (ku hw) mx
  let y := ((|R|+1 : ℝ) : ℂ)*I
  have ey : y.im = |R|+1 := by simp [y]
  have cy : ‖f l y‖ = ‖f l w‖ := c (show 0 < y.im by rw [ey]; positivity)
  exact (hR _ (show R ≤ y.im by linarith [le_abs_self R]) y rfl l).not_ge (cy.symm ▸ ab)

-- E is the exponential factor in the Dedekind eta function.
def E (x : ℂ) := exp (π * I * x / 12)
def f (z : ℂ) := η ((z+1)/2) / η (z/2)
def b (z : ℂ) := η (z-1/2) / η (4*z)
def F (z : ℂ) := η z ^ 4 / η (2*z) ^ 2
def G (z : ℂ) := η (2*z) ^ 4 / η z ^ 2
def g (z : ℂ) := (η z / η (2*z)) ^ 8

lemma en (x) : E x ≠ 0 := exp_ne_zero _
lemma em (x y) : E x * E y = E (x+y) := by unfold E; rw [← exp_add]; congr 1; ring
lemma ed (x y) : E x / E y = E (x-y) := by unfold E; rw [← exp_sub]; congr 1; ring
lemma ep (x) (n : ℕ) : E x ^ n = E (n*x) := by unfold E; rw [← exp_nat_mul]; congr 1; ring
lemma e0 : E 0 = 1 := by simp [E]
lemma e6 : E 6 = I := by unfold E; convert exp_pi_div_two_mul_I using 2; ring
lemma e8 : E 8 = zeta3 := by unfold E zeta3; congr 1; ring
lemma e12 : E 12 = -1 := by unfold E; convert exp_pi_mul_I using 2; ring
lemma e24 : E 24 = 1 := by unfold E; convert exp_two_pi_mul_I using 2; ring
lemma w3 : zeta3 ^ 3 = 1 := by rw [← e8, ep]; norm_num; exact e24
lemma wn : zeta3 ≠ 0 := exp_ne_zero _
lemma wsum : zeta3^2 + zeta3 + 1 = 0 := by
  apply (mul_eq_zero.mp (show (zeta3^2 + zeta3 + 1)*(zeta3-1) = 0 by
    linear_combination w3)).resolve_right
  intro h
  have h' := sub_eq_zero.mp h
  have he : exp (2 * (π:ℂ) * I / 3) = 1 := h'
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have nn : (n:ℂ)*3 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hπ I_ne_zero)
    linear_combination -3/2 * hn
  have nn' : n*3 = 1 := by exact_mod_cast nn
  omega

lemma et (z) : η (z+1) = E 1 * η z := by
  have he : Function.Periodic.qParam 1 (z+1) = Function.Periodic.qParam 1 z := by
    simp [Function.Periodic.qParam, mul_add, exp_add, exp_two_pi_mul_I]
  unfold ModularForm.eta eta_q
  rw [he, ← mul_assoc]
  congr 1
  simp only [Function.Periodic.qParam,E,← exp_add]
  norm_num
  congr 1
  ring

lemma et2 (z) : η (z+2) = E 2 * η z := by
  rw [show z+2=z+1+1 by ring, et, et, ← mul_assoc, em, one_add_one_eq_two]

lemma es (z : ℂ) (h : 0 < z.im) : η (-1/z) ^ 2 = (-I*z)*η z ^ 2 := by
  have a : η (-1/z) = (sqrt I)⁻¹ * (sqrt z * η z) := eta_comp_eq_csqrt_I_inv h
  have r (x : ℂ) : sqrt x ^ 2 = x := by
    simp [sqrt]
  rw [a,mul_pow,inv_pow,r,mul_pow,r,inv_I]
  ring

lemma nf {z : ℂ} (h : 0 < z.im) : f z ≠ 0 := by
  unfold f
  repeat' first | apply pow_ne_zero | apply div_ne_zero | apply eta_ne_zero
  all_goals change 0 < im _
  all_goals first | exact h | (simp; linarith)

lemma df {z : ℂ} (h : 0 < z.im) : DifferentiableAt ℂ f z := by
  unfold f
  have d (a : ℂ → ℂ) (ha : DifferentiableAt ℂ a z) (hp : 0 < (a z).im) :
      DifferentiableAt ℂ (fun x => η (a x)) z :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp z ha
  apply DifferentiableAt.div
  · apply d <;> first | fun_prop | exact h | (simp; linarith)
  · apply d <;> first | fun_prop | exact h | (simp; linarith)
  · apply eta_ne_zero; change 0 < im _; first | exact h | (simp; linarith)

lemma nb {z : ℂ} (h : 0 < z.im) : b z ≠ 0 := by
  unfold b
  repeat' first | apply pow_ne_zero | apply div_ne_zero | apply eta_ne_zero
  all_goals change 0 < im _
  all_goals first | exact h | (simp; linarith)

lemma db {z : ℂ} (h : 0 < z.im) : DifferentiableAt ℂ b z := by
  unfold b
  have d (a : ℂ → ℂ) (ha : DifferentiableAt ℂ a z) (hp : 0 < (a z).im) :
      DifferentiableAt ℂ (fun x => η (a x)) z :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp z ha
  apply DifferentiableAt.div
  · apply d <;> first | fun_prop | exact h | (simp; linarith)
  · apply d <;> first | fun_prop | exact h | (simp; linarith)
  · apply eta_ne_zero; change 0 < im _; first | exact h | (simp; linarith)

lemma nF {z : ℂ} (h : 0 < z.im) : F z ≠ 0 := by
  unfold F
  repeat' first | apply pow_ne_zero | apply div_ne_zero | apply eta_ne_zero
  all_goals change 0 < im _
  all_goals first | exact h | (simp; linarith)

lemma dF {z : ℂ} (h : 0 < z.im) : DifferentiableAt ℂ F z := by
  unfold F
  have d (a : ℂ → ℂ) (ha : DifferentiableAt ℂ a z) (hp : 0 < (a z).im) :
      DifferentiableAt ℂ (fun x => η (a x)) z :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp z ha
  apply DifferentiableAt.div
  · apply DifferentiableAt.pow; apply d <;> first | fun_prop | exact h
  · apply DifferentiableAt.pow; apply d <;> first | fun_prop | exact h | (simp; linarith)
  · apply pow_ne_zero; apply eta_ne_zero; change 0 < im _; first | exact h | (simp; linarith)

lemma nG {z : ℂ} (h : 0 < z.im) : G z ≠ 0 := by
  unfold G
  repeat' first | apply pow_ne_zero | apply div_ne_zero | apply eta_ne_zero
  all_goals change 0 < im _
  all_goals first | exact h | (simp; linarith)

lemma dG {z : ℂ} (h : 0 < z.im) : DifferentiableAt ℂ G z := by
  unfold G
  have d (a : ℂ → ℂ) (ha : DifferentiableAt ℂ a z) (hp : 0 < (a z).im) :
      DifferentiableAt ℂ (fun x => η (a x)) z :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp z ha
  apply DifferentiableAt.div
  · apply DifferentiableAt.pow; apply d <;> first | fun_prop | exact h | (simp; linarith)
  · apply DifferentiableAt.pow; apply d <;> first | fun_prop | exact h
  · apply pow_ne_zero; apply eta_ne_zero; change 0 < im _; first | exact h

lemma ng {z : ℂ} (h : 0 < z.im) : g z ≠ 0 := by
  unfold g
  repeat' first | apply pow_ne_zero | apply div_ne_zero | apply eta_ne_zero
  all_goals change 0 < im _
  all_goals first | exact h | (simp; linarith)

lemma dg {z : ℂ} (h : 0 < z.im) : DifferentiableAt ℂ g z := by
  unfold g
  have d (a : ℂ → ℂ) (ha : DifferentiableAt ℂ a z) (hp : 0 < (a z).im) :
      DifferentiableAt ℂ (fun x => η (a x)) z :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp z ha
  apply DifferentiableAt.pow
  apply DifferentiableAt.div
  · apply d <;> first | fun_prop | exact h
  · apply d <;> first | fun_prop | exact h | (simp; linarith)
  · apply eta_ne_zero; change 0 < im _; first | exact h | (simp; linarith)

lemma ft (z : ℂ) (h : 0 < z.im) : f (z+1) = E 1 / f z := by
  unfold f
  rw [show (z+1+1)/2=z/2+1 by ring, et]
  field_simp [eta_ne_zero (z:=z/2) (by change 0 < im _; simp; linarith)]

lemma bt (z : ℂ) : b (z+1) = E (-3)*b z := by
  unfold b
  rw [show z+1-1/2=z-1/2+1 by ring, show 4*(z+1)=4*z+2+2 by ring, et,et2,et2,
    ← mul_assoc (E 2),em,← div_mul_div_comm,ed]
  norm_num

lemma Ft (z : ℂ) : F (z+1) = F z := by
  unfold F
  rw [show 2*(z+1)=2*z+2 by ring,et,et2,mul_pow,mul_pow,← div_mul_div_comm,ep,ep,ed]
  norm_num [e0]

lemma Gt (z : ℂ) : G (z+1) = I * G z := by
  unfold G
  rw [show 2*(z+1)=2*z+2 by ring,et,et2,mul_pow,mul_pow,← div_mul_div_comm,ep,ep,ed]
  norm_num [e6]

lemma gt (z : ℂ) : g (z+1) = zeta3^2 * g z := by
  unfold g
  rw [show 2*(z+1)=2*z+2 by ring,et,et2,← div_mul_div_comm,mul_pow,ed,ep]
  congr 1
  apply mul_right_cancel₀ wn
  rw [← pow_succ,w3,← e8,em]
  norm_num [e0]

lemma ineg {z : ℂ} (h : 0 < z.im) : 0 < (-1/z).im := by
  rw [neg_div,one_div,neg_im,inv_im]
  have := normSq_pos.mpr (nz h)
  simp only [neg_div, neg_neg]
  positivity

lemma Fj (z : ℂ) (h : 0 < z.im) : F (J z) = -4*I*z*G z := by
  have h2 : 0 < (2*z).im := by simp; linarith
  unfold F J G
  rw [show 2*(-1/(2*z)) = -1/z by ring,show (4:ℕ)=2*2 by decide,pow_mul,
    es _ h2,es _ h,pow_mul]
  field_simp [nz h,I_ne_zero]
  ring

lemma gj (z : ℂ) (h : 0 < z.im) : g (J z) = 16/g z := by
  have h2 : 0 < (2*z).im := by simp; linarith
  unfold g J
  rw [show 2*(-1/(2*z)) = -1/z by ring,div_pow,show (8:ℕ)=2*4 by decide,pow_mul,
    es _ h2,pow_mul (η (-1/z)),es _ h,div_pow]
  field_simp [nz h,I_ne_zero,eta_ne_zero h,eta_ne_zero h2]
  ring

lemma fjSq (z : ℂ) (h : 0 < z.im) :
    (f (J z) / b z)^2 = E (-2)^2 * I / 2 := by
  let x := z-1/2
  have hx : 0 < x.im := by simp [x,h]
  have hy : 0 < (-1/x-2).im := by simpa using ineg hx
  have h4 : 0 < (4*z).im := by simp; linarith
  have e : (J z + 1)/2 = -1/(-1/x-2) := by
    have ex := nz hx
    have ey := nz hy
    unfold J
    apply (eq_div_iff ey).mpr
    field_simp [ex,nz h]
    unfold x
    ring
  have em2 : η (-1/x-2) = E (-2)*η (-1/x) := by
    have a := et2 (-1/x-2)
    rw [sub_add_cancel] at a
    rw [a,← mul_assoc,em]
    norm_num [e0]
  unfold f b
  rw [e,show J z/2 = -1/(4*z) by unfold J; ring,div_pow,div_pow,div_pow,es _ hy,
      es _ h4,em2,mul_pow,es _ hx]
  change _ / (η x ^ 2 / η (4*z) ^ 2) = _
  field_simp [nz hx,nz h,I_ne_zero,eta_ne_zero hx,eta_ne_zero h4]
  unfold x
  ring_nf

lemma fj : ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, 0 < z.im → f (J z) = c*b z := by
  let r := fun z => f (J z) / b z
  have dr : DifferentiableOn ℂ r U := by
    intro z hz
    have dj : DifferentiableAt ℂ J z := by
      unfold J
      have := nz hz
      fun_prop (disch := simp [this])
    exact (((df (jp hz)).comp z dj).div (db hz) (nb hz)).differentiableWithinAt
  have hi : 0 < I.im := by simp
  have mx : IsMaxOn (norm ∘ r) U I := by
    intro z hz
    have he : r z ^ 2 = r I ^ 2 := (fjSq z hz).trans (fjSq I hi).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh | hh <;> simp [Function.comp,hh]
  have c := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected (isOpen_lt continuous_const continuous_im)
    dr hi mx
  exact ⟨r I,div_ne_zero (nf (jp hi)) (nb hi),fun z h => (div_eq_iff (nb h)).mp (c h)⟩

lemma Gj (z : ℂ) (h : 0 < z.im) : G (J z) = -I*z/2*F z := by
  have hh := Fj (J z) (jp h)
  rw [jj h] at hh
  apply mul_left_cancel₀ (show -4*I*J z ≠ 0 by have := nz (jp h); simp [this])
  rw [← hh]
  unfold J
  field_simp [nz h,I_ne_zero]
  ring_nf
  simp [I_sq]

lemma fm (z : ℂ) (h : 0 < z.im) : f (z-1) = E 1 / f z := by
  have he := ft (z-1) (by simpa using h)
  rw [sub_add_cancel] at he
  rw [he]
  field_simp [en]

lemma bm (z : ℂ) : b (z-1) = E 3 * b z := by
  have he := bt (z-1)
  rw [sub_add_cancel] at he
  rw [he,← mul_assoc,em]
  norm_num [e0]

lemma Fm (z : ℂ) : F (z-1) = F z := by simpa using (Ft (z-1)).symm
lemma Gm (z : ℂ) : G (z-1) = -I*G z := by
  have he := Gt (z-1)
  rw [sub_add_cancel] at he
  rw [he,← mul_assoc,neg_mul,I_mul_I]
  simp

-- The four degree-three arguments. T cycles X, Z, Y up to integer shifts.
def X (z : ℂ) := z/3
def Y (z : ℂ) := (z+2)/3
def Z (z : ℂ) := (z-2)/3
def W (z : ℂ) := 3*z

lemma pX {z : ℂ} (h : 0 < z.im) : 0 < (X z).im := by unfold X; simp; linarith
lemma tX (z) : X (z+1) = Z z + 1 := by unfold X Z; ring
lemma pY {z : ℂ} (h : 0 < z.im) : 0 < (Y z).im := by unfold Y; simp; linarith
lemma tY (z) : Y (z+1) = X z + 1 := by unfold Y X; ring
lemma pZ {z : ℂ} (h : 0 < z.im) : 0 < (Z z).im := by unfold Z; simp; linarith
lemma tZ (z) : Z (z+1) = Y z - 1 := by unfold Z Y; ring
lemma pW {z : ℂ} (h : 0 < z.im) : 0 < (W z).im := by unfold W; simp; linarith
lemma tW (z) : W (z+1) = W z + 1 + 1 + 1 := by unfold W ; ring
lemma jX (z) : X (J z) = J (W z) := by unfold X W J; ring
lemma jW (z) : W (J z) = J (X z) := by unfold X W J; ring

lemma jmul (z : ℂ) (hz : 0 < z.im) : J z * z = -1/2 := by unfold J; field_simp [nz hz]

lemma pathY (z : ℂ) (h : 0 < z.im) :
    (J (J (Y z) + 1) + 1 + 1) * (J (Y z) + 1) * Y z = z/2 := by
  have h₁ : 0 < (J (Y z) + 1).im := by simpa using jp (pY h)
  have e : (J (Y z) + 1) * Y z = -1/2 + Y z := by
    linear_combination jmul _ (pY h)
  rw [show (J (J (Y z) + 1) + 1 + 1) * (J (Y z) + 1) = -1/2 + (J (Y z) + 1) + (J (Y z) + 1) by linear_combination jmul _ h₁]
  simp only [add_mul,e]
  unfold Y
  ring

lemma jY (z : ℂ) (h : 0 < z.im) :
    Y (J z) = J (J (J (Y z) + 1) + 1 + 1) + 1 := by
  have h₁ : 0 < (J (Y z) + 1).im := by simpa using jp (pY h)
  have h₂ : 0 < (J (J (Y z) + 1) + 1 + 1).im := by simpa using jp h₁
  have he : J (J (J (Y z) + 1) + 1 + 1) = -((J (Y z) + 1) * Y z)/z := by
    rw [show J (J (J (Y z) + 1) + 1 + 1) = -1 / (2*(J (J (Y z) + 1) + 1 + 1)) by rfl]
    apply (div_eq_div_iff (by have := nz h₂; simp [this]) (nz h)).mpr
    linear_combination 2 * pathY z h
  rw [he,show (J (Y z) + 1) * Y z = -1/2 + Y z by linear_combination jmul _ (pY h)]
  unfold Y J
  field_simp [nz h]
  ring

lemma fjY (z : ℂ) (h : 0 < z.im) : f (Y (J z)) = I * f (J (Y z)) := by
  have h₁ : 0 < (J (Y z) + 1).im := by simpa using jp (pY h)
  have h₂ : 0 < (J (J (Y z) + 1) + 1 + 1).im := by simpa using jp h₁
  obtain ⟨c,hc,hf⟩ := fj
  rw [jY z h,ft _ (jp h₂),hf _ h₂,bt,bt,← mul_assoc (E (-3)),em,
      mul_left_comm c,← hf _ (jp h₁),jj h₁,ft _ (jp (pY h))]
  have he : E ((-3)+(-3)) * (I) = 1 := by
    rw [← e6,em]
    norm_num [e0]
  apply (div_eq_iff (mul_ne_zero (en _) (div_ne_zero (en _) (nf (jp (pY h)))))).mpr
  rw [show I * f (J (Y z)) * (E ((-3)+(-3)) * (E 1 / f (J (Y z)))) =
     (E ((-3)+(-3)) * I) * E 1 by field_simp [nf (jp (pY h))]]
  rw [he,one_mul]

lemma FjY (z : ℂ) (h : 0 < z.im) : F (Y (J z)) = -4*I*z*G (Y z) := by
  have h₁ : 0 < (J (Y z) + 1).im := by simpa using jp (pY h)
  have h₂ : 0 < (J (J (Y z) + 1) + 1 + 1).im := by simpa using jp h₁
  rw [jY z h,Ft,Fj _ h₂,Gt,Gt,Gj _ h₁,Ft,Fj _ (pY h)]
  have he := pathY z h
  generalize (J (J (Y z) + 1) + 1 + 1) = v at he ⊢
  generalize (J (Y z) + 1) = u at he ⊢
  have ei : Complex.I^5 = Complex.I := by rw [show (5:ℕ)=2*2+1 by decide,pow_succ,pow_mul,I_sq]; norm_num
  linear_combination -8*I*G (Y z)*he - 8*v*u*Y z*G (Y z)*ei

lemma pathZ (z : ℂ) (h : 0 < z.im) :
    (J (J (Z z) - 1) - 1 - 1) * (J (Z z) - 1) * Z z = z/2 := by
  have h₁ : 0 < (J (Z z) - 1).im := by simpa using jp (pZ h)
  have e : (J (Z z) - 1) * Z z = -1/2 - Z z := by
    linear_combination jmul _ (pZ h)
  rw [show (J (J (Z z) - 1) - 1 - 1) * (J (Z z) - 1) = -1/2 - (J (Z z) - 1) - (J (Z z) - 1) by linear_combination jmul _ h₁]
  simp only [sub_mul,e]
  unfold Z
  ring

lemma jZ (z : ℂ) (h : 0 < z.im) :
    Z (J z) = J (J (J (Z z) - 1) - 1 - 1) - 1 := by
  have h₁ : 0 < (J (Z z) - 1).im := by simpa using jp (pZ h)
  have h₂ : 0 < (J (J (Z z) - 1) - 1 - 1).im := by simpa using jp h₁
  have he : J (J (J (Z z) - 1) - 1 - 1) = -((J (Z z) - 1) * Z z)/z := by
    rw [show J (J (J (Z z) - 1) - 1 - 1) = -1 / (2*(J (J (Z z) - 1) - 1 - 1)) by rfl]
    apply (div_eq_div_iff (by have := nz h₂; simp [this]) (nz h)).mpr
    linear_combination 2 * pathZ z h
  rw [he,show (J (Z z) - 1) * Z z = -1/2 - Z z by linear_combination jmul _ (pZ h)]
  unfold Z J
  field_simp [nz h]
  ring

lemma fjZ (z : ℂ) (h : 0 < z.im) : f (Z (J z)) = -I * f (J (Z z)) := by
  have h₁ : 0 < (J (Z z) - 1).im := by simpa using jp (pZ h)
  have h₂ : 0 < (J (J (Z z) - 1) - 1 - 1).im := by simpa using jp h₁
  obtain ⟨c,hc,hf⟩ := fj
  rw [jZ z h,fm _ (jp h₂),hf _ h₂,bm,bm,← mul_assoc (E 3),em,
      mul_left_comm c,← hf _ (jp h₁),jj h₁,fm _ (jp (pZ h))]
  have he : E (3+3) * (-I) = 1 := by
    rw [← e6,mul_neg,em]
    norm_num [e12]
  apply (div_eq_iff (mul_ne_zero (en _) (div_ne_zero (en _) (nf (jp (pZ h)))))).mpr
  rw [show (-I) * f (J (Z z)) * (E (3+3) * (E 1 / f (J (Z z)))) =
     (E (3+3) * (-I)) * E 1 by field_simp [nf (jp (pZ h))]]
  rw [he,one_mul]

lemma FjZ (z : ℂ) (h : 0 < z.im) : F (Z (J z)) = -4*I*z*G (Z z) := by
  have h₁ : 0 < (J (Z z) - 1).im := by simpa using jp (pZ h)
  have h₂ : 0 < (J (J (Z z) - 1) - 1 - 1).im := by simpa using jp h₁
  rw [jZ z h,Fm,Fj _ h₂,Gm,Gm,Gj _ h₁,Fm,Fj _ (pZ h)]
  have he := pathZ z h
  generalize (J (J (Z z) - 1) - 1 - 1) = v at he ⊢
  generalize (J (Z z) - 1) = u at he ⊢
  have ei : Complex.I^5 = Complex.I := by rw [show (5:ℕ)=2*2+1 by decide,pow_succ,pow_mul,I_sq]; norm_num
  linear_combination -8*I*G (Z z)*he - 8*v*u*Z z*G (Z z)*ei

-- A and B are the two algebraic equations to prove. Their first arguments
-- are rotations of g or of 16/g. Their second arguments use the four points above.
def A (k u : ℂ) := (u-u⁻¹)^2*k + 16*(u+u⁻¹+1)
def B (k y : ℂ) := y - 3/y + 2 - 16/k
lemma ai (k u : ℂ) : A k u⁻¹ = A k u := by unfold A; rw [inv_inv]; ring
lemma rot : zeta3*zeta3^2 = 1 := by linear_combination w3
lemma rot' : zeta3^2*zeta3^2 = zeta3 := by linear_combination zeta3*w3
lemma ph : E (-3)^2 = -I := by
  have he : E (-3)^2 * I = 1 := by rw [ep,← e6,em]; norm_num [e0]
  apply mul_right_cancel₀ I_ne_zero
  rw [he,neg_mul,I_mul_I,neg_neg]

-- Each row is a member of the orbit. At and Aj give the row after applying T and J.
def Av (n : Fin 12) (z : ℂ) : ℂ := match n.val with
  | 0 => A (zeta3^2 * (g z)) (f (X z) / f (Y z))
  | 1 => A (zeta3 * (g z)) (f (X z) / f (Z z))
  | 2 => A (zeta3^2 * (16/g z)) (I * b (Y z) / b (W z))
  | 3 => A ((g z)) (f (Y z) / f (Z z))
  | 4 => A (zeta3 * (16/g z)) (-I * b (Z z) / b (W z))
  | 5 => A ((16/g z)) (-b (X z) / b (W z))
  | 6 => A ((16/g z)) (-b (Y z) / b (Z z))
  | 7 => A ((g z)) (-f (X z) / f (W z))
  | 8 => A (zeta3 * (16/g z)) (I * b (X z) / b (Y z))
  | 9 => A (zeta3^2 * (g z)) (-f (Z z) / f (W z))
  | 10 => A (zeta3^2 * (16/g z)) (-I * b (X z) / b (Z z))
  | _ => A (zeta3 * (g z)) (-f (Y z) / f (W z))
def At (n : Fin 12)  : Fin 12 := match n.val with
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 0
  | 4 => 2
  | 5 => 4
  | 6 => 8
  | 7 => 9
  | 8 => 10
  | 9 => 11
  | 10 => 6
  | _ => 7
def Aj (n : Fin 12)  : Fin 12 := match n.val with
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 6
  | 4 => 1
  | 5 => 7
  | 6 => 3
  | 7 => 5
  | 8 => 11
  | 9 => 10
  | 10 => 9
  | _ => 8

def Bv (n : Fin 12) (z : ℂ) : ℂ := match n.val with
  | 0 => B ((g z)) (F z ^ 2 / (F (X z) * F (W z)))
  | 1 => B (zeta3^2 * (g z)) (F z ^ 2 / (F (Z z) * F (W z)))
  | 2 => B ((16/g z)) (G z ^ 2 / (G (X z) * G (W z)))
  | 3 => B (zeta3 * (g z)) (F z ^ 2 / (F (Y z) * F (W z)))
  | 4 => B (zeta3^2 * (16/g z)) (3 * G z ^ 2 / (G (X z) * G (Z z)))
  | 5 => B (zeta3 * (16/g z)) (-G z ^ 2 / (G (Z z) * G (W z)))
  | 6 => B (zeta3 * (16/g z)) (3 * G z ^ 2 / (G (X z) * G (Y z)))
  | 7 => B ((16/g z)) (-3 * G z ^ 2 / (G (Y z) * G (Z z)))
  | 8 => B (zeta3^2 * (16/g z)) (-G z ^ 2 / (G (Y z) * G (W z)))
  | 9 => B (zeta3 * (g z)) (-3 * F z ^ 2 / (F (X z) * F (Z z)))
  | 10 => B ((g z)) (-3 * F z ^ 2 / (F (Y z) * F (Z z)))
  | _ => B (zeta3^2 * (g z)) (-3 * F z ^ 2 / (F (X z) * F (Y z)))
def Bt (n : Fin 12)  : Fin 12 := match n.val with
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 0
  | 4 => 7
  | 5 => 8
  | 6 => 4
  | 7 => 6
  | 8 => 2
  | 9 => 10
  | 10 => 11
  | _ => 9
def Bj (n : Fin 12)  : Fin 12 := match n.val with
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 6
  | 4 => 1
  | 5 => 9
  | 6 => 3
  | 7 => 10
  | 8 => 11
  | 9 => 5
  | 10 => 7
  | _ => 8

lemma gt' (z : ℂ) : 16 / g (z+1) = zeta3*(16/g z) := by
  rw [gt, div_mul_eq_div_div, show (16:ℂ)/zeta3^2 = zeta3*16 by
    apply (div_eq_iff (pow_ne_zero 2 wn)).mpr
    linear_combination -16 * w3]
  ring

lemma btZ (z : ℂ) : b (Z (z+1)) = I * E (-3) * b (Y z) := by
  rw [tZ,bm,← e6,em]
  norm_num

lemma btW (z : ℂ) : b (W (z+1)) = -I * E (-3) * b (W z) := by
  rw [tW,bt,bt,bt,← mul_assoc (E (-3)),← sq,ph,mul_assoc]

lemma ftW (z : ℂ) (h : 0 < z.im) : f (W (z+1)) = E 1 / f (W z) := by
  rw [tW,ft _ (by simpa using pW h),ft _ (by simpa using pW h),ft _ (pW h)]
  field_simp [en,nf (pW h)]

lemma tK (z : ℂ) : zeta3^2 * g (z+1) = zeta3*g z ∧ zeta3 * g (z+1) = g z ∧
    zeta3^2 * (16 / g (z+1)) = 16/g z ∧ zeta3 * (16/g (z+1)) = zeta3^2 * (16/g z) := by
  rw [gt',gt,← mul_assoc,rot',← mul_assoc zeta3,rot,one_mul,
    ← mul_assoc (zeta3^2),← pow_succ,w3,one_mul,← mul_assoc zeta3,← sq]
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma At0 (z : ℂ) (h : 0 < z.im) : Av 0 (z+1) = Av 1 z := by
  change A (zeta3^2 * (g (z+1))) (f (X (z+1)) / f (Y (z+1))) = A (zeta3 * (g z)) (f (X z) / f (Z z))
  simp only [(tK z).1,tX,tY,ft _ (pZ h),ft _ (pX h)]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma At1 (z : ℂ) (h : 0 < z.im) : Av 1 (z+1) = Av 3 z := by
  change A (zeta3 * (g (z+1))) (f (X (z+1)) / f (Z (z+1))) = A ((g z)) (f (Y z) / f (Z z))
  simp only [(tK z).2.1,tX,tZ,ft _ (pZ h),fm _ (pY h)]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma At2 (z : ℂ) (h : 0 < z.im) : Av 2 (z+1) = Av 5 z := by
  change A (zeta3^2 * (16/g (z+1))) (I * b (Y (z+1)) / b (W (z+1))) = A ((16/g z)) (-b (X z) / b (W z))
  simp only [(tK z).2.2.1,btW z,tY,bt]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma At3 (z : ℂ) (h : 0 < z.im) : Av 3 (z+1) = Av 0 z := by
  change A ((g (z+1))) (f (Y (z+1)) / f (Z (z+1))) = A (zeta3^2 * (g z)) (f (X z) / f (Y z))
  simp only [gt z,tY,tZ,ft _ (pX h),fm _ (pY h)]
  conv_rhs => rw [← ai]
  all_goals congr 1
  all_goals try rw [inv_div]
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma At4 (z : ℂ) (h : 0 < z.im) : Av 4 (z+1) = Av 2 z := by
  change A (zeta3 * (16/g (z+1))) (-I * b (Z (z+1)) / b (W (z+1))) = A (zeta3^2 * (16/g z)) (I * b (Y z) / b (W z))
  simp only [(tK z).2.2.2,btZ z,btW z]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma At5 (z : ℂ) (h : 0 < z.im) : Av 5 (z+1) = Av 4 z := by
  change A ((16/g (z+1))) (-b (X (z+1)) / b (W (z+1))) = A (zeta3 * (16/g z)) (-I * b (Z z) / b (W z))
  simp only [gt' z,btW z,tX,bt]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]
  all_goals try ring_nf
  all_goals try simp [I_sq]

lemma At6 (z : ℂ) (h : 0 < z.im) : Av 6 (z+1) = Av 8 z := by
  change A ((16/g (z+1))) (-b (Y (z+1)) / b (Z (z+1))) = A (zeta3 * (16/g z)) (I * b (X z) / b (Y z))
  simp only [gt' z,btZ z,tY,bt]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]
  all_goals try ring_nf
  all_goals try simp [I_sq]

lemma At7 (z : ℂ) (h : 0 < z.im) : Av 7 (z+1) = Av 9 z := by
  change A ((g (z+1))) (-f (X (z+1)) / f (W (z+1))) = A (zeta3^2 * (g z)) (-f (Z z) / f (W z))
  simp only [gt z,ftW z h,tX,ft _ (pZ h)]
  conv_rhs => rw [← ai]
  all_goals congr 1
  all_goals try rw [inv_div]
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma At8 (z : ℂ) (h : 0 < z.im) : Av 8 (z+1) = Av 10 z := by
  change A (zeta3 * (16/g (z+1))) (I * b (X (z+1)) / b (Y (z+1))) = A (zeta3^2 * (16/g z)) (-I * b (X z) / b (Z z))
  simp only [(tK z).2.2.2,tX,tY,bt]
  conv_rhs => rw [← ai]
  all_goals congr 1
  all_goals try rw [inv_div]
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]
  all_goals try ring_nf
  all_goals try simp [I_sq]

lemma At9 (z : ℂ) (h : 0 < z.im) : Av 9 (z+1) = Av 11 z := by
  change A (zeta3^2 * (g (z+1))) (-f (Z (z+1)) / f (W (z+1))) = A (zeta3 * (g z)) (-f (Y z) / f (W z))
  simp only [(tK z).1,ftW z h,tZ,fm _ (pY h)]
  conv_rhs => rw [← ai]
  all_goals congr 1
  all_goals try rw [inv_div]
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma At10 (z : ℂ) (h : 0 < z.im) : Av 10 (z+1) = Av 6 z := by
  change A (zeta3^2 * (16/g (z+1))) (-I * b (X (z+1)) / b (Z (z+1))) = A ((16/g z)) (-b (Y z) / b (Z z))
  simp only [(tK z).2.2.1,btZ z,tX,bt]
  conv_rhs => rw [← ai]
  all_goals congr 1
  all_goals try rw [inv_div]
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma At11 (z : ℂ) (h : 0 < z.im) : Av 11 (z+1) = Av 7 z := by
  change A (zeta3 * (g (z+1))) (-f (Y (z+1)) / f (W (z+1))) = A ((g z)) (-f (X z) / f (W z))
  simp only [(tK z).2.1,ftW z h,tY,ft _ (pX h)]
  conv_rhs => rw [← ai]
  all_goals congr 1
  all_goals try rw [inv_div]
  all_goals try field_simp [en,I_ne_zero,nf (pX h),nf (pY h),nf (pZ h),nf (pW h),nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma Atr (i) (z : ℂ) (h : z ∈ U) : Av i (z+1) = Av (At i) z := by
  fin_cases i
  · exact At0 z h
  · exact At1 z h
  · exact At2 z h
  · exact At3 z h
  · exact At4 z h
  · exact At5 z h
  · exact At6 z h
  · exact At7 z h
  · exact At8 z h
  · exact At9 z h
  · exact At10 z h
  · exact At11 z h

lemma Bt0 (z : ℂ) (_h : 0 < z.im) : Bv 0 (z+1) = Bv 1 z := by
  change B ((g (z+1))) (F (z+1) ^ 2 / (F (X (z+1)) * F (W (z+1)))) = B (zeta3^2 * (g z)) (F z ^ 2 / (F (Z z) * F (W z)))
  simp only [gt z,tX,tW,Ft]

lemma Bt1 (z : ℂ) (_h : 0 < z.im) : Bv 1 (z+1) = Bv 3 z := by
  change B (zeta3^2 * (g (z+1))) (F (z+1) ^ 2 / (F (Z (z+1)) * F (W (z+1)))) = B (zeta3 * (g z)) (F z ^ 2 / (F (Y z) * F (W z)))
  simp only [(tK z).1,tZ,tW,Ft,Fm]

lemma Bt2 (z : ℂ) (_h : 0 < z.im) : Bv 2 (z+1) = Bv 5 z := by
  change B ((16/g (z+1))) (G (z+1) ^ 2 / (G (X (z+1)) * G (W (z+1)))) = B (zeta3 * (16/g z)) (-G z ^ 2 / (G (Z z) * G (W z)))
  simp only [gt' z,tX,tW,Gt]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero]
  all_goals try ring_nf
  all_goals try simp [I_sq]

lemma Bt3 (z : ℂ) (_h : 0 < z.im) : Bv 3 (z+1) = Bv 0 z := by
  change B (zeta3 * (g (z+1))) (F (z+1) ^ 2 / (F (Y (z+1)) * F (W (z+1)))) = B ((g z)) (F z ^ 2 / (F (X z) * F (W z)))
  simp only [(tK z).2.1,tY,tW,Ft]

lemma Bt4 (z : ℂ) (_h : 0 < z.im) : Bv 4 (z+1) = Bv 7 z := by
  change B (zeta3^2 * (16/g (z+1))) (3 * G (z+1) ^ 2 / (G (X (z+1)) * G (Z (z+1)))) = B ((16/g z)) (-3 * G z ^ 2 / (G (Y z) * G (Z z)))
  simp only [(tK z).2.2.1,tX,tZ,Gt,Gm]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero]

lemma Bt5 (z : ℂ) (_h : 0 < z.im) : Bv 5 (z+1) = Bv 8 z := by
  change B (zeta3 * (16/g (z+1))) (-G (z+1) ^ 2 / (G (Z (z+1)) * G (W (z+1)))) = B (zeta3^2 * (16/g z)) (-G z ^ 2 / (G (Y z) * G (W z)))
  simp only [(tK z).2.2.2,tZ,tW,Gt,Gm]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero]
  all_goals try ring_nf
  all_goals try simp [I_sq]

lemma Bt6 (z : ℂ) (_h : 0 < z.im) : Bv 6 (z+1) = Bv 4 z := by
  change B (zeta3 * (16/g (z+1))) (3 * G (z+1) ^ 2 / (G (X (z+1)) * G (Y (z+1)))) = B (zeta3^2 * (16/g z)) (3 * G z ^ 2 / (G (X z) * G (Z z)))
  simp only [(tK z).2.2.2,tX,tY,Gt]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero]

lemma Bt7 (z : ℂ) (_h : 0 < z.im) : Bv 7 (z+1) = Bv 6 z := by
  change B ((16/g (z+1))) (-3 * G (z+1) ^ 2 / (G (Y (z+1)) * G (Z (z+1)))) = B (zeta3 * (16/g z)) (3 * G z ^ 2 / (G (X z) * G (Y z)))
  simp only [gt' z,tY,tZ,Gt,Gm]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero]

lemma Bt8 (z : ℂ) (_h : 0 < z.im) : Bv 8 (z+1) = Bv 2 z := by
  change B (zeta3^2 * (16/g (z+1))) (-G (z+1) ^ 2 / (G (Y (z+1)) * G (W (z+1)))) = B ((16/g z)) (G z ^ 2 / (G (X z) * G (W z)))
  simp only [(tK z).2.2.1,tY,tW,Gt]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero]
  all_goals try ring_nf
  all_goals try simp [I_sq]

lemma Bt9 (z : ℂ) (_h : 0 < z.im) : Bv 9 (z+1) = Bv 10 z := by
  change B (zeta3 * (g (z+1))) (-3 * F (z+1) ^ 2 / (F (X (z+1)) * F (Z (z+1)))) = B ((g z)) (-3 * F z ^ 2 / (F (Y z) * F (Z z)))
  simp only [(tK z).2.1,tX,tZ,Ft,Fm]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero]

lemma Bt10 (z : ℂ) (_h : 0 < z.im) : Bv 10 (z+1) = Bv 11 z := by
  change B ((g (z+1))) (-3 * F (z+1) ^ 2 / (F (Y (z+1)) * F (Z (z+1)))) = B (zeta3^2 * (g z)) (-3 * F z ^ 2 / (F (X z) * F (Y z)))
  simp only [gt z,tY,tZ,Ft,Fm]

lemma Bt11 (z : ℂ) (_h : 0 < z.im) : Bv 11 (z+1) = Bv 9 z := by
  change B (zeta3^2 * (g (z+1))) (-3 * F (z+1) ^ 2 / (F (X (z+1)) * F (Y (z+1)))) = B (zeta3 * (g z)) (-3 * F z ^ 2 / (F (X z) * F (Z z)))
  simp only [(tK z).1,tX,tY,Ft]
  all_goals congr 1
  all_goals try field_simp [en,I_ne_zero]

lemma Btr (i) (z : ℂ) (h : z ∈ U) : Bv i (z+1) = Bv (Bt i) z := by
  fin_cases i
  · exact Bt0 z h
  · exact Bt1 z h
  · exact Bt2 z h
  · exact Bt3 z h
  · exact Bt4 z h
  · exact Bt5 z h
  · exact Bt6 z h
  · exact Bt7 z h
  · exact Bt8 z h
  · exact Bt9 z h
  · exact Bt10 z h
  · exact Bt11 z h

lemma Aj0 (z : ℂ) (h : 0 < z.im) : Av 0 (J z) = Av 2 z := by
  change A (zeta3^2 * (g (J z))) (f (X (J z)) / f (Y (J z))) = A (zeta3^2 * (16/g z)) (I * b (Y z) / b (W z))
  obtain ⟨c,hc,hf⟩ := fj
  simp only [gj z h,jX,fjY z h,hf _ (pY h),hf _ (pW h)]
  conv_rhs => rw [← ai,inv_div]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,hc,nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma Aj1 (z : ℂ) (h : 0 < z.im) : Av 1 (J z) = Av 4 z := by
  change A (zeta3 * (g (J z))) (f (X (J z)) / f (Z (J z))) = A (zeta3 * (16/g z)) (-I * b (Z z) / b (W z))
  obtain ⟨c,hc,hf⟩ := fj
  simp only [gj z h,jX,fjZ z h,hf _ (pZ h),hf _ (pW h)]
  conv_rhs => rw [← ai,inv_div]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,hc,nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma Aj3 (z : ℂ) (h : 0 < z.im) : Av 3 (J z) = Av 6 z := by
  change A ((g (J z))) (f (Y (J z)) / f (Z (J z))) = A ((16/g z)) (-b (Y z) / b (Z z))
  obtain ⟨c,hc,hf⟩ := fj
  simp only [gj z h,fjY z h,fjZ z h,hf _ (pY h),hf _ (pZ h)]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,hc,nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma Aj7 (z : ℂ) (h : 0 < z.im) : Av 7 (J z) = Av 5 z := by
  change A ((g (J z))) (-f (X (J z)) / f (W (J z))) = A ((16/g z)) (-b (X z) / b (W z))
  obtain ⟨c,hc,hf⟩ := fj
  simp only [gj z h,jX,jW,hf _ (pX h),hf _ (pW h)]
  conv_rhs => rw [← ai,inv_div]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,hc,nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]

lemma Aj9 (z : ℂ) (h : 0 < z.im) : Av 9 (J z) = Av 10 z := by
  change A (zeta3^2 * (g (J z))) (-f (Z (J z)) / f (W (J z))) = A (zeta3^2 * (16/g z)) (-I * b (X z) / b (Z z))
  obtain ⟨c,hc,hf⟩ := fj
  simp only [gj z h,jW,fjZ z h,hf _ (pX h),hf _ (pZ h)]
  conv_rhs => rw [← ai,inv_div]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,hc,nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]
  all_goals try ring_nf
  all_goals try simp [I_sq]

lemma Aj11 (z : ℂ) (h : 0 < z.im) : Av 11 (J z) = Av 8 z := by
  change A (zeta3 * (g (J z))) (-f (Y (J z)) / f (W (J z))) = A (zeta3 * (16/g z)) (I * b (X z) / b (Y z))
  obtain ⟨c,hc,hf⟩ := fj
  simp only [gj z h,jW,fjY z h,hf _ (pX h),hf _ (pY h)]
  conv_rhs => rw [← ai,inv_div]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,hc,nb (pX h),nb (pY h),nb (pZ h),nb (pW h)]
  all_goals try ring_nf
  all_goals try simp [I_sq]

lemma Ajr (i) (z : ℂ) (h : z ∈ U) : Av i (J z) = Av (Aj i) z := by
  fin_cases i
  · exact Aj0 z h
  · exact Aj1 z h
  · exact (show Av 2 (J z) = Av 0 z by simpa only [jj h] using (Aj0 (J z) (jp h)).symm)
  · exact Aj3 z h
  · exact (show Av 4 (J z) = Av 1 z by simpa only [jj h] using (Aj1 (J z) (jp h)).symm)
  · exact (show Av 5 (J z) = Av 7 z by simpa only [jj h] using (Aj7 (J z) (jp h)).symm)
  · exact (show Av 6 (J z) = Av 3 z by simpa only [jj h] using (Aj3 (J z) (jp h)).symm)
  · exact Aj7 z h
  · exact (show Av 8 (J z) = Av 11 z by simpa only [jj h] using (Aj11 (J z) (jp h)).symm)
  · exact Aj9 z h
  · exact (show Av 10 (J z) = Av 9 z by simpa only [jj h] using (Aj9 (J z) (jp h)).symm)
  · exact Aj11 z h

lemma Bj0 (z : ℂ) (h : 0 < z.im) : Bv 0 (J z) = Bv 2 z := by
  change B ((g (J z))) (F (J z) ^ 2 / (F (X (J z)) * F (W (J z)))) = B ((16/g z)) (G z ^ 2 / (G (X z) * G (W z)))
  simp only [gj z h,jX,jW,Fj z h,Fj _ (pX h),Fj _ (pW h)]
  all_goals try simp only [X,W]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,nz h]

lemma Bj1 (z : ℂ) (h : 0 < z.im) : Bv 1 (J z) = Bv 4 z := by
  change B (zeta3^2 * (g (J z))) (F (J z) ^ 2 / (F (Z (J z)) * F (W (J z)))) = B (zeta3^2 * (16/g z)) (3 * G z ^ 2 / (G (X z) * G (Z z)))
  simp only [gj z h,jW,FjZ z h,Fj z h,Fj _ (pX h)]
  all_goals try simp only [X]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,nz h]

lemma Bj3 (z : ℂ) (h : 0 < z.im) : Bv 3 (J z) = Bv 6 z := by
  change B (zeta3 * (g (J z))) (F (J z) ^ 2 / (F (Y (J z)) * F (W (J z)))) = B (zeta3 * (16/g z)) (3 * G z ^ 2 / (G (X z) * G (Y z)))
  simp only [gj z h,jW,FjY z h,Fj z h,Fj _ (pX h)]
  all_goals try simp only [X]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,nz h]

lemma Bj9 (z : ℂ) (h : 0 < z.im) : Bv 9 (J z) = Bv 5 z := by
  change B (zeta3 * (g (J z))) (-3 * F (J z) ^ 2 / (F (X (J z)) * F (Z (J z)))) = B (zeta3 * (16/g z)) (-G z ^ 2 / (G (Z z) * G (W z)))
  simp only [gj z h,jX,FjZ z h,Fj z h,Fj _ (pW h)]
  all_goals try simp only [W]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,nz h]

lemma Bj10 (z : ℂ) (h : 0 < z.im) : Bv 10 (J z) = Bv 7 z := by
  change B ((g (J z))) (-3 * F (J z) ^ 2 / (F (Y (J z)) * F (Z (J z)))) = B ((16/g z)) (-3 * G z ^ 2 / (G (Y z) * G (Z z)))
  simp only [gj z h,FjY z h,FjZ z h,Fj z h]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,nz h]

lemma Bj11 (z : ℂ) (h : 0 < z.im) : Bv 11 (J z) = Bv 8 z := by
  change B (zeta3^2 * (g (J z))) (-3 * F (J z) ^ 2 / (F (X (J z)) * F (Y (J z)))) = B (zeta3^2 * (16/g z)) (-G z ^ 2 / (G (Y z) * G (W z)))
  simp only [gj z h,jX,FjY z h,Fj z h,Fj _ (pW h)]
  all_goals try simp only [W]
  all_goals congr 1
  all_goals try field_simp [I_ne_zero,nz h]

lemma Bjr (i) (z : ℂ) (h : z ∈ U) : Bv i (J z) = Bv (Bj i) z := by
  fin_cases i
  · exact Bj0 z h
  · exact Bj1 z h
  · exact (show Bv 2 (J z) = Bv 0 z by simpa only [jj h] using (Bj0 (J z) (jp h)).symm)
  · exact Bj3 z h
  · exact (show Bv 4 (J z) = Bv 1 z by simpa only [jj h] using (Bj1 (J z) (jp h)).symm)
  · exact (show Bv 5 (J z) = Bv 9 z by simpa only [jj h] using (Bj9 (J z) (jp h)).symm)
  · exact (show Bv 6 (J z) = Bv 3 z by simpa only [jj h] using (Bj3 (J z) (jp h)).symm)
  · exact (show Bv 7 (J z) = Bv 10 z by simpa only [jj h] using (Bj10 (J z) (jp h)).symm)
  · exact (show Bv 8 (J z) = Bv 11 z by simpa only [jj h] using (Bj11 (J z) (jp h)).symm)
  · exact Bj9 z h
  · exact Bj10 z h
  · exact Bj11 z h

lemma dA {k u : ℂ → ℂ} {z : ℂ} (dk : DifferentiableAt ℂ k z)
    (du : DifferentiableAt ℂ u z) (nu : u z ≠ 0) :
    DifferentiableAt ℂ (fun w => A (k w) (u w)) z := by
  unfold A
  fun_prop (disch := assumption)

lemma dB {k u : ℂ → ℂ} {z : ℂ} (dk : DifferentiableAt ℂ k z)
    (du : DifferentiableAt ℂ u z) (nu : u z ≠ 0) (nk : k z ≠ 0) :
    DifferentiableAt ℂ (fun w => B (k w) (u w)) z := by
  unfold B
  fun_prop (disch := assumption)

lemma dmove {r s P : ℂ → ℂ} (hr : DifferentiableOn ℂ r U)
    (hp : DifferentiableOn ℂ P U) (hu : MapsTo P U U)
    (e : ∀ z ∈ U, r (P z) = s z) : DifferentiableOn ℂ s U :=
  (hr.comp hp hu).congr fun z hz => (e z hz).symm

lemma allDiff (r : Fin 12 → ℂ → ℂ) (t j : Fin 12 → Fin 12)
    (tr : ∀ i z, z ∈ U → r i (z+1) = r (t i) z)
    (jr : ∀ i z, z ∈ U → r i (J z) = r (j i) z)
    (reach : ∀ i, ∃ n : Fin 3, ∃ m : Fin 3, ∃ l : Fin 3,
        i = (t^[n.val]) (j ((t^[m.val]) (j ((t^[l.val]) 0)))) ∨
        i = (t^[n.val]) (j ((t^[m.val]) 0)))
    (d : DifferentiableOn ℂ (r 0) U) (i) : DifferentiableOn ℂ (r i) U := by
  have ht (a) (da : DifferentiableOn ℂ (r a) U) (n : ℕ) :
      DifferentiableOn ℂ (r ((t^[n]) a)) U := by
    induction n with
    | zero => exact da
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact dmove (P:=fun z => z+1) ih (by fun_prop) (by intro z hz; simpa [U] using hz)
        (tr _)
  have hj (a) (da : DifferentiableOn ℂ (r a) U) : DifferentiableOn ℂ (r (j a)) U := by
    apply dmove da _ (fun z hz => jp hz) (jr a)
    unfold J
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) (fun z hz => mul_ne_zero (by norm_num) (nz hz))
  obtain ⟨n,m,l,h|h⟩ := reach i
  · rw [h]; exact ht _ (hj _ (ht _ (hj _ (ht _ d _)) _)) _
  · rw [h]; exact ht _ (hj _ (ht _ d _)) _

lemma dAv : ∀ i, DifferentiableOn ℂ (Av i) U := by
  apply allDiff Av At Aj Atr Ajr
  · intro i
    fin_cases i
    · exact ⟨2,2,0,Or.inl rfl⟩
    · exact ⟨2,0,2,Or.inl rfl⟩
    · exact ⟨1,1,0,Or.inr rfl⟩
    · exact ⟨2,1,1,Or.inl rfl⟩
    · exact ⟨2,0,0,Or.inr rfl⟩
    · exact ⟨2,1,0,Or.inr rfl⟩
    · exact ⟨0,2,0,Or.inr rfl⟩
    · exact ⟨2,2,2,Or.inl rfl⟩
    · exact ⟨1,2,0,Or.inr rfl⟩
    · exact ⟨2,1,2,Or.inl rfl⟩
    · exact ⟨2,2,0,Or.inr rfl⟩
    · exact ⟨2,2,1,Or.inl rfl⟩
  intro w hw
  have h : 0 < w.im := hw
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun z => A (zeta3^2 * (g z)) (f (X z) / f (Y z))) w
  apply dA (differentiableAt_const _ |>.mul (dg h))
  · exact ((df (pX h)).comp w (show DifferentiableAt ℂ X w by unfold X; fun_prop)).div
      ((df (pY h)).comp w (show DifferentiableAt ℂ Y w by unfold Y; fun_prop)) (nf (pY h))
  · exact div_ne_zero (nf (pX h)) (nf (pY h))

lemma dBv : ∀ i, DifferentiableOn ℂ (Bv i) U := by
  apply allDiff Bv Bt Bj Btr Bjr
  · intro i
    fin_cases i
    · exact ⟨2,1,2,Or.inl rfl⟩
    · exact ⟨2,2,1,Or.inl rfl⟩
    · exact ⟨0,0,0,Or.inr rfl⟩
    · exact ⟨2,0,0,Or.inl rfl⟩
    · exact ⟨1,2,0,Or.inr rfl⟩
    · exact ⟨1,0,0,Or.inr rfl⟩
    · exact ⟨2,1,0,Or.inr rfl⟩
    · exact ⟨2,2,0,Or.inr rfl⟩
    · exact ⟨2,0,0,Or.inr rfl⟩
    · exact ⟨2,2,2,Or.inl rfl⟩
    · exact ⟨2,2,0,Or.inl rfl⟩
    · exact ⟨2,1,0,Or.inl rfl⟩
  intro w hw
  have h : 0 < w.im := hw
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun z => B ((g z)) (F z ^ 2 / (F (X z) * F (W z)))) w
  apply dB (dg h)
  · exact ((dF h).pow 2).div (((dF (pX h)).comp w (show DifferentiableAt ℂ X w by unfold X; fun_prop)).mul
      ((dF (pW h)).comp w (show DifferentiableAt ℂ W w by unfold W; fun_prop)))
      (mul_ne_zero (nF (pX h)) (nF (pW h)))
  · exact div_ne_zero (pow_ne_zero 2 (nF h)) (mul_ne_zero (nF (pX h)) (nF (pW h)))
  · exact ng h

-- Differentiate the Euler product at zero by locally uniform convergence.
def P (q : ℂ) := ∏' (n : ℕ), (1 - q ^ (n+1))
lemma p0 : P 0 = 1 := by simp [P]
lemma dp : HasDerivAt P (-1) 0 := by
  have hu : (0:ℂ) ∈ Metric.ball (0:ℂ) 1 := by simp
  let r (i : ℕ) (x : ℂ) := 1 - x^(i+1)
  have hl : TendstoLocallyUniformlyOn (fun s : Finset ℕ => fun x => ∏ i ∈ s, r i x)
      P atTop (Metric.ball 0 1) := by
    unfold P r
    exact multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have ht := (hl.deriv (.of_forall fun s => by unfold r; fun_prop) Metric.isOpen_ball).tendsto_at hu
  have h : deriv P 0 = -1 := by
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({0} : Finset ℕ)] with s hs
    simp only [Function.comp_apply]
    rw [deriv_fun_finsetProd (f:=r) (by intro i _; unfold r; fun_prop)]
    rw [Finset.sum_eq_single_of_mem 0 (show 0 ∈ s from hs (by simp))]
    · simp [r]
    · intro i _ hi
      have h0 : deriv (r i) 0 = 0 := by
        simp [r,zero_pow hi]
      simp [h0]
  rw [← h]
  unfold P
  exact (differentiableOn_tprod_one_sub_pow.differentiableAt (Metric.isOpen_ball.mem_nhds hu)).hasDerivAt

-- Record the linear coefficient of a function with constant term one.
structure Jet (r : ℂ → ℂ) (d : ℂ) : Prop where
  one : r 0 = 1
  dif : HasDerivAt r d 0

variable {r s : ℂ → ℂ} {a d : ℂ}
lemma Jet.ch (hr : Jet r a) (e : a = d) : Jet r d := e ▸ hr
lemma Jet.prod (hr : Jet r a) (hs : Jet s d) : Jet (fun x => r x * s x) (a+d) := by
  exact ⟨by simp [hr.one,hs.one],by simpa [hr.one,hs.one] using! hr.dif.mul hs.dif⟩
lemma Jet.quo (hr : Jet r a) (hs : Jet s d) : Jet (fun x => r x / s x) (a-d) := by
  exact ⟨by simp [hr.one,hs.one],by
    simpa [hr.one,hs.one] using! hr.dif.div hs.dif (by simp [hs.one])⟩
lemma Jet.power (hr : Jet r a) (n : ℕ) : Jet (fun x => r x ^ n) (n*a) := by
  exact ⟨by simp [hr.one],by simpa [hr.one] using! hr.dif.pow n⟩
lemma Jet.substPow (hr : Jet r a) {n : ℕ} (hn : 1 < n) : Jet (fun x => r (x^n)) 0 := by
  have hd : HasDerivAt (fun x : ℂ => x^n) (0:ℂ) 0 := by
    simpa [zero_pow (show n-1 ≠ 0 by omega)] using! (hasDerivAt_id' (0:ℂ)).pow n
  have he : (0:ℂ)^n = 0 := zero_pow (by omega)
  exact ⟨by simp [he,hr.one],by
    have hr' : HasDerivAt r a ((0:ℂ)^n) := by rw [he]; exact hr.dif
    simpa [Function.comp_def] using! hr'.comp (h := fun x : ℂ => x^n) 0 hd⟩
lemma Jet.scale (hr : Jet r a) (c : ℂ) : Jet (fun x => r (c*x)) (a*c) := by
  have hr' : HasDerivAt r a (c*0) := by simpa using! hr.dif
  exact ⟨by simp [hr.one],by simpa [Function.comp_def] using! hr'.comp (h := fun x : ℂ => c*x) 0 ((hasDerivAt_id' (0:ℂ)).const_mul c)⟩

abbrev Star := 𝓝[≠] (0:ℂ)
lemma Jet.lim (hr : Jet r a) : Tendsto r Star (𝓝 1) := by
  simpa only [hr.one] using! (hr.dif.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ)))
lemma Jet.ne (hr : Jet r a) : ∀ᶠ x in Star, r x ≠ 0 :=
  hr.lim.eventually (eventually_ne_nhds one_ne_zero)
lemma Jet.diff (hr : Jet r a) (hs : Jet s d) :
    Tendsto (fun x => (r x - s x)/x) Star (𝓝 (a-d)) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp (hr.dif.sub hs.dif)
  apply ht.congr'
  filter_upwards with x
  simp [slope_def_field,hr.one,hs.one]

lemma jp0 : Jet P (-1) := ⟨p0,dp⟩
lemma j1 : Jet (fun _ => 1) 0 := ⟨rfl,hasDerivAt_const _ _⟩
lemma starId : Tendsto (fun x => x) Star (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
lemma starNe : ∀ᶠ x in Star, x ≠ 0 := self_mem_nhdsWithin

def D (x : ℂ) := P (-x) / P x
def L (x : ℂ) := P (-x) / P (x^4)
def M (x : ℂ) := P x ^ 4 / P (x^2) ^ 2
def N (x : ℂ) := P (x^2) ^ 4 / P x ^ 2
def H (x : ℂ) := (P (x^3) / P (x^6))^8

lemma jneg : Jet (fun x => P (-x)) 1 := by simpa using! jp0.scale (-1)
lemma jD : Jet D 2 := (jneg.quo jp0).ch (by norm_num)
lemma jL : Jet L 1 := (jneg.quo (jp0.substPow (n:=4) (by decide))).ch (by norm_num)
lemma jM : Jet M (-4) :=
  ((jp0.power 4).quo ((jp0.substPow (n:=2) (by decide)).power 2)).ch (by norm_num)
lemma jN : Jet N 2 :=
  (((jp0.substPow (n:=2) (by decide)).power 4).quo (jp0.power 2)).ch (by norm_num)
lemma jH : Jet H 0 :=
  (((jp0.substPow (n:=3) (by decide)).quo (jp0.substPow (n:=6) (by decide))).power 8).ch
    (by norm_num)

lemma limA (hr : Jet r a) (c : ℂ) (hc : c^2 = 1)
    (ha : (2*a)^2 + 16*(2*c+1) = 0) :
    Tendsto (fun x => A (H (x^2)/x^2) (c*r x)) Star (𝓝 0) := by
  have hci : c ≠ 0 := by intro e; simp [e] at hc
  have hd := hr.diff (j1.quo hr)
  have hH := (jH.substPow (n:=2) (by decide)).lim
  have hu := hr.lim.add (j1.quo hr).lim
  have ht := ((hd.pow 2).mul hH).add (((hu.const_mul c).add_const 1).const_mul 16)
  have he : (a-(0-a))^2*1 + 16*(c*(1+1)+1) = 0 := by linear_combination ha
  rw [he] at ht
  apply ht.congr'
  filter_upwards [hr.ne,starNe] with x hx h
  unfold A
  have ci : c⁻¹ = c := by apply inv_eq_of_mul_eq_one_right; linear_combination hc
  rw [mul_inv,ci,← mul_sub, mul_pow c,hc]
  ring

lemma limA5 (hr : Jet r 1) :
    Tendsto (fun x => A (16/(H x/x)) (-(x*r x))) Star (𝓝 0) := by
  have hd := (((j1.quo hr).power 2).quo jH).diff (j1.quo hr)
  have hv := (((starId.pow 3).mul (hr.lim.pow 2)).sub (starId.const_mul 2)).div
    jH.lim one_ne_zero
  have ht := (((hd.add hv).sub (starId.mul hr.lim)).add_const 1).const_mul 16
  norm_num at ht
  apply ht.congr'
  filter_upwards [hr.ne,starNe,jH.ne] with x hx h hh
  unfold A
  field_simp
  ring

lemma limA6 (hr : Jet r a) :
    Tendsto (fun x => A (16/(H x/x)) (zeta3*r x)) Star (𝓝 0) := by
  have hk : Tendsto (fun x => 16/(H x/x)) Star (𝓝 0) := by
    simpa [div_div_eq_mul_div] using! (starId.const_mul (16:ℂ)).div jH.lim one_ne_zero
  have hu := hr.lim.const_mul zeta3
  have hi := hu.inv₀ (by simpa using wn)
  have e : zeta3⁻¹ = zeta3^2 := by apply inv_eq_of_mul_eq_one_right; exact rot
  have ht := (((hu.sub hi).pow 2).mul hk).add (((hu.add hi).add_const 1).const_mul 16)
  simpa [A,e,add_comm zeta3 (zeta3^2),wsum] using! ht

lemma limB0 (hr : Jet r a) (c : ℂ) (hc : c ≠ 0) (he : c - 3/c + 2 = 0) :
    Tendsto (fun x => B (H x/x) (c*r x)) Star (𝓝 0) := by
  have hk : Tendsto (fun x => 16/(H x/x)) Star (𝓝 0) := by
    simpa [div_div_eq_mul_div] using! (starId.const_mul (16:ℂ)).div jH.lim one_ne_zero
  have hu := hr.lim.const_mul c
  have ht := ((hu.sub ((tendsto_const_nhds (x:=(3:ℂ))).div hu (by simpa using hc))).add_const 2).sub hk
  simpa [B,he] using! ht

lemma limB2 (hr : Jet r (-2)) :
    Tendsto (fun x => B (16/(H x/x)) (r x / x)) Star (𝓝 0) := by
  have ht := ((hr.diff jH).sub ((starId.const_mul 3).div hr.lim one_ne_zero)).add_const 2
  norm_num at ht
  apply ht.congr'
  filter_upwards [hr.ne,starNe,jH.ne] with x hx h hh
  unfold B
  field_simp
  ring

lemma limB7 (hr : Jet r 2) :
    Tendsto (fun x => B (16/(H x/x)) (-3*x*r x)) Star (𝓝 0) := by
  have ht := (((j1.quo hr).diff jH).sub ((starId.const_mul 3).mul hr.lim)).add_const 2
  norm_num at ht
  apply ht.congr'
  filter_upwards [hr.ne,starNe,jH.ne] with x hx h hh
  unfold B
  field_simp
  ring

def Q (z : ℂ) := E (24*z)
def xq (z : ℂ) := E (4*z)
def yq (z : ℂ) := E (8*z)
lemma qe (z : ℂ) : η z = E z * P (Q z) := by
  have he : Function.Periodic.qParam 1 z = Q z := by
    unfold Q E Function.Periodic.qParam
    congr 1
    norm_num
    ring
  unfold ModularForm.eta eta_q
  rw [he]
  change Function.Periodic.qParam 24 z * P (Q z) = _
  congr 1
  unfold E Function.Periodic.qParam
  congr 1
  norm_num
  ring

lemma qf (z : ℂ) : f z = E (1/2) * D (E (12*z)) := by
  have he : Q ((z+1)/2) = -E (12*z) := by
    rw [← neg_one_mul,← e12,em]
    unfold Q
    congr 1
    ring
  unfold f D
  rw [qe,qe,← div_mul_div_comm,ed,he]
  rw [show Q (z/2) = E (12*z) by unfold Q; congr 1; ring,
      show (z+1)/2-z/2=1/2 by ring]

lemma qb (z : ℂ) : b z = E (-3*z-1/2) * L (Q z) := by
  have he : Q (z-1/2) = -Q z := by
    apply neg_injective
    rw [neg_neg]
    rw [← neg_one_mul,← e12]
    unfold Q
    rw [em]
    congr 1
    ring
  unfold b L
  rw [qe,qe,← div_mul_div_comm,ed,he,show z-1/2-4*z = -3*z-1/2 by ring]
  rw [show Q (4*z) = Q z ^ 4 by unfold Q; rw [ep]; congr 1; norm_num; ring]

lemma q2 (z) : Q (2*z) = Q z ^ 2 := by unfold Q; rw [ep]; congr 1; norm_num; ring

lemma qF (z) : F z = M (Q z) := by
  unfold F M
  rw [qe,qe,mul_pow,mul_pow,← div_mul_div_comm,ep,ep,ed,q2]
  rw [show (↑(4:ℕ):ℂ)*z - ↑(2:ℕ)*(2*z)=0 by norm_num; ring,e0,one_mul]

lemma qG (z) : G z = E (6*z)*N (Q z) := by
  unfold G N
  rw [qe,qe,mul_pow,mul_pow,← div_mul_div_comm,ep,ep,ed,q2]
  rw [show (↑(4:ℕ):ℂ)*(2*z) - ↑(2:ℕ)*z=6*z by norm_num; ring]

lemma qg (z) : g z = H (yq z) / yq z := by
  have he : Q z = yq z ^ 3 := by unfold Q yq; rw [ep]; congr 1; norm_num; ring
  unfold g H
  rw [qe,qe,← div_mul_div_comm,mul_pow,ed,ep,q2,he,← pow_mul]
  rw [show E (↑(8:ℕ)*(z-2*z)) = 1 / yq z by
        unfold yq; rw [← e0,ed]; congr 1; norm_num; ring]
  change 1 / yq z * ((P (yq z ^ 3) / P (yq z ^ 6)) ^ 8) = _
  ring

lemma xy (z) : yq z = xq z ^ 2 := by unfold yq xq; rw [ep]; congr 1; norm_num; ring
lemma qX (z) : Q (X z) = yq z := by unfold X Q yq; congr 1; ring
lemma qY (z) : Q (Y z) = zeta3^2 * yq z := by
  unfold Q Y yq
  rw [← e8,ep,em]
  congr 1; norm_num; ring
lemma qZ (z) : Q (Z z) = zeta3 * yq z := by
  unfold Q Z yq
  rw [← e8,← one_mul (E (24*_)),← e24,em,em]
  congr 1; ring
lemma qW (z) : Q (W z) = yq z ^ 9 := by unfold Q W yq; rw [ep]; congr 1; norm_num; ring

lemma starE (c : ℝ) (h : 0 < c) : Tendsto (fun z : ℂ => E (c*z)) High Star := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun z => en _⟩
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_zero_right,E,norm_exp]
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [(tendsto_comap : Tendsto im High atTop).eventually
    (eventually_ge_atTop (-12*b/(π*c)))] with z hz
  change -12*b/(π*c) ≤ z.im at hz
  rw [div_le_iff₀ (by positivity)] at hz
  simp [mul_re,mul_im]
  linarith

lemma sx : Tendsto xq High Star := by simpa [xq] using! starE 4 (by norm_num)
lemma sy : Tendsto yq High Star := by simpa [yq] using! starE 8 (by norm_num)

-- One representative of each translation cycle suffices for the cusp limits.
lemma lA3 : Tendsto (Av 3) High (𝓝 0) := by
  have hr := (jD.scale zeta3).quo (jD.scale (zeta3^2))
  have hh := limA hr 1 (by norm_num) (by
    linear_combination (16*zeta3^2 - 48*zeta3 + 48) * wsum)
  apply (hh.comp sx).congr'
  filter_upwards with z
  change A (H (xq z^2)/(xq z^2)) (1*(D (zeta3*xq z)/D (zeta3^2*xq z))) =
    A (g z) (f (Y z)/f (Z z))
  rw [qg,xy,qf,qf,mul_div_mul_left _ _ (en _),one_mul]
  rw [show E (12*Y z) = zeta3*xq z by unfold Y xq; rw [← e8,em]; congr 1; ring,
      show E (12*Z z) = zeta3^2*xq z by
        unfold Z xq; rw [← e8,ep,← one_mul (E (12*_)),← e24,em,em]; congr 1; norm_num; ring]

lemma lA7 : Tendsto (Av 7) High (𝓝 0) := by
  have hr := jD.quo (jD.substPow (n:=9) (by decide))
  have hh := limA hr (-1) (by norm_num) (by norm_num)
  apply (hh.comp sx).congr'
  filter_upwards with z
  change A (H (xq z^2)/(xq z^2)) (-1*(D (xq z)/D (xq z^9))) =
    A (g z) (-f (X z)/f (W z))
  rw [qg,xy,qf,qf,neg_div,mul_div_mul_left _ _ (en _),neg_one_mul]
  rw [show E (12*X z) = xq z by unfold X xq; congr 1; ring,
      show E (12*W z) = xq z ^ 9 by unfold W xq; rw [ep]; congr 1; norm_num; ring]

lemma lA5 : Tendsto (Av 5) High (𝓝 0) := by
  have hr := jL.quo (jL.substPow (n:=9) (by decide))
  apply ((limA5 (hr.ch (by norm_num))).comp sy).congr'
  filter_upwards with z
  change A (16 / (H (yq z)/yq z)) (-(yq z*(L (yq z)/L (yq z^9)))) =
    A (16/g z) (-b (X z)/b (W z))
  rw [qg,qb,qb,neg_div,← div_mul_div_comm,ed,qX,qW]
  rw [show -3*X z-1/2-(-3*W z-1/2)=8*z by unfold X W; ring]
  rfl

lemma lA6 : Tendsto (Av 6) High (𝓝 0) := by
  have hr := (jL.scale (zeta3^2)).quo (jL.scale zeta3)
  apply ((limA6 hr).comp sy).congr'
  filter_upwards with z
  change A (16 / (H (yq z)/yq z)) (zeta3*(L (zeta3^2*yq z)/L (zeta3*yq z))) =
    A (16/g z) (-b (Y z)/b (Z z))
  rw [qg,qb,qb,neg_div,← div_mul_div_comm,ed,qY,qZ,← neg_mul]
  rw [show -E (-3*Y z-1/2-(-3*Z z-1/2)) = zeta3 by
    unfold Y Z; rw [← neg_one_mul,← e12,em,← e8]; congr 1; ring]

lemma lB0 : Tendsto (Bv 0) High (𝓝 0) := by
  have hr := ((jM.substPow (n:=3) (by decide)).power 2).quo
    (jM.prod (jM.substPow (n:=9) (by decide)))
  apply ((limB0 hr 1 one_ne_zero (by norm_num)).comp sy).congr'
  filter_upwards with z
  change B (H (yq z)/yq z) (1*(M (yq z^3)^2/(M (yq z)*M (yq z^9)))) =
    B (g z) (F z^2/(F (X z)*F (W z)))
  rw [qg,qF,qF,qF,qX,qW,one_mul,
    show Q z = yq z^3 by unfold Q yq; rw [ep]; congr 1; norm_num; ring]

lemma lB10 : Tendsto (Bv 10) High (𝓝 0) := by
  have hr := ((jM.substPow (n:=3) (by decide)).power 2).quo
    ((jM.scale (zeta3^2)).prod (jM.scale zeta3))
  apply ((limB0 hr (-3) (by norm_num) (by norm_num)).comp sy).congr'
  filter_upwards with z
  change B (H (yq z)/yq z) (-3*(M (yq z^3)^2/(M (zeta3^2*yq z)*M (zeta3*yq z)))) =
    B (g z) (-3*F z^2/(F (Y z)*F (Z z)))
  rw [qg,qF,qF,qF,qY,qZ,mul_div_assoc,
    show Q z = yq z^3 by unfold Q yq; rw [ep]; congr 1; norm_num; ring]

lemma lB2 : Tendsto (Bv 2) High (𝓝 0) := by
  have hr := ((jN.substPow (n:=3) (by decide)).power 2).quo
    (jN.prod (jN.substPow (n:=9) (by decide)))
  apply ((limB2 (hr.ch (by norm_num))).comp sy).congr'
  filter_upwards with z
  change B (16/(H (yq z)/yq z)) ((N (yq z^3)^2/(N (yq z)*N (yq z^9)))/yq z) =
    B (16/g z) (G z^2/(G (X z)*G (W z)))
  rw [qg,qG,qG,qG,qX,qW,
    show Q z = yq z^3 by unfold Q yq; rw [ep]; congr 1; norm_num; ring]
  rw [mul_pow (E _),mul_mul_mul_comm (E _) (N _),← div_mul_div_comm,ep,em,ed,
    show E (↑(2:ℕ)*(6*z)-(6*X z+6*W z)) = 1/yq z by
      unfold X W yq; rw [← e0,ed]; congr 1; norm_num; ring]
  congr 1
  ring

lemma lB7 : Tendsto (Bv 7) High (𝓝 0) := by
  have hr := ((jN.substPow (n:=3) (by decide)).power 2).quo
    ((jN.scale (zeta3^2)).prod (jN.scale zeta3))
  apply ((limB7 (hr.ch (by linear_combination -2*wsum))).comp sy).congr'
  filter_upwards with z
  change B (16/(H (yq z)/yq z)) (-3*yq z*(N (yq z^3)^2/(N (zeta3^2*yq z)*N (zeta3*yq z)))) =
    B (16/g z) (-3*G z^2/(G (Y z)*G (Z z)))
  rw [qg,qG,qG,qG,qY,qZ,
    show Q z = yq z^3 by unfold Q yq; rw [ep]; congr 1; norm_num; ring]
  rw [mul_div_assoc (-3),mul_pow (E _),mul_mul_mul_comm (E _) (N _),
    ← div_mul_div_comm,ep,em,ed,
    show E (↑(2:ℕ)*(6*z)-(6*Y z+6*Z z)) = yq z by
      unfold Y Z yq; congr 1; norm_num; ring,mul_assoc (-3)]

lemma moveLim {r s : ℂ → ℂ} (e : ∀ z ∈ U, r (z+1) = s z) (h : Tendsto r High (𝓝 0)) :
    Tendsto s High (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => z+1) High High := by
    apply tendsto_comap_iff.mpr
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [(tendsto_comap : Tendsto im High atTop).eventually (eventually_ge_atTop a)]
      with z hz
    simpa using hz
  apply (h.comp ht).congr'
  filter_upwards [(tendsto_comap : Tendsto im High atTop).eventually (eventually_gt_atTop 0)]
    with z hz
  exact e z hz

lemma Azero (z : ℂ) (h : 0 < z.im) : Av 0 z = 0 := by
  refine vanish Av At Aj ?_ (fun i x hx => congrArg norm (Atr i x hx)) Ajr
    (by decide) dAv ?_ 0 z h
  · intro i
    exact ⟨At (At i), (show ∀ n, At (At (At n)) = n by decide) i⟩
  · intro i
    fin_cases i
    · exact (moveLim (Atr 3) lA3)
    · exact (moveLim (Atr 0) (moveLim (Atr 3) lA3))
    · exact (moveLim (Atr 4) (moveLim (Atr 5) lA5))
    · exact lA3
    · exact (moveLim (Atr 5) lA5)
    · exact lA5
    · exact lA6
    · exact lA7
    · exact (moveLim (Atr 6) lA6)
    · exact (moveLim (Atr 7) lA7)
    · exact (moveLim (Atr 8) (moveLim (Atr 6) lA6))
    · exact (moveLim (Atr 9) (moveLim (Atr 7) lA7))

lemma Bzero (z : ℂ) (h : 0 < z.im) : Bv 0 z = 0 := by
  refine vanish Bv Bt Bj ?_ (fun i x hx => congrArg norm (Btr i x hx)) Bjr
    (by decide) dBv ?_ 0 z h
  · intro i
    exact ⟨Bt (Bt i), (show ∀ n, Bt (Bt (Bt n)) = n by decide) i⟩
  · intro i
    fin_cases i
    · exact lB0
    · exact (moveLim (Btr 0) lB0)
    · exact lB2
    · exact (moveLim (Btr 1) (moveLim (Btr 0) lB0))
    · exact (moveLim (Btr 6) (moveLim (Btr 7) lB7))
    · exact (moveLim (Btr 2) lB2)
    · exact (moveLim (Btr 7) lB7)
    · exact lB7
    · exact (moveLim (Btr 5) (moveLim (Btr 2) lB2))
    · exact (moveLim (Btr 11) (moveLim (Btr 10) lB10))
    · exact lB10
    · exact (moveLim (Btr 10) lB10)

lemma alphaForm (z : ℂ) : alpha z = f (X z)/f (Y z) + (f (X z)/f (Y z))⁻¹ := by
  have he : f (X z)/f (Y z) =
      η ((z+2)/6)*η ((z-3)/6)/(η (z/6)*η ((z-1)/6)) := by
    unfold f X Y
    rw [show (z/3+1)/2 = (z-3)/6+1 by ring,
        show ((z+2)/3+1)/2 = (z-1)/6+1 by ring,
        show z/3/2 = z/6 by ring,show (z+2)/3/2 = (z+2)/6 by ring,et,et]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    field_simp [en]
  rw [he]
  rfl

lemma betaForm (z : ℂ) : beta z = -1 - F z ^ 2 / (F (X z) * F (W z)) := by
  unfold beta F X W
  rw [show 2*(z/3) = 2*z/3 by ring,show 2*(3*z)=6*z by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
  ring

lemma solveA (z : ℂ) (hz : 0 < z.im) (ha : alpha z ^ 2 ≠ 4) :
    -(1/(16*zeta3))*g z = (alpha z + 1)/(alpha z^2-4) := by
  let u := f (X z)/f (Y z)
  have hn : u ≠ 0 := div_ne_zero (nf (pX hz)) (nf (pY hz))
  have h : (u-u⁻¹)^2*(zeta3^2*g z) + 16*(u+u⁻¹+1) = 0 := Azero z hz
  have e : (u-u⁻¹)^2 = alpha z^2-4 := by
    rw [alphaForm]
    change _ = (u+u⁻¹)^2-4
    field_simp
    ring
  rw [e,← show alpha z = u+u⁻¹ from alphaForm z] at h
  have den := sub_ne_zero.mpr ha
  apply (eq_div_iff den).mpr
  field_simp [wn]
  linear_combination -zeta3*h + ((alpha z)^2-4)*g z*w3

lemma solveB (z : ℂ) (hz : 0 < z.im) (hb : beta z ^ 2 ≠ 4) :
    -(1/(16*zeta3))*g z = (beta z + 1)/(zeta3*(beta z^2-4)) := by
  let y := F z^2/(F (X z)*F (W z))
  have hn : y ≠ 0 := div_ne_zero (pow_ne_zero 2 (nF hz))
    (mul_ne_zero (nF (pX hz)) (nF (pW hz)))
  have h : y-3/y+2-16/g z = 0 := Bzero z hz
  have hg := ng hz
  field_simp at h
  apply (eq_div_iff (mul_ne_zero wn (sub_ne_zero.mpr hb))).mpr
  rw [betaForm]
  change -(1/(16*zeta3))*g z*(zeta3*((-1-y)^2-4)) = -1-y+1
  field_simp [wn]
  linear_combination -h

end EtaOrbit
open EtaOrbit

theorem OMA.solution : type_of% @OMA.S_mo_256685.main := by
  intro z hz ha hb
  have a := solveA z hz ha
  exact ⟨a,a.symm.trans (solveB z hz hb)⟩

