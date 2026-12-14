import OMAStatements.S_mo_47105

-- Problem: Nonexpansive multi-valued maps in ℓ²
-- Upstream: formal-conjectures statements/mo-47105.lean:0 (declaration OMA.S_mo_47105.main)
-- Credit: @damred

/-!
The multivalued nonexpansive fixed point problem, for general real Hilbert spaces.

The Lorentz change of coordinates and the reflected-centre variational
argument are due to @Cameron-Lyons in the public Left to Solve notes
for mo-47105 (2026-12-12, 09:02 and 09:05 UTC). This is an independent
formalization. No relative compactness is imposed on the values.
-/

open Filter Metric Set
open scoped Topology RealInnerProductSpace
noncomputable section
namespace FP47105

/-- An elementary variational principle on a complete metric space. -/
theorem descent {X : Type*} [MetricSpace X] [CompleteSpace X] (f : X → ℝ)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (x : X) {k : ℝ} (hk : 0 < k) :
    ∃ p, f p ≤ f x ∧ ∀ q, f p ≤ f q + k * dist p q := by
  let R (p q : X) := f q + k * dist p q ≤ f p
  have refl (p : X) : R p p := by simp [R]
  have tr {p q r : X} (h : R p q) (h' : R q r) : R p r := by
    unfold R at *
    linarith [mul_le_mul_of_nonneg_left (dist_triangle p q r) hk.le]
  have step (p : X) : ∃ q, R p q ∧ ∀ r, R p r → 2 * f q ≤ f p + f r := by
    let s := f '' {q | R p q}
    have hs : s.Nonempty := ⟨_, p, refl p, rfl⟩
    have hb : BddBelow s := ⟨0, by rintro _ ⟨r, _, rfl⟩; exact hn r⟩
    have lower (r) (hr : R p r) : sInf s ≤ f r :=
      csInf_le hb ⟨r, hr, rfl⟩
    by_cases h : sInf s < f p
    · obtain ⟨_, ⟨q,hq,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hs
        (show sInf s < (sInf s + f p) / 2 by linarith)
      exact ⟨q, hq, fun r hr => by linarith [lower r hr]⟩
    · exact ⟨p, refl p, fun r hr => by linarith [lower r hr]⟩
  choose g hg hg' using step
  let u := fun n : ℕ => g^[n] x
  have us (n) : u (n+1) = g (u n) := Function.iterate_succ_apply' g n x
  have rel {n m} (h : n ≤ m) : R (u n) (u m) := by
    induction h with
    | refl => exact refl _
    | step _ ih => rw [us]; exact tr ih (hg _)
  have ant : Antitone (fun n => f (u n)) := by
    intro n m h
    exact (le_add_of_nonneg_right (mul_nonneg hk.le dist_nonneg)).trans (rel h)
  have lim := tendsto_atTop_ciInf ant (show BddBelow (range fun n => f (u n)) from
    ⟨0, by rintro _ ⟨n,rfl⟩; exact hn _⟩)
  have c : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff'.mp lim.cauchySeq) (k*ε) (by positivity)
    refine ⟨N, fun n hn' => ?_⟩
    have hl := rel hn'
    unfold R at hl
    have he := hN n hn'
    rw [Real.dist_eq, abs_lt] at he
    rw [dist_comm]
    exact lt_of_mul_lt_mul_left (by linarith [he.1]) hk.le
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete c
  have hp' : Tendsto (fun n => f (u n)) atTop (𝓝 (f p)) := (hf.tendsto p).comp hp
  have hn' (n) : R (u n) p := by
    exact le_of_tendsto (hp'.add (tendsto_const_nhds.mul (tendsto_const_nhds.dist hp)))
      (eventually_atTop.2 ⟨n, fun _ h => rel h⟩)
  refine ⟨p, (le_add_of_nonneg_right (mul_nonneg hk.le dist_nonneg)).trans (hn' 0), fun q => ?_⟩
  by_contra! h
  have hq : R p q := h.le
  have hle : 2 * f p ≤ f p + f q := by
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (hp'.comp (tendsto_add_atTop_nat 1)))
      (hp'.add tendsto_const_nhds)
    intro n
    simpa only [Function.comp_apply, us] using hg' (u n) q (tr (hn' n) hq)
  linarith [mul_nonneg hk.le (dist_nonneg (x := p) (y := q))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Metric projection, in a form useful for precomposing the graph. -/
theorem projection [CompleteSpace E] {C : Set E} (hn : C.Nonempty)
    (hc : IsClosed C) (hv : Convex ℝ C) :
    ∃ P : E → E, (∀ x, P x ∈ C) ∧ (∀ x ∈ C, P x = x) ∧
      ∀ x y, dist (P x) (P y) ≤ dist x y := by
  choose P hP he using exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv
  have hh (x : E) := (norm_eq_iInf_iff_real_inner_le_zero hv (hP x)).mp (he x)
  refine ⟨P, hP, fun x hx => ?_, fun x y => ?_⟩
  · have h := hh x x hx
    rw [real_inner_self_eq_norm_sq] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖x - P x‖ = 0))).symm
  · have a := hh x (P y) (hP y)
    have b := hh y (P x) (hP x)
    have c := (abs_le.mp (abs_real_inner_le_norm (x-y) (P x-P y))).2
    have d : ‖P x - P y‖^2 ≤ ‖x-y‖ * ‖P x-P y‖ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right] at a b c ⊢
      linarith
    simp only [dist_eq_norm]
    nlinarith [norm_nonneg (x-y), norm_nonneg (P x-P y)]

def Moves (G : Set (E × E)) : Prop :=
  ∀ p ∈ G, ∀ (x : E) (r : ℝ), dist p.1 x < r →
    ∃ y, (x, y) ∈ G ∧ dist p.2 y < r

omit [InnerProductSpace ℝ E] in
theorem graph_closed {G : Set (E × E)} (hg : Moves G)
    (hc : ∀ x, IsClosed {y | (x,y) ∈ G}) : IsClosed G := by
  suffices he : closure G ⊆ G from (closure_eq_iff_isClosed.mp (Subset.antisymm he subset_closure))
  rintro ⟨x,y⟩ h
  change y ∈ {y | (x,y) ∈ G}
  rw [← (hc x).closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨p,hp,hδ⟩ := Metric.mem_closure_iff.mp h (ε/2) (by positivity)
  rw [Prod.dist_eq, max_lt_iff] at hδ
  obtain ⟨z,hz,hz'⟩ := hg p hp x (ε/2) (by rw [dist_comm]; exact hδ.1)
  exact ⟨z, hz, by linarith [dist_triangle y p.2 z, show dist y p.2 < ε/2 from hδ.2]⟩

theorem slope {G : Set (E × E)} (hg : Moves G) {p : E × E} (hp : p ∈ G)
    (A B : E) (M k : ℝ) (hM : 0 ≤ M) (hk : 0 ≤ k)
    (h : ∀ q ∈ G, 0 ≤ ⟪A,q.1-p.1⟫ + ⟪B,q.2-p.2⟫ +
      M * dist p q ^ 2 + k * dist p q) :
    ‖A‖ ≤ ‖B‖ + k := by
  by_contra! hA
  have hpos : 0 < ‖A‖ := by linarith [norm_nonneg B]
  obtain ⟨δ,hδ,hl⟩ : ∃ δ : ℝ, 0 < δ ∧ ‖B‖ + M * δ + k < ‖A‖ := by
    have c : Continuous (fun t : ℝ => ‖B‖ + M * t + k) := by fun_prop
    exact ((eventually_mem_nhdsWithin.and ((c.continuousWithinAt :
      ContinuousWithinAt _ (Ioi (0 : ℝ)) 0).eventually
        (gt_mem_nhds (by simpa using hA)))) : ∀ᶠ t in 𝓝[>] (0:ℝ),
            t ∈ Ioi 0 ∧ ‖B‖ + M * t + k < ‖A‖).exists
  let x := p.1 - (δ / ‖A‖) • A
  have dx : dist p.1 x = δ := by
    simp only [x, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hδ hpos), div_mul_cancel₀ _ hpos.ne']
  have ax : ⟪A, x-p.1⟫ = -(δ * ‖A‖) := by
    simp only [x, sub_right_comm p.1 _ p.1, sub_self, zero_sub, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have step (r : ℝ) (hr : δ < r) : 0 ≤ -(δ*‖A‖) + ‖B‖ * r + M * r^2 + k*r := by
    obtain ⟨y,hy,dy⟩ := hg p hp x r (dx ▸ hr)
    have dp : dist p (x,y) ≤ r := by rw [Prod.dist_eq];exact max_le (by rw [dx];exact hr.le) dy.le
    have db := (abs_le.mp (abs_real_inner_le_norm B (y-p.2))).2
    have db' : ‖y-p.2‖ ≤ r := by rw [← dist_eq_norm, dist_comm];exact dy.le
    have h' := h _ hy
    change 0 ≤ ⟪A,x-p.1⟫ + ⟪B,y-p.2⟫ + M * dist p (x,y) ^ 2 + k * dist p (x,y) at h'
    rw [ax] at h'
    exact h'.trans (by gcongr; exact db.trans (mul_le_mul_of_nonneg_left db' (norm_nonneg _)))
  have c : Continuous (fun r : ℝ => -(δ*‖A‖) + ‖B‖ * r + M * r^2 + k*r) := by fun_prop
  have fin := ge_of_tendsto (c.continuousWithinAt : ContinuousWithinAt _ (Ioi δ) δ)
    (eventually_mem_nhdsWithin.mono step)
  dsimp at fin
  nlinarith [mul_lt_mul_of_pos_left hl hδ]

/-- Lorentz change of coordinates, without normalizing the common scale. -/
def boost (a : ℝ) (x y : E) := (1+a) • x - a • y

theorem minkowski {a : ℝ} (ha : 0 ≤ a) (x y : E) :
    ‖boost a x y‖^2 - ‖boost a y x‖^2 = (1+2*a)*(‖x‖^2-‖y‖^2) := by
  simp only [boost, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
    abs_of_pos (show 0 < 1+a by positivity), real_inner_smul_left, real_inner_smul_right,
    real_inner_comm y x]
  ring

theorem upper {a : ℝ} (ha : 0 ≤ a) (x y : E) :
    ‖boost a x y‖ ≤ (1+a)*‖x‖ + a*‖y‖ := by
  unfold boost
  apply (norm_sub_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_pos (show 0 < 1+a by positivity), le_refl]

lemma gap {a : ℝ} (ha : 0 ≤ a) {x y : E} (h : ‖y‖ < ‖x‖) :
    ‖x‖ - ‖y‖ ≤ ‖boost a x y‖ - ‖boost a y x‖ := by
  have b : ‖boost a x y‖ + ‖boost a y x‖ ≤ (1+2*a) * (‖x‖+‖y‖) := by
    linarith [upper ha x y, upper ha y x]
  have c := minkowski ha x y
  have e : 0 < ‖boost a x y‖ + ‖boost a y x‖ := by
    have d : 0 < (1+2*a)*(‖x‖^2-‖y‖^2) :=
      mul_pos (by positivity) (sub_pos.mpr (by nlinarith [norm_nonneg y]))
    by_contra! h'
    have h₀ : ‖boost a x y‖ = 0 := by linarith [norm_nonneg (boost a x y), norm_nonneg (boost a y x)]
    rw [h₀] at c
    nlinarith
  apply le_of_mul_le_mul_right _ e
  linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h.le)]

/-- Quadratic supporting bound for either square root in the penalty. -/
theorem supportBound {x u : E} {r t s L : ℝ}
    (hr : 0 < r) (ht : t^2 - r^2 = ‖x + u‖^2 - ‖x‖^2) (hs : 0 ≤ s)
    (hu : ‖u‖ ≤ L) :
    s * (t - r) ≤ ⟪(s / r) • x, u⟫ + (s / r) * L ^ 2 := by
  rw [real_inner_smul_left]
  rw [norm_add_sq_real] at ht
  field_simp
  have : ‖u‖^2 ≤ L^2 := by gcongr
  nlinarith [mul_nonneg hs (sq_nonneg (t-r)), congrArg (s * ·) ht,
    mul_le_mul_of_nonneg_left this hs, mul_nonneg hs (sq_nonneg L)]

lemma boostDist {a : ℝ} (ha : 0 ≤ a) (p q : E × E) :
    ‖boost a (q.1-p.1) (q.2-p.2)‖ ≤ (1+2*a) * dist p q ∧
    ‖boost a (q.2-p.2) (q.1-p.1)‖ ≤ (1+2*a) * dist p q := by
  have x : ‖q.1-p.1‖ ≤ dist p q := by rw [← dist_eq_norm,dist_comm,Prod.dist_eq];exact le_max_left _ _
  have y : ‖q.2-p.2‖ ≤ dist p q := by rw [← dist_eq_norm,dist_comm,Prod.dist_eq];exact le_max_right _ _
  constructor <;> apply (upper ha _ _).trans <;>
    rw [show (1+2*a) * dist p q = (1+a)*dist p q + a*dist p q by ring] <;> gcongr

lemma boostInner (a : ℝ) (x y u v : E) :
    ⟪x, boost a u v⟫ + ⟪y, boost a v u⟫ =
      ⟪boost a x y, u⟫ + ⟪boost a y x, v⟫ := by
  simp only [boost,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Every graph pair can be transported onto the affine constraint with
arbitrarily small loss of squared interval. -/
theorem transport [CompleteSpace E] {G : Set (E × E)} (hg : Moves G) (hc : IsClosed G)
    {p₀ : E × E} (h₀ : p₀ ∈ G) (c : E) {a ε : ℝ} (ha : 0 ≤ a) (he : 0 < ε) :
    ∃ p ∈ G, boost a p.1 p.2 = c ∧
      ‖p.2-p₀.2‖^2 ≤ ‖p.1-p₀.1‖^2 + ε := by
  let R (p : E × E) := boost a p.1 p.2 - c
  let S (p : E × E) := boost a (p.2-p₀.2) (p.1-p₀.1)
  obtain ⟨d,hd,hd'⟩ : ∃ d : ℝ, 0 < d ∧
      ((1+d)*‖R p₀‖ + d)^2 < ‖R p₀‖^2 + (1 + 2*a) * ε := by
    have hu : Continuous (fun t : ℝ => ((1+t)*‖R p₀‖ + t)^2) := by fun_prop
    have hv : ((1+(0:ℝ))*‖R p₀‖ + 0)^2 < ‖R p₀‖^2 + (1 + 2*a) * ε := by
      simpa using add_lt_add_right (show 0 < (1 + 2*a) * ε by positivity) (‖R p₀‖^2)
    exact (eventually_mem_nhdsWithin.and ((hu.continuousWithinAt :
      ContinuousWithinAt _ (Ioi (0 : ℝ)) 0).eventually (gt_mem_nhds hv))).exists
  let W (p : E × E) := Real.sqrt (‖S p‖^2 + d^2)
  have ws (p) : W p ^ 2 = ‖S p‖^2 + d^2 := Real.sq_sqrt (by positivity)
  have wp (p) : ‖S p‖ < W p := by
    have h : 0 ≤ W p := Real.sqrt_nonneg _
    nlinarith [ws p, sq_pos_of_pos hd]
  let f (p : E × E) := (1+d)*‖R p‖ + W p
  have hf : Continuous f := by unfold f W R S boost; fun_prop
  have hn (p : E × E) : 0 ≤ f p := by unfold f W;positivity
  let _ : CompleteSpace G := hc.completeSpace_coe
  obtain ⟨⟨p,hp⟩,hp₀,hp'⟩ := descent (fun p : G => f p.val) (hf.comp continuous_subtype_val)
    (fun p => hn p.val) ⟨p₀,h₀⟩ (show 0 < d/2 by positivity)
  change f p ≤ f p₀ at hp₀
  have zero : R p = 0 := by
    by_contra h
    have hr := norm_pos_iff.mpr h
    have hw := (norm_nonneg _).trans_lt (wp p)
    let x := ((1+d)/‖R p‖) • R p
    let y := (1/W p) • S p
    have hx : ‖x‖ = 1+d := by
      unfold x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_mul_cancel₀ _ hr.ne'
    have hy : ‖y‖ ≤ 1 := by
      unfold y
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hw,
        mul_one]
      exact (wp p).le
    have hg' := gap ha (show ‖y‖ < ‖x‖ by linarith)
    let M := ((1+d)/‖R p‖ + 1/W p) * (1+2*a)^2
    have hdia : ‖boost a x y‖ ≤ ‖boost a y x‖ + d/2 := by
      apply slope hg hp _ _ M _ (by unfold M;positivity) (by positivity)
      intro q hq
      have hR : R p + boost a (q.1-p.1) (q.2-p.2) = R q := by unfold R boost; module
      have hS : S p + boost a (q.2-p.2) (q.1-p.1) = S q := by unfold S boost; module
      have e₁ := supportBound (x := R p) (t := ‖R q‖) hr (by rw [hR])
        (show 0 ≤ 1+d by positivity) (boostDist ha p q).1
      have e₂ := supportBound (x := S p) (t := W q) hw
        (by rw [hS,ws,ws];ring) (show (0:ℝ) ≤ 1 by norm_num) (boostDist ha p q).2
      have eq := hp' ⟨q,hq⟩
      change f p ≤ f q + d/2 * dist p q at eq
      unfold f at eq
      rw [← boostInner]
      unfold M x y
      linarith only [e₁,e₂,eq]
    linarith
  refine ⟨p,hp,sub_eq_zero.mp zero,?_⟩
  have hw₀ : W p₀ = d := by simp [W,S,boost, hd.le]
  unfold f at hp₀
  rw [zero,norm_zero,mul_zero,zero_add,hw₀] at hp₀
  have hs : ‖S p‖^2 ≤ ((1+d)*‖R p₀‖ + d)^2 := by
    gcongr; exact (wp p).le.trans hp₀
  have hr : boost a (p.1-p₀.1) (p.2-p₀.2) = -R p₀ := by
    have eq : boost a (p.1-p₀.1) (p.2-p₀.2) = R p - R p₀ := by unfold R boost;module
    rw [eq,zero,zero_sub]
  have hi := minkowski ha (p.2-p₀.2) (p.1-p₀.1)
  rw [hr,norm_neg] at hi
  unfold S at hs
  apply le_of_mul_le_mul_left _ (show 0 < 1+2*a by positivity)
  linarith only [hi,hd',hs]

def score (c : E) (p : E × E) (h : ℝ) :=
  h * (‖p.2-c‖^2 - ‖p.1-c‖^2) - h^2 * ‖p.2-p.1‖^2

lemma scoreBound (c : E) (p : E × E) {h : ℝ} (hh : 0 < h) :
    score c p h ≤ ‖p.2-c‖^2 := by
  let v := p.2 - c
  let d := p.2 - p.1
  have sq := sq_nonneg ‖v - h • d‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at sq
  have eq : score c p h = h * (‖v‖^2-‖v-d‖^2) - h^2*‖d‖^2 := by
    unfold score v d
    rw [show p.2-c-(p.2-p.1) = p.1-c by abel]
  rw [eq,norm_sub_sq_real v d]
  change _ ≤ ‖v‖^2
  linarith only [sq,mul_nonneg hh.le (sq_nonneg ‖d‖)]

lemma transportBound (v x y : E) {r h ε : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hh : 0 < h)
    (ht : ‖v-y‖^2 ≤ ‖(1-r) • v-x‖^2 + ε) :
    h * (‖y‖^2 - ‖x‖^2) - h^2 * ‖y-x‖^2 ≤ ‖v‖^2 + h*ε + r*h*‖x‖^2 := by
  have sq := sq_nonneg ‖v-h • (y-x)‖
  rw [norm_sub_sq_real,real_inner_smul_right,inner_sub_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hh] at sq
  have sq' := sq_nonneg ‖v-x‖
  rw [norm_sub_sq_real] at sq'
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr')] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hh.le, sq,
    mul_nonneg (mul_nonneg hr.le hh.le) sq',
    mul_nonneg (mul_nonneg (mul_nonneg hr.le hh.le) (sub_nonneg.mpr hr')) (sq_nonneg ‖v‖)]

def Good (G : Set (E × E)) (c : E) (δ : ℝ) (y : E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ (y-r • (y-c),y) ∈ G ∧ ‖r • (y-c)‖ ≤ δ ∧
    ∀ p ∈ G, ∀ h : ℝ, 0 < h → score c p h ≤ (1-r)*‖y-c‖^2 + δ

theorem good_exists [CompleteSpace E] {G : Set (E × E)} (hg : Moves G) (hc : IsClosed G)
    (hne : G.Nonempty) (hb : Bornology.IsBounded (Prod.snd '' G)) (c : E)
    {δ : ℝ} (hd : 0 < δ) : ∃ y, Good G c δ y := by
  obtain ⟨K,hK⟩ := hb.subset_closedBall c
  have b (p) (hp : p ∈ G) : ‖p.2-c‖ ≤ K := by
    rw [← dist_eq_norm]; exact mem_closedBall.mp (hK ⟨p,hp,rfl⟩)
  let s := {z | ∃ p ∈ G, ∃ h : ℝ, 0 < h ∧ score c p h = z}
  have sn : s.Nonempty := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨_,p,hp,1,one_pos,rfl⟩
  have sb : BddAbove s := by
    refine ⟨K^2,?_⟩
    rintro _ ⟨p,hp,h,hh,rfl⟩
    exact (scoreBound c p hh).trans (by gcongr; exact b p hp)
  obtain ⟨_,⟨p,hp,h,hh,rfl⟩,hi⟩ := exists_lt_of_lt_csSup sn (sub_lt_self (sSup s) (show 0 < δ/3 by positivity))
  let L := 1 + K^2 + h*‖p.1-c‖^2 + K
  have K₀ := (norm_nonneg _).trans (b p hp)
  have L₀ : 0 < L := by unfold L; positivity
  let r := min 1 (δ/3/L)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have rl : r * L ≤ δ/3 := (le_div_iff₀ L₀).mp (min_le_right _ _)
  obtain ⟨q,hq,hc',ht⟩ := transport hg hc hp c
    (div_nonneg (sub_nonneg.mpr hr') hr.le) (show 0 < δ/3/h by positivity)
  have hq' : q.1 = q.2 - r • (q.2-c) := by
    unfold boost at hc'
    calc
      q.1 = r • ((1 + (1 - r) / r) • q.1 - ((1 - r) / r) • q.2) + (1-r) • q.2 := by
        rw [smul_sub,smul_smul,smul_smul,show r * (1+(1-r)/r) = 1 by field_simp;ring,
          mul_div_cancel₀ _ hr.ne',one_smul];abel
      _ = _ := by rw [hc'];module
  refine ⟨q.2,r,hr,?_,?_,?_⟩
  · rw [← hq']; exact hq
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left ((b q hq).trans (show K ≤ L by
      unfold L; linarith [sq_nonneg K,mul_nonneg hh.le (sq_nonneg ‖p.1-c‖)])) hr.le).trans (by linarith)
  · intro z hz a ha
    have hu := le_csSup sb (show score c z a ∈ s from ⟨z,hz,a,ha,rfl⟩)
    have h₁ : ‖q.2-c‖^2 ≤ K^2 := by gcongr;exact b q hq
    have h₂ : r * (‖q.2-c‖^2 + h*‖p.1-c‖^2) ≤ δ/3 :=
      (mul_le_mul_of_nonneg_left (show ‖q.2-c‖^2 + h*‖p.1-c‖^2 ≤ L by unfold L;linarith) hr.le).trans rl
    have h₃ := transportBound (q.2-c) (p.1-c) (p.2-c) hr hr' hh (ε := δ/3/h)
      (by rw [sub_sub_sub_cancel_right,show (1-r) • (q.2-c) - (p.1-c) = q.1-p.1 by rw [hq'];module];exact ht)
    rw [sub_sub_sub_cancel_right,mul_div_cancel₀ _ hh.ne'] at h₃
    unfold score at hi
    linarith only [hu,hi,h₂,h₃]

lemma radialScore (c y v : E) {r : ℝ} (hr : 0 < r) (k : ℝ) :
    score c (y-r • v,y) (k/r) =
    2*k*⟪y-c,v⟫ - (k*r+k^2)*‖v‖^2 := by
  change k/r * (‖y-c‖^2 - ‖y-r • v-c‖^2) - (k/r)^2 * ‖y-(y-r • v)‖^2 = _
  rw [sub_sub_cancel,sub_right_comm y _ c, norm_sub_sq_real (y-c) (r • v),
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  field_simp
  ring

/-- Reflect the anchor in the opposite direction to the near-maximizer.
Near-maximizers at the two anchors must be close. -/
theorem reflectBound {G : Set (E × E)} {c x y : E} {δ δ' : ℝ}
    (h : Good G c δ x) (h' : Good G (c-(x-c)) δ' y) :
    dist x y ^ 2 ≤ 4*δ + 2*δ' := by
  obtain ⟨r,hr,hx,_,hb⟩ := h
  obtain ⟨s,hs,hy,_,hb'⟩ := h'
  have e := hb _ hy ((1/2)/s) (by positivity)
  have f := hb' _ hx (2/r) (by positivity)
  rw [radialScore c y _ hs] at e
  rw [radialScore _ x _ hr] at f
  let v := x-c
  let w := y-(c-(x-c))
  have eq : ⟪x-(c-(x-c)),x-c⟫ = 2*‖x-c‖^2 := by
    rw [show x-(c-(x-c)) = x-c + (x-c) by abel,
      inner_add_left,real_inner_self_eq_norm_sq];ring
  rw [eq] at f
  have eq' : ⟪y-c,w⟫ = ‖w‖^2 - ⟪w,v⟫ := by
    rw [show y-c = w-v by unfold w v;abel,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm v w]
  change 2*(1/2)*⟪y-c,w⟫ - ((1/2)*s+(1/2)^2)*‖w‖^2 ≤ (1-r)*‖v‖^2 + δ at e
  rw [eq'] at e
  change 2*2*(2*‖v‖^2)-(2*r+2^2)*‖v‖^2 ≤ (1-s)*‖w‖^2+δ' at f
  rw [dist_comm,dist_eq_norm,show y-x = w - (2:ℝ) • v by unfold w v;module,
    norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith only [e,f]

theorem fixed_graph [CompleteSpace E] {G : Set (E × E)} (hg : Moves G) (hc : IsClosed G)
    (hne : G.Nonempty) (hb : Bornology.IsBounded (Prod.snd '' G)) : ∃ x, (x,x) ∈ G := by
  let r (n : ℕ) := ((1:ℝ)/2)^n
  have hr (n) : 0 < r n := by unfold r;positivity
  choose Y hY using fun (n : ℕ) (c : E) => good_exists hg hc hne hb c (sq_pos_of_pos (hr n))
  let C : ℕ → E := Nat.rec 0 (fun n c => c-(Y n c - c))
  let y (n) := Y n (C n)
  have hy (n) : Good G (C n) ((r n)^2) (y n) := hY _ _
  have cs : CauchySeq y := by
    apply cauchySeq_of_le_geometric (1/2) 3 (by norm_num)
    intro n
    have d := reflectBound (hy n) (show Good G (C n-(y n-C n)) ((r (n+1))^2) (y (n+1)) from hy (n+1))
    rw [show r (n+1) = r n * (1/2) by unfold r; rw [pow_succ]] at d
    change dist (y n) (y (n+1)) ≤ 3*r n
    nlinarith [hr n]
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete cs
  choose t ht hg' ht' _ using hy
  have hlim : Tendsto (fun n => t n • (y n-C n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr' : Tendsto r atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact squeeze_zero (fun _ => norm_nonneg _) ht' (by simpa using hr'.pow 2)
  have hc' := (hz.sub hlim).prodMk_nhds hz
  rw [sub_zero] at hc'
  exact ⟨z,hc.mem_of_tendsto hc' (Eventually.of_forall hg')⟩

theorem fixed_point [CompleteSpace E] (C : Set E) (T : E → Set E)
    (hn : C.Nonempty) (hb : Bornology.IsBounded C) (hc : IsClosed C) (hv : Convex ℝ C)
    (ht : ∀ x ∈ C, (T x).Nonempty ∧ IsClosed (T x) ∧ T x ⊆ C)
    (hl : ∀ x ∈ C, ∀ y ∈ C, hausdorffEDist (T x) (T y) ≤ edist x y) :
    ∃ x ∈ C, x ∈ T x := by
  obtain ⟨P,hP,hid,hLip⟩ := projection hn hc hv
  let G := {p : E × E | p.2 ∈ T (P p.1)}
  have hg : Moves G := by
    intro p hp x r hr
    have hr' := dist_nonneg.trans_lt hr
    have u := (hl _ (hP p.1) _ (hP x)).trans_lt (show edist (P p.1) (P x) < ENNReal.ofReal r by
      rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hr'];exact (hLip _ _).trans_lt hr)
    obtain ⟨y,hy,h'⟩ := exists_edist_lt_of_hausdorffEDist_lt (show p.2 ∈ T (P p.1) from hp) u
    rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hr'] at h'
    exact ⟨y,hy,h'⟩
  have hc' : IsClosed G := graph_closed hg (fun x => (ht _ (hP x)).2.1)
  have hn' : G.Nonempty := by
    obtain ⟨y,hy⟩ := (ht _ (hP 0)).1
    exact ⟨(0,y),hy⟩
  have hb' : Bornology.IsBounded (Prod.snd '' G) := by
    apply hb.subset
    rintro _ ⟨p,hp,rfl⟩
    exact (ht _ (hP p.1)).2.2 hp
  obtain ⟨x,hx⟩ := fixed_graph hg hc' hn' hb'
  change x ∈ T (P x) at hx
  have h : x ∈ C := (ht _ (hP x)).2.2 hx
  rw [hid x h] at hx
  exact ⟨x,h,hx⟩

end FP47105
end

theorem OMA.solution : type_of% @OMA.S_mo_47105.main := by
  exact FP47105.fixed_point
