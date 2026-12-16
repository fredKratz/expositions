import OMAStatements.S_mo_473849
-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped Manifold ContDiff Topology MeasureTheory ENNReal
open Set Filter MeasureTheory

namespace DisproofMO473849

/-! ## Section 1: The 3-torus manifold `T3 = UnitAddCircle × UnitAddCircle × UnitAddCircle` -/

abbrev T1 := UnitAddCircle
abbrev T2 := T1 × T1
abbrev T3 := T1 × T1 × T1

noncomputable def e3 : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv := fun ⟨_, _, _⟩ => by simp
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    have h : Continuous (fun p : ℝ × ℝ × ℝ => ![p.1, p.2.1, p.2.2]) :=
      continuous_pi fun i => by fin_cases i <;> fun_prop
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp h
  continuous_invFun := by
    have h0 : Continuous (fun v : EuclideanSpace ℝ (Fin 3) => v 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin 3) => v 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    have h2 : Continuous (fun v : EuclideanSpace ℝ (Fin 3) => v 2) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    exact h0.prodMk (h1.prodMk h2)

@[simp] lemma e3_apply (p : ℝ × ℝ × ℝ) (i : Fin 3) :
    e3 p i = ![p.1, p.2.1, p.2.2] i := by
  fin_cases i <;> rfl

@[simp] lemma e3_apply_zero (p : ℝ × ℝ × ℝ) : e3 p 0 = p.1 := rfl
@[simp] lemma e3_apply_one (p : ℝ × ℝ × ℝ) : e3 p 1 = p.2.1 := rfl
@[simp] lemma e3_apply_two (p : ℝ × ℝ × ℝ) : e3 p 2 = p.2.2 := rfl

@[simp] lemma e3_symm_apply (v : EuclideanSpace ℝ (Fin 3)) :
    e3.symm v = (v 0, v 1, v 2) := rfl

noncomputable def chart1 (a : ℝ) : OpenPartialHomeomorph T1 ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm

@[simp] lemma chart1_symm_apply (a r : ℝ) : (chart1 a).symm r = (r : T1) := rfl

noncomputable def anchor (x : T1) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) - 1 / 2

lemma mem_chart1_source_anchor (x : T1) : x ∈ (chart1 (anchor x)).source := by
  change x ≠ ((anchor x : ℝ) : T1)
  intro hx
  have hsymm : ((AddCircle.equivIco (1 : ℝ) 0 x : ℝ) : T1) = x :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply x
  have h1 : ((AddCircle.equivIco (1 : ℝ) 0 x : ℝ) : T1) = ((anchor x : ℝ) : T1) :=
    hsymm.trans hx
  rw [QuotientAddGroup.eq] at h1
  have hsub : -(AddCircle.equivIco (1 : ℝ) 0 x : ℝ) + anchor x = -(1 / 2 : ℝ) := by
    unfold anchor; ring
  rw [hsub] at h1
  rcases h1 with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have h2 : (2 * k : ℤ) = -1 := by
    have : ((2 * k : ℤ) : ℝ) = (-1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

noncomputable def chart3 (a b c : ℝ) : OpenPartialHomeomorph T3 (EuclideanSpace ℝ (Fin 3)) :=
  ((chart1 a).prod ((chart1 b).prod (chart1 c))).transHomeomorph e3.toHomeomorph

@[simp] lemma chart3_symm_apply (a b c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (chart3 a b c).symm v = (((v 0 : ℝ) : T1), ((v 1 : ℝ) : T1), ((v 2 : ℝ) : T1)) := rfl

@[simp] lemma chart3_apply (a b c : ℝ) (p : T3) :
    chart3 a b c p = e3 (chart1 a p.1, chart1 b p.2.1, chart1 c p.2.2) := rfl

noncomputable instance instChartedSpaceT3 : ChartedSpace (EuclideanSpace ℝ (Fin 3)) T3 where
  atlas := {e | ∃ a b c : ℝ, e = chart3 a b c}
  chartAt p := chart3 (anchor p.1) (anchor p.2.1) (anchor p.2.2)
  mem_chart_source p := by
    change p ∈ (chart1 (anchor p.1)).source ×ˢ
      ((chart1 (anchor p.2.1)).source ×ˢ (chart1 (anchor p.2.2)).source)
    exact ⟨mem_chart1_source_anchor p.1, mem_chart1_source_anchor p.2.1,
      mem_chart1_source_anchor p.2.2⟩
  chart_mem_atlas p := ⟨anchor p.1, anchor p.2.1, anchor p.2.2, rfl⟩

lemma int_eq_of_abs_sub_lt_half {m k : ℤ} (h : |(m : ℝ) - (k : ℝ)| < 1 / 2) : m = k := by
  have h1 : (m : ℝ) - (k : ℝ) < 1 := by linarith [(abs_lt.mp h).2]
  have h2 : (-1 : ℝ) < (m : ℝ) - (k : ℝ) := by linarith [(abs_lt.mp h).1]
  have h1' : m - k < 1 := by exact_mod_cast h1
  have h2' : -1 < m - k := by exact_mod_cast h2
  omega

lemma chart1_coe_sub_mem_int (a b r : ℝ)
    (hr' : (chart1 a).symm r ∈ (chart1 b).source) :
    ∃ k : ℤ, chart1 b ((chart1 a).symm r) = r + (k : ℝ) := by
  have hcoe : ((chart1 b ((chart1 a).symm r) : ℝ) : T1) = (r : T1) :=
    (chart1 b).left_inv hr'
  rw [QuotientAddGroup.eq] at hcoe
  rcases hcoe with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  refine ⟨-k, ?_⟩
  push_cast
  linarith

lemma chart1_trans_locally_add (a b r : ℝ)
    (hr : r ∈ ((chart1 a).symm.trans (chart1 b)).source) :
    ∃ k : ℤ, ∀ᶠ u in 𝓝 r, chart1 b ((chart1 a).symm u) = u + (k : ℝ) := by
  have hopen : IsOpen ((chart1 a).symm.trans (chart1 b)).source :=
    ((chart1 a).symm.trans (chart1 b)).open_source
  obtain ⟨k, hk⟩ := chart1_coe_sub_mem_int a b r hr.2
  refine ⟨k, ?_⟩
  have hcont : ContinuousAt (fun u => chart1 b ((chart1 a).symm u) - u) r := by
    have hc1 : ContinuousAt (fun u => chart1 b ((chart1 a).symm u)) r :=
      ((chart1 a).symm.trans (chart1 b)).continuousOn.continuousAt (hopen.mem_nhds hr)
    exact hc1.sub continuousAt_id
  have hmem : Metric.ball (k : ℝ) (1 / 2) ∈ 𝓝 (chart1 b ((chart1 a).symm r) - r) := by
    rw [hk, add_sub_cancel_left]
    exact Metric.ball_mem_nhds (k : ℝ) (by norm_num)
  filter_upwards [hcont.preimage_mem_nhds hmem, hopen.mem_nhds hr] with u hu hsrc
  obtain ⟨m, hm⟩ := chart1_coe_sub_mem_int a b u hsrc.2
  have hdiff : |(m : ℝ) - (k : ℝ)| < 1 / 2 := by
    change |chart1 b ((chart1 a).symm u) - u - (k : ℝ)| < 1 / 2 at hu
    rw [hm] at hu
    have heq : u + (m : ℝ) - u - (k : ℝ) = (m : ℝ) - (k : ℝ) := by ring
    rwa [heq] at hu
  rw [hm, int_eq_of_abs_sub_lt_half hdiff]

instance instIsManifoldT3 : IsManifold (𝓡 3) ∞ T3 := by
  refine isManifold_of_contDiffOn (𝓡 3) ∞ T3 ?_
  rintro e₁ e₂ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
  intro v hv
  have hv_src : v ∈ ((chart3 a₁ b₁ c₁).symm.trans (chart3 a₂ b₂ c₂)).source := by
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hv
  have hv_split :
      (v 0 ∈ (chart1 a₁).target ∧ v 1 ∈ (chart1 b₁).target ∧ v 2 ∈ (chart1 c₁).target) ∧
      ((v 0 : ℝ) : T1) ∈ (chart1 a₂).source ∧ ((v 1 : ℝ) : T1) ∈ (chart1 b₂).source ∧
        ((v 2 : ℝ) : T1) ∈ (chart1 c₂).source := by
    simpa [chart3, OpenPartialHomeomorph.transHomeomorph, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.prod_target,
      OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target] using hv_src
  obtain ⟨⟨h1t, h2t, h3t⟩, h1s, h2s, h3s⟩ := hv_split
  obtain ⟨k₁, hk₁⟩ := chart1_trans_locally_add a₁ a₂ (v 0) ⟨h1t, h1s⟩
  obtain ⟨k₂, hk₂⟩ := chart1_trans_locally_add b₁ b₂ (v 1) ⟨h2t, h2s⟩
  obtain ⟨k₃, hk₃⟩ := chart1_trans_locally_add c₁ c₂ (v 2) ⟨h3t, h3s⟩
  have hcd : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 3) => w + e3 (k₁, k₂, k₃)) v :=
    contDiffAt_id.add contDiffAt_const
  refine (hcd.congr_of_eventuallyEq ?_).contDiffWithinAt
  have h0 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) => w 0) v :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt
  have h1 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) => w 1) v :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).continuousAt
  have h2 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) => w 2) v :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousAt
  filter_upwards [h0.preimage_mem_nhds hk₁, h1.preimage_mem_nhds hk₂, h2.preimage_mem_nhds hk₃]
    with w hw0 hw1 hw2
  ext i
  fin_cases i
  · change chart1 a₂ ((chart1 a₁).symm (w 0)) = w 0 + (k₁ : ℝ)
    exact hw0
  · change chart1 b₂ ((chart1 b₁).symm (w 1)) = w 1 + (k₂ : ℝ)
    exact hw1
  · change chart1 c₂ ((chart1 c₁).symm (w 2)) = w 2 + (k₃ : ℝ)
    exact hw2

lemma contMDiff_lift_T3 {Φ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {F : ℝ × T3 → T3}
    (hF : ∀ t x y z : ℝ,
      F (t, ((x : T1), (y : T1), (z : T1))) =
        (((Φ (t, x, y, z)).1 : T1), ((Φ (t, x, y, z)).2.1 : T1), ((Φ (t, x, y, z)).2.2 : T1))) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F := by
  intro ⟨t₀, p₀⟩
  rw [contMDiffAt_iff]
  have hF_cont : Continuous F := by
    have hq : Topology.IsQuotientMap (fun q : ℝ × ℝ × ℝ × ℝ =>
        (q.1, ((q.2.1 : T1), (q.2.2.1 : T1), (q.2.2.2 : T1)))) := by
      have h1_open : IsOpenMap ((↑) : ℝ → T1) := QuotientAddGroup.isOpenMap_coe
      have h3_open : IsOpenMap (fun q : ℝ × ℝ × ℝ => ((q.1 : T1), (q.2.1 : T1), (q.2.2 : T1))) :=
        h1_open.prodMap (h1_open.prodMap h1_open)
      have h4_open : IsOpenMap (fun q : ℝ × ℝ × ℝ × ℝ =>
          (q.1, ((q.2.1 : T1), (q.2.2.1 : T1), (q.2.2.2 : T1)))) :=
        IsOpenMap.id.prodMap h3_open
      refine h4_open.isQuotientMap ?_ ?_
      · fun_prop
      · rintro ⟨t, x, y, z⟩
        obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective y
        obtain ⟨z', rfl⟩ := QuotientAddGroup.mk_surjective z
        exact ⟨(t, x', y', z'), rfl⟩
    rw [hq.continuous_iff]
    have heq : (F ∘ fun q : ℝ × ℝ × ℝ × ℝ =>
        (q.1, ((q.2.1 : T1), (q.2.2.1 : T1), (q.2.2.2 : T1)))) =
        fun q => (((Φ q).1 : T1), ((Φ q).2.1 : T1), ((Φ q).2.2 : T1)) := by
      ext ⟨t, x, y, z⟩ <;> simp [hF]
    rw [heq]
    have hΦc := hΦ.continuous
    fun_prop
  refine ⟨hF_cont.continuousAt, ?_⟩
  let c_p : OpenPartialHomeomorph T3 (EuclideanSpace ℝ (Fin 3)) :=
    chartAt (EuclideanSpace ℝ (Fin 3)) p₀
  let c_q : OpenPartialHomeomorph T3 (EuclideanSpace ℝ (Fin 3)) :=
    chartAt (EuclideanSpace ℝ (Fin 3)) (F (t₀, p₀))
  let v₀ : EuclideanSpace ℝ (Fin 3) := c_p p₀
  have hv₀ : v₀ ∈ c_p.target := c_p.map_source (mem_chart_source _ p₀)
  have hFq : F (t₀, p₀) ∈ c_q.source := mem_chart_source _ (F (t₀, p₀))
  have hcp_symm : ∀ w : EuclideanSpace ℝ (Fin 3),
      c_p.symm w = (((w 0 : ℝ) : T1), ((w 1 : ℝ) : T1), ((w 2 : ℝ) : T1)) := fun _ => rfl
  have hcq_symm : ∀ w : EuclideanSpace ℝ (Fin 3),
      c_q.symm w = (((w 0 : ℝ) : T1), ((w 1 : ℝ) : T1), ((w 2 : ℝ) : T1)) := fun _ => rfl
  let ψ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => e3 (Φ (q.1, q.2 0, q.2 1, q.2 2))
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    refine e3.contDiff.comp (hΦ.comp ?_)
    exact contDiff_fst.prodMk (e3.symm.contDiff.comp contDiff_snd)
  have h_in_chart : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (t₀, v₀),
      q.2 ∈ c_p.target ∧ F (q.1, c_p.symm q.2) ∈ c_q.source := by
    have h1 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (t₀, v₀), q.2 ∈ c_p.target :=
      continuousAt_snd.preimage_mem_nhds (c_p.open_target.mem_nhds hv₀)
    have h2 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => F (q.1, c_p.symm q.2))
        (t₀, v₀) := by
      refine hF_cont.continuousAt.comp (continuousAt_fst.prodMk ?_)
      exact ContinuousAt.comp (g := c_p.symm) (f := Prod.snd)
        (c_p.symm.continuousOn.continuousAt (c_p.open_target.mem_nhds hv₀))
        continuousAt_snd
    have h2' : F (t₀, c_p.symm v₀) = F (t₀, p₀) := by
      rw [c_p.left_inv (mem_chart_source _ p₀)]
    have h3 : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (t₀, v₀),
        F (q.1, c_p.symm q.2) ∈ c_q.source := by
      rw [← h2'] at hFq
      exact h2.preimage_mem_nhds (c_q.open_source.mem_nhds hFq)
    exact h1.and h3
  have h_diff_int : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3),
      F (q.1, c_p.symm q.2) ∈ c_q.source →
      ∃ k₁ k₂ k₃ : ℤ, c_q (F (q.1, c_p.symm q.2)) - ψ q = e3 (k₁, k₂, k₃) := by
    intro q hq2
    have hFq' : F (q.1, c_p.symm q.2) =
        (((Φ (q.1, q.2 0, q.2 1, q.2 2)).1 : T1),
         ((Φ (q.1, q.2 0, q.2 1, q.2 2)).2.1 : T1),
         ((Φ (q.1, q.2 0, q.2 1, q.2 2)).2.2 : T1)) := by
      rw [hcp_symm, hF]
    have hinv : (((c_q (F (q.1, c_p.symm q.2)) 0 : ℝ) : T1),
        ((c_q (F (q.1, c_p.symm q.2)) 1 : ℝ) : T1),
        ((c_q (F (q.1, c_p.symm q.2)) 2 : ℝ) : T1)) =
        (((Φ (q.1, q.2 0, q.2 1, q.2 2)).1 : T1),
         ((Φ (q.1, q.2 0, q.2 1, q.2 2)).2.1 : T1),
         ((Φ (q.1, q.2 0, q.2 1, q.2 2)).2.2 : T1)) := by
      rw [← hcq_symm, c_q.left_inv hq2, hFq']
    have h0 : ((c_q (F (q.1, c_p.symm q.2)) 0 : ℝ) : T1) =
        ((Φ (q.1, q.2 0, q.2 1, q.2 2)).1 : T1) := congrArg Prod.fst hinv
    have h1 : ((c_q (F (q.1, c_p.symm q.2)) 1 : ℝ) : T1) =
        ((Φ (q.1, q.2 0, q.2 1, q.2 2)).2.1 : T1) := congrArg (fun x => x.2.1) hinv
    have h2 : ((c_q (F (q.1, c_p.symm q.2)) 2 : ℝ) : T1) =
        ((Φ (q.1, q.2 0, q.2 1, q.2 2)).2.2 : T1) := congrArg (fun x => x.2.2) hinv
    rw [QuotientAddGroup.eq] at h0 h1 h2
    rcases h0 with ⟨k₁, hk₁⟩
    rcases h1 with ⟨k₂, hk₂⟩
    rcases h2 with ⟨k₃, hk₃⟩
    simp only [zsmul_eq_mul, mul_one] at hk₁ hk₂ hk₃
    refine ⟨-k₁, -k₂, -k₃, ?_⟩
    ext i
    fin_cases i
    · change (c_q (F (q.1, c_p.symm q.2)) 0 - (Φ (q.1, q.2 0, q.2 1, q.2 2)).1) = (-k₁ : ℤ)
      push_cast; linarith
    · change (c_q (F (q.1, c_p.symm q.2)) 1 - (Φ (q.1, q.2 0, q.2 1, q.2 2)).2.1) = (-k₂ : ℤ)
      push_cast; linarith
    · change (c_q (F (q.1, c_p.symm q.2)) 2 - (Φ (q.1, q.2 0, q.2 1, q.2 2)).2.2) = (-k₃ : ℤ)
      push_cast; linarith
  obtain ⟨k₁, k₂, k₃, hk₀⟩ := h_diff_int (t₀, v₀) (by rwa [c_p.left_inv (mem_chart_source _ p₀)])
  have h_eq : ∀ᶠ q : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (t₀, v₀),
      c_q (F (q.1, c_p.symm q.2)) = ψ q + e3 (k₁, k₂, k₃) := by
    have hcont_diff : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        c_q (F (q.1, c_p.symm q.2)) - ψ q) (t₀, v₀) := by
      have hc1 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => F (q.1, c_p.symm q.2))
          (t₀, v₀) := by
        refine hF_cont.continuousAt.comp (continuousAt_fst.prodMk ?_)
        exact ContinuousAt.comp (g := c_p.symm) (f := Prod.snd)
          (c_p.symm.continuousOn.continuousAt (c_p.open_target.mem_nhds hv₀))
          continuousAt_snd
      have hc2 : ContinuousAt c_q (F (t₀, c_p.symm v₀)) := by
        rw [c_p.left_inv (mem_chart_source _ p₀)]
        exact c_q.continuousOn.continuousAt (c_q.open_source.mem_nhds hFq)
      exact (ContinuousAt.comp (g := c_q) (f := fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        F (q.1, c_p.symm q.2)) hc2 hc1).sub hψ_smooth.continuous.continuousAt
    have hball : Metric.ball (e3 (k₁, k₂, k₃)) (1 / 2) ∈
        𝓝 (c_q (F (t₀, c_p.symm v₀)) - ψ (t₀, v₀)) := by
      rw [hk₀]
      exact Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [h_in_chart, hcont_diff.preimage_mem_nhds hball] with q ⟨_, hq2⟩ hqball
    obtain ⟨m₁, m₂, m₃, hm⟩ := h_diff_int q hq2
    have hdist : dist (e3 (m₁, m₂, m₃)) (e3 (k₁, k₂, k₃)) < 1 / 2 := by
      simpa [hm] using hqball
    have hcoord : ∀ i : Fin 3, |e3 (m₁, m₂, m₃) i - e3 (k₁, k₂, k₃) i| < 1 / 2 := fun i => by
      have := PiLp.norm_apply_le (e3 (m₁, m₂, m₃) - e3 (k₁, k₂, k₃)) i
      rw [dist_eq_norm] at hdist
      simpa [Real.norm_eq_abs] using this.trans_lt hdist
    have hm1 : m₁ = k₁ := int_eq_of_abs_sub_lt_half (by simpa [e3_apply] using hcoord 0)
    have hm2 : m₂ = k₂ := int_eq_of_abs_sub_lt_half (by simpa [e3_apply] using hcoord 1)
    have hm3 : m₃ = k₃ := int_eq_of_abs_sub_lt_half (by simpa [e3_apply] using hcoord 2)
    rw [hm1, hm2, hm3] at hm
    exact eq_add_of_sub_eq' hm
  have hcd : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ψ q + e3 (k₁, k₂, k₃)) (t₀, v₀) :=
    hψ_smooth.contDiffAt.add contDiffAt_const
  convert (hcd.congr_of_eventuallyEq h_eq).contDiffWithinAt using 1
  · ext ⟨t, w⟩; rfl
  · simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq, c_p, v₀]

lemma mfderiv_lift_T3_ne_zero {Φ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {F : ℝ × T3 → T3}
    (hF : ∀ t x y z : ℝ,
      F (t, ((x : T1), (y : T1), (z : T1))) =
        (((Φ (t, x, y, z)).1 : T1), ((Φ (t, x, y, z)).2.1 : T1), ((Φ (t, x, y, z)).2.2 : T1)))
    (hF0 : ∀ p : T3, F (0, p) = p)
    (hΦ1 : ∀ t x y z : ℝ, (Φ (t, x, y, z)).1 = x + t) (p₀ : T3) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => F (t, p₀)) 0 ≠ 0 := by
  have hmd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F := contMDiff_lift_T3 hΦ hF
  have hmd1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ => F (t, p₀)) :=
    hmd.comp (contMDiff_id.prodMk contMDiff_const)
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => F (t, p₀)) 0 :=
    (hmd1.mdifferentiable (by simp)).mdifferentiableAt
  intro hzero
  let c_p : OpenPartialHomeomorph T3 (EuclideanSpace ℝ (Fin 3)) :=
    chartAt (EuclideanSpace ℝ (Fin 3)) p₀
  let v₀ : EuclideanSpace ℝ (Fin 3) := c_p p₀
  have hcp_symm : ∀ w : EuclideanSpace ℝ (Fin 3),
      c_p.symm w = (((w 0 : ℝ) : T1), ((w 1 : ℝ) : T1), ((w 2 : ℝ) : T1)) := fun _ => rfl
  have hcp_coe : p₀ = (((v₀ 0 : ℝ) : T1), ((v₀ 1 : ℝ) : T1), ((v₀ 2 : ℝ) : T1)) := by
    rw [← hcp_symm, c_p.left_inv (mem_chart_source _ p₀)]
  have hFt : ∀ t : ℝ, (F (t, p₀)).1 = (((v₀ 0 + t : ℝ) : T1)) := fun t => by
    conv_lhs => rw [hcp_coe, hF, hΦ1]
  have h_in_src : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), F (t, p₀) ∈ c_p.source := by
    have hc : ContinuousAt (fun t : ℝ => F (t, p₀)) 0 := hmd1.continuous.continuousAt
    have hsrc : c_p.source ∈ 𝓝 (F (0, p₀)) := by
      rw [hF0 p₀]; exact c_p.open_source.mem_nhds (mem_chart_source _ p₀)
    exact hc.preimage_mem_nhds hsrc
  have h_coord0 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), c_p (F (t, p₀)) 0 = v₀ 0 + t := by
    have hcont0 : ContinuousAt (fun t : ℝ => c_p (F (t, p₀)) 0 - (v₀ 0 + t)) 0 := by
      have hc1 : ContinuousAt (fun t : ℝ => c_p (F (t, p₀))) 0 := by
        have h1 : ContinuousAt c_p (F (0, p₀)) := by
          rw [hF0 p₀]
          exact c_p.continuousOn.continuousAt (c_p.open_source.mem_nhds (mem_chart_source _ p₀))
        exact ContinuousAt.comp (g := c_p) (f := fun t : ℝ => F (t, p₀)) h1
          hmd1.continuous.continuousAt
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.comp hc1).sub
        (continuousAt_const.add continuousAt_id)
    have h0val : c_p (F (0, p₀)) 0 - (v₀ 0 + 0) = 0 := by
      simp [hF0 p₀, v₀]
    have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (c_p (F (0, p₀)) 0 - (v₀ 0 + 0)) := by
      rw [h0val]; exact Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [h_in_src, hcont0.preimage_mem_nhds hball] with t ht hbt
    have hcoe : ((c_p (F (t, p₀)) 0 : ℝ) : T1) = ((v₀ 0 + t : ℝ) : T1) := by
      have hinv : (((c_p (F (t, p₀)) 0 : ℝ) : T1),
          ((c_p (F (t, p₀)) 1 : ℝ) : T1),
          ((c_p (F (t, p₀)) 2 : ℝ) : T1)) = F (t, p₀) := by
        rw [← hcp_symm, c_p.left_inv ht]
      exact (congrArg Prod.fst hinv).trans (hFt t)
    rw [QuotientAddGroup.eq] at hcoe
    rcases hcoe with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk_small : |(k : ℝ) - (0 : ℤ)| < 1 / 2 := by
      have : |c_p (F (t, p₀)) 0 - (v₀ 0 + t)| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hbt
      have heq : c_p (F (t, p₀)) 0 - (v₀ 0 + t) = -(k : ℝ) := by linarith
      rw [heq, abs_neg] at this
      simpa using this
    have hk0 : k = 0 := int_eq_of_abs_sub_lt_half hk_small
    subst hk0
    simp only [Int.cast_zero] at hk
    linarith
  have hderiv : HasDerivAt (fun t : ℝ => c_p (F (t, p₀)) 0) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => v₀ 0 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (v₀ 0)
    exact h1.congr_of_eventuallyEq h_coord0
  have hmf : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => F (t, p₀)) 0 1 = 0 := by
    rw [hzero]; rfl
  simp only [mfderiv, hdiff, ↓reduceIte] at hmf
  have heq : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 3) (0 : ℝ) (fun t : ℝ => F (t, p₀)) =
      fun t : ℝ => c_p (F (t, p₀)) := by
    ext t
    simp [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      chartAt_self_eq, hF0 p₀, c_p]
  have hfw : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 3) (0 : ℝ) (fun t : ℝ => F (t, p₀)))
      (range (𝓘(ℝ, ℝ))) (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) (0 : ℝ)) =
      fderiv ℝ (fun t : ℝ => c_p (F (t, p₀))) 0 := by
    rw [heq]
    simp [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
      chartAt_self_eq, fderivWithin_univ]
  rw [hfw] at hmf
  have hd0 : HasFDerivAt (fun t : ℝ => c_p (F (t, p₀)))
      (fderiv ℝ (fun t : ℝ => c_p (F (t, p₀))) 0) 0 := by
    have hda : DifferentiableWithinAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 3) (0 : ℝ) (fun t : ℝ => F (t, p₀)))
        (range (𝓘(ℝ, ℝ))) (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) (0 : ℝ)) :=
      hdiff.differentiableWithinAt_writtenInExtChartAt
    rw [heq] at hda
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe,
      chartAt_self_eq, range_id, differentiableWithinAt_univ] at hda
    exact hda.hasFDerivAt
  have hproj : HasFDerivAt (fun t : ℝ => c_p (F (t, p₀)) 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
          (fderiv ℝ (fun t : ℝ => c_p (F (t, p₀))) 0))) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).hasFDerivAt.comp 0 hd0
  have h1eq0 : (1 : ℝ) = 0 := by
    have huniq := hderiv.hasFDerivAt.unique hproj
    have happ := congrArg (fun L => L 1) huniq
    have hmf' : (fderiv ℝ (fun t : ℝ => c_p (F (t, p₀))) 0) (1 : ℝ) = 0 := hmf
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      ContinuousLinearMap.comp_apply] at happ
    rw [hmf', map_zero, map_zero] at happ
    exact happ
  norm_num at h1eq0

/-! ## Section 2: Smooth North-South fiber flow on `UnitAddCircle` -/

noncomputable def gFiber (r θ : ℝ) : ℝ :=
  θ - (1 / Real.pi) * Real.arctan
    (Real.sinh r * Real.sin (2 * Real.pi * θ) /
      (Real.cosh r + Real.sinh r * Real.cos (2 * Real.pi * θ)))

lemma cosh_add_sinh_mul_cos_pos (r θ : ℝ) :
    0 < Real.cosh r + Real.sinh r * Real.cos (2 * Real.pi * θ) := by
  have h1 : |Real.sinh r * Real.cos (2 * Real.pi * θ)| ≤ |Real.sinh r| := by
    rw [abs_mul]
    calc |Real.sinh r| * |Real.cos (2 * Real.pi * θ)|
        ≤ |Real.sinh r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |Real.sinh r| := mul_one _
  have h2 : |Real.sinh r| < Real.cosh r := by
    rw [abs_lt, Real.cosh_eq, Real.sinh_eq]
    constructor <;> linarith [Real.exp_pos r, Real.exp_pos (-r)]
  linarith [(abs_le.mp h1).1]

lemma contDiff_gFiber : ContDiff ℝ ∞ (fun p : ℝ × ℝ => gFiber p.1 p.2) := by
  unfold gFiber
  refine contDiff_snd.sub (contDiff_const.mul (Real.contDiff_arctan.comp ?_))
  refine ContDiff.div ?_ ?_ (fun p => (cosh_add_sinh_mul_cos_pos p.1 p.2).ne')
  · exact (Real.contDiff_sinh.comp contDiff_fst).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
  · exact (Real.contDiff_cosh.comp contDiff_fst).add
      ((Real.contDiff_sinh.comp contDiff_fst).mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)))

lemma gFiber_add_one (r θ : ℝ) : gFiber r (θ + 1) = gFiber r θ + 1 := by
  unfold gFiber
  have h1 : 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi := by ring
  rw [h1, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

noncomputable def hFiber (r : ℝ) : T1 → T1 :=
  Function.Periodic.lift (f := fun θ : ℝ => ((gFiber r θ : ℝ) : T1)) (c := (1 : ℝ)) (by
    intro θ
    dsimp only
    rw [gFiber_add_one]
    simp)

lemma hFiber_coe (r θ : ℝ) : hFiber r (θ : T1) = ((gFiber r θ : ℝ) : T1) :=
  Function.Periodic.lift_coe _ _

lemma mobius_denom_ne_zero (r : ℝ) (z : Circle) :
    (Real.sinh r : ℂ) * (z : ℂ) + (Real.cosh r : ℂ) ≠ 0 := by
  intro h
  have h1 : ‖(Real.sinh r : ℂ) * (z : ℂ)‖ = ‖-(Real.cosh r : ℂ)‖ := by
    rw [← eq_neg_of_add_eq_zero_left h]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
    norm_neg] at h1
  have h2 : |Real.sinh r| < Real.cosh r := by
    rw [abs_lt, Real.cosh_eq, Real.sinh_eq]
    constructor <;> linarith [Real.exp_pos r, Real.exp_pos (-r)]
  have h3 : 0 < Real.cosh r := Real.cosh_pos r
  rw [abs_of_pos h3] at h1
  linarith

lemma toCircle_hFiber (r : ℝ) (z : T1) :
    (AddCircle.toCircle (hFiber r z) : ℂ) =
      ((Real.cosh r : ℂ) * (AddCircle.toCircle z : ℂ) + (Real.sinh r : ℂ)) /
      ((Real.sinh r : ℂ) * (AddCircle.toCircle z : ℂ) + (Real.cosh r : ℂ)) := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [hFiber_coe, AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk]
  simp only [div_one, Circle.coe_exp]
  set u : ℝ := Real.cosh r + Real.sinh r * Real.cos (2 * Real.pi * θ)
  set v : ℝ := Real.sinh r * Real.sin (2 * Real.pi * θ)
  have hu : 0 < u := cosh_add_sinh_mul_cos_pos r θ
  set φ : ℝ := Real.arctan (v / u)
  have hg : 2 * Real.pi * gFiber r θ = 2 * Real.pi * θ - 2 * φ := by
    unfold gFiber
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hg]
  have hexp_split :
      Complex.exp (((2 * Real.pi * θ - 2 * φ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((-(φ : ℂ)) * Complex.I) / Complex.exp ((φ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_sub, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp_split]
  set s : ℝ := Real.sqrt (1 + (v / u) ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos φ = s⁻¹ := by
    simpa [φ, s, one_div] using Real.cos_arctan (v / u)
  have hsin : Real.sin φ = (v / u) / s := by
    simpa [φ, s] using Real.sin_arctan (v / u)
  have hexp_p : Complex.exp ((φ : ℂ) * Complex.I) =
      ((u : ℂ) + (v : ℂ) * Complex.I) / ((u * s : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast
    field_simp [huC, hsC]
  have hexp_m : Complex.exp ((-(φ : ℂ)) * Complex.I) =
      ((u : ℂ) - (v : ℂ) * Complex.I) / ((u * s : ℝ) : ℂ) := by
    rw [show (-(φ : ℂ)) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hcos, hsin]
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast
    field_simp [huC, hsC]
    ring
  rw [hexp_p, hexp_m]
  have husC : ((u * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hu hs).ne'
  rw [div_div_div_cancel_right₀ husC]
  have hden_eq : (u : ℂ) + (v : ℂ) * Complex.I =
      (Real.sinh r : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) +
        (Real.cosh r : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [u, v]
    push_cast
    ring
  have hden_ne : (u : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by
    rw [hden_eq]
    simpa [Circle.coe_exp] using mobius_denom_ne_zero r (Circle.exp (2 * Real.pi * θ))
  rw [hden_eq] at hden_ne ⊢
  rw [mul_div_assoc', div_left_inj' hden_ne]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have htrig : ((Real.cos (2 * Real.pi * θ) : ℂ) ^ 2 + (Real.sin (2 * Real.pi * θ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [u, v, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (Real.sinh r : ℂ) * htrig -
    (Real.sinh r : ℂ) * (Real.sin (2 * Real.pi * θ) : ℂ) ^ 2 * hI2

lemma hFiber_zero (z : T1) : hFiber 0 z = z := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [hFiber_coe]
  simp [gFiber]

lemma hFiber_add (r s : ℝ) (z : T1) : hFiber (r + s) z = hFiber r (hFiber s z) := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [toCircle_hFiber (r + s) z, toCircle_hFiber r (hFiber s z), toCircle_hFiber s z]
  set ζ : ℂ := (AddCircle.toCircle z : ℂ)
  have hds : (Real.sinh s : ℂ) * ζ + (Real.cosh s : ℂ) ≠ 0 :=
    mobius_denom_ne_zero s (AddCircle.toCircle z)
  have hdrs : (Real.sinh (r + s) : ℂ) * ζ + (Real.cosh (r + s) : ℂ) ≠ 0 :=
    mobius_denom_ne_zero (r + s) (AddCircle.toCircle z)
  have hcomp_den :
      (Real.sinh r : ℂ) * (((Real.cosh s : ℂ) * ζ + (Real.sinh s : ℂ)) /
        ((Real.sinh s : ℂ) * ζ + (Real.cosh s : ℂ))) + (Real.cosh r : ℂ) ≠ 0 := by
    rw [← toCircle_hFiber s z]
    exact mobius_denom_ne_zero r (AddCircle.toCircle (hFiber s z))
  have hcosh_add : (Real.cosh (r + s) : ℂ) =
      (Real.cosh r : ℂ) * (Real.cosh s : ℂ) + (Real.sinh r : ℂ) * (Real.sinh s : ℂ) := by
    exact_mod_cast Real.cosh_add r s
  have hsinh_add : (Real.sinh (r + s) : ℂ) =
      (Real.sinh r : ℂ) * (Real.cosh s : ℂ) + (Real.cosh r : ℂ) * (Real.sinh s : ℂ) := by
    exact_mod_cast Real.sinh_add r s
  rw [hcosh_add, hsinh_add] at hdrs ⊢
  field_simp [hds, hdrs, hcomp_den]
  ring

lemma toCircle_hFiber_re (s : ℝ) (w : T1) :
    (AddCircle.toCircle (hFiber s w) : ℂ).re =
      ((1 + (AddCircle.toCircle w : ℂ).re) * Real.exp (2 * s) -
        (1 - (AddCircle.toCircle w : ℂ).re) * Real.exp (-2 * s)) /
      ((1 + (AddCircle.toCircle w : ℂ).re) * Real.exp (2 * s) +
        (1 - (AddCircle.toCircle w : ℂ).re) * Real.exp (-2 * s)) := by
  rw [toCircle_hFiber s w, Complex.div_re]
  set ζ : ℂ := (AddCircle.toCircle w : ℂ)
  have hnorm1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h : Complex.normSq ζ = 1 := by
      rw [Complex.normSq_eq_norm_sq]
      change ‖(AddCircle.toCircle w : ℂ)‖ ^ 2 = 1
      rw [Circle.norm_coe]; norm_num
    simpa [Complex.normSq_apply, sq] using h
  have hns : Complex.normSq ((Real.sinh s : ℂ) * ζ + (Real.cosh s : ℂ)) =
      ((1 + ζ.re) * Real.exp (2 * s) + (1 - ζ.re) * Real.exp (-2 * s)) / 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    rw [Real.cosh_eq, Real.sinh_eq]
    have he1 : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [sq, ← Real.exp_add]; ring_nf
    have he2 : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; ring_nf
    rw [← he1, ← he2]
    linear_combination ((Real.exp s - Real.exp (-s)) ^ 2 / 4) * hnorm1
  have hnum :
      (((Real.cosh s : ℂ) * ζ + (Real.sinh s : ℂ)).re *
          ((Real.sinh s : ℂ) * ζ + (Real.cosh s : ℂ)).re +
        ((Real.cosh s : ℂ) * ζ + (Real.sinh s : ℂ)).im *
          ((Real.sinh s : ℂ) * ζ + (Real.cosh s : ℂ)).im) =
      ((1 + ζ.re) * Real.exp (2 * s) - (1 - ζ.re) * Real.exp (-2 * s)) / 2 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    rw [Real.cosh_eq, Real.sinh_eq]
    have he1 : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [sq, ← Real.exp_add]; ring_nf
    have he2 : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; ring_nf
    rw [← he1, ← he2]
    linear_combination ((Real.exp s ^ 2 - Real.exp (-s) ^ 2) / 4) * hnorm1
  rw [← add_div, hnum, hns, div_div_div_cancel_right₀ two_ne_zero]

lemma one_sub_abs_re_toCircle_le (r R : ℝ) (_hR : 0 < R) (hr : R ≤ |r|) (z : T1)
    (hz : |(AddCircle.toCircle (hFiber r z) : ℂ).re| ≤ 1 / 2) :
    0 < 1 - |(AddCircle.toCircle z : ℂ).re| ∧
      1 - |(AddCircle.toCircle z : ℂ).re| ≤ 6 * Real.exp (-4 * R) := by
  set w : T1 := hFiber r z
  have hz_eq : z = hFiber (-r) w := by
    rw [← hFiber_add, neg_add_cancel, hFiber_zero]
  set u : ℝ := (AddCircle.toCircle w : ℂ).re
  have hu_le : |u| ≤ 1 / 2 := hz
  have hu1 : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu_le).1]
  have hu2 : 1 + u ≤ 3 / 2 := by linarith [(abs_le.mp hu_le).2]
  have hu3 : 1 / 2 ≤ 1 - u := by linarith [(abs_le.mp hu_le).2]
  have hu4 : 1 - u ≤ 3 / 2 := by linarith [(abs_le.mp hu_le).1]
  set s : ℝ := -r
  set E : ℝ := Real.exp (2 * s)
  set Ei : ℝ := Real.exp (-2 * s)
  have hE : 0 < E := Real.exp_pos _
  have hEi : 0 < Ei := Real.exp_pos _
  have hD : 0 < (1 + u) * E + (1 - u) * Ei := by positivity
  have hre : (AddCircle.toCircle z : ℂ).re =
      ((1 + u) * E - (1 - u) * Ei) / ((1 + u) * E + (1 - u) * Ei) := by
    rw [hz_eq]; exact toCircle_hFiber_re s w
  have h1sub : 1 - (AddCircle.toCircle z : ℂ).re =
      2 * (1 - u) * Ei / ((1 + u) * E + (1 - u) * Ei) := by
    rw [hre]; field_simp [hD.ne']; ring
  have h1add : 1 + (AddCircle.toCircle z : ℂ).re =
      2 * (1 + u) * E / ((1 + u) * E + (1 - u) * Ei) := by
    rw [hre]; field_simp [hD.ne']; ring
  have hpos1 : 0 < 1 - (AddCircle.toCircle z : ℂ).re := by rw [h1sub]; positivity
  have hpos2 : 0 < 1 + (AddCircle.toCircle z : ℂ).re := by rw [h1add]; positivity
  refine ⟨?_, ?_⟩
  · have : |(AddCircle.toCircle z : ℂ).re| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · rcases le_or_gt 0 s with hs | hs
    · have hsR : R ≤ s := by
        have : |s| = |r| := abs_neg r
        rw [abs_of_nonneg hs] at this
        linarith
      have h1 : 1 - |(AddCircle.toCircle z : ℂ).re| ≤ 1 - (AddCircle.toCircle z : ℂ).re := by
        linarith [le_abs_self (AddCircle.toCircle z : ℂ).re]
      have h2 : 2 * (1 - u) * Ei / ((1 + u) * E + (1 - u) * Ei) ≤
          2 * (3 / 2) * Ei / ((1 / 2) * E) := by
        apply div_le_div₀ (by positivity)
        · nlinarith
        · positivity
        · nlinarith
      have h3 : 2 * (3 / 2) * Ei / ((1 / 2) * E) = 6 * Real.exp (-4 * s) := by
        have hdiv : Ei / E = Real.exp (-4 * s) := by
          simp only [E, Ei, ← Real.exp_sub]; congr 1; ring
        calc 2 * (3 / 2) * Ei / ((1 / 2) * E) = 6 * (Ei / E) := by ring
          _ = 6 * Real.exp (-4 * s) := by rw [hdiv]
      have h4 : Real.exp (-4 * s) ≤ Real.exp (-4 * R) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [h1, h1sub, h2, h3, h4]
    · have hsR : R ≤ -s := by
        have : |s| = |r| := abs_neg r
        rw [abs_of_neg hs] at this
        linarith
      have h1 : 1 - |(AddCircle.toCircle z : ℂ).re| ≤ 1 + (AddCircle.toCircle z : ℂ).re := by
        linarith [neg_le_abs (AddCircle.toCircle z : ℂ).re]
      have h2 : 2 * (1 + u) * E / ((1 + u) * E + (1 - u) * Ei) ≤
          2 * (3 / 2) * E / ((1 / 2) * Ei) := by
        apply div_le_div₀ (by positivity)
        · nlinarith
        · positivity
        · nlinarith
      have h3 : 2 * (3 / 2) * E / ((1 / 2) * Ei) = 6 * Real.exp (4 * s) := by
        have hdiv : E / Ei = Real.exp (4 * s) := by
          simp only [E, Ei, ← Real.exp_sub]; congr 1; ring
        calc 2 * (3 / 2) * E / ((1 / 2) * Ei) = 6 * (E / Ei) := by ring
          _ = 6 * Real.exp (4 * s) := by rw [hdiv]
      have h4 : Real.exp (4 * s) ≤ Real.exp (-4 * R) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [h1, h1add, h2, h3, h4]

/-! ## Section 3: Liouville number `α`, cocycle `cCocycle`, smoothness, and return times -/

def D : ℕ → ℕ
  | 0 => 4
  | k + 1 => (D k) ^ (k + 10)

lemma D_ge_four (k : ℕ) : 4 ≤ D k := by
  induction k with
  | zero => simp [D]
  | succ k ih =>
    simp only [D]
    calc 4 ≤ D k := ih
      _ = (D k) ^ 1 := (pow_one _).symm
      _ ≤ (D k) ^ (k + 10) := Nat.pow_le_pow_right (by omega) (by omega)

lemma D_pos (k : ℕ) : 0 < D k := by linarith [D_ge_four k]

lemma D_pos_real (k : ℕ) : (0 : ℝ) < (D k : ℝ) := by exact_mod_cast D_pos k

lemma D_dvd_succ (k : ℕ) : D k ∣ D (k + 1) := by
  simp only [D]
  exact dvd_pow_self _ (by omega)

lemma D_dvd_of_le {i k : ℕ} (hik : i ≤ k) : D i ∣ D k := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this; exact dvd_refl _
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hik with h | rfl
    · exact dvd_trans (ih h) (D_dvd_succ k)
    · exact dvd_refl _

lemma D_mul_two_le (k : ℕ) : 2 * D k ≤ D (k + 1) := by
  simp only [D]
  have h4 := D_ge_four k
  calc 2 * D k ≤ D k * D k := Nat.mul_le_mul_right _ (by omega)
    _ = (D k) ^ 2 := (sq _).symm
    _ ≤ (D k) ^ (k + 10) := Nat.pow_le_pow_right (by omega) (by omega)

lemma D_ge_two_pow_mul (k j : ℕ) : 2 ^ j * D k ≤ D (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc 2 ^ (j + 1) * D k = 2 * (2 ^ j * D k) := by ring
      _ ≤ 2 * D (k + j) := Nat.mul_le_mul_left 2 ih
      _ ≤ D (k + j + 1) := D_mul_two_le (k + j)

lemma D_ge_two_pow (k : ℕ) : 2 ^ k ≤ D k := by
  have h := D_ge_two_pow_mul 0 k
  simp only [zero_add, D] at h
  omega

lemma D_mono {i j : ℕ} (hij : i ≤ j) : D i ≤ D j := by
  have h := D_ge_two_pow_mul i (j - i)
  rw [Nat.add_sub_cancel' hij] at h
  have h1 : 1 ≤ 2 ^ (j - i) := Nat.one_le_pow _ _ (by omega)
  nlinarith

lemma summable_inv_D : Summable (fun i : ℕ => ((D i : ℝ))⁻¹) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    (summable_geometric_two)
  have h : (2 : ℝ) ^ i ≤ (D i : ℝ) := by exact_mod_cast D_ge_two_pow i
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) h

noncomputable def α : ℝ := ∑' i : ℕ, ((D i : ℝ))⁻¹

def mFreq (k : ℕ) : ℕ := D k

def nFreq (k : ℕ) : ℤ := -((∑ i ∈ Finset.range (k + 1), D k / D i : ℕ) : ℤ)

noncomputable def εFreq (k : ℕ) : ℝ := (nFreq k : ℝ) + (mFreq k : ℝ) * α

noncomputable def aAmp (k : ℕ) : ℝ := ((D k : ℝ) ^ (k + 3))⁻¹

lemma tail_inv_D_bounds (k : ℕ) :
    ((D (k + 1) : ℝ))⁻¹ ≤ ∑' j : ℕ, ((D (k + 1 + j) : ℝ))⁻¹ ∧
      ∑' j : ℕ, ((D (k + 1 + j) : ℝ))⁻¹ ≤ 2 * ((D (k + 1) : ℝ))⁻¹ := by
  have hsum : Summable (fun j : ℕ => ((D (k + 1 + j) : ℝ))⁻¹) := by
    have h := (summable_nat_add_iff (k + 1)).mpr summable_inv_D
    have heq : (fun j : ℕ => ((D (k + 1 + j) : ℝ))⁻¹) = (fun j : ℕ => ((D (j + (k + 1)) : ℝ))⁻¹) := by
      ext j; rw [add_comm]
    rwa [heq]
  constructor
  · have h0 := Summable.le_tsum hsum 0 (fun j _ => by positivity)
    simpa only [add_zero] using h0
  · have hbound : ∀ j : ℕ, ((D (k + 1 + j) : ℝ))⁻¹ ≤ ((D (k + 1) : ℝ))⁻¹ * ((1 / 2 : ℝ) ^ j) := by
      intro j
      have h1 : (2 : ℝ) ^ j * (D (k + 1) : ℝ) ≤ (D (k + 1 + j) : ℝ) := by
        exact_mod_cast D_ge_two_pow_mul (k + 1) j
      have h2 : ((D (k + 1 + j) : ℝ))⁻¹ ≤ ((2 : ℝ) ^ j * (D (k + 1) : ℝ))⁻¹ :=
        inv_anti₀ (mul_pos (pow_pos two_pos j) (D_pos_real (k + 1))) h1
      calc ((D (k + 1 + j) : ℝ))⁻¹ ≤ ((2 : ℝ) ^ j * (D (k + 1) : ℝ))⁻¹ := h2
        _ = ((D (k + 1) : ℝ))⁻¹ * ((1 / 2 : ℝ) ^ j) := by
          simp only [one_div, mul_inv, inv_pow]; ring
    calc ∑' j : ℕ, ((D (k + 1 + j) : ℝ))⁻¹
        ≤ ∑' j : ℕ, ((D (k + 1) : ℝ))⁻¹ * ((1 / 2 : ℝ) ^ j) :=
          Summable.tsum_le_tsum hbound hsum (summable_geometric_two.mul_left _)
      _ = ((D (k + 1) : ℝ))⁻¹ * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
      _ = 2 * ((D (k + 1) : ℝ))⁻¹ := by rw [tsum_geometric_two]; ring

lemma epsFreq_eq (k : ℕ) :
    εFreq k = (D k : ℝ) * ∑' j : ℕ, ((D (k + 1 + j) : ℝ))⁻¹ := by
  unfold εFreq nFreq mFreq α
  have hsplit : (∑' i : ℕ, ((D i : ℝ))⁻¹) =
      (∑ i ∈ Finset.range (k + 1), ((D i : ℝ))⁻¹) + ∑' j : ℕ, ((D (k + 1 + j) : ℝ))⁻¹ := by
    have h := summable_inv_D.sum_add_tsum_nat_add (k + 1)
    have hcomm : (∑' j : ℕ, ((D (j + (k + 1)) : ℝ))⁻¹) =
        ∑' j : ℕ, ((D (k + 1 + j) : ℝ))⁻¹ := by
      congr 1; ext j; rw [add_comm]
    rw [← hcomm, h]
  rw [hsplit, mul_add]
  have hfin : (D k : ℝ) * (∑ i ∈ Finset.range (k + 1), ((D i : ℝ))⁻¹) =
      ((∑ i ∈ Finset.range (k + 1), (D k / D i : ℕ) : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_div (D_dvd_of_le hik) (D_pos_real i).ne', div_eq_mul_inv]
  rw [Int.cast_neg, Int.cast_natCast, hfin]
  ring

lemma epsFreq_bounds (k : ℕ) :
    ((D k : ℝ) ^ (k + 9))⁻¹ ≤ εFreq k ∧ εFreq k ≤ 2 * ((D k : ℝ) ^ (k + 9))⁻¹ := by
  rw [epsFreq_eq k]
  obtain ⟨hlo, hhi⟩ := tail_inv_D_bounds k
  have hD : (0 : ℝ) < (D k : ℝ) := D_pos_real k
  have hDk1 : (D (k + 1) : ℝ) = (D k : ℝ) * (D k : ℝ) ^ (k + 9) := by
    have : D (k + 1) = D k * (D k) ^ (k + 9) := by
      simp only [D]
      rw [← pow_succ']
    exact_mod_cast this
  have hsimp : (D k : ℝ) * ((D (k + 1) : ℝ))⁻¹ = ((D k : ℝ) ^ (k + 9))⁻¹ := by
    rw [hDk1, mul_inv, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
  constructor
  · calc ((D k : ℝ) ^ (k + 9))⁻¹ = (D k : ℝ) * ((D (k + 1) : ℝ))⁻¹ := hsimp.symm
      _ ≤ (D k : ℝ) * ∑' j : ℕ, ((D (k + 1 + j) : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hlo hD.le
  · calc (D k : ℝ) * ∑' j : ℕ, ((D (k + 1 + j) : ℝ))⁻¹
        ≤ (D k : ℝ) * (2 * ((D (k + 1) : ℝ))⁻¹) := mul_le_mul_of_nonneg_left hhi hD.le
      _ = 2 * ((D k : ℝ) * ((D (k + 1) : ℝ))⁻¹) := by ring
      _ = 2 * ((D k : ℝ) ^ (k + 9))⁻¹ := by rw [hsimp]

lemma epsFreq_pos (k : ℕ) : 0 < εFreq k :=
  lt_of_lt_of_le (by have := D_pos_real k; positivity) (epsFreq_bounds k).1

lemma epsFreq_lt_one (k : ℕ) : εFreq k < 1 := by
  have hhi := (epsFreq_bounds k).2
  have h4 : (4 : ℝ) ≤ (D k : ℝ) := by exact_mod_cast D_ge_four k
  have hpow : (4 : ℝ) ^ 9 ≤ (D k : ℝ) ^ (k + 9) := by
    calc (4 : ℝ) ^ 9 ≤ (4 : ℝ) ^ (k + 9) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (D k : ℝ) ^ (k + 9) := pow_le_pow_left₀ (by norm_num) h4 _
  have hinv : ((D k : ℝ) ^ (k + 9))⁻¹ ≤ ((4 : ℝ) ^ 9)⁻¹ :=
    inv_anti₀ (by positivity) hpow
  linarith [show 2 * ((4 : ℝ) ^ 9)⁻¹ < 1 by norm_num]

lemma alpha_le_one : α ≤ 1 := by
  unfold α
  have hbound : ∀ i : ℕ, ((D i : ℝ))⁻¹ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by
    intro i
    have h1 : (2 : ℝ) ^ i * 4 ≤ (D i : ℝ) := by
      have := D_ge_two_pow_mul 0 i
      simpa [D] using (Nat.cast_le (α := ℝ)).mpr this
    have h2 : ((D i : ℝ))⁻¹ ≤ ((2 : ℝ) ^ i * 4)⁻¹ := inv_anti₀ (by positivity) h1
    calc ((D i : ℝ))⁻¹ ≤ ((2 : ℝ) ^ i * 4)⁻¹ := h2
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by simp only [one_div, mul_inv, inv_pow]; ring
  calc ∑' i : ℕ, ((D i : ℝ))⁻¹
      ≤ ∑' i : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i :=
        Summable.tsum_le_tsum hbound summable_inv_D (summable_geometric_two.mul_left _)
    _ = (1 / 4 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := tsum_mul_left
    _ = 1 / 2 := by rw [tsum_geometric_two]; norm_num
    _ ≤ 1 := by norm_num

lemma abs_nFreq_le_D (k : ℕ) : |(nFreq k : ℝ)| ≤ (D k : ℝ) := by
  have hpos : (0 : ℝ) ≤ -(nFreq k : ℝ) := by
    unfold nFreq
    rw [Int.cast_neg, neg_neg, Int.cast_natCast]
    exact Nat.cast_nonneg _
  have hle : -(nFreq k : ℝ) ≤ (D k : ℝ) := by
    have he := epsFreq_pos k
    have h1 : (nFreq k : ℝ) + (D k : ℝ) * α = εFreq k := rfl
    have h2 : (D k : ℝ) * α ≤ (D k : ℝ) * 1 := mul_le_mul_of_nonneg_left alpha_le_one (D_pos_real k).le
    linarith
  rw [abs_of_nonpos (by linarith)]
  exact hle

lemma irrational_alpha : Irrational α := by
  rw [irrational_iff_ne_rational]
  intro p q hq hpq
  set qn : ℕ := q.natAbs
  have hqn : 0 < qn := Int.natAbs_pos.mpr hq
  set k : ℕ := 2 * qn + 1
  have hmul_int : ∃ z : ℤ, (qn : ℝ) * εFreq k = (z : ℝ) := by
    rcases Int.natAbs_eq q with hq_eq | hq_eq
    · refine ⟨(qn : ℤ) * nFreq k + (mFreq k : ℤ) * p, ?_⟩
      unfold εFreq
      push_cast
      rw [hpq]
      have hq' : (q : ℝ) = (qn : ℝ) := by
        have : q = (qn : ℤ) := hq_eq
        exact_mod_cast this
      rw [hq']
      have hqn_ne : (qn : ℝ) ≠ 0 := by exact_mod_cast hqn.ne'
      field_simp [hqn_ne]
    · refine ⟨(qn : ℤ) * nFreq k - (mFreq k : ℤ) * p, ?_⟩
      unfold εFreq
      push_cast
      rw [hpq]
      have hq' : (q : ℝ) = -(qn : ℝ) := by
        have : q = -(qn : ℤ) := hq_eq
        exact_mod_cast this
      rw [hq']
      have hqn_ne : (qn : ℝ) ≠ 0 := by exact_mod_cast hqn.ne'
      field_simp [hqn_ne]
      ring
  obtain ⟨z, hz⟩ := hmul_int
  have hpos : (0 : ℝ) < (z : ℝ) := by
    rw [← hz]; exact mul_pos (by exact_mod_cast hqn) (epsFreq_pos k)
  have hlt1 : (z : ℝ) < 1 := by
    rw [← hz]
    have hhi := (epsFreq_bounds k).2
    have hDk : (2 * qn : ℝ) < (D k : ℝ) := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ D k := D_ge_two_pow k
      have h3 : 2 * qn < D k := by omega
      exact_mod_cast h3
    have hpow : (D k : ℝ) ≤ (D k : ℝ) ^ (k + 9) := by
      calc (D k : ℝ) = (D k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (D k : ℝ) ^ (k + 9) := pow_le_pow_right₀ (by have := D_ge_four k; exact_mod_cast (by omega : 1 ≤ D k)) (by omega)
    have hlt : 2 * (qn : ℝ) < (D k : ℝ) ^ (k + 9) := lt_of_lt_of_le (by exact_mod_cast hDk) hpow
    have hmul : (qn : ℝ) * (2 * ((D k : ℝ) ^ (k + 9))⁻¹) < 1 := by
      rw [show (qn : ℝ) * (2 * ((D k : ℝ) ^ (k + 9))⁻¹) = (2 * (qn : ℝ)) / ((D k : ℝ) ^ (k + 9)) by ring]
      exact (div_lt_one (by have := D_pos_real k; positivity)).mpr hlt
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hhi (by positivity)) hmul
  have hz1 : (0 : ℤ) < z := by exact_mod_cast hpos
  have hz2 : z < 1 := by exact_mod_cast hlt1
  omega

noncomputable def cTerm (k : ℕ) (t x y : ℝ) : ℝ :=
  (aAmp k / (2 * Real.pi * εFreq k)) *
    (Real.sin (2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t))) -
      Real.sin (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y)))

lemma cTerm_eq_mul_cos (k : ℕ) (t x y : ℝ) :
    cTerm k t x y =
      (aAmp k / (Real.pi * εFreq k)) * Real.sin (Real.pi * εFreq k * t) *
        Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + Real.pi * εFreq k * t) := by
  unfold cTerm
  rw [Real.sin_sub_sin]
  have h1 :
      (2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t)) -
        2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y)) / 2 =
      Real.pi * εFreq k * t := by
    unfold εFreq; ring
  have h2 :
      (2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t)) +
        2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y)) / 2 =
      2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + Real.pi * εFreq k * t := by
    unfold εFreq; ring
  rw [h1, h2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heps : εFreq k ≠ 0 := (epsFreq_pos k).ne'
  field_simp [hpi, heps]

lemma abs_cTerm_le (k : ℕ) (t x y : ℝ) : |cTerm k t x y| ≤ aAmp k * |t| := by
  unfold cTerm
  rw [abs_mul]
  have hpi_eps : 0 < 2 * Real.pi * εFreq k := mul_pos (mul_pos two_pos Real.pi_pos) (epsFreq_pos k)
  have ha_pos : 0 < aAmp k := by unfold aAmp; exact inv_pos.mpr (pow_pos (D_pos_real k) _)
  have hpos : 0 ≤ aAmp k / (2 * Real.pi * εFreq k) := (div_pos ha_pos hpi_eps).le
  rw [abs_of_nonneg hpos]
  have hsin := Real.abs_sin_sub_sin_le
    (2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t)))
    (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y))
  have hdiff :
      2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t)) -
        2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) =
      2 * Real.pi * εFreq k * t := by
    unfold εFreq; ring
  have hsin' :
      |Real.sin (2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t))) -
        Real.sin (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y))| ≤
      2 * Real.pi * εFreq k * |t| := by
    calc |Real.sin (2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t))) -
            Real.sin (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y))|
        ≤ |2 * Real.pi * εFreq k * t| := by rwa [← hdiff]
      _ = 2 * Real.pi * εFreq k * |t| := by rw [abs_mul, abs_of_pos hpi_eps]
  calc aAmp k / (2 * Real.pi * εFreq k) *
        |Real.sin (2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t))) -
          Real.sin (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y))|
      ≤ aAmp k / (2 * Real.pi * εFreq k) * (2 * Real.pi * εFreq k * |t|) :=
        mul_le_mul_of_nonneg_left hsin' hpos
    _ = aAmp k * |t| := by
        rw [← mul_assoc, div_mul_cancel₀ _ hpi_eps.ne']

lemma summable_aAmp : Summable aAmp := by
  refine Summable.of_nonneg_of_le (fun k => by unfold aAmp; have := D_pos_real k; positivity)
    (fun k => ?_) summable_inv_D
  unfold aAmp
  refine inv_anti₀ (D_pos_real k) ?_
  calc (D k : ℝ) = (D k : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (D k : ℝ) ^ (k + 3) :=
        pow_le_pow_right₀ (by have := D_ge_four k; exact_mod_cast (by omega : 1 ≤ D k)) (by omega)

lemma summable_cTerm (t x y : ℝ) : Summable (fun k => cTerm k t x y) :=
  Summable.of_norm_bounded (summable_aAmp.mul_right |t|) fun k => by
    simpa [Real.norm_eq_abs] using abs_cTerm_le k t x y

noncomputable def cCocycle (t x y : ℝ) : ℝ := ∑' k : ℕ, cTerm k t x y

lemma cCocycle_zero (x y : ℝ) : cCocycle 0 x y = 0 := by
  unfold cCocycle cTerm
  simp

lemma cCocycle_add (t s x y : ℝ) :
    cCocycle (t + s) x y = cCocycle t (x + s) (y + α * s) + cCocycle s x y := by
  unfold cCocycle
  rw [← (summable_cTerm t (x + s) (y + α * s)).tsum_add (summable_cTerm s x y)]
  congr 1; ext k
  unfold cTerm
  have h1 : (nFreq k : ℝ) * (x + (t + s)) + (mFreq k : ℝ) * (y + α * (t + s)) =
      (nFreq k : ℝ) * (x + s + t) + (mFreq k : ℝ) * (y + α * s + α * t) := by ring
  rw [h1]
  ring

lemma cCocycle_periodic_x (t x y : ℝ) : cCocycle t (x + 1) y = cCocycle t x y := by
  unfold cCocycle
  congr 1; ext k
  unfold cTerm
  have h1 : 2 * Real.pi * ((nFreq k : ℝ) * (x + 1 + t) + (mFreq k : ℝ) * (y + α * t)) =
      2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t)) +
        (nFreq k : ℤ) * (2 * Real.pi) := by ring
  have h2 : 2 * Real.pi * ((nFreq k : ℝ) * (x + 1) + (mFreq k : ℝ) * y) =
      2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) +
        (nFreq k : ℤ) * (2 * Real.pi) := by ring
  rw [h1, h2, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma cCocycle_periodic_y (t x y : ℝ) : cCocycle t x (y + 1) = cCocycle t x y := by
  unfold cCocycle
  congr 1; ext k
  unfold cTerm
  have h1 : 2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + 1 + α * t)) =
      2 * Real.pi * ((nFreq k : ℝ) * (x + t) + (mFreq k : ℝ) * (y + α * t)) +
        ((mFreq k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  have h2 : 2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * (y + 1)) =
      2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) +
        ((mFreq k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [h1, h2, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-! ### Smoothness of `cCocycle` via `contDiff_tsum_of_eventually` -/

lemma iteratedDeriv_sin_cases (j : ℕ) :
    iteratedDeriv j Real.sin = Real.sin ∨
    iteratedDeriv j Real.sin = Real.cos ∨
    iteratedDeriv j Real.sin = (fun x => -Real.sin x) ∨
    iteratedDeriv j Real.sin = (fun x => -Real.cos x) := by
  induction j with
  | zero => left; ext x; simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    rcases ih with h | h | h | h
    · right; left; rw [h]; exact Real.deriv_sin
    · right; right; left; rw [h]; ext x; exact Real.deriv_cos
    · right; right; right; rw [h]; ext x
      exact ((Real.hasDerivAt_sin x).neg).deriv
    · left; rw [h]; ext x
      simp

lemma abs_iteratedDeriv_sin_le (j : ℕ) (u : ℝ) : |iteratedDeriv j Real.sin u| ≤ 1 := by
  rcases iteratedDeriv_sin_cases j with h | h | h | h <;> rw [h]
  · exact Real.abs_sin_le_one u
  · exact Real.abs_cos_le_one u
  · simpa using Real.abs_sin_le_one u
  · simpa using Real.abs_cos_le_one u

lemma abs_iteratedDeriv_sin_sub_le (j : ℕ) (u v : ℝ) :
    |iteratedDeriv j Real.sin u - iteratedDeriv j Real.sin v| ≤ |u - v| := by
  rcases iteratedDeriv_sin_cases j with h | h | h | h <;> rw [h]
  · exact Real.abs_sin_sub_sin_le u v
  · exact Real.abs_cos_sub_cos_le u v
  · dsimp only
    rw [show -Real.sin u - -Real.sin v = -(Real.sin u - Real.sin v) by ring, abs_neg]
    exact Real.abs_sin_sub_sin_le u v
  · dsimp only
    rw [show -Real.cos u - -Real.cos v = -(Real.cos u - Real.cos v) by ring, abs_neg]
    exact Real.abs_cos_sub_cos_le u v

lemma abs_prod_sub_prod_le {j : ℕ} (a b M : Fin j → ℝ)
    (ha : ∀ i, |a i| ≤ M i) (hb : ∀ i, |b i| ≤ M i) :
    |∏ i : Fin j, a i - ∏ i : Fin j, b i| ≤
      ∑ i : Fin j, |a i - b i| * ∏ l ∈ Finset.univ.erase i, M l := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : a 0 * ∏ i : Fin j, a i.succ - b 0 * ∏ i : Fin j, b i.succ =
        (a 0 - b 0) * ∏ i : Fin j, a i.succ + b 0 * (∏ i : Fin j, a i.succ - ∏ i : Fin j, b i.succ) := by
      ring
    rw [hsplit]
    have hM_nonneg : ∀ i, 0 ≤ M i := fun i => le_trans (abs_nonneg _) (ha i)
    have hterm1 : |(a 0 - b 0) * ∏ i : Fin j, a i.succ| ≤
        |a 0 - b 0| * ∏ l ∈ Finset.univ.erase (0 : Fin (j + 1)), M l := by
      rw [abs_mul, Finset.abs_prod]
      have hprod_eq : ∏ l ∈ Finset.univ.erase (0 : Fin (j + 1)), M l = ∏ i : Fin j, M i.succ := by
        refine (Finset.prod_bij (fun (i : Fin j) _ => i.succ) (fun i _ => by simp)
          (fun _ _ _ _ h => Fin.succ_injective _ h) ?_ (fun _ _ => rfl)).symm
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        exact ⟨x.pred hx0, Finset.mem_univ _, Fin.succ_pred x hx0⟩
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ha i.succ)) (abs_nonneg _)
    have hterm2 : |b 0 * (∏ i : Fin j, a i.succ - ∏ i : Fin j, b i.succ)| ≤
        ∑ i : Fin j, |a i.succ - b i.succ| * ∏ l ∈ Finset.univ.erase i.succ, M l := by
      rw [abs_mul]
      have hih := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => M i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ)
      calc |b 0| * |∏ i : Fin j, a i.succ - ∏ i : Fin j, b i.succ|
          ≤ M 0 * ∑ i : Fin j, |a i.succ - b i.succ| * ∏ l ∈ Finset.univ.erase i, M l.succ :=
            mul_le_mul (hb 0) hih (abs_nonneg _) (hM_nonneg 0)
        _ = ∑ i : Fin j, |a i.succ - b i.succ| * (M 0 * ∏ l ∈ Finset.univ.erase i, M l.succ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin j, |a i.succ - b i.succ| * ∏ l ∈ Finset.univ.erase i.succ, M l := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            have h0mem : (0 : Fin (j + 1)) ∈ Finset.univ.erase i.succ :=
              Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
            rw [← Finset.mul_prod_erase _ _ h0mem]
            congr 1
            refine (Finset.prod_bij (fun (l : Fin j) _ => l.succ) ?_
              (fun _ _ _ _ h => Fin.succ_injective _ h) ?_ (fun _ _ => rfl))
            · intro l hl
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl ⊢
              exact ⟨Fin.succ_ne_zero l, fun h => hl (Fin.succ_injective _ h)⟩
            · intro x hx
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
              refine ⟨x.pred hx.1, ?_, Fin.succ_pred x hx.1⟩
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              intro h
              apply hx.2
              rw [← Fin.succ_pred x hx.1, h]
    rw [Fin.sum_univ_succ]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

noncomputable def L0 (k : ℕ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (2 * Real.pi * (nFreq k : ℝ)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
  (2 * Real.pi * (mFreq k : ℝ)) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

noncomputable def L1 (k : ℕ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (2 * Real.pi * εFreq k) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) + L0 k

@[simp] lemma L0_apply (k : ℕ) (p : ℝ × ℝ × ℝ) :
    L0 k p = 2 * Real.pi * ((nFreq k : ℝ) * p.2.1 + (mFreq k : ℝ) * p.2.2) := by
  simp [L0]; ring

@[simp] lemma L1_apply (k : ℕ) (p : ℝ × ℝ × ℝ) :
    L1 k p = 2 * Real.pi * ((nFreq k : ℝ) * (p.2.1 + p.1) + (mFreq k : ℝ) * (p.2.2 + α * p.1)) := by
  simp [L1, L0, εFreq]; ring

lemma abs_L0_le (k : ℕ) (p : ℝ × ℝ × ℝ) : |L0 k p| ≤ 20 * (D k : ℝ) * ‖p‖ := by
  rw [L0_apply]
  have hp1 : |p.2.1| ≤ ‖p‖ := by
    calc |p.2.1| = ‖p.2.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖p.2‖ := norm_fst_le p.2
      _ ≤ ‖p‖ := norm_snd_le p
  have hp2 : |p.2.2| ≤ ‖p‖ := by
    calc |p.2.2| = ‖p.2.2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖p.2‖ := norm_snd_le p.2
      _ ≤ ‖p‖ := norm_snd_le p
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hn : |(nFreq k : ℝ)| ≤ (D k : ℝ) := abs_nFreq_le_D k
  calc |2 * Real.pi * ((nFreq k : ℝ) * p.2.1 + (mFreq k : ℝ) * p.2.2)|
      = 2 * Real.pi * |(nFreq k : ℝ) * p.2.1 + (mFreq k : ℝ) * p.2.2| := by
        rw [abs_mul, abs_of_pos (by have := Real.pi_pos; positivity)]
    _ ≤ 2 * Real.pi * (|(nFreq k : ℝ)| * |p.2.1| + |(mFreq k : ℝ)| * |p.2.2|) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ 2 * Real.pi * ((D k : ℝ) * ‖p‖ + (D k : ℝ) * ‖p‖) := by
        have hm : |(mFreq k : ℝ)| = (D k : ℝ) := abs_of_pos (D_pos_real k)
        rw [hm]
        gcongr
    _ = 4 * Real.pi * (D k : ℝ) * ‖p‖ := by ring
    _ ≤ 20 * (D k : ℝ) * ‖p‖ := by
        have hDp : 0 ≤ (D k : ℝ) * ‖p‖ := mul_nonneg (D_pos_real k).le (norm_nonneg p)
        nlinarith

lemma abs_L1_le (k : ℕ) (p : ℝ × ℝ × ℝ) : |L1 k p| ≤ 20 * (D k : ℝ) * ‖p‖ := by
  have hdiff : L1 k p = 2 * Real.pi * εFreq k * p.1 + L0 k p := by
    simp [L1]
  rw [hdiff]
  have hp0 : |p.1| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le p
  have hL0 : |L0 k p| ≤ 4 * Real.pi * (D k : ℝ) * ‖p‖ := by
    rw [L0_apply]
    have hp1 : |p.2.1| ≤ ‖p‖ := le_trans (norm_fst_le p.2) (norm_snd_le p)
    have hp2 : |p.2.2| ≤ ‖p‖ := le_trans (norm_snd_le p.2) (norm_snd_le p)
    calc |2 * Real.pi * ((nFreq k : ℝ) * p.2.1 + (mFreq k : ℝ) * p.2.2)|
        = 2 * Real.pi * |(nFreq k : ℝ) * p.2.1 + (mFreq k : ℝ) * p.2.2| := by
          rw [abs_mul, abs_of_pos (by have := Real.pi_pos; positivity)]
      _ ≤ 2 * Real.pi * (|(nFreq k : ℝ)| * |p.2.1| + |(mFreq k : ℝ)| * |p.2.2|) := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ 2 * Real.pi * ((D k : ℝ) * ‖p‖ + (D k : ℝ) * ‖p‖) := by
          have hm : |(mFreq k : ℝ)| = (D k : ℝ) := abs_of_pos (D_pos_real k)
          rw [hm]
          gcongr
          exact abs_nFreq_le_D k
      _ = 4 * Real.pi * (D k : ℝ) * ‖p‖ := by ring
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have heps : εFreq k < 1 := epsFreq_lt_one k
  have hD1 : (1 : ℝ) ≤ (D k : ℝ) := by have := D_ge_four k; exact_mod_cast (by omega : 1 ≤ D k)
  calc |2 * Real.pi * εFreq k * p.1 + L0 k p|
      ≤ |2 * Real.pi * εFreq k * p.1| + |L0 k p| := abs_add_le _ _
    _ = 2 * Real.pi * εFreq k * |p.1| + |L0 k p| := by
        rw [abs_mul, abs_of_pos (by have := Real.pi_pos; have := epsFreq_pos k; positivity)]
    _ ≤ 2 * Real.pi * 1 * ‖p‖ + 4 * Real.pi * (D k : ℝ) * ‖p‖ := by
        gcongr
    _ ≤ 20 * (D k : ℝ) * ‖p‖ := by
        have hDp : 0 ≤ (D k : ℝ) * ‖p‖ := mul_nonneg (D_pos_real k).le (norm_nonneg p)
        have h1 : 2 * Real.pi * 1 * ‖p‖ ≤ 2 * Real.pi * ((D k : ℝ) * ‖p‖) := by
          have : ‖p‖ ≤ (D k : ℝ) * ‖p‖ := by nlinarith [norm_nonneg p]
          nlinarith [Real.pi_pos]
        nlinarith

lemma norm_iteratedFDeriv_cTerm_le (R : ℝ) (hR : 0 ≤ R) (k j : ℕ)
    (p : ℝ × ℝ × ℝ) (hp : |p.1| ≤ R) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ × ℝ => cTerm k q.1 q.2.1 q.2.2) p‖ ≤
      aAmp k * (R + (j : ℝ)) * (20 * (D k : ℝ)) ^ j := by
  have heq : (fun q : ℝ × ℝ × ℝ => cTerm k q.1 q.2.1 q.2.2) =
      (aAmp k / (2 * Real.pi * εFreq k)) • ((Real.sin ∘ L1 k) - (Real.sin ∘ L0 k)) := by
    ext q; simp [cTerm]
  rw [heq, iteratedFDeriv_const_smul_apply, iteratedFDeriv_sub_apply]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold aAmp; have := D_pos_real k; have := Real.pi_pos; have := epsFreq_pos k; positivity)]
    have hcoeff_pos : 0 < 2 * Real.pi * εFreq k := by have := Real.pi_pos; have := epsFreq_pos k; positivity
    have hbound :
        ‖iteratedFDeriv ℝ j (Real.sin ∘ L1 k) p - iteratedFDeriv ℝ j (Real.sin ∘ L0 k) p‖ ≤
          (2 * Real.pi * εFreq k) * (R + (j : ℝ)) * (20 * (D k : ℝ)) ^ j := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by have := D_pos_real k; positivity) fun v => ?_
      have hv1 : iteratedFDeriv ℝ j (Real.sin ∘ L1 k) p v =
          iteratedDeriv j Real.sin (L1 k p) * ∏ i : Fin j, L1 k (v i) := by
        rw [ContinuousLinearMap.iteratedFDeriv_comp_right (L1 k) (Real.contDiff_sin (n := j)) p le_rfl,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, mul_comm]
      have hv0 : iteratedFDeriv ℝ j (Real.sin ∘ L0 k) p v =
          iteratedDeriv j Real.sin (L0 k p) * ∏ i : Fin j, L0 k (v i) := by
        rw [ContinuousLinearMap.iteratedFDeriv_comp_right (L0 k) (Real.contDiff_sin (n := j)) p le_rfl,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, mul_comm]
      rw [sub_apply, hv1, hv0, Real.norm_eq_abs]
      have hsplit :
          iteratedDeriv j Real.sin (L1 k p) * ∏ i : Fin j, L1 k (v i) -
            iteratedDeriv j Real.sin (L0 k p) * ∏ i : Fin j, L0 k (v i) =
          (iteratedDeriv j Real.sin (L1 k p) - iteratedDeriv j Real.sin (L0 k p)) *
            ∏ i : Fin j, L1 k (v i) +
          iteratedDeriv j Real.sin (L0 k p) *
            (∏ i : Fin j, L1 k (v i) - ∏ i : Fin j, L0 k (v i)) := by ring
      rw [hsplit]
      have hLdiff : ∀ q : ℝ × ℝ × ℝ, L1 k q - L0 k q = 2 * Real.pi * εFreq k * q.1 := fun q => by
        simp [L1]
      have hterm1 :
          |(iteratedDeriv j Real.sin (L1 k p) - iteratedDeriv j Real.sin (L0 k p)) *
            ∏ i : Fin j, L1 k (v i)| ≤
          (2 * Real.pi * εFreq k * R) * ((20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖) := by
        rw [abs_mul, Finset.abs_prod]
        have h1 : |iteratedDeriv j Real.sin (L1 k p) - iteratedDeriv j Real.sin (L0 k p)| ≤
            2 * Real.pi * εFreq k * R := by
          calc |iteratedDeriv j Real.sin (L1 k p) - iteratedDeriv j Real.sin (L0 k p)|
              ≤ |L1 k p - L0 k p| := abs_iteratedDeriv_sin_sub_le j _ _
            _ = |2 * Real.pi * εFreq k * p.1| := by rw [hLdiff p]
            _ = 2 * Real.pi * εFreq k * |p.1| := by rw [abs_mul, abs_of_pos hcoeff_pos]
            _ ≤ 2 * Real.pi * εFreq k * R := mul_le_mul_of_nonneg_left hp hcoeff_pos.le
        have h2 : ∏ i : Fin j, |L1 k (v i)| ≤ (20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖ := by
          calc ∏ i : Fin j, |L1 k (v i)|
              ≤ ∏ i : Fin j, (20 * (D k : ℝ) * ‖v i‖) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => abs_L1_le k (v i))
            _ = (20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      have hterm2 :
          |iteratedDeriv j Real.sin (L0 k p) * (∏ i : Fin j, L1 k (v i) - ∏ i : Fin j, L0 k (v i))| ≤
          (2 * Real.pi * εFreq k * (j : ℝ)) * ((20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖) := by
        rw [abs_mul]
        have hprod := abs_prod_sub_prod_le (fun i => L1 k (v i)) (fun i => L0 k (v i))
          (fun i => 20 * (D k : ℝ) * ‖v i‖)
          (fun i => abs_L1_le k (v i)) (fun i => abs_L0_le k (v i))
        have hsum_le :
            ∑ i : Fin j, |L1 k (v i) - L0 k (v i)| *
              ∏ l ∈ Finset.univ.erase i, (20 * (D k : ℝ) * ‖v l‖) ≤
            (2 * Real.pi * εFreq k * (j : ℝ)) * ((20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖) := by
          have heach : ∀ i : Fin j,
              |L1 k (v i) - L0 k (v i)| * ∏ l ∈ Finset.univ.erase i, (20 * (D k : ℝ) * ‖v l‖) ≤
              (2 * Real.pi * εFreq k) * ((20 * (D k : ℝ)) ^ j * ∏ l : Fin j, ‖v l‖) := by
            intro i
            have hvi : |L1 k (v i) - L0 k (v i)| ≤ 2 * Real.pi * εFreq k * ‖v i‖ := by
              rw [hLdiff (v i), abs_mul, abs_of_pos hcoeff_pos]
              exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_fst_le (v i))
                hcoeff_pos.le
            have herase :
                ∏ l ∈ Finset.univ.erase i, (20 * (D k : ℝ) * ‖v l‖) =
                (20 * (D k : ℝ)) ^ (j - 1) * ∏ l ∈ Finset.univ.erase i, ‖v l‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin]
            have hpow_le : (20 * (D k : ℝ)) ^ (j - 1) ≤ (20 * (D k : ℝ)) ^ j :=
              pow_le_pow_right₀ (by have := D_ge_four k; exact_mod_cast (by omega : 1 ≤ 20 * D k))
                (Nat.sub_le j 1)
            have hprod_v : ‖v i‖ * ∏ l ∈ Finset.univ.erase i, ‖v l‖ = ∏ l : Fin j, ‖v l‖ :=
              Finset.mul_prod_erase Finset.univ (fun l => ‖v l‖) (Finset.mem_univ i)
            calc |L1 k (v i) - L0 k (v i)| * ∏ l ∈ Finset.univ.erase i, (20 * (D k : ℝ) * ‖v l‖)
                ≤ (2 * Real.pi * εFreq k * ‖v i‖) *
                    ((20 * (D k : ℝ)) ^ (j - 1) * ∏ l ∈ Finset.univ.erase i, ‖v l‖) := by
                  rw [herase]
                  exact mul_le_mul_of_nonneg_right hvi (by have := D_pos_real k; positivity)
              _ = (2 * Real.pi * εFreq k) *
                    ((20 * (D k : ℝ)) ^ (j - 1) * (‖v i‖ * ∏ l ∈ Finset.univ.erase i, ‖v l‖)) := by
                  ring
              _ = (2 * Real.pi * εFreq k) * ((20 * (D k : ℝ)) ^ (j - 1) * ∏ l : Fin j, ‖v l‖) := by
                  rw [hprod_v]
              _ ≤ (2 * Real.pi * εFreq k) * ((20 * (D k : ℝ)) ^ j * ∏ l : Fin j, ‖v l‖) := by
                  gcongr
          calc ∑ i : Fin j, |L1 k (v i) - L0 k (v i)| *
                ∏ l ∈ Finset.univ.erase i, (20 * (D k : ℝ) * ‖v l‖)
              ≤ ∑ _i : Fin j, (2 * Real.pi * εFreq k) * ((20 * (D k : ℝ)) ^ j * ∏ l : Fin j, ‖v l‖) :=
                Finset.sum_le_sum fun i _ => heach i
            _ = (2 * Real.pi * εFreq k * (j : ℝ)) * ((20 * (D k : ℝ)) ^ j * ∏ l : Fin j, ‖v l‖) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        calc |iteratedDeriv j Real.sin (L0 k p)| * |∏ i : Fin j, L1 k (v i) - ∏ i : Fin j, L0 k (v i)|
            ≤ 1 * ((2 * Real.pi * εFreq k * (j : ℝ)) * ((20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖)) :=
              mul_le_mul (abs_iteratedDeriv_sin_le j _) (hprod.trans hsum_le) (abs_nonneg _) zero_le_one
          _ = (2 * Real.pi * εFreq k * (j : ℝ)) * ((20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖) := one_mul _
      calc |(iteratedDeriv j Real.sin (L1 k p) - iteratedDeriv j Real.sin (L0 k p)) *
              ∏ i : Fin j, L1 k (v i) +
            iteratedDeriv j Real.sin (L0 k p) *
              (∏ i : Fin j, L1 k (v i) - ∏ i : Fin j, L0 k (v i))|
          ≤ |(iteratedDeriv j Real.sin (L1 k p) - iteratedDeriv j Real.sin (L0 k p)) *
              ∏ i : Fin j, L1 k (v i)| +
            |iteratedDeriv j Real.sin (L0 k p) *
              (∏ i : Fin j, L1 k (v i) - ∏ i : Fin j, L0 k (v i))| := abs_add_le _ _
        _ ≤ (2 * Real.pi * εFreq k * R) * ((20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖) +
            (2 * Real.pi * εFreq k * (j : ℝ)) * ((20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖) :=
          add_le_add hterm1 hterm2
        _ = (2 * Real.pi * εFreq k) * (R + (j : ℝ)) * (20 * (D k : ℝ)) ^ j * ∏ i : Fin j, ‖v i‖ := by
          ring
    calc aAmp k / (2 * Real.pi * εFreq k) *
          ‖iteratedFDeriv ℝ j (Real.sin ∘ L1 k) p - iteratedFDeriv ℝ j (Real.sin ∘ L0 k) p‖
        ≤ aAmp k / (2 * Real.pi * εFreq k) *
            ((2 * Real.pi * εFreq k) * (R + (j : ℝ)) * (20 * (D k : ℝ)) ^ j) :=
          mul_le_mul_of_nonneg_left hbound (by unfold aAmp; have := D_pos_real k; positivity)
      _ = aAmp k * (R + (j : ℝ)) * (20 * (D k : ℝ)) ^ j := by
          have : aAmp k / (2 * Real.pi * εFreq k) *
              (2 * Real.pi * εFreq k * (R + (j : ℝ)) * (20 * (D k : ℝ)) ^ j) =
              (aAmp k / (2 * Real.pi * εFreq k) * (2 * Real.pi * εFreq k)) *
                ((R + (j : ℝ)) * (20 * (D k : ℝ)) ^ j) := by ring
          rw [this, div_mul_cancel₀ _ hcoeff_pos.ne']
          ring
  · exact (Real.contDiff_sin.comp (L1 k).contDiff).contDiffAt
  · exact (Real.contDiff_sin.comp (L0 k).contDiff).contDiffAt
  · exact ((Real.contDiff_sin.comp (L1 k).contDiff).sub (Real.contDiff_sin.comp (L0 k).contDiff)).contDiffAt

lemma contDiff_cTerm (k : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => cTerm k q.1 q.2.1 q.2.2) := by
  have heq : (fun q : ℝ × ℝ × ℝ => cTerm k q.1 q.2.1 q.2.2) =
      fun q => (aAmp k / (2 * Real.pi * εFreq k)) * (Real.sin (L1 k q) - Real.sin (L0 k q)) := by
    ext q; simp [cTerm]
  rw [heq]
  exact contDiff_const.mul ((Real.contDiff_sin.comp (L1 k).contDiff).sub
    (Real.contDiff_sin.comp (L0 k).contDiff))

lemma contDiff_cCocycle : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => cCocycle p.1 p.2.1 p.2.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  set R : ℝ := |p₀.1| + 1
  have hR : 0 < R := by positivity
  let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  let χ3 : (ℝ × ℝ × ℝ) → ℝ := fun q => χ q.1
  have hχ3 : ContDiff ℝ ∞ χ3 := χ.contDiff.comp contDiff_fst
  have hχ3_bound : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ × ℝ × ℝ, ‖iteratedFDeriv ℝ i χ3 q‖ ≤ M := by
    intro i
    have hcont : Continuous (fun t : ℝ => ‖iteratedFDeriv ℝ i χ t‖) :=
      ((χ.contDiff (n := i)).continuous_iteratedFDeriv le_rfl).norm
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) (R + 1)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun q => ?_⟩
    have hcomp : iteratedFDeriv ℝ i χ3 q =
        (iteratedFDeriv ℝ i χ q.1).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) := by
      exact ContinuousLinearMap.iteratedFDeriv_comp_right
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (χ.contDiff (n := i)) q le_rfl
    rw [hcomp]
    have hle1 : ‖(iteratedFDeriv ℝ i χ q.1).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))‖ ≤ ‖iteratedFDeriv ℝ i χ q.1‖ := by
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
          simpa using norm_fst_le v
      calc ‖(iteratedFDeriv ℝ i χ q.1).compContinuousLinearMap
              (fun _ => ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))‖
          ≤ ‖iteratedFDeriv ℝ i χ q.1‖ * ∏ _l : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ i χ q.1‖ * ∏ _l : Fin i, (1 : ℝ) := by gcongr
        _ = ‖iteratedFDeriv ℝ i χ q.1‖ := by simp
    refine hle1.trans ?_
    by_cases hq : q.1 ∈ Metric.closedBall (0 : ℝ) (R + 1)
    · have hq' : ‖iteratedFDeriv ℝ i χ q.1‖ ≤ M := by simpa using hM q.1 hq
      exact hq'.trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ i χ q.1 = 0 := by
        have hnot : q.1 ∉ tsupport χ := by rwa [χ.tsupport_eq]
        have hev : (fun t => χ t) =ᶠ[𝓝 q.1] (fun _ => (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
        simp
      rw [hzero, norm_zero]
      exact le_max_right _ _
  choose M hM_nn hM_le using hχ3_bound
  let C : ℕ → ℝ := fun r =>
    ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * M i * (R + 1 + ((r - i : ℕ) : ℝ)) * (20 : ℝ) ^ (r - i)
  have hC_nn : ∀ r, 0 ≤ C r := fun r =>
    Finset.sum_nonneg fun i _ => by have := hM_nn i; positivity
  have hsum_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => ∑' k : ℕ, χ3 q * cTerm k q.1 q.2.1 q.2.2) := by
    refine contDiff_tsum_of_eventually (N := (⊤ : ℕ∞)) (v := fun r k => C r * ((D k : ℝ))⁻¹) ?_ ?_ ?_
    · intro k
      exact hχ3.mul (contDiff_cTerm k)
    · intro r _
      exact summable_inv_D.mul_left (C r)
    · intro r _
      rw [Filter.eventually_cofinite]
      refine (Set.finite_lt_nat r).subset fun k hk => ?_
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hk
      by_contra hkr
      have hge : r ≤ k := Nat.le_of_not_lt hkr
      rcases hk with ⟨q, hq⟩
      apply not_lt_of_ge _ hq
      by_cases hqball : q.1 ∈ Metric.closedBall (0 : ℝ) (R + 1)
      · have hqabs : |q.1| ≤ R + 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hqball
        have hc_cd := contDiff_cTerm k
        calc ‖iteratedFDeriv ℝ r (fun q : ℝ × ℝ × ℝ => χ3 q * cTerm k q.1 q.2.1 q.2.2) q‖
            ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i χ3 q‖ *
                ‖iteratedFDeriv ℝ (r - i) (fun q : ℝ × ℝ × ℝ => cTerm k q.1 q.2.1 q.2.2) q‖ :=
              norm_iteratedFDeriv_mul_le hχ3 hc_cd q (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))
          _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * M i *
                (aAmp k * (R + 1 + ((r - i : ℕ) : ℝ)) * (20 * (D k : ℝ)) ^ (r - i)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := hM_le i q
              have h2 := norm_iteratedFDeriv_cTerm_le (R + 1) (by linarith) k (r - i) q hqabs
              have hnn : 0 ≤ (r.choose i : ℝ) := Nat.cast_nonneg _
              have hM_nn_i : 0 ≤ M i := hM_nn i
              have hmul_nn : 0 ≤ (r.choose i : ℝ) * M i := mul_nonneg hnn hM_nn_i
              gcongr
          _ ≤ ∑ i ∈ Finset.range (r + 1),
                ((r.choose i : ℝ) * M i * (R + 1 + ((r - i : ℕ) : ℝ)) * (20 : ℝ) ^ (r - i)) *
                  ((D k : ℝ))⁻¹ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [mul_pow]
              have hamp : aAmp k * (D k : ℝ) ^ (r - i) ≤ ((D k : ℝ))⁻¹ := by
                unfold aAmp
                have hle_exp : r - i + 1 ≤ k + 3 := by omega
                have hpow : (D k : ℝ) ^ (r - i) * (D k : ℝ) ≤ (D k : ℝ) ^ (k + 3) := by
                  rw [← pow_succ]
                  exact pow_le_pow_right₀ (by have := D_ge_four k; exact_mod_cast (by omega : 1 ≤ D k))
                    hle_exp
                rw [inv_mul_eq_div, div_le_iff₀ (by have := D_pos_real k; positivity),
                  inv_mul_eq_div, le_div_iff₀ (D_pos_real k)]
                exact hpow
              have hfac : 0 ≤ (r.choose i : ℝ) * M i * (R + 1 + ((r - i : ℕ) : ℝ)) * (20 : ℝ) ^ (r - i) := by
                have := hM_nn i; positivity
              calc (r.choose i : ℝ) * M i * (aAmp k * (R + 1 + ((r - i : ℕ) : ℝ)) * ((20 : ℝ) ^ (r - i) * (D k : ℝ) ^ (r - i)))
                  = ((r.choose i : ℝ) * M i * (R + 1 + ((r - i : ℕ) : ℝ)) * (20 : ℝ) ^ (r - i)) *
                      (aAmp k * (D k : ℝ) ^ (r - i)) := by ring
                _ ≤ ((r.choose i : ℝ) * M i * (R + 1 + ((r - i : ℕ) : ℝ)) * (20 : ℝ) ^ (r - i)) *
                      ((D k : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hamp hfac
          _ = C r * ((D k : ℝ))⁻¹ := by rw [← Finset.sum_mul]
      · have hnot : q.1 ∉ tsupport χ := by rwa [χ.tsupport_eq]
        have hev1 : (fun t => χ t) =ᶠ[𝓝 q.1] (fun _ => (0 : ℝ)) :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        have hev : (fun q : ℝ × ℝ × ℝ => χ3 q * cTerm k q.1 q.2.1 q.2.2) =ᶠ[𝓝 q]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [continuousAt_fst.preimage_mem_nhds hev1] with y hy
          have hy' : χ y.1 = 0 := hy
          simp [χ3, hy']
        rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds]
        simp [mul_nonneg (hC_nn r) (inv_nonneg.mpr (D_pos_real k).le)]
  refine hsum_cd.contDiffAt.congr_of_eventuallyEq ?_
  have hnb : Prod.fst ⁻¹' Metric.ball (0 : ℝ) R ∈ 𝓝 p₀ := by
    have h1 : Metric.ball (0 : ℝ) R ∈ 𝓝 p₀.1 :=
      Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, R])
    exact continuousAt_fst.preimage_mem_nhds h1
  filter_upwards [hnb] with q hq
  have hχ1 : χ3 q = 1 := χ.one_of_mem_closedBall (by
    have hq' : |q.1| < R := by simpa [Metric.mem_ball, Real.dist_eq] using hq
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, χ]
    exact le_of_lt hq')
  simp [cCocycle, hχ1]

/-! ### Return times `tReturn k` and dominant-term decomposition of `cCocycle` -/

noncomputable def NReturn (k : ℕ) : ℕ := ⌊(2 * (D k : ℝ) * εFreq k)⁻¹⌋₊

noncomputable def tReturn (k : ℕ) : ℕ := NReturn k * D k

lemma D_mul_epsFreq_le (k : ℕ) : (D k : ℝ) * εFreq k ≤ 1 / 4 := by
  have hhi := (epsFreq_bounds k).2
  have h4 : (4 : ℝ) ≤ (D k : ℝ) := by exact_mod_cast D_ge_four k
  have hpow : (D k : ℝ) * ((D k : ℝ) ^ (k + 9))⁻¹ = ((D k : ℝ) ^ (k + 8))⁻¹ := by
    rw [show k + 9 = (k + 8) + 1 by omega, pow_succ, mul_inv]
    field_simp [(D_pos_real k).ne']
  have hge8 : (4 : ℝ) ^ 8 ≤ (D k : ℝ) ^ (k + 8) := by
    calc (4 : ℝ) ^ 8 ≤ (4 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (D k : ℝ) ^ (k + 8) := pow_le_pow_left₀ (by norm_num) h4 _
  calc (D k : ℝ) * εFreq k
      ≤ (D k : ℝ) * (2 * ((D k : ℝ) ^ (k + 9))⁻¹) := mul_le_mul_of_nonneg_left hhi (D_pos_real k).le
    _ = 2 * ((D k : ℝ) * ((D k : ℝ) ^ (k + 9))⁻¹) := by ring
    _ = 2 * ((D k : ℝ) ^ (k + 8))⁻¹ := by rw [hpow]
    _ ≤ 2 * ((4 : ℝ) ^ 8)⁻¹ := by gcongr
    _ ≤ 1 / 4 := by norm_num

lemma epsFreq_mul_tReturn_bounds (k : ℕ) :
    1 / 4 ≤ εFreq k * (tReturn k : ℝ) ∧ εFreq k * (tReturn k : ℝ) ≤ 1 / 2 := by
  have hDe : 0 < (D k : ℝ) * εFreq k := mul_pos (D_pos_real k) (epsFreq_pos k)
  have hDne : (D k : ℝ) ≠ 0 := (D_pos_real k).ne'
  have hene : εFreq k ≠ 0 := (epsFreq_pos k).ne'
  have hN_le : (NReturn k : ℝ) ≤ (2 * (D k : ℝ) * εFreq k)⁻¹ :=
    Nat.floor_le (inv_nonneg.mpr (by linarith))
  have hN_gt : (2 * (D k : ℝ) * εFreq k)⁻¹ - 1 < (NReturn k : ℝ) := by
    unfold NReturn
    linarith [Nat.lt_floor_add_one (2 * (D k : ℝ) * εFreq k)⁻¹]
  have ht : εFreq k * (tReturn k : ℝ) = (NReturn k : ℝ) * ((D k : ℝ) * εFreq k) := by
    unfold tReturn; push_cast; ring
  rw [ht]
  constructor
  · have h1 : ((2 * (D k : ℝ) * εFreq k)⁻¹ - 1) * ((D k : ℝ) * εFreq k) =
        1 / 2 - (D k : ℝ) * εFreq k := by
      field_simp [hDne, hene]
    have h2 : ((2 * (D k : ℝ) * εFreq k)⁻¹ - 1) * ((D k : ℝ) * εFreq k) <
        (NReturn k : ℝ) * ((D k : ℝ) * εFreq k) :=
      mul_lt_mul_of_pos_right hN_gt hDe
    linarith [D_mul_epsFreq_le k]
  · calc (NReturn k : ℝ) * ((D k : ℝ) * εFreq k)
        ≤ (2 * (D k : ℝ) * εFreq k)⁻¹ * ((D k : ℝ) * εFreq k) :=
          mul_le_mul_of_nonneg_right hN_le hDe.le
      _ = 1 / 2 := by field_simp [hDne, hene]

lemma tReturn_ge_D (k : ℕ) : (D k : ℝ) ≤ (tReturn k : ℝ) := by
  have h1 := (epsFreq_mul_tReturn_bounds k).1
  have h2 := D_mul_epsFreq_le k
  nlinarith [epsFreq_pos k, D_pos_real k]

lemma alpha_mul_tReturn_dist (k : ℕ) :
    dist (((α * (tReturn k : ℝ) : ℝ)) : T1) 0 ≤ (2 * (D k : ℝ))⁻¹ := by
  have hdecomp : α * (tReturn k : ℝ) =
      ((-((NReturn k : ℤ) * nFreq k) : ℤ) : ℝ) + (NReturn k : ℝ) * εFreq k := by
    unfold tReturn εFreq mFreq
    push_cast
    ring
  have hcoe : (((α * (tReturn k : ℝ) : ℝ)) : T1) = (((NReturn k : ℝ) * εFreq k : ℝ) : T1) := by
    rw [hdecomp, QuotientAddGroup.mk_add]
    have hzero : ((((-((NReturn k : ℤ) * nFreq k) : ℤ) : ℝ)) : T1) = ((0 : ℝ) : T1) := by
      rw [QuotientAddGroup.eq]
      refine ⟨(NReturn k : ℤ) * nFreq k, ?_⟩
      simp
    change ((((-((NReturn k : ℤ) * nFreq k) : ℤ) : ℝ)) : T1) +
        (((NReturn k : ℝ) * εFreq k : ℝ) : T1) = _
    rw [hzero]
    simp
  rw [hcoe]
  have hnorm : dist ((((NReturn k : ℝ) * εFreq k : ℝ)) : T1) 0 ≤ |(NReturn k : ℝ) * εFreq k| := by
    rw [dist_zero_right]
    simpa [Real.norm_eq_abs] using
      (QuotientAddGroup.norm_mk_le_norm (m := (NReturn k : ℝ) * εFreq k)
        (S := AddSubgroup.zmultiples (1 : ℝ)))
  refine hnorm.trans ?_
  rw [abs_of_nonneg (by have := epsFreq_pos k; positivity)]
  have hhi := (epsFreq_mul_tReturn_bounds k).2
  have hD := D_pos_real k
  have hmul : (NReturn k : ℝ) * εFreq k * (D k : ℝ) ≤ 1 / 2 := by
    have : (NReturn k : ℝ) * εFreq k * (D k : ℝ) = εFreq k * (tReturn k : ℝ) := by
      unfold tReturn; push_cast; ring
    linarith
  rw [← le_div_iff₀ hD] at hmul
  simpa [div_eq_mul_inv, mul_inv, mul_comm] using hmul

lemma cCocycle_tReturn_decomp (k : ℕ) :
    ∃ A φ : ℝ,
      ((D k : ℝ) ^ 6) / (4 * Real.pi) ≤ A ∧
      ∀ x y : ℝ,
        |cCocycle (tReturn k) x y -
          A * Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + φ)| ≤
        (D k : ℝ) + 1 := by
  let A : ℝ := (aAmp k / (Real.pi * εFreq k)) * Real.sin (Real.pi * εFreq k * (tReturn k : ℝ))
  let φ : ℝ := Real.pi * εFreq k * (tReturn k : ℝ)
  refine ⟨A, φ, ?_, ?_⟩
  · have hsin : 1 / 2 ≤ Real.sin φ := by
      obtain ⟨hlo, hhi⟩ := epsFreq_mul_tReturn_bounds k
      have h1 : Real.pi / 4 ≤ φ := by simp only [φ]; nlinarith [Real.pi_pos]
      have h2 : φ ≤ Real.pi / 2 := by simp only [φ]; nlinarith [Real.pi_pos]
      have h3 : (2 / Real.pi) * φ ≤ Real.sin φ := Real.mul_le_sin (by linarith [Real.pi_pos]) h2
      have h4 : (2 / Real.pi) * (Real.pi / 4) = 1 / 2 := by field_simp [Real.pi_ne_zero]; ring
      have h5 : (2 / Real.pi) * (Real.pi / 4) ≤ (2 / Real.pi) * φ :=
        mul_le_mul_of_nonneg_left h1 (by have := Real.pi_pos; positivity)
      linarith
    have heps_hi := (epsFreq_bounds k).2
    have hamp_div : ((D k : ℝ) ^ 6) / (2 * Real.pi) ≤ aAmp k / (Real.pi * εFreq k) := by
      unfold aAmp
      have hD := D_pos_real k
      have hpi := Real.pi_pos
      have he := epsFreq_pos k
      have hpow : (D k : ℝ) ^ 6 * (D k : ℝ) ^ (k + 3) = (D k : ℝ) ^ (k + 9) := by
        rw [← pow_add]; congr 1; omega
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (D k : ℝ) ^ 6 * (Real.pi * εFreq k)
          ≤ (D k : ℝ) ^ 6 * (Real.pi * (2 * ((D k : ℝ) ^ (k + 9))⁻¹)) := by gcongr
        _ = ((D k : ℝ) ^ (k + 3))⁻¹ * (2 * Real.pi) := by
            rw [← hpow, mul_inv]
            field_simp [hD.ne', hpi.ne']
    calc ((D k : ℝ) ^ 6) / (4 * Real.pi)
        = (((D k : ℝ) ^ 6) / (2 * Real.pi)) * (1 / 2) := by ring
      _ ≤ (aAmp k / (Real.pi * εFreq k)) * Real.sin φ :=
          mul_le_mul hamp_div hsin (by norm_num) (by unfold aAmp; have := D_pos_real k; have := Real.pi_pos; have := epsFreq_pos k; positivity)
  · intro x y
    have hsplit : cCocycle (tReturn k) x y -
        A * Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + φ) =
        (∑ j ∈ Finset.range k, cTerm j (tReturn k) x y) +
        ∑' j : ℕ, cTerm (k + 1 + j) (tReturn k) x y := by
      unfold cCocycle
      have h1 := (summable_cTerm (tReturn k) x y).sum_add_tsum_nat_add (k + 1)
      rw [← h1, Finset.sum_range_succ, cTerm_eq_mul_cos k (tReturn k) x y]
      simp only [A, φ]
      have hcomm : (∑' j : ℕ, cTerm (j + (k + 1)) (tReturn k) x y) =
          ∑' j : ℕ, cTerm (k + 1 + j) (tReturn k) x y := by
        congr 1; ext j; rw [add_comm]
      rw [hcomm]
      ring
    rw [hsplit]
    have hhead : |∑ j ∈ Finset.range k, cTerm j (tReturn k) x y| ≤ (D k : ℝ) := by
      cases k with
      | zero => simp [D]
      | succ k' =>
        have hterm : ∀ j ∈ Finset.range (k' + 1), |cTerm j (tReturn k'.succ) x y| ≤ (D k' : ℝ) ^ 6 := by
          intro j hj
          have hjk : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [cTerm_eq_mul_cos]
          rw [abs_mul, abs_mul]
          have hpos : 0 ≤ aAmp j / (Real.pi * εFreq j) := by
            unfold aAmp; have := D_pos_real j; have := Real.pi_pos; have := epsFreq_pos j; positivity
          rw [abs_of_nonneg hpos]
          have hamp_le : aAmp j / (Real.pi * εFreq j) ≤ (D j : ℝ) ^ 6 := by
            unfold aAmp
            have hlo := (epsFreq_bounds j).1
            have hpow : (D j : ℝ) ^ 6 * (D j : ℝ) ^ (j + 3) = (D j : ℝ) ^ (j + 9) := by
              rw [← pow_add]; congr 1; omega
            have hD := D_pos_real j
            have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
            rw [div_le_iff₀ (by have := Real.pi_pos; have := epsFreq_pos j; positivity)]
            calc ((D j : ℝ) ^ (j + 3))⁻¹
                = (D j : ℝ) ^ 6 * (1 * ((D j : ℝ) ^ (j + 9))⁻¹) := by
                  rw [← hpow, mul_inv]; field_simp [hD.ne']
              _ ≤ (D j : ℝ) ^ 6 * (Real.pi * εFreq j) := by gcongr
          have hDj : (D j : ℝ) ≤ (D k' : ℝ) := by exact_mod_cast D_mono hjk
          calc aAmp j / (Real.pi * εFreq j) * |Real.sin (Real.pi * εFreq j * (tReturn k'.succ : ℝ))| *
                |Real.cos (2 * Real.pi * ((nFreq j : ℝ) * x + (mFreq j : ℝ) * y) +
                  Real.pi * εFreq j * (tReturn k'.succ : ℝ))|
              ≤ (D j : ℝ) ^ 6 * 1 * 1 := by
                gcongr
                · exact Real.abs_sin_le_one _
                · exact Real.abs_cos_le_one _
            _ = (D j : ℝ) ^ 6 := by ring
            _ ≤ (D k' : ℝ) ^ 6 := pow_le_pow_left₀ (D_pos_real j).le hDj 6
        calc |∑ j ∈ Finset.range (k' + 1), cTerm j (tReturn k'.succ) x y|
            ≤ ∑ j ∈ Finset.range (k' + 1), |cTerm j (tReturn k'.succ) x y| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (k' + 1), (D k' : ℝ) ^ 6 := Finset.sum_le_sum hterm
          _ = ((k' + 1 : ℕ) : ℝ) * (D k' : ℝ) ^ 6 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (D k' : ℝ) * (D k' : ℝ) ^ 6 := by
              have hkD : k' + 1 ≤ D k' := by
                have h1 : k' < 2 ^ k' := Nat.lt_two_pow_self
                have h2 : 2 ^ k' ≤ D k' := D_ge_two_pow k'
                omega
              gcongr
          _ = (D k' : ℝ) ^ 7 := by ring
          _ ≤ (D (k' + 1) : ℝ) := by
              have hle : (D k') ^ 7 ≤ D (k' + 1) := by
                simp only [D]
                exact Nat.pow_le_pow_right (D_pos k') (by omega)
              exact_mod_cast hle
    have htail : |∑' j : ℕ, cTerm (k + 1 + j) (tReturn k) x y| ≤ 1 := by
      have hsum_t : Summable (fun j : ℕ => cTerm (k + 1 + j) (tReturn k) x y) := by
        have h := (summable_nat_add_iff (k + 1)).mpr (summable_cTerm (tReturn k) x y)
        have heq : (fun j : ℕ => cTerm (k + 1 + j) (tReturn k) x y) =
            (fun j : ℕ => cTerm (j + (k + 1)) (tReturn k) x y) := by
          ext j; rw [add_comm]
        rwa [heq]
      have htk_le : (tReturn k : ℝ) ≤ (D (k + 1) : ℝ) := by
        have h1 : (tReturn k : ℝ) ≤ (2 * εFreq k)⁻¹ := by
          have h := (epsFreq_mul_tReturn_bounds k).2
          have he := epsFreq_pos k
          rw [← le_div_iff₀' he] at h
          simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm] using h
        have hlo := (epsFreq_bounds k).1
        have h2 : (2 * εFreq k)⁻¹ ≤ (D k : ℝ) ^ (k + 9) := by
          calc (2 * εFreq k)⁻¹ ≤ (εFreq k)⁻¹ := inv_anti₀ (epsFreq_pos k) (by linarith [epsFreq_pos k])
            _ ≤ (((D k : ℝ) ^ (k + 9))⁻¹)⁻¹ := inv_anti₀ (by have := D_pos_real k; positivity) hlo
            _ = (D k : ℝ) ^ (k + 9) := inv_inv _
        have h3 : (D k : ℝ) ^ (k + 9) ≤ (D (k + 1) : ℝ) := by
          have : (D k) ^ (k + 9) ≤ D (k + 1) := by
            simp only [D]; exact Nat.pow_le_pow_right (D_pos k) (by omega)
          exact_mod_cast this
        linarith
      have hbound : ∀ j : ℕ,
          |cTerm (k + 1 + j) (tReturn k) x y| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
        intro j
        have h1 := abs_cTerm_le (k + 1 + j) (tReturn k) x y
        have htabs : |(tReturn k : ℝ)| = (tReturn k : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [htabs] at h1
        have hDj : (2 : ℝ) ^ j * (D (k + 1) : ℝ) ≤ (D (k + 1 + j) : ℝ) := by
          exact_mod_cast D_ge_two_pow_mul (k + 1) j
        have hamp_le : aAmp (k + 1 + j) * (D (k + 1) : ℝ) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
          unfold aAmp
          have hpow : (D (k + 1 + j) : ℝ) ^ 2 ≤ (D (k + 1 + j) : ℝ) ^ (k + 1 + j + 3) :=
            pow_le_pow_right₀ (by have := D_ge_four (k + 1 + j); exact_mod_cast (by omega : 1 ≤ D (k + 1 + j)))
              (by omega)
          have hinv : ((D (k + 1 + j) : ℝ) ^ (k + 1 + j + 3))⁻¹ ≤ ((D (k + 1 + j) : ℝ) ^ 2)⁻¹ :=
            inv_anti₀ (by have := D_pos_real (k + 1 + j); positivity) hpow
          have h2le : (2 : ℝ) * (2 : ℝ) ^ j * (D (k + 1) : ℝ) ≤ (D (k + 1 + j) : ℝ) ^ 2 := by
            have h4 : (4 : ℝ) ≤ (D (k + 1 + j) : ℝ) := by exact_mod_cast D_ge_four (k + 1 + j)
            nlinarith
          have hinv2 : ((D (k + 1 + j) : ℝ) ^ 2)⁻¹ ≤ ((2 : ℝ) * (2 : ℝ) ^ j * (D (k + 1) : ℝ))⁻¹ :=
            inv_anti₀ (by have := D_pos_real (k + 1); positivity) h2le
          calc ((D (k + 1 + j) : ℝ) ^ (k + 1 + j + 3))⁻¹ * (D (k + 1) : ℝ)
              ≤ ((2 : ℝ) * (2 : ℝ) ^ j * (D (k + 1) : ℝ))⁻¹ * (D (k + 1) : ℝ) :=
                mul_le_mul_of_nonneg_right (hinv.trans hinv2) (D_pos_real (k + 1)).le
            _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
                simp only [one_div, mul_inv, inv_pow]
                field_simp [(D_pos_real (k + 1)).ne']
        exact h1.trans ((mul_le_mul_of_nonneg_left htk_le (by unfold aAmp; have := D_pos_real (k + 1 + j); positivity)).trans hamp_le)
      calc |∑' j : ℕ, cTerm (k + 1 + j) (tReturn k) x y|
          ≤ ∑' j : ℕ, |cTerm (k + 1 + j) (tReturn k) x y| := by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_t.norm
        _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j :=
            Summable.tsum_le_tsum hbound hsum_t.abs (summable_geometric_two.mul_left _)
        _ = (1 / 2 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
        _ = 1 := by rw [tsum_geometric_two]; norm_num
    exact (abs_add_le _ _).trans (add_le_add hhead htail)

/-! ## Section 4: The skew-product flow `ϕFlow` on `T3` and its topological properties -/

lemma cCocycle_add_int_x (t x y : ℝ) (k : ℤ) : cCocycle t (x + k) y = cCocycle t x y := by
  have hp : Function.Periodic (fun u => cCocycle t u y) 1 := fun u => cCocycle_periodic_x t u y
  simpa [mul_one] using hp.int_mul k x

lemma cCocycle_add_int_y (t x y : ℝ) (k : ℤ) : cCocycle t x (y + k) = cCocycle t x y := by
  have hp : Function.Periodic (fun v => cCocycle t x v) 1 := fun v => cCocycle_periodic_y t x v
  simpa [mul_one] using hp.int_mul k y

noncomputable def cT2 (t : ℝ) (q : T2) : ℝ :=
  cCocycle t (AddCircle.equivIco (1 : ℝ) 0 q.1 : ℝ) (AddCircle.equivIco (1 : ℝ) 0 q.2 : ℝ)

@[simp] lemma cT2_mk (t x y : ℝ) : cT2 t ((x : T1), (y : T1)) = cCocycle t x y := by
  unfold cT2
  have hx : (((AddCircle.equivIco (1 : ℝ) 0 (x : T1) : ℝ)) : T1) = (x : T1) :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x : T1)
  have hy : (((AddCircle.equivIco (1 : ℝ) 0 (y : T1) : ℝ)) : T1) = (y : T1) :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (y : T1)
  rw [QuotientAddGroup.eq] at hx hy
  rcases hx with ⟨kx, hkx⟩
  rcases hy with ⟨ky, hky⟩
  simp only [zsmul_eq_mul, mul_one] at hkx hky
  have hx' : (AddCircle.equivIco (1 : ℝ) 0 (x : T1) : ℝ) = x + (-kx : ℤ) := by
    push_cast; linarith
  have hy' : (AddCircle.equivIco (1 : ℝ) 0 (y : T1) : ℝ) = y + (-ky : ℤ) := by
    push_cast; linarith
  rw [hx', hy', cCocycle_add_int_x, cCocycle_add_int_y]

lemma continuous_cT2 (t : ℝ) : Continuous (cT2 t) := by
  have h1_open : IsOpenMap ((↑) : ℝ → T1) := QuotientAddGroup.isOpenMap_coe
  have hq : Topology.IsQuotientMap (fun q : ℝ × ℝ => ((q.1 : T1), (q.2 : T1))) := by
    refine (h1_open.prodMap h1_open).isQuotientMap
      ((AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1)) ?_
    rintro ⟨x, y⟩
    obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨(x', y'), rfl⟩
  rw [hq.continuous_iff]
  have heq : (cT2 t ∘ fun q : ℝ × ℝ => ((q.1 : T1), (q.2 : T1))) =
      (fun p : ℝ × ℝ × ℝ => cCocycle p.1 p.2.1 p.2.2) ∘ (fun q : ℝ × ℝ => (t, q.1, q.2)) := by
    ext ⟨x, y⟩; simp
  rw [heq]
  exact contDiff_cCocycle.continuous.comp (continuous_const.prodMk continuous_id)

noncomputable def ϕFun (t : ℝ) (p : T3) : T3 :=
  (p.1 + (t : T1), p.2.1 + ((α * t : ℝ) : T1), hFiber (cT2 t (p.1, p.2.1)) p.2.2)

noncomputable def ΦLift (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.2.1 + q.1, q.2.2.1 + α * q.1, gFiber (cCocycle q.1 q.2.1 q.2.2.1) q.2.2.2)

lemma contDiff_ΦLift : ContDiff ℝ ∞ ΦLift := by
  unfold ΦLift
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => q.2.1 + q.1) :=
    (contDiff_fst.comp contDiff_snd).add contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1 + α * q.1) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_const.mul contDiff_fst)
  have hproj : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => cCocycle q.1 q.2.1 q.2.2.1) :=
    contDiff_cCocycle.comp (f := fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2.1)) hproj
  have h3 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => gFiber (cCocycle q.1 q.2.1 q.2.2.1) q.2.2.2) :=
    contDiff_gFiber.comp (f := fun q : ℝ × ℝ × ℝ × ℝ => (cCocycle q.1 q.2.1 q.2.2.1, q.2.2.2))
      (hc.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  exact h1.prodMk (h2.prodMk h3)

lemma ϕFun_mk (t x y z : ℝ) :
    ϕFun t ((x : T1), (y : T1), (z : T1)) =
      (((ΦLift (t, x, y, z)).1 : T1), ((ΦLift (t, x, y, z)).2.1 : T1),
        ((ΦLift (t, x, y, z)).2.2 : T1)) := by
  simp only [ϕFun, ΦLift, cT2_mk, hFiber_coe, QuotientAddGroup.mk_add]

lemma ϕFun_zero (p : T3) : ϕFun 0 p = p := by
  rcases p with ⟨x, y, z⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  simp [ϕFun, cCocycle_zero, hFiber_zero]

lemma ϕFun_add (t s : ℝ) (p : T3) : ϕFun (t + s) p = ϕFun t (ϕFun s p) := by
  rcases p with ⟨x, y, z⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  simp only [ϕFun, cT2_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [← QuotientAddGroup.mk_add]; congr 1; ring
  · simp only [← QuotientAddGroup.mk_add]; congr 1; ring
  · simp only [← QuotientAddGroup.mk_add, cT2_mk, ← hFiber_add, cCocycle_add]

lemma contMDiff_ϕFun :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × T3 => ϕFun q.1 q.2) :=
  contMDiff_lift_T3 contDiff_ΦLift (fun t x y z => ϕFun_mk t x y z)

noncomputable def ϕFlow : Flow ℝ T3 where
  toFun := ϕFun
  cont' := contMDiff_ϕFun.continuous
  map_add' := ϕFun_add
  map_zero' := ϕFun_zero

lemma contMDiff_ϕFlow :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × T3 => ϕFlow q.1 q.2) :=
  contMDiff_ϕFun

lemma mfderiv_ϕFlow_ne_zero (p : T3) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => ϕFlow t p) 0 ≠ 0 :=
  mfderiv_lift_T3_ne_zero contDiff_ΦLift (F := fun q : ℝ × T3 => ϕFlow q.1 q.2)
    (fun t x y z => ϕFun_mk t x y z) ϕFun_zero (fun _ _ _ _ => rfl) p

lemma coe_nat_T1 (n : ℕ) : ((n : ℝ) : T1) = 0 := by
  change ((n : ℝ) : T1) = ((0 : ℝ) : T1)
  rw [QuotientAddGroup.eq]
  refine ⟨-(n : ℤ), ?_⟩
  simp

lemma isNonwandering_ϕFlow (p₀ : T3) : OMA.S_mo_473849.IsNonwandering ϕFlow p₀ := by
  intro U hU T
  rcases p₀ with ⟨x₀, y₀, z₀⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y₀
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU
  let B : ℝ := max T (max (2 / r) 10)
  let k : ℕ := Nat.ceil (max B 0) + 1
  have hDk_gt : B < (D k : ℝ) := by
    have h1 : B < (k : ℝ) := by
      calc B ≤ max B 0 := le_max_left _ _
        _ ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
        _ < (k : ℝ) := by simp [k]
    have h2 : (k : ℝ) ≤ (D k : ℝ) := by
      have hk1 : k < 2 ^ k := Nat.lt_two_pow_self
      have hk2 : 2 ^ k ≤ D k := D_ge_two_pow k
      exact_mod_cast (by omega : k ≤ D k)
    exact lt_of_lt_of_le h1 h2
  have hDk_gt_T : T < (D k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hDk_gt
  have hDk_gt_r : 2 / r < (D k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hDk_gt
  have hDk_gt_10 : (10 : ℝ) < (D k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hDk_gt
  have hinv_D_lt : (D k : ℝ)⁻¹ < r / 2 := by
    rw [inv_lt_comm₀ (D_pos_real k) (by positivity)]
    have : (r / 2)⁻¹ = 2 / r := by field_simp [hr_pos.ne']
    rwa [this]
  obtain ⟨A, φ, hA_ge, hdecomp⟩ := cCocycle_tReturn_decomp k
  have hA_gt : (D k : ℝ) + 1 < A := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hD6 : 4 * Real.pi * ((D k : ℝ) + 1) < (D k : ℝ) ^ 6 := by
      have hD2 : (100 : ℝ) < (D k : ℝ) ^ 2 := by nlinarith
      have hD5 : (1000 : ℝ) < (D k : ℝ) ^ 5 := by
        have hD3 : (1000 : ℝ) < (D k : ℝ) ^ 3 := by nlinarith
        have hD5' : (D k : ℝ) ^ 3 ≤ (D k : ℝ) ^ 5 :=
          pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      have hD1 : (D k : ℝ) + 1 < 2 * (D k : ℝ) := by linarith
      have h32 : 4 * Real.pi * ((D k : ℝ) + 1) < 32 * (D k : ℝ) := by
        nlinarith [Real.pi_pos]
      have h32' : 32 * (D k : ℝ) < (D k : ℝ) ^ 5 * (D k : ℝ) := by nlinarith
      have hpow6 : (D k : ℝ) ^ 5 * (D k : ℝ) = (D k : ℝ) ^ 6 := by ring
      linarith
    have hdiv : (D k : ℝ) + 1 < (D k : ℝ) ^ 6 / (4 * Real.pi) := by
      rw [lt_div_iff₀ (by have := Real.pi_pos; positivity)]
      linarith
    exact lt_of_lt_of_le hdiv hA_ge
  let hstep : ℝ := (2 * (D k : ℝ))⁻¹
  let yL : ℝ := y - hstep
  let yR : ℝ := y + hstep
  let θ₀ : ℝ := 2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * yL) + φ
  let qPlus : ℤ := ⌈θ₀ / (2 * Real.pi)⌉
  let qMinus : ℤ := ⌈(θ₀ - Real.pi) / (2 * Real.pi)⌉
  let vPlus : ℝ := yL + (2 * Real.pi * (qPlus : ℝ) - θ₀) / (2 * Real.pi * (D k : ℝ))
  let vMinus : ℝ := yL + (2 * Real.pi * (qMinus : ℝ) + Real.pi - θ₀) / (2 * Real.pi * (D k : ℝ))
  have h2pi_pos : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
  have h2piD_pos : 0 < 2 * Real.pi * (D k : ℝ) := mul_pos h2pi_pos (D_pos_real k)
  have hvPlus_mem : vPlus ∈ Icc yL yR := by
    have hq1 : θ₀ / (2 * Real.pi) ≤ (qPlus : ℝ) := Int.le_ceil _
    have hq2 : (qPlus : ℝ) < θ₀ / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have hd1 : 0 ≤ 2 * Real.pi * (qPlus : ℝ) - θ₀ := by
      have := (div_le_iff₀ h2pi_pos).mp hq1; linarith
    have hd2 : 2 * Real.pi * (qPlus : ℝ) - θ₀ ≤ 2 * Real.pi := by
      have := mul_lt_mul_of_pos_left hq2 h2pi_pos
      have hmul : 2 * Real.pi * (θ₀ / (2 * Real.pi) + 1) = θ₀ + 2 * Real.pi := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hlen : (2 * Real.pi * (qPlus : ℝ) - θ₀) / (2 * Real.pi * (D k : ℝ)) ≤ (D k : ℝ)⁻¹ := by
      rw [div_le_iff₀ h2piD_pos]
      have : (D k : ℝ)⁻¹ * (2 * Real.pi * (D k : ℝ)) = 2 * Real.pi := by
        field_simp [(D_pos_real k).ne']
      linarith
    have hyR : yR = yL + (D k : ℝ)⁻¹ := by
      simp only [yR, yL, hstep]
      field_simp [(D_pos_real k).ne']; ring
    constructor
    · simp only [vPlus]; linarith [div_nonneg hd1 h2piD_pos.le]
    · simp only [vPlus]; rw [hyR]; linarith
  have hvMinus_mem : vMinus ∈ Icc yL yR := by
    have hq1 : (θ₀ - Real.pi) / (2 * Real.pi) ≤ (qMinus : ℝ) := Int.le_ceil _
    have hq2 : (qMinus : ℝ) < (θ₀ - Real.pi) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have hd1 : 0 ≤ 2 * Real.pi * (qMinus : ℝ) + Real.pi - θ₀ := by
      have := (div_le_iff₀ h2pi_pos).mp hq1; linarith
    have hd2 : 2 * Real.pi * (qMinus : ℝ) + Real.pi - θ₀ ≤ 2 * Real.pi := by
      have := mul_lt_mul_of_pos_left hq2 h2pi_pos
      have hmul : 2 * Real.pi * ((θ₀ - Real.pi) / (2 * Real.pi) + 1) = θ₀ + Real.pi := by
        field_simp [Real.pi_ne_zero]; ring
      linarith
    have hlen : (2 * Real.pi * (qMinus : ℝ) + Real.pi - θ₀) / (2 * Real.pi * (D k : ℝ)) ≤ (D k : ℝ)⁻¹ := by
      rw [div_le_iff₀ h2piD_pos]
      have : (D k : ℝ)⁻¹ * (2 * Real.pi * (D k : ℝ)) = 2 * Real.pi := by
        field_simp [(D_pos_real k).ne']
      linarith
    have hyR : yR = yL + (D k : ℝ)⁻¹ := by
      simp only [yR, yL, hstep]
      field_simp [(D_pos_real k).ne']; ring
    constructor
    · simp only [vMinus]; linarith [div_nonneg hd1 h2piD_pos.le]
    · simp only [vMinus]; rw [hyR]; linarith
  have hcos_plus : Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * vPlus) + φ) = 1 := by
    have harg : 2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * vPlus) + φ =
        0 + (qPlus : ℤ) * (2 * Real.pi) := by
      simp only [vPlus, mFreq, θ₀]
      field_simp [Real.pi_ne_zero, (D_pos_real k).ne']
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hcos_minus : Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * vMinus) + φ) = -1 := by
    have harg : 2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * vMinus) + φ =
        Real.pi + (qMinus : ℤ) * (2 * Real.pi) := by
      simp only [vMinus, mFreq, θ₀]
      field_simp [Real.pi_ne_zero, (D_pos_real k).ne']
      ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hF_pos : 0 ≤ cCocycle (tReturn k) x vPlus := by
    have h := hdecomp x vPlus
    rw [hcos_plus, mul_one] at h
    linarith [(abs_le.mp h).1]
  have hF_neg : cCocycle (tReturn k) x vMinus ≤ 0 := by
    have h := hdecomp x vMinus
    rw [hcos_minus, mul_neg_one] at h
    linarith [(abs_le.mp h).2]
  have hF_cont : Continuous (fun v : ℝ => cCocycle (tReturn k) x v) :=
    contDiff_cCocycle.continuous.comp (f := fun v : ℝ => ((tReturn k : ℝ), x, v))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have h0_mem : (0 : ℝ) ∈ uIcc (cCocycle (tReturn k) x vMinus) (cCocycle (tReturn k) x vPlus) := by
    rw [uIcc_of_le (le_trans hF_neg hF_pos)]
    exact ⟨hF_neg, hF_pos⟩
  obtain ⟨vStar, hvStar_mem, hvStar_zero⟩ :=
    intermediate_value_uIcc hF_cont.continuousOn h0_mem
  have hvStar_Icc : vStar ∈ Icc yL yR :=
    uIcc_subset_Icc hvMinus_mem hvPlus_mem hvStar_mem
  have hvStar_dist : |vStar - y| ≤ hstep := by
    rw [abs_le]
    exact ⟨by linarith [hvStar_Icc.1], by linarith [hvStar_Icc.2]⟩
  have hvStar_T1_dist : dist (vStar : T1) (y : T1) ≤ hstep := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact (QuotientAddGroup.norm_mk_le_norm (m := vStar - y)
      (S := AddSubgroup.zmultiples (1 : ℝ))).trans (by simpa [Real.norm_eq_abs] using hvStar_dist)
  let t : ℝ := (tReturn k : ℝ)
  let pStar : T3 := ((x : T1), (vStar : T1), z₀)
  refine ⟨t, lt_of_lt_of_le hDk_gt_T (tReturn_ge_D k), ϕFlow t pStar, ⟨pStar, ?_, rfl⟩, ?_⟩
  · refine hr_ball ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt (by simp [pStar, hr_pos]) ?_
    rw [Prod.dist_eq]
    refine max_lt ?_ (by simp [pStar, hr_pos])
    calc dist (vStar : T1) (y : T1) ≤ hstep := hvStar_T1_dist
      _ ≤ (D k : ℝ)⁻¹ := by
          simp only [hstep]
          exact inv_anti₀ (D_pos_real k) (by linarith [D_pos_real k])
      _ < r / 2 := hinv_D_lt
      _ < r := by linarith
  · refine hr_ball ?_
    have hϕ_eq : ϕFlow t pStar = ((x : T1), (vStar : T1) + ((α * t : ℝ) : T1), z₀) := by
      change ϕFun t pStar = _
      simp only [ϕFun, pStar, t, coe_nat_T1, add_zero, cT2_mk, hvStar_zero, hFiber_zero]
    rw [hϕ_eq, Metric.mem_ball, Prod.dist_eq]
    refine max_lt (by simpa using hr_pos) ?_
    rw [Prod.dist_eq]
    refine max_lt ?_ (by simpa using hr_pos)
    have htri := dist_triangle ((vStar : T1) + ((α * t : ℝ) : T1)) (vStar : T1) (y : T1)
    have hshift : dist ((vStar : T1) + ((α * t : ℝ) : T1)) (vStar : T1) =
        dist (((α * t : ℝ)) : T1) 0 := by
      rw [dist_eq_norm, dist_zero_right, add_sub_cancel_left]
    rw [hshift] at htri
    have hsum_step : hstep + hstep = (D k : ℝ)⁻¹ := by
      simp only [hstep]; field_simp [(D_pos_real k).ne']; ring
    calc dist ((vStar : T1) + ((α * t : ℝ) : T1)) (y : T1)
        ≤ dist (((α * t : ℝ)) : T1) 0 + dist (vStar : T1) (y : T1) := htri
      _ ≤ hstep + hstep := add_le_add (alpha_mul_tReturn_dist k) hvStar_T1_dist
      _ = (D k : ℝ)⁻¹ := hsum_step
      _ < r / 2 := hinv_D_lt
      _ < r := by linarith

/-! ## Section 5: Unique ergodicity on `T2`, measure decay, and disproof -/

lemma denseRange_flow_T2 :
    DenseRange (fun t : ℝ => (((t : ℝ) : T1), ((α * t : ℝ) : T1))) := by
  have h1 : DenseRange (fun n : ℤ => n • (α : T1)) := by
    have := (AddCircle.denseRange_zsmul_coe_iff (a := α) (p := (1 : ℝ))).mpr
      (by simpa using irrational_alpha)
    simpa [QuotientAddGroup.mk_zsmul] using this
  rw [DenseRange, dense_iff_inter_open]
  intro U hU ⟨⟨x, y⟩, hxy⟩
  obtain ⟨V, W, hV, hW, hxV, hyW, hVW⟩ := isOpen_prod_iff.mp hU x y hxy
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  let W' : Set T1 := (fun z : T1 => ((α * x₀ : ℝ) : T1) + z) ⁻¹' W
  have hW'_open : IsOpen W' := hW.preimage (continuous_const_add _)
  have hW'_ne : W'.Nonempty := ⟨y - ((α * x₀ : ℝ) : T1), by simpa [W'] using hyW⟩
  obtain ⟨_, hnW', ⟨n, rfl⟩⟩ := (dense_iff_inter_open.mp h1) W' hW'_open hW'_ne
  refine ⟨(((x₀ + (n : ℝ) : ℝ) : T1), ((α * (x₀ + (n : ℝ)) : ℝ) : T1)), ?_, ⟨x₀ + (n : ℝ), rfl⟩⟩
  refine hVW ⟨?_, ?_⟩
  · have hnt : (((n : ℝ)) : T1) = 0 := by
      change ((n : ℝ) : T1) = ((0 : ℝ) : T1)
      rw [QuotientAddGroup.eq]; refine ⟨-n, by simp⟩
    rw [QuotientAddGroup.mk_add, hnt, add_zero]
    exact hxV
  · have heq : ((α * (x₀ + (n : ℝ)) : ℝ) : T1) = ((α * x₀ : ℝ) : T1) + n • (α : T1) := by
      rw [mul_add, QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      congr 2
      ring
    rw [heq]
    exact hnW'

instance instIsAddHaarMeasureT2 : Measure.IsAddHaarMeasure (volume : Measure T2) := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma unique_ergodic_T2 (ν : Measure T2) [IsProbabilityMeasure ν]
    (hinv : ∀ t : ℝ, MeasurePreserving (fun q : T2 => (q.1 + (t : T1), q.2 + ((α * t : ℝ) : T1))) ν ν) :
    ν = volume := by
  have hleft : Measure.IsAddLeftInvariant ν := by
    refine ⟨fun w => ?_⟩
    have : IsFiniteMeasure (ν.map (w + ·)) :=
      Measure.isFiniteMeasure_map ν (w + ·)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (continuous_const_add w).measurable.aemeasurable f.continuous.aestronglyMeasurable]
    let G : T2 → ℝ := fun u => ∫ q, f (u + q) ∂ν
    have hG_cont : Continuous G := by
      refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ (integrable_const _) ?_
      · intro u; exact (f.continuous.comp (continuous_const_add u)).aestronglyMeasurable
      · intro u; exact Eventually.of_forall fun q => f.norm_coe_le_norm (u + q)
      · exact Eventually.of_forall fun q => f.continuous.comp (continuous_add_const q)
    have hG_eq : ∀ t : ℝ, G (((t : ℝ) : T1), ((α * t : ℝ) : T1)) = ∫ q, f q ∂ν := by
      intro t
      have hcomm : (fun q : T2 => f ((((t : ℝ) : T1), ((α * t : ℝ) : T1)) + q)) =
          fun q : T2 => f (q.1 + (t : T1), q.2 + ((α * t : ℝ) : T1)) := by
        ext ⟨q1, q2⟩
        simp only [Prod.mk_add_mk, add_comm]
      change ∫ q, f ((((t : ℝ) : T1), ((α * t : ℝ) : T1)) + q) ∂ν = ∫ q, f q ∂ν
      rw [hcomm, ← integral_map (by fun_prop : Continuous _).measurable.aemeasurable
        f.continuous.aestronglyMeasurable, (hinv t).map_eq]
    have hG_const : G = fun _ => ∫ q, f q ∂ν := by
      refine hG_cont.ext_on denseRange_flow_T2 continuous_const ?_
      rintro _ ⟨t, rfl⟩
      exact hG_eq t
    exact congrFun hG_const w
  have hsmul : ν = Measure.addHaarScalarFactor ν (volume : Measure T2) • (volume : Measure T2) :=
    Measure.isAddLeftInvariant_eq_smul ν (volume : Measure T2)
  have huniv_vol : (volume : Measure T2) Set.univ = 1 := by
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      UnitAddCircle.measure_univ, mul_one]
  have hsf : Measure.addHaarScalarFactor ν (volume : Measure T2) = 1 := by
    have h1 : ν Set.univ = 1 := measure_univ
    rw [hsmul, Measure.smul_apply, huniv_vol, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  rw [hsmul, hsf, one_smul]

lemma toCircle_mk_re (r : ℝ) :
    (AddCircle.toCircle (r : T1) : ℂ).re = Real.cos (2 * Real.pi * r) := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma volume_abs_re_toCircle_lt_le (η : ℝ) (hη : 0 ≤ η) :
    volume {θ : T1 | |(AddCircle.toCircle θ : ℂ).re| < η} ≤ ENNReal.ofReal η := by
  have hsub : {θ : T1 | |(AddCircle.toCircle θ : ℂ).re| < η} ⊆
      Metric.closedBall ((1 / 4 : ℝ) : T1) (η / 4) ∪
      Metric.closedBall ((3 / 4 : ℝ) : T1) (η / 4) := by
    intro θ hθ
    simp only [Set.mem_ofPred_eq] at hθ
    set x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)
    have hx_mem : x ∈ Ico (0 : ℝ) 1 := by
      simpa [x] using (AddCircle.equivIco (1 : ℝ) 0 θ).2
    have hθ_eq : θ = (x : T1) := ((AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply θ).symm
    have hre : (AddCircle.toCircle θ : ℂ).re = Real.cos (2 * Real.pi * x) := by
      rw [hθ_eq, toCircle_mk_re]
    rw [hre] at hθ
    by_cases hx_half : x ≤ 1 / 2
    · left
      rw [Metric.mem_closedBall, hθ_eq, dist_eq_norm, ← QuotientAddGroup.mk_sub]
      have hu_abs : |x - 1 / 4| ≤ 1 / 4 := by
        rw [abs_le]; constructor <;> linarith [hx_mem.1]
      have hcos_sin : |Real.cos (2 * Real.pi * x)| = Real.sin (2 * Real.pi * |x - 1 / 4|) := by
        have h1 : 2 * Real.pi * x = 2 * Real.pi * (x - 1 / 4) + Real.pi / 2 := by ring
        rw [h1, Real.cos_add_pi_div_two, abs_neg]
        rcases le_or_gt 0 (x - 1 / 4) with hu | hu
        · rw [abs_of_nonneg hu, abs_of_nonneg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; positivity)
            (by nlinarith [Real.pi_pos, (abs_le.mp hu_abs).2])
        · rw [abs_of_neg hu]
          have hneg : 2 * Real.pi * -(x - 1 / 4) = -(2 * Real.pi * (x - 1 / 4)) := by ring
          rw [hneg, Real.sin_neg]
          have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * -(x - 1 / 4)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
              (by nlinarith [Real.pi_pos, (abs_le.mp hu_abs).1])
          rw [hneg, Real.sin_neg] at hsin_nn
          rw [abs_of_nonpos (by linarith)]
      have hmul := Real.mul_le_sin (x := 2 * Real.pi * |x - 1 / 4|)
        (by have := Real.pi_pos; positivity) (by nlinarith [Real.pi_pos])
      have h4u : 2 / Real.pi * (2 * Real.pi * |x - 1 / 4|) = 4 * |x - 1 / 4| := by
        field_simp [Real.pi_ne_zero]; ring
      rw [h4u, ← hcos_sin] at hmul
      exact (QuotientAddGroup.norm_mk_le_norm (m := x - 1 / 4)
        (S := AddSubgroup.zmultiples (1 : ℝ))).trans (by
        rw [Real.norm_eq_abs]; linarith)
    · right
      rw [Metric.mem_closedBall, hθ_eq, dist_eq_norm, ← QuotientAddGroup.mk_sub]
      have hu_abs : |x - 3 / 4| ≤ 1 / 4 := by
        rw [abs_le]; constructor <;> linarith [hx_mem.2]
      have hcos_sin : |Real.cos (2 * Real.pi * x)| = Real.sin (2 * Real.pi * |x - 3 / 4|) := by
        have h1 : 2 * Real.pi * x = (2 * Real.pi * (x - 3 / 4) + Real.pi / 2) + Real.pi := by ring
        rw [h1, Real.cos_add_pi, abs_neg, Real.cos_add_pi_div_two, abs_neg]
        rcases le_or_gt 0 (x - 3 / 4) with hu | hu
        · rw [abs_of_nonneg hu, abs_of_nonneg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; positivity)
            (by nlinarith [Real.pi_pos, (abs_le.mp hu_abs).2])
        · rw [abs_of_neg hu]
          have hneg : 2 * Real.pi * -(x - 3 / 4) = -(2 * Real.pi * (x - 3 / 4)) := by ring
          rw [hneg, Real.sin_neg]
          have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * -(x - 3 / 4)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
              (by nlinarith [Real.pi_pos, (abs_le.mp hu_abs).1])
          rw [hneg, Real.sin_neg] at hsin_nn
          rw [abs_of_nonpos (by linarith)]
      have hmul := Real.mul_le_sin (x := 2 * Real.pi * |x - 3 / 4|)
        (by have := Real.pi_pos; positivity) (by nlinarith [Real.pi_pos])
      have h4u : 2 / Real.pi * (2 * Real.pi * |x - 3 / 4|) = 4 * |x - 3 / 4| := by
        field_simp [Real.pi_ne_zero]; ring
      rw [h4u, ← hcos_sin] at hmul
      exact (QuotientAddGroup.norm_mk_le_norm (m := x - 3 / 4)
        (S := AddSubgroup.zmultiples (1 : ℝ))).trans (by
        rw [Real.norm_eq_abs]; linarith)
  calc volume {θ : T1 | |(AddCircle.toCircle θ : ℂ).re| < η}
      ≤ volume (Metric.closedBall ((1 / 4 : ℝ) : T1) (η / 4) ∪
          Metric.closedBall ((3 / 4 : ℝ) : T1) (η / 4)) := measure_mono hsub
    _ ≤ volume (Metric.closedBall ((1 / 4 : ℝ) : T1) (η / 4)) +
          volume (Metric.closedBall ((3 / 4 : ℝ) : T1) (η / 4)) := measure_union_le _ _
    _ = ENNReal.ofReal (min 1 (2 * (η / 4))) + ENNReal.ofReal (min 1 (2 * (η / 4))) := by
        rw [AddCircle.volume_closedBall, AddCircle.volume_closedBall]
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        gcongr <;> linarith [min_le_right (1 : ℝ) (2 * (η / 4))]
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        ring_nf

lemma measurePreserving_linShift (k : ℕ) (φ : ℝ) :
    MeasurePreserving
      (fun q : T2 => nFreq k • q.1 + mFreq k • q.2 + ((φ / (2 * Real.pi) : ℝ) : T1))
      (volume : Measure T2) (volume : Measure T1) := by
  let f : T2 →+ T1 :=
    { toFun := fun q => nFreq k • q.1 + mFreq k • q.2
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, smul_add]
        abel }
  have hf_cont : Continuous f := by
    change Continuous (fun q : T2 => nFreq k • q.1 + mFreq k • q.2)
    fun_prop
  have hf_surj : Function.Surjective f := by
    intro z
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨(0, ((r / (mFreq k : ℝ) : ℝ) : T1)), ?_⟩
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_zero, zero_add]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    have hm : (mFreq k : ℝ) ≠ 0 := (D_pos_real k).ne'
    field_simp [hm]
  have huniv : (volume : Measure T2) Set.univ = (volume : Measure T1) Set.univ := by
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      UnitAddCircle.measure_univ, mul_one]
  have hf_mp : MeasurePreserving f (volume : Measure T2) (volume : Measure T1) :=
    f.measurePreserving hf_cont hf_surj huniv
  have htr : MeasurePreserving (fun z : T1 => z + ((φ / (2 * Real.pi) : ℝ) : T1))
      (volume : Measure T1) (volume : Measure T1) :=
    measurePreserving_add_right volume _
  exact htr.comp hf_mp

lemma exists_small_cocycle_measure (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ t : ℝ, (volume : Measure T2) {q : T2 | |cT2 t q| < R} < ENNReal.ofReal δ := by
  let B : ℝ := max (32 * (R + 2) / δ) 10
  let k : ℕ := Nat.ceil (max B 0) + 1
  have hDk_gt : B < (D k : ℝ) := by
    have h1 : B < (k : ℝ) := by
      calc B ≤ max B 0 := le_max_left _ _
        _ ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
        _ < (k : ℝ) := by simp [k]
    have h2 : (k : ℝ) ≤ (D k : ℝ) := by
      have hk1 : k < 2 ^ k := Nat.lt_two_pow_self
      have hk2 : 2 ^ k ≤ D k := D_ge_two_pow k
      exact_mod_cast (by omega : k ≤ D k)
    exact lt_of_lt_of_le h1 h2
  have hDk_gt1 : 32 * (R + 2) / δ < (D k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hDk_gt
  have hDk_gt10 : (10 : ℝ) < (D k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hDk_gt
  obtain ⟨A, φ, hA_ge, hdecomp⟩ := cCocycle_tReturn_decomp k
  have hA_pos : 0 < A := lt_of_lt_of_le (by have := D_pos_real k; have := Real.pi_pos; positivity) hA_ge
  let η : ℝ := (R + (D k : ℝ) + 1) / A
  have hη_lt : η < δ / 2 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hD5 : (D k : ℝ) ^ 2 ≤ (D k : ℝ) ^ 6 := by
      have : (D k : ℝ) ^ 2 ≤ (D k : ℝ) ^ 6 :=
        pow_le_pow_right₀ (by linarith) (by omega)
      exact this
    have hR_le : R + (D k : ℝ) + 1 ≤ (R + 2) * (D k : ℝ) := by nlinarith
    have hA_gt2 : 32 * (R + 2) / δ * (D k : ℝ) / (4 * Real.pi) < A := by
      have h1 : 32 * (R + 2) / δ * (D k : ℝ) < (D k : ℝ) ^ 2 := by nlinarith [D_pos_real k]
      have h2 : 32 * (R + 2) / δ * (D k : ℝ) < (D k : ℝ) ^ 6 := lt_of_lt_of_le h1 hD5
      have h3 : 32 * (R + 2) / δ * (D k : ℝ) / (4 * Real.pi) < (D k : ℝ) ^ 6 / (4 * Real.pi) :=
        div_lt_div_of_pos_right h2 (by have := Real.pi_pos; positivity)
      exact lt_of_lt_of_le h3 hA_ge
    have hmul : 2 * (R + (D k : ℝ) + 1) < δ * A := by
      have h4pi : 4 * Real.pi < 16 := by linarith
      have hstep1 : 32 * (R + 2) * (D k : ℝ) / (16 * δ) < A := by
        have hpos_num : 0 < 32 * (R + 2) / δ * (D k : ℝ) := by have := D_pos_real k; positivity
        have hdiv : 32 * (R + 2) / δ * (D k : ℝ) / 16 < 32 * (R + 2) / δ * (D k : ℝ) / (4 * Real.pi) :=
          div_lt_div_of_pos_left hpos_num (by have := Real.pi_pos; positivity) h4pi
        have heq : 32 * (R + 2) / δ * (D k : ℝ) / 16 = 32 * (R + 2) * (D k : ℝ) / (16 * δ) := by
          field_simp [hδ.ne']
        rw [← heq]
        exact hdiv.trans hA_gt2
      have hstep2 : 2 * (R + 2) * (D k : ℝ) / δ < A := by
        have heq : 32 * (R + 2) * (D k : ℝ) / (16 * δ) = 2 * (R + 2) * (D k : ℝ) / δ := by
          field_simp [hδ.ne']; ring
        rwa [heq] at hstep1
      have hstep3 : 2 * (R + 2) * (D k : ℝ) < δ * A := by
        have := (div_lt_iff₀ hδ).mp hstep2; linarith
      linarith
    simp only [η]
    rw [div_lt_div_iff₀ hA_pos two_pos]
    linarith
  let g : T2 → T1 := fun q => nFreq k • q.1 + mFreq k • q.2 + ((φ / (2 * Real.pi) : ℝ) : T1)
  have hg_mp : MeasurePreserving g volume volume := measurePreserving_linShift k φ
  have hsub : {q : T2 | |cT2 (tReturn k) q| < R} ⊆
      g ⁻¹' {θ : T1 | |(AddCircle.toCircle θ : ℂ).re| < η} := by
    intro q hq
    rcases q with ⟨x, y⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    simp only [Set.mem_ofPred_eq, cT2_mk] at hq
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hre_g : (AddCircle.toCircle (g ((x : T1), (y : T1))) : ℂ).re =
        Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + φ) := by
      have hg_mk : g ((x : T1), (y : T1)) =
          ((((nFreq k : ℝ) * x + (mFreq k : ℝ) * y + φ / (2 * Real.pi) : ℝ)) : T1) := by
        simp only [g]
        rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_nsmul,
          ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, zsmul_eq_mul, nsmul_eq_mul]
      rw [hg_mk, toCircle_mk_re]
      have harg : 2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y + φ / (2 * Real.pi)) =
          2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + φ := by
        field_simp [Real.pi_ne_zero]
      rw [harg]
    rw [hre_g]
    have hd := hdecomp x y
    have htri : A * |Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + φ)| <
        R + (D k : ℝ) + 1 := by
      have h1 : |A * Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + φ)| ≤
          |cCocycle (tReturn k) x y| +
          |cCocycle (tReturn k) x y -
            A * Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + φ)| := by
        have := abs_sub_abs_le_abs_sub (A * Real.cos (2 * Real.pi * ((nFreq k : ℝ) * x + (mFreq k : ℝ) * y) + φ))
          (cCocycle (tReturn k) x y)
        rw [abs_sub_comm] at this
        linarith
      rw [abs_mul, abs_of_pos hA_pos] at h1
      linarith
    simp only [η]
    rw [lt_div_iff₀ hA_pos]
    linarith
  have hmeas_set : MeasurableSet {θ : T1 | |(AddCircle.toCircle θ : ℂ).re| < η} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  refine ⟨(tReturn k : ℝ), ?_⟩
  calc volume {q : T2 | |cT2 (tReturn k) q| < R}
      ≤ volume (g ⁻¹' {θ : T1 | |(AddCircle.toCircle θ : ℂ).re| < η}) := measure_mono hsub
    _ = volume {θ : T1 | |(AddCircle.toCircle θ : ℂ).re| < η} := hg_mp.measure_preimage hmeas_set.nullMeasurableSet
    _ ≤ ENNReal.ofReal η := volume_abs_re_toCircle_lt_le η (by have := D_pos_real k; positivity)
    _ < ENNReal.ofReal δ := ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr (by linarith)

lemma measure_strip_eq_zero (μ : Measure T3) [IsProbabilityMeasure μ]
    (hinv : ∀ t : ℝ, MeasurePreserving (ϕFlow t) μ μ) :
    μ {p : T3 | |(AddCircle.toCircle p.2.2 : ℂ).re| ≤ 1 / 2} = 0 := by
  let K : Set T3 := {p : T3 | |(AddCircle.toCircle p.2.2 : ℂ).re| ≤ 1 / 2}
  have hK_meas : MeasurableSet K :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  suffices h : ∀ ε : ℝ, 0 < ε → μ K ≤ ENNReal.ofReal ε by
    by_contra hne
    have hlt_top : μ K < ⊤ := measure_lt_top μ K
    set r : ℝ := (μ K).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hne hlt_top.ne
    have hle := h (r / 2) (by linarith)
    have hlt : ENNReal.ofReal (r / 2) < μ K := by
      rw [← ENNReal.ofReal_toReal hlt_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith)
    exact not_lt_of_ge hle hlt
  intro ε hε
  let E : ℕ → Set T3 := fun n =>
    {p : T3 | 0 < 1 - |(AddCircle.toCircle p.2.2 : ℂ).re| ∧
      1 - |(AddCircle.toCircle p.2.2 : ℂ).re| ≤ 1 / ((n : ℝ) + 1)}
  have hE_meas : ∀ n, NullMeasurableSet (E n) μ := fun n => by
    have hcont : Continuous (fun p : T3 => 1 - |(AddCircle.toCircle p.2.2 : ℂ).re|) := by fun_prop
    exact ((isOpen_lt continuous_const hcont).measurableSet.inter
      (isClosed_le hcont continuous_const).measurableSet).nullMeasurableSet
  have hE_anti : Antitone E := by
    intro m n hmn p hp
    refine ⟨hp.1, hp.2.trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hE_inter : (⋂ n : ℕ, E n) = ∅ := by
    ext p
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hp : 0 < 1 - |(AddCircle.toCircle p.2.2 : ℂ).re|
    · obtain ⟨n, hn⟩ := exists_nat_gt (1 - |(AddCircle.toCircle p.2.2 : ℂ).re|)⁻¹
      refine ⟨n, fun hmem => ?_⟩
      have h1 : 1 / ((n : ℝ) + 1) < 1 - |(AddCircle.toCircle p.2.2 : ℂ).re| := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : (1 - |(AddCircle.toCircle p.2.2 : ℂ).re|)⁻¹ < (n : ℝ) + 1 := by linarith
        have := mul_lt_mul_of_pos_right h2 hp
        rw [inv_mul_cancel₀ hp.ne'] at this
        linarith
      linarith [hmem.2]
    · exact ⟨0, fun hmem => hp hmem.1⟩
  have htend : Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top μ (E 0)⟩
    rwa [hE_inter, measure_empty] at h
  have hE_small : ∃ N : ℕ, μ (E N) < ENNReal.ofReal (ε / 2) := by
    have hmem : Set.Iio (ENNReal.ofReal (ε / 2)) ∈ 𝓝 (0 : ℝ≥0∞) :=
      Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith))
    obtain ⟨N, hN⟩ := (htend.eventually hmem).exists
    exact ⟨N, hN⟩
  obtain ⟨N, hEN⟩ := hE_small
  let η : ℝ := 1 / ((N : ℝ) + 1)
  have hη : 0 < η := by positivity
  let R : ℝ := max 1 (Real.log (6 / η) / 4 + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_le : 6 * Real.exp (-4 * R) ≤ η := by
    have hR2 : Real.log (6 / η) / 4 ≤ R := by linarith [le_max_right (1 : ℝ) (Real.log (6 / η) / 4 + 1)]
    have h1 : -4 * R ≤ -Real.log (6 / η) := by linarith
    have h2 : Real.exp (-4 * R) ≤ Real.exp (-Real.log (6 / η)) := Real.exp_le_exp.mpr h1
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h2
    calc 6 * Real.exp (-4 * R) ≤ 6 * (6 / η)⁻¹ := by gcongr
      _ = η := by field_simp [hη.ne']
  obtain ⟨t, ht⟩ := exists_small_cocycle_measure R (ε / 2) hR_pos (by linarith)
  let π : T3 → T2 := fun p => (p.1, p.2.1)
  have hπ_cont : Continuous π := by fun_prop
  have hπ_prob : IsProbabilityMeasure (μ.map π) :=
    Measure.isProbabilityMeasure_map hπ_cont.measurable.aemeasurable
  have hπ_inv : ∀ s : ℝ, MeasurePreserving (fun q : T2 => (q.1 + (s : T1), q.2 + ((α * s : ℝ) : T1)))
      (μ.map π) (μ.map π) := by
    intro s
    refine ⟨(by fun_prop : Continuous (fun q : T2 => (q.1 + (s : T1), q.2 + ((α * s : ℝ) : T1)))).measurable, ?_⟩
    rw [Measure.map_map (by fun_prop : Continuous _).measurable hπ_cont.measurable]
    have hcomm : (fun q : T2 => (q.1 + (s : T1), q.2 + ((α * s : ℝ) : T1))) ∘ π =
        π ∘ ϕFlow s := by
      ext ⟨x, y, z⟩ <;> rfl
    rw [hcomm, ← Measure.map_map hπ_cont.measurable (hinv s).measurable, (hinv s).map_eq]
  have hπ_eq : μ.map π = volume := unique_ergodic_T2 (μ.map π) hπ_inv
  have hsub : ϕFlow t ⁻¹' K ⊆ E N ∪ π ⁻¹' {q : T2 | |cT2 t q| < R} := by
    intro p hp
    by_cases hc : |cT2 t (π p)| < R
    · right; exact hc
    · left
      have hge : R ≤ |cT2 t (π p)| := le_of_not_gt hc
      have hz : |(AddCircle.toCircle (hFiber (cT2 t (π p)) p.2.2) : ℂ).re| ≤ 1 / 2 := hp
      obtain ⟨hpos1, hle1⟩ := one_sub_abs_re_toCircle_le (cT2 t (π p)) R hR_pos hge p.2.2 hz
      exact ⟨hpos1, hle1.trans hexp_le⟩
  have hmeas_c : MeasurableSet {q : T2 | |cT2 t q| < R} :=
    (isOpen_lt (continuous_cT2 t).abs continuous_const).measurableSet
  calc μ K = μ (ϕFlow t ⁻¹' K) := ((hinv t).measure_preimage hK_meas.nullMeasurableSet).symm
    _ ≤ μ (E N ∪ π ⁻¹' {q : T2 | |cT2 t q| < R}) := measure_mono hsub
    _ ≤ μ (E N) + μ (π ⁻¹' {q : T2 | |cT2 t q| < R}) := measure_union_le _ _
    _ = μ (E N) + (μ.map π) {q : T2 | |cT2 t q| < R} := by
        rw [Measure.map_apply hπ_cont.measurable hmeas_c]
    _ = μ (E N) + volume {q : T2 | |cT2 t q| < R} := by rw [hπ_eq]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hEN.le ht.le
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

lemma notMem_recurrenceSet_ϕFlow :
    ((0 : T1), (0 : T1), ((1 / 4 : ℝ) : T1)) ∉ OMA.S_mo_473849.recurrenceSet ϕFlow := by
  intro hmem
  simp only [OMA.S_mo_473849.recurrenceSet, Set.mem_iUnion] at hmem
  rcases hmem with ⟨μ, hprob, hinv, hsupp⟩
  have : IsProbabilityMeasure μ := hprob
  let U : Set T3 := {p : T3 | |(AddCircle.toCircle p.2.2 : ℂ).re| < 1 / 2}
  have hU_open : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hp0_mem : ((0 : T1), (0 : T1), ((1 / 4 : ℝ) : T1)) ∈ U := by
    change |(AddCircle.toCircle ((1 / 4 : ℝ) : T1) : ℂ).re| < 1 / 2
    rw [toCircle_mk_re]
    have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two]
    norm_num
  have hU_zero : μ U = 0 := by
    have hsub : U ⊆ {p : T3 | |(AddCircle.toCircle p.2.2 : ℂ).re| ≤ 1 / 2} :=
      fun _ hp => le_of_lt (show |(AddCircle.toCircle _ : ℂ).re| < 1 / 2 from hp)
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (measure_strip_eq_zero μ hinv).le)
  exact (Measure.notMem_support_iff_exists.mpr ⟨U, hU_open.mem_nhds hp0_mem, hU_zero⟩) hsupp

end DisproofMO473849

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473849.main) := by
  intro hmain
  have huniv := hmain DisproofMO473849.T3 DisproofMO473849.ϕFlow
    DisproofMO473849.contMDiff_ϕFlow
    DisproofMO473849.mfderiv_ϕFlow_ne_zero
    DisproofMO473849.isNonwandering_ϕFlow
  have hmem : ((0 : DisproofMO473849.T1), (0 : DisproofMO473849.T1),
      ((1 / 4 : ℝ) : DisproofMO473849.T1)) ∈ OMA.S_mo_473849.recurrenceSet DisproofMO473849.ϕFlow := by
    rw [huniv]; trivial
  exact DisproofMO473849.notMem_recurrenceSet_ϕFlow hmem
