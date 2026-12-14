import OMAStatements.S_arxiv_2506_19195
import Mathlib

noncomputable section

namespace BieriStallings19195
open Set Metric Filter Topology
abbrev cV := @continuous_subtype_val
abbrev cC := @continuous_const
abbrev cI := @continuous_id
abbrev cA := @continuous_apply
abbrev cP := @continuous_pi
abbrev cF := @continuous_fst
abbrev cN := @continuous_snd
abbrev sE := @Subtype.ext
abbrev fU := @Finset.univ
abbrev fF := @Finset.mem_filter
abbrev fM := @Finset.mem_univ
abbrev fS := @Finset.sum_congr
abbrev fN := @Finset.sum_nonneg
abbrev fA := @Finset.sum_add_distrib
abbrev fC := @Finset.single_le_sum
abbrev mC := @Metric.mem_closedBall
abbrev mS := @Metric.mem_sphere
abbrev mB := @Metric.mem_ball
abbrev dZ := @dist_zero_right
abbrev mR := @Set.mem_range_self
abbrev uI := unitInterval
abbrev cX := @Metric.closedBall
abbrev cS := @Metric.sphere
abbrev nN := @norm_nonneg
abbrev fG := @Classical.choose_spec
abbrev hA := @Homeomorph.apply_symm_apply
abbrev hS := @Homeomorph.symm_apply_apply
abbrev mE := @Finset.sum_sub_distrib
abbrev mI := @pi_norm_le_iff_of_nonneg
abbrev mP := @continuousOn_iff_continuous_domRestrict
abbrev a0_ := @Real.norm_eq_abs
abbrev a1_ := @isClosed_le
abbrev a2_ := @isClosed_eq
abbrev a3_ := @isOpen_compl_iff
abbrev a4_ := @isClosed_compl_iff
abbrev a6_ := @Finset.sum_eq_zero
abbrev a7_ := @Finset.mem_erase
abbrev a8_ := @Finset.add_sum_erase
abbrev a9_ := @Finset.card_pos
abbrev b0_ := @FreeGroup.mk_toWord
abbrev b1_ := @FreeGroup.toWord_mk
abbrev b2_ := @FreeGroup.IsReduced
abbrev b4_ := @ball_subset_closedBall
abbrev b5_ := @isCompact_closedBall
abbrev b6_ := @isCompact_sphere
abbrev b7_ := @isCompact_range
abbrev b8_ := @continuous_iff_isClosed
abbrev b9_ := @continuous_def
abbrev d1_ := @mem_iUnion₂
abbrev d2_ := @mem_preimage
abbrev d3_ := @mem_inter_iff
abbrev d4_ := @mem_singleton_iff
abbrev d5_ := @mem_setOf_eq
abbrev d6_ := @Set.disjoint_left
abbrev d7_ := @Finset.mem_biUnion
abbrev d8_ := @Finset.mem_singleton
abbrev d9_ := @Finset.sum_pos
abbrev e0_ := @zero_le_one
abbrev e1_ := @min_le_left
abbrev e2_ := @min_le_right
abbrev e3_ := @le_max_left
abbrev e4_ := @le_max_right
abbrev e5_ := @max_eq_left
abbrev e6_ := @max_eq_right
abbrev e7_ := @min_eq_left
abbrev e8_ := @min_eq_right
abbrev e9_ := @lt_of_le_of_ne
abbrev g0_ := @mul_nonneg
abbrev g1_ := @div_nonneg
abbrev g2_ := @sub_nonneg
abbrev g3_ := @add_nonneg
abbrev g4_ := @abs_nonneg
abbrev g5_ := @inv_mul_cancel_right
abbrev g6_ := @mul_inv_cancel_right
abbrev g7_ := @norm_le_pi_norm
abbrev g8_ := @ContinuousMap.Homotopy
abbrev g9_ := @OMA.S_arxiv_2506_19195.BieriStallings
abbrev k0_ := @OMA.S_arxiv_2506_19195.IsConnectedAtInfinity
abbrev k1_ := @Equiv.sum_comp
abbrev k2_ := @Equiv.apply_symm_apply
abbrev k3_ := @Equiv.symm_apply_apply
abbrev k4_ := @List.length_append
abbrev k5_ := @List.length_singleton
abbrev k6_ := @Finset.card_le_card
abbrev k7_ := @Finset.card_le_univ
abbrev k8_ := @Eventually.of_forall
open Set Metric Filter Topology
theorem Mb {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s t : Set A} (hs : IsClosed s) (ht : IsClosed t) (hst : ∀ a, a ∈ s ∨ a ∈ t)
    {f : A → B} (hfs : ContinuousOn f s) (hft : ContinuousOn f t) : Continuous f := by
  rw [b8_]
  intro C hC
  obtain ⟨U, hUc, hUeq⟩ := continuousOn_iff_isClosed.mp hfs C hC
  obtain ⟨V, hVc, hVeq⟩ := continuousOn_iff_isClosed.mp hft C hC
  have heq : f ⁻¹' C = (U ∩ s) ∪ (V ∩ t) := by
    ext a
    rw [← hUeq, ← hVeq]
    rcases hst a with ha | ha
    · exact ⟨fun h => Or.inl ⟨h, ha⟩, fun h => h.elim And.left And.left⟩
    · exact ⟨fun h => Or.inr ⟨h, ha⟩, fun h => h.elim And.left And.left⟩
  rw [heq]
  exact (hUc.inter hs).union (hVc.inter ht)
theorem LO {ι A B : Type*} [Finite ι]
    [TopologicalSpace A] [TopologicalSpace B] {S : ι → Set A}
    (hSc : ∀ i, IsClosed (S i)) (hcov : ∀ a, ∃ i, a ∈ S i)
    {f : A → B} (hf : ∀ i, ContinuousOn f (S i)) : Continuous f := by
  rw [b8_]
  intro C hC
  have hcl : ∀ i, IsClosed (f ⁻¹' C ∩ S i) := fun i => by
    obtain ⟨U, hUc, hUeq⟩ := continuousOn_iff_isClosed.mp (hf i) C hC
    rw [hUeq]; exact hUc.inter (hSc i)
  have heq : f ⁻¹' C = ⋃ i, (f ⁻¹' C ∩ S i) := by
    ext a; constructor
    · intro ha; rcases hcov a with ⟨i, hi⟩; exact mem_iUnion.mpr ⟨i, ha, hi⟩
    · intro ha; rcases mem_iUnion.mp ha with ⟨i, ha, _⟩; exact ha
  rw [heq]
  exact isClosed_iUnion_of_finite hcl
abbrev L4 (d : ℕ) : Type := cX (0 : Fin d → ℝ) 1
abbrev L5 (d : ℕ) : Type := cS (0 : Fin d → ℝ) 1
def L6 (d : ℕ) (x : L5 d) : L4 d :=
  ⟨x.1, Metric.sphere_subset_closedBall x.2⟩
theorem Q6 (d : ℕ) : Continuous (L6 d) :=
  cV.subtype_mk _
@[simp] theorem LG {d : ℕ} (x : L4 d) : ‖x.1‖ ≤ 1 := by
  have hx := x.2; rwa [mC, dZ] at hx
@[simp] theorem QC {d : ℕ} (x : L5 d) : ‖x.1‖ = 1 := by
  simpa [mS, dZ] using x.2
def LF {d : ℕ} (v : Fin d → ℝ) (hv : v ≠ 0) : L5 d :=
  ⟨(‖v‖⁻¹) • v, by
    simp [mS, dZ, norm_smul,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
theorem MY : IsEmpty (L5 0) :=
  ⟨fun x => by
    have h1 := QC x
    have h0 : x.1 = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero] at h1; norm_num at h1⟩
def M5 (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ d : ℕ, d ≤ k + 1 → ∀ f : L5 d → X, Continuous f →
    ∃ g : L4 d → X, Continuous g ∧ ∀ x : L5 d, g (L6 d x) = f x
theorem M5.mono {j k : ℕ} {X : Type*} [TopologicalSpace X] (hjk : j ≤ k)
    (h : M5 k X) : M5 j X :=
  fun d hd => h d (hd.trans (Nat.add_le_add_right hjk 1))
theorem M5.of_homeomorph {k : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : M5 k X) : M5 k Y := by
  intro d hd f hf
  obtain ⟨g, hg, hgf⟩ := h d hd (e.symm ∘ f) (e.symm.continuous.comp hf)
  exact ⟨e ∘ g, e.continuous.comp hg, fun x => by simp [Function.comp, hgf x]⟩
theorem MX {d : ℕ} {X : Type*} [TopologicalSpace X]
    {f₀ f : L5 d → X} (g₀ : L4 d → X) (hg₀ : Continuous g₀)
    (hgf₀ : ∀ x, g₀ (L6 d x) = f₀ x)
    (H : uI × L5 d → X) (hH : Continuous H)
    (hH0 : ∀ x, H (0, x) = f₀ x) (hH1 : ∀ x, H (1, x) = f x) :
    ∃ g : L4 d → X, Continuous g ∧ ∀ x : L5 d, g (L6 d x) = f x := by
  let s : Set (L4 d) := {y | ‖y.1‖ ≤ (1 / 2 : ℝ)}
  let t : Set (L4 d) := {y | (1 / 2 : ℝ) ≤ ‖y.1‖}
  have hs : IsClosed s := a1_ cV.norm cC
  have ht : IsClosed t := a1_ cC cV.norm
  let g₁ : s → X := fun y => g₀ ⟨(2 : ℝ) • y.1.1, by
    rw [mC, dZ, norm_smul, Real.norm_ofNat]
    have : ‖y.1.1‖ ≤ 1 / 2 := y.2; linarith⟩
  have hne_t : ∀ y : t, y.1.1 ≠ 0 := fun y h => by
    have : (1 / 2 : ℝ) ≤ ‖y.1.1‖ := y.2; simp [h] at this; linarith
  let g₂ : t → X := fun y => H (⟨2 * ‖y.1.1‖ - 1,
    ⟨by have : (1 / 2 : ℝ) ≤ ‖y.1.1‖ := y.2; linarith,
     by have := LG y.1; linarith⟩⟩,
    LF y.1.1 (hne_t y))
  have hg₁ : Continuous g₁ :=
    hg₀.comp ((((cC : Continuous fun _ : s => (2 : ℝ)).smul
      (cV.comp cV))).subtype_mk _)
  have hg₂ : Continuous g₂ := by
    have hv : Continuous (fun y : t => y.1.1) :=
      cV.comp cV
    refine hH.comp (Continuous.prodMk
      ((((cC : Continuous fun _ : t => (2 : ℝ)).mul hv.norm).sub cC).subtype_mk _)
      (((hv.norm.inv₀ fun y => norm_ne_zero_iff.mpr (hne_t y)).smul hv).subtype_mk _))
  let g : L4 d → X := fun y =>
    if hy : y ∈ s then g₁ ⟨y, hy⟩ else g₂ ⟨y, le_of_not_ge (show ¬ ‖y.1‖ ≤ (1 / 2 : ℝ) from hy)⟩
  have hgs : ∀ y (hys : y ∈ s), g y = g₁ ⟨y, hys⟩ := fun y hys => dif_pos hys
  have hgt : ∀ y (hy : y ∈ t), g y = g₂ ⟨y, hy⟩ := fun y hy => by
    by_cases hys : y ∈ s
    · rw [hgs y hys]
      have hhalf : ‖y.1‖ = 1 / 2 := le_antisymm hys hy
      have h21 : (2 : ℝ) • y.1 = (LF y.1 (hne_t ⟨y, hy⟩)).1 := by
        simp [LF, hhalf]
      have h1e : g₁ ⟨y, hys⟩ = g₀ (L6 d (LF y.1 (hne_t ⟨y, hy⟩))) :=
        congrArg g₀ (sE h21)
      have h2e : g₂ ⟨y, hy⟩ = H (0, LF y.1 (hne_t ⟨y, hy⟩)) :=
        congrArg (fun u : uI => H (u, LF y.1 (hne_t ⟨y, hy⟩)))
          (sE (by change 2 * ‖y.1‖ - 1 = 0; linarith))
      rw [h1e, hgf₀, h2e, hH0]
    · exact dif_neg hys
  refine ⟨g, Mb hs ht (fun y => le_total ‖y.1‖ (1 / 2))
    (continuousOn_iff_continuous_restrict.mpr (hg₁.congr fun y => (hgs y.1 y.2).symm))
    (continuousOn_iff_continuous_restrict.mpr (hg₂.congr fun y => (hgt y.1 y.2).symm)),
    fun x => ?_⟩
  have hx : ‖(L6 d x).1‖ = 1 := QC x
  have hxt : L6 d x ∈ t := by change (1 / 2 : ℝ) ≤ ‖(L6 d x).1‖; linarith
  rw [hgt _ hxt]
  have heq : g₂ ⟨L6 d x, hxt⟩ = H (1, x) := congrArg H (Prod.ext
    (sE (by change 2 * ‖(L6 d x).1‖ - 1 = 1; linarith))
    (sE (by simp [LF, L6, hx])))
  rw [heq, hH1]
theorem JB {d : ℕ} {X : Type*} [TopologicalSpace X] (x₀ : X) :
    ∃ g : L4 d → X, Continuous g ∧ ∀ x : L5 d, g (L6 d x) = x₀ :=
  ⟨fun _ => x₀, cC, fun _ => rfl⟩
theorem M5.of_contractible (k : ℕ) (X : Type*) [TopologicalSpace X]
    [ContractibleSpace X] : M5 k X := by
  intro d _ f hf
  obtain ⟨⟨e⟩⟩ := (id (inferInstance : ContractibleSpace X))
  let x₀ : X := e.invFun ()
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨g₀, hg₀, hgf₀⟩ := JB (d := d) x₀
  exact MX g₀ hg₀ hgf₀
    (fun p => H (p.1, f p.2))
    (H.continuous.comp (cF.prodMk (hf.comp cN)))
    (fun x => by change H (0, f x) = x₀; exact H.apply_zero (f x))
    (fun x => by change H (1, f x) = f x; exact H.apply_one (f x))
theorem M5.pi {k : ℕ} {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, M5 k (X i)) : M5 k (∀ i, X i) := by
  intro d hd f hf
  choose g hg hgf using fun i => h i d hd (fun x => f x i) ((cA i).comp hf)
  exact ⟨fun y i => g i y, cP hg, fun x => funext fun i => hgf i x⟩
structure LE (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : E → ℝ
  cont : Continuous toFun
  nonneg : ∀ x, 0 ≤ toFun x
  homog : ∀ (c : ℝ), 0 ≤ c → ∀ x, toFun (c • x) = c * toFun x
  pos_of_ne : ∀ {x}, x ≠ 0 → 0 < toFun x
section LE
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem LE.map_zero (G : LE E) : G.toFun 0 = 0 := by
  simpa using G.homog 0 le_rfl 0
theorem LE.exists_bounds [FiniteDimensional ℝ E] (G : LE E) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ G.toFun x ∧ G.toFun x ≤ C * ‖x‖ := by
  by_cases hnt : Nontrivial E
  · have hsp_ne : (cS (0 : E) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact ⟨(‖v‖⁻¹) • v, by
        simp [mS, dZ, norm_smul,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    have hcpt : IsCompact (cS (0 : E) 1) := b6_ 0 1
    obtain ⟨x₁, hx₁, hmin⟩ := hcpt.exists_isMinOn hsp_ne G.cont.continuousOn
    obtain ⟨x₂, hx₂, hmax⟩ := hcpt.exists_isMaxOn hsp_ne G.cont.continuousOn
    have hx₁ne : x₁ ≠ 0 := by
      intro h; simp [h, mS] at hx₁
    have hc : 0 < G.toFun x₁ := G.pos_of_ne hx₁ne
    have hC : 0 < G.toFun x₂ := hc.trans_le (hmin hx₂)
    refine ⟨G.toFun x₁, G.toFun x₂, hc, hC, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, G.map_zero]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : E := (‖x‖⁻¹) • x
      have hu : u ∈ cS (0 : E) 1 := by
        simp [u, mS, dZ, norm_smul, inv_mul_cancel₀ hn.ne']
      have hGu : G.toFun x = ‖x‖ * G.toFun u := by
        have : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hn.ne']
        conv_lhs => rw [this]
        exact G.homog ‖x‖ hn.le u
      rw [hGu]
      exact ⟨by nlinarith [show G.toFun x₁ ≤ G.toFun u from hmin hu],
        by nlinarith [show G.toFun u ≤ G.toFun x₂ from hmax hu]⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨1, 1, zero_lt_one, zero_lt_one, fun x => by
      rw [Subsingleton.elim x 0]; simp [G.map_zero]⟩
def LE.fwd (G : LE E) (x : E) : E := by
  classical exact if x = 0 then 0 else (G.toFun x / ‖x‖) • x
def LE.bwd (G : LE E) (y : E) : E := by
  classical exact if y = 0 then 0 else (‖y‖ / G.toFun y) • y
theorem LE.norm_fwd (G : LE E) (x : E) : ‖G.fwd x‖ = G.toFun x := by
  classical
  by_cases hx : x = 0
  · simp [fwd, hx, G.map_zero]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [fwd, if_neg hx, norm_smul, a0_,
      abs_of_nonneg (g1_ (G.nonneg x) hn.le), div_mul_cancel₀ _ hn.ne']
theorem LE.gauge_bwd (G : LE E) (y : E) : G.toFun (G.bwd y) = ‖y‖ := by
  classical
  by_cases hy : y = 0
  · simp [bwd, hy, G.map_zero]
  · have hpos : 0 < G.toFun y := G.pos_of_ne hy
    rw [bwd, if_neg hy, G.homog _ (g1_ (nN y) hpos.le), div_mul_cancel₀ _ hpos.ne']
def LE.homeomorph [FiniteDimensional ℝ E] (G : LE E) :
    E ≃ₜ E where
  toFun := G.fwd
  invFun := G.bwd
  left_inv x := by
    classical
    by_cases hx : x = 0
    · simp [fwd, bwd, hx]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hg : 0 < G.toFun x := G.pos_of_ne hx
      have hne : (G.toFun x / ‖x‖) • x ≠ 0 := smul_ne_zero (div_pos hg hn).ne' hx
      rw [fwd, if_neg hx, bwd, if_neg hne, norm_smul, a0_,
        abs_of_pos (div_pos hg hn), G.homog _ (div_pos hg hn).le, smul_smul]
      have h1 : G.toFun x / ‖x‖ * ‖x‖ / (G.toFun x / ‖x‖ * G.toFun x) * (G.toFun x / ‖x‖) = 1 := by
        have hnx : ‖x‖ ≠ 0 := hn.ne'; have hgx : G.toFun x ≠ 0 := hg.ne'; field_simp
      rw [h1, one_smul]
  right_inv y := by
    classical
    by_cases hy : y = 0
    · simp [fwd, bwd, hy]
    · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hg : 0 < G.toFun y := G.pos_of_ne hy
      have hne : (‖y‖ / G.toFun y) • y ≠ 0 := smul_ne_zero (div_pos hn hg).ne' hy
      rw [bwd, if_neg hy, fwd, if_neg hne, norm_smul, a0_,
        abs_of_pos (div_pos hn hg), G.homog _ (div_pos hn hg).le, smul_smul]
      have h1 : ‖y‖ / G.toFun y * G.toFun y / (‖y‖ / G.toFun y * ‖y‖) * (‖y‖ / G.toFun y) = 1 := by
        have hny : ‖y‖ ≠ 0 := hn.ne'; have hgy : G.toFun y ≠ 0 := hg.ne'; field_simp
      rw [h1, one_smul]
  continuous_toFun := by
    obtain ⟨_, C, _, hC, hbd⟩ := G.exists_bounds
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst hx; rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε / C, div_pos hε hC, fun z hz => ?_⟩
      have hf0 : G.fwd 0 = 0 := by simp [fwd]
      rw [hf0, dZ, G.norm_fwd]
      rw [dZ] at hz
      exact (hbd z).2.trans_lt ((lt_div_iff₀' hC).mp hz)
    · have hca : ContinuousAt (fun z : E => (G.toFun z / ‖z‖) • z) x :=
        ((G.cont.continuousAt.div continuous_norm.continuousAt
          (norm_ne_zero_iff.mpr hx)).smul cI.continuousAt)
      exact hca.congr ((eventually_ne_nhds hx).mono fun z hz => by simp [fwd, hz])
  continuous_invFun := by
    obtain ⟨c, _, hc, _, hbd⟩ := G.exists_bounds
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y = 0
    · subst hy; rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε * c, mul_pos hε hc, fun z hz => ?_⟩
      have hb0 : G.bwd 0 = 0 := by simp [bwd]
      rw [hb0, dZ]; rw [dZ] at hz
      by_cases hz0 : z = 0
      · simp [bwd, hz0, hε]
      · have hg : 0 < G.toFun z := G.pos_of_ne hz0
        have hbn : ‖G.bwd z‖ = ‖z‖ / G.toFun z * ‖z‖ := by
          classical rw [bwd, if_neg hz0, norm_smul, a0_,
            abs_of_nonneg (g1_ (nN z) hg.le)]
        rw [hbn]
        calc ‖z‖ / G.toFun z * ‖z‖ = ‖z‖ * (‖z‖ / G.toFun z) := mul_comm _ _
          _ ≤ ‖z‖ * (1 / c) := mul_le_mul_of_nonneg_left
              ((div_le_div_iff₀ hg hc).mpr (by linarith [(hbd z).1])) (nN z)
          _ < ε * c * (1 / c) := mul_lt_mul_of_pos_right hz (one_div_pos.mpr hc)
          _ = ε := by field_simp
    · have hca : ContinuousAt (fun z : E => (‖z‖ / G.toFun z) • z) y :=
        ((continuous_norm.continuousAt.div G.cont.continuousAt
          (G.pos_of_ne hy).ne').smul cI.continuousAt)
      exact hca.congr ((eventually_ne_nhds hy).mono fun z hz => by simp [bwd, hz])
end LE
section RadialGaugeFin
variable {d : ℕ}
theorem LE.fwd_mem_disk (G : LE (Fin d → ℝ))
    (x : {x : Fin d → ℝ // G.toFun x ≤ 1}) :
    G.fwd x.1 ∈ cX (0 : Fin d → ℝ) 1 := by
  rw [mC, dZ]; exact (G.norm_fwd x.1).trans_le x.2
theorem LE.bwd_le_one (G : LE (Fin d → ℝ)) (y : L4 d) :
    G.toFun (G.bwd y.1) ≤ 1 :=
  (G.gauge_bwd y.1).trans_le (LG y)
def LE.diskHomeo (G : LE (Fin d → ℝ)) :
    {x : Fin d → ℝ // G.toFun x ≤ 1} ≃ₜ L4 d where
  toFun x := ⟨G.fwd x.1, G.fwd_mem_disk x⟩
  invFun y := ⟨G.bwd y.1, G.bwd_le_one y⟩
  left_inv x := sE (G.homeomorph.left_inv x.1)
  right_inv y := sE (G.homeomorph.right_inv y.1)
  continuous_toFun := (G.homeomorph.continuous.comp cV).subtype_mk G.fwd_mem_disk
  continuous_invFun := (G.homeomorph.symm.continuous.comp cV).subtype_mk G.bwd_le_one
theorem LE.diskHomeo_mem_sphere (G : LE (Fin d → ℝ))
    (x : {x : Fin d → ℝ // G.toFun x ≤ 1}) :
    (G.diskHomeo x).1 ∈ cS (0 : Fin d → ℝ) 1 ↔ G.toFun x.1 = 1 := by
  change dist (G.fwd x.1) 0 = 1 ↔ G.toFun x.1 = 1
  rw [dZ, G.norm_fwd]
theorem LE.diskHomeo_mem_ball (G : LE (Fin d → ℝ))
    (x : {x : Fin d → ℝ // G.toFun x ≤ 1}) :
    (G.diskHomeo x).1 ∈ Metric.ball (0 : Fin d → ℝ) 1 ↔ G.toFun x.1 < 1 := by
  change dist (G.fwd x.1) 0 < 1 ↔ G.toFun x.1 < 1
  rw [dZ, G.norm_fwd]
end RadialGaugeFin
def Mf (d : ℕ) : LE (Fin d → ℝ) where
  toFun x := ‖WithLp.toLp (2 : ENNReal) x‖
  cont := continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  nonneg _ := nN _
  homog c hc x := by
    have : WithLp.toLp (2 : ENNReal) (c • x) = c • WithLp.toLp (2 : ENNReal) x := rfl
    rw [this, norm_smul, a0_, abs_of_nonneg hc]
  pos_of_ne hx := norm_pos_iff.mpr fun h => hx (congrArg WithLp.ofLp h)
def MC (d : ℕ) : LE (Fin d → ℝ) where
  toFun x := ∑ i : Fin d, |x i|
  cont := continuous_finset_sum _ fun i _ => (cA i).abs
  nonneg _ := fN fun i _ => g4_ _
  homog c hc x := by
    rw [Finset.mul_sum]
    refine fS rfl fun i _ => ?_
    simp [Pi.smul_apply, abs_mul, abs_of_nonneg hc]
  pos_of_ne {x} hx := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ => g4_ _) ⟨i, fM i, abs_pos.mpr hi⟩
def L3 (d : ℕ) (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc u (- ∑ i : Fin d, u i)
theorem MV (d : ℕ) : Continuous (L3 d) := by
  refine cP fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [L3, Fin.snoc_last]
    exact (continuous_finset_sum fU fun i _ => cA i).neg
  · simpa [L3] using cA i
@[simp] theorem ZL (d : ℕ) (u : Fin d → ℝ) :
    ∑ j : Fin (d + 1), L3 d u j = 0 := by
  simp [L3, Fin.sum_univ_castSucc]
theorem Jo (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    L3 d (c • u) = c • L3 d u := by
  ext j; refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [L3, Finset.mul_sum]
  · simp [L3]
theorem Z7 {d : ℕ} {u : Fin d → ℝ} :
    L3 d u = 0 ↔ u = 0 := by
  constructor
  · intro h; ext i
    have := congr_fun h i.castSucc
    simpa [L3] using this
  · rintro rfl; ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [L3]
theorem MT {d : ℕ} {v : Fin (d + 1) → ℝ} (hv : ∑ j, v j = 0) :
    L3 d (fun i : Fin d => v i.castSucc) = v := by
  ext j; refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [L3, Fin.snoc_last]
    rw [Fin.sum_univ_castSucc] at hv; linarith
  · simp [L3]
def Ps (d : ℕ) : LE (Fin d → ℝ) where
  toFun u := fU.sup' Finset.univ_nonempty fun j : Fin (d + 1) =>
    -((d : ℝ) + 1) * L3 d u j
  cont := Continuous.finset_sup'_apply _ fun j _ =>
    cC.mul ((cA j).comp (MV d))
  nonneg u := by
    by_contra hlt; push_neg at hlt
    have hall : ∀ j : Fin (d + 1), 0 < L3 d u j := fun j => by
      have hj := (Finset.sup'_lt_iff Finset.univ_nonempty).mp hlt j (fM j)
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      nlinarith
    have hpos : 0 < ∑ j : Fin (d + 1), L3 d u j :=
      d9_ (fun j _ => hall j) Finset.univ_nonempty
    simp at hpos
  homog c hc u := by
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · simp only [zero_smul, zero_mul, Z7.mpr rfl, Pi.zero_apply, mul_zero]
      exact Finset.sup'_const (s := (fU : Finset (Fin (d + 1)))) Finset.univ_nonempty 0
    · rw [Jo]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro j _
        have hj : -((d : ℝ) + 1) * L3 d u j ≤
            fU.sup' Finset.univ_nonempty
              (fun k => -((d : ℝ) + 1) * L3 d u k) :=
          Finset.le_sup' (f := fun k => -((d : ℝ) + 1) * L3 d u k) (fM j)
        calc -((d : ℝ) + 1) * (c * L3 d u j)
            = c * (-((d : ℝ) + 1) * L3 d u j) := by ring
          _ ≤ c * _ := mul_le_mul_of_nonneg_left hj hcpos.le
      · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun k : Fin (d + 1) => -((d : ℝ) + 1) * L3 d u k)
        rw [hj]
        calc c * (-((d : ℝ) + 1) * L3 d u j)
            = -((d : ℝ) + 1) * (c * L3 d u j) := by ring
          _ ≤ _ := Finset.le_sup'
              (f := fun k => -((d : ℝ) + 1) * (c • L3 d u) k) (fM j)
  pos_of_ne {u} hu := by
    have hne : L3 d u ≠ 0 := Z7.not.mpr hu
    have hex : ∃ j : Fin (d + 1), L3 d u j < 0 := by
      by_contra hge; push_neg at hge
      have h0 := ZL d u
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hge j).mp h0
      exact hne (funext fun j => hall j (fM j))
    obtain ⟨j, hj⟩ := hex
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    exact lt_of_lt_of_le (by nlinarith)
      (Finset.le_sup' (f := fun k => -((d : ℝ) + 1) * L3 d u k) (fM j))
def MP (d : ℕ) : Type :=
  {t : Fin (d + 1) → ℝ // (∀ j, 0 ≤ t j) ∧ ∑ j, t j = 1}
instance (d : ℕ) : TopologicalSpace (MP d) := instTopologicalSpaceSubtype
def Qb {d : ℕ} (t : MP d) : Prop := ∃ j : Fin (d + 1), t.1 j = 0
theorem JX {d : ℕ} (t : MP d) :
    ∑ j : Fin (d + 1), (t.1 j - ((d : ℝ) + 1)⁻¹) = 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hc : ∑ _j : Fin (d + 1), ((d : ℝ) + 1)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact mul_inv_cancel₀ hd1.ne'
  rw [mE, t.2.2, hc, sub_self]
def PL (d : ℕ) : MP d ≃ₜ {u : Fin d → ℝ // (Ps d).toFun u ≤ 1} where
  toFun t := ⟨fun i => t.1 i.castSucc - ((d : ℝ) + 1)⁻¹, by
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hret := MT (JX t)
    change fU.sup' Finset.univ_nonempty _ ≤ 1
    rw [Finset.sup'_le_iff]; intro j _; rw [hret]
    nlinarith [t.2.1 j, mul_inv_cancel₀ hd1.ne']⟩
  invFun u := ⟨fun j => L3 d u.1 j + ((d : ℝ) + 1)⁻¹, by
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    refine ⟨fun j => ?_, ?_⟩
    · have hj : -((d : ℝ) + 1) * L3 d u.1 j ≤ 1 :=
        (Finset.le_sup' (f := fun k => -((d : ℝ) + 1) * L3 d u.1 k)
          (fM j)).trans u.2
      nlinarith [mul_inv_cancel₀ hd1.ne']
    · rw [fA, ZL, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; exact mul_inv_cancel₀ hd1.ne'⟩
  left_inv t := sE (by
    have hret := MT (JX t)
    ext j; have := congr_fun hret j; dsimp at this ⊢; linarith)
  right_inv u := sE (by ext i; simp [L3])
  continuous_toFun := (cP fun i =>
    ((cA i.castSucc).comp cV).sub
      cC).subtype_mk _
  continuous_invFun := (cP fun j =>
    ((cA j).comp ((MV d).comp
      cV)).add cC).subtype_mk _
def Mm (d : ℕ) : MP d ≃ₜ L4 d :=
  (PL d).trans (Ps d).diskHomeo
theorem Mk {d : ℕ} (t : MP d) :
    (Mm d t).1 ∈ cS (0 : Fin d → ℝ) 1 ↔ Qb t := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let c : ℝ := ((d : ℝ) + 1)⁻¹
  have hc1 : ((d : ℝ) + 1) * c = 1 := mul_inv_cancel₀ hd1.ne'
  have hsum : ∑ j : Fin (d + 1), (t.1 j - c) = 0 := by
    rw [mE, t.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linarith [hc1]
  have hret := MT hsum
  rw [Mm, Homeomorph.trans_apply, LE.diskHomeo_mem_sphere]
  change (fU.sup' Finset.univ_nonempty fun j =>
    -((d : ℝ) + 1) * L3 d (fun i => t.1 i.castSucc - c) j) = 1 ↔ ∃ j, t.1 j = 0
  simp only [hret]
  constructor
  · intro heq
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (d + 1) => -((d : ℝ) + 1) * (t.1 j - c))
    refine ⟨j, ?_⟩
    rw [heq] at hj; nlinarith
  · rintro ⟨j, hj⟩
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro k _; nlinarith [t.2.1 k]
    · have h1 : (1 : ℝ) ≤ -((d : ℝ) + 1) * (t.1 j - c) := by rw [hj]; nlinarith
      exact h1.trans (Finset.le_sup' (f := fun k => -((d : ℝ) + 1) * (t.1 k - c)) (fM j))
theorem M5.extend_simplex {k d : ℕ} {X : Type*} [TopologicalSpace X]
    (hX : M5 k X) (hd : d ≤ k + 1)
    (f : {t : MP d // Qb t} → X) (hf : Continuous f) :
    ∃ g : MP d → X, Continuous g ∧
      ∀ t : {t : MP d // Qb t}, g t.1 = f t := by
  let e := Mm d
  let f' : L5 d → X := fun y =>
    f ⟨e.symm (L6 d y), (Mk _).mp (by simp [e, L6, y.2])⟩
  have hf' : Continuous f' :=
    hf.comp ((e.symm.continuous.comp (Q6 d)).subtype_mk _)
  obtain ⟨g', hg', hgf'⟩ := hX d hd f' hf'
  refine ⟨g' ∘ e, hg'.comp e.continuous, fun t => ?_⟩
  let y : L5 d := ⟨(e t.1).1, (Mk t.1).mpr t.2⟩
  have heq : e t.1 = L6 d y := rfl
  change g' (e t.1) = f t
  rw [heq, hgf']
  exact congrArg f (sE (e.symm_apply_apply t.1))
def Mh (d : ℕ) : uI × L4 d ≃ₜ L4 (d + 1) where
  toFun p := ⟨Fin.cons (2 * p.1.1 - 1) p.2.1, by
    rw [mC, dZ, mI e0_]
    intro j; refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero, a0_, abs_le]
      exact ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
    · simp only [Fin.cons_succ]
      exact (g7_ p.2.1 i).trans (LG p.2)⟩
  invFun y := (⟨(y.1 0 + 1) / 2, by
      have h0 : |y.1 0| ≤ 1 := by
        simpa [a0_] using (g7_ y.1 0).trans (LG y)
      rw [abs_le] at h0; exact ⟨by linarith, by linarith⟩⟩,
    ⟨Fin.tail y.1, by
      rw [mC, dZ, mI e0_]
      intro i; exact (g7_ y.1 i.succ).trans (LG y)⟩)
  left_inv p := Prod.ext
    (sE (by change (2 * p.1.1 - 1 + 1) / 2 = p.1.1; ring))
    (sE (by ext i; simp [Fin.tail]))
  right_inv y := sE (by
    ext j; refine Fin.cases ?_ (fun i => ?_) j
    · change 2 * ((y.1 0 + 1) / 2) - 1 = y.1 0; ring
    · simp [Fin.tail])
  continuous_toFun := (cP fun j => Fin.cases
    (((cC.mul (cV.comp cF)).sub cC))
    (fun i => (cA i).comp (cV.comp cN)) j).subtype_mk _
  continuous_invFun := Continuous.prodMk
    ((((cA 0).comp cV).add cC |>.div_const 2).subtype_mk _)
    ((cP fun i => (cA i.succ).comp cV).subtype_mk _)
theorem MS {d : ℕ} (p : uI × L4 d) :
    (Mh d p).1 ∈ cS (0 : Fin (d + 1) → ℝ) 1 ↔
      (p.1 = 0 ∨ p.1 = 1 ∨ p.2.1 ∈ cS (0 : Fin d → ℝ) 1) := by
  have hle : ‖(Mh d p).1‖ ≤ 1 := LG (Mh d p)
  have hmax : ‖(Mh d p).1‖ = max |2 * p.1.1 - 1| ‖p.2.1‖ := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · rw [mI (le_max_of_le_left (g4_ _))]
      intro j; refine Fin.cases ?_ (fun i => ?_) j
      · simpa [Mh] using e3_ |2 * p.1.1 - 1| ‖p.2.1‖
      · simpa [Mh] using (g7_ p.2.1 i).trans (e4_ _ _)
    · simpa [Mh] using g7_ (Mh d p).1 0
    · rw [mI (nN _)]
      intro i; simpa [Mh] using g7_ (Mh d p).1 i.succ
  have ha_le : |2 * p.1.1 - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  have hb_le : ‖p.2.1‖ ≤ 1 := LG p.2
  have ha_eq : |2 * p.1.1 - 1| = 1 ↔ (p.1 = 0 ∨ p.1 = 1) := by
    rw [abs_eq (e0_ : (0 : ℝ) ≤ 1)]
    constructor
    · rintro (h | h)
      · exact Or.inr (sE (by change p.1.1 = 1; linarith))
      · exact Or.inl (sE (by change p.1.1 = 0; linarith))
    · rintro (h0 | h1)
      · right; rw [h0]; change 2 * (0 : ℝ) - 1 = -1; norm_num
      · left; rw [h1]; change 2 * (1 : ℝ) - 1 = 1; norm_num
  simp only [mS, dZ, hmax]
  constructor
  · intro hm
    rcases max_choice |2 * p.1.1 - 1| ‖p.2.1‖ with h | h
    · rw [h] at hm; exact (ha_eq.mp hm).elim Or.inl (Or.inr ∘ Or.inl)
    · rw [h] at hm; exact Or.inr (Or.inr hm)
  · rintro (h0 | h1 | hs)
    · exact le_antisymm (max_le ha_le hb_le) ((ha_eq.mpr (Or.inl h0)).symm.trans_le (e3_ _ _))
    · exact le_antisymm (max_le ha_le hb_le) ((ha_eq.mpr (Or.inr h1)).symm.trans_le (e3_ _ _))
    · exact le_antisymm (max_le ha_le hb_le) (hs.symm.trans_le (e4_ _ _))
theorem M5.extend_simplex_prism {k d : ℕ} {X : Type*} [TopologicalSpace X]
    (hX : M5 k X) (hd : d + 1 ≤ k + 1)
    (f₀ f₁ : MP d → X) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (hside : uI × {t : MP d // Qb t} → X) (hside_c : Continuous hside)
    (hside0 : ∀ t, hside (0, t) = f₀ t.1) (hside1 : ∀ t, hside (1, t) = f₁ t.1) :
    ∃ H : uI × MP d → X, Continuous H ∧
      (∀ t, H (0, t) = f₀ t) ∧ (∀ t, H (1, t) = f₁ t) ∧
      (∀ s (t : {t : MP d // Qb t}), H (s, t.1) = hside (s, t)) := by
  let e : uI × MP d ≃ₜ L4 (d + 1) :=
    ((Homeomorph.refl uI).prodCongr (Mm d)).trans (Mh d)
  let B0 : Set (L5 (d + 1)) := {y | (e.symm (L6 (d + 1) y)).1 = 0}
  let B1 : Set (L5 (d + 1)) := {y | (e.symm (L6 (d + 1) y)).1 = 1}
  let Bs : Set (L5 (d + 1)) := {y | Qb (e.symm (L6 (d + 1) y)).2}
  have hback : Continuous (fun y : L5 (d + 1) => e.symm (L6 (d + 1) y)) :=
    e.symm.continuous.comp (Q6 (d + 1))
  have hB0c : IsClosed B0 := a2_ (cF.comp hback) cC
  have hB1c : IsClosed B1 := a2_ (cF.comp hback) cC
  have hBsc : IsClosed Bs := by
    have : Bs = {y | (Mm d (e.symm (L6 (d + 1) y)).2).1 ∈
        cS (0 : Fin d → ℝ) 1} := by
      ext y; exact (Mk _).symm
    rw [this]
    exact Metric.isClosed_sphere.preimage (cV.comp
      ((Mm d).continuous.comp (cN.comp hback)))
  have hcov : ∀ y : L5 (d + 1), y ∈ B0 ∨ y ∈ B1 ∨ y ∈ Bs := fun y => by
    let p := e.symm (L6 (d + 1) y)
    have hp : (e p).1 ∈ cS (0 : Fin (d + 1) → ℝ) 1 := by
      simpa [p, L6] using y.2
    rcases (MS (p.1, Mm d p.2)).mp hp with h0 | h1 | hs
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ((Mk p.2).mp hs))
  classical
  let φ : L5 (d + 1) → X := fun y =>
    let p := e.symm (L6 (d + 1) y)
    if h0 : p.1 = 0 then f₀ p.2
    else if h1 : p.1 = 1 then f₁ p.2
    else hside (p.1, ⟨p.2, ((hcov y).resolve_left h0).resolve_left h1⟩)
  have hφs : ∀ y (hy : y ∈ Bs), φ y =
      hside ((e.symm (L6 (d + 1) y)).1, ⟨(e.symm (L6 (d + 1) y)).2, hy⟩) := by
    intro y hy
    dsimp only [φ]
    split_ifs with h0 h1
    · rw [h0, hside0]
    · rw [h1, hside1]
    · rfl
  have hφ : Continuous φ := by
    let S : Fin 3 → Set (L5 (d + 1)) := ![B0, B1, Bs]
    refine LO (S := S)
      (fun i => by fin_cases i <;> assumption)
      (fun y => by rcases hcov y with h | h | h
                   · exact ⟨0, h⟩
                   · exact ⟨1, h⟩
                   · exact ⟨2, h⟩)
      (fun i => by
        fin_cases i
        · refine ((hf₀.comp (cN.comp hback)).continuousOn).congr fun y hy => ?_
          have hy0 : (e.symm (L6 (d + 1) y)).1 = 0 := hy
          change φ y = f₀ (e.symm (L6 (d + 1) y)).2
          dsimp only [φ]; rw [dif_pos hy0]
        · refine ((hf₁.comp (cN.comp hback)).continuousOn).congr fun y hy => ?_
          have hy1 : (e.symm (L6 (d + 1) y)).1 = 1 := hy
          have hne : (e.symm (L6 (d + 1) y)).1 ≠ 0 := by rw [hy1]; exact one_ne_zero
          change φ y = f₁ (e.symm (L6 (d + 1) y)).2
          dsimp only [φ]; rw [dif_neg hne, dif_pos hy1]
        · exact continuousOn_iff_continuous_restrict.mpr
            ((hside_c.comp (Continuous.prodMk
              (cF.comp (hback.comp cV))
              ((cN.comp (hback.comp cV)).subtype_mk _))).congr
              fun y => (hφs y.1 y.2).symm))
  obtain ⟨G, hG, hGφ⟩ := hX (d + 1) hd φ hφ
  refine ⟨G ∘ e, hG.comp e.continuous, fun t => ?_, fun t => ?_, fun s t => ?_⟩
  · let y : L5 (d + 1) := ⟨(e (0, t)).1,
      (MS (0, Mm d t)).mpr (Or.inl rfl)⟩
    change G (e (0, t)) = f₀ t
    have : e (0, t) = L6 (d + 1) y := rfl
    rw [this, hGφ y]
    have hsym : e.symm (L6 (d + 1) y) = (0, t) := e.symm_apply_apply (0, t)
    have h0 : (e.symm (L6 (d + 1) y)).1 = 0 := congrArg Prod.fst hsym
    have h2 : (e.symm (L6 (d + 1) y)).2 = t := congrArg Prod.snd hsym
    dsimp only [φ]; rw [dif_pos h0, h2]
  · let y : L5 (d + 1) := ⟨(e (1, t)).1,
      (MS (1, Mm d t)).mpr (Or.inr (Or.inl rfl))⟩
    change G (e (1, t)) = f₁ t
    have : e (1, t) = L6 (d + 1) y := rfl
    rw [this, hGφ y]
    have hsym : e.symm (L6 (d + 1) y) = (1, t) := e.symm_apply_apply (1, t)
    have h1 : (e.symm (L6 (d + 1) y)).1 = 1 := congrArg Prod.fst hsym
    have hne : (e.symm (L6 (d + 1) y)).1 ≠ 0 := by rw [h1]; exact one_ne_zero
    have h2 : (e.symm (L6 (d + 1) y)).2 = t := congrArg Prod.snd hsym
    dsimp only [φ]; rw [dif_neg hne, dif_pos h1, h2]
  · let y : L5 (d + 1) := ⟨(e (s, t.1)).1,
      (MS (s, Mm d t.1)).mpr
        (Or.inr (Or.inr ((Mk t.1).mpr t.2)))⟩
    change G (e (s, t.1)) = hside (s, t)
    have : e (s, t.1) = L6 (d + 1) y := rfl
    have hsym : e.symm (L6 (d + 1) y) = (s, t.1) := e.symm_apply_apply (s, t.1)
    rw [this, hGφ y, hφs y (by change Qb (e.symm _).2; rw [hsym]; exact t.2)]
    simp [hsym]
def Pb (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) : LE (Fin d → ℝ) where
  toFun u :=
    let c : ℝ := (r : ℝ) / ((d : ℝ) + 1)
    fU.sup' Finset.univ_nonempty fun j : Fin (d + 1) =>
      max (-L3 d u j / c) (L3 d u j / (1 - c))
  cont := Continuous.finset_sup'_apply _ fun j _ =>
    (((cA j).comp (MV d)).neg.div_const _).max
      (((cA j).comp (MV d)).div_const _)
  nonneg u := by
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hc_pos : (0 : ℝ) < (r : ℝ) / ((d : ℝ) + 1) := div_pos hr_pos hd1
    have h1c_pos : (0 : ℝ) < 1 - (r : ℝ) / ((d : ℝ) + 1) := by
      rw [sub_pos, div_lt_one hd1]; exact_mod_cast Nat.lt_succ_of_le hrd
    refine le_trans ?_ (Finset.le_sup'
      (f := fun j : Fin (d + 1) => max (-L3 d u j / ((r : ℝ) / ((d : ℝ) + 1)))
        (L3 d u j / (1 - (r : ℝ) / ((d : ℝ) + 1)))) (fM 0))
    by_cases h0 : 0 ≤ L3 d u 0
    · exact le_trans (g1_ h0 h1c_pos.le) (e4_ _ _)
    · push_neg at h0; exact le_trans (g1_ (by linarith) hc_pos.le) (e3_ _ _)
  homog a ha u := by
    let c : ℝ := (r : ℝ) / ((d : ℝ) + 1)
    have term_eq : ∀ j : Fin (d + 1),
        max (-(a * L3 d u j) / c) ((a * L3 d u j) / (1 - c)) =
          a * max (-L3 d u j / c) (L3 d u j / (1 - c)) := fun j => by
      rw [mul_max_of_nonneg _ _ ha]; congr 1 <;> ring
    change (fU.sup' Finset.univ_nonempty fun j =>
      max (-L3 d (a • u) j / c) (L3 d (a • u) j / (1 - c))) =
      a * fU.sup' Finset.univ_nonempty fun j =>
        max (-L3 d u j / c) (L3 d u j / (1 - c))
    simp only [Jo, Pi.smul_apply, smul_eq_mul, term_eq]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]; intro j _
      exact mul_le_mul_of_nonneg_left (Finset.le_sup'
        (f := fun k => max (-L3 d u k / c) (L3 d u k / (1 - c)))
        (fM j)) ha
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun k : Fin (d + 1) => max (-L3 d u k / c) (L3 d u k / (1 - c)))
      rw [hj]; exact Finset.le_sup'
        (f := fun k => a * max (-L3 d u k / c) (L3 d u k / (1 - c)))
        (fM j)
  pos_of_ne {u} hu := by
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hc_pos : (0 : ℝ) < (r : ℝ) / ((d : ℝ) + 1) :=
      div_pos (Nat.cast_pos.mpr (by omega)) hd1
    have h1c_pos : (0 : ℝ) < 1 - (r : ℝ) / ((d : ℝ) + 1) := by
      rw [sub_pos, div_lt_one hd1]; exact_mod_cast Nat.lt_succ_of_le hrd
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (Z7.not.mpr hu)
    refine lt_of_lt_of_le ?_ (Finset.le_sup'
      (f := fun k : Fin (d + 1) => max (-L3 d u k / ((r : ℝ) / ((d : ℝ) + 1)))
        (L3 d u k / (1 - (r : ℝ) / ((d : ℝ) + 1)))) (fM j))
    rcases lt_or_gt_of_ne hj with h | h
    · exact lt_of_lt_of_le (div_pos (neg_pos.mpr h) hc_pos) (e3_ _ _)
    · exact lt_of_lt_of_le (div_pos h h1c_pos) (e4_ _ _)
def Zu (d r : ℕ) : Type :=
  {t : Fin (d + 1) → ℝ // (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧ ∑ j, t j = (r : ℝ)}
instance (d r : ℕ) : TopologicalSpace (Zu d r) := instTopologicalSpaceSubtype
theorem Jz {d r : ℕ} (t : Zu d r) :
    ∑ j : Fin (d + 1), (t.1 j - (r : ℝ) / ((d : ℝ) + 1)) = 0 := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hc : ∑ _j : Fin (d + 1), (r : ℝ) / ((d : ℝ) + 1) = (r : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact mul_div_cancel₀ _ hd1.ne'
  rw [mE, t.2.2, hc, sub_self]
def PC (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    Zu d r ≃ₜ {u : Fin d → ℝ // (Pb d r hr1 hrd).toFun u ≤ 1} where
  toFun t := ⟨fun i => t.1 i.castSucc - (r : ℝ) / ((d : ℝ) + 1), by
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hc_pos : (0 : ℝ) < (r : ℝ) / ((d : ℝ) + 1) := div_pos (Nat.cast_pos.mpr (by omega)) hd1
    have h1c_pos : (0 : ℝ) < 1 - (r : ℝ) / ((d : ℝ) + 1) := by
      rw [sub_pos, div_lt_one hd1]; exact_mod_cast Nat.lt_succ_of_le hrd
    have hret := MT (Jz t)
    change fU.sup' Finset.univ_nonempty _ ≤ 1
    rw [Finset.sup'_le_iff]; intro j _; rw [hret]
    exact max_le ((div_le_one hc_pos).mpr (by linarith [(t.2.1 j).1]))
      ((div_le_one h1c_pos).mpr (by linarith [(t.2.1 j).2]))⟩
  invFun u := ⟨fun j => L3 d u.1 j + (r : ℝ) / ((d : ℝ) + 1), by
    let c : ℝ := (r : ℝ) / ((d : ℝ) + 1)
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr (by omega)) hd1
    have h1c_pos : 0 < 1 - c := by
      rw [sub_pos, div_lt_one hd1]; exact_mod_cast Nat.lt_succ_of_le hrd
    have hle : ∀ j, max (-L3 d u.1 j / c) (L3 d u.1 j / (1 - c)) ≤ 1 :=
      fun j => (Finset.le_sup' (f := fun k =>
        max (-L3 d u.1 k / c) (L3 d u.1 k / (1 - c)))
        (fM j)).trans u.2
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · have := (div_le_one hc_pos).mp ((e3_ _ _).trans (hle j)); linarith
    · have := (div_le_one h1c_pos).mp ((e4_ _ _).trans (hle j)); linarith
    · rw [fA, ZL, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; exact mul_div_cancel₀ _ hd1.ne'⟩
  left_inv t := sE (by
    have hret := MT (Jz t)
    ext j; have := congr_fun hret j; dsimp at this ⊢; linarith)
  right_inv u := sE (by ext i; simp [L3])
  continuous_toFun := (cP fun i =>
    ((cA i.castSucc).comp cV).sub
      cC).subtype_mk _
  continuous_invFun := (cP fun j =>
    ((cA j).comp ((MV d).comp
      cV)).add cC).subtype_mk _
def Mi (d r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    Zu d r ≃ₜ L4 d :=
  (PC d r hr1 hrd).trans (Pb d r hr1 hrd).diskHomeo
theorem Qq {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d)
    (t : Zu d r) :
    (Mi d r hr1 hrd t).1 ∈ Metric.ball (0 : Fin d → ℝ) 1 ↔
      ∀ j : Fin (d + 1), 0 < t.1 j ∧ t.1 j < 1 := by
  let c : ℝ := (r : ℝ) / ((d : ℝ) + 1)
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr (by omega)) hd1
  have h1c_pos : 0 < 1 - c := by
    rw [sub_pos, div_lt_one hd1]; exact_mod_cast Nat.lt_succ_of_le hrd
  have hsum : ∑ j : Fin (d + 1), (t.1 j - c) = 0 := by
    rw [mE, t.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; dsimp only [c]; linarith [mul_div_cancel₀ (r : ℝ) hd1.ne']
  have hret := MT hsum
  rw [Mi, Homeomorph.trans_apply, LE.diskHomeo_mem_ball]
  change (fU.sup' Finset.univ_nonempty fun j =>
    max (-L3 d (fun i => t.1 i.castSucc - c) j / c)
      (L3 d (fun i => t.1 i.castSucc - c) j / (1 - c))) < 1 ↔ _
  simp only [hret, Finset.sup'_lt_iff Finset.univ_nonempty, fM, forall_true_left,
    max_lt_iff, div_lt_one hc_pos, div_lt_one h1c_pos]
  exact forall_congr' fun j => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
theorem LK {α : Type*} (s : Finset α) (f : α → ℝ) {i : α} (hi : i ∈ s) :
    f i ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty i hi).elim
  | @insert j s hj ih =>
    rw [Finset.fold_insert hj]
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact e3_ _ _
    · exact (ih hmem).trans (e4_ _ _)
theorem LN {α : Type*} (s : Finset α) (f : α → ℝ) :
    (0 : ℝ) ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.fold_insert hj]; exact ih.trans (e4_ _ _)
def Zt {m : ℕ} (r : ℕ) (t : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ (r : ℝ) - 1 ≤ ∑ i, t i ∧ ∑ i, t i ≤ (r : ℝ)
def J9 {m : ℕ} (r : ℕ) (t : Fin m → ℝ) : Prop :=
  (∃ i, t i = 0 ∨ t i = 1) ∨ ∑ i, t i = (r : ℝ) - 1
def Zj (m r : ℕ) (t : Fin m → ℝ) : ℝ :=
  let p : ℝ := ((r : ℝ) + 1 / 2) / (m : ℝ)
  max (((r : ℝ) + 1 / 2 - ∑ i, t i) / (3 / 2 : ℝ))
    (fU.fold max 0 fun i : Fin m => max ((p - t i) / p) ((t i - p) / (1 - p)))
def Ln (m r : ℕ) (t : Fin m → ℝ) : Fin m → ℝ :=
  let p : ℝ := ((r : ℝ) + 1 / 2) / (m : ℝ)
  let μ : ℝ := Zj m r t
  fun i => p + (t i - p) / μ
theorem Jn (m r : ℕ) (hm : 2 ≤ m) (hr1 : 1 ≤ r) (hrm : r + 1 ≤ m) :
    ContinuousOn (Ln m r) {t | Zt r t} := by
  have hc_fold : ∀ s : Finset (Fin m), Continuous (fun t : Fin m → ℝ =>
      s.fold max 0 fun i => max ((((r : ℝ) + 1 / 2) / m - t i) / (((r : ℝ) + 1 / 2) / m))
        ((t i - ((r : ℝ) + 1 / 2) / m) / (1 - ((r : ℝ) + 1 / 2) / m))) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using cC
    | @insert i s hi ih =>
      simp only [Finset.fold_insert hi]
      exact (((cC.sub (cA i)).div_const _).max
        (((cA i).sub cC).div_const _)).max ih
  have hc_μ : Continuous (Zj m r) :=
    ((cC.sub (continuous_finset_sum _ fun i _ => cA i)).div_const _).max
      (hc_fold fU)
  have hμ_pos : ∀ t ∈ {t | Zt r t}, Zj m r t ≠ 0 := fun t ht => by
    have h1 : (1 / 3 : ℝ) ≤ ((r : ℝ) + 1 / 2 - ∑ i, t i) / (3 / 2 : ℝ) := by
      have : ∑ i, t i ≤ (r : ℝ) := ht.2.2; linarith
    have h2 : (1 / 3 : ℝ) ≤ Zj m r t := h1.trans (e3_ _ _)
    linarith
  have _ := hm; have _ := hr1; have _ := hrm
  exact continuousOn_pi.mpr fun i => continuousOn_const.add
    (((cA i).sub cC).continuousOn.div hc_μ.continuousOn hμ_pos)
theorem ZX {m r : ℕ} (hm : 2 ≤ m) (hr1 : 1 ≤ r) (hrm : r + 1 ≤ m)
    {t : Fin m → ℝ} (ht : Zt r t) :
    Zt r (Ln m r t) ∧
      J9 r (Ln m r t) ∧
      (J9 r t → Ln m r t = t) ∧
      (∀ e : Fin m ≃ Fin m,
        Ln m r (t ∘ e) = Ln m r t ∘ e) := by
  let p : ℝ := ((r : ℝ) + 1 / 2) / (m : ℝ)
  let μ : ℝ := Zj m r t
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr_ge : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr1
  have hrm_le : (r : ℝ) + 1 ≤ m := by exact_mod_cast hrm
  have hp_pos : 0 < p := div_pos (by linarith) hm_pos
  have h1p_pos : 0 < 1 - p := by
    rw [sub_pos, div_lt_one hm_pos]; linarith
  have hpsum : (m : ℝ) * p = (r : ℝ) + 1 / 2 := mul_div_cancel₀ _ hm_pos.ne'
  let a : ℝ := ((r : ℝ) + 1 / 2 - ∑ i, t i) / (3 / 2 : ℝ)
  let g : Fin m → ℝ := fun i => max ((p - t i) / p) ((t i - p) / (1 - p))
  have ha_lo : (1 / 3 : ℝ) ≤ a := by dsimp [a]; linarith [ht.2.2]
  have ha_hi : a ≤ 1 := by dsimp [a]; linarith [ht.2.1]
  have hg_le : ∀ i, g i ≤ μ := fun i =>
    (LK fU g (fM i)).trans (e4_ _ _)
  have ha_le : a ≤ μ := e3_ _ _
  have hμ_pos : 0 < μ := by linarith
  have hμ_le1 : μ ≤ 1 := by
    refine max_le ha_hi ?_
    rw [Finset.fold_max_le]
    refine ⟨e0_, fun i _ => max_le ?_ ?_⟩
    · rw [div_le_one hp_pos]; linarith [(ht.1 i).1]
    · rw [div_le_one h1p_pos]; linarith [(ht.1 i).2]
  have hcoord : ∀ i, 0 ≤ Ln m r t i ∧ Ln m r t i ≤ 1 := fun i => by
    change 0 ≤ p + (t i - p) / μ ∧ p + (t i - p) / μ ≤ 1
    have h1 : (p - t i) / p ≤ μ := (e3_ _ _).trans (hg_le i)
    have h2 : (t i - p) / (1 - p) ≤ μ := (e4_ _ _).trans (hg_le i)
    rw [div_le_iff₀ hp_pos] at h1
    rw [div_le_iff₀ h1p_pos] at h2
    constructor
    · have hle' : (-p) * μ ≤ t i - p := by linarith
      have := (le_div_iff₀ hμ_pos).mpr hle'; linarith
    · have : t i - p ≤ (1 - p) * μ := by linarith
      have := (div_le_iff₀ hμ_pos).mpr this; linarith
  have hsum_out : ∑ i, Ln m r t i =
      (r : ℝ) + 1 / 2 - ((r : ℝ) + 1 / 2 - ∑ i, t i) / μ := by
    change ∑ i : Fin m, (p + (t i - p) / μ) = _
    simp only [fA, ← Finset.sum_div, mE,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpsum]
    ring
  have hsum_lo : (r : ℝ) - 1 ≤ ∑ i, Ln m r t i := by
    rw [hsum_out]
    have : (r : ℝ) + 1 / 2 - ∑ i, t i ≤ (3 / 2 : ℝ) * μ := by
      have := ha_le; dsimp [a] at this; linarith
    have := (div_le_iff₀ hμ_pos).mpr this; linarith
  have hsum_hi : ∑ i, Ln m r t i ≤ (r : ℝ) := by
    rw [hsum_out]
    have hnn : 0 ≤ (r : ℝ) + 1 / 2 - ∑ i, t i := by linarith [ht.2.2]
    have hge : (r : ℝ) + 1 / 2 - ∑ i, t i ≤ ((r : ℝ) + 1 / 2 - ∑ i, t i) / μ := by
      rw [le_div_iff₀ hμ_pos]
      calc (r : ℝ) + 1 / 2 - ∑ i, t i = ((r : ℝ) + 1 / 2 - ∑ i, t i) * 1 := (mul_one _).symm
        _ ≥ ((r : ℝ) + 1 / 2 - ∑ i, t i) * μ := mul_le_mul_of_nonneg_left hμ_le1 hnn
    linarith [ht.2.2]
  have hexit : J9 r (Ln m r t) := by
    have hmem : μ = a ∨ ∃ i : Fin m, μ = g i := by
      rcases max_choice a (fU.fold max 0 g) with h | h
      · exact Or.inl h
      · have hfold : ∀ s : Finset (Fin m), s.fold max 0 g = 0 ∨ ∃ i ∈ s, s.fold max 0 g = g i := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => exact Or.inl rfl
          | @insert i s hi ih =>
            rw [Finset.fold_insert hi]
            rcases max_choice (g i) (s.fold max 0 g) with hm' | hm'
            · exact Or.inr ⟨i, Finset.mem_insert_self i s, hm'⟩
            · rw [hm']; exact ih.imp id fun ⟨j, hj, he⟩ => ⟨j, Finset.mem_insert_of_mem hj, he⟩
        rcases hfold fU with h0 | ⟨i, _, hi⟩
        · exfalso; have : μ = 0 := h.trans h0; linarith
        · exact Or.inr ⟨i, h.trans hi⟩
    rcases hmem with hμa | ⟨i, hμi⟩
    · right; rw [hsum_out, hμa]
      have hne : (r : ℝ) + 1 / 2 - ∑ j, t j ≠ 0 := by linarith [ht.2.2]
      have hval : ((r : ℝ) + 1 / 2 - ∑ j, t j) / a = 3 / 2 := by
        dsimp only [a]; rw [div_eq_iff (div_ne_zero hne (by norm_num))]; ring
      rw [hval]; ring
    · left; refine ⟨i, ?_⟩
      rcases max_choice ((p - t i) / p) ((t i - p) / (1 - p)) with hc | hc
      · left; change p + (t i - p) / μ = 0
        have hμeq : μ = (p - t i) / p := hμi.trans hc
        have hpt : p - t i ≠ 0 := fun h0 => by rw [h0, zero_div] at hμeq; linarith
        have hpne : p ≠ 0 := hp_pos.ne'
        have hval : (t i - p) / ((p - t i) / p) = -p := by
          rw [div_eq_iff (div_ne_zero hpt hpne)]
          calc t i - p = -(p - t i) := by ring
            _ = -p * ((p - t i) / p) := by rw [neg_mul, mul_div_cancel₀ _ hpne]
        rw [hμeq, hval, add_neg_cancel]
      · right; change p + (t i - p) / μ = 1
        have hμeq : μ = (t i - p) / (1 - p) := hμi.trans hc
        have htp : t i - p ≠ 0 := fun h0 => by rw [h0, zero_div] at hμeq; linarith
        have h1pne : 1 - p ≠ 0 := h1p_pos.ne'
        rw [hμeq]; field_simp; ring
  have hfix : J9 r t → Ln m r t = t := by
    intro he
    have hμ1 : μ = 1 := by
      refine le_antisymm hμ_le1 ?_
      rcases he with ⟨i, hi | hi⟩ | hs
      · have h1 : (1 : ℝ) ≤ g i := by
          dsimp only [g]; rw [hi, sub_zero, div_self hp_pos.ne']; exact e3_ _ _
        exact h1.trans (hg_le i)
      · have h1 : (1 : ℝ) ≤ g i := by
          dsimp only [g]; rw [hi, div_self h1p_pos.ne']; exact e4_ _ _
        exact h1.trans (hg_le i)
      · have : a = 1 := by dsimp [a]; rw [hs]; norm_num
        linarith
    ext i; change p + (t i - p) / μ = t i; rw [hμ1]; ring
  have hequiv : ∀ e : Fin m ≃ Fin m,
      Ln m r (t ∘ e) = Ln m r t ∘ e := fun e => by
    have hμe : Zj m r (t ∘ e) = Zj m r t := by
      dsimp only [Zj]
      have hs : ∑ i, (t ∘ e) i = ∑ i, t i := k1_ e t
      have hf : (fU.fold max 0 fun i => g (e i)) = fU.fold max 0 g := by
        refine le_antisymm ?_ ?_
        · rw [Finset.fold_max_le]
          exact ⟨LN fU g,
            fun i _ => LK fU g (fM (e i))⟩
        · rw [Finset.fold_max_le]
          refine ⟨LN fU (fun j => g (e j)), fun i _ => ?_⟩
          have := LK fU (fun j => g (e j)) (fM (e.symm i))
          simpa [e.apply_symm_apply] using this
      rw [hs]; exact congrArg (max _) hf
    ext i; simp [Ln, hμe]
  exact ⟨⟨hcoord, hsum_lo, hsum_hi⟩, hexit, hfix, hequiv⟩
theorem ZR {e m : ℕ} (hem : e < m) {K : Type*} [PseudoMetricSpace K]
    {ι : Type*} [Fintype ι] (φ : ι → L4 e → K)
    (hφ_lip : ∀ a, ∀ u v : L4 e, dist (φ a u) (φ a v) ≤ dist u v)
    (hφ_cov : ∀ x : K, ∃ a u, φ a u = x)
    {q₁ : K → Fin m → ℝ} {L : ℝ} (hL : 0 < L)
    (hq_lip : ∀ x y : K, ‖q₁ x - q₁ y‖ ≤ L * dist x y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Fin m → ℝ, ‖p‖ < δ ∧ ∀ x : K, q₁ x ≠ p := by
  have hm1 : 1 ≤ m := by omega
  let A : ℕ := Nat.ceil ((2 * L + 1) / δ) + 1
  have hA_pos : 1 ≤ A := Nat.succ_le_succ (Nat.zero_le _)
  have hA_gt : (2 * L + 1) / δ < (A : ℝ) := by
    have h1 := Nat.le_ceil ((2 * L + 1) / δ)
    have h2 : (A : ℝ) = (Nat.ceil ((2 * L + 1) / δ) : ℝ) + 1 := by simp [A]
    linarith
  let T : ℕ := Fintype.card ι * A ^ e + 2
  have hT_pos : 1 ≤ T := by omega
  let S : ℕ := A * T
  have hS_pos : 0 < S := Nat.mul_pos (by omega) (by omega)
  have hS_r : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
  have hstep_bd : (2 * L + 1) / (S : ℝ) * (T : ℝ) < δ := by
    have hSr : (S : ℝ) = (A : ℝ) * (T : ℝ) := by simp [S]
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hAr : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
    rw [hSr, show (2 * L + 1) / ((A : ℝ) * T) * T = (2 * L + 1) / A by field_simp]
    rw [div_lt_iff₀ hAr]
    have := (div_lt_iff₀ hδ).mp hA_gt; linarith
  have hcard_lt : Fintype.card (ι × (Fin e → Fin S)) < Fintype.card (Fin m → Fin T) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, S]
    calc Fintype.card ι * (A * T) ^ e
        = (Fintype.card ι * A ^ e) * T ^ e := by rw [Nat.mul_pow]; ring
      _ < T * T ^ e := Nat.mul_lt_mul_of_pos_right (by dsimp [T]; omega)
          (Nat.pow_pos (by omega))
      _ = T ^ (e + 1) := by rw [pow_succ']
      _ ≤ T ^ m := Nat.pow_le_pow_right (by omega) hem
  let center : (Fin e → Fin S) → L4 e := fun k =>
    ⟨fun r => -1 + (2 * (k r : ℝ) + 1) / (S : ℝ), by
      rw [mC, dZ, mI e0_]
      intro r; rw [a0_, abs_le]
      have hk0 : (0 : ℝ) ≤ (k r).1 := Nat.cast_nonneg _
      have hk1 : ((k r).1 : ℝ) + 1 ≤ S := by exact_mod_cast (k r).2
      have h1 : 0 ≤ (2 * ((k r).1 : ℝ) + 1) / S := g1_ (by linarith) hS_r.le
      have h2 : (2 * ((k r).1 : ℝ) + 1) / S ≤ 2 := by
        rw [div_le_iff₀ hS_r]; linarith
      exact ⟨by linarith, by linarith⟩⟩
  have hbox_cov : ∀ u : L4 e, ∃ k : Fin e → Fin S, dist u (center k) ≤ 1 / (S : ℝ) := by
    intro u
    have hex : ∀ r : Fin e, ∃ j : Fin S, |u.1 r - (-1 + (2 * (j : ℝ) + 1) / S)| ≤ 1 / S := by
      intro r
      have hur : |u.1 r| ≤ 1 := by
        simpa [a0_] using (g7_ u.1 r).trans (LG u)
      rw [abs_le] at hur
      let n : ℕ := min (S - 1) (Nat.floor ((u.1 r + 1) * S / 2))
      refine ⟨⟨n, by omega⟩, ?_⟩
      have hnn : 0 ≤ (u.1 r + 1) * S / 2 := g1_ (g0_ (by linarith) hS_r.le) (by norm_num)
      have hhi : (u.1 r + 1) * S / 2 ≤ S := by nlinarith
      have hn_le : (n : ℝ) ≤ (u.1 r + 1) * S / 2 := by
        have h1 : n ≤ Nat.floor ((u.1 r + 1) * S / 2) := Nat.min_le_right _ _
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hnn)
      have hn_ge : (u.1 r + 1) * S / 2 ≤ (n : ℝ) + 1 := by
        by_cases hlt : Nat.floor ((u.1 r + 1) * S / 2) ≤ S - 1
        · have heq : n = Nat.floor ((u.1 r + 1) * S / 2) := Nat.min_eq_right hlt
          rw [heq]; exact (Nat.lt_floor_add_one _).le
        · have heq : n = S - 1 := Nat.min_eq_left (by omega)
          have hcast : (n : ℝ) + 1 = S := by exact_mod_cast (show n + 1 = S by omega)
          rw [hcast]; exact hhi
      have hSne : (S : ℝ) ≠ 0 := hS_r.ne'
      rw [abs_le]; constructor
      · have : (-1 + (2 * (n : ℝ) + 1) / S - u.1 r) * S ≤ 1 := by
          have h1 : (-1 + (2 * (n : ℝ) + 1) / S - u.1 r) * S = -S + 2 * n + 1 - u.1 r * S := by
            field_simp; ring
          rw [h1]; linarith
        have := (le_div_iff₀ hS_r).mpr this; linarith
      · have : (u.1 r - (-1 + (2 * (n : ℝ) + 1) / S)) * S ≤ 1 := by
          have h1 : (u.1 r - (-1 + (2 * (n : ℝ) + 1) / S)) * S = u.1 r * S + S - 2 * n - 1 := by
            field_simp; ring
          rw [h1]; linarith
        exact (le_div_iff₀ hS_r).mpr this
    choose k hk using hex
    refine ⟨k, ?_⟩
    change ‖u.1 - (center k).1‖ ≤ 1 / S
    rw [mI (by positivity)]
    intro r; simpa [a0_, center] using hk r
  let η : ℝ := (2 * L + 1) / (S : ℝ)
  have hη_pos : 0 < η := div_pos (by linarith) hS_r
  let gridPt : (Fin m → Fin T) → (Fin m → ℝ) := fun b j => η * ((b j).1 : ℝ)
  have hgrid_norm : ∀ b, ‖gridPt b‖ < δ := fun b => by
    refine lt_of_le_of_lt (mI
      (g0_ hη_pos.le (Nat.cast_nonneg T)) |>.mpr fun j => ?_) hstep_bd
    simp only [gridPt, a0_, abs_of_nonneg (g0_ hη_pos.le (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_lt (b j).2)) hη_pos.le
  have hgrid_sep : ∀ {b₁ b₂}, b₁ ≠ b₂ → η ≤ ‖gridPt b₁ - gridPt b₂‖ := by
    intro b₁ b₂ hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have h1 : (1 : ℝ) ≤ |((b₁ j).1 : ℝ) - ((b₂ j).1 : ℝ)| := by
      have hne' : (b₁ j).1 ≠ (b₂ j).1 := Fin.val_ne_of_ne hj
      rcases lt_or_gt_of_ne hne' with h | h
      · have : ((b₁ j).1 : ℝ) + 1 ≤ (b₂ j).1 := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : ((b₂ j).1 : ℝ) + 1 ≤ (b₁ j).1 := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    refine le_trans ?_ (g7_ (gridPt b₁ - gridPt b₂) j)
    simp only [Pi.sub_apply, gridPt, ← mul_sub, a0_, abs_mul, abs_of_pos hη_pos]
    nlinarith
  by_contra hall; push_neg at hall
  have hhit : ∀ b : Fin m → Fin T, ∃ ak : ι × (Fin e → Fin S),
      ‖gridPt b - q₁ (φ ak.1 (center ak.2))‖ ≤ L / S := fun b => by
    obtain ⟨x, hx⟩ := hall (gridPt b) (hgrid_norm b)
    obtain ⟨a, u, rfl⟩ := hφ_cov x
    obtain ⟨k, hk⟩ := hbox_cov u
    refine ⟨(a, k), ?_⟩
    rw [← hx]
    calc ‖q₁ (φ a u) - q₁ (φ a (center k))‖
        ≤ L * dist (φ a u) (φ a (center k)) := hq_lip _ _
      _ ≤ L * dist u (center k) := mul_le_mul_of_nonneg_left (hφ_lip a u (center k)) hL.le
      _ ≤ L * (1 / S) := mul_le_mul_of_nonneg_left hk hL.le
      _ = L / S := mul_one_div L S
  choose assign hassign using hhit
  have hinj : Function.Injective assign := by
    intro b₁ b₂ heq
    by_contra hne
    have hsep := hgrid_sep hne
    have h1 := hassign b₁
    have h2 := hassign b₂; rw [← heq] at h2
    have htri : ‖gridPt b₁ - gridPt b₂‖ ≤ 2 * L / S := by
      calc ‖gridPt b₁ - gridPt b₂‖
          = ‖(gridPt b₁ - q₁ (φ (assign b₁).1 (center (assign b₁).2))) -
              (gridPt b₂ - q₁ (φ (assign b₁).1 (center (assign b₁).2)))‖ := by congr 1; abel
        _ ≤ L / S + L / S := (norm_sub_le _ _).trans (add_le_add h1 h2)
        _ = 2 * L / S := by ring
    have : (2 * L + 1) / S ≤ 2 * L / S := hsep.trans htri
    rw [div_le_div_iff_of_pos_right hS_r] at this; linarith
  exact not_lt_of_ge (Fintype.card_le_of_injective assign hinj) hcard_lt
theorem JR {e m : ℕ} (hem : e < m) {K : Type*} [PseudoMetricSpace K]
    [CompactSpace K] {ι : Type*} [Fintype ι] (φ : ι → L4 e → K)
    (hφ_lip : ∀ a, ∀ u v : L4 e, dist (φ a u) (φ a v) ≤ dist u v)
    (hφ_cov : ∀ x : K, ∃ a u, φ a u = x)
    (q : K → Fin m → ℝ) (hq : Continuous q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q₁ : K → Fin m → ℝ) (p : Fin m → ℝ),
      Continuous q₁ ∧ (∀ x, ‖q₁ x - q x‖ < δ) ∧ ‖p‖ < δ ∧ ∀ x, q₁ x ≠ p := by
  by_cases hneK : Nonempty K
  · obtain ⟨ρ, hρ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hq) δ hδ
    obtain ⟨pts, hpts⟩ := isCompact_univ.elim_finite_subcover
      (fun z : K => Metric.ball z (ρ / 2)) (fun z => Metric.isOpen_ball)
      (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hρ)⟩)
    have hpts_ne : pts.Nonempty := by
      obtain ⟨x₀⟩ := hneK
      have := hpts (mem_univ x₀)
      simp only [mem_iUnion] at this
      obtain ⟨z, hz, _⟩ := this
      exact ⟨z, hz⟩
    let w : K → K → ℝ := fun z x => max 0 (ρ - dist x z)
    let D : K → ℝ := fun x => ∑ z ∈ pts, w z x
    have hw_nn : ∀ z x, 0 ≤ w z x := fun z x => e3_ _ _
    have hD_lo : ∀ x, ρ / 2 ≤ D x := fun x => by
      have hx := hpts (mem_univ x)
      simp only [mem_iUnion, mB] at hx
      obtain ⟨z, hz, hxz⟩ := hx
      have hwz : ρ / 2 ≤ w z x := le_trans (by linarith) (e4_ 0 (ρ - dist x z))
      exact hwz.trans (fC (fun z' _ => hw_nn z' x) hz)
    have hD_pos : ∀ x, 0 < D x := fun x => lt_of_lt_of_le (half_pos hρ) (hD_lo x)
    let N : K → Fin m → ℝ := fun x => ∑ z ∈ pts, w z x • q z
    let q₁ : K → Fin m → ℝ := fun x => (D x)⁻¹ • N x
    have hw_c : ∀ z, Continuous (w z) := fun z =>
      cC.max (cC.sub (cI.dist cC))
    have hq₁_c : Continuous q₁ :=
      ((continuous_finset_sum pts fun z _ => hw_c z).inv₀ fun x => (hD_pos x).ne').smul
        (continuous_finset_sum pts fun z _ => (hw_c z).smul cC)
    have hq₁_close : ∀ x, ‖q₁ x - q x‖ < δ := fun x => by
      have hdiff : q₁ x - q x = (D x)⁻¹ • ∑ z ∈ pts, w z x • (q z - q x) := by
        have hsum_w : ∑ z ∈ pts, w z x • (q z - q x) = N x - D x • q x := by
          simp only [smul_sub, mE, N, D, Finset.sum_smul]
        rw [hsum_w, smul_sub, smul_smul, inv_mul_cancel₀ (hD_pos x).ne', one_smul]
      rw [hdiff, norm_smul, a0_, abs_of_pos (inv_pos.mpr (hD_pos x))]
      have hsum_lt : ‖∑ z ∈ pts, w z x • (q z - q x)‖ < D x * δ := by
        refine lt_of_le_of_lt (norm_sum_le _ _) ?_
        have hstrict : ∃ z ∈ pts, 0 < w z x := by
          have := hpts (mem_univ x); simp only [mem_iUnion, mB] at this
          obtain ⟨z, hz, hxz⟩ := this
          exact ⟨z, hz, lt_of_lt_of_le (by linarith) (e4_ 0 (ρ - dist x z))⟩
        calc ∑ z ∈ pts, ‖w z x • (q z - q x)‖
            < ∑ z ∈ pts, w z x * δ := by
              refine Finset.sum_lt_sum (fun z _ => ?_) ?_
              · rw [norm_smul, a0_, abs_of_nonneg (hw_nn z x)]
                by_cases hw0 : w z x = 0
                · simp [hw0]
                · have hpos : 0 < w z x := e9_ (hw_nn z x) (Ne.symm hw0)
                  have hlt : dist x z < ρ := by
                    have : w z x = ρ - dist x z :=
                      (max_choice 0 (ρ - dist x z)).resolve_left hpos.ne'
                    linarith
                  exact mul_le_mul_of_nonneg_left (by rw [dist_comm] at hlt; exact (huc hlt).le)
                    hpos.le
              · obtain ⟨z, hz, hwz⟩ := hstrict
                refine ⟨z, hz, ?_⟩
                rw [norm_smul, a0_, abs_of_pos hwz]
                have hlt : dist z x < ρ := by
                  rw [dist_comm]
                  have : w z x = ρ - dist x z :=
                    (max_choice 0 (ρ - dist x z)).resolve_left hwz.ne'
                  linarith
                exact mul_lt_mul_of_pos_left (huc hlt) hwz
          _ = D x * δ := (Finset.sum_mul pts (fun z => w z x) δ).symm
      calc (D x)⁻¹ * ‖∑ z ∈ pts, w z x • (q z - q x)‖
          < (D x)⁻¹ * (D x * δ) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr (hD_pos x))
        _ = δ := inv_mul_cancel_left₀ (hD_pos x).ne' δ
    have hw_lip : ∀ z x y, |w z x - w z y| ≤ dist x y := fun z x y => by
      have hdn : 0 ≤ dist x y := dist_nonneg
      have h1 : w z x ≤ w z y + dist x y := by
        refine max_le (g3_ (hw_nn z y) hdn) ?_
        have hwy : ρ - dist y z ≤ w z y := e4_ _ _
        have htr : dist y z ≤ dist x y + dist x z := by
          rw [dist_comm x y]; exact dist_triangle y x z
        linarith
      have h2 : w z y ≤ w z x + dist x y := by
        refine max_le (g3_ (hw_nn z x) hdn) ?_
        have hwx : ρ - dist x z ≤ w z x := e4_ _ _
        have htr : dist x z ≤ dist x y + dist y z := dist_triangle x y z
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let Mq : ℝ := (∑ z ∈ pts, ‖q z‖) + 1
    have hMq_pos : 0 < Mq := by
      have : 0 ≤ ∑ z ∈ pts, ‖q z‖ := fN fun z _ => nN _
      dsimp [Mq]; linarith
    have hq₁_bd : ∀ x, ‖q₁ x‖ ≤ Mq := fun x => by
      rw [show ‖q₁ x‖ = (D x)⁻¹ * ‖N x‖ by
        rw [norm_smul, a0_, abs_of_pos (inv_pos.mpr (hD_pos x))]]
      have hN : ‖N x‖ ≤ D x * Mq := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun z hz => ?_
        rw [norm_smul, a0_, abs_of_nonneg (hw_nn z x)]
        have hqz : ‖q z‖ ≤ Mq := by
          have := fC (f := fun z' => ‖q z'‖) (fun _ _ => nN _) hz
          dsimp [Mq]; linarith
        exact mul_le_mul_of_nonneg_left hqz (hw_nn z x)
      exact ((inv_mul_le_iff₀ (hD_pos x)).mpr hN)
    let L : ℝ := (2 / ρ) * (Mq + (pts.card : ℝ) * Mq) + 1
    have hL_pos : 0 < L := by positivity
    have hq₁_lip : ∀ x y, ‖q₁ x - q₁ y‖ ≤ L * dist x y := fun x y => by
      have hid : q₁ x - q₁ y = (D x)⁻¹ • ((N x - N y) - (D x - D y) • q₁ y) := by
        have hNy : (D x)⁻¹ • N y = ((D x)⁻¹ * D y) • q₁ y := by
          dsimp only [q₁]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hD_pos y).ne', mul_one]
        have hNx : (D x)⁻¹ • N x = q₁ x := rfl
        have hDx : (D x)⁻¹ • (D x • q₁ y) = q₁ y := by
          rw [smul_smul, inv_mul_cancel₀ (hD_pos x).ne', one_smul]
        have hDy : (D x)⁻¹ • (D y • q₁ y) = ((D x)⁻¹ * D y) • q₁ y := by rw [smul_smul]
        rw [smul_sub, smul_sub, sub_smul, smul_sub, hNx, hNy, hDx, hDy]; abel
      have hN_lip : ‖N x - N y‖ ≤ Mq * dist x y := by
        have hNeq : N x - N y = ∑ z ∈ pts, (w z x - w z y) • q z := by
          simp only [sub_smul]
          exact (mE (s := pts) (fun z => w z x • q z) (fun z => w z y • q z)).symm
        rw [hNeq]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ z ∈ pts, ‖(w z x - w z y) • q z‖
            ≤ ∑ z ∈ pts, dist x y * ‖q z‖ := Finset.sum_le_sum fun z _ => by
              rw [norm_smul, a0_]
              exact mul_le_mul_of_nonneg_right (hw_lip z x y) (nN _)
          _ = (∑ z ∈ pts, ‖q z‖) * dist x y := by rw [← Finset.mul_sum, mul_comm]
          _ ≤ Mq * dist x y := mul_le_mul_of_nonneg_right (by dsimp [Mq]; linarith) dist_nonneg
      have hD_lip : |D x - D y| ≤ (pts.card : ℝ) * dist x y := by
        have hDeq : D x - D y = ∑ z ∈ pts, (w z x - w z y) :=
          (mE (s := pts) (fun z => w z x) (fun z => w z y)).symm
        rw [hDeq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ z ∈ pts, |w z x - w z y|
            ≤ ∑ _z ∈ pts, dist x y := Finset.sum_le_sum fun z _ => hw_lip z x y
          _ = (pts.card : ℝ) * dist x y := by simp
      rw [hid, norm_smul, a0_, abs_of_pos (inv_pos.mpr (hD_pos x))]
      have hinv : (D x)⁻¹ ≤ 2 / ρ := by
        rw [← one_div, div_le_div_iff₀ (hD_pos x) hρ]
        have := hD_lo x; linarith
      have hnum : ‖(N x - N y) - (D x - D y) • q₁ y‖ ≤
          (Mq + (pts.card : ℝ) * Mq) * dist x y := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, a0_]
        have h2 : |D x - D y| * ‖q₁ y‖ ≤ (pts.card : ℝ) * dist x y * Mq :=
          mul_le_mul hD_lip (hq₁_bd y) (nN _) (by positivity)
        linarith
      calc (D x)⁻¹ * ‖(N x - N y) - (D x - D y) • q₁ y‖
          ≤ (2 / ρ) * ((Mq + (pts.card : ℝ) * Mq) * dist x y) :=
            mul_le_mul hinv hnum (nN _) (by positivity)
        _ ≤ L * dist x y := by
            have : (2 / ρ) * ((Mq + (pts.card : ℝ) * Mq) * dist x y) =
                ((2 / ρ) * (Mq + (pts.card : ℝ) * Mq)) * dist x y := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) dist_nonneg
    obtain ⟨p, hp, hmiss⟩ := ZR hem φ hφ_lip hφ_cov
      hL_pos hq₁_lip hδ
    exact ⟨q₁, p, hq₁_c, hq₁_close, hp, hmiss⟩
  · haveI : IsEmpty K := not_nonempty_iff.mp hneK
    exact ⟨q, 0, hq, fun x => isEmptyElim x, by simpa using hδ, fun x => isEmptyElim x⟩
def Z0 {m : ℕ} (p w : Fin m → ℝ) : ℝ :=
  fU.fold max 0 fun j : Fin m =>
    max ((w j - p j) / (1 - p j)) ((p j - w j) / (1 + p j))
def LY {m : ℕ} (p w : Fin m → ℝ) : Fin m → ℝ :=
  p + (Z0 p w)⁻¹ • (w - p)
theorem Qd {m : ℕ} {p : Fin m → ℝ} (hp : ‖p‖ < 1) :
    ContinuousOn (LY p) {w : Fin m → ℝ | w ≠ p} ∧
      (∀ w, ‖w‖ ≤ 1 → w ≠ p → ‖LY p w‖ = 1) ∧
      (∀ w, ‖w‖ = 1 → LY p w = w) := by
  have hpj : ∀ j : Fin m, -1 < p j ∧ p j < 1 := fun j => by
    have : |p j| < 1 := by
      simpa [a0_] using (g7_ p j).trans_lt hp
    exact abs_lt.mp this
  let g : (Fin m → ℝ) → Fin m → ℝ := fun w j =>
    max ((w j - p j) / (1 - p j)) ((p j - w j) / (1 + p j))
  have hc_sc : Continuous (Z0 p) := by
    have hrec : ∀ s : Finset (Fin m), Continuous (fun w => s.fold max 0 (g w)) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => exact cC
      | @insert j s hj ih =>
        simp only [Finset.fold_insert hj]
        exact ((((cA j).sub cC).div_const _).max
          (((cC.sub (cA j)).div_const _))).max ih
    exact hrec fU
  have hsc_pos : ∀ {w}, w ≠ p → 0 < Z0 p w := fun {w} hne => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have h1 : 0 < 1 - p j := by linarith [(hpj j).2]
    have h2 : 0 < 1 + p j := by linarith [(hpj j).1]
    have hgj : 0 < g w j := by
      rcases lt_or_gt_of_ne hj with h | h
      · exact lt_of_lt_of_le (div_pos (by linarith) h2) (e4_ _ _)
      · exact lt_of_lt_of_le (div_pos (by linarith) h1) (e3_ _ _)
    exact lt_of_lt_of_le hgj (LK fU (g w) (fM j))
  have hsc_le1 : ∀ {w}, ‖w‖ ≤ 1 → Z0 p w ≤ 1 := fun {w} hw => by
    rw [Z0, Finset.fold_max_le]
    refine ⟨e0_, fun j _ => ?_⟩
    have hwj : -1 ≤ w j ∧ w j ≤ 1 := abs_le.mp (by
      simpa [a0_] using (g7_ w j).trans hw)
    exact max_le ((div_le_one (by linarith [(hpj j).2])).mpr (by linarith))
      ((div_le_one (by linarith [(hpj j).1])).mpr (by linarith))
  refine ⟨continuousOn_const.add
      ((hc_sc.continuousOn.inv₀ fun w hw => (hsc_pos hw).ne').smul
        (continuousOn_id.sub continuousOn_const)),
    fun w hw hne => ?_, fun w hw => ?_⟩
  · let μ := Z0 p w
    have hμ : 0 < μ := hsc_pos hne
    have hle : ‖LY p w‖ ≤ 1 := by
      rw [mI e0_]
      intro j; simp only [LY, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, a0_, abs_le]
      have h1 : (w j - p j) / (1 - p j) ≤ μ :=
        (e3_ _ _).trans (LK fU (g w) (fM j))
      have h2 : (p j - w j) / (1 + p j) ≤ μ :=
        (e4_ _ _).trans (LK fU (g w) (fM j))
      rw [div_le_iff₀ (by linarith [(hpj j).2])] at h1
      rw [div_le_iff₀ (by linarith [(hpj j).1])] at h2
      rw [inv_mul_eq_div]
      exact ⟨by have := (le_div_iff₀ hμ).mpr (show (-(1 + p j)) * μ ≤ w j - p j by linarith); linarith,
        by have := (div_le_iff₀ hμ).mpr (show w j - p j ≤ (1 - p j) * μ by linarith); linarith⟩
    have hex : ∃ j : Fin m, μ = g w j := by
      have hrec : ∀ s : Finset (Fin m), s.fold max 0 (g w) = 0 ∨
          ∃ j ∈ s, s.fold max 0 (g w) = g w j := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => exact Or.inl rfl
        | @insert j s hj ih =>
          rw [Finset.fold_insert hj]
          rcases max_choice (g w j) (s.fold max 0 (g w)) with h | h
          · exact Or.inr ⟨j, Finset.mem_insert_self j s, h⟩
          · rw [h]; exact ih.imp id fun ⟨i, hi, he⟩ => ⟨i, Finset.mem_insert_of_mem hi, he⟩
      rcases hrec fU with h0 | ⟨j, _, hj⟩
      · exfalso; change μ = 0 at h0; linarith
      · exact ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hex
    refine le_antisymm hle ?_
    refine le_trans ?_ (g7_ (LY p w) j)
    simp only [LY, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      a0_]
    rcases max_choice ((w j - p j) / (1 - p j)) ((p j - w j) / (1 + p j)) with hc | hc
    · have hμe : μ = (w j - p j) / (1 - p j) := hj.trans hc
      have hne' : w j - p j ≠ 0 := fun h0 => by rw [h0, zero_div] at hμe; linarith
      have h1p : 1 - p j ≠ 0 := by linarith [(hpj j).2]
      have hval : p j + μ⁻¹ * (w j - p j) = 1 := by change p j + μ⁻¹ * _ = 1; rw [hμe]; field_simp; ring
      rw [hval]; norm_num
    · have hμe : μ = (p j - w j) / (1 + p j) := hj.trans hc
      have hne' : p j - w j ≠ 0 := fun h0 => by rw [h0, zero_div] at hμe; linarith
      have h1p : 1 + p j ≠ 0 := by linarith [(hpj j).1]
      have hval : p j + μ⁻¹ * (w j - p j) = -1 := by
        change p j + μ⁻¹ * _ = -1; rw [hμe]; field_simp; ring
      rw [hval]; norm_num
  · have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · rw [Subsingleton.elim w 0, norm_zero] at hw; norm_num at hw
      · exact hp
    haveI : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m => |w i|)
    have hsup : |w j| = 1 := by
      refine le_antisymm (by simpa [a0_] using (g7_ w j).trans hw.le) ?_
      have : ‖w‖ ≤ |w j| := (mI (g4_ _)).mpr fun i => by
        rw [a0_, ← hj]
        exact Finset.le_sup' (f := fun i => |w i|) (fM i)
      linarith
    have hμ1 : Z0 p w = 1 := by
      refine le_antisymm (hsc_le1 hw.le) ?_
      refine le_trans ?_ (LK fU (g w) (fM j))
      rcases abs_cases (w j) with ⟨h, _⟩ | ⟨h, _⟩
      · have hw1 : w j = 1 := by linarith
        have h1p : 1 - p j ≠ 0 := by linarith [(hpj j).2]
        simpa [g, hw1, div_self h1p] using e3_ ((1 - p j) / (1 - p j)) ((p j - 1) / (1 + p j))
      · have hw1 : w j = -1 := by linarith
        have h1p : 1 + p j ≠ 0 := by linarith [(hpj j).1]
        have : (p j - (-1)) / (1 + p j) = 1 := by rw [show p j - (-1) = 1 + p j by ring, div_self h1p]
        rw [← this]; simpa [g, hw1] using e4_ ((-1 - p j) / (1 - p j)) ((p j - (-1)) / (1 + p j))
    simp [LY, hμ1]
structure Mv (m : ℕ) (ι : Type*) (X : Type*) [TopologicalSpace X] where
  charMap : ι → L4 m → X
  charCont : ∀ α, Continuous (charMap α)
  openSet : ι → Set X
  isOpen_set : ∀ α, IsOpen (openSet α)
  disjoint : ∀ {α β}, α ≠ β → Disjoint (openSet α) (openSet β)
  invMap : ∀ α, openSet α → Fin m → ℝ
  invCont : ∀ α, Continuous (invMap α)
  inv_norm_lt : ∀ α (x : openSet α), ‖invMap α x‖ < 1
  right_inv : ∀ α (x : openSet α), charMap α ⟨invMap α x,
    by rw [mC, dZ]; exact (inv_norm_lt α x).le⟩ = x.1
  left_inv : ∀ α (u : L4 m) (hu : ‖u.1‖ < 1),
    ∃ hx : charMap α u ∈ openSet α, invMap α ⟨charMap α u, hx⟩ = u.1
  bdry_out : ∀ α (u : L5 m) (β : ι), charMap α (L6 m u) ∉ openSet β
  isOpen_of_cells : ∀ U : Set X,
    (∃ V : Set X, IsOpen V ∧ U \ ⋃ α, openSet α = V \ ⋃ α, openSet α) →
    (∀ α, IsOpen (charMap α ⁻¹' U)) → IsOpen U
theorem Mv.isClosed_subball_lt {m : ℕ} {ι X : Type*} [TopologicalSpace X]
    (F : Mv m ι X) {r : ℝ} (hr : r < 1) :
    IsClosed {x : X | ∃ α, ∃ hx : x ∈ F.openSet α, ‖F.invMap α ⟨x, hx⟩‖ ≤ r} := by
  rw [← a3_]
  refine F.isOpen_of_cells _ ⟨univ, isOpen_univ, ?_⟩ fun α => ?_
  · ext x; simp only [mem_diff, mem_compl_iff, d5_, mem_iUnion, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun ⟨α, hx, _⟩ => h ⟨α, hx⟩, h⟩⟩
  · have heq : F.charMap α ⁻¹'
        {x : X | ∃ β, ∃ hx : x ∈ F.openSet β, ‖F.invMap β ⟨x, hx⟩‖ ≤ r}ᶜ =
        {u : L4 m | r < ‖u.1‖} := by
      ext u; simp only [d2_, mem_compl_iff, d5_]
      by_cases hu : ‖u.1‖ < 1
      · obtain ⟨hx, hinv⟩ := F.left_inv α u hu
        refine ⟨fun h => by by_contra hle; exact h ⟨α, hx, hinv.symm ▸ not_lt.mp hle⟩, ?_⟩
        rintro hgt ⟨β, hβ, hle⟩
        have : β = α := by by_contra hne; exact Set.disjoint_left.mp (F.disjoint hne) hβ hx
        subst this; rw [hinv] at hle; linarith
      · have hu1 : ‖u.1‖ = 1 := le_antisymm (LG u) (not_lt.mp hu)
        simp only [show r < ‖u.1‖ by linarith, iff_true]
        rintro ⟨β, hβ, _⟩
        exact F.bdry_out α ⟨u.1, by simpa [mS, dZ] using hu1⟩ β hβ
    rw [heq]; exact isOpen_lt cC cV.norm
theorem Mv.locally_finite_core {m : ℕ} {ι X : Type*} [TopologicalSpace X]
    (F : Mv m ι X) (C : Set X) (hC : IsCompact C) :
    Set.Finite {α : ι | ∃ x ∈ C, ∃ hx : x ∈ F.openSet α, ‖F.invMap α ⟨x, hx⟩‖ ≤ (1 / 2 : ℝ)} := by
  let S := {α : ι | ∃ x ∈ C, ∃ hx : x ∈ F.openSet α, ‖F.invMap α ⟨x, hx⟩‖ ≤ (1 / 2 : ℝ)}
  choose pt hptC hptO hptN using fun α : S => α.2
  have hcl_sub : ∀ T : Set S, IsClosed (pt '' T) := fun T => by
    rw [← a3_]
    refine F.isOpen_of_cells _ ⟨univ, isOpen_univ, ?_⟩ fun α => ?_
    · ext x; simp only [mem_diff, mem_compl_iff, mem_image, mem_iUnion, mem_univ, true_and]
      refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
      rintro ⟨β, _, rfl⟩; exact h ⟨β.1, hptO β⟩
    · classical
      by_cases hα : ∃ β ∈ T, β.1 = α
      · rcases hα with ⟨β, hβT, rfl⟩
        let u₀ : L4 m := ⟨F.invMap β.1 ⟨pt β, hptO β⟩,
          by simpa [mC, dZ] using (F.inv_norm_lt β.1 _).le⟩
        have heq : F.charMap β.1 ⁻¹' (pt '' T)ᶜ = {u₀}ᶜ := by
          ext u; simp only [d2_, mem_compl_iff, mem_image, d4_]
          constructor
          · intro h hu
            have hfu : F.charMap β.1 u = pt β := hu ▸ F.right_inv β.1 ⟨pt β, hptO β⟩
            exact h ⟨β, hβT, hfu.symm⟩
          · rintro hne ⟨γ, _, hγ⟩
            by_cases hu : ‖u.1‖ < 1
            · obtain ⟨hx, hinv⟩ := F.left_inv β.1 u hu
              have hγβ : γ = β := sE (by
                by_contra hne'
                exact Set.disjoint_left.mp (F.disjoint hne') (hγ ▸ hptO γ) hx)
              subst hγβ; apply hne; apply sE
              rw [← hinv]; congr 1; exact sE hγ.symm
            · have hu1 : ‖u.1‖ = 1 := le_antisymm (LG u) (not_lt.mp hu)
              exact F.bdry_out β.1 ⟨u.1, by simpa [mS, dZ] using hu1⟩
                γ.1 (hγ ▸ hptO γ)
        rw [heq]; exact isClosed_singleton.isOpen_compl
      · convert (isOpen_univ : IsOpen (univ : Set (L4 m))) using 1
        ext u; simp only [d2_, mem_compl_iff, mem_image, mem_univ, iff_true]
        rintro ⟨γ, hγT, hγ⟩
        by_cases hu : ‖u.1‖ < 1
        · obtain ⟨hx, _⟩ := F.left_inv α u hu
          have : γ.1 = α := by
            by_contra hne; exact Set.disjoint_left.mp (F.disjoint hne) (hγ ▸ hptO γ) hx
          exact hα ⟨γ, hγT, this⟩
        · have hu1 : ‖u.1‖ = 1 := le_antisymm (LG u) (not_lt.mp hu)
          exact F.bdry_out α ⟨u.1, by simpa [mS, dZ] using hu1⟩
            γ.1 (hγ ▸ hptO γ)
  have hKcpt : IsCompact (pt '' univ) :=
    hC.of_isClosed_subset (hcl_sub univ) (by rintro _ ⟨β, _, rfl⟩; exact hptC β)
  obtain ⟨fin, hfin⟩ := hKcpt.elim_finite_subcover
    (fun β : S => (pt '' ({β}ᶜ : Set S))ᶜ) (fun β => (hcl_sub _).isOpen_compl)
    (fun x hx => by
      rcases hx with ⟨β, _, rfl⟩
      refine mem_iUnion.mpr ⟨β, ?_⟩
      rintro ⟨γ, hγ, heq⟩
      apply hγ; rw [d4_]
      apply sE
      by_contra hne
      exact Set.disjoint_left.mp (F.disjoint hne) (heq ▸ hptO γ) (hptO β))
  have hsub : (univ : Set S) ⊆ ↑fin := fun β _ => by
    have := hfin (mem_image_of_mem pt (mem_univ β))
    simp only [mem_iUnion, mem_compl_iff, mem_image] at this
    obtain ⟨γ, hγ, hnot⟩ := this
    by_cases he : β = γ
    · exact he ▸ hγ
    · exact False.elim (hnot ⟨β, he, rfl⟩)
  haveI : Finite S := Set.finite_univ_iff.mp (fin.finite_toSet.subset hsub)
  exact Set.toFinite S
theorem Mv.eliminate {e m : ℕ} (hem : e < m) {ι X : Type*} [TopologicalSpace X]
    (F : Mv m ι X) {K : Type*} [PseudoMetricSpace K] [CompactSpace K]
    {κ : Type*} [Fintype κ] (φ : κ → L4 e → K)
    (hφ_lip : ∀ a u v, dist (φ a u) (φ a v) ≤ dist u v)
    (hφ_cov : ∀ x : K, ∃ a u, φ a u = x)
    (g : K → X) (hg : Continuous g) :
    ∃ H : uI × K → X, Continuous H ∧
      (∀ x, H (0, x) = g x) ∧
      (∀ x α, H (1, x) ∉ F.openSet α) ∧
      (∀ s x, (∀ α, g x ∉ F.openSet α) → H (s, x) = g x) := by
  classical
  have hfin := F.locally_finite_core (Set.range g) (b7_ hg)
  let bad : Finset ι := hfin.toFinset
  let cut1 : ℝ → ℝ := fun r => max 0 (min 1 (4 * (7 / 8 - r)))
  have hcut1_c : Continuous cut1 :=
    cC.max (cC.min (cC.mul (cC.sub cI)))
  let qraw : ι → K → Fin m → ℝ := fun α x =>
    if hx : g x ∈ F.openSet α then
      cut1 ‖F.invMap α ⟨g x, hx⟩‖ • F.invMap α ⟨g x, hx⟩
    else 0
  have isClosed_single : ∀ (α : ι) (r : ℝ), 0 ≤ r → r < 1 →
      IsClosed {y : X | ∃ hy : y ∈ F.openSet α, ‖F.invMap α ⟨y, hy⟩‖ ≤ r} := fun α r hr0 hr1 => by
    have hcl := F.isClosed_subball_lt hr1
    rw [isClosed_iff_nhds]
    intro y hy_cl
    have hmem : y ∈ {z | ∃ β, ∃ hz : z ∈ F.openSet β, ‖F.invMap β ⟨z, hz⟩‖ ≤ r} :=
      isClosed_iff_nhds.mp hcl y fun V hV =>
        let ⟨z, hzV, hz, hzn⟩ := hy_cl V hV; ⟨z, hzV, α, hz, hzn⟩
    rcases hmem with ⟨β, hβ, hn⟩
    have heq : β = α := by
      by_contra hne
      obtain ⟨z, hzβ, hzα, _⟩ := hy_cl (F.openSet β) ((F.isOpen_set β).mem_nhds hβ)
      exact Set.disjoint_left.mp (F.disjoint hne) hzβ hzα
    subst heq; exact ⟨hβ, hn⟩
  have hqraw_c : ∀ α, Continuous (qraw α) := fun α => by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : g x ∈ F.openSet α
    · have hfn : Continuous (fun z : g ⁻¹' F.openSet α =>
          cut1 ‖F.invMap α ⟨g z.1, z.2⟩‖ • F.invMap α ⟨g z.1, z.2⟩) :=
        (hcut1_c.comp (F.invCont α).norm |>.smul (F.invCont α)).comp
          ((hg.comp cV).subtype_mk _)
      have hUo : IsOpen (g ⁻¹' F.openSet α) := (F.isOpen_set α).preimage hg
      have hcon : ContinuousOn (qraw α) (g ⁻¹' F.openSet α) :=
        mP.mpr
          (hfn.congr fun w => by
            have hw : g w.1 ∈ F.openSet α := w.2
            change cut1 ‖F.invMap α ⟨g w.1, hw⟩‖ • F.invMap α ⟨g w.1, hw⟩ = qraw α w.1
            dsimp only [qraw]; rw [dif_pos hw])
      exact hcon.continuousAt (hUo.mem_nhds hx)
    · let C := g ⁻¹' {y | ∃ hy : y ∈ F.openSet α, ‖F.invMap α ⟨y, hy⟩‖ ≤ (7 / 8 : ℝ)}
      have hCc : IsClosed C := (isClosed_single α (7 / 8) (by norm_num) (by norm_num)).preimage hg
      have hxC : x ∈ Cᶜ := fun ⟨h, _⟩ => hx h
      refine (continuousAt_const : ContinuousAt (fun _ : K => (0 : Fin m → ℝ)) x).congr
        (Filter.mem_of_superset (hCc.isOpen_compl.mem_nhds hxC) fun z hz => ?_)
      by_cases hzg : g z ∈ F.openSet α
      · have hgt : (7 / 8 : ℝ) < ‖F.invMap α ⟨g z, hzg⟩‖ := by
          by_contra hle; exact hz ⟨hzg, not_lt.mp hle⟩
        have hc0 : cut1 ‖F.invMap α ⟨g z, hzg⟩‖ = 0 :=
          e5_ ((e2_ _ _).trans (by linarith))
        show (0 : Fin m → ℝ) = qraw α z; dsimp only [qraw]; rw [dif_pos hzg, hc0, zero_smul]
      · show (0 : Fin m → ℝ) = qraw α z; dsimp only [qraw]; rw [dif_neg hzg]
  choose q₁ p hq₁_c hq₁_cl hp_lt hq₁_ne using fun α : ι =>
    JR hem φ hφ_lip hφ_cov (qraw α) (hqraw_c α) (show (0 : ℝ) < 1 / 8 by norm_num)
  let cut2 : ℝ → ℝ := fun r => max 0 (min 1 (8 * (5 / 8 - r)))
  have hcut2_c : Continuous cut2 :=
    cC.max (cC.min (cC.mul (cC.sub cI)))
  let deform : ι → K → Fin m → ℝ := fun α x =>
    if hx : g x ∈ F.openSet α then
      let u := F.invMap α ⟨g x, hx⟩
      if α ∈ bad then
        let β := cut2 ‖u‖
        let u₁ := (1 - β) • u + β • q₁ α x
        LY (p α) u₁
      else
        LY 0 u
    else 0
  have hdef_spec : ∀ α x (hx : g x ∈ F.openSet α),
      let u := F.invMap α ⟨g x, hx⟩
      let u₁ := if α ∈ bad then (1 - cut2 ‖u‖) • u + cut2 ‖u‖ • q₁ α x else u
      let pα := if α ∈ bad then p α else 0
      ‖pα‖ < 1 ∧ ‖u₁‖ ≤ 1 ∧ u₁ ≠ pα ∧ deform α x = LY pα u₁ ∧
        ‖deform α x‖ = 1 := by
    intro α x hx
    have hu_lt : ‖F.invMap α ⟨g x, hx⟩‖ < 1 := F.inv_norm_lt α ⟨g x, hx⟩
    by_cases hα : α ∈ bad
    · simp only [if_pos hα]
      let u := F.invMap α ⟨g x, hx⟩
      let β := cut2 ‖u‖
      have hβ0 : 0 ≤ β := e3_ _ _
      have hβ1 : β ≤ 1 := max_le e0_ (e1_ _ _)
      have hp1 : ‖p α‖ < 1 := (hp_lt α).trans (by norm_num)
      have hu₁ : ‖(1 - β) • u + β • q₁ α x‖ ≤ 1 ∧ (1 - β) • u + β • q₁ α x ≠ p α := by
        by_cases h1 : ‖u‖ ≤ 1 / 2
        · have hβeq : β = 1 :=
            e6_ e0_ |> fun hm => (congrArg (max 0) (e7_ (show (1 : ℝ) ≤ 8 * (5 / 8 - ‖u‖) by linarith))).trans hm
          have hqeq : qraw α x = u := by
            have hc1 : cut1 ‖u‖ = 1 :=
              e6_ e0_ |> fun hm => (congrArg (max 0) (e7_ (show (1 : ℝ) ≤ 4 * (7 / 8 - ‖u‖) by linarith))).trans hm
            simp [qraw, dif_pos hx, u, hc1]
          have hqn : ‖q₁ α x‖ ≤ 1 := by
            have := hq₁_cl α x; rw [hqeq] at this
            have := (norm_sub_norm_le (q₁ α x) u).trans_lt this; linarith
          simp only [hβeq, sub_self, zero_smul, zero_add, one_smul]
          exact ⟨hqn, hq₁_ne α x⟩
        · push_neg at h1
          by_cases h2 : ‖u‖ ≤ 5 / 8
          · have hqeq : qraw α x = u := by
              have hc1 : cut1 ‖u‖ = 1 :=
                e6_ e0_ |> fun hm => (congrArg (max 0) (e7_ (show (1 : ℝ) ≤ 4 * (7 / 8 - ‖u‖) by linarith))).trans hm
              simp [qraw, dif_pos hx, u, hc1]
            have hdiff : ‖((1 - β) • u + β • q₁ α x) - u‖ < 1 / 8 := by
              have : ((1 - β) • u + β • q₁ α x) - u = β • (q₁ α x - u) := by
                rw [sub_smul, one_smul, smul_sub]; abel
              rw [this, norm_smul, a0_, abs_of_nonneg hβ0]
              have hcl := hq₁_cl α x; rw [hqeq] at hcl
              nlinarith [nN (q₁ α x - u)]
            have hhi : ‖(1 - β) • u + β • q₁ α x‖ ≤ 1 := by
              have := norm_sub_norm_le ((1 - β) • u + β • q₁ α x) u; linarith
            have hlo : (3 / 8 : ℝ) < ‖(1 - β) • u + β • q₁ α x‖ := by
              have := norm_sub_norm_le u ((1 - β) • u + β • q₁ α x)
              rw [norm_sub_rev] at this; linarith
            exact ⟨hhi, fun he => by rw [he] at hlo; linarith [hp_lt α]⟩
          · push_neg at h2
            have hβeq : β = 0 := e5_ ((e2_ _ _).trans (by linarith))
            simp only [hβeq, sub_zero, one_smul, zero_smul, add_zero]
            exact ⟨hu_lt.le, fun he => by rw [he] at h2; linarith [hp_lt α]⟩
      have hdeq : deform α x = LY (p α) ((1 - β) • u + β • q₁ α x) := by
        simp [deform, dif_pos hx, if_pos hα, u, β]
      exact ⟨hp1, hu₁.1, hu₁.2, hdeq,
        hdeq.symm ▸ (Qd hp1).2.1 _ hu₁.1 hu₁.2⟩
    · simp only [if_neg hα]
      have hgt : (1 / 2 : ℝ) < ‖F.invMap α ⟨g x, hx⟩‖ := by
        by_contra hle
        exact hα (hfin.mem_toFinset.mpr ⟨g x, mR x, hx, not_lt.mp hle⟩)
      have hne0 : F.invMap α ⟨g x, hx⟩ ≠ 0 := fun h0 => by simp [h0] at hgt; linarith
      have hp0 : ‖(0 : Fin m → ℝ)‖ < 1 := by simp
      have hdeq : deform α x = LY 0 (F.invMap α ⟨g x, hx⟩) := by
        simp [deform, dif_pos hx, if_neg hα]
      exact ⟨hp0, hu_lt.le, hne0, hdeq, hdeq.symm ▸ (Qd hp0).2.1 _ hu_lt.le hne0⟩
  let H : uI × K → X := fun sx =>
    if hex : ∃ α, g sx.2 ∈ F.openSet α then
      let α := Classical.choose hex
      let hx := fG hex
      let u := F.invMap α ⟨g sx.2, hx⟩
      let w := deform α sx.2
      F.charMap α ⟨(1 - sx.1.1) • u + sx.1.1 • w, by
        rw [mC, dZ]
        have hu : ‖u‖ ≤ 1 := (F.inv_norm_lt α ⟨g sx.2, hx⟩).le
        have hw : ‖w‖ = 1 := (hdef_spec α sx.2 hx).2.2.2.2
        calc ‖(1 - sx.1.1) • u + sx.1.1 • w‖
            ≤ |1 - sx.1.1| * ‖u‖ + |sx.1.1| * ‖w‖ := by
              simpa [norm_smul] using norm_add_le ((1 - sx.1.1) • u) (sx.1.1 • w)
          _ = (1 - sx.1.1) * ‖u‖ + sx.1.1 * 1 := by
              rw [abs_of_nonneg (by linarith [sx.1.2.2]), abs_of_nonneg sx.1.2.1, hw]
          _ ≤ (1 - sx.1.1) * 1 + sx.1.1 * 1 := by nlinarith [sx.1.2.2]
          _ = 1 := by ring⟩
    else g sx.2
  have hH_cell : ∀ s x α (hx : g x ∈ F.openSet α),
      H (s, x) = F.charMap α ⟨(1 - s.1) • F.invMap α ⟨g x, hx⟩ + s.1 • deform α x, by
        rw [mC, dZ]
        have hu : ‖F.invMap α ⟨g x, hx⟩‖ ≤ 1 := (F.inv_norm_lt α ⟨g x, hx⟩).le
        have hw : ‖deform α x‖ = 1 := (hdef_spec α x hx).2.2.2.2
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul, a0_, abs_of_nonneg (by linarith [s.2.2] : 0 ≤ 1 - s.1),
          abs_of_nonneg s.2.1, hw]
        nlinarith [s.2.2]⟩ := by
    intro s x α hx
    have hex : ∃ β, g x ∈ F.openSet β := ⟨α, hx⟩
    have heq : Classical.choose hex = α := by
      by_contra hne
      exact Set.disjoint_left.mp (F.disjoint hne) (fG hex) hx
    dsimp only [H]; rw [dif_pos hex]
    revert heq
    generalize Classical.choose hex = β, fG hex = hβ
    rintro rfl; rfl
  have hH_cont : Continuous H := by
    refine continuous_iff_continuousAt.mpr fun ⟨s₀, x₀⟩ => ?_
    by_cases hex : ∃ α, g x₀ ∈ F.openSet α
    · rcases hex with ⟨α, hx₀⟩
      let V : Set (uI × K) := {sx | g sx.2 ∈ F.openSet α}
      have hVo : IsOpen V := (F.isOpen_set α).preimage (hg.comp cN)
      have hv_mem : (s₀, x₀) ∈ V := hx₀
      let pα : Fin m → ℝ := if α ∈ bad then p α else 0
      have hpα : ‖pα‖ < 1 := (hdef_spec α x₀ hx₀).1
      let ufn : V → Fin m → ℝ := fun sx => F.invMap α ⟨g sx.1.2, sx.2⟩
      have hufn_c : Continuous ufn :=
        (F.invCont α).comp ((hg.comp (cN.comp cV)).subtype_mk _)
      let u1fn : V → Fin m → ℝ := fun sx =>
        if α ∈ bad then (1 - cut2 ‖ufn sx‖) • ufn sx + cut2 ‖ufn sx‖ • q₁ α sx.1.2 else ufn sx
      have hu1_c : Continuous u1fn := by
        by_cases hα : α ∈ bad
        · simp only [u1fn, if_pos hα]
          exact ((cC.sub (hcut2_c.comp hufn_c.norm)).smul hufn_c).add
            ((hcut2_c.comp hufn_c.norm).smul
              ((hq₁_c α).comp (cN.comp cV)))
        · simpa [u1fn, if_neg hα] using hufn_c
      have hw_c : Continuous (fun sx : V => LY pα (u1fn sx)) :=
        (Qd hpα).1.comp_continuous hu1_c fun sx => (hdef_spec α sx.1.2 sx.2).2.2.1
      have hsub_c : Continuous (fun sx : V => H sx.1) := by
        have hs1 : Continuous (fun sx : V => sx.1.1.1) :=
          cV.comp (cF.comp cV)
        have h1c : Continuous (fun _ : V => (1 : ℝ)) := cC
        let mapV : V → Fin m → ℝ :=
          fun sx => (1 - sx.1.1.1) • ufn sx + sx.1.1.1 • LY pα (u1fn sx)
        have hmapV_c : Continuous mapV :=
          ((h1c.sub hs1).smul hufn_c).add (hs1.smul hw_c)
        refine ((F.charCont α).comp (hmapV_c.subtype_mk fun sx => ?_)).congr fun sx => ?_
        · have hdeq : LY pα (u1fn sx) = deform α sx.1.2 :=
            (hdef_spec α sx.1.2 sx.2).2.2.2.1.symm
          dsimp only [mapV]; rw [hdeq, mC, dZ]
          refine (norm_add_le _ _).trans ?_
          simp only [norm_smul, a0_,
            abs_of_nonneg (by linarith [sx.1.1.2.2] : 0 ≤ 1 - sx.1.1.1),
            abs_of_nonneg sx.1.1.2.1, (hdef_spec α sx.1.2 sx.2).2.2.2.2]
          nlinarith [sx.1.1.2.2, (F.inv_norm_lt α ⟨g sx.1.2, sx.2⟩).le]
        · have hdeq : LY pα (u1fn sx) = deform α sx.1.2 :=
            (hdef_spec α sx.1.2 sx.2).2.2.2.1.symm
          exact (congrArg (F.charMap α) (sE (by dsimp only [mapV, ufn]; rw [hdeq]))).trans
            (hH_cell sx.1.1 sx.1.2 α sx.2).symm
      exact (continuousOn_iff_continuous_restrict.mpr hsub_c).continuousAt (hVo.mem_nhds hv_mem)
    ·
      have hH0 : H (s₀, x₀) = g x₀ := dif_neg hex
      rw [ContinuousAt, hH0]
      intro W hW
      obtain ⟨W₀, hW₀W, hW₀o, hxW₀⟩ := mem_nhds_iff.mp hW
      let pOf : ι → Fin m → ℝ := fun α => if α ∈ bad then p α else 0
      have hpOf : ∀ α, ‖pOf α‖ < 1 / 8 := fun α => by
        dsimp [pOf]; split_ifs with hα
        · exact hp_lt α
        · rw [norm_zero]; norm_num
      let segOK : ∀ α, L4 m → Prop := fun α u =>
        ∃ hne : u.1 ≠ pOf α, ∀ t : uI,
          F.charMap α ⟨(1 - t.1) • u.1 + t.1 • LY (pOf α) u.1, by
            have hp1 : ‖pOf α‖ < 1 := (hpOf α).trans (by norm_num)
            have hw1 : ‖LY (pOf α) u.1‖ = 1 :=
              (Qd hp1).2.1 u.1 (LG u) hne
            rw [mC, dZ]
            refine (norm_add_le _ _).trans ?_
            simp only [norm_smul, a0_,
              abs_of_nonneg (by linarith [t.2.2] : 0 ≤ 1 - t.1), abs_of_nonneg t.2.1, hw1]
            nlinarith [t.2.2, LG u]⟩ ∈ W₀
      have hseg_open : ∀ α, IsOpen {u : L4 m | (3 / 4 : ℝ) < ‖u.1‖ ∧ segOK α u} := fun α => by
        let D34 := {u : L4 m | (3 / 4 : ℝ) < ‖u.1‖}
        have hDo : IsOpen D34 := isOpen_lt cC cV.norm
        have hne : ∀ u : D34, u.1.1 ≠ pOf α := fun u h => by
          have h1 : (3 / 4 : ℝ) < ‖u.1.1‖ := u.2
          rw [h] at h1; linarith [hpOf α]
        have hp1 : ‖pOf α‖ < 1 := (hpOf α).trans (by norm_num)
        let ψ : uI × D34 → X := fun tu =>
          F.charMap α ⟨(1 - tu.1.1) • tu.2.1.1 + tu.1.1 • LY (pOf α) tu.2.1.1, by
            have hw1 : ‖LY (pOf α) tu.2.1.1‖ = 1 :=
              (Qd hp1).2.1 tu.2.1.1 (LG tu.2.1) (hne tu.2)
            rw [mC, dZ]
            refine (norm_add_le _ _).trans ?_
            simp only [norm_smul, a0_,
              abs_of_nonneg (by linarith [tu.1.2.2] : 0 ≤ 1 - tu.1.1), abs_of_nonneg tu.1.2.1, hw1]
            nlinarith [tu.1.2.2, LG tu.2.1]⟩
        have hψ : Continuous ψ := by
          have ht : Continuous (fun tu : uI × D34 => tu.1.1) :=
            cV.comp cF
          have hu : Continuous (fun tu : uI × D34 => tu.2.1.1) :=
            cV.comp (cV.comp cN)
          have hr : Continuous (fun tu : uI × D34 => LY (pOf α) tu.2.1.1) :=
            (Qd hp1).1.comp_continuous hu fun tu => hne tu.2
          exact (F.charCont α).comp ((((cC.sub ht).smul hu).add (ht.smul hr)).subtype_mk _)
        have hUo : IsOpen {u : D34 | ∀ t : uI, ψ (t, u) ∈ W₀} := by
          rw [isOpen_iff_mem_nhds]
          intro u hu
          obtain ⟨U', V', hUo', hVo', hU', hV', hsub⟩ := generalized_tube_lemma
            (isCompact_univ : IsCompact (univ : Set uI))
            (isCompact_singleton : IsCompact ({u} : Set D34)) (hW₀o.preimage hψ)
            (fun tu htu => by
              change ψ (tu.1, tu.2) ∈ W₀
              rw [mem_singleton_iff.mp htu.2]; exact hu tu.1)
          exact Filter.mem_of_superset (hVo'.mem_nhds (hV' (mem_singleton u)))
            fun v hv t => hsub ⟨hU' (mem_univ t), hv⟩
        have heq : {u : L4 m | (3 / 4 : ℝ) < ‖u.1‖ ∧ segOK α u} =
            Subtype.val '' {u : D34 | ∀ t : uI, ψ (t, u) ∈ W₀} := by
          ext u; constructor
          · rintro ⟨h34, _, hall⟩; exact ⟨⟨u, h34⟩, hall, rfl⟩
          · rintro ⟨⟨u, h34⟩, hall, rfl⟩; exact ⟨h34, hne ⟨u, h34⟩, hall⟩
        rw [heq]; exact hDo.isOpenMap_subtype_val _ hUo
      let W' : Set X := (W₀ \ ⋃ α, F.openSet α) ∪
        {y | ∃ α, ∃ hy : y ∈ F.openSet α,
          (3 / 4 : ℝ) < ‖F.invMap α ⟨y, hy⟩‖ ∧
            segOK α ⟨F.invMap α ⟨y, hy⟩,
              by simpa [mC, dZ] using (F.inv_norm_lt α ⟨y, hy⟩).le⟩}
      have hW'o : IsOpen W' := by
        refine F.isOpen_of_cells W' ⟨W₀, hW₀o, ?_⟩ fun α => ?_
        · ext y; simp only [W', mem_diff, mem_union, mem_iUnion, d5_]
          constructor
          · rintro ⟨(⟨hy, hno⟩ | ⟨β, hβ, _⟩), hno'⟩
            · exact ⟨hy, hno⟩
            · exact False.elim (hno' ⟨β, hβ⟩)
          · rintro ⟨hy, hno⟩; exact ⟨Or.inl ⟨hy, hno⟩, hno⟩
        · convert hseg_open α using 1
          ext u; simp only [W', d2_, mem_union, mem_diff, mem_iUnion, d5_]
          by_cases hu : ‖u.1‖ < 1
          · obtain ⟨hx, hinv⟩ := F.left_inv α u hu
            have hnotL : ¬ (F.charMap α u ∈ W₀ ∧ ¬ ∃ β, F.charMap α u ∈ F.openSet β) :=
              fun ⟨_, h⟩ => h ⟨α, hx⟩
            simp only [hnotL, false_or]
            constructor
            · rintro ⟨β, hβ, h34, hok⟩
              have : β = α := by
                by_contra hne; exact Set.disjoint_left.mp (F.disjoint hne) hβ hx
              subst this
              have hsub : (⟨F.invMap β ⟨F.charMap β u, hβ⟩,
                  by simpa [mC, dZ] using
                    (F.inv_norm_lt β ⟨F.charMap β u, hβ⟩).le⟩ : L4 m) = u :=
                sE hinv
              exact ⟨hinv ▸ h34, hsub ▸ hok⟩
            · rintro ⟨h34, hok⟩
              refine ⟨α, hx, hinv.symm ▸ h34, ?_⟩
              convert hok using 1; exact sE hinv
          · have hu1 : ‖u.1‖ = 1 := le_antisymm (LG u) (not_lt.mp hu)
            let sp : L5 m := ⟨u.1, by simpa [mS, dZ] using hu1⟩
            have hno : ¬ ∃ β, F.charMap α u ∈ F.openSet β := fun ⟨β, hβ⟩ => F.bdry_out α sp β hβ
            have hnotR : ¬ ∃ β, ∃ hy : F.charMap α u ∈ F.openSet β,
                (3 / 4 : ℝ) < ‖F.invMap β ⟨F.charMap α u, hy⟩‖ ∧
                  segOK β ⟨F.invMap β ⟨F.charMap α u, hy⟩,
                    by simpa [mC, dZ] using
                      (F.inv_norm_lt β ⟨F.charMap α u, hy⟩).le⟩ :=
              fun ⟨β, hβ, _⟩ => hno ⟨β, hβ⟩
            simp only [hno, not_false_eq_true, and_true, hnotR, or_false]
            have h34 : (3 / 4 : ℝ) < ‖u.1‖ := by rw [hu1]; norm_num
            have hne : u.1 ≠ pOf α := fun h => by rw [h] at h34; linarith [hpOf α]
            have hfix : LY (pOf α) u.1 = u.1 :=
              (Qd ((hpOf α).trans (by norm_num))).2.2 u.1 hu1
            simp only [h34, true_and]
            constructor
            · intro hW0; refine ⟨hne, fun t => ?_⟩
              convert hW0 using 2; apply sE
              simp [hfix, sub_smul, one_smul]
            · rintro ⟨_, hall⟩
              convert hall 0 using 2; apply sE
              have h0r : ((0 : uI) : ℝ) = 0 := rfl
              simp [h0r]
      have hxW' : g x₀ ∈ W' := Or.inl ⟨hxW₀, by simpa [mem_iUnion] using hex⟩
      have hev : ∀ᶠ sx : uI × K in 𝓝 (s₀, x₀), g sx.2 ∈ W' :=
        (hg.comp cN).continuousAt.preimage_mem_nhds (hW'o.mem_nhds hxW')
      refine hev.mono fun ⟨s, x⟩ hsx => hW₀W ?_
      rcases hsx with ⟨hW0, hno⟩ | ⟨α, hx, h34, _, hall⟩
      · have hno' : ¬ ∃ β, g x ∈ F.openSet β := by simpa [mem_iUnion] using hno
        dsimp only [H]; rwa [dif_neg hno']
      · rw [hH_cell s x α hx]
        have hβ0 : cut2 ‖F.invMap α ⟨g x, hx⟩‖ = 0 :=
          e5_ ((e2_ _ _).trans (by linarith))
        have hdeq : deform α x = LY (pOf α) (F.invMap α ⟨g x, hx⟩) := by
          by_cases hα : α ∈ bad
          · simp [deform, dif_pos hx, if_pos hα, pOf, hβ0]
          · simp [deform, dif_pos hx, if_neg hα, pOf]
        convert hall s using 2
        exact sE (by simp [hdeq])
  refine ⟨H, hH_cont, fun x => ?_, fun x α => ?_, fun s x hx => dif_neg fun ⟨α, hα⟩ => hx α hα⟩
  · by_cases hex : ∃ α, g x ∈ F.openSet α
    · rcases hex with ⟨α, hx⟩
      rw [hH_cell 0 x α hx]
      have : ((0 : uI) : ℝ) = 0 := rfl
      simp only [this, sub_zero, one_smul, zero_smul, add_zero]
      exact F.right_inv α ⟨g x, hx⟩
    · exact dif_neg hex
  · by_cases hex : ∃ β, g x ∈ F.openSet β
    · rcases hex with ⟨β, hx⟩
      have h1 : ((1 : uI) : ℝ) = 1 := rfl
      have hw : ‖deform β x‖ = 1 := (hdef_spec β x hx).2.2.2.2
      let sp : L5 m := ⟨deform β x, by simpa [mS, dZ] using hw⟩
      have hH1 := hH_cell 1 x β hx
      have harg : (1 - (1 : uI).1) • F.invMap β ⟨g x, hx⟩ +
          (1 : uI).1 • deform β x = deform β x := by
        rw [h1, sub_self, zero_smul, zero_add, one_smul]
      have hceq : H (1, x) = F.charMap β (L6 m sp) :=
        hH1.trans (congrArg (F.charMap β) (sE harg))
      rw [hceq]; exact F.bdry_out β sp α
    · change (if hex' : ∃ β, g x ∈ F.openSet β then _ else g x) ∉ F.openSet α
      rw [dif_neg hex]; exact fun h => hex ⟨α, h⟩
theorem Mv.eliminate_disk {d m : ℕ} (hdm : d < m) {ι X : Type*} [TopologicalSpace X]
    (F : Mv m ι X) (g : L4 d → X) (hg : Continuous g) :
    ∃ g' : L4 d → X, Continuous g' ∧
      (∀ x α, g' x ∉ F.openSet α) ∧
      (∀ x, (∀ α, g x ∉ F.openSet α) → g' x = g x) := by
  obtain ⟨H, hH, _, h1, hfix⟩ := F.eliminate hdm (fun (_ : Unit) => id)
    (fun _ _ _ => le_rfl) (fun x => ⟨(), x, rfl⟩) g hg
  exact ⟨fun x => H (1, x), hH.comp (cC.prodMk cI), h1, hfix 1⟩
def Qw (e : ℕ) (ib : Fin (e + 1) × Bool) (u : L4 e) : L5 (e + 1) :=
  ⟨@Fin.insertNth e (fun _ => ℝ) ib.1 (if ib.2 then (1 : ℝ) else -1) u.1, by
    rw [mS, dZ]
    refine le_antisymm ?_ ?_
    · rw [mI e0_]
      intro j; refine ib.1.succAboveCases ?_ (fun i => ?_) j
      · cases ib.2 <;> simp
      · simpa using (g7_ u.1 i).trans (LG u)
    · have : ‖@Fin.insertNth e (fun _ => ℝ) ib.1 (if ib.2 then (1 : ℝ) else -1) u.1 ib.1‖ = 1 := by
        cases ib.2 <;> simp
      exact this.symm.trans_le (g7_ _ ib.1)⟩
theorem Mv.eliminate_sphere {d m : ℕ} (hdm : d ≤ m) {ι X : Type*}
    [TopologicalSpace X] (F : Mv m ι X) (f : L5 d → X) (hf : Continuous f) :
    ∃ H : uI × L5 d → X, Continuous H ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x α, H (1, x) ∉ F.openSet α) ∧
      (∀ s x, (∀ α, f x ∉ F.openSet α) → H (s, x) = f x) := by
  rcases d with _ | e
  · have := MY
    exact ⟨fun p => isEmptyElim p.2, continuous_of_discreteTopology,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun _ x => isEmptyElim x⟩
  · refine F.eliminate (Nat.lt_of_succ_le hdm) (Qw e) (fun ib u v => ?_)
      (fun x => ?_) f hf
    · change ‖(Qw e ib u).1 - (Qw e ib v).1‖ ≤ ‖u.1 - v.1‖
      rw [mI (nN _)]
      intro j; refine ib.1.succAboveCases ?_ (fun i => ?_) j
      · simp [Qw]
      · simpa [Qw] using g7_ (u.1 - v.1) i
    · have hx1 := QC x
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin (e + 1) => |x.1 i|)
      have hxj : |x.1 j| = 1 := le_antisymm
        (by simpa [a0_] using (g7_ x.1 j).trans hx1.le)
        (by have : ‖x.1‖ ≤ |x.1 j| := (mI (g4_ _)).mpr fun i => by
              rw [a0_, ← hj]; exact Finset.le_sup' (f := fun i => |x.1 i|) (fM i)
            linarith)
      let b : Bool := if 0 ≤ x.1 j then true else false
      have hval : (if b then (1 : ℝ) else -1) = x.1 j := by
        by_cases h0 : 0 ≤ x.1 j
        · simp [b, if_pos h0, ← hxj, abs_of_nonneg h0]
        · push_neg at h0
          rw [abs_of_neg h0] at hxj
          simp [b, if_neg (not_le.mpr h0)]; linarith
      let u : L4 e := ⟨fun i => x.1 (j.succAbove i), by
        rw [mC, dZ, mI e0_]
        intro i; exact (g7_ x.1 (j.succAbove i)).trans hx1.le⟩
      refine ⟨(j, b), u, sE ?_⟩
      ext k; refine j.succAboveCases ?_ (fun i => ?_) k
      · simp [Qw, hval]
      · simp [Qw, u]
abbrev Mc (n : ℕ) (S : Type*) [Fintype S] : Type _ :=
  {z : Fin n × S → ℝ //
    (∀ p, 0 ≤ z p) ∧ (∑ p, z p = 1) ∧
      ∀ (i : Fin n) (w₁ w₂ : S), w₁ ≠ w₂ → z (i, w₁) = 0 ∨ z (i, w₂) = 0}
def Pl {n : ℕ} {S : Type*} [Fintype S] (w₀ : S) (z : Mc n S) : Prop :=
  ∃ i : Fin n, ∀ w : S, w ≠ w₀ → z.1 (i, w) = 0
def JK {n : ℕ} (hn : 1 ≤ n) {S : Type*} [Fintype S] [DecidableEq S] (w₀ : S) :
    Mc n S :=
  ⟨fun p => if p.2 = w₀ then (n : ℝ)⁻¹ else 0, by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    refine ⟨fun p => by dsimp only; split_ifs <;> positivity, ?_, fun i w₁ w₂ hne => ?_⟩
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', fM, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
    · by_cases h1 : w₁ = w₀
      · right; exact if_neg (fun h2 => hne (h1.trans h2.symm))
      · left; exact if_neg h1⟩
def Lq {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (w₀ : S)
    (s : ℝ) (z : Mc n S) (p : Fin n × S) : ℝ :=
  if p.2 = w₀ then
    max 0 ((1 - s) * (z.1 (p.1, w₀) - ∑ w ∈ fU.erase w₀, z.1 (p.1, w)) + s / (n : ℝ))
  else
    max 0 ((1 - s) * z.1 p - s / (n : ℝ))
theorem PD {n : ℕ} (hn : 1 ≤ n) {S : Type*} [Fintype S] [DecidableEq S]
    (w₀ : S) :
    Continuous (fun sz : uI × Mc n S => Lq w₀ sz.1.1 sz.2) ∧
      (∀ (s : uI) (z : Mc n S) p, 0 ≤ Lq w₀ s.1 z p) ∧
      (∀ (s : uI) (z : Mc n S), Pl w₀ z →
        0 < ∑ p, Lq w₀ s.1 z p) ∧
      (∀ (s : uI) (z : Mc n S) i w₁ w₂, w₁ ≠ w₂ →
        Lq w₀ s.1 z (i, w₁) = 0 ∨ Lq w₀ s.1 z (i, w₂) = 0) ∧
      (∀ z : Mc n S, Lq w₀ 0 z = z.1) ∧
      (∀ z : Mc n S, Lq w₀ 1 z = (JK hn w₀).1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcont : Continuous (fun sz : uI × Mc n S => Lq w₀ sz.1.1 sz.2) := by
    have hs : Continuous (fun sz : uI × Mc n S => sz.1.1) :=
      cV.comp cF
    have hz : ∀ p, Continuous (fun sz : uI × Mc n S => sz.2.1 p) :=
      fun p => (cA p).comp (cV.comp cN)
    refine cP fun p => ?_
    by_cases hp : p.2 = w₀
    · simp only [Lq, if_pos hp]
      exact cC.max (((cC.sub hs).mul
        ((hz (p.1, w₀)).sub (continuous_finsetSum _ fun w _ => hz (p.1, w)))).add (hs.div_const _))
    · simp only [Lq, if_neg hp]
      exact cC.max (((cC.sub hs).mul (hz p)).sub (hs.div_const _))
  have hnn : ∀ (s : uI) (z : Mc n S) p, 0 ≤ Lq w₀ s.1 z p := by
    intro s z p; dsimp only [Lq]; split_ifs <;> exact e3_ _ _
  have h0 : ∀ z : Mc n S, Lq w₀ 0 z = z.1 := fun z => by
    ext ⟨i, w⟩; dsimp only [Lq]
    by_cases hw : w = w₀
    · subst hw; simp only [↓reduceIte, sub_zero, one_mul, zero_div, add_zero]
      by_cases hz0 : z.1 (i, w) = 0
      · rw [hz0, zero_sub]
        exact e5_ (neg_nonpos.mpr (fN fun w' _ => z.2.1 (i, w')))
      · have hsum0 : ∑ w' ∈ fU.erase w, z.1 (i, w') = 0 :=
          a6_ fun w' hw' =>
            (z.2.2.2 i w w' (Finset.ne_of_mem_erase hw').symm).resolve_left hz0
        rw [hsum0, sub_zero]; exact e6_ (z.2.1 (i, w))
    · simp only [if_neg hw, sub_zero, one_mul, zero_div, sub_zero]
      exact e6_ (z.2.1 (i, w))
  have h1 : ∀ z : Mc n S, Lq w₀ 1 z = (JK hn w₀).1 := fun z => by
    ext ⟨i, w⟩; dsimp only [Lq, JK]
    by_cases hw : w = w₀
    · simp only [if_pos hw, sub_self, zero_mul, zero_add, one_div]
      exact e6_ (inv_nonneg.mpr hn_pos.le)
    · simp only [if_neg hw, sub_self, zero_mul, zero_sub, one_div]
      exact e5_ (a := (0 : ℝ)) (neg_nonpos.mpr (inv_nonneg.mpr hn_pos.le))
  have hpos : ∀ (s : uI) (z : Mc n S), Pl w₀ z →
      0 < ∑ p, Lq w₀ s.1 z p := fun s z hgood => by
    rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
    · rw [← hs0, h0 z, z.2.2.1]; exact zero_lt_one
    · rcases hgood with ⟨i, hi⟩
      have hsum0 : ∑ w ∈ fU.erase w₀, z.1 (i, w) = 0 :=
        a6_ fun w hw => hi w (Finset.ne_of_mem_erase hw)
      have hterm : 0 < Lq w₀ s.1 z (i, w₀) := by
        simp only [Lq, ↓reduceIte, hsum0, sub_zero]
        refine lt_of_lt_of_le ?_ (e4_ _ _)
        exact add_pos_of_nonneg_of_pos
          (g0_ (by linarith [s.2.2]) (z.2.1 (i, w₀))) (div_pos hs_pos hn_pos)
      exact Finset.sum_pos' (fun p _ => hnn s z p) ⟨(i, w₀), fM _, hterm⟩
  have hdisj : ∀ (s : uI) (z : Mc n S) i w₁ w₂, w₁ ≠ w₂ →
      Lq w₀ s.1 z (i, w₁) = 0 ∨ Lq w₀ s.1 z (i, w₂) = 0 := by
    intro s z i w₁ w₂ hne
    have hzero_of : ∀ w, w ≠ w₀ → z.1 (i, w) = 0 → Lq w₀ s.1 z (i, w) = 0 :=
      fun w hw hz0 => by
        simp only [Lq, if_neg hw, hz0, mul_zero, zero_sub]
        exact e5_ (neg_nonpos.mpr (g1_ s.2.1 hn_pos.le))
    have hpair : ∀ w, w ≠ w₀ →
        Lq w₀ s.1 z (i, w₀) = 0 ∨ Lq w₀ s.1 z (i, w) = 0 := fun w hw => by
      by_cases hzw : z.1 (i, w) = 0
      · exact Or.inr (hzero_of w hw hzw)
      · have hz0 : z.1 (i, w₀) = 0 := (z.2.2.2 i w₀ w hw.symm).resolve_right hzw
        have hsum : ∑ w' ∈ fU.erase w₀, z.1 (i, w') = z.1 (i, w) := by
          rw [← a8_ _ _ (Finset.mem_erase.mpr ⟨hw, fM w⟩)]
          have hrest : ∑ w' ∈ (fU.erase w₀).erase w, z.1 (i, w') = 0 :=
            a6_ fun w' hw' =>
              (z.2.2.2 i w w' (Finset.ne_of_mem_erase hw').symm).resolve_left hzw
          rw [hrest, add_zero]
        simp only [Lq, ↓reduceIte, if_neg hw, hz0, hsum, zero_sub]
        rcases le_total ((1 - s.1) * z.1 (i, w) - s.1 / (n : ℝ)) 0 with hu | hu
        · exact Or.inr (e5_ hu)
        · exact Or.inl (e5_ (by linarith))
    by_cases h1' : w₁ = w₀
    · subst h1'; exact hpair w₂ hne.symm
    · by_cases h2' : w₂ = w₀
      · subst h2'; exact (hpair w₁ h1').symm
      · exact (z.2.2.2 i w₁ w₂ hne).imp (hzero_of w₁ h1') (hzero_of w₂ h2')
  exact ⟨hcont, hnn, hpos, hdisj, h0, h1⟩
theorem Pf {n : ℕ} (hn : 2 ≤ n) (S : Type*) [Fintype S] [DecidableEq S]
    [Nonempty S] : M5 (n - 2) (Mc n S) := by
  obtain ⟨w₀⟩ := ‹Nonempty S›
  have hn1 : 1 ≤ n := by omega
  let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  let BadIdx := Fin n → {w : S // w ≠ w₀}
  let eSimp := Mm (n - 1)
  let simpEmb : BadIdx → MP (n - 1) → Mc n S := fun σ t =>
    ⟨fun p => if p.2 = (σ p.1).1 then t.1 (eFin.symm p.1) else 0, by
      refine ⟨fun p => by dsimp only; split_ifs; exacts [t.2.1 _, le_rfl], ?_, fun i w₁ w₂ hne => ?_⟩
      · rw [Fintype.sum_prod_type]
        simp only [Finset.sum_ite_eq', fM, ↓reduceIte]
        exact (k1_ eFin.symm t.1).trans t.2.2
      · by_cases h1 : w₁ = (σ i).1
        · right; exact if_neg (fun h2 => hne (h1.trans h2.symm))
        · left; exact if_neg h1⟩
  have hsimpEmb_c : ∀ σ, Continuous (simpEmb σ) := fun σ =>
    (cP fun p => by
      by_cases hp : p.2 = (σ p.1).1
      · exact ((cA (eFin.symm p.1)).comp cV).congr
          fun t => (if_pos hp).symm
      · exact cC.congr fun t => (if_neg hp).symm).subtype_mk _
  let oset : BadIdx → Set (Mc n S) := fun σ =>
    {z | ∀ i : Fin n, 0 < z.1 (i, (σ i).1)}
  have hoset_o : ∀ σ, IsOpen (oset σ) := fun σ => by
    have : oset σ = ⋂ i : Fin n, {z : Mc n S | 0 < z.1 (i, (σ i).1)} := by
      ext z; simp [oset]
    rw [this]; exact isOpen_iInter_of_finite fun i =>
      isOpen_lt cC ((cA _).comp cV)
  have hinv_simp : ∀ σ (z : oset σ),
      (∀ j : Fin ((n - 1) + 1), 0 ≤ z.1.1 (eFin j, (σ (eFin j)).1)) ∧
      ∑ j : Fin ((n - 1) + 1), z.1.1 (eFin j, (σ (eFin j)).1) = 1 := fun σ z => by
    refine ⟨fun j => z.1.2.1 _, ?_⟩
    have h1 : ∑ j : Fin ((n - 1) + 1), z.1.1 (eFin j, (σ (eFin j)).1) =
        ∑ i : Fin n, z.1.1 (i, (σ i).1) := k1_ eFin fun i => z.1.1 (i, (σ i).1)
    rw [h1]; refine Eq.trans ?_ z.1.2.2.1; rw [Fintype.sum_prod_type]
    refine fS rfl fun i _ => ?_
    rw [← a8_ _ _ (fM (σ i).1)]
    have hrest : ∑ w ∈ fU.erase (σ i).1, z.1.1 (i, w) = 0 :=
      a6_ fun w hw =>
        (z.1.2.2.2 i (σ i).1 w (Finset.ne_of_mem_erase hw).symm).resolve_left (z.2 i).ne'
    rw [hrest, add_zero]
  let F : Mv (n - 1) BadIdx (Mc n S) :=
    { charMap := fun σ u => simpEmb σ (eSimp.symm u)
      charCont := fun σ => (hsimpEmb_c σ).comp eSimp.symm.continuous
      openSet := oset
      isOpen_set := hoset_o
      disjoint := fun {σ τ} hne => Set.disjoint_left.mpr fun z hσ hτ => hne <| funext fun i =>
        sE <| by
          by_contra hw; exact (z.2.2.2 i (σ i).1 (τ i).1 hw).elim (hσ i).ne' (hτ i).ne'
      invMap := fun σ z => (eSimp ⟨fun j => z.1.1 (eFin j, (σ (eFin j)).1), hinv_simp σ z⟩).1
      invCont := fun σ => cV.comp <| eSimp.continuous.comp <|
        (cP fun j => (cA (eFin j, (σ (eFin j)).1)).comp
          ((cV : Continuous fun z : Mc n S => z.1).comp
            cV)).subtype_mk _
      inv_norm_lt := fun σ z => by
        let t : MP (n - 1) := ⟨fun j => z.1.1 (eFin j, (σ (eFin j)).1), hinv_simp σ z⟩
        refine e9_ (LG (eSimp t)) fun h1 => ?_
        have hsp : (eSimp t).1 ∈ cS (0 : Fin (n - 1) → ℝ) 1 := by
          rwa [mS, dZ]
        obtain ⟨j, hj⟩ := (Mk t).mp hsp
        exact (z.2 (eFin j)).ne' hj
      right_inv := fun σ z => by
        let t : MP (n - 1) := ⟨fun j => z.1.1 (eFin j, (σ (eFin j)).1), hinv_simp σ z⟩
        have he : eSimp.symm ⟨(eSimp t).1,
          by rw [mC, dZ]; exact LG (eSimp t)⟩ = t :=
          eSimp.symm_apply_apply t
        change simpEmb σ (eSimp.symm _) = z.1
        rw [he]; apply sE; ext ⟨i, w⟩
        dsimp only [simpEmb, t]
        by_cases hw : w = (σ i).1
        · rw [if_pos hw, eFin.apply_symm_apply, hw]
        · rw [if_neg hw]
          exact ((z.1.2.2.2 i (σ i).1 w (Ne.symm hw)).resolve_left (z.2 i).ne').symm
      left_inv := fun σ u hu => by
        let t := eSimp.symm u
        have hnot : ¬ Qb t := fun hb => by
          have hsp := (Mk t).mpr hb
          rw [eSimp.apply_symm_apply, mS, dZ] at hsp; linarith
        have hpos : simpEmb σ t ∈ oset σ := fun i =>
          e9_ (by simpa [simpEmb] using t.2.1 (eFin.symm i)) fun h0 =>
            hnot ⟨eFin.symm i, by simpa [simpEmb] using h0.symm⟩
        refine ⟨hpos, ?_⟩
        have ht : (⟨fun j => (simpEmb σ t).1 (eFin j, (σ (eFin j)).1),
            hinv_simp σ ⟨simpEmb σ t, hpos⟩⟩ : MP (n - 1)) = t :=
          sE (funext fun j => by simp [simpEmb, eFin.symm_apply_apply])
        change (eSimp _).1 = u.1
        rw [ht, eSimp.apply_symm_apply]
      bdry_out := fun σ u τ hτ => by
        have hsp : (eSimp (eSimp.symm (L6 (n - 1) u))).1 ∈
            cS (0 : Fin (n - 1) → ℝ) 1 := by
          rw [eSimp.apply_symm_apply]; exact u.2
        obtain ⟨j, hj⟩ := (Mk _).mp hsp
        have hpos := hτ (eFin j); dsimp only [simpEmb] at hpos
        by_cases hw : (τ (eFin j)).1 = (σ (eFin j)).1
        · simp [if_pos hw, eFin.symm_apply_apply, hj] at hpos
        · simp [if_neg hw] at hpos
      isOpen_of_cells := fun U ⟨V, hVo, hUV⟩ hcells => by
        rw [← a4_]
        let base : Set (Mc n S) := (⋃ σ, oset σ)ᶜ
        have hbc : IsClosed base := (isOpen_iUnion hoset_o).isClosed_compl
        have hch_cl : ∀ σ, IsClosed ((fun u => simpEmb σ (eSimp.symm u)) ''
            ((fun u => simpEmb σ (eSimp.symm u)) ⁻¹' Uᶜ)) := fun σ =>
          ((hcells σ).isClosed_compl.isCompact.image
            ((hsimpEmb_c σ).comp eSimp.symm.continuous)).isClosed
        have heq : Uᶜ = (Vᶜ ∩ base) ∪ ⋃ σ : BadIdx,
            (fun u => simpEmb σ (eSimp.symm u)) ''
              ((fun u => simpEmb σ (eSimp.symm u)) ⁻¹' Uᶜ) := by
          ext z; constructor
          · intro hz
            by_cases hb : ∃ σ, z ∈ oset σ
            · rcases hb with ⟨σ, hσ⟩
              refine Or.inr (mem_iUnion.mpr ⟨σ, ?_⟩)
              let t : MP (n - 1) :=
                ⟨fun j => z.1 (eFin j, (σ (eFin j)).1), hinv_simp σ ⟨z, hσ⟩⟩
              have htz : simpEmb σ t = z := sE (funext fun ⟨i, w⟩ => by
                dsimp only [simpEmb, t]
                by_cases hw : w = (σ i).1
                · rw [if_pos hw, eFin.apply_symm_apply, hw]
                · rw [if_neg hw]
                  exact ((z.2.2.2 i (σ i).1 w (Ne.symm hw)).resolve_left (hσ i).ne').symm)
              refine ⟨eSimp t, ?_, by dsimp only; rw [eSimp.symm_apply_apply, htz]⟩
              change simpEmb σ (eSimp.symm (eSimp t)) ∈ Uᶜ
              rwa [eSimp.symm_apply_apply, htz]
            · have hnb : z ∉ ⋃ σ, oset σ := by simpa [mem_iUnion] using hb
              refine Or.inl ⟨fun hzV => hz ?_, hnb⟩
              have : z ∈ V \ ⋃ σ, oset σ := ⟨hzV, hnb⟩
              rw [← hUV] at this; exact this.1
          · rintro (⟨hzV, hb⟩ | hcell)
            · intro hzU
              have : z ∈ U \ ⋃ σ, oset σ := ⟨hzU, hb⟩
              rw [hUV] at this; exact hzV this.1
            · rcases mem_iUnion.mp hcell with ⟨σ, u, hu, rfl⟩; exact hu
        rw [heq]
        exact (hVo.isClosed_compl.inter hbc).union (isClosed_iUnion_of_finite hch_cl) }
  intro d hd f hf
  have hdm : d ≤ n - 1 := by omega
  obtain ⟨H₁, hH₁, hH₁0, hH₁1, _⟩ := F.eliminate_sphere hdm f hf
  let f₁ : L5 d → Mc n S := fun x => H₁ (1, x)
  have hf₁_c : Continuous f₁ := hH₁.comp (cC.prodMk cI)
  have hf₁_good : ∀ x, Pl w₀ (f₁ x) := fun x => by
    by_contra hng
    have hall : ∀ i : Fin n, ∃ w : {w : S // w ≠ w₀}, 0 < (f₁ x).1 (i, w.1) := fun i => by
      have : ∃ w, w ≠ w₀ ∧ (f₁ x).1 (i, w) ≠ 0 := by
        by_contra h; apply hng; refine ⟨i, fun w hw => ?_⟩
        by_contra hne; exact h ⟨w, hw, hne⟩
      rcases this with ⟨w, hw, hne⟩
      exact ⟨⟨w, hw⟩, e9_ ((f₁ x).2.1 (i, w)) (Ne.symm hne)⟩
    choose σ hσ using hall
    exact hH₁1 x σ hσ
  obtain ⟨hraw_c, hraw_nn, hraw_pos, hraw_disj, hraw0, hraw1⟩ := PD hn1 w₀
  let H₂ : uI × L5 d → Mc n S := fun sx =>
    let t := unitInterval.symm sx.1
    let r := Lq w₀ t.1 (f₁ sx.2)
    let D := ∑ p, r p
    ⟨fun p => r p / D, by
      have hDp : 0 < D := hraw_pos t (f₁ sx.2) (hf₁_good sx.2)
      refine ⟨fun p => g1_ (hraw_nn t (f₁ sx.2) p) hDp.le, ?_, fun i w₁ w₂ hne => ?_⟩
      · rw [← Finset.sum_div, div_self hDp.ne']
      · exact (hraw_disj t (f₁ sx.2) i w₁ w₂ hne).imp
          (fun h => by simp [r, h]) (fun h => by simp [r, h])⟩
  have hH₂_c : Continuous H₂ := by
    have hr : Continuous (fun sx : uI × L5 d =>
        Lq w₀ (unitInterval.symm sx.1).1 (f₁ sx.2)) :=
      hraw_c.comp ((unitInterval.continuous_symm.comp cF).prodMk
        (hf₁_c.comp cN))
    have hD : Continuous (fun sx : uI × L5 d =>
        ∑ p, Lq w₀ (unitInterval.symm sx.1).1 (f₁ sx.2) p) :=
      continuous_finsetSum _ fun p _ => (cA p).comp hr
    exact (cP fun p => ((cA p).comp hr).div hD fun sx =>
      (hraw_pos _ _ (hf₁_good sx.2)).ne').subtype_mk _
  have hsym0 : unitInterval.symm 0 = 1 := sE (by change (1 : ℝ) - 0 = 1; norm_num)
  have hsym1 : unitInterval.symm 1 = 0 := sE (by change (1 : ℝ) - 1 = 0; norm_num)
  obtain ⟨g₀, hg₀, hgf₀⟩ := JB (d := d) (JK hn1 w₀)
  obtain ⟨g₁, hg₁, hgf₁⟩ := MX g₀ hg₀ hgf₀ H₂ hH₂_c
    (fun x => sE (funext fun p => by
      change Lq w₀ (unitInterval.symm 0).1 (f₁ x) p /
        ∑ q, Lq w₀ (unitInterval.symm 0).1 (f₁ x) q = (JK hn1 w₀).1 p
      rw [hsym0]; change Lq w₀ 1 (f₁ x) p / ∑ q, Lq w₀ 1 (f₁ x) q = _
      rw [hraw1 (f₁ x), (JK hn1 w₀).2.2.1, div_one]))
    (fun x => sE (funext fun p => by
      change Lq w₀ (unitInterval.symm 1).1 (f₁ x) p /
        ∑ q, Lq w₀ (unitInterval.symm 1).1 (f₁ x) q = (f₁ x).1 p
      rw [hsym1]; change Lq w₀ 0 (f₁ x) p / ∑ q, Lq w₀ 0 (f₁ x) q = _
      rw [hraw0 (f₁ x), (f₁ x).2.2.1, div_one]))
  exact MX g₁ hg₁ hgf₁
    (fun sx => H₁ (unitInterval.symm sx.1, sx.2))
    (hH₁.comp ((unitInterval.continuous_symm.comp cF).prodMk cN))
    (fun x => by change H₁ (unitInterval.symm 0, x) = H₁ (1, x); rw [hsym0])
    (fun x => by change H₁ (unitInterval.symm 1, x) = f x; rw [hsym1, hH₁0])
def Lc {ι : Type*} [Fintype ι] [DecidableEq ι] (val : ι → ℝ) (P : Finset ι) : ℝ :=
  max 0 ((P.fold min 1 val) - ((fU \ P).fold max 0 val))
theorem ZH {α : Type*} (s : Finset α) (f : α → ℝ) {c : ℝ}
    (h1 : c ≤ 1) (h2 : ∀ i ∈ s, c ≤ f i) : c ≤ s.fold min 1 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | @insert j s hj ih =>
    rw [Finset.fold_insert hj]
    exact le_min (h2 j (Finset.mem_insert_self j s))
      (ih fun i hi => h2 i (Finset.mem_insert_of_mem hi))
theorem LT {α : Type*} (s : Finset α) (f : α → ℝ) {i : α} (hi : i ∈ s) :
    s.fold min 1 f ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty i hi).elim
  | @insert j s hj ih =>
    rw [Finset.fold_insert hj]
    rcases Finset.mem_insert.mp hi with rfl | hm
    · exact e1_ _ _
    · exact (e2_ _ _).trans (ih hm)
theorem Q3 {α : Type*} (s : Finset α) (f : α → ℝ) :
    s.fold min 1 f ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.fold_insert hj]; exact (e2_ _ _).trans ih
theorem ZY {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Finset ι) :
    Continuous (fun val : ι → ℝ => Lc val P) := by
  have hmin : ∀ s : Finset ι, Continuous (fun val : ι → ℝ => s.fold min 1 val) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact cC
    | @insert i s hi ih => simp only [Finset.fold_insert hi]; exact (cA i).min ih
  have hmax : ∀ s : Finset ι, Continuous (fun val : ι → ℝ => s.fold max 0 val) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact cC
    | @insert i s hi ih => simp only [Finset.fold_insert hi]; exact (cA i).max ih
  exact cC.max ((hmin P).sub (hmax (fU \ P)))
theorem ZF {ι : Type*} [Fintype ι] [DecidableEq ι] {val : ι → ℝ}
    (h0 : ∀ i, 0 ≤ val i) (h1 : ∀ i, val i ≤ 1) :
    (∀ P, 0 ≤ Lc val P) ∧
      (∀ P₁ P₂, 0 < Lc val P₁ → 0 < Lc val P₂ → P₁ ⊆ P₂ ∨ P₂ ⊆ P₁) ∧
      (∑ P : Finset ι, Lc val P = 1) ∧
      (∀ i : ι, ∑ P ∈ fU.filter (fun P : Finset ι => i ∈ P),
        Lc val P = val i) := by
  have hnn : ∀ P, 0 ≤ Lc val P := fun _ => e3_ _ _
  let hi : Finset ι → ℝ := fun P => P.fold min 1 val
  let lo : Finset ι → ℝ := fun P => (fU \ P).fold max 0 val
  have hpos_lt : ∀ {P}, 0 < Lc val P → lo P < hi P := fun {P} hp => by
    have he : Lc val P = hi P - lo P := (max_choice 0 _).resolve_left hp.ne'
    linarith
  have hchain : ∀ P₁ P₂, 0 < Lc val P₁ → 0 < Lc val P₂ → P₁ ⊆ P₂ ∨ P₂ ⊆ P₁ := by
    intro P₁ P₂ hP₁ hP₂
    have hlt1 := hpos_lt hP₁; have hlt2 := hpos_lt hP₂
    rcases le_total (hi P₂) (hi P₁) with hle | hle
    · left; intro i hi1; by_contra hni2
      linarith [LT P₁ val hi1,
        LK (fU \ P₂) val (Finset.mem_sdiff.mpr ⟨fM i, hni2⟩)]
    · right; intro i hi2; by_contra hni1
      linarith [LT P₂ val hi2,
        LK (fU \ P₁) val (Finset.mem_sdiff.mpr ⟨fM i, hni1⟩)]
  have hhi_bd : ∀ P, 0 ≤ hi P ∧ hi P ≤ 1 := fun P =>
    ⟨ZH P val e0_ fun i _ => h0 i, Q3 P val⟩
  have hlo_bd : ∀ P, 0 ≤ lo P ∧ lo P ≤ 1 := fun P =>
    ⟨LN _ val, (Finset.fold_max_le (c := _)).mpr ⟨e0_, fun i _ => h1 i⟩⟩
  let ind : Finset ι → ℝ → ℝ := fun P => Set.indicator (Set.Ioc (lo P) (hi P)) (fun _ => (1 : ℝ))
  have hc_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hint : ∀ P, IntervalIntegrable (ind P) MeasureTheory.volume 0 1 := fun P =>
    ⟨hc_int.1.indicator measurableSet_Ioc, hc_int.2.indicator measurableSet_Ioc⟩
  have heval : ∀ P, (∫ t in (0 : ℝ)..1, ind P t) = Lc val P := fun P => by
    rw [intervalIntegral.integral_of_le e0_,
      MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Ioc,
      (show Set.Ioc (lo P) (hi P) ∩ Set.Ioc 0 1 = Set.Ioc (lo P) (hi P) from
        Set.inter_eq_left.mpr fun t ht => ⟨(hlo_bd P).1.trans_lt ht.1, ht.2.trans (hhi_bd P).2⟩),
      Real.volume_real_Ioc]
    exact max_comm _ _
  have hmem_Ioc : ∀ P {t : ℝ}, 0 < t → t ≤ 1 →
      (t ∈ Set.Ioc (lo P) (hi P) ↔ P = fU.filter (fun i => t ≤ val i)) := by
    intro P t ht0 ht1
    simp only [Set.mem_Ioc, lo, hi, Finset.fold_max_lt]
    constructor
    · rintro ⟨⟨_, hlo⟩, hhi⟩
      ext i; simp only [fF, fM, true_and]
      exact ⟨fun hiP => hhi.trans (LT P val hiP),
        fun hle => by
          by_contra hni
          exact not_lt_of_ge hle (hlo i (Finset.mem_sdiff.mpr ⟨fM i, hni⟩))⟩
    · rintro rfl
      refine ⟨⟨ht0, fun i hi' => ?_⟩, ZH _ val ht1 fun i hi' =>
        (fF.mp hi').2⟩
      have := (Finset.mem_sdiff.mp hi').2
      simp only [fF, fM, true_and, not_le] at this; exact this
  have hsum1 : ∑ P : Finset ι, Lc val P = 1 := by
    simp only [← heval]
    rw [← intervalIntegral.integral_finset_sum fun P _ => hint P]
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        ∑ P : Finset ι, ind P t = (1 : ℝ) := Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le e0_] at ht
      have hterm : ∀ P : Finset ι,
          ind P t = if P = fU.filter (fun i => t ≤ val i) then 1 else 0 := fun P => by
        by_cases hm : t ∈ Set.Ioc (lo P) (hi P)
        · dsimp only [ind]; rw [Set.indicator_of_mem hm, if_pos ((hmem_Ioc P ht.1 ht.2).mp hm)]
        · dsimp only [ind]; rw [Set.indicator_of_notMem hm, if_neg (mt (hmem_Ioc P ht.1 ht.2).mpr hm)]
      simp [hterm]
    rw [intervalIntegral.integral_congr_ae hae]; simp
  have hsum_i : ∀ i : ι,
      ∑ P ∈ fU.filter (fun P : Finset ι => i ∈ P), Lc val P = val i := fun i => by
    simp only [← heval]
    rw [← intervalIntegral.integral_finset_sum fun P _ => hint P]
    let targ : ℝ → ℝ := Set.indicator (Set.Ioc 0 (val i)) (fun _ => (1 : ℝ))
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        ∑ P ∈ fU.filter (fun P : Finset ι => i ∈ P), ind P t = targ t :=
      Filter.Eventually.of_forall fun t ht => by
        rw [Set.uIoc_of_le e0_] at ht
        let Pt : Finset ι := fU.filter (fun j => t ≤ val j)
        have hterm : ∀ P : Finset ι, ind P t = if P = Pt then 1 else 0 := fun P => by
          by_cases hm : t ∈ Set.Ioc (lo P) (hi P)
          · dsimp only [ind]; rw [Set.indicator_of_mem hm, if_pos ((hmem_Ioc P ht.1 ht.2).mp hm)]
          · dsimp only [ind]; rw [Set.indicator_of_notMem hm, if_neg (mt (hmem_Ioc P ht.1 ht.2).mpr hm)]
        simp only [hterm, Finset.sum_ite_eq', fF, fM, true_and]
        have hiPt : i ∈ Pt ↔ t ≤ val i := by simp [Pt]
        by_cases hle : t ≤ val i
        · rw [if_pos (hiPt.mpr hle)]
          exact (Set.indicator_of_mem (f := fun _ => (1 : ℝ))
            (show t ∈ Set.Ioc 0 (val i) from ⟨ht.1, hle⟩)).symm
        · rw [if_neg (mt hiPt.mp hle)]
          exact (Set.indicator_of_notMem (f := fun _ => (1 : ℝ))
            (show t ∉ Set.Ioc 0 (val i) from fun hm => hle hm.2)).symm
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_of_le e0_,
      MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one, MeasureTheory.measureReal_restrict_apply measurableSet_Ioc,
      (show Set.Ioc 0 (val i) ∩ Set.Ioc 0 1 = Set.Ioc 0 (val i) from
        Set.inter_eq_left.mpr fun t ht => ⟨ht.1, ht.2.trans (h1 i)⟩),
      Real.volume_real_Ioc, sub_zero, e5_ (h0 i)]
  exact ⟨hnn, hchain, hsum1, hsum_i⟩
abbrev Z3 (V : Type*) [Fintype V] (adj : V → V → Prop) : Type _ :=
  {lam : V → ℝ // (∀ v, 0 ≤ lam v) ∧ (∑ v, lam v = 1) ∧
    ∀ u v, 0 < lam u → 0 < lam v → adj u v ∨ adj v u}
instance L04 (V : Type*) [Fintype V] (adj : V → V → Prop) :
    CompactSpace (Z3 V adj) := by
  refine isCompact_iff_compactSpace.mp ?_
  let box : Set (V → ℝ) := Set.pi univ fun _ => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hcl : IsClosed {lam : V → ℝ | (∀ v, 0 ≤ lam v) ∧ (∑ v, lam v = 1) ∧
      ∀ u v, 0 < lam u → 0 < lam v → adj u v ∨ adj v u} := by
    have h1 : IsClosed {lam : V → ℝ | ∀ v, 0 ≤ lam v} := by
      simpa [Set.setOf_forall] using isClosed_iInter fun v : V =>
        a1_ (cC : Continuous fun _ : V → ℝ => (0 : ℝ)) (cA v)
    have h2 : IsClosed {lam : V → ℝ | ∑ v, lam v = 1} :=
      a2_ (continuous_finsetSum fU fun v _ =>
        (cA v : Continuous fun lam : V → ℝ => lam v)) cC
    have h3 : IsClosed {lam : V → ℝ | ∀ u v, 0 < lam u → 0 < lam v → adj u v ∨ adj v u} := by
      have heq : {lam : V → ℝ | ∀ u v, 0 < lam u → 0 < lam v → adj u v ∨ adj v u} =
          ⋂ (u : V) (v : V), {lam : V → ℝ | 0 < lam u → 0 < lam v → adj u v ∨ adj v u} := by
        ext lam; simp
      rw [heq]; refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
      classical
      by_cases h : adj u v ∨ adj v u
      · convert (isClosed_univ : IsClosed (univ : Set (V → ℝ))) using 1; ext lam; simp [h]
      · have : {lam : V → ℝ | 0 < lam u → 0 < lam v → adj u v ∨ adj v u} =
            {lam | lam u ≤ 0} ∪ {lam | lam v ≤ 0} := by
          ext lam; simp only [d5_, h, mem_union]
          exact ⟨fun hh => by by_contra hn; push Not at hn; exact hh hn.1 hn.2,
            fun hh hu hv => hh.elim (fun ha => by linarith) (fun hb => by linarith)⟩
        rw [this]
        exact (a1_ (cA u) cC).union
          (a1_ (cA v) cC)
    exact h1.inter (h2.inter h3)
  exact hbox.of_isClosed_subset hcl fun lam hlam v _ =>
    ⟨hlam.1 v, (fC (fun u _ => hlam.1 u) (fM v)).trans_eq hlam.2.1⟩
section SdInduction
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop}
def QR (adj : V → V → Prop) (C : Finset V) : Prop :=
  C.Nonempty ∧ ∀ u ∈ C, ∀ v ∈ C, adj u v ∨ adj v u
def LH (lam : Z3 V adj) : Finset V :=
  fU.filter fun v => 0 < lam.1 v
theorem M6 (lam : Z3 V adj) : QR adj (LH lam) := by
  refine ⟨?_, fun u hu v hv =>
    lam.2.2.2 u v (fF.mp hu).2 (fF.mp hv).2⟩
  by_contra hem
  rw [Finset.not_nonempty_iff_eq_empty] at hem
  have h0 : ∑ v : V, lam.1 v = 0 := a6_ fun v _ => by
    refine le_antisymm ?_ (lam.2.1 v)
    by_contra hlt; push Not at hlt
    have : v ∈ LH lam := fF.mpr ⟨fM v, hlt⟩
    simp [hem] at this
  linarith [lam.2.2.1]
theorem Qc (hrefl : ∀ v, adj v v)
    (htrans : ∀ {a b c}, adj a b → adj b c → adj a c)
    {C : Finset V} (hC : QR adj C) :
    (∃ v₀ ∈ C, ∀ v ∈ C, adj v₀ v) ∧ (∃ v₁ ∈ C, ∀ v ∈ C, adj v v₁) := by
  rcases hC with ⟨hne, htot⟩
  induction C using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨⟨a, Finset.mem_singleton_self a, fun v hv => (Finset.mem_singleton.mp hv) ▸ hrefl a⟩,
        ⟨a, Finset.mem_singleton_self a, fun v hv => (Finset.mem_singleton.mp hv) ▸ hrefl a⟩⟩
    · obtain ⟨⟨v₀, hv₀, hmin⟩, ⟨v₁, hv₁, hmax⟩⟩ := ih hs fun u hu v hv =>
        htot u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
      constructor
      · rcases htot a (Finset.mem_insert_self a s) v₀ (Finset.mem_insert_of_mem hv₀) with h | h
        · refine ⟨a, Finset.mem_insert_self a s, fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvs
          · exact hrefl v
          · exact htrans h (hmin v hvs)
        · refine ⟨v₀, Finset.mem_insert_of_mem hv₀, fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvs
          · exact h
          · exact hmin v hvs
      · rcases htot v₁ (Finset.mem_insert_of_mem hv₁) a (Finset.mem_insert_self a s) with h | h
        · refine ⟨a, Finset.mem_insert_self a s, fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvs
          · exact hrefl v
          · exact htrans (hmax v hvs) h
        · refine ⟨v₁, Finset.mem_insert_of_mem hv₁, fun v hv => ?_⟩
          rcases Finset.mem_insert.mp hv with rfl | hvs
          · exact h
          · exact hmax v hvs
def MG (adj : V → V → Prop) (C : Finset V) : Set (Z3 V adj) :=
  {lam | ∀ v, v ∉ C → lam.1 v = 0}
theorem ZI (C : Finset V) : IsClosed (MG adj C) := by
  have : MG adj C = ⋂ v, ⋂ (_ : v ∉ C), {lam : Z3 V adj | lam.1 v = 0} := by
    ext lam; simp [MG]
  rw [this]; exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    a2_ ((cA v).comp cV) cC
theorem LS {C : Finset V} {lam : Z3 V adj} :
    lam ∈ MG adj C ↔ LH lam ⊆ C := by
  simp only [MG, d5_, LH, Finset.subset_iff, fF,
    fM, true_and]
  exact ⟨fun h v hv => by by_contra hnc; exact hv.ne' (h v hnc),
    fun h v hnc => le_antisymm (not_lt.mp fun hv => hnc (h hv)) (lam.2.1 v)⟩
def Q7 {m : ℕ} {C : Finset V} (hcard : C.card = m + 1) : C ≃ Fin (m + 1) :=
  Fintype.equivFinOfCardEq (by simp [hcard])
def Z2 {m : ℕ} {C : Finset V} (hC : QR adj C) (hcard : C.card = m + 1)
    (t : MP m) : MG adj C :=
  ⟨⟨fun v => if hv : v ∈ C then t.1 (Q7 hcard ⟨v, hv⟩) else 0, by
    refine ⟨fun v => by dsimp only; split_ifs; exacts [t.2.1 _, le_rfl], ?_, fun u v hu hv => ?_⟩
    · have h1 : (∑ v : V, if hv : v ∈ C then t.1 (Q7 hcard ⟨v, hv⟩) else 0) =
          ∑ v ∈ C, if hv : v ∈ C then t.1 (Q7 hcard ⟨v, hv⟩) else 0 :=
        (Finset.sum_subset (Finset.subset_univ C) (fun v _ hv => dif_neg hv)).symm
      have h2 : (∑ v ∈ C, if hv : v ∈ C then t.1 (Q7 hcard ⟨v, hv⟩) else 0) =
          ∑ x : C, t.1 (Q7 hcard x) := by
        rw [← Finset.sum_attach C, Finset.univ_eq_attach]
        exact fS rfl fun x _ => dif_pos x.2
      rw [h1, h2, k1_ (Q7 hcard) t.1, t.2.2]
    · have huC : u ∈ C := by by_contra h; simp [dif_neg h] at hu
      have hvC : v ∈ C := by by_contra h; simp [dif_neg h] at hv
      exact hC.2 u huC v hvC⟩, fun v hv => dif_neg hv⟩
def JV {m : ℕ} {C : Finset V} (hcard : C.card = m + 1)
    (lam : MG adj C) : MP m :=
  ⟨fun j => lam.1.1 ((Q7 hcard).symm j).1, by
    refine ⟨fun j => lam.1.2.1 _, ?_⟩
    have h1 : ∑ j : Fin (m + 1), lam.1.1 ((Q7 hcard).symm j).1 =
        ∑ v : C, lam.1.1 v.1 :=
      k1_ (Q7 hcard).symm (fun v : C => lam.1.1 v.1)
    rw [h1, Finset.univ_eq_attach, Finset.sum_attach C (fun v => lam.1.1 v),
      Finset.sum_subset (Finset.subset_univ C) (fun v _ hv => lam.2 v hv)]
    exact lam.1.2.2.1⟩
def Q5 {m : ℕ} {C : Finset V} (hC : QR adj C) (hcard : C.card = m + 1) :
    MP m ≃ₜ MG adj C where
  toFun := Z2 hC hcard
  invFun := JV hcard
  left_inv t := sE (funext fun j => by
    dsimp only [Z2, JV]
    rw [dif_pos ((Q7 hcard).symm j).2]
    exact congrArg t.1 ((Q7 hcard).apply_symm_apply j))
  right_inv lam := sE (sE (funext fun v => by
    dsimp only [Z2, JV]
    by_cases hv : v ∈ C
    · simp [dif_pos hv]
    · simp [dif_neg hv, lam.2 v hv]))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (cP fun v => ?_) _) _
    by_cases hv : v ∈ C
    · exact ((cA (Q7 hcard ⟨v, hv⟩)).comp cV).congr
        fun t => by dsimp only [Function.comp]; rw [dif_pos hv]
    · exact cC.congr fun t => (dif_neg hv).symm
  continuous_invFun := by
    refine Continuous.subtype_mk (cP fun j => ?_) _
    exact (cA ((Q7 hcard).symm j).1).comp
      ((cV : Continuous fun u : Z3 V adj => u.1).comp
        cV)
theorem QM {m : ℕ} {C : Finset V} (hC : QR adj C)
    (hcard : C.card = m + 1) (t : MP m) :
    Qb t ↔ (LH (Q5 hC hcard t).1).card ≤ m := by
  constructor
  · rintro ⟨j, hj⟩
    let x := (Q7 hcard).symm j
    have hsub : LH (Q5 hC hcard t).1 ⊆ C.erase x.1 := fun u hu => by
      have huC : u ∈ C := LS.mp (Q5 hC hcard t).2 hu
      refine Finset.mem_erase.mpr ⟨fun huv => ?_, huC⟩
      subst huv
      have hpos := (fF.mp hu).2
      have hval : (Q5 hC hcard t).1.1 x.1 = t.1 j := by
        change (Z2 hC hcard t).1.1 x.1 = t.1 j; dsimp only [Z2]
        rw [dif_pos x.2]; exact congrArg t.1 ((Q7 hcard).apply_symm_apply j)
      linarith
    have hlt : (C.erase x.1).card = m := by rw [Finset.card_erase_of_mem x.2, hcard]; omega
    exact (k6_ hsub).trans_eq hlt
  · intro hle
    have hsub : LH (Q5 hC hcard t).1 ⊆ C :=
      LS.mp (Q5 hC hcard t).2
    have hne : LH (Q5 hC hcard t).1 ≠ C := fun he => by rw [he, hcard] at hle; omega
    obtain ⟨v, hvC, hvn⟩ := Finset.exists_of_ssubset (e9_ hsub hne)
    let j := Q7 hcard ⟨v, hvC⟩
    refine ⟨j, le_antisymm (not_lt.mp fun hpos => hvn ?_) (t.2.1 j)⟩
    refine fF.mpr ⟨fM v, ?_⟩
    change 0 < (Z2 hC hcard t).1.1 v; simpa [Z2, dif_pos hvC, j] using hpos
def MR (adj : V → V → Prop) (m : ℕ) : Set (Z3 V adj) :=
  {lam | (LH lam).card ≤ m}
theorem JZ (m : ℕ) : IsClosed (MR adj m) := by
  have heq : MR adj m = ⋃ (C : Finset V) (_ : C.card ≤ m), MG adj C := by
    ext lam; simp only [MR, d5_, mem_iUnion, LS]
    exact ⟨fun h => ⟨LH lam, h, Finset.Subset.refl _⟩,
      fun ⟨C, hC, hsub⟩ => (k6_ hsub).trans hC⟩
  rw [heq]
  refine isClosed_iUnion_of_finite fun C => ?_
  by_cases hC : C.card ≤ m
  · simpa [hC] using ZI (adj := adj) C
  · simpa [hC] using (isClosed_empty : IsClosed (∅ : Set (Z3 V adj)))
theorem P1 (hrefl : ∀ v, adj v v)
    (htrans : ∀ {a b c}, adj a b → adj b c → adj a c)
    {k : ℕ} (hdim : ∀ C : Finset V, QR adj C → C.card ≤ k + 2)
    {Y : Type*} [TopologicalSpace Y] (W : V → Set Y)
    (hanti : ∀ {u v}, adj u v → W v ⊆ W u)
    (hconn : ∀ v, M5 k (W v)) :
    ∃ Ψ : Z3 V adj → Y, Continuous Ψ ∧
      ∀ (lam : Z3 V adj) (v₀ : V), (∀ v ∈ LH lam, adj v₀ v) → Ψ lam ∈ W v₀ := by
  classical
  have hstep : ∀ m : ℕ, m ≤ k + 2 →
      ∃ Ψ : MR adj m → Y, Continuous Ψ ∧
        ∀ (lam : MR adj m) (v₀ : V), (∀ v ∈ LH lam.1, adj v₀ v) → Ψ lam ∈ W v₀ := by
    intro m hm
    induction m with
    | zero =>
      have hem : ∀ lam : MR adj 0, False := fun lam => by
        obtain ⟨v, hv⟩ := (M6 lam.1).1
        have h1 : 1 ≤ (LH lam.1).card := Finset.card_pos.mpr ⟨v, hv⟩
        have h2 : (LH lam.1).card ≤ 0 := lam.2; omega
      exact ⟨fun lam => (hem lam).elim, continuous_iff_continuousAt.mpr (fun lam => (hem lam).elim), fun lam => (hem lam).elim⟩
    | succ m ih =>
      obtain ⟨Ψ₀, hΨ₀_c, hΨ₀_w⟩ := ih (by omega)
      let Chains := {C : Finset V // QR adj C ∧ C.card = m + 1}
      have hext_C : ∀ C : Chains, ∃ gC : MG adj C.1 → Y, Continuous gC ∧
          (∀ x : MG adj C.1, ∀ v₀, (∀ v ∈ C.1, adj v₀ v) → gC x ∈ W v₀) ∧
          (∀ x : MG adj C.1, ∀ hx : x.1 ∈ MR adj m, gC x = Ψ₀ ⟨x.1, hx⟩) := by
        intro C
        obtain ⟨⟨vₘ, hvₘ, hmin⟩, _⟩ := Qc hrefl htrans C.2.1
        let e := Q5 C.2.1 C.2.2
        let bdry : {t : MP m // Qb t} → W vₘ := fun t =>
          have hsk : (e t.1).1 ∈ MR adj m := (QM C.2.1 C.2.2 t.1).mp t.2
          ⟨Ψ₀ ⟨(e t.1).1, hsk⟩, hΨ₀_w ⟨(e t.1).1, hsk⟩ vₘ fun v hv =>
            hmin v (LS.mp (e t.1).2 hv)⟩
        have hbdry_c : Continuous bdry :=
          (hΨ₀_c.comp ((cV.comp
            (e.continuous.comp cV)).subtype_mk _)).subtype_mk _
        obtain ⟨g, hg_c, hgf⟩ := (hconn vₘ).extend_simplex (by omega) bdry hbdry_c
        refine ⟨fun x => (g (e.symm x)).1,
          cV.comp (hg_c.comp e.symm.continuous),
          fun x v₀ hv₀ => hanti (hv₀ vₘ hvₘ) (g (e.symm x)).2,
          fun x hx => ?_⟩
        have hb : Qb (e.symm x) :=
          (QM C.2.1 C.2.2 (e.symm x)).mpr (by rwa [e.apply_symm_apply])
        simpa [bdry, e.apply_symm_apply] using congrArg Subtype.val (hgf ⟨e.symm x, hb⟩)
      choose gC hgC_c hgC_w hgC_eq using hext_C
      let Ψ : MR adj (m + 1) → Y := fun x =>
        if hx : x.1 ∈ MR adj m then Ψ₀ ⟨x.1, hx⟩
        else
          have hcard : (LH x.1).card = m + 1 := by
            have : (LH x.1).card ≤ m + 1 := x.2
            have : ¬ (LH x.1).card ≤ m := hx; omega
          gC ⟨LH x.1, M6 x.1, hcard⟩
            ⟨x.1, LS.mpr (Finset.Subset.refl _)⟩
      have hΨ_onC : ∀ (C : Chains) (x : MR adj (m + 1)) (hxC : x.1 ∈ MG adj C.1),
          Ψ x = gC C ⟨x.1, hxC⟩ := fun C x hxC => by
        by_cases hx : x.1 ∈ MR adj m
        · dsimp only [Ψ]; rw [dif_pos hx]; exact (hgC_eq C ⟨x.1, hxC⟩ hx).symm
        · dsimp only [Ψ]; rw [dif_neg hx]
          have hcard : (LH x.1).card = m + 1 := by
            have : (LH x.1).card ≤ m + 1 := x.2
            have : ¬ (LH x.1).card ≤ m := hx; omega
          have hCh : (⟨LH x.1, M6 x.1, hcard⟩ : Chains) = C := sE
            (Finset.eq_of_subset_of_card_le (LS.mp hxC) (by rw [C.2.2, hcard]))
          exact (show ∀ (C' : Chains) (hx' : x.1 ∈ MG adj C'.1), C' = C →
            gC C' ⟨x.1, hx'⟩ = gC C ⟨x.1, hxC⟩ by rintro _ _ rfl; rfl) _ _ hCh
      have hΨ_c : Continuous Ψ := by
        let Sset : Option Chains → Set (MR adj (m + 1)) := fun o => match o with
          | none => {x | x.1 ∈ MR adj m}
          | some C => {x | x.1 ∈ MG adj C.1}
        refine LO (S := Sset)
          (fun o => match o with
            | none => (JZ m).preimage cV
            | some C => (ZI C.1).preimage cV)
          (fun x => by
            by_cases hx : x.1 ∈ MR adj m
            · exact ⟨none, hx⟩
            · have hcard : (LH x.1).card = m + 1 := by
                have : (LH x.1).card ≤ m + 1 := x.2
                have : ¬ (LH x.1).card ≤ m := hx; omega
              exact ⟨some ⟨LH x.1, M6 x.1, hcard⟩,
                LS.mpr (Finset.Subset.refl _)⟩)
          (fun o => match o with
            | none => mP.mpr
                ((hΨ₀_c.comp ((cV.comp cV).subtype_mk
                  (fun x : Sset none => x.2))).congr fun x => by
                    have hx2 : x.1.1 ∈ MR adj m := x.2
                    change Ψ₀ ⟨x.1.1, hx2⟩ = Ψ x.1; dsimp only [Ψ]; rw [dif_pos hx2])
            | some C => mP.mpr
                (((hgC_c C).comp ((cV.comp cV).subtype_mk _)).congr
                  fun x => (hΨ_onC C x.1 x.2).symm))
      refine ⟨Ψ, hΨ_c, fun x v₀ hv₀ => ?_⟩
      by_cases hx : x.1 ∈ MR adj m
      · dsimp only [Ψ]; rw [dif_pos hx]; exact hΨ₀_w ⟨x.1, hx⟩ v₀ hv₀
      · have hcard : (LH x.1).card = m + 1 := by
          have : (LH x.1).card ≤ m + 1 := x.2
          have : ¬ (LH x.1).card ≤ m := hx; omega
        let C : Chains := ⟨LH x.1, M6 x.1, hcard⟩
        rw [hΨ_onC C x (LS.mpr (Finset.Subset.refl _))]
        exact hgC_w C _ v₀ hv₀
  obtain ⟨Ψ, hΨ_c, hΨ_w⟩ := hstep (k + 2) le_rfl
  exact ⟨fun lam => Ψ ⟨lam, hdim (LH lam) (M6 lam)⟩,
    hΨ_c.comp (cI.subtype_mk _),
    fun lam v₀ hv₀ => hΨ_w ⟨lam, hdim (LH lam) (M6 lam)⟩ v₀ hv₀⟩
theorem JP (hrefl : ∀ v, adj v v)
    (htrans : ∀ {a b c}, adj a b → adj b c → adj a c)
    {k : ℕ} (hdim : ∀ C : Finset V, QR adj C → C.card ≤ k + 1)
    {Y : Type*} [TopologicalSpace Y] (W : V → Set Y)
    (hmono : ∀ {u v}, adj u v → W u ⊆ W v)
    (hconn : ∀ v, M5 k (W v))
    (f₀ f₁ : Z3 V adj → Y) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (hf₀_w : ∀ lam v₁, (∀ v ∈ LH lam, adj v v₁) → f₀ lam ∈ W v₁)
    (hf₁_w : ∀ lam v₁, (∀ v ∈ LH lam, adj v v₁) → f₁ lam ∈ W v₁) :
    ∃ H : uI × Z3 V adj → Y, Continuous H ∧
      (∀ lam, H (0, lam) = f₀ lam) ∧ (∀ lam, H (1, lam) = f₁ lam) ∧
      (∀ s lam v₁, (∀ v ∈ LH lam, adj v v₁) → H (s, lam) ∈ W v₁) := by
  classical
  have hstep : ∀ m : ℕ, m ≤ k + 1 →
      ∃ H : uI × MR adj m → Y, Continuous H ∧
        (∀ x, H (0, x) = f₀ x.1) ∧ (∀ x, H (1, x) = f₁ x.1) ∧
        (∀ s (x : MR adj m) v₁, (∀ v ∈ LH x.1, adj v v₁) → H (s, x) ∈ W v₁) := by
    intro m hm
    induction m with
    | zero =>
      have hem : ∀ lam : MR adj 0, False := fun lam => by
        obtain ⟨v, hv⟩ := (M6 lam.1).1
        have : 1 ≤ (LH lam.1).card := Finset.card_pos.mpr ⟨v, hv⟩
        have : (LH lam.1).card ≤ 0 := lam.2; omega
      exact ⟨fun sx => (hem sx.2).elim,
        continuous_iff_continuousAt.mpr fun sx => (hem sx.2).elim,
        fun x => (hem x).elim, fun x => (hem x).elim, fun _ x => (hem x).elim⟩
    | succ m ih =>
      obtain ⟨H₀, hH₀_c, hH₀_0, hH₀_1, hH₀_w⟩ := ih (by omega)
      let Chains := {C : Finset V // QR adj C ∧ C.card = m + 1}
      have hext_C : ∀ C : Chains, ∃ HC : uI × MG adj C.1 → Y, Continuous HC ∧
          (∀ x, HC (0, x) = f₀ x.1) ∧ (∀ x, HC (1, x) = f₁ x.1) ∧
          (∀ s (x : MG adj C.1) v₁, (∀ v ∈ C.1, adj v v₁) → HC (s, x) ∈ W v₁) ∧
          (∀ s (x : MG adj C.1) (hx : x.1 ∈ MR adj m),
            HC (s, x) = H₀ (s, ⟨x.1, hx⟩)) := by
        intro C
        obtain ⟨_, ⟨vM, hvM, hmax⟩⟩ := Qc hrefl htrans C.2.1
        let e := Q5 C.2.1 C.2.2
        let g₀ : MP m → W vM := fun t =>
          ⟨f₀ (e t).1, hf₀_w (e t).1 vM fun v hv => hmax v (LS.mp (e t).2 hv)⟩
        let g₁ : MP m → W vM := fun t =>
          ⟨f₁ (e t).1, hf₁_w (e t).1 vM fun v hv => hmax v (LS.mp (e t).2 hv)⟩
        let side : uI × {t : MP m // Qb t} → W vM := fun st =>
          have hsk : (e st.2.1).1 ∈ MR adj m :=
            (QM C.2.1 C.2.2 st.2.1).mp st.2.2
          ⟨H₀ (st.1, ⟨(e st.2.1).1, hsk⟩), hH₀_w st.1 ⟨(e st.2.1).1, hsk⟩ vM fun v hv =>
            hmax v (LS.mp (e st.2.1).2 hv)⟩
        have hside_c : Continuous side :=
          (hH₀_c.comp (cF.prodMk
            ((cV.comp
              (e.continuous.comp (cV.comp cN))).subtype_mk _))).subtype_mk _
        obtain ⟨G, hG_c, hG0, hG1, hGs⟩ := (hconn vM).extend_simplex_prism (by omega)
          g₀ g₁
          ((hf₀.comp (cV.comp e.continuous)).subtype_mk _)
          ((hf₁.comp (cV.comp e.continuous)).subtype_mk _)
          side hside_c (fun _ => sE (hH₀_0 _)) (fun _ => sE (hH₀_1 _))
        refine ⟨fun sx => (G (sx.1, e.symm sx.2)).1,
          cV.comp (hG_c.comp (cF.prodMk
            (e.symm.continuous.comp cN))),
          fun x => by simpa [g₀, e.apply_symm_apply] using congrArg Subtype.val (hG0 (e.symm x)),
          fun x => by simpa [g₁, e.apply_symm_apply] using congrArg Subtype.val (hG1 (e.symm x)),
          fun s x v₁ hv₁ => hmono (hv₁ vM hvM) (G (s, e.symm x)).2,
          fun s x hx => ?_⟩
        have hb : Qb (e.symm x) :=
          (QM C.2.1 C.2.2 (e.symm x)).mpr (by rwa [e.apply_symm_apply])
        simpa [side, e.apply_symm_apply] using congrArg Subtype.val (hGs s ⟨e.symm x, hb⟩)
      choose HC hHC_c hHC_0 hHC_1 hHC_w hHC_eq using hext_C
      let H : uI × MR adj (m + 1) → Y := fun sx =>
        if hx : sx.2.1 ∈ MR adj m then H₀ (sx.1, ⟨sx.2.1, hx⟩)
        else
          have hcard : (LH sx.2.1).card = m + 1 := by
            have : (LH sx.2.1).card ≤ m + 1 := sx.2.2
            have : ¬ (LH sx.2.1).card ≤ m := hx; omega
          HC ⟨LH sx.2.1, M6 sx.2.1, hcard⟩
            (sx.1, ⟨sx.2.1, LS.mpr (Finset.Subset.refl _)⟩)
      have hH_onC : ∀ (C : Chains) s (x : MR adj (m + 1)) (hxC : x.1 ∈ MG adj C.1),
          H (s, x) = HC C (s, ⟨x.1, hxC⟩) := fun C s x hxC => by
        by_cases hx : x.1 ∈ MR adj m
        · dsimp only [H]; rw [dif_pos hx]; exact (hHC_eq C s ⟨x.1, hxC⟩ hx).symm
        · dsimp only [H]; rw [dif_neg hx]
          have hcard : (LH x.1).card = m + 1 := by
            have : (LH x.1).card ≤ m + 1 := x.2
            have : ¬ (LH x.1).card ≤ m := hx; omega
          have hCh : (⟨LH x.1, M6 x.1, hcard⟩ : Chains) = C := sE
            (Finset.eq_of_subset_of_card_le (LS.mp hxC) (by rw [C.2.2, hcard]))
          exact (show ∀ (C' : Chains) (hx' : x.1 ∈ MG adj C'.1), C' = C →
            HC C' (s, ⟨x.1, hx'⟩) = HC C (s, ⟨x.1, hxC⟩) by rintro _ _ rfl; rfl) _ _ hCh
      have hH_c : Continuous H := by
        let Sset : Option Chains → Set (uI × MR adj (m + 1)) := fun o => match o with
          | none => {sx | sx.2.1 ∈ MR adj m}
          | some C => {sx | sx.2.1 ∈ MG adj C.1}
        refine LO (S := Sset)
          (fun o => match o with
            | none => (JZ m).preimage (cV.comp cN)
            | some C => (ZI C.1).preimage (cV.comp cN))
          (fun sx => by
            by_cases hx : sx.2.1 ∈ MR adj m
            · exact ⟨none, hx⟩
            · have hcard : (LH sx.2.1).card = m + 1 := by
                have : (LH sx.2.1).card ≤ m + 1 := sx.2.2
                have : ¬ (LH sx.2.1).card ≤ m := hx; omega
              exact ⟨some ⟨LH sx.2.1, M6 sx.2.1, hcard⟩,
                LS.mpr (Finset.Subset.refl _)⟩)
          (fun o => match o with
            | none => mP.mpr
                ((hH₀_c.comp ((cF.comp cV).prodMk
                  ((cV.comp (cN.comp cV)).subtype_mk
                    (fun sx : Sset none => sx.2)))).congr fun sx => by
                      have hx2 : sx.1.2.1 ∈ MR adj m := sx.2
                      change H₀ (sx.1.1, ⟨sx.1.2.1, hx2⟩) = H sx.1
                      dsimp only [H]; rw [dif_pos hx2])
            | some C => mP.mpr
                (((hHC_c C).comp ((cF.comp cV).prodMk
                  ((cV.comp (cN.comp cV)).subtype_mk _))).congr
                  fun sx => (hH_onC C sx.1.1 sx.1.2 sx.2).symm))
      refine ⟨H, hH_c, fun x => ?_, fun x => ?_, fun s x v₁ hv₁ => ?_⟩
      · by_cases hx : x.1 ∈ MR adj m
        · dsimp only [H]; rw [dif_pos hx, hH₀_0]
        · dsimp only [H]; rw [dif_neg hx, hHC_0]
      · by_cases hx : x.1 ∈ MR adj m
        · dsimp only [H]; rw [dif_pos hx, hH₀_1]
        · dsimp only [H]; rw [dif_neg hx, hHC_1]
      · by_cases hx : x.1 ∈ MR adj m
        · dsimp only [H]; rw [dif_pos hx]; exact hH₀_w s ⟨x.1, hx⟩ v₁ hv₁
        · have hcard : (LH x.1).card = m + 1 := by
            have : (LH x.1).card ≤ m + 1 := x.2
            have : ¬ (LH x.1).card ≤ m := hx; omega
          let C : Chains := ⟨LH x.1, M6 x.1, hcard⟩
          rw [hH_onC C s x (LS.mpr (Finset.Subset.refl _))]
          exact hHC_w C s _ v₁ hv₁
  obtain ⟨H, hH_c, hH0, hH1, hHw⟩ := hstep (k + 1) le_rfl
  exact ⟨fun sx => H (sx.1, ⟨sx.2, hdim (LH sx.2) (M6 sx.2)⟩),
    hH_c.comp (cF.prodMk (cN.subtype_mk _)),
    fun lam => hH0 _, fun lam => hH1 _, fun s lam v₁ hv₁ => hHw s _ v₁ hv₁⟩
end SdInduction
def JD {n : ℕ} {S : Type*} (σ : Finset (Fin n × S)) : Prop :=
  σ.Nonempty ∧ ∀ (i : Fin n) (w₁ w₂ : S), (i, w₁) ∈ σ → (i, w₂) ∈ σ → w₁ = w₂
abbrev LQ (n : ℕ) (S : Type*) [DecidableEq S] : Type _ :=
  {σ : Finset (Fin n × S) // JD σ}
noncomputable instance (n : ℕ) (S : Type*) [Fintype S] [DecidableEq S] : Fintype (LQ n S) := by
  classical exact Subtype.fintype _
instance (n : ℕ) (S : Type*) [DecidableEq S] : DecidableEq (LQ n S) :=
  Subtype.instDecidableEq
theorem LQ.card_le {n : ℕ} {S : Type*} [DecidableEq S] (σ : LQ n S) :
    σ.1.card ≤ n := by
  have hinj : Set.InjOn Prod.fst (σ.1 : Set (Fin n × S)) := fun p₁ hp₁ p₂ hp₂ he => by
    rcases p₁ with ⟨i₁, w₁⟩; rcases p₂ with ⟨i₂, w₂⟩
    dsimp at he; subst he
    exact Prod.ext rfl (σ.2.2 i₁ w₁ w₂ hp₁ hp₂)
  calc σ.1.card = (σ.1.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (fU : Finset (Fin n)).card := k6_ (Finset.subset_univ _)
    _ = n := Fintype.card_fin n
abbrev L06 (n : ℕ) (S : Type*) [Fintype S] [DecidableEq S] : Type _ :=
  Z3 (LQ n S) (fun σ τ => σ.1 ⊆ τ.1)
theorem P6 {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (C : Finset (LQ n S)) (hC : QR (fun σ τ : LQ n S => σ.1 ⊆ τ.1) C) :
    C.card ≤ n := by
  have hinj : Set.InjOn (fun σ : LQ n S => σ.1.card - 1) (C : Set (LQ n S)) := by
    intro σ hσ τ hτ heq
    have h1 : 1 ≤ σ.1.card := Finset.card_pos.mpr σ.2.1
    have h2 : 1 ≤ τ.1.card := Finset.card_pos.mpr τ.2.1
    have heq' : σ.1.card - 1 = τ.1.card - 1 := heq
    have hc : σ.1.card = τ.1.card := by omega
    apply sE
    rcases hC.2 σ hσ τ hτ with h | h
    · exact Finset.eq_of_subset_of_card_le h hc.ge
    · exact (Finset.eq_of_subset_of_card_le h hc.le).symm
  have hmap : (C.image fun σ : LQ n S => σ.1.card - 1) ⊆ Finset.range n := by
    intro k hk; rcases Finset.mem_image.mp hk with ⟨σ, _, rfl⟩
    have h1 : 1 ≤ σ.1.card := Finset.card_pos.mpr σ.2.1
    have h2 : σ.1.card ≤ n := LQ.card_le σ
    exact Finset.mem_range.mpr (by omega)
  calc C.card = (C.image fun σ : LQ n S => σ.1.card - 1).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range n).card := k6_ hmap
    _ = n := Finset.card_range n
def PY (n : ℕ) (S : Type*) [Fintype S] [DecidableEq S] :
    L06 n S ≃ₜ Mc n S where
  toFun lam := ⟨fun p => ∑ σ : LQ n S,
      lam.1 σ * (if p ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0), by
    refine ⟨fun p => fN fun σ _ => g0_ (lam.2.1 σ)
      (by split_ifs; exacts [inv_nonneg.mpr (Nat.cast_nonneg _), le_rfl]), ?_, fun i w₁ w₂ hne => ?_⟩
    · rw [Finset.sum_comm]
      calc ∑ σ : LQ n S, ∑ p : Fin n × S,
            lam.1 σ * (if p ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0)
          = ∑ σ : LQ n S, lam.1 σ := fS rfl fun σ _ => by
            rw [← Finset.mul_sum]
            have hc : (0 : ℝ) < σ.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr σ.2.1)
            have hs : (∑ p : Fin n × S, if p ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0) = 1 := by
              simp [Finset.sum_ite_mem, mul_inv_cancel₀ hc.ne']
            rw [hs, mul_one]
        _ = 1 := lam.2.2.1
    · by_contra hboth; push Not at hboth
      have hex : ∀ w, (∑ σ : LQ n S,
          lam.1 σ * (if (i, w) ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0)) ≠ 0 →
          ∃ σ : LQ n S, 0 < lam.1 σ ∧ (i, w) ∈ σ.1 := fun w hnz => by
        obtain ⟨σ, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        by_cases hm : (i, w) ∈ σ.1
        · refine ⟨σ, e9_ (lam.2.1 σ) fun h0 => h ?_, hm⟩
          simp [← h0]
        · simp [hm] at h
      obtain ⟨σ₁, hl₁, hm₁⟩ := hex w₁ hboth.1
      obtain ⟨σ₂, hl₂, hm₂⟩ := hex w₂ hboth.2
      rcases lam.2.2.2 σ₁ σ₂ hl₁ hl₂ with hsub | hsub
      · exact hne (σ₂.2.2 i w₁ w₂ (hsub hm₁) hm₂)
      · exact hne (σ₁.2.2 i w₁ w₂ hm₁ (hsub hm₂))⟩
  invFun z := ⟨fun σ => (σ.1.card : ℝ) * Lc z.1 σ.1, by
    have hz1 : ∀ p, z.1 p ≤ 1 := fun p =>
      (fC (fun q _ => z.2.1 q) (fM p)).trans_eq z.2.2.1
    obtain ⟨hnn, hch, _, hsum_p⟩ := ZF z.2.1 hz1
    have hjs_of_pos : ∀ P : Finset (Fin n × S), P.Nonempty → 0 < Lc z.1 P →
        JD P := fun P hne hpos => by
      refine ⟨hne, fun i w₁ w₂ h1 h2 => ?_⟩
      have he : Lc z.1 P = P.fold min 1 z.1 - (fU \ P).fold max 0 z.1 := (max_choice 0 _).resolve_left hpos.ne'
      have h0l : 0 < P.fold min 1 z.1 := by linarith [LN (fU \ P) z.1]
      have hp1 : 0 < z.1 (i, w₁) := h0l.trans_le (LT P z.1 h1)
      have hp2 : 0 < z.1 (i, w₂) := h0l.trans_le (LT P z.1 h2)
      by_contra hne'; exact (z.2.2.2 i w₁ w₂ hne').elim hp1.ne' hp2.ne'
    have hsum_eq : ∑ σ : LQ n S, (σ.1.card : ℝ) * Lc z.1 σ.1 =
        ∑ P : Finset (Fin n × S), (P.card : ℝ) * Lc z.1 P := by
      rw [← Finset.sum_image (f := fun P : Finset (Fin n × S) => (P.card : ℝ) * Lc z.1 P)
        (g := Subtype.val) (fun _ _ _ _ h => sE h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun P _ hni => ?_
      rcases P.eq_empty_or_nonempty with rfl | hne
      · simp
      · by_cases hpos : 0 < Lc z.1 P
        · exact False.elim (hni (Finset.mem_image.mpr
            ⟨⟨P, hjs_of_pos P hne hpos⟩, fM _, rfl⟩))
        · rw [le_antisymm (not_lt.mp hpos) (hnn P), mul_zero]
    refine ⟨fun σ => g0_ (Nat.cast_nonneg _) (hnn σ.1), ?_, fun σ τ hσ hτ => ?_⟩
    · rw [hsum_eq]
      have hcard_rw : ∀ P : Finset (Fin n × S),
          (P.card : ℝ) * Lc z.1 P =
            ∑ p : Fin n × S, if p ∈ P then Lc z.1 P else 0 :=
        fun P => by simp [Finset.sum_ite_mem]
      simp_rw [hcard_rw]; rw [Finset.sum_comm]
      calc ∑ p : Fin n × S, ∑ P : Finset (Fin n × S), (if p ∈ P then Lc z.1 P else 0)
          = ∑ p : Fin n × S, z.1 p := fS rfl fun p _ => by
            rw [← Finset.sum_filter]; exact hsum_p p
        _ = 1 := z.2.2.1
    · have hcσ : (0 : ℝ) < σ.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr σ.2.1)
      have hcτ : (0 : ℝ) < τ.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr τ.2.1)
      exact hch σ.1 τ.1 (pos_of_mul_pos_right hσ hcσ.le) (pos_of_mul_pos_right hτ hcτ.le)⟩
  left_inv lam := sE (funext fun τ => by
    let z : Fin n × S → ℝ := fun p => ∑ σ : LQ n S,
      lam.1 σ * (if p ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0)
    have hhi : ∀ p ∈ τ.1, ∑ σ ∈ fU.filter (fun σ : LQ n S => τ.1 ⊆ σ.1),
        lam.1 σ * (σ.1.card : ℝ)⁻¹ ≤ z p := fun p hp => by
      dsimp only [z]; rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun σ _ => ?_
      by_cases hsub : τ.1 ⊆ σ.1
      · rw [if_pos hsub, if_pos (hsub hp)]
      · rw [if_neg hsub]; exact g0_ (lam.2.1 σ) (by split_ifs; exacts [inv_nonneg.mpr (Nat.cast_nonneg _), le_rfl])
    let S_ge : ℝ := ∑ σ ∈ fU.filter (fun σ : LQ n S => τ.1 ⊆ σ.1),
      lam.1 σ * (σ.1.card : ℝ)⁻¹
    let S_gt : ℝ := ∑ σ ∈ fU.filter (fun σ : LQ n S => τ.1 ⊂ σ.1),
      lam.1 σ * (σ.1.card : ℝ)⁻¹
    have hdiff : S_ge - S_gt = lam.1 τ * (τ.1.card : ℝ)⁻¹ := by
      have hsplit : fU.filter (fun σ : LQ n S => τ.1 ⊆ σ.1) =
          insert τ (fU.filter (fun σ : LQ n S => τ.1 ⊂ σ.1)) := by
        ext σ; simp only [fF, fM, true_and, Finset.mem_insert,
          ssubset_iff_subset_ne]
        exact ⟨fun h => (eq_or_ne σ τ).imp id fun hne => ⟨h, fun he => hne (sE he.symm)⟩,
          fun h => h.elim (fun he => he ▸ Finset.Subset.refl _) And.left⟩
      have hnot : τ ∉ fU.filter (fun σ : LQ n S => τ.1 ⊂ σ.1) :=
        fun h => lt_irrefl τ.1 (fF.mp h).2
      dsimp only [S_ge, S_gt]; rw [hsplit, Finset.sum_insert hnot]; ring
    have hcτ : (0 : ℝ) < τ.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr τ.2.1)
    change (τ.1.card : ℝ) * Lc z τ.1 = lam.1 τ
    have hp₀_sub : ∃ p₀ ∈ τ.1, ∀ σ ∈ (LH lam).filter (fun σ => σ.1 ⊂ τ.1), p₀ ∉ σ.1 := by
      let subs := (LH lam).filter fun σ : LQ n S => σ.1 ⊂ τ.1
      rcases subs.eq_empty_or_nonempty with hem | hne
      · obtain ⟨p₀, hp₀⟩ := τ.2.1
        exact ⟨p₀, hp₀, fun σ hσ => False.elim (Finset.notMem_empty σ (hem ▸ hσ))⟩
      · obtain ⟨_, ⟨σM, hσM, hmax⟩⟩ := Qc
          (adj := fun a b : LQ n S => a.1 ⊆ b.1)
          (fun _ => Finset.Subset.refl _) (fun h1 h2 => h1.trans h2)
          ⟨hne, fun u hu v hv => (M6 lam).2 u (fF.mp hu).1
            v (fF.mp hv).1⟩
        obtain ⟨p₀, hp₀, hnot⟩ := Finset.exists_of_ssubset (fF.mp hσM).2
        exact ⟨p₀, hp₀, fun σ hσ hpσ => hnot (hmax σ hσ hpσ)⟩
    obtain ⟨p₀, hp₀, hp₀_out⟩ := hp₀_sub
    by_cases hl : 0 < lam.1 τ
    · have hmin_eq : τ.1.fold min 1 z = S_ge := by
        have hS1 : S_ge ≤ 1 := by
          dsimp only [S_ge]; rw [Finset.sum_filter]
          refine (Finset.sum_le_sum fun σ _ => ?_).trans_eq lam.2.2.1
          split_ifs
          · exact mul_le_of_le_one_right (lam.2.1 σ)
              (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Finset.card_pos.mpr σ.2.1)))
          · exact lam.2.1 σ
        have hzp₀ : z p₀ = S_ge := by
          dsimp only [z, S_ge]; rw [Finset.sum_filter]
          refine fS rfl fun σ _ => ?_
          by_cases hls : 0 < lam.1 σ
          · by_cases hsub : τ.1 ⊆ σ.1
            · rw [if_pos hsub, if_pos (hsub hp₀)]
            · have hss : σ.1 ⊂ τ.1 := e9_
                ((lam.2.2.2 σ τ hls hl).resolve_right hsub) (fun he => hsub he.symm.subset)
              have hnp : p₀ ∉ σ.1 := hp₀_out σ (fF.mpr
                ⟨fF.mpr ⟨fM σ, hls⟩, hss⟩)
              rw [if_neg hsub, if_neg hnp, mul_zero]
          · rw [le_antisymm (not_lt.mp hls) (lam.2.1 σ)]; split_ifs <;> simp
        exact le_antisymm ((LT τ.1 z hp₀).trans_eq hzp₀)
          (ZH τ.1 z hS1 hhi)
      have hmax_eq : (fU \ τ.1).fold max 0 z = S_gt := by
        refine le_antisymm ?_ ?_
        · refine (Finset.fold_max_le (c := _)).mpr ⟨fN fun σ _ =>
            g0_ (lam.2.1 σ) (by positivity), fun p hp => ?_⟩
          have hnp : p ∉ τ.1 := (Finset.mem_sdiff.mp hp).2
          dsimp only [z, S_gt]; rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun σ _ => ?_
          by_cases hls : 0 < lam.1 σ
          · by_cases hpσ : p ∈ σ.1
            · have hss : τ.1 ⊂ σ.1 := e9_
                ((lam.2.2.2 τ σ hl hls).resolve_right fun h => hnp (h hpσ))
                (fun he => hnp (he ▸ hpσ))
              rw [if_pos hpσ, if_pos hss]
            · rw [if_neg hpσ, mul_zero]
              by_cases hss : τ.1 ⊂ σ.1
              · rw [if_pos hss]; exact g0_ (lam.2.1 σ) (by positivity)
              · rw [if_neg hss]
          · simp [le_antisymm (not_lt.mp hls) (lam.2.1 σ)]
        · let sups := (LH lam).filter fun σ => τ.1 ⊂ σ.1
          rcases sups.eq_empty_or_nonempty with hem | hne
          · have h0 : S_gt = 0 := a6_ fun σ hσ => by
              have h0l : lam.1 σ = 0 := le_antisymm (not_lt.mp fun hls => by
                have : σ ∈ sups := fF.mpr
                  ⟨fF.mpr ⟨fM σ, hls⟩, (fF.mp hσ).2⟩
                simp [hem] at this) (lam.2.1 σ)
              simp [h0l]
            rw [h0]; exact LN _ z
          · obtain ⟨⟨σm, hσm, hmin⟩, _⟩ := Qc
              (adj := fun a b : LQ n S => a.1 ⊆ b.1)
              (fun _ => Finset.Subset.refl _) (fun h1 h2 => h1.trans h2)
              ⟨hne, fun u hu v hv => (M6 lam).2 u (fF.mp hu).1
                v (fF.mp hv).1⟩
            obtain ⟨q, hqσ, hqτ⟩ := Finset.exists_of_ssubset (fF.mp hσm).2
            have hzq : S_gt ≤ z q := by
              dsimp only [S_gt, z]; rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun σ _ => ?_
              by_cases hls : 0 < lam.1 σ
              · by_cases hss : τ.1 ⊂ σ.1
                · have hq' : q ∈ σ.1 := hmin σ (fF.mpr
                    ⟨fF.mpr ⟨fM σ, hls⟩, hss⟩) hqσ
                  rw [if_pos hss, if_pos hq']
                · rw [if_neg hss]; exact g0_ (lam.2.1 σ) (by split_ifs; exacts [inv_nonneg.mpr (Nat.cast_nonneg _), le_rfl])
              · rw [le_antisymm (not_lt.mp hls) (lam.2.1 σ)]; split_ifs <;> simp
            exact hzq.trans (LK _ z (Finset.mem_sdiff.mpr ⟨fM q, hqτ⟩))
      dsimp only [Lc]; rw [hmin_eq, hmax_eq, hdiff,
        e6_ (g0_ hl.le (by positivity)),
        ← mul_assoc, mul_comm (τ.1.card : ℝ) (lam.1 τ), mul_assoc,
        mul_inv_cancel₀ hcτ.ne', mul_one]
    · have hl0 : lam.1 τ = 0 := le_antisymm (not_lt.mp hl) (lam.2.1 τ)
      rw [hl0]
      suffices hle : τ.1.fold min 1 z ≤ (fU \ τ.1).fold max 0 z by
        dsimp only [Lc]; rw [e5_ (by linarith), mul_zero]
      let sups := (LH lam).filter fun σ => ¬ σ.1 ⊆ τ.1
      have hzp₀_le : z p₀ ≤ ∑ σ ∈ sups, lam.1 σ * (σ.1.card : ℝ)⁻¹ := by
        have hsum_s : ∑ σ ∈ sups, lam.1 σ * (σ.1.card : ℝ)⁻¹ =
            ∑ σ : LQ n S, if ¬ σ.1 ⊆ τ.1 then lam.1 σ * (σ.1.card : ℝ)⁻¹ else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_subset (fun σ hσ => fF.mpr
            ⟨fM σ, (fF.mp hσ).2⟩) fun σ hσ hni => ?_
          have h0 : lam.1 σ = 0 := le_antisymm (not_lt.mp fun hls => hni
            (fF.mpr ⟨fF.mpr ⟨fM σ, hls⟩,
              (fF.mp hσ).2⟩)) (lam.2.1 σ)
          simp [h0]
        rw [hsum_s]; refine Finset.sum_le_sum fun σ _ => ?_
        by_cases hls : 0 < lam.1 σ
        · by_cases hsub : σ.1 ⊆ τ.1
          · have hne : σ.1 ≠ τ.1 := fun he => by
              have : σ = τ := sE he; subst this; linarith
            have hnp : p₀ ∉ σ.1 := hp₀_out σ (fF.mpr
              ⟨fF.mpr ⟨fM σ, hls⟩, e9_ hsub hne⟩)
            simp [if_neg hnp, hsub]
          · rw [if_pos hsub]; split_ifs
            · exact le_rfl
            · rw [mul_zero]; exact g0_ hls.le (by positivity)
        · simp [le_antisymm (not_lt.mp hls) (lam.2.1 σ)]
      refine (LT τ.1 z hp₀).trans (hzp₀_le.trans ?_)
      rcases sups.eq_empty_or_nonempty with hem | hne
      · rw [hem, Finset.sum_empty]; exact LN _ z
      · obtain ⟨⟨σm, hσm, hmin⟩, _⟩ := Qc
          (adj := fun a b : LQ n S => a.1 ⊆ b.1)
          (fun _ => Finset.Subset.refl _) (fun h1 h2 => h1.trans h2)
          ⟨hne, fun u hu v hv => (M6 lam).2 u (fF.mp hu).1
            v (fF.mp hv).1⟩
        obtain ⟨q, hqσ, hqτ⟩ := Finset.not_subset.mp (fF.mp hσm).2
        have hle_zq : ∑ σ ∈ sups, lam.1 σ * (σ.1.card : ℝ)⁻¹ ≤ z q :=
          calc ∑ σ ∈ sups, lam.1 σ * (σ.1.card : ℝ)⁻¹
              = ∑ σ ∈ sups, lam.1 σ * (if q ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0) :=
                fS rfl fun σ hσ => by rw [if_pos (hmin σ hσ hqσ)]
            _ ≤ z q := Finset.sum_le_univ_sum_of_nonneg fun σ =>
                g0_ (lam.2.1 σ) (by split_ifs; exacts [inv_nonneg.mpr (Nat.cast_nonneg _), le_rfl])
        exact hle_zq.trans (LK _ z (Finset.mem_sdiff.mpr ⟨fM q, hqτ⟩)))
  right_inv z := sE (funext fun p => by
    have hz1 : ∀ q, z.1 q ≤ 1 := fun q =>
      (fC (fun q' _ => z.2.1 q') (fM q)).trans_eq z.2.2.1
    obtain ⟨hnn, _, _, hsum_p⟩ := ZF z.2.1 hz1
    have hjs_of_pos : ∀ P : Finset (Fin n × S), P.Nonempty → 0 < Lc z.1 P →
        JD P := fun P hne hpos => by
      refine ⟨hne, fun i w₁ w₂ h1 h2 => ?_⟩
      have he : Lc z.1 P = P.fold min 1 z.1 - (fU \ P).fold max 0 z.1 := (max_choice 0 _).resolve_left hpos.ne'
      have h0l : 0 < P.fold min 1 z.1 := by linarith [LN (fU \ P) z.1]
      have hp1 : 0 < z.1 (i, w₁) := h0l.trans_le (LT P z.1 h1)
      have hp2 : 0 < z.1 (i, w₂) := h0l.trans_le (LT P z.1 h2)
      by_contra hne'; exact (z.2.2.2 i w₁ w₂ hne').elim hp1.ne' hp2.ne'
    change ∑ σ : LQ n S,
        ((σ.1.card : ℝ) * Lc z.1 σ.1) * (if p ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0) = z.1 p
    have hsimp : ∀ σ : LQ n S,
        ((σ.1.card : ℝ) * Lc z.1 σ.1) * (if p ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0) =
          if p ∈ σ.1 then Lc z.1 σ.1 else 0 := fun σ => by
      have hc : (σ.1.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr σ.2.1)).ne'
      split_ifs
      · rw [mul_comm (σ.1.card : ℝ), mul_assoc, mul_inv_cancel₀ hc, mul_one]
      · rw [mul_zero]
    simp_rw [hsimp]
    rw [← Finset.sum_image
      (f := fun P : Finset (Fin n × S) => if p ∈ P then Lc z.1 P else 0)
      (g := Subtype.val) (fun _ _ _ _ h => sE h)]
    calc ∑ P ∈ fU.image (Subtype.val : LQ n S → Finset (Fin n × S)),
          (if p ∈ P then Lc z.1 P else 0)
        = ∑ P : Finset (Fin n × S), (if p ∈ P then Lc z.1 P else 0) :=
          Finset.sum_subset (Finset.subset_univ _) fun P _ hni => by
            by_cases hpP : p ∈ P
            · by_cases hpos : 0 < Lc z.1 P
              · exact False.elim (hni (Finset.mem_image.mpr
                  ⟨⟨P, hjs_of_pos P ⟨p, hpP⟩ hpos⟩, fM _, rfl⟩))
              · simp [le_antisymm (not_lt.mp hpos) (hnn P)]
            · simp [hpP]
      _ = z.1 p := by rw [← Finset.sum_filter]; exact hsum_p p)
  continuous_toFun := (cP fun p => continuous_finsetSum _ fun σ _ =>
    ((cA σ).comp cV).mul cC).subtype_mk _
  continuous_invFun := (cP fun σ : LQ n S => cC.mul
    ((ZY σ.1).comp cV)).subtype_mk _
abbrev ZW (N : ℕ) : Type := Fin (2 * N + 1) ⊕ Fin (2 * N)
def Jx {N : ℕ} : ZW N → ZW N → Prop
  | Sum.inl a, Sum.inl b => a = b
  | Sum.inr a, Sum.inr b => a = b
  | Sum.inl a, Sum.inr b => a.1 = b.1 ∨ a.1 = b.1 + 1
  | Sum.inr _, Sum.inl _ => False
theorem Pr {N : ℕ} (s : ZW N) : Jx s s := by cases s <;> rfl
theorem Pg {N : ℕ} {a b c : ZW N} (h1 : Jx a b) (h2 : Jx b c) :
    Jx a c := by
  cases a <;> cases b <;> cases c <;> simp_all [Jx]
def Me (d N : ℕ) : Type :=
  {F : Fin d → ZW N // ∃ r : Fin d, F r = Sum.inl 0 ∨ F r = Sum.inl ⟨2 * N, by omega⟩}
noncomputable instance (d N : ℕ) : Fintype (Me d N) := by
  classical exact Subtype.fintype _
instance (d N : ℕ) : DecidableEq (Me d N) :=
  Subtype.instDecidableEq
def JA {d N : ℕ} (F₁ F₂ : Me d N) : Prop :=
  ∀ r : Fin d, Jx (F₁.1 r) (F₂.1 r)
def Lf {d N : ℕ} (F : Me d N) : Finset (Fin d) :=
  fU.filter fun r : Fin d => (F.1 r).isRight
theorem L05 {d N : ℕ} (F : Me d N) : (Lf F).card < d := by
  obtain ⟨r, hr⟩ := F.2
  have hsub : Lf F ⊂ fU := e9_ (Finset.subset_univ _) fun he => by
    have : r ∈ Lf F := he.symm ▸ fM r
    rcases hr with h | h <;> simp [Lf, h] at this
  simpa using Finset.card_lt_card hsub
theorem P7 {d N : ℕ} (C : Finset (Me d N))
    (hC : QR (@JA d N) C) : C.card ≤ d := by
  have hle_eq : ∀ {A B : Me d N}, JA A B →
      (Lf A).card = (Lf B).card → A = B := by
    intro A B hab hd
    have hsub : Lf A ⊆ Lf B := fun r hr => by
      have hA := (fF.mp hr).2; have hr' := hab r
      cases hAr : A.1 r <;> cases hBr : B.1 r <;> simp_all [Jx, Lf]
    have hfeq := Finset.eq_of_subset_of_card_le hsub hd.ge
    apply sE; funext r
    have hr' := hab r
    have hiff : r ∈ Lf A ↔ r ∈ Lf B := by rw [hfeq]
    simp only [Lf, fF, fM, true_and] at hiff
    cases hAr : A.1 r <;> cases hBr : B.1 r <;> simp_all [Jx]
  have hinj : Set.InjOn (fun F : Me d N => (Lf F).card) (C : Set (Me d N)) :=
    fun F₁ h₁ F₂ h₂ heq => (hC.2 F₁ h₁ F₂ h₂).elim
      (fun h => hle_eq h heq) (fun h => (hle_eq h heq.symm).symm)
  calc C.card = (C.image fun F : Me d N => (Lf F).card).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range d).card := k6_ fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨F, _, rfl⟩
        exact Finset.mem_range.mpr (L05 F)
    _ = d := Finset.card_range d
def Ml {N : ℕ} : ZW N → ℝ
  | Sum.inl m => -1 + (m.1 : ℝ) / (N : ℝ)
  | Sum.inr k => -1 + ((k.1 : ℝ) + 1 / 2) / (N : ℝ)
def QK {N : ℕ} (s : ZW N) (x : ℝ) : Prop :=
  match s with
  | Sum.inl m => x = -1 + (m.1 : ℝ) / (N : ℝ)
  | Sum.inr k => -1 + (k.1 : ℝ) / (N : ℝ) ≤ x ∧ x ≤ -1 + ((k.1 : ℝ) + 1) / (N : ℝ)
def JN {d N : ℕ} (F : Me d N) : Set (L5 d) :=
  {x | ∀ r : Fin d, QK (F.1 r) (x.1 r)}
theorem Ph {d N : ℕ} (hN : 1 ≤ N) {F₁ F₂ : Me d N} (h : JA F₁ F₂) :
    JN F₁ ⊆ JN F₂ := fun x hx r => by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hr := h r; have hxr := hx r
  cases h1 : F₁.1 r with
  | inl a =>
    rw [h1] at hr hxr
    cases h2 : F₂.1 r with
    | inl b => rw [h2] at hr; subst hr; exact hxr
    | inr b =>
      rw [h2] at hr; dsimp only [QK] at hxr ⊢; rw [hxr]
      rcases hr with he | he
      · rw [he]; exact ⟨le_rfl, by gcongr; linarith⟩
      · have hac : (a.1 : ℝ) = (b.1 : ℝ) + 1 := by exact_mod_cast he
        rw [hac]; exact ⟨by gcongr; linarith, le_rfl⟩
  | inr a =>
    rw [h1] at hr hxr
    cases h2 : F₂.1 r with
    | inl b => rw [h2] at hr; exact hr.elim
    | inr b => rw [h2] at hr; subst hr; exact hxr
theorem JM {d N : ℕ} (hN : 1 ≤ N) (F : Me d N) :
    ∃ x : L5 d, x.1 = (fun r => Ml (F.1 r)) ∧ x ∈ JN F := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hle1 : ∀ r, |Ml (F.1 r)| ≤ 1 := fun r => by
    cases h : F.1 r with
    | inl m =>
      have hm : (m.1 : ℝ) ≤ 2 * N := by exact_mod_cast Nat.le_of_lt_succ m.2
      dsimp only [Ml]; rw [abs_le]
      exact ⟨by linarith [g1_ (Nat.cast_nonneg m.1) hNr.le],
        by have := (div_le_iff₀ hNr).mpr hm; linarith⟩
    | inr k =>
      have hk : (k.1 : ℝ) + 1 ≤ 2 * N := by exact_mod_cast k.2
      dsimp only [Ml]; rw [abs_le]
      exact ⟨by linarith [g1_ (show (0 : ℝ) ≤ (k.1 : ℝ) + 1 / 2 by positivity) hNr.le],
        by have := (div_le_iff₀ hNr).mpr (show (k.1 : ℝ) + 1 / 2 ≤ 2 * N by linarith); linarith⟩
  have hsp : (fun r => Ml (F.1 r)) ∈ cS (0 : Fin d → ℝ) 1 := by
    rw [mS, dZ]
    refine le_antisymm ((mI e0_).mpr fun r => by
      simpa [a0_] using hle1 r) ?_
    obtain ⟨r, hr | hr⟩ := F.2
    · have h1 : ‖Ml (F.1 r)‖ = 1 := by rw [hr]; simp [Ml]
      exact h1.symm.trans_le (g7_ (fun i => Ml (F.1 i)) r)
    · have h1 : ‖Ml (F.1 r)‖ = 1 := by
        rw [hr]; dsimp only [Ml]; push_cast
        rw [mul_div_cancel_right₀ 2 hNr.ne']; norm_num
      exact h1.symm.trans_le (g7_ (fun i => Ml (F.1 i)) r)
  refine ⟨⟨_, hsp⟩, rfl, fun r => ?_⟩
  change QK (F.1 r) (Ml (F.1 r))
  cases h : F.1 r with
  | inl _ => simp [QK, Ml]
  | inr k =>
    dsimp only [QK, Ml]
    exact ⟨by gcongr; linarith,
      by gcongr; linarith⟩
theorem PU {d N : ℕ} (hN : 1 ≤ N) (F : Me d N) {x y : L5 d}
    (hx : x ∈ JN F) (hy : y ∈ JN F) : dist x y ≤ 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  change ‖x.1 - y.1‖ ≤ 1 / (N : ℝ)
  rw [mI (by positivity)]
  intro r; rw [Pi.sub_apply, a0_]
  have hxr := hx r; have hyr := hy r
  cases h : F.1 r with
  | inl _ => rw [h] at hxr hyr; dsimp [QK] at hxr hyr; rw [hxr, hyr, sub_self, abs_zero]; positivity
  | inr k =>
    rw [h] at hxr hyr; dsimp [QK] at hxr hyr
    have hd : (-1 + ((k.1 : ℝ) + 1) / N) - (-1 + (k.1 : ℝ) / N) = 1 / N := by ring
    exact abs_le.mpr ⟨by linarith, by linarith⟩
abbrev Pp (d N : ℕ) : Type := Z3 (Me d N) (@JA d N)
theorem Jp {d N : ℕ} (hN : 1 ≤ N) (lam : Pp d N) (F₁ : Me d N)
    (h : ∀ F ∈ LH lam, JA F F₁) (r : Fin d) :
    QK (F₁.1 r) (∑ F : Me d N, lam.1 F * Ml (F.1 r)) := by
  have hterm : ∀ F ∈ LH lam, QK (F₁.1 r) (Ml (F.1 r)) := fun F hF => by
    obtain ⟨xF, hxFeq, hxFm⟩ := JM hN F
    have := Ph hN (h F hF) hxFm r; rwa [hxFeq] at this
  have hsum : ∑ F : Me d N, lam.1 F * Ml (F.1 r) =
      ∑ F ∈ LH lam, lam.1 F * Ml (F.1 r) :=
    (Finset.sum_subset (Finset.subset_univ _) fun F _ hni => by
      have : lam.1 F = 0 := le_antisymm (not_lt.mp fun hp =>
        hni (fF.mpr ⟨fM F, hp⟩)) (lam.2.1 F)
      simp [this]).symm
  have hlam1 : ∑ F ∈ LH lam, lam.1 F = 1 :=
    (Finset.sum_subset (Finset.subset_univ (LH lam)) fun F _ hni =>
      le_antisymm (not_lt.mp fun hp =>
        hni (fF.mpr ⟨fM F, hp⟩)) (lam.2.1 F)).trans lam.2.2.1
  rw [hsum]
  cases hF1r : F₁.1 r with
  | inl m =>
    dsimp only [QK]
    calc ∑ F ∈ LH lam, lam.1 F * Ml (F.1 r)
        = ∑ F ∈ LH lam, lam.1 F * (-1 + (m.1 : ℝ) / N) :=
          fS rfl fun F hF => by
            have := hterm F hF; rw [hF1r] at this; dsimp [QK] at this; rw [this]
      _ = -1 + (m.1 : ℝ) / N := by rw [← Finset.sum_mul, hlam1, one_mul]
  | inr k =>
    dsimp only [QK]
    exact ⟨by calc -1 + (k.1 : ℝ) / N = ∑ F ∈ LH lam, lam.1 F * (-1 + (k.1 : ℝ) / N) := by
                    rw [← Finset.sum_mul, hlam1, one_mul]
                _ ≤ _ := Finset.sum_le_sum fun F hF => by
                    have := hterm F hF; rw [hF1r] at this
                    exact mul_le_mul_of_nonneg_left this.1 (lam.2.1 F),
      by calc _ ≤ ∑ F ∈ LH lam, lam.1 F * (-1 + ((k.1 : ℝ) + 1) / N) :=
                Finset.sum_le_sum fun F hF => by
                  have := hterm F hF; rw [hF1r] at this
                  exact mul_le_mul_of_nonneg_left this.2 (lam.2.1 F)
            _ = -1 + ((k.1 : ℝ) + 1) / N := by rw [← Finset.sum_mul, hlam1, one_mul]⟩
def Pj {d N : ℕ} (hN : 1 ≤ N) (lam : Pp d N) : L5 d :=
  ⟨fun r => ∑ F : Me d N, lam.1 F * Ml (F.1 r), by
    obtain ⟨_, ⟨FM, _, hmax⟩⟩ := Qc (fun F r => Pr (F.1 r))
      (fun h1 h2 r => Pg (h1 r) (h2 r)) (M6 lam)
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hmem := Jp hN lam FM hmax
    rw [mS, dZ]
    refine le_antisymm ((mI e0_).mpr fun r => ?_) ?_
    · rw [a0_, abs_le]; have hr := hmem r
      cases h : FM.1 r with
      | inl m =>
        rw [h] at hr; dsimp [QK] at hr; rw [hr]
        have hm : (m.1 : ℝ) ≤ 2 * N := by exact_mod_cast Nat.le_of_lt_succ m.2
        exact ⟨by linarith [g1_ (Nat.cast_nonneg m.1) hNr.le],
          by have := (div_le_iff₀ hNr).mpr hm; linarith⟩
      | inr k =>
        rw [h] at hr; dsimp [QK] at hr
        have hk : (k.1 : ℝ) + 1 ≤ 2 * N := by exact_mod_cast k.2
        exact ⟨by linarith [g1_ (Nat.cast_nonneg k.1) hNr.le, hr.1],
          by have := (div_le_iff₀ hNr).mpr hk; linarith [hr.2]⟩
    · obtain ⟨r, hr | hr⟩ := FM.2
      · have hv := hmem r; rw [hr] at hv; dsimp [QK] at hv
        have h1 : ‖∑ F : Me d N, lam.1 F * Ml (F.1 r)‖ = 1 := by rw [hv]; norm_num
        exact h1.symm.trans_le (g7_ (fun i => ∑ F : Me d N, lam.1 F * Ml (F.1 i)) r)
      · have hv := hmem r; rw [hr] at hv; dsimp [QK] at hv; push_cast at hv
        rw [mul_div_cancel_right₀ 2 hNr.ne'] at hv
        have h1 : ‖∑ F : Me d N, lam.1 F * Ml (F.1 r)‖ = 1 := by rw [hv]; norm_num
        exact h1.symm.trans_le (g7_ (fun i => ∑ F : Me d N, lam.1 F * Ml (F.1 i)) r)⟩
theorem P4 {d N : ℕ} (hN : 1 ≤ N) : Continuous (@Pj d N hN) :=
  (cP fun r => continuous_finsetSum _ fun F _ =>
    ((cA F).comp cV).mul cC).subtype_mk _
def J5 (N : ℕ) (u : ℝ) : ℝ :=
  fU.inf' Finset.univ_nonempty fun m : Fin (2 * N + 1) => min 1 (2 * |u - (m.1 : ℝ)|)
theorem PV {N : ℕ} (hN : 1 ≤ N) :
    Continuous (J5 N) ∧
      (∀ u, 0 ≤ J5 N u ∧ J5 N u ≤ 1) ∧
      (∀ m : Fin (2 * N + 1), J5 N (m.1 : ℝ) = 0) ∧
      (∀ k : Fin (2 * N), ∀ u, (k.1 : ℝ) ≤ u → u ≤ (k.1 : ℝ) + 1 →
        J5 N u = 1 - 2 * |u - ((k.1 : ℝ) + 1 / 2)|) := by
  have _ := hN
  refine ⟨Continuous.finset_inf'_apply _ fun _ _ =>
      cC.min (cC.mul ((cI.sub cC).abs)),
    fun _ => ⟨Finset.le_inf' Finset.univ_nonempty _ fun _ _ =>
        le_min e0_ (by positivity),
      (Finset.inf'_le _ (fM 0)).trans (e1_ _ _)⟩,
    fun m => le_antisymm ((Finset.inf'_le _ (fM m)).trans (by simp))
      (Finset.le_inf' Finset.univ_nonempty _ fun _ _ =>
        le_min e0_ (by positivity)),
    fun k u hlo hhi => ?_⟩
  let m₀ : Fin (2 * N + 1) := ⟨k.1, by omega⟩
  let m₁ : Fin (2 * N + 1) := ⟨k.1 + 1, by omega⟩
  have hrhs : 1 - 2 * |u - ((k.1 : ℝ) + 1 / 2)| =
      min (2 * (u - (k.1 : ℝ))) (2 * ((k.1 : ℝ) + 1 - u)) := by
    rcases le_total u ((k.1 : ℝ) + 1 / 2) with h | h
    · rw [abs_of_nonpos (by linarith), e7_ (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), e8_ (by linarith)]; ring
  rw [hrhs]
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun m _ => ?_)
  · rcases le_total u ((k.1 : ℝ) + 1 / 2) with h | h
    · rw [e7_ (by linarith)]
      refine (Finset.inf'_le _ (fM m₀)).trans ?_
      dsimp only [m₀]; rw [abs_of_nonneg (by linarith)]; exact e2_ _ _
    · rw [e8_ (by linarith)]
      refine (Finset.inf'_le _ (fM m₁)).trans ?_
      dsimp only [m₁]; push_cast
      rw [abs_of_nonpos (by linarith), show 2 * -(u - ((k.1 : ℝ) + 1)) = 2 * ((k.1 : ℝ) + 1 - u) by ring]
      exact e2_ _ _
  · refine le_min (by
      rcases le_total u ((k.1 : ℝ) + 1 / 2) with h | h
      · exact (e1_ _ _).trans (by linarith)
      · exact (e2_ _ _).trans (by linarith)) ?_
    by_cases hle : m.1 ≤ k.1
    · have hm : (m.1 : ℝ) ≤ k.1 := Nat.cast_le.mpr hle
      rw [abs_of_nonneg (by linarith)]; exact (e1_ _ _).trans (by linarith)
    · have hm : (k.1 : ℝ) + 1 ≤ m.1 := by exact_mod_cast (show k.1 + 1 ≤ m.1 by omega)
      rw [abs_of_nonpos (by linarith)]; exact (e2_ _ _).trans (by linarith)
def Q0 {N : ℕ} (s : ZW N) (u : ℝ) : Prop :=
  match s with
  | Sum.inl m => |u - (m.1 : ℝ)| ≤ (1 / 2 : ℝ)
  | Sum.inr k => (k.1 : ℝ) ≤ u ∧ u ≤ (k.1 : ℝ) + 1
theorem Pn {d N : ℕ} (hN : 1 ≤ N) :
    ∃ sec : L5 d → Pp d N,
      Continuous sec ∧ ∀ x : L5 d, Pj hN (sec x) = x := by
  classical
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨htri_c, htri_bd, htri_int, htri_seg⟩ := PV hN
  let uOf : L5 d → Fin d → ℝ := fun x r => (N : ℝ) * (x.1 r + 1)
  have hu_bd : ∀ x r, 0 ≤ uOf x r ∧ uOf x r ≤ 2 * (N : ℝ) := fun x r => by
    have hxr : -1 ≤ x.1 r ∧ x.1 r ≤ 1 := abs_le.mp (by
      simpa [a0_] using (g7_ x.1 r).trans (QC x).le)
    exact ⟨g0_ hNr.le (by linarith), by dsimp [uOf]; nlinarith⟩
  let valOf : L5 d → Fin d → ℝ := fun x r => J5 N (uOf x r)
  let rawW : L5 d → Me d N → ℝ := fun x F =>
    if ∀ r, Q0 (F.1 r) (uOf x r) then Lc (valOf x) (Lf F) else 0
  have hrawW_c : ∀ F, Continuous (fun x => rawW x F) := fun F => by
    let A : Set (L5 d) := {x | ∀ r, Q0 (F.1 r) (uOf x r)}
    have hur : ∀ r, Continuous (fun x : L5 d => uOf x r) := fun r =>
      cC.mul (((cA r).comp cV).add cC)
    have hAc : IsClosed A := by
      have : A = ⋂ r : Fin d, {x : L5 d | Q0 (F.1 r) (uOf x r)} := by ext x; simp [A]
      rw [this]; refine isClosed_iInter fun r => ?_
      cases h : F.1 r with
      | inl m =>
        simp only [Q0, h]
        exact a1_ ((hur r).sub cC).abs cC
      | inr k =>
        simp only [Q0, h]
        exact (a1_ cC (hur r)).inter (a1_ (hur r) cC)
    let B : Set (L5 d) := {x | ∃ r, match F.1 r with
      | Sum.inl m => (1 / 2 : ℝ) ≤ |uOf x r - (m.1 : ℝ)|
      | Sum.inr k => uOf x r ≤ (k.1 : ℝ) ∨ (k.1 : ℝ) + 1 ≤ uOf x r}
    have hBc : IsClosed B := by
      have : B = ⋃ r : Fin d, {x | match F.1 r with
          | Sum.inl m => (1 / 2 : ℝ) ≤ |uOf x r - (m.1 : ℝ)|
          | Sum.inr k => uOf x r ≤ (k.1 : ℝ) ∨ (k.1 : ℝ) + 1 ≤ uOf x r} := by
        ext x; simp [B]
      rw [this]; refine isClosed_iUnion_of_finite fun r => ?_
      cases h : F.1 r with
      | inl m =>
        simp only [h]
        exact a1_ cC ((hur r).sub cC).abs
      | inr k =>
        simp only [h]
        exact (a1_ (hur r) cC).union (a1_ cC (hur r))
    have hcov : ∀ x, x ∈ A ∨ x ∈ B := fun x => by
      by_cases hx : x ∈ A
      · exact Or.inl hx
      · right; simp only [A, d5_, not_forall] at hx
        rcases hx with ⟨r, hr⟩; refine ⟨r, ?_⟩
        cases h : F.1 r with
        | inl _ => rw [h] at hr; dsimp [Q0] at hr; linarith
        | inr k =>
          rw [h] at hr; dsimp [Q0] at hr
          by_cases h1 : (k.1 : ℝ) ≤ uOf x r
          · exact Or.inr (le_of_not_ge fun h2 => hr ⟨h1, h2⟩)
          · exact Or.inl (le_of_not_ge h1)
    have hB0 : ∀ x ∈ B, rawW x F = 0 := fun x hx => by
      by_cases hxA : x ∈ A
      · have hxA' : ∀ r, Q0 (F.1 r) (uOf x r) := hxA
        dsimp only [rawW]; rw [if_pos hxA']
        rcases hx with ⟨r, hr⟩; have hAr := hxA r
        cases h : F.1 r with
        | inl m =>
          rw [h] at hr hAr; dsimp [Q0] at hAr
          have heq : |uOf x r - (m.1 : ℝ)| = 1 / 2 := le_antisymm hAr hr
          have hv1 : valOf x r = 1 := by
            by_cases hge : (m.1 : ℝ) ≤ uOf x r
            · have hu : uOf x r = (m.1 : ℝ) + 1 / 2 := by
                rw [abs_of_nonneg (by linarith)] at heq; linarith
              have hlt : m.1 < 2 * N := by
                have := (hu_bd x r).2; rw [hu] at this
                exact_mod_cast (show (m.1 : ℝ) < 2 * N by linarith)
              have hs := htri_seg ⟨m.1, hlt⟩ (uOf x r) (by linarith) (by linarith)
              change J5 N (uOf x r) = 1; rw [hs, hu]; norm_num
            · have hu : uOf x r = (m.1 : ℝ) - 1 / 2 := by
                rw [abs_of_neg (by linarith)] at heq; linarith
              have hm1 : 1 ≤ m.1 := by
                have := (hu_bd x r).1; rw [hu] at this
                by_contra h0; have hm0 : m.1 = 0 := by omega
                rw [hm0] at this; norm_num at this
              let k : Fin (2 * N) := ⟨m.1 - 1, by omega⟩
              have hk : (k.1 : ℝ) + 1 = m.1 := by
                exact_mod_cast (show k.1 + 1 = m.1 by dsimp [k]; omega)
              have hs := htri_seg k (uOf x r) (by linarith) (by linarith)
              change J5 N (uOf x r) = 1
              rw [hs, hu, show (k.1 : ℝ) + 1 / 2 = (m.1 : ℝ) - 1 / 2 by linarith]; norm_num
          have hnr : r ∉ Lf F := by simp [Lf, h]
          have hlo1 : (1 : ℝ) ≤ (fU \ Lf F).fold max 0 (valOf x) :=
            hv1 ▸ LK _ (valOf x) (Finset.mem_sdiff.mpr ⟨fM r, hnr⟩)
          exact e5_ (by linarith [Q3 (Lf F) (valOf x)])
        | inr k =>
          rw [h] at hr hAr; dsimp [Q0] at hAr
          have hv0 : valOf x r = 0 := by
            rcases hr with hle | hge
            · have hu : uOf x r = (k.1 : ℝ) := le_antisymm hle hAr.1
              simpa [valOf, hu] using htri_int ⟨k.1, by omega⟩
            · have hu : uOf x r = ((k.1 + 1 : ℕ) : ℝ) := by push_cast; linarith [hAr.2]
              simpa [valOf, hu] using htri_int ⟨k.1 + 1, by omega⟩
          have hrP : r ∈ Lf F := by simp [Lf, h]
          have hhi0 : (Lf F).fold min 1 (valOf x) ≤ 0 :=
            (LT _ (valOf x) hrP).trans_eq hv0
          exact e5_ (by linarith [LN (fU \ Lf F) (valOf x)])
      · exact if_neg hxA
    have hsw : Continuous (fun x : L5 d => Lc (valOf x) (Lf F)) :=
      (ZY (Lf F)).comp (cP fun r => htri_c.comp (hur r))
    exact Mb hAc hBc hcov
      (hsw.continuousOn.congr fun x hx => if_pos hx)
      (continuousOn_const.congr fun x hx => hB0 x hx)
  have hslot_pos : ∀ x r, 0 < valOf x r →
      ∃! k : Fin (2 * N), (k.1 : ℝ) ≤ uOf x r ∧ uOf x r ≤ (k.1 : ℝ) + 1 := fun x r hpos => by
    have hbd := hu_bd x r
    let k₀ : ℕ := min (2 * N - 1) (Nat.floor (uOf x r))
    have hlo : (k₀ : ℝ) ≤ uOf x r :=
      (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le hbd.1)
    have hhi : uOf x r ≤ (k₀ : ℝ) + 1 := by
      by_cases h : Nat.floor (uOf x r) ≤ 2 * N - 1
      · rw [show k₀ = Nat.floor (uOf x r) from Nat.min_eq_right h]
        exact (Nat.lt_floor_add_one _).le
      · have : (k₀ : ℝ) + 1 = 2 * N := by exact_mod_cast (show k₀ + 1 = 2 * N by dsimp [k₀]; omega)
        rw [this]; exact hbd.2
    have hstrict : (k₀ : ℝ) < uOf x r ∧ uOf x r < (k₀ : ℝ) + 1 :=
      ⟨e9_ hlo fun he => hpos.ne' (by simpa [valOf, ← he] using (htri_int ⟨k₀, by omega⟩)),
        e9_ hhi fun he => hpos.ne' (by
          have : uOf x r = ((k₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
          simpa [valOf, this] using htri_int ⟨k₀ + 1, by omega⟩)⟩
    refine ⟨⟨k₀, by omega⟩, ⟨hlo, hhi⟩, fun k' hk' => Fin.ext ?_⟩
    have h1n : k'.1 < k₀ + 1 := by
      exact_mod_cast (show (k'.1 : ℝ) < ((k₀ + 1 : ℕ) : ℝ) by
        push_cast; exact hk'.1.trans_lt hstrict.2)
    have h2n : k₀ < k'.1 + 1 := by
      exact_mod_cast (show (k₀ : ℝ) < ((k'.1 + 1 : ℕ) : ℝ) by
        push_cast; exact hstrict.1.trans_le hk'.2)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp h1n) (Nat.lt_succ_iff.mp h2n)
  have hslot_lt1 : ∀ x r, valOf x r < 1 →
      ∃! m : Fin (2 * N + 1), |uOf x r - (m.1 : ℝ)| ≤ (1 / 2 : ℝ) := fun x r hlt => by
    have hbd := hu_bd x r
    let m₀ : ℕ := Nat.floor (uOf x r + 1 / 2)
    have h1f : (m₀ : ℝ) ≤ uOf x r + 1 / 2 := Nat.floor_le (by linarith)
    have h2f : uOf x r + 1 / 2 < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm₀_lt : m₀ < 2 * N + 1 := by
      exact_mod_cast (show (m₀ : ℝ) < (2 * N : ℝ) + 1 by linarith)
    have habs : |uOf x r - (m₀ : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hstrict : |uOf x r - (m₀ : ℝ)| < 1 / 2 := by
      refine e9_ habs fun he => hlt.ne ?_
      by_cases hge : (m₀ : ℝ) ≤ uOf x r
      · have hu : uOf x r = (m₀ : ℝ) + 1 / 2 := by rw [abs_of_nonneg (by linarith)] at he; linarith
        have hmlt : m₀ < 2 * N := by exact_mod_cast (show (m₀ : ℝ) < 2 * N by linarith)
        have hs := htri_seg ⟨m₀, hmlt⟩ (uOf x r) (by linarith) (by linarith)
        change J5 N (uOf x r) = 1; rw [hs, hu]; norm_num
      · have hu : uOf x r = (m₀ : ℝ) - 1 / 2 := by rw [abs_of_neg (by linarith)] at he; linarith
        have hm1 : 1 ≤ m₀ := by
          by_contra h0; have hm0 : m₀ = 0 := by omega
          have : (m₀ : ℝ) = 0 := by exact_mod_cast hm0
          linarith [hbd.1]
        let k : Fin (2 * N) := ⟨m₀ - 1, by omega⟩
        have hk : (k.1 : ℝ) + 1 = m₀ := by exact_mod_cast (show k.1 + 1 = m₀ by dsimp [k]; omega)
        have hs := htri_seg k (uOf x r) (by linarith) (by linarith)
        change J5 N (uOf x r) = 1
        rw [hs, hu, show (k.1 : ℝ) + 1 / 2 = (m₀ : ℝ) - 1 / 2 by linarith]; norm_num
    refine ⟨⟨m₀, hm₀_lt⟩, habs, fun m' hm' => Fin.ext ?_⟩
    rw [abs_lt] at hstrict; rw [abs_le] at hm'
    have h1n : m'.1 < m₀ + 1 := by
      exact_mod_cast (show (m'.1 : ℝ) < ((m₀ + 1 : ℕ) : ℝ) by push_cast; linarith)
    have h2n : m₀ < m'.1 + 1 := by
      exact_mod_cast (show (m₀ : ℝ) < ((m'.1 + 1 : ℕ) : ℝ) by push_cast; linarith)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp h1n) (Nat.lt_succ_iff.mp h2n)
  have hsw_lt : ∀ x (P : Finset (Fin d)), 0 < Lc (valOf x) P →
      (fU \ P).fold max 0 (valOf x) < P.fold min 1 (valOf x) := fun x P hp => by
    have he : Lc (valOf x) P = P.fold min 1 (valOf x) -
      (fU \ P).fold max 0 (valOf x) := (max_choice 0 _).resolve_left hp.ne'
    linarith
  have huniq_P : ∀ (x : L5 d) (P : Finset (Fin d)), 0 < Lc (valOf x) P →
      ∃! F : Me d N, Lf F = P ∧ (∀ r, Q0 (F.1 r) (uOf x r)) := by
    intro x P hpos
    have hlt := hsw_lt x P hpos
    have hvp : ∀ r ∈ P, 0 < valOf x r := fun r hr =>
      lt_of_le_of_lt (LN _ _) (hlt.trans_le (LT P _ hr))
    have hvl : ∀ r, r ∉ P → valOf x r < 1 := fun r hr =>
      lt_of_le_of_lt (LK _ _ (Finset.mem_sdiff.mpr ⟨fM r, hr⟩))
        (hlt.trans_le (Q3 P _))
    let fn : Fin d → ZW N := fun r =>
      if hr : r ∈ P then Sum.inr (hslot_pos x r (hvp r hr)).choose
      else Sum.inl (hslot_lt1 x r (hvl r hr)).choose
    have hbdry : ∃ r : Fin d, fn r = Sum.inl 0 ∨ fn r = Sum.inl ⟨2 * N, by omega⟩ := by
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hp
        · exact (MY.false x).elim
        · exact hp
      haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin d => |x.1 i|)
      have hxr : |x.1 r| = 1 := le_antisymm
        (by simpa [a0_] using (g7_ x.1 r).trans (QC x).le)
        (by have : ‖x.1‖ ≤ |x.1 r| := (mI (g4_ _)).mpr fun i => by
              rw [a0_, ← hr]; exact Finset.le_sup' (f := fun i => |x.1 i|) (fM i)
            linarith [QC x])
      refine ⟨r, ?_⟩
      rcases eq_or_eq_neg_of_abs_eq hxr with h1 | hm1
      · have hu : uOf x r = ((2 * N : ℕ) : ℝ) := by dsimp [uOf]; rw [h1]; push_cast; ring
        have hv0 : valOf x r = 0 := by simpa [valOf, hu] using htri_int ⟨2 * N, by omega⟩
        have hnr : r ∉ P := fun hP => (hvp r hP).ne' hv0
        right; dsimp only [fn]; rw [dif_neg hnr]; congr 1
        exact ((hslot_lt1 x r (hvl r hnr)).choose_spec.2 ⟨2 * N, by omega⟩ (by rw [hu]; simp)).symm
      · have hu : uOf x r = ((0 : ℕ) : ℝ) := by dsimp [uOf]; rw [hm1]; simp
        have hv0 : valOf x r = 0 := by simpa [valOf, hu] using htri_int 0
        have hnr : r ∉ P := fun hP => (hvp r hP).ne' hv0
        left; dsimp only [fn]; rw [dif_neg hnr]; congr 1
        exact ((hslot_lt1 x r (hvl r hnr)).choose_spec.2 0 (by rw [hu]; simp)).symm
    let F₀ : Me d N := ⟨fn, hbdry⟩
    have hF₀_seg : Lf F₀ = P := by
      ext r; simp only [Lf, fF, fM, true_and, F₀, fn]
      by_cases hr : r ∈ P <;> simp [hr]
    have hF₀_near : ∀ r, Q0 (F₀.1 r) (uOf x r) := fun r => by
      dsimp only [F₀, fn]
      by_cases hr : r ∈ P
      · rw [dif_pos hr]; exact (hslot_pos x r (hvp r hr)).choose_spec.1
      · rw [dif_neg hr]; exact (hslot_lt1 x r (hvl r hr)).choose_spec.1
    refine ⟨F₀, ⟨hF₀_seg, hF₀_near⟩, fun F ⟨hFs, hFn⟩ => sE (funext fun r => ?_)⟩
    dsimp only [F₀, fn]
    by_cases hr : r ∈ P
    · rw [dif_pos hr]
      have hFr_m : r ∈ Lf F := hFs.symm ▸ hr
      have hFr : (F.1 r).isRight = true := (fF.mp hFr_m).2
      cases h : F.1 r with
      | inl _ => simp [h] at hFr
      | inr k =>
        have hkn := hFn r; rw [h] at hkn
        exact congrArg Sum.inr ((hslot_pos x r (hvp r hr)).choose_spec.2 k hkn)
    · rw [dif_neg hr]
      have hFr : (F.1 r).isRight = false := Bool.eq_false_iff.mpr fun ht =>
        hr (hFs ▸ fF.mpr ⟨fM r, ht⟩)
      cases h : F.1 r with
      | inr _ => simp [h] at hFr
      | inl m =>
        have hmn := hFn r; rw [h] at hmn
        exact congrArg Sum.inl ((hslot_lt1 x r (hvl r hr)).choose_spec.2 m hmn)
  have hsum_P : ∀ (x : L5 d) (P : Finset (Fin d)) (g : Me d N → ℝ)
      (hpos : 0 < Lc (valOf x) P),
      ∑ F ∈ fU.filter (fun F => Lf F = P), rawW x F * g F =
        Lc (valOf x) P * g (huniq_P x P hpos).choose := by
    intro x P g hpos
    let F₀ := (huniq_P x P hpos).choose
    obtain ⟨⟨hFs, hFn⟩, huni⟩ := (huniq_P x P hpos).choose_spec
    rw [Finset.sum_eq_single F₀]
    · dsimp only [rawW, F₀]; rw [if_pos hFn, hFs]
    · intro F hF hne
      have hnn : ¬ ∀ r, Q0 (F.1 r) (uOf x r) := fun hn =>
        hne (huni F ⟨(fF.mp hF).2, hn⟩)
      simp [rawW, if_neg hnn]
    · intro hni; exact False.elim (hni (fF.mpr ⟨fM F₀, hFs⟩))
  have hnat_between : ∀ {m k : ℕ}, (k : ℝ) - 1 < (m : ℝ) → (m : ℝ) < (k : ℝ) + 2 →
      m = k ∨ m = k + 1 := by
    intro m k h1 h2
    have a1 : m < k + 2 := by exact_mod_cast h2
    have a2 : k < m + 1 := by exact_mod_cast (show (k : ℝ) < (m : ℝ) + 1 by linarith)
    omega
  let sec : L5 d → Pp d N := fun x => ⟨rawW x, by
    obtain ⟨hnn, hch, hsum1, _⟩ := ZF
      (fun r => (htri_bd (uOf x r)).1) (fun r => (htri_bd (uOf x r)).2)
    refine ⟨fun F => by dsimp only [rawW]; split_ifs; exacts [hnn _, le_rfl], ?_,
      fun F₁ F₂ h₁ h₂ => ?_⟩
    · rw [← Finset.sum_fiberwise_of_maps_to (g := @Lf d N)
        (fun F _ => fM (Lf F)), ← hsum1]
      refine fS rfl fun P _ => ?_
      by_cases hpos : 0 < Lc (valOf x) P
      · simpa using hsum_P x P (fun _ => 1) hpos
      · have h0 : Lc (valOf x) P = 0 := le_antisymm (not_lt.mp hpos) (hnn P)
        rw [h0]; refine a6_ fun F hF => ?_
        dsimp only [rawW]; rw [(fF.mp hF).2, h0, ite_self]
    · have hn1 : ∀ r, Q0 (F₁.1 r) (uOf x r) := by by_contra h; simp [rawW, if_neg h] at h₁
      have hn2 : ∀ r, Q0 (F₂.1 r) (uOf x r) := by by_contra h; simp [rawW, if_neg h] at h₂
      have hp1 : 0 < Lc (valOf x) (Lf F₁) := by simpa [rawW, if_pos hn1] using h₁
      have hp2 : 0 < Lc (valOf x) (Lf F₂) := by simpa [rawW, if_pos hn2] using h₂
      have hadj_of : ∀ {A B : Me d N},
          0 < Lc (valOf x) (Lf A) →
          (∀ r, Q0 (A.1 r) (uOf x r)) → (∀ r, Q0 (B.1 r) (uOf x r)) →
          Lf A ⊆ Lf B → JA A B := by
        intro A B hpA hnA hnB hsub r
        have hltA := hsw_lt x (Lf A) hpA
        cases hAr : A.1 r with
        | inr kA =>
          have hrA : r ∈ Lf A := by simp [Lf, hAr]
          have hBr_t := (fF.mp (hsub hrA)).2
          cases hBr : B.1 r with
          | inl _ => simp [hBr] at hBr_t
          | inr kB =>
            have hvp : 0 < valOf x r := lt_of_le_of_lt (LN _ _)
              (hltA.trans_le (LT _ _ hrA))
            obtain ⟨_, _, huni⟩ := hslot_pos x r hvp
            have h1 := hnA r; rw [hAr] at h1; have h2 := hnB r; rw [hBr] at h2
            exact (huni kA h1).trans (huni kB h2).symm
        | inl mA =>
          have hrA : r ∉ Lf A := by simp [Lf, hAr]
          have hvlA : valOf x r < 1 := lt_of_le_of_lt
            (LK _ _ (Finset.mem_sdiff.mpr ⟨fM r, hrA⟩))
            (hltA.trans_le (Q3 _ _))
          cases hBr : B.1 r with
          | inl mB =>
            obtain ⟨_, _, huni⟩ := hslot_lt1 x r hvlA
            have h1 := hnA r; rw [hAr] at h1; have h2 := hnB r; rw [hBr] at h2
            exact (huni mA h1).trans (huni mB h2).symm
          | inr kB =>
            have h1 := hnA r; rw [hAr] at h1; dsimp [Q0] at h1
            have h2 := hnB r; rw [hBr] at h2; dsimp [Q0] at h2
            have h1' := abs_le.mp h1
            exact hnat_between (by linarith) (by linarith)
      exact (hch _ _ hp1 hp2).imp (hadj_of hp1 hn1 hn2) (hadj_of hp2 hn2 hn1)⟩
  refine ⟨sec, (cP hrawW_c).subtype_mk _, fun x => sE (funext fun r => ?_)⟩
  obtain ⟨hnn, _, hsum1, hsum_r⟩ := ZF
    (fun i => (htri_bd (uOf x i)).1) (fun i => (htri_bd (uOf x i)).2)
  change ∑ F : Me d N, rawW x F * Ml (F.1 r) = x.1 r
  rw [← Finset.sum_fiberwise_of_maps_to (g := @Lf d N)
    (fun F _ => fM (Lf F))]
  suffices hu_eq : ∑ P : Finset (Fin d),
      (∑ F ∈ fU.filter (fun F => Lf F = P), rawW x F * Ml (F.1 r)) =
      -1 + uOf x r / (N : ℝ) by
    rw [hu_eq]; dsimp only [uOf]; rw [mul_div_cancel_left₀ _ hNr.ne']; ring
  have hzero_P : ∀ P : Finset (Fin d), ¬ 0 < Lc (valOf x) P →
      ∑ F ∈ fU.filter (fun F => Lf F = P), rawW x F * Ml (F.1 r) = 0 :=
    fun P hnp => a6_ fun F hF => by
      have h0 : Lc (valOf x) P = 0 := le_antisymm (not_lt.mp hnp) (hnn P)
      have hr0 : rawW x F = 0 := by dsimp [rawW]; rw [(fF.mp hF).2, h0, ite_self]
      rw [hr0, zero_mul]
  by_cases hv0 : valOf x r = 0
  · obtain ⟨m, hm, huni⟩ := hslot_lt1 x r (by rw [hv0]; exact zero_lt_one)
    have hum : uOf x r = (m.1 : ℝ) := by
      have hbd := hu_bd x r; have hm' := abs_le.mp hm
      by_cases hge : (m.1 : ℝ) ≤ uOf x r
      · by_cases hlt : m.1 < 2 * N
        · have hs := htri_seg ⟨m.1, hlt⟩ (uOf x r) hge (by linarith)
          change valOf x r = _ at hs; rw [hv0, abs_of_nonpos (by linarith)] at hs; linarith
        · have hmc : (m.1 : ℝ) = 2 * N := by exact_mod_cast (show m.1 = 2 * N by omega)
          linarith
      · have hm1 : 1 ≤ m.1 := by
          by_contra h0
          have hm0 : (m.1 : ℝ) = 0 := by exact_mod_cast (show m.1 = 0 by omega)
          linarith
        let k : Fin (2 * N) := ⟨m.1 - 1, by omega⟩
        have hk : (k.1 : ℝ) + 1 = m.1 := by exact_mod_cast (show k.1 + 1 = m.1 by dsimp [k]; omega)
        have hs := htri_seg k (uOf x r) (by linarith) (by linarith)
        change valOf x r = _ at hs; rw [hv0, abs_of_nonneg (by linarith)] at hs; linarith
    calc ∑ P : Finset (Fin d), ∑ F ∈ fU.filter (fun F => Lf F = P),
            rawW x F * Ml (F.1 r)
        = ∑ P : Finset (Fin d), Lc (valOf x) P * (-1 + (m.1 : ℝ) / N) :=
          fS rfl fun P _ => by
            by_cases hpos : 0 < Lc (valOf x) P
            · rw [hsum_P x P (fun F => Ml (F.1 r)) hpos]; congr 1
              let F₀ := (huniq_P x P hpos).choose
              obtain ⟨hFs, hFn⟩ := (huniq_P x P hpos).choose_spec.1
              have hnr : r ∉ P := fun hrP => by
                have hlt := hsw_lt x P hpos
                linarith [LN (fU \ P) (valOf x),
                  LT P (valOf x) hrP]
              have hFr : (F₀.1 r).isRight = false := Bool.eq_false_iff.mpr fun ht =>
                hnr (hFs ▸ fF.mpr ⟨fM r, ht⟩)
              cases h : F₀.1 r with
              | inr _ => simp [h] at hFr
              | inl m' => have hmn := hFn r; rw [h] at hmn; rw [huni m' hmn]; rfl
            · rw [hzero_P P hpos, le_antisymm (not_lt.mp hpos) (hnn P), zero_mul]
      _ = -1 + uOf x r / N := by rw [← Finset.sum_mul, hsum1, one_mul, hum]
  · have hvp : 0 < valOf x r := e9_ (htri_bd (uOf x r)).1 (Ne.symm hv0)
    obtain ⟨k, hk, huni_k⟩ := hslot_pos x r hvp
    by_cases hv1 : valOf x r = 1
    · have hu : uOf x r = (k.1 : ℝ) + 1 / 2 := by
        have hs := htri_seg k (uOf x r) hk.1 hk.2
        change valOf x r = _ at hs; rw [hv1] at hs
        linarith [abs_eq_zero.mp (show |uOf x r - ((k.1 : ℝ) + 1 / 2)| = 0 by linarith)]
      calc ∑ P : Finset (Fin d), ∑ F ∈ fU.filter (fun F => Lf F = P),
              rawW x F * Ml (F.1 r)
          = ∑ P : Finset (Fin d), Lc (valOf x) P * (-1 + ((k.1 : ℝ) + 1 / 2) / N) :=
            fS rfl fun P _ => by
              by_cases hpos : 0 < Lc (valOf x) P
              · rw [hsum_P x P (fun F => Ml (F.1 r)) hpos]; congr 1
                let F₀ := (huniq_P x P hpos).choose
                obtain ⟨hFs, hFn⟩ := (huniq_P x P hpos).choose_spec.1
                have hrP : r ∈ P := by
                  by_contra hnr
                  have hlo1 : (1 : ℝ) ≤ (fU \ P).fold max 0 (valOf x) :=
                    hv1 ▸ LK _ _ (Finset.mem_sdiff.mpr ⟨fM r, hnr⟩)
                  linarith [hsw_lt x P hpos, Q3 P (valOf x)]
                have hFr_m : r ∈ Lf F₀ := hFs.symm ▸ hrP
                have hFr : (F₀.1 r).isRight = true := (fF.mp hFr_m).2
                cases h : F₀.1 r with
                | inl _ => simp [h] at hFr
                | inr k' => have hkn := hFn r; rw [h] at hkn; rw [huni_k k' hkn]; rfl
              · rw [hzero_P P hpos, le_antisymm (not_lt.mp hpos) (hnn P), zero_mul]
        _ = -1 + uOf x r / N := by rw [← Finset.sum_mul, hsum1, one_mul, hu]
    · have hvl : valOf x r < 1 := e9_ (htri_bd (uOf x r)).2 hv1
      obtain ⟨m, hm, huni_m⟩ := hslot_lt1 x r hvl
      have hconv : (1 - valOf x r) * (m.1 : ℝ) + valOf x r * ((k.1 : ℝ) + 1 / 2) = uOf x r := by
        have htr := htri_seg k (uOf x r) hk.1 hk.2; change valOf x r = _ at htr
        rcases le_total (uOf x r) ((k.1 : ℝ) + 1 / 2) with hhalf | hhalf
        · have hme : m = ⟨k.1, by omega⟩ := (huni_m ⟨k.1, by omega⟩
            (abs_le.mpr ⟨by linarith [hk.1], by linarith⟩)).symm
          have hmc : (m.1 : ℝ) = k.1 := by rw [hme]
          rw [hmc, htr, abs_of_nonpos (by linarith)]; ring
        · have hme : m = ⟨k.1 + 1, by omega⟩ := (huni_m ⟨k.1 + 1, by omega⟩
            (by dsimp; push_cast; exact abs_le.mpr ⟨by linarith, by linarith [hk.2]⟩)).symm
          have hmc : (m.1 : ℝ) = (k.1 : ℝ) + 1 := by rw [hme]; dsimp; push_cast; rfl
          rw [hmc, htr, abs_of_nonneg (by linarith)]; ring
      let cIn : ℝ := -1 + ((k.1 : ℝ) + 1 / 2) / N
      let cOut : ℝ := -1 + (m.1 : ℝ) / N
      calc ∑ P : Finset (Fin d), ∑ F ∈ fU.filter (fun F => Lf F = P),
              rawW x F * Ml (F.1 r)
          = ∑ P : Finset (Fin d), Lc (valOf x) P * (if r ∈ P then cIn else cOut) :=
            fS rfl fun P _ => by
              by_cases hpos : 0 < Lc (valOf x) P
              · rw [hsum_P x P (fun F => Ml (F.1 r)) hpos]; congr 1
                let F₀ := (huniq_P x P hpos).choose
                obtain ⟨hFs, hFn⟩ := (huniq_P x P hpos).choose_spec.1
                by_cases hrP : r ∈ P
                · rw [if_pos hrP]
                  have hFr_m : r ∈ Lf F₀ := hFs.symm ▸ hrP
                  have hFr : (F₀.1 r).isRight = true := (fF.mp hFr_m).2
                  cases h : F₀.1 r with
                  | inl _ => simp [h] at hFr
                  | inr k' => have hkn := hFn r; rw [h] at hkn; rw [huni_k k' hkn]; rfl
                · rw [if_neg hrP]
                  have hFr : (F₀.1 r).isRight = false := Bool.eq_false_iff.mpr fun ht =>
                    hrP (hFs ▸ fF.mpr ⟨fM r, ht⟩)
                  cases h : F₀.1 r with
                  | inr _ => simp [h] at hFr
                  | inl m' => have hmn := hFn r; rw [h] at hmn; rw [huni_m m' hmn]; rfl
              · rw [hzero_P P hpos, le_antisymm (not_lt.mp hpos) (hnn P), zero_mul]
        _ = (1 - valOf x r) * cOut + valOf x r * cIn := by
            have hsp : ∀ P : Finset (Fin d),
                Lc (valOf x) P * (if r ∈ P then cIn else cOut) =
                  Lc (valOf x) P * cOut +
                    (if r ∈ P then Lc (valOf x) P else 0) * (cIn - cOut) := fun P => by
              split_ifs <;> ring
            simp_rw [hsp]
            rw [fA, ← Finset.sum_mul, ← Finset.sum_mul, hsum1,
              ← Finset.sum_filter, hsum_r r]; ring
        _ = -1 + uOf x r / N := by dsimp only [cIn, cOut]; rw [← hconv]; ring
theorem PP {n : ℕ} (hn : 2 ≤ n) {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Y : Type*} [TopologicalSpace Y] (U W : Fin n × S → Set Y)
    (hUo : ∀ α, IsOpen (U α)) (hUW : ∀ α, U α ⊆ W α)
    (hdisj : ∀ (i : Fin n) (w₁ w₂ : S), w₁ ≠ w₂ → Disjoint (W (i, w₁)) (W (i, w₂)))
    (hconn : ∀ σ : LQ n S, M5 (n - 2) (⋂ α ∈ σ.1, W α : Set Y))
    {d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n - 1)
    (f : L5 d → Y) (hf : Continuous f) (hfU : Set.range f ⊆ ⋃ α, U α) :
    ∃ g : L4 d → Y, Continuous g ∧ Set.range g ⊆ ⋃ α, W α ∧
      ∀ x : L5 d, g (L6 d x) = f x := by
  let Y₀ : Set Y := ⋃ α, W α
  let Wσ : LQ n S → Set Y₀ := fun σ => {y | ∀ α ∈ σ.1, y.1 ∈ W α}
  have hWσ_conn : ∀ σ : LQ n S, M5 (n - 2) (Wσ σ) := fun σ => by
    obtain ⟨α₀, hα₀⟩ := σ.2.1
    let e : (⋂ α ∈ σ.1, W α : Set Y) ≃ₜ Wσ σ :=
      { toFun := fun y => ⟨⟨y.1, mem_iUnion.mpr ⟨α₀, mem_iInter₂.mp y.2 α₀ hα₀⟩⟩,
          fun α hα => mem_iInter₂.mp y.2 α hα⟩
        invFun := fun y => ⟨y.1.1, mem_iInter₂.mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (cV.subtype_mk _).subtype_mk _
        continuous_invFun := (cV.comp cV).subtype_mk _ }
    exact (hconn σ).of_homeomorph e
  obtain ⟨Ψ, hΨ_c, hΨ_w⟩ := P1
    (V := LQ n S) (adj := fun σ τ => σ.1 ⊆ τ.1) (k := n - 2)
    (fun _ => Finset.Subset.refl _) (fun h1 h2 => h1.trans h2)
    (fun C hC => (P6 C hC).trans (by omega))
    Wσ (fun hsub _ hy α hα => hy α (hsub hα)) hWσ_conn
  have hlebesgue : ∃ N : ℕ, 1 ≤ N ∧ ∀ x : L5 d, ∃ α : Fin n × S,
      ∀ y : L5 d, dist y x ≤ 1 / (N : ℝ) → f y ∈ U α := by
    have hball : ∀ x : L5 d, ∃ r : ℝ, 0 < r ∧ ∃ α, Metric.ball x r ⊆ f ⁻¹' U α := fun x => by
      obtain ⟨α, hα⟩ := mem_iUnion.mp (hfU (mR x))
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ((hUo α).preimage hf) x hα
      exact ⟨r, hr, α, hsub⟩
    choose rad hrad_pos idx hrad_sub using hball
    obtain ⟨pts, hpts⟩ := (isCompact_univ : IsCompact (univ : Set (L5 d))).elim_finite_subcover
      (fun x => Metric.ball x (rad x / 2)) (fun _ => Metric.isOpen_ball)
      (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hrad_pos x))⟩)
    have hne : pts.Nonempty := by
      let x₀ : L5 d := ⟨fun _ => 1, by
        rw [mS, dZ]
        exact le_antisymm ((mI e0_).mpr fun _ => by norm_num)
          (by simpa using g7_ (fun _ : Fin d => (1 : ℝ)) ⟨0, by omega⟩)⟩
      have hx₀ := hpts (mem_univ x₀); simp only [mem_iUnion] at hx₀
      obtain ⟨z, hz, _⟩ := hx₀; exact ⟨z, hz⟩
    let δ : ℝ := pts.inf' hne fun z => rad z / 2
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun z _ => half_pos (hrad_pos z)
    let N : ℕ := Nat.ceil (2 / δ) + 1
    refine ⟨N, by omega, fun x => ?_⟩
    have hx := hpts (mem_univ x); simp only [mem_iUnion] at hx
    obtain ⟨z, hz, hxz⟩ := hx
    refine ⟨idx z, fun y hyx => hrad_sub z ?_⟩
    have hδz : δ ≤ rad z / 2 := Finset.inf'_le _ hz
    have h1N : 1 / (N : ℝ) < δ := by
      have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      rw [div_lt_iff₀ hNr]
      have hlt : 2 / δ < (N : ℝ) := by
        have h1 := Nat.le_ceil (2 / δ)
        have h2 : (N : ℝ) = (Nat.ceil (2 / δ) : ℝ) + 1 := by simp [N]
        linarith
      have := (div_lt_iff₀ hδ).mp hlt; linarith
    rw [mB] at hxz ⊢
    exact (dist_triangle y x z).trans_lt (by linarith)
  obtain ⟨N, hN, hleb⟩ := hlebesgue
  classical
  let τ : Me d N → LQ n S := fun F =>
    ⟨fU.filter fun α => ∀ x ∈ JN F, f x ∈ U α, by
      obtain ⟨x₀, _, hx₀⟩ := JM hN F
      obtain ⟨α₀, hα₀⟩ := hleb x₀
      refine ⟨⟨α₀, fF.mpr ⟨fM α₀,
        fun y hy => hα₀ y (PU hN F hy hx₀)⟩⟩, fun i w₁ w₂ h1 h2 => ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (hdisj i w₁ w₂ hne)
        (hUW _ ((fF.mp h1).2 x₀ hx₀))
        (hUW _ ((fF.mp h2).2 x₀ hx₀))⟩
  have hτ_anti : ∀ {F₁ F₂}, JA F₁ F₂ → (τ F₂).1 ⊆ (τ F₁).1 := fun h α hα =>
    fF.mpr ⟨fM α, fun x hx =>
      (fF.mp hα).2 x (Ph hN h hx)⟩
  let Φhat : Pp d N → L06 n S := fun lam =>
    ⟨fun σ => ∑ F ∈ fU.filter (fun F => τ F = σ), lam.1 F, by
      refine ⟨fun σ => fN fun F _ => lam.2.1 F, ?_, fun σ₁ σ₂ h₁ h₂ => ?_⟩
      · rw [Finset.sum_fiberwise_of_maps_to (fun F _ => fM (τ F))]; exact lam.2.2.1
      · obtain ⟨F₁, hF₁, hl₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁.ne'
        obtain ⟨F₂, hF₂, hl₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₂.ne'
        rw [← (fF.mp hF₁).2, ← (fF.mp hF₂).2]
        exact (lam.2.2.2 F₁ F₂ (e9_ (lam.2.1 F₁) (Ne.symm hl₁))
          (e9_ (lam.2.1 F₂) (Ne.symm hl₂))).symm.imp hτ_anti hτ_anti⟩
  have hΦhat_c : Continuous Φhat := (cP fun σ =>
    continuous_finsetSum _ fun F _ => (cA F).comp cV).subtype_mk _
  let f₀ : Pp d N → Y₀ := Ψ ∘ Φhat
  let f₁ : Pp d N → Y₀ := fun lam => ⟨f (Pj hN lam), by
    obtain ⟨α, hα⟩ := mem_iUnion.mp (hfU (mR _))
    exact mem_iUnion.mpr ⟨α, hUW α hα⟩⟩
  obtain ⟨H, hH_c, hH0, hH1, _⟩ := JP
    (V := Me d N) (adj := @JA d N) (k := n - 2)
    (fun F r => Pr (F.1 r)) (fun h1 h2 r => Pg (h1 r) (h2 r))
    (fun C hC => (P7 C hC).trans (by omega))
    (fun F => Wσ (τ F)) (fun h _ hy α hα => hy α (hτ_anti h hα)) (fun F => hWσ_conn (τ F))
    f₀ f₁ (hΨ_c.comp hΦhat_c) ((hf.comp (P4 hN)).subtype_mk _)
    (fun lam F₁ hF₁ => hΨ_w (Φhat lam) (τ F₁) fun σ hσ => by
      obtain ⟨F, hF, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (fF.mp hσ).2.ne'
      rw [← (fF.mp hF).2]
      exact hτ_anti (hF₁ F (fF.mpr
        ⟨fM F, e9_ (lam.2.1 F) (Ne.symm hl)⟩)))
    (fun lam F₁ hF₁ α hα => hUW α
      ((fF.mp hα).2 _ (fun r => Jp hN lam F₁ hF₁ r)))
  obtain ⟨sec, hsec_c, hsec_id⟩ := @Pn d N hN
  have hsdJ_conn : M5 (n - 2) (L06 n S) :=
    (Pf hn S).of_homeomorph (PY n S).symm
  obtain ⟨G, hG_c, hGf⟩ := hsdJ_conn d (by omega) (Φhat ∘ sec) (hΦhat_c.comp hsec_c)
  let fY : L5 d → Y₀ := fun x => ⟨f x, by
    obtain ⟨α, hα⟩ := mem_iUnion.mp (hfU (mR x))
    exact mem_iUnion.mpr ⟨α, hUW α hα⟩⟩
  obtain ⟨g₀, hg₀_c, hgf₀⟩ := MX (f := fY)
    (Ψ ∘ G) (hΨ_c.comp hG_c) (fun x => congrArg Ψ (hGf x))
    (fun sx => H (sx.1, sec sx.2))
    (hH_c.comp (cF.prodMk (hsec_c.comp cN)))
    (fun x => hH0 (sec x))
    (fun x => (hH1 (sec x)).trans (sE (congrArg f (hsec_id x))))
  exact ⟨fun y => (g₀ y).1, cV.comp hg₀_c,
    by rintro _ ⟨y, rfl⟩; exact (g₀ y).2, fun x => congrArg Subtype.val (hgf₀ x)⟩
open Set Metric Filter Topology
abbrev F2 : Type := FreeGroup (Fin 2)
def chi (g : F2) : ℤ :=
  Multiplicative.toAdd (OMA.S_arxiv_2506_19195.exponentSum g)
@[simp] theorem chi_one : chi 1 = 0 := by
  simp [chi, OMA.S_arxiv_2506_19195.exponentSum]
@[simp] theorem ZU (g h : F2) : chi (g * h) = chi g + chi h := by
  simp [chi, map_mul, toAdd_mul]
@[simp] theorem L0g (g : F2) : chi g⁻¹ = -chi g := by
  simp [chi, map_inv, toAdd_inv]
@[simp] theorem PO (s : Fin 2) : chi (FreeGroup.of s) = 1 := by
  simp [chi, OMA.S_arxiv_2506_19195.exponentSum]
@[simp] theorem chi_pow (g : F2) (k : ℕ) : chi (g ^ k) = (k : ℤ) * chi g := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ZU, ih]; push_cast; ring
theorem ME (g : F2) (s : Fin 2) : g * FreeGroup.of s ≠ g := fun h => by
  have := congrArg chi h; simp at this
theorem MB {n : ℕ} (w : Fin n → F2) :
    w ∈ g9_ n ↔ ∑ i : Fin n, chi (w i) = 0 := by
  change OMA.S_arxiv_2506_19195.totalExponent n w = 1 ↔ _
  rw [← Multiplicative.toAdd.injective.eq_iff]
  change Multiplicative.toAdd (∏ i : Fin n, OMA.S_arxiv_2506_19195.exponentSum (w i)) = 0 ↔ _
  have hprod : ∀ s : Finset (Fin n),
      Multiplicative.toAdd (∏ i ∈ s, OMA.S_arxiv_2506_19195.exponentSum (w i)) =
        ∑ i ∈ s, chi (w i) := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, toAdd_mul, ih]; rfl
  rw [hprod]
def Mw (a : Fin 2 × Bool) : F2 :=
  if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹
theorem ZB (a : Fin 2 × Bool) : Mw a = FreeGroup.mk [a] := by
  rcases a with ⟨s, b⟩
  cases b
  · change (FreeGroup.of s)⁻¹ = FreeGroup.mk [(s, false)]
    rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
  · rfl
theorem PK (a : Fin 2 × Bool) : Mw (a.1, !a.2) * Mw a = 1 := by
  rcases a with ⟨s, b⟩; cases b <;> simp [Mw]
theorem PN {L : List (Fin 2 × Bool)} (hL : b2_ L)
    (a : Fin 2 × Bool) (hne : ∀ L' b, L = L' ++ [b] → b ≠ (a.1, !a.2)) :
    b2_ (L ++ [a]) := by
  rcases L.eq_nil_or_concat with rfl | ⟨L', b, rfl⟩
  · exact FreeGroup.IsReduced.singleton
  · rw [List.concat_eq_append] at hL ⊢
    have hnb : b ≠ (a.1, !a.2) := hne L' b (by simp)
    have hrel : b.1 = a.1 → b.2 = a.2 := fun h1 => by
      rcases b with ⟨sb, bb⟩; rcases a with ⟨sa, ba⟩
      dsimp at h1; subst h1
      cases bb <;> cases ba <;> simp at hnb ⊢
    exact List.IsChain.append hL FreeGroup.IsReduced.singleton fun x hx y hy => by
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b []),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]; exact hrel
theorem QW (g : F2) (a : Fin 2 × Bool) :
    (∃ L, g.toWord = L ++ [(a.1, !a.2)] ∧ (g * Mw a).toWord = L) ∨
      ((∀ L b, g.toWord = L ++ [b] → b ≠ (a.1, !a.2)) ∧
        (g * Mw a).toWord = g.toWord ++ [a]) := by
  rcases g.toWord.eq_nil_or_concat with hnil | ⟨L, b, hcon⟩
  · right
    refine ⟨fun L b h => by
        have := congrArg List.length (hnil.symm.trans h); simp at this, ?_⟩
    have hg1 : g = 1 := FreeGroup.toWord_eq_nil_iff.mp hnil
    rw [hnil, List.nil_append, hg1, one_mul, ZB, b1_]
    exact FreeGroup.IsReduced.singleton.reduce_eq
  · rw [List.concat_eq_append] at hcon
    by_cases hb : b = (a.1, !a.2)
    · left; refine ⟨L, hcon.trans (by rw [hb]), ?_⟩
      have hLred : b2_ L :=
        (List.isChain_append.mp (by rw [← hcon]; exact @FreeGroup.isReduced_toWord _ _ g)).1
      have hgeq : g * Mw a = FreeGroup.mk L := by
        calc g * Mw a
            = FreeGroup.mk g.toWord * Mw a := by rw [b0_]
          _ = FreeGroup.mk L * (Mw (a.1, !a.2) * Mw a) := by
              rw [hcon, hb, ZB (a.1, !a.2), ← FreeGroup.mul_mk, mul_assoc]
          _ = FreeGroup.mk L := by rw [PK, mul_one]
      rw [hgeq, b1_, hLred.reduce_eq]
    · right
      have hne : ∀ L' b', g.toWord = L' ++ [b'] → b' ≠ (a.1, !a.2) := fun L' b' h' => by
        have := List.append_inj_right' (h'.symm.trans hcon) rfl
        rw [List.singleton_inj.mp this]; exact hb
      refine ⟨hne, ?_⟩
      have hred : b2_ (g.toWord ++ [a]) :=
        PN FreeGroup.isReduced_toWord a hne
      have hgeq : g * Mw a = FreeGroup.mk (g.toWord ++ [a]) := by
        rw [← FreeGroup.mul_mk, b0_, ← ZB]
      rw [hgeq, b1_, hred.reduce_eq]
def Lm (g : F2) : ℕ := g.toWord.length
theorem Jw (g : F2) (s : Fin 2) :
    Lm (g * FreeGroup.of s) ≤ Lm g + 1 ∧
      Lm g ≤ Lm (g * FreeGroup.of s) + 1 := by
  rcases QW g (s, true) with ⟨L, hg, hgs⟩ | ⟨_, hgs⟩
  · change (g * Mw (s, true)).toWord.length ≤ g.toWord.length + 1 ∧
      g.toWord.length ≤ (g * Mw (s, true)).toWord.length + 1
    rw [hg, hgs, k4_, k5_]; omega
  · change (g * Mw (s, true)).toWord.length ≤ g.toWord.length + 1 ∧
      g.toWord.length ≤ (g * Mw (s, true)).toWord.length + 1
    rw [hgs, k4_, k5_]; omega
theorem Za (g : F2) (s : Fin 2) :
    (g * FreeGroup.of s).toWord = g.toWord ++ [(s, true)] ∨
      g.toWord = (g * FreeGroup.of s).toWord ++ [(s, false)] := by
  rcases QW g (s, true) with ⟨L, hg, hgs⟩ | ⟨_, hgs⟩
  · have hgs' : (g * FreeGroup.of s).toWord = L := by simpa [Mw] using hgs
    exact Or.inr (hg.trans (by rw [hgs']; rfl))
  · exact Or.inl (by simpa [Mw] using hgs)
theorem ZK (g : F2) (m : ℕ) (_hm : m ≤ g.toWord.length) :
    (FreeGroup.mk (g.toWord.take m)).toWord = g.toWord.take m := by
  rw [b1_]
  exact (show b2_ (g.toWord.take m) from (List.isChain_append.mp (by rw [List.take_append_drop]; exact @FreeGroup.isReduced_toWord _ _ g)).1).reduce_eq
def L8 (r : F2) : Set F2 := {g | r.toWord <+: g.toWord}
theorem QE (r : F2) : r ∈ L8 r := List.prefix_rfl
@[simp] theorem L08 : L8 1 = univ := by
  ext g; simp [L8]
def QF (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0
theorem PZ (s : Fin 2) : QF s ≠ s := by
  fin_cases s <;> simp [QF]
theorem JJ (r : F2) {g : F2} (hg : g ∈ L8 r) (b : Bool) :
    ∃ s : Fin 2, g * Mw (s, b) ∈ L8 r := by
  rcases g.toWord.eq_nil_or_concat with hnil | ⟨L, c, hcon⟩
  · refine ⟨0, ?_⟩
    have hrnil : r.toWord = [] := by
      rcases hg with ⟨t, ht⟩; exact List.append_eq_nil_iff.mp (ht.trans hnil) |>.1
    rw [L8, d5_, hrnil]; exact List.nil_prefix
  · rw [List.concat_eq_append] at hcon
    let s : Fin 2 := QF c.1
    refine ⟨s, ?_⟩
    rcases QW g (s, b) with ⟨L', hg', hgs⟩ | ⟨_, hgs⟩
    · exfalso
      have := List.singleton_inj.mp (List.append_inj_right' (hcon.symm.trans hg') rfl)
      exact PZ c.1 (congrArg Prod.fst this).symm
    · rcases hg with ⟨t, ht⟩
      exact ⟨t ++ [(s, b)], by rw [hgs, ← ht, List.append_assoc]⟩
theorem QY (r : F2) {g : F2} (hg : g ∈ L8 r) (hne : g ≠ r)
    (a : Fin 2 × Bool) : g * Mw a ∈ L8 r := by
  rcases QW g a with ⟨L, hgL, hgs⟩ | ⟨_, hgs⟩
  · rw [L8, d5_, hgs]
    rcases hg with ⟨t, ht⟩
    have htne : t ≠ [] := fun h0 => hne (FreeGroup.toWord_injective (by simpa [h0] using ht.symm))
    rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr htne) with ⟨d, u, hrev⟩
    have hteq : t = u.reverse ++ [d] := by
      simpa using congrArg List.reverse hrev
    have hcomb : r.toWord ++ u.reverse ++ [d] = L ++ [(a.1, !a.2)] := by
      rw [List.append_assoc, ← hteq, ht, hgL]
    have hLeq : r.toWord ++ u.reverse = L := List.append_inj_left' hcomb rfl
    exact ⟨u.reverse, hLeq⟩
  · rcases hg with ⟨t, ht⟩
    exact ⟨t ++ [a], by rw [hgs, ← ht, List.append_assoc]⟩
theorem ZQ (R : ℕ) : ({g : F2 | Lm g ≤ R} : Set F2).Finite := by
  let S : Type := Σ k : Fin (R + 1), Fin k.1 → Fin 2 × Bool
  let emb : S → F2 := fun p => FreeGroup.mk (List.ofFn p.2)
  refine (Set.finite_range emb).subset fun g hg => ?_
  have hlt : g.toWord.length < R + 1 := Nat.lt_succ_of_le hg
  refine ⟨⟨⟨g.toWord.length, hlt⟩, fun i => g.toWord.get i⟩, ?_⟩
  simp [emb, b0_]
theorem Px (R : ℕ) : ({g : F2 | Lm g = R} : Set F2).Finite :=
  (ZQ R).subset fun _ h => le_of_eq h
theorem PJ (s : Fin 2) (k : ℕ) : Lm (FreeGroup.of s ^ k) = k := by
  simp [Lm, FreeGroup.toWord_of_pow]
abbrev JO : Type := {t : ℝ // 0 < t ∧ t < 1}
abbrev Lk : Type := F2 ⊕ (F2 × Fin 2 × JO)
def L1 (v g : F2) (s : Fin 2) (t : ℝ) : ℝ :=
  if v = g then t else if v = g * FreeGroup.of s then 1 - t else 1
theorem Li (v g : F2) (s : Fin 2) (t : JO) :
    0 < L1 v g s t.1 ∧ L1 v g s t.1 ≤ 1 := by
  dsimp only [L1]
  split_ifs <;> constructor <;> linarith [t.2.1, t.2.2]
theorem LJ (v g : F2) (s : Fin 2) (t : JO) :
    L1 v g s t.1 < 1 ↔
      (v = g ∧ L1 v g s t.1 = t.1) ∨
        (v = g * FreeGroup.of s ∧ L1 v g s t.1 = 1 - t.1) := by
  have hne : g * FreeGroup.of s ≠ g := ME g s
  by_cases h1 : v = g
  · subst h1; simp [L1, t.2.2, hne.symm]
  · by_cases h2 : v = g * FreeGroup.of s
    · subst h2; simp [L1, hne, t.2.1]
    · simp [L1, h1, h2]
def Lg : Lk → Lk → ℝ
  | Sum.inl v₁, Sum.inl v₂ => if v₁ = v₂ then 0 else 1
  | Sum.inl v, Sum.inr ⟨g, s, t⟩ => L1 v g s t.1
  | Sum.inr ⟨g, s, t⟩, Sum.inl v => L1 v g s t.1
  | Sum.inr ⟨g₁, s₁, t₁⟩, Sum.inr ⟨g₂, s₂, t₂⟩ =>
      if g₁ = g₂ ∧ s₁ = s₂ then |t₁.1 - t₂.1|
      else min 1 (min (t₁.1 + L1 g₁ g₂ s₂ t₂.1)
        ((1 - t₁.1) + L1 (g₁ * FreeGroup.of s₁) g₂ s₂ t₂.1))
theorem ZA (x : Lk) : Lg x x = 0 := by
  rcases x with v | ⟨g, s, t⟩ <;> simp [Lg]
theorem PQ (x y : Lk) : Lg x y = Lg y x := by
  rcases x with v₁ | ⟨g₁, s₁, t₁⟩ <;> rcases y with v₂ | ⟨g₂, s₂, t₂⟩
  · by_cases h : v₁ = v₂ <;> simp [Lg, h, eq_comm]
  · rfl
  · rfl
  · by_cases h : g₁ = g₂ ∧ s₁ = s₂
    · rcases h with ⟨rfl, rfl⟩; simp [Lg, abs_sub_comm]
    · have h' : ¬ (g₂ = g₁ ∧ s₂ = s₁) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
      simp only [Lg, if_neg h, if_neg h']
      have hne1 := ME g₁ s₁
      have hne2 := ME g₂ s₂
      have ht1a := t₁.2.1; have ht1b := t₁.2.2; have ht2a := t₂.2.1; have ht2b := t₂.2.2
      by_cases ha : g₁ = g₂
      · subst ha
        have hs : s₁ ≠ s₂ := fun hs => h ⟨rfl, hs⟩
        have h12 : g₁ * FreeGroup.of s₁ ≠ g₁ * FreeGroup.of s₂ := fun he =>
          hs (FreeGroup.of_injective (mul_left_cancel he))
        simp only [L1, ite_true, if_neg hne1, if_neg hne1.symm,
          if_neg hne2, if_neg hne2.symm, if_neg h12, if_neg h12.symm]
        have hA : 1 ≤ 1 - t₁.1 + 1 := by linarith [t₁.2.2]
        have hB : 1 ≤ 1 - t₂.1 + 1 := by linarith [t₂.2.2]
        rcases le_total (t₁.1 + t₂.1) 1 with hle | hle
        · rw [e7_ (show t₁.1 + t₂.1 ≤ 1 - t₁.1 + 1 by linarith),
            e7_ (show t₂.1 + t₁.1 ≤ 1 - t₂.1 + 1 by linarith),
            e8_ hle, e8_ (by linarith), add_comm]
        · rw [e7_ (le_min hle hA), e7_ (le_min (by linarith) hB)]
      · by_cases hb : g₁ = g₂ * FreeGroup.of s₂
        · subst hb
          have h21 : g₂ * FreeGroup.of s₂ * FreeGroup.of s₁ ≠ g₂ := fun he => by
            have := congrArg chi he; simp at this; omega
          have h22 := ME (g₂ * FreeGroup.of s₂) s₁
          simp only [L1, ite_true, if_neg hne2, if_neg hne2.symm,
            if_neg h21, if_neg h21.symm, if_neg h22]
          rcases le_total (t₁.1 + (1 - t₂.1)) 1 with hle | hle
          · rw [e7_ (show t₁.1 + (1 - t₂.1) ≤ 1 - t₁.1 + 1 by linarith),
              e8_ (show 1 - t₂.1 + t₁.1 ≤ t₂.1 + 1 by linarith),
              e8_ hle, e8_ (by linarith)]; ring
          · rw [e7_ (le_min hle (by linarith)),
              e7_ (le_min (show (1 : ℝ) ≤ t₂.1 + 1 by linarith) (by linarith))]
        · by_cases hc : g₁ * FreeGroup.of s₁ = g₂
          · subst hc
            have h12 : g₁ ≠ g₁ * FreeGroup.of s₁ * FreeGroup.of s₂ := fun he => by
              have := congrArg chi he; simp at this; omega
            have h22 := ME (g₁ * FreeGroup.of s₁) s₂
            simp only [L1, ite_true, if_neg hne1, if_neg hne1.symm,
              if_neg h12, if_neg h12.symm, if_neg h22, if_neg h22.symm]
            rcases le_total ((1 - t₁.1) + t₂.1) 1 with hle | hle
            · rw [e8_ (show 1 - t₁.1 + t₂.1 ≤ t₁.1 + 1 by linarith),
                e7_ (show t₂.1 + (1 - t₁.1) ≤ 1 - t₂.1 + 1 by linarith),
                e8_ hle, e8_ (by linarith)]; ring
            · rw [e7_ (le_min (show (1 : ℝ) ≤ t₁.1 + 1 by linarith) hle),
                e7_ (le_min (by linarith) (show (1 : ℝ) ≤ 1 - t₂.1 + 1 by linarith))]
          · by_cases hd : g₁ * FreeGroup.of s₁ = g₂ * FreeGroup.of s₂
            · have hs : s₁ ≠ s₂ := fun hs => by
                subst hs; exact ha (mul_right_cancel hd)
              simp only [L1, if_neg ha, if_neg (Ne.symm ha), if_neg hb,
                if_neg hc, if_neg (Ne.symm hc), if_neg (Ne.symm hb), if_pos hd, if_pos hd.symm]
              rcases le_total ((1 - t₁.1) + (1 - t₂.1)) 1 with hle | hle
              · rw [e8_ (show 1 - t₁.1 + (1 - t₂.1) ≤ t₁.1 + 1 by linarith),
                  e8_ (show 1 - t₂.1 + (1 - t₁.1) ≤ t₂.1 + 1 by linarith),
                  e8_ hle, e8_ (by linarith)]; ring
              · rw [e7_ (le_min (by linarith) hle),
                  e7_ (le_min (by linarith) (by linarith))]
            · simp only [L1, if_neg ha, if_neg (Ne.symm ha), if_neg hb,
                if_neg (Ne.symm hb), if_neg hc, if_neg (Ne.symm hc), if_neg hd, if_neg (Ne.symm hd)]
              rw [e7_ (le_min (by linarith [t₁.2.1]) (by linarith [t₁.2.2])),
                e7_ (le_min (by linarith [t₂.2.1]) (by linarith [t₂.2.2]))]
theorem Z5 (x y : Lk) : Lg x y ≤ 1 := by
  rcases x with v₁ | ⟨g₁, s₁, t₁⟩ <;> rcases y with v₂ | ⟨g₂, s₂, t₂⟩
  · dsimp [Lg]; split_ifs <;> norm_num
  · exact (Li v₁ g₂ s₂ t₂).2
  · exact (Li v₂ g₁ s₁ t₁).2
  · dsimp [Lg]; split_ifs
    · exact abs_le.mpr ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩
    · exact e1_ _ _
theorem PB {x y : Lk} (h : Lg x y = 0) : x = y := by
  rcases x with v₁ | ⟨g₁, s₁, t₁⟩ <;> rcases y with v₂ | ⟨g₂, s₂, t₂⟩
  · dsimp [Lg] at h; split_ifs at h with he
    · exact congrArg Sum.inl he
    · norm_num at h
  · have := (Li v₁ g₂ s₂ t₂).1; change L1 _ _ _ _ = 0 at h; linarith
  · have := (Li v₂ g₁ s₁ t₁).1; change L1 _ _ _ _ = 0 at h; linarith
  · dsimp [Lg] at h; split_ifs at h with he
    · rcases he with ⟨rfl, rfl⟩
      have ht : t₁ = t₂ := sE (sub_eq_zero.mp (abs_eq_zero.mp h))
      rw [ht]
    · have h1 := (Li g₁ g₂ s₂ t₂).1
      have h2 := (Li (g₁ * FreeGroup.of s₁) g₂ s₂ t₂).1
      have hpos : 0 < min (1 : ℝ) (min (t₁.1 + L1 g₁ g₂ s₂ t₂.1)
          ((1 - t₁.1) + L1 (g₁ * FreeGroup.of s₁) g₂ s₂ t₂.1)) :=
        lt_min zero_lt_one (lt_min (by linarith [t₁.2.1]) (by linarith [t₁.2.2]))
      linarith
theorem Qk {g₁ g₂ : F2} {s₁ s₂ : Fin 2} {t₁ t₂ : JO}
    (hne : ¬ (g₁ = g₂ ∧ s₁ = s₂))
    (hlt : Lg (Sum.inr (g₁, s₁, t₁)) (Sum.inr (g₂, s₂, t₂)) < 1) :
    ∃ v : F2, Lg (Sum.inr (g₁, s₁, t₁)) (Sum.inl v) +
      Lg (Sum.inl v) (Sum.inr (g₂, s₂, t₂)) =
      Lg (Sum.inr (g₁, s₁, t₁)) (Sum.inr (g₂, s₂, t₂)) := by
  have hd : Lg (Sum.inr (g₁, s₁, t₁)) (Sum.inr (g₂, s₂, t₂)) =
      min (t₁.1 + L1 g₁ g₂ s₂ t₂.1)
        ((1 - t₁.1) + L1 (g₁ * FreeGroup.of s₁) g₂ s₂ t₂.1) := by
    dsimp [Lg] at hlt ⊢; rw [if_neg hne] at hlt ⊢
    exact e8_ (le_of_lt (by
      by_contra h; exact (not_lt_of_ge (le_min le_rfl (not_lt.mp h))) hlt))
  have hne1 := ME g₁ s₁
  rcases min_choice (t₁.1 + L1 g₁ g₂ s₂ t₂.1)
      ((1 - t₁.1) + L1 (g₁ * FreeGroup.of s₁) g₂ s₂ t₂.1) with hm | hm
  · exact ⟨g₁, by
      rw [hd, hm]; change L1 g₁ g₁ s₁ t₁.1 + L1 g₁ g₂ s₂ t₂.1 = _
      simp [L1]⟩
  · exact ⟨g₁ * FreeGroup.of s₁, by
      rw [hd, hm]
      change L1 (g₁ * FreeGroup.of s₁) g₁ s₁ t₁.1 +
        L1 (g₁ * FreeGroup.of s₁) g₂ s₂ t₂.1 = _
      simp [L1, hne1]⟩
theorem J1 (v : F2) (g₁ : F2) (s₁ : Fin 2) (t₁ : JO)
    (g₂ : F2) (s₂ : Fin 2) (t₂ : JO) :
    Lg (Sum.inr (g₁, s₁, t₁)) (Sum.inr (g₂, s₂, t₂)) ≤
      L1 v g₁ s₁ t₁.1 + L1 v g₂ s₂ t₂.1 := by
  by_cases hsum : 1 ≤ L1 v g₁ s₁ t₁.1 + L1 v g₂ s₂ t₂.1
  · exact (Z5 _ _).trans hsum
  · have h1 : L1 v g₁ s₁ t₁.1 < 1 := by
      linarith [(Li v g₂ s₂ t₂).1]
    rcases (LJ v g₁ s₁ t₁).mp h1 with ⟨hv, he1⟩ | ⟨hv, he1⟩
    · subst hv
      by_cases he : v = g₂ ∧ s₁ = s₂
      · rcases he with ⟨rfl, rfl⟩
        simp only [Lg, and_self, ite_true, he1, L1, ite_true]
        exact abs_le.mpr ⟨by linarith [t₁.2.1, t₂.2.1], by linarith [t₁.2.1, t₂.2.1]⟩
      · simp only [Lg, if_neg he, he1]
        exact (e2_ _ _).trans (e1_ _ _)
    · subst hv
      by_cases he : g₁ = g₂ ∧ s₁ = s₂
      · rcases he with ⟨rfl, rfl⟩
        have hne1 := ME g₁ s₁
        simp only [Lg, and_self, ite_true, he1, L1, if_neg hne1, if_pos rfl]
        exact abs_le.mpr ⟨by linarith [t₁.2.2, t₂.2.2], by linarith [t₁.2.2, t₂.2.2]⟩
      · simp only [Lg, if_neg he, he1]
        exact (e2_ _ _).trans (e2_ _ _)
theorem Zf (g : F2) (s : Fin 2) (t₁ t₂ : JO) (v : F2) :
    L1 v g s t₁.1 ≤ |t₁.1 - t₂.1| + L1 v g s t₂.1 := by
  dsimp only [L1]
  have habs := le_abs_self (t₁.1 - t₂.1)
  have habs' := neg_le_abs (t₁.1 - t₂.1)
  split_ifs <;> linarith [g4_ (t₁.1 - t₂.1)]
theorem QB (x y : Lk) : 0 ≤ Lg x y := by
  rcases x with v₁ | ⟨g₁, s₁, t₁⟩ <;> rcases y with v₂ | ⟨g₂, s₂, t₂⟩
  · dsimp [Lg]; split_ifs <;> norm_num
  · exact (Li v₁ g₂ s₂ t₂).1.le
  · exact (Li v₂ g₁ s₁ t₁).1.le
  · dsimp [Lg]; split_ifs
    · exact g4_ _
    · exact le_min e0_
        (le_min (g3_ t₁.2.1.le (Li g₁ g₂ s₂ t₂).1.le)
          (g3_ (by linarith [t₁.2.2])
            (Li (g₁ * FreeGroup.of s₁) g₂ s₂ t₂).1.le))
theorem Pq (x y z : Lk) :
    Lg x z ≤ Lg x y + Lg y z := by
  by_cases hge : 1 ≤ Lg x y + Lg y z
  · exact (Z5 x z).trans hge
  · have hxy : Lg x y < 1 := by linarith [QB y z]
    have hyz : Lg y z < 1 := by linarith [QB x y]
    rcases x with vx | ⟨gx, sx, tx⟩
    · rcases y with vy | ⟨gy, sy, ty⟩
      · have hve : vx = vy := by dsimp [Lg] at hxy; split_ifs at hxy with h; exact h; linarith
        subst hve; simp [ZA]
      · rcases z with vz | ⟨gz, sz, tz⟩
        · rcases (LJ vx gy sy ty).mp hxy with ⟨hvx, h1⟩ | ⟨hvx, h1⟩ <;>
          rcases (LJ vz gy sy ty).mp hyz with ⟨hvz, h2⟩ | ⟨hvz, h2⟩
          · rw [hvx, hvz, ZA]; exact g3_ (QB _ _) (QB _ _)
          · change _ ≤ L1 vx gy sy ty.1 + L1 vz gy sy ty.1
            rw [h1, h2]; exact (Z5 _ _).trans (by linarith)
          · change _ ≤ L1 vx gy sy ty.1 + L1 vz gy sy ty.1
            rw [h1, h2]; exact (Z5 _ _).trans (by linarith)
          · rw [hvx, hvz, ZA]; exact g3_ (QB _ _) (QB _ _)
        · by_cases he : gy = gz ∧ sy = sz
          · rcases he with ⟨rfl, rfl⟩
            have := Zf gy sy tz ty vx
            dsimp [Lg]; rw [if_pos ⟨rfl, rfl⟩, abs_sub_comm]; linarith
          · obtain ⟨v, hv⟩ := Qk he hyz
            have hv_eq : L1 v gy sy ty.1 + L1 v gz sz tz.1 =
                Lg (Sum.inr (gy, sy, ty)) (Sum.inr (gz, sz, tz)) := hv
            have hveq : vx = v := by
              by_contra hne
              have hv1 : L1 v gy sy ty.1 < 1 := by
                linarith [(Li v gz sz tz).1]
              have h1 : 1 ≤ L1 vx gy sy ty.1 + L1 v gy sy ty.1 := by
                rcases (LJ vx gy sy ty).mp hxy with ⟨a, h1⟩ | ⟨a, h1⟩ <;>
                rcases (LJ v gy sy ty).mp hv1 with ⟨b, h2⟩ | ⟨b, h2⟩
                · exact (hne (a.trans b.symm)).elim
                · linarith
                · linarith
                · exact (hne (a.trans b.symm)).elim
              change ¬ (1 ≤ L1 vx gy sy ty.1 + _) at hge
              linarith [(Li v gz sz tz).1]
            subst hveq
            change L1 vx gz sz tz.1 ≤ L1 vx gy sy ty.1 + _
            linarith [(Li vx gy sy ty).1]
    · rcases z with vz | ⟨gz, sz, tz⟩
      · rcases y with vy | ⟨gy, sy, ty⟩
        · have hve : vy = vz := by
            dsimp [Lg] at hyz; split_ifs at hyz with h; exact h; linarith
          subst hve; simp [ZA]
        · by_cases he : gx = gy ∧ sx = sy
          · rcases he with ⟨rfl, rfl⟩
            have := Zf gx sx tx ty vz
            dsimp [Lg]; rw [if_pos ⟨rfl, rfl⟩]; linarith
          · obtain ⟨v, hv⟩ := Qk he hxy
            have hv_eq : L1 v gx sx tx.1 + L1 v gy sy ty.1 =
                Lg (Sum.inr (gx, sx, tx)) (Sum.inr (gy, sy, ty)) := hv
            have hvz : v = vz := by
              by_contra hne
              have hv1 : L1 v gy sy ty.1 < 1 := by
                linarith [(Li v gx sx tx).1]
              have hsum1 : 1 ≤ L1 v gy sy ty.1 + L1 vz gy sy ty.1 := by
                rcases (LJ v gy sy ty).mp hv1 with ⟨a, h1⟩ | ⟨a, h1⟩ <;>
                rcases (LJ vz gy sy ty).mp hyz with ⟨b, h2⟩ | ⟨b, h2⟩
                · exact (hne (a.trans b.symm)).elim
                · linarith
                · linarith
                · exact (hne (a.trans b.symm)).elim
              change ¬ (1 ≤ _ + L1 vz gy sy ty.1) at hge
              linarith [(Li v gx sx tx).1]
            subst hvz
            change L1 v gx sx tx.1 ≤ _ + L1 v gy sy ty.1
            linarith [(Li v gy sy ty).1]
      · rcases y with vy | ⟨gy, sy, ty⟩
        · exact J1 vy gx sx tx gz sz tz
        · by_cases h1 : gx = gy ∧ sx = sy
          · rcases h1 with ⟨rfl, rfl⟩
            by_cases h2 : gx = gz ∧ sx = sz
            · rcases h2 with ⟨rfl, rfl⟩
              simp only [Lg, and_self, ite_true]
              exact abs_sub_le tx.1 ty.1 tz.1
            · obtain ⟨v, hv⟩ := Qk h2 hyz
              rw [← hv]
              refine (J1 v gx sx tx gz sz tz).trans ?_
              have := Zf gx sx tx ty v
              dsimp [Lg]; rw [if_pos ⟨rfl, rfl⟩]; linarith
          · obtain ⟨v, hv⟩ := Qk h1 hxy
            rw [← hv]
            refine (J1 v gx sx tx gz sz tz).trans ?_
            by_cases h2 : gy = gz ∧ sy = sz
            · rcases h2 with ⟨rfl, rfl⟩
              have := Zf gy sy tz ty v
              dsimp [Lg]; rw [if_pos ⟨rfl, rfl⟩, abs_sub_comm]; linarith
            · obtain ⟨w, hw⟩ := Qk h2 hyz
              have hve : L1 v gx sx tx.1 + L1 v gy sy ty.1 =
                  Lg (Sum.inr (gx, sx, tx)) (Sum.inr (gy, sy, ty)) := hv
              have hwe : L1 w gy sy ty.1 + L1 w gz sz tz.1 =
                  Lg (Sum.inr (gy, sy, ty)) (Sum.inr (gz, sz, tz)) := hw
              have hvw : v = w := by
                by_contra hne
                have hv1 : L1 v gy sy ty.1 < 1 := by
                  linarith [(Li v gx sx tx).1]
                have hw1 : L1 w gy sy ty.1 < 1 := by
                  linarith [(Li w gz sz tz).1]
                have hsum1 : 1 ≤ L1 v gy sy ty.1 + L1 w gy sy ty.1 := by
                  rcases (LJ v gy sy ty).mp hv1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
                  rcases (LJ w gy sy ty).mp hw1 with ⟨b, hb⟩ | ⟨b, hb⟩
                  · exact (hne (a.trans b.symm)).elim
                  · linarith
                  · linarith
                  · exact (hne (a.trans b.symm)).elim
                linarith [(Li v gx sx tx).1, (Li w gz sz tz).1]
              subst hvw; rw [← hwe]
              linarith [(Li v gy sy ty).1]
instance PX : MetricSpace Lk where
  dist := Lg
  dist_self := ZA
  dist_comm := PQ
  dist_triangle := Pq
  eq_of_dist_eq_zero := PB
def L7 (g : F2) (s : Fin 2) (t : uI) : Lk :=
  if h0 : t.1 = 0 then Sum.inl g
  else if h1 : t.1 = 1 then Sum.inl (g * FreeGroup.of s)
  else Sum.inr (g, s, ⟨t.1, e9_ t.2.1 (Ne.symm h0), e9_ t.2.2 h1⟩)
@[simp] theorem MN (g : F2) (s : Fin 2) : L7 g s 0 = Sum.inl g := by
  simp [L7]
@[simp] theorem Q8 (g : F2) (s : Fin 2) :
    L7 g s 1 = Sum.inl (g * FreeGroup.of s) := by
  have h0 : ((1 : uI) : ℝ) ≠ 0 := one_ne_zero
  have h1 : ((1 : uI) : ℝ) = 1 := rfl
  simp [L7, h0, h1]
theorem La (g : F2) (s : Fin 2) (t : JO) :
    L7 g s ⟨t.1, t.2.1.le, t.2.2.le⟩ = Sum.inr (g, s, t) := by
  simp [L7, t.2.1.ne', t.2.2.ne]
theorem JS (g : F2) (s : Fin 2) (t₁ t₂ : uI) :
    dist (L7 g s t₁) (L7 g s t₂) = |t₁.1 - t₂.1| := by
  have hne := ME g s
  by_cases a0 : t₁.1 = 0
  · simp only [L7, dif_pos a0]
    by_cases b0 : t₂.1 = 0
    · simp [a0, b0, dist, Lg]
    · by_cases b1 : t₂.1 = 1
      · simp [b0, b1, a0, dist, Lg, hne.symm]
      · simp [b0, b1, a0, abs_of_nonneg t₂.2.1, dist, Lg, L1]
  · by_cases a1 : t₁.1 = 1
    · simp only [L7, dif_neg a0, dif_pos a1]
      by_cases b0 : t₂.1 = 0
      · simp [b0, a1, dist, Lg, hne]
      · by_cases b1 : t₂.1 = 1
        · simp [b0, b1, a1, dist, Lg]
        · simp [b0, b1, a1, dist, Lg, L1, hne]; exact (abs_of_nonneg (by linarith [t₂.2.2])).symm
    · simp only [L7, dif_neg a0, dif_neg a1]
      by_cases b0 : t₂.1 = 0
      · simp [b0, abs_of_nonneg t₁.2.1, dist, Lg, L1]
      · by_cases b1 : t₂.1 = 1
        · simp [b0, b1, dist, Lg, L1, hne]; rw [abs_sub_comm]; exact (abs_of_nonneg (by linarith [t₁.2.2])).symm
        · simp [b0, b1, dist, Lg]
theorem LU (g : F2) (s : Fin 2) : Continuous (L7 g s) :=
  Metric.continuous_iff.mpr fun t ε hε => ⟨ε, hε, fun t' h => by rwa [JS]⟩
def QP (x : Lk) : Finset (F2 × Fin 2) :=
  match x with
  | Sum.inl v => {(v, 0), (v, 1), (v * (FreeGroup.of 0)⁻¹, 0), (v * (FreeGroup.of 1)⁻¹, 1)}
  | Sum.inr ⟨g, s, _⟩ => {(g, s)}
def Qs (x : Lk) : ℝ :=
  match x with
  | Sum.inl _ => 1 / 2
  | Sum.inr ⟨_, _, t⟩ => min t.1 (1 - t.1)
theorem Jf (x : Lk) : 0 < Qs x := by
  rcases x with _ | ⟨_, _, t⟩
  · norm_num [Qs]
  · exact lt_min t.2.1 (by linarith [t.2.2])
theorem QT (x : Lk) {y : Lk} (hy : dist y x < Qs x) :
    ∃ e ∈ QP x, y ∈ range (L7 e.1 e.2) := by
  rcases x with v | ⟨g, s, t⟩
  · have hy1 : Lg (Sum.inl v) y < 1 := by
      change dist (Sum.inl v) y < 1; rw [dist_comm]; exact hy.trans (by norm_num [Qs])
    rcases y with w | ⟨gy, sy, ty⟩
    · have hve : v = w := by dsimp [Lg] at hy1; split_ifs at hy1 with h; exact h; linarith
      subst hve; exact ⟨(v, 0), by simp [QP], 0, MN v 0⟩
    · rcases (LJ v gy sy ty).mp hy1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · refine ⟨(v, sy), ?_, ⟨ty.1, ty.2.1.le, ty.2.2.le⟩, La v sy ty⟩
        fin_cases sy <;> simp [QP]
      · refine ⟨(gy, sy), ?_, ⟨ty.1, ty.2.1.le, ty.2.2.le⟩, La gy sy ty⟩
        fin_cases sy <;> simp [QP]
  · have hlr : dist (Sum.inr (g, s, t)) y < min t.1 (1 - t.1) := by
      rw [dist_comm]; exact hy
    have hlt_t : dist (Sum.inr (g, s, t)) y < t.1 := hlr.trans_le (e1_ _ _)
    have hlt_1t : dist (Sum.inr (g, s, t)) y < 1 - t.1 := hlr.trans_le (e2_ _ _)
    rcases y with w | ⟨gy, sy, ty⟩
    · exfalso
      have h1 : L1 w g s t.1 < 1 := hlt_t.trans t.2.2
      rcases (LJ w g s t).mp h1 with ⟨_, he⟩ | ⟨_, he⟩
      · change L1 w g s t.1 < t.1 at hlt_t; linarith
      · change L1 w g s t.1 < 1 - t.1 at hlt_1t; linarith
    · by_cases he : g = gy ∧ s = sy
      · rcases he with ⟨rfl, rfl⟩
        exact ⟨(g, s), by simp [QP], ⟨ty.1, ty.2.1.le, ty.2.2.le⟩, La g s ty⟩
      · exfalso
        change Lg (Sum.inr (g, s, t)) (Sum.inr (gy, sy, ty)) < _ at hlt_t hlt_1t
        dsimp only [Lg] at hlt_t hlt_1t
        rw [if_neg he] at hlt_t hlt_1t
        have hmin : min (1 : ℝ) (min (t.1 + L1 g gy sy ty.1)
            ((1 - t.1) + L1 (g * FreeGroup.of s) gy sy ty.1)) ≥ min t.1 (1 - t.1) :=
          le_min (le_trans (e1_ _ _) t.2.2.le)
            (le_min ((e1_ _ _).trans (by linarith [(Li g gy sy ty).1]))
              ((e2_ _ _).trans
                (by linarith [(Li (g * FreeGroup.of s) gy sy ty).1])))
        linarith [lt_min hlt_t hlt_1t]
theorem ZP (U : Set Lk) :
    IsOpen U ↔ ∀ (g : F2) (s : Fin 2), IsOpen (L7 g s ⁻¹' U) := by
  refine ⟨fun h g s => h.preimage (LU g s), fun h => ?_⟩
  rw [Metric.isOpen_iff]
  intro x hxU
  let B : Set Lk := ⋃ e ∈ QP x, L7 e.1 e.2 '' ((L7 e.1 e.2 ⁻¹' U)ᶜ)
  have hBc : IsClosed B := (QP x).finite_toSet.isClosed_biUnion fun e _ =>
    ((isClosed_compl_iff.mpr (h e.1 e.2)).isCompact.image (LU e.1 e.2)).isClosed
  have hxB : x ∉ B := fun hb => by
    rcases d1_.mp hb with ⟨_, _, _, hnu, rfl⟩; exact hnu hxU
  obtain ⟨ε, hε, hdisj⟩ := Metric.isOpen_iff.mp hBc.isOpen_compl x hxB
  refine ⟨min ε (Qs x), lt_min hε (Jf x), fun y hyd => ?_⟩
  by_contra hyc
  obtain ⟨e, he, t, rfl⟩ := QT x (hyd.trans_le (e2_ _ _))
  exact hdisj (mB.mpr (hyd.trans_le (e1_ _ _))) (d1_.mpr ⟨e, he, t, hyc, rfl⟩)
def L2 {n : ℕ} (g : Fin n → F2) (α : Fin n → Option (Fin 2))
    (u : Fin n → uI) : Fin n → Lk :=
  fun i => match α i with
    | none => Sum.inl (g i)
    | some s => L7 (g i) s (u i)
theorem Q4 {n : ℕ} (g : Fin n → F2) (α : Fin n → Option (Fin 2)) :
    Continuous (L2 g α) := by
  refine cP fun i => ?_
  dsimp only [L2]
  cases α i with
  | none => exact cC
  | some s => exact (LU (g i) s).comp (cA i)
theorem Qr {n : ℕ} (x : Fin n → Lk) :
    ∃ (δ : ℝ) (cubes : Finset ((Fin n → F2) × (Fin n → Option (Fin 2)))),
      0 < δ ∧ ∀ y, dist y x < δ → ∃ c ∈ cubes, y ∈ range (L2 c.1 c.2) := by
  let δ : ℝ := fU.fold min (1 : ℝ) (fun i : Fin n => Qs (x i))
  have hδ_pos : 0 < δ := by
    have : ∀ s : Finset (Fin n),
        0 < s.fold min (1 : ℝ) (fun i => Qs (x i)) := fun s => by
      induction s using Finset.induction_on with
      | empty => norm_num
      | @insert i s hi ih => rw [Finset.fold_insert hi]; exact lt_min (Jf (x i)) ih
    exact this fU
  have hδ_le : ∀ i : Fin n, δ ≤ Qs (x i) := fun i =>
    LT fU (fun j => Qs (x j)) (fM i)
  let choices : Fin n → Finset (F2 × Fin 2) := fun i => QP (x i)
  let idxSet : Finset (∀ i : Fin n, F2 × Fin 2) := Fintype.piFinset choices
  let cubes : Finset ((Fin n → F2) × (Fin n → Option (Fin 2))) :=
    idxSet.image fun f => (fun i => (f i).1, fun i => some (f i).2)
  refine ⟨δ, cubes, hδ_pos, fun y hy => ?_⟩
  have hall : ∀ i : Fin n, ∃ e ∈ choices i, y i ∈ range (L7 e.1 e.2) := fun i =>
    QT (x i) ((dist_le_pi_dist y x i).trans_lt (hy.trans_le (hδ_le i)))
  choose f hf_mem hf_rng using hall
  choose u hu using hf_rng
  refine ⟨(fun i => (f i).1, fun i => some (f i).2),
    Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf_mem, rfl⟩, u, funext fun i => hu i⟩
theorem P3 {n : ℕ} (C : Set (Fin n → Lk)) :
    IsClosed C ↔ ∀ (g : Fin n → F2) (α : Fin n → Option (Fin 2)),
      IsClosed (L2 g α ⁻¹' C) := by
  refine ⟨fun h g α => h.preimage (Q4 g α), fun h => ?_⟩
  rw [← a3_, Metric.isOpen_iff]
  intro x hxnC
  obtain ⟨δ, cubes, hδ, hcov⟩ := Qr x
  let B : Set (Fin n → Lk) :=
    ⋃ c ∈ cubes, L2 c.1 c.2 '' (L2 c.1 c.2 ⁻¹' C)
  have hBc : IsClosed B := cubes.finite_toSet.isClosed_biUnion fun c _ =>
    ((h c.1 c.2).isCompact.image (Q4 c.1 c.2)).isClosed
  have hxB : x ∉ B := fun hb => by
    rcases d1_.mp hb with ⟨_, _, _, huC, rfl⟩; exact hxnC huC
  obtain ⟨ε, hε, hdisj⟩ := Metric.isOpen_iff.mp hBc.isOpen_compl x hxB
  refine ⟨min ε δ, lt_min hε hδ, fun y hyd hyC => ?_⟩
  obtain ⟨c, hc, u, rfl⟩ := hcov y (hyd.trans_le (e2_ _ _))
  exact hdisj (mB.mpr (hyd.trans_le (e1_ _ _))) (d1_.mpr ⟨c, hc, u, hyC, rfl⟩)
theorem Zp {n : ℕ} {S : Set (Fin n → Lk)} {Z : Type*}
    [TopologicalSpace Z] (f : S → Z)
    (hcube : ∀ (g : Fin n → F2) (α : Fin n → Option (Fin 2)),
      let D : Set (Fin n → uI) := L2 g α ⁻¹' S
      Continuous (fun u : D => f ⟨L2 g α u.1, u.2⟩)) :
    Continuous f := by
  rw [b8_]
  intro K hK
  rw [← a3_, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨δ, cubes, hδ, hcov⟩ := Qr x.1
  let B : Set S := ⋃ c ∈ cubes,
    {y : S | y.1 ∈ range (L2 c.1 c.2) ∧ y ∈ f ⁻¹' K}
  have hBc : IsClosed B := cubes.finite_toSet.isClosed_biUnion fun c _ => by
    let D : Set (Fin n → uI) := L2 c.1 c.2 ⁻¹' S
    let A : Set D := (fun u : D => f ⟨L2 c.1 c.2 u.1, u.2⟩) ⁻¹' K
    have hAc : IsClosed A := hK.preimage (hcube c.1 c.2)
    rw [← a3_, Metric.isOpen_iff]
    intro y hyn
    by_contra hball
    have hy : ∀ ε > 0, ∃ z : S, (z.1 ∈ range (L2 c.1 c.2) ∧ z ∈ f ⁻¹' K) ∧ dist z y < ε :=
      fun ε hε => by
        by_contra hno
        exact hball ⟨ε, hε, fun z hzd hzm => hno ⟨z, hzm, hzd⟩⟩
    apply hyn
    have hseq : ∀ k : ℕ, ∃ u : Fin n → uI,
        L2 c.1 c.2 u ∈ S ∧
        (∃ hs : L2 c.1 c.2 u ∈ S, f ⟨L2 c.1 c.2 u, hs⟩ ∈ K) ∧
        dist (L2 c.1 c.2 u) y.1 < 1 / ((k : ℝ) + 1) := fun k => by
      obtain ⟨z, ⟨⟨u, hu⟩, hfz⟩, hzd⟩ := hy (1 / ((k : ℝ) + 1)) (by positivity)
      have hzs : (⟨L2 c.1 c.2 u, hu.symm ▸ z.2⟩ : S) = z := sE hu
      exact ⟨u, hu.symm ▸ z.2, ⟨hu.symm ▸ z.2, by rw [hzs]; exact hfz⟩, by rw [hu]; exact hzd⟩
    choose u huS huf hud using hseq
    obtain ⟨u₀, _, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (fun k => mem_univ (u k))
    have hpy : L2 c.1 c.2 u₀ = y.1 := tendsto_nhds_unique
      ((Q4 c.1 c.2).continuousAt.tendsto.comp hlim)
      (Metric.tendsto_atTop.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun k hk => (hud (φ k)).trans (lt_of_le_of_lt ?_ hN)⟩
        have hle : N ≤ φ k := hk.trans (hφ.id_le k)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1))
    have hu₀D : u₀ ∈ D := by change L2 c.1 c.2 u₀ ∈ S; rw [hpy]; exact y.2
    let dseq : ℕ → D := fun k => ⟨u (φ k), huS (φ k)⟩
    have hdlim : Tendsto dseq atTop (𝓝 ⟨u₀, hu₀D⟩) := tendsto_subtype_rng.mpr hlim
    have hu₀A : (⟨u₀, hu₀D⟩ : D) ∈ A := hAc.mem_of_tendsto hdlim (k8_ fun k => by
      obtain ⟨_, hk⟩ := huf (φ k); exact hk)
    refine ⟨⟨u₀, hpy⟩, ?_⟩
    change f y ∈ K
    have heq : (⟨L2 c.1 c.2 u₀, hu₀D⟩ : S) = y := sE hpy
    rwa [← heq]
  let V : Set S := {y : S | dist y.1 x.1 < δ} ∩ Bᶜ
  refine ⟨V, fun y ⟨hyd, hnb⟩ hfy => ?_,
    (Metric.isOpen_ball.preimage cV).inter hBc.isOpen_compl,
    ⟨by simp [hδ], fun hxb => ?_⟩⟩
  · obtain ⟨c, hc, hyr⟩ := hcov y.1 hyd
    exact hnb (d1_.mpr ⟨c, hc, hyr, hfy⟩)
  · rcases d1_.mp hxb with ⟨_, _, _, hfx⟩; exact hx hfx
def f2Act (u : F2) : Lk → Lk
  | Sum.inl g => Sum.inl (u * g)
  | Sum.inr ⟨g, s, t⟩ => Sum.inr (u * g, s, t)
instance PW : MulAction F2 Lk where
  smul := f2Act
  one_smul x := by
    rcases x with g | ⟨g, s, t⟩
    · change Sum.inl (1 * g) = _; simp
    · change Sum.inr (1 * g, s, t) = _; simp
  mul_smul u v x := by
    rcases x with g | ⟨g, s, t⟩
    · change Sum.inl (u * v * g) = Sum.inl (u * (v * g)); rw [mul_assoc]
    · change Sum.inr (u * v * g, s, t) = Sum.inr (u * (v * g), s, t); rw [mul_assoc]
theorem Py (u : F2) (x y : Lk) : dist (u • x) (u • y) = dist x y := by
  have hv : ∀ v g s t, L1 (u * v) (u * g) s t = L1 v g s t :=
    fun v g s t => by simp [L1, mul_assoc]
  rcases x with v₁ | ⟨g₁, s₁, t₁⟩ <;> rcases y with v₂ | ⟨g₂, s₂, t₂⟩
  · change (if u * v₁ = u * v₂ then (0 : ℝ) else 1) = if v₁ = v₂ then 0 else 1; simp
  · exact hv v₁ g₂ s₂ t₂.1
  · exact hv v₂ g₁ s₁ t₁.1
  · change Lg (Sum.inr (u * g₁, s₁, t₁)) (Sum.inr (u * g₂, s₂, t₂)) =
      Lg (Sum.inr (g₁, s₁, t₁)) (Sum.inr (g₂, s₂, t₂))
    simp [Lg, hv, mul_assoc]
theorem Jl (u g : F2) (s : Fin 2) (t : uI) :
    u • L7 g s t = L7 (u * g) s t := by
  dsimp only [L7]
  split_ifs
  · rfl
  · change Sum.inl (u * (g * FreeGroup.of s)) = _; rw [mul_assoc]
  · rfl
theorem JF {u : F2} (hu : u ≠ 1) (x : Lk) :
    dist (u • x) x = 1 := by
  rcases x with v | ⟨g, s, t⟩
  · have hne : u * v ≠ v := fun h => hu (mul_right_cancel (h.trans (one_mul v).symm))
    change (if u * v = v then (0 : ℝ) else 1) = 1; rw [if_neg hne]
  · have hne : u * g ≠ g := fun h => hu (mul_right_cancel (h.trans (one_mul g).symm))
    have hne' : u * g * FreeGroup.of s ≠ g * FreeGroup.of s := fun h => hne (mul_right_cancel h)
    change Lg (Sum.inr (u * g, s, t)) (Sum.inr (g, s, t)) = 1
    dsimp only [Lg]
    rw [if_neg (fun h => hne h.1)]
    have hA : 1 ≤ t.1 + L1 (u * g) g s t.1 := by
      dsimp only [L1]; rw [if_neg hne]; split_ifs <;> linarith [t.2.1]
    have hB : 1 ≤ (1 - t.1) + L1 (u * g * FreeGroup.of s) g s t.1 := by
      dsimp only [L1]; rw [if_neg hne']; split_ifs <;> linarith [t.2.2]
    exact e7_ (le_min hA hB)
def QU : Lk → ℝ
  | Sum.inl g => (chi g : ℝ)
  | Sum.inr ⟨g, _, t⟩ => (chi g : ℝ) + t.1
theorem QG (g : F2) (s : Fin 2) (t : uI) :
    QU (L7 g s t) = (chi g : ℝ) + t.1 := by
  dsimp only [L7]
  split_ifs with h0 h1
  · simp [QU, h0]
  · simp [QU, h1, ZU, PO]
  · rfl
theorem Qe : Continuous QU := by
  rw [b9_]
  intro U hU
  rw [ZP]
  intro g s
  have : Continuous (fun t : uI => QU (L7 g s t)) := by
    simp only [QG]; exact cC.add cV
  exact hU.preimage this
theorem L01 (u : F2) (x : Lk) : QU (u • x) = (chi u : ℝ) + QU x := by
  rcases x with g | ⟨g, s, t⟩
  · change (chi (u * g) : ℝ) = (chi u : ℝ) + (chi g : ℝ); rw [ZU]; push_cast; rfl
  · change (chi (u * g) : ℝ) + t.1 = (chi u : ℝ) + ((chi g : ℝ) + t.1); rw [ZU]; push_cast; ring
def Z8 (n : ℕ) (x : Fin n → Lk) : ℝ := ∑ i : Fin n, QU (x i)
theorem Zg (n : ℕ) : Continuous (Z8 n) :=
  continuous_finsetSum _ fun i _ => Qe.comp (cA i)
abbrev M8 (n : ℕ) : Type := {x : Fin n → Lk // Z8 n x = 0}
instance JL (n : ℕ) :
    MulAction (g9_ n) (M8 n) where
  smul g x := ⟨fun i => g.1 i • x.1 i, by
    simp only [Z8, L01, fA]
    have hg : ∑ i : Fin n, (chi (g.1 i) : ℝ) = 0 := by
      exact_mod_cast (MB g.1).mp g.2
    rw [hg, zero_add]; exact x.2⟩
  one_smul x := sE (funext fun i => one_smul F2 (x.1 i))
  mul_smul g h x := sE (funext fun i => mul_smul (g.1 i) (h.1 i) (x.1 i))
theorem Pz {n : ℕ} (g : g9_ n) (x y : M8 n) :
    dist (g • x) (g • y) = dist x y := by
  refine le_antisymm
    ((dist_pi_le_iff dist_nonneg).mpr fun i =>
      (Py (g.1 i) (x.1 i) (y.1 i)).trans_le (dist_le_pi_dist x.1 y.1 i))
    ((dist_pi_le_iff dist_nonneg).mpr fun i =>
      (Py (g.1 i) (x.1 i) (y.1 i)).symm.trans_le (dist_le_pi_dist (g • x).1 (g • y).1 i))
theorem JH {n : ℕ} (g : g9_ n) :
    Continuous (fun x : M8 n => g • x) :=
  Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => by rwa [Pz]⟩
theorem QJ {n : ℕ} {g : g9_ n}
    (hg : g ≠ 1) (x : M8 n) : dist (g • x) x = 1 := by
  have hex : ∃ i : Fin n, g.1 i ≠ 1 := by
    by_contra hall; push Not at hall
    exact hg (sE (funext hall))
  obtain ⟨i₀, hi₀⟩ := hex
  refine le_antisymm ?_ ?_
  · exact (dist_pi_le_iff e0_).mpr fun i => Z5 _ _
  · exact (JF hi₀ (x.1 i₀)).symm.trans_le (dist_le_pi_dist (g • x).1 x.1 i₀)
def Zs (V : Set F2) : Set Lk :=
  {x | match x with
    | Sum.inl g => g ∈ V
    | Sum.inr ⟨g, s, _⟩ => g ∈ V ∧ g * FreeGroup.of s ∈ V}
open Classical in
theorem LR (V : Set F2) (g : F2) (s : Fin 2) :
    L7 g s ⁻¹' Zs V =
      if g ∈ V ∧ g * FreeGroup.of s ∈ V then univ
      else if g ∈ V then {0}
      else if g * FreeGroup.of s ∈ V then {1}
      else ∅ := by
  ext t
  have hmem : (t ∈ L7 g s ⁻¹' Zs V) ↔
      (if t.1 = 0 then g ∈ V else if t.1 = 1 then g * FreeGroup.of s ∈ V
        else g ∈ V ∧ g * FreeGroup.of s ∈ V) := by
    change (match L7 g s t with | Sum.inl v => v ∈ V | Sum.inr ⟨v, sv, _⟩ => _) ↔ _
    by_cases a0 : t.1 = 0
    · simp [L7, a0]
    · by_cases a1 : t.1 = 1 <;> simp [L7, a0, a1]
  rw [hmem]
  by_cases hg : g ∈ V <;> by_cases hgs : g * FreeGroup.of s ∈ V <;>
    by_cases h0 : t.1 = 0 <;> by_cases h1 : t.1 = 1
  all_goals try (exfalso; linarith)
  all_goals try (have ht0 : t = 0 := sE h0)
  all_goals try (have ht1 : t = 1 := sE h1)
  all_goals try (have hnt0 : t ≠ 0 := fun h => h0 (congrArg Subtype.val h))
  all_goals try (have hnt1 : t ≠ 1 := fun h => h1 (congrArg Subtype.val h))
  all_goals simp_all
def Zh (R : ℕ) : Set Lk := Zs {g | Lm g ≤ R}
theorem Pm (R : ℕ) : IsCompact (Zh R) := by
  have hfin : ({g : F2 | Lm g ≤ R} ×ˢ (univ : Set (Fin 2))).Finite :=
    (ZQ R).prod finite_univ
  have heq : Zh R =
      (Sum.inl '' {g : F2 | Lm g ≤ R}) ∪
        ⋃ p ∈ ({p : F2 × Fin 2 | Lm p.1 ≤ R ∧ Lm (p.1 * FreeGroup.of p.2) ≤ R}),
          range (L7 p.1 p.2) := by
    ext x; constructor
    · intro hx
      rcases x with g | ⟨g, s, t⟩
      · exact Or.inl ⟨g, hx, rfl⟩
      · exact Or.inr (d1_.mpr ⟨(g, s), hx,
          ⟨t.1, t.2.1.le, t.2.2.le⟩, La g s t⟩)
    · rintro (⟨g, hg, rfl⟩ | hx)
      · exact hg
      · rcases d1_.mp hx with ⟨⟨g, s⟩, ⟨h1, h2⟩, t, rfl⟩
        dsimp only [L7, Zh, Zs, d5_]
        split_ifs <;> simp [h1, h2]
  rw [heq]
  have hfin' : {p : F2 × Fin 2 | Lm p.1 ≤ R ∧ Lm (p.1 * FreeGroup.of p.2) ≤ R}.Finite :=
    hfin.subset fun p hp => ⟨hp.1, mem_univ p.2⟩
  exact (((ZQ R).image (Sum.inl : F2 → Lk)).isCompact).union
    (hfin'.isCompact_biUnion fun p _ => b7_ (LU p.1 p.2))
theorem Jg {C : Set Lk} (hC : IsCompact C) :
    ∃ R : ℕ, 1 ≤ R ∧ C ⊆ Zh R := by
  have hopen : ∀ R : ℕ, IsOpen {x : Lk | match x with
      | Sum.inl g => Lm g ≤ R
      | Sum.inr ⟨g, s, _⟩ => Lm g ≤ R + 1 ∧ Lm (g * FreeGroup.of s) ≤ R + 1} :=
    fun R => by
      rw [ZP]; intro g s
      by_cases h : Lm g ≤ R + 1 ∧ Lm (g * FreeGroup.of s) ≤ R + 1
      · have hsub : {t : uI | (t.1 = 0 → Lm g ≤ R) ∧
            (t.1 = 1 → Lm (g * FreeGroup.of s) ≤ R)} =
            (if Lm g ≤ R then univ else ({0} : Set uI)ᶜ) ∩
            (if Lm (g * FreeGroup.of s) ≤ R then univ else ({1} : Set uI)ᶜ) := by
          ext t; constructor
          · rintro ⟨h0, h1⟩; constructor
            · split_ifs with ha; exact mem_univ _; exact fun ht => ha (h0 (congrArg Subtype.val ht))
            · split_ifs with hb; exact mem_univ _; exact fun ht => hb (h1 (congrArg Subtype.val ht))
          · rintro ⟨ha, hb⟩; constructor
            · intro ht; split_ifs at ha with h'; exact h'; exact (ha (sE ht)).elim
            · intro ht; split_ifs at hb with h'; exact h'; exact (hb (sE ht)).elim
        have hpre_eq : L7 g s ⁻¹' {x : Lk | match x with
            | Sum.inl g => Lm g ≤ R
            | Sum.inr ⟨g, s, _⟩ => Lm g ≤ R + 1 ∧ Lm (g * FreeGroup.of s) ≤ R + 1} =
            {t : uI | (t.1 = 0 → Lm g ≤ R) ∧
              (t.1 = 1 → Lm (g * FreeGroup.of s) ≤ R)} := by
          ext t; dsimp [L7]
          split_ifs with h0 h1
          · simp [h0, show (0 : ℝ) ≠ 1 by norm_num]
          · simp [h1]
          · simp [h0, h1, h]
        rw [hpre_eq, hsub]
        exact IsOpen.inter (by split_ifs; exacts [isOpen_univ, isClosed_singleton.isOpen_compl])
          (by split_ifs; exacts [isOpen_univ, isClosed_singleton.isOpen_compl])
      · have hemp : L7 g s ⁻¹' {x : Lk | match x with
            | Sum.inl g => Lm g ≤ R
            | Sum.inr ⟨g, s, _⟩ => Lm g ≤ R + 1 ∧ Lm (g * FreeGroup.of s) ≤ R + 1} = ∅ := by
          ext t; simp only [d2_, d5_, mem_empty_iff_false, iff_false]
          have hbd := Jw g s
          dsimp only [L7]; split_ifs
          · intro hg; exact h ⟨by omega, by omega⟩
          · intro hgs; exact h ⟨by omega, by omega⟩
          · exact h
        rw [hemp]; exact isOpen_empty
  let U : ℕ → Set Lk := fun R => {x : Lk | match x with
    | Sum.inl g => Lm g ≤ R
    | Sum.inr ⟨g, s, _⟩ => Lm g ≤ R + 1 ∧ Lm (g * FreeGroup.of s) ≤ R + 1}
  have hcov : C ⊆ ⋃ R : ℕ, U R := fun x _ => mem_iUnion.mpr <| by
    rcases x with g | ⟨g, s, _⟩
    · exact ⟨Lm g, show Lm g ≤ Lm g from le_rfl⟩
    · exact ⟨max (Lm g) (Lm (g * FreeGroup.of s)), show _ ∧ _ from
        ⟨(e3_ _ _).trans (Nat.le_succ _), (e4_ _ _).trans (Nat.le_succ _)⟩⟩
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover U hopen hcov
  let R₀ : ℕ := F.fold max 1 id
  refine ⟨R₀ + 1, by omega, fun x hx => ?_⟩
  obtain ⟨R, hRF, hxR⟩ := d1_.mp (hF hx)
  have hRle : R ≤ R₀ := by
    have : ∀ s : Finset ℕ, R ∈ s → R ≤ s.fold max 1 id := fun s hs => by
      induction s using Finset.induction_on with
      | empty => exact False.elim (Finset.notMem_empty R hs)
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact e3_ _ _
        · exact (ih hs').trans (e4_ _ _)
    exact this F hRF
  rcases x with g | ⟨g, s, _⟩
  · change Lm g ≤ R at hxR; exact le_trans hxR (by omega)
  · change Lm g ≤ R + 1 ∧ _ at hxR
    exact ⟨le_trans hxR.1 (by omega), le_trans hxR.2 (by omega)⟩
def Ld (r : F2) : Set Lk := Zs (L8 r)
@[simp] theorem P8 : Ld 1 = univ := by
  ext x; rcases x with g | ⟨g, s, _⟩ <;> simp [Ld, Zs]
theorem Js (r : F2) : (Sum.inl r : Lk) ∈ Ld r :=
  QE r
def Zq (r : F2) : Set Lk := Ld r \ {Sum.inl r}
theorem Jj (r : F2) : Zq r ⊆ Ld r := diff_subset
theorem Pu (r : F2) : IsOpen (Zq r) := by
  rw [ZP]
  intro g s
  have hne := ME g s
  classical
  by_cases hboth : g ∈ L8 r ∧ g * FreeGroup.of s ∈ L8 r
  · have heq : L7 g s ⁻¹' Zq r =
        (if g = r then ({0} : Set uI)ᶜ else univ) ∩
        (if g * FreeGroup.of s = r then ({1} : Set uI)ᶜ else univ) := by
      ext t
      simp only [Zq, d2_, mem_diff, d4_]
      have hmem : L7 g s t ∈ Ld r := by
        have : t ∈ L7 g s ⁻¹' Ld r := by
          rw [Ld, LR, if_pos hboth]; exact mem_univ t
        exact this
      simp only [hmem, true_and, d3_]
      by_cases h0 : t.1 = 0
      · have ht0 : t = 0 := sE h0
        have ht1 : t ≠ 1 := fun h => by rw [h] at h0; norm_num at h0
        simp only [L7, dif_pos h0]
        by_cases hg : g = r <;> by_cases hgs : g * FreeGroup.of s = r <;>
          simp [hg, hgs, ht0, ht1]
      · by_cases h1 : t.1 = 1
        · have ht1 : t = 1 := sE h1
          have ht0 : t ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
          simp only [L7, dif_neg h0, dif_pos h1]
          by_cases hg : g = r <;> by_cases hgs : g * FreeGroup.of s = r <;>
            simp [hg, hgs, ht0, ht1]
        · have ht0 : t ≠ 0 := fun h => h0 (congrArg Subtype.val h)
          have ht1 : t ≠ 1 := fun h => h1 (congrArg Subtype.val h)
          simp only [L7, dif_neg h0, dif_neg h1]
          by_cases hg : g = r <;> by_cases hgs : g * FreeGroup.of s = r <;>
            simp [hg, hgs, ht0, ht1]
    rw [heq]
    exact IsOpen.inter (by split_ifs; exacts [isClosed_singleton.isOpen_compl, isOpen_univ])
      (by split_ifs; exacts [isClosed_singleton.isOpen_compl, isOpen_univ])
  · have hemp : L7 g s ⁻¹' Zq r = ∅ := by
      ext t; simp only [Zq, d2_, mem_diff, d4_,
        mem_empty_iff_false, iff_false, not_and, not_not]
      intro ht
      have htp : t ∈ L7 g s ⁻¹' Ld r := ht
      rw [Ld, LR, if_neg hboth] at htp
      by_cases hg : g ∈ L8 r
      · rw [if_pos hg] at htp
        have ht0 : t = 0 := mem_singleton_iff.mp htp; subst ht0; rw [MN]
        have hgr : g = r := by
          by_contra hgr
          exact hboth ⟨hg, by simpa [Mw] using QY r hg hgr (s, true)⟩
        rw [hgr]
      · rw [if_neg hg] at htp
        by_cases hgs : g * FreeGroup.of s ∈ L8 r
        · rw [if_pos hgs] at htp
          have ht1 : t = 1 := mem_singleton_iff.mp htp; subst ht1; rw [Q8]
          have hgsr : g * FreeGroup.of s = r := by
            by_contra hgsr
            have hback := QY r hgs hgsr (s, false)
            simp [Mw] at hback; exact hg hback
          rw [hgsr]
        · rw [if_neg hgs] at htp; exact False.elim htp
    rw [hemp]; exact isOpen_empty
theorem Jc {r₁ r₂ : F2} (hlen : Lm r₁ = Lm r₂)
    (hne : r₁ ≠ r₂) : Disjoint (Ld r₁) (Ld r₂) := by
  rw [d6_]
  have hv : ∀ g, g ∈ L8 r₁ → g ∈ L8 r₂ → False := fun g h1 h2 => by
    have ht1 : g.toWord.take (Lm r₁) = r₁.toWord := by
      rcases h1 with ⟨t, ht⟩; rw [← ht]; exact List.take_left
    have ht2 : g.toWord.take (Lm r₂) = r₂.toWord := by
      rcases h2 with ⟨t, ht⟩; rw [← ht]; exact List.take_left
    exact hne (FreeGroup.toWord_injective (ht1.symm.trans (hlen ▸ ht2)))
  intro x h1 h2
  rcases x with g | ⟨g, s, _⟩
  · exact hv g h1 h2
  · exact hv g h1.1 h2.1
theorem Jh {R : ℕ} {r : F2} (hr : Lm r = R + 1) :
    Disjoint (Ld r) (Zh R) := by
  rw [d6_]
  intro x h1 h2
  rcases x with g | ⟨g, s, _⟩
  · have : Lm r ≤ Lm g := h1.length_le
    change Lm g ≤ R at h2; omega
  · have a : Lm r ≤ Lm g := h1.1.length_le
    have b : Lm g ≤ R := h2.1; omega
theorem ZS (R : ℕ) {x : Lk}
    (hx : x ∉ Zh (R + 2)) :
    ∃ r : F2, Lm r = R + 1 ∧ x ∈ Zq r := by
  rcases x with g | ⟨g, s, t⟩
  · have hlen : R + 3 ≤ g.toWord.length := by
      change ¬ g.toWord.length ≤ R + 2 at hx; omega
    let r : F2 := FreeGroup.mk (g.toWord.take (R + 1))
    have hrw : r.toWord = g.toWord.take (R + 1) := ZK g (R + 1) (by omega)
    have hrl : Lm r = R + 1 := by simp [Lm, hrw, List.length_take]; omega
    have hgr : g ≠ r := fun he => by
      have : Lm g = Lm r := congrArg Lm he
      change g.toWord.length = Lm r at this; omega
    exact ⟨r, hrl, ⟨by change r.toWord <+: g.toWord; rw [hrw]; exact List.take_prefix _ _,
      fun h => hgr (Sum.inl.inj h)⟩⟩
  · have hnot : ¬ (Lm g ≤ R + 2 ∧ Lm (g * FreeGroup.of s) ≤ R + 2) := hx
    have hbd := Jw g s
    have hg_ge : R + 2 ≤ g.toWord.length := by change R + 2 ≤ Lm g; omega
    have hgs_ge : R + 2 ≤ (g * FreeGroup.of s).toWord.length := by
      change R + 2 ≤ Lm (g * FreeGroup.of s); omega
    let r : F2 := FreeGroup.mk (g.toWord.take (R + 1))
    have hrw : r.toWord = g.toWord.take (R + 1) := ZK g (R + 1) (by omega)
    have hrl : Lm r = R + 1 := by simp [Lm, hrw, List.length_take]; omega
    have hgp : g ∈ L8 r := by
      change r.toWord <+: g.toWord; rw [hrw]; exact List.take_prefix _ _
    have hgr : g ≠ r := fun he => by
      have : g.toWord.length = Lm r := congrArg Lm he; omega
    have hgsp : g * FreeGroup.of s ∈ L8 r := by
      simpa [Mw] using QY r hgp hgr (s, true)
    exact ⟨r, hrl, ⟨⟨hgp, hgsp⟩, by simp⟩⟩
def Jm (v : F2) (a : Fin 2 × Bool) (t : uI) : Lk :=
  if a.2 then L7 v a.1 t else L7 (v * (FreeGroup.of a.1)⁻¹) a.1 (unitInterval.symm t)
theorem Po (v : F2) (a : Fin 2 × Bool) : Continuous (Jm v a) := by
  unfold Jm; split_ifs
  · exact LU v a.1
  · exact (LU _ a.1).comp unitInterval.continuous_symm
theorem JT (v : F2) (a : Fin 2 × Bool) : Jm v a 0 = Sum.inl v := by
  rcases a with ⟨s, b⟩; cases b <;> simp [Jm]
theorem L00 (v : F2) (a : Fin 2 × Bool) : Jm v a 1 = Sum.inl (v * Mw a) := by
  rcases a with ⟨s, b⟩; cases b <;> simp [Jm, Mw]
theorem JU {r v : F2} {a : Fin 2 × Bool}
    (hv : v ∈ L8 r) (hva : v * Mw a ∈ L8 r) (t : uI) :
    Jm v a t ∈ Ld r := by
  rcases a with ⟨s, b⟩; cases b
  · simp only [Mw, Bool.false_eq_true, ite_false] at hva
    change L7 (v * (FreeGroup.of s)⁻¹) s (unitInterval.symm t) ∈ Ld r
    have hboth : v * (FreeGroup.of s)⁻¹ ∈ L8 r ∧
        v * (FreeGroup.of s)⁻¹ * FreeGroup.of s ∈ L8 r := ⟨hva, by simpa using hv⟩
    have : unitInterval.symm t ∈ L7 (v * (FreeGroup.of s)⁻¹) s ⁻¹' Ld r := by
      rw [Ld, LR, if_pos hboth]; exact mem_univ _
    exact this
  · simp only [Mw, ite_true] at hva
    change L7 v s t ∈ Ld r
    have : t ∈ L7 v s ⁻¹' Ld r := by
      rw [Ld, LR, if_pos ⟨hv, hva⟩]; exact mem_univ _
    exact this
def MQ (L : List (Fin 2 × Bool)) (m : ℕ) (u : ℝ) : Lk :=
  let j : ℕ := Nat.floor (max 0 u)
  let f : ℝ := max 0 u - (j : ℝ)
  if hlt : m + j < L.length then
    Jm (FreeGroup.mk (L.take (m + j))) (L[m + j]'hlt)
      ⟨min 1 (max 0 f), by positivity, e1_ _ _⟩
  else
    Sum.inl (FreeGroup.mk (L.take (m + j)))
theorem JW {L₁ L₂ : List (Fin 2 × Bool)} (hp : L₁ <+: L₂) (m : ℕ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : m + u ≤ (L₁.length : ℝ)) :
    MQ L₁ m u = MQ L₂ m u := by
  unfold MQ
  simp only [e6_ hu0]
  let j : ℕ := Nat.floor u
  have hj_le : (j : ℝ) ≤ u := Nat.floor_le hu0
  have hmj_le : m + j ≤ L₁.length := by
    exact_mod_cast (show (m : ℝ) + (j : ℝ) ≤ (L₁.length : ℝ) by linarith)
  have htake : L₂.take (m + j) = L₁.take (m + j) := by rcases hp with ⟨t, rfl⟩; exact List.take_append_of_le_length hmj_le
  by_cases hlt : m + j < L₁.length
  · have hlt2 : m + j < L₂.length := lt_of_lt_of_le hlt hp.length_le
    rw [dif_pos hlt, dif_pos hlt2, htake]
    have hget : L₂[m + j]'hlt2 = L₁[m + j]'hlt := (hp.getElem hlt).symm
    rw [hget]
  · have heq : m + j = L₁.length := by omega
    have hu_eq : u = (j : ℝ) := le_antisymm
      (by
        have : (m : ℝ) + (j : ℝ) = (L₁.length : ℝ) := by exact_mod_cast heq
        linarith) hj_le
    have hf0 : min (1 : ℝ) (max 0 (u - (j : ℝ))) = 0 := by simp [hu_eq]
    rw [dif_neg hlt]
    split_ifs with hlt2
    · have ht0 : (⟨min 1 (max 0 (u - (j : ℝ))), by positivity, e1_ _ _⟩ :
          uI) = 0 := sE hf0
      rw [ht0, JT, htake]
    · rw [htake]
theorem ZZ (L : List (Fin 2 × Bool)) (m j : ℕ) (hlt : m + j < L.length)
    (t : uI) :
    MQ L m ((j : ℝ) + t.1) =
      Jm (FreeGroup.mk (L.take (m + j))) (L[m + j]'hlt) t := by
  have hu0 : 0 ≤ (j : ℝ) + t.1 := g3_ (Nat.cast_nonneg j) t.2.1
  by_cases ht1 : t.1 < 1
  · have hfl : Nat.floor ((j : ℝ) + t.1) = j :=
      Nat.floor_eq_iff hu0 |>.mpr ⟨by linarith [t.2.1], by linarith⟩
    dsimp only [MQ]
    simp only [e6_ hu0, hfl, dif_pos hlt]
    congr 1; apply sE
    simp [e6_ t.2.1, e8_ t.2.2]
  · have hte : t = 1 := sE (le_antisymm t.2.2 (not_lt.mp ht1))
    subst hte
    have h1r : ((1 : uI) : ℝ) = 1 := rfl
    have hfl : Nat.floor ((j : ℝ) + (1 : ℝ)) = j + 1 := by
      exact_mod_cast (Nat.floor_natCast (j + 1))
    have htake1 : FreeGroup.mk (L.take (m + (j + 1))) =
        FreeGroup.mk (L.take (m + j)) * Mw (L[m + j]'hlt) := by
      rw [show m + (j + 1) = (m + j) + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem hlt, Option.toList_some, ← FreeGroup.mul_mk, ZB]
    dsimp only [MQ]
    simp only [h1r, e6_ (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1), hfl]
    have hf0 : min (1 : ℝ) (max 0 ((j : ℝ) + 1 - ((j + 1 : ℕ) : ℝ))) = 0 := by
      push_cast; simp
    rw [L00, ← htake1]
    split_ifs with hlt2
    · rw [← JT (FreeGroup.mk (L.take (m + (j + 1)))) (L[m + (j + 1)]'hlt2)]; congr 1; exact sE hf0
    · rfl
theorem Z9 (L : List (Fin 2 × Bool)) (m : ℕ) (hm : m ≤ L.length) :
    ContinuousOn (MQ L m) (Icc 0 ((L.length - m : ℕ) : ℝ)) := by
  let k : ℕ := L.length - m
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have h0 : ((L.length - m : ℕ) : ℝ) = 0 := by change (k : ℝ) = 0; simp [hk0]
    rw [h0, Icc_self]; exact continuousOn_singleton _ _
  · rw [mP]
    let S : Fin k → Set (Icc (0 : ℝ) (k : ℝ)) :=
      fun j => {u | (j.1 : ℝ) ≤ u.1 ∧ u.1 ≤ (j.1 : ℝ) + 1}
    refine LO (S := S)
      (fun j => (a1_ cC cV).inter
        (a1_ cV cC))
      (fun u => ?_)
      (fun j => ?_)
    · by_cases hlt : u.1 < (k : ℝ)
      · let j0 : ℕ := Nat.floor u.1
        have hjlt : j0 < k := (Nat.floor_lt u.2.1).mpr hlt
        exact ⟨⟨j0, hjlt⟩, Nat.floor_le u.2.1, (Nat.lt_floor_add_one u.1).le⟩
      · have hue : u.1 = (k : ℝ) := le_antisymm u.2.2 (not_lt.mp hlt)
        refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
        · have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          linarith
        · have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            exact_mod_cast (show k - 1 + 1 = k by omega)
          linarith
    · rw [mP]
      have hlt : m + j.1 < L.length := by omega
      refine ((Po (FreeGroup.mk (L.take (m + j.1))) (L[m + j.1]'hlt)).comp
        (((cV.comp cV).sub cC).subtype_mk
          fun x => ⟨sub_nonneg.mpr x.2.1, sub_le_iff_le_add'.mpr x.2.2⟩)).congr fun x => ?_
      have heq : (j.1 : ℝ) + (x.1.1 - (j.1 : ℝ)) = x.1.1 := by ring
      simpa [heq] using (ZZ L m j.1 hlt
        ⟨x.1.1 - (j.1 : ℝ), by linarith [x.2.1], by linarith [x.2.2]⟩).symm
theorem QN (r g : F2) (hg : g ∈ L8 r)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ ((g.toWord.length - r.toWord.length : ℕ) : ℝ)) :
    MQ g.toWord r.toWord.length u ∈ Ld r := by
  have hm : r.toWord.length ≤ g.toWord.length := hg.length_le
  unfold MQ
  simp only [e6_ hu0]
  let j : ℕ := Nat.floor u
  have hmj : r.toWord.length + j ≤ g.toWord.length := by
    have : (j : ℝ) ≤ ((g.toWord.length - r.toWord.length : ℕ) : ℝ) := (Nat.floor_le hu0).trans hu1
    have hjn : j ≤ g.toWord.length - r.toWord.length := by exact_mod_cast this
    omega
  have htk_r : g.toWord.take r.toWord.length = r.toWord := by
    rcases hg with ⟨t, ht⟩; rw [← ht]; exact List.take_left
  have hv : FreeGroup.mk (g.toWord.take (r.toWord.length + j)) ∈ L8 r := by
    change r.toWord <+: _; rw [ZK g _ hmj]
    exact ⟨(g.toWord.drop r.toWord.length).take j, by have hta := List.take_add (l := g.toWord) (i := r.toWord.length) (j := j); rw [htk_r] at hta; exact hta.symm⟩
  split_ifs with hlt
  · have hva : FreeGroup.mk (g.toWord.take (r.toWord.length + j)) *
        Mw (g.toWord[r.toWord.length + j]'hlt) ∈ L8 r := by
      have htake1 : FreeGroup.mk (g.toWord.take (r.toWord.length + j + 1)) =
          FreeGroup.mk (g.toWord.take (r.toWord.length + j)) *
            Mw (g.toWord[r.toWord.length + j]'hlt) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          ← FreeGroup.mul_mk, ZB]
      change r.toWord <+: _; rw [← htake1, ZK g _ (Nat.succ_le_of_lt hlt)]
      have hsp : r.toWord.length + j + 1 = r.toWord.length + (j + 1) := by omega
      exact ⟨(g.toWord.drop r.toWord.length).take (j + 1), by have hta := List.take_add (l := g.toWord) (i := r.toWord.length) (j := j + 1); rw [htk_r, ← hsp] at hta; exact hta.symm⟩
    exact JU hv hva _
  · exact hv
def Mz (r : F2) : Lk → ℝ
  | Sum.inl g => ((g.toWord.length - r.toWord.length : ℕ) : ℝ)
  | Sum.inr ⟨g, s, t⟩ =>
      if g.toWord.length < (g * FreeGroup.of s).toWord.length then
        ((g.toWord.length - r.toWord.length : ℕ) : ℝ) + t.1
      else
        (((g * FreeGroup.of s).toWord.length - r.toWord.length : ℕ) : ℝ) + (1 - t.1)
def LV (x : Lk) : List (Fin 2 × Bool) :=
  match x with
  | Sum.inl g => g.toWord
  | Sum.inr ⟨g, s, _⟩ =>
      if g.toWord.length < (g * FreeGroup.of s).toWord.length then
        (g * FreeGroup.of s).toWord
      else g.toWord
theorem PG (r g : F2) (s : Fin 2) (hg : g ∈ L8 r)
    (hgs : g * FreeGroup.of s ∈ L8 r) (τ t : uI) :
    MQ (LV (L7 g s t)) r.toWord.length
        ((1 - τ.1) * Mz r (L7 g s t)) =
      if g.toWord.length < (g * FreeGroup.of s).toWord.length then
        MQ (g * FreeGroup.of s).toWord r.toWord.length
          ((1 - τ.1) * (((g.toWord.length - r.toWord.length : ℕ) : ℝ) + t.1))
      else
        MQ g.toWord r.toWord.length
          ((1 - τ.1) * ((((g * FreeGroup.of s).toWord.length - r.toWord.length : ℕ) : ℝ) +
            (1 - t.1))) := by
  have hm_g : r.toWord.length ≤ g.toWord.length := hg.length_le
  have hm_gs : r.toWord.length ≤ (g * FreeGroup.of s).toWord.length := hgs.length_le
  have h1τ : 0 ≤ 1 - τ.1 ∧ 1 - τ.1 ≤ 1 := ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩
  rcases Za g s with hfwd | hbwd
  · have hlt : g.toWord.length < (g * FreeGroup.of s).toWord.length := by
      rw [hfwd, k4_, k5_]; omega
    rw [if_pos hlt]
    dsimp only [L7]
    split_ifs with h0 h1
    · simp only [LV, Mz, h0, add_zero]
      exact JW ⟨[(s, true)], hfwd.symm⟩ r.toWord.length (g0_ h1τ.1 (Nat.cast_nonneg _)) (by
        have hle : (1 - τ.1) * ((g.toWord.length - r.toWord.length : ℕ) : ℝ) ≤
            ((g.toWord.length - r.toWord.length : ℕ) : ℝ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg _) h1τ.2
        have : (r.toWord.length : ℝ) + ((g.toWord.length - r.toWord.length : ℕ) : ℝ) =
            g.toWord.length := by exact_mod_cast Nat.add_sub_of_le hm_g
        linarith)
    · simp only [LV, Mz, h1]
      congr 2
      have : (g * FreeGroup.of s).toWord.length - r.toWord.length =
          (g.toWord.length - r.toWord.length) + 1 := by
        rw [hfwd, k4_, k5_]; omega
      rw [this]; push_cast; rfl
    · simp only [LV, Mz, if_pos hlt]
  · have hlt : ¬ g.toWord.length < (g * FreeGroup.of s).toWord.length := by
      rw [hbwd, k4_, k5_]; omega
    rw [if_neg hlt]
    dsimp only [L7]
    split_ifs with h0 h1
    · simp only [LV, Mz, h0, sub_zero]
      congr 2
      have : g.toWord.length - r.toWord.length =
          ((g * FreeGroup.of s).toWord.length - r.toWord.length) + 1 := by
        rw [hbwd, k4_, k5_]; omega
      rw [this]; push_cast; rfl
    · simp only [LV, Mz, h1, sub_self, add_zero]
      exact JW ⟨[(s, false)], hbwd.symm⟩ r.toWord.length (g0_ h1τ.1 (Nat.cast_nonneg _)) (by
        have hle : (1 - τ.1) * (((g * FreeGroup.of s).toWord.length - r.toWord.length : ℕ) : ℝ) ≤
            (((g * FreeGroup.of s).toWord.length - r.toWord.length : ℕ) : ℝ) :=
          mul_le_of_le_one_left (Nat.cast_nonneg _) h1τ.2
        have : (r.toWord.length : ℝ) +
            (((g * FreeGroup.of s).toWord.length - r.toWord.length : ℕ) : ℝ) =
            (g * FreeGroup.of s).toWord.length := by exact_mod_cast Nat.add_sub_of_le hm_gs
        linarith)
    · simp only [LV, Mz, if_neg hlt]
theorem Ji (r : F2) : ContractibleSpace (Ld r) := by
  let m : ℕ := r.toWord.length
  have hmem : ∀ (τ : uI) (x : Ld r),
      MQ (LV x.1) m ((1 - τ.1) * Mz r x.1) ∈ Ld r := by
    intro τ ⟨x, hx⟩
    have h1τ : 0 ≤ 1 - τ.1 ∧ 1 - τ.1 ≤ 1 := ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩
    rcases x with g | ⟨g, s, t⟩
    · exact QN r g hx (g0_ h1τ.1 (Nat.cast_nonneg _))
        (mul_le_of_le_one_left (Nat.cast_nonneg _) h1τ.2)
    · rcases hx with ⟨hg, hgs⟩
      dsimp only [LV, Mz]
      rcases Za g s with hfwd | hbwd
      · have hlt : g.toWord.length < (g * FreeGroup.of s).toWord.length := by
          rw [hfwd, k4_, k5_]; omega
        rw [if_pos hlt, if_pos hlt]
        refine QN r (g * FreeGroup.of s) hgs (g0_ h1τ.1 (g3_ (Nat.cast_nonneg _) t.2.1.le)) ?_
        have hlen : ((g * FreeGroup.of s).toWord.length - m : ℕ) = (g.toWord.length - m) + 1 := by
          have := hg.length_le; rw [hfwd, k4_, k5_]; omega
        have hle1 : ((g.toWord.length - m : ℕ) : ℝ) + t.1 ≤
            (((g * FreeGroup.of s).toWord.length - m : ℕ) : ℝ) := by
          rw [hlen]; push_cast; linarith [t.2.2]
        exact (mul_le_of_le_one_left (by have : (0 : ℝ) ≤ ((g.toWord.length - m : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (((g * FreeGroup.of s).toWord.length - m : ℕ) : ℝ) := Nat.cast_nonneg _; linarith [t.2.1, t.2.2]) h1τ.2).trans hle1
      · have hlt : ¬ g.toWord.length < (g * FreeGroup.of s).toWord.length := by
          rw [hbwd, k4_, k5_]; omega
        rw [if_neg hlt, if_neg hlt]
        refine QN r g hg (g0_ h1τ.1 (g3_ (Nat.cast_nonneg _) (by linarith [t.2.2]))) ?_
        have hlen : (g.toWord.length - m : ℕ) =
            ((g * FreeGroup.of s).toWord.length - m) + 1 := by
          have := hgs.length_le; rw [hbwd, k4_, k5_]; omega
        have hle1 : (((g * FreeGroup.of s).toWord.length - m : ℕ) : ℝ) + (1 - t.1) ≤
            ((g.toWord.length - m : ℕ) : ℝ) := by
          rw [hlen]; push_cast; linarith [t.2.1]
        exact (mul_le_of_le_one_left (by have : (0 : ℝ) ≤ ((g.toWord.length - m : ℕ) : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤ (((g * FreeGroup.of s).toWord.length - m : ℕ) : ℝ) := Nat.cast_nonneg _; linarith [t.2.1, t.2.2]) h1τ.2).trans hle1
  let H : uI × Ld r → Ld r :=
    fun p => ⟨MQ (LV p.2.1) m ((1 - p.1.1) * Mz r p.2.1), hmem p.1 p.2⟩
  have hH_edge : ∀ (g : F2) (s : Fin 2) (hg : g ∈ L8 r)
      (hgs : g * FreeGroup.of s ∈ L8 r),
      Continuous (fun p : uI × uI =>
        MQ (LV (L7 g s p.2)) m
          ((1 - p.1.1) * Mz r (L7 g s p.2))) := by
    intro g s hg hgs
    have hfun : (fun p : uI × uI =>
        MQ (LV (L7 g s p.2)) m
          ((1 - p.1.1) * Mz r (L7 g s p.2))) = _ :=
      funext fun p => PG r g s hg hgs p.1 p.2
    rw [hfun]
    rcases Za g s with hfwd | hbwd
    · have hlt : g.toWord.length < (g * FreeGroup.of s).toWord.length := by
        rw [hfwd, k4_, k5_]; omega
      simp only [if_pos hlt]
      have hlen : ((g * FreeGroup.of s).toWord.length - m : ℕ) = (g.toWord.length - m) + 1 := by
        have := hg.length_le; rw [hfwd, k4_, k5_]; omega
      refine (Z9 (g * FreeGroup.of s).toWord m hgs.length_le).comp_continuous
        ((cC.sub (cV.comp cF)).mul
          (cC.add (cV.comp cN))) fun p =>
        ⟨g0_ (by linarith [p.1.2.2]) (g3_ (Nat.cast_nonneg _) p.2.2.1), ?_⟩
      refine (mul_le_of_le_one_left (g3_ (Nat.cast_nonneg _) p.2.2.1) (by linarith [p.1.2.1])).trans ?_
      change ((g.toWord.length - m : ℕ) : ℝ) + p.2.1 ≤
        (((g * FreeGroup.of s).toWord.length - m : ℕ) : ℝ)
      rw [hlen]; push_cast; linarith [p.2.2.2]
    · have hlt : ¬ g.toWord.length < (g * FreeGroup.of s).toWord.length := by
        rw [hbwd, k4_, k5_]; omega
      simp only [if_neg hlt]
      have hlen : (g.toWord.length - m : ℕ) =
          ((g * FreeGroup.of s).toWord.length - m) + 1 := by
        have := hgs.length_le; rw [hbwd, k4_, k5_]; omega
      refine (Z9 g.toWord m hg.length_le).comp_continuous
        ((cC.sub (cV.comp cF)).mul
          (cC.add (cC.sub
            (cV.comp cN)))) fun p =>
        ⟨g0_ (by linarith [p.1.2.2]) (by linarith [p.2.2.2]), ?_⟩
      refine (mul_le_of_le_one_left (by linarith [p.2.2.2]) (by linarith [p.1.2.1])).trans ?_
      change (((g * FreeGroup.of s).toWord.length - m : ℕ) : ℝ) + (1 - p.2.1) ≤
        ((g.toWord.length - m : ℕ) : ℝ)
      rw [hlen]; push_cast; linarith [p.2.2.1]
  have hH_cont : Continuous H := by
    rw [b8_]
    intro K hK
    rw [← a3_, isOpen_iff_forall_mem_open]
    intro ⟨τ₀, x₀⟩ hx₀
    let δ : ℝ := Qs x₀.1
    have hδ : 0 < δ := Jf x₀.1
    classical
    let goodE : Finset (F2 × Fin 2) := (QP x₀.1).filter fun e =>
      e.1 ∈ L8 r ∧ e.1 * FreeGroup.of e.2 ∈ L8 r
    let B : Set (uI × Ld r) :=
      ({p | p.2.1 = x₀.1} ∩ H ⁻¹' K) ∪
      ⋃ e ∈ goodE, {p | p.2.1 ∈ range (L7 e.1 e.2) ∧ p ∈ H ⁻¹' K}
    have hB0 : IsClosed ({p : uI × Ld r | p.2.1 = x₀.1} ∩ H ⁻¹' K) := by
      have hc0 : Continuous (fun τ : uI => H (τ, x₀)) := by
        rcases hx : x₀.1 with g | ⟨g, s, t⟩
        · have hg : g ∈ L8 r := by have h2 := x₀.2; rwa [hx] at h2
          refine Continuous.subtype_mk ?_ _
          simp only [hx, LV, Mz]
          exact (Z9 g.toWord m hg.length_le).comp_continuous
            ((cC.sub cV).mul cC) fun τ =>
            ⟨g0_ (by linarith [τ.2.2]) (Nat.cast_nonneg _),
              mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [τ.2.1])⟩
        · obtain ⟨hg, hgs⟩ : g ∈ L8 r ∧ g * FreeGroup.of s ∈ L8 r := by have h2 := x₀.2; rwa [hx] at h2
          refine Continuous.subtype_mk ?_ _
          have heq := La g s t
          exact ((hH_edge g s hg hgs).comp
            (cI.prodMk (cC : Continuous fun _ : uI =>
              (⟨t.1, t.2.1.le, t.2.2.le⟩ : uI)))).congr fun τ => by
            change MQ (LV (L7 g s ⟨t.1, t.2.1.le, t.2.2.le⟩)) m ((1 - τ.1) * Mz r (L7 g s ⟨t.1, t.2.1.le, t.2.2.le⟩)) = _; rw [heq, ← hx]
      have himg : ({p : uI × Ld r | p.2.1 = x₀.1} ∩ H ⁻¹' K) =
          (fun τ : uI => (τ, x₀)) '' ((fun τ => H (τ, x₀)) ⁻¹' K) := by
        ext ⟨τ, y⟩; constructor
        · rintro ⟨hy, hK'⟩
          have hye : y = x₀ := sE hy; subst hye; exact ⟨τ, hK', rfl⟩
        · rintro ⟨τ', hK', hpeq⟩
          rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩; exact ⟨rfl, hK'⟩
      rw [himg]
      exact ((hK.preimage hc0).isCompact.image
        (cI.prodMk cC)).isClosed
    have hBe : ∀ e ∈ goodE,
        IsClosed {p : uI × Ld r |
          p.2.1 ∈ range (L7 e.1 e.2) ∧ p ∈ H ⁻¹' K} := fun e he => by
      obtain ⟨hg, hgs⟩ := (fF.mp he).2
      let emb : uI × uI → uI × Ld r :=
        fun q => (q.1, ⟨L7 e.1 e.2 q.2, by
          have : q.2 ∈ L7 e.1 e.2 ⁻¹' Ld r := by
            rw [Ld, LR, if_pos ⟨hg, hgs⟩]; exact mem_univ _
          exact this⟩)
      have hemb_c : Continuous emb := cF.prodMk
        (((LU e.1 e.2).comp cN).subtype_mk _)
      have hHe_c : Continuous (H ∘ emb) := (hH_edge e.1 e.2 hg hgs).subtype_mk _
      have himg : {p : uI × Ld r |
          p.2.1 ∈ range (L7 e.1 e.2) ∧ p ∈ H ⁻¹' K} = emb '' ((H ∘ emb) ⁻¹' K) := by
        ext ⟨τ, y⟩; constructor
        · rintro ⟨⟨t, ht⟩, hK'⟩
          have hpe : emb (τ, t) = (τ, y) := Prod.ext rfl (sE ht)
          exact ⟨(τ, t), by simpa [Function.comp, hpe] using hK', hpe⟩
        · rintro ⟨⟨τ', t⟩, hK', hpe⟩
          rw [← hpe]; exact ⟨⟨t, rfl⟩, hK'⟩
      rw [himg]
      exact ((hK.preimage hHe_c).isCompact.image hemb_c).isClosed
    have hBc : IsClosed B := hB0.union (goodE.finite_toSet.isClosed_biUnion hBe)
    let V : Set (uI × Ld r) := {p | dist p.2.1 x₀.1 < δ} ∩ Bᶜ
    refine ⟨V, fun ⟨τ, y⟩ ⟨hyd, hnb⟩ hfK => hnb ?_,
      (Metric.isOpen_ball.preimage
        (cV.comp cN)).inter hBc.isOpen_compl,
      ⟨by simp [hδ], fun hb => ?_⟩⟩
    · by_cases hye : y.1 = x₀.1
      · exact Or.inl ⟨hye, hfK⟩
      · obtain ⟨e, he, t, ht⟩ := QT x₀.1 hyd
        have hgood : e.1 ∈ L8 r ∧ e.1 * FreeGroup.of e.2 ∈ L8 r := by
          rcases hx : x₀.1 with v | ⟨g, s, tx⟩
          · have hv : v ∈ L8 r := by have h2 := x₀.2; rwa [hx] at h2
            have hyr : y.1 ∈ Ld r := y.2
            rw [← ht] at hyr
            have hnot01 : (e.1 = v → t.1 ≠ 0) ∧ (e.1 * FreeGroup.of e.2 = v → t.1 ≠ 1) :=
              ⟨fun h1 h0 => hye (by rw [← ht, show t = 0 from sE h0, MN, h1, hx]),
                fun h1 h1t => hye (by rw [← ht, show t = 1 from sE h1t, Q8, h1, hx])⟩
            rw [hx] at he; simp only [QP, Finset.mem_insert, d8_] at he
            rcases he with rfl | rfl | rfl | rfl
            · refine ⟨hv, ?_⟩; dsimp [L7] at hyr
              split_ifs at hyr with a0 a1
              · exact (hnot01.1 rfl a0).elim
              · exact hyr
              · exact hyr.2
            · refine ⟨hv, ?_⟩; dsimp [L7] at hyr
              split_ifs at hyr with a0 a1
              · exact (hnot01.1 rfl a0).elim
              · exact hyr
              · exact hyr.2
            · refine ⟨?_, by simpa using hv⟩; dsimp [L7] at hyr
              split_ifs at hyr with a0 a1
              · exact hyr
              · exact (hnot01.2 (by simp) a1).elim
              · exact hyr.1
            · refine ⟨?_, by simpa using hv⟩; dsimp [L7] at hyr
              split_ifs at hyr with a0 a1
              · exact hyr
              · exact (hnot01.2 (by simp) a1).elim
              · exact hyr.1
          · rw [hx] at he; simp only [QP, d8_] at he
            subst he; have h2 := x₀.2; rwa [hx] at h2
        exact Or.inr (d1_.mpr
          ⟨e, fF.mpr ⟨he, hgood⟩, ⟨t, ht⟩, hfK⟩)
    · rcases hb with ⟨_, hK'⟩ | hb'
      · exact hx₀ hK'
      · rcases d1_.mp hb' with ⟨_, _, _, hK'⟩; exact hx₀ hK'
  have hH0 : ∀ x : Ld r, H (0, x) = x := fun ⟨x, hx⟩ => sE <| by
    have h0r : ((0 : uI) : ℝ) = 0 := rfl
    rcases x with g | ⟨g, s, t⟩
    · change MQ g.toWord m ((1 - 0) * ((g.toWord.length - m : ℕ) : ℝ)) = Sum.inl g
      rw [sub_zero, one_mul]
      unfold MQ
      simp only [e6_ (Nat.cast_nonneg _), Nat.floor_natCast]
      rw [
        dif_neg (by have := hx.length_le; omega),
        show m + (g.toWord.length - m) = g.toWord.length from Nat.add_sub_of_le hx.length_le,
        List.take_length, b0_]
    · rcases hx with ⟨hg, hgs⟩
      change MQ (LV (Sum.inr (g, s, t))) m
        ((1 - 0) * Mz r (Sum.inr (g, s, t))) = Sum.inr (g, s, t)
      rw [sub_zero, one_mul]
      dsimp only [LV, Mz]
      rcases Za g s with hfwd | hbwd
      · have hlt : g.toWord.length < (g * FreeGroup.of s).toWord.length := by
          rw [hfwd, k4_, k5_]; omega
        rw [if_pos hlt, if_pos hlt]
        have hmj : m + (g.toWord.length - m) = g.toWord.length := Nat.add_sub_of_le hg.length_le
        have hlt' : m + (g.toWord.length - m) < (g * FreeGroup.of s).toWord.length := by omega
        rw [ZZ (g * FreeGroup.of s).toWord m (g.toWord.length - m) hlt'
          ⟨t.1, t.2.1.le, t.2.2.le⟩]
        have htake : (g * FreeGroup.of s).toWord.take (m + (g.toWord.length - m)) = g.toWord := by
          rw [hmj, hfwd, List.take_left]
        have hget : (g * FreeGroup.of s).toWord[m + (g.toWord.length - m)]'hlt' = (s, true) := by
          simp [hmj, hfwd]
        rw [htake, b0_, hget]
        exact La g s t
      · have hlt : ¬ g.toWord.length < (g * FreeGroup.of s).toWord.length := by
          rw [hbwd, k4_, k5_]; omega
        rw [if_neg hlt, if_neg hlt]
        have hmj : m + ((g * FreeGroup.of s).toWord.length - m) =
            (g * FreeGroup.of s).toWord.length := Nat.add_sub_of_le hgs.length_le
        have hlt' : m + ((g * FreeGroup.of s).toWord.length - m) < g.toWord.length := by rw [hmj, hbwd, k4_, k5_]; omega
        rw [ZZ g.toWord m ((g * FreeGroup.of s).toWord.length - m) hlt'
          ⟨1 - t.1, by linarith [t.2.2], by linarith [t.2.1]⟩]
        have htake : g.toWord.take (m + ((g * FreeGroup.of s).toWord.length - m)) =
            (g * FreeGroup.of s).toWord := by rw [hmj, hbwd, List.take_left]
        have hget : g.toWord[m + ((g * FreeGroup.of s).toWord.length - m)]'hlt' = (s, false) := by
          simp [hmj, hbwd]
        rw [htake, b0_, hget]
        change L7 (g * FreeGroup.of s * (FreeGroup.of s)⁻¹) s
          ⟨1 - (1 - t.1), by linarith [t.2.1], by linarith [t.2.2]⟩ = Sum.inr (g, s, t)
        have hsub : (⟨1 - (1 - t.1), by linarith [t.2.1], by linarith [t.2.2]⟩ : uI) =
            ⟨t.1, t.2.1.le, t.2.2.le⟩ := sE (by ring)
        rw [g6_, hsub, La]
  have hH1 : ∀ x : Ld r, H (1, x) = ⟨Sum.inl r, Js r⟩ :=
    fun ⟨x, hx⟩ => sE <| by
      have h1r : ((1 : uI) : ℝ) = 1 := rfl
      change MQ (LV x) m ((1 - 1) * Mz r x) = Sum.inl r
      rw [sub_self, zero_mul]
      have hpref : r.toWord <+: LV x := by
        rcases x with g | ⟨g, s, _⟩
        · exact hx
        · dsimp [LV]; split_ifs; exacts [hx.2, hx.1]
      dsimp only [MQ]
      simp only [max_self, Nat.floor_zero, add_zero, sub_self, e8_ e0_]
      have htk : (LV x).take m = r.toWord := by rcases hpref with ⟨t, ht⟩; rw [← ht]; exact List.take_left
      split_ifs with hlt
      · have hz : (⟨min 1 (max 0 (0 - ((0 : ℕ) : ℝ))), by positivity, e1_ _ _⟩ : uI) = 0 := sE (by norm_num)
        rw [hz, JT, htk, b0_]
      · rw [htk, b0_]
  exact ⟨⟨{ toFun := ⟨fun _ => PUnit.unit, cC⟩
            invFun := ⟨fun _ => ⟨Sum.inl r, Js r⟩, cC⟩
            left_inv := ⟨({ toFun := H, continuous_toFun := hH_cont, map_zero_left := hH0, map_one_left := hH1 } :
              g8_ (ContinuousMap.id _) _).symm⟩
            right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩
def LX (sign : Bool) (g : F2) : ℤ := if sign then chi g else -chi g
def Mx (sign : Bool) (x : Lk) : ℝ := if sign then QU x else -QU x
def Lb {n : ℕ} (sign : Bool) (x : Fin n → Lk) : ℝ := ∑ i : Fin n, Mx sign (x i)
theorem QX {n : ℕ} (sign : Bool) (x : Fin n → Lk) :
    Lb sign x = if sign then Z8 n x else -Z8 n x := by
  cases sign <;> simp [Lb, Mx, Z8, Finset.sum_neg_distrib]
theorem Z1 {n : ℕ} (sign : Bool) : Continuous (@Lb n sign) :=
  continuous_finsetSum _ fun i _ => by
    cases sign
    · exact (Qe.comp (cA i)).neg
    · exact Qe.comp (cA i)
def JQ (sign : Bool) (g : F2) (s : Fin 2) : F2 :=
  if sign then g else g * FreeGroup.of s
def P2 (sign : Bool) (g : F2) (s : Fin 2) : F2 :=
  if sign then g * FreeGroup.of s else g
def Qm (sign : Bool) (g : F2) (s : Fin 2) (u : uI) : Lk :=
  L7 g s (if sign then u else unitInterval.symm u)
theorem J7 (sign : Bool) (g : F2) (s : Fin 2) :
    Qm sign g s 0 = Sum.inl (JQ sign g s) := by
  cases sign <;> simp [Qm, JQ]
theorem ZO (sign : Bool) (g : F2) (s : Fin 2) :
    Qm sign g s 1 = Sum.inl (P2 sign g s) := by
  cases sign <;> simp [Qm, P2]
theorem ZG (sign : Bool) (g : F2) (s : Fin 2) (u : uI) :
    Mx sign (Qm sign g s u) = (LX sign (JQ sign g s) : ℝ) + u.1 := by
  cases sign <;> simp [Mx, Qm, LX, JQ, QG, unitInterval.coe_symm_eq]
  ring
theorem Pc (sign : Bool) (g : F2) (s : Fin 2) :
    LX sign (P2 sign g s) = LX sign (JQ sign g s) + 1 := by
  cases sign <;> simp [LX, P2, JQ] <;> ring
def Ql (sign : Bool) : Lk → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨_, _, t⟩ => if sign then t.1 else 1 - t.1
def Mj (sign : Bool) : Lk → F2
  | Sum.inl g => g
  | Sum.inr ⟨g, s, _⟩ => JQ sign g s
def Ll (sign : Bool) : Lk → F2
  | Sum.inl g => g
  | Sum.inr ⟨g, s, _⟩ => P2 sign g s
def LL : Lk → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true
def L9 {n : ℕ} (x : Fin n → Lk) : Finset (Fin n) :=
  fU.filter fun i => LL (x i) = true
theorem PT (sign : Bool) (z : Lk) :
    Mx sign z = (LX sign (Mj sign z) : ℝ) + Ql sign z := by
  rcases z with g | ⟨g, s, t⟩
  · cases sign <;> simp [Mx, LX, Mj, Ql, QU]
  · cases sign <;> simp [Mx, LX, Mj, JQ, Ql, QU] <;> ring
theorem ZN {n : ℕ} (sign : Bool) (x : Fin n → Lk) :
    Lb sign x = (∑ i : Fin n, LX sign (Mj sign (x i)) : ℤ) +
      ∑ i ∈ L9 x, Ql sign (x i) := by
  simp only [Lb, PT, fA, Int.cast_sum]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  simp only [L9, fF, fM, true_and] at hi
  rcases h : x i with g | ⟨g, s, t⟩
  · rfl
  · simp [h, LL] at hi
theorem QO {n : ℕ} (sign : Bool) (x : Fin n → Lk) :
    ∑ i : Fin n, LX sign (Ll sign (x i)) =
      (∑ i : Fin n, LX sign (Mj sign (x i))) + ((L9 x).card : ℤ) := by
  have hpt : ∀ i : Fin n, LX sign (Ll sign (x i)) =
      LX sign (Mj sign (x i)) + (if i ∈ L9 x then (1 : ℤ) else 0) := fun i => by
    rcases h : x i with g | ⟨g, s, t⟩
    · have hi : i ∉ L9 x := fun hm => by have := (fF.mp hm).2; rw [h] at this; cases this
      rw [if_neg hi, add_zero]; rfl
    · have hi : i ∈ L9 x := fF.mpr ⟨fM i, by rw [h]; rfl⟩
      rw [if_pos hi]; exact Pc sign g s
  simp [hpt, fA]
theorem Mn (sign : Bool) {z : Lk} (hz : LL z = true) :
    0 < Ql sign z ∧ Ql sign z < 1 := by
  rcases z with g | ⟨g, s, t⟩
  · simp [LL] at hz
  · cases sign <;> dsimp [Ql] <;> constructor <;> linarith [t.2.1, t.2.2]
theorem PM (sign : Bool) (g : F2) (s : Fin 2) (t : JO) :
    Qm sign g s ⟨if sign then t.1 else 1 - t.1,
      by cases sign <;> dsimp <;> linarith [t.2.1, t.2.2],
      by cases sign <;> dsimp <;> linarith [t.2.1, t.2.2]⟩ = Sum.inr (g, s, t) := by
  cases sign
  · unfold Qm; simp only [Bool.false_eq_true, ite_false]
    rw [← La g s t]; congr 1; apply sE; change 1 - (1 - t.1) = t.1; ring
  · exact La g s t
def L0 {n : ℕ} (sign : Bool) (g : Fin n → F2) (α : Fin n → Option (Fin 2))
    (u : Fin n → uI) : Fin n → Lk :=
  fun i => match α i with
    | none => Sum.inl (g i)
    | some s => Qm sign (g i) s (u i)
theorem Ze {n : ℕ} (sign : Bool) (g : Fin n → F2)
    (α : Fin n → Option (Fin 2)) (u : Fin n → uI) :
    L2 g α u = L0 sign g α
      (fun i => if sign then u i else unitInterval.symm (u i)) := by
  funext i; dsimp only [L2, L0, Qm]
  cases α i with
  | none => rfl
  | some s => cases sign <;> simp
def MU (sign : Bool) (v : F2) (s : Fin 2) : F2 :=
  if sign then v * (FreeGroup.of s)⁻¹ else v * FreeGroup.of s
theorem P0 (sign : Bool) (r : F2) {v : F2} (hv : v ∈ L8 r) :
    ∃ s : Fin 2, MU sign v s ∈ L8 r := by
  obtain ⟨s, hs⟩ := JJ r hv (!sign)
  exact ⟨s, by cases sign <;> simpa [MU, Mw] using hs⟩
def MF (sign : Bool) (v : F2) (s : Fin 2) (u : uI) : Lk :=
  if sign then L7 (v * (FreeGroup.of s)⁻¹) s (unitInterval.symm u)
  else L7 v s u
theorem Qo (sign : Bool) (v : F2) (s : Fin 2) :
    Continuous (MF sign v s) := by
  cases sign
  · exact LU v s
  · exact (LU _ s).comp unitInterval.continuous_symm
@[simp] theorem MM (sign : Bool) (v : F2) (s : Fin 2) :
    MF sign v s 0 = Sum.inl v := by
  cases sign <;> simp [MF]
theorem Qi (sign : Bool) (v : F2) (s : Fin 2) (u : uI) :
    Mx sign (MF sign v s u) = (LX sign v : ℝ) - u.1 := by
  cases sign <;> simp [Mx, MF, LX, QG, unitInterval.coe_symm_eq] <;> ring
theorem QS (sign : Bool) {r v : F2} {s : Fin 2}
    (hv : v ∈ L8 r) (hd : MU sign v s ∈ L8 r) (u : uI) :
    MF sign v s u ∈ Ld r := by
  cases sign
  · change L7 v s u ∈ Ld r
    have : u ∈ L7 v s ⁻¹' Ld r := by
      rw [Ld, LR, if_pos ⟨hv, hd⟩]; exact mem_univ u
    exact this
  · change L7 (v * (FreeGroup.of s)⁻¹) s (unitInterval.symm u) ∈ Ld r
    have hboth : v * (FreeGroup.of s)⁻¹ ∈ L8 r ∧
        v * (FreeGroup.of s)⁻¹ * FreeGroup.of s ∈ L8 r := ⟨hd, by simpa using hv⟩
    have : unitInterval.symm u ∈ L7 (v * (FreeGroup.of s)⁻¹) s ⁻¹' Ld r := by
      rw [Ld, LR, if_pos hboth]; exact mem_univ _
    exact this
theorem JI (sign : Bool) (v : F2) (s : Fin 2) {u : uI} (hu : u.1 < 1) :
    Ll sign (MF sign v s u) = v := by
  by_cases h0 : u.1 = 0
  · rw [show u = 0 from sE h0, MM]; rfl
  · have hpos : 0 < u.1 := e9_ u.2.1 (Ne.symm h0)
    cases sign
    · change Ll false (L7 v s u) = v
      rw [La v s ⟨u.1, hpos, hu⟩]; rfl
    · change Ll true (L7 (v * (FreeGroup.of s)⁻¹) s (unitInterval.symm u)) = v
      have hsym : unitInterval.symm u = ⟨1 - u.1, by linarith, by linarith⟩ := rfl
      rw [hsym, La _ s ⟨1 - u.1, by linarith, by linarith⟩]
      simp [Ll, P2]
def Lo (sign : Bool) : Lk → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨_, _, t⟩ => if sign then 1 - t.1 else t.1
def Qg : Lk → Fin 2
  | Sum.inl _ => 0
  | Sum.inr ⟨_, s, _⟩ => s
theorem Qf (sign : Bool) (z : Lk) :
    MF sign (Ll sign z) (Qg z)
      ⟨Lo sign z,
        by rcases z with _ | ⟨_, _, t⟩; simp [Lo]; cases sign <;> dsimp [Lo] <;> linarith [t.2.1, t.2.2],
        by rcases z with _ | ⟨_, _, t⟩; simp [Lo]; cases sign <;> dsimp [Lo] <;> linarith [t.2.1, t.2.2]⟩
      = z := by
  rcases z with g | ⟨g, s, t⟩
  · simp [Lo, Ll]
  · cases sign
    · exact La g s t
    · dsimp only [Ll, P2, Qg, Lo, MF]
      change L7 (g * FreeGroup.of s * (FreeGroup.of s)⁻¹) s (unitInterval.symm ⟨1 - t.1, by linarith [t.2.2], by linarith [t.2.1]⟩) = _
      rw [g6_, ← La g s t]; congr 1; apply sE; change 1 - (1 - t.1) = t.1; ring
theorem PE (sign : Bool) {r : F2} {z : Lk} (hz : z ∈ Ld r)
    (hpos : 0 < Lo sign z) :
    MU sign (Ll sign z) (Qg z) ∈ L8 r := by
  rcases z with g | ⟨g, s, t⟩
  · simp [Lo] at hpos
  · cases sign
    · exact hz.2
    · simpa [Ll, P2, Qg, MU] using hz.1
theorem QQ (sign : Bool) {r : F2} {z : Lk} (hz : z ∈ Ld r) :
    Ll sign z ∈ L8 r := by
  rcases z with g | ⟨g, s, t⟩
  · exact hz
  · cases sign; exacts [hz.1, hz.2]
theorem Zd {n : ℕ} (sign : Bool) (x : Fin n → Lk) :
    Lb sign x = (∑ i : Fin n, LX sign (Ll sign (x i)) : ℤ) -
      ∑ i : Fin n, Lo sign (x i) := by
  have hpt : ∀ i : Fin n, Mx sign (x i) =
      (LX sign (Ll sign (x i)) : ℝ) - Lo sign (x i) := fun i => by
    have := Qi sign (Ll sign (x i)) (Qg (x i))
      ⟨Lo sign (x i),
        by rcases x i with _ | ⟨_, _, t⟩; simp [Lo]; cases sign <;> dsimp [Lo] <;>
            linarith [t.2.1, t.2.2],
        by rcases x i with _ | ⟨_, _, t⟩; simp [Lo]; cases sign <;> dsimp [Lo] <;>
            linarith [t.2.1, t.2.2]⟩
    rwa [Qf] at this
  simp [Lb, hpt, mE]
theorem Qu {n : ℕ} (sign : Bool) {x : Fin n → Lk}
    {v : Fin n → F2} (hsum : ∑ i, LX sign (Ll sign (x i)) = ∑ i, LX sign (v i)) :
    (∀ i, Ll sign (x i) = v i) ↔ ∀ i, dist (x i) (Sum.inl (v i)) < 1 := by
  constructor
  · intro h i; rw [← h i]
    rcases x i with g | ⟨g, s, t⟩
    · simp [Ll, dist, Lg]
    · have hne := ME g s
      cases sign
      · change L1 g g s t.1 < 1; simp [L1, t.2.2]
      · change L1 (g * FreeGroup.of s) g s t.1 < 1
        simp [L1, hne, t.2.1]
  · intro hd
    have hge : ∀ i : Fin n, LX sign (v i) ≤ LX sign (Ll sign (x i)) ∧
        (LX sign (v i) = LX sign (Ll sign (x i)) → Ll sign (x i) = v i) := fun i => by
      have hi := hd i
      rcases hxi : x i with g | ⟨g, s, t⟩
      · rw [hxi] at hi
        have hgv : g = v i := by
          have hi' : (if g = v i then (0 : ℝ) else 1) < 1 := hi
          split_ifs at hi' with he; exact he; linarith
        subst hgv; exact ⟨le_rfl, fun _ => rfl⟩
      · rw [hxi] at hi; change L1 (v i) g s t.1 < 1 at hi
        rcases (LJ (v i) g s t).mp hi with ⟨hvg, _⟩ | ⟨hvgs, _⟩
        · cases sign
          · exact ⟨by simp [hvg, Ll, P2], fun _ => hvg.symm⟩
          · refine ⟨by simp [hvg, Ll, P2, LX], fun he => ?_⟩
            exfalso; simp [hvg, Ll, P2, LX] at he
        · cases sign
          · refine ⟨by simp [hvgs, Ll, P2, LX], fun he => ?_⟩
            exfalso; simp [hvgs, Ll, P2, LX] at he
          · exact ⟨by simp [hvgs, Ll, P2], fun _ => hvgs.symm⟩
    have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ => (hge i).1)).mp hsum.symm
    exact fun i => (hge i).2 (heq i (fM i))
def QZ (sign : Bool) (v : F2) : Set Lk :=
  {z | dist z (Sum.inl v) < 1 ∧ Ll sign z = v}
def Le (sign : Bool) (z : Lk) : ℝ :=
  (if Qg z = 0 then (1 : ℝ) else -1) * Lo sign z
theorem Ju (sign : Bool) (v : F2) :
    Continuous (fun z : QZ sign v => Le sign z.1) := by
  let S0 : Set (QZ sign v) := {z | z.1 ∈ range (MF sign v 0)}
  let S1 : Set (QZ sign v) := {z | z.1 ∈ range (MF sign v 1)}
  have hS0 : IsClosed S0 :=
    (b7_ (Qo sign v 0)).isClosed.preimage cV
  have hS1 : IsClosed S1 :=
    (b7_ (Qo sign v 1)).isClosed.preimage cV
  have hcov : ∀ z : QZ sign v, z ∈ S0 ∨ z ∈ S1 := fun z => by
    have hrec := Qf sign z.1
    rw [z.2.2] at hrec
    rcases hcd : Qg z.1 with ⟨c, hc⟩
    have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with rfl | rfl
    · exact Or.inl ⟨_, by rw [hcd] at hrec; exact hrec⟩
    · exact Or.inr ⟨_, by rw [hcd] at hrec; exact hrec⟩
  have hval : ∀ (s : Fin 2) (z : QZ sign v), z.1 ∈ range (MF sign v s) →
      Le sign z.1 =
        (if s = 0 then (1 : ℝ) else -1) * ((LX sign v : ℝ) - Mx sign z.1) := by
    rintro s z ⟨u, hu⟩
    have hH : (LX sign v : ℝ) - Mx sign z.1 = u.1 := by
      rw [← hu, Qi]; ring
    rw [hH]
    by_cases h0 : u.1 = 0
    · have hue : u = 0 := sE h0; rw [← hu, hue, MM]; change _ = _ * 0
      simp [Le, Lo]
    · have hu1 : u.1 < 1 := by
        by_contra h1
        have hue : u = 1 := sE (le_antisymm u.2.2 (not_lt.mp h1))
        have htop := z.2.2; rw [← hu, hue] at htop
        cases sign
        · change Ll false (L7 v s 1) = v at htop
          rw [Q8] at htop; exact ME v s htop
        · simp only [MF, ite_true, unitInterval.symm_one, MN, Ll] at htop
          have := congrArg chi htop; simp at this
      have hpos : 0 < u.1 := e9_ u.2.1 (Ne.symm h0)
      rw [← hu]
      cases sign
      · have he : L7 v s u = Sum.inr (v, s, ⟨u.1, hpos, hu1⟩) := La v s ⟨u.1, hpos, hu1⟩
        change Le false (L7 v s u) = _
        rw [he]; rfl
      · have he : L7 (v * (FreeGroup.of s)⁻¹) s (unitInterval.symm u) =
            Sum.inr (v * (FreeGroup.of s)⁻¹, s, ⟨1 - u.1, by linarith, by linarith⟩) :=
          La _ s ⟨1 - u.1, by linarith, by linarith⟩
        change Le true (L7 (v * (FreeGroup.of s)⁻¹) s (unitInterval.symm u)) = _
        rw [he]; by_cases hs : s = 0 <;> simp [Le, Qg, Lo, hs]
  have hcH : Continuous (fun z : QZ sign v => Mx sign z.1) := by
    cases sign
    · exact (Qe.comp cV).neg
    · exact Qe.comp cV
  refine Mb hS0 hS1 hcov ?_ ?_
  · exact (cC.mul (cC.sub hcH)).continuousOn.congr
      fun z hz => hval 0 z hz
  · exact (cC.mul (cC.sub hcH)).continuousOn.congr
      fun z hz => hval 1 z hz
def Qa {n : ℕ} (roots : Fin n → F2) : Set (Fin n → Lk) :=
  {x | ∀ i, x i ∈ Ld (roots i)}
def MI {n : ℕ} (roots : Fin n → F2) (sign : Bool) (a b : ℤ) (m : ℕ) :
    Set (Fin n → Lk) :=
  {x | x ∈ Qa roots ∧ (a : ℝ) ≤ Lb sign x ∧ Lb sign x ≤ (b : ℝ) ∧
    ((b : ℝ) - 1 < Lb sign x →
      ∑ i, LX sign (Ll sign (x i)) = b ∨ (L9 x).card ≤ m)}
theorem QL {n : ℕ} {roots : Fin n → F2} {sign : Bool} {a b : ℤ}
    {x : Fin n → Lk} (hx : x ∈ MI roots sign a b 1)
    (hgt : (b : ℝ) - 1 < Lb sign x) :
    ∑ i, LX sign (Ll sign (x i)) = b := by
  rcases hx.2.2.2 hgt with h | hle
  · exact h
  · rw [QO]
    have hdec := ZN sign x
    have hle_b := hx.2.2.1
    let h₀ : ℤ := ∑ i, LX sign (Mj sign (x i))
    rw [hdec] at hgt; change (b : ℝ) - 1 < (h₀ : ℝ) + ∑ i ∈ L9 x, Ql sign (x i) at hgt
    rw [hdec] at hle_b; change (h₀ : ℝ) + ∑ i ∈ L9 x, Ql sign (x i) ≤ (b : ℝ) at hle_b
    rcases Nat.eq_zero_or_pos (L9 x).card with hc0 | hc1
    · have hem : L9 x = ∅ := Finset.card_eq_zero.mp hc0
      rw [hem, Finset.sum_empty, add_zero] at hgt hle_b
      have h1 : b - 1 < h₀ := by exact_mod_cast (show ((b - 1 : ℤ) : ℝ) < (h₀ : ℝ) by push_cast; linarith)
      have h2 : h₀ ≤ b := by exact_mod_cast hle_b
      rw [hc0]; omega
    · have hce : (L9 x).card = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hce
      rw [hi₀, Finset.sum_singleton] at hgt hle_b
      have hfi : 0 < Ql sign (x i₀) ∧ Ql sign (x i₀) < 1 :=
        Mn sign (fF.mp (show i₀ ∈ L9 x by rw [hi₀]; simp)).2
      have h1 : h₀ < b := by exact_mod_cast (show (h₀ : ℝ) < (b : ℝ) by linarith)
      have h2 : b - 1 < h₀ + 1 := by
        exact_mod_cast (show ((b - 1 : ℤ) : ℝ) < ((h₀ + 1 : ℤ) : ℝ) by push_cast; linarith)
      rw [hce]; omega
def MJ {n m : ℕ} (T : Finset (Fin n)) (hT : T.card = m) : Fin m ≃ T :=
  (Finset.orderIsoOfFin T hT).toEquiv
def M7 {n : ℕ} (sign : Bool) (b : ℤ) (m : ℕ) (x : Fin n → Lk) :
    Fin n → Lk :=
  if hcond : (b : ℝ) - 1 < Lb sign x ∧ Lb sign x ≤ (b : ℝ) ∧
      (L9 x).card = m ∧ ∑ i, LX sign (Ll sign (x i)) ≠ b then
    let r : ℕ := (b - ∑ i, LX sign (Mj sign (x i))).toNat
    let e : Fin m ≃ L9 x := MJ (L9 x) hcond.2.2.1
    let t : Fin m → ℝ := fun j => Ql sign (x (e j).1)
    let t' : Fin m → ℝ := Ln m r t
    fun i =>
      if hi : i ∈ L9 x then
        match x i with
        | Sum.inl g => Sum.inl g
        | Sum.inr ⟨g, s, _⟩ =>
            let val : ℝ := t' (e.symm ⟨i, hi⟩)
            Qm sign g s ⟨min 1 (max 0 val), by positivity, e1_ _ _⟩
      else x i
  else x
theorem Zw {n : ℕ} (sign : Bool) (b : ℤ) {m : ℕ} (hm : 2 ≤ m)
    (g : Fin n → F2) (α : Fin n → Option (Fin 2))
    (T : Finset (Fin n)) (hT : T = fU.filter fun i => (α i).isSome = true)
    (hcard : T.card = m)
    (h₀ : ℤ) (hh₀ : h₀ = ∑ i : Fin n, match α i with
      | none => LX sign (g i) | some s => LX sign (JQ sign (g i) s))
    (r : ℕ) (hr : (r : ℤ) = b - h₀) (hr1 : 1 ≤ r) (hrm : r + 1 ≤ m)
    (u : Fin n → uI)
    (hlo : (b : ℝ) - 1 ≤ Lb sign (L0 sign g α u))
    (hhi : Lb sign (L0 sign g α u) ≤ (b : ℝ)) :
    M7 sign b m (L0 sign g α u) =
      let e : Fin m ≃ T := MJ T hcard
      let t' : Fin m → ℝ := Ln m r (fun j => (u (e j).1).1)
      L0 sign g α (fun i =>
        if hi : i ∈ T then
          ⟨min 1 (max 0 (t' (e.symm ⟨i, hi⟩))), by positivity, e1_ _ _⟩
        else u i) := by
  let x := L0 sign g α u
  let e : Fin m ≃ T := MJ T hcard
  let t : Fin m → ℝ := fun j => (u (e j).1).1
  have hxH : Lb sign x = (h₀ : ℝ) + ∑ j : Fin m, t j := by
    have hpt : ∀ i : Fin n, Mx sign (x i) =
        (match α i with
          | none => (LX sign (g i) : ℝ)
          | some s => (LX sign (JQ sign (g i) s) : ℝ)) +
        (if i ∈ T then (u i).1 else 0) := fun i => by
      subst hT; simp only [fF, fM, true_and]
      dsimp only [x, L0]
      cases h : α i with
      | none => cases sign <;> simp [Mx, LX, QU]
      | some s => simp only [Option.isSome_some, ite_true]; exact ZG sign (g i) s _
    simp only [Lb, hpt, fA, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    rw [hh₀, Int.cast_sum]
    congr 1
    · refine fS rfl fun i _ => by cases α i <;> simp
    · rw [← Finset.sum_coe_sort T (fun i => (u i).1), ← k1_ e]
  have hslice : Zt r t := by
    refine ⟨fun j => (u (e j).1).2, ?_, ?_⟩
    · have : (r : ℝ) = (b : ℝ) - (h₀ : ℝ) := by exact_mod_cast hr
      linarith
    · have : (r : ℝ) = (b : ℝ) - (h₀ : ℝ) := by exact_mod_cast hr
      linarith
  obtain ⟨hsl', hexit', hfix', _⟩ := ZX hm hr1 hrm hslice
  by_cases hopen : (b : ℝ) - 1 < Lb sign x ∧ ∀ j : Fin m, 0 < t j ∧ t j < 1
  · rcases hopen with ⟨hgt, hall⟩
    have hsupp : L9 x = T := by
      ext i; subst hT
      simp only [L9, fF, fM, true_and]
      dsimp only [x, L0]
      cases h : α i with
      | none => simp [LL]
      | some s =>
        have hiT : i ∈ fU.filter (fun k => (α k).isSome = true) := by simp [h]
        obtain ⟨h0, h1⟩ := hall (e.symm ⟨i, hiT⟩)
        have h0' : 0 < (u i).1 := by simpa [t] using h0
        have h1' : (u i).1 < 1 := by simpa [t] using h1
        simp only [Option.isSome_some, iff_true]
        cases sign
        · change LL (L7 (g i) s ⟨1 - (u i).1, by linarith, by linarith⟩) = true
          rw [La (g i) s ⟨1 - (u i).1, by linarith, by linarith⟩]; rfl
        · change LL (L7 (g i) s ⟨(u i).1, h0'.le, h1'.le⟩) = true
          rw [La (g i) s ⟨(u i).1, h0', h1'⟩]; rfl
    have hbase : ∑ i : Fin n, LX sign (Mj sign (x i)) = h₀ := by
      rw [hh₀]; refine fS rfl fun i _ => ?_
      dsimp only [x, L0]
      cases h : α i with
      | none => rfl
      | some s =>
        have hiT : i ∈ T := by subst hT; simp [h]
        obtain ⟨h0, h1⟩ := hall (e.symm ⟨i, hiT⟩)
        have h0' : 0 < (u i).1 := by simpa [t] using h0
        have h1' : (u i).1 < 1 := by simpa [t] using h1
        cases sign
        · change LX false (Mj false (L7 (g i) s
            ⟨1 - (u i).1, by linarith, by linarith⟩)) = _
          rw [La (g i) s ⟨1 - (u i).1, by linarith, by linarith⟩]; rfl
        · change LX true (Mj true (L7 (g i) s (u i))) = _
          rw [La (g i) s ⟨(u i).1, h0', h1'⟩]; rfl
    have htop_ne : ∑ i, LX sign (Ll sign (x i)) ≠ b := by
      rw [QO, hbase, hsupp, hcard]; omega
    have hcond : (b : ℝ) - 1 < Lb sign x ∧ Lb sign x ≤ (b : ℝ) ∧
        (L9 x).card = m ∧ ∑ i, LX sign (Ll sign (x i)) ≠ b :=
      ⟨hgt, hhi, hsupp.symm ▸ hcard, htop_ne⟩
    have hreq : (b - ∑ i, LX sign (Mj sign (x i))).toNat = r := by
      rw [hbase, ← hr]; exact Int.toNat_natCast r
    have hfrac : ∀ i ∈ T, Ql sign (x i) = (u i).1 := fun i hiT => by
      obtain ⟨h0, h1⟩ := hall (e.symm ⟨i, hiT⟩)
      have h0' : 0 < (u i).1 := by simpa [t] using h0
      have h1' : (u i).1 < 1 := by simpa [t] using h1
      have his : (α i).isSome = true := by subst hT; exact (fF.mp hiT).2
      rcases Option.isSome_iff_exists.mp his with ⟨s, hs⟩
      dsimp only [x, L0]; rw [hs]
      cases sign
      · change Ql false (L7 (g i) s ⟨1 - (u i).1, by linarith, by linarith⟩) = (u i).1
        rw [La (g i) s ⟨1 - (u i).1, by linarith, by linarith⟩]
        dsimp [Ql]; ring
      · change Ql true (L7 (g i) s (u i)) = (u i).1
        rw [La (g i) s ⟨(u i).1, h0', h1'⟩]; rfl
    have he_eq : ∀ j : Fin m, (MJ (L9 x) hcond.2.2.1 j).1 = (e j).1 := fun j => by
      subst hsupp; rfl
    have ht_eq : (fun j : Fin m => Ql sign (x (MJ (L9 x) hcond.2.2.1 j).1)) = t :=
      funext fun j => by rw [he_eq j]; exact hfrac (e j).1 (e j).2
    dsimp only [M7]
    rw [dif_pos hcond]
    funext i
    by_cases hi : i ∈ L9 x
    · have hiT : i ∈ T := hsupp ▸ hi
      rw [dif_pos hi]
      have hsym_eq : (MJ (L9 x) hcond.2.2.1).symm ⟨i, hi⟩ = e.symm ⟨i, hiT⟩ := by
        apply e.injective; rw [k2_]; apply sE
        rw [← he_eq, k2_]
      have his : (α i).isSome = true := by subst hT; exact (fF.mp hiT).2
      rcases Option.isSome_iff_exists.mp his with ⟨s, hs⟩
      obtain ⟨h0, h1⟩ := hall (e.symm ⟨i, hiT⟩)
      have h0' : 0 < (u i).1 := by simpa [t] using h0
      have h1' : (u i).1 < 1 := by simpa [t] using h1
      have hxi : ∃ tp : JO, x i = Sum.inr (g i, s, tp) := by
        dsimp only [x, L0]; rw [hs]
        cases sign
        · exact ⟨⟨1 - (u i).1, by linarith, by linarith⟩,
            La (g i) s ⟨1 - (u i).1, by linarith, by linarith⟩⟩
        · exact ⟨⟨(u i).1, h0', h1'⟩, La (g i) s ⟨(u i).1, h0', h1'⟩⟩
      rcases hxi with ⟨tp, hxi⟩
      change (match x i with
        | Sum.inl g => Sum.inl g
        | Sum.inr ⟨gv, sv, _⟩ => Qm sign gv sv
            ⟨min 1 (max 0 (Ln m (b - ∑ k, LX sign (Mj sign (x k))).toNat
              (fun j => Ql sign (x (MJ (L9 x) hcond.2.2.1 j).1))
              ((MJ (L9 x) hcond.2.2.1).symm ⟨i, hi⟩))), by positivity, e1_ _ _⟩) =
        L0 sign g α _ i
      rw [hxi, hreq, ht_eq, hsym_eq]
      dsimp only [L0]; rw [hs, dif_pos hiT]
    · have hiT : i ∉ T := fun h => hi (hsupp.symm ▸ h)
      rw [dif_neg hi]
      dsimp only [x, L0]
      cases α i <;> simp [dif_neg hiT]
  ·
    have hexit : J9 r t := by
      by_cases hgt : (b : ℝ) - 1 < Lb sign x
      · left; push Not at hopen
        obtain ⟨j, hj⟩ := hopen hgt
        by_cases h0 : 0 < t j
        · exact ⟨j, Or.inr (le_antisymm (u (e j).1).2.2 (hj h0))⟩
        · exact ⟨j, Or.inl (le_antisymm (not_lt.mp h0) (u (e j).1).2.1)⟩
      · right
        have heqH : Lb sign x = (b : ℝ) - 1 := le_antisymm (not_lt.mp hgt) hlo
        have : (r : ℝ) = (b : ℝ) - (h₀ : ℝ) := by exact_mod_cast hr
        linarith
    have hnotcond : ¬ ((b : ℝ) - 1 < Lb sign x ∧ Lb sign x ≤ (b : ℝ) ∧
        (L9 x).card = m ∧ ∑ i, LX sign (Ll sign (x i)) ≠ b) := by
      rintro ⟨hgt, _, hce, _⟩
      have hsub : L9 x ⊆ T := fun i hi => by
        subst hT; simp only [L9, fF, fM, true_and] at hi ⊢
        dsimp only [x, L0] at hi
        cases h : α i with
        | none => simp [h, LL] at hi
        | some s => simp
      have hsupp : L9 x = T := Finset.eq_of_subset_of_card_le hsub (by omega)
      rcases hexit with ⟨j, h0 | h1⟩ | hsum
      · have hi : (e j).1 ∈ L9 x := hsupp.symm ▸ (e j).2
        simp only [L9, fF, fM, true_and] at hi
        have hue : u (e j).1 = 0 := sE h0
        dsimp only [x, L0] at hi
        cases h : α (e j).1 with
        | none => simp [h, LL] at hi
        | some s => simp [h, hue, J7, LL] at hi
      · have hi : (e j).1 ∈ L9 x := hsupp.symm ▸ (e j).2
        simp only [L9, fF, fM, true_and] at hi
        have hue : u (e j).1 = 1 := sE h1
        dsimp only [x, L0] at hi
        cases h : α (e j).1 with
        | none => simp [h, LL] at hi
        | some s => simp [h, hue, ZO, LL] at hi
      · have : (r : ℝ) = (b : ℝ) - (h₀ : ℝ) := by exact_mod_cast hr
        linarith
    dsimp only [M7]; rw [dif_neg hnotcond]
    funext i; change x i = L0 sign g α _ i
    dsimp only [x, L0]
    cases ha : α i with
    | none => rfl
    | some s =>
      simp only
      congr 1
      by_cases hi : i ∈ T
      · rw [dif_pos hi]; apply sE
        change (u i).1 = min 1 (max 0 (Ln m r t (e.symm ⟨i, hi⟩)))
        rw [hfix' hexit]; have hte : t (e.symm ⟨i, hi⟩) = (u i).1 := by simp [t]
        rw [hte, e6_ (u i).2.1, e8_ (u i).2.2]
      · rw [dif_neg hi]
theorem Jd {n : ℕ} {roots : Fin n → F2} {sign : Bool} {a b : ℤ}
    (ha : a ≤ 0) (hb : 1 ≤ b) {m : ℕ} (hm : 2 ≤ m)
    {x : Fin n → Lk} (hx : x ∈ MI roots sign a b m) :
    M7 sign b m x ∈ MI roots sign a b (m - 1) := by
  by_cases hcond : (b : ℝ) - 1 < Lb sign x ∧ Lb sign x ≤ (b : ℝ) ∧
      (L9 x).card = m ∧ ∑ i, LX sign (Ll sign (x i)) ≠ b
  ·
    let g : Fin n → F2 := fun i => match x i with
      | Sum.inl v => v | Sum.inr ⟨gv, _, _⟩ => gv
    let α : Fin n → Option (Fin 2) := fun i => match x i with
      | Sum.inl _ => none | Sum.inr ⟨_, s, _⟩ => some s
    let u : Fin n → uI := fun i => match x i with
      | Sum.inl _ => 0
      | Sum.inr ⟨_, _, t⟩ => ⟨if sign then t.1 else 1 - t.1,
          by cases sign <;> dsimp <;> linarith [t.2.1, t.2.2],
          by cases sign <;> dsimp <;> linarith [t.2.1, t.2.2]⟩
    have hxu : L0 sign g α u = x := funext fun i => by
      dsimp only [L0, g, α, u]
      rcases h : x i with v | ⟨gv, s, t⟩
      · rfl
      · exact PM sign gv s t
    have hT : L9 x = fU.filter (fun i => (α i).isSome = true) := by
      ext i; simp only [L9, fF, fM, true_and, α]; rcases h : x i with v | ⟨gv, s, t⟩ <;> rfl
    let h₀ : ℤ := ∑ i, LX sign (Mj sign (x i))
    have hh₀ : h₀ = ∑ i : Fin n, match α i with
        | none => LX sign (g i) | some s => LX sign (JQ sign (g i) s) :=
      fS rfl fun i _ => by dsimp only [g, α]; rcases x i with v | ⟨gv, s, t⟩ <;> rfl
    have hdec := ZN sign x
    have hsum_pos : 0 < ∑ i ∈ L9 x, Ql sign (x i) :=
      d9_ (fun i hi => (Mn sign (fF.mp hi).2).1)
        (Finset.card_pos.mp (by omega))
    have hsum_lt : ∑ i ∈ L9 x, Ql sign (x i) < (m : ℝ) := by
      calc ∑ i ∈ L9 x, Ql sign (x i)
          < ∑ _i ∈ L9 x, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty
            (Finset.card_pos.mp (by omega))
            (fun i hi => (Mn sign (fF.mp hi).2).2)
        _ = (m : ℝ) := by simp [hcond.2.2.1]
    have hbh1 : 1 ≤ b - h₀ := by
      have : (h₀ : ℝ) < (b : ℝ) := by linarith [hcond.2.1]
      have : h₀ < b := by exact_mod_cast this
      omega
    have hbh2 : b - h₀ ≤ (m : ℤ) := by
      have : ((b - 1 : ℤ) : ℝ) < ((h₀ + m : ℤ) : ℝ) := by push_cast; linarith [hcond.1]
      have : b - 1 < h₀ + (m : ℤ) := by exact_mod_cast this
      omega
    have hbh_ne : b - h₀ ≠ (m : ℤ) := fun he => hcond.2.2.2 <| by
      rw [QO, hcond.2.2.1]; change h₀ + (m : ℤ) = b; omega
    let r : ℕ := (b - h₀).toNat
    have hr : (r : ℤ) = b - h₀ := Int.toNat_of_nonneg (by omega)
    have hr1 : 1 ≤ r := by omega
    have hrm : r + 1 ≤ m := by omega
    have hret := Zw sign b hm g α (L9 x) hT hcond.2.2.1
      h₀ hh₀ r hr hr1 hrm u (by rw [hxu]; exact hcond.1.le) (by rw [hxu]; exact hcond.2.1)
    rw [← hxu, hret]; dsimp only
    let e := MJ (L9 x) hcond.2.2.1
    let t : Fin m → ℝ := fun j => (u (e j).1).1
    have hslice : Zt r t := by
      have htsum : ∑ j : Fin m, t j = ∑ i ∈ L9 x, Ql sign (x i) := by
        rw [← Finset.sum_coe_sort (L9 x), ← k1_ e]
        refine fS rfl fun j _ => ?_
        have hi := (fF.mp (e j).2).2
        dsimp only [t, u]; rcases h : x (e j).1 with v | ⟨gv, s, tp⟩
        · simp [h, LL] at hi
        · rfl
      have : (r : ℝ) = (b : ℝ) - (h₀ : ℝ) := by exact_mod_cast hr
      exact ⟨fun j => (u (e j).1).2, by linarith [hcond.1], by linarith [hcond.2.1]⟩
    obtain ⟨hsl', hexit', _, _⟩ := ZX hm hr1 hrm hslice
    let u' : Fin n → uI := fun i =>
      if hi : i ∈ L9 x then
        ⟨min 1 (max 0 (Ln m r t (e.symm ⟨i, hi⟩))),
          by positivity, e1_ _ _⟩
      else u i
    have hu'_val : ∀ j : Fin m, (u' (e j).1).1 = Ln m r t j := fun j => by
      have h1 : (u' (e j).1).1 = min 1 (max 0 (Ln m r t (e.symm (e j)))) := by
        dsimp only [u']; rw [dif_pos (e j).2]
      rw [h1, e.symm_apply_apply, e6_ (hsl'.1 j).1, e8_ (hsl'.1 j).2]
    have hH' : Lb sign (L0 sign g α u') =
        (h₀ : ℝ) + ∑ j : Fin m, Ln m r t j := by
      have hpt : ∀ i : Fin n, Mx sign (L0 sign g α u' i) =
          (LX sign (Mj sign (x i)) : ℝ) +
            (if i ∈ L9 x then (u' i).1 else 0) := fun i => by
        dsimp only [L0, g, α]
        rcases h : x i with v | ⟨gv, s, tp⟩
        · have hi : i ∉ L9 x := fun hm => by have := (fF.mp hm).2; rw [h] at this; cases this
          rw [if_neg hi, add_zero]; cases sign <;> simp [Mj, Mx, LX, QU]
        · have hi : i ∈ L9 x := fF.mpr ⟨fM i, by rw [h]; rfl⟩
          rw [if_pos hi]; exact ZG sign gv s (u' i)
      simp only [Lb, hpt, fA, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 1
      · change _ = (h₀ : ℝ); simp [h₀]
      · rw [← Finset.sum_coe_sort (L9 x), ← k1_ e]
        exact fS rfl fun j _ => hu'_val j
    have hr_cast : (r : ℝ) = (b : ℝ) - (h₀ : ℝ) := by exact_mod_cast hr
    have hlo' : (b : ℝ) - 1 ≤ Lb sign (L0 sign g α u') := by
      linarith [hsl'.2.1]
    have hhi' : Lb sign (L0 sign g α u') ≤ (b : ℝ) := by
      linarith [hsl'.2.2]
    have ha_le : (a : ℝ) ≤ (b : ℝ) - 1 := by
      have : a ≤ b - 1 := by omega
      exact_mod_cast this
    refine ⟨fun i => ?_, ha_le.trans hlo', hhi', fun hgt' => ?_⟩
    · have hxi : x i ∈ Ld (roots i) := hx.1 i
      dsimp only [L0, g, α]
      rcases h : x i with v | ⟨gv, s, tp⟩
      · simpa [h] using hxi
      · have hxi' : gv ∈ L8 (roots i) ∧ gv * FreeGroup.of s ∈ L8 (roots i) := by rwa [h] at hxi
        dsimp only [Qm]
        have : (if sign then u' i else unitInterval.symm (u' i)) ∈
            L7 gv s ⁻¹' Ld (roots i) := by
          rw [Ld, LR, if_pos hxi']; exact mem_univ _
        exact this
    · right
      rcases hexit' with ⟨j₀, hj₀⟩ | hsum'
      · have hsub : L9 (L0 sign g α u') ⊆ (L9 x).erase (e j₀).1 := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨fun hie => ?_, ?_⟩
          · subst hie
            have hhi : LL (L0 sign g α u' (e j₀).1) = true := (fF.mp hi).2
            rcases hj₀ with h0 | h1
            · have hu0 : u' (e j₀).1 = 0 := sE ((hu'_val j₀).trans h0)
              rcases h : x (e j₀).1 with v | ⟨gv, s, tp⟩
              · simp [L0, α, h, LL] at hhi
              · simp [L0, α, h, hu0, J7, LL] at hhi
            · have hu1 : u' (e j₀).1 = 1 := sE ((hu'_val j₀).trans h1)
              rcases h : x (e j₀).1 with v | ⟨gv, s, tp⟩
              · simp [L0, α, h, LL] at hhi
              · simp [L0, α, h, hu1, ZO, LL] at hhi
          · simp only [L9, fF, fM, true_and] at hi
            dsimp only [L0, α] at hi
            rcases h : x i with v | ⟨gv, s, tp⟩
            · rw [h] at hi; cases hi
            · exact fF.mpr ⟨fM i, by rw [h]; rfl⟩
        exact (k6_ hsub).trans (by
          rw [Finset.card_erase_of_mem (e j₀).2, hcond.2.2.1])
      · exfalso; linarith
  · have hid : M7 sign b m x = x := dif_neg hcond
    rw [hid]
    refine ⟨hx.1, hx.2.1, hx.2.2.1, fun hgt => ?_⟩
    rcases hx.2.2.2 hgt with htop | hle
    · exact Or.inl htop
    · by_cases htop : ∑ i, LX sign (Ll sign (x i)) = b
      · exact Or.inl htop
      · have hne : (L9 x).card ≠ m := fun hce => hcond ⟨hgt, hx.2.2.1, hce, htop⟩
        exact Or.inr (by omega)
theorem Qh {n : ℕ} (sign : Bool) (b : ℤ) (m : ℕ)
    {x : Fin n → Lk} (hx : Lb sign x ≤ (b : ℝ) - 1) :
    M7 sign b m x = x :=
  dif_neg fun h => (not_lt_of_ge hx) h.1
theorem Zz {n : ℕ} {roots : Fin n → F2}
    (sign : Bool) (a b : ℤ) {m : ℕ} (hm : 2 ≤ m)
    (g : Fin n → F2) (α : Fin n → Option (Fin 2)) :
    let D : Set (Fin n → uI) :=
      L0 sign g α ⁻¹' MI roots sign a b m
    Continuous (fun u : D => M7 sign b m (L0 sign g α u.1)) := by
  have hsc_c : Continuous (L0 sign g α) := by
    refine cP fun i => ?_
    dsimp only [L0]; cases α i with
    | none => exact cC
    | some s =>
      dsimp only [Qm]; cases sign
      · exact (LU (g i) s).comp
          (unitInterval.continuous_symm.comp (cA i))
      · exact (LU (g i) s).comp (cA i)
  let suppOf : (Fin n → Option (Fin 2)) → Finset (Fin n) :=
    fun β => fU.filter fun i => (β i).isSome = true
  suffices hrec : ∀ k : ℕ, ∀ (g' : Fin n → F2) (α' : Fin n → Option (Fin 2)),
      (suppOf α').card = k →
      (Continuous (L0 sign g' α')) →
      Continuous (fun u : L0 sign g' α' ⁻¹' MI roots sign a b m =>
        M7 sign b m (L0 sign g' α' u.1)) from
    hrec (suppOf α).card g α rfl hsc_c
  intro k
  induction k with
  | zero =>
    intro g' α' hk hc'
    refine (hc'.comp cV).congr fun u => Eq.symm (dif_neg fun ⟨_, _, hce, _⟩ => by
      have hsub : L9 (L0 sign g' α' u.1) ⊆ suppOf α' := fun i hi => by
        simp only [L9, suppOf, fF, fM, true_and] at hi ⊢
        dsimp only [L0] at hi; cases h : α' i <;> simp [h, LL] at hi ⊢
      have := k6_ hsub; omega)
  | succ k ih =>
    intro g' α' hk hc'
    let D := L0 sign g' α' ⁻¹' MI roots sign a b m
    have hH_c : Continuous (fun u : D => Lb sign (L0 sign g' α' u.1)) :=
      (Z1 sign).comp (hc'.comp cV)
    by_cases hlt : k + 1 < m
    · refine (hc'.comp cV).congr fun u => Eq.symm (dif_neg fun ⟨_, _, hce, _⟩ => by
        have hsub : L9 (L0 sign g' α' u.1) ⊆ suppOf α' := fun i hi => by
          simp only [L9, suppOf, fF, fM, true_and] at hi ⊢
          dsimp only [L0] at hi; cases h : α' i <;> simp [h, LL] at hi ⊢
        have := k6_ hsub; omega)
    · by_cases heq : k + 1 = m
      · let h₀ : ℤ := ∑ i : Fin n, match α' i with
          | none => LX sign (g' i) | some s => LX sign (JQ sign (g' i) s)
        by_cases hr_ok : 1 ≤ b - h₀ ∧ b - h₀ ≤ (m : ℤ) - 1
        · let r : ℕ := (b - h₀).toNat
          have hr : (r : ℤ) = b - h₀ := Int.toNat_of_nonneg (by omega)
          have hr1 : 1 ≤ r := by omega
          have hrm : r + 1 ≤ m := by omega
          let S_lo : Set D := {u | Lb sign (L0 sign g' α' u.1) ≤ (b : ℝ) - 1}
          let S_hi : Set D := {u | (b : ℝ) - 1 ≤ Lb sign (L0 sign g' α' u.1)}
          refine Mb
            (a1_ hH_c cC) (a1_ cC hH_c)
            (fun u => le_total (Lb sign (L0 sign g' α' u.1)) ((b : ℝ) - 1))
            ((hc'.comp cV).continuousOn.congr
              fun u hu => Qh sign b m hu) ?_
          rw [mP]
          let e : Fin m ≃ suppOf α' := MJ (suppOf α') (hk.trans heq)
          have ht_c : Continuous (fun w : S_hi => fun j : Fin m => (w.1.1 (e j).1).1) :=
            cP fun j => cV.comp
              ((cA (e j).1).comp (cV.comp cV))
          have hmr_c : Continuous (fun w : S_hi =>
              Ln m r (fun j : Fin m => (w.1.1 (e j).1).1)) := by
            refine (Jn m r hm hr1 hrm).comp_continuous ht_c fun w => ?_
            have hsum_eq : Lb sign (L0 sign g' α' w.1.1) =
                (h₀ : ℝ) + ∑ j : Fin m, (w.1.1 (e j).1).1 := by
              have hpt : ∀ i : Fin n, Mx sign (L0 sign g' α' w.1.1 i) =
                  (match α' i with
                    | none => (LX sign (g' i) : ℝ)
                    | some s => (LX sign (JQ sign (g' i) s) : ℝ)) +
                  (if i ∈ suppOf α' then (w.1.1 i).1 else 0) := fun i => by
                dsimp only [L0, suppOf]
                cases h : α' i with
                | none =>
                  have hni : i ∉ suppOf α' := by simp [suppOf, h]
                  rw [if_neg hni, add_zero]; cases sign <;> simp [Mx, LX, QU]
                | some s =>
                  have hsi : i ∈ suppOf α' := by simp [suppOf, h]
                  rw [if_pos hsi]; exact ZG sign (g' i) s _
              simp only [Lb, hpt, fA, ← Finset.sum_filter,
                Finset.filter_mem_eq_inter, Finset.univ_inter]
              congr 1
              · simp only [h₀, Int.cast_sum]
                refine fS rfl fun i _ => by cases α' i <;> simp
              · rw [← Finset.sum_coe_sort (suppOf α'), ← k1_ e]
            have hr_c : (r : ℝ) = (b : ℝ) - (h₀ : ℝ) := by exact_mod_cast hr
            exact ⟨fun j => (w.1.1 (e j).1).2,
              by linarith [show (b : ℝ) - 1 ≤ _ from w.2],
              by linarith [w.1.2.2.2.1]⟩
          have hu'_c : Continuous (fun w : S_hi => fun i : Fin n =>
              if hi : i ∈ suppOf α' then
                (⟨min 1 (max 0 (Ln m r (fun j => (w.1.1 (e j).1).1)
                  (e.symm ⟨i, hi⟩))), by positivity, e1_ _ _⟩ : uI)
              else w.1.1 i) := cP fun i => by
            by_cases hi : i ∈ suppOf α'
            · simp only [dif_pos hi]
              exact (cC.min (cC.max
                ((cA (e.symm ⟨i, hi⟩)).comp hmr_c))).subtype_mk _
            · simp only [dif_neg hi]
              exact (cA i).comp (cV.comp cV)
          exact (hc'.comp hu'_c).congr fun w => (Zw sign b hm g' α'
            (suppOf α') rfl (hk.trans heq) h₀ rfl r hr hr1 hrm w.1.1 w.2 w.1.2.2.2.1).symm
        ·
          refine (hc'.comp cV).congr fun u => Eq.symm (dif_neg fun ⟨hgt, hhi, hce, htop_ne⟩ => by
          have hsub : L9 (L0 sign g' α' u.1) ⊆ suppOf α' := fun i hi => by
            simp only [L9, suppOf, fF, fM, true_and] at hi ⊢
            dsimp only [L0] at hi; cases h : α' i <;> simp [h, LL] at hi ⊢
          have hsupp : L9 (L0 sign g' α' u.1) = suppOf α' :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          have hbase : ∑ i, LX sign (Mj sign (L0 sign g' α' u.1 i)) = h₀ := by
            refine fS rfl fun i _ => ?_
            dsimp only [L0]
            cases h : α' i with
            | none => rfl
            | some s =>
              have hi : i ∈ L9 (L0 sign g' α' u.1) := by
                rw [hsupp]; simp [suppOf, h]
              have hi' : LL (Qm sign (g' i) s (u.1 i)) = true := by
                have := (fF.mp hi).2; simpa [L0, h] using this
              have h0 : (u.1 i).1 ≠ 0 := fun h0 => by
                rw [show u.1 i = 0 from sE h0, J7] at hi'; cases hi'
              have h1 : (u.1 i).1 ≠ 1 := fun h1 => by
                rw [show u.1 i = 1 from sE h1, ZO] at hi'; cases hi'
              have hpos : 0 < (u.1 i).1 := e9_ (u.1 i).2.1 (Ne.symm h0)
              have hlt1 : (u.1 i).1 < 1 := e9_ (u.1 i).2.2 h1
              cases sign
              · change LX false (Mj false (L7 (g' i) s
                  ⟨1 - (u.1 i).1, by linarith, by linarith⟩)) = _
                rw [La (g' i) s ⟨1 - (u.1 i).1, by linarith, by linarith⟩]; rfl
              · change LX true (Mj true (L7 (g' i) s (u.1 i))) = _
                rw [La (g' i) s ⟨(u.1 i).1, hpos, hlt1⟩]; rfl
          have hdec := ZN sign (L0 sign g' α' u.1)
          rw [hbase] at hdec
          have hs0 : 0 < ∑ i ∈ L9 (L0 sign g' α' u.1),
              Ql sign (L0 sign g' α' u.1 i) :=
            d9_ (fun i hi => (Mn sign (fF.mp hi).2).1)
              (Finset.card_pos.mp (by omega))
          have hsm : ∑ i ∈ L9 (L0 sign g' α' u.1),
              Ql sign (L0 sign g' α' u.1 i) < (m : ℝ) :=
            (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp
              (by change 0 < (L9 _).card; rw [hce]; omega))
              fun i hi => (Mn sign (fF.mp hi).2).2).trans_eq
              (by simp; exact hce)
          have h1 : h₀ < b := by exact_mod_cast (show (h₀ : ℝ) < (b : ℝ) by linarith)
          have h2 : b - 1 < h₀ + (m : ℤ) := by
            exact_mod_cast (show ((b - 1 : ℤ) : ℝ) < ((h₀ + m : ℤ) : ℝ) by push_cast; linarith)
          have hne : b - h₀ ≠ (m : ℤ) := fun he => htop_ne <| by
            rw [QO, hbase, hce]; omega
          exact hr_ok ⟨by omega, by omega⟩)
      ·
        have hgt_m : m < k + 1 := by omega
        let h₀ : ℤ := ∑ i : Fin n, match α' i with
          | none => LX sign (g' i) | some s => LX sign (JQ sign (g' i) s)
        let Idx : Type := Bool ⊕ (suppOf α' × Bool)
        let piece : Idx → Set D := fun idx => match idx with
          | Sum.inl false => {u | Lb sign (L0 sign g' α' u.1) ≤ (b : ℝ) - 1}
          | Sum.inl true =>
              if h₀ + ((k + 1 : ℕ) : ℤ) = b then
                {u | (b : ℝ) - 1 ≤ Lb sign (L0 sign g' α' u.1)}
              else ∅
          | Sum.inr ⟨i, fl⟩ => {u | (u.1 i.1).1 = if fl then 1 else 0}
        refine LO (S := piece)
          (fun idx => match idx with
            | Sum.inl false => a1_ hH_c cC
            | Sum.inl true => by
              dsimp only [piece]; split_ifs
              · exact a1_ cC hH_c
              · exact isClosed_empty
            | Sum.inr ⟨i, fl⟩ => a2_
              (cV.comp
                ((cA i.1).comp cV)) cC)
          (fun u => ?_)
          (fun idx => ?_)
        · by_cases hle : Lb sign (L0 sign g' α' u.1) ≤ (b : ℝ) - 1
          · exact ⟨Sum.inl false, hle⟩
          · have hgt : (b : ℝ) - 1 < Lb sign (L0 sign g' α' u.1) := not_le.mp hle
            by_cases hbd : ∃ i : suppOf α', (u.1 i.1).1 = 0 ∨ (u.1 i.1).1 = 1
            · rcases hbd with ⟨i, h0 | h1⟩
              · exact ⟨Sum.inr (i, false), h0⟩
              · exact ⟨Sum.inr (i, true), h1⟩
            · push Not at hbd
              have hsupp : L9 (L0 sign g' α' u.1) = suppOf α' := by
                ext i; simp only [L9, suppOf, fF, fM, true_and]
                dsimp only [L0]
                cases h : α' i with
                | none => simp [LL]
                | some s =>
                  have hi : i ∈ suppOf α' := by simp [suppOf, h]
                  obtain ⟨h0, h1⟩ := hbd ⟨i, hi⟩
                  have hp : 0 < (u.1 i).1 := e9_ (u.1 i).2.1 (Ne.symm h0)
                  have hl : (u.1 i).1 < 1 := e9_ (u.1 i).2.2 h1
                  simp only [Option.isSome_some, iff_true]
                  cases sign
                  · change LL (L7 (g' i) s
                      ⟨1 - (u.1 i).1, by linarith, by linarith⟩) = true
                    rw [La (g' i) s ⟨1 - (u.1 i).1, by linarith, by linarith⟩]; rfl
                  · change LL (L7 (g' i) s (u.1 i)) = true
                    rw [La (g' i) s ⟨(u.1 i).1, hp, hl⟩]; rfl
              have htop : ∑ i, LX sign (Ll sign (L0 sign g' α' u.1 i)) = b :=
                (u.2.2.2.2 hgt).resolve_right (by rw [hsupp, hk]; omega)
              have htop_eq : ∑ i, LX sign (Ll sign (L0 sign g' α' u.1 i)) =
                  h₀ + ((k + 1 : ℕ) : ℤ) := by
                rw [QO, hsupp, hk]; congr 1
                refine fS rfl fun i _ => ?_
                dsimp only [L0]
                cases h : α' i with
                | none => rfl
                | some s =>
                  obtain ⟨h0, h1⟩ := hbd ⟨i, by simp [suppOf, h]⟩
                  have hp : 0 < (u.1 i).1 := e9_ (u.1 i).2.1 (Ne.symm h0)
                  have hl : (u.1 i).1 < 1 := e9_ (u.1 i).2.2 h1
                  cases sign
                  · change LX false (Mj false (L7 (g' i) s
                      ⟨1 - (u.1 i).1, by linarith, by linarith⟩)) = _
                    rw [La (g' i) s ⟨1 - (u.1 i).1, by linarith, by linarith⟩]; rfl
                  · change LX true (Mj true (L7 (g' i) s (u.1 i))) = _
                    rw [La (g' i) s ⟨(u.1 i).1, hp, hl⟩]; rfl
              have hcone : h₀ + ((k + 1 : ℕ) : ℤ) = b := htop_eq.symm.trans htop
              exact ⟨Sum.inl true, by dsimp only [piece]; rw [if_pos hcone]; exact hgt.le⟩
        · rcases idx with (_ | _) | ⟨i₀, fl⟩
          · exact (hc'.comp cV).continuousOn.congr
              fun u hu => Qh sign b m hu
          · dsimp only [piece]; split_ifs with hcone
            · refine (hc'.comp cV).continuousOn.congr fun u hu => ?_
              by_cases hgt : (b : ℝ) - 1 < Lb sign (L0 sign g' α' u.1)
              · refine dif_neg fun hc => hc.2.2.2 ?_
                have hpos_all : ∀ i ∈ suppOf α', 0 < (u.1 i).1 := fun i hi => by
                  by_contra h0
                  have hu0 : (u.1 i).1 = 0 := le_antisymm (not_lt.mp h0) (u.1 i).2.1
                  have hHle : Lb sign (L0 sign g' α' u.1) ≤
                      (h₀ : ℝ) + ((k : ℕ) : ℝ) := by
                    have hpt : ∀ j : Fin n, Mx sign (L0 sign g' α' u.1 j) =
                        (match α' j with
                          | none => (LX sign (g' j) : ℝ)
                          | some s => (LX sign (JQ sign (g' j) s) : ℝ)) +
                        (if j ∈ suppOf α' then (u.1 j).1 else 0) := fun j => by
                      dsimp only [L0, suppOf]
                      cases h : α' j with
                      | none =>
                        have hnj : j ∉ suppOf α' := by simp [suppOf, h]
                        rw [if_neg hnj, add_zero]; cases sign <;> simp [Mx, LX, QU]
                      | some s =>
                        have hsj : j ∈ suppOf α' := by simp [suppOf, h]
                        rw [if_pos hsj]; exact ZG sign (g' j) s _
                    simp only [Lb, hpt, fA, ← Finset.sum_filter,
                      Finset.filter_mem_eq_inter, Finset.univ_inter]
                    have h0eq : (∑ j : Fin n, match α' j with
                        | none => (LX sign (g' j) : ℝ)
                        | some s => (LX sign (JQ sign (g' j) s) : ℝ)) = (h₀ : ℝ) := by
                      simp only [h₀, Int.cast_sum]
                      exact fS rfl fun j _ => by cases α' j <;> simp
                    rw [h0eq, ← a8_ _ _ hi, hu0, zero_add]
                    have hle_k : ∑ j ∈ (suppOf α').erase i, (u.1 j).1 ≤ (k : ℝ) :=
                      (Finset.sum_le_sum fun j _ => (u.1 j).2.2).trans (by
                        simp [Finset.card_erase_of_mem hi, hk])
                    linarith
                  have hb_eq : (b : ℝ) = (h₀ : ℝ) + (k : ℝ) + 1 := by
                    have : (b : ℝ) = ((h₀ + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hcone.symm
                    push_cast at this; linarith
                  linarith
                have htop_sum : ∑ i, LX sign (Ll sign (L0 sign g' α' u.1 i)) =
                    h₀ + ((k + 1 : ℕ) : ℤ) := by
                  have hpt : ∀ i : Fin n,
                      LX sign (Ll sign (L0 sign g' α' u.1 i)) =
                        (match α' i with
                          | none => LX sign (g' i)
                          | some s => LX sign (JQ sign (g' i) s)) +
                        (if i ∈ suppOf α' then (1 : ℤ) else 0) := fun i => by
                    dsimp only [L0]
                    cases h : α' i with
                    | none => simp [suppOf, h, Ll]
                    | some s =>
                      have hi : i ∈ suppOf α' := by simp [suppOf, h]
                      have hp := hpos_all i hi
                      rw [if_pos hi]
                      by_cases h1 : (u.1 i).1 = 1
                      · have hu1 : u.1 i = 1 := sE h1; simp only [hu1, ZO, Ll, Pc]
                      · have hl : (u.1 i).1 < 1 := e9_ (u.1 i).2.2 h1
                        cases sign
                        · change LX false (Ll false (L7 (g' i) s
                            ⟨1 - (u.1 i).1, by linarith, by linarith⟩)) = _
                          rw [La (g' i) s ⟨1 - (u.1 i).1, by linarith, by linarith⟩]
                          exact Pc false (g' i) s
                        · change LX true (Ll true (L7 (g' i) s (u.1 i))) = _
                          rw [La (g' i) s ⟨(u.1 i).1, hp, hl⟩]
                          exact Pc true (g' i) s
                  simp [hpt, fA, hk, h₀]
                exact htop_sum.trans hcone
              · exact Qh sign b m (not_lt.mp hgt)
            · exact continuousOn_empty _
          ·
            obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp
              (fF.mp i₀.2).2
            let α'' : Fin n → Option (Fin 2) := Function.update α' i₀.1 none
            let g'' : Fin n → F2 := Function.update g' i₀.1
              (if fl then P2 sign (g' i₀.1) s₀ else JQ sign (g' i₀.1) s₀)
            have hsupp'' : suppOf α'' = (suppOf α').erase i₀.1 := by
              ext j; by_cases hj : j = i₀.1
              · subst hj; simp [suppOf, α'']
              · simp [suppOf, α'', hj]
            have hk'' : (suppOf α'').card = k := by
              rw [hsupp'', Finset.card_erase_of_mem i₀.2, hk]; omega
            have heq_cube : ∀ u : piece (Sum.inr (i₀, fl)),
                L0 sign g' α' u.1.1 = L0 sign g'' α'' u.1.1 := fun u => by
              funext j; by_cases hj : j = i₀.1
              · subst hj; simp only [L0, α'', g'', Function.update_self, hs₀]
                have hu : (u.1.1 i₀.1).1 = if fl then 1 else 0 := u.2
                cases fl
                · rw [show u.1.1 i₀.1 = 0 from sE hu, J7]; rfl
                · rw [show u.1.1 i₀.1 = 1 from sE hu, ZO]; rfl
              · simp [L0, α'', g'', hj]
            have hc'' : Continuous (L0 sign g'' α'') := by
              refine cP fun j => ?_
              dsimp only [L0]; cases α'' j with
              | none => exact cC
              | some s =>
                dsimp only [Qm]; cases sign
                · exact (LU (g'' j) s).comp
                    (unitInterval.continuous_symm.comp (cA j))
                · exact (LU (g'' j) s).comp (cA j)
            rw [mP]
            refine ((ih g'' α'' hk'' hc'').comp
              ((cV.comp cV).subtype_mk fun u =>
                show L0 sign g'' α'' u.1.1 ∈ MI roots sign a b m by
                  rw [← heq_cube u]; exact u.1.2)).congr fun u => by
              change M7 sign b m (L0 sign g'' α'' u.1.1) =
                M7 sign b m (L0 sign g' α' u.1.1)
              rw [heq_cube u]
theorem Je {n : ℕ} {roots : Fin n → F2}
    {sign : Bool} {a b : ℤ} (ha : a ≤ 0) (hb : 1 ≤ b) {m : ℕ} (hm : 2 ≤ m) :
    Continuous (fun x : MI roots sign a b m =>
      (⟨M7 sign b m x.1, Jd ha hb hm x.2⟩ :
        MI roots sign a b (m - 1))) := by
  refine Continuous.subtype_mk (Zp _ fun g α => ?_) _
  let flip : (Fin n → uI) → (Fin n → uI) :=
    fun u i => if sign then u i else unitInterval.symm (u i)
  have hflip_c : Continuous flip := cP fun i => by
    cases sign
    · exact unitInterval.continuous_symm.comp (cA i)
    · exact cA i
  exact ((Zz (roots := roots) sign a b hm g α).comp
    ((hflip_c.comp cV).subtype_mk fun u => by
      change L0 sign g α (flip u.1) ∈ MI roots sign a b m
      rw [← Ze]; exact u.2)).congr fun u => by
    change M7 sign b m (L0 sign g α (flip u.1)) =
      M7 sign b m (L2 g α u.1)
    rw [← Ze]
def Ja {n : ℕ} (roots : Fin n → F2) (sign : Bool) (b : ℤ) (v : Fin n → F2) : Prop :=
  (∀ i, v i ∈ L8 (roots i)) ∧ ∑ i, LX sign (v i) = b ∧
    ∀ (i : Fin n) (s : Fin 2), MU sign (v i) s ∈ L8 (roots i)
open Classical in
def MO {n : ℕ} (roots : Fin n → F2) (sign : Bool) (b : ℤ)
    (x : Fin n → Lk) : Fin n → Lk :=
  let v : Fin n → F2 := fun i => Ll sign (x i)
  if h : (b : ℝ) - 1 < Lb sign x ∧
      ∃ i : Fin n, ∃ s : Fin 2, MU sign (v i) s ∉ L8 (roots i) then
    let i₀ : Fin n := Classical.choose h.2
    let s_bad : Fin 2 := Classical.choose (fG h.2)
    let s₀ : Fin 2 := QF s_bad
    Function.update x i₀ (MF sign (v i₀) s₀
      ⟨min 1 (max 0 (Lo sign (x i₀) + (Lb sign x - ((b : ℝ) - 1)))),
        by positivity, e1_ _ _⟩)
  else x
def Jq {n : ℕ} (roots : Fin n → F2) (sign : Bool) (a b : ℤ) :
    Set (Fin n → Lk) :=
  {x | x ∈ Qa roots ∧ (a : ℝ) ≤ Lb sign x ∧ Lb sign x ≤ (b : ℝ) ∧
    ((b : ℝ) - 1 < Lb sign x → Ja roots sign b (fun i => Ll sign (x i)))}
theorem PA {n : ℕ} (roots : Fin n → F2) (sign : Bool) {a b : ℤ}
    (ha : a ≤ 0) (hb : 1 ≤ b) :
    (∀ x ∈ MI roots sign a b 1,
      MO roots sign b x ∈ Jq roots sign a b) ∧
    (∀ x, Lb sign x ≤ (b : ℝ) - 1 → MO roots sign b x = x) ∧
    Continuous (fun x : MI roots sign a b 1 =>
      MO roots sign b x.1) := by
  have hcd_nn : ∀ z : Lk, 0 ≤ Lo sign z := fun z => by
    rcases z with _ | ⟨_, _, t⟩; simp [Lo]; cases sign <;> dsimp [Lo] <;> linarith [t.2.1, t.2.2]
  have hval_cone : ∀ (x : Fin n → Lk) (hxP : x ∈ Qa roots)
      (hlo : (b : ℝ) - 1 ≤ Lb sign x) (hhi : Lb sign x ≤ (b : ℝ))
      (v : Fin n → F2) (hv : ∀ i, Ll sign (x i) = v i)
      (hvb : ∑ i, LX sign (v i) = b)
      (hex : ∃ i : Fin n, ∃ s : Fin 2, MU sign (v i) s ∉ L8 (roots i)),
      let i₀ : Fin n := Classical.choose hex
      let s₀ : Fin 2 := QF (Classical.choose (fG hex))
      let un : ℝ := Lo sign (x i₀) + (Lb sign x - ((b : ℝ) - 1))
      0 ≤ un ∧ un ≤ 1 ∧ MU sign (v i₀) s₀ ∈ L8 (roots i₀) ∧
      MO roots sign b x = Function.update x i₀
        (MF sign (v i₀) s₀ ⟨min 1 (max 0 un), by positivity, e1_ _ _⟩) := by
    intro x hxP hlo hhi v hv hvb hex
    let i₀ : Fin n := Classical.choose hex
    let s_bad : Fin 2 := Classical.choose (fG hex)
    have hbad : MU sign (v i₀) s_bad ∉ L8 (roots i₀) :=
      fG (fG hex)
    let s₀ : Fin 2 := QF s_bad
    have hs₀ : MU sign (v i₀) s₀ ∈ L8 (roots i₀) := by
      obtain ⟨s, hs⟩ := P0 sign (roots i₀)
        (hv i₀ ▸ QQ sign (hxP i₀))
      have hne : s ≠ s_bad := fun he => hbad (he ▸ hs)
      have hse : s = s₀ := by
        change s = QF s_bad; generalize s_bad = sb at hne ⊢; fin_cases s <;> fin_cases sb <;> simp [QF] at hne ⊢
      exact hse ▸ hs
    have hH := Zd sign x
    have hveq : (fun i => Ll sign (x i)) = v := funext hv
    simp only [hv, hvb] at hH
    let un : ℝ := Lo sign (x i₀) + (Lb sign x - ((b : ℝ) - 1))
    have hun0 : 0 ≤ un := by have := hcd_nn (x i₀); linarith
    have hun1 : un ≤ 1 := by
      have : un = 1 - ∑ j ∈ fU.erase i₀, Lo sign (x j) := by
        have hsp := a8_ fU (fun j => Lo sign (x j))
          (fM i₀)
        dsimp only [un]; linarith
      have hnn : 0 ≤ ∑ j ∈ fU.erase i₀, Lo sign (x j) :=
        fN fun j _ => hcd_nn (x j)
      linarith
    refine ⟨hun0, hun1, hs₀, ?_⟩
    by_cases hgt : (b : ℝ) - 1 < Lb sign x
    · revert i₀ s_bad hbad s₀ hs₀ hveq un hun0 hun1 hex
      have hvv : v = fun i => Ll sign (x i) := (funext hv).symm
      subst hvv
      intro hex i₀ s_bad hbad s₀ hs₀ hveq un hun0 hun1
      unfold MO; dsimp only; rw [dif_pos ⟨hgt, hex⟩]
    · have heqH : Lb sign x = (b : ℝ) - 1 := le_antisymm (not_lt.mp hgt) hlo
      dsimp only [MO]; rw [dif_neg (fun h => hgt h.1)]
      have hune : min 1 (max 0 un) = Lo sign (x i₀) := by
        rw [e6_ hun0, e8_ hun1]; dsimp [un]; linarith
      symm; refine Function.update_eq_self_iff.mpr ?_
      by_cases hpos : 0 < Lo sign (x i₀)
      · have hdir : MU sign (v i₀) (Qg (x i₀)) ∈ L8 (roots i₀) :=
          hv i₀ ▸ PE sign (hxP i₀) hpos
        have hne : Qg (x i₀) ≠ s_bad := fun he => hbad (he ▸ hdir)
        have hd0 : Qg (x i₀) = s₀ := by
          generalize Qg (x i₀) = c at hne
          change c = QF s_bad; generalize s_bad = sb at hne ⊢; fin_cases c <;> fin_cases sb <;> simp [QF] at hne ⊢
        have := Qf sign (x i₀)
        rw [hv i₀, hd0] at this
        convert this using 2; exact sE hune
      · have h0 : Lo sign (x i₀) = 0 := le_antisymm (not_lt.mp hpos) (hcd_nn (x i₀))
        have hsub0 : (⟨min 1 (max 0 un), by positivity, e1_ _ _⟩ : uI) = 0 :=
          sE (hune.trans h0)
        change MF sign (v i₀) s₀ ⟨min 1 (max 0 un), by positivity, e1_ _ _⟩ = x i₀
        rw [hsub0, MM, ← hv i₀]
        rcases hxi : x i₀ with gv | ⟨gv, sv, tv⟩
        · rfl
        · exfalso; rw [hxi] at h0; cases sign <;> dsimp [Lo] at h0 <;> linarith [tv.2.1, tv.2.2]
  have hfix : ∀ x, Lb sign x ≤ (b : ℝ) - 1 → MO roots sign b x = x :=
    fun x hx => by dsimp only [MO]; exact dif_neg fun h => (not_lt_of_ge hx) h.1
  have hmem : ∀ x ∈ MI roots sign a b 1,
      MO roots sign b x ∈ Jq roots sign a b := fun x hx => by
    by_cases hgt : (b : ℝ) - 1 < Lb sign x
    · have hvb : ∑ i, LX sign (Ll sign (x i)) = b := QL hx hgt
      let v : Fin n → F2 := fun i => Ll sign (x i)
      by_cases hex : ∃ i : Fin n, ∃ s : Fin 2, MU sign (v i) s ∉ L8 (roots i)
      · obtain ⟨hun0, hun1, hs₀, hfeq⟩ :=
          hval_cone x hx.1 hgt.le hx.2.2.1 v (fun _ => rfl) hvb hex
        rw [hfeq]
        let i₀ := Classical.choose hex
        let s₀ := QF (Classical.choose (fG hex))
        let un := Lo sign (x i₀) + (Lb sign x - ((b : ℝ) - 1))
        have hHnew : Lb sign (Function.update x i₀ (MF sign (v i₀) s₀
            ⟨min 1 (max 0 un), by positivity, e1_ _ _⟩)) = (b : ℝ) - 1 := by
          dsimp only [Lb]
          rw [← a8_ _ _ (fM i₀), Function.update_self, Qi]
          have hmm : (⟨min 1 (max 0 un), by positivity, e1_ _ _⟩ : uI).1 = un := by
            dsimp only; rw [e6_ hun0, e8_ hun1]
          rw [hmm]
          have hrest : ∑ j ∈ fU.erase i₀,
              Mx sign (Function.update x i₀ (MF sign (v i₀) s₀
                ⟨min 1 (max 0 un), by positivity, e1_ _ _⟩) j) =
              Lb sign x - Mx sign (x i₀) := by
            have h1 : ∑ j ∈ fU.erase i₀,
                Mx sign (Function.update x i₀ (MF sign (v i₀) s₀
                  ⟨min 1 (max 0 un), by positivity, e1_ _ _⟩) j) =
                ∑ j ∈ fU.erase i₀, Mx sign (x j) :=
              fS rfl fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [h1]
            linarith [a8_ fU (fun j => Mx sign (x j))
              (fM i₀), show Lb sign x = ∑ j, Mx sign (x j) from rfl]
          have hxi₀ : Mx sign (x i₀) = (LX sign (v i₀) : ℝ) - Lo sign (x i₀) := by
            have := Qi sign (v i₀) (Qg (x i₀))
              ⟨Lo sign (x i₀), hcd_nn (x i₀), by
                rcases x i₀ with _ | ⟨_, _, t⟩; simp [Lo]; cases sign <;> dsimp [Lo] <;>
                  linarith [t.2.1, t.2.2]⟩
            rwa [Qf] at this
          rw [hrest, hxi₀]; dsimp only [un]; ring
        have ha_le : (a : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast (show a ≤ b - 1 by omega)
        refine ⟨fun j => ?_, by linarith, by linarith, fun h => by linarith⟩
        by_cases hj : j = i₀
        · subst hj; rw [Function.update_self]
          exact QS sign (QQ sign (hx.1 i₀)) hs₀ _
        · rw [Function.update_of_ne hj]; exact hx.1 j
      · have hid : MO roots sign b x = x := by dsimp only [MO]; exact dif_neg fun h => hex h.2
        rw [hid]; push Not at hex
        exact ⟨hx.1, hx.2.1, hx.2.2.1, fun _ =>
          ⟨fun i => QQ sign (hx.1 i), hvb, hex⟩⟩
    · rw [hfix x (not_lt.mp hgt)]
      exact ⟨hx.1, hx.2.1, hx.2.2.1, fun h => (hgt h).elim⟩
  refine ⟨hmem, hfix, Zp _ fun g α => ?_⟩
  let D : Set (Fin n → uI) := L2 g α ⁻¹' MI roots sign a b 1
  have hpc : Continuous (fun u : D => L2 g α u.1) :=
    (Q4 g α).comp cV
  have hHc : Continuous (fun u : D => Lb sign (L2 g α u.1)) :=
    (Z1 sign).comp hpc
  let vOf : (Fin n → Bool) → Fin n → F2 := fun ε i => match α i with
    | none => g i
    | some s => if ε i then g i * FreeGroup.of s else g i
  let Idx : Type := Option (Fin n → Bool)
  let piece : Idx → Set D := fun o => match o with
    | none => {u | Lb sign (L2 g α u.1) ≤ (b : ℝ) - 1}
    | some ε =>
        if ∑ i, LX sign (vOf ε i) = b then
          {u | (b : ℝ) - 1 ≤ Lb sign (L2 g α u.1) ∧
            ∀ i, match α i with
              | none => True
              | some s =>
                  if ε i = sign then True
                  else (u.1 i).1 = if ε i then 1 else 0}
        else ∅
  have htop_on_piece : ∀ ε (hvb : ∑ i, LX sign (vOf ε i) = b) (u : D),
      (b : ℝ) - 1 < Lb sign (L2 g α u.1) →
      (∀ i, match α i with
        | none => True
        | some s => if ε i = sign then True else (u.1 i).1 = if ε i then 1 else 0) →
      ∀ i, Ll sign (L2 g α u.1 i) = vOf ε i := by
    intro ε hvb u hgt hcond
    refine (Qu sign
      ((QL u.2 hgt).trans hvb.symm)).mpr fun i => ?_
    have hi := hcond i
    dsimp only [L2, vOf]
    cases h : α i with
    | none => simp [dist, Lg]
    | some s =>
      rw [h] at hi
      by_cases hes : ε i = sign
      ·
        have hle_all : ∀ j : Fin n,
            LX sign (Ll sign (L2 g α u.1 j)) ≤ LX sign (vOf ε j) := fun j => by
          have hj := hcond j; dsimp only [L2, vOf]
          cases h' : α j with
          | none => exact le_rfl
          | some sj =>
            rw [h'] at hj
            by_cases hes' : ε j = sign
            · rw [hes']; dsimp only [L7]
              by_cases h0 : (u.1 j).1 = 0 <;> by_cases h1 : (u.1 j).1 = 1 <;>
                cases sign <;> simp [h0, h1, Ll, P2, LX, ZU, PO]
            · rw [if_neg hes'] at hj
              cases hej : ε j
              · rw [hej] at hj; simp only [Bool.false_eq_true, ite_false] at hj
                have huj : u.1 j = 0 := sE hj; simp [hej, huj, MN, Ll]
              · rw [hej] at hj; simp only [ite_true] at hj
                have huj : u.1 j = 1 := sE hj; simp [hej, huj, Q8, Ll]
        have heq_chi := (Finset.sum_eq_sum_iff_of_le fun j _ => hle_all j).mp
          ((QL u.2 hgt).trans hvb.symm) i (fM i)
        dsimp only [L2, vOf] at heq_chi; rw [h] at heq_chi
        have hne := ME (g i) s
        cases hei : ε i
        · have hsf : sign = false := hei ▸ hes.symm; subst hsf
          simp only [Bool.false_eq_true, ite_false] at heq_chi ⊢
          have hu1 : (u.1 i).1 ≠ 1 := fun h1 => by
            have hu1' : u.1 i = 1 := sE h1
            simp [hei, hu1', Q8, Ll, LX, ZU, PO] at heq_chi
          rw [← MN (g i) s, JS]
          have : ((0 : uI) : ℝ) = 0 := rfl
          rw [this, sub_zero, abs_of_nonneg (u.1 i).2.1]
          exact e9_ (u.1 i).2.2 hu1
        · have hst : sign = true := hei ▸ hes.symm; subst hst
          simp only [ite_true] at heq_chi ⊢
          have hu0 : (u.1 i).1 ≠ 0 := fun h0 => by
            have hu0' : u.1 i = 0 := sE h0
            simp [hei, hu0', MN, Ll, LX, ZU, PO] at heq_chi
          rw [← Q8 (g i) s, JS]
          have : ((1 : uI) : ℝ) = 1 := rfl
          rw [this, abs_sub_comm, abs_of_nonneg (by linarith [(u.1 i).2.2])]
          linarith [e9_ (u.1 i).2.1 (Ne.symm hu0)]
      · rw [if_neg hes] at hi
        cases hei : ε i
        · rw [hei] at hi; simp only [Bool.false_eq_true, ite_false] at hi ⊢
          have hui : u.1 i = 0 := sE hi; simp [hui, dist, Lg]
        · rw [hei] at hi; simp only [ite_true] at hi ⊢
          have hui : u.1 i = 1 := sE hi; simp [hui, dist, Lg]
  have hpiece_cl : ∀ o : Idx, IsClosed (piece o) := by
    rintro (_ | ε)
    · exact a1_ hHc cC
    · dsimp only [piece]; split_ifs
      · have hci : IsClosed {u : D | ∀ i : Fin n, match α i with | none => True | some _ => if ε i = sign then True else (u.1 i).1 = if ε i then 1 else 0} := by
          rw [show {u : D | ∀ i : Fin n, match α i with | none => True | some _ => if ε i = sign then True else (u.1 i).1 = if ε i then 1 else 0} = ⋂ i : Fin n, {u : D | match α i with | none => True | some _ => if ε i = sign then True else (u.1 i).1 = if ε i then 1 else 0} by ext; simp]
          exact isClosed_iInter fun i : Fin n => by
            cases α i with
            | none => exact isClosed_univ
            | some _ =>
              by_cases hes : ε i = sign <;> simp only [hes, ite_true, ite_false]
              · exact isClosed_univ
              · exact a2_ (cV.comp ((cA i).comp cV)) cC
        exact (a1_ cC hHc).inter hci
      · exact isClosed_empty
  refine LO (S := piece) hpiece_cl
    (fun u => ?_)
    (fun o => ?_)
  · by_cases hle : Lb sign (L2 g α u.1) ≤ (b : ℝ) - 1
    · exact ⟨none, hle⟩
    · have hgt : (b : ℝ) - 1 < Lb sign (L2 g α u.1) := not_le.mp hle
      let ε : Fin n → Bool := fun i => match α i with
        | none => false
        | some _ =>
            if (u.1 i).1 = 0 then false
            else if (u.1 i).1 = 1 then true
            else sign
      have hv_eq : ∀ i, vOf ε i = Ll sign (L2 g α u.1 i) := fun i => by
        change (match α i with | none => g i | some s => if ε i then g i * FreeGroup.of s else g i) =
          Ll sign (match α i with | none => Sum.inl (g i) | some s => L7 (g i) s (u.1 i))
        cases ha : α i with
        | none => rfl
        | some s =>
          have hεi : ε i = if (u.1 i).1 = 0 then false else if (u.1 i).1 = 1 then true else sign := by
            simp [ε, ha]
          rw [hεi]
          by_cases h0 : (u.1 i).1 = 0
          · simp [L7, h0, Ll]
          · by_cases h1 : (u.1 i).1 = 1
            · simp [L7, h0, h1, Ll]
            · cases sign <;> simp [L7, h0, h1, Ll, P2]
      have hvb : ∑ i, LX sign (vOf ε i) = b := by
        simp only [hv_eq]; exact QL u.2 hgt
      refine ⟨some ε, ?_⟩
      dsimp only [piece]; rw [if_pos hvb]
      refine ⟨hgt.le, fun i => ?_⟩
      cases h : α i with
      | none => trivial
      | some s =>
        have hεi : ε i = if (u.1 i).1 = 0 then false else if (u.1 i).1 = 1 then true else sign := by
          simp [ε, h]
        rw [hεi]
        by_cases h0 : (u.1 i).1 = 0
        · simp only [if_pos h0]; by_cases hs : false = sign <;> simp [hs, h0]
        · by_cases h1 : (u.1 i).1 = 1
          · simp only [if_neg h0, if_pos h1]; by_cases hs : true = sign <;> simp [hs, h1]
          · simp only [if_neg h0, if_neg h1, ite_true]
  · rcases o with _ | ε
    · exact hpc.continuousOn.congr fun u hu => hfix _ hu
    · dsimp only [piece]; split_ifs with hvb
      · by_cases hex : ∃ i : Fin n, ∃ s : Fin 2,
            MU sign (vOf ε i) s ∉ L8 (roots i)
        · let i₀ := Classical.choose hex
          let s₀ := QF (Classical.choose (fG hex))
          let S' : Set D := {u | (b : ℝ) - 1 ≤ Lb sign (L2 g α u.1) ∧ ∀ i, match α i with | none => True | some _ => if ε i = sign then True else (u.1 i).1 = if ε i then 1 else 0}
          change ContinuousOn _ S'
          rw [mP]
          have hcd_i₀ : Continuous (fun w : S' =>
              (LX sign (vOf ε i₀) : ℝ) - Mx sign (L2 g α w.1.1 i₀)) :=
            cC.sub <| by
              cases sign
              · exact (Qe.comp ((cA i₀).comp
                  (hpc.comp cV))).neg
              · exact Qe.comp ((cA i₀).comp
                  (hpc.comp cV))
          have hun_c : Continuous (fun w : S' =>
              ((LX sign (vOf ε i₀) : ℝ) - Mx sign (L2 g α w.1.1 i₀)) +
                (Lb sign (L2 g α w.1.1) - ((b : ℝ) - 1))) :=
            hcd_i₀.add ((hHc.comp cV).sub cC)
          have hupd_c : Continuous (fun w : S' => Function.update (L2 g α w.1.1) i₀
              (MF sign (vOf ε i₀) s₀
                ⟨min 1 (max 0 (((LX sign (vOf ε i₀) : ℝ) -
                  Mx sign (L2 g α w.1.1 i₀)) +
                  (Lb sign (L2 g α w.1.1) - ((b : ℝ) - 1)))),
                  by positivity, e1_ _ _⟩)) :=
            cP fun j => by
              by_cases hj : j = i₀
              · subst hj; simp only [Function.update_self]
                exact (Qo sign (vOf ε i₀) s₀).comp
                  ((cC.min (cC.max hun_c)).subtype_mk _)
              · simp only [Function.update_of_ne hj]
                exact (cA j).comp (hpc.comp cV)
          refine hupd_c.congr fun w => ?_
          symm
          dsimp only [Set.domRestrict]
          by_cases hgt : (b : ℝ) - 1 < Lb sign (L2 g α w.1.1)
          · have htop : ∀ i, Ll sign (L2 g α w.1.1 i) = vOf ε i :=
              htop_on_piece ε hvb w.1 hgt w.2.2
            obtain ⟨_, _, _, hfeq⟩ := hval_cone (L2 g α w.1.1) w.1.2.1
              w.2.1 w.1.2.2.2.1 (vOf ε) htop hvb hex
            rw [hfeq]
            have hcd_eq : (LX sign (vOf ε i₀) : ℝ) -
                Mx sign (L2 g α w.1.1 i₀) =
                Lo sign (L2 g α w.1.1 i₀) := by
              have := Qi sign (Ll sign (L2 g α w.1.1 i₀))
                (Qg (L2 g α w.1.1 i₀))
                ⟨Lo sign (L2 g α w.1.1 i₀), hcd_nn _, by
                  rcases L2 g α w.1.1 i₀ with _ | ⟨_, _, t⟩; simp [Lo]; cases sign <;>
                    dsimp [Lo] <;> linarith [t.2.1, t.2.2]⟩
              rw [Qf, htop i₀] at this; linarith
            rw [hcd_eq]
          · have heqH : Lb sign (L2 g α w.1.1) = (b : ℝ) - 1 :=
              le_antisymm (not_lt.mp hgt) w.2.1
            rw [hfix _ heqH.le]
            symm; refine Function.update_eq_self_iff.mpr ?_
            set q : uI := ⟨min 1 (max 0
              ((LX sign (vOf ε i₀) : ℝ) - Mx sign (L2 g α w.1.1 i₀) +
                (Lb sign (L2 g α w.1.1) - ((b : ℝ) - 1)))),
              by positivity, e1_ _ _⟩
            have hqv : q.1 = min 1 (max 0 ((LX sign (vOf ε i₀) : ℝ) -
                Mx sign (L2 g α w.1.1 i₀))) := by
              change min 1 (max 0 (_ + (Lb sign (L2 g α w.1.1) - ((b : ℝ) - 1)))) = _
              rw [heqH, sub_self, add_zero]
            clear_value q
            obtain h | ⟨s, h⟩ : α i₀ = none ∨ ∃ s, α i₀ = some s := by
              cases α i₀ with | none => exact Or.inl rfl | some s => exact Or.inr ⟨s, rfl⟩
            · simp only [L2, vOf, h] at hqv ⊢
              rw [show q = 0 from sE (by rw [hqv]; cases sign <;> simp [LX, Mx, QU]),
                MM]
            · have hi₀ : if ε i₀ = sign then True else (w.1.1 i₀).1 = if ε i₀ then 1 else 0 := by
                have := w.2.2 i₀; simpa [h] using this
              simp only [L2, vOf, h] at hqv ⊢
              by_cases hes : ε i₀ = sign
              · cases hei : ε i₀
                · have hsf : sign = false := hei ▸ hes.symm; subst hsf
                  simp only [hei, Bool.false_eq_true, ite_false, Mx, LX, QG] at hqv ⊢
                  have hsub : q = w.1.1 i₀ := sE (by
                    rw [hqv]; push_cast
                    rw [show -(chi (g i₀) : ℝ) - (-((chi (g i₀) : ℝ) + (w.1.1 i₀).1)) =
                      (w.1.1 i₀).1 by ring, e6_ (w.1.1 i₀).2.1,
                      e8_ (w.1.1 i₀).2.2])
                  rw [hsub]
                  by_cases h0 : (w.1.1 i₀).1 = 0
                  · rw [show w.1.1 i₀ = 0 from sE h0, MM, MN]
                  · have hmemP : L7 (g i₀) s (w.1.1 i₀) ∈ Ld (roots i₀) := by
                      simpa [L2, h] using w.1.2.1 i₀
                    have hdesc : g i₀ * FreeGroup.of s ∈ L8 (roots i₀) := by
                      dsimp only [L7] at hmemP; rw [dif_neg h0] at hmemP
                      by_cases h1 : (w.1.1 i₀).1 = 1
                      · rw [dif_pos h1] at hmemP; exact hmemP
                      · rw [dif_neg h1] at hmemP; exact hmemP.2
                    have hbad : MU false (vOf ε i₀)
                        (Classical.choose (fG hex)) ∉ L8 (roots i₀) :=
                      fG (fG hex)
                    have hne : s ≠ Classical.choose (fG hex) := fun he =>
                      hbad (by rw [← he]; simpa [vOf, h, hei, MU] using hdesc)
                    have hse : s₀ = s := by
                      dsimp only [s₀]
                      generalize Classical.choose (fG hex) = sb at hne
                      fin_cases s <;> fin_cases sb <;> simp [QF] at hne ⊢
                    rw [hse]; rfl
                · have hst : sign = true := hei ▸ hes.symm; subst hst
                  simp only [hei, ite_true, Mx, LX, QG, ZU, PO] at hqv ⊢
                  have hsub : q = unitInterval.symm (w.1.1 i₀) := sE (by
                    rw [hqv]; push_cast
                    change _ = 1 - (w.1.1 i₀).1
                    rw [show (chi (g i₀) : ℝ) + 1 - ((chi (g i₀) : ℝ) + (w.1.1 i₀).1) =
                      1 - (w.1.1 i₀).1 by ring,
                      e6_ (by linarith [(w.1.1 i₀).2.2]),
                      e8_ (by linarith [(w.1.1 i₀).2.1])])
                  rw [hsub]
                  by_cases h1 : (w.1.1 i₀).1 = 1
                  · have hw1 : w.1.1 i₀ = 1 := sE h1
                    rw [hw1, unitInterval.symm_one, MM, Q8]
                  · have hmemP : L7 (g i₀) s (w.1.1 i₀) ∈ Ld (roots i₀) := by
                      simpa [L2, h] using w.1.2.1 i₀
                    have hdesc : g i₀ ∈ L8 (roots i₀) := by
                      dsimp only [L7] at hmemP
                      by_cases h0 : (w.1.1 i₀).1 = 0
                      · rw [dif_pos h0] at hmemP; exact hmemP
                      · rw [dif_neg h0, dif_neg h1] at hmemP; exact hmemP.1
                    have hbad : MU true (vOf ε i₀)
                        (Classical.choose (fG hex)) ∉ L8 (roots i₀) :=
                      fG (fG hex)
                    have hne : s ≠ Classical.choose (fG hex) := fun he =>
                      hbad (by rw [← he]; simpa [vOf, h, hei, MU] using hdesc)
                    have hse : s₀ = s := by
                      dsimp only [s₀]
                      generalize Classical.choose (fG hex) = sb at hne
                      fin_cases s <;> fin_cases sb <;> simp [QF] at hne ⊢
                    rw [hse]; simp [MF]
              · rw [if_neg hes] at hi₀
                cases hei : ε i₀
                · simp only [hei, Bool.false_eq_true, ite_false] at hi₀ hqv ⊢
                  have hw0 : w.1.1 i₀ = 0 := sE hi₀
                  rw [hw0, MN] at hqv ⊢
                  rw [show q = 0 from sE (by rw [hqv]; cases sign <;> simp [LX, Mx, QU]),
                    MM]
                · simp only [hei, ite_true] at hi₀ hqv ⊢
                  have hw1 : w.1.1 i₀ = 1 := sE hi₀
                  rw [hw1, Q8] at hqv ⊢
                  rw [show q = 0 from sE (by rw [hqv]; cases sign <;> simp [LX, Mx, QU]),
                    MM]
        · refine hpc.continuousOn.congr fun u hu => ?_
          by_cases hgt : (b : ℝ) - 1 < Lb sign (L2 g α u.1)
          · have htop := htop_on_piece ε hvb u hgt hu.2
            dsimp only [MO]; exact dif_neg fun h => hex (by simp only [← htop]; exact h.2)
          · exact hfix _ (not_lt.mp hgt)
      · exact continuousOn_empty _
def Mo (sign : Bool) (v : F2) (y : Icc (-1 : ℝ) 1) : Lk :=
  if hy : 0 ≤ y.1 then
    MF sign v 0 ⟨y.1, hy, y.2.2⟩
  else
    MF sign v 1 ⟨-y.1, by linarith [not_le.mp hy], by linarith [y.2.1]⟩
theorem P5 (sign : Bool) (v : F2) : Continuous (Mo sign v) := by
  refine Mb
    (a1_ cC cV)
    (a1_ cV cC)
    (fun y => le_total 0 y.1) ?_ ?_
  · rw [mP]
    exact ((Qo sign v 0).comp
      ((cV.comp cV).subtype_mk
        fun y => ⟨y.2, y.1.2.2⟩)).congr fun y => by change MF sign v 0 _ = Mo sign v y.1; unfold Mo; rw [dif_pos (show (0 : ℝ) ≤ y.1.1 from y.2)]; rfl
  · rw [mP]
    refine ((Qo sign v 1).comp
      ((cV.comp cV).neg.subtype_mk
        fun y => ⟨neg_nonneg.mpr y.2, neg_le.mp y.1.2.1⟩)).congr
      fun y => ?_
    change _ = Mo sign v y.1; dsimp only [Mo]; split_ifs with hy
    · have h0 : y.1.1 = 0 := le_antisymm y.2 hy
      have a : (⟨-y.1.1, neg_nonneg.mpr y.2, neg_le.mp y.1.2.1⟩ : uI) = 0 := sE (by simp [h0])
      have b : (⟨y.1.1, hy, y.1.2.2⟩ : uI) = 0 := sE h0
      change MF sign v 1 ⟨-y.1.1, neg_nonneg.mpr y.2, neg_le.mp y.1.2.1⟩ = _
      rw [a, b, MM, MM]
    · rfl
theorem ZM (sign : Bool) (v : F2) (y : Icc (-1 : ℝ) 1) :
    Mx sign (Mo sign v y) = (LX sign v : ℝ) - |y.1| := by
  dsimp only [Mo]; split_ifs with hy
  · rw [Qi, abs_of_nonneg hy]
  · rw [Qi, abs_of_neg (not_le.mp hy)]
theorem Qt (sign : Bool) (v : F2) (y : Icc (-1 : ℝ) 1)
    (hy1 : |y.1| < 1) :
    Ll sign (Mo sign v y) = v ∧
      Le sign (Mo sign v y) = y.1 := by
  have habs := abs_lt.mp hy1
  by_cases h0 : y.1 = 0
  · have : Mo sign v y = Sum.inl v := by
      have h0' : (0 : ℝ) ≤ y.1 := by linarith
      dsimp only [Mo]; rw [dif_pos h0', ← MM sign v 0]; congr 1; exact sE h0
    rw [this, h0]; exact ⟨rfl, by simp [Le, Lo]⟩
  · dsimp only [Mo]; split_ifs with hy
    · have hp : 0 < y.1 := e9_ hy (Ne.symm h0)
      refine ⟨JI sign v 0 habs.2, ?_⟩
      cases sign
      · change Le false (L7 v 0 ⟨y.1, hy, y.2.2⟩) = y.1
        rw [La v 0 ⟨y.1, hp, habs.2⟩]; simp [Le, Qg, Lo]
      · change Le true
          (L7 (v * (FreeGroup.of 0)⁻¹) 0 ⟨1 - y.1, by linarith, by linarith⟩) = y.1
        rw [La _ 0 ⟨1 - y.1, by linarith, by linarith⟩]
        simp [Le, Qg, Lo]
    · have hn : y.1 < 0 := not_le.mp hy
      have hp : 0 < -y.1 := by linarith
      have hl : -y.1 < 1 := by linarith
      refine ⟨JI sign v 1 hl, ?_⟩
      cases sign
      · change Le false (L7 v 1 ⟨-y.1, hp.le, hl.le⟩) = y.1
        rw [La v 1 ⟨-y.1, hp, hl⟩]; simp [Le, Qg, Lo]
      · change Le true
          (L7 (v * (FreeGroup.of 1)⁻¹) 1 ⟨1 - -y.1, by linarith, by linarith⟩) = y.1
        rw [La _ 1 ⟨1 - -y.1, by linarith, by linarith⟩]
        simp [Le, Qg, Lo]
theorem Zm (sign : Bool) (z : Lk) :
    let y : ℝ := Le sign z
    ∃ hy : y ∈ Icc (-1 : ℝ) 1,
      Mo sign (Ll sign z) ⟨y, hy⟩ = z := by
  have hbd : 0 ≤ Lo sign z ∧ Lo sign z ≤ 1 := by
    rcases z with _ | ⟨_, _, t⟩; simp [Lo]; cases sign <;> dsimp [Lo] <;>
      exact ⟨by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩
  have hy : Le sign z ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [Le]; split_ifs <;> constructor <;> linarith
  refine ⟨hy, ?_⟩
  by_cases h0 : Lo sign z = 0
  · have hy0 : Le sign z = 0 := by simp [Le, h0]
    dsimp only [Mo]; rw [dif_pos (show (0 : ℝ) ≤ Le sign z by rw [hy0])]
    have hrec := Qf sign z
    have h0sub : (⟨Le sign z, show (0 : ℝ) ≤ _ by rw [hy0], hy.2⟩ : uI) = 0 :=
      sE hy0
    rw [h0sub, MM]
    rcases z with gv | ⟨gv, sv, tv⟩
    · rfl
    · exfalso; cases sign <;> dsimp [Lo] at h0 <;> linarith [tv.2.1, tv.2.2]
  · have hp : 0 < Lo sign z := e9_ hbd.1 (Ne.symm h0)
    have hrec := Qf sign z
    by_cases hd : Qg z = 0
    · have hye : Le sign z = Lo sign z := by simp [Le, hd]
      dsimp only [Mo]; rw [dif_pos (hye ▸ hbd.1)]
      rw [← hd]; convert hrec using 2; exact sE hye
    · have hd1 : Qg z = 1 := by generalize Qg z = c at hd; fin_cases c; exact (hd rfl).elim; rfl
      have hye : Le sign z = -Lo sign z := by simp [Le, hd1]
      dsimp only [Mo]; rw [dif_neg (by linarith : ¬ 0 ≤ Le sign z)]
      rw [← hd1]; convert hrec using 2; exact sE (by linarith)
def PI {n : ℕ} (roots : Fin n → F2) (sign : Bool) {a b : ℤ}
    (ha : a ≤ 0) (hb : 1 ≤ b) :
    Mv n {v : Fin n → F2 // Ja roots sign b v}
      (Jq roots sign a b) :=
  let Idx := {v : Fin n → F2 // Ja roots sign b v}
  let X := Jq roots sign a b
  have hy_icc : ∀ {y : Fin n → ℝ}, (MC n).toFun y ≤ 1 → ∀ i, y i ∈ Icc (-1 : ℝ) 1 :=
    fun {y} hy i => abs_le.mp ((fC (f := fun j => |y j|)
      (fun j _ => g4_ _) (fM i)).trans hy)
  let l1Map : Idx → {y : Fin n → ℝ // (MC n).toFun y ≤ 1} → X := fun v y =>
    ⟨fun i => Mo sign (v.1 i) ⟨y.1 i, hy_icc y.2 i⟩, by
      have hH : Lb sign (fun i => Mo sign (v.1 i) ⟨y.1 i, hy_icc y.2 i⟩) =
          (b : ℝ) - (MC n).toFun y.1 := by
        simp only [Lb, ZM, mE]
        rw [← Int.cast_sum, v.2.2.1]; rfl
      have hnn : 0 ≤ (MC n).toFun y.1 := fN (s := fU) fun (i : Fin n) _ => g4_ (y.1 i)
      have hle1 : (MC n).toFun y.1 ≤ 1 := y.2
      have ha_le : (a : ℝ) ≤ (b : ℝ) - 1 := by exact_mod_cast (show a ≤ b - 1 by omega)
      refine ⟨fun i => ?_, by linarith, by linarith, fun hgt => ?_⟩
      · dsimp only [Mo]; split_ifs
        · exact QS sign (v.2.1 i) (v.2.2.2 i 0) _
        · exact QS sign (v.2.1 i) (v.2.2.2 i 1) _
      · have hlt1 : (MC n).toFun y.1 < 1 := by linarith
        have htop : (fun i => Ll sign (Mo sign (v.1 i) ⟨y.1 i, hy_icc y.2 i⟩)) = v.1 :=
          funext fun i => (Qt sign (v.1 i) ⟨y.1 i, hy_icc y.2 i⟩
            ((fC (f := fun j => |y.1 j|) (fun j _ => g4_ _)
              (fM i)).trans_lt hlt1)).1
        rw [htop]; exact v.2⟩
  have hl1_c : ∀ v : Idx, Continuous (l1Map v) := fun v =>
    (cP fun i => (P5 sign (v.1 i)).comp
      (((cA i).comp cV).subtype_mk _)).subtype_mk _
  let charM : Idx → L4 n → X := fun v u => l1Map v ((MC n).diskHomeo.symm u)
  let openS : Idx → Set X := fun v =>
    {x | (b : ℝ) - 1 < Lb sign x.1 ∧ ∀ i, Ll sign (x.1 i) = v.1 i}
  have hopen_eq : ∀ v : Idx, openS v =
      {x : X | (b : ℝ) - 1 < Lb sign x.1 ∧ ∀ i, dist (x.1 i) (Sum.inl (v.1 i)) < 1} :=
    fun v => by
      ext x; simp only [openS, d5_]
      exact and_congr_right fun hgt =>
        Qu sign ((x.2.2.2.2 hgt).2.1.trans v.2.2.1.symm)
  let invL1 : ∀ v : Idx, openS v → Fin n → ℝ :=
    fun _ x i => Le sign (x.1.1 i)
  have hinvL1_c : ∀ v : Idx, Continuous (invL1 v) := fun v =>
    cP fun i =>
      let proj_i : openS v → QZ sign (v.1 i) := fun x =>
        ⟨x.1.1 i, ((Qu sign ((x.1.2.2.2.2 x.2.1).2.1.trans v.2.2.1.symm)).mp x.2.2) i, x.2.2 i⟩
      have hpi : Continuous proj_i :=
        ((cA i).comp (cV.comp cV)).subtype_mk _
      (Ju sign (v.1 i)).comp hpi
  have hinvL1_lt : ∀ (v : Idx) (x : openS v), (MC n).toFun (invL1 v x) < 1 := fun v x => by
    have habs : ∀ i : Fin n, |Le sign (x.1.1 i)| = Lo sign (x.1.1 i) :=
      fun i => by
        have hnn : 0 ≤ Lo sign (x.1.1 i) := by
          rcases x.1.1 i with _ | ⟨_, _, t⟩; simp [Lo]; cases sign <;> dsimp [Lo] <;>
            linarith [t.2.1, t.2.2]
        dsimp only [Le]; split_ifs <;> simp [abs_of_nonneg hnn]
    change ∑ i : Fin n, |Le sign (x.1.1 i)| < 1
    simp only [habs]
    have hH := Zd sign x.1.1
    have htop : ∑ i, LX sign (Ll sign (x.1.1 i)) = b := (x.1.2.2.2.2 x.2.1).2.1
    rw [htop] at hH; linarith [x.2.1]
  { charMap := charM
    charCont := fun v => (hl1_c v).comp (MC n).diskHomeo.symm.continuous
    openSet := openS
    isOpen_set := fun v => by
      rw [hopen_eq v]
      refine (isOpen_lt cC ((Z1 sign).comp
        cV)).inter ?_
      change IsOpen {x : X | ∀ i : Fin n, dist (x.1 i) (Sum.inl (v.1 i)) < 1}
      rw [show {x : X | ∀ i : Fin n, dist (x.1 i) (Sum.inl (v.1 i)) < 1} = ⋂ i : Fin n, {x : X | dist (x.1 i) (Sum.inl (v.1 i)) < 1} by ext; simp]
      exact isOpen_iInter_of_finite fun i : Fin n =>
        isOpen_lt (((cA i).comp cV).dist cC)
          cC
    disjoint := fun {v₁ v₂} hne => Set.disjoint_left.mpr fun x h1 h2 =>
      hne (sE (funext fun i => (h1.2 i).symm.trans (h2.2 i)))
    invMap := fun v x => (MC n).fwd (invL1 v x)
    invCont := fun v => (MC n).homeomorph.continuous.comp (hinvL1_c v)
    inv_norm_lt := fun v x => by rw [(MC n).norm_fwd]; exact hinvL1_lt v x
    right_inv := fun v x => by
      dsimp only [charM]
      have hsym : (MC n).diskHomeo.symm ⟨(MC n).fwd (invL1 v x),
          by rw [mC, dZ, (MC n).norm_fwd]; exact (hinvL1_lt v x).le⟩ =
          ⟨invL1 v x, (hinvL1_lt v x).le⟩ := by
        apply (MC n).diskHomeo.injective; rw [hA]; rfl
      rw [hsym]; apply sE; funext i
      obtain ⟨_, he⟩ := Zm sign (x.1.1 i)
      simpa [x.2.2 i] using he
    left_inv := fun v u hu => by
      let y := (MC n).diskHomeo.symm u
      have hylt : (MC n).toFun y.1 < 1 := by
        have := ((MC n).diskHomeo_mem_ball y).mp (by
          rw [hA, mB, dZ]; exact hu)
        exact this
      have hH : Lb sign (charM v u).1 = (b : ℝ) - (MC n).toFun y.1 := by
        simp only [charM, l1Map, y, Lb, ZM, mE]
        rw [← Int.cast_sum, v.2.2.1]; rfl
      have hx : charM v u ∈ openS v := ⟨by linarith, fun i =>
        (Qt sign (v.1 i) ⟨y.1 i, hy_icc y.2 i⟩
          ((fC (f := fun j => |y.1 j|) (fun j _ => g4_ _)
            (fM i)).trans_lt hylt)).1⟩
      refine ⟨hx, ?_⟩
      have hinv : invL1 v ⟨charM v u, hx⟩ = y.1 := funext fun i =>
        (Qt sign (v.1 i) ⟨y.1 i, hy_icc y.2 i⟩
          ((fC (f := fun j => |y.1 j|) (fun j _ => g4_ _)
            (fM i)).trans_lt hylt)).2
      rw [hinv]
      exact congrArg Subtype.val ((MC n).diskHomeo.apply_symm_apply u)
    bdry_out := fun v u w hmem => by
      let y := (MC n).diskHomeo.symm (L6 n u)
      have hy1 : (MC n).toFun y.1 = 1 := ((MC n).diskHomeo_mem_sphere y).mp (by
        rw [hA]; exact u.2)
      have hH : Lb sign (charM v (L6 n u)).1 = (b : ℝ) - 1 := by
        simp only [charM, l1Map, y, Lb, ZM, mE]
        rw [← Int.cast_sum, v.2.2.1]; change (b : ℝ) - (MC n).toFun y.1 = (b : ℝ) - 1; rw [hy1]
      linarith [hmem.1]
    isOpen_of_cells := fun U ⟨V, hVo, hUV⟩ hchar => by
      have hunion : (⋃ v : Idx, openS v) = {x : X | (b : ℝ) - 1 < Lb sign x.1} := by
        ext x; simp only [mem_iUnion, openS, d5_]
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨⟨_, x.2.2.2.2 h⟩, h, fun _ => rfl⟩⟩
      rw [Metric.isOpen_iff]
      intro x hxU
      by_contra hball
      have hx : ∀ ε > 0, ∃ y : X, y ∈ Uᶜ ∧ dist y x < ε := fun ε hε => by
        by_contra hno
        exact hball ⟨ε, hε, fun y hyd => Classical.byContradiction fun hyU => hno ⟨y, hyU, hyd⟩⟩
      refine (?_ : x ∉ U) hxU
      obtain ⟨δ, cubes, hδ, hcov⟩ := Qr x.1
      let vset : Finset (Fin n → F2) := cubes.biUnion fun c =>
        fU.image fun ε : Fin n → Bool => fun i : Fin n => match c.2 i with
          | none => c.1 i | some s => if ε i then c.1 i * FreeGroup.of s else c.1 i
      classical
      let B0 : Set X := {y : X | Lb sign y.1 ≤ (b : ℝ) - 1} ∩ Vᶜ
      have hB0c : IsClosed B0 :=
        (a1_ ((Z1 sign).comp cV)
          cC).inter hVo.isClosed_compl
      let Bv : (Fin n → F2) → Set X := fun v =>
        if hv : Ja roots sign b v then
          charM ⟨v, hv⟩ '' ((charM ⟨v, hv⟩ ⁻¹' U)ᶜ)
        else ∅
      have hBvc : ∀ v, IsClosed (Bv v) := fun v => by
        dsimp only [Bv]; split_ifs with hv
        · exact ((isClosed_compl_iff.mpr (hchar ⟨v, hv⟩)).isCompact.image
            ((hl1_c ⟨v, hv⟩).comp (MC n).diskHomeo.symm.continuous)).isClosed
        · exact isClosed_empty
      let B : Set X := B0 ∪ ⋃ v ∈ vset, Bv v
      have hBc : IsClosed B := hB0c.union (vset.finite_toSet.isClosed_biUnion fun v _ => hBvc v)
      have hsubB : ∀ y : X, dist y.1 x.1 < δ → y ∈ Uᶜ → y ∈ B := fun y hyd hyU => by
        by_cases hgt : (b : ℝ) - 1 < Lb sign y.1
        · right
          let v : Fin n → F2 := fun i => Ll sign (y.1 i)
          have hv : Ja roots sign b v := y.2.2.2.2 hgt
          have hy_op : y ∈ openS ⟨v, hv⟩ := ⟨hgt, fun _ => rfl⟩
          have hvu : v ∈ vset := by
            obtain ⟨c, hc, u, hu⟩ := hcov y.1 hyd
            refine Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image.mpr ?_⟩
            let εc : Fin n → Bool := fun i => match c.2 i with
              | none => false
              | some _ => if (u i).1 = 0 then false else if (u i).1 = 1 then true else sign
            refine ⟨εc, fM _, funext fun i => ?_⟩
            change (match c.2 i with | none => c.1 i | some s => if εc i then c.1 i * FreeGroup.of s else c.1 i) =
              Ll sign (y.1 i)
            rw [← hu]; dsimp only [L2]
            cases hc2 : c.2 i with
            | none => rfl
            | some s =>
              have hεi : εc i = if (u i).1 = 0 then false else if (u i).1 = 1 then true else sign := by
                simp [εc, hc2]
              rw [hεi]
              by_cases h0 : (u i).1 = 0
              · simp [L7, h0, Ll]
              · by_cases h1 : (u i).1 = 1
                · simp [L7, h0, h1, Ll]
                · cases sign <;> simp [L7, h0, h1, Ll, P2]
          refine d1_.mpr ⟨v, hvu, ?_⟩
          dsimp only [Bv]; rw [dif_pos hv]
          let u₀ : L4 n := ⟨(MC n).fwd (invL1 ⟨v, hv⟩ ⟨y, hy_op⟩), by
            rw [mC, dZ, (MC n).norm_fwd]
            exact (hinvL1_lt ⟨v, hv⟩ ⟨y, hy_op⟩).le⟩
          have hcu : charM ⟨v, hv⟩ u₀ = y := by
            dsimp only [charM, u₀]
            have hsym : (MC n).diskHomeo.symm ⟨(MC n).fwd (invL1 ⟨v, hv⟩ ⟨y, hy_op⟩), _⟩ =
                ⟨invL1 ⟨v, hv⟩ ⟨y, hy_op⟩, (hinvL1_lt ⟨v, hv⟩ ⟨y, hy_op⟩).le⟩ :=
              (MC n).diskHomeo.injective (by rw [hA]; rfl)
            rw [hsym]; apply sE; funext i
            obtain ⟨_, he⟩ := Zm sign (y.1 i)
            exact he
          exact ⟨u₀, fun huU => hyU (hcu ▸ huU), hcu⟩
        · left
          have hno : y ∉ ⋃ v : Idx, openS v := by rw [hunion]; exact hgt
          have hynV : y ∉ V := fun hyV => by
            have : y ∈ U \ ⋃ v : Idx, openS v := hUV.symm ▸ ⟨hyV, hno⟩
            exact hyU this.1
          exact ⟨not_lt.mp hgt, hynV⟩
      have hxB : x ∈ B := by
        by_contra hxn
        obtain ⟨ε, hε, hdisj⟩ := Metric.isOpen_iff.mp hBc.isOpen_compl x hxn
        obtain ⟨y, hyU, hyd⟩ := hx (min ε δ) (lt_min hε hδ)
        exact hdisj (mB.mpr (hyd.trans_le (e1_ _ _)))
          (hsubB y (hyd.trans_le (e2_ _ _)) hyU)
      rcases hxB with ⟨hle, hxnV⟩ | hxv
      · intro hxU
        have hno : x ∉ ⋃ v : Idx, openS v := by rw [hunion]; exact not_lt.mpr (show Lb sign x.1 ≤ (b : ℝ) - 1 from hle)
        have : x ∈ V \ ⋃ v : Idx, openS v := hUV ▸ ⟨hxU, hno⟩
        exact hxnV this.1
      · rcases d1_.mp hxv with ⟨v, _, hbv⟩
        dsimp only [Bv] at hbv; split_ifs at hbv with hv
        · rcases hbv with ⟨u₀, hu₀, rfl⟩; exact hu₀
        · exact False.elim hbv }
theorem L02 {n d : ℕ} (hn : 2 ≤ n) (hdn : d < n) (roots : Fin n → F2)
    (sign : Bool) {a b : ℤ} (ha : a ≤ 0) (hb : 1 ≤ b)
    (g : L4 d → Qa roots) (hg : Continuous g)
    (hlo : ∀ y, (a : ℝ) ≤ Lb sign (g y).1)
    (hhi : ∀ y, Lb sign (g y).1 ≤ (b : ℝ))
    (hbdry : ∀ z : L5 d, Lb sign (g (L6 d z)).1 = 0) :
    ∃ g' : L4 d → Qa roots, Continuous g' ∧
      (∀ y, (a : ℝ) ≤ Lb sign (g' y).1) ∧
      (∀ y, Lb sign (g' y).1 ≤ ((b - 1 : ℤ) : ℝ)) ∧
      (∀ z : L5 d, g' (L6 d z) = g (L6 d z)) := by
  have hb0 : (0 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hstageA : ∀ m : ℕ, 1 ≤ m →
      (∃ gm : L4 d → MI roots sign a b m, Continuous gm ∧
        ∀ z, (gm (L6 d z)).1 = (g (L6 d z)).1) →
      ∃ g1 : L4 d → MI roots sign a b 1, Continuous g1 ∧
        ∀ z, (g1 (L6 d z)).1 = (g (L6 d z)).1 := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ k ih =>
      intro _ ⟨gm, hgm, hgm_b⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ⟨gm, hgm, hgm_b⟩
      · have hm2 : 2 ≤ k + 1 := by omega
        let ret := fun x : MI roots sign a b (k + 1) =>
          (⟨M7 sign b (k + 1) x.1, Jd ha hb hm2 x.2⟩ :
            MI roots sign a b k)
        have hret_c : Continuous ret := Je ha hb hm2
        exact ih hkpos ⟨ret ∘ gm, hret_c.comp hgm, fun z =>
          (Qh sign b (k + 1)
            (by rw [hgm_b z, hbdry z]; exact hb0)).trans (hgm_b z)⟩
  obtain ⟨g1, hg1, hg1_b⟩ := hstageA n (by omega)
    ⟨fun y => ⟨(g y).1, (g y).2, hlo y, hhi y, fun _ =>
        Or.inr ((k7_ _).trans (by simp))⟩,
      (cV.comp hg).subtype_mk _, fun _ => rfl⟩
  obtain ⟨hc1_mem, hc1_fix, hc1_c⟩ := PA roots sign ha hb
  let g2 : L4 d → Jq roots sign a b :=
    fun y => ⟨MO roots sign b (g1 y).1, hc1_mem (g1 y).1 (g1 y).2⟩
  have hg2_c : Continuous g2 := (hc1_c.comp hg1).subtype_mk _
  have hg2_b : ∀ z, (g2 (L6 d z)).1 = (g (L6 d z)).1 := fun z =>
    (hc1_fix (g1 (L6 d z)).1 (by rw [hg1_b z, hbdry z]; exact hb0)).trans (hg1_b z)
  let F := PI roots sign ha hb
  obtain ⟨g3, hg3_c, hg3_out, hg3_fix⟩ := F.eliminate_disk hdn g2 hg2_c
  refine ⟨fun y => ⟨(g3 y).1, (g3 y).2.1⟩,
    (cV.comp hg3_c).subtype_mk _,
    fun y => (g3 y).2.2.1,
    fun y => ?_,
    fun z => sE ?_⟩
  · push_cast; by_contra hlt
    have hgt : (b : ℝ) - 1 < Lb sign (g3 y).1 := not_le.mp hlt
    exact hg3_out y ⟨_, (g3 y).2.2.2.2 hgt⟩ (by exact ⟨hgt, fun _ => rfl⟩)
  · have hno : ∀ v, g2 (L6 d z) ∉ F.openSet v := fun v hv => by
      have : Lb sign (g2 (L6 d z)).1 = 0 := by rw [hg2_b z, hbdry z]
      have hv' : (b : ℝ) - 1 < Lb sign (g2 (L6 d z)).1 ∧ _ := hv; linarith [hv'.1]
    exact (congrArg Subtype.val (hg3_fix (L6 d z) hno)).trans (hg2_b z)
theorem Zi {n : ℕ} (hn : 2 ≤ n) (roots : Fin n → F2) :
    M5 (n - 2) {x : Fin n → Lk | x ∈ Qa roots ∧ Z8 n x = 0} := by
  let W : Set (Fin n → Lk) := {x | x ∈ Qa roots ∧ Z8 n x = 0}
  intro d hd f hf
  have hdn : d < n := by omega
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  ·
    let i0 : Fin n := ⟨0, by omega⟩
    have hshift : ∀ (k : ℕ) (sign : Bool) (v : F2), v ∈ L8 (roots i0) →
        ∃ v' ∈ L8 (roots i0), LX sign v' = LX sign v - (k : ℤ) := by
      intro k
      induction k with
      | zero => intro _ v hv; exact ⟨v, hv, by simp⟩
      | succ k ih =>
        intro sign v hv
        obtain ⟨v₁, hv₁, hc₁⟩ := ih sign v hv
        obtain ⟨s, hs⟩ := P0 sign (roots i0) hv₁
        refine ⟨MU sign v₁ s, hs, ?_⟩
        have hstep : LX sign (MU sign v₁ s) = LX sign v₁ - 1 := by
          cases sign <;> simp [LX, MU] <;> ring
        rw [hstep, hc₁]; push_cast; ring
    let v0 : Fin n → F2 := roots
    let S0 : ℤ := ∑ i : Fin n, chi (v0 i)
    obtain ⟨w0, hw0, hcw0⟩ : ∃ w0 ∈ L8 (roots i0), chi w0 = chi (roots i0) - S0 := by
      by_cases hS : 0 ≤ S0
      · obtain ⟨w, hw, hc⟩ := hshift S0.toNat true (roots i0) (QE _)
        exact ⟨w, hw, by simpa [LX, Int.toNat_of_nonneg hS] using hc⟩
      · obtain ⟨w, hw, hc⟩ := hshift (-S0).toNat false (roots i0) (QE _)
        refine ⟨w, hw, ?_⟩
        simp only [LX, Bool.false_eq_true, ite_false,
          Int.toNat_of_nonneg (by omega : 0 ≤ -S0)] at hc
        omega
    let v : Fin n → F2 := Function.update v0 i0 w0
    have hvW : (fun i => (Sum.inl (v i) : Lk)) ∈ W := by
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = i0
        · subst hi; simp only [v, Function.update_self]; exact hw0
        · simp [v, hi, v0]; exact QE (roots i)
      · change ∑ i : Fin n, (chi (v i) : ℝ) = 0
        rw [← Int.cast_sum]; norm_cast
        rw [← a8_ _ _ (fM i0)]
        have h1 : v i0 = w0 := Function.update_self i0 w0 v0
        have h2 : ∑ i ∈ fU.erase i0, chi (v i) = S0 - chi (roots i0) := by
          have he : ∑ i ∈ fU.erase i0, chi (v i) =
              ∑ i ∈ fU.erase i0, chi (v0 i) :=
            fS rfl fun i hi => by
              dsimp only [v]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [he]
          have := a8_ fU (fun i => chi (v0 i)) (fM i0)
          change chi (roots i0) + _ = S0 at this; omega
        rw [h1, h2, hcw0]; ring
    exact ⟨fun _ => ⟨fun i => Sum.inl (v i), hvW⟩, cC,
      fun z => (MY.false z).elim⟩
  ·
    have hP_conn : M5 (n - 2) (Qa roots) := by
      have hpi : M5 (n - 2) (∀ i : Fin n, Ld (roots i)) :=
        M5.pi fun i =>
          haveI := Ji (roots i)
          M5.of_contractible (n - 2) (Ld (roots i))
      exact hpi.of_homeomorph
        { toFun := fun x => ⟨fun i => (x i).1, fun i => (x i).2⟩
          invFun := fun x i => ⟨x.1 i, x.2 i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (cP fun i =>
            cV.comp (cA i)).subtype_mk _
          continuous_invFun := cP fun i =>
            ((cA i).comp cV).subtype_mk _ }
    let fP : L5 d → Qa roots := fun z => ⟨(f z).1, (f z).2.1⟩
    obtain ⟨g0, hg0, hgf0⟩ := hP_conn d hd fP ((cV.comp hf).subtype_mk _)
    have hgf0_H : ∀ z, Z8 n (g0 (L6 d z)).1 = 0 := fun z => by
      have : (g0 (L6 d z)).1 = (f z).1 := congrArg Subtype.val (hgf0 z)
      rw [this]; exact (f z).2.2
    obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (univ : Set (L4 d))).exists_bound_of_continuousOn
      ((Zg n).comp (cV.comp hg0)).continuousOn
    let M : ℕ := Nat.ceil (max 0 C)
    have hM : ∀ y : L4 d, -(M : ℝ) ≤ Z8 n (g0 y).1 ∧ Z8 n (g0 y).1 ≤ (M : ℝ) :=
      fun y => by
        have hCy : |Z8 n (g0 y).1| ≤ C := by simpa [a0_] using hC y (mem_univ y)
        have habs : |Z8 n (g0 y).1| ≤ (M : ℝ) := hCy.trans ((e4_ 0 C).trans (Nat.le_ceil _))
        exact abs_le.mp habs
    have hiter : ∀ (sign : Bool) (a : ℤ), a ≤ 0 → ∀ (k : ℕ),
        ∀ (gk : L4 d → Qa roots), Continuous gk →
          (∀ y, (a : ℝ) ≤ Lb sign (gk y).1) →
          (∀ y, Lb sign (gk y).1 ≤ ((k : ℤ) : ℝ)) →
          (∀ z, (gk (L6 d z)).1 = (f z).1) →
          ∃ g' : L4 d → Qa roots, Continuous g' ∧
            (∀ y, (a : ℝ) ≤ Lb sign (g' y).1) ∧
            (∀ y, Lb sign (g' y).1 ≤ 0) ∧
            (∀ z, (g' (L6 d z)).1 = (f z).1) := by
      intro sign a ha k
      induction k with
      | zero => intro gk hgk hlo hhi hb; exact ⟨gk, hgk, hlo, by simpa using hhi, hb⟩
      | succ k ih =>
        intro gk hgk hlo hhi hb
        obtain ⟨g1, hg1, hlo1, hhi1, hb1⟩ :=
          L02 hn hdn roots sign ha (by omega : 1 ≤ ((k + 1 : ℕ) : ℤ)) gk hgk hlo hhi
            (fun z => by rw [hb z, QX, (f z).2.2]; cases sign <;> simp)
        exact ih g1 hg1 hlo1
          (fun y => by simpa [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] using hhi1 y)
          (fun z => (congrArg Subtype.val (hb1 z)).trans (hb z))
    obtain ⟨gd, hgd, hlod, hhid, hbd⟩ := hiter true (-(M : ℤ)) (by omega) M g0 hg0
      (fun y => by simpa [QX] using (hM y).1)
      (fun y => by simpa [QX] using (hM y).2)
      (fun z => congrArg Subtype.val (hgf0 z))
    obtain ⟨gu, hgu, hlou, hhiu, hbu⟩ := hiter false 0 le_rfl M gd hgd
      (fun y => by simpa [QX] using hhid y)
      (fun y => by simp only [QX, Bool.false_eq_true, ite_false]; have h1 := hlod y; simp only [QX, ite_true, Int.cast_neg, Int.cast_natCast] at h1 ⊢; linarith) hbd
    exact ⟨fun y => ⟨(gu y).1, (gu y).2, le_antisymm
        (by simpa [QX] using hlou y) (by simpa [QX] using hhiu y)⟩,
      (cV.comp hgu).subtype_mk _,
      fun z => sE (hbu z)⟩
theorem Pk {n : ℕ} (hn : 2 ≤ n) : M5 (n - 2) (M8 n) := by
  refine (Zi hn (fun _ => (1 : F2))).of_homeomorph
    { toFun := fun x => ⟨x.1, x.2.2⟩
      invFun := fun x => ⟨x.1, fun _ => by simp [P8], x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := cV.subtype_mk _
      continuous_invFun := cV.subtype_mk _ }
theorem J2 (n : ℕ) (hn : 2 ≤ n) :
    k0_ (n - 2) (M8 n) := by
  intro K hK
  have hR_each : ∀ i : Fin n, ∃ R : ℕ, 1 ≤ R ∧
      ((fun x : M8 n => x.1 i) '' K) ⊆ Zh R := fun i =>
    Jg
      (hK.image ((cA i).comp cV))
  choose Rfn hR1 hRsub using hR_each
  let R : ℕ := fU.fold max 1 Rfn
  have hR_ge : ∀ i : Fin n, Rfn i ≤ R := fun i => by
    have : ∀ s : Finset (Fin n), i ∈ s → Rfn i ≤ s.fold max 1 Rfn := fun s hs => by
      induction s using Finset.induction_on with
      | empty => exact (Finset.notMem_empty i hs).elim
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact e3_ _ _
        · exact (ih hs').trans (e4_ _ _)
    exact this fU (fM i)
  have hK_ball : ∀ x ∈ K, ∀ i : Fin n, x.1 i ∈ Zh R := fun x hx i => by
    have hxi : x.1 i ∈ Zh (Rfn i) := hRsub i ⟨x, hx, rfl⟩
    have hle := hR_ge i
    rcases h : x.1 i with g | ⟨g, s, t⟩
    · have h' : Lm g ≤ Rfn i := by rwa [h] at hxi
      exact le_trans h' hle
    · have h' : Lm g ≤ Rfn i ∧ Lm (g * FreeGroup.of s) ≤ Rfn i := by rwa [h] at hxi
      exact ⟨le_trans h'.1 hle, le_trans h'.2 hle⟩
  let L : Set (M8 n) := {x | ∀ i : Fin n, x.1 i ∈ Zh (R + 2)}
  have hKL : K ⊆ L := fun x hx i => by
    have hxi := hK_ball x hx i
    rcases h : x.1 i with g | ⟨g, s, t⟩
    · have h' : Lm g ≤ R := by rwa [h] at hxi
      exact le_trans h' (by omega)
    · have h' : Lm g ≤ R ∧ Lm (g * FreeGroup.of s) ≤ R := by rwa [h] at hxi
      exact ⟨le_trans h'.1 (by omega), le_trans h'.2 (by omega)⟩
  have hL_comp : IsCompact L := by
    let Pball : Set (Fin n → Lk) := Set.univ.pi fun _ => Zh (R + 2)
    have hP_comp : IsCompact Pball := isCompact_univ_pi fun _ => Pm (R + 2)
    have hL0_comp : IsCompact (Pball ∩ {x | Z8 n x = 0}) :=
      hP_comp.inter_right (a2_ (Zg n) cC)
    have hcl : Topology.IsClosedEmbedding (Subtype.val : M8 n → Fin n → Lk) :=
      (a2_ (Zg n) cC).isClosedEmbedding_subtypeVal
    have hLeq : L = Subtype.val ⁻¹' (Pball ∩ {x | Z8 n x = 0}) := by
      ext y; simp [L, Pball, y.2]
    rw [hLeq]; exact hcl.isCompact_preimage hL0_comp
  let S : Type := {w : F2 // Lm w = R + 1}
  haveI : Finite S := (Px (R + 1)).to_subtype
  letI : Fintype S := Fintype.ofFinite S
  haveI : Nonempty S := ⟨⟨FreeGroup.of 0 ^ (R + 1), PJ 0 (R + 1)⟩⟩
  let U : Fin n × S → Set (M8 n) := fun α => {x | x.1 α.1 ∈ Zq α.2.1}
  let W : Fin n × S → Set (M8 n) := fun α => {x | x.1 α.1 ∈ Ld α.2.1}
  have hUo : ∀ α, IsOpen (U α) := fun α =>
    (Pu α.2.1).preimage ((cA α.1).comp cV)
  have hUW : ∀ α, U α ⊆ W α := fun α _ hx => Jj α.2.1 hx
  have hWK : ∀ α, W α ⊆ Kᶜ := fun α x hx hxK =>
    Set.disjoint_left.mp (Jh α.2.2) hx (hK_ball x hxK α.1)
  have hdisj : ∀ (i : Fin n) (w₁ w₂ : S), w₁ ≠ w₂ → Disjoint (W (i, w₁)) (W (i, w₂)) :=
    fun i w₁ w₂ hne => Set.disjoint_left.mpr fun x h1 h2 =>
      Set.disjoint_left.mp
        (Jc (w₁.2.trans w₂.2.symm) (fun h => hne (sE h)))
        h1 h2
  have hconn : ∀ σ : LQ n S, M5 (n - 2) (⋂ α ∈ σ.1, W α : Set (M8 n)) :=
    fun σ => by
      classical
      let roots : Fin n → F2 := fun i =>
        if h : ∃ w : S, (i, w) ∈ σ.1 then (Classical.choose h).1 else 1
      have hmem_iff : ∀ x : M8 n,
          (x ∈ ⋂ α ∈ σ.1, W α) ↔ x.1 ∈ Qa roots := fun x => by
        simp only [mem_iInter, W, d5_, Qa, roots]
        constructor
        · intro h i
          split_ifs with hex
          · exact h (i, Classical.choose hex) (fG hex)
          · simp [P8]
        · intro h ⟨i, w⟩ hα
          have hex : ∃ w' : S, (i, w') ∈ σ.1 := ⟨w, hα⟩
          have hi := h i; rw [dif_pos hex] at hi
          have hwe : Classical.choose hex = w :=
            σ.2.2 i _ w (fG hex) hα
          rwa [hwe] at hi
      exact (Zi hn roots).of_homeomorph
        { toFun := fun x => ⟨⟨x.1, x.2.2⟩, (hmem_iff ⟨x.1, x.2.2⟩).mpr x.2.1⟩
          invFun := fun x => ⟨x.1.1, (hmem_iff x.1).mp x.2, x.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (cV.subtype_mk _).subtype_mk _
          continuous_invFun := (cV.comp cV).subtype_mk _ }
  refine ⟨L, hL_comp, hKL, fun j hj f hf hfL => ?_⟩
  let d : ℕ := j + 1
  let linE : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearEquiv
  have hnorm_lin : ∀ v : EuclideanSpace ℝ (Fin d),
      (Mf d).toFun (linE v) = ‖v‖ := fun v => by
    unfold Mf; rfl
  let diskE : OMA.S_arxiv_2506_19195.UnitDisk d ≃ₜ L4 d :=
    { toFun := fun y => (Mf d).diskHomeo ⟨linE y.1, by
        rw [hnorm_lin]; have hy2 : y.1 ∈ cX 0 1 := y.2; rwa [mC, dZ] at hy2⟩
      invFun := fun u => ⟨linE.symm (((Mf d).diskHomeo.symm u).1), by
        rw [mC, dZ, ← hnorm_lin, linE.apply_symm_apply]
        exact ((Mf d).diskHomeo.symm u).2⟩
      left_inv := fun y => sE (by change linE.symm ((Mf d).diskHomeo.symm ((Mf d).diskHomeo _)).1 = y.1; rw [hS]; exact linE.symm_apply_apply y.1)
      right_inv := fun u => by
        have : (⟨linE (linE.symm ((Mf d).diskHomeo.symm u).1),
            by rw [hnorm_lin, ← hnorm_lin, linE.apply_symm_apply]
               exact ((Mf d).diskHomeo.symm u).2⟩ :
            {v : Fin d → ℝ // (Mf d).toFun v ≤ 1}) =
            (Mf d).diskHomeo.symm u :=
          sE (linE.apply_symm_apply _)
        exact (congrArg (Mf d).diskHomeo this).trans
          ((Mf d).diskHomeo.apply_symm_apply u)
      continuous_toFun := (Mf d).diskHomeo.continuous.comp
        ((linE.continuous.comp cV).subtype_mk fun y => by
          dsimp only [Function.comp_apply]; rw [hnorm_lin]
          have h : y.1 ∈ cX 0 1 := y.2; rwa [mC, dZ] at h)
      continuous_invFun := (linE.symm.continuous.comp
        (cV.comp (Mf d).diskHomeo.symm.continuous)).subtype_mk fun u => by
          dsimp only [Function.comp_apply]
          rw [mC, dZ, ← hnorm_lin, linE.apply_symm_apply]
          exact ((Mf d).diskHomeo.symm u).2 }
  let sphBwd : L5 d → OMA.S_arxiv_2506_19195.UnitSphere d := fun z =>
    ⟨(diskE.symm (L6 d z)).1, by
      let y := (Mf d).diskHomeo.symm (L6 d z)
      have hy1 : (Mf d).toFun y.1 = 1 :=
        ((Mf d).diskHomeo_mem_sphere y).mp (by
          rw [hA]; exact z.2)
      rw [mS, dZ, ← hnorm_lin]
      simpa [diskE, y] using hy1⟩
  have hsph_c : Continuous sphBwd :=
    (cV.comp (diskE.symm.continuous.comp (Q6 d))).subtype_mk _
  have hfU : range (f ∘ sphBwd) ⊆ ⋃ α, U α := by
    rintro _ ⟨z, rfl⟩
    have hnL : f (sphBwd z) ∉ L := hfL (mR (sphBwd z))
    simp only [L, d5_, not_forall] at hnL
    obtain ⟨i, hi⟩ := hnL
    obtain ⟨r, hr, hbr⟩ := ZS R hi
    exact mem_iUnion.mpr ⟨(i, ⟨r, hr⟩), hbr⟩
  obtain ⟨gC, hgC_c, hgC_W, hgC_b⟩ := PP hn U W hUo hUW hdisj hconn
    (by omega : 1 ≤ d) (by omega : d ≤ n - 1) (f ∘ sphBwd) (hf.comp hsph_c) hfU
  refine ⟨gC ∘ diskE, hgC_c.comp diskE.continuous, ?_, fun x => ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨α, hα⟩ := mem_iUnion.mp (hgC_W (mR (diskE y)))
    exact hWK α hα
  · let xD : OMA.S_arxiv_2506_19195.UnitDisk d :=
      Set.inclusion Metric.sphere_subset_closedBall x
    have hz_sph : (diskE xD).1 ∈ cS (0 : Fin d → ℝ) 1 :=
      ((Mf d).diskHomeo_mem_sphere _).mpr (by
        rw [hnorm_lin]; simpa [xD, mS, dZ] using x.2)
    let z : L5 d := ⟨(diskE xD).1, hz_sph⟩
    have hdz : diskE xD = L6 d z := rfl
    have hzx : sphBwd z = x := sE <| by
      have : diskE.symm (L6 d z) = xD := by rw [← hdz, diskE.symm_apply_apply]
      exact congrArg (fun a : OMA.S_arxiv_2506_19195.UnitDisk d => a.1) this
    change gC (diskE xD) = f x
    rw [hdz, hgC_b z]; exact congrArg f hzx
open Set Metric Filter Topology
abbrev BS (n : ℕ) : Type := g9_ n
abbrev ZV (m : ℕ) : Type := {u : Fin m → ℝ // ‖u‖ < 1}
def MH {m : ℕ} {X : Type*} [Nonempty X] (f : L4 m → X)
    (hinj : ∀ u₁ u₂ : L4 m, ‖u₁.1‖ < 1 → ‖u₂.1‖ < 1 → f u₁ = f u₂ → u₁ = u₂) :
    PartialEquiv (Fin m → ℝ) X :=
  letI := Classical.propDecidable
  let T : Set X := {x | ∃ u : L4 m, ‖u.1‖ < 1 ∧ f u = x}
  { toFun := fun v =>
      if hv : v ∈ cX (0 : Fin m → ℝ) 1 then f ⟨v, hv⟩ else Classical.arbitrary X
    invFun := fun x => if hx : x ∈ T then (Classical.choose hx).1 else 0
    source := ball 0 1
    target := T
    map_source' := fun v hv => by
      have hlt : ‖v‖ < 1 := by simpa [mB, dZ] using hv
      have hvc : v ∈ cX (0 : Fin m → ℝ) 1 := b4_ hv
      exact ⟨⟨v, hvc⟩, hlt, by rw [dif_pos hvc]⟩
    map_target' := fun x hx => by
      change (if h : x ∈ T then (Classical.choose h).1 else 0) ∈ ball 0 1
      rw [dif_pos hx, mB, dZ]; exact (fG hx).1
    left_inv' := fun v hv => by
      have hlt : ‖v‖ < 1 := by simpa [mB, dZ] using hv
      have hvc : v ∈ cX (0 : Fin m → ℝ) 1 := b4_ hv
      have hx : (if h : v ∈ cX (0 : Fin m → ℝ) 1 then f ⟨v, h⟩
          else Classical.arbitrary X) ∈ T := ⟨⟨v, hvc⟩, hlt, by rw [dif_pos hvc]⟩
      change (if h : _ ∈ T then (Classical.choose h).1 else 0) = v
      rw [dif_pos hx]
      obtain ⟨hu1, hfu⟩ := fG hx
      have hfu' : f (Classical.choose hx) = f ⟨v, hvc⟩ := hfu.trans (dif_pos hvc)
      exact congrArg Subtype.val (hinj _ ⟨v, hvc⟩ hu1 hlt hfu')
    right_inv' := fun x hx => by
      have h2 := (Classical.choose hx).2
      change (if h : (if hx' : x ∈ T then (Classical.choose hx').1 else 0) ∈ cX 0 1
        then f ⟨_, h⟩ else Classical.arbitrary X) = x
      have he : (if hx' : x ∈ T then (Classical.choose hx').1 else 0) = (Classical.choose hx).1 :=
        dif_pos hx
      simp only [he, dif_pos h2]; exact (fG hx).2 }
theorem QD {m : ℕ} {X : Type*} [Nonempty X] (f : L4 m → X)
    (hinj : ∀ u₁ u₂ : L4 m, ‖u₁.1‖ < 1 → ‖u₂.1‖ < 1 → f u₁ = f u₂ → u₁ = u₂)
    (u : L4 m) : MH f hinj u.1 = f u := by
  letI := Classical.propDecidable
  change (if hv : u.1 ∈ cX (0 : Fin m → ℝ) 1 then f ⟨u.1, hv⟩
    else Classical.arbitrary X) = f u
  exact dif_pos u.2
theorem Qj {m : ℕ} {X : Type*} [Nonempty X] (f : L4 m → X)
    (hinj : ∀ u₁ u₂ : L4 m, ‖u₁.1‖ < 1 → ‖u₂.1‖ < 1 → f u₁ = f u₂ → u₁ = u₂) :
    MH f hinj '' cX 0 1 = range f := by
  ext x; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, (QD f hinj ⟨v, hv⟩).symm⟩
  · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, QD f hinj u⟩
theorem Qp {m : ℕ} {X : Type*} [Nonempty X] (f : L4 m → X)
    (hinj : ∀ u₁ u₂ : L4 m, ‖u₁.1‖ < 1 → ‖u₂.1‖ < 1 → f u₁ = f u₂ → u₁ = u₂) :
    MH f hinj '' ball 0 1 = (MH f hinj).target := by
  change (MH f hinj) '' (MH f hinj).source = _
  exact (MH f hinj).image_source_eq_target
theorem ZD {m : ℕ} {X : Type*} [TopologicalSpace X] [Nonempty X]
    (f : L4 m → X) (hf : Continuous f)
    (hinj : ∀ u₁ u₂ : L4 m, ‖u₁.1‖ < 1 → ‖u₂.1‖ < 1 → f u₁ = f u₂ → u₁ = u₂) :
    ContinuousOn (MH f hinj) (cX 0 1) :=
  mP.mpr
    (hf.congr fun u => (QD f hinj u).symm)
theorem J8 {m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty X] (f : L4 m → X) (hf : Continuous f)
    (hinj : ∀ u₁ u₂ : L4 m, ‖u₁.1‖ < 1 → ‖u₂.1‖ < 1 → f u₁ = f u₂ → u₁ = u₂)
    (hdisj : ∀ u : L5 m, f (L6 m u) ∉ (MH f hinj).target) :
    ContinuousOn (MH f hinj).symm (MH f hinj).target := by
  let e := MH f hinj
  have hc := ZD f hf hinj
  rw [continuousOn_iff_isClosed]
  intro K hK
  let K' : Set (Fin m → ℝ) := (K ∩ cX 0 1) ∪ cS 0 1
  have hK' : IsCompact K' :=
    ((b5_ 0 1).inter_left hK).union (b6_ 0 1)
  refine ⟨e '' K', (hK'.image_of_continuousOn
    (hc.mono fun v hv => hv.elim And.right (fun hs => sphere_subset_closedBall hs))).isClosed, ?_⟩
  ext x; constructor
  · rintro ⟨hxs, hxt⟩
    have hb : e.symm x ∈ ball (0 : Fin m → ℝ) 1 := by
      have : e.symm x ∈ e.source := e.map_target hxt; exact this
    exact ⟨⟨e.symm x, Or.inl ⟨hxs, b4_ hb⟩, e.right_inv hxt⟩, hxt⟩
  · rintro ⟨⟨v, hv, rfl⟩, hxt⟩
    have hnot_sph : v ∉ cS (0 : Fin m → ℝ) 1 := fun hs => by
      have : e v = f (L6 m ⟨v, hs⟩) := QD f hinj (L6 m ⟨v, hs⟩)
      exact hdisj ⟨v, hs⟩ (this ▸ hxt)
    rcases hv with ⟨hvK, hvc⟩ | hvs
    · have hvb : v ∈ ball (0 : Fin m → ℝ) 1 := by
        rw [mB, dZ]
        refine e9_ (by simpa [mC, dZ] using hvc) fun h1 =>
          hnot_sph (by simpa [mS, dZ] using h1)
      exact ⟨by show e.symm (e v) ∈ K; rwa [e.left_inv (show v ∈ e.source from hvb)], hxt⟩
    · exact (hnot_sph hvs).elim
def MA {n : ℕ} (α : Fin n → Option (Fin 2)) : Finset (Fin n) :=
  fU.filter fun i => (α i).isSome = true
def Qz (n d : ℕ) : Type :=
  {p : (Fin n → Option (Fin 2)) × ℕ // (MA p.1).card = d + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ d}
instance Pv (n d : ℕ) : Finite (Qz n d) := by
  let emb : Qz n d → (Fin n → Option (Fin 2)) × Fin (d + 1) :=
    fun c => (c.1.1, ⟨c.1.2, Nat.lt_succ_of_le c.2.2.2⟩)
  exact Finite.of_injective emb fun c₁ c₂ h => sE (Prod.ext
    (congrArg (fun q => q.1) h) (congrArg (fun q => q.2.1) h))
def ZE (n : ℕ) : M8 n :=
  ⟨fun _ => Sum.inl 1, by simp [Z8, QU]⟩
def LW {n : ℕ} (hn : 2 ≤ n) (r : ℕ) : Fin n → F2 :=
  Function.update (fun _ => (1 : F2)) ⟨0, by omega⟩ ((FreeGroup.of 0)⁻¹ ^ r)
theorem Zb {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ∑ i : Fin n, chi (LW hn r i) = -(r : ℤ) := by
  let i0 : Fin n := ⟨0, by omega⟩
  rw [← a8_ _ _ (fM i0)]
  have h0 : chi (LW hn r i0) = -(r : ℤ) := by simp [LW, i0]
  have h1 : ∑ i ∈ fU.erase i0, chi (LW hn r i) = 0 :=
    a6_ fun i hi => by
      rw [LW, Function.update_of_ne (Finset.ne_of_mem_erase hi)]; simp
  rw [h0, h1, add_zero]
theorem PR {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k) (f : Fin k → ℝ) :
    (∑ i : Fin n, if hi : i ∈ T then f ((MJ T hT).symm ⟨i, hi⟩) else 0) =
      ∑ j : Fin k, f j := by
  let e := MJ T hT
  have h1 : (∑ i : Fin n, if hi : i ∈ T then f (e.symm ⟨i, hi⟩) else 0) =
      ∑ p : T, f (e.symm p) := by
    refine (Finset.sum_subset T.subset_univ fun i _ hi => dif_neg hi).symm.trans ?_
    rw [← Finset.sum_attach T]
    exact fS rfl fun p _ => dif_pos p.2
  exact h1.trans (k1_ e.symm f)
def M9 {n d : ℕ} (hn : 2 ≤ n) (c : Qz n d) (t : Zu d c.1.2)
    (i : Fin n) : Lk :=
  if hi : i ∈ MA c.1.1 then
    L7 (LW hn c.1.2 i) ((c.1.1 i).get (fF.mp hi).2)
      ⟨t.1 ((MJ (MA c.1.1) c.2.1).symm ⟨i, hi⟩), (t.2.1 _).1, (t.2.1 _).2⟩
  else Sum.inl (LW hn c.1.2 i)
def Jy {n d : ℕ} (hn : 2 ≤ n) (c : Qz n d) (t : Zu d c.1.2) :
    M8 n :=
  ⟨M9 hn c t, by
    have hpt : ∀ i : Fin n, QU (M9 hn c t i) =
        (chi (LW hn c.1.2 i) : ℝ) +
          if hi : i ∈ MA c.1.1 then t.1 ((MJ (MA c.1.1) c.2.1).symm ⟨i, hi⟩)
          else 0 := fun i => by
      dsimp only [M9]; split_ifs with hi
      · exact QG _ _ _
      · simp [QU]
    simp only [Z8, hpt, fA, PR (MA c.1.1) c.2.1 t.1, t.2.2]
    rw [← Int.cast_sum, Zb]; push_cast; ring⟩
def ML {n d : ℕ} (hn : 2 ≤ n) (c : Qz n d) (u : L4 d) : M8 n :=
  Jy hn c ((Mi d c.1.2 c.2.2.1 c.2.2.2).symm u)
theorem Jv {n d : ℕ} (hn : 2 ≤ n) (c : Qz n d) :
    Continuous (ML hn c) := by
  have hc : Continuous (Jy hn c) :=
    Continuous.subtype_mk (cP fun i => by
      unfold M9
      by_cases hi : i ∈ MA c.1.1
      · simp only [dif_pos hi]
        exact (LU _ _).comp
          (Continuous.subtype_mk ((cA _).comp cV) _)
      · simp only [dif_neg hi]; exact cC) _
  exact hc.comp (Mi d c.1.2 c.2.2.1 c.2.2.2).symm.continuous
theorem Q1 {n d : ℕ} (hn : 2 ≤ n) (g : BS n) (c : Qz n d)
    {u : L4 d} (hu : ‖u.1‖ < 1) :
    L9 (g • ML hn c u).1 = MA c.1.1 ∧
    (∀ i, match c.1.1 i with
      | none => (g • ML hn c u).1 i = Sum.inl (g.1 i * LW hn c.1.2 i)
      | some s => ∃ tp : JO,
          (g • ML hn c u).1 i = Sum.inr (g.1 i * LW hn c.1.2 i, s, tp)) := by
  let t := (Mi d c.1.2 c.2.2.1 c.2.2.2).symm u
  have hopen : ∀ j : Fin (d + 1), 0 < t.1 j ∧ t.1 j < 1 :=
    (Qq c.2.2.1 c.2.2.2 t).mp (by
      rw [hA, mB, dZ]; exact hu)
  have hcoord : ∀ i : Fin n, match c.1.1 i with
      | none => (g • ML hn c u).1 i = Sum.inl (g.1 i * LW hn c.1.2 i)
      | some s => ∃ tp : JO,
          (g • ML hn c u).1 i = Sum.inr (g.1 i * LW hn c.1.2 i, s, tp) := fun i => by
    change match c.1.1 i with
      | none => g.1 i • M9 hn c t i = _
      | some s => ∃ tp : JO, g.1 i • M9 hn c t i = _
    unfold M9
    by_cases hi : i ∈ MA c.1.1
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (fF.mp hi).2
      simp only [dif_pos hi, hs, Option.get_some]
      let j := (MJ (MA c.1.1) c.2.1).symm ⟨i, hi⟩
      obtain ⟨h0, h1⟩ := hopen j
      exact ⟨⟨t.1 j, h0, h1⟩, by rw [Jl]; exact La _ s ⟨t.1 j, h0, h1⟩⟩
    · have hn' : c.1.1 i = none := Option.not_isSome_iff_eq_none.mp
        (fun h => hi (fF.mpr ⟨fM i, h⟩))
      simp only [dif_neg hi, hn']; rfl
  refine ⟨?_, hcoord⟩
  ext i; have hi := hcoord i
  cases h : c.1.1 i with
  | none =>
    rw [h] at hi; constructor
    · intro hm; have := (fF.mp hm).2; rw [hi] at this; cases this
    · intro hm; have := (fF.mp hm).2; simp [h] at this
  | some s =>
    rw [h] at hi; rcases hi with ⟨tp, hi⟩
    exact ⟨fun _ => fF.mpr ⟨fM i, by simp [h]⟩,
      fun _ => fF.mpr ⟨fM i, by rw [hi]; rfl⟩⟩
theorem Pd {n d₁ d₂ : ℕ} (hn : 2 ≤ n) {g₁ g₂ : BS n}
    {c₁ : Qz n d₁} {c₂ : Qz n d₂} {u₁ : L4 d₁} {u₂ : L4 d₂}
    (hu₁ : ‖u₁.1‖ < 1) (hu₂ : ‖u₂.1‖ < 1)
    (heq : g₁ • ML hn c₁ u₁ = g₂ • ML hn c₂ u₂) :
    d₁ = d₂ ∧ g₁ = g₂ ∧ HEq c₁ c₂ ∧ HEq u₁ u₂ := by
  obtain ⟨hs₁, hc₁⟩ := Q1 hn g₁ c₁ hu₁
  obtain ⟨hs₂, hc₂⟩ := Q1 hn g₂ c₂ hu₂
  have hsupp : MA c₁.1.1 = MA c₂.1.1 := hs₁.symm.trans (by rw [heq]; exact hs₂)
  have hd : d₁ = d₂ := by have a := c₁.2.1; have b := c₂.2.1; rw [hsupp] at a; omega
  subst hd
  have hα : c₁.1.1 = c₂.1.1 := funext fun i => by
    have a := hc₁ i; have b := hc₂ i; rw [heq] at a
    cases h1 : c₁.1.1 i <;> cases h2 : c₂.1.1 i <;> simp only [h1, h2] at a b
    · rfl
    · rcases b with ⟨_, b⟩; rw [a] at b; cases b
    · rcases a with ⟨_, a⟩; rw [a] at b; cases b
    · rcases a with ⟨_, a⟩; rcases b with ⟨_, b⟩
      rw [a] at b; exact congrArg some (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj b)).2).1
  have hbase : ∀ i, g₁.1 i * LW hn c₁.1.2 i = g₂.1 i * LW hn c₂.1.2 i := fun i => by
    have a := hc₁ i; have b := hc₂ i; rw [heq, hα] at a
    cases h2 : c₂.1.1 i <;> simp only [h2] at a b
    · exact Sum.inl.inj (a.symm.trans b)
    · rcases a with ⟨_, a⟩; rcases b with ⟨_, b⟩
      exact (Prod.mk.inj (Sum.inr.inj (a.symm.trans b))).1
  have hr : c₁.1.2 = c₂.1.2 := by
    have hsum : ∑ i, chi (g₁.1 i * LW hn c₁.1.2 i) =
        ∑ i, chi (g₂.1 i * LW hn c₂.1.2 i) :=
      fS rfl fun i _ => congrArg chi (hbase i)
    simp only [ZU, fA, (MB g₁.1).mp g₁.2,
      (MB g₂.1).mp g₂.2, zero_add, Zb] at hsum
    omega
  have hc : c₁ = c₂ := sE (Prod.ext hα hr)
  subst hc
  have hg : g₁ = g₂ := sE (funext fun i => mul_right_cancel (hbase i))
  subst hg
  have ho : ML hn c₁ u₁ = ML hn c₁ u₂ := by
    have := congrArg (g₁⁻¹ • ·) heq; simpa using this
  let t₁ := (Mi d₁ c₁.1.2 c₁.2.2.1 c₁.2.2.2).symm u₁
  let t₂ := (Mi d₁ c₁.1.2 c₁.2.2.1 c₁.2.2.2).symm u₂
  have ht : t₁ = t₂ := sE (funext fun j => by
    let e := MJ (MA c₁.1.1) c₁.2.1
    let i := (e j).1
    have h1 := congrArg (fun z : M8 n => QU (z.1 i)) ho
    change QU (M9 hn c₁ t₁ i) = QU (M9 hn c₁ t₂ i) at h1
    have hse : e.symm ⟨i, (e j).2⟩ = j := e.symm_apply_apply j
    have hL : ∀ t : Zu d₁ c₁.1.2,
        QU (M9 hn c₁ t i) = (chi (LW hn c₁.1.2 i) : ℝ) + t.1 j := fun t => by
      unfold M9; rw [dif_pos (e j).2, QG]
      exact congrArg ((chi (LW hn c₁.1.2 i) : ℝ) + t.1 ·) hse
    rw [hL t₁, hL t₂] at h1; linarith)
  have hu : u₁ = u₂ := (Mi d₁ c₁.1.2 c₁.2.2.1 c₁.2.2.2).symm.injective ht
  exact ⟨rfl, rfl, HEq.rfl, heq_of_eq hu⟩
theorem P9 {n d : ℕ} (hn : 2 ≤ n) (g : BS n) (c : Qz n d)
    (u : L5 d) : (L9 (g • ML hn c (L6 d u)).1).card < d + 1 := by
  let t := (Mi d c.1.2 c.2.2.1 c.2.2.2).symm (L6 d u)
  have hnot : ¬ ∀ j : Fin (d + 1), 0 < t.1 j ∧ t.1 j < 1 := fun hall => by
    have hb := (Qq c.2.2.1 c.2.2.2 t).mpr hall
    rw [hA, mB, dZ] at hb
    have h1 : ‖(L6 d u).1‖ = 1 := by simpa [L6, mS, dZ] using u.2
    linarith
  push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
  let e := MJ (MA c.1.1) c.2.1
  have hsub : L9 (g • ML hn c (L6 d u)).1 ⊆
      (MA c.1.1).erase (e j₀).1 := fun i hi => by
    simp only [L9, fF, fM, true_and] at hi
    change LL (g.1 i • (Jy hn c t).1 i) = true at hi
    refine Finset.mem_erase.mpr ⟨fun hie => ?_, ?_⟩
    · subst hie
      have hse : e.symm ⟨(e j₀).1, (e j₀).2⟩ = j₀ := e.symm_apply_apply j₀
      by_cases h0 : 0 < t.1 j₀
      · have h1 : t.1 j₀ = 1 := le_antisymm (t.2.1 j₀).2 (hj₀ h0)
        have hte : (⟨t.1 (e.symm ⟨(e j₀).1, (e j₀).2⟩), (t.2.1 _).1, (t.2.1 _).2⟩ :
            uI) = 1 := sE (show t.1 (e.symm ⟨(e j₀).1, (e j₀).2⟩) = 1 by rw [hse, h1])
        change LL (g.1 (e j₀).1 • M9 hn c t (e j₀).1) = true at hi
        unfold M9 at hi; simp only [dif_pos (e j₀).2, Jl] at hi
        rw [hte, Q8] at hi; cases hi
      · have h0' : t.1 j₀ = 0 := le_antisymm (not_lt.mp h0) (t.2.1 j₀).1
        have hte : (⟨t.1 (e.symm ⟨(e j₀).1, (e j₀).2⟩), (t.2.1 _).1, (t.2.1 _).2⟩ :
            uI) = 0 := sE (show t.1 (e.symm ⟨(e j₀).1, (e j₀).2⟩) = 0 by rw [hse, h0'])
        change LL (g.1 (e j₀).1 • M9 hn c t (e j₀).1) = true at hi
        unfold M9 at hi; simp only [dif_pos (e j₀).2, Jl] at hi
        rw [hte, MN] at hi; cases hi
    · dsimp only [Jy, M9] at hi
      by_cases his : i ∈ MA c.1.1
      · exact his
      · simp only [dif_neg his] at hi; cases hi
  exact (k6_ hsub).trans_lt
    (by rw [Finset.card_erase_of_mem (e j₀).2, c.2.1]; omega)
theorem Zl {n : ℕ} (hn : 2 ≤ n) (x : M8 n) :
    (∃ g : BS n, g • ZE n = x) ∨
      ∃ (d : ℕ) (_ : 1 ≤ d ∧ d ≤ n - 1) (g : BS n) (c : Qz n d) (u : L4 d),
        ‖u.1‖ < 1 ∧ g • ML hn c u = x := by
  have hdec := ZN true x.1
  rw [QX, if_pos rfl, x.2] at hdec
  let h₀ : ℤ := ∑ i : Fin n, LX true (Mj true (x.1 i))
  change (0 : ℝ) = (h₀ : ℝ) + ∑ i ∈ L9 x.1, Ql true (x.1 i) at hdec
  rcases Nat.eq_zero_or_pos (L9 x.1).card with hc0 | hcpos
  · left
    have hem : L9 x.1 = ∅ := Finset.card_eq_zero.mp hc0
    let v : Fin n → F2 := fun i => Mj true (x.1 i)
    have hxv : ∀ i, x.1 i = Sum.inl (v i) := fun i => by
      rcases h : x.1 i with gv | ⟨gv, s, tp⟩
      · simp [v, h, Mj]
      · exfalso
        have : i ∈ L9 x.1 := fF.mpr ⟨fM i, by rw [h]; rfl⟩
        simp [hem] at this
    have hvBS : v ∈ g9_ n := (MB v).mpr <| by
      rw [hem, Finset.sum_empty, add_zero] at hdec
      have : h₀ = 0 := by exact_mod_cast hdec.symm
      simpa [h₀, v, LX] using this
    exact ⟨⟨v, hvBS⟩, sE (funext fun i => by
      change v i • (Sum.inl 1 : Lk) = x.1 i; rw [hxv i]; change Sum.inl (v i * 1) = _; simp)⟩
  · right
    have hne1 : (L9 x.1).card ≠ 1 := fun h1 => by
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      rw [hi₀, Finset.sum_singleton] at hdec
      obtain ⟨hp, hl⟩ := Mn true
        (fF.mp (show i₀ ∈ L9 x.1 by rw [hi₀]; simp)).2
      have a : h₀ < 0 := by exact_mod_cast (show (h₀ : ℝ) < 0 by linarith)
      have b : -1 < h₀ := by exact_mod_cast (show ((-1 : ℤ) : ℝ) < (h₀ : ℝ) by push_cast; linarith)
      omega
    have hcard_le : (L9 x.1).card ≤ n := (k7_ _).trans (by simp)
    let d : ℕ := (L9 x.1).card - 1
    have hd : 1 ≤ d ∧ d ≤ n - 1 := ⟨by omega, by omega⟩
    have hcd : (L9 x.1).card = d + 1 := by omega
    have hs_pos : 0 < ∑ i ∈ L9 x.1, Ql true (x.1 i) :=
      d9_ (fun i hi => (Mn true (fF.mp hi).2).1)
        (Finset.card_pos.mp hcpos)
    have hs_lt : ∑ i ∈ L9 x.1, Ql true (x.1 i) < ((d + 1 : ℕ) : ℝ) :=
      (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcpos)
        fun i hi => (Mn true (fF.mp hi).2).2).trans_eq (by simp [hcd])
    have hr1z : 1 ≤ -h₀ := by
      have : h₀ < 0 := by exact_mod_cast (show (h₀ : ℝ) < 0 by linarith)
      omega
    have hrdz : -h₀ ≤ (d : ℤ) := by
      have hs_lt : ∑ i ∈ L9 x.1, Ql true (x.1 i) < ((d + 1 : ℕ) : ℝ) :=
        (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hcpos)
          fun i hi => (Mn true (fF.mp hi).2).2).trans_eq
          (by simp [hcd])
      have : -h₀ < ((d + 1 : ℕ) : ℤ) := by
        have hltR : -(h₀ : ℝ) < ((d + 1 : ℕ) : ℝ) := by linarith
        exact_mod_cast hltR
      omega
    let r : ℕ := (-h₀).toNat
    have hr : (r : ℤ) = -h₀ := Int.toNat_of_nonneg (by omega)
    let α : Fin n → Option (Fin 2) := fun i => match x.1 i with
      | Sum.inl _ => none | Sum.inr ⟨_, s, _⟩ => some s
    have hαs : MA α = L9 x.1 := by
      ext i; simp only [MA, L9, fF, fM, true_and]
      rcases h : x.1 i with _ | ⟨_, _, _⟩ <;> simp [α, h, LL]
    let c : Qz n d := ⟨(α, r), hαs.symm ▸ hcd, by omega, by omega⟩
    let gw : Fin n → F2 := fun i => Mj true (x.1 i) * (LW hn r i)⁻¹
    have hgw : gw ∈ g9_ n := (MB gw).mpr <| by
      simp only [gw, ZU, L0g, fA, Finset.sum_neg_distrib,
        Zb]
      have : ∑ i, chi (Mj true (x.1 i)) = h₀ := rfl
      omega
    let e := MJ (MA c.1.1) c.2.1
    have he_mem : ∀ j, (e j).1 ∈ L9 x.1 := fun j => hαs ▸ (e j).2
    let t : Zu d r := ⟨fun j => Ql true (x.1 (e j).1),
      fun j => by
        obtain ⟨a, b⟩ := Mn true (fF.mp (he_mem j)).2
        exact ⟨a.le, b.le⟩,
      by
        have hsum : ∑ j : Fin (d + 1), Ql true (x.1 (e j).1) =
            ∑ i ∈ L9 x.1, Ql true (x.1 i) := by
          rw [← hαs, ← Finset.sum_coe_sort (MA α), ← k1_ e]
        have hrc : (r : ℝ) = -(h₀ : ℝ) := by exact_mod_cast hr
        linarith⟩
    let u : L4 d := Mi d r c.2.2.1 c.2.2.2 t
    have hu1 : ‖u.1‖ < 1 := by
      have := (Qq c.2.2.1 c.2.2.2 t).mpr fun j =>
        Mn true (fF.mp (he_mem j)).2
      simpa [u, mB, dZ] using this
    refine ⟨d, hd, ⟨gw, hgw⟩, c, u, hu1, sE (funext fun i => ?_)⟩
    change gw i • (ML hn c u).1 i = x.1 i
    dsimp only [ML, u]; rw [hS]
    change gw i • M9 hn c t i = x.1 i
    unfold M9
    have hmul : gw i * LW hn r i = Mj true (x.1 i) := g5_ _ _
    rcases h : x.1 i with gv | ⟨gv, s, tp⟩
    · have hni : i ∉ MA c.1.1 := by simp [c, MA, α, h]
      rw [dif_neg hni]; change Sum.inl (gw i * LW hn r i) = Sum.inl gv
      rw [hmul, h]; rfl
    · have hsi : i ∈ MA c.1.1 := by simp [c, MA, α, h]
      have hαi : c.1.1 i = some s := by simp [c, α, h]
      rw [dif_pos hsi, Jl, hmul]
      have hgs : (c.1.1 i).get (fF.mp hsi).2 = s := by simp [hαi]
      have htf : t.1 (e.symm ⟨i, hsi⟩) = tp.1 := by
        change Ql true (x.1 (e (e.symm ⟨i, hsi⟩)).1) = tp.1
        rw [k2_]; simp [h, Ql]
      have hsub : (⟨t.1 (e.symm ⟨i, hsi⟩), (t.2.1 _).1, (t.2.1 _).2⟩ : uI) =
          ⟨tp.1, tp.2.1.le, tp.2.2.le⟩ := sE htf
      rw [hgs, hsub]; simp only [h, Mj, JQ, ite_true]; exact La gv s tp
theorem Jr {n : ℕ} (hn : 2 ≤ n) (A : Set (M8 n))
    (hcell : ∀ (d : ℕ) (_ : 1 ≤ d ∧ d ≤ n - 1) (g : BS n) (c : Qz n d),
      IsClosed (A ∩ range (fun u => g • ML hn c u))) :
    IsClosed A := by
  have hcl_sub : IsClosed {x : Fin n → Lk | Z8 n x = 0} :=
    a2_ (Zg n) cC
  suffices hA' : IsClosed (Subtype.val '' A : Set (Fin n → Lk)) by
    convert hA'.preimage cV using 1
    ext x; simp
  rw [P3]
  intro h α
  let isSub : (Fin n → Fin 3) → Prop := fun β => ∀ i, β i = 2 → (α i).isSome = true
  classical
  let slice : (Fin n → Fin 3) → ℕ → Set (Fin n → Lk) := fun β r =>
    if hβ : isSub β then
      let α' : Fin n → Option (Fin 2) := fun i => if β i = 2 then α i else none
      let h' : Fin n → F2 := fun i => match α i with
        | none => h i
        | some s => if β i = 1 then h i * FreeGroup.of s else h i
      let k := (MA α').card
      if hk0 : k = 0 then
        if hsum : ∑ i, chi (h' i) = 0 then {fun i => Sum.inl (h' i)} else ∅
      else if hkr : 2 ≤ k ∧ 1 ≤ r ∧ r ≤ k - 1 ∧ ∑ i, chi (h' i) = -(r : ℤ) then
        let d := k - 1
        let c : Qz n d := ⟨(α', r), by dsimp only [d]; have := hkr.1; omega, hkr.2.1, hkr.2.2.1⟩
        let gw : Fin n → F2 := fun i => h' i * (LW hn r i)⁻¹
        if hgw : gw ∈ g9_ n then
          Subtype.val '' range (fun u => (⟨gw, hgw⟩ : BS n) • ML hn c u)
        else ∅
      else ∅
    else ∅
  classical
  have hslice_cl : ∀ (β : Fin n → Fin 3) (r : Fin (n + 1)),
      IsClosed (Subtype.val '' A ∩ slice β r.1) := fun β r => by
    dsimp only [slice]
    split_ifs with hβ hk0 hsum hkr hgw
    · by_cases hm : (fun i => (Sum.inl (match α i with
        | none => h i | some s => if β i = 1 then h i * FreeGroup.of s else h i) : Lk)) ∈
          Subtype.val '' A
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hm)]; exact isClosed_singleton
      · rw [Set.disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hm)]; exact isClosed_empty
    · simp
    · let α' : Fin n → Option (Fin 2) := fun i => if β i = 2 then α i else none
      let k := (MA α').card
      have hk2 : 2 ≤ k := hkr.1
      have hkn : k ≤ n := (k7_ _).trans (by simp)
      have hd : 1 ≤ k - 1 ∧ k - 1 ≤ n - 1 := ⟨by omega, by omega⟩
      have hc0 : (MA α').card = k - 1 + 1 := by change k = k - 1 + 1; omega
      have heq : Subtype.val '' A ∩ Subtype.val '' range (fun u => (⟨_, hgw⟩ : BS n) •
          ML hn ⟨(α', r.1), hc0, hkr.2.1, hkr.2.2.1⟩ u) =
          Subtype.val '' (A ∩ range (fun u => (⟨_, hgw⟩ : BS n) •
            ML hn ⟨(α', r.1), hc0, hkr.2.1, hkr.2.2.1⟩ u)) :=
        (Set.image_inter Subtype.val_injective).symm
      rw [heq]
      exact hcl_sub.isClosedEmbedding_subtypeVal.isClosedMap _ (hcell (k - 1) hd ⟨_, hgw⟩ _)
    · simp
    · simp
    · simp
  have hcov : L2 h α ⁻¹' (Subtype.val '' A) =
      ⋃ (β : Fin n → Fin 3) (r : Fin (n + 1)),
        L2 h α ⁻¹' (Subtype.val '' A ∩ slice β r.1) := by
    ext u; simp only [d2_, mem_iUnion, d3_]
    refine ⟨fun hu => ?_, fun ⟨_, _, h1, _⟩ => h1⟩
    rcases hu with ⟨x, hxA, hxu⟩
    let β : Fin n → Fin 3 := fun i => match α i with
      | none => 0
      | some _ => if (u i).1 = 0 then 0 else if (u i).1 = 1 then 1 else 2
    have hβ : isSub β := fun i hi => by
      dsimp only [β] at hi; cases ha : α i <;> simp [ha] at hi ⊢
    rcases Zl hn x with ⟨g, rfl⟩ | ⟨d, hd, g, c, v, hv1, rfl⟩
    · refine ⟨β, 0, ⟨g • ZE n, hxA, hxu⟩, ?_⟩
      have hα' : ∀ i, β i ≠ 2 := fun i h2 => by
        obtain ha | ⟨s, ha⟩ : α i = none ∨ ∃ s, α i = some s := by
          cases α i with | none => exact Or.inl rfl | some s => exact Or.inr ⟨s, rfl⟩
        · have : (0 : Fin 3) = 2 := by simpa [β, ha] using h2
          exact absurd (congrArg Fin.val this) (by norm_num)
        · by_cases a0 : (u i).1 = 0
          · simp only [β, ha, if_pos a0] at h2
            exact absurd (congrArg Fin.val h2) (by norm_num)
          · by_cases a1 : (u i).1 = 1
            · simp only [β, ha, if_neg a0, if_pos a1] at h2
              exact absurd (congrArg Fin.val h2) (by norm_num)
            · have hxi := congrFun hxu i
              change (g.1 i • (Sum.inl 1 : Lk)) = L2 h α u i at hxi
              simp only [L2, ha] at hxi
              rw [La (h i) s ⟨(u i).1, e9_ (u i).2.1 (Ne.symm a0),
                e9_ (u i).2.2 a1⟩] at hxi
              cases hxi
      have hh' : ∀ i, (match α i with
          | none => h i | some s => if β i = 1 then h i * FreeGroup.of s else h i) = g.1 i :=
        fun i => by
          have hxi := congrFun hxu i
          change Sum.inl (g.1 i * 1) = L2 h α u i at hxi; rw [mul_one] at hxi
          obtain ha | ⟨s, ha⟩ : α i = none ∨ ∃ s, α i = some s := by
            cases α i with | none => exact Or.inl rfl | some s => exact Or.inr ⟨s, rfl⟩
          · simp only [L2, ha] at hxi ⊢; exact (Sum.inl.inj hxi).symm
          · simp only [L2, ha] at hxi ⊢
            by_cases a0 : (u i).1 = 0
            · have hb : β i ≠ 1 := by
                simp only [β, ha, if_pos a0]; intro e; exact absurd (congrArg Fin.val e) (by norm_num)
              rw [if_neg hb]; rw [show u i = 0 from sE a0, MN] at hxi
              exact (Sum.inl.inj hxi).symm
            · have a1 : (u i).1 = 1 := by
                by_contra a1; exact hα' i (by simp only [β, ha, if_neg a0, if_neg a1])
              have hb : β i = 1 := by simp only [β, ha, if_neg a0, if_pos a1]
              rw [if_pos hb]; rw [show u i = 1 from sE a1, Q8] at hxi
              exact (Sum.inl.inj hxi).symm
      have hk0 : (MA (fun i => if β i = 2 then α i else none)).card = 0 := by
        simp [MA, hα']
      have hsum : ∑ i, chi (match α i with
          | none => h i | some s => if β i = 1 then h i * FreeGroup.of s else h i) = 0 := by
        simp only [hh']; exact (MB g.1).mp g.2
      dsimp only [slice]; rw [dif_pos hβ, dif_pos hk0, dif_pos hsum]
      rw [← hxu, d4_]; funext i; rw [hh' i]
      change Sum.inl (g.1 i * 1) = Sum.inl (g.1 i); rw [mul_one]
    · obtain ⟨hsupp, hcoord⟩ := Q1 hn g c hv1
      have hcr : c.1.2 ≤ d := c.2.2.2
      refine ⟨β, ⟨c.1.2, by omega⟩, ⟨g • ML hn c v, hxA, hxu⟩, ?_⟩
      have hα' : (fun i => if β i = 2 then α i else none) = c.1.1 := funext fun i => by
        have hxi := congrFun hxu i; have hci := hcoord i
        obtain ha | ⟨s, ha⟩ : α i = none ∨ ∃ s, α i = some s := by
          cases α i with | none => exact Or.inl rfl | some s => exact Or.inr ⟨s, rfl⟩
        · simp only [L2, β, ha, show (0 : Fin 3) ≠ 2 from fun e => absurd (congrArg Fin.val e) (by norm_num), ite_false] at hxi ⊢
          cases hc : c.1.1 i with
          | none => rfl
          | some s => rw [hc] at hci; rcases hci with ⟨_, e⟩; rw [e] at hxi; cases hxi
        · simp only [L2, ha] at hxi ⊢
          by_cases a0 : (u i).1 = 0
          · rw [show u i = 0 from sE a0, MN] at hxi
            simp only [β, ha, if_pos a0, show (0 : Fin 3) ≠ 2 from fun e => absurd (congrArg Fin.val e) (by norm_num), ite_false]
            cases hc : c.1.1 i with
            | none => rfl
            | some s' => rw [hc] at hci; rcases hci with ⟨_, e⟩; rw [e] at hxi; cases hxi
          · by_cases a1 : (u i).1 = 1
            · rw [show u i = 1 from sE a1, Q8] at hxi
              simp only [β, ha, if_neg a0, if_pos a1,
                show (1 : Fin 3) ≠ 2 from fun e => absurd (congrArg Fin.val e) (by norm_num), ite_false]
              cases hc : c.1.1 i with
              | none => rfl
              | some s' => rw [hc] at hci; rcases hci with ⟨_, e⟩; rw [e] at hxi; cases hxi
            · rw [La (h i) s ⟨(u i).1, e9_ (u i).2.1 (Ne.symm a0),
                e9_ (u i).2.2 a1⟩] at hxi
              simp only [β, ha, if_neg a0, if_neg a1, ite_true]
              cases hc : c.1.1 i with
              | none => rw [hc] at hci; rw [hci] at hxi; cases hxi
              | some s' =>
                rw [hc] at hci; rcases hci with ⟨_, e⟩; rw [e] at hxi
                exact congrArg some (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hxi)).2).1.symm
      have hh' : ∀ i, (match α i with
          | none => h i | some s => if β i = 1 then h i * FreeGroup.of s else h i) =
          g.1 i * LW hn c.1.2 i := fun i => by
        have hxi := congrFun hxu i; have hci := hcoord i
        obtain ha | ⟨s, ha⟩ : α i = none ∨ ∃ s, α i = some s := by
          cases α i with | none => exact Or.inl rfl | some s => exact Or.inr ⟨s, rfl⟩
        · simp only [L2, ha] at hxi ⊢
          have hc : c.1.1 i = none := by rw [← hα']; simp [ha]
          rw [hc] at hci; exact (Sum.inl.inj (hci.symm.trans hxi)).symm
        · simp only [L2, ha] at hxi ⊢
          by_cases a0 : (u i).1 = 0
          · rw [show u i = 0 from sE a0, MN] at hxi
            have hc : c.1.1 i = none := by
              rw [← hα']; simp only [β, ha, if_pos a0]
              exact if_neg fun e => absurd (congrArg Fin.val e) (by norm_num)
            rw [hc] at hci; rw [hci] at hxi
            rw [if_neg (by simp only [β, ha, if_pos a0]; exact fun e => absurd (congrArg Fin.val e) (by norm_num))]
            exact (Sum.inl.inj hxi).symm
          · by_cases a1 : (u i).1 = 1
            · rw [show u i = 1 from sE a1, Q8] at hxi
              have hc : c.1.1 i = none := by
                rw [← hα']; simp only [β, ha, if_neg a0, if_pos a1]
                exact if_neg fun e => absurd (congrArg Fin.val e) (by norm_num)
              rw [hc] at hci; rw [hci] at hxi
              rw [if_pos (by simp only [β, ha, if_neg a0, if_pos a1])]
              exact (Sum.inl.inj hxi).symm
            · rw [La (h i) s ⟨(u i).1, e9_ (u i).2.1 (Ne.symm a0),
                e9_ (u i).2.2 a1⟩] at hxi
              have hc : c.1.1 i = some s := by
                rw [← hα']; simp only [β, ha, if_neg a0, if_neg a1, ite_true]
              rw [hc] at hci; rcases hci with ⟨_, e⟩; rw [e] at hxi
              rw [if_neg (by simp only [β, ha, if_neg a0, if_neg a1]; exact fun e => absurd (congrArg Fin.val e) (by norm_num))]
              exact (Prod.mk.inj (Sum.inr.inj hxi)).1.symm
      have hkc : (MA (fun i => if β i = 2 then α i else none)).card = d + 1 := by
        rw [hα']; exact c.2.1
      have hsum : ∑ i, chi (match α i with
          | none => h i | some s => if β i = 1 then h i * FreeGroup.of s else h i) =
          -(c.1.2 : ℤ) := by
        simp only [hh', ZU, fA, (MB g.1).mp g.2,
          zero_add, Zb]
      have hgw_eq : (fun i => (match α i with
          | none => h i | some s => if β i = 1 then h i * FreeGroup.of s else h i) *
          (LW hn c.1.2 i)⁻¹) = g.1 :=
        funext fun i => by rw [hh' i, g6_]
      dsimp only [slice]
      rw [dif_pos hβ, dif_neg (by omega),
        dif_pos ⟨by omega, c.2.2.1, by omega, hsum⟩, dif_pos (hgw_eq.symm ▸ g.2)]
      refine ⟨g • ML hn c v, ?_, hxu⟩
      have hde : (MA (fun i => if β i = 2 then α i else none)).card - 1 = d := by omega
      subst hde
      exact ⟨v, congrArg₂ (fun (a : BS n) (b : Qz n _) => a • ML hn b v)
        (sE hgw_eq) (sE (Prod.ext hα' rfl))⟩
  rw [hcov]
  exact isClosed_iUnion_of_finite fun β => isClosed_iUnion_of_finite fun r =>
    (hslice_cl β r).preimage (Q4 h α)
structure Zr (n : ℕ) where
  Carrier : Type
  top : TopologicalSpace Carrier
  act : MulAction (BS n) Carrier
  cont_smul : ∀ g : BS n,
    @Continuous Carrier Carrier top top (fun z => @SMul.smul _ _ act.toSMul g z)
instance L0b {n : ℕ} (S : Zr n) : TopologicalSpace S.Carrier := S.top
instance L0d {n : ℕ} (S : Zr n) : MulAction (BS n) S.Carrier := S.act
abbrev MZ {n : ℕ} (S : Zr n) (m : ℕ) : Type := C(L5 m, S.Carrier)
def PF {n : ℕ} (S : Zr n) (m : ℕ) : Type :=
  S.Carrier ⊕ (BS n × MZ S m × ZV m)
def Lp {n : ℕ} (S : Zr n) (m : ℕ) (g : BS n) (α : MZ S m)
    (u : L4 m) : S.Carrier ⊕ (BS n × MZ S m × ZV m) :=
  if hu : ‖u.1‖ < 1 then Sum.inr (g, α, ⟨u.1, hu⟩)
  else Sum.inl (g • α ⟨u.1, by
    rw [mS, dZ]
    exact le_antisymm (by simpa [mC, dZ] using u.2) (not_lt.mp hu)⟩)
theorem J6 {n : ℕ} (S : Zr n) (m : ℕ) (g : BS n) (α : MZ S m)
    (u : L5 m) : Lp S m g α (L6 m u) = Sum.inl (g • α u) := by
  have h1 : ¬ ‖(L6 m u).1‖ < 1 := by
    have : ‖(L6 m u).1‖ = 1 := by simpa [L6, mS, dZ] using u.2
    linarith
  unfold Lp; exact dif_neg h1
def L07 {n : ℕ} (S : Zr n) (m : ℕ) : TopologicalSpace (PF S m) where
  IsOpen U := IsOpen (Sum.inl ⁻¹' U) ∧ ∀ g α, IsOpen (Lp S m g α ⁻¹' U)
  isOpen_univ := ⟨isOpen_univ, fun _ _ => isOpen_univ⟩
  isOpen_inter _ _ h₁ h₂ := ⟨h₁.1.inter h₂.1, fun g α => (h₁.2 g α).inter (h₂.2 g α)⟩
  isOpen_sUnion 𝒜 h := ⟨by
      have he : Sum.inl ⁻¹' ⋃₀ 𝒜 = ⋃ U ∈ 𝒜, Sum.inl ⁻¹' U := Set.preimage_sUnion
      exact he.symm ▸ isOpen_biUnion fun U hU => (h U hU).1,
    fun g α => by
      have he : Lp S m g α ⁻¹' ⋃₀ 𝒜 = ⋃ U ∈ 𝒜, Lp S m g α ⁻¹' U := Set.preimage_sUnion
      exact he.symm ▸ isOpen_biUnion fun U hU => (h U hU).2 g α⟩
def MW {n : ℕ} (S : Zr n) (m : ℕ) : Zr n where
  Carrier := PF S m
  top := L07 S m
  act :=
    { smul := fun h z => match z with
        | Sum.inl w => Sum.inl (h • w)
        | Sum.inr ⟨g, α, u⟩ => Sum.inr (h * g, α, u)
      one_smul := fun z => by
        rcases z with w | ⟨g, α, u⟩
        · exact congrArg Sum.inl (one_smul _ w)
        · exact congrArg Sum.inr (Prod.ext (one_mul g) rfl)
      mul_smul := fun h₁ h₂ z => by
        rcases z with w | ⟨g, α, u⟩
        · exact congrArg Sum.inl (mul_smul h₁ h₂ w)
        · exact congrArg Sum.inr (Prod.ext (mul_assoc h₁ h₂ g) rfl) }
  cont_smul := fun h => by
    letI := L07 S m
    rw [b9_]; intro U ⟨hU0, hU1⟩
    refine ⟨hU0.preimage (S.cont_smul h), fun g α => ?_⟩
    convert hU1 (h * g) α using 1
    refine Set.ext fun u => Iff.of_eq (congrArg (· ∈ U) ?_)
    unfold Lp; by_cases hu : ‖u.1‖ < 1
    · simp only [dif_pos hu]; rfl
    · simp only [dif_neg hu]; exact congrArg Sum.inl (mul_smul h g _).symm
theorem PS {n : ℕ} (S : Zr n) (m : ℕ) (h g : BS n) (α : MZ S m)
    (u : L4 m) :
    h • (show (MW S m).Carrier from Lp S m g α u) =
      (show (MW S m).Carrier from Lp S m (h * g) α u) := by
  unfold Lp; by_cases hu : ‖u.1‖ < 1
  · simp only [dif_pos hu]; rfl
  · simp only [dif_neg hu]; change Sum.inl (h • (g • _)) = Sum.inl ((h * g) • _); rw [mul_smul]
def Z6 {n : ℕ} (S : Zr n) (m : ℕ) (W : Set S.Carrier) :
    Set (MW S m).Carrier :=
  {z | match z with
    | Sum.inl w => w ∈ W
    | Sum.inr ⟨g, α, u⟩ => ∃ hne : u.1 ≠ 0, g • α (LF u.1 hne) ∈ W}
theorem ZT {n : ℕ} (S : Zr n) (m : ℕ) {W : Set S.Carrier} (hW : IsOpen W) :
    IsOpen (Z6 S m W) ∧
    (Sum.inl ⁻¹' Z6 S m W = W) ∧
    ((∀ h : BS n, (((h • ·) '' W) ∩ W).Nonempty → h = 1) →
      ∀ h : BS n, (((h • ·) '' Z6 S m W) ∩ Z6 S m W).Nonempty → h = 1) := by
  refine ⟨⟨hW, fun g α => ?_⟩, rfl, fun hfree h ⟨z, ⟨z₀, hz₀, hzz⟩, hz⟩ => ?_⟩
  · let nz : Set (L4 m) := {u | u.1 ≠ 0}
    have hnz : IsOpen nz := (a2_ cV cC).isOpen_compl
    have hcn : Continuous (fun u : nz => g • α (LF u.1 u.2)) :=
      (S.cont_smul g).comp <| α.continuous.comp <|
        (((cV.comp cV).norm.inv₀
          fun u => norm_ne_zero_iff.mpr u.2).smul
          (cV.comp cV)).subtype_mk _
    have hpre : Lp S m g α ⁻¹' Z6 S m W =
        Subtype.val '' ((fun u : nz => g • α (LF u.1 u.2)) ⁻¹' W) := by
      ext u
      change Lp S m g α u ∈ Z6 S m W ↔
        ∃ v : nz, g • α (LF v.1.1 v.2) ∈ W ∧ v.1 = u
      by_cases hu : ‖u.1‖ < 1
      · have hs : Lp S m g α u = Sum.inr (g, α, ⟨u.1, hu⟩) := dif_pos hu
        rw [hs]
        exact ⟨fun ⟨hne, hm⟩ => ⟨⟨u, hne⟩, hm, rfl⟩,
          fun ⟨⟨_, hne⟩, hm, he⟩ => by subst he; exact ⟨hne, hm⟩⟩
      · have hu1 : ‖u.1‖ = 1 := le_antisymm
          (by simpa [mC, dZ] using u.2) (not_lt.mp hu)
        have hs : Lp S m g α u = Sum.inl (g • α ⟨u.1,
            by simpa [mS, dZ] using hu1⟩) := dif_neg hu
        rw [hs]
        have hne : u.1 ≠ 0 := fun h0 => by simp [h0] at hu1
        have hnq : LF u.1 hne =
            ⟨u.1, by simpa [mS, dZ] using hu1⟩ :=
          sE (by simp [LF, hu1])
        exact ⟨fun hm => ⟨⟨u, hne⟩, by rwa [hnq], rfl⟩,
          fun ⟨⟨_, _⟩, hm, he⟩ => by subst he; rwa [← hnq]⟩
    rw [hpre]; exact hnz.isOpenMap_subtype_val _ (hW.preimage hcn)
  · subst hzz
    rcases z₀ with w | ⟨g, α, u⟩
    · exact hfree h ⟨h • w, ⟨w, hz₀, rfl⟩, hz⟩
    · rcases hz₀ with ⟨hne, hw⟩; rcases hz with ⟨_, hhw⟩
      change (h * g) • α (LF u.1 hne) ∈ W at hhw
      rw [mul_smul] at hhw
      exact hfree h ⟨h • (g • α (LF u.1 hne)), ⟨_, hw, rfl⟩, hhw⟩
theorem Jt {n : ℕ} (S : Zr n) (m : ℕ) :
    Continuous (show S.Carrier → (MW S m).Carrier from Sum.inl) :=
  continuous_def.mpr fun _ hU => hU.1
theorem Zy {n : ℕ} (S : Zr n) (m : ℕ) (g : BS n) (α : MZ S m) :
    Continuous (show L4 m → (MW S m).Carrier from Lp S m g α) :=
  continuous_def.mpr fun _ hU => hU.2 g α
def Pa {n : ℕ} (S : Zr n) (m : ℕ) :
    Mv m (BS n × MZ S m) (MW S m).Carrier :=
  let openS : BS n × MZ S m → Set (MW S m).Carrier := fun p =>
    {z | ∃ u : ZV m, z = Sum.inr (p.1, p.2, u)}
  have hop : ∀ p, IsOpen (openS p) := fun p =>
    ⟨by have he : (Sum.inl ⁻¹' openS p : Set S.Carrier) = ∅ :=
          eq_empty_of_forall_notMem fun w ⟨_, h⟩ => by cases h
        exact he.symm ▸ isOpen_empty,
      fun g α => by
      by_cases hp : (g, α) = p
      · rcases hp with ⟨rfl, rfl⟩
        convert isOpen_lt cV.norm cC using 1
        ext u; change Lp S m g α u ∈ openS (g, α) ↔ ‖u.1‖ < 1; unfold Lp
        by_cases hu : ‖u.1‖ < 1
        · simp only [dif_pos hu, hu, iff_true]; exact ⟨⟨u.1, hu⟩, rfl⟩
        · simp only [dif_neg hu, hu, iff_false]; rintro ⟨_, h⟩; cases h
      · convert isOpen_empty; refine eq_empty_of_forall_notMem fun u ⟨v, hv⟩ => ?_
        unfold Lp at hv
        by_cases hu : ‖u.1‖ < 1
        · rw [dif_pos hu] at hv
          rcases Prod.mk.inj (Sum.inr.inj hv) with ⟨h1, h2⟩
          exact hp (Prod.ext h1 (Prod.mk.inj h2).1)
        · rw [dif_neg hu] at hv; cases hv⟩
  let invM : ∀ p, openS p → Fin m → ℝ := fun _ z => match z.1 with
    | Sum.inl _ => 0 | Sum.inr ⟨_, _, u⟩ => u.1
  { charMap := fun p u => Lp S m p.1 p.2 u
    charCont := fun p => Zy S m p.1 p.2
    openSet := openS
    isOpen_set := hop
    disjoint := fun {p₁ p₂} hne => Set.disjoint_left.mpr fun z ⟨u₁, h1⟩ ⟨u₂, h2⟩ => by
      rcases Prod.mk.inj (Sum.inr.inj (h1.symm.trans h2)) with ⟨a, b⟩
      exact hne (Prod.ext a (Prod.mk.inj b).1)
    invMap := invM
    invCont := fun p => by
      rw [b9_]; intro W hW
      rw [isOpen_induced_iff]
      let U : Set (MW S m).Carrier := openS p ∩
        {z | match z with | Sum.inl _ => False | Sum.inr ⟨_, _, u⟩ => u.1 ∈ W}
      have hU0 : IsOpen (Sum.inl ⁻¹' U) := by
        convert isOpen_empty (X := S.Carrier)
        exact eq_empty_of_forall_notMem fun w ⟨⟨_, h⟩, _⟩ => by cases h
      refine ⟨U, ⟨hU0, fun g α => ?_⟩, ?_⟩
      · by_cases hp : (g, α) = p
        · rcases hp with ⟨rfl, rfl⟩
          convert (isOpen_lt cV.norm cC).inter
            (hW.preimage cV) using 1
          ext u; change Lp S m g α u ∈ U ↔ ‖u.1‖ < 1 ∧ u.1 ∈ W; unfold Lp
          by_cases hu : ‖u.1‖ < 1
          · simp only [dif_pos hu, hu, true_and, U, d3_, d5_]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨⟨u.1, hu⟩, rfl⟩, h⟩⟩
          · simp only [dif_neg hu, hu, false_and, iff_false]; rintro ⟨⟨_, h⟩, _⟩; cases h
        · convert isOpen_empty; refine eq_empty_of_forall_notMem fun u ⟨⟨v, hv⟩, _⟩ => ?_
          unfold Lp at hv
          by_cases hu : ‖u.1‖ < 1
          · rw [dif_pos hu] at hv
            rcases Prod.mk.inj (Sum.inr.inj hv) with ⟨h1, h2⟩
            exact hp (Prod.ext h1 (Prod.mk.inj h2).1)
          · rw [dif_neg hu] at hv; cases hv
      · ext ⟨z, u, hz⟩; subst hz
        exact ⟨fun h => h.2, fun h => ⟨⟨u, rfl⟩, h⟩⟩
    inv_norm_lt := fun _ ⟨z, u, hz⟩ => by subst hz; exact u.2
    right_inv := fun p ⟨z, u, hz⟩ => by
      subst hz; change Lp S m p.1 p.2 ⟨u.1, _⟩ = _; unfold Lp; exact dif_pos u.2
    left_inv := fun p u hu =>
      ⟨⟨⟨u.1, hu⟩, by change Lp S m p.1 p.2 u = _; unfold Lp; exact dif_pos hu⟩, by
        have he : (Lp S m p.1 p.2 u : (MW S m).Carrier) = Sum.inr (p.1, p.2, ⟨u.1, hu⟩) := by
          unfold Lp; exact dif_pos hu
        dsimp only [invM]; rw [he]⟩
    bdry_out := fun p u q ⟨v, hv⟩ => by
      have hb : (Lp S m p.1 p.2 (L6 m u) : (MW S m).Carrier) =
          Sum.inl (p.1 • p.2 u) := J6 S m p.1 p.2 u
      rw [hb] at hv; cases hv
    isOpen_of_cells := fun U ⟨V, hVo, hUV⟩ hchar => by
      refine ⟨?_, fun g α => hchar (g, α)⟩
      have heq : Sum.inl ⁻¹' U = Sum.inl ⁻¹' V := by
        ext w; have hiff := Set.ext_iff.mp hUV (Sum.inl w)
        have hnot : (show (MW S m).Carrier from Sum.inl w) ∉ ⋃ p, openS p :=
          fun hm => by obtain ⟨_, _, h⟩ := mem_iUnion.mp hm; cases h
        exact ⟨fun h => (hiff.mp ⟨h, hnot⟩).1, fun h => (hiff.mpr ⟨h, hnot⟩).1⟩
      rw [heq]; exact hVo.1 }
theorem Pe {n k : ℕ} (S : Zr n) (hk : 2 ≤ k)
    (hS : M5 (k - 2) S.Carrier) :
    M5 (k - 1) (MW S k).Carrier := by
  intro d hd f hf
  have hdk : d ≤ k := by omega
  obtain ⟨H, hH, hH0, hH1, _⟩ := (Pa S k).eliminate_sphere hdk f hf
  have hnot_inr : ∀ x g α u, H (1, x) ≠ Sum.inr (g, α, u) := fun x g α u hx =>
    hH1 x (g, α) (by change ∃ v, H (1, x) = Sum.inr (g, α, v); exact ⟨u, hx⟩)
  let f₁ : L5 d → S.Carrier := fun x => match hx : H (1, x) with
    | Sum.inl w => w
    | Sum.inr ⟨g, α, u⟩ => False.elim (hnot_inr x g α u hx)
  have hf₁_inl : ∀ x, (show (MW S k).Carrier from Sum.inl (f₁ x)) = H (1, x) := fun x => by
    dsimp only [f₁]; split
    · next w hx => exact hx.symm
    · next g α u hx => exact (hnot_inr x g α u hx).elim
  have hf₁_c : Continuous f₁ := by
    rw [b9_]; intro W hW
    obtain ⟨hop, hpre, _⟩ := ZT S k hW
    have : f₁ ⁻¹' W = (fun x => H (1, x)) ⁻¹' Z6 S k W := by
      ext x; rw [← hpre]; exact Iff.of_eq (congrArg (· ∈ Z6 S k W) (hf₁_inl x))
    rw [this]; exact hop.preimage (hH.comp (cC.prodMk cI))
  obtain ⟨g₁, hg₁_c, hg₁_b⟩ : ∃ g₁ : L4 d → (MW S k).Carrier,
      Continuous g₁ ∧ ∀ x, g₁ (L6 d x) = H (1, x) := by
    by_cases hlt : d < k
    · obtain ⟨g₀, hg₀_c, hg₀_b⟩ := hS d (by omega) f₁ hf₁_c
      exact ⟨fun y => Sum.inl (g₀ y), (Jt S k).comp hg₀_c,
        fun x => (congrArg Sum.inl (hg₀_b x)).trans (hf₁_inl x)⟩
    · have hde : d = k := by omega
      subst hde
      let α : MZ S d := ⟨f₁, hf₁_c⟩
      refine ⟨show L4 d → (MW S d).Carrier from Lp S d 1 α,
        Zy S d 1 α, fun x => ?_⟩
      have hb : (show (MW S d).Carrier from Lp S d 1 α (L6 d x)) =
          Sum.inl ((1 : BS n) • f₁ x) := J6 S d 1 α x
      exact hb.trans ((congrArg Sum.inl (one_smul (BS n) (f₁ x))).trans (hf₁_inl x))
  exact MX g₁ hg₁_c hg₁_b
    (fun p => H (unitInterval.symm p.1, p.2))
    (hH.comp ((unitInterval.continuous_symm.comp cF).prodMk cN))
    (fun x => by simp) (fun x => by simpa using hH0 x)
def LI (n : ℕ) : ℕ → Zr n
  | 0 =>
    { Carrier := M8 n
      top := inferInstance
      act := JL n
      cont_smul := JH }
  | r + 1 => MW (LI n r) (n + r)
theorem JY {n : ℕ} (hn : 2 ≤ n) :
    ∀ r : ℕ, M5 (n - 2 + r) (LI n r).Carrier
  | 0 => Pk hn
  | r + 1 => by
      have h1 : n - 2 + r = n + r - 2 := by omega
      have h2 : n - 2 + (r + 1) = n + r - 1 := by omega
      rw [h2]; exact Pe (LI n r) (by omega) (h1 ▸ JY hn r)
def LM (n : ℕ) : Type :=
  M8 n ⊕ Σ r : ℕ, BS n × MZ (LI n r) (n + r) × ZV (n + r)
def Lj (n : ℕ) : ∀ r : ℕ, (LI n r).Carrier → LM n
  | 0 => Sum.inl
  | r + 1 => fun z => match z with
      | Sum.inl w => Lj n r w
      | Sum.inr c => Sum.inr ⟨r, c⟩
theorem Q9 (n : ℕ) : ∀ r : ℕ, Function.Injective (Lj n r)
  | 0 => Sum.inl_injective
  | r + 1 => fun z₁ z₂ h => by
      rcases z₁ with w₁ | c₁ <;> rcases z₂ with w₂ | c₂
      · exact congrArg Sum.inl (Q9 n r h)
      · exfalso
        have : ∀ k (w : (LI n k).Carrier), k ≤ r → Lj n k w ≠ Sum.inr ⟨r, c₂⟩ := by
          intro k; induction k with
          | zero => intro _ _ he; cases he
          | succ k ih =>
            rintro (w | c) hle he
            · exact ih w (by omega) he
            · have : k = r := (Sigma.mk.inj (Sum.inr.inj he)).1; omega
        exact this r w₁ le_rfl h
      · exfalso
        have : ∀ k (w : (LI n k).Carrier), k ≤ r → Lj n k w ≠ Sum.inr ⟨r, c₁⟩ := by
          intro k; induction k with
          | zero => intro _ _ he; cases he
          | succ k ih =>
            rintro (w | c) hle he
            · exact ih w (by omega) he
            · have : k = r := (Sigma.mk.inj (Sum.inr.inj he)).1; omega
        exact this r w₂ le_rfl h.symm
      · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
theorem MD (n : ℕ) : ∀ (r : ℕ) (y : LM n),
    y ∈ range (Lj n r) ↔ match y with | Sum.inl _ => True | Sum.inr ⟨k, _⟩ => k < r
  | 0, Sum.inl x => ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
  | 0, Sum.inr ⟨k, _⟩ => by
      constructor
      · rintro ⟨_, h⟩; cases h
      · intro (h : k < 0); omega
  | r + 1, Sum.inl x => ⟨fun _ => trivial, fun _ =>
      let ⟨w, hw⟩ := (MD n r (Sum.inl x)).mpr trivial; ⟨Sum.inl w, hw⟩⟩
  | r + 1, Sum.inr ⟨k, c⟩ => by
      constructor
      · rintro ⟨w | c', h⟩
        · have hk : k < r := (MD n r (Sum.inr ⟨k, c⟩)).mp ⟨w, h⟩; omega
        · have := (Sigma.mk.inj (Sum.inr.inj h)).1; omega
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
        · obtain ⟨w, hw⟩ := (MD n r (Sum.inr ⟨k, c⟩)).mpr h
          exact ⟨Sum.inl w, hw⟩
        · exact ⟨Sum.inr c, rfl⟩
instance L0a (n : ℕ) : TopologicalSpace (LM n) where
  IsOpen U := ∀ r : ℕ, IsOpen (Lj n r ⁻¹' U)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ h₁ h₂ r := (h₁ r).inter (h₂ r)
  isOpen_sUnion 𝒜 h r := by rw [preimage_sUnion]; exact isOpen_biUnion fun U hU => h U hU r
theorem Zx {n : ℕ} (C : Set (LM n)) :
    IsClosed C ↔ ∀ r : ℕ, IsClosed (Lj n r ⁻¹' C) := by
  rw [← a3_]; exact forall_congr' fun _ => a3_
theorem Qn (n r : ℕ) : Continuous (Lj n r) :=
  continuous_def.mpr fun _ hU => hU r
def Zn (n r : ℕ) (g : BS n) (α : MZ (LI n r) (n + r))
    (u : L4 (n + r)) : LM n :=
  Lj n (r + 1) (Lp (LI n r) (n + r) g α u)
theorem Jk (n r : ℕ) (g : BS n) (α : MZ (LI n r) (n + r)) :
    Continuous (Zn n r g α) :=
  (Qn n (r + 1)).comp (Zy (LI n r) (n + r) g α)
theorem QI {n : ℕ} (hn : 2 ≤ n) (C : Set (LM n))
    (hlvl : ∀ (d : ℕ) (_ : 1 ≤ d ∧ d ≤ n - 1) (g : BS n) (c : Qz n d),
      IsClosed (C ∩ range (fun u => Lj n 0 (g • ML hn c u))))
    (hhigh : ∀ (r : ℕ) (g : BS n) (α : MZ (LI n r) (n + r)),
      IsClosed (C ∩ range (Zn n r g α))) :
    IsClosed C := by
  rw [Zx]; intro r
  induction r with
  | zero =>
    refine Jr hn _ fun d hd g c => ?_
    have heq : (Lj n 0 ⁻¹' C) ∩ range (fun u => g • ML hn c u) =
        Lj n 0 ⁻¹' (C ∩ range (fun u => Lj n 0 (g • ML hn c u))) :=
      Set.ext fun _ => ⟨fun ⟨h1, u, h2⟩ => ⟨h1, u, congrArg (Lj n 0) h2⟩,
        fun ⟨h1, u, h2⟩ => ⟨h1, u, Q9 n 0 h2⟩⟩
    exact heq.symm ▸ (hlvl d hd g c).preimage (Qn n 0)
  | succ r ih =>
    rw [← a3_]; refine ⟨ih.isOpen_compl, fun g α => ?_⟩
    rw [← a4_]
    convert (hhigh r g α).preimage (Jk n r g α) using 1
    exact Set.ext fun u =>
      ⟨fun h => ⟨not_not.mp h, mR u⟩, fun ⟨h, _⟩ hn => hn h⟩
def QH (n r : ℕ) (W : Set (LI n r).Carrier) :
    ∀ k : ℕ, Set (LI n (r + k)).Carrier
  | 0 => W
  | k + 1 => Z6 (LI n (r + k)) (n + (r + k)) (QH n r W k)
instance L0c (n : ℕ) : MulAction (BS n) (LM n) where
  smul h y := match y with
    | Sum.inl x => Sum.inl (h • x)
    | Sum.inr ⟨r, g, α, u⟩ => Sum.inr ⟨r, h * g, α, u⟩
  one_smul y := by
    rcases y with x | ⟨r, g, α, u⟩
    · exact congrArg Sum.inl (one_smul _ x)
    · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext (one_mul g) rfl)))
  mul_smul h₁ h₂ y := by
    rcases y with x | ⟨r, g, α, u⟩
    · exact congrArg Sum.inl (mul_smul h₁ h₂ x)
    · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext (mul_assoc h₁ h₂ g) rfl)))
theorem ZC (n : ℕ) : ∀ (r : ℕ) (h : BS n) (z : (LI n r).Carrier),
    Lj n r (h • z) = h • Lj n r z
  | 0, _, _ => rfl
  | r + 1, h, Sum.inl w => ZC n r h w
  | _ + 1, _, Sum.inr ⟨_, _, _⟩ => rfl
theorem Mg (n : ℕ) {r s : ℕ} (h : r ≤ s) :
    ∃ ι : (LI n r).Carrier → (LI n s).Carrier,
      Continuous ι ∧ (∀ z, Lj n s (ι z) = Lj n r z) := by
  induction h with
  | refl => exact ⟨id, cI, fun _ => rfl⟩
  | @step s _ ih =>
    obtain ⟨ι, hι, heq⟩ := ih
    exact ⟨Sum.inl ∘ ι, (Jt (LI n s) (n + s)).comp hι, heq⟩
theorem Zk (n r : ℕ) {W : Set (LI n r).Carrier} (hW : IsOpen W) :
    ∃ U : Set (LM n), IsOpen U ∧ Lj n r ⁻¹' U = W ∧
      ((∀ h : BS n, (((h • ·) '' W) ∩ W).Nonempty → h = 1) →
        ∀ h : BS n, (((h • ·) '' U) ∩ U).Nonempty → h = 1) := by
  have hcol : ∀ k : ℕ, IsOpen (QH n r W k) ∧
      ((∀ h : BS n, (((h • ·) '' W) ∩ W).Nonempty → h = 1) →
        ∀ h : BS n, (((h • ·) '' QH n r W k) ∩ QH n r W k).Nonempty → h = 1) := by
    intro k; induction k with
    | zero => exact ⟨hW, id⟩
    | succ k ih =>
      obtain ⟨ho, _, hf⟩ := ZT (LI n (r + k)) (n + (r + k)) ih.1
      exact ⟨ho, fun h0 => hf (ih.2 h0)⟩
  have hcompat : ∀ (k₁ k₂ : ℕ) (hle : k₁ ≤ k₂) (z : (LI n (r + k₁)).Carrier)
      (w : (LI n (r + k₂)).Carrier),
      Lj n (r + k₁) z = Lj n (r + k₂) w →
      (w ∈ QH n r W k₂ ↔ z ∈ QH n r W k₁) := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro z w he; rw [Q9 n (r + k₁) he]
    | @step k₂ hle ih =>
      intro z w he
      have hw : w ∈ range (Sum.inl : (LI n (r + k₂)).Carrier →
          (LI n (r + (k₂ + 1))).Carrier) := by
        rcases w with w' | c
        · exact ⟨w', rfl⟩
        · exfalso
          have hlt : r + k₂ < r + k₁ :=
            (MD n (r + k₁) (Sum.inr ⟨r + k₂, c⟩)).mp ⟨z, he⟩
          exact absurd hlt (Nat.not_lt.mpr (Nat.add_le_add_left hle r))
      rcases hw with ⟨w', rfl⟩
      exact ih z w' he
  let U : Set (LM n) := ⋃ k : ℕ, Lj n (r + k) '' QH n r W k
  have hpre : ∀ k : ℕ, Lj n (r + k) ⁻¹' U = QH n r W k := fun k => by
    ext z; simp only [U, d2_, mem_iUnion, mem_image]
    refine ⟨fun ⟨j, w, hw, he⟩ => ?_, fun hz => ⟨k, z, hz, rfl⟩⟩
    rcases le_total j k with hjk | hkj
    · exact (hcompat j k hjk w z he).mpr hw
    · exact (hcompat k j hkj z w he.symm).mp hw
  have hUo : IsOpen U := fun m => by
    rcases le_total r m with hrm | hmr
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrm
      rw [hpre k]; exact (hcol k).1
    · obtain ⟨ι, hι, heq⟩ := Mg n hmr
      have : Lj n m ⁻¹' U = ι ⁻¹' (Lj n (r + 0) ⁻¹' U) := by
        ext z; simp [Nat.add_zero, heq z]
      rw [this, hpre 0]; exact hW.preimage hι
  refine ⟨U, hUo, hpre 0, fun hfree h ⟨y, ⟨y₀, hy₀, hyy⟩, hy⟩ => ?_⟩
  subst hyy
  rcases mem_iUnion.mp hy₀ with ⟨k₁, z₁, hz₁, rfl⟩
  rcases mem_iUnion.mp hy with ⟨k₂, z₂, hz₂, he₂⟩
  let K := max k₁ k₂
  obtain ⟨ι₁, _, heq₁⟩ := Mg n (Nat.add_le_add_left (e3_ k₁ k₂) r)
  have hz₁K : ι₁ z₁ ∈ QH n r W K :=
    (hcompat k₁ K (e3_ _ _) z₁ (ι₁ z₁) (heq₁ z₁).symm).mpr hz₁
  have hhz₁K : h • ι₁ z₁ ∈ QH n r W K :=
    (hcompat k₂ K (e4_ _ _) z₂ (h • ι₁ z₁)
      (he₂.trans (by rw [← heq₁, ZC]))).mpr hz₂
  exact (hcol K).2 hfree h ⟨h • ι₁ z₁, ⟨ι₁ z₁, hz₁K, rfl⟩, hhz₁K⟩
theorem Qv (n r : ℕ) :
    Topology.IsClosedEmbedding (Lj n r) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (Qn n r) (Q9 n r) fun F hF => ?_
  rw [← a3_]
  obtain ⟨U, hUo, hpre, _⟩ := Zk n r hF.isOpen_compl
  have hcl_range : IsClosed (range (Lj n r)) := by
    rw [Zx]; intro m
    rcases le_total m r with hmr | hrm
    · convert isClosed_univ (X := (LI n m).Carrier)
      exact eq_univ_of_forall fun z =>
        let ⟨ι, _, heq⟩ := Mg n hmr; ⟨ι z, heq z⟩
    · induction hrm with
      | refl =>
        convert isClosed_univ (X := (LI n r).Carrier)
        exact eq_univ_of_forall fun z => mR z
      | @step k hrk ih =>
        obtain ⟨hop, _, _⟩ := ZT (LI n k) (n + k) ih.isOpen_compl
        rw [← a3_]; refine ⟨ih.isOpen_compl, fun g α => ?_⟩
        convert (isOpen_lt cV.norm cC).union (hop.2 g α) using 1
        ext u
        change Lj n (k + 1) (Lp (LI n k) (n + k) g α u) ∉ range (Lj n r) ↔
          ‖u.1‖ < 1 ∨ Lp (LI n k) (n + k) g α u ∈
            Z6 (LI n k) (n + k) (Lj n k ⁻¹' range (Lj n r))ᶜ
        by_cases hu : ‖u.1‖ < 1
        · have h1 : Lp (LI n k) (n + k) g α u = Sum.inr (g, α, ⟨u.1, hu⟩) := dif_pos hu
          rw [h1]; refine iff_of_true (fun hm => ?_) (Or.inl hu)
          have : k < r := (MD n r (Sum.inr ⟨k, g, α, ⟨u.1, hu⟩⟩)).mp hm
          exact absurd this (Nat.not_lt.mpr hrk)
        · have hu1 : ‖u.1‖ = 1 := le_antisymm
            (by simpa [mC, dZ] using u.2) (not_lt.mp hu)
          have h2 : Lp (LI n k) (n + k) g α u = Sum.inl (g • α ⟨u.1,
            by simpa [mS, dZ] using hu1⟩) := dif_neg hu
          rw [h2]; exact ⟨Or.inr, fun h => h.elim (fun h' => (hu h').elim) id⟩
  convert hUo.union hcl_range.isOpen_compl using 1
  ext y; constructor
  · intro hyn
    by_cases hyr : y ∈ range (Lj n r)
    · rcases hyr with ⟨z, rfl⟩; left
      have hzF : z ∉ F := fun h => hyn ⟨z, h, rfl⟩
      have : z ∈ Lj n r ⁻¹' U := hpre.symm ▸ hzF; exact this
    · exact Or.inr hyr
  · rintro (hyU | hynr) ⟨z, hzF, rfl⟩
    · have : z ∈ Fᶜ := hpre ▸ hyU; exact this hzF
    · exact hynr (mR z)
instance L03 (n : ℕ) : ContinuousConstSMul (BS n) (LM n) where
  continuous_const_smul h := continuous_def.mpr fun U hU r => by
    have : Lj n r ⁻¹' ((h • ·) ⁻¹' U) = (h • ·) ⁻¹' (Lj n r ⁻¹' U) := by
      ext z; simp [ZC]
    rw [this]; exact (hU r).preimage ((LI n r).cont_smul h)
abbrev QA (n : ℕ) : Type := MulAction.orbitRel.Quotient (BS n) (LM n)
def J3 (n : ℕ) : LM n → QA n :=
  @Quotient.mk'' (LM n) (MulAction.orbitRel (BS n) (LM n))
theorem Lh (n : ℕ) :
    IsQuotientCoveringMap (J3 n) (BS n) where
  toIsQuotientMap := @isQuotientMap_quot_mk (LM n) _ (MulAction.orbitRel (BS n) (LM n)).r
  apply_eq_iff_mem_orbit := @Quotient.eq'' (LM n) (MulAction.orbitRel (BS n) (LM n))
  disjoint y := by
    rcases y with x₀ | ⟨r, g₀, α₀, u₀⟩
    · let W : Set (M8 n) := Metric.ball x₀ (1 / 2 : ℝ)
      have hfree : ∀ h : BS n, (((h • ·) '' W) ∩ W).Nonempty → h = 1 := by
        rintro h ⟨_, ⟨x, hx, rfl⟩, hxh⟩
        by_contra hne
        have h1 := QJ hne x
        have := dist_triangle_right (h • x) x x₀
        rw [mB] at hx hxh; linarith
      obtain ⟨U, hUo, hpre, hUf⟩ := Zk n 0 (Metric.isOpen_ball : IsOpen W)
      have hxU : (Sum.inl x₀ : LM n) ∈ U := by
        change x₀ ∈ Lj n 0 ⁻¹' U; rw [hpre]; exact Metric.mem_ball_self (by norm_num)
      exact ⟨U, hUo.mem_nhds hxU, hUf hfree⟩
    · let F := Pa (LI n r) (n + r)
      let W : Set (LI n (r + 1)).Carrier := F.openSet (g₀, α₀)
      let W' : Set (LI n (r + 1)).Carrier := {z | ∃ u, z = Sum.inr (g₀, α₀, u)}
      have hWW : W = W' := rfl
      have hfree : ∀ h : BS n, (((h • ·) '' W) ∩ W).Nonempty → h = 1 := by
        rw [hWW]; rintro h ⟨_, ⟨z, ⟨u₁, rfl⟩, rfl⟩, ⟨u₂, he⟩⟩
        have hg : h * g₀ = g₀ := (Prod.mk.inj (Sum.inr.inj he)).1
        exact mul_right_cancel (hg.trans (one_mul g₀).symm)
      obtain ⟨U, hUo, hpre, hUf⟩ := Zk n (r + 1) (F.isOpen_set (g₀, α₀))
      have hyU : (Sum.inr ⟨r, g₀, α₀, u₀⟩ : LM n) ∈ U := by
        change (show (LI n (r + 1)).Carrier from Sum.inr (g₀, α₀, u₀)) ∈ Lj n (r + 1) ⁻¹' U
        rw [hpre]; exact show _ ∈ W' from ⟨u₀, rfl⟩
      exact ⟨U, hUo.mem_nhds hyU, hUf hfree⟩
def Qx {n r : ℕ} (q : (LI n r).Carrier → ℝ) :
    (LI n (r + 1)).Carrier → ℝ
  | Sum.inl w => q w
  | Sum.inr ⟨_, α, u⟩ => if h : u.1 = 0 then 0 else ‖u.1‖ * q (α (LF u.1 h))
theorem PH {n r : ℕ} {q : (LI n r).Carrier → ℝ} (hq : Continuous q)
    (hbd : ∀ w, 0 ≤ q w ∧ q w ≤ 1) (hinv : ∀ (g : BS n) w, q (g • w) = q w) :
    Continuous (Qx q) ∧
    (∀ z, 0 ≤ Qx q z ∧ Qx q z ≤ 1) ∧
    (∀ (g : BS n) z, Qx q (g • z) = Qx q z) ∧
    (∀ w, Qx q (Sum.inl w) = q w) := by
  have hcb : ∀ (g : BS n) (α : MZ (LI n r) (n + r)) (u : L4 (n + r)),
      Qx q (Lp (LI n r) (n + r) g α u) =
        if h : u.1 = 0 then 0 else ‖u.1‖ * q (α (LF u.1 h)) := fun g α u => by
    unfold Lp
    by_cases hu : ‖u.1‖ < 1
    · simp only [dif_pos hu]; rfl
    · have hu1 : ‖u.1‖ = 1 := le_antisymm
        (by simpa [mC, dZ] using u.2) (not_lt.mp hu)
      have h0 : u.1 ≠ 0 := fun h => by simp [h] at hu1
      simp only [dif_neg hu, dif_neg h0]; dsimp only [Qx]; rw [hinv, hu1, one_mul]; congr 2
      apply sE; simp [LF, hu1]
  refine ⟨continuous_def.mpr fun U hU => ⟨hU.preimage hq, fun g α => hU.preimage ?_⟩,
    fun z => ?_, fun g z => ?_, fun _ => rfl⟩
  · refine continuous_iff_continuousAt.mpr fun u₀ => ?_
    have hfn : (fun u => Qx q (Lp (LI n r) (n + r) g α u)) =
        fun u : L4 (n + r) =>
          if h : u.1 = 0 then 0 else ‖u.1‖ * q (α (LF u.1 h)) :=
      funext (hcb g α)
    rw [hfn]
    by_cases h0 : u₀.1 = 0
    · rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε, hε, fun u hu => ?_⟩
      rw [dif_pos h0, Real.dist_eq, sub_zero]
      have hnu : ‖u.1‖ < ε := by simpa [Subtype.dist_eq, dist_eq_norm, h0] using hu
      split_ifs with hu0
      · simpa using hε
      · have hb := hbd (α (LF u.1 hu0))
        rw [abs_of_nonneg (g0_ (nN _) hb.1)]
        exact (mul_le_of_le_one_right (nN _) hb.2).trans_lt hnu
    · let nz : Set (L4 (n + r)) := {u | u.1 ≠ 0}
      have hnz : IsOpen nz := (a2_ cV cC).isOpen_compl
      have hsub : Continuous (fun u : nz => ‖u.1.1‖ * q (α (LF u.1.1 u.2))) :=
        (cV.comp cV).norm.mul <|
          hq.comp <| α.continuous.comp <|
            (((cV.comp cV).norm.inv₀
              fun u => norm_ne_zero_iff.mpr u.2).smul
              (cV.comp cV)).subtype_mk _
      exact (mP.mpr
        (hsub.congr fun u => by
          change ‖u.1.1‖ * q (α (LF u.1.1 u.2)) =
            if h : u.1.1 = 0 then 0 else ‖u.1.1‖ * q (α (LF u.1.1 h))
          rw [dif_neg u.2])).continuousAt (hnz.mem_nhds h0)
  · rcases z with w | ⟨g, α, u⟩
    · exact hbd w
    · dsimp only [Qx]; split_ifs with h0
      · exact ⟨le_rfl, e0_⟩
      · have hb := hbd (α (LF u.1 h0))
        exact ⟨g0_ (nN _) hb.1,
          (mul_le_of_le_one_right (nN _) hb.2).trans u.2.le⟩
  · rcases z with w | ⟨g', α, u⟩
    · exact hinv g w
    · rfl
theorem Jb {n : ℕ} (r : ℕ) {q : (LI n r).Carrier → ℝ}
    (hq : Continuous q) (hbd : ∀ w, 0 ≤ q w ∧ q w ≤ 1)
    (hinv : ∀ (g : BS n) w, q (g • w) = q w) :
    ∃ Q : QA n → ℝ, Continuous Q ∧ ∀ w, Q (J3 n (Lj n r w)) = q w := by
  let qk : ∀ k : ℕ, (LI n (r + k)).Carrier → ℝ :=
    fun k => Nat.rec (motive := fun k => (LI n (r + k)).Carrier → ℝ)
      q (fun _ prev => Qx prev) k
  have hqk : ∀ k : ℕ, Continuous (qk k) ∧ (∀ z, 0 ≤ qk k z ∧ qk k z ≤ 1) ∧
      (∀ (g : BS n) z, qk k (g • z) = qk k z) := by
    intro k; induction k with
    | zero => exact ⟨hq, hbd, hinv⟩
    | succ k ih =>
      obtain ⟨a, b, c, _⟩ := PH ih.1 ih.2.1 ih.2.2; exact ⟨a, b, c⟩
  have hcomp : ∀ (k₁ k₂ : ℕ) (h : k₁ ≤ k₂) z w,
      Lj n (r + k₁) z = Lj n (r + k₂) w → qk k₂ w = qk k₁ z := by
    intro k₁ k₂ h; induction h with
    | refl => intro z w he; rw [Q9 n (r + k₁) he]
    | @step k₂ h ih =>
      intro z w he
      rcases w with w' | c
      · exact ih z w' he
      · exfalso
        have hlt : r + k₂ < r + k₁ :=
          (MD n (r + k₁) (Sum.inr ⟨r + k₂, c⟩)).mp ⟨z, he⟩
        exact absurd hlt (Nat.not_lt.mpr (Nat.add_le_add_left h r))
  let qY : LM n → ℝ := fun y => match y with
    | Sum.inl x => q ((Mg n (Nat.zero_le r)).choose x)
    | Sum.inr ⟨m, c⟩ =>
        if hm : m < r then q ((Mg n hm).choose (Sum.inr c))
        else qk (m + 1 - r) (by
          have : r + (m + 1 - r) = m + 1 := by omega
          exact this.symm ▸ (Sum.inr c : (LI n (m + 1)).Carrier))
  have hqY_eq : ∀ (k : ℕ) (z : (LI n (r + k)).Carrier),
      qY (Lj n (r + k) z) = qk k z := fun k z => by
    rcases hy : Lj n (r + k) z with x | ⟨m, c⟩
    · dsimp only [qY]
      let ι := (Mg n (Nat.zero_le r)).choose
      have hι : Lj n r (ι x) = Sum.inl x :=
        (Mg n (Nat.zero_le r)).choose_spec.2 x
      exact (hcomp 0 k (Nat.zero_le k) (ι x) z (hι.trans hy.symm)).symm
    · dsimp only [qY]; split_ifs with hm
      · let ι := (Mg n hm).choose
        have hι : Lj n r (ι (Sum.inr c)) = Sum.inr ⟨m, c⟩ :=
          (Mg n hm).choose_spec.2 (Sum.inr c)
        exact (hcomp 0 k (Nat.zero_le k) (ι (Sum.inr c)) z (hι.trans hy.symm)).symm
      · have hmk : m + 1 ≤ r + k := by
          have : m < r + k := (MD n (r + k) (Sum.inr ⟨m, c⟩)).mp ⟨z, hy⟩; omega
        have heq_idx : r + (m + 1 - r) = m + 1 := by omega
        have hz0 : ∀ (j : ℕ) (hj : r + j = m + 1),
            Lj n (r + j) (hj.symm ▸ (Sum.inr c : (LI n (m + 1)).Carrier)) =
              Sum.inr ⟨m, c⟩ := fun j hj => by
          have : ∀ (a : ℕ) (ha : a = m + 1),
              Lj n a (ha.symm ▸ (Sum.inr c : (LI n (m + 1)).Carrier)) =
                Sum.inr ⟨m, c⟩ := by rintro _ rfl; rfl
          exact this (r + j) hj
        exact (hcomp (m + 1 - r) k (by omega) _ z ((hz0 _ heq_idx).trans hy.symm)).symm
  have hqY_c : Continuous qY := continuous_def.mpr fun U hU m => by
    rcases le_total r m with hrm | hmr
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrm
      have : Lj n (r + k) ⁻¹' (qY ⁻¹' U) = qk k ⁻¹' U := by ext z; simp [hqY_eq k z]
      rw [this]; exact hU.preimage (hqk k).1
    · obtain ⟨ι, hι, heq⟩ := Mg n hmr
      have : Lj n m ⁻¹' (qY ⁻¹' U) = (qk 0 ∘ ι) ⁻¹' U := by
        ext z; simp only [d2_, Function.comp, ← hqY_eq 0 (ι z), Nat.add_zero, heq z]
      rw [this]; exact hU.preimage ((hqk 0).1.comp hι)
  have hqY_inv : ∀ (g : BS n) y, qY (g • y) = qY y := fun g y => by
    have ⟨k, z, hz⟩ : ∃ k z, Lj n (r + k) z = y := by
      rcases y with x | ⟨m, c⟩
      · obtain ⟨ι, _, he⟩ := Mg n (Nat.zero_le r)
        exact ⟨0, ι x, he x⟩
      · obtain ⟨z, hz⟩ := (MD n (r + (m + 1)) (Sum.inr ⟨m, c⟩)).mpr
          (show m < r + (m + 1) by omega)
        exact ⟨m + 1, z, hz⟩
    rw [← hz, ← ZC, hqY_eq k (g • z), hqY_eq k z, (hqk k).2.2 g z]
  let Q : QA n → ℝ := Quotient.lift qY fun a b ⟨g, hg⟩ => by
    dsimp at hg; rw [← hg, hqY_inv]
  exact ⟨Q, (Lh n).toIsQuotientMap.continuous_iff.mpr hqY_c,
    fun w => hqY_eq 0 w⟩
instance L0f (n : ℕ) : T2Space (QA n) := by
  refine T2Space.mk fun x₁ x₂ hne => ?_
  suffices hsep : ∃ Q : QA n → ℝ, Continuous Q ∧ Q x₁ ≠ Q x₂ by
    obtain ⟨Q, hQ, hneQ⟩ := hsep
    obtain ⟨U, V, hUo, hVo, h1, h2, hd⟩ := t2_separation hneQ
    exact ⟨Q ⁻¹' U, Q ⁻¹' V, hUo.preimage hQ, hVo.preimage hQ, h1, h2, hd.preimage Q⟩
  obtain ⟨y₁, rfl⟩ := (Lh n).surjective x₁
  obtain ⟨y₂, rfl⟩ := (Lh n).surjective x₂
  have horb : ∀ g : BS n, g • y₁ ≠ y₂ := fun g hg =>
    hne (Quotient.sound ⟨g⁻¹, by dsimp; rw [← hg, inv_smul_smul]⟩)
  have hcell_sep : ∀ (r : ℕ) (g₂ : BS n) (α₂ : MZ (LI n r) (n + r))
      (u₂ : ZV (n + r)) (y : LM n),
      (∀ g : BS n, g • y ≠ Sum.inr ⟨r, g₂, α₂, u₂⟩) →
      (match y with | Sum.inl _ => True | Sum.inr ⟨k, _⟩ => k ≤ r) →
      ∃ Q : QA n → ℝ, Continuous Q ∧
        Q (J3 n y) = 0 ∧ Q (J3 n (Sum.inr ⟨r, g₂, α₂, u₂⟩)) = 1 := by
    intro r g₂ α₂ u₂ y hny hle; classical
    let ρ : ℝ := match y with
      | Sum.inr ⟨k, _, α₁, u₁⟩ =>
          if hk : k = r then
            if HEq α₁ α₂ then min (1 - ‖u₂.1‖) ‖(hk ▸ u₁ : ZV (n + r)).1 - u₂.1‖
            else 1 - ‖u₂.1‖
          else 1 - ‖u₂.1‖
      | Sum.inl _ => 1 - ‖u₂.1‖
    have hρ_pos : 0 < ρ := by
      have h1u : 0 < 1 - ‖u₂.1‖ := sub_pos.mpr u₂.2
      rcases y with _ | ⟨k, g₁, α₁, u₁⟩
      · exact h1u
      · dsimp only [ρ]; split_ifs with hk hα
        · subst hk; cases eq_of_heq hα
          refine lt_min h1u (norm_pos_iff.mpr (sub_ne_zero.mpr fun hue => ?_))
          refine hny (g₂ * g₁⁻¹) ?_
          have hmul : (g₂ * g₁⁻¹) * g₁ = g₂ := g5_ g₂ g₁
          have hue' : u₁ = u₂ := sE (by exact hue)
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (by rw [hmul, hue'])))
        · exact h1u
        · exact h1u
    have hρ_le : ρ ≤ 1 - ‖u₂.1‖ := by
      rcases y with _ | ⟨k, g₁, α₁, u₁⟩
      · exact le_rfl
      · dsimp only [ρ]; split_ifs <;> [exact e1_ _ _; exact le_rfl; exact le_rfl]
    let bump : (Fin (n + r) → ℝ) → ℝ := fun v => max 0 (1 - ‖v - u₂.1‖ / ρ)
    have hbump_c : Continuous bump := cC.max
      (cC.sub ((cI.sub cC).norm.div_const ρ))
    have hbump_sph : ∀ v : Fin (n + r) → ℝ, ‖v‖ = 1 → bump v = 0 := fun v hv => by
      have hge : ρ ≤ ‖v - u₂.1‖ := by
        have := norm_sub_norm_le v u₂.1; rw [hv] at this; linarith
      exact e5_ (by have := (one_le_div hρ_pos).mpr hge; linarith)
    classical
    let q : (LI n (r + 1)).Carrier → ℝ := fun z => match z with
      | Sum.inl _ => 0
      | Sum.inr ⟨_, α, u⟩ => if α = α₂ then bump u.1 else 0
    have hq_c : Continuous q := continuous_def.mpr fun U hU =>
      ⟨hU.preimage cC, fun g α => by
        by_cases hα : α = α₂
        · refine hU.preimage ((hbump_c.comp cV).congr fun u => ?_)
          change bump u.1 = q (Lp (LI n r) (n + r) g α u)
          by_cases hu : ‖u.1‖ < 1
          · have hs : Lp (LI n r) (n + r) g α u = Sum.inr (g, α, ⟨u.1, hu⟩) := dif_pos hu
            rw [hs]; change bump u.1 = if α = α₂ then bump u.1 else 0; rw [if_pos hα]
          · have hu1 : ‖u.1‖ = 1 := le_antisymm
              (by simpa [mC, dZ] using u.2) (not_lt.mp hu)
            have hs : Lp (LI n r) (n + r) g α u = Sum.inl (g • α ⟨u.1,
              by simpa [mS, dZ] using hu1⟩) := dif_neg hu
            rw [hs]; exact hbump_sph u.1 hu1
        · refine hU.preimage ((cC : Continuous fun _ : L4 (n + r) => (0 : ℝ)).congr fun u => ?_)
          change (0 : ℝ) = q (Lp (LI n r) (n + r) g α u)
          by_cases hu : ‖u.1‖ < 1
          · have hs : Lp (LI n r) (n + r) g α u = Sum.inr (g, α, ⟨u.1, hu⟩) := dif_pos hu
            rw [hs]; change (0 : ℝ) = if α = α₂ then bump u.1 else 0; rw [if_neg hα]
          · have hu1 : ‖u.1‖ = 1 := le_antisymm
              (by simpa [mC, dZ] using u.2) (not_lt.mp hu)
            have hs : Lp (LI n r) (n + r) g α u = Sum.inl (g • α ⟨u.1,
              by simpa [mS, dZ] using hu1⟩) := dif_neg hu
            rw [hs]⟩
    obtain ⟨Q, hQ, hQw⟩ := Jb (r + 1) hq_c
      (fun z => by
        rcases z with _ | ⟨_, α, u⟩
        · exact ⟨le_rfl, e0_⟩
        · dsimp only [q]; split_ifs
          · exact ⟨e3_ _ _, max_le e0_ (sub_le_self 1 (g1_ (nN _) hρ_pos.le))⟩
          · exact ⟨le_rfl, e0_⟩)
      (fun g z => by rcases z with _ | ⟨_, _, _⟩ <;> rfl)
    refine ⟨Q, hQ, ?_, ?_⟩
    · obtain ⟨w, hw⟩ := (MD n (r + 1) y).mpr (by
        rcases y with _ | ⟨k, _⟩; exact trivial; change k < r + 1; omega)
      rw [← hw, hQw w]
      rcases w with w' | ⟨g₁, α₁, u₁⟩
      · rfl
      · change (if α₁ = α₂ then bump u₁.1 else 0) = 0
        split_ifs with hα
        · subst hα
          have hρu : ρ ≤ ‖u₁.1 - u₂.1‖ := by
            have hy_eq : y = Sum.inr ⟨r, g₁, α₁, u₁⟩ := hw.symm
            subst hy_eq; dsimp only [ρ]; simp [e2_]
          exact e5_ (by have := (one_le_div hρ_pos).mpr hρu; linarith)
        · rfl
    · exact (hQw (Sum.inr (g₂, α₂, u₂))).trans (by simp [q, bump])
  rcases y₁ with w₁ | ⟨r₁, g₁, α₁, u₁⟩
  · rcases y₂ with w₂ | ⟨r₂, g₂, α₂, u₂⟩
    ·
      let dOrb : M8 n → ℝ := fun w => ⨅ g : BS n, dist w (g • w₁)
      have hbdd : ∀ w, BddBelow (range fun g : BS n => dist w (g • w₁)) :=
        fun _ => ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
      have hd_pos : 0 < dOrb w₂ := by
        by_cases hex : ∃ g₀ : BS n, dist w₂ (g₀ • w₁) < (1 / 2 : ℝ)
        · rcases hex with ⟨g₀, hg₀⟩
          have hne0 : 0 < dist w₂ (g₀ • w₁) := dist_pos.mpr fun he => horb g₀ (congrArg Sum.inl he.symm)
          refine lt_of_lt_of_le (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hne0)
            (le_ciInf fun g => ?_)
          by_cases hgg : g = g₀
          · subst hgg; exact e2_ _ _
          · have h1 : dist (g • w₁) (g₀ • w₁) = 1 := by
              have hne' : g * g₀⁻¹ ≠ 1 := fun h => hgg (eq_of_mul_inv_eq_one h)
              simpa [mul_smul] using QJ hne' (g₀ • w₁)
            have := dist_triangle_left (g • w₁) (g₀ • w₁) w₂
            exact (e1_ _ _).trans (by linarith)
        · push Not at hex
          exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_ciInf hex)
      have hd_lip : ∀ a b : M8 n, dOrb a ≤ dOrb b + dist a b := fun a b => by
        have h : ∀ g : BS n, dOrb a - dist a b ≤ dist b (g • w₁) := fun g => by
          have := ciInf_le (hbdd a) g; have := dist_triangle a b (g • w₁); linarith
        linarith [le_ciInf h]
      have hd_c : Continuous dOrb := Metric.continuous_iff.mpr fun a ε hε =>
        ⟨ε, hε, fun b hab => by
          rw [Real.dist_eq, abs_lt]
          have h1 := hd_lip b a; have h2 := hd_lip a b; rw [dist_comm] at h2
          exact ⟨by linarith, by linarith⟩⟩
      let q0 : M8 n → ℝ := fun w => min 1 (max 0 (dOrb w / dOrb w₂))
      have hq0_inv : ∀ (g : BS n) (w : M8 n), q0 (g • w) = q0 w := fun g w => by
        have : dOrb (g • w) = dOrb w := by
          dsimp only [dOrb]
          symm; refine Equiv.iInf_congr (Equiv.mulLeft g) fun h => ?_
          change dist (g • w) ((g * h) • w₁) = dist w (h • w₁)
          rw [mul_smul, Pz]
        simp only [q0, this]
      obtain ⟨Q, hQ, hQw⟩ := Jb (n := n) 0 (q := q0)
        (cC.min (cC.max (hd_c.div_const _)))
        (fun w => ⟨le_min e0_ (e3_ _ _), e1_ _ _⟩) hq0_inv
      refine ⟨Q, hQ, ?_⟩
      have hQ1 : Q (J3 n (Sum.inl w₁)) = 0 := (hQw w₁).trans <| by
        have h0 : dOrb w₁ = 0 := le_antisymm
          ((ciInf_le (hbdd w₁) 1).trans (by simp)) (le_ciInf fun _ => dist_nonneg)
        simp [q0, h0]
      have hQ2 : Q (J3 n (Sum.inl w₂)) = 1 := (hQw w₂).trans (by simp [q0, div_self hd_pos.ne'])
      rw [hQ1, hQ2]; exact zero_ne_one
    · obtain ⟨Q, hQ, h1, h2⟩ := hcell_sep r₂ g₂ α₂ u₂ (Sum.inl w₁) horb trivial
      exact ⟨Q, hQ, by rw [h1, h2]; exact zero_ne_one⟩
  · rcases y₂ with w₂ | ⟨r₂, g₂, α₂, u₂⟩
    · have horb' : ∀ g : BS n, g • (show LM n from Sum.inl w₂) ≠ Sum.inr ⟨r₁, g₁, α₁, u₁⟩ :=
        fun g hg => horb g⁻¹ (by rw [← hg, inv_smul_smul])
      obtain ⟨Q, hQ, h2, h1⟩ := hcell_sep r₁ g₁ α₁ u₁ (Sum.inl w₂) horb' trivial
      exact ⟨Q, hQ, by rw [h1, h2]; exact one_ne_zero⟩
    · rcases le_total r₁ r₂ with h12 | h21
      · obtain ⟨Q, hQ, h1, h2⟩ := hcell_sep r₂ g₂ α₂ u₂ (Sum.inr ⟨r₁, g₁, α₁, u₁⟩) horb h12
        exact ⟨Q, hQ, by rw [h1, h2]; exact zero_ne_one⟩
      · have horb' : ∀ g : BS n, g • (show LM n from Sum.inr ⟨r₂, g₂, α₂, u₂⟩) ≠
            Sum.inr ⟨r₁, g₁, α₁, u₁⟩ := fun g hg => horb g⁻¹ (by rw [← hg, inv_smul_smul])
        obtain ⟨Q, hQ, h2, h1⟩ := hcell_sep r₁ g₁ α₁ u₁ (Sum.inr ⟨r₂, g₂, α₂, u₂⟩) horb' h21
        exact ⟨Q, hQ, by rw [h1, h2]; exact one_ne_zero⟩
instance L0e (n : ℕ) : T2Space (LM n) := by
  refine T2Space.mk fun y₁ y₂ hne => ?_
  have hp := Lh n
  by_cases hpe : J3 n y₁ = J3 n y₂
  · obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hpe.symm
    have hg1 : g ≠ 1 := fun h => hne (by simp [h])
    obtain ⟨U, hU, hfree⟩ := hp.disjoint y₁
    obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.mp hU
    refine ⟨V, (g • ·) '' V, hVo, ?_,
      hyV, ⟨y₁, hyV, rfl⟩, Set.disjoint_left.mpr fun z hz1 hz2 =>
        hg1 (hfree g ⟨z, image_mono hVU hz2, hVU hz1⟩)⟩
    have : (g • ·) '' V = (g⁻¹ • ·) ⁻¹' V := Set.ext fun z =>
      ⟨fun ⟨w, hw, he⟩ => by change g⁻¹ • z ∈ V; rw [← he, inv_smul_smul]; exact hw,
       fun hz => ⟨g⁻¹ • z, hz, smul_inv_smul g z⟩⟩
    rw [this]; exact hVo.preimage (continuous_const_smul g⁻¹)
  · obtain ⟨U, V, hUo, hVo, h1, h2, hd⟩ := t2_separation hpe
    exact ⟨J3 n ⁻¹' U, J3 n ⁻¹' V, hUo.preimage hp.continuous,
      hVo.preimage hp.continuous, h1, h2, hd.preimage (J3 n)⟩
inductive My (n : ℕ) : ℕ → Type
  | base : My n 0
  | lvl {d : ℕ} (hd : 1 ≤ d ∧ d ≤ n - 1) (c : Qz n d) : My n d
  | high (r : ℕ) (α : MZ (LI n r) (n + r)) : My n (n + r)
theorem Pw {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n - 1) : Finite (My n m) := by
  by_cases h0 : m = 0
  · subst h0
    refine Finite.of_injective (fun _ : My n 0 => ()) fun a b _ => ?_
    have hu : ∀ z : My n 0, z = .base := fun z => by
      refine (show ∀ (k : ℕ) (z : My n k) (hk : k = 0), hk ▸ z = My.base from ?_) 0 z rfl
      intro k z hk; cases z with
      | base => rfl
      | lvl hd _ => exact absurd hk (Nat.ne_of_gt hd.1)
      | high r _ => omega
    exact (hu a).trans (hu b).symm
  · have hd : 1 ≤ m ∧ m ≤ n - 1 := ⟨by omega, hm⟩
    haveI : Finite (Qz n m) := Pv n m
    exact Finite.of_surjective (My.lvl hd) fun j => by
      cases j with
      | base => exact absurd rfl h0
      | lvl _ c => exact ⟨c, rfl⟩
      | high r _ => omega
def Lr {n : ℕ} (hn : 2 ≤ n) : ∀ m, My n m → L4 m → LM n
  | _, .base, _ => Lj n 0 (ZE n)
  | _, .lvl _ c, u => Lj n 0 (ML hn c u)
  | _, .high r α, u => Zn n r 1 α u
theorem Zo {n : ℕ} (hn : 2 ≤ n) :
    ∀ m (j : My n m), Continuous (Lr hn m j)
  | _, .base => cC
  | _, .lvl _ c => (Qn n 0).comp (Jv hn c)
  | _, .high r α => Jk n r 1 α
theorem Md (n r : ℕ) (g : BS n) (α : MZ (LI n r) (n + r))
    (u : L4 (n + r)) : g • Zn n r 1 α u = Zn n r g α u :=
  (ZC n (r + 1) g (Lp (LI n r) (n + r) 1 α u)).symm.trans
    (congrArg (Lj n (r + 1)) ((PS (LI n r) (n + r) g 1 α u).trans
      (by rw [mul_one])))
theorem Q2 (n r : ℕ) (g : BS n) (α : MZ (LI n r) (n + r))
    {u : L4 (n + r)} (hu : ‖u.1‖ < 1) :
    Zn n r g α u = Sum.inr ⟨r, g, α, ⟨u.1, hu⟩⟩ := by
  change Lj n (r + 1) (Lp (LI n r) (n + r) g α u) = _
  have : Lp (LI n r) (n + r) g α u = Sum.inr (g, α, ⟨u.1, hu⟩) := by
    unfold Lp; exact dif_pos hu
  rw [this]; rfl
def Zv {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (j : My n m) (u : L4 m) : QA n :=
  J3 n (Lr hn m j u)
theorem J4 {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (j : My n m) :
    Continuous (Zv hn m j) :=
  (Lh n).continuous.comp (Zo hn m j)
theorem MK {n : ℕ} (hn : 2 ≤ n) {m₁ m₂ : ℕ} {g₁ g₂ : BS n}
    {j₁ : My n m₁} {j₂ : My n m₂} {u₁ : L4 m₁} {u₂ : L4 m₂}
    (hu₁ : ‖u₁.1‖ < 1) (hu₂ : ‖u₂.1‖ < 1)
    (heq : g₁ • Lr hn m₁ j₁ u₁ = g₂ • Lr hn m₂ j₂ u₂) :
    m₁ = m₂ ∧ g₁ = g₂ ∧ HEq j₁ j₂ ∧ HEq u₁ u₂ := by
  have hbase_supp : ∀ g : BS n, L9 (g • ZE n).1 = ∅ := fun g => by
    ext i; simp only [L9, fF, fM, true_and,
      Finset.notMem_empty, iff_false]
    change ¬ LL (Sum.inl (g.1 i * 1)) = true; simp [LL]
  cases j₁ with
  | base =>
    cases j₂ with
    | base =>
      have hg : g₁ = g₂ := by
        by_contra hne
        have := QJ (show g₁ * g₂⁻¹ ≠ 1 from fun h =>
          hne (eq_of_mul_inv_eq_one h)) (g₂ • ZE n)
        rw [mul_smul, inv_smul_smul, Sum.inl.inj heq, dist_self] at this; norm_num at this
      exact ⟨rfl, hg, HEq.rfl, heq_of_eq (sE (funext fun i => Fin.elim0 i))⟩
    | lvl _ c₂ =>
      obtain ⟨hs, _⟩ := Q1 hn g₂ c₂ hu₂
      have hc := c₂.2.1; rw [← hs, ← Sum.inl.inj heq, hbase_supp] at hc; simp at hc
    | high r₂ α₂ =>
      dsimp only [Lr] at heq
      rw [Md, Q2 _ _ _ _ hu₂] at heq; cases heq
  | lvl hd₁ c₁ =>
    cases j₂ with
    | base =>
      obtain ⟨hs, _⟩ := Q1 hn g₁ c₁ hu₁
      have hc := c₁.2.1; rw [← hs, Sum.inl.inj heq, hbase_supp] at hc; simp at hc
    | lvl hd₂ c₂ =>
      obtain ⟨hm, hg, hc, hu⟩ := Pd hn hu₁ hu₂ (Sum.inl.inj heq)
      subst hm; cases eq_of_heq hc; exact ⟨rfl, hg, HEq.rfl, hu⟩
    | high r₂ α₂ =>
      dsimp only [Lr] at heq
      rw [Md, Q2 _ _ _ _ hu₂] at heq; cases heq
  | high r₁ α₁ =>
    dsimp only [Lr] at heq
    rw [Md, Q2 _ _ _ _ hu₁] at heq
    cases j₂ with
    | base => cases heq
    | lvl _ _ => cases heq
    | high r₂ α₂ =>
      dsimp only [Lr] at heq
      rw [Md, Q2 _ _ _ _ hu₂] at heq
      rcases Sigma.mk.inj (Sum.inr.inj heq) with ⟨rfl, hh⟩
      rcases Prod.mk.inj (eq_of_heq hh) with ⟨rfl, hh2⟩
      rcases Prod.mk.inj hh2 with ⟨rfl, hh3⟩
      exact ⟨rfl, rfl, HEq.rfl, heq_of_eq (sE (congrArg (fun a : ZV (n + r₁) => a.1) hh3))⟩
theorem QV {n : ℕ} (hn : 2 ≤ n) (y : LM n) :
    ∃ (m : ℕ) (g : BS n) (j : My n m) (u : L4 m),
      ‖u.1‖ < 1 ∧ g • Lr hn m j u = y := by
  rcases y with x | ⟨r, g, α, u⟩
  · rcases Zl hn x with ⟨g, rfl⟩ | ⟨d, hd, g, c, u, hu, rfl⟩
    · exact ⟨0, g, .base, ⟨0, by simp⟩, by norm_num, rfl⟩
    · exact ⟨d, g, .lvl hd c, u, hu, rfl⟩
  · refine ⟨n + r, g, .high r α,
      ⟨u.1, by simpa [mC, dZ] using u.2.le⟩, u.2, ?_⟩
    dsimp only [Lr]; rw [Md, Q2 _ _ _ _ u.2]
theorem Qy {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (j : My n m)
    (u : L5 m) :
    ∃ (m' : ℕ) (_ : m' < m) (g : BS n) (j' : My n m') (u' : L4 m'),
      ‖u'.1‖ < 1 ∧ g • Lr hn m' j' u' = Lr hn m j (L6 m u) := by
  obtain ⟨m', g, j', u', hu', heq⟩ := QV hn (Lr hn m j (L6 m u))
  refine ⟨m', ?_, g, j', u', hu', heq⟩
  cases j with
  | base => exact (MY.false u).elim
  | lvl hd c =>
    have hcard := P9 hn 1 c u; rw [one_smul] at hcard
    cases j' with
    | base => exact hd.1
    | lvl _ c' =>
      obtain ⟨hs', _⟩ := Q1 hn g c' hu'
      have := c'.2.1; rw [← hs', Sum.inl.inj heq] at this; omega
    | high r' α' =>
      dsimp only [Lr] at heq
      rw [Md, Q2 _ _ _ _ hu'] at heq; cases heq
  | high r α =>
    have hmem : Lr hn (n + r) (.high r α) (L6 (n + r) u) ∈
        range (Lj n r) := by
      dsimp only [Lr, Zn]; rw [J6]; exact mR _
    rw [← heq] at hmem
    cases j' with
    | base => omega
    | lvl hd' _ => omega
    | high r' α' =>
      dsimp only [Lr] at hmem
      rw [Md, Q2 _ _ _ _ hu'] at hmem
      have : r' < r := (MD n r _).mp hmem; omega
theorem ZJ {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (j : My n m) :
    ∀ u₁ u₂ : L4 m, ‖u₁.1‖ < 1 → ‖u₂.1‖ < 1 →
      Zv hn m j u₁ = Zv hn m j u₂ → u₁ = u₂ := by
  intro u₁ u₂ h1 h2 heq
  obtain ⟨g, hg⟩ := (Lh n).apply_eq_iff_mem_orbit.mp heq
  have : (1 : BS n) • Lr hn m j u₁ = g • Lr hn m j u₂ := by
    rw [one_smul]; exact hg.symm
  exact eq_of_heq (MK hn h1 h2 this).2.2.2
theorem JE {n : ℕ} (hn : 2 ≤ n) (A : Set (QA n))
    (hcell : ∀ m (j : My n m), IsClosed (A ∩ range (Zv hn m j))) : IsClosed A := by
  rw [← (Lh n).isClosed_preimage]
  have hpre : ∀ (m : ℕ) (g : BS n) (j : My n m),
      IsClosed (J3 n ⁻¹' A ∩ range (fun u => g • Lr hn m j u)) := fun m g j => by
    have hmap : Continuous (fun u : L4 m => g • Lr hn m j u) :=
      (continuous_const_smul g).comp (Zo hn m j)
    have hK : IsClosed ((Zv hn m j) ⁻¹' A) := by
      convert (hcell m j).preimage (J4 hn m j) using 1
      ext u; simp [mR u]
    have himg : J3 n ⁻¹' A ∩ range (fun u => g • Lr hn m j u) =
        (fun u => g • Lr hn m j u) '' (Zv hn m j ⁻¹' A) := by
      ext y; constructor
      · rintro ⟨hyA, u, rfl⟩
        exact ⟨u, by simpa [Zv, (Lh n).map_smul] using hyA, rfl⟩
      · rintro ⟨u, huA, rfl⟩
        exact ⟨by simpa [Zv, (Lh n).map_smul] using huA, u, rfl⟩
    rw [himg]; exact (hK.isCompact.image hmap).isClosed
  refine QI hn _ (fun d hd g c => hpre d g (.lvl hd c)) (fun r g α => ?_)
  have : range (Zn n r g α) = range (fun u => g • Lr hn (n + r) (.high r α) u) :=
    congrArg range (funext fun u => (Md n r g α u).symm)
  rw [this]; exact hpre (n + r) g (.high r α)
theorem Zc {n : ℕ} (hn : 2 ≤ n) :
    ∀ (r : ℕ) {K : Set (LI n r).Carrier}, IsCompact K →
      ∃ J : ∀ k, Finset (BS n × My n k),
        ∀ y ∈ Lj n r '' K, ∃ k < n + r, ∃ q ∈ J k,
          ∃ u : L4 k, ‖u.1‖ < 1 ∧ q.1 • Lr hn k q.2 u = y := by
  intro r
  induction r with
  | zero =>
    intro K hK
    have hloc : ∀ x : M8 n, ∃ (δ : ℝ)
        (cubes : Finset ((Fin n → F2) × (Fin n → Option (Fin 2)))),
        0 < δ ∧ ∀ y : M8 n, dist y x < δ →
          ∃ c ∈ cubes, y.1 ∈ range (L2 c.1 c.2) :=
      fun x => let ⟨δ, cs, hδ, hc⟩ := Qr x.1
        ⟨δ, cs, hδ, fun y hy => hc y.1 hy⟩
    choose δfn cfn hδp hcov using hloc
    have hK0 : IsCompact (show Set (M8 n) from K) := hK
    obtain ⟨F, hF⟩ := hK0.elim_finite_subcover
      (fun x : M8 n => Metric.ball x (δfn x))
      (fun _ => Metric.isOpen_ball)
      (fun (x : M8 n) _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hδp x)⟩)
    classical
    let allC := F.biUnion cfn
    have hcube_fin : ∀ (h : Fin n → F2) (α : Fin n → Option (Fin 2)),
        ({p : Σ k : ℕ, BS n × My n k | p.1 < n ∧
          ∃ u : L4 p.1, ‖u.1‖ < 1 ∧
            (p.2.1 • Lr hn p.1 p.2.2 u) ∈
              Sum.inl '' {x : M8 n | x.1 ∈ range (L2 h α)}}).Finite := by
      intro h α
      let verts : Finset (Fin n → F2) := fU.image fun ε : Fin n → Bool =>
        fun i : Fin n => match α i with
          | none => h i | some s => if ε i then h i * FreeGroup.of s else h i
      let gset : Finset (BS n) := (Finset.range (n + 1)).biUnion fun r =>
        verts.biUnion fun v =>
          if hgw : (fun i => v i * (LW hn r i)⁻¹) ∈ g9_ n then
            {⟨fun i => v i * (LW hn r i)⁻¹, hgw⟩}
          else ∅
      have hfin_k : ∀ k : Fin n, ({q : BS n × My n k.1 | q.1 ∈ gset}).Finite := fun k => by
        haveI : Finite (My n k.1) := Pw hn (by omega)
        exact (gset.finite_toSet.prod (finite_univ : (univ : Set (My n k.1)).Finite)).subset
          fun _ h => ⟨h, trivial⟩
      let big : Set (Σ k : ℕ, BS n × My n k) :=
        ⋃ k : Fin n, (fun q => (⟨k.1, q⟩ : Σ m, BS n × My n m)) '' {q | q.1 ∈ gset}
      refine (finite_iUnion fun k : Fin n => (hfin_k k).image
        (fun q => (⟨k.1, q⟩ : Σ m, BS n × My n m))).subset ?_
      rintro ⟨k, g, j⟩ ⟨hkn, u, hu, x, ⟨w, hwx⟩, hyx⟩
      refine mem_iUnion.mpr ⟨⟨k, hkn⟩, (g, j), ?_, rfl⟩
      change g ∈ gset
      cases j with
      | base =>
        have hxg : g • ZE n = x := Sum.inl.inj hyx.symm
        have hv : g.1 ∈ verts := Finset.mem_image.mpr
          ⟨fun i => match α i with | none => false | some _ => if (w i).1 = 1 then true else false,
            fM _, funext fun i => by
              have hwi := congrFun hwx i; rw [← hxg] at hwi
              change L2 h α w i = Sum.inl (g.1 i * 1) at hwi; rw [mul_one] at hwi
              dsimp only [L2] at hwi
              cases ha : α i with
              | none => rw [ha] at hwi; exact Sum.inl.inj hwi
              | some s =>
                rw [ha] at hwi; dsimp only [L7] at hwi
                simp only [ha]
                by_cases a0 : (w i).1 = 0
                · rw [dif_pos a0] at hwi
                  simp only [a0, show (0 : ℝ) ≠ 1 by norm_num, ite_false, Bool.false_eq_true]
                  exact Sum.inl.inj hwi
                · by_cases a1 : (w i).1 = 1
                  · rw [dif_neg a0, dif_pos a1] at hwi; simp only [a1, ite_true]
                    exact Sum.inl.inj hwi
                  · rw [dif_neg a0, dif_neg a1] at hwi; cases hwi⟩
        refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n),
          Finset.mem_biUnion.mpr ⟨g.1, hv, ?_⟩⟩
        have hb0 : ∀ i, LW hn 0 i = 1 := fun i => by
          by_cases hi : i = ⟨0, by omega⟩
          · rw [hi]; simp [LW]
          · simp [LW, hi]
        have hge : (fun i => g.1 i * (LW hn 0 i)⁻¹) = g.1 := by simp [hb0]
        rw [dif_pos (hge.symm ▸ g.2)]; exact Finset.mem_singleton.mpr (sE hge.symm)
      | high r _ => exact absurd hkn (Nat.not_lt.mpr (Nat.le_add_right n r))
      | lvl _ c =>
        have hxg : g • ML hn c u = x := Sum.inl.inj hyx.symm
        obtain ⟨_, hcoord⟩ := Q1 hn g c hu
        let v : Fin n → F2 := fun i => g.1 i * LW hn c.1.2 i
        have hv : v ∈ verts := Finset.mem_image.mpr
          ⟨fun i => match α i with | none => false | some _ => if (w i).1 = 1 then true else false,
            fM _, funext fun i => by
              have hwi := congrFun hwx i; have hci := hcoord i; rw [hxg] at hci
              dsimp only [L2] at hwi
              cases ha : α i with
              | none =>
                rw [ha] at hwi; cases hc : c.1.1 i with
                | none => rw [hc] at hci; exact Sum.inl.inj (hwi.trans hci)
                | some _ => rw [hc] at hci; rcases hci with ⟨_, e⟩; rw [← hwi] at e; cases e
              | some s =>
                rw [ha] at hwi; simp only [ha]; dsimp only [L7] at hwi
                by_cases a0 : (w i).1 = 0
                · rw [dif_pos a0] at hwi
                  simp only [a0, show (0 : ℝ) ≠ 1 by norm_num, ite_false, Bool.false_eq_true]
                  cases hc : c.1.1 i with
                  | none => rw [hc] at hci; exact Sum.inl.inj (hwi.trans hci)
                  | some _ => rw [hc] at hci; rcases hci with ⟨_, e⟩; rw [← hwi] at e; cases e
                · by_cases a1 : (w i).1 = 1
                  · rw [dif_neg a0, dif_pos a1] at hwi; simp only [a1, ite_true]
                    cases hc : c.1.1 i with
                    | none => rw [hc] at hci; exact Sum.inl.inj (hwi.trans hci)
                    | some _ => rw [hc] at hci; rcases hci with ⟨_, e⟩; rw [← hwi] at e; cases e
                  · rw [dif_neg a0, dif_neg a1] at hwi; simp only [a1, ite_false, Bool.false_eq_true]
                    cases hc : c.1.1 i with
                    | none => rw [hc] at hci; rw [← hwi] at hci; cases hci
                    | some _ =>
                      rw [hc] at hci; rcases hci with ⟨_, e⟩
                      exact (Prod.mk.inj (Sum.inr.inj (hwi.trans e))).1⟩
        have hge : (fun i => v i * (LW hn c.1.2 i)⁻¹) = g.1 :=
          funext fun i => g6_ _ _
        refine Finset.mem_biUnion.mpr ⟨c.1.2, Finset.mem_range.mpr (by have := c.2.2.2; omega),
          Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩⟩
        rw [dif_pos (hge.symm ▸ g.2)]; exact Finset.mem_singleton.mpr (sE hge.symm)
    let hitAll := ⋃ c ∈ allC,
      {p : Σ k : ℕ, BS n × My n k | p.1 < n ∧
        ∃ u : L4 p.1, ‖u.1‖ < 1 ∧
          (p.2.1 • Lr hn p.1 p.2.2 u) ∈
            Sum.inl '' {x : M8 n | x.1 ∈ range (L2 c.1 c.2)}}
    have hfin : hitAll.Finite := allC.finite_toSet.biUnion fun c _ => hcube_fin c.1 c.2
    have hJk : ∀ k, ({q : BS n × My n k | (⟨k, q⟩ : Σ m, BS n × My n m) ∈ hitAll}).Finite :=
      fun k => hfin.preimage fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2
    refine ⟨fun k => (hJk k).toFinset, ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    obtain ⟨x₀, hx₀F, hdx⟩ := d1_.mp (hF hxK)
    obtain ⟨c, hc, hxr⟩ := hcov x₀ x hdx
    obtain ⟨k, g, j, u, hu, heq⟩ := QV hn (Sum.inl x)
    have hkn : k < n := by
      cases j with
      | base => omega
      | lvl hd _ => omega
      | high r α =>
        dsimp only [Lr] at heq
        rw [Md, Q2 _ _ _ _ hu] at heq; cases heq
    exact ⟨k, hkn, (g, j), (hJk k).mem_toFinset.mpr (d1_.mpr
        ⟨c, Finset.mem_biUnion.mpr ⟨x₀, hx₀F, hc⟩, hkn, u, hu, x, hxr, heq.symm⟩),
      u, hu, heq⟩
  | succ r ih =>
    intro K hK; classical
    let topHit : Set (BS n × MZ (LI n r) (n + r)) :=
      {p | ∃ u : ZV (n + r), (Sum.inr (p.1, p.2, u) : (LI n (r + 1)).Carrier) ∈ K}
    have htop_fin : topHit.Finite := by
      let pk : topHit → (LI n (r + 1)).Carrier := fun p => Sum.inr (p.1.1, p.1.2, p.2.choose)
      have hpk_inj : Function.Injective pk := fun a b h => sE <| by
        rcases Prod.mk.inj (Sum.inr.inj h) with ⟨h1, h2⟩
        exact Prod.ext h1 (Prod.mk.inj h2).1
      have hcl : ∀ T : Set topHit, IsClosed (pk '' T) := fun T => by
        rw [← a3_]
        have h0u : IsOpen (Sum.inl ⁻¹' (pk '' T)ᶜ) := by
          convert isOpen_univ (X := (LI n r).Carrier)
          exact eq_univ_of_forall fun w ⟨_, _, h⟩ => by cases h
        refine ⟨h0u, fun g α => ?_⟩
        have hnot_ge : ∀ (u : L4 (n + r)), ¬ ‖u.1‖ < 1 →
            Lp (LI n r) (n + r) g α u ∉ pk '' T := fun u hu ⟨_, _, h⟩ => by
          have hu1 : ‖u.1‖ = 1 := le_antisymm
            (by simpa [mC, dZ] using u.2) (not_lt.mp hu)
          have hs : Lp (LI n r) (n + r) g α u = Sum.inl (g • α ⟨u.1,
            by simpa [mS, dZ] using hu1⟩) := dif_neg hu
          rw [hs] at h; cases h
        by_cases hp : (g, α) ∈ topHit
        · by_cases hT : (⟨(g, α), hp⟩ : topHit) ∈ T
          · let u₀ : L4 (n + r) :=
              ⟨hp.choose.1, by simpa [mC, dZ] using hp.choose.2.le⟩
            convert (isClosed_singleton (x := u₀)).isOpen_compl using 1
            ext u; change Lp (LI n r) (n + r) g α u ∉ pk '' T ↔ u ≠ u₀
            refine not_congr ?_
            by_cases hu : ‖u.1‖ < 1
            · have hs : Lp (LI n r) (n + r) g α u = Sum.inr (g, α, ⟨u.1, hu⟩) := dif_pos hu
              rw [hs]; constructor
              · rintro ⟨q, _, hqe⟩
                rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨h1, h2⟩
                rcases Prod.mk.inj h2 with ⟨h3, h4⟩
                have hqp : q = ⟨(g, α), hp⟩ := sE (Prod.ext h1 h3)
                subst hqp
                exact sE (congrArg (fun a : ZV (n + r) => a.1) h4.symm)
              · rintro rfl; exact ⟨⟨(g, α), hp⟩, hT, rfl⟩
            · exact ⟨fun h => (hnot_ge u hu h).elim, fun h => by subst h; exact (hu hp.choose.2).elim⟩
          · convert isOpen_univ; refine eq_univ_of_forall fun u hm => ?_
            by_cases hu : ‖u.1‖ < 1
            · rcases hm with ⟨q, hqT, hqe⟩
              have hs : Lp (LI n r) (n + r) g α u = Sum.inr (g, α, ⟨u.1, hu⟩) := dif_pos hu
              rw [hs] at hqe
              rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨h1, h2⟩
              have hqp : q = ⟨(g, α), hp⟩ := sE (Prod.ext h1 (Prod.mk.inj h2).1)
              exact hT (hqp ▸ hqT)
            · exact hnot_ge u hu hm
        · convert isOpen_univ; refine eq_univ_of_forall fun u hm => ?_
          by_cases hu : ‖u.1‖ < 1
          · rcases hm with ⟨q, _, hqe⟩
            have hs : Lp (LI n r) (n + r) g α u = Sum.inr (g, α, ⟨u.1, hu⟩) := dif_pos hu
            rw [hs] at hqe
            rcases Prod.mk.inj (Sum.inr.inj hqe) with ⟨h1, h2⟩
            have : (g, α) = q.1 := (Prod.ext h1 (Prod.mk.inj h2).1).symm
            exact hp (this ▸ q.2)
          · exact hnot_ge u hu hm
      have hcomp : IsCompact (range pk) :=
        hK.of_isClosed_subset (by rw [← image_univ]; exact hcl univ)
          (by rintro _ ⟨p, rfl⟩; exact p.2.choose_spec)
      obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun p : topHit => (pk '' ({p}ᶜ))ᶜ)
        (fun p => (hcl ({p}ᶜ)).isOpen_compl)
        (by rintro _ ⟨p, rfl⟩; exact mem_iUnion.mpr ⟨p, fun ⟨q, hq, he⟩ => hq (hpk_inj he)⟩)
      exact Set.finite_univ_iff.mp (F.finite_toSet.subset fun p _ => by
        obtain ⟨q, hqF, hnot⟩ := d1_.mp (hF (mR p))
        have hpq : p = q := by
          by_contra hne
          have hmem : pk p ∈ pk '' ({q} : Set topHit)ᶜ := mem_image_of_mem pk hne
          exact hnot hmem
        exact hpq ▸ hqF)
    let openHalf : Set (LI n (r + 1)).Carrier :=
      {z | match z with | Sum.inl _ => False | Sum.inr ⟨_, _, u⟩ => ‖u.1‖ < (1 / 2 : ℝ)}
    have hhalf_o : IsOpen openHalf := ⟨isOpen_empty, fun g α => by
      convert isOpen_lt cV.norm cC using 1
      ext u; change Lp (LI n r) (n + r) g α u ∈ openHalf ↔ ‖u.1‖ < 1 / 2
      by_cases hu : ‖u.1‖ < 1
      · have hs : Lp (LI n r) (n + r) g α u = Sum.inr (g, α, ⟨u.1, hu⟩) := dif_pos hu
        rw [hs]; rfl
      · have hu1 : ‖u.1‖ = 1 := le_antisymm
          (by simpa [mC, dZ] using u.2) (not_lt.mp hu)
        have hs : Lp (LI n r) (n + r) g α u = Sum.inl (g • α ⟨u.1,
          by simpa [mS, dZ] using hu1⟩) := dif_neg hu
        rw [hs]; exact iff_of_false id (by linarith)⟩
    let K' : Set (LI n (r + 1)).Carrier := K \ openHalf
    have hK'c : IsCompact K' := hK.diff hhalf_o
    let notHalf : Set (LI n (r + 1)).Carrier := openHalfᶜ
    let proj : notHalf → (LI n r).Carrier := fun z => match hz : z.1 with
      | Sum.inl w => w
      | Sum.inr ⟨g, α, u⟩ => g • α (LF u.1 fun h0 => z.2 (by
          have : z.1 ∈ openHalf := by rw [hz]; change ‖u.1‖ < 1 / 2; rw [h0, norm_zero]; norm_num
          exact this))
    have hproj_c : Continuous proj := continuous_def.mpr fun W hW => by
      obtain ⟨hcol, _, _⟩ := ZT (LI n r) (n + r) hW
      convert hcol.preimage (cV : Continuous (Subtype.val : notHalf → _)) using 1
      ext ⟨z, hz⟩; rcases z with w | ⟨g, α, u⟩
      · rfl
      · have hne : u.1 ≠ 0 := fun h0 => hz (by change ‖u.1‖ < 1 / 2; rw [h0, norm_zero]; norm_num)
        exact ⟨fun h => ⟨hne, h⟩, fun ⟨_, h⟩ => h⟩
    have hsubK' : K' ⊆ notHalf := fun _ h => h.2
    let K0 : Set (LI n r).Carrier := proj '' (Subtype.val ⁻¹' K')
    have hK0c : IsCompact K0 :=
      (isClosed_compl_iff.mpr hhalf_o).isClosedEmbedding_subtypeVal.isCompact_preimage hK'c
        |>.image hproj_c
    obtain ⟨J0, hJ0⟩ := ih hK0c
    let toCell : BS n × MZ (LI n r) (n + r) → BS n × My n (n + r) :=
      fun p => (p.1, .high r p.2)
    let J : ∀ k, Finset (BS n × My n k) := fun k =>
      if hk : k = n + r then hk ▸ (htop_fin.toFinset.image toCell) else J0 k
    refine ⟨J, ?_⟩
    rintro _ ⟨z, hzK, rfl⟩
    rcases z with w | ⟨g, α, u⟩
    · have hw0 : w ∈ K0 := ⟨⟨Sum.inl w, fun h => h⟩, ⟨hzK, fun h => h⟩, rfl⟩
      obtain ⟨k, hkm, q, hq, u, hu, hrng⟩ := hJ0 _ ⟨w, hw0, rfl⟩
      exact ⟨k, by omega, q, by dsimp only [J]; rw [dif_neg (by omega)]; exact hq, u, hu, hrng⟩
    · have hp : (g, α) ∈ topHit := ⟨u, hzK⟩
      let u' : L4 (n + r) := ⟨u.1, by simpa [mC, dZ] using u.2.le⟩
      refine ⟨n + r, by omega, toCell (g, α),
        by dsimp only [J]; rw [dif_pos rfl]
           exact Finset.mem_image_of_mem _ (htop_fin.mem_toFinset.mpr hp), u', u.2, ?_⟩
      exact (Md n r g α u').trans (Q2 n r g α u.2)
theorem Z4 {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (j : My n m) :
    ∃ J : ∀ k, Finset (BS n × My n k),
      ∀ u : L5 m, Lr hn m j (L6 m u) ∈
        ⋃ (k < m) (q ∈ J k), range (fun v => q.1 • Lr hn k q.2 v) := by
  cases j with
  | base => exact ⟨fun _ => ∅, fun u => (MY.false u).elim⟩
  | lvl hd c =>
    obtain ⟨J0, hJ0⟩ := Zc hn 0
      (b7_ ((Jv hn c).comp (Q6 _)))
    refine ⟨J0, fun u => ?_⟩
    obtain ⟨k, _, q, hq, v, hv, he⟩ := hJ0 _ ⟨_, mR u, rfl⟩
    obtain ⟨m', hm', g', j', u', hu', heq⟩ := Qy hn _ (.lvl hd c) u
    have hkm : k = m' := (MK hn hv hu' (he.trans heq.symm)).1
    exact d1_.mpr ⟨k, hkm ▸ hm', d1_.mpr ⟨q, hq, v, he⟩⟩
  | high r α =>
    obtain ⟨J, hJ⟩ := Zc hn r (b7_ α.continuous)
    refine ⟨J, fun u => ?_⟩
    have hmem : Lr hn (n + r) (.high r α) (L6 (n + r) u) ∈
        Lj n r '' range α := by
      dsimp only [Lr, Zn]; rw [J6, one_smul]
      exact ⟨α u, mR u, rfl⟩
    obtain ⟨k, hkr, q, hq, v, _, he⟩ := hJ _ hmem
    exact d1_.mpr ⟨k, hkr, d1_.mpr ⟨q, hq, v, he⟩⟩
theorem JC {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (j : My n m) :
    ∃ I : ∀ k, Finset (My n k),
      ∀ u : L5 m, Zv hn m j (L6 m u) ∈
        ⋃ (k < m) (i ∈ I k), range (Zv hn k i) := by
  classical
  obtain ⟨J, hJ⟩ := Z4 hn m j
  refine ⟨fun k => (J k).image Prod.snd, fun u => ?_⟩
  have h := hJ u; simp only [mem_iUnion] at h ⊢
  rcases h with ⟨k, hkm, ⟨g, i⟩, hgi, v, hv⟩
  exact ⟨k, hkm, i, Finset.mem_image_of_mem Prod.snd hgi, v, by
    simp [Zv, ← hv, (Lh n).map_smul]⟩
def L09 {n : ℕ} (hn : 2 ≤ n) : CWComplex (univ : Set (QA n)) :=
  haveI : Nonempty (QA n) := ⟨J3 n (Lj n 0 (ZE n))⟩
  let mapX : ∀ m (j : My n m), PartialEquiv (Fin m → ℝ) (QA n) :=
    fun m j => MH (Zv hn m j) (ZJ hn m j)
  have hbdry_disj : ∀ m (j : My n m) (u : L5 m),
      Zv hn m j (L6 m u) ∉ (mapX m j).target := by
    rintro m j u ⟨v, hv, hxv⟩
    obtain ⟨m', hm', g, j', u', hu', heq⟩ := Qy hn m j u
    have hce : J3 n (Lr hn m j v) = J3 n (g • Lr hn m' j' u') := by
      rw [heq]; exact hxv
    obtain ⟨g', hg'⟩ := (Lh n).apply_eq_iff_mem_orbit.mp hce
    have h1 : (1 : BS n) • Lr hn m j v = (g' * g) • Lr hn m' j' u' := by
      rw [one_smul, mul_smul]; exact hg'.symm
    have := (MK hn hv hu' h1).1; omega
  { cell := My n
    map := mapX
    source_eq := fun _ _ => rfl
    continuousOn := fun m j =>
      ZD (Zv hn m j) (J4 hn m j) (ZJ hn m j)
    continuousOn_symm := fun m j =>
      J8 (Zv hn m j) (J4 hn m j)
        (ZJ hn m j) (hbdry_disj m j)
    pairwiseDisjoint' := fun p₁ _ p₂ _ hne => Set.disjoint_left.mpr fun x h1 h2 => by
      dsimp only [mapX] at h1 h2; rw [Qp] at h1 h2
      rcases h1 with ⟨u₁, hu₁, rfl⟩; rcases h2 with ⟨u₂, hu₂, he⟩
      obtain ⟨g, hg⟩ := (Lh n).apply_eq_iff_mem_orbit.mp he.symm
      have ha : (1 : BS n) • Lr hn p₁.1 p₁.2 u₁ = g • Lr hn p₂.1 p₂.2 u₂ := by
        rw [one_smul]; exact hg.symm
      obtain ⟨hm, _, hj, _⟩ := MK hn hu₁ hu₂ ha
      exact hne (Sigma.ext hm hj)
    mapsTo' := fun m j => by
      obtain ⟨I, hI⟩ := JC hn m j
      refine ⟨I, fun v hv => ?_⟩
      have heq : mapX m j v = Zv hn m j (L6 m ⟨v, hv⟩) :=
        QD _ _ (L6 m ⟨v, hv⟩)
      have hm := hI ⟨v, hv⟩; simp only [mem_iUnion] at hm ⊢
      rcases hm with ⟨k, hkm, i, hi, he⟩
      exact ⟨k, hkm, i, hi, by rw [heq, Qj]; exact he⟩
    closed' := fun A _ hcl => JE hn A fun m j => by
      simpa [mapX, Qj] using hcl m j
    union' := eq_univ_of_forall fun x => by
      obtain ⟨y, rfl⟩ := (Lh n).surjective x
      obtain ⟨m, g, j, u, _, rfl⟩ := QV hn y
      refine d1_.mpr ⟨m, j, ?_⟩
      rw [Qj]
      exact ⟨u, by simp [Zv, (Lh n).map_smul]⟩ }
theorem Ma {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    (f : L5 d → LM n) (hf : Continuous f) :
    ∃ g : L4 d → LM n, Continuous g ∧ ∀ u, g (L6 d u) = f u := by
  have hK : IsCompact (range (J3 n ∘ f)) :=
    b7_ ((Lh n).continuous.comp hf)
  have hex_r : ∃ r : ℕ, range f ⊆ range (Lj n r) := by
    by_contra hno; push Not at hno
    have hstep : ∀ R : ℕ, ∃ (r : ℕ) (x : L5 d), R ≤ r ∧
        ∃ c, f x = Sum.inr ⟨r, c⟩ := fun R => by
      obtain ⟨_, ⟨x, rfl⟩, hnr⟩ := Set.not_subset.mp (hno R)
      rw [MD] at hnr
      rcases hfx : f x with _ | ⟨r, c⟩
      · rw [hfx] at hnr; exact (hnr trivial).elim
      · rw [hfx] at hnr; exact ⟨r, x, by omega, c, hfx⟩
    let rseq : ℕ → ℕ := fun k => Nat.rec (hstep 0).choose (fun _ pr => (hstep (pr + 1)).choose) k
    let xseq : ℕ → L5 d := fun k => match k with
      | 0 => (hstep 0).choose_spec.choose
      | k + 1 => (hstep (rseq k + 1)).choose_spec.choose
    have hr_spec : ∀ k, (∃ c, f (xseq k) = Sum.inr ⟨rseq k, c⟩) ∧
        (∀ j < k, rseq j < rseq k) := fun k => by
      refine ⟨?_, ?_⟩
      · cases k with
        | zero => exact (hstep 0).choose_spec.choose_spec.2
        | succ k => exact (hstep (rseq k + 1)).choose_spec.choose_spec.2
      · induction k with
        | zero => intro _ h; omega
        | succ k ih =>
          intro j hj
          have hle : rseq k + 1 ≤ rseq (k + 1) := (hstep (rseq k + 1)).choose_spec.choose_spec.1
          have hlt : rseq k < rseq (k + 1) := by omega
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact (ih j h).trans hlt
          · exact hlt
    have hall_cl : ∀ T : Set ℕ, IsClosed ((fun k => f (xseq k)) '' T) := fun T => by
      rw [Zx]; intro R
      have hfin : (Lj n R ⁻¹' ((fun k => f (xseq k)) '' T)).Finite := by
        have hTk : {k : ℕ | rseq k < R}.Finite := by
          refine (Set.finite_lt_nat R).subset fun k hk => ?_
          have hge : ∀ j, j ≤ rseq j := by
            intro j; induction j with
            | zero => omega
            | succ j ihj => have := (hr_spec (j + 1)).2 j (Nat.lt_succ_self j); omega
          exact lt_of_le_of_lt (hge k) hk
        refine (hTk.image fun k => f (xseq k)).preimage
          (Q9 n R).injOn |>.subset fun z ⟨k, _, hfk⟩ => ?_
        obtain ⟨c, hc⟩ := (hr_spec k).1
        have hmem : rseq k < R :=
          (MD n R (Sum.inr ⟨rseq k, c⟩)).mp ⟨z, hfk.symm.trans hc⟩
        exact ⟨k, hmem, hfk⟩
      haveI : T2Space (LI n R).Carrier :=
        (Qv n R).toIsEmbedding.t2Space
      exact hfin.isClosed
    obtain ⟨x₀, _, φ, hφ, hlim⟩ :=
      (b6_ (0 : Fin d → ℝ) 1).tendsto_subseq (fun k => (xseq k).2)
    have hflim : Tendsto (fun k => f (xseq (φ k))) atTop (𝓝 (f ⟨x₀, by
        exact (b6_ 0 1).isClosed.mem_of_tendsto hlim
          (k8_ fun k => (xseq (φ k)).2)⟩)) :=
      hf.continuousAt.tendsto.comp (tendsto_subtype_rng.mpr hlim)
    have hrinj : Function.Injective (fun k => f (xseq k)) := fun a b he => by
      rcases lt_trichotomy a b with h | rfl | h
      · obtain ⟨ca, ha⟩ := (hr_spec a).1; obtain ⟨cb, hb⟩ := (hr_spec b).1
        have := (Sigma.mk.inj (Sum.inr.inj (ha.symm.trans (he.trans hb)))).1
        linarith [(hr_spec b).2 a h]
      · rfl
      · obtain ⟨ca, ha⟩ := (hr_spec a).1; obtain ⟨cb, hb⟩ := (hr_spec b).1
        have := (Sigma.mk.inj (Sum.inr.inj (ha.symm.trans (he.trans hb)))).1
        linarith [(hr_spec a).2 b h]
    let y₀ := f ⟨x₀, (b6_ 0 1).isClosed.mem_of_tendsto hlim
      (k8_ fun k => (xseq (φ k)).2)⟩
    let Teven : Set ℕ := {k | ∃ j, k = φ (2 * j)}
    let Todd : Set ℕ := {k | ∃ j, k = φ (2 * j + 1)}
    have hev : y₀ ∈ (fun k => f (xseq k)) '' Teven :=
      (hall_cl Teven).mem_of_tendsto
        (hflim.comp (tendsto_atTop_mono (fun j : ℕ => show j ≤ 2 * j by omega) tendsto_id))
        (k8_ fun j => ⟨φ (2 * j), ⟨j, rfl⟩, rfl⟩)
    have hod : y₀ ∈ (fun k => f (xseq k)) '' Todd :=
      (hall_cl Todd).mem_of_tendsto
        (hflim.comp (tendsto_atTop_mono (fun j : ℕ => show j ≤ 2 * j + 1 by omega) tendsto_id))
        (k8_ fun j => ⟨φ (2 * j + 1), ⟨j, rfl⟩, rfl⟩)
    rcases hev with ⟨_, ⟨j₁, rfl⟩, h1⟩; rcases hod with ⟨_, ⟨j₂, rfl⟩, h2⟩
    have := hφ.injective (hrinj (h1.trans h2.symm)); omega
  obtain ⟨r, hr⟩ := hex_r
  let R := max r d
  have hR : ∀ x, f x ∈ range (Lj n R) := fun x => by
    obtain ⟨w, hw⟩ := hr (mR x)
    obtain ⟨ι, _, heq⟩ := Mg n (e3_ r d)
    exact ⟨ι w, (heq w).trans hw⟩
  choose fR hfR using hR
  have hfR_c : Continuous fR :=
    (Qv n R).isInducing.continuous_iff.mpr
      (hf.congr fun x => (hfR x).symm)
  obtain ⟨gR, hgR_c, hgR_b⟩ := JY hn R d (by omega) fR hfR_c
  exact ⟨Lj n R ∘ gR, (Qn n R).comp hgR_c,
    fun u => (congrArg (Lj n R) (hgR_b u)).trans (hfR u)⟩
theorem JG {n : ℕ} (hn : 2 ≤ n) :
    ContractibleSpace (LM n) := by
  let y₀ : LM n := Lj n 0 (ZE n)
  let yChar : ∀ m, BS n × My n m → L4 m → LM n :=
    fun m p u => p.1 • Lr hn m p.2 u
  have hyChar_c : ∀ m p, Continuous (yChar m p) :=
    fun m p => (continuous_const_smul p.1).comp (Zo hn m p.2)
  have hweakY : ∀ {Z : Type} [TopologicalSpace Z] (φ : LM n → Z),
      (∀ m p, Continuous (φ ∘ yChar m p)) → Continuous φ := fun φ hc => by
    rw [b8_]; intro K hK
    have hcl_one : ∀ m p, IsClosed (φ ⁻¹' K ∩ range (yChar m p)) := fun m p => by
      have himg : φ ⁻¹' K ∩ range (yChar m p) = yChar m p '' ((φ ∘ yChar m p) ⁻¹' K) := by
        ext y; constructor
        · rintro ⟨hy, u, rfl⟩; exact ⟨u, hy, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨hu, u, rfl⟩
      rw [himg]; exact ((hK.preimage (hc m p)).isCompact.image (hyChar_c m p)).isClosed
    refine QI hn _ (fun d hd g c => hcl_one d (g, .lvl hd c))
      (fun r g α => ?_)
    have : range (Zn n r g α) = range (yChar (n + r) (g, .high r α)) :=
      congrArg range (funext fun u => (Md n r g α u).symm)
    rw [this]; exact hcl_one (n + r) (g, .high r α)
  have hcell_idx : ∀ y : LM n, ∃ (m : ℕ) (p : BS n × My n m) (u : L4 m),
      ‖u.1‖ < 1 ∧ yChar m p u = y := fun y =>
    let ⟨m, g, j, u, hu, he⟩ := QV hn y; ⟨m, (g, j), u, hu, he⟩
  choose dm pm um hum hyum using hcell_idx
  let b0fn : BS n × My n 0 → L5 1 → LM n := fun p z =>
    if 0 ≤ z.1 0 then y₀ else yChar 0 p ⟨0, by simp⟩
  have hb0_c : ∀ p, Continuous (b0fn p) := fun p => by
    refine Mb
      (a1_ cC ((cA 0).comp cV))
      (a1_ ((cA 0).comp cV) cC)
      (fun z => le_total 0 (z.1 0))
      (cC.continuousOn.congr fun _ hz => if_pos hz)
      (cC.continuousOn.congr fun z (hz : z.1 0 ≤ 0) => if_neg fun h => ?_)
    have h0 : z.1 0 = 0 := le_antisymm hz h
    have h1 : ‖z.1‖ = 1 := by simpa [mS, dZ] using z.2
    have h0n : ‖z.1‖ = 0 := by rw [norm_eq_zero]; funext i; fin_cases i; exact h0
    linarith
  let mkBS : ∀ (m : ℕ),
      (∀ (k : ℕ), k < m + 1 → BS n × My n k → C(uI × L4 k, LM n)) →
      BS n × My n (m + 1) → L5 (m + 2) → LM n := fun m prev p z =>
    let q := (Mh (m + 1)).symm (L6 (m + 2) z)
    if q.1.1 = 0 then yChar (m + 1) p q.2
    else if q.1.1 = 1 then y₀
    else if hlt : dm (yChar (m + 1) p q.2) < m + 1 then
      prev (dm (yChar (m + 1) p q.2)) hlt (pm (yChar (m + 1) p q.2))
        (q.1, um (yChar (m + 1) p q.2))
    else y₀
  let stepE : ∀ (m : ℕ),
      (∀ (k : ℕ), k < m → BS n × My n k → C(uI × L4 k, LM n)) →
      BS n × My n m → C(uI × L4 m, LM n) := by
    intro m prev p
    rcases m with _ | m
    ·
      let g1 := (Ma hn 1 (b0fn p) (hb0_c p)).choose
      have hg1 := (Ma hn 1 (b0fn p) (hb0_c p)).choose_spec
      exact ⟨fun su => g1 ⟨fun _ => 2 * su.1.1 - 1, by
          rw [mC, dZ, mI e0_]
          intro _; rw [a0_, abs_le]; exact ⟨by linarith [su.1.2.1], by linarith [su.1.2.2]⟩⟩,
        hg1.1.comp ((cP fun _ : Fin 1 => (cC.mul
          (cV.comp cF)).sub cC).subtype_mk
          fun su : uI × L4 0 => by
            rw [mC, dZ, mI e0_]
            intro _; change |(2 : ℝ) * su.1.1 - 1| ≤ 1; rw [abs_le]
            exact ⟨by linarith [su.1.2.1], by linarith [su.1.2.2]⟩)⟩
    · let e := Mh (m + 1)
      let bS := mkBS m prev p
      classical
      exact if hbc : Continuous bS then
        let ext := (Ma hn (m + 2) bS hbc).choose
        ⟨ext ∘ e, (Ma hn (m + 2) bS hbc).choose_spec.1.comp e.continuous⟩
      else ⟨fun _ => y₀, cC⟩
  let E : ∀ (m : ℕ), BS n × My n m → C(uI × L4 m, LM n) :=
    fun m => Nat.lt_wfRel.wf.fix stepE m
  have hE_eq : ∀ m, E m = stepE m (fun k _ => E k) := fun m =>
    Nat.lt_wfRel.wf.fix_eq stepE m
  let H : uI × LM n → LM n := fun sy => E (dm sy.2) (pm sy.2) (sy.1, um sy.2)
  have hslice_c : ∀ y : LM n, Continuous (fun s : uI => H (s, y)) := fun y =>
    (E (dm y) (pm y)).continuous.comp (Continuous.prodMk_left (um y))
  have hE_spec : ∀ m (p : BS n × My n m),
      (∀ s u, H (s, yChar m p u) = E m p (s, u)) ∧
      (∀ u, E m p (0, u) = yChar m p u) ∧
      (∀ u, E m p (1, u) = y₀) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro p
      have hcell_match : ∀ k p' (u : L4 k), ‖u.1‖ < 1 →
          ∀ s, H (s, yChar k p' u) = E k p' (s, u) := fun k p' u hu s => by
        let y := yChar k p' u
        obtain ⟨hm', hg', hj', hu'⟩ := MK hn (hum y) hu (hyum y)
        dsimp only [H, y]
        revert hm' hg' hj' hu'
        generalize dm y = k₀, pm y = p₀, um y = u₀
        rintro rfl hg' hj' hu'
        have hp' : p₀ = p' := Prod.ext hg' (eq_of_heq hj')
        subst hp'; cases eq_of_heq hu'; rfl
      rcases m with _ | m
      · have h0u : ∀ u : L4 0, u = ⟨0, by simp⟩ :=
          fun u => sE (funext fun i => Fin.elim0 i)
        have h01 : ∀ (b : L5 1 → LM n) (hb : Continuous b) (s : uI)
            (z : L5 1), (∀ i, (2 : ℝ) * s.1 - 1 = z.1 i) →
            (Ma hn 1 b hb).choose ⟨fun _ => 2 * s.1 - 1, by
              rw [mC, dZ, mI e0_]
              intro _; change |(2 : ℝ) * s.1 - 1| ≤ 1; rw [abs_le]
              exact ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ = b z := fun b hb s z hz =>
          (congrArg (Ma hn 1 b hb).choose
            (sE (funext hz))).trans ((Ma hn 1 b hb).choose_spec.2 z)
        have h0s : ∀ u : L4 0, E 0 p (0, u) = yChar 0 p u := fun u => by
          rw [hE_eq 0]; dsimp only [stepE]
          let z : L5 1 := ⟨fun _ => -1, by
            rw [mS, dZ]
            refine le_antisymm (mI e0_ |>.mpr fun _ => by simp)
              (by simpa using g7_ (fun _ : Fin 1 => (-1 : ℝ)) 0)⟩
          exact (h01 (b0fn p) (hb0_c p) 0 z fun _ => by change (2 : ℝ) * 0 - 1 = -1; norm_num).trans
            (by rw [h0u u]; exact if_neg (by norm_num : ¬ (0 : ℝ) ≤ -1))
        have h1s : ∀ u : L4 0, E 0 p (1, u) = y₀ := fun u => by
          rw [hE_eq 0]; dsimp only [stepE]
          let z : L5 1 := ⟨fun _ => 1, by
            rw [mS, dZ]
            refine le_antisymm (mI e0_ |>.mpr fun _ => by simp)
              (by simpa using g7_ (fun _ : Fin 1 => (1 : ℝ)) 0)⟩
          exact (h01 (b0fn p) (hb0_c p) 1 z fun _ => by change (2 : ℝ) * 1 - 1 = 1; norm_num).trans
            (if_pos (by norm_num : (0 : ℝ) ≤ 1))
        exact ⟨fun s u => hcell_match 0 p u (by rw [h0u u]; norm_num) s, h0s, h1s⟩
      ·
        have hbdry_lt : ∀ u : L5 (m + 1),
            dm (yChar (m + 1) p (L6 (m + 1) u)) < m + 1 := fun u => by
          obtain ⟨m', hm', g', j', u', hu', heq⟩ := Qy hn (m + 1) p.2 u
          have hy : (p.1 * g') • Lr hn m' j' u' = yChar (m + 1) p (L6 (m + 1) u) := by
            dsimp [yChar]; rw [← heq, mul_smul]
          have hdm := (MK hn (hum _) hu' ((hyum _).trans hy.symm)).1
          omega
        let Ym : Set (LM n) := {y | dm y < m + 1}
        have hHcur_m : Continuous (fun y : Ym =>
            (⟨fun s => H (s, y.1),
              hslice_c y.1⟩ :
              C(uI, LM n))) := by
          rw [b8_]; intro K hK
          have hsub_c : ∀ k < m + 1, ∀ q, Continuous (fun u : L4 k =>
              (⟨fun s => H (s, yChar k q u),
                hslice_c (yChar k q u)⟩ : C(uI, LM n))) :=
            fun k hk q => (ContinuousMap.curry ⟨fun us : L4 k × uI =>
              E k q (us.2, us.1), (E k q).continuous.comp continuous_swap⟩).continuous.congr
              fun u => ContinuousMap.ext fun s => ((ih k hk q).1 s u).symm
          let AK : Set (LM n) := {y : LM n | y ∈ Ym ∧
            (⟨fun s => H (s, y), hslice_c y⟩ : C(uI, LM n)) ∈ K}
          have hcell_all : ∀ k q, IsClosed (AK ∩ range (yChar k q)) := by
            intro k; induction k using Nat.strong_induction_on with
            | h k ihk =>
              intro q
              by_cases hk : k < m + 1
              · have himg : AK ∩ range (yChar k q) = yChar k q ''
                    ((fun u => (⟨fun s => H (s, yChar k q u),
                      hslice_c (yChar k q u)⟩ :
                      C(uI, LM n))) ⁻¹' K) := by
                  ext y; constructor
                  · rintro ⟨⟨_, hK'⟩, u, rfl⟩; exact ⟨u, hK', rfl⟩
                  · rintro ⟨u, hK', rfl⟩
                    refine ⟨⟨?_, hK'⟩, u, rfl⟩
                    rcases lt_or_eq_of_le (by simpa [mC, dZ] using u.2 :
                        ‖u.1‖ ≤ 1) with hu | hu1
                    · have := (MK hn (hum (yChar k q u)) hu (hyum (yChar k q u))).1
                      change dm _ < _; omega
                    · obtain ⟨m', hm', g', j', u', hu', heq⟩ := Qy hn k q.2
                        ⟨u.1, by simpa [mS, dZ] using hu1⟩
                      have hy' : (q.1 * g') • Lr hn m' j' u' = yChar k q u := by
                        dsimp only [yChar]; rw [mul_smul]; exact congrArg (q.1 • ·) heq
                      have := (MK hn (hum (yChar k q u)) hu'
                        ((hyum (yChar k q u)).trans hy'.symm)).1
                      change dm _ < _; omega
                rw [himg]
                exact ((hK.preimage (hsub_c k hk q)).isCompact.image (hyChar_c k q)).isClosed
              · obtain ⟨J, hJ⟩ := Z4 hn k q.2
                have hdec : AK ∩ range (yChar k q) = range (yChar k q) ∩
                    ⋃ (k' : Fin k) (q' ∈ J k'.1), (AK ∩ range (yChar k'.1 (q.1 * q'.1, q'.2))) := by
                  ext y; constructor
                  · rintro ⟨hyA, u, rfl⟩
                    refine ⟨mR u, ?_⟩
                    rcases lt_or_eq_of_le (by simpa [mC, dZ] using u.2 :
                        ‖u.1‖ ≤ 1) with hu | hu1
                    · exfalso
                      have := (MK hn (hum (yChar k q u)) hu (hyum (yChar k q u))).1
                      have : dm (yChar k q u) < m + 1 := hyA.1; omega
                    · have hb := hJ ⟨u.1, by simpa [mS, dZ] using hu1⟩
                      simp only [mem_iUnion] at hb ⊢
                      rcases hb with ⟨k', hk', q', hq', v, hv⟩
                      exact ⟨⟨k', hk'⟩, q', hq', hyA, v, by
                        dsimp only [yChar]; rw [mul_smul]; exact congrArg (q.1 • ·) hv⟩
                  · rintro ⟨hyr, hyU⟩
                    simp only [mem_iUnion] at hyU
                    rcases hyU with ⟨_, _, _, hyA, _⟩; exact ⟨hyA, hyr⟩
                rw [hdec]
                exact (b7_ (hyChar_c k q)).isClosed.inter <|
                  isClosed_iUnion_of_finite fun k' => (J k'.1).finite_toSet.isClosed_biUnion
                    fun q' _ => ihk k'.1 k'.2 (q.1 * q'.1, q'.2)
          have hcl_K : IsClosed AK := QI hn _
            (fun d hd g c => hcell_all d (g, .lvl hd c))
            (fun r g α => by
              have : range (Zn n r g α) = range (yChar (n + r) (g, .high r α)) :=
                congrArg range (funext fun u => (Md n r g α u).symm)
              rw [this]; exact hcell_all (n + r) (g, .high r α))
          convert hcl_K.preimage cV using 1
          ext ⟨y, hy⟩; exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
        have hH_sph : Continuous (fun su : uI × L5 (m + 1) =>
            H (su.1, yChar (m + 1) p (L6 (m + 1) su.2))) :=
          continuous_eval.comp <|
            (hHcur_m.comp ((((hyChar_c (m + 1) p).comp (Q6 (m + 1))).comp
              cN).subtype_mk fun su => hbdry_lt su.2)).prodMk cF
        let Sbd := {q : uI × L4 (m + 1) //
          q.1.1 = 0 ∨ q.1.1 = 1 ∨ ‖q.2.1‖ = 1}
        let rawH : uI × LM n → LM n := fun sy =>
          if hlt : dm sy.2 < m + 1 then E (dm sy.2) (pm sy.2) (sy.1, um sy.2) else y₀
        let bP : Sbd → LM n := fun q =>
          if q.1.1.1 = 0 then yChar (m + 1) p q.1.2
          else if q.1.1.1 = 1 then y₀
          else rawH (q.1.1, yChar (m + 1) p q.1.2)
        have hbP_c : Continuous bP := by
          let P : Fin 3 → Set Sbd := fun i => match i with
            | 0 => {q | q.1.1.1 = 0}
            | 1 => {q | q.1.1.1 = 1}
            | 2 => {q | ‖q.1.2.1‖ = 1}
          refine LO (S := P)
            (fun i : Fin 3 => by
              fin_cases i
              · exact a2_ (cV.comp
                  (cF.comp cV)) cC
              · exact a2_ (cV.comp
                  (cF.comp cV)) cC
              · exact a2_ (cV.comp
                  (cN.comp cV)).norm cC)
            (fun q => by
              rcases q.2 with h | h | h
              · exact ⟨0, h⟩
              · exact ⟨1, h⟩
              · exact ⟨2, h⟩)
            (fun i => by
              fin_cases i
              · exact ((hyChar_c (m + 1) p).comp
                  (cN.comp cV)).continuousOn.congr
                  fun q hq => if_pos hq
              · exact cC.continuousOn.congr fun q (hq : q.1.1.1 = 1) => by
                  dsimp only [bP]; rw [if_neg (by linarith), if_pos hq]
              · rw [mP]
                refine (hH_sph.comp ((cF.comp
                  (cV.comp cV)).prodMk
                  ((cV.comp (cN.comp
                    (cV.comp cV))).subtype_mk
                    fun q => by
                      have hq2 : ‖q.1.1.2.1‖ = 1 := q.2
                      simp [mS, dZ, hq2]))).congr fun q => ?_
                have hq2 : ‖q.1.1.2.1‖ = 1 := q.2
                let sp : L5 (m + 1) :=
                  ⟨q.1.1.2.1, by simp [mS, dZ, hq2]⟩
                have hci : L6 (m + 1) sp = q.1.1.2 := rfl
                have hlt := hbdry_lt sp
                dsimp only [Set.domRestrict, bP]; split_ifs with h0 h1
                · have hs0 : q.1.1.1 = 0 := sE h0
                  change H (q.1.1.1, yChar (m + 1) p (L6 (m + 1) sp)) = _
                  rw [hs0]; dsimp only [H]
                  rw [(ih _ hlt _).2.1, hyum, hci]
                · have hs1 : q.1.1.1 = 1 := sE h1
                  change H (q.1.1.1, yChar (m + 1) p (L6 (m + 1) sp)) = y₀
                  rw [hs1]; dsimp only [H]; exact (ih _ hlt _).2.2 _
                · dsimp only [rawH]; rw [← hci, dif_pos hlt]; rfl)
        let e := Mh (m + 1)
        let bS : L5 (m + 2) → LM n := fun z =>
          bP ⟨e.symm (L6 (m + 2) z), by
          have h := (MS (e.symm (L6 (m + 2) z))).mp
            (by change (e (e.symm _)).1 ∈ _; rw [e.apply_symm_apply]; exact z.2)
          exact h.imp (congrArg Subtype.val)
            (Or.imp (congrArg Subtype.val) (by simp [mS, dZ]))⟩
        have hbS_c : Continuous bS := hbP_c.comp
          ((e.symm.continuous.comp (Q6 (m + 2))).subtype_mk fun z => by
            dsimp only [Function.comp_apply]
            have h := (MS (e.symm (L6 (m + 2) z))).mp
              (by change (e (e.symm _)).1 ∈ _; rw [e.apply_symm_apply]; exact z.2)
            exact h.imp (congrArg Subtype.val)
              (Or.imp (congrArg Subtype.val) (by simp [mS, dZ])))
        have hstep_m : ∀ (F : ∀ k < m + 1, BS n × My n k → C(uI × L4 k, LM n))
            (hbc : Continuous (mkBS m F p)) (q : uI × L4 (m + 1))
            (z : L5 (m + 2)), e q = L6 (m + 2) z →
            stepE (m + 1) F p q = mkBS m F p z := fun F hbc q z hez => by
          classical
          change (if h : Continuous (mkBS m F p) then
            (⟨(Ma hn (m + 2) (mkBS m F p) h).choose ∘ e,
              (Ma hn (m + 2) (mkBS m F p) h).choose_spec.1.comp e.continuous⟩ :
              C(uI × L4 (m + 1), LM n))
            else ⟨fun _ => y₀, cC⟩) q = mkBS m F p z
          rw [dif_pos hbc]
          exact (congrArg _ hez).trans ((Ma hn (m + 2) (mkBS m F p) hbc).choose_spec.2 z)
        have hE_bdry : ∀ (q : uI × L4 (m + 1))
            (hq : q.1.1 = 0 ∨ q.1.1 = 1 ∨ ‖q.2.1‖ = 1),
            E (m + 1) p q = bP ⟨q, hq⟩ := fun q hq => by
          have hz : (e q).1 ∈ cS (0 : Fin (m + 2) → ℝ) 1 := (MS q).mpr
            (hq.imp sE (Or.imp sE (by simp [mS, dZ])))
          let z : L5 (m + 2) := ⟨(e q).1, hz⟩
          have hez : e q = L6 (m + 2) z := rfl
          have heE : E (m + 1) p q = stepE (m + 1) (fun k _ => E k) p q := by rw [hE_eq (m + 1)]
          have hbSe : mkBS m (fun k _ => E k) p = bS := rfl
          have hmk_c : Continuous (mkBS m (fun k _ => E k) p) := hbS_c.congr fun _ => rfl
          rw [heE, hstep_m (fun k _ => E k) hmk_c q z hez]
          change bS z = bP ⟨q, hq⟩
          dsimp only [bS]; congr 1; apply sE
          change e.symm (L6 (m + 2) z) = q; rw [← hez, e.symm_apply_apply]
        have h0s : ∀ u, E (m + 1) p (0, u) = yChar (m + 1) p u := fun u =>
          (hE_bdry (0, u) (Or.inl rfl)).trans (if_pos rfl)
        have h1s : ∀ u, E (m + 1) p (1, u) = y₀ := fun u =>
          (hE_bdry (1, u) (Or.inr (Or.inl rfl))).trans (by
            dsimp [bP]; rw [if_neg one_ne_zero, if_pos rfl])
        refine ⟨fun s u => ?_, h0s, h1s⟩
        rcases lt_or_eq_of_le (by simpa [mC, dZ] using u.2 :
            ‖u.1‖ ≤ 1) with hu | hu1
        · exact hcell_match (m + 1) p u hu s
        · rw [hE_bdry (s, u) (Or.inr (Or.inr hu1))]
          let sp : L5 (m + 1) := ⟨u.1, by simpa [mS, dZ] using hu1⟩
          have hlt : dm (yChar (m + 1) p u) < m + 1 := hbdry_lt sp
          dsimp only [bP]; split_ifs with h0 h1
          · rw [show s = 0 from sE h0]; dsimp only [H]
            exact ((ih _ hlt _).2.1 _).trans (hyum _)
          · rw [show s = 1 from sE h1]; dsimp only [H]; exact (ih _ hlt _).2.2 _
          · dsimp only [rawH]; rw [dif_pos hlt]
  have hHcur_c : Continuous (fun y : LM n =>
      (⟨fun s => H (s, y),
        hslice_c y⟩ :
        C(uI, LM n))) :=
    hweakY _ fun m p =>
      (ContinuousMap.curry ⟨fun us : L4 m × uI => E m p (us.2, us.1),
        (E m p).continuous.comp continuous_swap⟩).continuous.congr
        fun u => ContinuousMap.ext fun s => ((hE_spec m p).1 s u).symm
  have hH_c : Continuous H :=
    continuous_eval.comp ((hHcur_c.comp cN).prodMk cF)
  exact ⟨⟨{
    toFun := ⟨fun _ => PUnit.unit, cC⟩
    invFun := ⟨fun _ => y₀, cC⟩
    left_inv := ⟨({
      toFun := H
      continuous_toFun := hH_c
      map_zero_left := fun y => ((hE_spec (dm y) (pm y)).2.1 (um y)).trans (hyum y)
      map_one_left := fun y => (hE_spec (dm y) (pm y)).2.2 (um y) } :
      g8_ (ContinuousMap.id _) _).symm⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩
theorem main_proof : ∀ n : ℕ, 2 ≤ n →
    ∃ (X Y : Type) (tx : TopologicalSpace X) (ty : TopologicalSpace Y),
      letI := tx; letI := ty
      ∃ (hx : T2Space X) (cw : CWComplex (univ : Set X)),
        letI := hx; letI := cw
        PathConnectedSpace X ∧ ContractibleSpace Y ∧
          (∀ j ≤ n - 1, Finite (RelCWComplex.cell (univ : Set X) j)) ∧
          ∃ (x : X) (p : Y → X),
            Nonempty (FundamentalGroup X x ≃* BS n) ∧
              Function.Surjective p ∧ IsCoveringMap p ∧
              k0_ (n - 2)
                (p ⁻¹' (CWComplex.skeleton (univ : Set X) (↑(n - 1)) : Set X)) := by
  intro n hn
  letI cw : CWComplex (univ : Set (QA n)) := L09 hn
  haveI hcontr : ContractibleSpace (LM n) := JG hn
  have hp : IsQuotientCoveringMap (J3 n) (BS n) := Lh n
  have hpc : PathConnectedSpace (QA n) := by
    letI : PathConnectedSpace (LM n) := inferInstance
    exact pathConnectedSpace_iff_univ.mpr (by
      rw [← hp.surjective.range_eq, ← image_univ]
      exact isPathConnected_univ.image hp.continuous)
  let y₀ : LM n := Lj n 0 (ZE n)
  let x₀ : QA n := J3 n y₀
  have hpi1 : Nonempty (FundamentalGroup (QA n) x₀ ≃* BS n) :=
    ⟨(hp.fundamentalGroupEquiv ⟨y₀, rfl⟩).trans
      { toFun := fun a => a.unop⁻¹
        invFun := fun g => MulOpposite.op g⁻¹
        left_inv := fun a => by simp
        right_inv := fun g => by simp
        map_mul' := fun a b => mul_inv_rev b.unop a.unop }⟩
  have hskel : J3 n ⁻¹' (CWComplex.skeleton (univ : Set (QA n)) (↑(n - 1)) :
      Set (QA n)) = range (Lj n 0) := by
    ext y; simp only [d2_, SetLike.mem_coe, CWComplex.mem_skeleton_iff]
    constructor
    · rintro ⟨m, hm, j, hxop⟩
      have hmn : m ≤ n - 1 := by exact_mod_cast hm
      change J3 n y ∈ MH (Zv hn m j) (ZJ hn m j) '' ball 0 1 at hxop
      rw [Qp] at hxop
      rcases hxop with ⟨u, _, heq⟩
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp heq.symm
      rw [← hg]
      cases j with
      | base => exact ⟨g • ZE n, rfl⟩
      | lvl _ c => exact ⟨g • ML hn c u, rfl⟩
      | high r _ => omega
    · rintro ⟨z, rfl⟩
      rcases Zl hn z with ⟨g, rfl⟩ | ⟨d, hd, g, c, u, hu, rfl⟩
      · refine ⟨0, by simp, My.base, ?_⟩
        change J3 n (g • Lr hn 0 .base ⟨0, by simp⟩) ∈
          MH (Zv hn 0 .base) _ '' ball 0 1
        rw [Qp]
        exact ⟨⟨0, by simp⟩, by norm_num, by simp [Zv, hp.map_smul]⟩
      · refine ⟨d, by exact_mod_cast hd.2, My.lvl hd c, ?_⟩
        change J3 n (g • Lr hn d (.lvl hd c) u) ∈
          MH (Zv hn d (.lvl hd c)) _ '' ball 0 1
        rw [Qp]
        exact ⟨u, hu, by simp [Zv, hp.map_smul]⟩
  have hemb0 := Qv n 0
  let homeo0 : M8 n ≃ₜ
      (J3 n ⁻¹' (CWComplex.skeleton (univ : Set (QA n)) (↑(n - 1)) : Set (QA n))) :=
    (hemb0.toIsEmbedding.toHomeomorph).trans (Homeomorph.setCongr hskel.symm)
  have hconn_inf : k0_ (n - 2)
      (J3 n ⁻¹' (CWComplex.skeleton (univ : Set (QA n)) (↑(n - 1)) : Set (QA n))) := by
    intro K hK
    obtain ⟨L, hLc, hKL, hext⟩ := J2 n hn
      (homeo0.symm '' K) (hK.image homeo0.symm.continuous)
    refine ⟨homeo0 '' L, hLc.image homeo0.continuous,
      fun y hy => ⟨homeo0.symm y, hKL ⟨y, hy, rfl⟩, homeo0.apply_symm_apply y⟩,
      fun j hj f hf hfL => ?_⟩
    obtain ⟨g, hgc, hgK, hgb⟩ := hext j hj (homeo0.symm ∘ f)
      (homeo0.symm.continuous.comp hf) (by
        rintro _ ⟨z, rfl⟩; intro hmem
        exact hfL (mR z) ⟨homeo0.symm (f z), hmem, homeo0.apply_symm_apply _⟩)
    exact ⟨homeo0 ∘ g, homeo0.continuous.comp hgc,
      by rintro _ ⟨z, rfl⟩; intro hmem
         exact hgK (mR z) ⟨homeo0 (g z), hmem, homeo0.symm_apply_apply _⟩,
      fun z => (congrArg homeo0 (hgb z)).trans (homeo0.apply_symm_apply (f z))⟩
  exact ⟨QA n, LM n, inferInstance, inferInstance, inferInstance, cw,
    hpc, hcontr, fun j hj => Pw hn hj,
    x₀, J3 n, hpi1, hp.surjective, hp.isCoveringMap, hconn_inf⟩
end BieriStallings19195

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_19195.main :=
  BieriStallings19195.main_proof
