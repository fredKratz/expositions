import OMAStatements.S_arxiv_2605_22118

-- Problem: On defective spans of singular vector tuples beyond the boundary format
-- Upstream: formal-conjectures statements/arxiv-2605.22118.lean:0 (declaration OMA.S_arxiv_2605_22118.main)
-- Credit: @aliuyar1234

namespace Arxiv260522118

open OMA.S_arxiv_2605_22118 Function
open scoped BigOperators

variable {d : Fin 3 → ℕ}

private def otherFactors (x : VectorTuple d) (i : Fin 3) (I : Index d) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, x j (I j)

private theorem other_update (x : VectorTuple d) (i : Fin 3) (I : Index d) (q : Fin (d i)) :
    otherFactors x i (update I i q) = otherFactors x i I := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

private theorem factor_decomposable (x : VectorTuple d) (i : Fin 3) (I : Index d) :
    decomposable x I = otherFactors x i I * x i (I i) :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

private theorem contract_by_update (T : Tensor d) (x : VectorTuple d) (i : Fin 3)
    (p q : Fin (d i)) :
    (∑ I : Index d, if I i = p then T (update I i q) * otherFactors x i I else 0) =
      contraction T x i q := by
  classical
  unfold contraction
  simp only [← Finset.sum_filter]
  apply Finset.sum_bij' (fun I _ => update I i q) (fun J _ => update J i p)
  · intro I hI
    rw [update_idem, ← (Finset.mem_filter.mp hI).2, update_eq_self]
  · intro J hJ
    rw [update_idem, ← (Finset.mem_filter.mp hJ).2, update_eq_self]
  · intro I _
    exact congrArg (T (update I i q) * ·) (other_update x i I q).symm
  · simp
  · simp

theorem critical_equation_decomposable (T : Tensor d) (x : VectorTuple d) (i : Fin 3)
    (p q : Fin (d i)) :
    (∑ I : Index d, if I i = p then
      T I * decomposable x (update I i q) - T (update I i q) * decomposable x I else 0) =
      contraction T x i p * x i q - contraction T x i q * x i p := by
  rw [← contract_by_update T x i p q]
  unfold contraction
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hI : I i = p
  · simp only [hI, if_true, factor_decomposable x i, other_update, update_self]
    change _ = T I * otherFactors x i I * x i q - _
    ring
  · simp [hI]

theorem singular_iff_critical (T : Tensor d) (x : VectorTuple d) :
    IsSingular T x ↔ (∀ i, x i ≠ 0) ∧ decomposable x ∈ criticalSpace T := by
  constructor
  · rintro ⟨hn, hc⟩
    refine ⟨hn, fun i p q _ => ?_⟩
    obtain ⟨c, h⟩ := hc i
    rw [critical_equation_decomposable, h p, h q]
    ring
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun i => ?_⟩
    obtain ⟨p, hp⟩ : ∃ p, x i p ≠ 0 := by
      by_contra! hz
      exact hn i (funext hz)
    refine ⟨contraction T x i p / x i p, fun q => ?_⟩
    have eqn (s t : Fin (d i)) (hst : s < t) :=
      (critical_equation_decomposable T x i s t).symm.trans (h i s t hst)
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have he := eqn p q hpq
      field_simp
      linear_combination -he
    · field_simp
    · have he := eqn q p hqp
      field_simp
      linear_combination he

theorem singularSpan_le_criticalSpace (T : Tensor d) : singularSpan T ≤ criticalSpace T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact ((singular_iff_critical T x).1 hx).2

abbrev TupleCoord (d : Fin 3 → ℕ) := (i : Fin 3) × Fin (d i)

private noncomputable def tensorUnit (I : Index d) : Tensor d := Pi.single I 1

/-- Pull a linear equation back to a trilinear equation on the three vector factors. -/
noncomputable def pullback (f : Module.Dual ℂ (Tensor d)) : MvPolynomial (TupleCoord d) ℂ :=
  ∑ I : Index d, MvPolynomial.C (f (tensorUnit I)) *
    ∏ i : Fin 3, MvPolynomial.X ⟨i, I i⟩

private theorem tensor_expansion (v : Tensor d) : ∑ I : Index d, v I • tensorUnit I = v := by
  classical
  ext J
  simp [tensorUnit, Finset.sum_apply, Pi.single_apply]

theorem eval_pullback (f : Module.Dual ℂ (Tensor d)) (u : TupleCoord d → ℂ) :
    MvPolynomial.aeval u (pullback f) = f (decomposable (fun i j => u ⟨i,j⟩)) := by
  let x : VectorTuple d := fun i j => u ⟨i,j⟩
  have hv := congrArg f (tensor_expansion (decomposable x))
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  rw [← hv]
  simp [pullback, decomposable, x, mul_comm]

noncomputable def criticalIdeal (T : Tensor d) : Ideal (MvPolynomial (TupleCoord d) ℂ) :=
  Ideal.span ((pullback (d := d)) '' ((criticalSpace T).dualAnnihilator : Set _))

theorem criticalIdeal_zeroLocus (T : Tensor d) (u : TupleCoord d → ℂ) :
    u ∈ MvPolynomial.zeroLocus ℂ (criticalIdeal T) ↔
      decomposable (fun i j => u ⟨i,j⟩) ∈ criticalSpace T := by
  rw [criticalIdeal, MvPolynomial.zeroLocus_span,
    ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  change (∀ p ∈ (pullback (d := d)) '' ((criticalSpace T).dualAnnihilator : Set _), _) ↔ _
  simp only [Set.forall_mem_image, SetLike.mem_coe, eval_pullback]

private theorem vanish_on_singular_iff (T : Tensor d) (f : Module.Dual ℂ (Tensor d)) :
    f ∈ (singularSpan T).dualAnnihilator ↔ ∀ x, IsSingular T x → f (decomposable x) = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  change singularSpan T ≤ LinearMap.ker f ↔ _
  rw [singularSpan, Submodule.span_le]
  exact ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, he⟩ => he ▸ h x hx⟩

/-- The radical accounts for actual point-set vanishing, for every tensor. -/
theorem annihilator_iff_radical (T : Tensor d) (f : Module.Dual ℂ (Tensor d)) :
    f ∈ (singularSpan T).dualAnnihilator ↔ pullback f ∈ (criticalIdeal T).radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
    MvPolynomial.mem_vanishingIdeal_iff, vanish_on_singular_iff]
  simp only [criticalIdeal_zeroLocus, eval_pullback]
  constructor
  · intro h u hu
    let x : VectorTuple d := fun i j => u ⟨i,j⟩
    change f (decomposable x) = 0
    by_cases hn : ∀ i, x i ≠ 0
    · exact h x ((singular_iff_critical _ _).2 ⟨hn, hu⟩)
    · push Not at hn
      obtain ⟨i, hi⟩ := hn
      have hz : decomposable x = 0 := by
        funext I
        rw [factor_decomposable x i, hi]
        simp
      simp [hz]
  · intro h x hx
    exact h (fun u => x u.1 u.2) ((singular_iff_critical _ _).1 hx).2

/-- Functionals whose trilinear equations vanish on the critical point locus. -/
noncomputable def radicalForms (T : Tensor d) : Submodule ℂ (Module.Dual ℂ (Tensor d)) where
  carrier := {f | pullback f ∈ (criticalIdeal T).radical}
  zero_mem' := (annihilator_iff_radical T 0).1 (Submodule.zero_mem _)
  add_mem' hf hg := (annihilator_iff_radical T _).1 (Submodule.add_mem _
    ((annihilator_iff_radical T _).2 hf) ((annihilator_iff_radical T _).2 hg))
  smul_mem' c _ hf := (annihilator_iff_radical T _).1 (Submodule.smul_mem _ c
    ((annihilator_iff_radical T _).2 hf))

theorem radicalForms_eq (T : Tensor d) : radicalForms T = (singularSpan T).dualAnnihilator := by
  ext f
  exact (annihilator_iff_radical T f).symm

theorem defect_iff_radical_finrank (T : Tensor d) (k : ℕ) :
    Module.finrank ℂ (criticalSpace T) = Module.finrank ℂ (singularSpan T) + k ↔
      Module.finrank ℂ (radicalForms T) = Module.finrank ℂ (criticalSpace T).dualAnnihilator + k := by
  rw [radicalForms_eq]
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq (singularSpan T)
  have hc := Subspace.finrank_add_finrank_dualAnnihilator_eq (criticalSpace T)
  omega

theorem span_eq_iff_radicalForms_eq (T : Tensor d) :
    singularSpan T = criticalSpace T ↔ radicalForms T = (criticalSpace T).dualAnnihilator := by
  rw [radicalForms_eq, Subspace.dualAnnihilator_inj]

section Projection

/-- Replace one vector by the contraction determined by the two other vectors. -/
noncomputable def graphTuple (T : Tensor d) (i : Fin 3) (x : VectorTuple d) : VectorTuple d :=
  update x i (contraction T x i)

private theorem decomposition_update (x : VectorTuple d) (i : Fin 3) (c : ℂ) :
    decomposable (update x i (c • x i)) = c • decomposable x := by
  funext I
  rw [factor_decomposable _ i, update_self, Pi.smul_apply, Pi.smul_apply,
    factor_decomposable x i]
  have hu : otherFactors (update x i (c • x i)) i I = otherFactors x i I := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hu, smul_eq_mul, smul_eq_mul]
  ring

private noncomputable def contractionPoly (T : Tensor d) (i : Fin 3) (p : Fin (d i)) :
    MvPolynomial (TupleCoord d) ℂ :=
  ∑ I : Index d, if I i = p then
    MvPolynomial.C (T I) * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X ⟨j,I j⟩ else 0

private theorem eval_contractionPoly (T : Tensor d) (i : Fin 3) (p : Fin (d i))
    (u : TupleCoord d → ℂ) :
    MvPolynomial.aeval u (contractionPoly T i p) = contraction T (fun j k => u ⟨j,k⟩) i p := by
  unfold contractionPoly contraction
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro I _
  split <;> simp

private noncomputable def graphVars (T : Tensor d) (i : Fin 3) :
    TupleCoord d → MvPolynomial (TupleCoord d) ℂ :=
  fun s => update (β := fun j => Fin (d j) → MvPolynomial (TupleCoord d) ℂ) (fun j k => MvPolynomial.X ⟨j,k⟩) i (contractionPoly T i) s.1 s.2

noncomputable def projectedPullback (T : Tensor d) (i : Fin 3) (f : Module.Dual ℂ (Tensor d)) :=
  MvPolynomial.bind₁ (graphVars T i) (pullback f)

theorem eval_projectedPullback (T : Tensor d) (i : Fin 3) (f : Module.Dual ℂ (Tensor d))
    (u : TupleCoord d → ℂ) :
    MvPolynomial.aeval u (projectedPullback T i f) =
      f (decomposable (graphTuple T i (fun j k => u ⟨j,k⟩))) := by
  rw [projectedPullback, MvPolynomial.aeval_bind₁, eval_pullback]
  congr 2
  funext j k
  by_cases hj : j = i
  · subst j
    simp [graphVars, graphTuple, eval_contractionPoly]
  · simp [graphVars, graphTuple, update_of_ne hj]

noncomputable def projectedIdeal (T : Tensor d) (i : Fin 3) : Ideal (MvPolynomial (TupleCoord d) ℂ) :=
  Ideal.span (projectedPullback T i '' ((criticalSpace T).dualAnnihilator : Set _))

private theorem projectedIdeal_zeroLocus (T : Tensor d) (i : Fin 3) (u : TupleCoord d → ℂ) :
    u ∈ MvPolynomial.zeroLocus ℂ (projectedIdeal T i) ↔
      decomposable (graphTuple T i (fun j k => u ⟨j,k⟩)) ∈ criticalSpace T := by
  rw [projectedIdeal, MvPolynomial.zeroLocus_span,
    ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  change (∀ p ∈ projectedPullback T i '' ((criticalSpace T).dualAnnihilator : Set _), _) ↔ _
  simp only [Set.forall_mem_image, SetLike.mem_coe, eval_projectedPullback]

theorem annihilator_iff_projected_radical (T : Tensor d) (i : Fin 3)
    (hb : ∀ x, IsSingular T x → contraction T x i ≠ 0) (f : Module.Dual ℂ (Tensor d)) :
    f ∈ (singularSpan T).dualAnnihilator ↔
      projectedPullback T i f ∈ (projectedIdeal T i).radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
    MvPolynomial.mem_vanishingIdeal_iff, vanish_on_singular_iff]
  simp only [projectedIdeal_zeroLocus, eval_projectedPullback]
  constructor
  · intro h u hu
    let y := graphTuple T i (fun j k => u ⟨j,k⟩)
    change f (decomposable y) = 0
    by_cases hn : ∀ j, y j ≠ 0
    · exact h y ((singular_iff_critical _ _).2 ⟨hn, hu⟩)
    · push Not at hn
      obtain ⟨j,hj⟩ := hn
      have hy : decomposable y = 0 := by
        funext I
        rw [factor_decomposable y j, hj]
        simp
      simp [hy]
  · intro h x hx
    obtain ⟨c,hc⟩ := hx.2 i
    have hc' : contraction T x i = c • x i := funext hc
    have hn : c ≠ 0 := by
      intro hz
      exact hb x hx (by simp [hc', hz])
    have he : decomposable (graphTuple T i x) = c • decomposable x := by
      rw [graphTuple, hc', decomposition_update]
    have hm : decomposable (graphTuple T i x) ∈ criticalSpace T := by
      rw [he]
      exact Submodule.smul_mem _ _ ((singular_iff_critical _ _).mp hx).2
    have hz := h (fun u => x u.1 u.2) hm
    change f (decomposable (graphTuple T i x)) = 0 at hz
    rw [he, map_smul, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hn

noncomputable def projectionMap (T : Tensor d) (i : Fin 3) :
    Module.Dual ℂ (Tensor d) →ₗ[ℂ] MvPolynomial (TupleCoord d) ℂ where
  toFun := projectedPullback T i
  map_add' f g := by
    apply MvPolynomial.funext
    intro u
    change MvPolynomial.aeval u _ = MvPolynomial.aeval u _
    simp only [map_add, eval_projectedPullback, LinearMap.add_apply]
  map_smul' c f := by
    apply MvPolynomial.funext
    intro u
    change MvPolynomial.aeval u _ = MvPolynomial.aeval u _
    simp only [RingHom.id_apply, map_smul, eval_projectedPullback, LinearMap.smul_apply]

/-- Every equation in the image of the projection that vanishes on the zero set
has a representative among the linear critical equations. -/
def ProjectedEquationsComplete (T : Tensor d) (i : Fin 3) : Prop :=
  ∀ f : Module.Dual ℂ (Tensor d), projectedPullback T i f ∈ (projectedIdeal T i).radical →
    ∃ g ∈ (criticalSpace T).dualAnnihilator, projectionMap T i g = projectionMap T i f

theorem annihilator_sup_ker (T : Tensor d) (i : Fin 3)
    (hb : ∀ x, IsSingular T x → contraction T x i ≠ 0) (hv : ProjectedEquationsComplete T i) :
    (singularSpan T).dualAnnihilator =
      (criticalSpace T).dualAnnihilator ⊔ LinearMap.ker (projectionMap T i) := by
  rw [← Submodule.comap_map_eq]
  ext f
  change _ ↔ ∃ g ∈ (criticalSpace T).dualAnnihilator, projectionMap T i g = projectionMap T i f
  rw [annihilator_iff_projected_radical _ _ hb]
  constructor
  · exact hv f
  · rintro ⟨g,hg,he⟩
    change projectedPullback T i g = projectedPullback T i f at he
    rw [← he]
    exact Ideal.le_radical (Ideal.subset_span ⟨g,hg,rfl⟩)

theorem defect_add_intersection (T : Tensor d) (i : Fin 3)
    (hb : ∀ x, IsSingular T x → contraction T x i ≠ 0) (hv : ProjectedEquationsComplete T i) :
    Module.finrank ℂ (criticalSpace T) +
      Module.finrank ℂ ((criticalSpace T).dualAnnihilator ⊓ LinearMap.ker (projectionMap T i) : Submodule ℂ (Module.Dual ℂ (Tensor d))) =
      Module.finrank ℂ (singularSpan T) + Module.finrank ℂ (LinearMap.ker (projectionMap T i)) := by
  have hp := (criticalSpace T).dualAnnihilator.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (projectionMap T i))
  rw [← annihilator_sup_ker T i hb hv] at hp
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq (singularSpan T)
  have hc := Subspace.finrank_add_finrank_dualAnnihilator_eq (criticalSpace T)
  omega

end Projection

/-- A property certified away from the zero set of one nonzero polynomial. -/
def Generically {ι : Type} (Q : (ι → ℂ) → Prop) : Prop :=
  ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ ∀ t, MvPolynomial.eval t P ≠ 0 → Q t

theorem Generically.all {ι κ : Type} [Fintype κ] {Q : κ → (ι → ℂ) → Prop}
    (h : ∀ k, Generically (Q k)) : Generically (fun t => ∀ k, Q k t) := by
  classical
  choose P hP hc using h
  refine ⟨∏ k, P k, Finset.prod_ne_zero_iff.mpr (fun k _ => hP k), ?_⟩
  intro t ht k
  apply hc k t
  rw [map_prod, Finset.prod_ne_zero_iff] at ht
  exact ht _ (Finset.mem_univ _)

theorem Generically.mono {ι : Type} {P Q : (ι → ℂ) → Prop}
    (hp : Generically P) (h : ∀ t, P t → Q t) : Generically Q := by
  obtain ⟨f, hf, hc⟩ := hp
  exact ⟨f, hf, fun t ht => h t (hc t ht)⟩

theorem Generically.avoid_image {ι κ : Type} [Fintype ι] [Fintype κ]
    (hd : Fintype.card κ < Fintype.card ι) (phi : ι → MvPolynomial κ ℂ) :
    Generically (fun t => ∀ u : κ → ℂ, t ≠ fun i => MvPolynomial.eval u (phi i)) := by
  have hn : ¬ AlgebraicIndependent ℂ phi := by
    intro hi
    have hc := hi.cardinalMk_le_trdeg
    simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
      Nat.cast_le] at hc
    omega
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨P, hzero, hP⟩ := hn
  refine ⟨P, hP, fun t ht u hu => ht ?_⟩
  subst t
  have he := congrArg (MvPolynomial.aeval (R := ℂ) u) hzero
  rw [map_zero] at he
  exact (MvPolynomial.aeval_bind₁ u phi P).symm.trans he

section Slices

abbrev Grid (a b : ℕ) := Fin (a + 1) × Fin (b + 1)
abbrev SliceIndex (a b : ℕ) := Grid a b × Fin (a + b + 2)

private abbrev ChartParam {a b : ℕ} (c : Grid a b) :=
  ({g : Grid a b // g ≠ c} × Fin (a+b+2)) ⊕
    ({i : Fin (a+1) // i ≠ c.1} ⊕ {j : Fin (b+1) // j ≠ c.2})

private theorem chart_smaller {a b : ℕ} (c : Grid a b) :
    Fintype.card (ChartParam c) < Fintype.card (SliceIndex a b) := by
  simp only [ChartParam, SliceIndex, Grid, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let n := (a+1) * (b+1)
  have hn : 0 < n := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  change (n-1) * (a+b+2) + ((a+1-1) + (b+1-1)) < n * (a+b+2)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk, Nat.succ_sub_one, Nat.succ_mul]
  omega

private noncomputable def chartMap {a b : ℕ} (c : Grid a b) (k : SliceIndex a b) :
    MvPolynomial (ChartParam c) ℂ :=
  if h : k.1 = c then
    - ∑ g : {g : Grid a b // g ≠ c},
      MvPolynomial.X (Sum.inl (g, k.2)) *
        (if hi : g.val.1 = c.1 then 1 else MvPolynomial.X (Sum.inr (Sum.inl ⟨_, hi⟩))) *
        (if hj : g.val.2 = c.2 then 1 else MvPolynomial.X (Sum.inr (Sum.inr ⟨_, hj⟩)))
  else MvPolynomial.X (Sum.inl (⟨k.1,h⟩, k.2))

noncomputable def sliceValue {a b : ℕ} (t : SliceIndex a b → ℂ)
    (x : Fin (a+1) → ℂ) (y : Fin (b+1) → ℂ) (s : Fin (a+b+2)) : ℂ :=
  ∑ g : Grid a b, t (g,s) * x g.1 * y g.2

private theorem basepoint_chart {a b : ℕ} (c : Grid a b) (t : SliceIndex a b → ℂ)
    (x : Fin (a+1) → ℂ) (y : Fin (b+1) → ℂ) (hx : x c.1 = 1) (hy : y c.2 = 1)
    (hz : ∀ s, sliceValue t x y s = 0) :
    ∃ u : ChartParam c → ℂ, t = fun k => MvPolynomial.eval u (chartMap c k) := by
  let u : ChartParam c → ℂ := Sum.elim (fun v => t (v.1.val, v.2))
    (Sum.elim (fun i => x i.val) (fun j => y j.val))
  refine ⟨u, ?_⟩
  funext k
  rcases k with ⟨g,s⟩
  by_cases hg : g = c
  · subst g
    simp only [chartMap, ↓reduceDIte, map_neg, map_sum, map_mul, MvPolynomial.eval_X]
    let : Fintype {g : Grid a b // g = c} := Subtype.fintype _
    let F (g : Grid a b) := t (g,s) * x g.1 * y g.2
    have hc : ∑ g : {g : Grid a b // g = c}, F g.val = F c :=
      Fintype.sum_subsingleton (fun g : {g : Grid a b // g = c} => F g.val) ⟨c,rfl⟩
    have hh : t (c,s) + (∑ g : {g : Grid a b // g ≠ c}, F g.val) = 0 := calc
      _ = F c + _ := by simp [F, hx, hy]
      _ = _ := congrArg (· + (∑ g : {g : Grid a b // g ≠ c}, F g.val)) hc.symm
      _ = ∑ g, F g := Fintype.sum_subtype_add_sum_subtype (· = c) F
      _ = 0 := hz s
    apply Eq.trans (eq_neg_of_add_eq_zero_left hh)
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    by_cases hi : g.val.1 = c.1 <;> by_cases hj : g.val.2 = c.2 <;>
      simp [F, u, hi, hj, hx, hy]
  · simp [chartMap, hg, u]

/-- A general family of the prescribed number of bilinear slices has no projective base point. -/
theorem generic_basepoint_free (a b : ℕ) :
    Generically (fun t : SliceIndex a b → ℂ =>
      ∀ x y, x ≠ 0 → y ≠ 0 → ∃ s, sliceValue t x y s ≠ 0) := by
  have hc := Generically.all (fun c : Grid a b =>
    Generically.avoid_image (chart_smaller c) (chartMap c))
  refine hc.mono ?_
  intro t ht x y hx hy
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  by_contra! hz
  let x' := fun k => x k / x i
  let y' := fun k => y k / y j
  have hz' (s) : sliceValue t x' y' s = 0 := by
    calc
      _ = sliceValue t x y s / (x i * y j) := by
        unfold sliceValue
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro g _
        simp [x', y', div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
      _ = 0 := by rw [hz, zero_div]
  obtain ⟨u, hu⟩ := basepoint_chart (i,j) t x' y' (div_self hi) (div_self hj) hz'
  exact ht (i,j) u hu

private def sliceEquiv (a b : ℕ) : SliceIndex a b ≃ Index (format a b) where
  toFun k := Fin.cons k.1.1 (Fin.cons k.1.2 (Fin.cons k.2 finZeroElim))
  invFun I := ((I 0, I 1), I 2)
  left_inv _ := rfl
  right_inv I := by funext j; fin_cases j <;> rfl

private theorem contraction_eq_sliceValue {a b : ℕ} (T : Tensor (format a b))
    (x : VectorTuple (format a b)) (s : Fin (a+b+2)) :
    contraction T x 2 s = sliceValue (T ∘ sliceEquiv a b) (x 0) (x 1) s := by
  unfold contraction
  rw [← (sliceEquiv a b).sum_comp]
  have he : Finset.univ.erase (2 : Fin 3) = {0,1} := by decide
  unfold sliceValue
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  simp only [he, Finset.prod_insert (show (0 : Fin 3) ∉ ({1} : Finset _) by decide),
    Finset.prod_singleton]
  change (∑ k : Fin (a+b+2), if k = s then T (sliceEquiv a b (g,k)) * (x 0 g.1 * x 1 g.2) else 0) = _
  rw [Finset.sum_ite_eq']
  simp [mul_assoc]

theorem generic_third_contraction (a b : ℕ) :
    Generically (fun T : Tensor (format a b) =>
      ∀ x : VectorTuple (format a b), x 0 ≠ 0 → x 1 ≠ 0 → contraction T x 2 ≠ 0) := by
  obtain ⟨p,hp,h⟩ := generic_basepoint_free a b
  refine ⟨MvPolynomial.rename (sliceEquiv a b) p, ?_, ?_⟩
  · simpa only [ne_eq, MvPolynomial.rename_eq_zero_iff_of_injective _ (sliceEquiv a b).injective] using hp
  · intro T ht x hx hy hz
    rw [MvPolynomial.eval_rename] at ht
    obtain ⟨s,hs⟩ := h _ ht (x 0) (x 1) hx hy
    exact hs (by rw [← contraction_eq_sliceValue]; exact congrFun hz s)

theorem generic_projected_radical (a b : ℕ) :
    Generically (fun T : Tensor (format a b) =>
      ∀ f : Module.Dual ℂ (Tensor (format a b)), f ∈ (singularSpan T).dualAnnihilator ↔
        projectedPullback T 2 f ∈ (projectedIdeal T 2).radical) :=
  (generic_third_contraction a b).mono fun T ht f =>
    annihilator_iff_projected_radical T 2 (fun x hx => ht x (hx.1 0) (hx.1 1)) f

end Slices

/-! ## Finite certificates

Each hexadecimal integer stores entries in base 256, least significant byte first.
For a leading square of size n, the rows of its residues and the columns of its
inverse modulo 101 occupy consecutive n-byte blocks. Only the first n bytes of
each shifted block enter the dot product. The checker verifies the residues
against the two-by-two minor formula before lifting the determinant to ℂ. -/

private def allLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && allLt p n

private theorem allLt_spec {p : ℕ → Bool} {n : ℕ} (h : allLt p n = true)
    (i : ℕ) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hr,hl⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih hl hlt
    · exact hr

private def byteAt (w i : ℕ) := (w >>> (8*i)) % 256

private def byteDot : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, u, v => (u % 256) * (v % 256) + byteDot n (u >>> 8) (v >>> 8)

private theorem byteAt_next (u k : ℕ) : byteAt (u >>> 8) k = byteAt u (k+1) := by
  simp [byteAt, Nat.shiftRight_add, Nat.mul_add, Nat.add_comm]

private theorem byteDot_sum (n u v : ℕ) :
    byteDot n u v = ∑ k : Fin n, byteAt u k * byteAt v k := by
  induction n generalizing u v with
  | zero => simp [byteDot]
  | succ n ih =>
    rw [Fin.sum_univ_succ, byteDot, ih]
    simp only [byteAt_next, Fin.val_succ, Fin.val_zero]
    rfl

private def residuesOK (A : ℕ → ℕ → ℤ) (rows : ℕ → ℕ) (n : ℕ) : Bool :=
  allLt (fun i => allLt (fun j => decide (A i j % 101 = (byteAt (rows i) j : ℤ))) n) n

private def inverseOK (rows cols : ℕ → ℕ) (n : ℕ) : Bool :=
  allLt (fun i => allLt (fun j =>
    decide (byteDot n (rows i) (cols j) % 101 = if i = j then 1 else 0)) n) n

private theorem det_certificate {n : ℕ} (A : ℕ → ℕ → ℤ) (rows cols : ℕ → ℕ)
    (ha : residuesOK A rows n = true) (hb : inverseOK rows cols n = true) :
    (Matrix.of fun i j : Fin n => (A i j : ℂ)).det ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => A i j
  let B : Matrix (Fin n) (Fin n) (ZMod 101) := Matrix.of fun i j => (byteAt (cols j) i : ZMod 101)
  let f := Int.castRingHom (ZMod 101)
  have he (i j : Fin n) : f (M i j) = (byteAt (rows i) j : ZMod 101) := by
    have h := of_decide_eq_true (allLt_spec (allLt_spec ha i i.isLt) j j.isLt)
    exact (ZMod.intCast_mod (A i j) 101).symm.trans (congrArg (Int.castRingHom (ZMod 101)) h)
  have hm : f.mapMatrix M * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := of_decide_eq_true (allLt_spec (allLt_spec hb i i.isLt) j j.isLt)
    have hcast := congrArg (Nat.castRingHom (ZMod 101)) h
    change ((byteDot n (rows i) (cols j) % 101 : ℕ) : ZMod 101) = _ at hcast
    rw [ZMod.natCast_mod, byteDot_sum, Nat.cast_sum] at hcast
    change (∑ k : Fin n, f (M i k) * (byteAt (cols j) k : ZMod 101)) = _
    simp only [he]
    simpa [Nat.cast_mul, apply_ite, Fin.ext_iff] using hcast
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hn := Matrix.det_ne_zero_of_right_inverse hm
  rw [← f.map_det] at hn
  change ((Int.castRingHom ℂ).mapMatrix M).det ≠ 0
  rw [← RingHom.map_det]
  change (M.det : ℂ) ≠ 0
  exact Int.cast_ne_zero.mpr (fun h => hn (h ▸ map_zero f))


/-- Lexicographically ordered pairs with or without a repeated index. -/
private def indexPairs (n : ℕ) (repeated : Bool) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun i => ((List.range n).filter
    (fun j => if repeated then decide (i ≤ j) else decide (i < j))).map (fun j => (i,j)))

private def paramEntry (width data : ℕ) (i j : ℕ) : ℤ := byteAt data (width*i+j)

/-- Coefficient of a quadratic monomial in a two-by-two minor of the parameterized matrix. -/
def restrictionCoefficient {R : Type} [CommRing R] (a b : ℕ) (v : ℕ → R) (h k : ℕ) : R :=
  let d := a*b-1
  let row := ((indexPairs d true)[h]?).getD (0,0)
  let cols := indexPairs (b+1) false
  let ip := ((indexPairs (a+1) false)[k / cols.length]?).getD (0,0)
  let jp := (cols[k % cols.length]?).getD (0,0)
  let atEntry (i j t : ℕ) := v (d*((b+1)*i+j)+t)
  let coeff (s t : ℕ) := atEntry ip.1 jp.1 s * atEntry ip.2 jp.2 t -
    atEntry ip.1 jp.2 s * atEntry ip.2 jp.1 t
  coeff row.1 row.2 + if row.1 = row.2 then 0 else coeff row.2 row.1

abbrev ParamCoord (a b : ℕ) := Fin ((a+1)*(b+1)*(a*b-1))

private def padded {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (k : ℕ) : R :=
  if hk : k < n then f ⟨k,hk⟩ else 0

private def restrEntry (a b data h k : ℕ) : ℤ :=
  restrictionCoefficient a b (padded (fun i : ParamCoord a b => (byteAt data i : ℤ))) h k

private def coeff22 : ℕ := 0x4a5e4c32081d2e0e4c01550f1146111c473f2b14225b5e07222b0c

private def param22Rows (i : ℕ) : ℕ :=
  0x2b14225b5e07222b0c >>> (24 * i)

private def param22InverseCols (i : ℕ) : ℕ :=
  0x5a103a3a19071f6400 >>> (24 * i)

theorem param22_det_ne :
    (Matrix.of fun i j : Fin 3 => (paramEntry 3 coeff22 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (paramEntry 3 coeff22) param22Rows param22InverseCols
  · rfl
  · rfl

private def restr22Rows (i : ℕ) : ℕ :=
  0x272127432a321a0838231b4e5b1926190d492b36043f5d04524d3c5d0b00332d12203a42 >>> (48 * i)

private def restr22InverseCols (i : ℕ) : ℕ :=
  0x3d493f0e170f303040563059370803630c23225a3c331447092c4b523864352a0c5f5f46 >>> (48 * i)

theorem restr22_det_ne :
    (Matrix.of fun i j : Fin 6 => (restrEntry 2 2 coeff22 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (restrEntry 2 2 coeff22) restr22Rows restr22InverseCols
  · rfl
  · rfl

private def coeff23 : ℕ := 0x3a2b15596300204a6106310f27341e280502612e5f24044d10432e4b60463d23314a5e4c32081d2e0e4c01550f1146111c473f2b14225b5e07222b0c

private def param23Rows (i : ℕ) : ℕ :=
  0x4c32081d2e0e4c01550f1146111c473f2b14225b5e07222b0c >>> (40 * i)

private def param23InverseCols (i : ℕ) : ℕ :=
  0x3d102c2918123d082835342307561b2a0b642b344d12280a14 >>> (40 * i)

theorem param23_det_ne :
    (Matrix.of fun i j : Fin 5 => (paramEntry 5 coeff23 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (paramEntry 5 coeff23) param23Rows param23InverseCols
  · rfl
  · rfl

private def restr23Rows (i : ℕ) : ℕ :=
  0x22f484d274c2c1b424751355939250b37430039301916150b0f0562251a333946490217164c5c22642158360e5e423e04462328513f3d5c3655160a5a372650611d26445c5f3e135949583b260c514e09053a4a5e1f3d1b5b5c5a3f1f3e3c112a571d3d2a070d5d11021c4e453e581c4a01284d254d1c564800503924381a1c17003f163d0f223d42570414181a293138415126544b1f1c593d3a19484901533121345f39290d093a09053e534e5a2032231d041b4061262c28074353443911160b0f3560203837373d0e072843635f0714515656474b205e260c562e64076349 >>> (120 * i)

private def restr23InverseCols (i : ℕ) : ℕ :=
  0x1826132f2b105e3462294e1b2f43602502084a37562f4c4f050b4c452531552905372d170a381121073d525740271e194906453b0a552c2f1e64230c5a0c3a1a1c61264f1300520e62510c243b463b22210b191d3103065a2c172c4a002b3924245a47400406132a39592f011c324d3b333b33485510251e311e5c52252f564c010f483c4900360e1d57351a220f210c3433633155173a602d202e46514c612a5a190e0f2817235b4f1664531d5e22435a4e34552a23083a0d1b160f0954190e14023100234c126063074e0c58520e1705404528212b2729194d1f4735623d2e38 >>> (120 * i)

theorem restr23_det_ne :
    (Matrix.of fun i j : Fin 15 => (restrEntry 2 3 coeff23 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (restrEntry 2 3 coeff23) restr23Rows restr23InverseCols
  · rfl
  · rfl

private def coeff24 : ℕ := 0x236264296433133064182959434148490f194a3d2954183a3b4635643a274c11402c64333915280860571b1d243a2b15596300204a6106310f27341e280502612e5f24044d10432e4b60463d23314a5e4c32081d2e0e4c01550f1146111c473f2b14225b5e07222b0c

private def param24Rows (i : ℕ) : ℕ :=
  0xf27341e280502612e5f24044d10432e4b60463d23314a5e4c32081d2e0e4c01550f1146111c473f2b14225b5e07222b0c >>> (56 * i)

private def param24InverseCols (i : ℕ) : ℕ :=
  0x5c41605241194b445f1764575a594f0d312e564f46420d46444230480b3031140b04380618602b2352572205010a253442 >>> (56 * i)

theorem param24_det_ne :
    (Matrix.of fun i j : Fin 7 => (paramEntry 7 coeff24 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (paramEntry 7 coeff24) param24Rows param24InverseCols
  · rfl
  · rfl

private def restr24Rows (i : ℕ) : ℕ :=
  0x514f4424213c1e060e125e3634411f02530854381b282c4f53030f535437560c4053440c641b0340140e18324162315f2a274a532d47512c041e49133f2319581a222639196136352506385b02541f3c292b3f28060c545435151a39352f4d103f4a4c5b51604914050619423159424a2423374e491b0e391d39414d5e434a483a64331725464754370105291a2b45231a31032b190b0a424434403d4e5c52041f153b4b00091e06212b22491e4034562900550421185318090d41361d2a22075d5f2a00110e524c3904541c06592b0b5c0b5d07553716290b07535c581c1722053a5b0e3a2a50550f023649453317524d504b5f050f225d4231064d45521e1459562e6359413c4b2b644505390e62065a3d1449385e4e4e5b484c16343a310836012731083f5024131f5a3d182b520e633d35184802422c16340e445f040e2d13095c423805285b1e42486146510d51315f451046325e095606585d4f27364951356131363a2964472709252d37245e3a240f373654212d1a1b0c283d0c4c1a3e4d2e471b441e3d62062d085a1c2f2b53581b5757191f1c05411033111b02555d321d6219474645200c5b360830232433205605362a263553582c512535462919533e4b04010c34164c43440c2c083e0f614e04533c0d355c155b3950064a5c535424420e58022158512f3d4d2f443a032c26514a4510001e0b1702562238611234581e00185b415c3f2a322d4120164c2452431c2a534d5f2f4e58635137265b383c3c3360401829434d5a5f5f5d631e0f1e58065e5a173a4a0c47210a0e042c545d404156375225550c233c43564b22133f2334280c425d640c2a05562e2859584c0d0c3841102a1116400f2520615110554b3b2e476313283522203306295e4713402901133b2e21271a523131480521622e5b132c35184e0143435f26505f03474f021a0660082e34633f561919611c1a26354f5e030a4562215f1d194737471a12174d0e09391d503a435e4f64033d38244d0059420919053b3e3d40524433112b514d33082d3b2b290f0b2e5c0a0118272918111e581263575e64110b101d3d0104080e435c36052550630d07 >>> (224 * i)

private def restr24InverseCols (i : ℕ) : ℕ :=
  0x3805144e11533f1f4813542160210c202e32463c2b09296436273f43580b4009340f544529285a5622463f11630b032f4d405b081c5f37642d54281e5731205b624e0e0e3c105d40493b09472221214c023933344863371464632e25403a595435384342223c0406343c21570e5c57080235182a082e4b17194141492808611c21071031180654015f6039446440250920434814161860004e36114f47350c072b3a5d4a2a401f591b262b51395d3d0e1a3819434a3b305f3d5b515540111b14313b055b525d20625e1c155b20365c002c4e62354348115f484946440e0d3f45483929383a14605b1e206316480561633c5e3e20081e1c5f2a175c3d3e1e35352d1c0c0f04401c22525a4f5645256456190c1f0f514e4f52633933343b502f0532184a164a542e03281017273136481d5d39173e3f3561243422645d515214612e220a370e0a2504112315260d4b5a244059073b20510a592a1d13545c464c3d02395b630908585f286238175d1008103555515a592d32635b4e10074d1b4d180d573d5041581d57482337293b1f58162b2f172e4a1e0c0f430e1d4d4600602a62270058242b093b58502e59224b0d313f365c12281615221d585a585f3b4c2b04151e3f59314c562e3c3f6229262b4862282613271c3e1f2f2a450134164560611e2f24211e613b5d4a1e393a42632e4f0f0b6319235a5e370d25190d4d22634d521635635c0b520a07143c4d0b3b390a2b4d011c5c36014657011c2d360d5001165630505a3e405313063e533b451e4b424d5a402b612753110f304c124a4710533b2238442526581f3a573b57380e152508503736185e421d4e4f5d3b4217540b64010539603811454b3c1b624720613e1361200e500912392c17084d3f2161110c0d4a2634333d3b336338300909501b52052b522b1e064f50515c334725404526581e1e084056234c3a0123310d3352345e41211b0e4e4d520a573e3827004e4f19350f404007585e2405484f591f58513f5e4b1e500a5f3e3832141d00023813042b280b0d2947441c1d374660325741454c5d0a0356231b030943235a08321a550e644e1f541e07505f3f5911 >>> (224 * i)

theorem restr24_det_ne :
    (Matrix.of fun i j : Fin 28 => (restrEntry 2 4 coeff24 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (restrEntry 2 4 coeff24) restr24Rows restr24InverseCols
  · rfl
  · rfl

private def coeff25 : ℕ := 0x1c151130551d2b4c2c1709132e08333218312211605c1a442f3f0b1338130a3b450b1514271a4c47545d59391b174c591717253b3c2d2f3801236264296433133064182959434148490f194a3d2954183a3b4635643a274c11402c64333915280860571b1d243a2b15596300204a6106310f27341e280502612e5f24044d10432e4b60463d23314a5e4c32081d2e0e4c01550f1146111c473f2b14225b5e07222b0c

private def param25Rows (i : ℕ) : ℕ :=
  0x3b4635643a274c11402c64333915280860571b1d243a2b15596300204a6106310f27341e280502612e5f24044d10432e4b60463d23314a5e4c32081d2e0e4c01550f1146111c473f2b14225b5e07222b0c >>> (72 * i)

private def param25InverseCols (i : ℕ) : ℕ :=
  0x361e3d260f23521b5b50053b201a1f373d0c1c230f402d5d640c5748553c4d0513074c134457504652434b5b294710000a045c5729282200101d5d585959503737434f390233452c0b22645e5135361533 >>> (72 * i)

theorem param25_det_ne :
    (Matrix.of fun i j : Fin 9 => (paramEntry 9 coeff25 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (paramEntry 9 coeff25) param25Rows param25InverseCols
  · rfl
  · rfl

private def restr25Rows (i : ℕ) : ℕ :=
  0x392a1734570d05453f324f532f412951431232215b5d4f103e40455418263c200a4b380e354d4c232e2851222f203a390840140f1b3164364f61091b003d1b4f593f61165014380f4434452652422515471345380d1226220b1c64461a333f2f2638622b5a2f3c29162d300d343d443f1d065e30026024133d100a541535572d1d5555074a58285615473c4f3150632901594d4d50541226501a211a504a1463260d4b621328360f4129633a4b62525c12164a1019213c482a4e04325c4e1b0c3c563c46123e5d29034e0506011859083c3e502d430112344c4f5a1d533d5c4a10411a424a104454234348124213070f09374c375d3b3620414019404f2b25632d05561444115531324d60024c531f3e4835191a10282664184841262661171c4a5937264c2b62010b080e1b1b43324949473b3d20261b2c045850123e430b4a08004709384c270855421f02202a6453254b595a0609552922084632585d63122a4a27111c10364635102922365e503c261b5127021d0b622b04513a091d4005400a445b0c63430d484145103c1d2540552e1d602f2f1d5506114d31095b233c6063625025125111110c57384d365924523f0a133c4c275526331e0d3e095d3d273c201a6355073c5d400d133f1b5c161a4923233b432248642d0c5117150d5a012e0f3547153716053c4b522c614c4c28255d5f1449200a5c562327143e370554264a125e6217174215302651031b6213156027134c57602e60205f375b4b236346596228026004465f1235212f2b471857085b47112703135c33580d293109224c2333103f0041141c640c3a1a1f601e262c61262410474739503527550e161c424a2e0b1a6063346221605f56294f1012394e2d364b0b1c39411e113944035807125c6354124d0b4d63101d121860622209184b38133f54474a562036233a5b3a4b3f022d54601b542f04143b13115b4b19290b3d4e314b5740370f02336306503b2541495e4656572611323038210a1e5e334548496046005e61482f26312d480f613b5f26263051292b1d1d1d59111255082b5f134364400d471e26242a1d04611517311627075c4d024d2b4c3e3c0e392d17411304010f0a3c0f34150636031d4a62163e0243536208522c05185622562904504a13120e0a5c384f5c5a1743585562175f3e0b094b272c1c59640f17430d1c02461b1e360b262f1d001158230944341a173f3c2f2a2652215a1b3436634e572e02613533321c3e0b3c1d433f1f5a062d4f595a192919122a28000c0645470027084b47070b645c344a07101655160c5d584b5a241208522a1d441806465824551d47642961261c4c5c401d47082c63475e491829102f1626062b08513b3e0c5c08171542055e4856645a1e4e0510224404081d54332b033315165b0d254d5b350b015d64334225455e60332038420f2639450d3a1f41236136042621160a113c0b494a5638410a141d3d1c551020112234110b1560225639626422614a4d3f2a0643065046535827293e382e1562472938443d63403a6155272d1734443e3c4f3d02140b2f2e0c5e1d3c041e304322083335030d55161216413f0d1031533625450039304c282e440d103560551b562d3e46113c445538251e0f3f5c5d2c1335162f2e4935300651622f104308011c41110f465c0746605c141d5a33396227396411510912291a1c161745295a21161c5d475b5f5d231e4c02532d22564d380e1c34465113543d4b2135212b241c492e2b2c54350502263d083548543b321e23075822202f4d1c300d47611e1d63282b2253590b095f3102133961180a1520311a08412a34530c0d0a57325a0e5a1d4f3715264f192b21423a440f275b3d3a3f2c542c62223659474a291f121a2a01590e121e494e3349545a61043238415d233a2f3c3539254f3705262e5c44070b62504e222a0a034b3030071051020911220f080a2f0325620d525e3b3d4f613e5946593c5323333344291d2015573d5716572724024a1a293455212317091040560c282b3a455b3d2d1b164b57180b133562425862334749064f614128500a522064043f101f482d26043b0c5f560f5b2318131e3d3d08522424143005543c444f42305c302c371d46622f1c1c3f2f11642d172d1a552051012f1840220b1923274315404f1c33515f482f61181a234136196244093c365362243b601f073c1542480f451000353e510d2225095c323155425b5349322e083e36572f55033f09321e3a0b222c585a3d413d4c5c341c533c20375a3d031c113c15181531512a624121511a4d290c5d62182c32223a53005e49431339633b1c211b5f2b115c0a2c181b385b3c561f3354284a3e1b252f463c3f462207433d30371015054b5d3c5629645f1f0e561411023d074807294b16145d0e1e2f440c180d150d051d134042232012012c105d5d3b0a5d4c3c322f55493c44034c5a2f360c004f5062195b1206050e241e1c63004b046242594b5255571b3f551a2b640800242008431359335c5b63583b135e03544c180e192e141e0a2146003f1652512f3e2b202735284c3a544d2933133503552555220a250a41121d01492b3c481939005c104e225d074a34640364574d2c44535d47531b08071b514817101f40021238471b45470943452d0b3f3c5023481b27262946170a292b61101e590e022a310f274a231c502e0a4b4105333d23213d4957282c103e614e183a2c1c1e400101214b104c0552335a02354e132f3f1559145a2028445d35021e135b344e463f481e4f50311b61620c1c5d103118640827113f3a2b634d10573430340e32344825273c623b622e06385a3d22 >>> (360 * i)

private def restr25InverseCols (i : ℕ) : ℕ :=
  0x33382f4f64480c26600d5756473a24501642624b1538150f3a1a4c175a414c374b5b4c0c0f52525f0c03443d26103a394a320c36334e2f39224c3a410c335e0d5011645700384f5f0a31061461525d41122c0520220c153d440a403b262b5f3a34505343274f361f2742263c37110f49633f613b5b2a260b521d5318301140181630560238070c364b1d2e23433550433e3c2a12552c2635062e54211b3244315922375f4b221a433319333a3b371e5c36322c500b261e16264a2c4a1653275712611e1b2932262233273a085036311511553d375f37120b1c2e5828464f1e4d434a5050591f3d4d45201738142d0a272a1864050b0d5a120c2f3c260736583e2957094e506245273e194003003941133f383a5818234c2d32462b022f112f03212335041c62194a61533d0d152b56170e021e6059122c53280d565d0f5a12053b355c1a2959344d2f2c53154b21155d3e2e235d0c450d1405042c223426482f34532f3a6441000d201b612751282739171f045f1c09453d414f43272c4f170957422b3838120616115c44493b2c1a61345f24594f4c133e53520c40385d396057170b5d45513d603b410a3a12314d580217430a4a3057533e4f45063a4b4054411b48241f3e352a05086010303a23324f1f645839242f2312260656165b1a43363a300b4826345e5f3312083d2d4333240060184e504c224d3a4b161130173c191801543624290a0f400e3111134a50033f40372f505831421e5f0a3d5910100e5c010e175a0e54364f04042d45354550163b2e5d5616011334612b55563e5e233908163c0d11063351632541383e5a340d48614a59565a534b5d4b2a304c2541632035590e422d012c1b2812561c22463d03630f06381e0c413f00245520641038495b020f5b10162d574e17233b283e272935213c140d2f2d0b373331072a5b54583e00430f084b46015e5a31032c0221002d2557430b4c461b2a502a331a373d58222c0a3d500748585e40304e21630d1e23614c065e3c2d19442a500c2113223620361359025f26136217241c3707575d275a250644322a051212112e0713170c5c2e16121d0d500c0e315d3a1c56123f2124301227362b0230060e4a232a302110501d09004c380205244f3a3b2e4d181c42512907075a5220594b385c60620c2d253028072a4a470341181c5b56023626164234533f011d2238295e5f37621f5b3060343542394c0b1a011e1a521b460a3c3800593b0b3f08283131380657382f1f5c46001a470f092331415f2b1e1d4f4e50501c43022e4b3f0762032d244d244d475e551c3c1e3d2e332b49635b0d5b5f040f374d5821103d5b1a552515162f3e230254164c082f543c5348010b1962622e133e44586438175c29482730235b3a2e4f464c04465315613b354c06434c410d395b01003e3f390f285e3005484244631d2c3b49505d141e304402412f553a37360a52380a36274445221c470b113a1e2648422a4a0e22600a251a30483f025f20205f28132d0f5c595112436237175549323e21204901444e2d39082822322d4e1436464a2120344f030b153401443201263607575c542810345f4308623a093b5606075948385d0b35064b455d544c304a551e001a11143831342f521936475c031a543359101d18180c256419150d4b51075c5042602b50570362504537031c434d480f390f4346475b2e4f284a214f261c612337183b12521846261b321f1b2414270a503d1e4b4542241151204c3826301f0d28150707303f2f523c2353182e072639044c0522163a3e5e2d0a04151b1a472b342a40036334470c1c075f3c3b234c06351700471e3c30120a25305d612f43505d0b5c4b2b06122a2b264b15500839255418464552354d50300b29464d27433e1d3c166057622347502b1d5002283d2745184f4b64211356384600175a42294c3b36082d1d1357165542314a2b3b4216494527591148615e1f10140124134d365a091246230f054235333d2d36071a281c2b521b2c454d634d351160602e1464573b533d534a0e3764203c133703060a5f1f4e2b59164e461b400f050e564b3f3b2a332260235a434b253c6258064f36535e3b0163040d2b592d294a45385f2752223054510a395b243e3e5a49170b02180802032653543c3700372d425623151c2053010e30611b0c5b6305170f14644c1d3b25622d6415233e0d17616438542b5b3f142d521c300e16620a4e1114180c2e630c102e42625a23640e11510a4f2923185c14632933130c4725500d11116416570f590b125c5741345c4d58445b601f615c5c573c44150533560b023808646127045b63054826131f3d615f4f264c4a413a28192d4202061832294e3c2436114f345c2650044b592c380142505055152e1f455d02133f32214e1b415f194f074325124b643d2b2a120b6129575c5f19033a1f0842263a0f26530b5b415b275d0a011850345b411a546429094f6033591f4e3f360d521606060e2225425e6149454825051c33594e37535a35294c14545f3e116441323a505c4a4052263d565e06531130064e00174b1404160c561a3643623839063c2e2c0d26101360613d05080c385f611a394d442b1b582541370e56494f0b163835635b125b252a5218522112562a4c5232286062211735250d1f094c2f3d3341364a0b42505506032048053e48272e0c0e58183517051c174c184f3b603f4a59635c4d475b344e252d5f2c630c482c351e62353063634b07603e0d60230126271253341b1c0727243d080a1c3f5d514b011e564e4f3a4a0b3d1c504143423b433f202245024e3a1c5a1e57551e452928605656270c55 >>> (360 * i)

theorem restr25_det_ne :
    (Matrix.of fun i j : Fin 45 => (restrEntry 2 5 coeff25 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (restrEntry 2 5 coeff25) restr25Rows restr25InverseCols
  · rfl
  · rfl

private def coeff33 : ℕ := 0x1514271a4c47545d59391b174c591717253b3c2d2f3801236264296433133064182959434148490f194a3d2954183a3b4635643a274c11402c64333915280860571b1d243a2b15596300204a6106310f27341e280502612e5f24044d10432e4b60463d23314a5e4c32081d2e0e4c01550f1146111c473f2b14225b5e07222b0c

private def param33Rows (i : ℕ) : ℕ :=
  0x571b1d243a2b15596300204a6106310f27341e280502612e5f24044d10432e4b60463d23314a5e4c32081d2e0e4c01550f1146111c473f2b14225b5e07222b0c >>> (64 * i)

private def param33InverseCols (i : ℕ) : ℕ :=
  0xc3d49410a3b1f091d5a171a344b382d370e1524304a321d605550445b2744511b3a381c392d06432d563b250f11312150121c1134210c2c37305961142a0201 >>> (64 * i)

theorem param33_det_ne :
    (Matrix.of fun i j : Fin 8 => (paramEntry 8 coeff33 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (paramEntry 8 coeff33) param33Rows param33InverseCols
  · rfl
  · rfl

private def restr33Rows (i : ℕ) : ℕ :=
  0x54d355734145d180a22426164620444275651605b010b4e0c03065e11216256285e3a3e43553261283d48530061203e4d5332163236474f1f06635036182a4208514114543a630934374515115f4d3523282037165f0a59262908305d2b1b0361111a3264010e33590e0f2d3261403225260764210645610c1a4f0a2c075d6225310a1558354f1449510d3620601c412f5d016008444c040e02145c2c053c00644f46152422310f56082a102e355828083a0c214d4b323958473d24014e081445492c591a525a5031263841481d3927204c00633948451a2e555a29485b22295c28430b032f3c3634314a511b4519002f3d47120d4d512e096429500249590a08601319130e275e47223b1a4d0d300b032921285d3e3f383e2b57573d292a5524454b5352033b571f2c4e3b5d5646614729633e180c2f12584a310a0c184d1c3536355d1e085f222762561a0e121b4730574b4d3241584f263757051f12313d14274c141853511b5f51401d316309420f3d30350532163b0d310c313931270d361c2817581a3706621663634f382723392b10441d14085a2b40013f3f362f0e460b403d4839164259370b384955283e641c27100959153828004c135d093a24243f1764233102504442071f5226394333432f271a37020b516324503b2e125231560260294f4959352318385a57471538635a3d023a2d271e0a1a632708234e3f4c065d135347180e0e431b3835140c1a0a59205c596342141a335c62210058030e1d55043f1f5f45010b2e223d0f62161b2c543a0455081a4b34070f34575001343716013c0d572d5d3c223400443c4744176216142816472c10053a28394a494c3f3c303524212a264d18434e6339184c2046482e14552c3b62432e1e2d1f1e390a00330b5e42390b6430571b05340003190449061352512d15564f63444e56273d5f032e26370233045d4206521c453718562204180a2f3d373e57341133625d4b3b471553083c373f06521c4b002b33433a4a5921392c015c4e0607614a373f16592b6343323c5e455e632f614d48273d3a064e2b025c3d15052b563a0e04044f384c350a13074b484663330a0c4a36375a3f060e49322805644641475d612b41300028164d570457014d2e16000c4c052a2939624c0512323c23311a3a16542041224f0b4a62315c355157310a5b0e033d044e26252b365f0e4e4d35500f2b54235a4a123540632115500e4c2f262f0e0d2037234042150241173e070f541b28364e3e564a3c523651254c2a1558111e153a5a332f122b50612d184a1f2f2f2c1d3c5f100c01625a5f55340e4f474449623b382032352017312642213b5204140e21334b4212204e263e2a1e611a00622f3d1c1324243a2e3b36062b2f220920314b4801403e193d533d0d293d3d6006103e0104493e3a0f0f2a5c042f2b075941550c0f4c4a5f522f0a0035134f134210023308411b5a3c41040f441a0b3b15010d142534480d2c270c4b4d0e5a0b262f0c0a5248440446535e48572f0d5113391c3212124105204e5a12485b4427214a5d1e534439212a211b631d01544a36371a2d32604f36364b3f59614a564b2c345d172b4d0903601b2a1250104239304106022b4710512f1b10175d01294f3350213b553a602c2b270934591d58404712614744155551565e3c0a3b112058011e204e5c533c1208053c0c3a115206424351475f302c2c4d511630372a2c415c4f4b253303125e5b2d60270e1503083846216349420d624c4b5c4a0d372d5b37341c5f172d182c25373851611a22513a3b17171a37164a3e1c440e4336 >>> (288 * i)

private def restr33InverseCols (i : ℕ) : ℕ :=
  0x3c533c2c5d570756484e4f245c073123322d2f352e3b3223201613242d3e2b07422934043f020e5a2e622c2e473327641130144f502c4a0a265318481e5a2f5d26001e31472b5e4a52133449280a595e2f105e011552185b615615323c5d1b0016606057210b1a29465144223f1660105e1d345e02462b285131080b360d041555382e3d60381743435c2f28421a090f3459143a195116635d0e5a1f060618084a110b053e575834585b3653331b193b1d4658125a521e3d0f313b3a0e4b62490845152553510f5f10263419412e12414f0a44305f0f2d0f03295e255938231d18313b046230340028224a5c4d31020d3f583759015f56022141562d2e06091822543b5455261a33541d1a185a5556420204183b18313720635c3e0c3725411d57573c083a380f6259265113091f541c23021a02274641412862224511280f4a5115415402172a2d443f161e5e013c5b3b38035140523c4a4e35052407625410165a383b62145460305d4e2a5954221d060d2c4e260624293017235e5e3a645b4c14111263163527591b19140a0f58215d47454029492e4317290b194f191a30406016621b0b3e06204d5e38285c30320c4c2c61051c4a2b0763310b0a3b3410193c25234159512b0f01105a384b4848601b124f5a1f1d1916431d5a224e29531e491d30131e1700365535583021580d204d521e091d43242c393e14402151463a2b30541d3146191b0f001a6323371428224d5b56073220394b1e1834241c2018195a63184f121612335235050d4c4402531f5242135e2d10161421431e583750370953282b55302f443c61384210133d3519494c345a2a4b4c501c440c2f030f252d3b060f4c38621940593c1b5b10084217361c2d30450d2f332d42595b0718235d12405d3e602b421a115d3f63323f300627630f44381a4a3135102e08562704522f013303062a3f4903080d241e23052047422a4b26362a3409015716595325283e553e3b4c3c11404e52193e5f120728005e4606154855581a4228525f094a2f4c40312d12431c5c3c49012f522238460a4539623f27282351261324514c3d062846610a31281b3f303e4a1322303c0d2a5e21084f621e64033f3a34320c49553f07505931074d64231557093c212d61144500002e3e2929364b19502b39372017114026453b2e03214a0b07242f121151115d21482d122154054c17534d585c38321e2e4d0a0a105f04360412262e231836644c281c0829482431544f5e27370543324b4911570453004e191c0c120335520c57205636553660343b631464452f195a15601a0f1033382456030f5c46165a2162521f45603b5a0b2508230b340b481359482604045c28472916175a1b0b421b32645f2e1132014b203a45552639091a3f110f52113542265b3a10390c5904094c4d47122125603543095c630d10271145045504092f264613472052083264554e0d2f20076452241f04610a273d591625092a4148134a0948622c02135659595e1f3c645d2209130c513e25184d58233d291227403b08012b3f5521443427601d394e2d19332d354f1f5515322f621234615138255b1a365e20122c38410c0f33363518552b5750473d184a451616592c0541140b562d063456551d30141e201441571404372928601e2839350f04055f4c5f5e4b54612705250e1f360923372b222d460840403d2d23272e491b2a574e072f1b132c250e3349594a1b352c5e284a2f0c1f4241154c481810465f600d323e2c1605204d242c53320708185e38365122181d56504226391e1d1f070426231122511f261b570f5c >>> (288 * i)

theorem restr33_det_ne :
    (Matrix.of fun i j : Fin 36 => (restrEntry 3 3 coeff33 i j : ℂ)).det ≠ 0 := by
  apply det_certificate (restrEntry 3 3 coeff33) restr33Rows restr33InverseCols
  · rfl
  · rfl

private theorem map_restrictionCoefficient {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : ℕ) (v : ParamCoord a b → R) (i j : ℕ) :
    f (restrictionCoefficient a b (padded v) i j) =
      restrictionCoefficient a b (padded (fun k => f (v k))) i j := by
  have hp (k : ℕ) : f (padded v k) = padded (fun k => f (v k)) k := by
    unfold padded
    split <;> simp
  simp only [restrictionCoefficient, map_add, map_sub, map_mul, hp, apply_ite, map_zero]
  split_ifs <;> rfl

private theorem full_rank_of_leading_det {m n : ℕ} (v : ℕ → ℕ → ℂ)
    (hd : (Matrix.of fun i j : Fin (min m n) => v i j).det ≠ 0) :
    (Matrix.of fun (i : Fin m) (j : Fin n) => v i j).rank = min m n := by
  let A : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => v i j
  let B : Matrix (Fin (min m n)) (Fin (min m n)) ℂ := Matrix.of fun i j => v i j
  have hb : B.rank = min m n := by
    simpa using B.rank_of_isUnit (B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  apply le_antisymm (le_min A.rank_le_height A.rank_le_width)
  rw [← hb]
  exact A.rank_submatrix_le (Fin.castLE (min_le_left m n)) (Fin.castLE (min_le_right m n))

/-- The nonzero leading minor cuts out a principal open of full-rank restrictions. -/
private theorem generic_restriction_rank {a b m n : ℕ} (data : ℕ)
    (hd : (Matrix.of fun i j : Fin (min m n) => (restrEntry a b data i j : ℂ)).det ≠ 0) :
    Generically (fun t : ParamCoord a b → ℂ =>
      (Matrix.of fun (i : Fin m) (j : Fin n) => restrictionCoefficient a b (padded t) i j).rank =
        min m n) := by
  let U : Matrix (Fin (min m n)) (Fin (min m n)) (MvPolynomial (ParamCoord a b) ℂ) :=
    Matrix.of fun i j => restrictionCoefficient a b (padded MvPolynomial.X) i j
  have he (t : ParamCoord a b → ℂ) : MvPolynomial.eval t U.det =
      (Matrix.of fun i j : Fin (min m n) => restrictionCoefficient a b (padded t) i j).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact (map_restrictionCoefficient (MvPolynomial.eval t) a b MvPolynomial.X i j).trans (by simp)
  have hs : (Matrix.of fun i j : Fin (min m n) => (restrEntry a b data i j : ℂ)) =
      Matrix.of (fun i j : Fin (min m n) => restrictionCoefficient a b
        (padded (fun k : ParamCoord a b => ((byteAt data k : ℤ) : ℂ))) i j) := by
    ext i j
    exact map_restrictionCoefficient (Int.castRingHom ℂ) a b _ i j
  refine ⟨U.det, ?_, fun t ht => full_rank_of_leading_det _ (he t ▸ ht)⟩
  intro h
  apply hd
  rw [hs, ← he, h, map_zero]

theorem restriction_rank_2_2 :
    Generically (fun t : ParamCoord 2 2 → ℂ =>
      (Matrix.of fun (i : Fin 6) (j : Fin 9) => restrictionCoefficient 2 2 (padded t) i j).rank = 6) :=
  generic_restriction_rank coeff22 restr22_det_ne

theorem restriction_rank_2_3 :
    Generically (fun t : ParamCoord 2 3 → ℂ =>
      (Matrix.of fun (i : Fin 15) (j : Fin 18) => restrictionCoefficient 2 3 (padded t) i j).rank = 15) :=
  generic_restriction_rank coeff23 restr23_det_ne

theorem restriction_rank_2_4 :
    Generically (fun t : ParamCoord 2 4 → ℂ =>
      (Matrix.of fun (i : Fin 28) (j : Fin 30) => restrictionCoefficient 2 4 (padded t) i j).rank = 28) :=
  generic_restriction_rank coeff24 restr24_det_ne

theorem restriction_rank_2_5 :
    Generically (fun t : ParamCoord 2 5 → ℂ =>
      (Matrix.of fun (i : Fin 45) (j : Fin 45) => restrictionCoefficient 2 5 (padded t) i j).rank = 45) :=
  generic_restriction_rank coeff25 restr25_det_ne

theorem restriction_rank_3_3 :
    Generically (fun t : ParamCoord 3 3 → ℂ =>
      (Matrix.of fun (i : Fin 36) (j : Fin 36) => restrictionCoefficient 3 3 (padded t) i j).rank = 36) :=
  generic_restriction_rank coeff33 restr33_det_ne

def pencilQuadratic {b : ℕ} (H : ℕ → ℕ → ℂ) (s : ℕ) (u v : Fin b → ℂ) :=
  ∑ i : Fin b, ∑ j : Fin b, H (i.val+s) j * u i * v j

private theorem pencil_polarize {b : ℕ} (H : ℕ → ℕ → ℂ) (s : ℕ)
    (hz : ∀ t : Fin b → ℂ, pencilQuadratic H s t t = 0)
    (i j : ℕ) (hi : i < b) (hj : j < b) : H (i+s) j = - H (j+s) i := by
  let u : Fin b → ℂ := Pi.single ⟨i,hi⟩ 1
  let v : Fin b → ℂ := Pi.single ⟨j,hj⟩ 1
  have he : pencilQuadratic H s (u+v) (u+v) =
      pencilQuadratic H s u u + pencilQuadratic H s u v +
      pencilQuadratic H s v u + pencilQuadratic H s v v := by
    simp only [pencilQuadratic, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    abel
  rw [hz, hz, hz, zero_add, add_zero] at he
  have entry (k l : Fin b) : pencilQuadratic H s (Pi.single k 1) (Pi.single l 1) =
      H (k.val+s) l := by
    classical
    simp [pencilQuadratic, Pi.single_apply, mul_ite]
  change 0 = pencilQuadratic H s (Pi.single ⟨i,hi⟩ 1) (Pi.single ⟨j,hj⟩ 1) +
    pencilQuadratic H s (Pi.single ⟨j,hj⟩ 1) (Pi.single ⟨i,hi⟩ 1) at he
  rw [entry, entry] at he
  exact eq_neg_of_add_eq_zero_left he.symm

/-- Two rows of shifted coordinate functions admit no common linear syzygy. -/
theorem shifted_rows_no_syzygy {b : ℕ} (H : ℕ → ℕ → ℂ)
    (h₀ : ∀ t : Fin b → ℂ, pencilQuadratic H 0 t t = 0)
    (h₁ : ∀ t : Fin b → ℂ, pencilQuadratic H 1 t t = 0) :
    ∀ i j, i ≤ b → j < b → H i j = 0 := by
  have top (i j : ℕ) (hi : i < b) (hj : j < b) : H i j = - H j i :=
    pencil_polarize H 0 h₀ i j hi hj
  have bot := pencil_polarize H 1 h₁
  have step (i j : ℕ) (hi : i < b) (hj : j+1 < b) : H i (j+1) = H (i+1) j := by
    rw [top i (j+1) hi hj, bot j i (by omega) hi, neg_neg]
  have upper (k : ℕ) : ∀ i, i+k < b → H i (i+k) = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hb
      match k with
      | 0 =>
        have he := top i i hb hb
        linear_combination he / 2
      | 1 =>
        have hs := step i i (by omega) hb
        have ht := top i (i+1) (by omega) hb
        linear_combination (hs + ht) / 2
      | k+2 =>
        rw [show i+(k+2) = (i+k+1)+1 by omega, step i (i+k+1) (by omega) (by omega)]
        exact (show i+k+1 = (i+1)+k by omega) ▸ ih k (by omega) (i+1) (by omega)
  have square (i j : ℕ) (hi : i < b) (hj : j < b) : H i j = 0 := by
    by_cases h : i ≤ j
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      exact upper k i hj
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
      rw [top _ _ hi hj, upper k j hi, neg_zero]
  intro i j hi hj
  by_cases h : i < b
  · exact square i j h hj
  · have hi' : i = b := by omega
    subst i
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    have he := bot n j (by omega) hj
    by_cases h : j < n
    · rw [he, square _ _ (by omega) (by omega), neg_zero]
    · have h' : j = n := by omega
      subst j
      linear_combination he / 2

theorem Generically.and {ι : Type} {P Q : (ι → ℂ) → Prop}
    (hp : Generically P) (hq : Generically Q) : Generically (fun t => P t ∧ Q t) := by
  obtain ⟨p,hp,h⟩ := hp
  obtain ⟨q,hq,k⟩ := hq
  refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
  intro t ht
  rw [map_mul, mul_ne_zero_iff] at ht
  exact ⟨h t ht.1, k t ht.2⟩

/-- This quantity only involves kernels and linear critical equations. -/
noncomputable def projectionDefect (T : Tensor d) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (projectionMap T 2)) -
    Module.finrank ℂ ((criticalSpace T).dualAnnihilator ⊓ LinearMap.ker (projectionMap T 2) :
      Submodule ℂ (Module.Dual ℂ (Tensor d)))

/-- The two remaining assertions concern a radical ideal and the ranks of linear maps. -/
theorem of_projected_equations {a b : ℕ}
    (heq : Generically (fun T : Tensor (format a b) => ProjectedEquationsComplete T 2))
    (hrank : Generically (fun T : Tensor (format a b) =>
      (exceptional a b → projectionDefect T = codimensionFormula a b) ∧
      (¬ exceptional a b → projectionDefect T = 0))) :
    Generically (fun T : Tensor (format a b) =>
      (exceptional a b → Module.finrank ℂ (criticalSpace T) =
        Module.finrank ℂ (singularSpan T) + codimensionFormula a b) ∧
      (¬ exceptional a b → singularSpan T = criticalSpace T)) := by
  refine ((generic_third_contraction a b).and (heq.and hrank)).mono ?_
  rintro T ⟨hb,hv,he,hn⟩
  have hd := defect_add_intersection T 2 (fun x hx => hb x (hx.1 0) (hx.1 1)) hv
  have hle := Submodule.finrank_mono (singularSpan_le_criticalSpace T)
  constructor
  · intro hx
    have hr := he hx
    unfold projectionDefect at hr
    omega
  · intro hx
    apply Submodule.eq_of_le_of_finrank_eq (singularSpan_le_criticalSpace T)
    have hr := hn hx
    unfold projectionDefect at hr
    omega

end Arxiv260522118

/-! ### Module: RankPart.lean -/

namespace Arxiv260522118Rank

section KernelFrames

open Arxiv260522118 MvPolynomial
open scoped BigOperators Matrix

theorem exists_good {ι : Type} {P : (ι → ℂ) → Prop} (h : Generically P) :
    ∃ x, P x := by
  obtain ⟨p, hp, himp⟩ := h
  by_contra! hbad
  apply hp
  apply MvPolynomial.funext
  intro t
  simpa using not_imp_not.mpr (himp t) (hbad t)

theorem generic_in_coordinates {ι κ : Type} (e : ι → κ) (he : Function.Injective e)
    {P : (ι → ℂ) → Prop} (h : Generically P) :
    Generically (fun t => P (t ∘ e)) := by
  obtain ⟨p, hp, himp⟩ := h
  refine ⟨rename e p, ?_, fun t ht => himp _ (by rwa [eval_rename] at ht)⟩
  exact fun hz => hp (rename_injective e he (hz.trans (map_zero _).symm))

theorem generic_substitute {ι κ : Type} {P : (ι → ℂ) → Prop}
    (p : MvPolynomial ι ℂ) (h : ∀ t, eval t p ≠ 0 → P t)
    (f : ι → MvPolynomial κ ℂ) (t₀ : κ → ℂ)
    (hn : eval (fun i => eval t₀ (f i)) p ≠ 0) :
    Generically (fun t => P (fun i => eval t (f i))) := by
  have he (t : κ → ℂ) : eval t (bind₁ f p) = eval (fun i => eval t (f i)) p :=
    aeval_bind₁ t f p
  refine ⟨bind₁ f p, ?_, fun t ht => h _ (he t ▸ ht)⟩
  intro hz
  apply hn
  rw [← he, hz, map_zero]

theorem generic_det {ι : Type} [Fintype ι] [DecidableEq ι] :
    Generically (fun t : ι × ι → ℂ => (Matrix.of fun i j => t (i,j)).det ≠ 0) := by
  let U : Matrix ι ι (MvPolynomial (ι × ι) ℂ) := Matrix.of fun i j => X (i,j)
  have he (t : ι × ι → ℂ) : eval t U.det = (Matrix.of fun i j => t (i,j)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact eval_X _
  refine ⟨U.det, ?_, fun t ht hz => ht ((he t).trans hz)⟩
  intro hz
  have hn := he (fun z => (1 : Matrix ι ι ℂ) z.1 z.2)
  change eval _ U.det = (1 : Matrix ι ι ℂ).det at hn
  simp [hz] at hn

section Complement

variable {δ κ : Type} [Fintype δ] [Fintype κ] [DecidableEq δ] [DecidableEq κ]

private abbrev N (δ κ : Type) := δ ⊕ κ

/-- A full change-of-basis matrix whose first columns parametrize the common kernel
and whose remaining columns pair diagonally with the given functionals. -/
def Adapted (w : κ × N δ κ → ℂ) (A : Matrix (N δ κ) (N δ κ) ℂ) : Prop :=
  A.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ s j,
    ∑ i, w (s,i) * A i j = c * (1 : Matrix (N δ κ) (N δ κ) ℂ) (.inr s) j

theorem generic_adapted {P : (N δ κ × δ → ℂ) → Prop} (h : Generically P) :
    Generically (fun w : κ × N δ κ → ℂ =>
      ∃ A : Matrix (N δ κ) (N δ κ) ℂ, Adapted w A ∧ P (fun z => A z.1 (.inl z.2))) := by
  classical
  let e (z : N δ κ × δ) : N δ κ × N δ κ := (z.1,.inl z.2)
  have hinj : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ eq
    simpa [e] using eq
  obtain ⟨p,hp,hP⟩ := h
  have hnon : Generically (fun t : N δ κ × δ → ℂ => eval t p ≠ 0) :=
    ⟨p,hp,fun _ => id⟩
  obtain ⟨t, hdet, ht⟩ := exists_good (generic_det.and (generic_in_coordinates e hinj hnon))
  let B : Matrix (N δ κ) (N δ κ) ℂ := Matrix.of fun i j => t (i,j)
  change B.det ≠ 0 at hdet
  let G := B⁻¹
  let c := G.det⁻¹
  have hg : G.det ≠ 0 := by simp [G, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hdet]
  have hc : c ≠ 0 := inv_ne_zero hg
  have hinv : c • G.adjugate = B := by
    have hh : G⁻¹ = B := B.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hdet)
    rwa [Matrix.inv_def, Ring.inverse_eq_inv] at hh
  let W := κ × N δ κ
  let U : Matrix (N δ κ) (N δ κ) (MvPolynomial W ℂ) :=
    Matrix.of fun i j => Sum.elim (fun d => C (G (.inl d) j)) (fun s => X (s,j)) i
  let M (w : W → ℂ) := (eval w).mapMatrix U
  let w₀ : W → ℂ := fun z => G (.inr z.1) z.2
  have h₀ : M w₀ = G := by
    ext (i | s) j <;> simp [M, U, w₀]
  let f (z : N δ κ × δ) : MvPolynomial W ℂ := C c * U.adjugate z.1 (.inl z.2)
  have hf (w : W → ℂ) (z : N δ κ × δ) :
      eval w (f z) = (c • (M w).adjugate) z.1 (.inl z.2) := by
    have H := congrFun (congrFun ((eval w).map_adjugate U) z.1) (.inl z.2)
    simp only [f, map_mul, eval_C, Matrix.smul_apply, smul_eq_mul]
    exact congrArg (c * ·) H
  have hgood := generic_substitute p hP f w₀ (by
    simp only [hf, h₀, hinv]
    exact ht)
  have hunit : Generically (fun w : W → ℂ => (M w).det ≠ 0) := by
    refine ⟨U.det, ?_, fun w hw => ?_⟩
    · intro hz
      have hh := (eval w₀).map_det U
      change eval w₀ U.det = (M w₀).det at hh
      rw [hz, map_zero, h₀] at hh
      exact hg hh.symm
    · rwa [RingHom.map_det] at hw
  refine (hunit.and hgood).mono ?_
  rintro w ⟨hw,hq⟩
  let A := c • (M w).adjugate
  refine ⟨A, ⟨?_, c * (M w).det, mul_ne_zero hc hw, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, Matrix.det_adjugate]
    exact mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hw)
  · intro s j
    have heq : M w * A = (c * (M w).det) • 1 := by
      rw [show A = c • (M w).adjugate from rfl, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    have hr (i : N δ κ) : M w (.inr s) i = w (s,i) := eval_X _
    simpa only [Matrix.mul_apply, hr, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun heq (.inr s)) j
  · simpa only [hf] using hq


/-- The basis parametrizes the entire kernel. The row map is onto, and the
parametrization is one-to-one. -/
def IsKernelFrame {γ : Type} [Fintype γ] (W : Matrix κ γ ℂ) (B : Matrix γ δ ℂ) : Prop :=
  Function.Surjective W.mulVec ∧ Function.Injective B.mulVec ∧
    LinearMap.range B.mulVecLin = LinearMap.ker W.mulVecLin

theorem adapted_frame {γ : Type} [Fintype γ] (e : N δ κ ≃ γ)
    (w : γ × κ → ℂ) (A : Matrix (N δ κ) (N δ κ) ℂ)
    (h : Adapted (fun z => w (e z.2,z.1)) A) :
    IsKernelFrame (Matrix.of fun s i => w (i,s)) (A.submatrix e.symm Sum.inl) := by
  classical
  obtain ⟨hdet,c,hc,h⟩ := h
  let W : Matrix κ γ ℂ := Matrix.of fun s i => w (i,s)
  let D : Matrix κ (N δ κ) ℂ := Matrix.of fun s i => w (e i,s)
  let B := A.submatrix e.symm Sum.inl
  have ha := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hrec (v : N δ κ → ℂ) : W.mulVec (A.mulVec v ∘ e.symm) =
      fun s => c * v (.inr s) := by
    have hrs : D * A = c • (1 : Matrix (N δ κ) (N δ κ) ℂ).submatrix Sum.inr id := by
      ext s j
      exact h s j
    funext s
    have he : W.mulVec (A.mulVec v ∘ e.symm) s = D.mulVec (A.mulVec v) s := by
      unfold Matrix.mulVec dotProduct
      rw [← e.sum_comp]
      simp [W, D]
    rw [he, Matrix.mulVec_mulVec, hrs, Matrix.smul_mulVec]
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hcol (z : δ → ℂ) :
      B.mulVec z = A.mulVec (Sum.elim z 0) ∘ e.symm := by
    funext i
    simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  change Function.Surjective W.mulVec ∧ Function.Injective B.mulVec ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨A.mulVec (Sum.elim 0 (fun s => y s / c)) ∘ e.symm, ?_⟩
    rw [hrec]
    funext s
    change c * (y s / c) = y s
    field_simp
  · intro z z' hz
    rw [hcol, hcol] at hz
    have hx := (Equiv.surjective e.symm).injective_comp_right hz
    have hy := Matrix.mulVec_injective_of_isUnit ha hx
    exact funext (fun j => congrFun hy (.inl j))
  · ext x
    change (∃ z, B.mulVec z = x) ↔ W.mulVec x = 0
    constructor
    · rintro ⟨z,rfl⟩
      rw [hcol,hrec]
      funext s
      simp
    · intro hx
      obtain ⟨v,hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr ha) (x ∘ e)
      have hx' : A.mulVec v ∘ e.symm = x := by rw [hv]; funext i; simp
      have hzero (s : κ) : v (.inr s) = 0 := by
        have hh := congrFun ((hrec v).symm.trans (hx' ▸ hx)) s
        exact (mul_eq_zero.mp hh).resolve_left hc
      refine ⟨fun i => v (.inl i), ?_⟩
      rw [hcol, ← hx']
      congr 2
      funext i
      cases i with
      | inl => rfl
      | inr s => exact (hzero s).symm

theorem generic_kernel_frame {γ : Type} [Fintype γ] (e : N δ κ ≃ γ)
    {P : (γ × δ → ℂ) → Prop} (hp : Generically P) :
    Generically (fun w : γ × κ → ℂ => ∃ B : Matrix γ δ ℂ,
      IsKernelFrame (Matrix.of fun s i => w (i,s)) B ∧ P (fun z => B z.1 z.2)) := by
  let f : γ × δ ≃ N δ κ × δ := e.symm.prodCongr (Equiv.refl δ)
  have h₁ := generic_adapted (generic_in_coordinates f f.injective hp)
  let g : κ × N δ κ ≃ γ × κ := (Equiv.prodComm _ _).trans (e.prodCongr (Equiv.refl κ))
  refine (generic_in_coordinates g g.injective h₁).mono ?_
  rintro w ⟨A,hA,hP⟩
  exact ⟨_, adapted_frame e w A hA, hP⟩

end Complement

open OMA.S_arxiv_2605_22118

def tensorIndex (a b : ℕ) : SliceIndex a b ≃ Index (format a b) where
  toFun k := Fin.cons k.1.1 (Fin.cons k.1.2 (Fin.cons k.2 finZeroElim))
  invFun I := ((I 0, I 1), I 2)
  left_inv _ := rfl
  right_inv I := by funext j; fin_cases j <;> rfl

def parameterIndex (a b : ℕ) : Grid a b × Fin (a*b-1) ≃ ParamCoord a b :=
  ((finProdFinEquiv (m := a+1) (n := b+1)).prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- A generic condition on the entries of a plane basis holds for some basis
of the common kernel of the slices of a generic tensor. -/
theorem tensor_kernel_transfer (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    {P : (ParamCoord a b → ℂ) → Prop} (hp : Generically P) :
    Generically (fun T : Tensor (format a b) => ∃ B : Matrix (Grid a b) (Fin (a*b-1)) ℂ,
      IsKernelFrame (Matrix.of fun s i => T (tensorIndex a b (i,s))) B ∧
      P (fun k => B ((parameterIndex a b).symm k).1 ((parameterIndex a b).symm k).2)) := by
  let e : (Fin (a*b-1) ⊕ Fin (a+b+2)) ≃ Grid a b := Fintype.equivOfCardEq (by
    simp only [Grid, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hn : 0 < a*b := Nat.mul_pos (by omega) (by omega)
    rw [Nat.add_mul, Nat.mul_add]
    omega)
  let f := (parameterIndex a b).symm
  have h := generic_kernel_frame e (generic_in_coordinates f f.injective hp)
  exact generic_in_coordinates (tensorIndex a b) (tensorIndex a b).injective h


end KernelFrames

section CriticalForms

open OMA.S_arxiv_2605_22118 Arxiv260522118 Function
open scoped BigOperators

variable {d : Fin 3 → ℕ}

abbrev Pair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev Ang (d : Fin 3 → ℕ) := Pair (d 0) ⊕ Pair (d 1)

noncomputable def criticalForm (T : Tensor d) (i : Fin 3) (p q : Fin (d i)) :
    Module.Dual ℂ (Tensor d) :=
  ∑ I : Index d, if I i = p then
    T I • LinearMap.proj (update I i q) - T (update I i q) • LinearMap.proj I else 0

theorem criticalForm_apply (T U : Tensor d) (i : Fin 3) (p q : Fin (d i)) :
    criticalForm T i p q U =
      ∑ I : Index d, if I i = p then T I * U (update I i q) - T (update I i q) * U I else 0 := by
  simp [criticalForm, LinearMap.sum_apply, apply_ite (fun f : Module.Dual ℂ (Tensor d) => f U)]

noncomputable def pairForm (T : Tensor d) (i : Fin 3) (p : Pair (d i)) :=
  criticalForm T i p.val.1 p.val.2

noncomputable def angularForm (T : Tensor d) : Ang d → Module.Dual ℂ (Tensor d) :=
  Sum.elim (pairForm T 0) (pairForm T 1)

theorem projection_eval_form (T : Tensor d) (k i : Fin 3) (p q : Fin (d i))
    (x : VectorTuple d) :
    MvPolynomial.eval (fun s : TupleCoord d => x s.1 s.2)
      (projectionMap T k (criticalForm T i p q)) =
    contraction T (graphTuple T k x) i p * graphTuple T k x i q -
    contraction T (graphTuple T k x) i q * graphTuple T k x i p := by
  change MvPolynomial.aeval _ (projectedPullback _ _ _) = _
  rw [eval_projectedPullback, criticalForm_apply, critical_equation_decomposable]

theorem same_axis_projection (T : Tensor d) (k : Fin 3) (p q : Fin (d k)) :
    projectionMap T k (criticalForm T k p q) = 0 := by
  apply MvPolynomial.funext
  intro u
  let x : VectorTuple d := fun i j => u ⟨i,j⟩
  have he (r : Fin (d k)) : contraction T (graphTuple T k x) k r = contraction T x k r := by
    unfold contraction
    apply Finset.sum_congr rfl
    intro I _
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    exact congrFun (update_of_ne (Finset.mem_erase.mp hj).1 _ _) _
  change MvPolynomial.eval (fun s : TupleCoord d => x s.1 s.2) _ = _
  rw [projection_eval_form, he, he]
  simp [graphTuple, mul_comm]

noncomputable def thirdRelations (T : Tensor d) :=
  Submodule.span ℂ (Set.range (pairForm T 2))

theorem critical_annihilator (T : Tensor d) :
    (criticalSpace T).dualAnnihilator =
      Submodule.span ℂ (Set.range (Sum.elim (angularForm T) (pairForm T 2))) := by
  let F := Sum.elim (angularForm T) (pairForm T 2)
  have he : criticalSpace T = ⨅ k, LinearMap.ker (F k) := by
    ext U
    rw [Submodule.mem_iInf]
    constructor
    · intro h k
      rcases k with (p | p) | p <;> change criticalForm T _ _ _ U = 0 <;>
        rw [criticalForm_apply] <;> exact h _ _ _ p.property
    · intro h i p q hpq
      rw [← criticalForm_apply]
      fin_cases i
      · exact h (.inl (.inl ⟨(p,q),hpq⟩))
      · exact h (.inl (.inr ⟨(p,q),hpq⟩))
      · exact h (.inr ⟨(p,q),hpq⟩)
  apply le_antisymm
  · intro f hf
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    rw [← he]
    intro u hu
    exact ((Submodule.mem_dualAnnihilator _).mp hf) u hu
  · apply Submodule.span_le.mpr
    rintro f ⟨i,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
    intro U hU
    rw [he, Submodule.mem_iInf] at hU
    exact hU i

theorem critical_inter_ker (T : Tensor d)
    (hi : LinearIndependent ℂ (fun k => projectionMap T 2 (angularForm T k))) :
    (criticalSpace T).dualAnnihilator ⊓ LinearMap.ker (projectionMap T 2) =
      thirdRelations T := by
  classical
  rw [critical_annihilator]
  let F := Sum.elim (angularForm T) (pairForm T 2)
  have hz (k : Pair (d 2)) : projectionMap T 2 (F (.inr k)) = 0 :=
    same_axis_projection _ _ _ _
  apply le_antisymm
  · rintro f ⟨hf,hk⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
    change ∑ i, c i • F i = f at hc
    have hh := congrArg (projectionMap T 2) hc
    rw [map_sum, Fintype.sum_sum_type] at hh
    simp only [map_smul, hz, smul_zero, Finset.sum_const_zero, add_zero,
      (show projectionMap T 2 f = 0 from hk)] at hh
    have h₀ := Fintype.linearIndependent_iff.mp hi (fun k => c (.inl k)) hh
    rw [← hc, Fintype.sum_sum_type]
    simp only [h₀, zero_smul, Finset.sum_const_zero, zero_add]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro f ⟨k,rfl⟩
    exact ⟨Submodule.subset_span ⟨Sum.inr k,rfl⟩, hz k⟩

end CriticalForms

section AngularIndependence

open OMA.S_arxiv_2605_22118 Arxiv260522118 Function
open scoped BigOperators

section AngularWitness

variable {a b : ℕ}

private abbrev Ax (a b : ℕ) := Fin (a+1) ⊕ Fin (b+1)

private def sliceAxis (a b : ℕ) : Ax a b ≃ Fin (a+b+2) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def edge : Ax a b → Grid a b := Sum.elim (fun p => (p,0)) (fun q => (0,q))
private def weight : Ax a b → ℂ := Sum.elim (fun p => (p.val : ℂ)) (fun q => (q.val : ℂ))
private def edgeIndex (s : Ax a b) := tensorIndex a b (edge s, sliceAxis a b s)
private noncomputable def starTensor (a b : ℕ) : Tensor (format a b) :=
  fun I => ∑ s : Ax a b, if edgeIndex s = I then weight s else 0

private theorem contract_star (x : VectorTuple (format a b)) (k : Fin 3)
    (p : Fin (format a b k)) :
    contraction (starTensor a b) x k p =
      ∑ s : Ax a b, if edgeIndex s k = p then
        weight s * ∏ j ∈ Finset.univ.erase k, x j (edgeIndex s j) else 0 := by
  classical
  unfold contraction starTensor
  simp_rw [Finset.sum_mul]
  have hs (I : Index (format a b)) :
      (if I k = p then ∑ s : Ax a b, (if edgeIndex s = I then weight s else 0) *
        ∏ j ∈ Finset.univ.erase k, x j (I j) else 0) =
      ∑ s : Ax a b, if edgeIndex s = I then
        (if I k = p then weight s * ∏ j ∈ Finset.univ.erase k, x j (I j) else 0) else 0 := by
    by_cases h : I k = p <;> simp [h, ite_mul]
  simp_rw [hs]
  rw [Finset.sum_comm]
  simp

private theorem graph_star_z (x : VectorTuple (format a b)) (s : Ax a b) :
    graphTuple (starTensor a b) 2 x 2 (sliceAxis a b s) =
      weight s * (x 0 (edge s).1 * x 1 (edge s).2) := by
  rw [graphTuple, update_self, contract_star x 2 (sliceAxis a b s)]
  have he : Finset.univ.erase (2 : Fin 3) = {0,1} := by decide
  change (∑ t : Ax a b, if sliceAxis a b t = sliceAxis a b s then _ else _) = _
  simp [he, edgeIndex, tensorIndex]
  exact Or.inl rfl

private def rowScore (y : Fin (b+1) → ℂ) (i : Fin (a+1)) :=
  ∑ s : Ax a b, if (edge s).1 = i then weight s ^ 2 * y (edge s).2 ^ 2 else 0
private def colScore (x : Fin (a+1) → ℂ) (j : Fin (b+1)) :=
  ∑ s : Ax a b, if (edge s).2 = j then weight s ^ 2 * x (edge s).1 ^ 2 else 0

private theorem grad_x (x : VectorTuple (format a b)) (i : Fin (a+1)) :
    contraction (starTensor a b) (graphTuple (starTensor a b) 2 x) 0 i =
      x 0 i * rowScore (x 1) i := by
  classical
  rw [contract_star _ 0 i]
  unfold rowScore
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have he : Finset.univ.erase (0 : Fin 3) = {1,2} := by decide
  rw [he, Finset.prod_insert (by decide), Finset.prod_singleton]
  change (if (edge s).1 = i then weight s * (graphTuple _ 2 x 1 (edge s).2 *
    graphTuple _ 2 x 2 (sliceAxis a b s)) else 0) = _
  rw [graph_star_z]
  by_cases h : (edge s).1 = i <;> simp [h, graphTuple]
  ring

private theorem grad_y (x : VectorTuple (format a b)) (j : Fin (b+1)) :
    contraction (starTensor a b) (graphTuple (starTensor a b) 2 x) 1 j =
      x 1 j * colScore (x 0) j := by
  classical
  rw [contract_star _ 1 j]
  unfold colScore
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have he : Finset.univ.erase (1 : Fin 3) = {0,2} := by decide
  rw [he, Finset.prod_insert (by decide), Finset.prod_singleton]
  change (if (edge s).2 = j then weight s * (graphTuple _ 2 x 0 (edge s).1 *
    graphTuple _ 2 x 2 (sliceAxis a b s)) else 0) = _
  rw [graph_star_z]
  by_cases h : (edge s).2 = j <;> simp [h, graphTuple]
  ring

private def origin {n : ℕ} (i : Fin (n+1)) : ℂ := if i = 0 then 1 else 0

private theorem row_at_origin (i : Fin (a+1)) :
    rowScore (origin (n := b)) i = (i.val : ℂ)^2 := by
  classical
  simp [rowScore, Fintype.sum_sum_type, edge, weight, origin]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : t = 0 <;> simp [h]

private theorem col_at_origin (j : Fin (b+1)) :
    colScore (origin (n := a)) j = (j.val : ℂ)^2 := by
  classical
  simp [colScore, Fintype.sum_sum_type, edge, weight, origin]
  apply Finset.sum_eq_zero
  intro t _
  by_cases h : t = 0 <;> simp [h]

private def pairVector {n : ℕ} (k : Pair n) (i : Fin n) : ℂ :=
  if i = k.val.1 ∨ i = k.val.2 then 1 else 0

private theorem pairVector_test {n : ℕ} (k l : Pair n) :
    pairVector k l.val.1 * pairVector k l.val.2 = if k = l then 1 else 0 := by
  have hk := k.property
  have hl := l.property
  by_cases he : k = l
  · subst l
    simp [pairVector]
  · have hn : ¬ (l.val.1 = k.val.1 ∨ l.val.1 = k.val.2) ∨
        ¬ (l.val.2 = k.val.1 ∨ l.val.2 = k.val.2) := by
      by_contra! h
      obtain ⟨h₁ | h₁,h₂ | h₂⟩ := h <;> first | omega | exact he (Subtype.ext (Prod.ext h₁.symm h₂.symm))
    rcases hn with h | h <;> simp [pairVector, h, he]

private theorem origin_test {n : ℕ} (l : Pair (n+1)) :
    origin l.val.1 * origin l.val.2 = 0 := by
  have h := l.property
  have hn : l.val.1 ≠ 0 ∨ l.val.2 ≠ 0 := by omega
  rcases hn with h | h <;> simp [origin, h]

private def sample (k : Ang (format a b)) : VectorTuple (format a b) :=
  Fin.cons (Sum.elim pairVector (fun _ => origin) k)
    (Fin.cons (Sum.elim (fun _ => origin) pairVector k) (Fin.cons 0 finZeroElim))

private def diff {n : ℕ} (p : Pair n) : ℂ := (p.val.1.val : ℂ)^2 - (p.val.2.val : ℂ)^2

private theorem diff_ne {n : ℕ} (p : Pair n) : diff p ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have hn : p.val.1.val ^ 2 = p.val.2.val ^ 2 := by exact_mod_cast he
  have hl : p.val.1.val < p.val.2.val := p.property
  nlinarith

theorem angular_sample_star (k l : Ang (format a b)) :
    MvPolynomial.eval (fun s : TupleCoord (format a b) => sample k s.1 s.2)
      (projectionMap (starTensor a b) 2 (angularForm (starTensor a b) l)) =
    if k = l then Sum.elim diff diff k else 0 := by
  have hx (p : Pair (a+1)) :
      MvPolynomial.eval (fun s : TupleCoord (format a b) => sample k s.1 s.2)
        (projectionMap (starTensor a b) 2 (pairForm (starTensor a b) 0 p)) =
      (sample k 0 p.val.1 * sample k 0 p.val.2) *
        (rowScore (sample k 1) p.val.1 - rowScore (sample k 1) p.val.2) := by
    erw [projection_eval_form _ 2 0 p.val.1 p.val.2 (sample k), grad_x _ p.val.1, grad_x _ p.val.2]
    simp [graphTuple]
    ring
  have hy (p : Pair (b+1)) :
      MvPolynomial.eval (fun s : TupleCoord (format a b) => sample k s.1 s.2)
        (projectionMap (starTensor a b) 2 (pairForm (starTensor a b) 1 p)) =
      (sample k 1 p.val.1 * sample k 1 p.val.2) *
        (colScore (sample k 0) p.val.1 - colScore (sample k 0) p.val.2) := by
    erw [projection_eval_form _ 2 1 p.val.1 p.val.2 (sample k), grad_y _ p.val.1, grad_y _ p.val.2]
    simp [graphTuple]
    ring
  cases l with
  | inl l =>
    erw [hx l]
    cases k with
    | inl k =>
      change pairVector k _ * pairVector k _ * (rowScore origin _ - rowScore origin _) = _
      rw [pairVector_test k l, row_at_origin, row_at_origin]
      by_cases h : k = l <;> simp_all [diff]
    | inr k =>
      change origin _ * origin _ * _ = _
      rw [origin_test l]
      simp
  | inr l =>
    change MvPolynomial.eval _ (projectionMap _ _ (pairForm _ 1 l)) = _
    erw [hy l]
    cases k with
    | inl k =>
      change origin _ * origin _ * _ = _
      rw [origin_test l]
      simp
    | inr k =>
      change pairVector k _ * pairVector k _ * (colScore origin _ - colScore origin _) = _
      rw [pairVector_test k l, col_at_origin, col_at_origin]
      by_cases h : k = l <;> simp_all [diff]

end AngularWitness

section GenericAngular

variable {d : Fin 3 → ℕ}

private noncomputable def tensorContract (y : (i : Fin 3) → Fin (d i) → MvPolynomial (Index d) ℂ)
    (k : Fin 3) (p : Fin (d k)) :=
  ∑ I : Index d, if I k = p then
    MvPolynomial.X I * ∏ j ∈ Finset.univ.erase k, y j (I j) else 0

private theorem eval_tensorContract (T : Tensor d)
    (y : (i : Fin 3) → Fin (d i) → MvPolynomial (Index d) ℂ) (k : Fin 3) (p : Fin (d k)) :
    MvPolynomial.eval T (tensorContract y k p) =
      contraction T (fun i j => MvPolynomial.eval T (y i j)) k p := by
  simp [tensorContract, contraction, apply_ite (MvPolynomial.eval T)]

private noncomputable def gr (x : VectorTuple d) :=
  let y (i : Fin 3) (j : Fin (d i)) : MvPolynomial (Index d) ℂ := MvPolynomial.C (x i j)
  update y 2 (tensorContract y 2)

private theorem gr_eval (T : Tensor d) (x : VectorTuple d) (i : Fin 3) (j : Fin (d i)) :
    MvPolynomial.eval T (gr x i j) = graphTuple T 2 x i j := by
  by_cases h : i = 2
  · subst i
    simp [gr, graphTuple, eval_tensorContract]
  · simp [gr, graphTuple, update_of_ne h]

private noncomputable def angularEntry (x : VectorTuple d) (i : Fin 3) (p : Pair (d i)) :=
  tensorContract (gr x) i p.val.1 * gr x i p.val.2 -
  tensorContract (gr x) i p.val.2 * gr x i p.val.1

private noncomputable def angularMatrix (v : Ang d → VectorTuple d) :
    Matrix (Ang d) (Ang d) (MvPolynomial (Index d) ℂ) :=
  Matrix.of fun k => Sum.elim (angularEntry (v k) 0) (angularEntry (v k) 1)

private theorem angularMatrix_eval (T : Tensor d) (v : Ang d → VectorTuple d) (k l : Ang d) :
    (MvPolynomial.eval T).mapMatrix (angularMatrix v) k l =
      MvPolynomial.eval (fun s : TupleCoord d => v k s.1 s.2)
        (projectionMap T 2 (angularForm T l)) := by
  rcases l with l | l <;>
    change MvPolynomial.eval T (angularEntry (v k) _ l) =
      MvPolynomial.eval _ (projectionMap T 2 (criticalForm T _ _ _)) <;>
    rw [projection_eval_form] <;> simp [angularEntry, eval_tensorContract, gr_eval]

theorem generic_independent_angular (a b : ℕ) :
    Generically (fun T : Tensor (format a b) =>
      LinearIndependent ℂ (fun k => projectionMap T 2 (angularForm T k))) := by
  classical
  let v : Ang (format a b) → VectorTuple (format a b) := sample
  let A := angularMatrix v
  have he : (MvPolynomial.eval (starTensor a b)).mapMatrix A =
      Matrix.diagonal (Sum.elim diff diff : Ang (format a b) → ℂ) := by
    ext k l
    simpa [Matrix.diagonal_apply, A, v, angularMatrix_eval] using angular_sample_star k l
  have hn : A.det ≠ 0 := by
    intro hz
    have hh := (MvPolynomial.eval (starTensor a b)).map_det A
    rw [he, hz, map_zero, Matrix.det_diagonal] at hh
    apply Finset.prod_ne_zero_iff.mpr _ hh.symm
    rintro (k | k) _
    all_goals exact diff_ne k
  refine ⟨A.det, hn, ?_⟩
  intro T ht
  let M := (MvPolynomial.eval T).mapMatrix A
  have hu : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (by
    rwa [← RingHom.map_det]))
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hm : M.mulVec c = 0 := by
    funext k
    have hh := congrArg (MvPolynomial.eval (fun s : TupleCoord (format a b) => v k s.1 s.2)) hc
    simp only [map_sum, map_zero, MvPolynomial.smul_eval] at hh
    simpa only [M, A, Matrix.mulVec, dotProduct, angularMatrix_eval, mul_comm, Pi.zero_apply] using hh
  have hz : c = 0 := Matrix.mulVec_injective_of_isUnit hu (by simpa using hm)
  exact congrFun hz i

theorem generic_critical_inter_ker (a b : ℕ) :
    Generically (fun T : Tensor (format a b) =>
      (criticalSpace T).dualAnnihilator ⊓ LinearMap.ker (projectionMap T 2) = thirdRelations T) :=
  (generic_independent_angular a b).mono fun T => critical_inter_ker T

end GenericAngular

end AngularIndependence

section ThirdFactor

open OMA.S_arxiv_2605_22118 Arxiv260522118 Function
open scoped BigOperators

variable {a b : ℕ}

noncomputable def sliceMatrix (T : Tensor (format a b)) : Matrix (Fin (format a b 2)) (Grid a b) ℂ :=
  Matrix.of fun s g => T (tensorIndex a b (g,s))

private def sliceTest (q : Fin (format a b 2)) (z : Grid a b → ℂ) : Tensor (format a b) :=
  fun I => if I 2 = q then z (I 0,I 1) else 0

private theorem update_last (g : Grid a b) (p q : Fin (format a b 2)) :
    update (tensorIndex a b (g,p)) 2 q = tensorIndex a b (g,q) := by
  funext k
  fin_cases k <;> rfl

private theorem pair_on_test (T : Tensor (format a b)) (q : Fin (format a b 2)) (z : Grid a b → ℂ)
    (k : Pair (format a b 2)) :
    pairForm T 2 k (sliceTest q z) =
      (if k.val.2 = q then (sliceMatrix T).mulVec z k.val.1 else 0) -
      (if k.val.1 = q then (sliceMatrix T).mulVec z k.val.2 else 0) := by
  classical
  rw [pairForm, criticalForm_apply, ← (tensorIndex a b).sum_comp, Fintype.sum_prod_type]
  change (∑ g : Grid a b, ∑ s : Fin (format a b 2), if s = k.val.1 then _ else 0) = _
  simp only [Finset.sum_ite_eq', update_last]
  have htest (g : Grid a b) (s : Fin (format a b 2)) :
      sliceTest q z (tensorIndex a b (g,s)) = (if s = q then z g else 0) := rfl
  simp only [htest]
  by_cases h₁ : k.val.1 = q <;> by_cases h₂ : k.val.2 = q <;>
    simp [sliceMatrix, Matrix.mulVec, dotProduct, h₁, h₂]

theorem third_independent (T : Tensor (format a b)) (hs : Function.Surjective (sliceMatrix T).mulVec) :
    LinearIndependent ℂ (pairForm T 2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  obtain ⟨z,hz⟩ := hs (Pi.single k.val.1 1)
  have he (l : Pair (format a b 2)) : pairForm T 2 l (sliceTest k.val.2 z) =
      if l = k then 1 else 0 := by
    erw [pair_on_test T k.val.2 z l, hz]
    have hk := k.property
    have hl := l.property
    by_cases h : l = k
    · subst l
      simp [ne_of_lt hk]
    · have h₁ : l.val.2 = k.val.2 → l.val.1 ≠ k.val.1 :=
        fun hx hy => h (Subtype.ext (Prod.ext hy hx))
      have h₂ : l.val.1 = k.val.2 → l.val.2 ≠ k.val.1 := by omega
      by_cases hj : l.val.2 = k.val.2 <;> by_cases hi : l.val.1 = k.val.2 <;>
        simp_all
  have hh := LinearMap.congr_fun hc (sliceTest k.val.2 z)
  simpa [LinearMap.sum_apply, he, mul_ite] using hh

theorem third_finrank (T : Tensor (format a b)) (hs : Function.Surjective (sliceMatrix T).mulVec) :
    Module.finrank ℂ (thirdRelations T) = Fintype.card (Pair (a+b+2)) :=
  finrank_span_eq_card (third_independent T hs)

end ThirdFactor

section KernelDimension

open OMA.S_arxiv_2605_22118 Arxiv260522118

theorem generic_defect_eq_kernel_minus_pairs (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Generically (fun T : Tensor (format a b) =>
      projectionDefect T = Module.finrank ℂ (LinearMap.ker (projectionMap T 2)) -
        Fintype.card (Pair (a+b+2))) := by
  have hall : Generically (fun _ : ParamCoord a b → ℂ => True) :=
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  refine ((generic_critical_inter_ker a b).and (tensor_kernel_transfer a b ha hb hall)).mono ?_
  rintro T ⟨hi,B,hB,_⟩
  rw [projectionDefect, hi, third_finrank T hB.1]

end KernelDimension

section BilinearForms

open OMA.S_arxiv_2605_22118 Arxiv260522118 Function
open scoped BigOperators

section Bilinear

variable {E Z : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup Z] [Module ℂ Z]

noncomputable def squareAlong (W : E →ₗ[ℂ] Z) :
    (E →ₗ[ℂ] Module.Dual ℂ Z) →ₗ[ℂ] QuadraticForm ℂ E where
  toFun F := LinearMap.BilinMap.toQuadraticMap (F.compl₂ W)
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

theorem squareAlong_apply (W : E →ₗ[ℂ] Z) (F : E →ₗ[ℂ] Module.Dual ℂ Z) (x : E) :
    squareAlong W F x = F x (W x) := rfl

theorem mem_range_squareAlong (W : E →ₗ[ℂ] Z) (hs : Surjective W) (Q : QuadraticForm ℂ E) :
    Q ∈ LinearMap.range (squareAlong W) ↔ ∀ x, W x = 0 → Q x = 0 := by
  constructor
  · rintro ⟨F,rfl⟩ x hx
    rw [squareAlong_apply, hx, map_zero]
  · intro h
    obtain ⟨S,hS⟩ := W.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
    have hsec (z : Z) : W (S z) = z := LinearMap.congr_fun hS z
    let B := QuadraticMap.associated (R := ℂ) Q
    have hdiag (x : E) : B x x = Q x := Q.associated_eq_self_apply ℂ x
    have hsym (x y : E) : B x y = B y x := QuadraticMap.associated_isSymm ℂ Q x y
    refine ⟨2 • B.compl₂ S - B.compl₁₂ (S.comp W) S, ?_⟩
    ext x
    have hzero := h (x - S (W x)) (by simp [hsec])
    rw [← hdiag] at hzero
    simp only [map_sub, LinearMap.sub_apply, hsym (S (W x)) x] at hzero
    change (2 : ℕ) • B x (S (W x)) - B (S (W x)) (S (W x)) = Q x
    rw [← hdiag, two_nsmul]
    linear_combination -hzero

theorem skew_squareAlong (W : E →ₗ[ℂ] Z) {F : E →ₗ[ℂ] Module.Dual ℂ Z}
    (h : squareAlong W F = 0) (x y : E) : F x (W y) = -F y (W x) := by
  have hh (t : E) : F t (W t) = 0 := congrArg (fun Q : QuadraticForm ℂ E => Q t) h
  have hxy := hh (x+y)
  simp only [map_add, LinearMap.add_apply, hh] at hxy
  linear_combination hxy

end Bilinear

variable {a b : ℕ}

private abbrev E (a b : ℕ) := Grid a b → ℂ
private abbrev Z (a b : ℕ) := Fin (a+b+2) → ℂ

private def gridProduct (x : E a b) (z : Z a b) : Tensor (format a b) :=
  fun I => x (I 0,I 1) * z (I 2)

noncomputable def functionalBilin (f : Module.Dual ℂ (Tensor (format a b))) :
    E a b →ₗ[ℂ] Module.Dual ℂ (Z a b) where
  toFun x := {
    toFun := fun z => f (gridProduct x z)
    map_add' := fun u v => by
      rw [← map_add]
      congr 1
      funext I
      exact mul_add _ _ _
    map_smul' := fun c z => by
      rw [RingHom.id_apply, ← map_smul]
      congr 1
      funext I
      change _ * (c * _) = c * (_ * _)
      ring }
  map_add' u v := by
    apply LinearMap.ext
    intro z
    change f (gridProduct (u+v) z) = f (gridProduct u z) + f (gridProduct v z)
    rw [← map_add]
    congr 1
    funext I
    exact add_mul _ _ _
  map_smul' c u := by
    apply LinearMap.ext
    intro z
    change f (gridProduct (c • u) z) = c • f (gridProduct u z)
    rw [← map_smul]
    congr 1
    funext I
    change (c * _) * _ = c * (_ * _)
    ring

private noncomputable def fromBilin (F : E a b →ₗ[ℂ] Module.Dual ℂ (Z a b)) :
    Module.Dual ℂ (Tensor (format a b)) :=
  ∑ I : Index (format a b),
    F (Pi.single (I 0,I 1) 1) (Pi.single (I 2) 1) • LinearMap.proj I

private theorem product_single (g : Grid a b) (s : Fin (a+b+2)) :
    gridProduct (a := a) (b := b) (Pi.single g 1) (Pi.single s 1) =
      Pi.single (tensorIndex a b (g,s)) 1 := by
  classical
  funext I
  obtain ⟨⟨h,t⟩,rfl⟩ := (tensorIndex a b).surjective I
  change (Pi.single g 1 : E a b) h * (Pi.single s 1 : Z a b) t = _
  by_cases hh : h = g <;> by_cases ht : t = s <;>
    simp [Prod.ext_iff, hh, ht] at *


noncomputable def dualBilinEquiv : Module.Dual ℂ (Tensor (format a b)) ≃ₗ[ℂ]
    (E a b →ₗ[ℂ] Module.Dual ℂ (Z a b)) where
  toFun := functionalBilin
  invFun := fromBilin
  left_inv f := by
    apply (Pi.basisFun ℂ _).ext
    intro I
    obtain ⟨⟨g,s⟩,rfl⟩ := (tensorIndex a b).surjective I
    rw [Pi.basisFun_apply]
    simp only [fromBilin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    exact congrArg f (product_single g s)
  right_inv F := by
    apply (Pi.basisFun ℂ _).ext
    intro g
    apply (Pi.basisFun ℂ _).ext
    intro s
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    change fromBilin F (gridProduct _ _) = _
    rw [product_single]
    simp [fromBilin, LinearMap.sum_apply, Pi.single_apply, mul_ite]
    rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

end BilinearForms

section QuadricsOnTheKernel

open OMA.S_arxiv_2605_22118 Arxiv260522118 Function
open scoped BigOperators

variable {a b : ℕ}

noncomputable def tensorQuad (T : Tensor (format a b)) :=
  (squareAlong (sliceMatrix T).mulVecLin).comp
    (dualBilinEquiv (a := a) (b := b)).toLinearMap

def productPoint (x : Fin (a+1) → ℂ) (y : Fin (b+1) → ℂ) : Grid a b → ℂ :=
  fun g => x g.1 * y g.2

private theorem contract_slice (T : Tensor (format a b)) (x : VectorTuple (format a b))
    (s : Fin (format a b 2)) : contraction T x 2 s =
      (sliceMatrix T).mulVec (productPoint (x 0) (x 1)) s := by
  unfold contraction
  rw [← (tensorIndex a b).sum_comp, Fintype.sum_prod_type]
  have he : Finset.univ.erase (2 : Fin 3) = {0,1} := by decide
  simp only [he, Finset.prod_insert (show (0 : Fin 3) ∉ ({1} : Finset _) by decide),
    Finset.prod_singleton]
  change (∑ g : Grid a b, ∑ k : Fin (format a b 2), if k = s then
    T (tensorIndex a b (g,k)) * (x 0 g.1 * x 1 g.2) else 0) = _
  simp [sliceMatrix, Matrix.mulVec, dotProduct, productPoint]

theorem tensorQuad_eval_product (T : Tensor (format a b)) (f : Module.Dual ℂ (Tensor (format a b)))
    (x : VectorTuple (format a b)) :
    tensorQuad T f (productPoint (x 0) (x 1)) =
      MvPolynomial.eval (fun s : TupleCoord (format a b) => x s.1 s.2) (projectionMap T 2 f) := by
  change _ = MvPolynomial.aeval _ (projectedPullback _ _ _)
  rw [eval_projectedPullback]
  apply congrArg f
  funext I
  change x 0 (I 0) * x 1 (I 1) * (sliceMatrix T).mulVec (productPoint (x 0) (x 1)) (I 2) =
    ∏ k : Fin 3, graphTuple T 2 x k (I k)
  simp [Fin.prod_univ_three, graphTuple, contract_slice, mul_assoc]

theorem ker_projection_iff (T : Tensor (format a b)) (f : Module.Dual ℂ (Tensor (format a b))) :
    f ∈ LinearMap.ker (projectionMap T 2) ↔ ∀ x y, tensorQuad T f (productPoint x y) = 0 := by
  change projectionMap T 2 f = 0 ↔ _
  constructor
  · intro hf x y
    let u : VectorTuple (format a b) := Fin.cons x (Fin.cons y (Fin.cons 0 finZeroElim))
    change tensorQuad T f (productPoint (u 0) (u 1)) = 0
    rw [tensorQuad_eval_product, hf, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro u
    exact (tensorQuad_eval_product T f (fun i j => u ⟨i,j⟩)).symm.trans (h _ _)

def restrictedSegreQuadrics (L : Submodule ℂ (Grid a b → ℂ)) :
    Submodule ℂ (QuadraticForm ℂ (Grid a b → ℂ)) where
  carrier := {Q | (∀ z ∈ L, Q z = 0) ∧ ∀ x y, Q (productPoint x y) = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' hu hv := ⟨fun z hz => by simp [hu.1 z hz, hv.1 z hz],
    fun x y => by simp [hu.2 x y, hv.2 x y]⟩
  smul_mem' r _ hu := ⟨fun z hz => by simp [hu.1 z hz],fun x y => by simp [hu.2 x y]⟩

theorem map_projection_kernel (T : Tensor (format a b))
    (hs : Surjective (sliceMatrix T).mulVec) :
    (LinearMap.ker (projectionMap T 2)).map (tensorQuad T) =
      restrictedSegreQuadrics (LinearMap.ker (sliceMatrix T).mulVecLin) := by
  ext Q
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨(mem_range_squareAlong _ hs _).mp ⟨_,rfl⟩, (ker_projection_iff T f).mp hf⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨F,hF⟩ := (mem_range_squareAlong _ hs _).mpr h₁
    let f := dualBilinEquiv.symm F
    have he : tensorQuad T f = Q := by
      change squareAlong _ (dualBilinEquiv f) = Q
      rwa [show dualBilinEquiv f = F from dualBilinEquiv.apply_symm_apply _]
    exact ⟨f,(ker_projection_iff T f).mpr (by simpa only [he] using h₂),he⟩

theorem tensorQuad_ker_le (T : Tensor (format a b)) (hs : Surjective (sliceMatrix T).mulVec) :
    Module.finrank ℂ (LinearMap.ker (tensorQuad T)) ≤ Fintype.card (Pair (a+b+2)) := by
  let W := (sliceMatrix T).mulVecLin
  obtain ⟨S,hS⟩ := W.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hsec (z) : W (S z) = z := LinearMap.congr_fun hS z
  let e := Pi.basisFun ℂ (Fin (format a b 2))
  let D : LinearMap.ker (tensorQuad T) →ₗ[ℂ] (Pair (format a b 2) → ℂ) := {
    toFun := fun f p => dualBilinEquiv f.val (S (e p.val.1)) (e p.val.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hinj : Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hzero
    let F := dualBilinEquiv f.val
    have hskew := skew_squareAlong W (F := F) f.property
    have hz (x) : F x (W x) = 0 := congrArg (fun Q : QuadraticForm ℂ (Grid a b → ℂ) => Q x) f.property
    have hpair (p q : Fin (format a b 2)) : F (S (e p)) (e q) = 0 := by
      rcases lt_trichotomy p q with h | rfl | h
      · exact congrFun hzero ⟨(p,q),h⟩
      · simpa only [hsec] using hz (S (e p))
      · have hk : F (S (e q)) (e p) = 0 := congrFun hzero ⟨(q,p),h⟩
        have hh := hskew (S (e p)) (S (e q))
        erw [hsec (e q), hsec (e p), hk, neg_zero] at hh
        exact hh
    have hF : F.comp S = 0 := by
      apply e.ext
      intro p
      apply e.ext
      intro q
      exact hpair p q
    apply Subtype.ext
    apply dualBilinEquiv.injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro z
    have hh := hskew x (S z)
    have h₀ : F (S z) (W x) = 0 := LinearMap.congr_fun (LinearMap.congr_fun hF z) (W x)
    erw [hsec z, h₀, neg_zero] at hh
    exact hh
  change _ ≤ Fintype.card (Pair (format a b 2))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj


theorem third_le_quad_ker (T : Tensor (format a b)) :
    thirdRelations T ≤ LinearMap.ker (tensorQuad T) := by
  classical
  apply Submodule.span_le.mpr
  rintro f ⟨k,rfl⟩
  apply QuadraticMap.ext
  intro x
  let W := sliceMatrix T
  let v : Tensor (format a b) := fun I => x (I 0,I 1) * W.mulVec x (I 2)
  change criticalForm T 2 k.val.1 k.val.2 v = 0
  rw [criticalForm_apply, ← (tensorIndex a b).sum_comp, Fintype.sum_prod_type]
  change (∑ g : Grid a b, ∑ s : Fin (format a b 2), if s = k.val.1 then _ else 0) = 0
  simp only [Finset.sum_ite_eq']
  have hu (g : Grid a b) (p q : Fin (format a b 2)) :
      update (tensorIndex a b (g,p)) 2 q = tensorIndex a b (g,q) := by
    funext j
    fin_cases j <;> rfl
  simp only [hu, Finset.mem_univ, if_true]
  change (∑ g : Grid a b,
    (W k.val.1 g * (x g * W.mulVec x k.val.2) - W k.val.2 g * (x g * W.mulVec x k.val.1))) = 0
  simp_rw [← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change W.mulVec x k.val.1 * W.mulVec x k.val.2 - W.mulVec x k.val.2 * W.mulVec x k.val.1 = 0
  ring

theorem third_eq_quad_ker (T : Tensor (format a b)) (hs : Surjective (sliceMatrix T).mulVec) :
    thirdRelations T = LinearMap.ker (tensorQuad T) := by
  apply Submodule.eq_of_le_of_finrank_le (third_le_quad_ker T)
  rw [third_finrank T hs]
  exact tensorQuad_ker_le T hs

/-- The defect is exactly the dimension of the Segre quadrics that vanish on
the common kernel of the slices. -/
theorem generic_defect_eq_restrictedQuadrics (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Generically (fun T : Tensor (format a b) =>
      projectionDefect T = Module.finrank ℂ
        (restrictedSegreQuadrics (LinearMap.ker (sliceMatrix T).mulVecLin))) := by
  have hall : Generically (fun _ : ParamCoord a b → ℂ => True) :=
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  refine ((generic_critical_inter_ker a b).and (tensor_kernel_transfer a b ha hb hall)).mono ?_
  rintro T ⟨hi,B,hB,_⟩
  have hs : Surjective (sliceMatrix T).mulVec := hB.1
  let P := LinearMap.ker (projectionMap T 2)
  let F := tensorQuad T
  have hsub : LinearMap.ker F ≤ P := by
    intro f hf
    apply (ker_projection_iff _ _).mpr
    change F f = 0 at hf
    intro x y
    change (F f) _ = 0
    rw [hf]
    rfl
  have hdim := (F.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at hdim
  change Module.finrank ℂ (P.map F) + Module.finrank ℂ ((LinearMap.ker F).submoduleOf P) = _ at hdim
  rw [(Submodule.submoduleOfEquivOfLe hsub).finrank_eq] at hdim
  change Module.finrank ℂ (P.map F) + Module.finrank ℂ (LinearMap.ker F) = Module.finrank ℂ P at hdim
  rw [projectionDefect, hi, third_eq_quad_ker T hs, ← map_projection_kernel T hs]
  change Module.finrank ℂ P - Module.finrank ℂ (LinearMap.ker F) = Module.finrank ℂ (P.map F)
  omega

end QuadricsOnTheKernel

section SegreMinors

open OMA.S_arxiv_2605_22118 Arxiv260522118
open scoped BigOperators

variable {a b : ℕ}

abbrev Rect (a b : ℕ) := Pair (a+1) × Pair (b+1)

private abbrev MatrixSpace (a b : ℕ) := Grid a b → ℂ

noncomputable def minorQuad (k : Rect a b) : QuadraticForm ℂ (MatrixSpace a b) :=
  QuadraticMap.linMulLin (LinearMap.proj (k.1.val.1,k.2.val.1))
    (LinearMap.proj (k.1.val.2,k.2.val.2)) -
  QuadraticMap.linMulLin (LinearMap.proj (k.1.val.1,k.2.val.2))
    (LinearMap.proj (k.1.val.2,k.2.val.1))

noncomputable def minorSum : (Rect a b → ℂ) →ₗ[ℂ] QuadraticForm ℂ (MatrixSpace a b) :=
  Fintype.linearCombination ℂ minorQuad

theorem minorSum_apply (c : Rect a b → ℂ) (z : MatrixSpace a b) :
    minorSum c z = ∑ k, c k *
      (z (k.1.val.1,k.2.val.1) * z (k.1.val.2,k.2.val.2) -
       z (k.1.val.1,k.2.val.2) * z (k.1.val.2,k.2.val.1)) := by
  simp [minorSum, Fintype.linearCombination_apply, minorQuad,
    QuadraticMap.linMulLin_apply]

theorem minorSum_product (c : Rect a b → ℂ) (x y) : minorSum c (productPoint x y) = 0 := by
  rw [minorSum_apply]
  apply Finset.sum_eq_zero
  intro k _
  unfold productPoint
  ring

private def diagTest (k : Rect a b) (z : Grid a b) : ℂ :=
  if (z.1 = k.1.val.1 ∧ z.2 = k.2.val.1) ∨ (z.1 = k.1.val.2 ∧ z.2 = k.2.val.2) then 1 else 0

private theorem minor_on_diag (k l : Rect a b) :
    minorQuad l (diagTest k) = if l = k then 1 else 0 := by
  have h₁ := k.1.property
  have h₂ := k.2.property
  have h₃ := l.1.property
  have h₄ := l.2.property
  have he : l.1.val.1 = k.1.val.1 → l.1.val.2 = k.1.val.2 →
      l.2.val.1 = k.2.val.1 → l.2.val.2 = k.2.val.2 → l = k := by
    intro e₁ e₂ e₃ e₄
    exact Prod.ext (Subtype.ext (Prod.ext e₁ e₂)) (Subtype.ext (Prod.ext e₃ e₄))
  change diagTest k _ * diagTest k _ - diagTest k _ * diagTest k _ = _
  unfold diagTest
  dsimp only
  by_cases eq : l = k
  · subst l
    simp [ne_of_lt h₁, ne_of_gt h₁, ne_of_lt h₂, ne_of_gt h₂]
  · rw [if_neg eq]
    split_ifs <;> grind

private theorem minorSum_diag (k : Rect a b) (c : Rect a b → ℂ) :
    minorSum c (diagTest k) = c k := by
  change (∑ l, c l • minorQuad l) (diagTest k) = _
  simp [minor_on_diag, mul_ite]

private abbrev unit (n : ℕ) (i : Fin n) : Fin n → ℂ := Pi.single i 1

private theorem diagTest_eq (k : Rect a b) :
    diagTest k = productPoint (unit _ k.1.val.1) (unit _ k.2.val.1) +
      productPoint (unit _ k.1.val.2) (unit _ k.2.val.2) := by
  funext g
  have h := k.1.property
  simp only [diagTest, productPoint, Pi.add_apply, unit, Pi.single_apply]
  split_ifs <;> grind

private theorem sum_basis_point (i : Fin (a+1)) (j : Fin (b+1)) :
    productPoint (unit _ i) (unit _ j) = (Pi.basisFun ℂ (Grid a b)) (i,j) := by
  funext g
  rw [Pi.basisFun_apply]
  simp [productPoint, unit, Pi.single_apply, Prod.ext_iff, mul_ite]
  split_ifs <;> grind

private theorem segre_uniqueness (Q : QuadraticForm ℂ (MatrixSpace a b))
    (hs : ∀ x y, Q (productPoint x y) = 0) (hd : ∀ k : Rect a b, Q (diagTest k) = 0) : Q = 0 := by
  let B := Q.polarBilin
  have hrow (x u : Fin (a+1) → ℂ) (y : Fin (b+1) → ℂ) :
      B (productPoint x y) (productPoint u y) = 0 := by
    have e : productPoint (x+u) y = productPoint x y + productPoint u y :=
      funext fun _ => add_mul _ _ _
    change Q (_ + _) - Q _ - Q _ = 0
    rw [← e,hs,hs,hs]; ring
  have hswap (x u : Fin (a+1) → ℂ) (y v : Fin (b+1) → ℂ) :
      B (productPoint x y) (productPoint u v) = -B (productPoint x v) (productPoint u y) := by
    have e (x' : Fin (a+1) → ℂ) : productPoint x' (y+v) = productPoint x' y + productPoint x' v :=
      funext fun _ => mul_add _ _ _
    have h := hrow x u (y+v)
    simp only [e,map_add,LinearMap.add_apply,hrow] at h
    linear_combination h
  let f (i : Fin (a+1)) (j : Fin (b+1)) := productPoint (unit _ i) (unit _ j)
  have heq (k : Rect a b) : B (f k.1.val.1 k.2.val.1) (f k.1.val.2 k.2.val.2) = 0 := by
    change Q (_ + _) - Q _ - Q _ = 0
    rw [← diagTest_eq,hd,hs,hs]; ring
  have hsym (i j k l) : B (f i j) (f k l) = B (f k l) (f i j) :=
    QuadraticMap.polar_comm _ _ _
  have hx (i k : Fin (a+1)) (j l : Fin (b+1)) (hr : i ≤ k) : B (f i j) (f k l) = 0 := by
    rcases hr.eq_or_lt with rfl | hr
    · have h := hswap (unit _ i) (unit _ i) (unit _ j) (unit _ l)
      change B (f i j) (f i l) = -B (f i l) (f i j) at h
      rw [hsym i l i j] at h
      linear_combination h / 2
    · rcases lt_trichotomy j l with hc | rfl | hc
      · exact heq (⟨(i,k),hr⟩,⟨(j,l),hc⟩)
      · exact hrow _ _ _
      · rw [show B (f i j) (f k l) = -B (f i l) (f k j) from hswap _ _ _ _,
          heq (⟨(i,k),hr⟩,⟨(l,j),hc⟩), neg_zero]
  have hB : B = 0 := by
    apply (Pi.basisFun ℂ (Grid a b)).ext
    rintro ⟨i,j⟩
    apply (Pi.basisFun ℂ (Grid a b)).ext
    rintro ⟨k,l⟩
    rw [← sum_basis_point, ← sum_basis_point]
    change B (f i j) (f k l) = 0
    rcases le_total i k with hr | hr
    · exact hx _ _ _ _ hr
    · rw [hsym]; exact hx _ _ _ _ hr
  ext x
  have h : B x x = 0 := LinearMap.congr_fun (LinearMap.congr_fun hB x) x
  change QuadraticMap.polar Q x x = 0 at h
  rw [Q.polar_self, two_nsmul] at h
  change Q x = 0
  linear_combination h / 2

theorem minorSum_injective : Function.Injective (minorSum (a := a) (b := b)) := by
  intro u v hv
  funext k
  rw [← minorSum_diag k u, hv, minorSum_diag]

theorem segre_quadrics_iff (Q : QuadraticForm ℂ (MatrixSpace a b)) :
    (∀ x y, Q (productPoint x y) = 0) ↔ Q ∈ LinearMap.range minorSum := by
  constructor
  · intro hs
    let c (k : Rect a b) := Q (diagTest k)
    refine ⟨c,sub_eq_zero.mp (segre_uniqueness (minorSum c - Q) ?_ ?_)⟩
    · intro x y
      change minorSum c _ - Q _ = 0
      rw [minorSum_product, hs, sub_self]
    · intro k
      change minorSum c _ - Q _ = 0
      rw [minorSum_diag]; exact sub_self _
  · rintro ⟨c,rfl⟩
    exact minorSum_product c

end SegreMinors

section RestrictionCoefficients

open OMA.S_arxiv_2605_22118 Arxiv260522118
open scoped BigOperators

variable {a b d : ℕ}

def rawCoeff {R : Type} [CommRing R] (B : Matrix (Grid a b) (Fin d) R)
    (i j : Fin d) (k : Rect a b) :=
  B (k.1.val.1,k.2.val.1) i * B (k.1.val.2,k.2.val.2) j -
  B (k.1.val.1,k.2.val.2) i * B (k.1.val.2,k.2.val.1) j

def rectCoeff {R : Type} [CommRing R] (B : Matrix (Grid a b) (Fin d) R) (i j : Fin d) (k : Rect a b) :=
  rawCoeff B i j k + if i=j then 0 else rawCoeff B j i k

noncomputable def restriction (B : Matrix (Grid a b) (Fin d) ℂ) :
    (Rect a b → ℂ) →ₗ[ℂ] QuadraticForm ℂ (Fin d → ℂ) where
  toFun c := (minorSum c).comp B.mulVecLin
  map_add' _ _ := by ext x; change minorSum (_+_) _ = _; simp
  map_smul' _ _ := by ext x; change minorSum (_ • _) _ = _; simp

theorem defect_on_plane {L : Submodule ℂ (Grid a b → ℂ)}
    (B : Matrix (Grid a b) (Fin d) ℂ) (hB : LinearMap.range B.mulVecLin = L) :
    Module.finrank ℂ (restrictedSegreQuadrics L) = Module.finrank ℂ (LinearMap.ker (restriction B)) := by
  have he : (LinearMap.ker (restriction B)).map minorSum = restrictedSegreQuadrics L := by
    ext Q
    constructor
    · rintro ⟨c,hc,rfl⟩
      refine ⟨?_,minorSum_product c⟩
      intro z hz
      rw [← hB] at hz
      obtain ⟨y,rfl⟩ := hz
      exact congrArg (fun q : QuadraticForm ℂ (Fin d → ℂ) => q y) hc
    · rintro ⟨hz,hq⟩
      obtain ⟨c,rfl⟩ := (segre_quadrics_iff Q).mp hq
      refine ⟨c,?_,rfl⟩
      apply QuadraticMap.ext
      intro y
      apply hz
      rw [← hB]
      exact ⟨y,rfl⟩
  rw [← he]
  exact (Submodule.equivMapOfInjective minorSum minorSum_injective _).finrank_eq.symm

private theorem minorMix (B : Matrix (Grid a b) (Fin d) ℂ)
    (i j : Fin d) (k : Rect a b) :
    let Q := (minorQuad k).comp B.mulVecLin
    rectCoeff B i j k = if i=j then Q (Pi.single i 1) else
      Q (Pi.single i 1 + Pi.single j 1) - Q (Pi.single i 1) - Q (Pi.single j 1) := by
  dsimp only
  have hu (z : Fin d) (g : Grid a b) : B.mulVec (Pi.single z 1) g = B g z := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  simp only [rectCoeff, rawCoeff, minorQuad, QuadraticMap.comp_apply, sub_apply,
    QuadraticMap.linMulLin_apply, LinearMap.proj_apply, map_add, Matrix.mulVecLin_apply, hu]
  split_ifs with h
  · subst j; ring
  · ring

private theorem restrict_entry (B : Matrix (Grid a b) (Fin d) ℂ) (c : Rect a b → ℂ)
    (i j : Fin d) :
    (∑ k, rectCoeff B i j k * c k) =
      let Q := restriction B c
      if i=j then Q (Pi.single i 1) else
        Q (Pi.single i 1 + Pi.single j 1) - Q (Pi.single i 1) - Q (Pi.single j 1) := by
  dsimp only
  simp_rw [minorMix]
  by_cases h : i = j <;> simp only [h, if_true, if_false, restriction, LinearMap.coe_mk,
    AddHom.coe_mk, minorSum, Fintype.linearCombination_apply, QuadraticMap.comp_apply]
  all_goals simp [mul_comm]
  simp [mul_sub, Finset.sum_sub_distrib]

theorem restriction_ker_iff (B : Matrix (Grid a b) (Fin d) ℂ) (c : Rect a b → ℂ) :
    c ∈ LinearMap.ker (restriction B) ↔ ∀ i j : Fin d, i ≤ j → ∑ k, rectCoeff B i j k * c k = 0 := by
  let Q := restriction B c
  constructor
  · intro h i j _
    rw [restrict_entry, show restriction B c = 0 from h]
    simp
  · intro hz
    have hd (i : Fin d) : Q (Pi.single i 1) = 0 := by
      simpa only [restrict_entry, if_true] using hz i i le_rfl
    have hpol (i j : Fin d) (hlt : i < j) : Q.polarBilin (Pi.single i 1) (Pi.single j 1) = 0 := by
      change Q (_ + _) - Q _ - Q _ = 0
      simpa only [restrict_entry, if_neg (ne_of_lt hlt)] using hz i j hlt.le
    have hq : Q.polarBilin = 0 := by
      apply (Pi.basisFun ℂ _).ext
      intro i
      apply (Pi.basisFun ℂ _).ext
      intro j
      rw [Pi.basisFun_apply, Pi.basisFun_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · exact hpol _ _ h
      · change QuadraticMap.polar Q _ _ = 0
        rw [Q.polar_self, hd, nsmul_zero]
      · exact (QuadraticMap.polar_comm _ _ _).trans (hpol _ _ h)
    apply QuadraticMap.ext
    intro x
    have hx : QuadraticMap.polar Q x x = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun hq x) x
    rw [Q.polar_self, two_nsmul] at hx
    change Q x = 0
    linear_combination hx / 2

end RestrictionCoefficients

section FiniteCertificates

open OMA.S_arxiv_2605_22118 Arxiv260522118
open scoped BigOperators

private def pairs (n : ℕ) (repeated : Bool) : List (ℕ × ℕ) :=
  (List.range n).flatMap (fun i => ((List.range n).filter
    (fun j => if repeated then decide (i ≤ j) else decide (i < j))).map (fun j => (i,j)))

private def pairRel (r : Bool) (x y : ℕ) := if r then x ≤ y else x < y

private theorem mem_pairs (n : ℕ) (r : Bool) (x : ℕ × ℕ) :
    x ∈ pairs n r ↔ x.1 < n ∧ x.2 < n ∧ pairRel r x.1 x.2 := by
  obtain ⟨i,j⟩ := x
  cases r <;> simp [pairs,pairRel]

private def listedPair (n : ℕ) (r : Bool) (h : (pairs n r).Nodup) :
    Fin (pairs n r).length ≃ {p : Fin n × Fin n // pairRel r p.1 p.2} :=
  (List.Nodup.getEquiv _ h).trans {
    toFun := fun p => let hp := (mem_pairs n r p.val).mp p.property
                      ⟨(⟨_,hp.1⟩,⟨_,hp.2.1⟩),hp.2.2⟩
    invFun := fun p => ⟨(p.val.1.val,p.val.2.val),(mem_pairs _ _ _).mpr
      ⟨p.val.1.isLt,p.val.2.isLt,p.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private abbrev Rows (a b : ℕ) := Fin (pairs (a*b-1) true).length
private abbrev Cols (a b : ℕ) := Fin ((pairs (a+1) false).length * (pairs (b+1) false).length)

private def padParam {n : ℕ} (f : Fin n → ℂ) (k : ℕ) :=
  if hk : k < n then f ⟨k,hk⟩ else 0

def basisMatrix {a b : ℕ} (v : ParamCoord a b → ℂ) : Matrix (Grid a b) (Fin (a*b-1)) ℂ :=
  Matrix.of fun g i => v (parameterIndex a b (g,i))

private def flatMat {a b : ℕ} (v : ParamCoord a b → ℂ) : Matrix (Rows a b) (Cols a b) ℂ :=
  Matrix.of (fun i j => restrictionCoefficient a b (padParam v) i j)

private def colEquiv {a b : ℕ} (ha : (pairs (a+1) false).Nodup) (hb : (pairs (b+1) false).Nodup) :
    Cols a b ≃ Rect a b :=
  finProdFinEquiv.symm.trans ((listedPair _ false ha).prodCongr (listedPair _ false hb))

private theorem flat_entry {a b : ℕ} (v : ParamCoord a b → ℂ)
    (ha : (pairs (a+1) false).Nodup) (hb : (pairs (b+1) false).Nodup)
    (hd : (pairs (a*b-1) true).Nodup) (i : Rows a b) (k : Cols a b) :
    flatMat v i k = rectCoeff (basisMatrix v) ((listedPair _ true hd i).val.1)
      ((listedPair _ true hd i).val.2) (colEquiv ha hb k) := by
  let d := a*b-1
  let R := pairs d true
  let A := pairs (a+1) false
  let B := pairs (b+1) false
  let u := finProdFinEquiv.symm k
  let rr := listedPair _ true hd i
  let kl := colEquiv ha hb k
  have hr : (R[i.val]?).getD (0,0) = (rr.val.1.val,rr.val.2.val) := by
    rw [List.getElem?_eq_getElem i.isLt]; rfl
  have h₁ : (A[k.val / B.length]?).getD (0,0) = (kl.1.val.1.val,kl.1.val.2.val) := by
    change (A[u.1.val]?).getD _ = _
    rw [List.getElem?_eq_getElem u.1.isLt]; rfl
  have h₂ : (B[k.val % B.length]?).getD (0,0) = (kl.2.val.1.val,kl.2.val.2.val) := by
    change (B[u.2.val]?).getD _ = _
    rw [List.getElem?_eq_getElem u.2.isLt]; rfl
  have hat (x : Fin (a+1)) (y : Fin (b+1)) (z : Fin d) :
      padParam v (d*((b+1)*x.val+y.val)+z.val) = basisMatrix v (x,y) z := by
    let j := parameterIndex a b ((x,y),z)
    have hj : d*((b+1)*x.val+y.val)+z.val = j.val := by
      change d*((b+1)*x.val+y.val)+z.val = z.val + d*(y.val+(b+1)*x.val)
      ring
    rw [hj]
    simp [padParam,j.isLt,j,basisMatrix]
  let s := (R[i.val]?).getD (0,0)
  let p := (A[k.val / B.length]?).getD (0,0)
  let q := (B[k.val % B.length]?).getD (0,0)
  let x (i j k : ℕ) := padParam v (d*((b+1)*i+j)+k)
  let cf (i j : ℕ) := x p.1 q.1 i * x p.2 q.2 j - x p.1 q.2 i * x p.2 q.1 j
  change cf s.1 s.2 + (if s.1=s.2 then 0 else cf s.2 s.1) = rectCoeff (basisMatrix v) _ _ _
  dsimp only [cf,x,s,p,q]
  simp only [hr,h₁,h₂,hat,Fin.val_inj]
  rfl

private theorem flat_kernel_dimension {a b : ℕ} (v : ParamCoord a b → ℂ)
    (ha : (pairs (a+1) false).Nodup) (hb : (pairs (b+1) false).Nodup)
    (hd : (pairs (a*b-1) true).Nodup) :
    Module.finrank ℂ (LinearMap.ker (restriction (basisMatrix v))) =
      Fintype.card (Cols a b) - (flatMat v).rank := by
  let e := colEquiv ha hb
  let r := listedPair _ true hd
  let B := basisMatrix v
  let A := flatMat v
  have he (c : Rect a b → ℂ) : c ∈ LinearMap.ker (restriction B) ↔
      (c ∘ e) ∈ LinearMap.ker A.mulVecLin := by
    rw [restriction_ker_iff]
    change _ ↔ A.mulVec (c ∘ e) = 0
    have hm (i : Rows a b) : A.mulVec (c ∘ e) i =
        ∑ k, rectCoeff B (r i).val.1 (r i).val.2 k * c k := by
      rw [← e.sum_comp]
      simp only [A,Matrix.mulVec,dotProduct,flat_entry v ha hb hd,Function.comp_apply]
      rfl
    constructor
    · intro h; funext i; exact (hm i).trans (h _ _ (r i).property)
    · intro h i j hij
      obtain ⟨k,hk⟩ := r.surjective ⟨(i,j),hij⟩
      have hh := (hm k).symm.trans (congrFun h k)
      rwa [hk] at hh
  let g : LinearMap.ker (restriction B) ≃ₗ[ℂ] LinearMap.ker A.mulVecLin := {
    toFun := fun c => ⟨c.val ∘ e, (he c.val).mp c.property⟩
    invFun := fun c => ⟨c.val ∘ e.symm,(he _).mpr (by simpa only [Function.comp_def, e.symm_apply_apply] using c.property)⟩
    left_inv := fun c => Subtype.ext (funext fun k => by simp)
    right_inv := fun c => Subtype.ext (funext fun k => by simp)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hh := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + _ = _ at hh
  rw [Module.finrank_fintype_fun_eq_card] at hh
  change Module.finrank ℂ (LinearMap.ker (restriction B)) = _ - A.rank
  rw [g.finrank_eq]
  omega

def PlaneDimension (a b n : ℕ) := Generically (fun v : ParamCoord a b → ℂ =>
  Module.finrank ℂ (LinearMap.ker (restriction (basisMatrix v))) = n)

private theorem planeDimension_of_flat {a b n : ℕ}
    (ha : (pairs (a+1) false).Nodup) (hb : (pairs (b+1) false).Nodup)
    (hd : (pairs (a*b-1) true).Nodup)
    (h : Generically (fun v : ParamCoord a b → ℂ => (flatMat v).rank = n)) :
    PlaneDimension a b (Fintype.card (Cols a b) - n) :=
  h.mono fun v hv => by rw [flat_kernel_dimension v ha hb hd,hv]

theorem defect_of_planeDimension {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : PlaneDimension a b n) :
    Generically (fun T : Tensor (format a b) => projectionDefect T = n) := by
  refine ((generic_defect_eq_restrictedQuadrics a b ha hb).and (tensor_kernel_transfer a b ha hb h)).mono ?_
  rintro T ⟨he,B,hB,hk⟩
  have hmat : basisMatrix (fun k : ParamCoord a b =>
      B ((parameterIndex a b).symm k).1 ((parameterIndex a b).symm k).2) = B := by
    ext g i
    simp [basisMatrix]
  rw [hmat] at hk
  exact he.trans ((defect_on_plane B hB.2.2).trans hk)

theorem plane_2_2 : PlaneDimension 2 2 3 :=
  planeDimension_of_flat (a := 2) (b := 2) (n := 6) (by decide) (by decide) (by decide)
    restriction_rank_2_2

theorem plane_2_3 : PlaneDimension 2 3 3 :=
  planeDimension_of_flat (a := 2) (b := 3) (n := 15) (by decide) (by decide) (by decide)
    restriction_rank_2_3

theorem plane_2_4 : PlaneDimension 2 4 2 :=
  planeDimension_of_flat (a := 2) (b := 4) (n := 28) (by decide) (by decide) (by decide)
    restriction_rank_2_4

theorem plane_2_5 : PlaneDimension 2 5 0 :=
  planeDimension_of_flat (a := 2) (b := 5) (n := 45) (by decide) (by decide) (by decide)
    restriction_rank_2_5

theorem plane_3_3 : PlaneDimension 3 3 0 :=
  planeDimension_of_flat (a := 3) (b := 3) (n := 36) (by decide) (by decide) (by decide)
    restriction_rank_3_3

end FiniteCertificates

section Transpose

open OMA.S_arxiv_2605_22118 Arxiv260522118

private def flipParam (a b : ℕ) : ParamCoord a b ≃ ParamCoord b a :=
  (parameterIndex a b).symm.trans
    (((Equiv.prodComm _ _).prodCongr (finCongr (by rw [Nat.mul_comm a b]))).trans (parameterIndex b a))

theorem plane_transpose {a b n : ℕ} (h : PlaneDimension a b n) : PlaneDimension b a n := by
  let e := flipParam a b
  let r : Rect a b ≃ Rect b a := Equiv.prodComm _ _
  let f : Fin (a*b-1) ≃ Fin (b*a-1) := finCongr (by rw [Nat.mul_comm a b])
  refine (generic_in_coordinates e e.injective h).mono ?_
  intro v hv
  let B := basisMatrix (v ∘ e)
  let A := basisMatrix v
  have he (i j k) : B (i,j) k = A (j,i) (f k) := by
    simp [B,A,basisMatrix,e,flipParam,f]
  have hvec (z : Fin (b*a-1) → ℂ) (i j) : B.mulVec (z ∘ f) (i,j) = A.mulVec z (j,i) := by
    unfold Matrix.mulVec dotProduct
    rw [← f.sum_comp]
    simp only [Function.comp_apply, he]
  have heq (c : Rect b a → ℂ) (z : Fin (b*a-1) → ℂ) :
      restriction B (c ∘ r) (z ∘ f) = restriction A c z := by
    change minorSum _ _ = minorSum _ _
    rw [minorSum_apply, minorSum_apply, ← r.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Function.comp_apply, Matrix.mulVecLin_apply, hvec]
    congr 1
    change _ = A.mulVec z (k.2.val.1,k.1.val.1) * A.mulVec z (k.2.val.2,k.1.val.2) -
      A.mulVec z (k.2.val.1,k.1.val.2) * A.mulVec z (k.2.val.2,k.1.val.1)
    ring
  have hk (c : Rect b a → ℂ) : c ∈ LinearMap.ker (restriction A) ↔
      c ∘ r ∈ LinearMap.ker (restriction B) := by
    constructor
    · intro hc
      apply QuadraticMap.ext
      intro z
      let z' := z ∘ f.symm
      have hz : z' ∘ f = z := by funext i; simp [z']
      rw [← hz]
      exact (heq c z').trans (congrArg (fun Q : QuadraticForm ℂ _ => Q z') hc)
    · intro hc
      apply QuadraticMap.ext
      intro z
      exact (heq c z).symm.trans (congrArg (fun Q : QuadraticForm ℂ _ => Q (z ∘ f)) hc)
  let g : LinearMap.ker (restriction A) ≃ₗ[ℂ] LinearMap.ker (restriction B) := {
    toFun := fun c => ⟨c.val ∘ r,(hk _).mp c.property⟩
    invFun := fun c => ⟨c.val ∘ r.symm,(hk _).mpr (by simpa only [Function.comp_def,r.symm_apply_apply] using c.property)⟩
    left_inv := fun c => Subtype.ext (funext fun k => by simp)
    right_inv := fun c => Subtype.ext (funext fun k => by simp)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact g.finrank_eq.trans hv

end Transpose

section LinearSyzygies

open Arxiv260522118 MvPolynomial
open Function (Injective)
open scoped BigOperators

theorem generic_matrix_injective {ι m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n (MvPolynomial ι ℂ)) (t₀ : ι → ℂ)
    (hi : Injective ((M.map (eval t₀)).mulVec)) :
    Generically (fun t => Injective ((M.map (eval t)).mulVec)) := by
  classical
  let A := M.map (eval t₀)
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let C₀ := LinearMap.toMatrix' L
  have hc : C₀ * A = 1 := by
    have hh := congrArg LinearMap.toMatrix' hL
    simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id,
      show LinearMap.toMatrix' A.mulVecLin = A from LinearMap.toMatrix'_toLin' A] using hh
  let U : Matrix n n (MvPolynomial ι ℂ) := (C₀.map MvPolynomial.C) * M
  have he (t : ι → ℂ) : (eval t).mapMatrix U = C₀ * M.map (eval t) := by
    ext i j
    change eval t (∑ k, C (C₀ i k) * M k j) = ∑ k, C₀ i k * eval t (M k j)
    simp
  refine ⟨U.det, ?_, ?_⟩
  · intro hz
    have hh := (eval t₀).map_det U
    rw [hz, map_zero, he, hc, Matrix.det_one] at hh
    exact zero_ne_one hh
  · intro t ht
    rw [RingHom.map_det, he] at ht
    have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr ht))
    intro x y heq
    apply hinj
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heq]

private abbrev PencilCoord (u m b : ℕ) := Fin u × Fin m × Fin b

private def pencilMat {R : Type} [CommRing R] {u m b : ℕ} (w : PencilCoord u m b → R) :
    Matrix (Fin u × Fin b × Fin b) (Fin m × Fin b) R := Matrix.of fun z p =>
  (if p.2 = z.2.2 then w (z.1,p.1,z.2.1) else 0) +
  (if p.2 = z.2.1 then w (z.1,p.1,z.2.2) else 0)

private theorem sym_eq {u m b : ℕ} (w : PencilCoord u m b → ℂ) (h : Fin m × Fin b → ℂ)
    (r : Fin u) (i j : Fin b) :
    (pencilMat w).mulVec h (r,i,j) =
    (∑ s : Fin m, w (r,s,i) * h (s,j)) + ∑ s : Fin m, w (r,s,j) * h (s,i) := by
  simp [pencilMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, add_mul, ite_mul,
    Finset.sum_add_distrib]

private theorem pencil_zero_of_skew {b : ℕ} (H : ℕ → ℕ → ℂ) (e : ℕ)
    (hh : ∀ i j : Fin b, H (i.val+e) j + H (j.val+e) i = 0) (t : Fin b → ℂ) :
    pencilQuadratic H e t t = 0 := by
  have h : pencilQuadratic H e t t + pencilQuadratic H e t t = 0 := by
    conv_lhs => rhs; unfold pencilQuadratic; rw [Finset.sum_comm]
    unfold pencilQuadratic
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    linear_combination t i * t j * hh i j
  linear_combination h / 2

/-- Each pair of rows handles a block of at most `b+1` forms using the two shifts.
An unpaired final row can test one additional form. -/
private def packedRows {u m b : ℕ} (p : PencilCoord u m b) : ℂ :=
  let r := p.1.val
  let s := p.2.1.val
  let i := p.2.2.val
  if r < 2*(u/2) then
    if s = r/2*(b+1)+i+r%2 then 1 else 0
  else if s = u/2*(b+1) ∧ i = 0 then 1 else 0

private def padEntry {m b : ℕ} (h : Fin m × Fin b → ℂ) (s j : ℕ) : ℂ :=
  if hs : s < m then if hj : j < b then h (⟨s,hs⟩,⟨j,hj⟩) else 0 else 0

private theorem delta_sum {m b : ℕ} (h : Fin m × Fin b → ℂ) (n : ℕ) (j : Fin b) :
    (∑ s : Fin m, (if s.val = n then (1:ℂ) else 0) * h (s,j)) = padEntry h n j := by
  by_cases hn : n < m
  · have he (s : Fin m) : s.val = n ↔ s = ⟨n,hn⟩  := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp [he, ite_mul, padEntry, hn]
  · have he (s : Fin m) : s.val ≠ n := by omega
    simp [he, padEntry, hn]

theorem packedRows_injective {u m b : ℕ} (hb : 0 < b)
    (hm : m ≤ u/2*(b+1)+u%2) : Injective (pencilMat (@packedRows u m b)).mulVec := by
  classical
  change Injective (pencilMat (@packedRows u m b)).mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro h hh
  have hs (r : Fin u) (i j : Fin b) :=
    (sym_eq packedRows h r i j).symm.trans (congrFun hh (r,i,j))
  funext p
  obtain ⟨s,j⟩ := p
  let q := s.val / (b+1)
  by_cases hfull : s.val < u/2*(b+1)
  · have hq : q < u/2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hfull
    let H (i k : ℕ) := padEntry h (q*(b+1)+i) k
    have hblock (e : ℕ) (he : e ≤ 1) (i k : Fin b) :
        H (i.val+e) k + H (k.val+e) i = 0 := by
      let r : Fin u := ⟨2*q+e,by omega⟩
      have hr : r.val < 2*(u/2) := by dsimp [r]; omega
      have hd : r.val/2 = q := by dsimp [r]; omega
      have hmod : r.val%2 = e := by dsimp [r]; omega
      have hz := hs r i k
      simpa only [packedRows, hr, if_true, hd, hmod, delta_sum, H, Pi.zero_apply, ← Nat.add_assoc] using hz
    have hn := shifted_rows_no_syzygy H
      (pencil_zero_of_skew H 0 (hblock 0 (by decide)))
      (pencil_zero_of_skew H 1 (hblock 1 (by decide)))
      (s.val%(b+1)) j (by have := Nat.mod_lt s.val (by omega : 0 < b+1); omega) j.isLt
    have hidx : q*(b+1)+s.val%(b+1) = s.val := by
      rw [Nat.mul_comm, Nat.add_comm]
      exact Nat.mod_add_div _ _
    simpa only [H,hidx,padEntry,dif_pos s.isLt,dif_pos j.isLt,Pi.zero_apply] using hn
  · have he : s.val = u/2*(b+1) := by omega
    let r : Fin u := ⟨2*(u/2),by omega⟩
    let z : Fin b := ⟨0,hb⟩
    have hrow (t : Fin m) (i : Fin b) : packedRows (r,t,i) =
        if i = z then (if t.val = s.val then 1 else 0) else 0 := by
      simp only [packedRows,r,lt_irrefl,if_false,← he]
      by_cases hi : i = z
      · subst i; simp [z]
      · have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hv,hi]
    have hz := hs r z j
    simp only [hrow, if_true, delta_sum] at hz
    by_cases hj : j = z
    · subst j
      simp [padEntry, Fin.val_inj] at hz
      change h (s,z) = 0
      exact hz
    · simpa [hj,padEntry] using hz

theorem generic_pencil_injective {u m b : ℕ} (hb : 0 < b) (hm : m ≤ u/2*(b+1)+u%2) :
    Generically (fun w : PencilCoord u m b → ℂ => Injective (pencilMat w).mulVec) := by
  let M := pencilMat (X : PencilCoord u m b → MvPolynomial _ ℂ)
  have he (w : PencilCoord u m b → ℂ) : M.map (eval w) = pencilMat w := by
    ext i j
    simp [M, pencilMat, apply_ite (eval w)]
  have h := generic_matrix_injective M packedRows (by rw [he]; exact packedRows_injective hb hm)
  exact h.mono (fun w hw => by rwa [he] at hw)


/-- The row equations detect every tuple of linear forms on the deleted-column hyperplane. -/
theorem generic_rows_detect {u m b : ℕ} (hb : 0 < b) (hm : m ≤ u/2*(b+1)+u%2) :
    Generically (fun w : Fin u × Fin m × Fin b → ℂ =>
      ∀ H : Fin m → Module.Dual ℂ (Fin b → ℂ),
        (∀ r (t : Fin b → ℂ),
          ∑ s, (∑ i, w (r,s,i) * t i) * H s t = 0) → ∀ s, H s = 0) := by
  refine (generic_pencil_injective hb hm).mono ?_
  intro w hi H hh
  let e := Pi.basisFun ℂ (Fin b)
  let c (p : Fin m × Fin b) := H p.1 (e p.2)
  have he (r s i) : (∑ j, w (r,s,j) * e i j) = w (r,s,i) := by
    simp [e,Pi.basisFun_apply,Pi.single_apply,mul_ite]
  have hcross (r : Fin u) (i j : Fin b) :
      (∑ s, w (r,s,i) * H s (e j)) + ∑ s, w (r,s,j) * H s (e i) = 0 := by
    have hh₁ := hh r (e i + e j)
    have hh₂ := hh r (e i)
    have hh₃ := hh r (e j)
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, he, map_add] at hh₁
    simp only [he] at hh₂ hh₃
    linear_combination hh₁ - hh₂ - hh₃
  have hc : (pencilMat w).mulVec c = 0 := by
    funext ⟨r,i,j⟩
    exact (sym_eq w c r i j).trans (hcross r i j)
  have hz : c = 0 := hi (by simpa using hc)
  intro s
  apply e.ext
  intro i
  exact congrFun hz (s,i)

end LinearSyzygies

section RowExtension

open OMA.S_arxiv_2605_22118 Arxiv260522118 Function
open scoped BigOperators

private def sortedMat {a b d : ℕ} {R : Type} [CommRing R] (B : Matrix (Grid a b) (Fin d) R) :
    Matrix {p : Fin d × Fin d // p.1 ≤ p.2} (Rect a b) R :=
  Matrix.of fun p k => rectCoeff B p.val.1 p.val.2 k

private theorem sorted_ker {a b d : ℕ} (B : Matrix (Grid a b) (Fin d) ℂ) :
    LinearMap.ker (sortedMat B).mulVecLin = LinearMap.ker (restriction B) := by
  ext c
  rw [restriction_ker_iff]
  change (sortedMat B).mulVec c = 0 ↔ _
  exact ⟨fun h i j hij => congrFun h ⟨(i,j),hij⟩,fun h => funext (fun z => h _ _ z.property)⟩

private theorem generic_zero_of_witness {a b : ℕ} (B : Matrix (Grid a b) (Fin (a*b-1)) ℂ)
    (hi : LinearMap.ker (restriction B) = ⊥) : PlaneDimension a b 0 := by
  let R := MvPolynomial (ParamCoord a b) ℂ
  let U : Matrix (Grid a b) (Fin (a*b-1)) R := Matrix.of fun g i => MvPolynomial.X (parameterIndex a b (g,i))
  let v : ParamCoord a b → ℂ := fun k => B ((parameterIndex a b).symm k).1 ((parameterIndex a b).symm k).2
  have he (t : ParamCoord a b → ℂ) : (sortedMat U).map (MvPolynomial.eval t) = sortedMat (basisMatrix t) := by
    ext z k
    unfold sortedMat rectCoeff
    dsimp only [Matrix.of_apply, Matrix.map_apply]
    split_ifs <;> simp [Arxiv260522118Rank.rawCoeff, U,basisMatrix]
  have hv : basisMatrix v = B := by ext g i; simp [v,basisMatrix]
  have h := generic_matrix_injective (sortedMat U) v (by
    rw [he,hv]
    exact LinearMap.ker_eq_bot.mp ((sorted_ker B).trans hi))
  refine h.mono ?_
  intro t ht
  rw [he] at ht
  have hh := (sorted_ker (basisMatrix t)).symm.trans (LinearMap.ker_eq_bot.mpr ht)
  rw [hh]
  simp

private abbrev Old (a b : ℕ) := Grid a b → ℂ
private abbrev Y (b : ℕ) := Fin (b+1) → ℂ
private abbrev Tail (b : ℕ) := Fin b → ℂ

private def tailIncl (b : ℕ) : Tail b →ₗ[ℂ] Y b where
  toFun t := Fin.cases (0 : ℂ) t
  map_add' x y := by
    funext j
    induction j using Fin.cases <;> simp
  map_smul' c x := by
    funext j
    induction j using Fin.cases <;> simp

private def oldIncl (a b : ℕ) : Old a b →ₗ[ℂ] Old (a+1) b where
  toFun X := fun g => Fin.cases (0 : ℂ) (fun i => X (i,g.2)) g.1
  map_add' x y := by
    funext ⟨i,j⟩
    induction i using Fin.cases <;> simp
  map_smul' c x := by
    funext ⟨i,j⟩
    induction i using Fin.cases <;> simp

private def newIncl (a b : ℕ) : Y b →ₗ[ℂ] Old (a+1) b where
  toFun y := fun g => Fin.cases (y g.2) (fun _ => 0) g.1
  map_add' x y := by
    funext ⟨i,j⟩
    induction i using Fin.cases <;> simp
  map_smul' c x := by
    funext ⟨i,j⟩
    induction i using Fin.cases <;> simp

private theorem rowIncl_prod {a b : ℕ} (x : Fin (a+1) → ℂ) (y : Y b) (c : ℂ) :
    oldIncl a b (productPoint x y) + c • newIncl a b y = productPoint (Fin.cons c x) y := by
  funext ⟨i,j⟩
  refine Fin.cases ?_ (fun k => ?_) i
  · change 0 + c * y j = c * y j
    ring
  · change x k * y j + c * 0 = x k * y j
    ring

private theorem new_prod {a b : ℕ} (y : Y b) : newIncl a b y =
    productPoint (Fin.cons 1 (0 : Fin (a+1) → ℂ)) y := by
  have h : productPoint (0 : Fin (a+1) → ℂ) y = 0 := by ext; simp [productPoint]
  simpa [h] using rowIncl_prod (0 : Fin (a+1) → ℂ) y 1

private theorem old_prod {a b : ℕ} (x : Fin (a+1) → ℂ) (y : Y b) :
    oldIncl a b (productPoint x y) = productPoint (Fin.cons 0 x) y := by
  simpa using rowIncl_prod x y 0

private theorem old_tail_detect {a b m : ℕ} (W : Matrix (Fin m) (Grid a b) ℂ)
    (hs : Surjective W.mulVec)
    (hdetect : ∀ H : Fin m → Module.Dual ℂ (Tail b),
      (∀ r (t : Tail b), ∑ s, (∑ i : Fin b, W s (r,i.succ) * t i) * H s t = 0) → ∀ s, H s = 0)
    (C : Old a b →ₗ[ℂ] Module.Dual ℂ (Y b))
    (halt : ∀ x y, C (productPoint x y) y = 0)
    (hker : ∀ X, W.mulVec X = 0 → ∀ t, C X (tailIncl b t) = 0) :
    ∀ X t, C X (tailIncl b t) = 0 := by
  obtain ⟨S,hS⟩ := W.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hsec (z) : W.mulVec (S z) = z := LinearMap.congr_fun hS z
  let e := Pi.basisFun ℂ (Fin m)
  let H (s : Fin m) := (C (S (e s))).comp (tailIncl b)
  have hrep (X : Old a b) (t : Tail b) :
      C X (tailIncl b t) = ∑ s, W.mulVec X s * H s t := by
    have hh := hker (X - S (W.mulVec X)) (by rw [Matrix.mulVec_sub,hsec,sub_self]) t
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at hh
    rw [hh]
    conv_lhs => rw [← e.sum_repr (W.mulVec X)]
    simp [e,H,LinearMap.sum_apply]
  have hH := hdetect H (by
    intro r t
    let x := (Pi.basisFun ℂ (Fin (a+1))) r
    let X := productPoint x (tailIncl b t)
    have hW (s : Fin m) : W.mulVec X s = ∑ i : Fin b, W s (r,i.succ) * t i := by
      simp [X, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, x, productPoint,
        Pi.basisFun_apply, Pi.single_apply, ite_mul, mul_ite, tailIncl, Fin.sum_univ_succ]
    have hh := hrep X t
    rw [halt] at hh
    simpa only [hW] using hh.symm)
  intro X t
  rw [hrep]
  simp [hH]

private theorem mixed_vanish {a b : ℕ} (C : Old a b →ₗ[ℂ] Module.Dual ℂ (Y b))
    (halt : ∀ x y, C (productPoint x y) y = 0)
    (ht : ∀ X t, C X (tailIncl b t) = 0) : C = 0 := by
  let e := Pi.basisFun ℂ (Fin (b+1))
  have hs (x : Fin (a+1) → ℂ) (y z : Y b) :
      C (productPoint x y) z = -C (productPoint x z) y := by
    have hp : productPoint x (y+z) = productPoint x y + productPoint x z :=
      funext fun _ => mul_add _ _ _
    have hh := halt x (y+z)
    simp only [hp,map_add,LinearMap.add_apply,halt] at hh
    linear_combination hh
  have he (i : Fin b) : e i.succ = tailIncl b ((Pi.basisFun ℂ (Fin b)) i) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [e,Pi.basisFun_apply,tailIncl]
    · simp [e,Pi.basisFun_apply,Pi.single_apply,tailIncl]
  apply (Pi.basisFun ℂ (Grid a b)).ext
  rintro ⟨r,j⟩
  apply e.ext
  intro k
  let x := (Pi.basisFun ℂ (Fin (a+1))) r
  have hunit : (Pi.basisFun ℂ (Grid a b)) (r,j) = productPoint x (e j) := by
    funext g
    simp [x,e,productPoint,Pi.basisFun_apply,Pi.single_apply,Prod.ext_iff,mul_ite]
    split_ifs <;> grind
  rw [hunit]
  change C (productPoint x (e j)) (e k) = 0
  induction k using Fin.cases with
  | succ k => rw [he]; exact ht _ _
  | zero =>
    induction j using Fin.cases with
    | zero => exact halt _ _
    | succ j => rw [hs,he,ht,neg_zero]


/-- Extend the old plane by one row supported away from column zero. The old
quadratic part vanishes by induction and the mixed part by the linear syzygy test. -/
theorem plane_add_row {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : PlaneDimension a b 0)
    (hcap : a+b+2 ≤ (a+1)/2*(b+1)+(a+1)%2) : PlaneDimension (a+1) b 0 := by
  let m := a+b+2
  let d := a*b-1
  let orient (z : Fin (a+1) × Fin m × Fin b) : Index (format a b) :=
    tensorIndex a b ((z.1,z.2.2.succ),z.2.1)
  have hor : Injective orient := by
    rintro ⟨i,s,j⟩ ⟨k,t,l⟩ he
    simpa [orient, and_left_comm, and_assoc, and_comm] using he
  have hd := generic_in_coordinates orient hor (generic_rows_detect (b := b) (by omega) hcap)
  obtain ⟨T,⟨B,hB,hk⟩,hrows⟩ := exists_good ((tensor_kernel_transfer a b ha hb h).and hd)
  let W := sliceMatrix T
  have he : basisMatrix (fun k : ParamCoord a b =>
      B ((parameterIndex a b).symm k).1 ((parameterIndex a b).symm k).2) = B := by
    ext g i; simp [basisMatrix]
  rw [he] at hk
  have : Module.Finite ℂ (restrictedSegreQuadrics (LinearMap.ker W.mulVecLin)) := by
    rw [← map_projection_kernel T hB.1]
    infer_instance
  have hL : restrictedSegreQuadrics (LinearMap.ker W.mulVecLin) = ⊥ :=
    Submodule.finrank_eq_zero.mp ((defect_on_plane B hB.2.2).trans hk)
  let e : (Fin d ⊕ Fin b) ≃ Fin ((a+1)*b-1) := finSumFinEquiv.trans (finCongr (by
    dsimp [d]
    have hn : 0 < a*b := Nat.mul_pos (by omega) (by omega)
    rw [Nat.add_mul,one_mul]
    omega))
  let D : (Fin ((a+1)*b-1) → ℂ) →ₗ[ℂ] Old (a+1) b := {
    toFun := fun z => oldIncl a b (B.mulVec (fun i => z (e (.inl i)))) +
      newIncl a b (tailIncl b (fun j => z (e (.inr j))))
    map_add' := fun x y => by
      change oldIncl _ _ (B.mulVec ((fun i => x (e (.inl i))) + (fun i => y (e (.inl i))))) +
        newIncl _ _ (tailIncl _ ((fun j => x (e (.inr j))) + (fun j => y (e (.inr j))))) = _
      rw [Matrix.mulVec_add,map_add,map_add,map_add]
      abel
    map_smul' := fun r x => by
      change oldIncl _ _ (B.mulVec (r • (fun i => x (e (.inl i))))) +
        newIncl _ _ (tailIncl _ (r • (fun j => x (e (.inr j))))) = _
      rw [Matrix.mulVec_smul,map_smul,map_smul,map_smul,smul_add]
      rfl }
  let B' := LinearMap.toMatrix' D
  have hD (z) : B'.mulVec z = D z := LinearMap.toMatrix'_mulVec _ _
  apply generic_zero_of_witness B'
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  let Q := minorSum c
  have hpair (X : Old a b) (hX : W.mulVec X = 0) (t : Tail b) :
      Q (oldIncl a b X + newIncl a b (tailIncl b t)) = 0 := by
    obtain ⟨z,hz⟩ : X ∈ LinearMap.range B.mulVecLin := hB.2.2.symm ▸ hX
    let u : Fin ((a+1)*b-1) → ℂ := Sum.elim z t ∘ e.symm
    have hh := congrArg (fun q : QuadraticForm ℂ _ => q u) hc
    change Q (B'.mulVec u) = 0 at hh
    rw [hD] at hh
    simpa [D,u, Function.comp_def, show B.mulVec z = X from hz] using hh
  have hnew (y : Y b) : Q (newIncl a b y) = 0 := by rw [new_prod]; exact minorSum_product c _ _
  have hold : Q.comp (oldIncl a b) = 0 := by
    have hm : Q.comp (oldIncl a b) ∈ restrictedSegreQuadrics (LinearMap.ker W.mulVecLin) := by
      constructor
      · intro X hX
        simpa using hpair X hX 0
      · intro x y
        change Q (oldIncl _ _ (productPoint x y)) = 0
        rw [old_prod]; exact minorSum_product c _ _
    rwa [hL, Submodule.mem_bot] at hm
  have hO (X : Old a b) : Q (oldIncl a b X) = 0 := congrArg (fun q : QuadraticForm ℂ _ => q X) hold
  let C := Q.polarBilin.compl₁₂ (oldIncl a b) (newIncl a b)
  have hC (X : Old a b) (y : Y b) : C X y = Q (oldIncl a b X + newIncl a b y) := by
    change Q _ - Q _ - Q _ = _
    rw [hnew,hO]; ring
  have halt (x : Fin (a+1) → ℂ) (y : Y b) : C (productPoint x y) y = 0 := by
    rw [hC, ← one_smul ℂ (newIncl a b y), rowIncl_prod]
    exact minorSum_product c _ _
  have hz := mixed_vanish C halt (old_tail_detect W hB.1 hrows C halt
    (fun X hX t => (hC X _).trans (hpair X hX t)))
  apply minorSum_injective
  rw [map_zero]
  ext X
  let oldX : Old a b := fun g => X (g.1.succ,g.2)
  let newX : Y b := fun j => X (0,j)
  have hx : oldIncl a b oldX + newIncl a b newX = X := by
    funext ⟨i,j⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [oldIncl,newIncl,newX]
    · simp [oldIncl,newIncl,oldX]
  have hc' : C oldX newX = 0 := LinearMap.congr_fun (LinearMap.congr_fun hz oldX) newX
  rwa [hC,hx] at hc'

end RowExtension

section Classification

open OMA.S_arxiv_2605_22118 Arxiv260522118

private theorem capacity {a b : ℕ} (h : (3 ≤ a ∧ 3 ≤ b) ∨ (5 ≤ a ∧ b = 2)) :
    a+b+2 ≤ (a+1)/2*(b+1)+(a+1)%2 := by
  let k := (a+1)/2
  have he : a+1 = 2*k+(a+1)%2 := by dsimp [k]; omega
  change _ ≤ k*(b+1)+_
  rcases h with ⟨ha,hb⟩ | ⟨ha,rfl⟩
  · have hk : 2 ≤ k := by dsimp [k]; omega
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hb
    have hbound : 2*k+b+1 ≤ k*(b+1) := by
      rw [hz,ht]
      nlinarith
    omega
  · have hk : 3 ≤ k := by dsimp [k]; omega
    omega

private theorem thin {a : ℕ} (ha : 5 ≤ a) : PlaneDimension a 2 0 := by
  induction a,ha using Nat.le_induction with
  | base => exact plane_transpose plane_2_5
  | succ a ha ih => exact plane_add_row (by omega) (by decide) ih (capacity (.inr ⟨ha,rfl⟩))

private theorem large {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) : PlaneDimension a b 0 := by
  have edge : PlaneDimension 3 b 0 := by
    apply plane_transpose
    induction b,hb using Nat.le_induction with
    | base => exact plane_3_3
    | succ b hb ih => exact plane_add_row (by omega) (by decide) ih (capacity (.inl ⟨hb,by decide⟩))
  induction a,ha using Nat.le_induction with
  | base => exact edge
  | succ a ha ih => exact plane_add_row (by omega) (by omega) ih (capacity (.inl ⟨ha,hb⟩))

private theorem ordinary {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : ¬ exceptional a b) :
    PlaneDimension a b 0 := by
  unfold exceptional at h
  by_cases h₁ : a = 2
  · subst a
    exact plane_transpose (thin (by omega))
  · by_cases h₂ : b = 2
    · subst b; exact thin (by omega)
    · exact large (by omega) (by omega)

private theorem small {a b : ℕ} (h : exceptional a b) : PlaneDimension a b (codimensionFormula a b) := by
  rcases h with ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
  · exact plane_2_2
  · exact plane_2_3
  · exact plane_2_4
  · exact plane_transpose plane_2_3
  · exact plane_transpose plane_2_4

theorem dimension_alternatives (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Generically (fun T : Tensor (format a b) =>
      (exceptional a b → projectionDefect T = codimensionFormula a b) ∧
      (¬ exceptional a b → projectionDefect T = 0)) := by
  by_cases h : exceptional a b
  · exact (defect_of_planeDimension ha hb (small h)).mono fun _ ht => ⟨fun _ => ht,fun hn => (hn h).elim⟩
  · exact (defect_of_planeDimension ha hb (ordinary ha hb h)).mono fun _ ht => ⟨fun he => (h he).elim,fun _ => ht⟩

end Classification

end Arxiv260522118Rank

theorem Arxiv260522118.generic_projectionDefect (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Arxiv260522118.Generically (fun T : OMA.S_arxiv_2605_22118.Tensor (OMA.S_arxiv_2605_22118.format a b) =>
      (OMA.S_arxiv_2605_22118.exceptional a b →
        Arxiv260522118.projectionDefect T = OMA.S_arxiv_2605_22118.codimensionFormula a b) ∧
      (¬ OMA.S_arxiv_2605_22118.exceptional a b →
        Arxiv260522118.projectionDefect T = 0)) :=
  Arxiv260522118Rank.dimension_alternatives a b ha hb

/-! ### Module: GeomPart.lean -/

namespace Arxiv260522118Geom

open MvPolynomial
open scoped BigOperators Matrix

section Incidence

open Arxiv260522118

/-- An incidence chart with at most as many independent parameters as the tensor
space contributes a proper exceptional set when a nonzero equation cuts the
chart. The chart may also be a domain of rational functions regular on an open. -/
theorem avoid_hypersurface_image {ι R : Type} [Fintype ι] [CommRing R] [IsDomain R]
    [Algebra ℂ R] (dim : Algebra.trdeg ℂ R ≤ Fintype.card ι)
    (phi : ι → R) {h : R} (hh : h ≠ 0) :
    Generically (fun t => ∀ u : R →ₐ[ℂ] ℂ, u h = 0 → t ≠ fun j => u (phi j)) := by
  classical
  let v (o : Option ι) := o.elim h phi
  have hd : ¬ AlgebraicIndependent ℂ v := by
    intro hi
    have hc := hi.cardinalMk_le_trdeg
    simp only [Cardinal.mk_fintype, Fintype.card_option] at hc
    exact (by exact_mod_cast Nat.not_succ_le_self (Fintype.card ι) :
      ¬ ((Fintype.card ι + 1 : ℕ) : Cardinal) ≤ Fintype.card ι) (hc.trans dim)
  rw [algebraicIndependent_iff] at hd
  push Not at hd
  obtain ⟨P,hP,hne⟩ := hd
  let e := optionEquivLeft ℂ ι
  obtain ⟨q,hq,hX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (e P) ((map_ne_zero_iff e e.injective).mpr hne) 0
  simp only [map_zero, sub_zero] at hq hX
  have hrel : aeval v (e.symm q) = 0 := by
    have hp := congrArg (fun z => aeval v (e.symm z)) hq
    simp only [AlgEquiv.symm_apply_apply, hP, map_mul, map_pow] at hp
    have hu : aeval v (e.symm Polynomial.X) = h := by simp [e, optionEquivLeft_symm_X, v]
    rw [hu] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero _ hh)
  refine ⟨q.coeff 0, fun hzero => hX (Polynomial.X_dvd_iff.mpr hzero), ?_⟩
  intro t ht u hu he
  subst t
  have hcomp : u.comp (aeval v) = aeval (fun o : Option ι => o.elim 0 (fun j => u (phi j))) := by
    ext o
    cases o <;> simp [v, hu]
  have hzero := congrArg (fun f : MvPolynomial (Option ι) ℂ →ₐ[ℂ] ℂ => f (e.symm q)) hcomp
  rw [AlgHom.comp_apply, hrel, map_zero] at hzero
  change 0 = eval _ (e.symm q) at hzero
  rw [optionEquivLeft_elim_eval] at hzero
  apply ht
  simpa [e, Polynomial.coeff_zero_eq_eval_zero] using hzero.symm

end Incidence

section Affine

variable {ι : Type*} [Fintype ι]

/-- Polynomial difference quotients at a point can be chosen to specialize to the gradient. -/
theorem exists_difference_quotients (u : ι → ℂ) (p : MvPolynomial ι ℂ) :
    ∃ c : ι → MvPolynomial ι ℂ,
      (∑ j, c j * (X j - C (u j))) = p - C (eval u p) ∧
      ∀ j, eval u (c j) = eval u (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨c, hc, dc⟩ := hp
    obtain ⟨e, he, de⟩ := hq
    refine ⟨c + e, ?_, by simp [dc, de]⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc, he, map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨c, hc, dc⟩ := hp
    refine ⟨fun j => X i * c j + if j = i then C (eval u p) else 0, ?_, ?_⟩
    · simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
        hc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        map_mul, eval_X]
      ring
    · intro j
      by_cases hj : j = i
      · subst j
        simp [dc, mul_comm, add_comm]
      · simp [hj, Ne.symm hj, dc, mul_comm]

/-- At every simple common zero the determinant of the difference-quotient matrix
clears the coordinate differences into the ideal. Applying the Nullstellensatz
to the colon ideal makes these local certificates global. -/
theorem isRadical_of_jacobian [DecidableEq ι] (g : ι → MvPolynomial ι ℂ)
    (simple : ∀ u : ι → ℂ, (∀ i, eval u (g i) = 0) →
      (Matrix.of fun i j => eval u (pderiv j (g i))).det ≠ 0) :
    (Ideal.span (Set.range g)).IsRadical := by
  classical
  let I := Ideal.span (Set.range g)
  intro p hp
  change p ∈ I.radical at hp
  change p ∈ I
  let J := I.colon {p}
  have hIJ : I ≤ J := fun f hf =>
    Submodule.mem_colon_singleton.mpr (I.mul_mem_right p hf)
  by_contra hn
  have hJ : J ≠ ⊤ := by
    intro ht
    have h1 : (1 : MvPolynomial ι ℂ) ∈ J := ht ▸ Submodule.mem_top
    exact hn (by simpa using Submodule.mem_colon_singleton.mp h1)
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨u, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have hu : u ∈ zeroLocus ℂ I := fun f hf => hJM (hIJ hf) u rfl
  have hg (i : ι) : eval u (g i) = 0 := hu _ (Ideal.subset_span (Set.mem_range_self i))
  have hpu : eval u p = 0 := radical_le_vanishingIdeal_zeroLocus I hp u hu
  choose c hc dc using fun i => exists_difference_quotients u (g i)
  let A := Matrix.of c
  let v : ι → MvPolynomial ι ℂ := fun j => X j - C (u j)
  have hAv : A *ᵥ v = g := by
    ext1 i
    simpa [A, v, Matrix.mulVec, dotProduct, hg] using hc i
  have hAv' := congrArg (Matrix.mulVec A.adjugate) hAv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hAv'
  have hdv (i : ι) : A.det * v i ∈ I := by
    change (A.det • v) i ∈ I
    rw [hAv']
    exact I.sum_mem fun j _ => I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self j))
  obtain ⟨b, hb, _⟩ := exists_difference_quotients u p
  have hbp : (∑ j, b j * v j) = p := by simpa [v, hpu] using hb
  have hdJ : A.det ∈ J := by
    apply Submodule.mem_colon_singleton.mpr
    change A.det * p ∈ I
    rw [← hbp, Finset.mul_sum]
    exact I.sum_mem fun j _ => by
      rw [mul_left_comm]
      exact I.mul_mem_left _ (hdv j)
  have hz : eval u A.det = 0 := hJM hdJ u rfl
  rw [RingHom.map_det] at hz
  have hm : A.map (eval u) = Matrix.of fun i j => eval u (pderiv j (g i)) := by
    ext i j
    exact dc i j
  exact simple u hg (hm ▸ hz)

end Affine

section CoordinateChart

open OMA.S_arxiv_2605_22118 Arxiv260522118 Function

variable {d : Fin 3 → ℕ}

/-- The two surviving blocks of affine coordinates, omitting one pivot from each. -/
abbrev ChartCoord (i : Fin 3) (pivot : Index d) :=
  {s : TupleCoord d // s.1 ≠ i ∧ s.2 ≠ pivot s.1}

noncomputable def chartVars (i : Fin 3) (pivot : Index d) (s : TupleCoord d) :
    MvPolynomial (ChartCoord i pivot) ℂ :=
  if h : s.1 ≠ i ∧ s.2 ≠ pivot s.1 then X ⟨s,h⟩ else 1

/-- Substitution of chart coordinates into the contraction in an arbitrary factor. -/
noncomputable def contractPoly {σ : Type*} (T : Tensor d)
    (v : TupleCoord d → MvPolynomial σ ℂ) (j : Fin 3) (p : Fin (d j)) :
    MvPolynomial σ ℂ :=
  ∑ I : Index d, if I j = p then C (T I) * ∏ k ∈ Finset.univ.erase j, v ⟨k,I k⟩ else 0

theorem eval_contractPoly {σ : Type*} (T : Tensor d) (v : TupleCoord d → MvPolynomial σ ℂ)
    (u : σ → ℂ) (j : Fin 3) (p : Fin (d j)) :
    eval u (contractPoly T v j p) = contraction T (fun k q => eval u (v ⟨k,q⟩)) j p := by
  unfold contractPoly contraction
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro I _
  split <;> simp

noncomputable def chartGraph (T : Tensor d) (i : Fin 3) (pivot : Index d) :
    TupleCoord d → MvPolynomial (ChartCoord i pivot) ℂ :=
  fun s => update (β := fun j => Fin (d j) → MvPolynomial (ChartCoord i pivot) ℂ)
    (fun j k => chartVars i pivot ⟨j,k⟩) i (contractPoly T (chartVars i pivot) i) s.1 s.2

noncomputable def chartPoint (i : Fin 3) (pivot : Index d) (u : ChartCoord i pivot → ℂ) :
    VectorTuple d := fun j k => eval u (chartVars i pivot ⟨j,k⟩)

theorem eval_chartGraph (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (u : ChartCoord i pivot → ℂ) (j : Fin 3) (p : Fin (d j)) :
    eval u (chartGraph T i pivot ⟨j,p⟩) = graphTuple T i (chartPoint i pivot u) j p := by
  by_cases hj : j = i
  · subst j
    simp only [chartGraph, graphTuple, update_self, eval_contractPoly]
    rfl
  · simp [chartGraph, graphTuple, update_of_ne hj, chartPoint]

/-- At the pivot the chart coordinate is one. These are precisely the other
components of the contraction modulo the corresponding line. -/
noncomputable def chartEquations (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (s : ChartCoord i pivot) : MvPolynomial (ChartCoord i pivot) ℂ :=
  let v := chartGraph T i pivot
  contractPoly T v s.1.1 s.1.2 - v s.1 * contractPoly T v s.1.1 (pivot s.1.1)

private theorem third_contraction_graph (T : Tensor d) (i : Fin 3) (x : VectorTuple d) :
    contraction T (graphTuple T i x) i = contraction T x i := by
  funext p
  apply Finset.sum_congr rfl
  intro I _
  split_ifs
  · congr 1
    apply Finset.prod_congr rfl
    intro j hj
    exact congrFun (update_of_ne (Finset.mem_erase.mp hj).1 _ x) _
  · rfl

theorem chart_zero_iff_critical (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (u : ChartCoord i pivot → ℂ) :
    (∀ s, eval u (chartEquations T i pivot s) = 0) ↔
      decomposable (graphTuple T i (chartPoint i pivot u)) ∈ criticalSpace T := by
  let y := graphTuple T i (chartPoint i pivot u)
  have he (j : Fin 3) (p : Fin (d j)) (hj : j ≠ i) (hp : p ≠ pivot j) :
      eval u (chartEquations T i pivot ⟨⟨j,p⟩,hj,hp⟩) =
        contraction T y j p - y j p * contraction T y j (pivot j) := by
    simp [chartEquations, eval_contractPoly, eval_chartGraph, y]
  have h1 (j : Fin 3) (hj : j ≠ i) : y j (pivot j) = 1 := by
    simp [y, graphTuple, update_of_ne hj, chartPoint, chartVars]
  constructor
  · intro h j p q _
    rw [critical_equation_decomposable]
    change contraction T y j p * y j q - contraction T y j q * y j p = 0
    by_cases hj : j = i
    · subst j
      dsimp only [y]
      rw [third_contraction_graph]
      simp [graphTuple, mul_comm]
    · have hprop (k : Fin (d j)) : contraction T y j k = y j k * contraction T y j (pivot j) := by
        by_cases hk : k = pivot j
        · rw [hk, h1 j hj, one_mul]
        · exact sub_eq_zero.mp ((he j k hj hk).symm.trans (h _))
      rw [hprop p, hprop q]
      ring
  · intro h s
    obtain ⟨⟨j,p⟩,hj,hp⟩ := s
    rw [he j p hj hp]
    have hminor (k l : Fin (d j)) (hlt : k < l) :
        contraction T y j k * y j l - contraction T y j l * y j k = 0 :=
      (critical_equation_decomposable T y j k l).symm.trans (h j k l hlt)
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · simpa [h1 j hj, mul_comm] using hminor p _ hlt
    · have hz := hminor _ p hgt
      rw [h1 j hj, mul_one] at hz
      linear_combination -hz

/-- Simple zeros give honest ideal membership after substituting the pivot
coordinates. No saturation or global extension of sections is used here. -/
theorem chart_membership_of_simple (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (simple : ∀ u : ChartCoord i pivot → ℂ,
      (∀ s, eval u (chartEquations T i pivot s) = 0) →
      (Matrix.of fun s t => eval u (pderiv t (chartEquations T i pivot s))).det ≠ 0)
    (f : Module.Dual ℂ (Tensor d))
    (hf : projectedPullback T i f ∈ (projectedIdeal T i).radical) :
    aeval (chartVars i pivot) (projectedPullback T i f) ∈
      Ideal.span (Set.range (chartEquations T i pivot)) := by
  apply isRadical_of_jacobian _ simple
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro u hu
  rw [zeroLocus_span] at hu
  have hc := (chart_zero_iff_critical T i pivot u).mp (fun s => hu _ (Set.mem_range_self s))
  let v (s : TupleCoord d) := chartPoint i pivot u s.1 s.2
  have hv : v ∈ zeroLocus ℂ (projectedIdeal T i) := by
    rw [projectedIdeal, zeroLocus_span]
    rintro _ ⟨g,hg,rfl⟩
    rw [eval_projectedPullback]
    exact (((criticalSpace T).mem_dualAnnihilator g).mp hg) _ hc
  have hz := radical_le_vanishingIdeal_zeroLocus (projectedIdeal T i) hf v hv
  have hcomp : (aeval u).comp (aeval (chartVars i pivot)) = aeval v := by
    ext s
    simp [v, chartPoint]
  exact congrArg (fun h : MvPolynomial (TupleCoord d) ℂ →ₐ[ℂ] ℂ => h (projectedPullback T i f))
    hcomp |>.trans hz

/-- A linear critical equation before projection. -/
noncomputable def minorForm (T : Tensor d) (j : Fin 3) (p q : Fin (d j)) :
    Module.Dual ℂ (Tensor d) :=
  ∑ I : Index d, if I j = p then
    T I • LinearMap.proj (R := ℂ) (φ := fun _ : Index d => ℂ) (update I j q) -
    T (update I j q) • LinearMap.proj (R := ℂ) (φ := fun _ : Index d => ℂ) I else 0

private theorem minorForm_apply (T U : Tensor d) (j : Fin 3) (p q : Fin (d j)) :
    minorForm T j p q U = ∑ I : Index d, if I j = p then
      T I * U (update I j q) - T (update I j q) * U I else 0 := by
  simp only [minorForm, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro I _
  split_ifs <;> rfl

private theorem minorForm_mem (T : Tensor d) (j : Fin 3) (p q : Fin (d j)) (hlt : p < q) :
    minorForm T j p q ∈ (criticalSpace T).dualAnnihilator :=
  ((criticalSpace T).mem_dualAnnihilator _).mpr fun U hU =>
    (minorForm_apply T U j p q).trans (hU j p q hlt)

abbrev OrderedPair (d : Fin 3 → ℕ) :=
  (j : Fin 3) × {s : Fin (d j) × Fin (d j) // s.1 < s.2}

private theorem dualAnnihilator_le_minorSpan (T : Tensor d) :
    (criticalSpace T).dualAnnihilator ≤ Submodule.span ℂ
      (Set.range fun s : OrderedPair d => minorForm T s.1 s.2.1.1 s.2.1.2) := by
  intro f hf
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro U hU
  apply ((criticalSpace T).mem_dualAnnihilator f).mp hf
  intro j p q hlt
  rw [← minorForm_apply]
  exact ((Submodule.mem_iInf _).mp hU) ⟨j,⟨(p,q),hlt⟩⟩

noncomputable def chartProjection (T : Tensor d) (i : Fin 3) (pivot : Index d) :=
  (aeval (chartVars i pivot)).toLinearMap.comp (projectionMap T i)

private theorem chart_projection_minor (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (j : Fin 3) (p q : Fin (d j)) :
    chartProjection T i pivot (minorForm T j p q) =
      let v := chartGraph T i pivot
      contractPoly T v j p * v ⟨j,q⟩ - contractPoly T v j q * v ⟨j,p⟩ := by
  apply MvPolynomial.funext
  intro u
  change ((aeval u).comp (aeval (chartVars i pivot))) (projectedPullback T i (minorForm T j p q)) = _
  have hcomp : (aeval u).comp (aeval (chartVars i pivot)) =
      aeval (fun s : TupleCoord d => chartPoint i pivot u s.1 s.2) := by ext; simp [chartPoint]
  rw [hcomp, eval_projectedPullback, minorForm_apply, critical_equation_decomposable]
  simp [eval_contractPoly, eval_chartGraph]

private theorem graph_contraction_poly (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (p : Fin (d i)) :
    contractPoly T (chartGraph T i pivot) i p = chartGraph T i pivot ⟨i,p⟩ := by
  apply MvPolynomial.funext
  intro u
  simp only [eval_contractPoly, eval_chartGraph, third_contraction_graph]
  simp [graphTuple]

private theorem chartGraph_pivot (T : Tensor d) (i : Fin 3) (pivot : Index d)
    {j : Fin 3} (hj : j ≠ i) : chartGraph T i pivot ⟨j,pivot j⟩ = 1 := by
  simp [chartGraph, update_of_ne hj, chartVars]

/-- A rank-one tensor supported at the chart pivot makes each chart equation
equal to minus its coordinate. This gives a simple incidence point for every
chart, even though the same tensor can have singular zeros on other charts. -/
theorem chartEquations_unit (i : Fin 3) (pivot : Index d) (s : ChartCoord i pivot) :
    chartEquations (Pi.single pivot 1) i pivot s = -X s := by
  classical
  let T : Tensor d := Pi.single pivot 1
  have hc (v : TupleCoord d → MvPolynomial (ChartCoord i pivot) ℂ) (j : Fin 3) (p : Fin (d j)) :
      contractPoly T v j p =
        if pivot j = p then ∏ k ∈ Finset.univ.erase j, v ⟨k,pivot k⟩ else 0 := by
    unfold contractPoly
    rw [Finset.sum_eq_single pivot]
    · simp [T]
    · intro I _ hI
      simp [T, Pi.single_eq_of_ne hI]
    · simp
  have hx (j : Fin 3) : chartVars i pivot ⟨j,pivot j⟩ = 1 := by simp [chartVars]
  have hv (j : Fin 3) : chartGraph T i pivot ⟨j,pivot j⟩ = 1 := by
    by_cases hj : j = i
    · subst j
      simp [chartGraph, hc, hx]
    · exact chartGraph_pivot _ _ _ hj
  obtain ⟨⟨j,p⟩,hj,hp⟩ := s
  change j ≠ i at hj
  change p ≠ pivot j at hp
  change contractPoly T (chartGraph T i pivot) j p - chartGraph T i pivot ⟨j,p⟩ *
    contractPoly T (chartGraph T i pivot) j (pivot j) = _
  rw [hc, hc]
  simp only [Ne.symm hp, if_false, if_true, hv, Finset.prod_const_one, mul_one, zero_sub]
  simp [chartGraph, chartVars, hj, hp]

theorem chart_jacobian_unit (i : Fin 3) (pivot : Index d) (u : ChartCoord i pivot → ℂ) :
    (Matrix.of fun s t => eval u (pderiv t (chartEquations (Pi.single pivot 1) i pivot s))).det ≠ 0 := by
  classical
  have hm : (Matrix.of fun s t => eval u (pderiv t (chartEquations (Pi.single pivot 1) i pivot s))) =
      -(1 : Matrix (ChartCoord i pivot) _ ℂ) := by
    ext s t
    by_cases h : s = t
    · subst t
      simp [chartEquations_unit]
    · simp [chartEquations_unit, h]
  rw [hm, Matrix.det_neg]
  simp

/-- The full ideal of critical equations on a chart equals the ideal generated
by the square system used in the Jacobian test, including scheme multiplicities. -/
theorem chart_ideal_eq (T : Tensor d) (i : Fin 3) (pivot : Index d) :
    (projectedIdeal T i).map (aeval (chartVars i pivot)).toRingHom =
      Ideal.span (Set.range (chartEquations T i pivot)) := by
  classical
  let v := chartGraph T i pivot
  let g := contractPoly T v
  let I := Ideal.span (Set.range (chartEquations T i pivot))
  have hgen (j : Fin 3) (hj : j ≠ i) (p : Fin (d j)) :
      g j p - v ⟨j,p⟩ * g j (pivot j) ∈ I := by
    by_cases hp : p = pivot j
    · subst p
      simp [v, chartGraph_pivot T i pivot hj]
    · exact Ideal.subset_span (Set.mem_range_self (⟨⟨j,p⟩,hj,hp⟩ : ChartCoord i pivot))
  rw [projectedIdeal, Ideal.map_span, Set.image_image]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    change chartProjection T i pivot f ∈ I
    have hs := dualAnnihilator_le_minorSpan T hf
    clear hf
    induction hs using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨j,⟨⟨p,q⟩,_⟩⟩,rfl⟩ := hf
      rw [chart_projection_minor]
      change g j p * v ⟨j,q⟩ - g j q * v ⟨j,p⟩ ∈ I
      by_cases hj : j = i
      · subst j
        simp [g, v, graph_contraction_poly, mul_comm]
      · convert I.sub_mem (I.mul_mem_right (v ⟨j,q⟩) (hgen j hj p))
            (I.mul_mem_right (v ⟨j,p⟩) (hgen j hj q)) using 1
        ring
    | zero => simp
    | add f₁ f₂ _ _ h₁ h₂ => simpa only [map_add] using I.add_mem h₁ h₂
    | smul a f _ h =>
      rw [map_smul, smul_eq_C_mul]
      exact I.mul_mem_left _ h
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨⟨j,p⟩,hj,hp⟩,rfl⟩
    change j ≠ i at hj
    change p ≠ pivot j at hp
    let J := Ideal.span ((↑(aeval (chartVars i pivot)).toRingHom ∘ projectedPullback T i) ''
      ((criticalSpace T).dualAnnihilator : Set _))
    have hm (r s : Fin (d j)) (hlt : r < s) : chartProjection T i pivot (minorForm T j r s) ∈ J :=
      Ideal.subset_span ⟨_,minorForm_mem T j r s hlt,rfl⟩
    change g j p - v ⟨j,p⟩ * g j (pivot j) ∈ J
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have h := hm _ _ hlt
      simp only [chart_projection_minor, chartGraph_pivot T i pivot hj, mul_one] at h
      simpa only [g, v, mul_comm] using h
    · have h := J.neg_mem (hm _ _ hgt)
      simp only [chart_projection_minor, chartGraph_pivot T i pivot hj, mul_one, neg_sub] at h
      simpa only [g, v, mul_comm] using h

end CoordinateChart

section HomogeneousPart

open OMA.S_arxiv_2605_22118 Arxiv260522118 Function

variable {d : Fin 3 → ℕ}

/-- The two surviving blocks each have degree two. Assigning weights to entire
blocks also gives the total degree and independence of the eliminated block. -/
theorem projectedPullback_weighted (T : Tensor d) (i : Fin 3)
    (f : Module.Dual ℂ (Tensor d)) (w : Fin 3 → ℕ) :
    (projectedPullback T i f).IsWeightedHomogeneous (fun s => w s.1)
      (2 * ∑ j ∈ Finset.univ.erase i, w j) := by
  classical
  simp only [projectedPullback, pullback, map_sum, map_mul, bind₁_C_right, map_prod, bind₁_X_right]
  apply IsWeightedHomogeneous.sum
  intro I _
  apply IsWeightedHomogeneous.C_mul
  let m := ∑ j ∈ Finset.univ.erase i, w j
  let n (j : Fin 3) := if j = i then m else w j
  have hn : ∑ j, n j = 2 * m := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), two_mul]
    have hn' : ∑ j ∈ Finset.univ.erase i, n j = m := Finset.sum_congr rfl
      (fun j hj => if_neg (Finset.mem_erase.mp hj).1)
    rw [hn', show n i = m by simp [n]]
  change IsWeightedHomogeneous _ _ (2 * m)
  rw [← hn]
  apply IsWeightedHomogeneous.prod
  intro j _
  by_cases hj : j = i
  · subst j
    rw [show n i = m by simp [n]]
    change IsWeightedHomogeneous _ ((update (β := fun k => Fin (d k) → MvPolynomial (TupleCoord d) ℂ)
      (fun k l => X ⟨k,l⟩) i (contractPoly T (fun s => X s) i) i) (I i)) m
    rw [update_self]
    apply IsWeightedHomogeneous.sum
    intro J _
    split_ifs
    · apply IsWeightedHomogeneous.C_mul
      exact IsWeightedHomogeneous.prod _ _ w fun k _ =>
        isWeightedHomogeneous_X ℂ (fun s : TupleCoord d => w s.1) ⟨k,J k⟩
    · exact isWeightedHomogeneous_zero ℂ _ _
  · rw [show n j = w j by simp [n, hj]]
    change IsWeightedHomogeneous _ ((update (β := fun k => Fin (d k) → MvPolynomial (TupleCoord d) ℂ)
      (fun k l => X ⟨k,l⟩) i (contractPoly T (fun s => X s) i) j) (I j)) (w j)
    rw [update_of_ne hj]
    exact isWeightedHomogeneous_X ℂ (fun s : TupleCoord d => w s.1) ⟨j,I j⟩

theorem projectedPullback_homogeneous (T : Tensor d) (i : Fin 3) (f : Module.Dual ℂ (Tensor d)) :
    (projectedPullback T i f).IsHomogeneous 4 := by
  change IsWeightedHomogeneous (fun _ => 1) _ 4
  simpa using projectedPullback_weighted T i f (fun _ => 1)

private theorem component_mul_of_homogeneous {σ : Type*} (q p : MvPolynomial σ ℂ)
    {n : ℕ} (hp : p.IsHomogeneous n) :
    homogeneousComponent n (q * p) = coeff 0 q • p := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent q]
  rw [Finset.sum_mul, map_sum]
  have hc (k : ℕ) : homogeneousComponent n (homogeneousComponent k q * p) =
      if k = 0 then coeff 0 q • p else 0 := by
    have hh := (homogeneousComponent_isHomogeneous k q).mul hp
    rw [homogeneousComponent_of_mem hh]
    by_cases hk : k = 0
    · subst k
      simp [homogeneousComponent_zero, smul_eq_C_mul]
    · simp [hk]
  simp_rw [hc]
  simp

/-- All projected generators have the same total degree. Thus a projected form
already in the ideal has a representation with constant coefficients. -/
theorem mem_projectedIdeal_iff (T : Tensor d) (i : Fin 3) (f : Module.Dual ℂ (Tensor d)) :
    projectedPullback T i f ∈ projectedIdeal T i ↔
      ∃ g ∈ (criticalSpace T).dualAnnihilator, projectionMap T i g = projectionMap T i f := by
  classical
  constructor
  · intro hf
    obtain ⟨s,hs,c,hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hf
    refine ⟨∑ j : s, coeff 0 (c j) • (j : Module.Dual ℂ (Tensor d)),
      Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hs j.property)), ?_⟩
    have he := congrArg (homogeneousComponent 4) hc
    simp only [map_sum, smul_eq_mul, component_mul_of_homogeneous _ _ (projectedPullback_homogeneous T i _),
      homogeneousComponent_eq_self (projectedPullback_homogeneous T i f)] at he
    simp only [map_sum, map_smul]
    exact he
  · rintro ⟨g,hg,he⟩
    change projectedPullback T i g = projectedPullback T i f at he
    exact he ▸ Ideal.subset_span ⟨g,hg,rfl⟩

/-- The nonvanishing Jacobian condition on all the affine charts of the product. -/
def SimpleCharts (T : Tensor d) (i : Fin 3) : Prop :=
  ∀ (pivot : Index d) (u : ChartCoord i pivot → ℂ),
    (∀ s, eval u (chartEquations T i pivot s) = 0) →
    (Matrix.of fun s t => eval u (pderiv t (chartEquations T i pivot s))).det ≠ 0

/-- Global extension in precisely the multidegree of the projected equations. -/
def ChartLifting (T : Tensor d) (i : Fin 3) : Prop :=
  ∀ p : MvPolynomial (TupleCoord d) ℂ,
    (∀ k : Fin 3, p.IsWeightedHomogeneous (fun s => if s.1 = k then 1 else 0)
      (if k = i then 0 else 2 : ℕ)) →
    (∀ pivot : Index d, aeval (chartVars i pivot) p ∈ Ideal.span (Set.range (chartEquations T i pivot))) →
    p ∈ projectedIdeal T i

theorem complete_of_chart_lifting (T : Tensor d) (i : Fin 3)
    (simple : SimpleCharts T i) (liftForms : ChartLifting T i) : ProjectedEquationsComplete T i := by
  intro f hf
  apply (mem_projectedIdeal_iff T i f).mp
  apply liftForms
  · intro k
    have h := projectedPullback_weighted T i f (fun j => if j = k then 1 else 0)
    by_cases hk : k = i
    · subst k
      simpa using h
    · simpa [hk] using h
  · exact fun pivot => chart_membership_of_simple T i pivot (simple pivot) f hf

/-- The incidence and Koszul obligations left after the coordinate reduction. -/
theorem generic_complete_of_chart_lifting (a b : ℕ)
    (simple : Generically (fun T : Tensor (format a b) => SimpleCharts T 2))
    (liftForms : ∀ T : Tensor (format a b), SimpleCharts T 2 → ChartLifting T 2) :
    Generically (fun T : Tensor (format a b) => ProjectedEquationsComplete T 2) :=
  simple.mono fun T hT => complete_of_chart_lifting T 2 hT (liftForms T hT)

end HomogeneousPart

end Arxiv260522118Geom

/-! ### Module: GeomSimplicity.lean -/

namespace Arxiv260522118Simplicity

open OMA.S_arxiv_2605_22118 Arxiv260522118 Arxiv260522118Geom
open MvPolynomial
open Function (update update_self update_of_ne update_eq_self)
open scoped BigOperators Topology

variable {d : Fin 3 → ℕ} {R S : Type} [CommRing R] [CommRing S]

private def neigh (c I : Index d) (j : Fin 3) : Prop :=
  I = update c j (I j)

private theorem neigh_other {c I : Index d} {j : Fin 3} (h : neigh c I j)
    {k : Fin 3} (hk : k ≠ j) : I k = c k := by
  simpa [update_of_ne hk] using congrFun h k

private noncomputable def point (c : Index d) (v : Index d → R) (j : Fin 3)
    (p : Fin (d j)) : R := if p = c j then 1 else v (update c j p)

private def qnorm (x : (j : Fin 3) → Fin (d j) → R) (j : Fin 3) : R :=
  ∑ p, (x j p)^2

private def weight (x : (j : Fin 3) → Fin (d j) → R) (I : Index d) (j : Fin 3) :=
  ∏ k ∈ Finset.univ.erase j, x k (I k)

-- The entries differing from the pivot in at least two blocks are free.
-- At a single differing block, solve its contraction equation for the entry.
private noncomputable def shell (c : Index d) (v : Index d → R)
    (x : (j : Fin 3) → Fin (d j) → R) (l : Fin 3 → R) (I : Index d) : R := by
  classical
  exact if h : ∃ j, neigh c I j then
    let j := h.choose
    l j * x j (I j) - ∑ J ∈ Finset.univ.erase I,
      if J j = I j then v J * weight x J j else 0
  else v I

private noncomputable def build (c : Index d) (v : Index d → R)
    (x : (j : Fin 3) → Fin (d j) → R) (l : Fin 3 → R) (value : R) (I : Index d) : R :=
  if I = c then value - ∑ J ∈ Finset.univ.erase c, shell c v x l J * ∏ k, x k (J k)
  else shell c v x l I

private noncomputable def parameters (c : Index d) (T : Tensor d) (x : VectorTuple d)
    (s : ℂ) (I : Index d) : ℂ := by
  classical
  exact if I = c then s else if h : ∃ j, neigh c I j then x h.choose (I h.choose) else T I

private theorem neigh_unique {c I : Index d} (hi : I ≠ c) {j k : Fin 3}
    (hj : neigh c I j) (hk : neigh c I k) : j = k := by
  by_contra hn
  apply hi
  funext i
  by_cases h : i = j
  · exact neigh_other hk (h ▸ hn)
  · exact neigh_other hj h

private theorem recovered_point (c : Index d) (T : Tensor d) (x : VectorTuple d)
    (hx : ∀ j, x j (c j) = 1) (s : ℂ) (j : Fin 3) (p : Fin (d j)) :
    point c (parameters c T x s) j p = x j p := by
  classical
  by_cases hp : p = c j
  · simp [point, hp, hx]
  have hi : update c j p ≠ c := fun h => hp (by simpa using congrFun h j)
  have hj : neigh c (update c j p) j := by simp [neigh]
  have he : ∃ k, neigh c (update c j p) k := ⟨j,hj⟩
  simp only [point, if_neg hp, parameters, if_neg hi, dif_pos he]
  rw [neigh_unique hi he.choose_spec hj, update_self]

private def volume (T : Tensor d) (x : VectorTuple d) := ∑ I, T I * ∏ k, x k (I k)

private theorem compat (T : Tensor d) (x : VectorTuple d) (l : Fin 3 → ℂ)
    (hl : ∀ j p, contraction T x j p = l j * x j p) (j : Fin 3) :
    l j * qnorm x j = volume T x := by
  calc
    _ = ∑ p, contraction T x j p * x j p := by simp [qnorm, Finset.mul_sum, hl, pow_two, mul_assoc]
    _ = _ := by
      simp only [contraction, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      unfold volume
      apply Finset.sum_congr rfl
      intro I _
      simp [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

private theorem recovered_tensor (c : Index d) (T : Tensor d) (x : VectorTuple d)
    (hx : ∀ j, x j (c j) = 1) (l : Fin 3 → ℂ)
    (hl : ∀ j p, contraction T x j p = l j * x j p) (s : ℂ) :
    build c (parameters c T x s) x l (volume T x) = T := by
  classical
  have hs (I : Index d) (hi : I ≠ c) : shell c (parameters c T x s) x l I = T I := by
    unfold shell
    split_ifs with he
    · let j := he.choose
      have hj : neigh c I j := he.choose_spec
      have hp : I j ≠ c j := by
        intro h
        exact hi (by simpa [neigh, h, update_eq_self] using hj)
      let f (J : Index d) := if J j = I j then T J * weight x J j else 0
      have hsum : ∑ J ∈ Finset.univ.erase I,
          (if J j = I j then parameters c T x s J * weight x J j else 0) =
          ∑ J ∈ Finset.univ.erase I, f J := by
        apply Finset.sum_congr rfl
        intro J hJ
        by_cases h : J j = I j
        · have hn : J ≠ c := fun e => hp (h ▸ congrFun e j)
          have hnone : ¬ ∃ k, neigh c J k := by
            rintro ⟨k,hk⟩
            by_cases e : j = k
            · subst k
              exact (Finset.mem_erase.mp hJ).1 (hk.trans ((congrArg (update c j) h).trans hj.symm))
            · exact hp (h ▸ neigh_other hk e)
          simp [f, h, parameters, hn, hnone]
        · simp [f, h]
      change _ - _ = _
      rw [← hl, hsum]
      change (∑ J, f J) - _ = _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ I)]
      have hw : weight x I j = 1 := Finset.prod_eq_one fun k hk => by
        rw [neigh_other hj (Finset.mem_erase.mp hk).1, hx]
      simp [f, hw]
    · simp [parameters, hi, he]
  funext I
  by_cases hi : I = c
  · subst I
    simp only [build, if_true, volume]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c)]
    rw [Finset.sum_congr rfl (fun J hJ => congrArg (· * ∏ k, x k (J k))
      (hs J (Finset.mem_erase.mp hJ).1))]
    simp [hx]
  · simpa only [build, if_neg hi] using hs I hi

-- For nonzero squared norms, all three eigenvalues have a common parameter.
private def sectionL (x : (j : Fin 3) → Fin (d j) → R) (s : R) (j : Fin 3) :=
  s * ∏ k ∈ Finset.univ.erase j, qnorm x k

private noncomputable def tensorPoly (c : Index d) : Index d → MvPolynomial (Index d) ℂ :=
  let v := (X : Index d → MvPolynomial (Index d) ℂ)
  let x := point c v
  build c v x (sectionL x (v c)) (v c * ∏ j, qnorm x j)

private theorem map_build (f : R →+* S) (c : Index d) (v : Index d → R)
    (x : (j : Fin 3) → Fin (d j) → R) (l : Fin 3 → R) (val : R) (I : Index d) :
    f (build c v x l val I) = build c (fun J => f (v J)) (fun j p => f (x j p))
      (fun j => f (l j)) (f val) I := by
  classical
  have hs (J : Index d) : f (shell c v x l J) =
      shell c (fun K => f (v K)) (fun j p => f (x j p)) (fun j => f (l j)) J := by
    unfold shell
    split_ifs <;> simp [weight, apply_ite f]
  unfold build
  split_ifs <;> simp [hs]

private theorem eval_tensorPoly (c : Index d) (v : Index d → ℂ) (I : Index d) :
    eval v (tensorPoly c I) = build c v (point c v) (sectionL (point c v) (v c))
      (v c * ∏ j, qnorm (point c v) j) I := by
  simp only [tensorPoly, map_build, eval_X, point, sectionL, qnorm, apply_ite (eval v),
    map_one, map_mul, map_prod, map_sum, map_pow]
  rfl

private noncomputable def form {σ : Type} (T : Index d → R)
    (v : TupleCoord d → MvPolynomial σ R) (j : Fin 3) (p : Fin (d j)) :=
  ∑ I : Index d, if I j = p then C (T I) * ∏ k ∈ Finset.univ.erase j, v ⟨k,I k⟩ else 0

private noncomputable def cv (i : Fin 3) (c : Index d) (s : TupleCoord d) :
    MvPolynomial (ChartCoord i c) R :=
  if h : s.1 ≠ i ∧ s.2 ≠ c s.1 then X ⟨s,h⟩ else 1

private noncomputable def graph (T : Index d → R) (i : Fin 3) (c : Index d)
    (s : TupleCoord d) : MvPolynomial (ChartCoord i c) R :=
  update (β := fun j => Fin (d j) → MvPolynomial (ChartCoord i c) R)
    (fun j k => cv i c ⟨j,k⟩) i (form T (cv i c) i) s.1 s.2

private noncomputable def eqn (T : Index d → R) (i : Fin 3) (c : Index d)
    (s : ChartCoord i c) :=
  form T (graph T i c) s.1.1 s.1.2 - graph T i c s.1 * form T (graph T i c) s.1.1 (c s.1.1)

private theorem map_eqn (f : R →+* S) (T : Index d → R) (i : Fin 3) (c : Index d)
    (s : ChartCoord i c) : map f (eqn T i c s) = eqn (fun J => f (T J)) i c s := by
  have hm {σ : Type} (v : TupleCoord d → MvPolynomial σ R) (j : Fin 3) (p : Fin (d j)) :
      map f (form T v j p) = form (fun I => f (T I)) (fun r => map f (v r)) j p := by
    simp [form, apply_ite (map f)]
  have hc : (fun r => map f (cv i c r)) = cv i c := by
    funext r
    unfold cv
    split_ifs <;> simp
  have hg : (fun r => map f (graph T i c r)) = graph (fun I => f (T I)) i c := by
    funext r
    by_cases h : r.1 = i
    · obtain ⟨k,p⟩ := r
      change k = i at h
      subst k
      simp only [graph, update_self, hm, hc]
    · simpa only [graph, update_of_ne h] using congrFun hc r
  simp only [eqn, map_sub, map_mul, hm, hg, congrFun hg s.1]

private noncomputable def jac (c : Index d) (T : Index d → R)
    (u : ChartCoord 2 c → R) : R :=
  (Matrix.of fun s t => eval u (pderiv t (eqn T 2 c s))).det

private theorem map_jac (f : R →+* S) (c : Index d) (T : Index d → R)
    (u : ChartCoord 2 c → R) :
    f (jac c T u) = jac c (fun I => f (T I)) (fun s => f (u s)) := by
  unfold jac
  rw [RingHom.map_det]
  congr 1
  ext s t
  change f (eval u _) = eval _ _
  rw [← map_eqn f T, pderiv_map, eval_map]
  exact eval₂_comp f u _

private def input (c : Index d) (x : (j : Fin 3) → Fin (d j) → R) (s : ChartCoord 2 c) :=
  x s.1.1 s.1.2

private noncomputable def jacPoly (c p : Index d) : MvPolynomial (Index d) ℂ :=
  jac p (tensorPoly c) (input p (point c X))

private theorem eval_jacPoly (c p : Index d) (v : Index d → ℂ) :
    eval v (jacPoly c p) = jac p (fun I => eval v (tensorPoly c I)) (input p (point c v)) := by
  simp only [jacPoly, map_jac, input, point, apply_ite (eval v), eval_X, map_one]
  rfl

private theorem unit_eqn (c p : Index d) (hp : ∀ j, j ≠ 2 → c j = p j)
    (s : ChartCoord 2 p) :
    eqn (R := ℂ) (Pi.single c 1) 2 p s = chartEquations (Pi.single p 1) 2 p s := by
  classical
  let T : Tensor d := Pi.single c 1
  change eqn T 2 p s = _
  rw [chartEquations_unit]
  let V := chartGraph T 2 p
  have hct (v' : TupleCoord d → MvPolynomial (ChartCoord 2 p) ℂ) (j : Fin 3) (q : Fin (d j)) :
      contractPoly T v' j q = if c j = q then ∏ k ∈ Finset.univ.erase j, v' ⟨k,c k⟩ else 0 := by
    unfold contractPoly
    rw [Finset.sum_eq_single c]
    · simp [T]
    · intro I _ hI
      simp [T, Pi.single_eq_of_ne hI]
    · simp
  have hv' (j : Fin 3) : V ⟨j,c j⟩ = 1 := by
    by_cases hj : j = 2
    · subst j
      simp only [V, chartGraph, update_self, hct, if_true]
      apply Finset.prod_eq_one
      intro k hk
      simp [chartVars, hp k (Finset.mem_erase.mp hk).1]
    · simp [V, chartGraph, update_of_ne hj, chartVars, hp j hj]
  obtain ⟨⟨j,q⟩,hj,hq'⟩ := s
  change j ≠ 2 at hj
  change q ≠ p j at hq'
  change contractPoly T V j q - V ⟨j,q⟩ * contractPoly T V j (p j) = _
  have hn : c j ≠ q := by rw [hp j hj]; exact Ne.symm hq'
  rw [hct, hct, if_neg hn, if_pos (hp j hj)]
  simp [hv', V, chartGraph, chartVars, hj, hq']

private theorem tensorPoly_unit (c : Index d) : ∃ v : Index d → ℂ,
    (fun I => eval v (tensorPoly c I)) = Pi.single c 1 := by
  classical
  let T : Tensor d := Pi.single c 1
  let x : VectorTuple d := fun j => Pi.single (c j) 1
  let v := parameters c T x 1
  have hx (j) : x j (c j) = 1 := by simp [x]
  have hv : point c v = x := funext fun j => funext (recovered_point c T x hx 1 j)
  have hc : v c = 1 := by simp [v, parameters]
  have hq (j) : qnorm x j = 1 := by
    unfold qnorm
    rw [Finset.sum_eq_single (c j)] <;> simp_all [x, Pi.single_eq_of_ne]
  have hl (j p) : contraction T x j p = 1 * x j p := by
    unfold contraction
    rw [Finset.sum_eq_single c]
    · by_cases h : p = c j
      · simp [h, T, hx]
      · simp [Ne.symm h, h, x, Pi.single_eq_of_ne]
    · intro I _ h
      simp [T, Pi.single_eq_of_ne h]
    · simp
  have hval : volume T x = 1 := by simpa [hq] using (compat T x (fun _ => 1) hl 0).symm
  have ht : (fun I => eval v (tensorPoly c I)) = T := by
    have hh := recovered_tensor c T x hx (fun _ => 1) hl 1
    rw [hval] at hh
    have hsl : sectionL x 1 = fun _ => 1 := by funext j; simp [sectionL, hq]
    simpa only [eval_tensorPoly, hv, hc, hsl, hq, Finset.prod_const_one, mul_one] using hh
  exact ⟨v, ht⟩

private theorem unit_jac (c p : Index d) (hp : ∀ j, j ≠ 2 → c j = p j)
    (u : ChartCoord 2 p → ℂ) : jac p (Pi.single c 1) u ≠ 0 := by
  have hh : eqn (R := ℂ) (Pi.single c 1) 2 p = chartEquations (Pi.single p 1) 2 p :=
    funext (unit_eqn c p hp)
  unfold jac
  rw [hh]
  exact chart_jacobian_unit 2 p u

private theorem jacPoly_ne (c p : Index d) (hp : ∀ j, j ≠ 2 → c j = p j) : jacPoly c p ≠ 0 := by
  obtain ⟨v,hv⟩ := tensorPoly_unit c
  intro h
  have he := eval_jacPoly c p v
  rw [h, map_zero, hv] at he
  exact unit_jac c p hp _ he.symm

-- Keep the full elimination identity so it can also be evaluated on limits.
private theorem relation {ι : Type} [Fintype ι] (phi : ι → MvPolynomial ι ℂ)
    {h : MvPolynomial ι ℂ} (hh : h ≠ 0) :
    ∃ B : MvPolynomial (Option ι) ℂ, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧
      (∀ T, eval (fun o : Option ι => o.elim 0 T) B = eval T P) ∧
      ∀ v, eval (fun o : Option ι => o.elim (eval v h) (fun j => eval v (phi j))) B = 0 := by
  classical
  let w (o : Option ι) := o.elim h phi
  have hi : ¬ AlgebraicIndependent ℂ w := by
    intro hi
    have hc := hi.cardinalMk_le_trdeg
    simp [trdeg_of_isDomain] at hc
  rw [algebraicIndependent_iff] at hi
  push Not at hi
  obtain ⟨A,hA,hne⟩ := hi
  let e := optionEquivLeft ℂ ι
  obtain ⟨q,hq,hX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (e A) ((map_ne_zero_iff e e.injective).mpr hne) 0
  simp only [map_zero, sub_zero] at hq hX
  have hz : aeval w (e.symm q) = 0 := by
    have hp := congrArg (fun z => aeval w (e.symm z)) hq
    simp only [AlgEquiv.symm_apply_apply, hA, map_mul, map_pow] at hp
    have hu : aeval w (e.symm Polynomial.X) = h := by simp [e, optionEquivLeft_symm_X, w]
    rw [hu] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero _ hh)
  refine ⟨e.symm q, q.coeff 0, fun hzero => hX (Polynomial.X_dvd_iff.mpr hzero), ?_, ?_⟩
  · intro T
    rw [optionEquivLeft_elim_eval]
    simp [e, ← Polynomial.coeff_zero_eq_eval_zero]
  · intro v
    have hc : (aeval v).comp (aeval w) =
        aeval (fun o : Option ι => o.elim (eval v h) (fun j => eval v (phi j))) := by
      ext o
      cases o <;> simp [w, aeval_eq_eval]
    change aeval _ _ = _
    rw [← hc, AlgHom.comp_apply, hz, map_zero]

private theorem build_parameters (c : Index d) (T : Tensor d) (x y : VectorTuple d)
    (s : ℂ) (l : Fin 3 → ℂ) (val : ℂ) :
    build c (parameters c T x s) y l val = build c (parameters c T x 0) y l val := by
  classical
  have heq (I : Index d) (hi : I ≠ c) :
      parameters c T x s I = parameters c T x 0 I := by simp [parameters, hi]
  have hs (I : Index d) (hi : I ≠ c) : shell c (parameters c T x s) y l I =
      shell c (parameters c T x 0) y l I := by
    unfold shell
    split_ifs with he
    · dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro J _
      split_ifs with hj
      · congr 1
        apply heq
        rintro rfl
        apply hi
        simpa [neigh, ← hj, update_eq_self] using he.choose_spec
      · rfl
    · exact heq I hi
  funext I
  unfold build
  split_ifs with hi
  · congr 1
    exact Finset.sum_congr rfl fun J hJ => congrArg (· * _) (hs J (Finset.mem_erase.mp hJ).1)
  · exact hs I hi

private theorem regular_identity (c p : Index d) (B : MvPolynomial (Option (Index d)) ℂ)
    (hB : ∀ v, eval (fun o : Option (Index d) => o.elim (eval v (jacPoly c p))
      (fun j => eval v (tensorPoly c j))) B = 0)
    (T : Tensor d) (x : VectorTuple d) (hx : ∀ j, x j (c j) = 1)
    (l : Fin 3 → ℂ) (val : ℂ) (hl : ∀ j, l j * qnorm x j = val)
    (hn : ∀ j, qnorm x j ≠ 0) :
    let U := build c (parameters c T x 0) x l val
    eval (fun o : Option (Index d) => o.elim (jac p U (input p x)) U) B = 0 := by
  let s := val / ∏ j, qnorm x j
  let v := parameters c T x s
  have hv : point c v = x := funext fun j => funext (recovered_point c T x hx s j)
  have hc : v c = s := by simp [v, parameters]
  have hprod := Finset.prod_ne_zero_iff.mpr (fun j (_ : j ∈ Finset.univ) => hn j)
  have hval : s * ∏ j, qnorm x j = val := div_mul_cancel₀ _ hprod
  have hsl : sectionL x s = l := by
    funext j
    apply mul_right_cancel₀ (hn j)
    rw [hl, sectionL, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ _), hval]
  have ht : (fun I => eval v (tensorPoly c I)) = build c (parameters c T x 0) x l val := by
    simp only [eval_tensorPoly, hv, hc, hsl, hval]
    exact build_parameters c T x x s l val
  simpa only [eval_jacPoly, ht, hv] using hB v

private theorem deform_block {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (hx : x i = 1)
    (hq : ∑ p, (x p)^2 = 0) (δ : ℂ → ℂ) (hδ : ContinuousAt δ 0) (h0 : δ 0 = 0) :
    ∃ y : ℂ → Fin n → ℂ, y 0 = x ∧ (∀ t, y t i = 1) ∧
      (∀ t, ∑ p, (y t p)^2 = δ t) ∧ ∀ p, ContinuousAt (fun t => y t p) 0 := by
  classical
  obtain ⟨k,hki,hk⟩ : ∃ k, k ≠ i ∧ x k ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_single i] at hq
    · simp [hx] at hq
    · intro k _ hki
      simp [h k hki]
    · simp
  let z (t : ℂ) := x k * (1 + δ t / (x k)^2).sqrt
  have hz (t) : (z t)^2 = (x k)^2 + δ t := by
    dsimp only [z]
    rw [mul_pow, Complex.sqrt, ← Complex.cpow_nat_mul]
    norm_num
    field_simp
  have hz0 : z 0 = x k := by simp [z, h0]
  have hzcont : ContinuousAt z 0 := by
    have hh : ContinuousAt (fun t => 1 + δ t / (x k)^2) 0 := by fun_prop
    have hs : ContinuousAt Complex.sqrt (1 + δ 0 / (x k)^2) := by
      rw [h0, zero_div, add_zero]
      exact Complex.continuousAt_sqrt (Or.inl (by simp))
    exact continuousAt_const.mul (hs.comp (f := fun t => 1 + δ t / (x k)^2) hh)
  refine ⟨fun t => update x k (z t), ?_, fun t => ?_, fun t => ?_, fun p => ?_⟩
  · simp [hz0, update_eq_self]
  · simpa only [update_of_ne (Ne.symm hki)] using hx
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)] at hq ⊢
    simp only [update_self, hz]
    rw [Finset.sum_congr rfl (fun p hp => congrArg (· ^ 2)
      (update_of_ne (Finset.mem_erase.mp hp).1 (z t) x))]
    linear_combination hq
  · by_cases hp : p = k
    · simpa [hp] using hzcont
    · simpa only [update_of_ne hp] using (continuousAt_const : ContinuousAt (fun _ : ℂ => x p) 0)

-- When the common contraction value is zero, deform it to t². An isotropic
-- factor can then have either a nonzero limiting eigenvalue or a zero one.
private theorem deform_factor {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (hx : x i = 1)
    (l : ℂ) (hl : l * ∑ p, (x p)^2 = 0) :
    ∃ (y : ℂ → Fin n → ℂ) (m : ℂ → ℂ), y 0 = x ∧ m 0 = l ∧
      (∀ t, y t i = 1) ∧ (∀ t, m t * ∑ p, (y t p)^2 = t^2) ∧
      (∀ p, ContinuousAt (fun t => y t p) 0) ∧ ContinuousAt m 0 := by
  classical
  by_cases hq : ∑ p, (x p)^2 = 0
  · by_cases h : l = 0
    · obtain ⟨y,hy,hi,hs,hc⟩ := deform_block x i hx hq id continuousAt_id rfl
      exact ⟨y,id,hy,h.symm,hi,fun t => by rw [hs]; exact (sq t).symm,hc,continuousAt_id⟩
    · obtain ⟨y,hy,hi,hs,hc⟩ := deform_block x i hx hq (fun t => t^2/l)
          (by fun_prop) (by simp)
      exact ⟨y,fun _ => l,hy,rfl,hi,fun t => by rw [hs]; field_simp,hc,continuousAt_const⟩
  · have h := (mul_eq_zero.mp hl).resolve_right hq
    refine ⟨fun _ => x,fun t => t^2 / ∑ p, (x p)^2,rfl,by simp [h],fun _ => hx,
      fun t => div_mul_cancel₀ _ hq,fun _ => continuousAt_const,by fun_prop⟩

private theorem cont_build (c : Index d) (T : Tensor d) (y : ℂ → VectorTuple d)
    (m : ℂ → Fin 3 → ℂ) (hy : ∀ j p, ContinuousAt (fun t => y t j p) 0)
    (hm : ∀ j, ContinuousAt (fun t => m t j) 0) (I : Index d) :
    ContinuousAt (fun t => build c (parameters c T (y t) 0) (y t) (m t) (t^2) I) 0 := by
  classical
  have hc (J : Index d) : ContinuousAt (fun t => parameters c T (y t) 0 J) 0 := by
    unfold parameters
    split_ifs <;> first | apply continuousAt_const | apply hy
  have hw (J : Index d) (j : Fin 3) : ContinuousAt (fun t => weight (y t) J j) 0 := by
    unfold weight
    fun_prop
  have hs (J : Index d) : ContinuousAt (fun t => shell c (parameters c T (y t) 0) (y t) (m t) J) 0 := by
    unfold shell
    split_ifs with he
    · dsimp only
      apply ContinuousAt.sub (by fun_prop)
      have ht (K : Index d) : ContinuousAt (fun t : ℂ => if K he.choose = J he.choose then
          parameters c T (y t) 0 K * weight (y t) K he.choose else 0) 0 := by
        split_ifs <;> fun_prop
      fun_prop
    · apply hc
  unfold build
  split_ifs <;> fun_prop

private theorem cont_jac (p : Index d) (U : ℂ → Tensor d) (u : ℂ → ChartCoord 2 p → ℂ)
    (hU : ∀ I, ContinuousAt (fun t => U t I) 0)
    (hu : ∀ s, ContinuousAt (fun t => u t s) 0) :
    ContinuousAt (fun t => jac p (U t) (u t)) 0 := by
  let V (t : ℂ) : Index d ⊕ ChartCoord 2 p → ℂ := Sum.elim (U t) (u t)
  let A : MvPolynomial (Index d ⊕ ChartCoord 2 p) ℂ :=
    jac p (fun I => X (Sum.inl I)) (fun s => X (Sum.inr s))
  have he (t) : eval (V t) A = jac p (U t) (u t) := by simp [A, map_jac, V]
  simp_rw [← he]
  apply (MvPolynomial.continuous_eval A).continuousAt.comp
  apply continuousAt_pi.mpr
  rintro (I|s)
  · exact hU I
  · exact hu s

private theorem incidence_identity (c p : Index d) (B : MvPolynomial (Option (Index d)) ℂ)
    (hB : ∀ v, eval (fun o : Option (Index d) => o.elim (eval v (jacPoly c p))
      (fun j => eval v (tensorPoly c j))) B = 0)
    (T : Tensor d) (x : VectorTuple d) (hx : ∀ j, x j (c j) = 1)
    (l : Fin 3 → ℂ) (hl : ∀ j k, contraction T x j k = l j * x j k) :
    eval (fun o : Option (Index d) => o.elim (jac p T (input p x)) T) B = 0 := by
  have hrec := recovered_tensor c T x hx l hl 0
  have hcomp := compat T x l hl
  by_cases hval : volume T x = 0
  · choose y m hy hm hnorm hcompat hcy hcm using fun j =>
      deform_factor (x j) (c j) (hx j) (l j) ((hcomp j).trans hval)
    let Y (t : ℂ) : VectorTuple d := fun j => y j t
    let L (t : ℂ) := fun j => m j t
    let U (t : ℂ) := build c (parameters c T (Y t) 0) (Y t) (L t) (t^2)
    have hY : Y 0 = x := funext hy
    have hL : L 0 = l := funext hm
    have hU : U 0 = T := by simpa only [U, hY, hL, zero_pow (by decide : 2 ≠ 0), hval] using hrec
    let W (t : ℂ) (o : Option (Index d)) := o.elim (jac p (U t) (input p (Y t))) (U t)
    have hcu := cont_build c T Y L hcy hcm
    have hc : ContinuousAt W 0 := by
      apply continuousAt_pi.mpr
      rintro (_|I)
      · exact cont_jac p U (fun t => input p (Y t)) hcu (fun s => hcy _ _)
      · exact hcu I
    have he (t : ℂ) (ht : t ≠ 0) : eval (W t) B = 0 :=
      regular_identity c p B hB T (Y t) (fun j => hnorm j t) (L t) (t^2)
        (fun j => hcompat j t) (fun j h => (pow_ne_zero 2 ht) (by
          rw [← hcompat j t]; change m j t * qnorm (Y t) j = 0; rw [h, mul_zero]))
    have hc' : ContinuousAt (fun t => eval (W t) B) 0 := (continuous_eval B).continuousAt.comp hc
    have hlim : eval (W 0) B ∈ ({0} : Set ℂ) :=
      isClosed_singleton.mem_of_tendsto (hc'.continuousWithinAt (s := {0}ᶜ))
        (Filter.mem_of_superset self_mem_nhdsWithin (fun t ht => he t ht))
    simpa only [Set.mem_singleton_iff, W, hU, hY] using hlim
  · have hn (j) : qnorm x j ≠ 0 := fun h => hval (by rw [← hcomp j, h, mul_zero])
    simpa only [hrec] using regular_identity c p B hB T x hx l (volume T x) hcomp hn

private theorem generic_incidence (c p : Index d) (hp : ∀ j, j ≠ 2 → c j = p j) :
    Generically (fun T : Tensor d => ∀ x : VectorTuple d, (∀ j, x j (c j) = 1) →
      (∀ j, ∃ l : ℂ, ∀ k, contraction T x j k = l * x j k) → jac p T (input p x) ≠ 0) := by
  obtain ⟨B,P,hP,h0,hB⟩ := relation (tensorPoly c) (jacPoly_ne c p hp)
  refine ⟨P,hP,?_⟩
  intro T ht x hx hl hj
  choose l hl using hl
  have he := incidence_identity c p B hB T x hx l hl
  rw [hj, h0] at he
  exact ht he

private theorem scale_contraction (T : Tensor d) (x : VectorTuple d) (s : Fin 3 → ℂ)
    (j : Fin 3) (p : Fin (d j)) :
    contraction T (fun k q => s k * x k q) j p =
      (∏ k ∈ Finset.univ.erase j, s k) * contraction T x j p := by
  unfold contraction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  split_ifs <;> simp [Finset.prod_mul_distrib, mul_left_comm]

private theorem chart_proof (a b : ℕ) (p : Index (format a b)) :
    Generically (fun T : Tensor (format a b) => ∀ u : ChartCoord 2 p → ℂ,
      (∀ r, eval u (chartEquations T 2 p r) = 0) → jac p T u ≠ 0) := by
  classical
  have allc := Generically.all (fun k : Fin (format a b 2) =>
    generic_incidence (update p 2 k) p (fun _ hj => update_of_ne hj _ _))
  refine ((generic_third_contraction a b).and allc).mono ?_
  rintro T ⟨hthird,hinc⟩ u hu
  let x := chartPoint 2 p u
  let y := graphTuple T 2 x
  have hx (j : Fin 3) : x j (p j) = 1 := by simp [x, chartPoint, chartVars]
  have hxn (j : Fin 3) : x j ≠ 0 := fun h => one_ne_zero ((hx j).symm.trans (congrFun h _))
  have hy2 : y 2 ≠ 0 := by simpa [y, graphTuple] using hthird x (hxn 0) (hxn 1)
  have hy (j : Fin 3) : y j ≠ 0 := by
    by_cases hj : j = 2
    · subst j
      exact hy2
    · simpa only [y, graphTuple, update_of_ne hj] using hxn j
  have hcrit := (chart_zero_iff_critical T 2 p u).mp hu
  obtain ⟨_,hprop⟩ := (singular_iff_critical T y).mpr ⟨hy,hcrit⟩
  obtain ⟨k,hk⟩ : ∃ k, y 2 k ≠ 0 := by
    by_contra! h
    exact hy2 (funext h)
  let c := update p 2 k
  let s (j : Fin 3) := (y j (c j))⁻¹
  let z : VectorTuple (format a b) := fun j q => s j * y j q
  have h1 (j : Fin 3) (hj : j ≠ 2) : y j (c j) = 1 := by
    simpa only [y, c, graphTuple, update_of_ne hj] using hx j
  have hn (j) : y j (c j) ≠ 0 := by
    by_cases hj : j = 2
    · subst j
      simpa only [c, update_self] using hk
    · rw [h1 j hj]; exact one_ne_zero
  have hz (j) : z j (c j) = 1 := inv_mul_cancel₀ (hn j)
  have hi : input p z = u := by
    funext r
    obtain ⟨⟨j,q⟩,hj,hq⟩ := r
    change j ≠ 2 at hj
    change q ≠ p j at hq
    change (y j (c j))⁻¹ * y j q = _
    rw [h1 j hj, inv_one, one_mul]
    simp [y, graphTuple, x, chartPoint, chartVars, hj, hq]
  rw [← hi]
  apply hinc k z hz
  intro j
  obtain ⟨l,hl⟩ := hprop j
  refine ⟨(∏ k ∈ Finset.univ.erase j, s k) * l / s j, fun q => ?_⟩
  change contraction T (fun k q => s k * y k q) j q = _ * (s j * y j q)
  rw [scale_contraction, hl]
  have hs : s j ≠ 0 := inv_ne_zero (hn j)
  field_simp

end Arxiv260522118Simplicity

theorem Arxiv260522118Geom.generic_simpleCharts (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Arxiv260522118.Generically (fun T : OMA.S_arxiv_2605_22118.Tensor
      (OMA.S_arxiv_2605_22118.format a b) => Arxiv260522118Geom.SimpleCharts T 2) := by
  have _ := And.intro ha hb
  exact Arxiv260522118.Generically.all (Arxiv260522118Simplicity.chart_proof a b)

/-! ### Module: GeomLift.lean -/

/-!
The affine Koszul complex here is represented by alternating maps over the
constant coordinate space with polynomial coefficients. At a simple zero a
Jacobian minor clears the shifted variables into the equation ideal.
Specializing one variable at a time proves exactness after inverting this
minor. Testing the ideal of multipliers at maximal ideals then gives exactness
on the entire chart. Clearing denominators gives the corresponding result on
each coordinate overlap.

The final section proves that a horizontal linear Euler lift on one chart
suffices for membership in the global projected ideal. The remaining assertion
is that simple charts supply such a lift, expressed by `EulerDescent`.
The one-factor Laurent calculation and the abstract double-complex chase below
are ingredients for proving this assertion on the product cover.
-/

namespace Arxiv260522118Lift

open MvPolynomial AlternatingMap
open scoped BigOperators Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Koszul coefficients in the basis dual to the coordinate vectors. -/
abbrev Chains (ι R : Type) [AddCommGroup R] [Module ℂ R] (n : ℕ) :=
  (ι → ℂ) [⋀^Fin n]→ₗ[ℂ] R

noncomputable def boundary (g : ι → R) {n : ℕ} (z : Chains ι R (n+1)) : Chains ι R n :=
  ∑ j, g j • z.curryLeft (Pi.single j 1)

theorem boundary_apply (g : ι → R) {n : ℕ} (z : Chains ι R (n+1)) (v : Fin n → ι → ℂ) :
    boundary g z v = ∑ j, g j * z (Fin.cons (Pi.single j 1) v) := by
  let e : Chains ι R n →+ R :=
    { toFun := fun f => f v, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change e (∑ j, _) = _
  rw [map_sum]
  rfl

theorem boundary_smul (g : ι → R) (c : R) {n : ℕ} (z : Chains ι R (n+1)) :
    boundary g (c • z) = c • boundary g z := by
  ext v
  simp [boundary_apply, Finset.mul_sum, mul_left_comm]

theorem boundary_sub (g : ι → R) {n : ℕ} (z w : Chains ι R (n+1)) :
    boundary g (z-w) = boundary g z - boundary g w := by
  ext v
  simp [boundary_apply, mul_sub, Finset.sum_sub_distrib]

noncomputable def wedge (j : ι) {n : ℕ} (z : Chains ι R n) : Chains ι R (n+1) :=
  alternatizeUncurryFin ((LinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).smulRight z)

private theorem remove_cons {M : Type*} {n : ℕ} (x : M) (v : Fin (n+1) → M) (i : Fin (n+1)) :
    i.succ.removeNth (Fin.cons (α := fun _ => M) x v) = Fin.cons (α := fun _ => M) x (i.removeNth v) :=
  Fin.cons_comp_succ_succAbove x v i

theorem boundary_wedge_cycle (g : ι → R) (j : ι) {n : ℕ} (z : Chains ι R (n+1))
    (hz : boundary g z = 0) : boundary g (wedge j z) = g j • z := by
  ext v
  rw [boundary_apply]
  have hw (k : ι) : wedge j z (Fin.cons (Pi.single k 1) v) =
      Pi.single (M := fun _ : ι => ℂ) k 1 j • z v +
      ∑ i : Fin (n+1), (-1 : ℤ) ^ (i.succ : ℕ) •
        (v i j • z (Fin.cons (Pi.single k 1) (i.removeNth v))) := by
    rw [wedge, alternatizeUncurryFin_apply, Fin.sum_univ_succ]
    simp [remove_cons]
  simp_rw [hw]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have first : (∑ i, g i * ((Pi.single (M := fun _ : ι => ℂ) i 1 j) • z v)) = g j * z v := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Pi.single_eq_of_ne (Ne.symm hbj)]
    · simp
  rw [first, Finset.sum_comm]
  suffices ∀ i : Fin (n+1), (∑ k, g k * ((-1 : ℤ) ^ (i.succ : ℕ) •
      (v i j • z (Fin.cons (Pi.single k 1) (i.removeNth v))))) = 0 by simp only [this, Finset.sum_const_zero, add_zero]; rfl
  intro i
  have he := DFunLike.congr_fun hz (i.removeNth v)
  rw [boundary_apply] at he
  simp only [AlternatingMap.zero_apply] at he
  simp_rw [mul_smul_comm]
  rw [← Finset.smul_sum, ← Finset.smul_sum, he, smul_zero, smul_zero]

noncomputable def boundaryMap (g : ι → R) (n : ℕ) : Chains ι R (n+1) →ₗ[R] Chains ι R n where
  toFun := boundary g
  map_add' z w := by ext v; simp [boundary_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := fun c z => boundary_smul g c z

theorem boundary_boundary (g : ι → R) {n : ℕ} (z : Chains ι R (n+2)) :
    boundary g (boundary g z) = 0 := by
  ext v
  simp only [boundary_apply, Finset.mul_sum, AlternatingMap.zero_apply]
  classical
  let t (i j : ι) := g i * (g j * z (Fin.cons (Pi.single j 1) (Fin.cons (Pi.single i 1) v)))
  change (∑ i, ∑ j, t i j) = 0
  have ha (i j : ι) : t i j = - t j i := by
    have hv (i j : ι) : (Fin.cons (α := fun _ => ι → ℂ) (Pi.single j 1)
        (Fin.cons (Pi.single i 1) v)) ∘ Equiv.swap 0 1 =
        Fin.cons (Pi.single i 1) (Fin.cons (Pi.single j 1) v) := by
      funext k
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
      · simp
      · simp
      · have h1 : k.succ.succ ≠ 1 := fun h => k.succ_ne_zero (Fin.succ_injective _ h)
        simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h1]
    have hs := z.map_swap (Fin.cons (α := fun _ => ι → ℂ) (Pi.single i 1)
      (Fin.cons (Pi.single j 1) v)) (Fin.zero_ne_one : (0 : Fin (n+2)) ≠ 1)
    rw [hv] at hs
    unfold t
    rw [hs, mul_neg, mul_neg, mul_left_comm]
  have h : (∑ i, ∑ j, t i j) = -(∑ i, ∑ j, t i j) := by
    calc
      _ = ∑ i, ∑ j, -t j i := Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ha i j
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
  have hh : (2 : ℂ) • (∑ i, ∑ j, t i j) = 0 := by
    rw [show (2 : ℂ) = 1+1 by norm_num, add_smul, one_smul, ← neg_eq_iff_add_eq_zero]
    exact h.symm
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

noncomputable def multipliers (g : ι → R) {n : ℕ} (z : Chains ι R n) : Ideal R :=
  (LinearMap.range (boundaryMap g n)).comap ((LinearMap.id : R →ₗ[R] R).smulRight z)

theorem span_le_multipliers (g : ι → R) {n : ℕ} (z : Chains ι R (n+1))
    (hz : boundary g z = 0) : Ideal.span (Set.range g) ≤ multipliers g z := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨wedge j z, boundary_wedge_cycle g j z hz⟩

variable {S : Type} [CommRing S] [Algebra ℂ S]

noncomputable def changeCoeff (f : R →ₐ[ℂ] S) {n : ℕ} (z : Chains ι R n) : Chains ι S n :=
  f.toLinearMap.compAlternatingMap z

theorem change_boundary (f : R →ₐ[ℂ] S) (g : ι → R) {n : ℕ} (z : Chains ι R (n+1)) :
    changeCoeff f (boundary g z) = boundary (f ∘ g) (changeCoeff f z) := by
  ext v
  simp [changeCoeff, boundary_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem change_smul (f : R →ₐ[ℂ] S) (c : R) {n : ℕ} (z : Chains ι R n) :
    changeCoeff f (c • z) = f c • changeCoeff f z := by
  ext v
  simp [changeCoeff]

omit [Fintype ι] [DecidableEq ι] in
theorem change_zero (f : R →ₐ[ℂ] S) (n : ℕ) : changeCoeff f (0 : Chains ι R n) = 0 := by
  ext v
  simp [changeCoeff]

omit [DecidableEq ι] in
theorem chains_eq_zero_of_card_lt {n : ℕ} (hn : Fintype.card ι < n) (z : Chains ι R n) :
    z = 0 := by
  ext v
  apply z.map_linearDependent
  intro hi
  have hb := hi.fintype_card_le_finrank
  simp at hb
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem divide_chain [IsDomain R] (x : R) (hx : x ≠ 0) {n : ℕ} (z : Chains ι R n)
    (hz : ∀ v, x ∣ z v) : ∃ w : Chains ι R n, x • w = z := by
  let m := Algebra.lmul ℂ R x
  have hm : LinearMap.ker m = ⊥ := LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hx)
  refine ⟨m.leftInverse.compAlternatingMap z, ?_⟩
  ext v
  obtain ⟨c, hc⟩ := hz v
  change x * m.leftInverse (z v) = z v
  rw [hc]
  exact congrArg (x * ·) (LinearMap.leftInverse_apply_of_inj hm c)

theorem descend [IsDomain R] (g : ι → R) (D x : R) (hx : x ≠ 0)
    (f : R →ₐ[ℂ] S) (e : S →ₐ[ℂ] R) (he : ∀ y, f (e y) = y)
    (hx0 : f x = 0) (hker : ∀ y, f y = 0 → x ∣ y)
    (hg : D*x ∈ Ideal.span (Set.range g)) {n : ℕ} (z : Chains ι R (n+1))
    (hz : boundary g z = 0)
    (ih : ∀ y : Chains ι S (n+2), boundary (f ∘ g) y = 0 →
      ∃ k w, boundary (f ∘ g) w = (f D)^k • y) :
    ∃ k w, boundary g w = D^k • z := by
  obtain ⟨y,hy⟩ := span_le_multipliers g z hz hg
  change boundary g y = (D*x) • z at hy
  have hcycle : boundary (f ∘ g) (changeCoeff f y) = 0 := by
    rw [← change_boundary, hy, change_smul, map_mul, hx0, mul_zero, zero_smul]
  obtain ⟨k,w,hw⟩ := ih _ hcycle
  let t := D^k • y - boundary g (changeCoeff e w)
  have ht (v) : x ∣ t v := by
    apply hker
    have hc : changeCoeff f (changeCoeff e w) = w := by ext v; exact he _
    have h := DFunLike.congr_fun (change_boundary f g (changeCoeff e w)) v
    rw [hc, hw] at h
    change f (D^k * y v - boundary g (changeCoeff e w) v) = 0
    rw [map_sub, map_mul, map_pow, sub_eq_zero]
    exact h.symm
  obtain ⟨q,hq⟩ := divide_chain x hx t ht
  refine ⟨k+1,q,?_⟩
  have h := congrArg (boundary g) hq
  dsimp only [t] at h
  rw [boundary_smul, boundary_sub, boundary_boundary, sub_zero, boundary_smul, hy,
    smul_smul] at h
  ext v
  apply mul_left_cancel₀ hx
  have hv := DFunLike.congr_fun h v
  change x * boundary g q v = (D^k * (D*x)) * z v at hv
  change x * boundary g q v = x * (D^(k+1) * z v)
  rw [hv, pow_succ]
  ring

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def specialize {n : ℕ} (u : Fin (n+1) → ℂ) : Poly (n+1) →ₐ[ℂ] Poly n :=
  aeval (Fin.cases (C (u 0)) X)

theorem specialize_ker {n : ℕ} (u : Fin (n+1) → ℂ) (p : Poly (n+1))
    (hp : specialize u p = 0) : (X 0 - C (u 0)) ∣ p := by
  let E := MvPolynomial.finSuccEquiv ℂ n
  suffices hh : E (X 0 - C (u 0)) ∣ E p from by simpa using map_dvd E.symm hh
  have he : ((Polynomial.aeval (R := Poly n) (C (u 0) : Poly n)).restrictScalars ℂ).comp E.toAlgHom = specialize u := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [specialize, E, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  have h := DFunLike.congr_fun he p
  rw [hp] at h
  simpa [E, finSuccEquiv_X_zero, finSuccEquiv_apply] using
    (Polynomial.dvd_iff_isRoot.mpr (show (E p).IsRoot (C (u 0)) from h))

omit [Fintype ι] [DecidableEq ι] in
theorem map_into_span (g : ι → R) (f : R →ₐ[ℂ] S) {p : R} (hp : p ∈ Ideal.span (Set.range g)) :
    f p ∈ Ideal.span (Set.range (f ∘ g)) := by
  have hh := Ideal.mem_map_of_mem f.toRingHom hp
  rwa [Ideal.map_span, Set.range_comp] at *

/-- Successive specialization of the variables kills positive Koszul homology after
inverting a minor that clears the shifted coordinates into the equation ideal. -/
theorem clear_cycle (m : ℕ) (g : ι → Poly m) (D : Poly m) (u : Fin m → ℂ)
    (hg : ∀ j, D * (X j - C (u j)) ∈ Ideal.span (Set.range g))
    (n : ℕ) (hn : Fintype.card ι < n+1+m) (z : Chains ι (Poly m) (n+1)) (hz : boundary g z = 0) :
    ∃ k w, boundary g w = D^k • z := by
  induction m generalizing n with
  | zero =>
    rw [chains_eq_zero_of_card_lt (by omega) z]
    exact ⟨0,0,(boundaryMap g _).map_zero.trans (smul_zero _).symm⟩
  | succ m ih =>
    let f := specialize u
    let e : Poly m →ₐ[ℂ] Poly (m+1) := rename Fin.succ
    have fe : f.comp e = AlgHom.id ℂ _ := by ext j; simp [f,e,specialize]
    apply descend g D (X 0 - C (u 0)) (by
      intro hx
      have hh := congrArg (pderiv (0 : Fin (m+1))) hx
      simp at hh) f e
      (fun y => DFunLike.congr_fun fe y) (by simp [f,specialize]) (specialize_ker u) (hg 0) z hz
    intro y hy
    refine ih (f ∘ g) (f D) (u ∘ Fin.succ) (fun j => ?_) (n+1) (by omega) y hy
    simpa [f,specialize] using map_into_span g f (hg j.succ)

open Arxiv260522118Geom

/-- Adjugate of the matrix of difference quotients gives a common multiplier for
all shifted coordinates. Its value at the zero is the nonzero Jacobian minor. -/
theorem coordinate_certificate (g : ι → MvPolynomial ι ℂ) (u : ι → ℂ)
    (hu : ∀ j, eval u (g j) = 0)
    (hj : (Matrix.of fun s t => eval u (pderiv t (g s))).det ≠ 0) :
    ∃ D : MvPolynomial ι ℂ, eval u D ≠ 0 ∧
      ∀ j, D * (X j - C (u j)) ∈ Ideal.span (Set.range g) := by
  choose c hc dc using fun i => exists_difference_quotients u (g i)
  let A := Matrix.of c
  let v : ι → MvPolynomial ι ℂ := fun j => X j - C (u j)
  have he : A *ᵥ v = g := by
    funext j
    simpa [A,v,Matrix.mulVec,dotProduct,hu] using hc j
  refine ⟨A.det, ?_, ?_⟩
  · rw [RingHom.map_det]
    have hm : A.map (eval u) = Matrix.of fun s t => eval u (pderiv t (g s)) := by
      ext s t
      exact dc s t
    change (A.map (eval u)).det ≠ 0
    rwa [hm]
  · have hh := congrArg (Matrix.mulVec A.adjugate) he
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
    intro j
    change (A.det • v) j ∈ _
    rw [hh]
    exact (Ideal.span (Set.range g)).sum_mem fun k _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self k))

theorem clear_cycle_at_point (g : ι → MvPolynomial ι ℂ) (u : ι → ℂ) (D : MvPolynomial ι ℂ)
    (hg : ∀ j, D * (X j - C (u j)) ∈ Ideal.span (Set.range g)) {n : ℕ}
    (z : Chains ι (MvPolynomial ι ℂ) (n+1)) (hz : boundary g z = 0) :
    ∃ k w, boundary g w = D^k • z := by
  let b := Fintype.equivFin ι
  let E := MvPolynomial.renameEquiv ℂ b
  let f := E.toAlgHom
  have hc := clear_cycle (Fintype.card ι) (f ∘ g) (f D) (u ∘ b.symm) (fun j => by
    simpa [f,E] using map_into_span g f (hg (b.symm j))) n (by omega) (changeCoeff f z) (by
      rw [← change_boundary, hz, change_zero])
  obtain ⟨k,w,hw⟩ := hc
  refine ⟨k, changeCoeff E.symm.toAlgHom w, ?_⟩
  have hb : E.symm.toAlgHom ∘ (f ∘ g) = g := by funext j; exact E.symm_apply_apply _
  have hh := congrArg (changeCoeff E.symm.toAlgHom) hw
  rw [change_boundary, hb, change_smul, map_pow] at hh
  have he : changeCoeff E.symm.toAlgHom (changeCoeff f z) = z := by ext1 v; exact E.symm_apply_apply _
  simpa only [he, AlgEquiv.toAlgHom_apply, f, AlgEquiv.symm_apply_apply] using hh

theorem affine_koszul_exact (g : ι → MvPolynomial ι ℂ)
    (hs : ∀ u, (∀ j, eval u (g j) = 0) →
      (Matrix.of fun s t => eval u (pderiv t (g s))).det ≠ 0)
    {n : ℕ} (z : Chains ι (MvPolynomial ι ℂ) (n+1)) (hz : boundary g z = 0) :
    ∃ w, boundary g w = z := by
  suffices hh : (1 : MvPolynomial ι ℂ) ∈ multipliers g z by
    obtain ⟨w,hw⟩ := hh
    exact ⟨w, (show boundary g w = (1 : MvPolynomial ι ℂ) • z from hw).trans (one_smul _ _)⟩
  by_contra hn
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal (multipliers g z) (fun h => hn (h ▸ Submodule.mem_top))
  obtain ⟨u,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have hu (j : ι) : eval u (g j) = 0 :=
    hle (span_le_multipliers g z hz (Ideal.subset_span (Set.mem_range_self j))) u rfl
  obtain ⟨D,hD,hd⟩ := coordinate_certificate g u hu (hs u hu)
  obtain ⟨k,w,hw⟩ := clear_cycle_at_point g u D hd z hz
  have hk : D^k ∈ multipliers g z := ⟨w,hw⟩
  have hv := hle hk u rfl
  rw [map_pow] at hv
  exact pow_ne_zero k hD hv

section Localization

variable [Algebra R S] [IsScalarTower ℂ R S]

omit [DecidableEq ι] in
theorem clear_denominators (M : Submonoid R) [IsLocalization M S] {n : ℕ} (z : Chains ι S n) :
    ∃ (s : M) (y : Chains ι R n),
      changeCoeff (IsScalarTower.toAlgHom ℂ R S) y = algebraMap R S s • z := by
  let V := ⋀[ℂ]^n (ι → ℂ)
  let B := Module.finBasis ℂ V
  let F : V →ₗ[ℂ] S := exteriorPower.alternatingMapLinearEquiv z
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite M (fun j => F (B j))
  choose c hc using hs
  let G := B.constr ℂ c
  let f := IsScalarTower.toAlgHom ℂ R S
  have he : f.toLinearMap.comp G = (algebraMap R S s) • F := by
    apply B.ext
    intro j
    simpa [f,G, Algebra.smul_def] using hc j
  refine ⟨s,G.compAlternatingMap (exteriorPower.ιMulti ℂ n),?_⟩
  ext1 v
  have hv := DFunLike.congr_fun he (exteriorPower.ιMulti ℂ n v)
  simpa [changeCoeff, F, f, Algebra.smul_def] using hv

theorem localized_exact (M : Submonoid R) [IsLocalization M S]
    (hM : M ≤ nonZeroDivisors R) (g : ι → R)
    (hex : ∀ {n : ℕ} (z : Chains ι R (n+1)), boundary g z = 0 →
      ∃ w, boundary g w = z)
    {n : ℕ} (z : Chains ι S (n+1))
    (hz : boundary (algebraMap R S ∘ g) z = 0) :
    ∃ w, boundary (algebraMap R S ∘ g) w = z := by
  let f := IsScalarTower.toAlgHom ℂ R S
  obtain ⟨s,y,hy⟩ := clear_denominators M z
  have hcycle : changeCoeff f (boundary g y) = 0 := by
    rw [change_boundary]
    change boundary (algebraMap R S ∘ g) (changeCoeff (IsScalarTower.toAlgHom ℂ R S) y) = _
    rw [hy, boundary_smul, hz, smul_zero]
  have hy0 : boundary g y = 0 := by
    ext1 v
    apply IsLocalization.injective S hM
    simpa [changeCoeff, f] using DFunLike.congr_fun hcycle v
  obtain ⟨q,hq⟩ := hex y hy0
  obtain ⟨u,hu⟩ := IsLocalization.map_units S s
  refine ⟨(↑u⁻¹ : S) • changeCoeff f q,?_⟩
  rw [boundary_smul]
  change (↑u⁻¹ : S) • boundary (f ∘ g) (changeCoeff f q) = z
  rw [← change_boundary, hq]
  change (↑u⁻¹ : S) • changeCoeff (IsScalarTower.toAlgHom ℂ R S) y = z
  rw [hy, ← hu, smul_smul, Units.inv_mul, one_smul]

end Localization

open OMA.S_arxiv_2605_22118

theorem chart_koszul_exact {d : Fin 3 → ℕ} (T : Tensor d) (i : Fin 3)
    (hs : SimpleCharts T i) (pivot : Index d) {n : ℕ}
    (z : Chains (ChartCoord i pivot) (MvPolynomial (ChartCoord i pivot) ℂ) (n+1))
    (hz : boundary (chartEquations T i pivot) z = 0) :
    ∃ w, boundary (chartEquations T i pivot) w = z :=
  affine_koszul_exact _ (hs pivot) z hz

/-- Simultaneously inverting all the coordinates of an overlap is equivalent to
inverting their product. Koszul cycles on such an overlap have primitives. -/
theorem overlap_koszul_exact {d : Fin 3 → ℕ} (T : Tensor d) (i : Fin 3)
    (hs : SimpleCharts T i) (pivot : Index d) (J : Finset (ChartCoord i pivot))
    (S : Type) [CommRing S] [Algebra ℂ S] [Algebra (MvPolynomial (ChartCoord i pivot) ℂ) S]
    [IsScalarTower ℂ (MvPolynomial (ChartCoord i pivot) ℂ) S]
    [IsLocalization.Away (∏ j ∈ J, (X j : MvPolynomial (ChartCoord i pivot) ℂ)) S]
    {n : ℕ} (z : Chains (ChartCoord i pivot) S (n+1))
    (hz : boundary (algebraMap _ S ∘ chartEquations T i pivot) z = 0) :
    ∃ w, boundary (algebraMap _ S ∘ chartEquations T i pivot) w = z := by
  let f : MvPolynomial (ChartCoord i pivot) ℂ := ∏ j ∈ J, X j
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => X_ne_zero j)
  exact localized_exact (Submonoid.powers f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
    (chartEquations T i pivot) (fun y hy => chart_koszul_exact T i hs pivot y hy) z hz

section Overlap

open Arxiv260522118 Function
variable {d : Fin 3 → ℕ}

noncomputable def contractAt (T : Tensor d) (v : TupleCoord d → R) (k : Fin 3) (t : Fin (d k)) : R :=
  ∑ I : Index d, if I k = t then algebraMap ℂ R (T I) * ∏ l ∈ Finset.univ.erase k, v ⟨l,I l⟩ else 0

theorem aeval_contract {σ : Type} (x : σ → R) (T : Tensor d) (v : TupleCoord d → MvPolynomial σ ℂ)
    (k : Fin 3) (t : Fin (d k)) :
    aeval x (contractPoly T v k t) = contractAt T (fun s => aeval x (v s)) k t := by
  unfold contractAt contractPoly
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro I _
  split_ifs <;> simp

theorem contraction_scale (T : Tensor d) (k : Fin 3) (x y : TupleCoord d → R) (c : Fin 3 → R)
    (h : ∀ l ≠ k, ∀ t, y ⟨l,t⟩ = c l * x ⟨l,t⟩) (t : Fin (d k)) :
    contractAt T y k t = (∏ l ∈ Finset.univ.erase k, c l) * contractAt T x k t := by
  unfold contractAt
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  split_ifs
  · have hh := Finset.prod_congr (s₁ := Finset.univ.erase k) rfl (fun l hl =>
        h l (Finset.mem_erase.mp hl).1 (I l))
    rw [hh, Finset.prod_mul_distrib]
    ring
  · rw [mul_zero]

/-- The extra pivot component evaluates to zero, so the change-of-pivot formula
can be written uniformly for all components of either surviving block. -/
noncomputable def residual (T : Tensor d) (i : Fin 3) (P : Index d)
    (x : ChartCoord i P → R) (k : Fin 3) (t : Fin (d k)) : R :=
  let v (s : TupleCoord d) := aeval x (chartGraph T i P s)
  contractAt T v k t - v ⟨k,t⟩ * contractAt T v k (P k)

theorem residual_component (T : Tensor d) (i : Fin 3) (P : Index d)
    (x : ChartCoord i P → R) (s : ChartCoord i P) :
    residual T i P x s.1.1 s.1.2 = aeval x (chartEquations T i P s) := by
  simp [residual,chartEquations,aeval_contract]

theorem residual_pivot (T : Tensor d) (i : Fin 3) (P : Index d)
    (x : ChartCoord i P → R) {k : Fin 3} (hk : k ≠ i) : residual T i P x k (P k) = 0 := by
  simp [residual,chartGraph,update_of_ne hk,chartVars]

/-- Coordinate transition for the square Koszul systems on two charts, over any
complex coefficient algebra. The scalars normalize each new pivot to one. -/
theorem residual_transition (T : Tensor d) (i : Fin 3) (P Q : Index d)
    (x : ChartCoord i P → R) (y : ChartCoord i Q → R) (c : Fin 3 → R)
    (hnorm : ∀ k ≠ i, ∀ t, aeval y (chartVars i Q ⟨k,t⟩) = c k * aeval x (chartVars i P ⟨k,t⟩))
    {k : Fin 3} (hk : k ≠ i) (t : Fin (d k)) :
    let b := Function.update c i (∏ l ∈ Finset.univ.erase i, c l)
    residual T i Q y k t = (∏ l ∈ Finset.univ.erase k, b l) *
      (residual T i P x k t - c k * aeval x (chartVars i P ⟨k,t⟩) * residual T i P x k (Q k)) := by
  let b := Function.update c i (∏ l ∈ Finset.univ.erase i, c l)
  let v (s : TupleCoord d) := aeval x (chartGraph T i P s)
  let w (s : TupleCoord d) := aeval y (chartGraph T i Q s)
  have he (l : Fin 3) (s : Fin (d l)) : w ⟨l,s⟩ = b l * v ⟨l,s⟩ := by
    by_cases hl : l = i
    · subst l
      simp only [w,v,b,chartGraph,update_self,aeval_contract]
      exact contraction_scale T i _ _ c hnorm s
    · simpa only [w,v,b,chartGraph,update_of_ne hl] using hnorm l hl s
  have hc := contraction_scale T k v w b (fun l _ s => he l s)
  have hQ : c k * v ⟨k,Q k⟩ = 1 := by
    rw [← show w ⟨k,Q k⟩ = c k * v ⟨k,Q k⟩ by simpa [b,hk] using he k (Q k)]
    simp [w,chartGraph,update_of_ne hk,chartVars]
  change contractAt T w k t - w ⟨k,t⟩ * contractAt T w k (Q k) = _
  rw [hc,hc,he]
  have hvar : aeval x (chartVars i P ⟨k,t⟩) = v ⟨k,t⟩ := by simp [v,chartGraph,update_of_ne hk]
  rw [hvar]
  change _ = (∏ l ∈ Finset.univ.erase k, b l) *
    ((contractAt T v k t - v ⟨k,t⟩ * contractAt T v k (P k)) -
    c k * v ⟨k,t⟩ * (contractAt T v k (Q k) - v ⟨k,Q k⟩ * contractAt T v k (P k)))
  rw [show b k = c k by simp [b,hk]]
  linear_combination -(∏ l ∈ Finset.univ.erase k, b l) * v ⟨k,t⟩ * contractAt T v k (P k) * hQ

/-- Chart coordinates on Q, computed in a ring where its two pivots are units. -/
noncomputable def renormalize (i : Fin 3) (P Q : Index d) (x : ChartCoord i P → R) (c : Fin 3 → R)
    (s : ChartCoord i Q) : R := c s.1.1 * aeval x (chartVars i P s.1)

theorem aeval_renormalize (i : Fin 3) (P Q : Index d) (x : ChartCoord i P → R) (c : Fin 3 → R)
    (hc : ∀ k ≠ i, c k * aeval x (chartVars i P ⟨k,Q k⟩) = 1) {k : Fin 3} (hk : k ≠ i)
    (t : Fin (d k)) : aeval (renormalize i P Q x c) (chartVars i Q ⟨k,t⟩) =
      c k * aeval x (chartVars i P ⟨k,t⟩) := by
  by_cases ht : t = Q k
  · subst t
    rw [hc k hk]
    simp [chartVars]
  · simp [chartVars,hk,ht,renormalize]

end Overlap

section Cech

/-- On one Laurent multidegree, a coordinate simplex may carry a coefficient exactly
when its vertices include every coordinate with negative exponent. -/
def Supported (N : Set ι) {k : ℕ} (z : Chains ι ℂ k) : Prop :=
  ∀ v : Fin k → ι, ¬ N ⊆ Set.range v → z (fun t => Pi.single (v t) 1) = 0

noncomputable def augmentation : (ι → ℂ) →ₗ[ℂ] ℂ :=
  ∑ j : ι, LinearMap.proj j

noncomputable def coboundary {k : ℕ} (z : Chains ι ℂ k) : Chains ι ℂ (k+1) :=
  alternatizeUncurryFin (augmentation.smulRight z)

private theorem aug_single (j : ι) : augmentation (Pi.single j 1) = (1 : ℂ) := by
  simp [augmentation, LinearMap.sum_apply, Pi.single_apply]

theorem coboundary_supported (N : Set ι) {k : ℕ} (z : Chains ι ℂ k) (h : Supported N z) :
    Supported N (coboundary z) := by
  intro v hv
  rw [coboundary, alternatizeUncurryFin_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hsub : ¬ N ⊆ Set.range (j.removeNth v) := fun hn => hv (hn.trans (Set.range_comp_subset_range _ _))
  have hz := h (j.removeNth v) hsub
  change _ • (augmentation _ • z (fun t => Pi.single (j.removeNth v t) 1)) = 0
  rw [hz, smul_zero, smul_zero]

omit [Fintype ι] in
theorem insertion_supported (N : Set ι) {j : ι} (hj : j ∉ N) {k : ℕ}
    (z : Chains ι ℂ (k+1)) (h : Supported N z) :
    Supported N (z.curryLeft (Pi.single j 1)) := by
  intro v hv
  have hn : ¬ N ⊆ Set.range (Fin.cons (α := fun _ => ι) j v) := by
    rw [Fin.range_cons]
    intro he
    apply hv
    intro x hx
    rcases he hx with he | he
    · exact False.elim (hj (he ▸ hx))
    · exact he
  have he : (fun t => Pi.single (M := fun _ : ι => ℂ) ((Fin.cons (α := fun _ => ι) j v) t) 1) =
      Fin.cons (α := fun _ => ι → ℂ) (Pi.single j 1) (fun t => Pi.single (v t) 1) := by
    funext t
    exact Fin.cases rfl (fun _ => rfl) t
  exact (congrArg z he).symm.trans (h _ hn)

theorem cech_primitive (N : Set ι) {j : ι} (hj : j ∉ N) {k : ℕ} (z : Chains ι ℂ (k+1))
    (h : Supported N z) (hz : coboundary z = 0) :
    ∃ w : Chains ι ℂ k, Supported N w ∧ coboundary w = z := by
  let e : ι → ℂ := Pi.single j 1
  refine ⟨z.curryLeft e, insertion_supported N hj z h, ?_⟩
  ext1 v
  have he := DFunLike.congr_fun hz (Fin.cons e v)
  simp only [coboundary, alternatizeUncurryFin_apply, LinearMap.smulRight_apply,
    AlternatingMap.smul_apply, AlternatingMap.zero_apply] at he ⊢
  rw [Fin.sum_univ_succ] at he
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.removeNth_zero, Fin.tail_cons, e, aug_single,
    one_smul, Fin.val_zero, pow_zero, remove_cons, Fin.val_succ, pow_succ, mul_neg,
    mul_one, neg_smul, Finset.sum_neg_distrib, add_neg_eq_zero] at he
  exact he.symm

theorem all_negative_below_top {k : ℕ} (hk : k < Fintype.card ι) (z : Chains ι ℂ k)
    (h : Supported Set.univ z) : z = 0 := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ ι)
  intro v
  have hv : ¬ Set.univ ⊆ Set.range v := by
    intro hv
    have hh := Fintype.card_le_of_surjective v (fun j => hv (Set.mem_univ j))
    simp at hh
    omega
  simpa [Pi.basisFun_apply] using h v hv

end Cech

section LaurentCech

/-- A finite Laurent sum of cochains on the punctured coordinate cone, homogeneous
of total degree t. A denominator can occur only on intersections that invert it.
The parameter k counts vertices, so ordinary Čech degree is k−1. -/
def LaurentCochain (t : ℤ) {k : ℕ} (z : (ι → ℤ) →₀ Chains ι ℂ k) : Prop :=
  ∀ a, ((∑ j, a j) ≠ t → z a = 0) ∧ Supported {j | a j < 0} (z a)

omit [Fintype ι] in
private theorem zero_supported (N : Set ι) (k : ℕ) : Supported N (0 : Chains ι ℂ k) :=
  fun _ _ => rfl

omit [DecidableEq ι] in
theorem cech_square {k : ℕ} (z : Chains ι ℂ k) : coboundary (coboundary z) = 0 := by
  let m := (augmentation (ι := ι)).smulRight ((augmentation (ι := ι)).smulRight z)
  have he : ∀ x y, m x y = m y x := by intro x y; simp [m,smul_smul,mul_comm]
  have hh : (augmentation (ι := ι)).smulRight (coboundary z) = alternatizeUncurryFinLM ∘ₗ m := by
    apply LinearMap.ext
    intro x
    simp [coboundary,m]
  exact (congrArg alternatizeUncurryFin hh).trans
    (alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric he)

omit [DecidableEq ι] in
private theorem cech_zero (k : ℕ) : coboundary (0 : Chains ι ℂ k) = 0 := by
  ext1 v
  simp [coboundary,alternatizeUncurryFin_apply]

/-- On the full standard projective cover, every compatible finite Laurent sum has
a finite primitive in intermediate Čech degrees. The same holds in top degree
if the twist excludes monomials with a pole in every variable. -/
theorem laurent_cech_vanishing (t : ℤ) (k : ℕ)
    (hk : k+2 < Fintype.card ι ∨ -(Fintype.card ι : ℤ) < t)
    (z : (ι → ℤ) →₀ Chains ι ℂ (k+2)) (h : LaurentCochain t z)
    (hz : ∀ a, coboundary (z a) = 0) :
    ∃ w : (ι → ℤ) →₀ Chains ι ℂ (k+1), LaurentCochain t w ∧ ∀ a, coboundary (w a) = z a := by
  classical
  have solve (a : ι → ℤ) : ∃ w : Chains ι ℂ (k+1), Supported {j | a j < 0} w ∧
      coboundary w = z a ∧ (z a = 0 → w = 0) := by
    by_cases h0 : z a = 0
    · exact ⟨0, zero_supported _ _, (cech_zero _).trans h0.symm, fun _ => rfl⟩
    · have ha : ∑ j, a j = t := by_contra fun ht => h0 ((h a).1 ht)
      have good : ∃ j, ¬ a j < 0 := by
        by_contra! hbad
        have hn : {j | a j < 0} = Set.univ := Set.eq_univ_of_forall hbad
        rcases hk with hlt | hlt
        · exact h0 (all_negative_below_top hlt _ (hn ▸ (h a).2))
        · have hb := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : ι => (-1 : ℤ))
            (fun j _ => (show a j ≤ -1 by have := hbad j; omega))
          simp [ha] at hb
          omega
      obtain ⟨j,hj⟩ := good
      obtain ⟨w,hs,hw⟩ := cech_primitive {j | a j < 0} hj (z a) (h a).2 (hz a)
      exact ⟨w,hs,hw,fun hf => (h0 hf).elim⟩
  choose v hs hv h0 using solve
  let w := Finsupp.onFinset z.support v (fun a hne => Finsupp.mem_support_iff.mpr (fun he => hne (h0 a he)))
  exact ⟨w,fun a => ⟨fun ht => h0 a ((h a).1 ht),hs a⟩,hv⟩

/-- In Čech degree zero, compatibility on pairs of vertices makes the coefficient
independent of the vertex. A negative exponent forces the coefficient to vanish. -/
theorem laurent_global_coefficients [Nontrivial ι] (t : ℤ)
    (z : (ι → ℤ) →₀ Chains ι ℂ 1) (h : LaurentCochain t z) (hz : ∀ a, coboundary (z a) = 0) :
    ∃ c : (ι → ℤ) →₀ ℂ,
      (∀ a, c a ≠ 0 → (∑ j, a j) = t ∧ ∀ j, 0 ≤ a j) ∧
      ∀ a (v : Fin 1 → ι → ℂ), z a v = c a * augmentation (v 0) := by
  classical
  let base : ι := Classical.arbitrary ι
  let E (j : ι) : ι → ℂ := Pi.single j 1
  let C₀ (a : ι → ℤ) := z a ![E base]
  let c := Finsupp.onFinset z.support C₀ (fun a ha => Finsupp.mem_support_iff.mpr
    (fun h0 => ha (by simp [C₀,h0])))
  have constancy (a : ι → ℤ) (j : ι) : z a ![E j] = c a := by
    have hc := DFunLike.congr_fun (hz a) ![E base,E j]
    change z a ![E j] = z a ![E base]
    simp only [coboundary,alternatizeUncurryFin_apply,
      LinearMap.smulRight_apply,AlternatingMap.smul_apply,AlternatingMap.zero_apply] at hc
    rw [Fin.sum_univ_two] at hc
    have e0 : (0 : Fin 2).removeNth ![E base,E j] = ![E j] := by funext l; fin_cases l; rfl
    have e1 : (1 : Fin 2).removeNth ![E base,E j] = ![E base] := by funext l; fin_cases l; rfl
    rw [e0,e1] at hc
    change (1 : ℤ) • (augmentation (E base) • z a ![E j]) +
      (-1 : ℤ) • (augmentation (E j) • z a ![E base]) = 0 at hc
    simpa only [E,aug_single,one_smul,neg_one_smul,← sub_eq_add_neg,sub_eq_zero] using hc
  refine ⟨c, ?_, ?_⟩
  · intro a ha
    refine ⟨by_contra (fun he => ha (by change z a ![E base] = 0; rw [(h a).1 he]; rfl)), ?_⟩
    intro k
    by_contra! hneg
    obtain ⟨j,hj⟩ := exists_ne k
    have hn : ¬ {i | a i < 0} ⊆ Set.range ![j] := by
      intro hh
      obtain ⟨l,hl⟩ := hh hneg
      fin_cases l
      exact hj hl
    have h0 := (h a).2 ![j] hn
    have he : (fun t => Pi.single (M := fun _ : ι => ℂ) (![j] t) 1) = ![E j] := by
      funext t; fin_cases t; rfl
    exact ha ((constancy a j).symm.trans (he ▸ h0))
  · intro a v
    let L := ofSubsingleton ℂ (ι → ℂ) ℂ (0 : Fin 1) ((c a) • augmentation)
    have he : z a = L := by
      apply AlternatingMap.coe_multilinearMap_injective
      apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ ι)
      intro u
      have hh : (fun t => (Pi.basisFun ℂ ι) (u t)) = ![E (u 0)] := by
        funext t; fin_cases t; simp [E,Pi.basisFun_apply]
      change z a _ = L _
      rw [hh]
      change z a ![E (u 0)] = c a * augmentation (E (u 0))
      rw [constancy,aug_single,mul_one]
    rw [he]
    rfl

end LaurentCech

section Descent

/-- An elementary double-complex chase. Horizontal degree counts Koszul factors
and vertical degree counts Čech differentials. Only one diagonal of vertical
exactness is used. -/
theorem descend_diagonal
    (A : ℕ → ℕ → Type*) [∀ p q, AddCommGroup (A p q)]
    (d : ∀ p q, A (p+1) q →+ A p q) (δ : ∀ p q, A p q →+ A p (q+1))
    (d2 : ∀ p q x, d p q (d (p+1) q x) = 0)
    (δ2 : ∀ p q x, δ p (q+1) (δ p q x) = 0)
    (comm : ∀ p q x, δ p q (d p q x) = d p (q+1) (δ (p+1) q x))
    (rows : ∀ r (x : A (r+1) (r+1)), d r (r+1) x = 0 → ∃ y, d (r+1) (r+1) y = x)
    (diagonal : ∀ r (x : A (r+2) (r+1)), δ (r+2) (r+1) x = 0 → ∃ y, δ (r+2) r y = x)
    (N : ℕ) (bounded : ∀ r, N ≤ r → ∀ x : A (r+1) (r+1), x = 0)
    (r : ℕ) (x : A (r+1) r) (hx : δ r r (d r r x) = 0) :
    ∃ z, d r r z = d r r x ∧ δ (r+1) r z = 0 := by
  by_cases hr : N ≤ r
  · exact ⟨x, rfl, bounded r hr _⟩
  · obtain ⟨v,hv⟩ := rows r (δ (r+1) r x) ((comm r r x).symm.trans hx)
    have hc : δ (r+1) (r+1) (d (r+1) (r+1) v) = 0 := by rw [hv, δ2]
    obtain ⟨v',himage,hclosed⟩ :=
      descend_diagonal A d δ d2 δ2 comm rows diagonal N bounded (r+1) v hc
    obtain ⟨w, hw⟩ := diagonal r v' hclosed
    refine ⟨x - d (r+1) r w, ?_, ?_⟩
    · rw [map_sub, d2, sub_zero]
    · rw [map_sub, comm, hw, himage, hv, sub_self]
termination_by N-r

end Descent

section Euler

theorem mem_span_iff_boundary (g : ι → R) (p : R) :
    p ∈ Ideal.span (Set.range g) ↔
      ∃ z : Chains ι R 1, boundary g z = constOfIsEmpty ℂ (ι → ℂ) (Fin 0) p := by
  constructor
  · intro hp
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    let B := Pi.basisFun ℂ ι
    let z := ofSubsingleton ℂ (ι → ℂ) R (0 : Fin 1) (B.constr ℂ c)
    refine ⟨z,?_⟩
    ext1 v
    rw [boundary_apply]
    have h (j : ι) : z (Fin.cons (Pi.single j 1) v) = c j := by
      change B.constr ℂ c (Pi.single j 1) = c j
      simp [B]
    simp only [h, constOfIsEmpty_apply, Function.const_apply]
    simpa [mul_comm] using hc
  · rintro ⟨z,hz⟩
    have hh := DFunLike.congr_fun hz (fun i => Fin.elim0 i)
    rw [boundary_apply] at hh
    change (∑ j, _) = p at hh
    rw [← hh]
    exact (Ideal.span (Set.range g)).sum_mem fun j _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))

omit [Fintype ι] in
theorem component_X_mul (j : ι) (m : ℕ) (p : MvPolynomial ι ℂ) :
    homogeneousComponent (m+1) (X j * p) = X j * homogeneousComponent m p := by
  ext1 a
  by_cases ha : Finsupp.single j 1 ≤ a
  · obtain ⟨b,rfl⟩ := le_iff_exists_add.mp ha
    simp only [coeff_homogeneousComponent, map_add, Finsupp.degree_single, coeff_X_mul,
      Nat.add_comm 1 b.degree, Nat.add_right_cancel_iff]
  · have hj : j ∉ a.support := by
      simpa [Finsupp.single_le_iff, Finsupp.mem_support_iff, Nat.one_le_iff_ne_zero] using ha
    simp [coeff_homogeneousComponent, coeff_X_mul', hj]

private theorem coordinate_jacobian (u : ι → ℂ) :
    (Matrix.of fun s t : ι => eval u (pderiv t (X s : MvPolynomial ι ℂ))).det ≠ 0 := by
  have he : (Matrix.of fun s t : ι => eval u (pderiv t (X s : MvPolynomial ι ℂ))) = 1 := by
    ext s t
    by_cases h : s = t
    · subst t
      simp
    · simp [h]
  rw [he]
  simp

/-- Every cycle with coefficients homogeneous of positive degree has a primitive
with coefficients homogeneous of one degree less. -/
theorem euler_strand_exact {r m : ℕ} (z : Chains ι (MvPolynomial ι ℂ) (r+1))
    (hz : boundary X z = 0) (hm : ∀ v, (z v).IsHomogeneous (m+1)) :
    ∃ w, (∀ v, (w v).IsHomogeneous m) ∧ boundary X w = z := by
  obtain ⟨w,hw⟩ := affine_koszul_exact X (fun u _ => coordinate_jacobian u) z hz
  refine ⟨(homogeneousComponent m).compAlternatingMap w, fun v =>
    homogeneousComponent_isHomogeneous _ _, ?_⟩
  ext1 v
  have he := congrArg (homogeneousComponent (m+1)) (DFunLike.congr_fun hw v)
  rw [boundary_apply, map_sum, homogeneousComponent_eq_self (hm v)] at he
  simpa only [boundary_apply, LinearMap.compAlternatingMap_apply, component_X_mul] using he

theorem euler_constant_cycle {r : ℕ} (z : Chains ι (MvPolynomial ι ℂ) (r+1))
    (hz : boundary X z = 0) (hm : ∀ v, (z v).IsHomogeneous 0) : z = 0 := by
  obtain ⟨w,hw⟩ := affine_koszul_exact X (fun u _ => coordinate_jacobian u) z hz
  ext1 v
  have he := congrArg (homogeneousComponent 0) (DFunLike.congr_fun hw v)
  rw [boundary_apply, map_sum, homogeneousComponent_eq_self (hm v)] at he
  simpa [coeff_X_mul'] using he.symm

/-- Linear Euler syzygies are given by a constant alternating two-form. -/
theorem linear_euler_syzygies (z : Chains ι (MvPolynomial ι ℂ) 1) (hz : boundary X z = 0)
    (hm : ∀ v, (z v).IsHomogeneous 1) :
    ∃ B : Chains ι ℂ 2, boundary X (changeCoeff (Algebra.ofId ℂ (MvPolynomial ι ℂ)) B) = z := by
  obtain ⟨w,hw,himage⟩ := euler_strand_exact (m := 0) z hz hm
  let B := (aeval (R := ℂ) (fun _ : ι => (0 : ℂ))).toLinearMap.compAlternatingMap w
  refine ⟨B,?_⟩
  suffices hh : changeCoeff (Algebra.ofId ℂ (MvPolynomial ι ℂ)) B = w by rw [hh, himage]
  ext1 v
  have hh := homogeneousComponent_eq_self (hw v)
  rw [homogeneousComponent_zero] at hh
  change C (aeval (fun _ : ι => (0 : ℂ)) (w v)) = w v
  rw [← hh]
  simp

end Euler

section HomogeneousChart

open Arxiv260522118
variable {d : Fin 3 → ℕ}

private abbrev keep (i : Fin 3) (pivot : Index d) (s : TupleCoord d) : Prop :=
  s.1 ≠ i ∧ s.2 ≠ pivot s.1

theorem chart_monomial (i : Fin 3) (pivot : Index d) (a : TupleCoord d →₀ ℕ) (c : ℂ) :
    aeval (chartVars i pivot) (monomial a c) = monomial (a.subtypeDomain (keep i pivot)) c := by
  classical
  rw [aeval_monomial, monomial_eq, Finsupp.prod_pow, Finsupp.prod_pow]
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype (keep i pivot)]
  have he (s : {s : TupleCoord d // ¬ keep i pivot s}) : chartVars i pivot s = 1 := by
    simp [chartVars, s.property]
  simp only [he, one_pow, Finset.prod_const_one, mul_one]
  exact Finset.prod_congr rfl fun s _ => by simp [chartVars,s.property]

private theorem block_weight (k : Fin 3) (a : TupleCoord d →₀ ℕ) :
    Finsupp.weight (fun s : TupleCoord d => if s.1 = k then (1 : ℕ) else 0) a =
        ∑ t : Fin (d k), a ⟨k,t⟩ := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem chart_exponent_injective (i : Fin 3) (pivot : Index d) (degree : Fin 3 → ℕ)
    (hi : degree i = 0) {a b : TupleCoord d →₀ ℕ}
    (ha : ∀ k, (∑ t : Fin (d k), a ⟨k,t⟩) = degree k)
    (hb : ∀ k, (∑ t : Fin (d k), b ⟨k,t⟩) = degree k)
    (he : a.subtypeDomain (keep i pivot) = b.subtypeDomain (keep i pivot)) : a = b := by
  ext ⟨k,t⟩
  by_cases hk : k = i
  · subst k
    have h₁ := Finset.single_le_sum (f := fun t : Fin (d i) => a ⟨i,t⟩)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have h₂ := Finset.single_le_sum (f := fun t : Fin (d i) => b ⟨i,t⟩)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    rw [ha, hi] at h₁
    rw [hb, hi] at h₂
    omega
  · have off (j : Fin (d k)) (hj : j ≠ pivot k) : a ⟨k,j⟩ = b ⟨k,j⟩ :=
      DFunLike.congr_fun he ⟨⟨k,j⟩,hk,hj⟩
    by_cases ht : t = pivot k
    · have hpartial : (∑ j ∈ Finset.univ.erase t, a ⟨k,j⟩) =
          ∑ j ∈ Finset.univ.erase t, b ⟨k,j⟩ := Finset.sum_congr rfl fun j hj =>
        off j (ht ▸ (Finset.mem_erase.mp hj).1)
      have h := (ha k).trans (hb k).symm
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),
        ← Finset.sum_erase_add _ (fun j => b ⟨k,j⟩) (Finset.mem_univ t), hpartial] at h
      omega
    · exact off t ht

/-- Dehomogenization on even one fixed chart is faithful in a fixed multidegree
when the omitted block has degree zero. -/
theorem eq_zero_of_chart (i : Fin 3) (pivot : Index d) (degree : Fin 3 → ℕ) (hi : degree i = 0)
    (p : MvPolynomial (TupleCoord d) ℂ)
    (hp : ∀ k, p.IsWeightedHomogeneous (fun s => if s.1 = k then 1 else 0) (degree k))
    (hz : aeval (chartVars i pivot) p = 0) : p = 0 := by
  classical
  have hd {a : TupleCoord d →₀ ℕ} (ha : a ∈ p.support) (k : Fin 3) :
      (∑ t : Fin (d k), a ⟨k,t⟩) = degree k :=
    (block_weight k a).symm.trans (hp k (mem_support_iff.mp ha))
  apply MvPolynomial.ext
  intro a
  by_cases ha : a ∈ p.support
  · have h := congrArg (coeff (a.subtypeDomain (keep i pivot))) hz
    conv at h => lhs; arg 2; arg 2; rw [p.as_sum]
    rw [map_sum, coeff_sum, Finset.sum_eq_single a] at h
    · rw [chart_monomial] at h
      simpa using h
    · intro b hb hba
      have hn : b.subtypeDomain (keep i pivot) ≠ a.subtypeDomain (keep i pivot) :=
        fun he => hba (chart_exponent_injective i pivot degree hi (hd hb) (hd ha) he)
      rw [chart_monomial]
      simp [coeff_monomial, hn]
    · simp [ha]
  · simpa using notMem_support_iff.mp ha

theorem chart_zeroChain_of_membership (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (p : MvPolynomial (TupleCoord d) ℂ)
    (hp : aeval (chartVars i pivot) p ∈ Ideal.span (Set.range (chartEquations T i pivot))) :
    ∃ z, boundary (chartEquations T i pivot) z = constOfIsEmpty ℂ (ChartCoord i pivot → ℂ) (Fin 0)
      (aeval (chartVars i pivot) p) := (mem_span_iff_boundary _ _).mp hp

theorem mem_of_one_chart_projection (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (p : MvPolynomial (TupleCoord d) ℂ)
    (hp : ∀ k : Fin 3, p.IsWeightedHomogeneous (fun s => if s.1 = k then 1 else 0)
      (if k = i then 0 else 2 : ℕ))
    (f : Module.Dual ℂ (Tensor d)) (hf : f ∈ (criticalSpace T).dualAnnihilator)
    (he : aeval (chartVars i pivot) p = chartProjection T i pivot f) : p ∈ projectedIdeal T i := by
  have hh : p - projectedPullback T i f = 0 := by
    apply eq_zero_of_chart i pivot (fun k => if k = i then 0 else 2) (by simp)
    · intro k
      apply (hp k).sub
      have hw := projectedPullback_weighted T i f (fun j => if j = k then 1 else 0)
      by_cases hk : k = i
      · subst k
        simpa using hw
      · simpa [hk] using hw
    · rw [map_sub]
      exact sub_eq_zero.mpr he
  rw [sub_eq_zero.mp hh]
  exact Ideal.subset_span ⟨f,hf,rfl⟩

private theorem angular_form_annihilates (T : Tensor d) (j : Fin 3) (s t : Fin (d j))
    (hst : s < t) : minorForm T j s t ∈ (criticalSpace T).dualAnnihilator := by
  apply ((criticalSpace T).mem_dualAnnihilator _).mpr
  intro U hU
  have hh := hU j s t hst
  unfold minorForm
  rw [LinearMap.sum_apply]
  convert hh using 1
  apply Finset.sum_congr rfl
  intro I _
  split_ifs <;> rfl

/-- On one chart the image of a global rotation is the usual angular derivative
of the graph contractions. -/
noncomputable def angularOnChart (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (k : OrderedPair d) : MvPolynomial (ChartCoord i pivot) ℂ :=
  let v := chartGraph T i pivot
  let s := k.2.1.1
  let t := k.2.1.2
  contractPoly T v k.1 s * v ⟨k.1,t⟩ - contractPoly T v k.1 t * v ⟨k.1,s⟩

theorem chart_rotation (T : Tensor d) (i : Fin 3) (pivot : Index d) (k : OrderedPair d) :
    chartProjection T i pivot (minorForm T k.1 k.2.1.1 k.2.1.2) = angularOnChart T i pivot k := by
  apply MvPolynomial.funext
  intro u
  change ((aeval u).comp (aeval (chartVars i pivot)))
    (projectedPullback T i (minorForm T k.1 k.2.1.1 k.2.1.2)) = _
  have hc : (aeval u).comp (aeval (chartVars i pivot)) =
      aeval (fun s : TupleCoord d => chartPoint i pivot u s.1 s.2) := by ext; simp [chartPoint]
  rw [hc, eval_projectedPullback]
  have hform (U : Tensor d) : minorForm T k.1 k.2.1.1 k.2.1.2 U =
      ∑ I : Index d, if I k.1 = k.2.1.1 then T I * U (Function.update I k.1 k.2.1.2) -
        T (Function.update I k.1 k.2.1.2) * U I else 0 := by
    rw [minorForm,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro I _
    split_ifs <;> rfl
  rw [hform, critical_equation_decomposable]
  simp [angularOnChart,eval_contractPoly,eval_chartGraph]

theorem mem_of_chart_angular_span (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (p : MvPolynomial (TupleCoord d) ℂ)
    (hp : ∀ k : Fin 3, p.IsWeightedHomogeneous (fun s => if s.1 = k then 1 else 0)
      (if k = i then 0 else 2 : ℕ))
    (hspan : aeval (chartVars i pivot) p ∈ Submodule.span ℂ (Set.range (angularOnChart T i pivot))) :
    p ∈ projectedIdeal T i := by
  classical
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hspan
  let f (k : OrderedPair d) := minorForm T k.1 k.2.1.1 k.2.1.2
  apply mem_of_one_chart_projection T i pivot p hp (∑ k, c k • f k)
  · exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _
      (angular_form_annihilates T k.1 _ _ k.2.2))
  · simpa only [map_sum, map_smul, f, chart_rotation] using hc.symm

private theorem angular_mem (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (j : Fin 3) (s t : Fin (d j)) :
    let v := chartGraph T i pivot
    contractPoly T v j s * v ⟨j,t⟩ - contractPoly T v j t * v ⟨j,s⟩ ∈
      Submodule.span ℂ (Set.range (angularOnChart T i pivot)) := by
  dsimp only
  rcases lt_trichotomy s t with h | rfl | h
  · exact Submodule.subset_span (Set.mem_range_self (⟨j,⟨(s,t),h⟩⟩ : OrderedPair d))
  · simp
  · have hh := Submodule.neg_mem (Submodule.span ℂ (Set.range (angularOnChart T i pivot)))
      (Submodule.subset_span (Set.mem_range_self (f := angularOnChart T i pivot)
        (⟨j,⟨(t,s),h⟩⟩ : OrderedPair d)))
    simpa only [angularOnChart,neg_sub] using hh

abbrev EulerOne (j : Fin 3) (d : Fin 3 → ℕ) :=
  Chains (Fin (d j)) (MvPolynomial (Fin (d j)) ℂ) 1

private noncomputable def singletonVector {σ : Type} [DecidableEq σ] (j : σ) : σ → ℂ :=
  Pi.single j 1

/-- Pair a horizontal, linear Euler one-form with the chart's graph contraction. -/
noncomputable def eulerPair (T : Tensor d) (i j : Fin 3) (pivot : Index d) (z : EulerOne j d) :
    MvPolynomial (ChartCoord i pivot) ℂ :=
  let v := chartGraph T i pivot
  ∑ t, aeval (fun s => v ⟨j,s⟩) (z ![singletonVector t]) * contractPoly T v j t

theorem eulerPair_mem (T : Tensor d) (i j : Fin 3) (pivot : Index d) (z : EulerOne j d)
    (hz : boundary X z = 0) (hl : ∀ v, (z v).IsHomogeneous 1) :
    eulerPair T i j pivot z ∈ Submodule.span ℂ (Set.range (angularOnChart T i pivot)) := by
  classical
  obtain ⟨B,hB⟩ := linear_euler_syzygies z hz hl
  let c (s t : Fin (d j)) := B ![singletonVector s, singletonVector t]
  have skew (s t : Fin (d j)) : c s t = - c t s := by
    have hh := B.map_swap ![singletonVector t,singletonVector s] (by decide : (0 : Fin 2) ≠ 1)
    have he : ![singletonVector t,singletonVector s] ∘ Equiv.swap 0 1 =
        ![singletonVector s,singletonVector t] := by funext l; fin_cases l <;> simp
    rw [he] at hh
    exact hh
  let v := chartGraph T i pivot
  let x (t : Fin (d j)) := v ⟨j,t⟩
  let G := contractPoly T v j
  have hzv (t : Fin (d j)) : aeval x (z ![singletonVector t]) =
      ∑ s, c s t • x s := by
    rw [← hB,boundary_apply,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    change aeval x (X s * C (c s t)) = _
    simp [smul_eq_C_mul, mul_comm]
  let q (s t : Fin (d j)) := c s t • (x s * G t)
  have he : eulerPair T i j pivot z = ∑ s, ∑ t, q s t := by
    change (∑ t, aeval x (z ![singletonVector t]) * G t) = _
    simp_rw [hzv, Finset.sum_mul, smul_mul_assoc]
    exact Finset.sum_comm
  let V := Submodule.span ℂ (Set.range (angularOnChart T i pivot))
  have hd (s t : Fin (d j)) : q s t + q t s ∈ V := by
    have hm := V.smul_mem (c s t) (angular_mem T i pivot j t s)
    change c s t • (x s * G t) + c t s • (x t * G s) ∈ V
    rw [skew t s, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    simpa only [x,G,mul_comm] using hm
  have hsum : (∑ s, ∑ t, (q s t + q t s)) ∈ V :=
    V.sum_mem fun s _ => V.sum_mem fun t _ => hd s t
  simp only [Finset.sum_add_distrib] at hsum
  have ht : (∑ s, ∑ t, q t s) = (∑ s, ∑ t, q s t) := Finset.sum_comm
  rw [ht, ← he, ← two_smul ℂ] at hsum
  have hh := V.smul_mem (2 : ℂ)⁻¹ hsum
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] using hh

/-- The remaining global descent may deliver horizontal linear forms on the two
surviving factors and check their boundary on a single pivot. -/
theorem mem_of_euler_lift (T : Tensor d) (i : Fin 3) (pivot : Index d)
    (p : MvPolynomial (TupleCoord d) ℂ)
    (hp : ∀ k : Fin 3, p.IsWeightedHomogeneous (fun s => if s.1 = k then 1 else 0)
      (if k = i then 0 else 2 : ℕ))
    (z : ∀ j : Fin 3, EulerOne j d)
    (hz : ∀ j ≠ i, boundary X (z j) = 0)
    (hl : ∀ j ≠ i, ∀ v, (z j v).IsHomogeneous 1)
    (he : aeval (chartVars i pivot) p =
      ∑ j ∈ Finset.univ.erase i, eulerPair T i j pivot (z j)) : p ∈ projectedIdeal T i := by
  apply mem_of_chart_angular_span T i pivot p hp
  rw [he]
  exact Submodule.sum_mem _ fun j hj =>
    eulerPair_mem T i j pivot (z j) (hz j (Finset.mem_erase.mp hj).1) (hl j (Finset.mem_erase.mp hj).1)

/-- The outstanding overlap problem, stated in coefficient coordinates. Its inputs
are genuine first Koszul chains on the charts. Its output is needed on just one chart. -/
def EulerDescent (T : Tensor d) (i : Fin 3) : Prop :=
  ∀ (p : MvPolynomial (TupleCoord d) ℂ),
    (∀ k : Fin 3, p.IsWeightedHomogeneous (fun s => if s.1 = k then 1 else 0)
      (if k = i then 0 else 2 : ℕ)) →
    (∀ pivot : Index d, ∃ z, boundary (chartEquations T i pivot) z =
      constOfIsEmpty ℂ (ChartCoord i pivot → ℂ) (Fin 0) (aeval (chartVars i pivot) p)) →
    ∃ (pivot : Index d) (z : ∀ j : Fin 3, EulerOne j d),
      (∀ j ≠ i, boundary X (z j) = 0) ∧ (∀ j ≠ i, ∀ v, (z j v).IsHomogeneous 1) ∧
      aeval (chartVars i pivot) p = ∑ j ∈ Finset.univ.erase i, eulerPair T i j pivot (z j)

theorem chartLifting_of_eulerDescent (T : Tensor d) (i : Fin 3) (hd : EulerDescent T i) :
    ChartLifting T i := by
  intro p hp hmem
  obtain ⟨pivot,z,hz,hl,he⟩ := hd p hp (fun pivot => chart_zeroChain_of_membership T i pivot p (hmem pivot))
  exact mem_of_euler_lift T i pivot p hp z hz hl he

end HomogeneousChart

end Arxiv260522118Lift

/-! ### Module: GeomGlue.lean -/

/-!
The two nonempty lists of coordinates in a rectangle index the standard
affine intersections in the two factors. In logarithmic coordinates every
chart maps to one ambient Laurent ring. The free exterior components of a
chart gain explicit Laurent monomials under this map. Their supports
characterize the chart image and give the same criterion at every pivot.

On a fixed weight, insertion at a positive coordinate contracts the Čech
complex when the corresponding block has exterior slots. In the remaining
case distinct free coordinates force the rectangle degree above the
obstruction degree. The diagonal chase then glues affine Koszul primitives.
The global degree-one coefficients recover the two horizontal Euler forms.
-/

namespace Arxiv260522118Glue

open scoped BigOperators

variable {X Y V : Type*} [AddCommGroup V]

/-- Alternating sum over the lists obtained by deleting one entry. -/
def faces (f : List X → V) : List X → V
  | [] => 0
  | a :: as => f as - faces (fun l => f (a :: l)) as

private theorem faces_add (f g : List X → V) (l : List X) :
    faces (fun a => f a + g a) l = faces f l + faces g l := by
  induction l generalizing f g with
  | nil => simp [faces]
  | cons a l ih => simp only [faces, ih]; abel

private theorem faces_sub (f g : List X → V) (l : List X) :
    faces (fun a => f a - g a) l = faces f l - faces g l := by
  induction l generalizing f g with
  | nil => simp [faces]
  | cons a l ih => simp only [faces, ih]; abel

private theorem faces_smul (c : ℤ) (f : List X → V) (l : List X) :
    faces (fun a => c • f a) l = c • faces f l := by
  induction l generalizing f with
  | nil => simp [faces]
  | cons a l ih => simp [faces, ih, smul_sub]

private theorem faces_zero (l : List X) : faces (fun _ => (0 : V)) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [faces, sub_self, ih]

private theorem faces_congr_length (f g : List X → V) (l : List X)
    (h : ∀ l', l'.length + 1 = l.length → f l' = g l') : faces f l = faces g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [faces, faces, h l rfl]
    congr 1
    exact ih _ _ (fun l' hl => h _ (by simpa using hl))

private theorem faces_square (f : List X → V) (l : List X) :
    faces (faces f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [faces, faces_sub, ih, sub_zero, sub_self]

private theorem faces_commute (f : List X → List Y → V) (xs : List X) (ys : List Y) :
    faces (fun x => faces (f x) ys) xs = faces (fun y => faces (fun x => f x y) xs) ys := by
  induction xs generalizing f with
  | nil => simp [faces, faces_zero]
  | cons a xs ih => simp only [faces, faces_sub, ih]

/-- The two lists specify an intersection of coordinate charts in each factor.
Ordinary Čech degree is the sum of their lengths minus two. -/
def delta (f : List X → List Y → V) (xs : List X) (ys : List Y) : V :=
  faces (fun x => f x ys) xs + (-1 : ℤ)^xs.length • faces (f xs) ys

private theorem faces_sign (f : List X → V) (xs : List X) :
    faces (fun x => (-1 : ℤ)^x.length • f x) xs = -((-1 : ℤ)^xs.length • faces f xs) := by
  cases xs with
  | nil => simp [faces]
  | cons a l =>
    calc
      _ = faces (fun x => (-1 : ℤ)^l.length • f x) (a :: l) :=
        faces_congr_length _ _ _ (by intro l' h; simp at h; rw [h])
      _ = _ := by rw [faces_smul]; simp [pow_succ]

theorem delta_square (f : List X → List Y → V) (xs : List X) (ys : List Y) :
    delta (delta f) xs ys = 0 := by
  change faces (fun x => delta f x ys) xs + (-1 : ℤ)^xs.length • faces (fun y => delta f xs y) ys = 0
  simp only [delta, faces_add, faces_square, faces_smul, faces_sign, smul_zero, zero_add, add_zero]
  rw [faces_commute, neg_add_cancel]

/-- Insertion homotopy in the first projective factor. -/
theorem insert_left (f : List X → List Y → V) (a : X) (xs : List X) (ys : List Y) :
    delta (fun x y => f (a :: x) y) xs ys + delta f (a :: xs) ys = f xs ys := by
  simp only [delta, faces, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul]
  abel

/-- Insertion in the second factor carries the total-complex sign. -/
theorem insert_right (f : List X → List Y → V) (b : Y) (xs : List X) (ys : List Y) :
    delta (fun x y => (-1 : ℤ)^x.length • f x (b :: y)) xs ys +
      (-1 : ℤ)^xs.length • delta f xs (b :: ys) = f xs ys := by
  have hc : (-1 : ℤ)^xs.length * (-1)^xs.length = 1 := by rw [← mul_pow]; simp
  simp only [delta, faces_sign, faces_smul, faces, smul_add, smul_sub, smul_smul, hc, one_smul]
  abel

section Weight

variable {E : Type*} [Fintype E] [DecidableEq E] {p : ℕ}

/-- Conditions on the coefficients of a horizontal exterior form in the logarithmic
basis. A coordinate missing from the intersection contributes no poles. If its
differential occurs, its positive exponent cancels the logarithmic denominator. -/
structure LogForm (a : E → ℤ) (xs : List E) (c : (Fin p → E) → ℂ) : Prop where
  regular : ∀ u, c u ≠ 0 → ∀ j, j ∉ xs → 0 ≤ a j
  differential : ∀ u, c u ≠ 0 → ∀ i, u i ∉ xs → 0 < a (u i)
  distinct : ∀ u, c u ≠ 0 → Function.Injective u
  alternating : ∀ u (s t : Fin p), s ≠ t → c (u ∘ Equiv.swap s t) = -c u
  horizontal : ∀ u (i : Fin p), ∑ j, c (Function.update u i j) = 0

omit [DecidableEq E] in
private theorem logForm_zero (a : E → ℤ) (xs : List E) :
    LogForm (p := p) a xs (fun _ => 0) := by
  constructor <;> simp

omit [DecidableEq E] in
private theorem LogForm.smulInt {a : E → ℤ} {xs : List E} {c : (Fin p → E) → ℂ}
    (h : LogForm a xs c) (k : ℤ) : LogForm a xs (fun u => k • c u) := by
  have hh (u) (hne : k • c u ≠ 0) : c u ≠ 0 := fun he => hne (by simp [he])
  exact ⟨fun u hu => h.regular u (hh u hu), fun u hu => h.differential u (hh u hu),
    fun u hu => h.distinct u (hh u hu), fun u s t hst => by rw [h.alternating u s t hst, smul_neg],
    fun u i => by rw [← Finset.smul_sum, h.horizontal, smul_zero]⟩

private theorem LogForm.drop_positive {a : E → ℤ} {xs : List E} {c : (Fin p → E) → ℂ}
    {e : E} (h : LogForm a (e :: xs) c) (he : 0 < a e) : LogForm a xs c := by
  refine ⟨?_, ?_, h.distinct, h.alternating, h.horizontal⟩
  · intro u hu j hj
    by_cases hje : j = e
    · exact hje ▸ he.le
    · exact h.regular u hu j (by simp [hje, hj])
  · intro u hu i hi
    by_cases hie : u i = e
    · exact hie ▸ he
    · exact h.differential u hu i (by simp [hie, hi])

/-- An independent component of a horizontal p-form needs at least p+1
available logarithmic coordinates. The extra coordinate follows by solving
one Euler relation for that component. -/
private theorem LogForm.card_bound {a : E → ℤ} {xs : List E} {c : (Fin p → E) → ℂ}
    (h : LogForm a xs c) (u : Fin p → E) (hu : c u ≠ 0) (hp : 0 < p) :
    p + 1 ≤ (xs.toFinset ∪ Finset.univ.filter (fun j => 0 < a j)).card := by
  classical
  let S := xs.toFinset ∪ Finset.univ.filter (fun j => 0 < a j)
  let U := Finset.univ.image u
  have memS (v : Fin p → E) (hv : c v ≠ 0) (i : Fin p) : v i ∈ S := by
    by_cases hm : v i ∈ xs
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hm)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.differential v hv i hm⟩)
  have incl : U ⊆ S := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact memS u hu i
  have hcard : U.card = p := by simp [U, Finset.card_image_of_injective _ (h.distinct u hu)]
  suffices U ≠ S by
    exact hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl, this⟩)
  intro hUS
  let i : Fin p := ⟨0,hp⟩
  have hz := h.horizontal u i
  rw [Finset.sum_eq_single (u i)] at hz
  · exact hu (by simpa using hz)
  · intro j _ hj
    by_contra hn
    have hm := memS (Function.update u i j) hn i
    rw [Function.update_self, ← hUS] at hm
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    have hki : k ≠ i := fun he => hj (he ▸ hk.symm)
    have hdup : Function.update u i j k = Function.update u i j i := by
      rw [Function.update_of_ne hki, Function.update_self, hk]
    exact hki (h.distinct _ hn hdup)
  · simp

private theorem LogForm.length_bound {a : E → ℤ} {xs : List E} {c : (Fin p → E) → ℂ}
    (h : LogForm a xs c) (u : Fin p → E) (hu : c u ≠ 0) (hxs : xs ≠ [])
    (ha : ∀ j, a j ≤ 0) : p + 1 ≤ xs.length := by
  by_cases hp : p = 0
  · subst p
    cases xs <;> simp_all
  · have hb := h.card_bound u hu (Nat.pos_of_ne_zero hp)
    have he : Finset.univ.filter (fun j => 0 < a j) = ∅ :=
      Finset.filter_false_of_mem (fun j _ => not_lt.mpr (ha j))
    rw [he, Finset.union_empty] at hb
    exact hb.trans (List.toFinset_card_le _)

/-- At twist at most p, a chart centered at a positive coordinate has zero
weight space for horizontal p-forms. -/
private theorem LogForm.singleton_zero {a : E → ℤ} {e : E} {c : (Fin p → E) → ℂ}
    (h : LogForm a [e] c) (he : 0 < a e) (hp : 0 < p) (ht : ∑ j, a j ≤ (p : ℤ))
    (u : Fin p → E) : c u = 0 := by
  classical
  by_contra hu
  let P := Finset.univ.filter (fun j => 0 < a j)
  have hnon (j : E) : 0 ≤ a j := by
    by_cases hj : j = e
    · exact hj ▸ he.le
    · exact h.regular u hu j (by simp [hj])
  have hb := h.card_bound u hu hp
  have hin : [e].toFinset ⊆ P := by simpa [P] using he
  change p+1 ≤ ([e].toFinset ∪ P).card at hb
  rw [Finset.union_eq_right.mpr hin] at hb
  have hle : (P.card : ℤ) ≤ ∑ j, a j := calc
    _ = ∑ _j ∈ P, (1 : ℤ) := by simp
    _ ≤ ∑ j ∈ P, a j := Finset.sum_le_sum (fun j hj => Finset.mem_filter.mp hj |>.2)
    _ ≤ ∑ j, a j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnon j)
  omega

end Weight

section Rectangle

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {p q : ℕ}

abbrev RectCoeff (X Y : Type*) (p q : ℕ) :=
  List X → List Y → (Fin p → X) → (Fin q → Y) → ℂ

/-- A single Laurent weight in the product Čech complex. Empty lists provide
zero extensions for the uniform face formulas. -/
structure RectForm (a : X → ℤ) (b : Y → ℤ) (n : ℕ) (f : RectCoeff X Y p q) : Prop where
  left : ∀ xs ys v, LogForm a xs (fun u => f xs ys u v)
  right : ∀ xs ys u, LogForm b ys (f xs ys u)
  support : ∀ xs ys u v, f xs ys u v ≠ 0 → xs ≠ [] ∧ ys ≠ [] ∧ xs.length + ys.length = n + 2

def rectDelta (f : RectCoeff X Y p q) : RectCoeff X Y p q :=
  fun xs ys u v => delta (fun x y => f x y u v) xs ys

omit [DecidableEq Y] in
private theorem left_primitive {a : X → ℤ} {b : Y → ℤ} {n : ℕ} {f : RectCoeff X Y p q}
    (h : RectForm a b (n+1) f) (closed : rectDelta f = 0)
    {e : X} (he : 0 < a e) (hp : 0 < p) (ht : ∑ j, a j ≤ (p : ℤ)) :
    ∃ g, RectForm a b n g ∧ rectDelta g = f := by
  let g : RectCoeff X Y p q := fun xs ys => f (e :: xs) ys
  refine ⟨g, ⟨fun xs ys v => (h.left (e :: xs) ys v).drop_positive he,
    fun xs ys u => h.right (e :: xs) ys u, ?_⟩, ?_⟩
  · intro xs ys u v hn
    obtain ⟨_, hy, hd⟩ := h.support (e :: xs) ys u v hn
    refine ⟨?_, hy, by simp only [List.length_cons] at hd; omega⟩
    rintro rfl
    exact hn ((h.left [e] ys v).singleton_zero he hp ht u)
  · funext xs ys u v
    have hc := congrFun (congrFun (congrFun (congrFun closed (e :: xs)) ys) u) v
    change delta (fun x y => f x y u v) (e :: xs) ys = 0 at hc
    simpa only [rectDelta, g, hc, add_zero] using insert_left (fun x y => f x y u v) e xs ys

omit [DecidableEq X] in
private theorem right_primitive {a : X → ℤ} {b : Y → ℤ} {n : ℕ} {f : RectCoeff X Y p q}
    (h : RectForm a b (n+1) f) (closed : rectDelta f = 0)
    {e : Y} (he : 0 < b e) (hq : 0 < q) (ht : ∑ j, b j ≤ (q : ℤ)) :
    ∃ g, RectForm a b n g ∧ rectDelta g = f := by
  let g : RectCoeff X Y p q := fun xs ys u v => (-1 : ℤ)^xs.length • f xs (e :: ys) u v
  refine ⟨g, ⟨fun xs ys v => (h.left xs (e :: ys) v).smulInt _,
    fun xs ys u => ((h.right xs (e :: ys) u).drop_positive he).smulInt _, ?_⟩, ?_⟩
  · intro xs ys u v hn
    have hn' : f xs (e :: ys) u v ≠ 0 := fun hh => hn (by simp [g, hh])
    obtain ⟨hx, _, hd⟩ := h.support xs (e :: ys) u v hn'
    refine ⟨hx, ?_, by simp only [List.length_cons] at hd; omega⟩
    rintro rfl
    exact hn' ((h.right xs [e] u).singleton_zero he hq ht v)
  · funext xs ys u v
    have hc := congrFun (congrFun (congrFun (congrFun closed xs) (e :: ys)) u) v
    change delta (fun x y => f x y u v) xs (e :: ys) = 0 at hc
    simpa only [rectDelta, g, hc, smul_zero, add_zero] using insert_right (fun x y => f x y u v) e xs ys

omit [DecidableEq X] [DecidableEq Y] in
private theorem rectForm_zero (a : X → ℤ) (b : Y → ℤ) (n : ℕ) :
    RectForm a b n (0 : RectCoeff X Y p q) :=
  ⟨fun _ _ _ => logForm_zero _ _, fun _ _ _ => logForm_zero _ _, fun _ _ _ _ hn => (hn rfl).elim⟩

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
private theorem rectDelta_zero : rectDelta (0 : RectCoeff X Y p q) = 0 := by
  funext xs ys u v
  change faces (fun _ => (0 : ℂ)) xs + (-1 : ℤ)^xs.length • faces (fun _ => (0 : ℂ)) ys = 0
  rw [faces_zero, faces_zero, smul_zero, add_zero]

/-- At fixed Laurent weight the twisted exterior summand in Koszul degree
p+q has zero Čech cohomology in degree p+q−1. -/
theorem exterior_diagonal_weight (a : X → ℤ) (b : Y → ℤ) (n : ℕ)
    (hd : p + q = n + 2) (ha : ∑ j, a j = 2 - 2 * (q : ℤ))
    (hb : ∑ j, b j = 2 - 2 * (p : ℤ)) (f : RectCoeff X Y p q)
    (h : RectForm a b (n+1) f) (hc : rectDelta f = 0) :
    ∃ g, RectForm a b n g ∧ rectDelta g = f := by
  by_cases hx : 0 < p ∧ ∃ x, 0 < a x
  · obtain ⟨hp,x,hx⟩ := hx
    exact left_primitive h hc hx hp (by omega)
  by_cases hy : 0 < q ∧ ∃ y, 0 < b y
  · obtain ⟨hq,y,hy⟩ := hy
    exact right_primitive h hc hy hq (by omega)
  suffices f = 0 by exact ⟨0, rectForm_zero _ _ _, rectDelta_zero.trans this.symm⟩
  funext xs ys u v
  change f xs ys u v = 0
  by_contra hn
  obtain ⟨hxs,hys,hd'⟩ := h.support xs ys u v hn
  have lowerX : p+1 ≤ xs.length := by
    by_cases hp : p = 0
    · subst p; cases xs <;> simp_all
    · exact (h.left xs ys v).length_bound u hn hxs (fun j => le_of_not_gt fun hj =>
        hx ⟨Nat.pos_of_ne_zero hp,j,hj⟩)
  have lowerY : q+1 ≤ ys.length := by
    by_cases hq : q = 0
    · subst q; cases ys <;> simp_all
    · exact (h.right xs ys u).length_bound v hn hys (fun j => le_of_not_gt fun hj =>
        hy ⟨Nat.pos_of_ne_zero hq,j,hj⟩)
  omega

end Rectangle

section FiniteWeights

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {p q : ℕ}

abbrev Biweight (X Y : Type*) := (X → ℤ) × (Y → ℤ)

def RectLaurent (s t : ℤ) (n : ℕ) (f : Biweight X Y →₀ RectCoeff X Y p q) : Prop :=
  ∀ w, RectForm w.1 w.2 n (f w) ∧ (f w ≠ 0 → (∑ j, w.1 j) = s ∧ (∑ j, w.2 j) = t)

/-- Finite Laurent sums of product-cover cocycles in the obstruction degree
have finite primitives. Each primitive uses only weights of the input. -/
theorem exterior_diagonal (n : ℕ) (hd : p + q = n + 2)
    (f : Biweight X Y →₀ RectCoeff X Y p q)
    (hf : RectLaurent (2 - 2 * (q : ℤ)) (2 - 2 * (p : ℤ)) (n+1) f)
    (hc : ∀ w, rectDelta (f w) = 0) :
    ∃ g : Biweight X Y →₀ RectCoeff X Y p q,
      RectLaurent (2 - 2 * (q : ℤ)) (2 - 2 * (p : ℤ)) n g ∧
      (∀ w, rectDelta (g w) = f w) ∧ g.support ⊆ f.support := by
  classical
  have solve (w : Biweight X Y) : ∃ g : RectCoeff X Y p q, RectForm w.1 w.2 n g ∧
      rectDelta g = f w ∧ (f w = 0 → g = 0) := by
    by_cases hz : f w = 0
    · exact ⟨0, rectForm_zero _ _ _, rectDelta_zero.trans hz.symm, fun _ => rfl⟩
    obtain ⟨ha,hb⟩ := (hf w).2 hz
    obtain ⟨g,hg,hge⟩ := exterior_diagonal_weight _ _ n hd ha hb _ (hf w).1 (hc w)
    exact ⟨g,hg,hge,fun he => (hz he).elim⟩
  choose v hv he hzero using solve
  let g := Finsupp.onFinset f.support v (fun w h => Finsupp.mem_support_iff.mpr (fun z => h (hzero w z)))
  refine ⟨g, fun w => ⟨hv w, fun h => (hf w).2 (fun z => h (hzero w z))⟩, he, ?_⟩
  intro w hw
  exact Finsupp.mem_support_iff.mpr (fun z => Finsupp.mem_support_iff.mp hw (hzero w z))

end FiniteWeights

section GlobalCoefficients

variable [Fintype X] [Fintype Y] {p q : ℕ}
variable {a : X → ℤ} {b : Y → ℤ} {f : RectCoeff X Y p q}

private theorem RectForm.left_empty {n : ℕ} (h : RectForm a b n f) (ys u v) : f [] ys u v = 0 :=
  by_contra (fun hn => (h.support [] ys u v hn).1 rfl)

private theorem RectForm.right_empty {n : ℕ} (h : RectForm a b n f) (xs u v) : f xs [] u v = 0 :=
  by_contra (fun hn => (h.support xs [] u v hn).2.1 rfl)

/-- A Čech zero-cocycle has a common value on every pair of singleton charts. -/
theorem global_constant (h : RectForm a b 0 f) (hc : rectDelta f = 0)
    (x x' : X) (y y' : Y) (u : Fin p → X) (v : Fin q → Y) :
    f [x] [y] u v = f [x'] [y'] u v := by
  have closed (xs ys) : delta (fun x y => f x y u v) xs ys = 0 :=
    congrFun (congrFun (congrFun (congrFun hc xs) ys) u) v
  have h₁ := closed [x,x'] [y]
  have h₂ := closed [x'] [y,y']
  simp [delta, faces, h.right_empty, h.left_empty] at h₁ h₂
  exact (sub_eq_zero.mp h₁).symm.trans (sub_eq_zero.mp h₂)

/-- Global logarithmic coefficients are polynomials, with a strictly positive
exponent at each differential occurring in a nonzero component. -/
theorem global_regular [Nontrivial X] [Nontrivial Y]
    (h : RectForm a b 0 f) (hc : rectDelta f = 0)
    (x : X) (y : Y) (u : Fin p → X) (v : Fin q → Y) (hn : f [x] [y] u v ≠ 0) :
    (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ (∀ i, 0 < a (u i)) ∧ ∀ j, 0 < b (v j) := by
  have hne (x' y') : f [x'] [y'] u v ≠ 0 := (global_constant h hc x x' y y' u v) ▸ hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x',hx⟩ := exists_ne i
    exact (h.left [x'] [y] v).regular u (hne x' y) i (by simp [Ne.symm hx])
  · intro i
    obtain ⟨y',hy⟩ := exists_ne i
    exact (h.right [x] [y'] u).regular v (hne x y') i (by simp [Ne.symm hy])
  · intro i
    obtain ⟨x',hx⟩ := exists_ne (u i)
    exact (h.left [x'] [y] v).differential u (hne x' y) i (by simp [Ne.symm hx])
  · intro i
    obtain ⟨y',hy⟩ := exists_ne (v i)
    exact (h.right [x] [y'] u).differential v (hne x y') i (by simp [Ne.symm hy])

end GlobalCoefficients

section EulerExtraction

open Arxiv260522118Lift AlternatingMap MvPolynomial
variable {E W : Type} [DecidableEq E] [Fintype E]

/-- Recover ordinary exponents from the Laurent weight of a global section. -/
noncomputable def natExponent (a : E → ℤ) : E →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j).toNat)

omit [DecidableEq E] in
private theorem natExponent_deg {a : E → ℤ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 2) :
    (natExponent a).degree = 2 := by
  rw [Finsupp.degree_eq_sum]
  have hh : ((∑ i, natExponent a i : ℕ) : ℤ) = 2 := by
    push_cast
    simpa [natExponent, Int.toNat_of_nonneg, ha] using hs
  exact_mod_cast hh

/-- Convert scalar logarithmic coefficients into a linear, horizontal Euler
one-form. The ordinary coefficient at j drops a single copy of X j. -/
theorem euler_of_global_weights (s : Finset W) (a : W → E → ℤ) (c : W → E → ℂ)
    (ht : ∀ w ∈ s, ∀ j, c w j ≠ 0 → (∑ i, a w i) = 2 ∧ (∀ i, 0 ≤ a w i) ∧ 0 < a w j)
    (hc : ∀ w ∈ s, ∑ j, c w j = 0) :
    ∃ z : Chains E (MvPolynomial E ℂ) 1, boundary MvPolynomial.X z = 0 ∧
      (∀ v, (z v).IsHomogeneous 1) ∧ ∀ j, z ![Pi.single j 1] =
      ∑ w ∈ s, monomial (natExponent (a w) - Finsupp.single j 1) (c w j) := by
  classical
  let m (w : W) := natExponent (a w)
  let A (w : W) (j : E) := monomial (m w - Finsupp.single j 1) (c w j)
  have ex (w) (hw : w ∈ s) (j) (hn : c w j ≠ 0) :
      Finsupp.single j 1 + (m w - Finsupp.single j 1) = m w ∧ (m w - Finsupp.single j 1).degree = 1 := by
    obtain ⟨hs,ha,hj⟩ := ht w hw j hn
    have le : Finsupp.single j 1 ≤ m w := by
      rw [Finsupp.single_le_iff]
      change 1 ≤ (a w j).toNat
      omega
    have eq := add_tsub_cancel_of_le le
    refine ⟨eq, ?_⟩
    have hd := congrArg Finsupp.degree eq
    rw [map_add, Finsupp.degree_single, show (m w).degree = 2 from natExponent_deg ha hs] at hd
    omega
  have hA (w) (hw : w ∈ s) (j) : (A w j).IsHomogeneous 1 := by
    by_cases hn : c w j = 0
    · simp [A,hn,isHomogeneous_zero]
    · exact isHomogeneous_monomial _ (ex w hw j hn).2
  let H := homogeneousSubmodule E ℂ 1
  let v (j : E) : H := ⟨∑ w ∈ s, A w j, H.sum_mem (fun w hw => hA w hw j)⟩
  let L := H.subtype.comp ((Pi.basisFun ℂ E).constr ℂ v)
  let z := ofSubsingleton ℂ (E → ℂ) (MvPolynomial E ℂ) (0 : Fin 1) L
  have hz (j : E) : L (Pi.single j 1) = ∑ w ∈ s, A w j := by simp [L, v]
  refine ⟨z, ?_, fun t => (((Pi.basisFun ℂ E).constr ℂ v) (t 0)).property, fun j => hz j⟩
  ext1 t
  rw [boundary_apply]
  change (∑ j, MvPolynomial.X j * L (Pi.single j 1)) = 0
  simp_rw [hz, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro w hw
  have hX (j : E) : MvPolynomial.X j * A w j = monomial (m w) (c w j) := by
    by_cases hn : c w j = 0
    · simp [A,hn]
    · simp only [A, MvPolynomial.X, monomial_mul, one_mul, (ex w hw j hn).1]
  simp_rw [hX]
  rw [← map_sum, hc w hw, _root_.map_zero]

end EulerExtraction

section ChartLaurent

open MvPolynomial
variable {E : Type} [Fintype E] [DecidableEq E]

/-- On an affine intersection, precisely the selected coordinates can occur
with negative exponent. -/
def chartWeights (J : Finset E) : AddSubmonoid (E → ℤ) where
  carrier := {u | ∀ j ∉ J, 0 ≤ u j}
  zero_mem' := by simp
  add_mem' hu hv j hj := add_nonneg (hu j hj) (hv j hj)

abbrev ChartLaurent (J : Finset E) := AddMonoidAlgebra ℂ (chartWeights J)

def polyWeight (J : Finset E) : (E →₀ ℕ) →+ chartWeights J where
  toFun m := ⟨fun j => (m j : ℤ), fun _ _ => Nat.cast_nonneg _⟩
  map_zero' := by ext; simp
  map_add' m n := by ext; simp

noncomputable def chartPolyMap (J : Finset E) : MvPolynomial E ℂ →ₐ[ℂ] ChartLaurent J :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (polyWeight J)

omit [Fintype E] [DecidableEq E] in
private theorem chartPoly_single (J : Finset E) (m : E →₀ ℕ) (c : ℂ) :
    chartPolyMap J (monomial m c) = AddMonoidAlgebra.single (polyWeight J m) c := by
  change AddMonoidAlgebra.mapDomain (polyWeight J) (AddMonoidAlgebra.single m c) = _
  rw [AddMonoidAlgebra.mapDomain_single]

noncomputable def denomWeight (J : Finset E) : chartWeights J :=
  ⟨fun j => if j ∈ J then 1 else 0, fun j hj => by simp [hj]⟩

omit [Fintype E] in
private theorem chartPoly_prod (J : Finset E) :
    chartPolyMap J (∏ j ∈ J, (MvPolynomial.X j : MvPolynomial E ℂ)) =
      AddMonoidAlgebra.single (denomWeight J) 1 := by
  classical
  have prod_form (K : Finset E) : (∏ j ∈ K, (MvPolynomial.X j : MvPolynomial E ℂ)) =
      monomial (∑ j ∈ K, Finsupp.single j 1) 1 := by
    induction K using Finset.induction_on with
    | empty => simp
    | insert j K hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
        monomial_mul, one_mul]
  rw [prod_form, chartPoly_single]
  congr 1
  apply Subtype.ext
  funext j
  simp [polyWeight,denomWeight,Finsupp.single_apply,eq_comm]

/-- The Laurent monomial model is the localization used by the affine
Koszul exactness theorem. -/
theorem chartLaurent_isLocalization (J : Finset E) :
    letI := (chartPolyMap J).toRingHom.toAlgebra
    IsLocalization.Away (∏ j ∈ J, (MvPolynomial.X j : MvPolynomial E ℂ)) (ChartLaurent J) := by
  classical
  let φ := chartPolyMap J
  let := φ.toRingHom.toAlgebra
  let D := ∏ j ∈ J, (MvPolynomial.X j : MvPolynomial E ℂ)
  have he : φ D = AddMonoidAlgebra.single (denomWeight J) 1 := chartPoly_prod J
  apply IsLocalization.Away.mk
  · change IsUnit (φ D)
    let inv : chartWeights J := ⟨fun j => -((denomWeight J).1 j), fun j hj => by simp [denomWeight, hj]⟩
    have hi : denomWeight J + inv = 0 := by apply Subtype.ext; funext j; exact add_neg_cancel _
    rw [he, isUnit_iff_exists_inv]
    exact ⟨AddMonoidAlgebra.single inv 1, by rw [AddMonoidAlgebra.single_mul_single, hi, one_mul]; rfl⟩
  · intro l
    change ∃ n r, l * (φ D)^n = φ r
    induction l using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0,0,by simp⟩
    | add f g hf hg =>
      obtain ⟨n,r,hr⟩ := hf
      obtain ⟨m,s,hs⟩ := hg
      refine ⟨n+m, r*D^m + s*D^n, ?_⟩
      simp only [map_add, map_mul, map_pow, ← hr, ← hs, pow_add]
      ring
    | single k c =>
      let n := ∑ j : E, (-(k.1 j)).toNat
      have hk (j : E) : 0 ≤ (k + n • denomWeight J).1 j := by
        change 0 ≤ k.1 j + (n : ℤ) * (if j ∈ J then 1 else 0)
        by_cases hj : j ∈ J
        · simp only [hj, if_true, mul_one]
          have hle : (-(k.1 j)).toNat ≤ n := Finset.single_le_sum (f := fun i => (-(k.1 i)).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        · simpa [hj] using k.2 j hj
      let m := natExponent (k + n • denomWeight J).1
      have hm : polyWeight J m = k + n • denomWeight J := by
        apply Subtype.ext
        funext j
        exact Int.toNat_of_nonneg (hk j)
      refine ⟨n, monomial m c, ?_⟩
      rw [he, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, chartPoly_single, hm]
      simp
  · intro r s h
    have hφ : Function.Injective (polyWeight J) := by
      intro m n hm
      ext j
      have h := congrArg (fun k : chartWeights J => k.1 j) hm
      change (m j : ℤ) = (n j : ℤ) at h
      exact_mod_cast h
    have hrs := AddMonoidAlgebra.mapDomain_injective (R := ℂ) hφ h
    exact ⟨0, congrArg ((D^0) * ·) hrs⟩

end ChartLaurent

section DegreeOne

open Arxiv260522118Lift AlternatingMap MvPolynomial
variable {E F : Type} [Fintype E] [DecidableEq E] [Nontrivial E]
  [Fintype F] [DecidableEq F] [Nontrivial F]

private theorem update_one {G : Type} (x j : G) : Function.update ![x] 0 j = ![j] := by
  funext k
  fin_cases k
  simp

omit [DecidableEq F] in
/-- Recover the Euler form of the first factor from its part of a global
degree-one Koszul chain, including the value of every polynomial component. -/
theorem first_euler (f : Biweight E F →₀ RectCoeff E F 1 0)
    (hf : RectLaurent 2 0 0 f) (closed : ∀ w, rectDelta (f w) = 0) (x : E) (y : F) :
    ∃ z : Chains E (MvPolynomial E ℂ) 1, boundary MvPolynomial.X z = 0 ∧
      (∀ v, (z v).IsHomogeneous 1) ∧ ∀ j, z ![Pi.single j 1] =
      ∑ w ∈ f.support, monomial (natExponent w.1 - Finsupp.single j 1)
        (f w [x] [y] ![j] Fin.elim0) := by
  apply euler_of_global_weights
  · intro w hw j hn
    obtain ⟨hw',_⟩ := (hf w).2 (Finsupp.mem_support_iff.mp hw)
    obtain ⟨ha,_,hd,_⟩ := global_regular (hf w).1 (closed w) x y ![j] Fin.elim0 hn
    exact ⟨hw',ha,hd 0⟩
  · intro w _
    simpa only [update_one] using ((hf w).1.left [x] [y] Fin.elim0).horizontal ![x] 0

omit [DecidableEq E] in
/-- The second factor of a global degree-one chain gives its own horizontal
linear form. -/
theorem second_euler (f : Biweight E F →₀ RectCoeff E F 0 1)
    (hf : RectLaurent 0 2 0 f) (closed : ∀ w, rectDelta (f w) = 0) (x : E) (y : F) :
    ∃ z : Chains F (MvPolynomial F ℂ) 1, boundary MvPolynomial.X z = 0 ∧
      (∀ v, (z v).IsHomogeneous 1) ∧ ∀ j, z ![Pi.single j 1] =
      ∑ w ∈ f.support, monomial (natExponent w.2 - Finsupp.single j 1)
        (f w [x] [y] Fin.elim0 ![j]) := by
  apply euler_of_global_weights
  · intro w hw j hn
    obtain ⟨_,hw'⟩ := (hf w).2 (Finsupp.mem_support_iff.mp hw)
    obtain ⟨_,hb,_,hd⟩ := global_regular (hf w).1 (closed w) x y Fin.elim0 ![j] hn
    exact ⟨hw',hb,hd 0⟩
  · intro w _
    simpa only [update_one] using ((hf w).1.right [x] [y] Fin.elim0).horizontal ![y] 0

end DegreeOne

section OverlapExact

open OMA.S_arxiv_2605_22118 Arxiv260522118Geom Arxiv260522118Lift

/-- On each affine rectangle a cycle with finite Laurent coefficients has a
primitive whose poles occur only on the same inverted coordinates. -/
theorem chartLaurent_exact {d : Fin 3 → ℕ} (T : Tensor d) (i : Fin 3)
    (hs : SimpleCharts T i) (P : Index d) (J : Finset (ChartCoord i P))
    {n : ℕ} (z : Chains (ChartCoord i P) (ChartLaurent J) (n+1))
    (hz : boundary (chartPolyMap J ∘ chartEquations T i P) z = 0) :
    ∃ w, boundary (chartPolyMap J ∘ chartEquations T i P) w = z := by
  let := (chartPolyMap J).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (ChartCoord i P) ℂ) (ChartLaurent J) :=
    IsScalarTower.of_algebraMap_eq fun c => ((chartPolyMap J).commutes c).symm
  have := chartLaurent_isLocalization J
  exact overlap_koszul_exact T i hs P J (ChartLaurent J) z hz

end OverlapExact

section Coordinates

open Arxiv260522118Lift
variable {E R : Type} [DecidableEq E] [Fintype E] [CommRing R] [Algebra ℂ R] {n : ℕ}

noncomputable def interpolate (c : (Fin n → E) → R) :
    MultilinearMap R (fun _ : Fin n => E → R) R :=
  ∑ u, (MultilinearMap.mkPiRing R (Fin n) (c u)).compLinearMap (fun i => LinearMap.proj (u i))

omit [DecidableEq E] [Algebra ℂ R] in
private theorem interpolate_apply (c : (Fin n → E) → R) (v : Fin n → E → R) :
    interpolate c v = ∑ u, (∏ i, v i (u i)) * c u := by
  simp [interpolate, MultilinearMap.mkPiRing_apply]

omit [Algebra ℂ R] in
theorem interpolate_single (c : (Fin n → E) → R) (u : Fin n → E) :
    interpolate c (fun i => Pi.single (u i) 1) = c u := by
  classical
  rw [interpolate_apply, Finset.sum_eq_single u]
  · simp
  · intro j _ hj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi _), zero_mul]
  · simp

omit [DecidableEq E] in
private theorem interpolate_alternating (c : (Fin n → E) → R)
    (hc : ∀ u (i j : Fin n), i ≠ j → c (u ∘ Equiv.swap i j) = -c u)
    (v : Fin n → E → R) (i j : Fin n) (h : v i = v j) (hne : i ≠ j) :
    interpolate c v = 0 := by
  classical
  let s := Equiv.swap i j
  let perm : (Fin n → E) ≃ (Fin n → E) := s.arrowCongr (Equiv.refl E)
  have he (u : Fin n → E) : perm u = u ∘ s := rfl
  have hv (k : Fin n) : v (s k) = v k := by
    by_cases hki : k = i
    · subst k; simpa [s] using h.symm
    by_cases hkj : k = j
    · subst k; simpa [s] using h
    simp [s,Equiv.swap_apply_of_ne_of_ne hki hkj]
  let term (u : Fin n → E) := (∏ i, v i (u i)) * c u
  have neg (u : Fin n → E) : term (perm u) = -term u := by
    have hh := Equiv.prod_comp s (fun k => v k (u k))
    simp only [hv] at hh
    simp only [term, he, Function.comp_apply]
    rw [hh, show c (u ∘ s) = -c u from hc u i j hne, mul_neg]
  have sumneg := perm.sum_comp term
  simp_rw [neg, Finset.sum_neg_distrib] at sumneg
  have two : (2 : ℂ) • (∑ u, term u) = 0 := by
    rw [show (2 : ℂ) = 1+1 by norm_num, add_smul, one_smul, ← neg_eq_iff_add_eq_zero]
    exact sumneg
  change interpolate c v = 0
  rw [interpolate_apply]
  exact (smul_eq_zero.mp two).resolve_left (by norm_num)

/-- A skew array of coefficients on coordinate vectors determines an
alternating form over the overlap ring. -/
noncomputable def interpolateAlt (c : (Fin n → E) → R)
    (hc : ∀ u (i j : Fin n), i ≠ j → c (u ∘ Equiv.swap i j) = -c u) :
    (E → R) [⋀^Fin n]→ₗ[R] R :=
  ⟨interpolate c, fun v i j h hne => interpolate_alternating c hc v i j h hne⟩

noncomputable def basisCoeff (z : Chains E R n) (u : Fin n → E) : R :=
  z (fun i => Pi.single (u i) 1)

omit [Fintype E] in
private theorem basisCoeff_swap (z : Chains E R n) (u : Fin n → E) (i j : Fin n) (hne : i ≠ j) :
    basisCoeff z (u ∘ Equiv.swap i j) = -basisCoeff z u :=
  z.map_swap (fun k => Pi.single (u k) 1) hne

/-- Extend the scalar arguments of the affine Koszul chains from complex
coordinate vectors to vectors over the Laurent coefficient ring. -/
noncomputable def overRing (z : Chains E R n) : (E → R) [⋀^Fin n]→ₗ[R] R :=
  interpolateAlt (basisCoeff z) (basisCoeff_swap z)

theorem overRing_single (z : Chains E R n) (u : Fin n → E) :
    overRing z (fun i => Pi.single (u i) 1) = basisCoeff z u :=
  interpolate_single _ _

end Coordinates

section Frames

open Arxiv260522118Lift AlternatingMap
variable {E D R : Type} [DecidableEq E] [Fintype E] [CommRing R] [Algebra ℂ R] {n : ℕ}

omit [Fintype E] in
private theorem cons_single {K : Type} [Zero K] [One K] (j : E) (u : Fin n → E) :
    (fun i => Pi.single ((Fin.cons j u : Fin (n+1) → E) i) (1 : K)) =
      Fin.cons (α := fun _ => E → K) (Pi.single j 1) (fun i => Pi.single (u i) 1) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem basisCoeff_boundary (g : E → R) (z : Chains E R (n+1)) (u : Fin n → E) :
    basisCoeff (boundary g z) u = ∑ j, g j * basisCoeff z (Fin.cons j u) := by
  simp [basisCoeff,boundary_apply,cons_single]

/-- After extending scalars, the affine Koszul boundary is insertion of the
equation vector. This identifies the chart differential in every degree. -/
theorem overRing_boundary (g : E → R) (z : Chains E R (n+1)) :
    overRing (boundary g z) = (overRing z).curryLeft g := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R E)
  intro u
  change overRing (boundary g z) _ = (overRing z).curryLeft g _
  simp only [Pi.basisFun_apply, overRing_single, basisCoeff_boundary]
  have hg : g = ∑ j, g j • Pi.single j (1 : R) := by
    funext j
    simp [Pi.single_apply, Finset.sum_apply]
  conv_rhs => rw [hg, map_sum]
  let ev : ((E → R) [⋀^Fin n]→ₗ[R] R) →+ R :=
    { toFun := fun z => z (fun i => Pi.single (u i) 1), map_zero' := rfl, map_add' := fun _ _ => rfl }
  change _ = ev (∑ j, _)
  rw [map_sum]
  simp only [map_smul]
  change _ = ∑ j, g j * overRing z (Fin.cons (Pi.single j 1) (fun i => Pi.single (u i) 1))
  apply Finset.sum_congr rfl
  intro j _
  rw [← cons_single, overRing_single]

noncomputable def complexVector : (E → ℂ) →ₗ[ℂ] (E → R) :=
  LinearMap.pi (fun i => (Algebra.linearMap ℂ R).comp (LinearMap.proj i))

noncomputable def overComplex (z : (E → R) [⋀^Fin n]→ₗ[R] R) : Chains E R n :=
  let Z : (E → R) [⋀^Fin n]→ₗ[ℂ] R :=
    ⟨z.toMultilinearMap.restrictScalars ℂ, z.map_eq_zero_of_eq'⟩
  Z.compLinearMap complexVector

omit [Fintype E] in
private theorem overComplex_single (z : (E → R) [⋀^Fin n]→ₗ[R] R) (u : Fin n → E) :
    basisCoeff (overComplex z) u = z (fun i => Pi.single (u i) 1) := by
  change z _ = z _
  congr 1
  funext i j
  change algebraMap ℂ R (Pi.single (M := fun _ : E => ℂ) (u i) 1 j) = Pi.single (M := fun _ : E => R) (u i) 1 j
  by_cases hj : j = u i <;> simp [hj]

theorem overRing_overComplex (z : (E → R) [⋀^Fin n]→ₗ[R] R) : overRing (overComplex z) = z := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R E)
  intro u
  change overRing (overComplex z) _ = z _
  simp [Pi.basisFun_apply,overRing_single,overComplex_single]

theorem overComplex_overRing (z : Chains E R n) : overComplex (overRing z) = z := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ E)
  intro u
  change overComplex (overRing z) _ = z _
  simp only [Pi.basisFun_apply]
  exact (overComplex_single (overRing z) u).trans (overRing_single z u)

/-- From logarithmic vector components to the normalized chart frame. -/
def logFrame (index pivot : E → D) (x : E → R) : (D → R) →ₗ[R] (E → R) where
  toFun v j := x j * (v (index j) - v (pivot j))
  map_add' v w := by ext j; simp; ring
  map_smul' c v := by ext j; simp; ring

/-- On the common torus the log-frame transition commutes with the Koszul
differential in every exterior degree. -/
theorem boundary_logFrame (index pivot : E → D) (x : E → R) (g : E → R) (G : D → R)
    (hg : ∀ j, x j * (G (index j) - G (pivot j)) = g j) (z : Chains E R (n+1)) :
    (overRing (boundary g z)).compLinearMap (logFrame index pivot x) =
    ((overRing z).compLinearMap (logFrame index pivot x)).curryLeft G := by
  rw [overRing_boundary, curryLeft_compLinearMap]
  rw [show (logFrame index pivot x) G = g from funext hg]

end Frames

section TensorFrame

open Arxiv260522118 Arxiv260522118Lift Arxiv260522118Geom OMA.S_arxiv_2605_22118
open MvPolynomial Function AlternatingMap
variable {d : Fin 3 → ℕ} {R : Type} [CommRing R] [Algebra ℂ R]

/-- Normalize the surviving projective coordinates on the common torus. -/
noncomputable def torusChart (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ)
    (s : ChartCoord i P) : R := ↑(t s.1 / t ⟨s.1.1,P s.1.1⟩)

private theorem torusChart_eval (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ)
    {k : Fin 3} (hk : k ≠ i) (j : Fin (d k)) :
    aeval (torusChart i P t) (chartVars i P ⟨k,j⟩) = ↑((t ⟨k,P k⟩)⁻¹) * ↑(t ⟨k,j⟩) := by
  by_cases hj : j = P k
  · subst j; simp [chartVars]
  · simp [chartVars, hk, hj, torusChart, div_eq_mul_inv, mul_comm]

noncomputable def homogeneousGraph (T : Tensor d) (i : Fin 3) (t : TupleCoord d → Rˣ)
    (s : TupleCoord d) : R :=
  if h : s.1 = i then contractAt T (fun j => ↑(t j)) i (h ▸ s.2) else ↑(t s)

noncomputable def logGradient (T : Tensor d) (i : Fin 3) (t : TupleCoord d → Rˣ)
    (s : TupleCoord d) : R :=
  contractAt T (homogeneousGraph T i t) s.1 s.2 * ↑((t s)⁻¹)

noncomputable def graphScale (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ) : Fin 3 → R :=
  let c (k : Fin 3) : R := ↑((t ⟨k,P k⟩)⁻¹)
  Function.update c i (∏ k ∈ Finset.univ.erase i, c k)

private theorem torusGraph_eval (T : Tensor d) (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ)
    (k : Fin 3) (j : Fin (d k)) :
    aeval (torusChart i P t) (chartGraph T i P ⟨k,j⟩) =
      graphScale i P t k * homogeneousGraph T i t ⟨k,j⟩ := by
  by_cases hk : k = i
  · subst k
    simp only [chartGraph, Function.update_self, aeval_contract, graphScale, homogeneousGraph, dite_true]
    apply contraction_scale T i
    exact fun l hl s => torusChart_eval i P t hl s
  · simpa only [chartGraph, graphScale, homogeneousGraph, Function.update_of_ne hk, dif_neg hk]
      using torusChart_eval i P t hk j

noncomputable def tensorLogFrame (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ) :
    (TupleCoord d → R) →ₗ[R] (ChartCoord i P → R) :=
  logFrame Subtype.val (fun s => ⟨s.1.1,P s.1.1⟩)
    (fun s => (∏ k ∈ Finset.univ.erase s.1.1, graphScale i P t k) * ↑(t s.1))

/-- The projective logarithmic gradient inserted into the normalized frame
is exactly the affine list of equations. -/
theorem tensorLogFrame_gradient (T : Tensor d) (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ) :
    tensorLogFrame i P t (logGradient T i t) = aeval (torusChart i P t) ∘ chartEquations T i P := by
  funext s
  have hc := contraction_scale T s.1.1 (homogeneousGraph T i t)
    (fun z => aeval (torusChart i P t) (chartGraph T i P z)) (graphScale i P t)
    (fun k _ j => torusGraph_eval T i P t k j)
  change _ = aeval _ (chartEquations T i P s)
  simp only [chartEquations, map_sub, map_mul, aeval_contract, hc]
  rw [torusGraph_eval]
  have hk := s.2.1
  simp only [homogeneousGraph, dif_neg hk, graphScale, Function.update_of_ne hk]
  have ident (b A B : R) (u v : Rˣ) :
      (b * (u : R)) * (A * (↑u⁻¹ : R) - B * (↑v⁻¹ : R)) =
        b*A - (↑v⁻¹ : R) * (u : R) * (b*B) := by
    calc
      _ = b*A*((u : R) * (↑u⁻¹ : R)) - (↑v⁻¹ : R) * (u : R) * (b*B) := by ring
      _ = _ := by rw [Units.mul_inv, mul_one]
  exact ident _ _ _ _ _

/-- Every exterior degree of the affine chart complex maps to the same global
Koszul differential on the torus. -/
theorem tensor_frame_boundary (T : Tensor d) (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ)
    {n : ℕ} (z : Chains (ChartCoord i P) R (n+1)) :
    (overRing (boundary (aeval (torusChart i P t) ∘ chartEquations T i P) z)).compLinearMap
        (tensorLogFrame i P t) =
      ((overRing z).compLinearMap (tensorLogFrame i P t)).curryLeft (logGradient T i t) := by
  apply boundary_logFrame
  exact congrFun (tensorLogFrame_gradient T i P t)

end TensorFrame

section WeightCoordinates

open OMA.S_arxiv_2605_22118 Arxiv260522118 Arxiv260522118Geom
variable {d : Fin 3 → ℕ}

/-- An exponent of a normalized variable adds one at the coordinate and
subtracts one at its pivot. -/
noncomputable def chartDirection (i : Fin 3) (P : Index d) (s : ChartCoord i P) :
    TupleCoord d → ℤ := Pi.single s.1 1 - Pi.single ⟨s.1.1,P s.1.1⟩ 1

noncomputable def expandWeight (i : Fin 3) (P : Index d) : (ChartCoord i P → ℤ) →+ (TupleCoord d → ℤ) where
  toFun m := ∑ s, m s • chartDirection i P s
  map_zero' := by simp
  map_add' m n := by simp [add_smul, Finset.sum_add_distrib]

private theorem direction_at_free (i : Fin 3) (P : Index d) (s j : ChartCoord i P) :
    chartDirection i P s j.1 = if j = s then 1 else 0 := by
  have hn : j.1 ≠ ⟨s.1.1, P s.1.1⟩ := by
    obtain ⟨⟨k,t⟩,hp,hj⟩ := j
    rintro h
    cases h
    exact hj rfl
  simp [chartDirection, Pi.single_apply, hn, Subtype.ext_iff]

theorem expandWeight_free (i : Fin 3) (P : Index d) (m : ChartCoord i P → ℤ) (s : ChartCoord i P) :
    expandWeight i P m s.1 = m s := by
  simp [expandWeight, Finset.sum_apply, direction_at_free]

noncomputable def blockDegree (k : Fin 3) : (TupleCoord d → ℤ) →+ ℤ where
  toFun w := ∑ j : Fin (d k), w ⟨k,j⟩
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

private theorem blockDegree_single (k l : Fin 3) (v : Fin (d l)) :
    blockDegree k (Pi.single ⟨l,v⟩ 1 : TupleCoord d → ℤ) = if l = k then 1 else 0 := by
  by_cases h : k = l
  · subst l; simp [blockDegree, Pi.single_apply]
  · have hn (j : Fin (d k)) : (⟨k,j⟩ : TupleCoord d) ≠ ⟨l,v⟩ := fun he => h (congrArg Sigma.fst he)
    simp [blockDegree, hn, Ne.symm h]

theorem expandWeight_degree (i : Fin 3) (P : Index d) (m : ChartCoord i P → ℤ) (k : Fin 3) :
    blockDegree k (expandWeight i P m) = 0 := by
  change blockDegree k (∑ s, m s • chartDirection i P s) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [map_zsmul, chartDirection, map_sub]
  obtain ⟨⟨l,v⟩,h⟩ := s
  simp only [blockDegree_single, sub_self, smul_zero]

/-- At fixed block degrees, dehomogenization is injective on weights having
no exponent in the eliminated block. -/
theorem weight_ext_chart (i : Fin 3) (P : Index d) {m w : TupleCoord d → ℤ}
    (hi : ∀ j, m ⟨i,j⟩ = w ⟨i,j⟩) (hd : ∀ k, blockDegree k m = blockDegree k w)
    (hs : ∀ s : ChartCoord i P, m s.1 = w s.1) : m = w := by
  funext ⟨k,j⟩
  by_cases hk : k = i
  · subst k; exact hi j
  by_cases hj : j = P k
  · subst j
    have he := hd k
    change (∑ j, m ⟨k,j⟩) = ∑ j, w ⟨k,j⟩ at he
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (P k)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (P k))] at he
    have hh : (∑ j ∈ Finset.univ.erase (P k), m ⟨k,j⟩) = ∑ j ∈ Finset.univ.erase (P k), w ⟨k,j⟩ := Finset.sum_congr rfl (fun j hj =>
      hs ⟨⟨k,j⟩,hk,(Finset.mem_erase.mp hj).1⟩)
    omega
  · exact hs ⟨⟨k,j⟩,hk,hj⟩

abbrev HomTorus (d : Fin 3 → ℕ) := AddMonoidAlgebra ℂ (TupleCoord d → ℤ)

noncomputable def weightUnit (w : TupleCoord d → ℤ) : (HomTorus d)ˣ where
  val := AddMonoidAlgebra.single w 1
  inv := AddMonoidAlgebra.single (-w) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]; rfl

noncomputable def torusVariables (s : TupleCoord d) : (HomTorus d)ˣ := weightUnit (Pi.single s 1)

noncomputable def chartToTorus (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P)) :
    ChartLaurent J →ₐ[ℂ] HomTorus d :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ ((expandWeight i P).comp (chartWeights J).subtype)

theorem chartToTorus_injective (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P)) :
    Function.Injective (chartToTorus i P J) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro m w h
  apply Subtype.ext
  funext s
  exact ((expandWeight_free i P m.1 s).symm.trans (congrFun h s.1)).trans (expandWeight_free i P w.1 s)

theorem chartPolyMap_torus (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P)) :
    (chartToTorus i P J).comp (chartPolyMap J) = MvPolynomial.aeval (torusChart i P torusVariables) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.X, chartPoly_single]
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.single (expandWeight i P (polyWeight J (Finsupp.single s 1)).1) (1 : ℂ) =
    AddMonoidAlgebra.single (Pi.single s.1 1) 1 * AddMonoidAlgebra.single (-(Pi.single ⟨s.1.1,P s.1.1⟩ 1)) 1
  rw [AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  change (∑ j, ((Finsupp.single s 1 j : ℕ) : ℤ) • chartDirection i P j) = _
  rw [Finset.sum_eq_single s]
  · simp [chartDirection,sub_eq_add_neg]
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · simp

end WeightCoordinates

section ImageComplex

open OMA.S_arxiv_2605_22118 Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift AlternatingMap
variable {d : Fin 3 → ℕ} {R : Type} [CommRing R] [Algebra ℂ R]

noncomputable def tensorFrameUnit (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ)
    (s : ChartCoord i P) : Rˣ :=
  let c (k : Fin 3) := (t ⟨k,P k⟩)⁻¹
  (∏ k ∈ Finset.univ.erase s.1.1, Function.update c i (∏ l ∈ Finset.univ.erase i, c l) k) * t s.1

omit [Algebra ℂ R] in
private theorem coe_tensorFrameUnit (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ) (s : ChartCoord i P) :
    (tensorFrameUnit i P t s : R) = (∏ k ∈ Finset.univ.erase s.1.1, graphScale i P t k) * ↑(t s.1) := by
  simp only [tensorFrameUnit, Units.val_mul, Units.coe_prod, graphScale]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k; simp only [Function.update_self, Units.coe_prod]
  · simp [Function.update_of_ne hk]

omit [Algebra ℂ R] in
theorem tensorLogFrame_surjective (i : Fin 3) (P : Index d) (t : TupleCoord d → Rˣ) :
    Function.Surjective (tensorLogFrame i P t) := by
  intro w
  let v (s : TupleCoord d) : R :=
    if h : s.1 ≠ i ∧ s.2 ≠ P s.1 then (↑(tensorFrameUnit i P t ⟨s,h⟩)⁻¹ : R) * w ⟨s,h⟩ else 0
  refine ⟨v, ?_⟩
  funext s
  change ((∏ k ∈ Finset.univ.erase s.1.1, graphScale i P t k) * (t s.1 : R)) *
    (v s.1 - v ⟨s.1.1,P s.1.1⟩) = w s
  rw [← coe_tensorFrameUnit i P t s]
  simp [v, s.2, ← mul_assoc]

abbrev TorusForm (d : Fin 3 → ℕ) (n : ℕ) :=
  (TupleCoord d → HomTorus d) [⋀^Fin n]→ₗ[HomTorus d] HomTorus d

/-- A common twist for all exterior degrees clears the degree-(2,2)
normalization of the pivot in the target polynomial. -/
noncomputable def chartTwist (i : Fin 3) (P : Index d) : (HomTorus d)ˣ :=
  ∏ k ∈ Finset.univ.erase i, (torusVariables ⟨k,P k⟩)^2

noncomputable def chartImageMap (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P))
    {n : ℕ} (z : Chains (ChartCoord i P) (ChartLaurent J) n) : TorusForm d n :=
  (chartTwist i P : HomTorus d) • (overRing (changeCoeff (chartToTorus i P J) z)).compLinearMap
    (tensorLogFrame i P torusVariables)

theorem chartImageMap_injective (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P)) (n : ℕ) :
    Function.Injective (chartImageMap i P J (n := n)) := by
  intro z w h
  have hh := congrArg (fun F : TorusForm d n => (↑(chartTwist i P)⁻¹ : HomTorus d) • F) h
  simp only [chartImageMap, ← mul_smul, Units.inv_mul, one_smul] at hh
  have he : overRing (changeCoeff (chartToTorus i P J) z) = overRing (changeCoeff (chartToTorus i P J) w) := by
    ext1 v
    choose v' hv using fun j => tensorLogFrame_surjective i P torusVariables (v j)
    have eq := congrArg (fun F : TorusForm d n => F v') hh
    simpa only [AlternatingMap.compLinearMap_apply, Function.comp_def, hv] using eq
  have hc := congrArg overComplex he
  rw [overComplex_overRing, overComplex_overRing] at hc
  ext1 u
  exact chartToTorus_injective i P J (DFunLike.congr_fun hc u)

theorem chartImage_boundary (T : Tensor d) (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P))
    {n : ℕ} (z : Chains (ChartCoord i P) (ChartLaurent J) (n+1)) :
    chartImageMap i P J (boundary (chartPolyMap J ∘ chartEquations T i P) z) =
      (chartImageMap i P J z).curryLeft (logGradient T i torusVariables) := by
  have hg : chartToTorus i P J ∘ (chartPolyMap J ∘ chartEquations T i P) =
      MvPolynomial.aeval (torusChart i P torusVariables) ∘ chartEquations T i P := by
    funext j
    exact DFunLike.congr_fun (chartPolyMap_torus i P J) _
  simp only [chartImageMap,change_boundary,hg,tensor_frame_boundary,curryLeft_smul,LinearMap.smul_apply]

/-- Row exactness in the ambient logarithmic frame. Both the cycle and the
primitive come from the specified affine rectangle. -/
theorem chartImage_exact (T : Tensor d) (i : Fin 3) (hs : SimpleCharts T i) (P : Index d)
    (J : Finset (ChartCoord i P)) {n : ℕ} {z : TorusForm d (n+1)}
    (him : z ∈ Set.range (chartImageMap i P J)) (hz : z.curryLeft (logGradient T i torusVariables) = 0) :
    ∃ w ∈ Set.range (chartImageMap i P J), w.curryLeft (logGradient T i torusVariables) = z := by
  obtain ⟨u,rfl⟩ := him
  rw [← chartImage_boundary] at hz
  have hzero : chartImageMap i P J (0 : Chains (ChartCoord i P) (ChartLaurent J) n) = 0 := by
    ext1 v
    change (↑(chartTwist i P) : HomTorus d) * interpolate (basisCoeff (changeCoeff (chartToTorus i P J) (0 : Chains (ChartCoord i P) (ChartLaurent J) n))) _ = 0
    simp [interpolate_apply,basisCoeff,changeCoeff]
  have hu := chartImageMap_injective i P J n (hz.trans hzero.symm)
  obtain ⟨v,hv⟩ := chartLaurent_exact T i hs P J u hu
  exact ⟨_,⟨v,rfl⟩, (chartImage_boundary T i P J v).symm.trans (congrArg _ hv)⟩

end ImageComplex

section TranslatedWeights

open OMA.S_arxiv_2605_22118 Arxiv260522118 Arxiv260522118Geom
variable {d : Fin 3 → ℕ}

private theorem expandWeight_omitted (i : Fin 3) (P : Index d) (m : ChartCoord i P → ℤ)
    (j : Fin (d i)) : expandWeight i P m ⟨i,j⟩ = 0 := by
  change (∑ s, m s • chartDirection i P s) ⟨i,j⟩ = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro s _
  have hn : (⟨i,j⟩ : TupleCoord d) ≠ s.1 := fun h => s.2.1 (congrArg Sigma.fst h).symm
  have hn' : (⟨i,j⟩ : TupleCoord d) ≠ ⟨s.1.1,P s.1.1⟩ := fun h => s.2.1 (congrArg Sigma.fst h).symm
  simp [chartDirection,hn,hn']

private theorem expandWeight_iff (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P))
    (t w : TupleCoord d → ℤ) :
    (∃ m : chartWeights J, t + expandWeight i P m.1 = w) ↔
      (∀ j, w ⟨i,j⟩ = t ⟨i,j⟩) ∧ (∀ k, blockDegree k w = blockDegree k t) ∧
      ∀ s : ChartCoord i P, s ∉ J → t s.1 ≤ w s.1 := by
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨fun j => by simp [expandWeight_omitted], fun k => by rw [map_add, expandWeight_degree, add_zero],
      fun s hs => by simp only [Pi.add_apply, expandWeight_free, le_add_iff_nonneg_right]; exact m.2 s hs⟩
  · rintro ⟨hi,hd,hs⟩
    let m : chartWeights J := ⟨fun s => w s.1 - t s.1, fun s hj => sub_nonneg.mpr (hs s hj)⟩
    refine ⟨m, weight_ext_chart i P (fun j => ?_) (fun k => ?_) (fun s => ?_)⟩
    · simp [expandWeight_omitted,hi]
    · rw [map_add,expandWeight_degree,add_zero,hd]
    · simp [expandWeight_free,m]

/-- A translated affine Laurent ring consists exactly of the finite sums on
the translated exponent monoid. -/
theorem translated_chart_iff (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P))
    (t : TupleCoord d → ℤ) (f : HomTorus d) :
    (∃ z, (↑(weightUnit t) : HomTorus d) * chartToTorus i P J z = f) ↔
    ∀ w ∈ f.coeff.support, (∀ j, w ⟨i,j⟩ = t ⟨i,j⟩) ∧ (∀ k, blockDegree k w = blockDegree k t) ∧
      ∀ s : ChartCoord i P, s ∉ J → t s.1 ≤ w s.1 := by
  classical
  let mono (w : TupleCoord d → ℤ) (c : ℂ) : HomTorus d := AddMonoidAlgebra.single w c
  have mapSingle (m : chartWeights J) (c : ℂ) : (↑(weightUnit t) : HomTorus d) *
      chartToTorus i P J (AddMonoidAlgebra.single m c) = mono (t + expandWeight i P m.1) c := by
    change AddMonoidAlgebra.single t 1 * AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m c) = _
    rw [AddMonoidAlgebra.mapDomain_single,AddMonoidAlgebra.single_mul_single,one_mul]
    rfl
  constructor
  · rintro ⟨z,rfl⟩
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add z z' hz hz' =>
      rw [map_add,mul_add]
      intro w hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
      · exact hz w h
      · exact hz' w h
    | single m c =>
      rw [mapSingle]
      intro w hw
      have hh := Finsupp.support_single_subset (a := t + expandWeight i P m.1) (b := c) hw
      rw [Finset.mem_singleton] at hh
      subst w
      exact (expandWeight_iff i P J t _).mp ⟨m,rfl⟩
  · intro hf
    have hh (w : {w // w ∈ f.coeff.support}) := (expandWeight_iff i P J t w.1).mpr (hf w w.2)
    choose m hm using hh
    refine ⟨∑ w : {w // w ∈ f.coeff.support}, AddMonoidAlgebra.single (m w) (f.coeff w.1), ?_⟩
    rw [map_sum,Finset.mul_sum]
    simp_rw [mapSingle, hm]
    change (∑ w : {w // w ∈ f.coeff.support}, AddMonoidAlgebra.single w.1 (f.coeff w.1)) = f
    apply AddMonoidAlgebra.coeff_injective
    rw [Finset.univ_eq_attach, Finset.sum_attach f.coeff.support (fun w => AddMonoidAlgebra.single w (f.coeff w))]
    simpa only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,Finsupp.sum] using Finsupp.sum_single f.coeff

end TranslatedWeights

section ImageCriterion

open OMA.S_arxiv_2605_22118 Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift AlternatingMap
variable {d : Fin 3 → ℕ} {n : ℕ}

noncomputable def offPivot (i : Fin 3) (P : Index d) :
    (ChartCoord i P → HomTorus d) →ₗ[HomTorus d] (TupleCoord d → HomTorus d) where
  toFun v s := if h : s.1 ≠ i ∧ s.2 ≠ P s.1 then v ⟨s,h⟩ else 0
  map_add' v w := by
    funext s
    by_cases h : s.1 ≠ i ∧ s.2 ≠ P s.1 <;> simp [h]
  map_smul' c v := by
    funext s
    by_cases h : s.1 ≠ i ∧ s.2 ≠ P s.1 <;> simp [h]

noncomputable def recenter (i : Fin 3) (P : Index d) (v : TupleCoord d → HomTorus d)
    (s : ChartCoord i P) := v s.1 - v ⟨s.1.1,P s.1.1⟩

private theorem offPivot_recenter (i : Fin 3) (P : Index d) (v : TupleCoord d → HomTorus d)
    (s : TupleCoord d) (hs : s.1 ≠ i) :
    offPivot i P (recenter i P v) s = v s - v ⟨s.1,P s.1⟩ := by
  by_cases hj : s.2 = P s.1
  · obtain ⟨k,j⟩ := s
    dsimp at hj
    subst j
    simp [offPivot]
  · simp [offPivot, recenter, hs, hj]

/-- Horizontal forms ignore the eliminated block and are invariant under
adding a constant vector in either projective block. -/
def Horizontal (i : Fin 3) (F : TorusForm d n) : Prop :=
  ∀ (P : Index d) v, F v = F (fun j => offPivot i P (recenter i P (v j)))

theorem chartImage_horizontal (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P))
    (z : Chains (ChartCoord i P) (ChartLaurent J) n) : Horizontal i (chartImageMap i P J z) := by
  intro Q v
  have he (j : Fin n) : tensorLogFrame i P torusVariables (v j) =
      tensorLogFrame i P torusVariables (offPivot i Q (recenter i Q (v j))) := by
    funext s
    simp only [tensorLogFrame, logFrame, LinearMap.coe_mk, AddHom.coe_mk]
    rw [offPivot_recenter i Q (v j) s.1 s.2.1, offPivot_recenter i Q (v j) ⟨s.1.1,P s.1.1⟩ s.2.1]
    ring
  simp only [chartImageMap, AlternatingMap.smul_apply, compLinearMap_apply, ← he]

private theorem offPivot_single (i : Fin 3) (P : Index d) (j : ChartCoord i P) :
    offPivot i P (Pi.single j 1) = Pi.single j.1 1 := by
  funext s
  by_cases h : s = j.1
  · subst s; simp [offPivot,j.2]
  · simp only [offPivot,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_eq_of_ne h]
    split
    · rename_i he
      exact Pi.single_eq_of_ne (show (⟨s,he⟩ : ChartCoord i P) ≠ j from fun hh => h (congrArg Subtype.val hh)) _
    · rfl

theorem horizontal_ext (i : Fin 3) (P : Index d) {F G : TorusForm d n}
    (hF : Horizontal i F) (hG : Horizontal i G)
    (h : ∀ u : Fin n → ChartCoord i P, F (fun j => Pi.single (u j).1 1) =
      G (fun j => Pi.single (u j).1 1)) : F = G := by
  have he : F.compLinearMap (offPivot i P) = G.compLinearMap (offPivot i P) := by
    apply AlternatingMap.coe_multilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun (HomTorus d) (ChartCoord i P))
    intro u
    change F _ = G _
    simpa only [Pi.basisFun_apply, Function.comp_def, offPivot_single] using h u
  ext1 v
  rw [hF P v,hG P v]
  exact DFunLike.congr_fun he (fun j => recenter i P (v j))

noncomputable def componentUnit (i : Fin 3) (P : Index d) (u : Fin n → ChartCoord i P) : (HomTorus d)ˣ :=
  chartTwist i P * ∏ j, tensorFrameUnit i P torusVariables (u j)

private theorem tensorLogFrame_single (i : Fin 3) (P : Index d) (j : ChartCoord i P) :
    tensorLogFrame i P torusVariables (Pi.single j.1 1) =
      (tensorFrameUnit i P torusVariables j : HomTorus d) • Pi.single j 1 := by
  funext s
  have hp : (⟨s.1.1,P s.1.1⟩ : TupleCoord d) ≠ j.1 := by
    obtain ⟨⟨k,t⟩,_,ht⟩ := j
    rintro h
    cases h
    exact ht rfl
  change ((∏ k ∈ Finset.univ.erase s.1.1, _) * _) *
    (Pi.single (M := fun _ : TupleCoord d => HomTorus d) j.1 1 s.1 - Pi.single (M := fun _ : TupleCoord d => HomTorus d) j.1 1 ⟨s.1.1,P s.1.1⟩) = _
  rw [Pi.single_eq_of_ne hp,sub_zero]
  by_cases h : s = j
  · subst s; simp [coe_tensorFrameUnit]
  · simp [Pi.single_eq_of_ne h,Pi.single_eq_of_ne (Subtype.coe_ne_coe.mpr h)]

/-- On a free basis tuple the frame change and the twist multiply by one
Laurent monomial. -/
theorem chartImage_component (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P))
    (z : Chains (ChartCoord i P) (ChartLaurent J) n) (u : Fin n → ChartCoord i P) :
    chartImageMap i P J z (fun j => Pi.single (u j).1 1) =
      (componentUnit i P u : HomTorus d) * chartToTorus i P J (basisCoeff z u) := by
  simp only [chartImageMap, AlternatingMap.smul_apply, compLinearMap_apply,
    tensorLogFrame_single, AlternatingMap.map_smul_univ, overRing_single, componentUnit,
    Units.val_mul, Units.coe_prod, smul_eq_mul, mul_assoc]
  rfl

end ImageCriterion

section ImageRecovery

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118
variable {d : Fin 3 → ℕ} {n : ℕ}

/-- A horizontal torus form comes from an affine rectangle exactly when each
free component lies in the prescribed monomial multiple of the overlap ring. -/
theorem chartImage_iff (i : Fin 3) (P : Index d) (J : Finset (ChartCoord i P)) (F : TorusForm d n) :
    F ∈ Set.range (chartImageMap i P J) ↔ Horizontal i F ∧
      ∀ u : Fin n → ChartCoord i P, ∃ c : ChartLaurent J,
        (↑(componentUnit i P u) : HomTorus d) * chartToTorus i P J c =
          F (fun j => Pi.single (u j).1 1) := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨chartImage_horizontal i P J z, fun u => ⟨_,(chartImage_component i P J z u).symm⟩⟩
  · rintro ⟨hF,h⟩
    choose c hc using h
    have skew (u : Fin n → ChartCoord i P) (j k : Fin n) (hjk : j ≠ k) :
        c (u ∘ Equiv.swap j k) = -c u := by
      apply chartToTorus_injective i P J
      apply (componentUnit i P u).isUnit.mul_left_cancel
      rw [map_neg, mul_neg, hc]
      have he : componentUnit i P (u ∘ Equiv.swap j k) = componentUnit i P u := by
        unfold componentUnit
        congr 1
        exact Equiv.prod_comp (Equiv.swap j k) (fun j => tensorFrameUnit i P torusVariables (u j))
      rw [← he, hc]
      exact F.map_swap (fun j => Pi.single (u j).1 1) hjk
    let z := overComplex (interpolateAlt c skew)
    refine ⟨z, horizontal_ext i P (chartImage_horizontal i P J z) hF ?_⟩
    intro u
    rw [chartImage_component, ← hc]
    congr 2
    exact (overComplex_single _ u).trans (interpolate_single _ _)

end ImageRecovery

section FrameDegrees

open Arxiv260522118 Arxiv260522118Geom OMA.S_arxiv_2605_22118
variable {d : Fin 3 → ℕ} {n : ℕ}

private theorem weightUnit_add (w v : TupleCoord d → ℤ) :
    weightUnit (w+v) = weightUnit w * weightUnit v := by
  apply Units.ext
  change _ = AddMonoidAlgebra.single w 1 * AddMonoidAlgebra.single v 1
  rw [AddMonoidAlgebra.single_mul_single,one_mul]
  rfl

private theorem weightUnit_neg (w : TupleCoord d → ℤ) : weightUnit (-w) = (weightUnit w)⁻¹ := Units.ext rfl

private theorem weightUnit_sum {A : Type} (S : Finset A) (w : A → TupleCoord d → ℤ) :
    weightUnit (∑ j ∈ S, w j) = ∏ j ∈ S, weightUnit (w j) := by
  classical
  induction S using Finset.induction_on with
  | empty => apply Units.ext; simp [weightUnit]; rfl
  | insert j S hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, weightUnit_add, ih]

noncomputable def pivotWeight (P : Index d) (k : Fin 3) : TupleCoord d → ℤ :=
  Pi.single ⟨k,P k⟩ 1

noncomputable def twistWeight (P : Index d) : TupleCoord d → ℤ :=
  2 • pivotWeight P 0 + 2 • pivotWeight P 1

noncomputable def frameWeight (P : Index d) (s : ChartCoord 2 P) : TupleCoord d → ℤ :=
  Pi.single s.1 1 - pivotWeight P 0 - pivotWeight P 1 -
    (if s.1.1 = 0 then pivotWeight P 1 else pivotWeight P 0)

noncomputable def componentWeight (P : Index d) (u : Fin n → ChartCoord 2 P) : TupleCoord d → ℤ :=
  twistWeight P + ∑ j, frameWeight P (u j)

private theorem wTwist (P : Index d) : weightUnit (twistWeight P) = chartTwist 2 P := by
  have he : Finset.univ.erase (2 : Fin 3) = {0,1} := by decide
  simp [twistWeight,chartTwist,he,two_smul,weightUnit_add,torusVariables,pivotWeight,pow_two]

private theorem wFrame (P : Index d) (s : ChartCoord 2 P) :
    weightUnit (frameWeight P s) = tensorFrameUnit 2 P torusVariables s := by
  have e0 : Finset.univ.erase (0 : Fin 3) = {1,2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0,2} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0,1} := by decide
  obtain ⟨⟨k,j⟩,hk,hj⟩ := s
  fin_cases k <;> first | exact (hk rfl).elim | (
    simp [frameWeight, tensorFrameUnit, sub_eq_add_neg, weightUnit_add, weightUnit_neg,
      e0,e1,e2,torusVariables,pivotWeight,Function.update,mul_comm,mul_left_comm,mul_assoc])

theorem weightUnit_component (P : Index d) (u : Fin n → ChartCoord 2 P) :
    weightUnit (componentWeight P u) = componentUnit 2 P u := by
  rw [componentWeight, weightUnit_add, weightUnit_sum, wTwist,componentUnit]
  simp_rw [wFrame]

/-- At every free coordinate the normalization contributes exactly the number
of occurrences of its logarithmic differential. -/
theorem componentWeight_free (P : Index d) (u : Fin n → ChartCoord 2 P) (s : ChartCoord 2 P) :
    componentWeight P u s.1 = ∑ j, if u j = s then (1 : ℤ) else 0 := by
  have hn (k : Fin 3) : s.1 ≠ ⟨k,P k⟩ := by
    obtain ⟨⟨l,v⟩,_,hv⟩ := s
    rintro h
    cases h
    exact hv rfl
  have hp (k) : pivotWeight P k s.1 = 0 := Pi.single_eq_of_ne (hn k) _
  simp only [componentWeight,twistWeight,frameWeight,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,hp,
    smul_zero,zero_add,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all [← Subtype.ext_iff, eq_comm]

end FrameDegrees

section PivotIndependent

open Arxiv260522118 Arxiv260522118Geom OMA.S_arxiv_2605_22118 Arxiv260522118Lift AlternatingMap
variable {d : Fin 3 → ℕ} {n : ℕ}

noncomputable def componentDegree (u : Fin n → TupleCoord d) (k : Fin 3) : ℤ :=
  if k = 2 then 0 else 2 - 2 * ∑ j, if (u j).1 ≠ k then 1 else 0

private theorem componentWeight_degree (P : Index d) (u : Fin n → ChartCoord 2 P) (k : Fin 3) :
    blockDegree k (componentWeight P u) = componentDegree (fun j => (u j).1) k := by
  have hh (j : Fin n) : blockDegree k (frameWeight P (u j)) =
      if k = 2 then 0 else (-2 : ℤ) * (if (u j).1.1 ≠ k then 1 else 0) := by
    obtain ⟨⟨l,v⟩,hl,_⟩ := u j
    fin_cases l <;> first | exact (hl rfl).elim |
      (fin_cases k <;> norm_num [frameWeight, pivotWeight, blockDegree_single, apply_ite, map_sub] <;> decide)
  unfold componentWeight componentDegree
  rw [map_add,map_sum]
  simp_rw [hh]
  have ht : blockDegree k (twistWeight P) = if k = 2 then 0 else 2 := by
    unfold twistWeight pivotWeight
    rw [map_add,map_nsmul,map_nsmul]
    fin_cases k <;> norm_num [blockDegree_single] <;> decide
  rw [ht]
  split_ifs <;> simp only [Finset.sum_const_zero, add_zero, neg_mul, sub_eq_add_neg, Finset.sum_neg_distrib, Finset.mul_sum]

private theorem componentWeight_omitted (P : Index d) (u : Fin n → ChartCoord 2 P) (j : Fin (d 2)) :
    componentWeight P u ⟨2,j⟩ = 0 := by
  have hp (k : Fin 3) (hk : k ≠ 2) : pivotWeight P k ⟨2,j⟩ = 0 :=
    Pi.single_eq_of_ne (fun h => hk (congrArg Sigma.fst h).symm) _
  have hs (l : Fin n) : Pi.single (M := fun _ : TupleCoord d => ℤ) (u l).1 1 ⟨2,j⟩ = 0 :=
    Pi.single_eq_of_ne (fun h => (u l).2.1 (congrArg Sigma.fst h).symm) _
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  simp only [componentWeight,twistWeight,frameWeight,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,h0,h1,hs,
    smul_zero,zero_add,Finset.sum_apply,sub_zero]
  apply Finset.sum_eq_zero
  intro l _
  split_ifs <;> simp [h0,h1]

def WeightAllowed (D : Set (TupleCoord d)) (u : Fin n → TupleCoord d) (w : TupleCoord d → ℤ) : Prop :=
  (∀ j, w ⟨2,j⟩ = 0) ∧ (∀ k, blockDegree k w = componentDegree u k) ∧
  ∀ s, s.1 ≠ 2 → s ∉ D → (∑ j, if u j = s then (1 : ℤ) else 0) ≤ w s

noncomputable def inverted (D : Set (TupleCoord d)) (P : Index d) : Finset (ChartCoord 2 P) :=
  by classical exact Finset.univ.filter (fun s => s.1 ∈ D)

private theorem free_weight_iff (D : Set (TupleCoord d)) (P : Index d)
    (hP : ∀ k ≠ 2, (⟨k,P k⟩ : TupleCoord d) ∈ D) (u : Fin n → ChartCoord 2 P) (w : TupleCoord d → ℤ) :
    WeightAllowed D (fun j => (u j).1) w ↔
      (∀ j, w ⟨2,j⟩ = componentWeight P u ⟨2,j⟩) ∧
      (∀ k, blockDegree k w = blockDegree k (componentWeight P u)) ∧
      ∀ s : ChartCoord 2 P, s ∉ inverted D P → componentWeight P u s.1 ≤ w s.1 := by
  classical
  simp only [WeightAllowed, componentWeight_degree,componentWeight_omitted,componentWeight_free,
    inverted,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hi,hd,hs⟩
    exact ⟨hi,hd,fun s hh => by simpa only [Subtype.ext_iff] using hs s.1 s.2.1 hh⟩
  · rintro ⟨hi,hd,hs⟩
    refine ⟨hi,hd,fun s hsi hsn => ?_⟩
    have hh : s.2 ≠ P s.1 := by
      obtain ⟨k,v⟩ := s
      intro he
      change v = P k at he
      subst v
      exact hsn (hP k hsi)
    simpa only [Subtype.ext_iff] using hs ⟨s,hsi,hh⟩ hsn

theorem chartImage_iff_free_weights (D : Set (TupleCoord d)) (P : Index d)
    (hP : ∀ k ≠ 2, (⟨k,P k⟩ : TupleCoord d) ∈ D) (F : TorusForm d n) :
    F ∈ Set.range (chartImageMap 2 P (inverted D P)) ↔ Horizontal 2 F ∧
      ∀ (u : Fin n → ChartCoord 2 P) w, w ∈ (F (fun j => Pi.single (u j).1 1)).coeff.support →
        WeightAllowed D (fun j => (u j).1) w := by
  rw [chartImage_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  rw [← weightUnit_component,translated_chart_iff]
  exact forall_congr' (fun w => imp_congr_right (fun _ => (free_weight_iff D P hP u w).symm))

end PivotIndependent

section AllComponents

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap
variable {d : Fin 3 → ℕ} {n : ℕ}

noncomputable def sample (F : TorusForm d n) (u : Fin n → TupleCoord d) : HomTorus d :=
  F (fun j => Pi.single (u j) 1)

private def entry (P : Index d) (s : TupleCoord d) (j : ChartCoord 2 P) : ℂ :=
  (if j.1 = s then 1 else 0) - (if (⟨j.1.1,P j.1.1⟩ : TupleCoord d) = s then 1 else 0)

private theorem free_expansion (P : Index d) (F : TorusForm d n) (hF : Horizontal 2 F)
    (u : Fin n → TupleCoord d) :
    sample F u = ∑ v : Fin n → ChartCoord 2 P, (∏ j, entry P (u j) (v j)) • sample F (fun j => (v j).1) := by
  let G := F.compLinearMap (offPivot 2 P)
  let a (j : Fin n) := recenter 2 P (Pi.single (u j) 1)
  have he (j : Fin n) (s : ChartCoord 2 P) : a j s = algebraMap ℂ (HomTorus d) (entry P (u j) s) := by
    by_cases h : s.1 = u j <;> by_cases hp : (⟨s.1.1,P s.1.1⟩ : TupleCoord d) = u j <;>
      simp [a, recenter, entry, h, hp] <;> rfl
  have hv (v : Fin n → ChartCoord 2 P) :
      basisCoeff (overComplex G) v = sample F (fun j => (v j).1) := by
    rw [overComplex_single]
    simp [G,sample,offPivot_single]
  calc
    sample F u = G a := hF P _
    _ = overRing (overComplex G) a := by rw [overRing_overComplex]
    _ = ∑ v : Fin n → ChartCoord 2 P, (∏ j, a j (v j)) * basisCoeff (overComplex G) v :=
      interpolate_apply _ _
    _ = _ := by simp only [he, ← map_prod, hv, Algebra.smul_def]

private theorem sample_witness (P : Index d) (F : TorusForm d n) (hF : Horizontal 2 F)
    (u : Fin n → TupleCoord d) (w : TupleCoord d → ℤ) (hn : w ∈ (sample F u).coeff.support) :
    ∃ v : Fin n → ChartCoord 2 P, w ∈ (sample F (fun j => (v j).1)).coeff.support ∧
      ∀ j, u j = (v j).1 ∨ u j = ⟨(v j).1.1,P (v j).1.1⟩ := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hn
  rw [free_expansion P F hF u,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : w ∈ (sample F (fun j => (v j).1)).coeff.support
  · obtain ⟨j,ha,hb⟩ := h v hv
    have hz : entry P (u j) (v j) = 0 := by simp [entry, ha.symm, hb.symm]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_smul]
    rfl
  · simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hv, smul_zero]

/-- Every basis tuple, including tuples containing a chart pivot, satisfies
the same pole bounds. This makes the description independent of pivot choice. -/
theorem chartImage_iff_weights (D : Set (TupleCoord d)) (P : Index d)
    (hP : ∀ k ≠ 2, (⟨k,P k⟩ : TupleCoord d) ∈ D) (F : TorusForm d n) :
    F ∈ Set.range (chartImageMap 2 P (inverted D P)) ↔ Horizontal 2 F ∧
      ∀ (u : Fin n → TupleCoord d) w, w ∈ (sample F u).coeff.support → WeightAllowed D u w := by
  rw [chartImage_iff_free_weights D P hP F]
  apply and_congr_right
  intro hF
  constructor
  · intro h u w hn
    obtain ⟨v,hv,he⟩ := sample_witness P F hF u w hn
    obtain ⟨hi,hd,hs⟩ := h v w hv
    have hk (j : Fin n) : (u j).1 = (v j).1.1 := by rcases he j with h | h <;> rw [h]
    refine ⟨hi,by simpa only [componentDegree,hk] using hd,?_⟩
    intro s hsi hsn
    apply le_trans _ (hs s hsi hsn)
    apply Finset.sum_le_sum
    intro j _
    rcases he j with h | h
    · simp [h]
    · have hne : (⟨(v j).1.1,P (v j).1.1⟩ : TupleCoord d) ≠ s :=
        fun he => hsn (he ▸ hP _ (v j).2.1)
      simp [h,hne]
      split <;> decide
  · exact fun h u w hw => h _ w hw

end AllComponents

section Cells

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap
variable {d : Fin 3 → ℕ} {n : ℕ}

noncomputable def sections (D : Set (TupleCoord d)) (n : ℕ) : AddSubgroup (TorusForm d n) where
  carrier := {F | Horizontal 2 F ∧ ∀ u w, w ∈ (sample F u).coeff.support → WeightAllowed D u w}
  zero_mem' := ⟨fun _ _ => rfl, by simp [sample]⟩
  add_mem' := by
    rintro F G ⟨hF,hS⟩ ⟨hG,hT⟩
    refine ⟨fun P v => by simp only [AlternatingMap.add_apply,hF P v,hG P v], fun u w h => ?_⟩
    change w ∈ ((sample F u).coeff + (sample G u).coeff).support at h
    exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hS u w) (hT u w)
  neg_mem' := by
    rintro F ⟨hF,hS⟩
    refine ⟨fun P v => by simp only [AlternatingMap.neg_apply,hF P v], fun u w h => hS u w ?_⟩
    simpa [sample] using h

private theorem sections_mono {D D' : Set (TupleCoord d)} (h : D ⊆ D') :
    sections D n ≤ sections D' n := by
  rintro F ⟨hF, hW⟩
  refine ⟨hF, fun u w hw => ?_⟩
  obtain ⟨hi,hd,hs⟩ := hW u w hw
  exact ⟨hi,hd,fun s hsi hsn => hs s hsi (fun he => hsn (h he))⟩

def rectangle (xs : List (Fin (d 0))) (ys : List (Fin (d 1))) : Set (TupleCoord d) :=
  {s | (∃ x ∈ xs, s = ⟨0,x⟩) ∨ ∃ y ∈ ys, s = ⟨1,y⟩}

private theorem rectangle_mono {xs xs' : List (Fin (d 0))} {ys ys' : List (Fin (d 1))}
    (hx : xs ⊆ xs') (hy : ys ⊆ ys') : rectangle xs ys ⊆ rectangle xs' ys' := by
  rintro s (⟨x,h,rfl⟩ | ⟨y,h,rfl⟩)
  · exact Or.inl ⟨x,hx h,rfl⟩
  · exact Or.inr ⟨y,hy h,rfl⟩

private def pickPivot (x : Fin (d 0)) (y : Fin (d 1)) (z : Fin (d 2)) : Index d :=
  Fin.cases x (Fin.cases y (Fin.cases z (fun t => Fin.elim0 t)))

private theorem pickPivot_mem (x : Fin (d 0)) (y : Fin (d 1)) (z : Fin (d 2))
    {xs ys} (hx : x ∈ xs) (hy : y ∈ ys) : ∀ k ≠ 2, (⟨k,pickPivot x y z k⟩ : TupleCoord d) ∈ rectangle xs ys := by
  intro k hk
  fin_cases k
  · exact Or.inl ⟨x,hx,rfl⟩
  · exact Or.inr ⟨y,hy,rfl⟩
  · exact (hk rfl).elim

/-- Every cycle of sections over a nonempty rectangle has a primitive
over that rectangle. -/
theorem sections_exact (T : Tensor d) (hs : SimpleCharts T 2) (z : Fin (d 2))
    {xs ys} (hx : xs ≠ []) (hy : ys ≠ []) (F : TorusForm d (n+1))
    (hF : F ∈ sections (rectangle xs ys) (n+1)) (h : F.curryLeft (logGradient T 2 torusVariables) = 0) :
    ∃ G ∈ sections (rectangle xs ys) (n+2), G.curryLeft (logGradient T 2 torusVariables) = F := by
  cases xs with
  | nil => exact (hx rfl).elim
  | cons x xs =>
    cases ys with
    | nil => exact (hy rfl).elim
    | cons y ys =>
      let P := pickPivot x y z
      let D := rectangle (x::xs) (y::ys)
      have hp := pickPivot_mem x y z (List.mem_cons_self (a := x) (l := xs)) (List.mem_cons_self (a := y) (l := ys))
      obtain ⟨G,hG,hg⟩ := chartImage_exact T 2 hs P (inverted D P)
        ((chartImage_iff_weights D P hp F).mpr hF) h
      exact ⟨G,(chartImage_iff_weights D P hp G).mp hG,hg⟩

private theorem faces_mem {K : AddSubgroup V} (f : List X → V) (xs : List X)
    (h : ∀ l, l ⊆ xs → l.length+1 = xs.length → f l ∈ K) : faces f xs ∈ K := by
  induction xs generalizing f with
  | nil => exact K.zero_mem
  | cons x xs ih =>
    apply K.sub_mem (h xs (List.subset_cons_self _ _) rfl)
    apply ih
    intro l hl hn
    exact h _ (List.cons_subset_cons _ hl) (by simpa using hn)

abbrev RectangleData (d : Fin 3 → ℕ) (n : ℕ) := List (Fin (d 0)) → List (Fin (d 1)) → TorusForm d n

/-- The subgroup in one degree of the Čech–Koszul double complex. -/
noncomputable def cells (d : Fin 3 → ℕ) (n q : ℕ) : AddSubgroup (RectangleData d n) where
  carrier := {f | (∀ xs ys, f xs ys ∈ sections (rectangle xs ys) n) ∧
    ∀ xs ys, f xs ys ≠ 0 → xs ≠ [] ∧ ys ≠ [] ∧ xs.length+ys.length=q+2}
  zero_mem' := ⟨fun _ _ => AddSubgroup.zero_mem _,fun _ _ h => (h rfl).elim⟩
  add_mem' := by
    rintro f g ⟨hf,hs⟩ ⟨hg,ht⟩
    refine ⟨fun xs ys => AddSubgroup.add_mem _ (hf xs ys) (hg xs ys), fun xs ys hn => ?_⟩
    by_cases h : f xs ys = 0
    · exact ht xs ys (fun he => hn (by simp [Pi.add_apply, h, he]))
    · exact hs xs ys h
  neg_mem' := by
    rintro f ⟨hf,hs⟩
    exact ⟨fun xs ys => AddSubgroup.neg_mem _ (hf xs ys), fun xs ys hn => hs xs ys (fun he => hn (by simp [he]))⟩

theorem delta_cells {f : RectangleData d n} {q : ℕ} (hf : f ∈ cells d n q) : delta f ∈ cells d n (q+1) := by
  obtain ⟨hm,hs⟩ := hf
  have emptyL (ys) : f [] ys = 0 := by_contra (fun he => (hs [] ys he).1 rfl)
  have emptyR (xs) : f xs [] = 0 := by_contra (fun he => (hs xs [] he).2.1 rfl)
  refine ⟨?_,?_⟩
  · intro xs ys
    apply AddSubgroup.add_mem
    · exact faces_mem _ _ (fun l hl _ => sections_mono (rectangle_mono hl (fun _ h => h)) (hm l ys))
    · apply AddSubgroup.zsmul_mem
      exact faces_mem _ _ (fun l hl _ => sections_mono (rectangle_mono (fun _ h => h) hl) (hm xs l))
  · intro xs ys hn
    refine ⟨?_,?_,?_⟩
    · rintro rfl
      exact hn (by simp [delta,faces,show f [] = fun _ => 0 from funext emptyL,faces_zero])
    · rintro rfl
      exact hn (by simp [delta,faces,emptyR,faces_zero])
    · by_contra hbad
      apply hn
      unfold delta
      have h₁ := faces_congr_length (fun x => f x ys) (fun _ => 0) xs (fun x hx =>
        by_contra (fun he => hbad (by have := (hs x ys he).2.2; omega)))
      have h₂ := faces_congr_length (f xs) (fun _ => 0) ys (fun y hy =>
        by_contra (fun he => hbad (by have := (hs xs y he).2.2; omega)))
      rw [h₁,h₂,faces_zero,faces_zero,smul_zero,add_zero]

end Cells

section DoubleComplex

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap
variable {d : Fin 3 → ℕ} {r q : ℕ}

private theorem faces_map {W : Type*} [AddCommGroup W] (L : V →+ W) (f : List X → V) (xs : List X) :
    faces (fun x => L (f x)) xs = L (faces f xs) := by
  induction xs generalizing f with
  | nil => simp [faces]
  | cons x xs ih => simp [faces,ih]

private theorem delta_add (f g : List X → List Y → V) :
    delta (f+g) = delta f + delta g := by
  funext xs ys
  change faces (fun x => f x ys + g x ys) xs + _ • faces (fun y => f xs y + g xs y) ys = _
  rw [faces_add,faces_add,smul_add]
  simp only [Pi.add_apply, delta]
  abel

noncomputable def cechDiff (d : Fin 3 → ℕ) (r q : ℕ) : cells d r q →+ cells d r (q+1) where
  toFun f := ⟨delta f.1,delta_cells f.2⟩
  map_zero' := by
    apply Subtype.ext
    funext xs ys
    change faces (fun _ => 0) xs + (-1 : ℤ)^xs.length • faces (fun _ => 0) ys = (0 : TorusForm d r)
    simp [faces_zero]
  map_add' f g := Subtype.ext (delta_add f.1 g.1)

private theorem sections_boundary (T : Tensor d) (z : Fin (d 2)) {xs ys} (hx : xs ≠ []) (hy : ys ≠ [])
    {F : TorusForm d (r+1)} (hf : F ∈ sections (rectangle xs ys) (r+1)) :
    F.curryLeft (logGradient T 2 torusVariables) ∈ sections (rectangle xs ys) r := by
  cases xs with
  | nil => exact (hx rfl).elim
  | cons x xs =>
    cases ys with
    | nil => exact (hy rfl).elim
    | cons y ys =>
      let P := pickPivot x y z
      let D := rectangle (x::xs) (y::ys)
      have hp := pickPivot_mem x y z (List.mem_cons_self (a := x) (l := xs)) (List.mem_cons_self (a := y) (l := ys))
      obtain ⟨v,rfl⟩ := (chartImage_iff_weights D P hp F).mpr hf
      exact (chartImage_iff_weights D P hp _).mp ⟨_,chartImage_boundary T 2 P _ v⟩

noncomputable def koszulDiff (T : Tensor d) (z : Fin (d 2)) (r q : ℕ) : cells d (r+1) q →+ cells d r q where
  toFun f := ⟨fun xs ys => (f.1 xs ys).curryLeft (logGradient T 2 torusVariables), by
    obtain ⟨hm,hs⟩ := f.2
    refine ⟨fun xs ys => ?_,fun xs ys hn => hs xs ys (fun he => hn (by simp [he]))⟩
    by_cases h : f.1 xs ys = 0
    · simpa only [h, curryLeft_zero, LinearMap.zero_apply] using (sections (rectangle xs ys) r).zero_mem
    · exact sections_boundary T z (hs xs ys h).1 (hs xs ys h).2.1 (hm xs ys)⟩
  map_zero' := by apply Subtype.ext; funext xs ys; exact DFunLike.congr_fun curryLeft_zero _
  map_add' f g := by apply Subtype.ext; funext xs ys; exact DFunLike.congr_fun (curryLeft_add _ _) _

theorem rows_exact (T : Tensor d) (h : SimpleCharts T 2) (z : Fin (d 2)) (x : cells d (r+1) q)
    (hx : koszulDiff T z r q x = 0) : ∃ y, koszulDiff T z (r+1) q y = x := by
  obtain ⟨hm,hs⟩ := x.2
  have solve (xs ys) : ∃ G ∈ sections (rectangle xs ys) (r+2),
      G.curryLeft (logGradient T 2 torusVariables) = x.1 xs ys ∧ (x.1 xs ys = 0 → G = 0) := by
    by_cases hz : x.1 xs ys = 0
    · exact ⟨0,AddSubgroup.zero_mem _, by simp [hz],fun _ => rfl⟩
    have hc : (x.1 xs ys).curryLeft (logGradient T 2 torusVariables) = 0 :=
      congrFun (congrFun (congrArg Subtype.val hx) xs) ys
    obtain ⟨G,hG,he⟩ := sections_exact T h z (hs xs ys hz).1 (hs xs ys hz).2.1 _ (hm xs ys) hc
    exact ⟨G,hG,he,fun he => (hz he).elim⟩
  choose v hv he hz using solve
  exact ⟨⟨v, hv, fun xs ys hn => hs xs ys (fun h => hn (hz xs ys h))⟩,Subtype.ext (funext fun xs => funext (he xs))⟩

/-- The diagonal Čech primitive suffices to glue any compatible boundary
of affine first chains. All row exactness comes from chart simplicity. -/
theorem glue_of_diagonal (T : Tensor d) (h : SimpleCharts T 2) (z : Fin (d 2))
    (diag : ∀ r (x : cells d (r+2) (r+1)), cechDiff d _ _ x = 0 → ∃ y, cechDiff d (r+2) r y = x)
    (x : cells d 1 0) (hx : cechDiff d 0 0 (koszulDiff T z 0 0 x) = 0) :
    ∃ y, koszulDiff T z 0 0 y = koszulDiff T z 0 0 x ∧ cechDiff d 1 0 y = 0 := by
  apply descend_diagonal (fun p q => cells d p q) (koszulDiff T z) (cechDiff d)
      _ _ _ (fun _ x => rows_exact T h z x) diag (Fintype.card (TupleCoord d)) _ 0 x hx
  · intro p q x
    apply Subtype.ext
    funext xs ys
    exact curryLeft_same _ _
  · intro p q x
    apply Subtype.ext
    funext xs ys
    exact delta_square x.1 xs ys
  · intro p q x
    apply Subtype.ext
    funext xs ys
    let L : TorusForm d (p+1) →+ TorusForm d p :=
      { toFun := fun f => f.curryLeft (logGradient T 2 torusVariables)
        map_zero' := by simp
        map_add' := fun a b => by simp [curryLeft_add] }
    change faces (fun a => L (x.1 a ys)) xs + _ • faces (fun b => L (x.1 xs b)) ys = L (_ + _)
    rw [faces_map,faces_map,map_add,map_zsmul]
  · intro p hp x
    apply Subtype.ext
    funext xs ys
    let hf := x.1 xs ys
    suffices overComplex hf = 0 by
      have hh := congrArg overRing this
      rw [overRing_overComplex] at hh
      change hf = 0
      rw [hh]
      ext1 v
      change interpolate (basisCoeff (0 : Chains (TupleCoord d) (HomTorus d) (p+1))) v = 0
      simp [interpolate_apply,basisCoeff]
    exact chains_eq_zero_of_card_lt (by omega) _

end DoubleComplex

section WeightProjection

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap
variable {d : Fin 3 → ℕ} {n : ℕ}

noncomputable def termProj (w : TupleCoord d → ℤ) : HomTorus d →ₗ[ℂ] HomTorus d where
  toFun f := AddMonoidAlgebra.single w (f.coeff w)
  map_add' _ _ := by simp
  map_smul' c f := by simp [AddMonoidAlgebra.smul_single]

noncomputable def weightPart (w : TupleCoord d → ℤ) (F : TorusForm d n) : TorusForm d n :=
  overRing ((termProj w).compAlternatingMap (overComplex F))

private theorem sample_part (w : TupleCoord d → ℤ) (F : TorusForm d n) (u : Fin n → TupleCoord d) :
    sample (weightPart w F) u = termProj w (sample F u) := by
  unfold sample weightPart
  rw [overRing_single]
  change termProj w (basisCoeff (overComplex F) u) = _
  rw [overComplex_single]

private theorem sample_ext {F G : TorusForm d n} (h : ∀ u, sample F u = sample G u) : F = G := by
  apply AlternatingMap.coe_multilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun (HomTorus d) (TupleCoord d))
  intro u
  change F _ = G _
  simp only [Pi.basisFun_apply]
  exact h u

noncomputable def partHom (w : TupleCoord d → ℤ) : TorusForm d n →+ TorusForm d n where
  toFun := weightPart w
  map_zero' := sample_ext fun u => by rw [sample_part]; exact (termProj w).map_zero
  map_add' F G := sample_ext fun u => by
    change sample (weightPart w (F+G)) u = sample (weightPart w F) u + sample (weightPart w G) u
    rw [sample_part,sample_part,sample_part]
    exact (termProj w).map_add _ _

private noncomputable def recenterMap (i : Fin 3) (P : Index d) :
    (TupleCoord d → HomTorus d) →ₗ[HomTorus d] (ChartCoord i P → HomTorus d) where
  toFun := recenter i P
  map_add' v w := by ext1 s; simp [recenter]; abel
  map_smul' c v := by ext1 s; simp [recenter,mul_sub]

private theorem sample_recenter (P : Index d) (F : TorusForm d n) (u : Fin n → TupleCoord d) :
    F (fun j => offPivot 2 P (recenter 2 P (Pi.single (u j) 1))) =
      ∑ v : Fin n → ChartCoord 2 P, (∏ j, entry P (u j) (v j)) • sample F (fun j => (v j).1) := by
  let G := F.compLinearMap ((offPivot 2 P).comp (recenterMap 2 P))
  have hg (u : Fin n → ChartCoord 2 P) : sample G (fun j => (u j).1) = sample F (fun j => (u j).1) := by
    have H (j : Fin n) : offPivot 2 P (recenter 2 P (Pi.single (u j).1 1)) = Pi.single (u j).1 1 := by
      have hh : recenter 2 P (Pi.single (u j).1 1) = Pi.single (u j) 1 := by
        funext s
        have hne : (⟨s.1.1,P s.1.1⟩ : TupleCoord d) ≠ (u j).1 := by
          obtain ⟨⟨k,v⟩,_,hn⟩ := u j
          rintro h
          cases h
          exact hn rfl
        simp [recenter,Pi.single_apply,hne,Subtype.ext_iff]
      rw [hh,offPivot_single]
    change F _ = F _
    exact congrArg F (funext H)
  have he (v : Fin n → TupleCoord d → HomTorus d) (Q : Index d) (j : Fin n) :
      recenter 2 P (offPivot 2 Q (recenter 2 Q (v j))) = recenter 2 P (v j) := by
    funext s
    change (offPivot 2 Q (recenter 2 Q (v j))) s.1 - (offPivot 2 Q (recenter 2 Q (v j))) ⟨s.1.1,P s.1.1⟩ = _
    rw [offPivot_recenter _ _ _ _ s.2.1, offPivot_recenter _ _ _ ⟨s.1.1,P s.1.1⟩ s.2.1]
    change _ = v j s.1 - v j ⟨s.1.1,P s.1.1⟩
    abel
  have hG : Horizontal 2 G := by
    intro Q v
    change F (fun j => offPivot 2 P (recenter 2 P (v j))) =
      F (fun j => offPivot 2 P (recenter 2 P (offPivot 2 Q (recenter 2 Q (v j)))))
    simp only [he]
  change sample G u = _
  simpa only [hg] using free_expansion P G hG u

theorem horizontal_part (w : TupleCoord d → ℤ) {F : TorusForm d n} (h : Horizontal 2 F) :
    Horizontal 2 (weightPart w F) := by
  intro P
  suffices he : weightPart w F = (weightPart w F).compLinearMap ((offPivot 2 P).comp (recenterMap 2 P)) by
    exact fun v => DFunLike.congr_fun he v
  apply sample_ext
  intro u
  change sample (weightPart w F) u =
    weightPart w F (fun j => offPivot 2 P (recenter 2 P (Pi.single (u j) 1)))
  rw [sample_part,free_expansion P F h,sample_recenter,map_sum]
  simp only [map_smul,sample_part]

private theorem weightPart_mem {D : Set (TupleCoord d)} {F : TorusForm d n} (h : F ∈ sections D n)
    (w : TupleCoord d → ℤ) : weightPart w F ∈ sections D n := by
  refine ⟨horizontal_part w h.1,fun u t ht => ?_⟩
  rw [sample_part] at ht
  change t ∈ (Finsupp.single w ((sample F u).coeff w)).support at ht
  have eq := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  subst t
  exact h.2 u w (by simpa using ht)

private theorem part_mem_of_allowed {D : Set (TupleCoord d)} {F : TorusForm d n} (h : Horizontal 2 F)
    (w : TupleCoord d → ℤ) (hw : ∀ u, w ∈ (sample F u).coeff.support → WeightAllowed D u w) :
    weightPart w F ∈ sections D n := by
  refine ⟨horizontal_part w h,fun u t ht => ?_⟩
  rw [sample_part] at ht
  change t ∈ (Finsupp.single w ((sample F u).coeff w)).support at ht
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
  exact hw u (by simpa using ht)

private theorem part_ne {w : TupleCoord d → ℤ} {F : TorusForm d n} (h : weightPart w F ≠ 0) :
    ∃ u, w ∈ (sample F u).coeff.support := by
  by_contra! hz
  apply h
  apply sample_ext
  intro u
  rw [sample_part]
  change AddMonoidAlgebra.single w ((sample F u).coeff w) = 0
  rw [Finsupp.notMem_support_iff.mp (hz u)]
  simp

end WeightProjection

section WeightCounts

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap
variable {d : Fin 3 → ℕ} {n : ℕ}

private def countAt (u : Fin n → TupleCoord d) (s : TupleCoord d) : ℤ := ∑ j, if u j = s then 1 else 0
private def countBlock (u : Fin n → TupleCoord d) (k : Fin 3) : ℕ :=
  (Finset.univ.filter (fun j => (u j).1 = k)).card

private theorem countAt_le_one (u : Fin n → TupleCoord d) (hu : Function.Injective u) (s : TupleCoord d) :
    countAt u s ≤ 1 := by
  by_cases h : ∃ j, u j = s
  · obtain ⟨j,rfl⟩ := h
    simp [countAt,hu.eq_iff]
  · have hh (j) : u j ≠ s := fun he => h ⟨j,he⟩
    simp [countAt,hh]

private theorem sample_injective {F : TorusForm d n} {u : Fin n → TupleCoord d} {w : TupleCoord d → ℤ}
    (h : w ∈ (sample F u).coeff.support) : Function.Injective u := by
  intro j k he
  by_contra hn
  have hh : sample F u = 0 := F.map_eq_zero_of_eq _ (congrArg (fun s : TupleCoord d => Pi.single s (1 : HomTorus d)) he) hn
  simp [hh] at h

private theorem countBlock_sum (u : Fin n → TupleCoord d) (k : Fin 3) :
    (countBlock u k : ℤ) = ∑ t, countAt u ⟨k,t⟩ := by
  simp only [countAt, Finset.sum_comm (s := Finset.univ (α := Fin (d k)))]
  have he (j : Fin n) : (∑ t : Fin (d k), if u j = ⟨k,t⟩ then (1 : ℤ) else 0) =
      if (u j).1 = k then 1 else 0 := by
    obtain ⟨l,v⟩ := u j
    by_cases h : l = k
    · subst k; simp
    · have hne (t : Fin (d k)) : (⟨l,v⟩ : TupleCoord d) ≠ ⟨k,t⟩ := fun ha => h (congrArg Sigma.fst ha)
      simp [hne,h]
  simp only [he, countBlock,Finset.sum_boole]

private theorem free_counts (P : Index d) (v : Fin n → ChartCoord 2 P)
    (u : Fin n → TupleCoord d) (hu : ∀ j, u j = (v j).1) :
    countBlock u 0 + countBlock u 1 = n ∧
    componentDegree u 0 = 2 - 2 * (countBlock u 1 : ℤ) ∧
    componentDegree u 1 = 2 - 2 * (countBlock u 0 : ℤ) := by
  have hk (j : Fin n) : (u j).1 = 0 ∨ (u j).1 = 1 := by
    rw [hu]
    have hn := (v j).2.1
    omega
  have ha (j : Fin n) : (u j).1 ≠ 0 ↔ (u j).1 = 1 := by rcases hk j with h | h <;> simp [h]
  have hb (j : Fin n) : (u j).1 ≠ 1 ↔ (u j).1 = 0 := by rcases hk j with h | h <;> simp [h]
  refine ⟨?_,?_,?_⟩
  · simp only [countBlock,Finset.card_filter,← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, 1 := by apply Finset.sum_congr rfl; intro j _; rcases hk j with h | h <;> simp [h]
      _ = _ := by simp
  · simp only [componentDegree,show (0 : Fin 3) ≠ 2 by decide,if_false,ha,countBlock,Finset.sum_boole]
  · simp only [componentDegree,show (1 : Fin 3) ≠ 2 by decide,if_false,hb,countBlock,Finset.sum_boole]

private theorem rect_off {k : Fin 3} {xs : List (Fin (d 0))} {ys : List (Fin (d 1))}
    (hk : k = 0 ∨ k = 1) (t : Fin (d k)) :
    (⟨k,t⟩ : TupleCoord d) ∈ rectangle xs ys ↔
      (∃ h : k = 0, (h ▸ t) ∈ xs) ∨ ∃ h : k = 1, (h ▸ t) ∈ ys := by
  rcases hk with rfl | rfl <;> simp [rectangle,Sigma.ext_iff]

private theorem allowed_drop {D D' : Set (TupleCoord d)} {u : Fin n → TupleCoord d} {w : TupleCoord d → ℤ}
    (hu : Function.Injective u) (h : WeightAllowed D' u w)
    (he : ∀ s ∈ D', s ∉ D → 0 < w s) : WeightAllowed D u w := by
  refine ⟨h.1,h.2.1,fun s hs hm => ?_⟩
  by_cases hd : s ∈ D'
  · exact (countAt_le_one u hu s).trans (he s hd hm)
  · exact h.2.2 s hs hd

/-- If the only inverted coordinate in a block is its positive pivot, the
total block weight strictly exceeds the number of free differential slots. -/
private theorem singleton_weight (P : Index d) (v : Fin n → ChartCoord 2 P) (k : Fin 3) (hk : k ≠ 2)
    {D : Set (TupleCoord d)} {w : TupleCoord d → ℤ} (h : WeightAllowed D (fun j => (v j).1) w)
    (hD : ∀ t : Fin (d k), (⟨k,t⟩ : TupleCoord d) ∈ D → t = P k) (hp : 0 < w ⟨k,P k⟩) :
    (countBlock (fun j => (v j).1) k : ℤ) < blockDegree k w := by
  rw [countBlock_sum]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = P k
    · subst j
      have hh (j : Fin n) : (v j).1 ≠ ⟨k,P k⟩ := by obtain ⟨⟨l,t⟩,_,ht⟩ := v j; rintro h; cases h; exact ht rfl
      simpa [countAt,hh] using hp.le
    · exact h.2.2 _ hk (fun he => hj (hD _ he))
  · refine ⟨P k,Finset.mem_univ _,?_⟩
    have hh (j : Fin n) : (v j).1 ≠ ⟨k,P k⟩ := by obtain ⟨⟨l,t⟩,_,ht⟩ := v j; rintro h; cases h; exact ht rfl
    simpa [countAt,hh] using hp

end WeightCounts

section DegreeBounds

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap
variable {d : Fin 3 → ℕ} {n : ℕ}

private theorem rect_left (xs : List (Fin (d 0))) (ys : List (Fin (d 1))) (t : Fin (d 0)) :
    (⟨0,t⟩ : TupleCoord d) ∈ rectangle xs ys ↔ t ∈ xs := by simp [rectangle,Sigma.ext_iff]

private theorem rect_right (xs : List (Fin (d 0))) (ys : List (Fin (d 1))) (t : Fin (d 1)) :
    (⟨1,t⟩ : TupleCoord d) ∈ rectangle xs ys ↔ t ∈ ys := by simp [rectangle,Sigma.ext_iff]

private def activeAt (w : TupleCoord d → ℤ) (k l : Fin 3) : Prop :=
  blockDegree l w < 2 ∧ ∃ x, 0 < w ⟨k,x⟩

private theorem length_weight (P : Index d) (v : Fin n → ChartCoord 2 P) (k : Fin 3) (hk : k ≠ 2)
    {D : Set (TupleCoord d)} {w : TupleCoord d → ℤ} (h : WeightAllowed D (fun j => (v j).1) w)
    (hu : Function.Injective (fun j => (v j).1)) (l : List (Fin (d k))) (hl : P k ∈ l)
    (hD : ∀ t : Fin (d k), (⟨k,t⟩ : TupleCoord d) ∈ D → t ∈ l)
    (hw : ∀ t, w ⟨k,t⟩ ≤ 0) : countBlock (fun j => (v j).1) k + 1 ≤ l.length := by
  classical
  let S := l.toFinset.erase (P k)
  have bound (t : Fin (d k)) : countAt (fun j => (v j).1) ⟨k,t⟩ ≤ if t ∈ S then (1 : ℤ) else 0 := by
    split_ifs with ht
    · exact countAt_le_one _ hu _
    by_cases hp : t = P k
    · subst t
      have hh (j : Fin n) : (v j).1 ≠ ⟨k,P k⟩ := by obtain ⟨⟨l,t⟩,_,ht⟩ := v j; rintro h; cases h; exact ht rfl
      simp [countAt,hh]
    have hn : t ∉ l := fun he => ht (Finset.mem_erase.mpr ⟨hp,List.mem_toFinset.mpr he⟩)
    exact (h.2.2 _ hk (fun he => hn (hD t he))).trans (hw t)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun t _ => bound t)
  rw [← countBlock_sum] at hb
  have he : (∑ t, if t ∈ S then (1 : ℤ) else 0) = S.card := by simp
  rw [he] at hb
  have hcard := Finset.card_erase_add_one (List.mem_toFinset.mpr hl)
  have hlen := List.toFinset_card_le l
  change _ ≤ (↑(l.toFinset.erase (P k)).card : ℤ) at hb
  omega

private theorem free_part_witness {D : Set (TupleCoord d)} {F : TorusForm d n} (h : F ∈ sections D n)
    (P : Index d) {w : TupleCoord d → ℤ} (hn : weightPart w F ≠ 0) :
    ∃ v : Fin n → ChartCoord 2 P, WeightAllowed D (fun j => (v j).1) w ∧
      Function.Injective (fun j => (v j).1) := by
  obtain ⟨u,hu⟩ := part_ne hn
  obtain ⟨v,hv,_⟩ := sample_witness P F h.1 u w hu
  exact ⟨v,h.2 _ w hv,sample_injective hv⟩

private theorem singleton_left_zero (z : Fin (d 2)) {r : ℕ} {w : TupleCoord d → ℤ}
    (a : Fin (d 0)) (ha : 0 < w ⟨0,a⟩) (_hd : blockDegree 1 w < 2) {ys}
    (hy : ys ≠ []) {F : TorusForm d (r+2)} (hF : F ∈ sections (rectangle [a] ys) _) :
    weightPart w F = 0 := by
  cases ys with
  | nil => exact (hy rfl).elim
  | cons y ys =>
    by_contra hn
    let P := pickPivot a y z
    obtain ⟨v,hW,_⟩ := free_part_witness hF P hn
    obtain ⟨hc,hx,hy⟩ := free_counts P v _ (fun _ => rfl)
    have h₀ := (hW.2.1 0).trans hx
    have h₁ := (hW.2.1 1).trans hy
    have hb := singleton_weight P v 0 (by decide) hW (fun t ht => by change t = a; simpa using (rect_left _ _ t).mp ht) ha
    omega

private theorem singleton_right_zero (z : Fin (d 2)) {r : ℕ} {w : TupleCoord d → ℤ}
    (b : Fin (d 1)) (hb : 0 < w ⟨1,b⟩) (_hd : blockDegree 0 w < 2) {xs}
    (hx : xs ≠ []) {F : TorusForm d (r+2)} (hF : F ∈ sections (rectangle xs [b]) _) :
    weightPart w F = 0 := by
  cases xs with
  | nil => exact (hx rfl).elim
  | cons x xs =>
    by_contra hn
    let P := pickPivot x b z
    obtain ⟨v,hW,_⟩ := free_part_witness hF P hn
    obtain ⟨hc,hx,hy⟩ := free_counts P v _ (fun _ => rfl)
    have h₀ := (hW.2.1 0).trans hx
    have h₁ := (hW.2.1 1).trans hy
    have hbound := singleton_weight P v 1 (by decide) hW (fun t ht => by change t = b; simpa using (rect_right _ _ t).mp ht) hb
    omega

private theorem inactive_zero (z : Fin (d 2)) {r : ℕ} {w : TupleCoord d → ℤ}
    (ha : ¬activeAt w 0 1) (hb : ¬activeAt w 1 0) (f : cells d (r+2) (r+1)) (xs ys) :
    weightPart w (f.1 xs ys) = 0 := by
  by_contra hn
  have he : f.1 xs ys ≠ 0 := fun h => hn (by rw [h]; exact (partHom (n := r+2) w).map_zero)
  obtain ⟨hx,hy,hdeg⟩ := f.2.2 xs ys he
  cases xs with
  | nil => exact hx rfl
  | cons x xs =>
    cases ys with
    | nil => exact hy rfl
    | cons y ys =>
      let P := pickPivot x y z
      obtain ⟨v,hW,hv⟩ := free_part_witness (f.2.1 _ _) P hn
      let u (j : Fin (r+2)) := (v j).1
      obtain ⟨hc,h₀,h₁⟩ := free_counts P v u (fun _ => rfl)
      have hd₀ := (hW.2.1 0).trans h₀
      have hd₁ := (hW.2.1 1).trans h₁
      have len (k l : Fin 3) (hk : k ≠ 2) (ls : List (Fin (d k))) (hl : P k ∈ ls)
          (hD : ∀ t, (⟨k,t⟩ : TupleCoord d) ∈ rectangle (x::xs) (y::ys) → t ∈ ls)
          (hlw : blockDegree l w = 2 - 2 * (countBlock u k : ℤ)) (hn : ¬activeAt w k l) :
          countBlock u k + 1 ≤ ls.length := by
        by_cases hp : countBlock u k = 0
        · rw [hp]
          cases ls <;> simp_all only [List.not_mem_nil,List.length_cons,Nat.zero_add,Nat.le_add_left]
        have hno : ∀ t, w ⟨k,t⟩ ≤ 0 := fun t => le_of_not_gt (fun ht => hn ⟨by omega,t,ht⟩)
        exact length_weight P v k hk hW hv ls hl hD hno
      have lx := len 0 1 (by decide) (x::xs) (show x ∈ x::xs from List.mem_cons_self ..)
        (fun t => (rect_left _ _ t).mp) hd₁ ha
      have ly := len 1 0 (by decide) (y::ys) (show y ∈ y::ys from List.mem_cons_self ..)
        (fun t => (rect_right _ _ t).mp) hd₀ hb
      omega

end DegreeBounds

section Diagonal

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap
variable {d : Fin 3 → ℕ} {r : ℕ}

private theorem projected_closed {f : cells d (r+2) (r+1)} (hc : cechDiff d _ _ f = 0)
    (w : TupleCoord d → ℤ) (xs ys) : delta (fun x y => weightPart w (f.1 x y)) xs ys = 0 := by
  let L := partHom (n := r+2) w
  have hh : delta f.1 xs ys = 0 := congrFun (congrFun (congrArg Subtype.val hc) xs) ys
  change faces (fun x => L (f.1 x ys)) xs + _ • faces (fun y => L (f.1 xs y)) ys = 0
  rw [faces_map,faces_map, ← map_zsmul, ← map_add]
  exact (congrArg L hh).trans L.map_zero

private theorem left_weight_primitive (z : Fin (d 2)) (f : cells d (r+2) (r+1)) (hc : cechDiff d _ _ f = 0)
    (w : TupleCoord d → ℤ) (hd : blockDegree 1 w < 2) (a : Fin (d 0)) (ha : 0 < w ⟨0,a⟩) :
    ∃ g : cells d (r+2) r, ∀ xs ys, delta g.1 xs ys = weightPart w (f.1 xs ys) := by
  let F (xs ys) := weightPart w (f.1 xs ys)
  have shape (xs ys) (hn : F xs ys ≠ 0) := f.2.2 xs ys (fun h => hn (by change weightPart w (f.1 xs ys) = 0; rw [h]; exact (partHom (n := r+2) w).map_zero))
  let g (xs ys) := F (a::xs) ys
  refine ⟨⟨g, ?_, ?_⟩,fun xs ys => ?_⟩
  · intro xs ys
    apply part_mem_of_allowed (f.2.1 (a::xs) ys).1
    intro u hu
    apply allowed_drop (sample_injective hu) ((f.2.1 (a::xs) ys).2 u w hu)
    rintro s (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩) hs
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ha
      · exact (hs (Or.inl ⟨t,ht,rfl⟩)).elim
    · exact (hs (Or.inr ⟨t,ht,rfl⟩)).elim
  · intro xs ys hn
    obtain ⟨_,hy,hq⟩ := shape (a::xs) ys hn
    refine ⟨?_,hy,by simp only [List.length_cons] at hq; omega⟩
    rintro rfl
    exact hn (singleton_left_zero z a ha hd hy (f.2.1 [a] ys))
  · have he := insert_left F a xs ys
    rw [show delta F (a::xs) ys = 0 from projected_closed hc w _ _, add_zero] at he
    exact he

private theorem right_weight_primitive (z : Fin (d 2)) (f : cells d (r+2) (r+1)) (hc : cechDiff d _ _ f = 0)
    (w : TupleCoord d → ℤ) (hd : blockDegree 0 w < 2) (b : Fin (d 1)) (hb : 0 < w ⟨1,b⟩) :
    ∃ g : cells d (r+2) r, ∀ xs ys, delta g.1 xs ys = weightPart w (f.1 xs ys) := by
  let F (xs ys) := weightPart w (f.1 xs ys)
  have shape (xs ys) (hn : F xs ys ≠ 0) := f.2.2 xs ys (fun h => hn (by change weightPart w (f.1 xs ys) = 0; rw [h]; exact (partHom (n := r+2) w).map_zero))
  let g (xs : List (Fin (d 0))) (ys) := (-1 : ℤ)^xs.length • F xs (b::ys)
  refine ⟨⟨g, ?_, ?_⟩,fun xs ys => ?_⟩
  · intro xs ys
    apply AddSubgroup.zsmul_mem
    apply part_mem_of_allowed (f.2.1 xs (b::ys)).1
    intro u hu
    apply allowed_drop (sample_injective hu) ((f.2.1 xs (b::ys)).2 u w hu)
    rintro s (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩) hs
    · exact (hs (Or.inl ⟨t,ht,rfl⟩)).elim
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact hb
      · exact (hs (Or.inr ⟨t,ht,rfl⟩)).elim
  · intro xs ys hn
    have hn' : F xs (b::ys) ≠ 0 := fun h => hn (by simp [g,h])
    obtain ⟨hx,_,hq⟩ := shape xs (b::ys) hn'
    refine ⟨hx,?_,by simp only [List.length_cons] at hq; omega⟩
    rintro rfl
    exact hn' (singleton_right_zero z b hb hd hx (f.2.1 xs [b]))
  · have he := insert_right F b xs ys
    rw [show delta F xs (b::ys) = 0 from projected_closed hc w _ _,smul_zero,add_zero] at he
    exact he

private theorem fixed_weight_primitive (z : Fin (d 2)) (f : cells d (r+2) (r+1)) (hc : cechDiff d _ _ f = 0)
    (w : TupleCoord d → ℤ) :
    ∃ g : cells d (r+2) r, ∀ xs ys, delta g.1 xs ys = weightPart w (f.1 xs ys) := by
  by_cases hx : activeAt w 0 1
  · obtain ⟨hd,a,ha⟩ := hx
    exact left_weight_primitive z f hc w hd a ha
  by_cases hy : activeAt w 1 0
  · obtain ⟨hd,b,hb⟩ := hy
    exact right_weight_primitive z f hc w hd b hb
  · refine ⟨0,fun xs ys => ?_⟩
    rw [inactive_zero z hx hy f xs ys]
    exact congrFun (congrFun (congrArg Subtype.val ((cechDiff d (r+2) r).map_zero)) xs) ys

private theorem cover_weights {n q : ℕ} (f : cells d n q) :
    ∃ S : Finset (TupleCoord d → ℤ), ∀ xs ys u, (sample (f.1 xs ys) u).coeff.support ⊆ S := by
  classical
  let LX := Σ k : Fin (q+3), List.Vector (Fin (d 0)) k.val
  let LY := Σ k : Fin (q+3), List.Vector (Fin (d 1)) k.val
  let A := LX × LY × (Fin n → TupleCoord d)
  let support (a : A) := (sample (f.1 a.1.2.1 a.2.1.2.1) a.2.2).coeff.support
  refine ⟨Finset.univ.biUnion support,fun xs ys u w hw => ?_⟩
  have hn : f.1 xs ys ≠ 0 := fun h => by simp [h,sample] at hw
  have hh := (f.2.2 xs ys hn).2.2
  let a : A := (⟨⟨xs.length,by omega⟩,xs,rfl⟩,⟨⟨ys.length,by omega⟩,ys,rfl⟩,u)
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hw⟩

private theorem sample_sum {A : Type} (S : Finset A) (f : A → TorusForm d r) (u : Fin r → TupleCoord d) :
    sample (∑ a ∈ S, f a) u = ∑ a ∈ S, sample (f a) u := by
  let L : TorusForm d r →+ HomTorus d := { toFun := fun F => sample F u, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum L _ _

theorem cells_diagonal (z : Fin (d 2)) (f : cells d (r+2) (r+1)) (hc : cechDiff d _ _ f = 0) :
    ∃ g, cechDiff d (r+2) r g = f := by
  classical
  obtain ⟨S,hS⟩ := cover_weights f
  choose v hv using fixed_weight_primitive z f hc
  refine ⟨∑ w ∈ S, v w, ?_⟩
  rw [map_sum]
  apply Subtype.ext
  funext xs ys
  let ev : cells d (r+2) (r+1) →+ TorusForm d (r+2) :=
    { toFun := fun F => F.1 xs ys, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ w ∈ S, _) = _
  rw [map_sum]
  change (∑ w ∈ S, delta (v w).1 xs ys) = _
  simp_rw [hv]
  apply sample_ext
  intro u
  rw [sample_sum]
  simp_rw [sample_part]
  apply AddMonoidAlgebra.coeff_injective
  change (∑ w ∈ S, AddMonoidAlgebra.single w ((sample (f.1 xs ys) u).coeff w)).coeff = _
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  rw [← Finset.sum_subset (hS xs ys u) (fun w _ hw => by rw [Finsupp.notMem_support_iff.mp hw]; simp)]
  exact Finsupp.sum_single _

end Diagonal

section StartChase

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap MvPolynomial
variable {d : Fin 3 → ℕ}

private noncomputable def castExp {E : Type} : (E →₀ ℕ) →+ (E → ℤ) where
  toFun m j := (m j : ℤ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

noncomputable def polynomialTorus : MvPolynomial (TupleCoord d) ℂ →ₐ[ℂ] HomTorus d :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ castExp

private theorem polynomialTorus_monomial (m : TupleCoord d →₀ ℕ) (c : ℂ) :
    polynomialTorus (monomial m c) = AddMonoidAlgebra.single (castExp m) c :=
  AddMonoidAlgebra.mapDomain_single

private theorem block_nat_degree (m : TupleCoord d →₀ ℕ) (k : Fin 3) :
    Finsupp.weight (fun s : TupleCoord d => if s.1 = k then (1 : ℕ) else 0) m =
      ∑ t : Fin (d k), m ⟨k,t⟩ := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem twist_normalize (P : Index d) (p : MvPolynomial (TupleCoord d) ℂ)
    (hp : ∀ k : Fin 3, p.IsWeightedHomogeneous (fun s => if s.1 = k then 1 else 0)
      (if k = 2 then 0 else 2 : ℕ)) (J : Finset (ChartCoord 2 P)) :
    (↑(chartTwist 2 P) : HomTorus d) * chartToTorus 2 P J (chartPolyMap J (aeval (chartVars 2 P) p)) =
      polynomialTorus p := by
  classical
  conv_lhs => arg 2; arg 2; arg 2; arg 2; rw [p.as_sum]
  conv_rhs => arg 2; rw [p.as_sum]
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  let m' : ChartCoord 2 P →₀ ℕ := m.subtypeDomain _
  have hdeg (k : Fin 3) : (∑ j : Fin (d k), m ⟨k,j⟩) = if k = 2 then 0 else 2 :=
    (block_nat_degree m k).symm.trans (hp k (mem_support_iff.mp hm))
  rw [chart_monomial,chartPoly_single,polynomialTorus_monomial, ← wTwist]
  change AddMonoidAlgebra.single (twistWeight P) 1 * AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single (polyWeight J m') _) = _
  rw [AddMonoidAlgebra.mapDomain_single,AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  change twistWeight P + expandWeight 2 P (polyWeight J m').1 = castExp m
  let u : Fin 0 → ChartCoord 2 P := Fin.elim0
  have ht : twistWeight P = componentWeight P u := by simp [componentWeight]
  apply weight_ext_chart 2 P
  · intro j
    rw [Pi.add_apply,ht,componentWeight_omitted,expandWeight_omitted,add_zero]
    have hle := Finset.single_le_sum (f := fun t : Fin (d 2) => m ⟨2,t⟩)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [hdeg] at hle
    change 0 = (m ⟨2,j⟩ : ℤ)
    simp_all
  · intro k
    rw [map_add,ht,componentWeight_degree,expandWeight_degree,add_zero]
    change componentDegree (fun j => (u j).1) k = ∑ j : Fin (d k), (m ⟨k,j⟩ : ℤ)
    simp only [componentDegree,Finset.univ_eq_empty,Finset.sum_empty,mul_zero,sub_zero]
    rw [← Nat.cast_sum,hdeg]
    split <;> rfl
  · intro s
    rw [Pi.add_apply,ht,componentWeight_free,expandWeight_free]
    simp [u,m',castExp,polyWeight]

private theorem initial_local (T : Tensor d) (P : Index d) (D : Set (TupleCoord d))
    (hP : ∀ k ≠ 2, (⟨k,P k⟩ : TupleCoord d) ∈ D) (p : MvPolynomial (TupleCoord d) ℂ)
    (hp : ∀ k : Fin 3, p.IsWeightedHomogeneous (fun s => if s.1 = k then 1 else 0)
      (if k = 2 then 0 else 2 : ℕ))
    (z : Chains (ChartCoord 2 P) (MvPolynomial (ChartCoord 2 P) ℂ) 1)
    (hz : boundary (chartEquations T 2 P) z = constOfIsEmpty ℂ _ (Fin 0) (aeval (chartVars 2 P) p)) :
    ∃ F ∈ sections D 1, F.curryLeft (logGradient T 2 torusVariables) =
      constOfIsEmpty (HomTorus d) _ (Fin 0) (polynomialTorus p) := by
  let J := inverted D P
  let v := changeCoeff (chartPolyMap J) z
  let g := chartEquations T 2 P
  let g' := chartPolyMap J ∘ g
  let c := aeval (chartVars 2 P) p
  have he : boundary g' v = changeCoeff (chartPolyMap J) (constOfIsEmpty ℂ _ (Fin 0) c) :=
    (change_boundary (chartPolyMap J) g z).symm.trans (congrArg (changeCoeff (chartPolyMap J)) hz)
  let u : Fin 0 → ChartCoord 2 P := Fin.elim0
  have hcomp := chartImage_component 2 P J (boundary g' v) u
  rw [he] at hcomp
  have hw : componentUnit 2 P u = chartTwist 2 P := by simp [componentUnit]
  rw [hw] at hcomp
  let F := chartImageMap 2 P J v
  have hF : F ∈ Set.range (chartImageMap 2 P J) := ⟨v,rfl⟩
  refine ⟨F,(chartImage_iff_weights D P hP F).mp hF,?_⟩
  rw [show F.curryLeft (logGradient T 2 torusVariables) = chartImageMap 2 P J (boundary g' v) from
    (chartImage_boundary T 2 P J v).symm, he]
  ext1 a
  rw [show a = (fun j => Pi.single (M := fun _ : TupleCoord d => HomTorus d) (u j).1 1) from Subsingleton.elim _ _]
  exact hcomp.trans (twist_normalize P p hp J)

private def singles {A B C : Type} [Zero C] (f : A → B → C) : List A → List B → C
  | [x], [y] => f x y
  | _, _ => 0

private theorem singleton_cells {r : ℕ} (f : Fin (d 0) → Fin (d 1) → TorusForm d r)
    (h : ∀ x y, f x y ∈ sections (rectangle [x] [y]) r) : singles f ∈ cells d r 0 := by
  constructor
  · intro xs ys
    unfold singles
    split
    · exact h _ _
    · exact AddSubgroup.zero_mem _
  · intro xs ys u
    unfold singles at u
    split at u <;> simp_all

private theorem constant_closed (H : TorusForm d 0) (xs : List (Fin (d 0))) (ys : List (Fin (d 1))) :
    delta (singles (fun _ _ => H)) xs ys = 0 := by
  have one {A : Type} (a : TorusForm d 0) (l : List A) :
      faces (fun xs => if xs.length = 1 then a else 0) l = 0 := by
    have hz (v : List A) (hv : v.length ≠ 2) := faces_congr_length
      (fun xs => if xs.length = 1 then a else 0) (fun _ => 0) v
      (fun xs h => if_neg (by omega))
    by_cases h : l.length = 2
    · obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp h
      simp [faces]
    · rw [hz _ h,faces_zero]
  have base {A B : Type} (a : List A) (b : List B) : singles (fun _ _ => H) a b =
      if a.length = 1 then (if b.length = 1 then H else 0) else 0 := by
    cases a with
    | nil => simp [singles]
    | cons x a => cases a with
      | cons x' a => simp [singles]
      | nil => cases b with
        | nil => simp [singles]
        | cons y b => cases b <;> simp [singles]
  change faces (fun x => singles (fun _ _ => H) x ys) xs + (-1 : ℤ)^xs.length • faces (fun y => singles (fun _ _ => H) xs y) ys = 0
  simp_rw [base]
  rw [one _ xs]
  by_cases hx : xs.length = 1 <;> simp only [hx, if_true, if_false, one, faces_zero, smul_zero, add_zero]

end StartChase

section GluedForm

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap MvPolynomial
variable {d : Fin 3 → ℕ}

private theorem cell_const {n : ℕ} (f : cells d n 0) (h : cechDiff d n 0 f = 0)
    (x x' : Fin (d 0)) (y y' : Fin (d 1)) : f.1 [x] [y] = f.1 [x'] [y'] := by
  have closed (xs ys) : delta f.1 xs ys = 0 := congrFun (congrFun (congrArg Subtype.val h) xs) ys
  have hl (ys) : f.1 [] ys = 0 := by_contra (fun he => (f.2.2 [] ys he).1 rfl)
  have hr (xs) : f.1 xs [] = 0 := by_contra (fun he => (f.2.2 xs [] he).2.1 rfl)
  have h₁ := closed [x,x'] [y]
  have h₂ := closed [x'] [y,y']
  simp [delta,faces,hl,hr] at h₁ h₂
  exact (sub_eq_zero.mp h₁).symm.trans (sub_eq_zero.mp h₂)

private theorem global_form (T : Tensor d) (hs : SimpleCharts T 2) (P : Index d)
    (p : MvPolynomial (TupleCoord d) ℂ)
    (hp : ∀ k : Fin 3, p.IsWeightedHomogeneous (fun s => if s.1 = k then 1 else 0)
      (if k = 2 then 0 else 2 : ℕ))
    (hm : ∀ Q : Index d, ∃ z, boundary (chartEquations T 2 Q) z =
      constOfIsEmpty ℂ (ChartCoord 2 Q → ℂ) (Fin 0) (aeval (chartVars 2 Q) p)) :
    ∃ F : TorusForm d 1, (∀ x y, F ∈ sections (rectangle [x] [y]) 1) ∧
      F.curryLeft (logGradient T 2 torusVariables) = constOfIsEmpty (HomTorus d) _ (Fin 0) (polynomialTorus p) := by
  let H := constOfIsEmpty (HomTorus d) (TupleCoord d → HomTorus d) (Fin 0) (polynomialTorus p)
  have each (x : Fin (d 0)) (y : Fin (d 1)) : ∃ F ∈ sections (rectangle [x] [y]) 1,
      F.curryLeft (logGradient T 2 torusVariables) = H := by
    let Q := pickPivot x y (P 2)
    obtain ⟨z,hz⟩ := hm Q
    exact initial_local T Q _ (pickPivot_mem x y _ (by simp) (by simp)) p hp z hz
  choose v hv he using each
  let a : cells d 1 0 := ⟨singles v,singleton_cells v hv⟩
  have ha : (koszulDiff T (P 2) 0 0 a).1 = singles (fun _ _ => H) := by
    funext xs ys
    change (singles v xs ys).curryLeft _ = singles _ xs ys
    unfold singles
    split <;> first | apply he | simp
  have hc : cechDiff d 0 0 (koszulDiff T (P 2) 0 0 a) = 0 := by
    apply Subtype.ext
    funext xs ys
    change delta (koszulDiff T (P 2) 0 0 a).1 xs ys = 0
    rw [ha]
    exact constant_closed H xs ys
  obtain ⟨g,hg,hc'⟩ := glue_of_diagonal T hs (P 2) (fun _ => cells_diagonal (P 2)) a hc
  refine ⟨g.1 [P 0] [P 1],fun x y => ?_,?_⟩
  · rw [cell_const g hc' (P 0) x (P 1) y]
    exact g.2.1 [x] [y]
  · have hh := congrFun (congrFun (congrArg Subtype.val hg) [P 0]) [P 1]
    rw [ha] at hh
    exact hh

end GluedForm

section GlobalEuler

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap MvPolynomial
variable {d : Fin 3 → ℕ}

private noncomputable def evalOne (F : TorusForm d 1) : (TupleCoord d → HomTorus d) →ₗ[HomTorus d] HomTorus d :=
  (ofSubsingleton (HomTorus d) _ _ (0 : Fin 1)).symm F

private theorem evalOne_apply (F : TorusForm d 1) (v : TupleCoord d → HomTorus d) :
    evalOne F v = F ![v] := by
  change F (fun _ => v) = _
  congr 1
  funext j; fin_cases j; rfl

private theorem sample_one (F : TorusForm d 1) (s : TupleCoord d) :
    sample F ![s] = evalOne F (Pi.single s 1) := by
  change F _ = F _
  congr 1
  funext t
  fin_cases t
  rfl

private theorem sum_block (F : TorusForm d 1) (P : Index d) (h : Horizontal 2 F) (k : Fin 3) :
    ∑ t : Fin (d k), sample F ![⟨k,t⟩] = 0 := by
  simp_rw [sample_one,← map_sum]
  let v : TupleCoord d → HomTorus d := ∑ t : Fin (d k), Pi.single ⟨k,t⟩ 1
  have he (l : Fin 3) (t : Fin (d l)) : v ⟨l,t⟩ = if k = l then 1 else 0 := by
    by_cases h : k = l
    · subst k; simp [v,Finset.sum_apply,Pi.single_apply]
    · have hne (j : Fin (d k)) : (⟨l,t⟩ : TupleCoord d) ≠ ⟨k,j⟩ := fun hh => h (congrArg Sigma.fst hh).symm
      simp [v,Finset.sum_apply,hne,h]
  have hr : recenter 2 P v = 0 := by funext s; change v ⟨_,_⟩ - v ⟨_,_⟩ = 0; rw [he,he,sub_self]
  change evalOne F v = 0
  rw [evalOne_apply,h P]
  have hz : (fun j : Fin 1 => offPivot 2 P (recenter 2 P (![v] j))) = 0 := by
    funext j
    fin_cases j
    exact (congrArg (offPivot 2 P) hr).trans (map_zero _)
  rw [hz,AlternatingMap.map_zero]

private theorem omitted_sample (F : TorusForm d 1) (P : Index d) (h : Horizontal 2 F) (j : Fin (d 2)) :
    sample F ![⟨2,j⟩] = 0 := by
  have hr : recenter 2 P (Pi.single ⟨2,j⟩ 1) = 0 := by
    funext s
    have hn : s.1 ≠ ⟨2,j⟩ := fun he => s.2.1 (congrArg Sigma.fst he)
    have hn' : (⟨s.1.1,P s.1.1⟩ : TupleCoord d) ≠ ⟨2,j⟩ := fun he => s.2.1 (congrArg Sigma.fst he)
    simp [recenter, hn, hn']
  change F _ = 0
  rw [h P]
  convert AlternatingMap.map_zero F using 2
  funext l
  fin_cases l
  exact (congrArg (offPivot 2 P) hr).trans (map_zero _)

private theorem all_regular [Nontrivial (Fin (d 0))] [Nontrivial (Fin (d 1))]
    (F : TorusForm d 1) (P : Index d) (hF : ∀ x y, F ∈ sections (rectangle [x] [y]) 1)
    (s : TupleCoord d) (w : TupleCoord d → ℤ) (hn : w ∈ (sample F ![s]).coeff.support) :
    (∀ l, 0 ≤ w l) ∧ 0 < w s ∧ (∀ k, blockDegree k w = componentDegree ![s] k) := by
  have bound (l : TupleCoord d) (hk : l.1 ≠ 2) : (if s = l then (1 : ℤ) else 0) ≤ w l := by
    obtain ⟨k,t⟩ := l
    fin_cases k
    · obtain ⟨x,hx⟩ := exists_ne (α := Fin (d 0)) t
      have hh := ((hF x (P 1)).2 _ _ hn).2.2 ⟨0,t⟩ (show (0 : Fin 3) ≠ 2 by decide)
        (fun h => hx (List.mem_singleton.mp ((rect_left _ _ t).mp h)).symm)
      simpa [Fin.sum_univ_one] using hh
    · obtain ⟨y,hy⟩ := exists_ne (α := Fin (d 1)) t
      have hh := ((hF (P 0) y).2 _ _ hn).2.2 ⟨1,t⟩ (show (1 : Fin 3) ≠ 2 by decide)
        (fun h => hy (List.mem_singleton.mp ((rect_right _ _ t).mp h)).symm)
      simpa [Fin.sum_univ_one] using hh
    · exact (hk rfl).elim
  have h := (hF (P 0) (P 1)).2 _ _ hn
  have hs : s.1 ≠ 2 := by
    obtain ⟨k,j⟩ := s
    change k ≠ 2
    rintro rfl
    rw [omitted_sample F P (hF (P 0) (P 1)).1 j] at hn
    simp at hn
  have hpos : (1 : ℤ) ≤ w s := by simpa using bound s hs
  refine ⟨?_,by omega,h.2.1⟩
  intro ⟨k,j⟩
  by_cases hk : k = 2
  · subst k; rw [h.1]
  · have hb := bound ⟨k,j⟩ hk
    split_ifs at hb <;> omega

private theorem exponent_one [Nontrivial (Fin (d 0))] [Nontrivial (Fin (d 1))]
    (F : TorusForm d 1) (P : Index d) (hF : ∀ x y, F ∈ sections (rectangle [x] [y]) 1)
    (k : Fin 3) (hk : k ≠ 2) (t : Fin (d k)) (w : TupleCoord d → ℤ)
    (hn : w ∈ (sample F ![⟨k,t⟩]).coeff.support) :
    (∑ j, w ⟨k,j⟩) = 2 ∧ (∀ s, 0 ≤ w s) ∧ 0 < w ⟨k,t⟩ ∧ ∀ s, s.1 ≠ k → w s = 0 := by
  obtain ⟨hpos,ht,hd⟩ := all_regular F P hF ⟨k,t⟩ w hn
  refine ⟨by simpa [blockDegree,componentDegree,hk,Fin.sum_univ_one] using hd k,hpos,ht,?_⟩
  rintro ⟨l,j⟩ hl
  have he := hd l
  change l ≠ k at hl
  have hh : (∑ a : Fin (d l), w ⟨l,a⟩) = 0 := by
    by_cases he' : l = 2 <;> simpa [blockDegree,componentDegree,he',Ne.symm hl,Fin.sum_univ_one] using he
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hpos ⟨l,a⟩)).mp hh _ (Finset.mem_univ _)

end GlobalEuler

section EulerPolynomials

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap MvPolynomial
variable {d : Fin 3 → ℕ} [Nontrivial (Fin (d 0))] [Nontrivial (Fin (d 1))]

private theorem global_euler_component (F : TorusForm d 1) (P : Index d)
    (hF : ∀ x y, F ∈ sections (rectangle [x] [y]) 1) (k : Fin 3) (hk : k ≠ 2) :
    ∃ z : EulerOne k d, boundary MvPolynomial.X z = 0 ∧ (∀ v, (z v).IsHomogeneous 1) ∧
      ∀ t : Fin (d k), polynomialTorus (rename (Sigma.mk k) (MvPolynomial.X t * z ![Pi.single t 1])) =
        sample F ![⟨k,t⟩] := by
  classical
  let A (t : Fin (d k)) := sample F ![⟨k,t⟩]
  let S := Finset.univ.biUnion (fun t => (A t).coeff.support)
  let c (w : TupleCoord d → ℤ) (t : Fin (d k)) := (A t).coeff w
  let a (w : TupleCoord d → ℤ) (t : Fin (d k)) := w ⟨k,t⟩
  have hd (w t) (hn : c w t ≠ 0) := exponent_one F P hF k hk t w (Finsupp.mem_support_iff.mpr hn)
  have hc (w : TupleCoord d → ℤ) : ∑ t, c w t = 0 := by
    have hh := congrArg (fun f : HomTorus d => f.coeff w) (sum_block F P (hF (P 0) (P 1)).1 k)
    simpa only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] using hh
  obtain ⟨z,hz,hl,he⟩ := euler_of_global_weights S a c (fun w _ t hn =>
    ⟨(hd w t hn).1,fun j => (hd w t hn).2.1 ⟨k,j⟩,(hd w t hn).2.2.1⟩) (fun w _ => hc w)
  refine ⟨z,hz,hl,fun t => ?_⟩
  have term (w : TupleCoord d → ℤ) : polynomialTorus (rename (Sigma.mk k)
      (MvPolynomial.X t * monomial (natExponent (a w) - Finsupp.single t 1) (c w t))) =
      AddMonoidAlgebra.single w (c w t) := by
    by_cases hn : c w t = 0
    · simp [hn]
    obtain ⟨_,hpos,ht,hoff⟩ := hd w t hn
    have le : Finsupp.single t 1 ≤ natExponent (a w) := by
      rw [Finsupp.single_le_iff]
      change 1 ≤ (w ⟨k,t⟩).toNat
      omega
    rw [MvPolynomial.X,monomial_mul,one_mul,add_tsub_cancel_of_le le,rename_monomial,polynomialTorus_monomial]
    congr 1
    funext ⟨l,j⟩
    by_cases h : l = k
    · subst l
      have hin : Function.Injective (Sigma.mk (β := fun k => Fin (d k)) k) := fun _ _ he => by simpa using he
      change ((Finsupp.mapDomain (Sigma.mk (β := fun k => Fin (d k)) k) (natExponent (a w)) ⟨k,j⟩ : ℕ) : ℤ) = w ⟨k,j⟩
      rw [Finsupp.mapDomain_apply hin]
      exact Int.toNat_of_nonneg (hpos _)
    · have hnot : (⟨l,j⟩ : TupleCoord d) ∉ Set.range (Sigma.mk k) := by
        rintro ⟨j',h'⟩
        exact h (congrArg Sigma.fst h').symm
      change ((Finsupp.mapDomain (Sigma.mk (β := fun k => Fin (d k)) k) (natExponent (a w)) ⟨l,j⟩ : ℕ) : ℤ) = _
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot,hoff _ h]
      rfl
  rw [he,Finset.mul_sum,map_sum,map_sum]
  simp_rw [term]
  change (∑ w ∈ S, AddMonoidAlgebra.single w ((A t).coeff w)) = A t
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  have hs : (A t).coeff.support ⊆ S := Finset.subset_biUnion_of_mem (fun j => (A j).coeff.support) (Finset.mem_univ t)
  rw [← Finset.sum_subset hs (fun w _ hw => by rw [Finsupp.notMem_support_iff.mp hw]; simp)]
  exact Finsupp.sum_single _

end EulerPolynomials

section Pairing

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 AlternatingMap MvPolynomial
variable {d : Fin 3 → ℕ}

noncomputable def polyGraph (T : Tensor d) (s : TupleCoord d) : MvPolynomial (TupleCoord d) ℂ :=
  Function.update (β := fun k => Fin (d k) → MvPolynomial (TupleCoord d) ℂ)
    (fun k j => MvPolynomial.X ⟨k,j⟩) 2 (contractPoly T MvPolynomial.X 2) s.1 s.2

private theorem torus_X (s : TupleCoord d) : polynomialTorus (MvPolynomial.X s) = (torusVariables s : HomTorus d) := by
  rw [MvPolynomial.X,polynomialTorus_monomial]
  change AddMonoidAlgebra.single _ _ = AddMonoidAlgebra.single _ _
  congr 1
  funext j
  by_cases h : j = s <;> simp [castExp,h]

private theorem torus_aeval : polynomialTorus (d := d) = aeval (fun s => (torusVariables s : HomTorus d)) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [aeval_X,torus_X]

private theorem torus_graph (T : Tensor d) (s : TupleCoord d) :
    polynomialTorus (polyGraph T s) = homogeneousGraph T 2 torusVariables s := by
  obtain ⟨k,j⟩ := s
  by_cases hk : k = 2
  · subst k
    simp only [polyGraph, Function.update_self,torus_aeval,aeval_contract,aeval_X,homogeneousGraph,dite_true]
  · simpa only [polyGraph,Function.update_of_ne hk,homogeneousGraph,dif_neg hk] using torus_X ⟨k,j⟩

private theorem chart_graph (T : Tensor d) (P : Index d) (s : TupleCoord d) :
    aeval (chartVars 2 P) (polyGraph T s) = chartGraph T 2 P s := by
  obtain ⟨k,j⟩ := s
  by_cases hk : k = 2
  · subst k
    simp only [polyGraph,chartGraph,Function.update_self,aeval_contract,aeval_X]
    rfl
  · simp [polyGraph,chartGraph,Function.update_of_ne hk]

private theorem torus_injective : Function.Injective (polynomialTorus (d := d)) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro m n h
  ext j
  exact_mod_cast (show (m j : ℤ) = (n j : ℤ) from congrFun h j)

noncomputable def polyPair (T : Tensor d) (k : Fin 3) (z : EulerOne k d) :
    MvPolynomial (TupleCoord d) ℂ :=
  ∑ t, rename (Sigma.mk k) (z ![Pi.single t 1]) * contractPoly T (polyGraph T) k t

private theorem chart_pair (T : Tensor d) (P : Index d) (k : Fin 3) (hk : k ≠ 2) (z : EulerOne k d) :
    aeval (chartVars 2 P) (polyPair T k z) = eulerPair T 2 k P z := by
  rw [polyPair,map_sum]
  unfold eulerPair
  apply Finset.sum_congr rfl
  intro t _
  rw [map_mul,aeval_rename,aeval_contract]
  have hh (s : Fin (d k)) : (chartVars 2 P ∘ Sigma.mk k) s = chartGraph T 2 P ⟨k,s⟩ := by
    simp [chartGraph,Function.update_of_ne hk]
  rw [funext hh]
  simp only [chart_graph]
  rfl

private theorem polynomial_identity (T : Tensor d) (p : MvPolynomial (TupleCoord d) ℂ)
    (P : Index d) (F : TorusForm d 1) (hF : Horizontal 2 F)
    (hp : F.curryLeft (logGradient T 2 torusVariables) = constOfIsEmpty (HomTorus d) _ (Fin 0) (polynomialTorus p))
    (z : ∀ k, EulerOne k d)
    (he : ∀ k ≠ 2, ∀ t, polynomialTorus (rename (Sigma.mk k) (MvPolynomial.X t * z k ![Pi.single t 1])) =
      sample F ![⟨k,t⟩]) : p = ∑ k ∈ Finset.univ.erase 2, polyPair T k (z k) := by
  apply torus_injective
  let G := logGradient T 2 torusVariables
  have hh : evalOne F G = polynomialTorus p := by
    rw [evalOne_apply]
    have h := DFunLike.congr_fun hp (fun j => Fin.elim0 j)
    change F (Fin.cons G (fun j => Fin.elim0 j)) = polynomialTorus p at h
    convert h using 2
    funext j; fin_cases j; rfl
  have expand : evalOne F G = ∑ s, G s * sample F ![s] := by
    have h : G = ∑ s, G s • Pi.single s (1 : HomTorus d) := by funext j; simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [h,map_sum]
    simp only [map_smul,sample_one,smul_eq_mul]
  rw [← hh,expand,Fintype.sum_sigma,map_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ (2 : Fin 3))]
  simp only [omitted_sample F P hF,mul_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [polyPair,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← he k (Finset.mem_erase.mp hk).1 t,map_mul,rename_X,map_mul,torus_X]
  have hg : polynomialTorus (contractPoly T (polyGraph T) k t) =
      contractAt T (homogeneousGraph T 2 torusVariables) k t := by
    rw [torus_aeval,aeval_contract]
    simp only [← torus_aeval,torus_graph]
  rw [map_mul,hg]
  change (_ * (↑(torusVariables (⟨k,t⟩ : TupleCoord d))⁻¹ : HomTorus d)) * ((torusVariables ⟨k,t⟩ : HomTorus d) * _) = _
  rw [mul_assoc, ← mul_assoc (↑(torusVariables (⟨k,t⟩ : TupleCoord d))⁻¹ : HomTorus d), Units.inv_mul,one_mul,mul_comm]

end Pairing

section Finish

open Arxiv260522118 Arxiv260522118Geom Arxiv260522118Lift OMA.S_arxiv_2605_22118 MvPolynomial
variable {d : Fin 3 → ℕ} [Nontrivial (Fin (d 0))] [Nontrivial (Fin (d 1))]

theorem descend (T : Tensor d) (h : SimpleCharts T 2) (P : Index d) : EulerDescent T 2 := by
  intro p hp hm
  obtain ⟨F,hF,hg⟩ := global_form T h P p hp hm
  have forms (k : Fin 3) : ∃ z : EulerOne k d, k ≠ 2 →
      boundary MvPolynomial.X z = 0 ∧ (∀ v, (z v).IsHomogeneous 1) ∧
        ∀ t, polynomialTorus (rename (Sigma.mk k) (MvPolynomial.X t * z ![Pi.single t 1])) = sample F ![⟨k,t⟩] := by
    by_cases hk : k = 2
    · exact ⟨0,fun h => (h hk).elim⟩
    obtain ⟨z,hz⟩ := global_euler_component F P hF k hk
    exact ⟨z,fun _ => hz⟩
  choose z hz using forms
  refine ⟨P,z,fun k hk => (hz k hk).1,fun k hk => (hz k hk).2.1,?_⟩
  rw [polynomial_identity T p P F (hF (P 0) (P 1)).1 hg z (fun k hk => (hz k hk).2.2), map_sum]
  exact Finset.sum_congr rfl fun k hk => chart_pair T P k (Finset.mem_erase.mp hk).1 _

end Finish

end Arxiv260522118Glue

theorem Arxiv260522118Lift.eulerDescent_of_simpleCharts (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (T : OMA.S_arxiv_2605_22118.Tensor (OMA.S_arxiv_2605_22118.format a b))
    (h : Arxiv260522118Geom.SimpleCharts T 2) :
    Arxiv260522118Lift.EulerDescent T 2 := by
  let d := OMA.S_arxiv_2605_22118.format a b
  have : Nontrivial (Fin (d 0)) := Fin.nontrivial_iff_two_le.mpr (show 1 < a+1 by omega)
  have : Nontrivial (Fin (d 1)) := Fin.nontrivial_iff_two_le.mpr (show 1 < b+1 by omega)
  let P : OMA.S_arxiv_2605_22118.Index d := Arxiv260522118Glue.pickPivot
    (⟨0,show 0 < a+1 by omega⟩ : Fin (d 0)) (⟨0,show 0 < b+1 by omega⟩ : Fin (d 1))
    (⟨0,show 0 < a+b+2 by omega⟩ : Fin (d 2))
  exact Arxiv260522118Glue.descend (d := d) T h P

/-! ### Final theorem assembly -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_22118.main := by
  intro a b ha hb
  have heq : Arxiv260522118.Generically (fun T : OMA.S_arxiv_2605_22118.Tensor
      (OMA.S_arxiv_2605_22118.format a b) => Arxiv260522118.ProjectedEquationsComplete T 2) :=
    Arxiv260522118Geom.generic_complete_of_chart_lifting a b
      (Arxiv260522118Geom.generic_simpleCharts a b ha hb)
      (fun T hT => Arxiv260522118Lift.chartLifting_of_eulerDescent T 2
        (Arxiv260522118Lift.eulerDescent_of_simpleCharts a b ha hb T hT))
  exact Arxiv260522118.of_projected_equations heq
    (Arxiv260522118.generic_projectionDefect a b ha hb)
