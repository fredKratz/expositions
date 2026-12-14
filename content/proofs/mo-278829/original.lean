import OMAStatements.S_mo_278829

/-!
# A decreasing-prefix construction and the converse

Source: https://mathoverflow.net/questions/278829 (Oleg).
Taras Banakh's comments suggest looking at a probability on a power set
and also discuss the Lipschitz formulation. We treat the two estimates
directly, without invoking transport duality or a gluing theorem.

The alphabet carries a well-order and a probability giving every bounded
initial segment mass zero. At the first failure of strict descent the code
reveals the entire path. The resulting prefix metric makes every point
isolated, and a Cauchy sequence must stabilize because no path descends
forever. Sampling coordinates from last to first gives decreasing prefixes
almost surely. Cutting a longer sample produces the shorter law.

For the converse we partition a general metric space at each scale by
the first covering ball in a well-order. In the absence of a diffuse
power-set probability, finite subfamilies capture arbitrarily high mass.
Transport then gives uniform tightness for a Cauchy sequence. Prokhorov
compactness applied both to the sequence and to its transport plans
gives convergence, even for an unbounded base metric.
-/

open MeasureTheory Filter Topology Set OMA.S_mo_278829
open scoped ENNReal NNReal
noncomputable section
namespace Descending

structure Path (A : Type) where
  x : ℕ → A

variable {A : Type} [LinearOrder A] [WellFoundedLT A]

def code (p : Path A) (i : ℕ) : A × Option (ℕ → A) :=
  (p.x i, if p.x (i+1) < p.x i then none else some p.x)

omit [WellFoundedLT A] in
theorem inj : Function.Injective (code (A := A)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg Path.mk (funext fun i => congrArg Prod.fst (congrFun h i))

instance : MetricSpace (Path A) :=
  letI : TopologicalSpace (A × Option (ℕ → A)) := ⊥
  letI : DiscreteTopology (A × Option (ℕ → A)) := ⟨rfl⟩
  MetricSpace.induced code inj PiNat.metricSpace

theorem off (x : ℕ → A) : ∃ i, ¬ x (i+1) < x i := by
  obtain ⟨_, ⟨i,rfl⟩, h⟩ := wellFounded_lt.has_min (range x) (range_nonempty x)
  exact ⟨i, h _ (mem_range_self (i+1))⟩

omit [WellFoundedLT A] in
theorem isolate (p q : Path A) (i : ℕ) (hi : ¬ p.x (i+1) < p.x i)
    (h : dist p q < (1/2 : ℝ)^i) : p = q := by
  have e : code p i = code q i := PiNat.apply_eq_of_dist_lt
    (x := code p) (y := code q) h le_rfl
  have h' := congrArg Prod.snd e
  simp only [code, hi, if_false] at h'
  split at h'
  · contradiction
  · exact inj (by unfold code; rw [Option.some.inj h'])

instance : DiscreteTopology (Path A) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro p
  obtain ⟨i,hi⟩ := off p.x
  refine Metric.isOpen_iff.mpr ?_
  rintro _ rfl
  refine ⟨(1/2)^i, by positivity, fun q h => ?_⟩
  exact (isolate _ q i hi (by rw [dist_comm]; exact h)).symm

instance : CompleteSpace (Path A) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc := Metric.cauchySeq_iff.mp hu
  choose N hn using fun i : ℕ => hc ((1/2)^i) (by positivity)
  let x := fun i => (u (N i)).x i
  have he (i m : ℕ) (hm : N i ≤ m) : (u m).x i = x i :=
    congrArg Prod.fst (PiNat.apply_eq_of_dist_lt (x := code (u m))
      (y := code (u (N i))) (hn i m hm _ le_rfl) le_rfl)
  obtain ⟨i,hi⟩ := off x
  let k := max (N i) (N (i+1))
  have hk : ¬ (u k).x (i+1) < (u k).x i := by
    rw [he _ _ (le_max_right _ _), he _ _ (le_max_left _ _)]
    exact hi
  refine ⟨u k, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (N i)] with m hm
  exact isolate _ _ i hk (hn i k (le_max_left _ _) m hm)

instance : MeasurableSpace (Path A) := ⊤
instance : BorelSpace (Path A) := ⟨borel_eq_top_of_discrete.symm⟩

variable [MeasurableSpace A] [DiscreteMeasurableSpace A]
variable (ρ : Measure A) [IsProbabilityMeasure ρ] (b : A)

def put (n : ℕ) (a : A) (p : Path A) : Path A := ⟨Function.update p.x n a⟩

def cut (b : A) (n : ℕ) (p : Path A) : Path A := ⟨fun i => if i < n then p.x i else b⟩

/-- The new last coordinate is sampled in the outer integral. -/
def law : ℕ → Measure (Path A)
  | 0 => Measure.dirac ⟨fun _ => b⟩
  | n+1 => ρ.bind fun a => (law n).map (put n a)

instance prob (n : ℕ) : IsProbabilityMeasure (law ρ b n) := by
  induction n with
  | zero => rw [law]; infer_instance
  | succ n ih =>
    constructor
    rw [law, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [Measure.map_apply Measurable.of_discrete]

omit [LinearOrder A] [WellFoundedLT A] [IsProbabilityMeasure ρ] in
theorem step {n : ℕ} {P : Path A → Prop}
    (h : ∀ᵐ a ∂ρ, ∀ᵐ p ∂law ρ b n, P (put n a p)) :
    ∀ᵐ p ∂law ρ b (n+1), P p := by
  rw [ae_iff, law, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h] with a ha
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact ae_iff.mp ha

omit [WellFoundedLT A] [IsProbabilityMeasure ρ] in
theorem last (n : ℕ) (a : A) (hρ : ∀ a, ∀ᵐ t ∂ρ, a < t) :
    ∀ᵐ p ∂law ρ b (n+1), a < p.x n := by
  apply step
  filter_upwards [hρ a] with t ht
  exact Eventually.of_forall fun p => by simpa [put] using ht

omit [WellFoundedLT A] [IsProbabilityMeasure ρ] in
theorem good (n : ℕ) (hρ : ∀ a, ∀ᵐ t ∂ρ, a < t) :
    ∀ᵐ p ∂law ρ b n, ∀ i, i+1 < n → p.x (i+1) < p.x i := by
  induction n with
  | zero => exact Eventually.of_forall fun _ i hi => by omega
  | succ n ih =>
    apply step
    refine Eventually.of_forall fun a => ?_
    cases n with
    | zero => exact Eventually.of_forall fun _ i hi => by omega
    | succ n =>
      filter_upwards [ih, last ρ b n a hρ] with p hp ha
      intro i hi
      by_cases e : i = n
      · subst i
        simpa [put] using ha
      · simpa [put, Function.update_of_ne (show i+1 ≠ n+1 by omega),
          Function.update_of_ne (show i ≠ n+1 by omega)] using hp i (by omega)

theorem project (k n : ℕ) (h : k ≤ n) :
    (law ρ b n).map (cut b k) = law ρ b k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    rw [law, Measure.map_dirac]
    rfl
  | succ n ih =>
    have e (k : ℕ) (hk : k ≤ n) (a : A) :
        cut b k ∘ put n a = cut b k := by
      funext p
      apply congrArg Path.mk
      funext i
      by_cases hi : i < k
      · simp [put, hi, Function.update_of_ne (show i ≠ n by omega)]
      · simp [hi]
    by_cases hk : k ≤ n
    · ext s hs
      rw [law, Measure.map_apply Measurable.of_discrete hs,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
      have he (a : A) : ((law ρ b n).map (put n a)) (cut b k ⁻¹' s) = law ρ b k s := by
        rw [← Measure.map_apply (f := cut b k) Measurable.of_discrete hs,
          Measure.map_map Measurable.of_discrete Measurable.of_discrete, e k hk, ih k hk]
      simp_rw [he]
      simp
    · have : k = n+1 := by omega
      subst k
      have he (a : A) : cut b (n+1) ∘ put n a = put n a ∘ cut b n := by
        funext p
        apply congrArg Path.mk
        funext i
        by_cases hi : i = n
        · subst i; simp [put]
        · simp [put, cut, Function.update_of_ne hi, show i < n+1 ↔ i < n by omega]
      ext s hs
      rw [law, Measure.map_apply Measurable.of_discrete hs,
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
        Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
      apply lintegral_congr
      intro a
      rw [← Measure.map_apply (f := cut b (n+1)) Measurable.of_discrete hs,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete, he,
        ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ih n le_rfl]

omit [WellFoundedLT A] [MeasurableSpace A] [DiscreteMeasurableSpace A] in
theorem closeCuts (k m n : ℕ) (hm : k < m) (hn : k < n) (p : Path A)
    (hp : ∀ i, i+1 < max m n → p.x (i+1) < p.x i) :
    dist (cut b m p) (cut b n p) ≤ (1/2)^k := by
  change PiNat.dist.dist (code (cut b m p)) (code (cut b n p)) ≤ _
  apply PiNat.mem_cylinder_iff_dist_le.mp
  apply PiNat.mem_cylinder_iff.mpr
  intro i hi
  have h := hp i (by omega)
  simp [code, cut, show i < m by omega, show i < n by omega,
    show i+1 < m by omega, show i+1 < n by omega, h]

theorem upper (hρ : ∀ a, ∀ᵐ t ∂ρ, a < t) (k m n : ℕ) (hm : k < m) (hn : k < n) :
    W (law ρ b m) (law ρ b n) ≤ ENNReal.ofReal ((1/2)^k) := by
  let : MeasurableSpace (Path A × Path A) := borel _
  have : BorelSpace (Path A × Path A) := ⟨rfl⟩
  have : DiscreteMeasurableSpace (Path A × Path A) :=
    ⟨fun s => (isOpen_discrete s).measurableSet⟩
  let f := fun p : Path A => (cut b m p, cut b n p)
  let τ := law ρ b (max m n)
  have hf : Measurable f := Measurable.of_discrete
  unfold W
  refine iInf_le_of_le (τ.map f) (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
  · rw [Measure.map_map Measurable.of_discrete hf]
    exact project ρ b m _ (le_max_left _ _)
  · rw [Measure.map_map Measurable.of_discrete hf]
    exact project ρ b n _ (le_max_right _ _)
  · rw [lintegral_map Measurable.of_discrete hf]
    calc
      _ ≤ ∫⁻ _p, ENNReal.ofReal ((1/2)^k) ∂τ := by
        apply lintegral_mono_ae
        filter_upwards [good ρ b (max m n) hρ] with p hp
        apply ENNReal.ofReal_le_ofReal
        exact closeCuts b k m n hm hn p hp
      _ = _ := by simp [τ]

omit [IsProbabilityMeasure ρ] in
theorem lower (hρ : ∀ a, ∀ᵐ t ∂ρ, a < t) (ν : Measure (Path A)) (i n : ℕ)
    (hi : i+1 < n) :
    ENNReal.ofReal ((1/2)^i) * ν {p | ¬ p.x (i+1) < p.x i} ≤ W (law ρ b n) ν := by
  let : MeasurableSpace (Path A × Path A) := borel _
  have : BorelSpace (Path A × Path A) := ⟨rfl⟩
  have : DiscreteMeasurableSpace (Path A × Path A) :=
    ⟨fun s => (isOpen_discrete s).measurableSet⟩
  let S : Set (Path A) := {p | ¬ p.x (i+1) < p.x i}
  let c := ENNReal.ofReal ((1/2)^i)
  unfold W
  refine le_iInf fun π => le_iInf fun h₁ => le_iInf fun h₂ => ?_
  have hg : ∀ᵐ z ∂π, z.1.x (i+1) < z.1.x i := by
    have h : ∀ᵐ p ∂π.map Prod.fst, p.x (i+1) < p.x i := by
      rw [h₁]
      filter_upwards [good ρ b n hρ] with p hp using hp i hi
    exact (ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete).mp h
  change c * ν S ≤ _
  rw [← h₂, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    ← setLIntegral_const, ← lintegral_indicator MeasurableSet.of_discrete]
  apply lintegral_mono_ae
  filter_upwards [hg] with z hz
  by_cases e : z.2 ∈ S
  · rw [Set.indicator_of_mem (show z ∈ Prod.snd ⁻¹' S from e)]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_comm]
    exact le_of_not_gt fun h => e (by rw [isolate z.2 z.1 i e h]; exact hz)
  · rw [Set.indicator_of_notMem (show z ∉ Prod.snd ⁻¹' S from e)]
    exact zero_le

include b in
theorem dual (hρ : ∀ a, ∀ᵐ t ∂ρ, a < t) : DualFails (Path A) := by
  refine ⟨law ρ b, prob ρ b, ?_, ?_⟩
  · intro ε hε
    obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).eventually (gt_mem_nhds hε)).exists
    refine ⟨k+1, fun m hm n hn f hf => ?_⟩
    let τ := law ρ b (max m n)
    have eq (i : ℕ) (hi : i ≤ max m n) :
        (∫ p, f p ∂law ρ b i) = ∫ p, f (cut b i p) ∂τ := by
      rw [← project ρ b i _ hi, integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    have hi (i : ℕ) : Integrable (fun p => f (cut b i p)) τ := by
      let q : Path A := ⟨fun _ => b⟩
      apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (1 + |f q|)
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs]
      have h : |f (cut b i p) - f q| ≤ 1 :=
        (hf _ _).trans (PiNat.dist_le_one (code (cut b i p)) (code q))
      exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)
    rw [eq m (le_max_left _ _), eq n (le_max_right _ _), ← integral_sub (hi m) (hi n)]
    apply lt_of_le_of_lt _ hk
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (1/2)^k) ?_).trans (by simp [τ])
    filter_upwards [good ρ b (max m n) hρ] with p hp
    rw [Real.norm_eq_abs]
    apply (hf _ _).trans
    exact closeCuts b k m n hm hn p hp
  · rintro ⟨ν,hν,ht⟩
    have H : ∀ᵐ p ∂ν, ∀ i, p.x (i+1) < p.x i := by
      refine ae_all_iff.mpr fun i => ae_iff.mpr ?_
      let S : Set (Path A) := {p | ¬ p.x (i+1) < p.x i}
      let c : ℝ := (1/2)^i
      have hc : 0 < c := by unfold c; positivity
      let f := S.indicator (fun _ => c)
      have hl (x y : Path A) : |f x - f y| ≤ dist x y := by
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp [f,hx,hy]
        · simp only [f,indicator_of_mem hx,indicator_of_notMem hy,sub_zero,abs_of_pos hc]
          exact le_of_not_gt fun e => hy ((isolate x y i hx e) ▸ hx)
        · simp only [f,indicator_of_notMem hx,indicator_of_mem hy,zero_sub,abs_neg,abs_of_pos hc]
          rw [dist_comm]
          exact le_of_not_gt fun e => hx ((isolate y x i hy e) ▸ hy)
        · simp [f,hx,hy]
      have hz : (∫ p, f p ∂ν) = 0 := by
        apply tendsto_nhds_unique (ht f hl)
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (i+2)] with n hn
        rw [← integral_zero (α := Path A) (G := ℝ) (μ := law ρ b n)]
        apply integral_congr_ae
        filter_upwards [good ρ b n hρ] with p hp
        exact (indicator_of_notMem (show p ∉ S from fun h => h (hp i hn)) _).symm
      unfold f at hz
      rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul] at hz
      have hzero : (ν S).toReal = 0 := (mul_eq_zero.mp hz).resolve_right hc.ne'
      change ν S = 0
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν S), hzero, ENNReal.ofReal_zero]
    obtain ⟨p,hp⟩ := H.exists
    obtain ⟨i,hi⟩ := off p.x
    exact hi (hp i)

include b in
theorem build (hρ : ∀ a, ∀ᵐ t ∂ρ, a < t) : ExampleExists := by
  refine ⟨Path A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    fun x y => PiNat.dist_le_one (code x) (code y), dual ρ b hρ, law ρ b, prob ρ b, ?_, ?_⟩
  · intro hs
    obtain ⟨s,hc,hd⟩ := TopologicalSpace.exists_countable_dense (Path A)
    have hu := hd.closure_eq
    rw [(isClosed_discrete s).closure_eq] at hu
    rw [hu] at hc
    have : Countable (Path A) := countable_univ_iff.mp hc
    have hall : ∀ᵐ t ∂ρ, ∀ p : Path A, p.x 0 < t :=
      ae_all_iff.mpr fun p => hρ (p.x 0)
    obtain ⟨t,ht⟩ := hall.exists
    exact (lt_irrefl t) (ht ⟨fun _ => t⟩)
  · intro ε hε
    have ht := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num))
    rw [ENNReal.ofReal_zero] at ht
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact ⟨k+1, fun m hm n hn => (upper ρ b hρ k m n hm hn).trans_lt hk⟩
  · rintro ⟨ν,hν,ht⟩
    have H : ∀ᵐ p ∂ν, ∀ i, p.x (i+1) < p.x i := by
      refine ae_all_iff.mpr fun i => ae_iff.mpr ?_
      have h := ge_of_tendsto ht (eventually_atTop.2
        ⟨i+2, fun n hn => lower ρ b hρ ν i n hn⟩)
      exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp h)).resolve_left (by positivity)
    obtain ⟨p,hp⟩ := H.exists
    obtain ⟨i,hi⟩ := off p.x
    exact hi (hp i)

end Descending

open ProbabilityTheory
theorem fromDiffuse (A : Type) [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (hμ : ∀ a, μ {a} = 0) : ExampleExists := by
  obtain ⟨o,hw⟩ := exists_wellFoundedLT A
  by_cases h : ∃ x, μ (Iic x) ≠ 0
  · obtain ⟨a,ha,hmin⟩ := wellFounded_lt.has_min {x | μ (Iic x) ≠ 0} h
    have hm : μ (Iio a) ≠ 0 := by
      intro e
      exact ha (by rw [← Iio_union_right]; exact measure_union_null e (hμ a))
    let ρ := cond μ (Iio a)
    have : IsProbabilityMeasure ρ := cond_isProbabilityMeasure hm
    obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hm
    let f : A → ↥(Iio a) := fun t => if ht : t < a then ⟨t,ht⟩ else ⟨x,hx⟩
    have : DiscreteMeasurableSpace ↥(Iio a) :=
      ⟨fun s => ⟨Subtype.val '' s, MeasurableSet.of_discrete,
        Set.preimage_image_eq _ Subtype.val_injective⟩⟩
    have : IsProbabilityMeasure (ρ.map f) := Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
    apply Descending.build (ρ.map f) ⟨x,hx⟩
    intro b
    rw [ae_iff, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      show ρ = cond μ (Iio a) from rfl, cond_apply MeasurableSet.of_discrete]
    have he : μ (Iic b.val) = 0 := by
      by_contra hn
      exact hmin b.val hn b.property
    apply mul_eq_zero_of_right
    apply measure_mono_null _ he
    rintro t ⟨ht,ht'⟩
    change ¬ b < f t at ht'
    simp only [f, dif_pos (show t < a from ht)] at ht'
    exact le_of_not_gt (show ¬ b.val < t from ht')
  · push Not at h
    obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (show μ univ ≠ 0 by simp)
    apply Descending.build μ x
    intro a
    simpa [ae_iff, not_lt, Iic] using h a

section Necessity

variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A small-mesh partition measurable even for arbitrary unions of cells. -/
theorem mesh {r : ℝ} (hr : 0 < r) :
    ∃ f : E → E, (∀ x, dist x (f x) < r) ∧ ∀ S : Set E, MeasurableSet (f ⁻¹' S) := by
  obtain ⟨o, hw⟩ := exists_wellFoundedLT E
  choose f hf hmin using fun x : E =>
    wellFounded_lt.has_min (Metric.ball x r) (Metric.nonempty_ball.mpr hr)
  have hd (x) : dist x (f x) < r := by rw [dist_comm]; exact hf x
  refine ⟨f,hd,fun S => ?_⟩
  let F := fun t : ℝ => {x | f x ∈ S ∧ dist x (f x) ≤ t}
  have hc (t : ℝ) (ht : t < r) : IsClosed (F t) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hl : ∀ᶠ y in 𝓝 x, dist y x < r - t :=
      Metric.ball_mem_nhds _ (sub_pos.mpr ht)
    have hu : ∀ᶠ y in 𝓝 x, dist y (f x) < r :=
      Metric.isOpen_ball.mem_nhds (hd x)
    have hv : ∀ᶠ y in 𝓝 x, f x ∈ S → t < dist y (f x) := by
      by_cases h : f x ∈ S
      · have e : t < dist x (f x) := lt_of_not_ge fun he => hx ⟨h,he⟩
        filter_upwards [(continuous_id.dist (continuous_const (y := f x))).continuousAt
          (lt_mem_nhds e)] with y hy using fun _ => hy
      · exact Eventually.of_forall fun _ h' => False.elim (h h')
    filter_upwards [hl,hu,hv] with y h₁ h₂ h₃
    rintro ⟨hy,hy'⟩
    have eq : f y = f x := by
      apply le_antisymm
      · exact le_of_not_gt (hmin y (f x) (by rw [Metric.mem_ball,dist_comm]; exact h₂))
      · apply le_of_not_gt
        apply hmin x
        rw [Metric.mem_ball, dist_comm]
        have d := dist_triangle x y (f y)
        rw [dist_comm y x] at h₁
        linarith
    rw [eq] at hy hy'
    exact (h₃ hy).not_ge hy'
  have e : f ⁻¹' S = ⋃ q : {q : ℚ // (q : ℝ) < r}, F q.val := by
    ext x
    constructor
    · intro h
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (hd x)
      exact mem_iUnion.mpr ⟨⟨q,hq'⟩,h,hq.le⟩
    · intro h
      obtain ⟨q,hq⟩ := mem_iUnion.mp h
      exact hq.1
  rw [e]
  exact MeasurableSet.iUnion fun q => (hc _ q.property).measurableSet

theorem finiteMass {A : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (h : ¬ DiffuseExists) (μ : Measure A) [IsProbabilityMeasure μ] (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ s : Set A, s.Finite ∧ μ sᶜ ≤ ε := by
  let S := {a : A | 0 < μ {a}}
  have hc : S.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (As := fun a => {a}) (fun _ => MeasurableSet.of_discrete)
    (fun a b hab => by simpa using hab)
  have hn : μ Sᶜ = 0 := by
    by_contra ne
    refine h ⟨A, inferInstance, inferInstance, cond μ Sᶜ, cond_isProbabilityMeasure ne, fun a => ?_⟩
    rw [cond_apply MeasurableSet.of_discrete]
    apply mul_eq_zero_of_right
    by_cases ha : a ∈ S
    · rw [Set.inter_singleton_of_notMem (by simpa using ha), measure_empty]
    · exact measure_mono_null inter_subset_right (nonpos_iff_eq_zero.mp (not_lt.mp ha))
  obtain ⟨f,hf⟩ := hc.exists_eq_range (show S.Nonempty from by
    by_contra! he
    simp [he] at hn)
  let t (n : ℕ) := f '' Set.Iic n
  have ht : Antitone fun n => (t n)ᶜ :=
    fun _ _ hle => compl_subset_compl.mpr (image_mono (Iic_subset_Iic.mpr hle))
  have he : (⋂ n, (t n)ᶜ) = Sᶜ := by
    rw [← compl_iUnion, hf]
    congr 1
    exact Subset.antisymm (iUnion_subset fun _ => image_subset_range _ _)
      (by rintro _ ⟨n,rfl⟩; exact mem_iUnion.mpr ⟨n,n,mem_Iic.mpr le_rfl,rfl⟩)
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun n => MeasurableSet.of_discrete.nullMeasurableSet) ht
    (by exact ⟨0, measure_ne_top _ _⟩)
  rw [he,hn] at lim
  obtain ⟨n,h₁⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  exact ⟨t n, (finite_Iic n).image f, le_of_lt h₁⟩

open Metric

theorem oneNet (h : ¬ DiffuseExists) (μ : Measure E) [IsProbabilityMeasure μ]
    (r : ℝ) (hr : 0 < r) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ s : Set E, s.Finite ∧ μ (⋃ x ∈ s, ball x r)ᶜ ≤ ε := by
  obtain ⟨f,hf,hm⟩ := mesh (E := E) hr
  have H : ∃ s : Set E, s.Finite ∧ μ (f ⁻¹' sᶜ) ≤ ε := by
    let m := (inferInstance : MeasurableSpace E)
    let : MeasurableSpace E := ⊤
    have : DiscreteMeasurableSpace E := ⟨fun _ => trivial⟩
    have hfm : @Measurable E E m ⊤ f := fun s _ => hm s
    have := Measure.isProbabilityMeasure_map (μ := μ) hfm.aemeasurable
    obtain ⟨s,hs,h'⟩ := finiteMass h (@Measure.map E E m ⊤ f μ) ε hε
    rw [@Measure.map_apply E E m ⊤ μ f hfm _ MeasurableSet.of_discrete] at h'
    exact ⟨s,hs,h'⟩
  obtain ⟨s,hs,h'⟩ := H
  refine ⟨s,hs, le_trans (measure_mono ?_) h'⟩
  exact fun x hx e => hx (mem_iUnion₂.mpr ⟨f x,e,hf x⟩)

section Plans

local instance prodBorel : MeasurableSpace (E × E) := borel _
local instance prodBS : BorelSpace (E × E) := ⟨rfl⟩

def cost (z : E × E) := ENNReal.ofReal (dist z.1 z.2)

omit [BorelSpace E] in
theorem plan {μ ν : Measure E} {ε : ℝ≥0∞} (h : W μ ν < ε) :
    ∃ π : Measure (E × E), π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      (∫⁻ z, cost z ∂π) < ε := by
  unfold W at h
  simp only [iInf_lt_iff] at h
  obtain ⟨π,h₁,h₂,h₃⟩ := h
  exact ⟨π,h₁,h₂,h₃⟩

theorem enlarge {μ ν : Measure E} {ε : ℝ≥0∞} {s : Set E} {r : ℝ} (hr : 0 < r)
    (hν : ν (⋃ x ∈ s, ball x r)ᶜ ≤ ε/2)
    (h : W μ ν < ENNReal.ofReal r * (ε/2)) :
    μ (⋃ x ∈ s, ball x (r+r))ᶜ ≤ ε := by
  obtain ⟨π,h₁,h₂,hπ⟩ := plan h
  let c := ENNReal.ofReal r
  have hc : 0 < c := ENNReal.ofReal_pos.mpr hr
  let S := (⋃ x ∈ s, ball x r)ᶜ
  let T := (⋃ x ∈ s, ball x (r+r))ᶜ
  have hs : MeasurableSet S := (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet.compl
  have ht : MeasurableSet T := (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet.compl
  have mf : Measurable (@Prod.fst E E) := continuous_fst.measurable
  have mg : Measurable (@Prod.snd E E) := continuous_snd.measurable
  apply (ENNReal.mul_le_mul_iff_right hc.ne' ENNReal.ofReal_ne_top).mp
  calc
    c * μ T ≤ (∫⁻ z, cost z ∂π) + c * ν S := by
      rw [← h₁, ← h₂, Measure.map_apply mf ht, Measure.map_apply mg hs,
        ← setLIntegral_const, ← setLIntegral_const, ← lintegral_indicator (ht.preimage mf),
        ← lintegral_indicator (hs.preimage mg), ← lintegral_add_right _ (measurable_const.indicator (hs.preimage mg))]
      apply lintegral_mono
      intro z
      dsimp only
      by_cases hz : z.1 ∈ T
      · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' T from hz)]
        by_cases hy : z.2 ∈ S
        · rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' S from hy)]
          exact le_add_self
        apply le_add_right
        apply ENNReal.ofReal_le_ofReal
        apply le_of_not_gt
        intro hd
        obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (not_not.mp hy)
        exact hz (mem_iUnion₂.mpr ⟨x,hx, (dist_triangle _ _ _).trans_lt (add_lt_add hd
          (show dist z.2 x < r from hx'))⟩)
      · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' T from hz)]
        exact zero_le
    _ ≤ c * (ε/2) + c * (ε/2) := add_le_add hπ.le (mul_le_mul_right hν _)
    _ = _ := by rw [← mul_add, ENNReal.add_halves]

def WC (μ : ℕ → Measure E) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, W (μ m) (μ n) < ε

theorem uniformNet (h : ¬ DiffuseExists) (μ : ℕ → Measure E)
    [∀ n, IsProbabilityMeasure (μ n)] (hc : WC μ)
    (r : ℝ) (hr : 0 < r) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ s : Set E, s.Finite ∧ ∀ n, μ n (⋃ x ∈ s, closedBall x r)ᶜ ≤ ε := by
  have hp := ENNReal.half_pos hε.ne'
  have hr' := half_pos hr
  choose t ht hm using fun n => oneNet h (μ n) (r/2) hr' _ hp
  obtain ⟨N,hN⟩ := hc (ENNReal.ofReal (r/2) * (ε/2)) (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hr').ne' hp.ne')
  refine ⟨⋃ i ∈ Iic N, t i, (finite_Iic N).biUnion (fun i _ => ht i), fun n => ?_⟩
  have sub (i : ℕ) (hi : i ≤ N) (a : ℝ) (ha : a ≤ r) :
      (⋃ x ∈ t i, ball x a) ⊆ ⋃ x ∈ ⋃ j ∈ Iic N, t j, closedBall x r := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨x,mem_iUnion₂.mpr ⟨i,hi,hx⟩,(mem_ball.mp hxy).le.trans ha⟩
  rcases le_total n N with hn|hn
  · exact (measure_mono (compl_subset_compl.mpr (sub n hn _ (half_le_self hr.le)))).trans
      ((hm n).trans (ENNReal.half_le_self))
  · exact (measure_mono (compl_subset_compl.mpr (sub N le_rfl _ (show r/2 + r/2 ≤ r by linarith)))).trans
      (enlarge hr' (hm N) (hN n hn N le_rfl))

theorem tight [CompleteSpace E] (h : ¬ DiffuseExists) (μ : ℕ → Measure E)
    [∀ n, IsProbabilityMeasure (μ n)] (hc : WC μ) : IsTightMeasureSet (range μ) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose s hs hb using fun n => uniformNet h μ hc ((1/2)^n) (by positivity) (δ n) (hδ n)
  let F (n : ℕ) := ⋃ x ∈ s n, closedBall x ((1/2)^n)
  refine ⟨⋂ n, F n, ?_, ?_⟩
  · have hf : IsClosed (⋂ n, F n) := isClosed_iInter fun n =>
      (hs n).isClosed_biUnion (fun _ _ => isClosed_closedBall)
    apply TotallyBounded.isCompact_of_isClosed _ hf
    apply Metric.totallyBounded_iff.mpr
    intro r hr
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).eventually (gt_mem_nhds hr)).exists
    refine ⟨s n, hs n, (iInter_subset F n).trans ?_⟩
    exact iUnion₂_mono fun _ _ => closedBall_subset_ball hn
  · rintro _ ⟨m,rfl⟩
    rw [compl_iInter]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun i => hb i m)).trans hsum.le)

theorem weakLimit {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X)
    (h : IsTightMeasureSet (range fun n => (μ n : Measure X))) :
    ∃ ν, Tendsto μ (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 ν) := by
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply h.subset
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact mem_range_self n
  obtain ⟨ν,_,hv⟩ := hc.ultrafilter_le_nhds ((Ultrafilter.of atTop).map μ)
    (by rw [Ultrafilter.coe_map,le_principal_iff]; exact (show ∀ᶠ n in (Ultrafilter.of atTop : Ultrafilter ℕ), μ n ∈ closure (range μ) from
      Eventually.of_forall fun n => subset_closure (mem_range_self n)))
  exact ⟨ν,hv⟩


omit [MeasurableSpace E] [BorelSpace E] in
/-- Lower semicontinuity by bounded continuous truncations. -/
theorem limCost (π : ℕ → ProbabilityMeasure (E × E)) (γ : ProbabilityMeasure (E × E))
    {ε : ℝ≥0∞} (ht : Tendsto π (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 γ))
    (hb : ∀ n, (∫⁻ z, cost z ∂(π n : Measure (E × E))) ≤ ε) :
    (∫⁻ z, cost z ∂(γ : Measure (E × E))) ≤ ε := by
  let f (n : ℕ) (z : E × E) := min (n : ℝ≥0) (nndist z.1 z.2)
  have hf (n : ℕ) : Continuous (f n) := continuous_const.min (continuous_fst.nndist continuous_snd)
  let g (n : ℕ) := BoundedContinuousFunction.mkOfBound ⟨f n,hf n⟩ n (by
    intro x y
    change dist (f n x) (f n y) ≤ _
    rw [NNReal.dist_eq, abs_le]
    have hx : (f n x : ℝ) ≤ n := by simp [f]
    have hy : (f n y : ℝ) ≤ n := by simp [f]
    constructor <;> linarith [(f n x).coe_nonneg, (f n y).coe_nonneg])
  have le (n : ℕ) (z : E × E) : (f n z : ℝ≥0∞) ≤ cost z := by
    simp [cost,f, ← coe_nndist, ENNReal.ofReal_coe_nnreal]
  have he (z : E × E) : cost z = ⨆ n, (f n z : ℝ≥0∞) := by
    refine le_antisymm ?_ (iSup_le fun n => le n z)
    obtain ⟨n,hn⟩ := exists_nat_gt (nndist z.1 z.2)
    apply le_iSup_of_le n
    simp [cost,f,min_eq_right hn.le, ← coe_nndist, ENNReal.ofReal_coe_nnreal]
  simp_rw [he]
  rw [lintegral_iSup (fun n => (hf n).measurable.coe_nnreal_ennreal)
    (by intro m n h z; exact ENNReal.coe_le_coe.mpr (min_le_min (by exact_mod_cast h) le_rfl))]
  refine iSup_le fun n => le_of_tendsto
    (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp ht (g n)) ?_
  exact Eventually.of_forall fun i => (lintegral_mono (le n)).trans (hb i)

theorem tightPlans (π : ℕ → Measure (E × E)) (μ : ℕ → Measure E)
    (h : IsTightMeasureSet (range μ)) (hf : ∀ i, (π i).map Prod.fst ∈ range μ)
    (hg : ∀ i, (π i).map Prod.snd ∈ range μ) : IsTightMeasureSet (range π) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨K,hK,hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h
    (ε/2) (ENNReal.half_pos hε.ne')
  refine ⟨K ×ˢ K,hK.prod hK,?_⟩
  rintro _ ⟨n,rfl⟩
  have h₁ := hb _ (hf n)
  have h₂ := hb _ (hg n)
  rw [Measure.map_apply continuous_fst.measurable hK.isClosed.measurableSet.compl] at h₁
  rw [Measure.map_apply continuous_snd.measurable hK.isClosed.measurableSet.compl] at h₂
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add h₁ h₂).trans (ENNReal.add_halves ε).le))
  intro z hz
  exact or_iff_not_imp_left.mpr fun h' hy => hz ⟨not_not.mp h',hy⟩

theorem boundLimit (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (ht : Tendsto μ (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 ν))
    (h : IsTightMeasureSet (range fun n => (μ n : Measure E))) (m N : ℕ)
    {ε : ℝ≥0∞} (hb : ∀ n ≥ N, W (μ m : Measure E) (μ n : Measure E) < ε) : W (μ m : Measure E) (ν : Measure E) ≤ ε := by
  choose π hf hg hp using fun i : ℕ => plan (hb (max i N) (le_max_right _ _))
  have hπ (i) : IsProbabilityMeasure (π i) := by
    have : IsProbabilityMeasure ((π i).map Prod.fst) := by rw [hf]; infer_instance
    exact Measure.isProbabilityMeasure_of_map Prod.fst
  let q : ℕ → ProbabilityMeasure (E × E) := fun i => ⟨π i,hπ i⟩
  obtain ⟨γ,hγ⟩ := weakLimit q (tightPlans π _ h
    (fun i => ⟨m,(hf i).symm⟩) (fun i => ⟨max i N,(hg i).symm⟩))
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous q γ hγ continuous_fst
  have h₂ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous q γ hγ continuous_snd
  have e₁ : γ.map continuous_fst.measurable.aemeasurable = μ m := by
    apply tendsto_nhds_unique h₁
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun i => ProbabilityMeasure.toMeasure_injective (hf i).symm
  have e₂ : γ.map continuous_snd.measurable.aemeasurable = ν := by
    apply tendsto_nhds_unique h₂
    apply ht.congr'
    filter_upwards [(eventually_ge_atTop N).filter_mono (Ultrafilter.of_le atTop)] with i hi
    apply ProbabilityMeasure.toMeasure_injective
    exact (by rw [ProbabilityMeasure.toMeasure_map]; change _ = (π i).map Prod.snd
              rw [hg, max_eq_left hi])
  unfold W
  exact iInf_le_of_le (γ : Measure (E × E))
    (iInf_le_of_le (congrArg ProbabilityMeasure.toMeasure e₁)
      (iInf_le_of_le (congrArg ProbabilityMeasure.toMeasure e₂)
        (limCost q γ hγ (fun i => (hp i).le))))

end Plans

theorem necessary [CompleteSpace E] (hf : Fails E) : DiffuseExists := by
  by_contra h
  obtain ⟨μ,hm,hc,hn⟩ := hf
  have ht := tight h μ hc
  let p (n : ℕ) : ProbabilityMeasure E := ⟨μ n, hm n⟩
  obtain ⟨ν,hν⟩ := weakLimit p ht
  refine hn ⟨ν, inferInstance, ENNReal.tendsto_nhds_zero.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  exact eventually_atTop.mpr ⟨N,fun m h₁ => boundLimit p ν hν ht m N (hN m h₁)⟩

end Necessity

theorem OMA.solution : type_of% @OMA.S_mo_278829.main := by
  constructor
  · constructor
    · rintro ⟨E,d,m,hb,hc,hf⟩
      exact necessary hf
    · rintro ⟨A,m,hd,μ,hp,hμ⟩
      obtain ⟨E,d,m',hb,hc,_,_,_,_,hf⟩ := fromDiffuse A μ hμ
      exact ⟨E,d,m',hb,hc,hf⟩
  · rintro ⟨A,m,hd,μ,hp,hμ⟩
    exact fromDiffuse A μ hμ

end


