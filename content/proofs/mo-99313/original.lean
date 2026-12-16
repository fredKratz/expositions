import OMAStatements.S_mo_99313


open MeasureTheory ProbabilityTheory Set Finset Filter OMA.S_mo_99313
open scoped Topology ProbabilityTheory

private lemma quad_discriminant {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) : b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb : b = 0 := by
      by_contra hb0
      have h1 := h (-(c + 1) / (2 * b))
      have h2 : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp
        ring
      linarith
    simp [hb]
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 := h (-b / a)
    have h2 : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp
      ring
    rw [h2] at h1
    have h3 : 0 ≤ a * c - b ^ 2 := by
      have := mul_nonneg h1 hap.le
      rwa [div_mul_cancel₀ _ ha0] at this
    linarith

private lemma covariance_sq_le_mul_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  apply quad_discriminant (variance_nonneg X μ)
  intro t
  have h1 : 0 ≤ Var[t • X + Y; μ] := variance_nonneg _ μ
  rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at h1
  linarith

private lemma covariance_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ≤ Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ] := by
  rw [← Real.sqrt_mul (variance_nonneg X μ)]
  exact Real.le_sqrt_of_sq_le (covariance_sq_le_mul_variance hX hY)

private lemma indicator_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    MemLp (s.indicator (1 : Ω → ℝ)) 2 μ :=
  (memLp_const (1 : ℝ)).indicator hs

private lemma variance_indicator_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    Var[s.indicator (1 : Ω → ℝ); μ] = μ.real s * (1 - μ.real s) := by
  have hm := indicator_memLp_two (μ := μ) hs
  rw [variance_eq_sub hm]
  have hsq : (s.indicator (1 : Ω → ℝ)) ^ 2 = s.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [hsq, integral_indicator_one hs]
  ring

private lemma covariance_indicator_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s)
    {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    cov[s.indicator (1 : Ω → ℝ), Z; μ] =
      (∫ ω, s.indicator (1 : Ω → ℝ) ω * Z ω ∂μ) - μ.real s * ∫ ω, Z ω ∂μ := by
  rw [covariance_eq_sub (indicator_memLp_two hs) hZ, integral_indicator_one hs]
  rfl

private lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) ≤
      Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := by
  have hsum_a : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  rw [← Real.sqrt_mul hsum_a]
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i))
  have ha' : ∑ i ∈ s, (Real.sqrt (a i)) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
  have hb' : ∑ i ∈ s, (Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, b i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)
  rw [ha', hb'] at hcs
  exact hcs

private lemma sum_p_mul_one_sub_le {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hsum : ∑ i, p i = 1) :
    ∑ i, p i * (1 - p i) ≤ 1 - 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : 0 ≤ ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2 =
      (∑ i : Fin n, p i ^ 2) - 1 / (n : ℝ) := by
    have h1 : ∀ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2 =
        p i ^ 2 - (2 / (n : ℝ)) * p i + (1 / (n : ℝ)) ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    field_simp
    ring
  have h2 : ∑ i : Fin n, p i * (1 - p i) = 1 - ∑ i : Fin n, p i ^ 2 := by
    have h3 : ∀ i : Fin n, p i * (1 - p i) = p i - p i ^ 2 := fun i => by ring
    simp_rw [h3, Finset.sum_sub_distrib, hsum]
  linarith

private lemma winProb_sum_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {I : Ω → Fin n}
    (hI : Measurable I) :
    ∑ i : Fin n, winProb μ I i = 1 := by
  have hmeas : ∀ i : Fin n, MeasurableSet {ω | I ω = i} := fun i => hI (measurableSet_singleton i)
  have hdisj : Pairwise (fun i j : Fin n => Disjoint {ω | I ω = i} {ω | I ω = j}) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hij (h1.symm.trans h2)
  have hunion : (⋃ i : Fin n, {ω | I ω = i}) = Set.univ := by
    ext ω
    simp
  have hsum : ∑ i : Fin n, μ {ω | I ω = i} = μ Set.univ := by
    rw [← measure_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun i _ => hmeas i)]
    congr 1
    ext ω
    simp
  have hfin : ∀ i : Fin n, μ {ω | I ω = i} ≠ ⊤ := fun _ => measure_ne_top μ _
  unfold winProb
  simp_rw [Measure.real]
  rw [← ENNReal.toReal_sum (fun i _ => hfin i), hsum, measure_univ, ENNReal.toReal_one]

private lemma bound_of_wins {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    {I : Ω → Fin n} (hW : Wins μ X I) (j : Fin n) :
    mean μ X j - ∑ i, mean μ X i * winProb μ I i ≤
      Real.sqrt (1 - 1 / (n : ℝ)) * Real.sqrt (∑ i, variance (X i) μ) := by
  have hI : Measurable I := hW.1
  have hmeas : ∀ i : Fin n, MeasurableSet {ω | I ω = i} := fun i => hI (measurableSet_singleton i)
  let ind : Fin n → Ω → ℝ := fun i => ({ω | I ω = i}).indicator (1 : Ω → ℝ)
  have hint_prod : ∀ i : Fin n, Integrable (fun ω => ind i ω * X i ω) μ := fun i =>
    (indicator_memLp_two (hmeas i)).integrable_mul (hX i)
  have hle_ae : ∀ᵐ ω ∂μ, X j ω ≤ ∑ i : Fin n, ind i ω * X i ω := by
    filter_upwards [hW.2] with ω hω
    have hsum_eq : ∑ i : Fin n, ind i ω * X i ω = X (I ω) ω := by
      rw [Finset.sum_eq_single (I ω)]
      · simp [ind]
      · intro i _ hi
        have hnot : ω ∉ {ω' | I ω' = i} := by simpa using hi.symm
        simp [ind, Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq]
    exact hω j
  have hmean_le : mean μ X j ≤ ∑ i : Fin n, ∫ ω, ind i ω * X i ω ∂μ := by
    unfold mean
    calc ∫ ω, X j ω ∂μ
        ≤ ∫ ω, (∑ i : Fin n, ind i ω * X i ω) ∂μ :=
          integral_mono_ae ((hX j).integrable one_le_two) (integrable_finsetSum _ fun i _ => hint_prod i) hle_ae
      _ = ∑ i : Fin n, ∫ ω, ind i ω * X i ω ∂μ :=
          integral_finsetSum _ fun i _ => hint_prod i
  have hdiff : mean μ X j - ∑ i, mean μ X i * winProb μ I i ≤
      ∑ i : Fin n, cov[ind i, X i; μ] := by
    have hcov_sum : ∑ i : Fin n, cov[ind i, X i; μ] =
        (∑ i : Fin n, ∫ ω, ind i ω * X i ω ∂μ) - ∑ i : Fin n, mean μ X i * winProb μ I i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [covariance_indicator_one (hmeas i) (hX i)]
      unfold mean winProb
      ring
    linarith
  have hcov_le : ∑ i : Fin n, cov[ind i, X i; μ] ≤
      ∑ i : Fin n, Real.sqrt (winProb μ I i * (1 - winProb μ I i)) * Real.sqrt (variance (X i) μ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := covariance_le_sqrt_mul_sqrt (indicator_memLp_two (hmeas i)) (hX i)
    rwa [variance_indicator_one (hmeas i)] at h1
  have hp_nonneg : ∀ i : Fin n, 0 ≤ winProb μ I i * (1 - winProb μ I i) := fun i => by
    have h0 : 0 ≤ winProb μ I i := ENNReal.toReal_nonneg
    have h1 : winProb μ I i ≤ 1 := by
      unfold winProb
      have hm : μ {ω | I ω = i} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      rw [measure_univ] at hm
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)
    exact mul_nonneg h0 (by linarith)
  have hcs := finset_cauchy_schwarz Finset.univ
    (fun i => winProb μ I i * (1 - winProb μ I i))
    (fun i => variance (X i) μ)
    (fun i _ => hp_nonneg i)
    (fun i _ => variance_nonneg _ μ)
  have hsum_p := sum_p_mul_one_sub_le hn (winProb μ I) (winProb_sum_eq_one hI)
  have hsqrt_le : Real.sqrt (∑ i : Fin n, winProb μ I i * (1 - winProb μ I i)) ≤
      Real.sqrt (1 - 1 / (n : ℝ)) := Real.sqrt_le_sqrt hsum_p
  have hmul_le := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (∑ i, variance (X i) μ))
  linarith

private noncomputable def pickFirst {Ω α : Type*} : List α → α → (α → Set Ω) → Ω → α
  | [], d, _, _ => d
  | a :: l, d, s, ω => by
      classical
      exact if ω ∈ s a then a else pickFirst l d s ω

private lemma measurable_pickFirst {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (l : List α) (d : α) (s : α → Set Ω)
    (hs : ∀ a, MeasurableSet (s a)) :
    Measurable (pickFirst l d s) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    classical
    change Measurable (fun ω => if ω ∈ s a then a else pickFirst l d s ω)
    exact Measurable.ite (hs a) measurable_const ih

private lemma pickFirst_mem {Ω α : Type*} (l : List α) (d : α) (s : α → Set Ω) (ω : Ω)
    (h : ∃ a ∈ l, ω ∈ s a) :
    ω ∈ s (pickFirst l d s ω) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    classical
    change ω ∈ s (if ω ∈ s a then a else pickFirst l d s ω)
    by_cases ha : ω ∈ s a
    · simp [ha]
    · simp only [ha, ↓reduceIte]
      rcases h with ⟨b, hb, hbw⟩
      rcases List.mem_cons.mp hb with rfl | hbl
      · exact absurd hbw ha
      · exact ih ⟨b, hbl, hbw⟩

private lemma peakProb_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (hXm : ∀ i, Measurable (X i))
    (huniq : ∀ᵐ ω ∂μ, ∃! i, ∀ j, X j ω ≤ X i ω) (j : Fin n) :
    mean μ X j - Real.sqrt (∑ i, variance (X i) μ) ≤ ∑ i, mean μ X i * peakProb μ X i := by
  let peakSet : Fin n → Set Ω := fun i => {ω | ∀ k : Fin n, X k ω ≤ X i ω}
  have hpeak_meas : ∀ i : Fin n, MeasurableSet (peakSet i) := fun i => by
    have : peakSet i = ⋂ k : Fin n, {ω | X k ω ≤ X i ω} := by
      ext ω; simp [peakSet]
    rw [this]
    exact MeasurableSet.iInter fun k => measurableSet_le (hXm k) (hXm i)
  let I : Ω → Fin n := pickFirst (List.finRange n) ⟨0, hn⟩ peakSet
  have hI_meas : Measurable I := measurable_pickFirst _ _ _ hpeak_meas
  have hI_wins : Wins μ X I := by
    refine ⟨hI_meas, ?_⟩
    filter_upwards [huniq] with ω hω
    rcases hω with ⟨i, hi, _⟩
    exact pickFirst_mem (List.finRange n) ⟨0, hn⟩ peakSet ω ⟨i, List.mem_finRange i, hi⟩
  have hprob_eq : ∀ i : Fin n, winProb μ I i = peakProb μ X i := fun i => by
    unfold winProb peakProb
    simp only [Measure.real]
    congr 1
    apply measure_congr
    filter_upwards [huniq] with ω hω
    rcases hω with ⟨i₀, hi₀, huniq₀⟩
    have hI_peak : ω ∈ peakSet (I ω) :=
      pickFirst_mem (List.finRange n) ⟨0, hn⟩ peakSet ω ⟨i₀, List.mem_finRange i₀, hi₀⟩
    have hI_eq : I ω = i₀ := huniq₀ (I ω) hI_peak
    change (I ω = i) = (∀ k, X k ω ≤ X i ω)
    apply propext
    constructor
    · intro h
      rw [← h]
      exact hI_peak
    · intro h
      rw [hI_eq, (huniq₀ i h).symm]
  have hmain := bound_of_wins hn hX hI_wins j
  simp_rw [hprob_eq] at hmain
  have hsqrt1 : Real.sqrt (1 - 1 / (n : ℝ)) ≤ 1 := by
    calc Real.sqrt (1 - 1 / (n : ℝ))
        ≤ Real.sqrt 1 := by
          apply Real.sqrt_le_sqrt
          have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          linarith
      _ = 1 := Real.sqrt_one
  have hmul : Real.sqrt (1 - 1 / (n : ℝ)) * Real.sqrt (∑ i, variance (X i) μ) ≤
      Real.sqrt (∑ i, variance (X i) μ) := by
    have := mul_le_mul_of_nonneg_right hsqrt1 (Real.sqrt_nonneg (∑ i, variance (X i) μ))
    simpa using this
  linarith

private lemma contrast_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (w : Fin n → ℝ) (i : Fin n) :
    MemLp (contrast X w i) 2 μ :=
  memLp_finsetSum Finset.univ fun j _ => (hX j).const_mul _

private lemma contrast_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (w : Fin n → ℝ) (i : Fin n) :
    ∫ ω, contrast X w i ω ∂μ = (∑ j, w j * mean μ X j) - mean μ X i := by
  unfold contrast mean
  rw [integral_finsetSum _ fun j _ => ((hX j).integrable one_le_two).const_mul _]
  simp_rw [integral_const_mul, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp [ite_mul, one_mul, zero_mul]

private lemma cantelli_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    {I : Ω → Fin n} (hW : Wins μ X I)
    (i : Fin n) (w : Fin n → ℝ) (hw_nonneg : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    (hΔ : 0 ≤ (∑ j, w j * mean μ X j) - mean μ X i) :
    winProb μ I i * ((∑ j, w j * mean μ X j) - mean μ X i) ^ 2 ≤
      (1 - winProb μ I i) * variance (contrast X w i) μ := by
  let E : Set Ω := {ω | I ω = i}
  have hE : MeasurableSet E := hW.1 (measurableSet_singleton i)
  let indE : Ω → ℝ := E.indicator (1 : Ω → ℝ)
  let Z : Ω → ℝ := contrast X w i
  have hZ : MemLp Z 2 μ := contrast_memLp hX w i
  have hZ_int : ∫ ω, Z ω ∂μ = (∑ j, w j * mean μ X j) - mean μ X i := contrast_integral hX w i
  have hprod_le : ∀ᵐ ω ∂μ, indE ω * Z ω ≤ 0 := by
    filter_upwards [hW.2] with ω hω
    by_cases hωE : ω ∈ E
    · have hIi : I ω = i := hωE
      have hind1 : indE ω = 1 := Set.indicator_of_mem hωE _
      rw [hind1, one_mul]
      have hZ_le : Z ω ≤ 0 := by
        unfold Z contrast
        have hsub : ∑ j : Fin n, (w j - if j = i then 1 else 0) * X j ω =
            (∑ j : Fin n, w j * X j ω) - X i ω := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          simp [ite_mul, one_mul, zero_mul]
        rw [hsub]
        have hsum_le : ∑ j : Fin n, w j * X j ω ≤ ∑ j : Fin n, w j * X i ω := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw_nonneg j)
          rw [← hIi]
          exact hω j
        rw [← Finset.sum_mul, hw_sum, one_mul] at hsum_le
        linarith
      exact hZ_le
    · simp [indE, Set.indicator_of_notMem hωE]
  have hint_le : ∫ ω, indE ω * Z ω ∂μ ≤ 0 := by
    calc ∫ ω, indE ω * Z ω ∂μ
        ≤ ∫ _ω, (0 : ℝ) ∂μ :=
          integral_mono_ae ((indicator_memLp_two hE).integrable_mul hZ) (integrable_const 0) hprod_le
      _ = 0 := integral_zero _ _
  have hcov : cov[indE, Z; μ] = (∫ ω, indE ω * Z ω ∂μ) - winProb μ I i * ∫ ω, Z ω ∂μ :=
    covariance_indicator_one hE hZ
  set p := winProb μ I i
  set Δ := (∑ j, w j * mean μ X j) - mean μ X i
  have hp_nonneg : 0 ≤ p := ENNReal.toReal_nonneg
  have hneg_cov : p * Δ ≤ -cov[indE, Z; μ] := by
    rw [hcov, hZ_int]
    linarith
  have hsq : (p * Δ) ^ 2 ≤ cov[indE, Z; μ] ^ 2 := by
    have h0 : 0 ≤ p * Δ := mul_nonneg hp_nonneg hΔ
    have h1 : (p * Δ) ^ 2 ≤ (-cov[indE, Z; μ]) ^ 2 :=
      pow_le_pow_left₀ h0 hneg_cov 2
    simpa [neg_sq] using h1
  have hcs := covariance_sq_le_mul_variance (indicator_memLp_two hE) hZ
  rw [variance_indicator_one hE] at hcs
  change cov[indE, Z; μ] ^ 2 ≤ p * (1 - p) * variance Z μ at hcs
  have hcomb : p ^ 2 * Δ ^ 2 ≤ p * (1 - p) * variance Z μ := by
    have : (p * Δ) ^ 2 = p ^ 2 * Δ ^ 2 := mul_pow p Δ 2
    linarith
  by_cases hp0 : p = 0
  · rw [hp0]
    simp only [zero_mul, sub_zero, one_mul]
    exact variance_nonneg Z μ
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
    have hcomb' : p * (p * Δ ^ 2) ≤ p * ((1 - p) * variance Z μ) := by linarith
    exact le_of_mul_le_mul_left hcomb' hp_pos

private lemma contrast_variance_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (i : Fin n) (w : Fin n → ℝ) (hIndep : iIndepFun X μ) :
    variance (contrast X w i) μ =
      ∑ j, (w j - (if j = i then 1 else 0)) ^ 2 * variance (X j) μ := by
  let c : Fin n → ℝ := fun j => w j - if j = i then 1 else 0
  have heq : contrast X w i = ∑ j : Fin n, (fun ω => c j * X j ω) := by
    ext ω; simp [contrast, c]
  rw [heq, IndepFun.variance_sum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact variance_const_mul (c j) (X j) μ
  · intro j _
    exact (hX j).const_mul (c j)
  · intro j _ k _ hjk
    exact (hIndep.indepFun hjk).comp (measurable_const_mul (c j)) (measurable_const_mul (c k))

private lemma sharpness_witness (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∃ (Y : Fin n → Fin n → ℝ) (j : Fin n),
      (∀ s k, Y k s ≤ Y s s) ∧
      (a < 1 → ∀ s k, k ≠ s → Y k s < Y s s) ∧
      (0 < ∑ i, uniformVar (Y i)) ∧
      uniformMean (Y j) - uniformMean (fun i => uniformMean (Y i)) =
        a * Real.sqrt (1 - 1 / (n : ℝ)) * Real.sqrt (∑ i, uniformVar (Y i)) := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let j0 : Fin n := ⟨0, hn0⟩
  let Y : Fin n → Fin n → ℝ := fun i s =>
    (if i = j0 then a else 0) + (if s = i then 1 else 0)
  have hmean : ∀ i : Fin n, uniformMean (Y i) = (if i = j0 then a else 0) + 1 / (n : ℝ) := by
    intro i
    unfold uniformMean
    simp only [Y, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp
  have hvar : ∀ i : Fin n, uniformVar (Y i) = (1 - 1 / (n : ℝ)) / (n : ℝ) := by
    intro i
    unfold uniformVar
    rw [hmean i]
    unfold uniformMean
    have hdiff : ∀ s : Fin n, (Y i s - ((if i = j0 then a else 0) + 1 / (n : ℝ))) ^ 2 =
        (if s = i then (1 - 1 / (n : ℝ)) ^ 2 else (1 / (n : ℝ)) ^ 2) := by
      intro s
      simp only [Y]
      split_ifs <;> ring
    simp_rw [hdiff]
    have hsplit : ∑ s : Fin n, (if s = i then (1 - 1 / (n : ℝ)) ^ 2 else (1 / (n : ℝ)) ^ 2) =
        (1 - 1 / (n : ℝ)) ^ 2 + ∑ s ∈ Finset.univ.erase i, (1 / (n : ℝ)) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [if_neg (Finset.ne_of_mem_erase hs)]
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hn1
    rw [hsub]
    field_simp
    ring
  have hsum_var : ∑ i : Fin n, uniformVar (Y i) = 1 - 1 / (n : ℝ) := by
    simp_rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn_ne
  refine ⟨Y, j0, ?_, ?_, ?_, ?_⟩
  · intro s k
    by_cases hks : k = s
    · subst hks; exact le_rfl
    · simp only [Y, if_neg (Ne.symm hks), add_zero]
      split_ifs <;> linarith
  · intro ha_lt s k hks
    simp only [Y, if_neg (Ne.symm hks), add_zero]
    split_ifs <;> linarith
  · rw [hsum_var]
    have : 1 / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      linarith
    linarith
  · have hmean_avg : uniformMean (fun i => uniformMean (Y i)) = a / (n : ℝ) + 1 / (n : ℝ) := by
      change (∑ i : Fin n, uniformMean (Y i)) / (n : ℝ) = a / (n : ℝ) + 1 / (n : ℝ)
      simp_rw [hmean]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h1_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
      linarith
    rw [hmean j0, if_pos rfl, hmean_avg, hsum_var, mul_assoc, Real.mul_self_sqrt h1_nonneg]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_99313.main := by
  refine ⟨?_, sharpness_witness⟩
  intro Ω _ μ _ n hn X hX
  refine ⟨fun hXm huniq j => peakProb_bound hn hX hXm huniq j, ?_⟩
  intro I hW
  refine ⟨fun j => bound_of_wins hn hX hW j, ?_⟩
  intro i w hw_nonneg hw_sum hΔ
  exact ⟨cantelli_bound hX hW i w hw_nonneg hw_sum hΔ, contrast_variance_indep hX i w⟩

