import OMAStatements.S_arxiv_2101_12669

/- Characteristic measures via growth of finite block entropy.

If there is no common invariant probability, compactness supplies uniform
bounds for a local event distinguishing a shift-invariant measure from an
automorphic image. Averaging the two increases entropy even after another
reversible code, provided the observed window allows for its inverse.
The accumulated gains raise a lower bound for entropy per unit radius.
Iterating contradicts the finite bound at radius one. -/

open MeasureTheory Set Function
open scoped ENNReal
noncomputable section
namespace CharacteristicShift

/- A finite observation has Shannon entropy. The two properties needed here are
subadditivity and a lower bound on the gain from mixing that is preserved
under refinement. Both follow from the same finite Jensen inequality. -/

open Real

def part (a t : ℝ) : ℝ := t * negMulLog (a / t)

lemma part_eq {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    part a t = negMulLog a + a * log t := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, part]
  have ht := h.trans_le hat
  unfold part
  simp only [negMulLog, log_div h.ne' ht.ne']
  field_simp
  ring

lemma part_nonneg {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) : 0 ≤ part a t := by
  have ht := ha.trans hat
  apply mul_nonneg ht
  apply negMulLog_nonneg (div_nonneg ha ht)
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  exact (div_le_one h).mpr hat

variable {α β : Type}

lemma part_sum (s : Finset α) (a t : α → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hat : ∀ i ∈ s, a i ≤ t i) :
    ∑ i ∈ s, part (a i) (t i) ≤ part (∑ i ∈ s, a i) (∑ i ∈ s, t i) := by
  have ht : ∀ i ∈ s, 0 ≤ t i := fun i hi => (ha i hi).trans (hat i hi)
  have hT := Finset.sum_nonneg ht
  rcases hT.eq_or_lt with h | h
  · have hz : ∀ i ∈ s, part (a i) (t i) = 0 := by
      intro i hi
      have hi' : t i ≤ ∑ j ∈ s, t j := Finset.single_le_sum ht hi
      have h0 := le_antisymm (hi'.trans h.ge) (ht i hi)
      simp [part, h0]
    rw [Finset.sum_eq_zero hz, ← h]
    simp [part]
  have hh := concaveOn_negMulLog.le_map_centerMass
    (p := fun i => a i / t i) ht h
    (fun i hi => show 0 ≤ a i / t i from div_nonneg (ha i hi) (ht i hi))
  have hsum : ∑ i ∈ s, t i * (a i / t i) = ∑ i ∈ s, a i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases (ht i hi).eq_or_lt with hz | hp
    · have h0 := le_antisymm ((hat i hi).trans hz.ge) (ha i hi)
      simp [h0]
    exact mul_div_cancel₀ _ hp.ne'
  simp only [Finset.centerMass, smul_eq_mul, comp_apply, hsum] at hh
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_le_iff₀ h] at hh
  unfold part
  exact hh.trans_eq (mul_comm _ _)

lemma entropy_sum (s : Finset α) (a : α → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    negMulLog (∑ i ∈ s, a i) ≤ ∑ i ∈ s, negMulLog (a i) := by
  let t := ∑ i ∈ s, a i
  have hh : 0 ≤ ∑ i ∈ s, (negMulLog (a i) + a i * log t) := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hi' : a i ≤ t := Finset.single_le_sum ha hi
    rw [← part_eq (ha i hi) hi']
    exact part_nonneg (ha i hi) hi'
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hh
  change 0 ≤ _ + t * log t at hh
  change negMulLog t ≤ _
  rw [show negMulLog t = -(t * log t) by simp [negMulLog]]
  linarith

def gain (a b : ℝ) := negMulLog ((a + b) / 2) - (negMulLog a + negMulLog b) / 2

lemma gain_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    0 < gain a b := by
  have hh := strictConcaveOn_negMulLog.2 (mem_Ici.mpr ha) (mem_Ici.mpr hb) hne
    (show (0:ℝ) < 1 / 2 by norm_num) (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (1:ℝ) / 2 * a + 1 / 2 * b = (a + b) / 2 by ring] at hh
  unfold gain
  linarith

lemma gain_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ gain a b := by
  by_cases h : a = b
  · subst b
    simp [gain, add_self_div_two]
  exact (gain_pos ha hb h).le

lemma gain_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gain a b = (a+b) * negMulLog (1/2) -
      (part a (a+b) + part b (a+b)) / 2 := by
  rw [part_eq ha (by linarith), part_eq hb (by linarith)]
  unfold gain
  rw [show (a+b)/2 = (a+b)*(1/2) by ring, negMulLog_mul, negMulLog_def]
  ring

lemma gain_sum (s : Finset α) (a b : α → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    gain (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, gain (a i) (b i) := by
  have h₁ := part_sum s a (fun i => a i + b i) ha (fun i hi => le_add_of_nonneg_right (hb i hi))
  have h₂ := part_sum s b (fun i => a i + b i) hb (fun i hi => le_add_of_nonneg_left (ha i hi))
  rw [gain_eq (Finset.sum_nonneg ha) (Finset.sum_nonneg hb)]
  rw [Finset.sum_congr (s₁ := s) (f := fun i => gain (a i) (b i)) rfl
    (fun i hi => gain_eq (ha i hi) (hb i hi))]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib] at h₁ h₂
  linarith

lemma table_entropy [Fintype α] [Fintype β] (p : α → β → ℝ) (a : α → ℝ) (b : β → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (ha : ∀ i, ∑ j, p i j = a i)
    (hb : ∀ j, ∑ i, p i j = b j) (ht : ∑ i, a i = 1) :
    ∑ i, ∑ j, negMulLog (p i j) ≤ ∑ i, negMulLog (a i) + ∑ j, negMulLog (b j) := by
  have hle : ∀ i j, p i j ≤ a i := by
    intro i j
    rw [← ha i]
    exact Finset.single_le_sum (fun l _ => hp i l) (Finset.mem_univ j)
  have hcol : ∀ j, ∑ i, part (p i j) (a i) ≤ negMulLog (b j) := by
    intro j
    have hh := part_sum Finset.univ (fun i => p i j) a
      (fun i _ => hp i j) (fun i _ => hle i j)
    rw [ht, hb] at hh
    simpa only [part, div_one, one_mul] using hh
  have hrow : ∀ i, ∑ j, part (p i j) (a i) =
      ∑ j, negMulLog (p i j) - negMulLog (a i) := by
    intro i
    have hpart (j : β) := part_eq (hp i j) (hle i j)
    simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_mul, ha]
    simp only [negMulLog, neg_mul, sub_neg_eq_add]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcol j)
  rw [Finset.sum_comm] at h
  simp only [hrow, Finset.sum_sub_distrib] at h
  linarith

section Probability
variable {Y : Type} [MeasurableSpace Y]

def mass (μ : ProbabilityMeasure Y) (s : Set Y) := (μ : Measure Y).real s

lemma mass_nn (μ : ProbabilityMeasure Y) (s : Set Y) : 0 ≤ mass μ s :=
  measureReal_nonneg

lemma mass_le (μ : ProbabilityMeasure Y) (s : Set Y) : mass μ s ≤ 1 := by
  unfold mass
  exact (measureReal_mono (μ := (μ : Measure Y)) (subset_univ s)).trans_eq probReal_univ

def mid (μ ν : ProbabilityMeasure Y) : ProbabilityMeasure Y :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (μ : Measure Y) + (2 : ℝ≥0∞)⁻¹ • (ν : Measure Y), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
      mul_one, ENNReal.inv_two_add_inv_two]⟩

lemma mass_mid (μ ν : ProbabilityMeasure Y) (s : Set Y) :
    mass (mid μ ν) s = (mass μ s + mass ν s) / 2 := by
  have hm : (mid μ ν : Measure Y) =
      (2 : ℝ≥0∞)⁻¹ • (μ : Measure Y) + (2 : ℝ≥0∞)⁻¹ • (ν : Measure Y) := rfl
  simp only [mass, measureReal_def, hm, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

def Cells (f : Y → α) : Prop := ∀ i, MeasurableSet (f ⁻¹' {i})

def wt (μ : ProbabilityMeasure Y) (f : Y → α) (i : α) := mass μ (f ⁻¹' {i})

def ent [Fintype α] (μ : ProbabilityMeasure Y) (f : Y → α) := ∑ i, negMulLog (wt μ f i)

lemma mass_union (μ : ProbabilityMeasure Y) {f : Y → α} (hf : Cells f)
    (s : Finset α) {u : Set Y} (hu : ∀ x, x ∈ u ↔ f x ∈ s) :
    ∑ i ∈ s, wt μ f i = mass μ u := by
  have he : u = ⋃ i ∈ s, f ⁻¹' {i} := by
    ext x
    simp [hu x]
  rw [he]
  exact (measureReal_biUnion_finset (μ := (μ : Measure Y))
    (Set.pairwiseDisjoint_fiber f ↑s) (fun i _ => hf i)).symm

lemma sum_wt [Fintype α] (μ : ProbabilityMeasure Y) {f : Y → α} (hf : Cells f) :
    ∑ i, wt μ f i = 1 := by
  rw [mass_union μ hf Finset.univ (u := univ) (by simp)]
  exact probReal_univ

lemma sum_inter [Fintype α] (μ : ProbabilityMeasure Y) {f : Y → α} (hf : Cells f)
    {u : Set Y} (hu : MeasurableSet u) :
    ∑ i, mass μ (f ⁻¹' {i} ∩ u) = mass μ u := by
  have hd : Pairwise (Disjoint on fun i => f ⁻¹' {i} ∩ u) := by
    intro i j hne
    exact Disjoint.mono inter_subset_left inter_subset_left
      (Set.pairwiseDisjoint_fiber f univ (mem_univ i) (mem_univ j) hne)
  have he : (⋃ i, f ⁻¹' {i} ∩ u) = u := by ext x; simp
  have h := measureReal_iUnion_fintype (μ := (μ : Measure Y)) hd (fun i => (hf i).inter hu)
  rw [he] at h
  exact h.symm

lemma pair_cells {f : Y → α} {g : Y → β} (hf : Cells f) (hg : Cells g) :
    Cells (fun x => (f x, g x)) := by
  rintro ⟨i,j⟩
  rw [show (fun x => (f x,g x)) ⁻¹' {(i,j)} = f ⁻¹' {i} ∩ g ⁻¹' {j} by
    ext x; simp]
  exact (hf i).inter (hg j)

lemma ent_pair [Fintype α] [Fintype β] (μ : ProbabilityMeasure Y)
    {f : Y → α} {g : Y → β} (hf : Cells f) (hg : Cells g) :
    ent μ (fun x => (f x, g x)) ≤ ent μ f + ent μ g := by
  let p := fun i j => mass μ (f ⁻¹' {i} ∩ g ⁻¹' {j})
  have he (i : α) (j : β) : wt μ (fun x => (f x, g x)) (i,j) = p i j := by
    unfold wt p
    congr 1
    ext x
    simp
  unfold ent
  rw [Fintype.sum_prod_type]
  simp only [he]
  refine table_entropy p (wt μ f) (wt μ g) (fun _ _ => mass_nn _ _) ?_ ?_ (sum_wt μ hf)
  · intro i
    simpa only [p, wt, inter_comm] using sum_inter μ hg (hf i)
  · exact fun j => sum_inter μ hf (hg j)

lemma ent_refine [Fintype α] [Fintype β] [Nonempty Y] (μ : ProbabilityMeasure Y)
    {f : Y → α} {g : Y → β} (hf : Cells f) (h : ∀ x y, f x = f y → g x = g y) :
    ent μ g ≤ ent μ f := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty Y›
  have hex : ∀ i : α, ∃ j : β, ∀ x, f x = i → g x = j := by
    intro i
    by_cases hi : ∃ y, f y = i
    · obtain ⟨y, hy⟩ := hi
      exact ⟨g y, fun x hx => h x y (hx.trans hy.symm)⟩
    exact ⟨g x₀, fun x hx => (hi ⟨x, hx⟩).elim⟩
  choose q hq using hex
  unfold ent
  rw [← Finset.sum_fiberwise Finset.univ q (fun i => negMulLog (wt μ f i))]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : ∑ i ∈ Finset.univ with q i = j, wt μ f i = wt μ g j := by
    apply mass_union μ hf
    intro x
    simp [← hq (f x) x rfl]
  rw [← he]
  exact entropy_sum _ _ fun _ _ => mass_nn _ _

lemma ent_mid [Fintype α] (μ ν : ProbabilityMeasure Y) {f : Y → α} (hf : Cells f)
    {u : Set Y} (hu : ∀ x y, f x = f y → x ∈ u → y ∈ u) :
    (ent μ f + ent ν f) / 2 + gain (mass μ u) (mass ν u) ≤ ent (mid μ ν) f := by
  classical
  let s := Finset.univ.filter (fun i => ∃ x ∈ u, f x = i)
  have hs : ∀ x, x ∈ u ↔ f x ∈ s := by
    intro x
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ => hu y x he hy⟩
  have hb : gain (mass μ u) (mass ν u) ≤ ∑ i, gain (wt μ f i) (wt ν f i) := by
    rw [← mass_union μ hf s hs, ← mass_union ν hf s hs]
    refine (gain_sum s _ _ (fun _ _ => mass_nn _ _) (fun _ _ => mass_nn _ _)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun i _ _ => gain_nonneg (mass_nn _ _) (mass_nn _ _)
  have he (i : α) : gain (wt μ f i) (wt ν f i) =
      negMulLog (wt (mid μ ν) f i) - (negMulLog (wt μ f i) + negMulLog (wt ν f i)) / 2 := by
    simp only [gain, wt, mass_mid]
  simp only [he, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib] at hb
  unfold ent
  linarith

lemma ent_nn [Fintype α] (μ : ProbabilityMeasure Y) (f : Y → α) : 0 ≤ ent μ f :=
  Finset.sum_nonneg fun _ _ => negMulLog_nonneg (mass_nn _ _) (mass_le _ _)

lemma ent_le [Fintype α] (μ : ProbabilityMeasure Y) (f : Y → α) :
    ent μ f ≤ Fintype.card α := by
  have h (i : α) (_ : i ∈ (Finset.univ : Finset α)) : negMulLog (wt μ f i) ≤ 1 :=
    (negMulLog_le_one_sub_self (mass_nn _ _)).trans (sub_le_self _ (mass_nn _ _))
  simpa [ent] using Finset.sum_le_card_nsmul _ _ 1 h

variable [TopologicalSpace Y] [BorelSpace Y]

def push {f : Y → Y} (hf : Continuous f) (μ : ProbabilityMeasure Y) : ProbabilityMeasure Y :=
  μ.map hf.measurable.aemeasurable

lemma mass_push {f : Y → Y} (hf : Continuous f) (μ : ProbabilityMeasure Y)
    {s : Set Y} (hs : MeasurableSet s) : mass (push hf μ) s = mass μ (f ⁻¹' s) := by
  change ((μ : Measure Y).map f s).toReal = _
  rw [Measure.map_apply hf.measurable hs]
  rfl

lemma ent_push [Fintype α] {f : Y → Y} (hf : Continuous f) (μ : ProbabilityMeasure Y)
    {p : Y → α} (hp : Cells p) : ent (push hf μ) p = ent μ (p ∘ f) := by
  unfold ent wt
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass_push hf μ (hp i)]
  rfl

def fixed (T : Y → Y) : Set (ProbabilityMeasure Y) :=
  {μ | ∀ s : Set Y, IsClopen s → mass μ (T ⁻¹' s) = mass μ s}

lemma fixed_push {T f : Y → Y} (hf : Continuous f) (hc : ∀ x, f (T x) = T (f x))
    (hT : Continuous T) {μ : ProbabilityMeasure Y} (hμ : μ ∈ fixed T) :
    push hf μ ∈ fixed T := by
  intro s hs
  rw [mass_push hf μ (hs.preimage hT).isOpen.measurableSet,
    mass_push hf μ hs.isOpen.measurableSet]
  have he : f ⁻¹' (T ⁻¹' s) = T ⁻¹' (f ⁻¹' s) := by
    ext x
    simp only [mem_preimage, hc]
  rw [he]
  exact hμ _ (hs.preimage hf)

omit [BorelSpace Y] in
lemma fixed_mid {T : Y → Y} {μ ν : ProbabilityMeasure Y} (hμ : μ ∈ fixed T)
    (hν : ν ∈ fixed T) : mid μ ν ∈ fixed T := by
  intro s hs
  rw [mass_mid, mass_mid, hμ s hs, hν s hs]

variable [CompactSpace Y]

lemma mass_cont {s : Set Y} (hs : IsClopen s) :
    Continuous (fun μ : ProbabilityMeasure Y => mass μ s) := by
  let f : C(Y, ℝ) := ⟨s.indicator 1, hs.continuous_indicator continuous_const⟩
  have he (μ : ProbabilityMeasure Y) : (∫ x, f x ∂(μ : Measure Y)) = mass μ s :=
    integral_indicator_one hs.isOpen.measurableSet
  simp_rw [← he]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

lemma ent_cont [Fintype α] {f : Y → α} (hf : ∀ i, IsClopen (f ⁻¹' {i})) :
    Continuous (fun μ : ProbabilityMeasure Y => ent μ f) := by
  unfold ent wt
  exact continuous_finsetSum _ fun i _ => continuous_negMulLog.comp (mass_cont (hf i))

variable [T2Space Y]

lemma fixed_compact {T : Y → Y} (hT : Continuous T) : IsCompact (fixed T) := by
  have he : fixed T = ⋂ s : Set Y, ⋂ _ : IsClopen s,
      {μ : ProbabilityMeasure Y | mass μ (T ⁻¹' s) = mass μ s} := by
    ext μ
    simp [fixed]
  rw [he]
  exact IsClosed.isCompact (isClosed_iInter fun s => isClosed_iInter fun hs =>
    isClosed_eq (mass_cont (hs.preimage hT)) (mass_cont hs))

/- Averages over successively doubled orbit segments. Only the two endpoints
survive in the difference with the translated average. -/
omit [CompactSpace Y] [T2Space Y] in
lemma segment {T : Y → Y} (hT : Continuous T) (ρ : ProbabilityMeasure Y) (n : ℕ) :
    ∃ (N : ℕ) (f : Y → Y) (μ : ProbabilityMeasure Y), n < N ∧ Continuous f ∧
      (∀ x, f (T x) = T (f x)) ∧ ∀ s : Set Y, IsClopen s →
        (N : ℝ) * (mass μ s - mass μ (T ⁻¹' s)) = mass ρ s - mass ρ (f ⁻¹' s) := by
  induction n with
  | zero =>
    exact ⟨1, T, ρ, by omega, hT, fun _ => rfl, fun _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨N, f, μ, hN, hf, hc, hm⟩ := ih
    refine ⟨N+N, f ∘ f, mid μ (push hf μ), by omega, hf.comp hf,
      fun x => by simp only [comp_apply, hc], ?_⟩
    intro s hs
    have he : f ⁻¹' (T ⁻¹' s) = T ⁻¹' (f ⁻¹' s) := by
      ext x
      simp only [mem_preimage, hc]
    rw [mass_mid, mass_mid, mass_push hf μ hs.isOpen.measurableSet,
      mass_push hf μ (hs.preimage hT).isOpen.measurableSet, he, Nat.cast_add]
    rw [show (f ∘ f) ⁻¹' s = f ⁻¹' (f ⁻¹' s) from rfl]
    linarith only [hm s hs, hm (f ⁻¹' s) (hs.preimage hf)]

lemma arbitrarily_large {a b : ℝ} (hp : 0 < a) (h : ∀ n : ℕ, (n : ℝ) * a ≤ b) :
    False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (b/a)
  exact (not_lt_of_ge (h n)) ((div_lt_iff₀ hp).mp hn)

lemma fixed_exists [Nonempty Y] {T : Y → Y} (hT : Continuous T) : (fixed T).Nonempty := by
  let D := fun n : ℕ => ⋂ s : Set Y, ⋂ _ : IsClopen s,
    {μ : ProbabilityMeasure Y | (n : ℝ) * |mass μ s - mass μ (T ⁻¹' s)| ≤ 1}
  have hcl (n : ℕ) : IsClosed (D n) := by
    refine isClosed_iInter fun s => isClosed_iInter fun hs => ?_
    exact isClosed_le (continuous_const.mul
      ((mass_cont hs).sub (mass_cont (hs.preimage hT))).abs) continuous_const
  have hmono : Antitone D := by
    intro m n hmn μ hμ
    simp only [D, mem_iInter, mem_ofPred_eq] at hμ ⊢
    intro s hs
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (abs_nonneg _)) (hμ s hs)
  have hne (n : ℕ) : (D n).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty Y›
    let ρ : ProbabilityMeasure Y := ⟨Measure.dirac x, inferInstance⟩
    obtain ⟨N, f, μ, hN, _, _, hm⟩ := segment hT ρ n
    refine ⟨μ, ?_⟩
    simp only [D, mem_iInter, mem_ofPred_eq]
    intro s hs
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr hN.le) (abs_nonneg _)) ?_
    rw [← abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N), ← abs_mul, hm s hs]
    exact abs_le.mpr ⟨by linarith [mass_nn ρ s, mass_le ρ (f ⁻¹' s)],
      by linarith [mass_le ρ s, mass_nn ρ (f ⁻¹' s)]⟩
  have hd : Directed (· ⊇ ·) D := fun m n =>
    ⟨max m n, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    D hd hne (fun n => (hcl n).isCompact) hcl
  refine ⟨μ, fun s hs => ?_⟩
  by_contra h
  simp only [D, mem_iInter, mem_ofPred_eq] at hμ
  exact arbitrarily_large (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))) (fun n => hμ n s hs)

lemma eq_of_clopens [TotallyDisconnectedSpace Y] [SecondCountableTopology Y]
    (μ ν : ProbabilityMeasure Y) (he : ∀ s : Set Y, IsClopen s → mass μ s = mass ν s) :
    (μ : Measure Y) = (ν : Measure Y) := by
  refine Measure.ext_of_generateFrom_of_iUnion {s | IsClopen s} (fun _ => univ)
    (BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
    (fun s hs t ht _ => IsClopen.inter hs ht) (iUnion_const _) (fun _ => isClopen_univ)
    (fun _ => measure_ne_top _ _) ?_
  intro s hs
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (he s hs)

end Probability

open OMA.S_arxiv_2101_12669

section Windows
variable {k : ℕ} {X : Set (ℤ → Fin k)}

def σ (hX : IsSubshift X) (x : X) : X :=
  ⟨shift x, (Set.ext_iff.mp hX.2.2 (shift x)).mp ⟨x, x.property, rfl⟩⟩

lemma cont_σ (hX : IsSubshift X) : Continuous (σ hX) :=
  (continuous_pi fun i => (continuous_apply (i+1 : ℤ)).comp
    (continuous_subtype_val : Continuous (Subtype.val : X → ℤ → Fin k))).subtype_mk _

lemma σ_surj (hX : IsSubshift X) : Surjective (σ hX) := by
  intro y
  have h : (y : ℤ → Fin k) ∈ shift '' X := by rw [hX.2.2]; exact y.property
  obtain ⟨x, hx, he⟩ := h
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

lemma σ_iter (hX : IsSubshift X) (m : ℕ) (x : X) (i : ℤ) :
    ((σ hX)^[m] x).val i = x.val (i+m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply, ih]
    change x.val (i + m + 1) = _
    exact congrArg x.val (by omega)

abbrev Word (k n : ℕ) := (Set.Icc (-(n:ℤ)) (n:ℤ)) → Fin k

def block (n : ℕ) (x : X) : Word k n := fun i => x.val i

lemma block_cont (n : ℕ) : Continuous (block (X := X) n) :=
  continuous_pi fun i => (continuous_apply (i.val : ℤ)).comp continuous_subtype_val

lemma block_clopen (n : ℕ) (a : Word k n) :
    IsClopen ((block (X := X) n) ⁻¹' {a}) :=
  (isClopen_discrete _).preimage (block_cont n)

lemma cells_block (n : ℕ) : Cells (block (X := X) n) :=
  fun i => (block_clopen n i).isOpen.measurableSet

lemma block_eq {n : ℕ} {x y : X} :
    block n x = block n y ↔ ∀ i : ℤ, -(n:ℤ) ≤ i → i ≤ n → x.val i = y.val i := by
  constructor
  · exact fun he i hl hu => congrFun he ⟨i, hl, hu⟩
  · exact fun he => funext fun i => he i i.property.1 i.property.2

lemma restrict_block {m n : ℕ} (h : m ≤ n) {x y : X} (he : block n x = block n y) :
    block m x = block m y :=
  block_eq.mpr fun i hl hu => block_eq.mp he i (by omega) (by omega)

/- A neighborhood of the diagonal contains all pairs agreeing on one
finite window. This also applies to the output of an inverse code. -/
lemma local_window [CompactSpace X] {V : Set (X × X)} (hv : IsOpen V)
    (hd : ∀ x, (x,x) ∈ V) :
    ∃ r : ℕ, ∀ x y : X, block r x = block r y → (x,y) ∈ V := by
  let U (r : ℕ) := V ∪ {p : X × X | block r p.1 ≠ block r p.2}
  have ho (r : ℕ) : IsOpen (U r) :=
    hv.union (isOpen_ne_fun ((block_cont r).comp continuous_fst)
      ((block_cont r).comp continuous_snd))
  have hc : univ ⊆ ⋃ r, U r := by
    rintro ⟨x,y⟩ _
    by_cases h : ∀ r, block r x = block r y
    · have he : x = y := by
        apply Subtype.ext
        funext i
        exact block_eq.mp (h i.natAbs) i (by omega) (by omega)
      subst y
      exact mem_iUnion.mpr ⟨0, Or.inl (hd x)⟩
    push Not at h
    obtain ⟨r, hr⟩ := h
    exact mem_iUnion.mpr ⟨r, Or.inr hr⟩
  have hm : Monotone U := by
    intro i j hij p hp
    exact hp.imp_right fun hn he => hn (restrict_block hij he)
  obtain ⟨r, hr⟩ := isCompact_univ.elim_directed_cover U ho hc
    (fun i j => ⟨max i j, hm (le_max_left _ _), hm (le_max_right _ _)⟩)
  exact ⟨r, fun x y he => (hr (mem_univ (x,y))).resolve_right (fun h => h he)⟩

def Reads (s : Set X) (r : ℕ) := ∀ x y : X, block r x = block r y → x ∈ s → y ∈ s

lemma clopen_reads [CompactSpace X] {s : Set X} (hs : IsClopen s) : ∃ r, Reads s r := by
  let V : Set (X × X) := Prod.fst ⁻¹' sᶜ ∪ Prod.snd ⁻¹' s
  have ho : IsOpen V :=
    (hs.isClosed.isOpen_compl.preimage continuous_fst).union
      (hs.isOpen.preimage continuous_snd)
  obtain ⟨r, hr⟩ := local_window ho (fun x => or_iff_not_imp_left.mpr fun h => not_not.mp h)
  exact ⟨r, fun x y h hx => (hr x y h).resolve_left (fun hn => hn hx)⟩

def Recovers (f : X → X) (r : ℕ) : Prop :=
  ∀ (n : ℕ) (x y : X), block (n+r) (f x) = block (n+r) (f y) → block n x = block n y

lemma recover_comp {f g : X → X} {r s : ℕ} (hf : Recovers f r) (hg : Recovers g s) :
    Recovers (f ∘ g) (r+s) := by
  intro n x y h
  rw [show n+(r+s) = (n+s)+r by omega] at h
  exact hg n x y (hf (n+s) (g x) (g y) h)

lemma aut_comm (hX : IsSubshift X) {φ : X ≃ₜ X} (ha : IsAut X φ) :
    ∀ x, φ (σ hX x) = σ hX (φ x) :=
  fun x => Subtype.ext (ha x (σ hX x) rfl)

lemma aut_recovers [CompactSpace X] (hX : IsSubshift X)
    {φ : X ≃ₜ X} (ha : IsAut X φ) : ∃ r, Recovers (φ : X → X) r := by
  let a := fun x : X => (φ.symm x).val 0
  have hcont : Continuous a :=
    (continuous_apply (0 : ℤ)).comp (continuous_subtype_val.comp φ.symm.continuous)
  let V := {p : X × X | a p.1 = a p.2}
  have hv : IsOpen V :=
    (isOpen_discrete {p : Fin k × Fin k | p.1 = p.2}).preimage
      ((hcont.comp continuous_fst).prodMk (hcont.comp continuous_snd))
  obtain ⟨r, hr⟩ := local_window hv (fun _ => rfl)
  have hloc (i : ℤ) : ∀ x y : X,
      (∀ j : ℤ, -(r:ℤ) ≤ j → j ≤ r → (φ x).val (j+i) = (φ y).val (j+i)) →
        x.val i = y.val i := by
    induction i using Int.induction_on with
    | zero =>
      intro x y he
      have h0 : block r (φ x) = block r (φ y) :=
        block_eq.mpr fun j hl hu => by simpa using he j hl hu
      have h1 : a (φ x) = a (φ y) := hr _ _ h0
      simpa [a] using h1
    | succ i ih =>
      intro x y he
      change (σ hX x).val i = (σ hX y).val i
      apply ih
      intro j hl hu
      rw [aut_comm hX ha x, aut_comm hX ha y]
      change (φ x).val (j+i+1) = (φ y).val (j+i+1)
      rw [add_assoc]
      exact he j hl hu
    | pred i ih =>
      intro x y he
      obtain ⟨z, rfl⟩ := σ_surj hX x
      obtain ⟨w, rfl⟩ := σ_surj hX y
      change z.val (-(i:ℤ)-1+1) = w.val (-(i:ℤ)-1+1)
      rw [sub_add_cancel]
      apply ih
      intro j hl hu
      specialize he j hl hu
      rw [aut_comm hX ha z, aut_comm hX ha w] at he
      change (φ z).val (j+(-(i:ℤ)-1)+1) = (φ w).val (j+(-(i:ℤ)-1)+1) at he
      rwa [add_assoc, sub_add_cancel] at he
  refine ⟨r, fun n x y h => block_eq.mpr fun i hi hi' => hloc i x y ?_⟩
  intro j hj hj'
  exact block_eq.mp h (j+i) (by omega) (by omega)

lemma ent_shift (hX : IsSubshift X) {μ : ProbabilityMeasure X} (hμ : μ ∈ fixed (σ hX))
    (n t : ℕ) : ent μ (block n ∘ (σ hX)^[t]) = ent μ (block n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    refine Eq.trans ?_ ih
    unfold ent wt
    refine Finset.sum_congr rfl fun i _ => congrArg negMulLog ?_
    rw [iterate_succ]
    exact hμ _ ((block_clopen n i).preimage ((cont_σ hX).iterate t))

lemma ent_add [Nonempty X] (hX : IsSubshift X) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ fixed (σ hX)) (m n : ℕ) :
    ent μ (block (m+n)) ≤ ent μ (block m) + ent μ (block n) := by
  have hc : Cells (block (X := X) n ∘ (σ hX)^[m+n]) :=
    fun i => ((block_clopen n i).preimage ((cont_σ hX).iterate (m+n))).isOpen.measurableSet
  rw [← ent_shift hX hμ (m+n) n, ← ent_shift hX hμ n (m+n)]
  refine le_trans (ent_refine μ (pair_cells (cells_block m) hc) ?_)
    (ent_pair μ (cells_block m) hc)
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change block m x = block m y at h₁
  change block n ((σ hX)^[m+n] x) = block n ((σ hX)^[m+n] y) at h₂
  apply block_eq.mpr
  intro i hi hi'
  simp only [σ_iter]
  by_cases h : i + n ≤ m
  · exact block_eq.mp h₁ _ (by omega) h
  have hh := block_eq.mp h₂ (i-m) (by omega) (by omega)
  rwa [σ_iter, σ_iter, show i - (m:ℤ) + ↑(m+n) = i + n by omega] at hh

lemma ent_multiple [Nonempty X] (hX : IsSubshift X) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ fixed (σ hX)) (n j : ℕ) (hj : 0 < j) :
    ent μ (block (j*n)) ≤ (j : ℝ) * ent μ (block n) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h | h
    · subst j
      change ent μ (block (1 * n)) ≤ ((1:ℕ):ℝ) * ent μ (block n)
      rw [one_mul, Nat.cast_one, one_mul]
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact (ent_add hX hμ (j*n) n).trans (add_le_add (ih h) le_rfl)

/- A lower bound valid at all block sizes passes through a reversible code.
To see this at size n, concatenate j+1 observations, pay for the inverse at
the outside boundary once, and let j be arbitrarily large. -/
def Rate (a : ℝ) (μ : ProbabilityMeasure X) : Prop :=
  ∀ n : ℕ, (n : ℝ) * a ≤ ent μ (block n)

lemma rate_after [Nonempty X] (hX : IsSubshift X) {μ : ProbabilityMeasure X}
    (hμ : μ ∈ fixed (σ hX)) {a : ℝ} (ha : Rate a μ)
    {f : X → X} (hf : Continuous f) (hc : ∀ x, f (σ hX x) = σ hX (f x))
    {r n : ℕ} (hr : Recovers f r) (hn : r ≤ n) :
    (n : ℝ) * a ≤ ent μ (block n ∘ f) := by
  have hν := fixed_push hf hc (cont_σ hX) hμ
  by_contra! h
  refine arbitrarily_large (sub_pos.mpr h) (b := ent μ (block n ∘ f)) fun j => ?_
  have hm := ent_multiple hX hν n (j+1) (by omega)
  rw [ent_push hf μ (cells_block _), ent_push hf μ (cells_block _)] at hm
  have hcells : Cells (block ((j+1)*n) ∘ f) :=
    fun i => ((block_clopen _ i).preimage hf).isOpen.measurableSet
  have hle : ent μ (block (j*n)) ≤ ent μ (block ((j+1)*n) ∘ f) := by
    apply ent_refine μ hcells
    intro x y he
    exact hr (j*n) x y (restrict_block (by rw [Nat.succ_mul]; omega) he)
  have hb := (ha (j*n)).trans (hle.trans hm)
  push_cast at hb
  linarith only [hb]

def Opportunity (c : ℕ) (δ : ℝ) : Set (ProbabilityMeasure X) :=
  {μ | ∃ φ : X ≃ₜ X, IsAut X φ ∧ Recovers (φ : X → X) c ∧
    ∃ s : Set X, IsClopen s ∧ Reads s c ∧ δ < gain (mass μ s) (mass μ (φ ⁻¹' s))}

lemma opportunity_open [CompactSpace X] (c : ℕ) (δ : ℝ) :
    IsOpen (Opportunity (X := X) c δ) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro μ ⟨φ, ha, hr, s, hs, hrd, hδ⟩
  have hc : Continuous (fun ν : ProbabilityMeasure X =>
      gain (mass ν s) (mass ν (φ ⁻¹' s))) := by
    have h₁ := mass_cont hs
    have h₂ := mass_cont (hs.preimage φ.continuous)
    exact (continuous_negMulLog.comp ((h₁.add h₂).div_const 2)).sub
      (((continuous_negMulLog.comp h₁).add (continuous_negMulLog.comp h₂)).div_const 2)
  exact ⟨_, fun ν hv => ⟨φ, ha, hr, s, hs, hrd, hv⟩, isOpen_lt continuous_const hc, hδ⟩

lemma opportunity_mono {c c' : ℕ} {δ δ' : ℝ} (hc : c ≤ c') (hd : δ' ≤ δ) :
    Opportunity (X := X) c δ ⊆ Opportunity c' δ' := by
  rintro μ ⟨φ, ha, hr, s, hs, hrd, hδ⟩
  exact ⟨φ, ha, fun n x y h => hr n x y (restrict_block (Nat.add_le_add_left hc n) h),
    s, hs, fun x y h => hrd x y (restrict_block hc h), hd.trans_lt hδ⟩

lemma uniform_gain [CompactSpace X] (hX : IsSubshift X)
    (hbad : ∀ μ ∈ fixed (σ hX), ∃ φ : X ≃ₜ X, IsAut X φ ∧
      ((μ : Measure X).map φ ≠ (μ : Measure X))) :
    ∃ (c : ℕ) (δ : ℝ), 0 < c ∧ 0 < δ ∧ fixed (σ hX) ⊆ Opportunity c δ := by
  let U (n : ℕ) := Opportunity (X := X) (n+1) (1/((n:ℝ)+1))
  have hm : Monotone U := by
    intro m n h
    apply opportunity_mono (Nat.succ_le_succ h)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  have cover : fixed (σ hX) ⊆ ⋃ n, U n := by
    intro μ hμ
    obtain ⟨φ, ha, hne⟩ := hbad μ hμ
    obtain ⟨r, hr⟩ := aut_recovers hX ha
    have hx : ∃ s : Set X, IsClopen s ∧ mass μ s ≠ mass μ (φ ⁻¹' s) := by
      by_contra! h
      apply hne
      apply eq_of_clopens (push φ.continuous μ) μ
      intro s hs
      rw [mass_push φ.continuous μ hs.isOpen.measurableSet]
      exact (h s hs).symm
    obtain ⟨s, hs, hd⟩ := hx
    obtain ⟨q, hq⟩ := clopen_reads hs
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt (gain_pos (mass_nn _ _) (mass_nn _ _) hd)
    let n := p + r + q
    have hn : 1/((n:ℝ)+1) ≤ 1/((p:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity)
        (by gcongr; unfold n; omega)
    refine mem_iUnion.mpr ⟨n, φ, ha, ?_, s, hs, ?_, hn.trans_lt hp⟩
    · exact fun t x y he => hr t x y (restrict_block (by unfold n; omega) he)
    · exact fun x y he => hq x y (restrict_block (by unfold n; omega) he)
  obtain ⟨n, hn⟩ := (fixed_compact (cont_σ hX)).elim_directed_cover U
    (fun _ => opportunity_open _ _) cover
    (fun i j => ⟨max i j, hm (le_max_left _ _), hm (le_max_right _ _)⟩)
  exact ⟨n+1, 1/((n:ℝ)+1), by omega, by positivity, hn⟩

/- Each new average is chosen before the outer observation f. The extra
radius r in the induction lets both branches retain every earlier gain. -/
lemma amplify [Nonempty X] (hX : IsSubshift X)
    {c : ℕ} {δ : ℝ} (hall : fixed (σ hX) ⊆ Opportunity c δ)
    {a : ℝ} {μ : ProbabilityMeasure X} (hμ : μ ∈ fixed (σ hX)) (ha : Rate a μ) (t : ℕ) :
    ∃ ν ∈ fixed (σ hX), ∀ (f : X → X), Continuous f →
      (∀ x, f (σ hX x) = σ hX (f x)) → ∀ r : ℕ, Recovers f r → ∀ n : ℕ, t*c+r ≤ n →
        (n : ℝ) * a + (t : ℝ) * δ ≤ ent ν (block n ∘ f) := by
  induction t with
  | zero =>
    refine ⟨μ, hμ, fun f hf hc r hr n hn => ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact rate_after hX hμ ha hf hc hr (by omega)
  | succ t ih =>
    obtain ⟨ν, hν, hb⟩ := ih
    obtain ⟨φ, hφ, hrφ, s, hs, hreads, hgain⟩ := hall hν
    have hcφ := aut_comm hX hφ
    refine ⟨mid ν (push φ.continuous ν), fixed_mid hν
      (fixed_push φ.continuous hcφ (cont_σ hX) hν), ?_⟩
    intro f hf hc r hr n hn
    rw [Nat.succ_mul] at hn
    have h₁ := hb f hf hc r hr n (by omega)
    have h₂ := hb (f ∘ φ) (hf.comp φ.continuous)
      (fun x => by simp only [comp_apply, hcφ, hc]) (r+c)
      (recover_comp hr hrφ) n (by omega)
    have hp : Cells (block n ∘ f) :=
      fun i => ((block_clopen n i).preimage hf).isOpen.measurableSet
    have hmem : ∀ x y, (block n ∘ f) x = (block n ∘ f) y → x ∈ s → y ∈ s := by
      intro x y he
      exact hreads x y (hr c x y (restrict_block (by omega) he))
    have hm := ent_mid ν (push φ.continuous ν) hp hmem
    rw [ent_push φ.continuous ν hp, mass_push φ.continuous ν hs.isOpen.measurableSet,
      comp_assoc] at hm
    rw [Nat.cast_succ]
    linarith only [hm, hgain, h₁, h₂]

/- Choose the number of steps to be divisible by the finitely many requested
window radii. Subadditivity gives the improved bound on each of them for
the same measure. Closedness and compactness give it at every radius. -/
lemma raise_rate [CompactSpace X] [Nonempty X] (hX : IsSubshift X)
    {c : ℕ} {δ : ℝ} (hc : 0 < c) (hall : fixed (σ hX) ⊆ Opportunity c δ)
    {a : ℝ} {μ : ProbabilityMeasure X} (hμ : μ ∈ fixed (σ hX)) (ha : Rate a μ) :
    ∃ ν ∈ fixed (σ hX), Rate (a + δ / c) ν := by
  let b := a + δ / c
  let S (m : ℕ) := {ν : ProbabilityMeasure X | ((m+1 : ℕ):ℝ) * b ≤ ent ν (block (m+1))}
  have hcl (m : ℕ) : IsClosed (S m) :=
    isClosed_le continuous_const (ent_cont (block_clopen (m+1)))
  have hfin (u : Finset ℕ) : (fixed (σ hX) ∩ ⋂ i ∈ u, S i).Nonempty := by
    let t := ∏ i ∈ u, (i+1)
    have ht : 0 < t := Finset.prod_pos fun i _ => Nat.succ_pos i
    obtain ⟨ν, hν, hb⟩ := amplify hX hall hμ ha t
    have hbig : ((t*c:ℕ):ℝ) * b ≤ ent ν (block (t*c)) := by
      have hh := hb id continuous_id (fun _ => rfl) 0
        (fun _ _ _ he => he) (t*c) (by omega)
      have hc' : (c:ℝ) ≠ 0 := by positivity
      rw [show ((t*c:ℕ):ℝ) * b = ((t*c:ℕ):ℝ) * a + t*δ by
        unfold b
        rw [Nat.cast_mul, mul_add, mul_assoc (t:ℝ) (c:ℝ) (δ/c), mul_div_cancel₀ _ hc']]
      exact hh
    refine ⟨ν, hν, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    have hd : i+1 ∣ t := Finset.dvd_prod_of_mem (fun j : ℕ => j+1) hi
    obtain ⟨j, hj⟩ := dvd_mul_of_dvd_left hd c
    rw [mul_comm (i+1)] at hj
    have hjp : 0 < j := by
      have hp : 0 < t*c := Nat.mul_pos ht hc
      rw [hj] at hp
      exact Nat.pos_of_mul_pos_right hp
    rw [hj] at hbig
    have hh := hbig.trans (ent_multiple hX hν (i+1) j hjp)
    rw [Nat.cast_mul, mul_assoc] at hh
    exact le_of_mul_le_mul_left hh (by positivity : (0:ℝ) < j)
  obtain ⟨ν, hν, hh⟩ := (fixed_compact (cont_σ hX)).inter_iInter_nonempty S hcl hfin
  refine ⟨ν, hν, ?_⟩
  rintro (_ | m)
  · rw [Nat.cast_zero, zero_mul]
    exact ent_nn _ _
  exact mem_iInter.mp hh m

lemma common [CompactSpace X] [Nonempty X] (hX : IsSubshift X) :
    ∃ μ ∈ fixed (σ hX), ∀ φ : X ≃ₜ X, IsAut X φ → (μ : Measure X).map φ = μ := by
  by_contra! hbad
  obtain ⟨c, δ, hc, hd, hall⟩ := uniform_gain hX hbad
  have hstep (j : ℕ) :
      ∃ μ ∈ fixed (σ hX), Rate (j * (δ / c)) μ := by
    induction j with
    | zero =>
      obtain ⟨μ, hμ⟩ := fixed_exists (cont_σ hX)
      refine ⟨μ, hμ, fun n => ?_⟩
      rw [Nat.cast_zero, zero_mul, mul_zero]
      exact ent_nn _ _
    | succ j ih =>
      obtain ⟨μ, hμ, ha⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul]
      exact raise_rate hX hc hall hμ ha
  refine arbitrarily_large (b := (Fintype.card (Word k 1):ℝ))
    (show 0 < δ / c by positivity) fun j => ?_
  obtain ⟨μ, _, hm⟩ := hstep j
  have hh := (hm 1).trans (ent_le μ (block 1))
  rwa [Nat.cast_one, one_mul] at hh

end Windows

end CharacteristicShift
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_12669.main := by
  intro k X hX
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX.2.1.isCompact
  let : Nonempty X := hX.1.to_subtype
  obtain ⟨μ, _, hμ⟩ := CharacteristicShift.common hX
  exact ⟨μ, μ.property, hμ⟩
