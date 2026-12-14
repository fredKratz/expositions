import OMAStatements.S_arxiv_2310_13927

-- Problem: On the expected L2-discrepancy of stratified samples from parallel lines
-- Upstream: formal-conjectures statements/arxiv-2310.13927.lean:0 (declaration OMA.S_arxiv_2310_13927.main)
-- Credit: @MattPrig (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Filter Set
open scoped BigOperators

namespace OMA_Proof_arxiv_2310_13927

/-! ### Section 0: Mirror definitions and basic integral helpers -/

private def sq : Set (ℝ × ℝ) :=
  Set.Icc (0, 0) (1, 1)

private def strip' {n : ℕ} (a b : ℝ) (cut : Fin (n + 1) → ℝ) (i : Fin n) :
    Set (ℝ × ℝ) :=
  sq ∩ {x | a * x.1 + b * x.2 ∈ Set.Icc (cut i.castSucc) (cut i.succ)}

private def parallelPartition' {n : ℕ} (a b : ℝ) (cut : Fin (n + 1) → ℝ) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ StrictMono cut ∧
    (∀ x ∈ sq, a * x.1 + b * x.2 ∈ Set.Icc (cut 0) (cut (Fin.last n))) ∧
    ∀ i : Fin n, (volume (strip' a b cut i)).toReal = 1 / (n : ℝ)

private noncomputable def expectedSquaredDiscrepancy' {n : ℕ}
    (strata : Fin n → Set (ℝ × ℝ)) : ℝ :=
  (∑ i : Fin n, ∫ x in sq,
    let rectangle := Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2
    let q := (n : ℝ) * (volume (strata i ∩ rectangle)).toReal
    q * (1 - q)) / (n : ℝ) ^ 2

private lemma sq_eq_prod : sq = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [sq, Set.mem_Icc, Set.mem_prod, Prod.mk_le_mk]
  tauto

private lemma measurableSet_sq : MeasurableSet sq := by
  rw [sq_eq_prod]
  exact measurableSet_Icc.prod measurableSet_Icc

private lemma volume_sq : volume sq = 1 := by
  rw [sq_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

private lemma measurableSet_strip' {n : ℕ} (a b : ℝ) (cut : Fin (n + 1) → ℝ) (i : Fin n) :
    MeasurableSet (strip' a b cut i) := by
  refine measurableSet_sq.inter ?_
  have hcont : Continuous (fun x : ℝ × ℝ => a * x.1 + b * x.2) := by fun_prop
  exact measurableSet_Icc.preimage hcont.measurable

private lemma volume_le_one_of_subset_sq {S : Set (ℝ × ℝ)} (hS : S ⊆ sq) :
    volume S ≤ 1 := by
  calc volume S ≤ volume sq := measure_mono hS
    _ = 1 := volume_sq

private lemma volume_ne_top_of_subset_sq {S : Set (ℝ × ℝ)} (hS : S ⊆ sq) :
    volume S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (volume_le_one_of_subset_sq hS)

private lemma integral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private lemma integral_poly_ab (a b c0 c1 c2 c3 : ℝ) :
    ∫ x in a..b, (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) =
      c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3 +
        c3 * (b ^ 4 - a ^ 4) / 4 := by
  let F : ℝ → ℝ := fun x => c0 * x + c1 * x ^ 2 / 2 + c2 * x ^ 3 / 3 + c3 * x ^ 4 / 4
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c0 * t) (c0 * 1) x := (hasDerivAt_id x).const_mul c0
    have h2 : HasDerivAt (fun t : ℝ => c1 * t ^ 2 / 2) (c1 * (2 * x ^ 1) / 2) x :=
      ((hasDerivAt_pow 2 x).const_mul c1).div_const 2
    have h3 : HasDerivAt (fun t : ℝ => c2 * t ^ 3 / 3) (c2 * (3 * x ^ 2) / 3) x :=
      ((hasDerivAt_pow 3 x).const_mul c2).div_const 3
    have h4 : HasDerivAt (fun t : ℝ => c3 * t ^ 4 / 4) (c3 * (4 * x ^ 3) / 4) x :=
      ((hasDerivAt_pow 4 x).const_mul c3).div_const 4
    have hsum : HasDerivAt F (c0 * 1 + c1 * (2 * x ^ 1) / 2 + c2 * (3 * x ^ 2) / 3 + c3 * (4 * x ^ 3) / 4) x :=
      ((h1.add h2).add h3).add h4
    convert hsum using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

private lemma div_lt_div_neg {x y c : ℝ} (hxy : x < y) (hc : c < 0) : y / c < x / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right hxy (inv_lt_zero.mpr hc)

private lemma div_le_div_nonpos {x y c : ℝ} (hxy : x ≤ y) (hc : c ≤ 0) : y / c ≤ x / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right hxy (inv_nonpos.mpr hc)

private lemma fin_sum_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcs : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun i => by ext; simp
    simp_rw [hcs]
    rw [ih (fun i => f i.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]
    ring

/-! ### Section 1: Symmetry reduction to `b = 1` and `-1 ≤ a ≤ 1` -/

private lemma swap_strip {n : ℕ} (a b : ℝ) (cut : Fin (n + 1) → ℝ) (i : Fin n) :
    Prod.swap ⁻¹' strip' a b cut i = strip' b a cut i := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, strip', Set.mem_inter_iff, Set.mem_setOf_eq, Prod.swap_prod_mk,
    sq_eq_prod, Set.mem_prod, Set.mem_Icc]
  constructor <;> intro ⟨⟨hx, hy⟩, h1, h2⟩ <;> exact ⟨⟨hy, hx⟩, by linarith, by linarith⟩

private lemma swap_volume_strip {n : ℕ} (a b : ℝ) (cut : Fin (n + 1) → ℝ) (i : Fin n) :
    volume (strip' b a cut i) = volume (strip' a b cut i) := by
  rw [← swap_strip a b cut i]
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  exact hmp.measure_preimage (measurableSet_strip' a b cut i).nullMeasurableSet

private lemma swap_parallelPartition {n : ℕ} {a b : ℝ} {cut : Fin (n + 1) → ℝ}
    (h : parallelPartition' a b cut) : parallelPartition' b a cut := by
  rcases h with ⟨hab, hmono, hcov, hvol⟩
  refine ⟨hab.symm, hmono, ?_, ?_⟩
  · intro x hx
    have hsw : Prod.swap x ∈ sq := by
      rw [sq_eq_prod] at hx ⊢
      exact ⟨hx.2, hx.1⟩
    have := hcov (Prod.swap x) hsw
    simpa [add_comm] using this
  · intro i
    rw [swap_volume_strip a b cut i]
    exact hvol i

private lemma swap_discrepancy {n : ℕ} (a b : ℝ) (cut : Fin (n + 1) → ℝ) :
    expectedSquaredDiscrepancy' (strip' b a cut) = expectedSquaredDiscrepancy' (strip' a b cut) := by
  unfold expectedSquaredDiscrepancy'
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hsq_pre : Prod.swap ⁻¹' sq = sq := by
    ext ⟨x, y⟩; simp [sq_eq_prod, and_comm]
  -- Direct change of variables via `MeasurePreserving.setIntegral_preimage_emb`
  have heq : ∀ x : ℝ × ℝ,
      volume (strip' b a cut i ∩ (Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2)) =
        volume (strip' a b cut i ∩ (Set.Ico 0 (Prod.swap x).1 ×ˢ Set.Ico 0 (Prod.swap x).2)) := by
    intro ⟨x1, x2⟩
    have hset : Prod.swap ⁻¹' (strip' a b cut i ∩ (Set.Ico 0 x2 ×ˢ Set.Ico 0 x1)) =
        strip' b a cut i ∩ (Set.Ico 0 x1 ×ˢ Set.Ico 0 x2) := by
      rw [Set.preimage_inter, swap_strip]
      congr 1
      ext ⟨u, v⟩; simp [Set.mem_prod, and_comm]
    rw [← hset]
    exact hmp.measure_preimage ((measurableSet_strip' a b cut i).inter
      (measurableSet_Ico.prod measurableSet_Ico)).nullMeasurableSet
  simp_rw [heq]
  have hset_int := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun x : ℝ × ℝ =>
      let q := (n : ℝ) * (volume (strip' a b cut i ∩ (Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2))).toReal
      q * (1 - q)) sq
  rw [hsq_pre] at hset_int
  exact hset_int

private lemma scale_pos_reduction {n : ℕ} {a b : ℝ} {cut : Fin (n + 1) → ℝ}
    (hb : 0 < b) (h : parallelPartition' a b cut) :
    let a' := a / b
    let cut' := fun i => cut i / b
    parallelPartition' a' 1 cut' ∧
      expectedSquaredDiscrepancy' (strip' a' 1 cut') = expectedSquaredDiscrepancy' (strip' a b cut) := by
  intro a' cut'
  have hstrip : ∀ i : Fin n, strip' a' 1 cut' i = strip' a b cut i := by
    intro i
    ext ⟨u, v⟩
    simp only [strip', Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, a', cut', one_mul]
    constructor <;> intro ⟨hsq, h1, h2⟩ <;> refine ⟨hsq, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right h1 hb.le
      rw [div_mul_cancel₀ _ hb.ne'] at this
      linarith [show (a / b * u + v) * b = a * u + b * v by field_simp [hb.ne']]
    · have := mul_le_mul_of_nonneg_right h2 hb.le
      rw [div_mul_cancel₀ _ hb.ne'] at this
      linarith [show (a / b * u + v) * b = a * u + b * v by field_simp [hb.ne']]
    · rw [div_le_iff₀ hb]
      linarith [show (a / b * u + v) * b = a * u + b * v by field_simp [hb.ne']]
    · rw [le_div_iff₀ hb]
      linarith [show (a / b * u + v) * b = a * u + b * v by field_simp [hb.ne']]
  rcases h with ⟨_, hmono, hcov, hvol⟩
  refine ⟨⟨Or.inr one_ne_zero, fun i j hij => div_lt_div_of_pos_right (hmono hij) hb, ?_, ?_⟩, ?_⟩
  · intro ⟨u, v⟩ hx
    obtain ⟨h1, h2⟩ := hcov ⟨u, v⟩ hx
    simp only [Set.mem_Icc, a', cut', one_mul]
    constructor
    · rw [div_le_iff₀ hb]
      linarith [show (a / b * u + v) * b = a * u + b * v by field_simp [hb.ne']]
    · rw [le_div_iff₀ hb]
      linarith [show (a / b * u + v) * b = a * u + b * v by field_simp [hb.ne']]
  · intro i; rw [hstrip i]; exact hvol i
  · unfold expectedSquaredDiscrepancy'; simp_rw [hstrip]

private lemma scale_neg_reduction {n : ℕ} {a b : ℝ} {cut : Fin (n + 1) → ℝ}
    (hb : b < 0) (h : parallelPartition' a b cut) :
    let a' := a / b
    let cut' := fun i : Fin (n + 1) => cut (Fin.rev i) / b
    parallelPartition' a' 1 cut' ∧
      expectedSquaredDiscrepancy' (strip' a' 1 cut') = expectedSquaredDiscrepancy' (strip' a b cut) := by
  intro a' cut'
  have hrev_cast : ∀ i : Fin n, Fin.rev i.castSucc = (Fin.rev i).succ := by
    intro i; ext; simp [Fin.rev]; omega
  have hrev_succ : ∀ i : Fin n, Fin.rev i.succ = (Fin.rev i).castSucc := by
    intro i; ext; simp [Fin.rev]
  have hstrip : ∀ i : Fin n, strip' a' 1 cut' i = strip' a b cut (Fin.rev i) := by
    intro i
    ext ⟨u, v⟩
    simp only [strip', Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, a', cut', one_mul,
      hrev_cast, hrev_succ]
    have hmul : (a / b * u + v) * b = a * u + b * v := by field_simp [hb.ne]
    constructor <;> intro ⟨hsq, h1, h2⟩ <;> refine ⟨hsq, ?_, ?_⟩
    · have := mul_le_mul_of_nonpos_right h2 hb.le
      rw [div_mul_cancel₀ _ hb.ne] at this
      linarith
    · have := mul_le_mul_of_nonpos_right h1 hb.le
      rw [div_mul_cancel₀ _ hb.ne] at this
      linarith
    · rw [div_le_iff_of_neg hb]
      linarith
    · rw [le_div_iff_of_neg hb]
      linarith
  rcases h with ⟨_, hmono, hcov, hvol⟩
  refine ⟨⟨Or.inr one_ne_zero, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    exact div_lt_div_neg (hmono hrev) hb
  · intro ⟨u, v⟩ hx
    obtain ⟨h1, h2⟩ := hcov ⟨u, v⟩ hx
    simp only [Set.mem_Icc, a', cut', one_mul, Fin.rev_zero, Fin.rev_last]
    have hmul : (a / b * u + v) * b = a * u + b * v := by field_simp [hb.ne]
    constructor
    · rw [div_le_iff_of_neg hb]; linarith
    · rw [le_div_iff_of_neg hb]; linarith
  · intro i; rw [hstrip i]; exact hvol (Fin.rev i)
  · unfold expectedSquaredDiscrepancy'
    congr 1
    simp_rw [hstrip]
    exact Equiv.sum_comp Fin.revPerm (fun j : Fin n =>
      ∫ x in sq,
        let rectangle := Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2
        let q := (n : ℝ) * (volume (strip' a b cut j ∩ rectangle)).toReal
        q * (1 - q))

/-! ### Section 2: Exact Fubini identity for `∫ q(1 - q)` -/

private def K (p1 p2 : ℝ × ℝ) : ℝ :=
  (1 - p1.1) * (1 - p1.2) - (1 - max p1.1 p2.1) * (1 - max p1.2 p2.2)

private lemma K_lip_right {p1 p2 p2' : ℝ × ℝ}
    (hp1 : p1 ∈ sq) (hp2 : p2 ∈ sq) (hp2' : p2' ∈ sq) :
    |K p1 p2 - K p1 p2'| ≤ |p2.1 - p2'.1| + |p2.2 - p2'.2| := by
  rw [sq_eq_prod] at hp1 hp2 hp2'
  rcases hp1 with ⟨⟨h11l, h11u⟩, ⟨h12l, h12u⟩⟩
  rcases hp2 with ⟨⟨h21l, h21u⟩, ⟨h22l, h22u⟩⟩
  rcases hp2' with ⟨⟨h31l, h31u⟩, ⟨h32l, h32u⟩⟩
  unfold K
  set A := 1 - max p1.1 p2.1
  set A' := 1 - max p1.1 p2'.1
  set B := 1 - max p1.2 p2.2
  set B' := 1 - max p1.2 p2'.2
  have hA_bd : |A| ≤ 1 := by
    rw [abs_le]; constructor <;> [linarith [max_le h11u h21u]; linarith [le_max_left p1.1 p2.1]]
  have hB'_bd : |B'| ≤ 1 := by
    rw [abs_le]; constructor <;> [linarith [max_le h12u h32u]; linarith [le_max_left p1.2 p2'.2]]
  have hdiff : ((1 - p1.1) * (1 - p1.2) - A * B) - ((1 - p1.1) * (1 - p1.2) - A' * B') =
      (A' - A) * B' + A * (B' - B) := by ring
  rw [hdiff]
  have hmax1 : |A' - A| ≤ |p2.1 - p2'.1| := by
    have : A' - A = max p1.1 p2.1 - max p1.1 p2'.1 := by dsimp only [A, A']; ring
    rw [this, max_comm p1.1 p2.1, max_comm p1.1 p2'.1]
    exact abs_max_sub_max_le_abs p2.1 p2'.1 p1.1
  have hmax2 : |B' - B| ≤ |p2.2 - p2'.2| := by
    have : B' - B = max p1.2 p2.2 - max p1.2 p2'.2 := by dsimp only [B, B']; ring
    rw [this, max_comm p1.2 p2.2, max_comm p1.2 p2'.2]
    exact abs_max_sub_max_le_abs p2.2 p2'.2 p1.2
  calc |(A' - A) * B' + A * (B' - B)|
      ≤ |(A' - A) * B'| + |A * (B' - B)| := abs_add_le _ _
    _ = |A' - A| * |B'| + |A| * |B' - B| := by rw [abs_mul, abs_mul]
    _ ≤ |A' - A| * 1 + 1 * |B' - B| := by gcongr
    _ ≤ |p2.1 - p2'.1| + |p2.2 - p2'.2| := by linarith

private noncomputable def chiRect (x p : ℝ × ℝ) : ℝ :=
  if p.1 < x.1 ∧ p.2 < x.2 then 1 else 0

private lemma measurable_chiRect : Measurable (fun xp : (ℝ × ℝ) × (ℝ × ℝ) => chiRect xp.1 xp.2) := by
  unfold chiRect
  have h1 : MeasurableSet {xp : (ℝ × ℝ) × (ℝ × ℝ) | xp.2.1 < xp.1.1} :=
    isOpen_lt (by fun_prop) (by fun_prop) |>.measurableSet
  have h2 : MeasurableSet {xp : (ℝ × ℝ) × (ℝ × ℝ) | xp.2.2 < xp.1.2} :=
    isOpen_lt (by fun_prop) (by fun_prop) |>.measurableSet
  exact measurable_const.ite (h1.inter h2) measurable_const

private lemma volume_inter_rect_eq_integral {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hSsub : S ⊆ sq) (x : ℝ × ℝ) :
    (volume (S ∩ (Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2))).toReal = ∫ p in S, chiRect x p := by
  have hchi_eq : ∀ p ∈ S, chiRect x p = (Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2).indicator (fun _ => (1 : ℝ)) p := by
    intro p hp
    have hpsq := hSsub hp
    rw [sq_eq_prod] at hpsq
    simp only [chiRect, Set.indicator, Set.mem_prod, Set.mem_Ico, hpsq.1.1, hpsq.2.1, true_and]
  rw [setIntegral_congr_fun hSm hchi_eq]
  rw [integral_indicator (measurableSet_Ico.prod measurableSet_Ico)]
  rw [Measure.restrict_restrict (measurableSet_Ico.prod measurableSet_Ico)]
  rw [setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  rfl

private lemma integral_chiRect_sq {p : ℝ × ℝ} (hp : p ∈ sq) :
    ∫ x in sq, chiRect x p = (1 - p.1) * (1 - p.2) := by
  rw [sq_eq_prod] at hp
  have hchi : ∀ x ∈ sq, chiRect x p = (Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1).indicator (fun _ => (1 : ℝ)) x := by
    intro x hx
    rw [sq_eq_prod] at hx
    simp only [chiRect, Set.indicator, Set.mem_prod, Set.mem_Ioc, hx.1.2, hx.2.2, and_true]
  rw [setIntegral_congr_fun measurableSet_sq hchi]
  rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
  rw [Measure.restrict_restrict (measurableSet_Ioc.prod measurableSet_Ioc)]
  have hinter : (Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1) ∩ sq = Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1 := by
    rw [Set.inter_eq_left, sq_eq_prod]
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨⟨le_trans hp.1.1 hu1.le, hu2⟩, ⟨le_trans hp.2.1 hv1.le, hv2⟩⟩
  rw [hinter, setIntegral_const, smul_eq_mul, mul_one]
  change (volume (Set.Ioc p.1 1 ×ˢ Set.Ioc p.2 1)).toReal = (1 - p.1) * (1 - p.2)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.1.2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.2)]

private lemma integral_chiRect_mul_sq {p1 p2 : ℝ × ℝ} (hp1 : p1 ∈ sq) (hp2 : p2 ∈ sq) :
    ∫ x in sq, chiRect x p1 * chiRect x p2 = (1 - max p1.1 p2.1) * (1 - max p1.2 p2.2) := by
  have hmax_mem : (max p1.1 p2.1, max p1.2 p2.2) ∈ sq := by
    rw [sq_eq_prod] at hp1 hp2 ⊢
    exact ⟨⟨le_max_of_le_left hp1.1.1, max_le hp1.1.2 hp2.1.2⟩,
           ⟨le_max_of_le_left hp1.2.1, max_le hp1.2.2 hp2.2.2⟩⟩
  have hprod : ∀ x : ℝ × ℝ, chiRect x p1 * chiRect x p2 = chiRect x (max p1.1 p2.1, max p1.2 p2.2) := by
    intro x
    unfold chiRect
    simp only [max_lt_iff]
    by_cases h1 : p1.1 < x.1 <;> by_cases h2 : p2.1 < x.1 <;>
      by_cases h3 : p1.2 < x.2 <;> by_cases h4 : p2.2 < x.2 <;> simp [h1, h2, h3, h4]
  simp_rw [hprod]
  exact integral_chiRect_sq hmax_mem

private lemma integral_q_mul_one_sub_q {n : ℕ} {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hSsub : S ⊆ sq) (hSvol : (volume S).toReal = 1 / (n : ℝ)) :
    (∫ x in sq,
      let rectangle := Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2
      let q := (n : ℝ) * (volume (S ∩ rectangle)).toReal
      q * (1 - q)) =
    (n : ℝ) ^ 2 * ∫ p1 in S, ∫ p2 in S, K p1 p2 := by
  haveI : IsFiniteMeasure (volume.restrict sq) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt volume_sq.le ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (volume_le_one_of_subset_sq hSsub) ENNReal.one_lt_top⟩
  have hchi_bd : ∀ x p : ℝ × ℝ, ‖chiRect x p‖ ≤ 1 := by
    intro x p; unfold chiRect; split_ifs <;> norm_num
  have hchi_int : Integrable (fun xp : (ℝ × ℝ) × (ℝ × ℝ) => chiRect xp.1 xp.2)
      ((volume.restrict sq).prod (volume.restrict S)) :=
    Integrable.of_bound measurable_chiRect.aestronglyMeasurable 1 (ae_of_all _ fun xp => hchi_bd xp.1 xp.2)
  let g : (ℝ × ℝ) → ℝ := fun x => ∫ p in S, chiRect x p
  have hg_meas : StronglyMeasurable g := measurable_chiRect.stronglyMeasurable.integral_prod_right'
  have hg_bd : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    calc ‖∫ p in S, chiRect x p‖ ≤ ∫ p in S, ‖chiRect x p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _p in S, (1 : ℝ) := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const 1) (ae_of_all _ fun p => hchi_bd x p)
      _ = (volume S).toReal := by rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
      _ ≤ 1 := by
        have hle := volume_le_one_of_subset_sq hSsub
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hg_int : Integrable g (volume.restrict sq) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_bd)
  have hg2_int : Integrable (fun x => g x ^ 2) (volume.restrict sq) :=
    Integrable.of_bound (hg_meas.pow 2).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [norm_pow]
        calc ‖g x‖ ^ 2 ≤ 1 ^ 2 := by gcongr; exact hg_bd x
          _ = 1 := one_pow 2)
  -- Rewrite integrand using `g x`
  have hrew : ∀ x : ℝ × ℝ,
      ((n : ℝ) * (volume (S ∩ (Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2))).toReal) *
        (1 - (n : ℝ) * (volume (S ∩ (Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2))).toReal) =
      (n : ℝ) * g x - (n : ℝ) ^ 2 * (g x) ^ 2 := by
    intro x
    rw [volume_inter_rect_eq_integral hSm hSsub x]
    dsimp only [g]
    ring
  simp_rw [hrew]
  rw [integral_sub (hg_int.const_mul _) (hg2_int.const_mul _),
    integral_const_mul, integral_const_mul]
  -- Part 1: ∫ x in sq, g x = ∫ p1 in S, (1 - p1.1) * (1 - p1.2)
  have hpart1 : ∫ x in sq, g x = ∫ p1 in S, (1 - p1.1) * (1 - p1.2) := by
    dsimp only [g]
    rw [integral_integral_swap hchi_int]
    refine setIntegral_congr_fun hSm fun p hp => integral_chiRect_sq (hSsub hp)
  -- Part 2: ∫ x in sq, (g x)^2 = ∫ p1 in S, ∫ p2 in S, (1 - max p1.1 p2.1) * (1 - max p1.2 p2.2)
  have hchi2_meas : Measurable (fun xpp : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      chiRect xpp.1 xpp.2.1 * chiRect xpp.1 xpp.2.2) :=
    (measurable_chiRect.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (measurable_chiRect.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hchi2_int : Integrable (fun xpp : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      chiRect xpp.1 xpp.2.1 * chiRect xpp.1 xpp.2.2)
      ((volume.restrict sq).prod ((volume.restrict S).prod (volume.restrict S))) :=
    Integrable.of_bound hchi2_meas.aestronglyMeasurable 1 (ae_of_all _ fun xpp => by
      rw [norm_mul]
      calc ‖chiRect xpp.1 xpp.2.1‖ * ‖chiRect xpp.1 xpp.2.2‖ ≤ 1 * 1 := by
            gcongr; exact hchi_bd _ _; exact hchi_bd _ _
        _ = 1 := one_mul 1)
  have hpart2 : ∫ x in sq, g x ^ 2 =
      ∫ p1 in S, ∫ p2 in S, (1 - max p1.1 p2.1) * (1 - max p1.2 p2.2) := by
    have hg2 : ∀ x : ℝ × ℝ, g x ^ 2 = ∫ pp, chiRect x pp.1 * chiRect x pp.2 ∂((volume.restrict S).prod (volume.restrict S)) := by
      intro x
      rw [pow_two, integral_prod_mul (f := fun p => chiRect x p) (g := fun p => chiRect x p)]
    simp_rw [hg2]
    rw [integral_integral_swap hchi2_int]
    have hprod_eq : (volume.restrict S).prod (volume.restrict S) = volume.restrict (S ×ˢ S) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hK2_int : Integrable (fun pp : (ℝ × ℝ) × (ℝ × ℝ) =>
        (1 - max pp.1.1 pp.2.1) * (1 - max pp.1.2 pp.2.2))
        ((volume.restrict S).prod (volume.restrict S)) := by
      have hcont : Continuous (fun pp : (ℝ × ℝ) × (ℝ × ℝ) =>
          (1 - max pp.1.1 pp.2.1) * (1 - max pp.1.2 pp.2.2)) := by fun_prop
      refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem (hSm.prod hSm)] with pp ⟨hp1, hp2⟩
      have h1 := hSsub hp1; have h2 := hSsub hp2
      rw [sq_eq_prod] at h1 h2
      have hb1 : |1 - max pp.1.1 pp.2.1| ≤ 1 := by
        rw [abs_le]; constructor <;> [linarith [max_le h1.1.2 h2.1.2]; linarith [h1.1.1, le_max_left pp.1.1 pp.2.1]]
      have hb2 : |1 - max pp.1.2 pp.2.2| ≤ 1 := by
        rw [abs_le]; constructor <;> [linarith [max_le h1.2.2 h2.2.2]; linarith [h1.2.1, le_max_left pp.1.2 pp.2.2]]
      rw [Real.norm_eq_abs, abs_mul]
      calc |1 - max pp.1.1 pp.2.1| * |1 - max pp.1.2 pp.2.2| ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    have hae : (fun pp : (ℝ × ℝ) × (ℝ × ℝ) => ∫ x in sq, chiRect x pp.1 * chiRect x pp.2) =ᵐ[(volume.restrict S).prod (volume.restrict S)]
        (fun pp : (ℝ × ℝ) × (ℝ × ℝ) => (1 - max pp.1.1 pp.2.1) * (1 - max pp.1.2 pp.2.2)) := by
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem (hSm.prod hSm)] with pp ⟨hp1, hp2⟩
      exact integral_chiRect_mul_sq (hSsub hp1) (hSsub hp2)
    rw [integral_congr_ae hae, integral_prod _ hK2_int]
  rw [hpart1, hpart2]
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hpart1' : (n : ℝ) * ∫ p1 in S, (1 - p1.1) * (1 - p1.2) =
      (n : ℝ) ^ 2 * ∫ p1 in S, ∫ _p2 in S, (1 - p1.1) * (1 - p1.2) := by
    have hinner : ∀ p1 : ℝ × ℝ, ∫ _p2 in S, (1 - p1.1) * (1 - p1.2) =
        (1 / (n : ℝ)) * ((1 - p1.1) * (1 - p1.2)) := by
      intro p1
      rw [setIntegral_const, smul_eq_mul]
      change (volume S).toReal * ((1 - p1.1) * (1 - p1.2)) = _
      rw [hSvol]
    simp_rw [hinner, integral_const_mul]
    field_simp [hn_pos.ne']
  rw [hpart1', ← mul_sub]
  congr 1
  have hI1 : Integrable (fun p1 : ℝ × ℝ => ∫ _p2 in S, (1 - p1.1) * (1 - p1.2)) (volume.restrict S) := by
    have hcont : Continuous (fun p1 : ℝ × ℝ => (volume S).toReal * ((1 - p1.1) * (1 - p1.2))) := by fun_prop
    refine Integrable.of_bound ?_ 1 ?_
    · have : (fun p1 : ℝ × ℝ => ∫ _p2 in S, (1 - p1.1) * (1 - p1.2)) =
          fun p1 => (volume S).toReal * ((1 - p1.1) * (1 - p1.2)) := by
        ext p1; rw [setIntegral_const, smul_eq_mul]; rfl
      rw [this]; exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hSm] with p1 hp1
      rw [setIntegral_const, smul_eq_mul]
      change ‖(volume S).toReal * ((1 - p1.1) * (1 - p1.2))‖ ≤ 1
      have h1 := hSsub hp1; rw [sq_eq_prod] at h1
      have hv : (volume S).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using volume_le_one_of_subset_sq hSsub)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
        abs_of_nonneg (sub_nonneg.mpr h1.1.2), abs_of_nonneg (sub_nonneg.mpr h1.2.2)]
      have hprod1 : (1 - p1.1) * (1 - p1.2) ≤ 1 := by nlinarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2]
      have hprod0 : 0 ≤ (1 - p1.1) * (1 - p1.2) := mul_nonneg (sub_nonneg.mpr h1.1.2) (sub_nonneg.mpr h1.2.2)
      nlinarith [hprod1, hprod0, hv, ENNReal.toReal_nonneg (a := volume S)]
  have hI2 : Integrable (fun p1 : ℝ × ℝ => ∫ p2 in S, (1 - max p1.1 p2.1) * (1 - max p1.2 p2.2)) (volume.restrict S) := by
    have hcont : Continuous (fun pp : (ℝ × ℝ) × (ℝ × ℝ) => (1 - max pp.1.1 pp.2.1) * (1 - max pp.1.2 pp.2.2)) := by fun_prop
    refine Integrable.of_bound hcont.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hSm] with p1 hp1
    calc ‖∫ p2 in S, (1 - max p1.1 p2.1) * (1 - max p1.2 p2.2)‖
        ≤ ∫ p2 in S, ‖(1 - max p1.1 p2.1) * (1 - max p1.2 p2.2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _p2 in S, (1 : ℝ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1) ?_
          filter_upwards [ae_restrict_mem hSm] with p2 hp2
          have h1 := hSsub hp1; have h2 := hSsub hp2; rw [sq_eq_prod] at h1 h2
          have hb1 : |1 - max p1.1 p2.1| ≤ 1 := by
            rw [abs_le]; constructor <;> [linarith [max_le h1.1.2 h2.1.2]; linarith [h1.1.1, le_max_left p1.1 p2.1]]
          have hb2 : |1 - max p1.2 p2.2| ≤ 1 := by
            rw [abs_le]; constructor <;> [linarith [max_le h1.2.2 h2.2.2]; linarith [h1.2.1, le_max_left p1.2 p2.2]]
          rw [Real.norm_eq_abs, abs_mul]
          calc |1 - max p1.1 p2.1| * |1 - max p1.2 p2.2| ≤ 1 * 1 := by gcongr
            _ = 1 := one_mul 1
      _ = (volume S).toReal := by rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
      _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using volume_le_one_of_subset_sq hSsub)
  rw [← integral_sub hI1 hI2]
  refine setIntegral_congr_fun hSm fun p1 hp1 => ?_
  have hsub2 : Integrable (fun p2 : ℝ × ℝ => (1 - max p1.1 p2.1) * (1 - max p1.2 p2.2)) (volume.restrict S) := by
    have hcont : Continuous (fun p2 : ℝ × ℝ => (1 - max p1.1 p2.1) * (1 - max p1.2 p2.2)) := by fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hSm] with p2 hp2
    have h1 := hSsub hp1; have h2 := hSsub hp2; rw [sq_eq_prod] at h1 h2
    have hb1 : |1 - max p1.1 p2.1| ≤ 1 := by
      rw [abs_le]; constructor <;> [linarith [max_le h1.1.2 h2.1.2]; linarith [h1.1.1, le_max_left p1.1 p2.1]]
    have hb2 : |1 - max p1.2 p2.2| ≤ 1 := by
      rw [abs_le]; constructor <;> [linarith [max_le h1.2.2 h2.2.2]; linarith [h1.2.1, le_max_left p1.2 p2.2]]
    rw [Real.norm_eq_abs, abs_mul]
    calc |1 - max p1.1 p2.1| * |1 - max p1.2 p2.2| ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  rw [← integral_sub (integrable_const _) hsub2]
  rfl

/-! ### Section 3: Slice geometry, shear substitution, and 1D rescaling -/

private def tMin (a : ℝ) : ℝ := min 0 a
private def tMax (a : ℝ) : ℝ := max 1 (1 + a)

private lemma tMin_le_tMax (a : ℝ) : tMin a ≤ tMax a := by
  unfold tMin tMax
  linarith [min_le_left 0 a, le_max_left 1 (1 + a)]

private lemma tMax_sub_tMin {a : ℝ} (ha : |a| ≤ 1) : tMax a - tMin a ≤ 2 := by
  rw [abs_le] at ha
  unfold tMin tMax
  rcases le_total 0 a with h0 | h0
  · rw [min_eq_left h0, max_eq_right (by linarith)]; linarith
  · rw [min_eq_right h0, max_eq_left (by linarith)]; linarith

private lemma mem_Icc_tMin_tMax {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ sq) :
    a * p.1 + p.2 ∈ Set.Icc (tMin a) (tMax a) := by
  rw [sq_eq_prod] at hp
  rcases hp with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  unfold tMin tMax
  constructor
  · rcases le_total 0 a with h0 | h0
    · rw [min_eq_left h0]; nlinarith
    · rw [min_eq_right h0]; nlinarith
  · rcases le_total 0 a with h0 | h0
    · rw [max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_left (by linarith)]; nlinarith

private noncomputable def slL (a t : ℝ) : ℝ :=
  if 0 < a then max 0 ((t - 1) / a)
  else if a < 0 then max 0 (t / a)
  else 0

private noncomputable def slR (a t : ℝ) : ℝ :=
  if 0 < a then min 1 (t / a)
  else if a < 0 then min 1 ((t - 1) / a)
  else 1

private noncomputable def slLen (a t : ℝ) : ℝ := slR a t - slL a t

private noncomputable def slicePt (a t α : ℝ) : ℝ × ℝ :=
  let u := (1 - α) * slL a t + α * slR a t
  (u, t - a * u)

private lemma slL_mem_Icc (a t : ℝ) (ht : t ∈ Set.Icc (tMin a) (tMax a)) :
    slL a t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold slL tMin tMax at *
  split_ifs with hpos hneg
  · rw [min_eq_left hpos.le, max_eq_right (by linarith)] at ht
    exact ⟨le_max_left _ _, max_le zero_le_one ((div_le_one hpos).mpr (by linarith [ht.2]))⟩
  · rw [min_eq_right hneg.le, max_eq_left (by linarith)] at ht
    exact ⟨le_max_left _ _, max_le zero_le_one ((div_le_one_of_neg hneg).mpr ht.1)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma slR_mem_Icc (a t : ℝ) (ht : t ∈ Set.Icc (tMin a) (tMax a)) :
    slR a t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold slR tMin tMax at *
  split_ifs with hpos hneg
  · rw [min_eq_left hpos.le, max_eq_right (by linarith)] at ht
    exact ⟨le_min zero_le_one (div_nonneg ht.1 hpos.le), min_le_left _ _⟩
  · rw [min_eq_right hneg.le, max_eq_left (by linarith)] at ht
    exact ⟨le_min zero_le_one (div_nonneg_of_nonpos (by linarith [ht.2]) hneg.le), min_le_left _ _⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma slL_le_slR (a t : ℝ) (ht : t ∈ Set.Icc (tMin a) (tMax a)) :
    slL a t ≤ slR a t := by
  unfold slL slR tMin tMax at *
  split_ifs with hpos hneg
  · rw [min_eq_left hpos.le, max_eq_right (by linarith)] at ht
    refine max_le (le_min zero_le_one (div_nonneg ht.1 hpos.le)) ?_
    exact le_min ((div_le_one hpos).mpr (by linarith [ht.2]))
      (div_le_div_of_nonneg_right (by linarith) hpos.le)
  · rw [min_eq_right hneg.le, max_eq_left (by linarith)] at ht
    refine max_le (le_min zero_le_one (div_nonneg_of_nonpos (by linarith [ht.2]) hneg.le)) ?_
    exact le_min ((div_le_one_of_neg hneg).mpr ht.1)
      (div_le_div_nonpos (by linarith) hneg.le)
  · exact zero_le_one

private lemma slLen_nonneg (a t : ℝ) (ht : t ∈ Set.Icc (tMin a) (tMax a)) :
    0 ≤ slLen a t := sub_nonneg.mpr (slL_le_slR a t ht)

private lemma slLen_le_one (a t : ℝ) (ht : t ∈ Set.Icc (tMin a) (tMax a)) :
    slLen a t ≤ 1 := by
  have hL := slL_mem_Icc a t ht
  have hR := slR_mem_Icc a t ht
  unfold slLen; linarith [hL.1, hR.2]

private lemma mem_slice_iff {a t u : ℝ} (ht : t ∈ Set.Icc (tMin a) (tMax a)) :
    (u ∈ Set.Icc (0 : ℝ) 1 ∧ t - a * u ∈ Set.Icc (0 : ℝ) 1) ↔
      u ∈ Set.Icc (slL a t) (slR a t) := by
  unfold slL slR tMin tMax at *
  split_ifs with hpos hneg
  · simp only [Set.mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      exact ⟨⟨hu0, (div_le_iff₀ hpos).mpr (by linarith)⟩, ⟨hu1, (le_div_iff₀ hpos).mpr (by linarith)⟩⟩
    · rintro ⟨⟨hu0, h1⟩, ⟨hu1, h2⟩⟩
      rw [div_le_iff₀ hpos] at h1; rw [le_div_iff₀ hpos] at h2
      exact ⟨⟨hu0, hu1⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [Set.mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      exact ⟨⟨hu0, (div_le_iff_of_neg hneg).mpr (by linarith)⟩,
             ⟨hu1, (le_div_iff_of_neg hneg).mpr (by linarith)⟩⟩
    · rintro ⟨⟨hu0, h1⟩, ⟨hu1, h2⟩⟩
      rw [div_le_iff_of_neg hneg] at h1; rw [le_div_iff_of_neg hneg] at h2
      exact ⟨⟨hu0, hu1⟩, ⟨by linarith, by linarith⟩⟩
  · have ha0 : a = 0 := by linarith
    subst ha0
    simp only [add_zero, min_self, max_self, Set.mem_Icc] at ht
    simp only [Set.mem_Icc, zero_mul, sub_zero]
    tauto

private lemma slicePt_mem_sq {a t α : ℝ}
    (ht : t ∈ Set.Icc (tMin a) (tMax a)) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    slicePt a t α ∈ sq := by
  have hle := slL_le_slR a t ht
  have hu : (1 - α) * slL a t + α * slR a t ∈ Set.Icc (slL a t) (slR a t) := by
    constructor <;> nlinarith [hα.1, hα.2, hle]
  have hmem := (mem_slice_iff ht).mpr hu
  rw [sq_eq_prod]
  exact hmem

private lemma continuous_slL (a : ℝ) : Continuous (slL a) := by
  unfold slL; split_ifs <;> fun_prop

private lemma continuous_slR (a : ℝ) : Continuous (slR a) := by
  unfold slR; split_ifs <;> fun_prop

private lemma continuous_slLen (a : ℝ) : Continuous (slLen a) :=
  (continuous_slR a).sub (continuous_slL a)

private lemma continuous_slicePt (a : ℝ) : Continuous (fun p : ℝ × ℝ => slicePt a p.1 p.2) := by
  unfold slicePt
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_const.sub continuous_snd).mul ((continuous_slL a).comp continuous_fst)).add
      (continuous_snd.mul ((continuous_slR a).comp continuous_fst))
  · exact continuous_fst.sub (continuous_const.mul
      (((continuous_const.sub continuous_snd).mul ((continuous_slL a).comp continuous_fst)).add
        (continuous_snd.mul ((continuous_slR a).comp continuous_fst))))

private lemma slL_mono_or_anti (a : ℝ) : Monotone (slL a) ∨ Antitone (slL a) := by
  unfold slL
  split_ifs with hpos hneg
  · left; intro x y hxy
    exact max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) hpos.le)
  · right; intro x y hxy
    exact max_le_max_left 0 (div_le_div_nonpos hxy hneg.le)
  · left; exact monotone_const

private lemma slR_mono_or_anti (a : ℝ) : Monotone (slR a) ∨ Antitone (slR a) := by
  unfold slR
  split_ifs with hpos hneg
  · left; intro x y hxy
    exact min_le_min_left 1 (div_le_div_of_nonneg_right hxy hpos.le)
  · right; intro x y hxy
    exact min_le_min_left 1 (div_le_div_nonpos (by linarith) hneg.le)
  · left; exact monotone_const

private lemma abs_sub_le_of_mono_or_anti {f : ℝ → ℝ} (hf : Monotone f ∨ Antitone f)
    {c d t1 t2 : ℝ} (ht1 : t1 ∈ Set.Icc c d) (ht2 : t2 ∈ Set.Icc c d) :
    |f t2 - f t1| ≤ |f d - f c| := by
  rcases hf with hm | ha
  · have h1 : f c ≤ f t1 := hm ht1.1
    have h2 : f t1 ≤ f d := hm ht1.2
    have h3 : f c ≤ f t2 := hm ht2.1
    have h4 : f t2 ≤ f d := hm ht2.2
    rw [abs_of_nonneg (sub_nonneg.mpr (hm (le_trans ht1.1 ht1.2))), abs_le]
    constructor <;> linarith
  · have h1 : f d ≤ f t1 := ha ht1.2
    have h2 : f t1 ≤ f c := ha ht1.1
    have h3 : f d ≤ f t2 := ha ht2.2
    have h4 : f t2 ≤ f c := ha ht2.1
    rw [abs_of_nonpos (sub_nonpos.mpr (ha (le_trans ht1.1 ht1.2))), abs_le]
    constructor <;> linarith

private lemma sum_abs_sub_le_one {n : ℕ} {f : ℝ → ℝ} (hf : Monotone f ∨ Antitone f)
    {c : Fin (n + 1) → ℝ} (hc_mono : Monotone c)
    (hf01 : ∀ i : Fin (n + 1), f (c i) ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin n, |f (c i.succ) - f (c i.castSucc)| ≤ 1 := by
  rcases hf with hm | ha
  · have hpos : ∀ i : Fin n, |f (c i.succ) - f (c i.castSucc)| = f (c i.succ) - f (c i.castSucc) := by
      intro i; exact abs_of_nonneg (sub_nonneg.mpr (hm (hc_mono (Fin.castSucc_le_succ i))))
    simp_rw [hpos]
    rw [fin_sum_sub (fun i => f (c i))]
    linarith [(hf01 0).1, (hf01 (Fin.last n)).2]
  · have hneg : ∀ i : Fin n, |f (c i.succ) - f (c i.castSucc)| = f (c i.castSucc) - f (c i.succ) := by
      intro i
      rw [abs_of_nonpos (sub_nonpos.mpr (ha (hc_mono (Fin.castSucc_le_succ i))))]
      ring
    simp_rw [hneg]
    have htel : ∑ i : Fin n, (f (c i.castSucc) - f (c i.succ)) =
        -(∑ i : Fin n, (f (c i.succ) - f (c i.castSucc))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [htel, fin_sum_sub (fun i => f (c i))]
    linarith [(hf01 0).2, (hf01 (Fin.last n)).1]

private lemma intervalIntegral_affine_01 {l r : ℝ} (hle : l ≤ r) (f : ℝ → ℝ) :
    ∫ u in l..r, f u = (r - l) * ∫ α in (0 : ℝ)..1, f ((1 - α) * l + α * r) := by
  by_cases heq : l = r
  · subst heq; simp
  have hpos : 0 < r - l := lt_of_le_of_ne hle heq |> sub_pos.mpr
  have hrew : ∀ α : ℝ, (1 - α) * l + α * r = (r - l) * α + l := fun α => by ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_comp_mul_add f hpos.ne' l]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
  field_simp [hpos.ne']

/-- Shear + affine rescaling identity for any continuous `f : ℝ × ℝ → ℝ` on a strip
`S = sq ∩ {p | a * p.1 + p.2 ∈ [c, d]}` with `[c, d] ⊆ [tMin a, tMax a]`. -/
private lemma integral_strip_eq_iterated {a c d : ℝ}
    (hc : tMin a ≤ c) (hcd : c ≤ d) (hd : d ≤ tMax a)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ p in sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc c d}, f p =
      ∫ t in c..d, slLen a t * ∫ α in (0 : ℝ)..1, f (slicePt a t α) := by
  let S := sq ∩ {p : ℝ × ℝ | a * p.1 + p.2 ∈ Set.Icc c d}
  have hSm : MeasurableSet S :=
    measurableSet_sq.inter (measurableSet_Icc.preimage (by fun_prop : Continuous (fun p : ℝ × ℝ => a * p.1 + p.2)).measurable)
  -- Express as integral over [0,1] × [0,1] of indicator
  have hS_ind : ∫ p in S, f p =
      ∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1,
        (if a * u + v ∈ Set.Icc c d then f (u, v) else 0) := by
    have h1 : ∫ p in S, f p = ∫ p in sq, (if a * p.1 + p.2 ∈ Set.Icc c d then f p else 0) := by
      have hsetm : MeasurableSet {p : ℝ × ℝ | a * p.1 + p.2 ∈ Set.Icc c d} :=
        measurableSet_Icc.preimage (by fun_prop : Continuous (fun p : ℝ × ℝ => a * p.1 + p.2)).measurable
      have hind : ∀ p : ℝ × ℝ, (if a * p.1 + p.2 ∈ Set.Icc c d then f p else 0) =
          {p : ℝ × ℝ | a * p.1 + p.2 ∈ Set.Icc c d}.indicator f p := by
        intro p; simp [Set.indicator]
      simp_rw [hind]
      rw [integral_indicator hsetm, Measure.restrict_restrict hsetm, Set.inter_comm]
    rw [h1, sq_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hInt : Integrable (fun p : ℝ × ℝ => if a * p.1 + p.2 ∈ Set.Icc c d then f p else 0)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← sq_eq_prod]
      have hcomp : IsCompact sq := by rw [sq_eq_prod]; exact isCompact_Icc.prod isCompact_Icc
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
      have hmeas : Measurable (fun p : ℝ × ℝ => if a * p.1 + p.2 ∈ Set.Icc c d then f p else 0) :=
        hf.measurable.ite (measurableSet_Icc.preimage (by fun_prop : Continuous (fun p : ℝ × ℝ => a * p.1 + p.2)).measurable) measurable_const
      haveI : IsFiniteMeasure (volume.restrict sq) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt volume_sq.le ENNReal.one_lt_top⟩
      refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_sq] with p hp
      split_ifs
      · exact le_trans (hC p hp) (le_max_left C 0)
      · rw [norm_zero]; exact le_max_right C 0
    exact integral_prod _ hInt
  rw [hS_ind]
  -- Shear each inner v-integral via t = v + a * u (translation invariance of Lebesgue measure)
  have hinner : ∀ u : ℝ,
      ∫ v in Set.Icc (0 : ℝ) 1, (if a * u + v ∈ Set.Icc c d then f (u, v) else 0) =
      ∫ t in Set.Icc c d, (if t - a * u ∈ Set.Icc (0 : ℝ) 1 then f (u, t - a * u) else 0) := by
    intro u
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun t : ℝ => (Set.Icc c d).indicator (fun t => if t - a * u ∈ Set.Icc (0 : ℝ) 1 then f (u, t - a * u) else 0) t)
      (-(a * u))
    rw [← hshift]
    congr 1; ext v
    simp only [sub_neg_eq_add, Set.indicator, Set.mem_Icc]
    have heq1 : v + a * u - a * u = v := by ring
    have heq2 : a * u + v = v + a * u := by ring
    rw [heq1, heq2]
    by_cases hv : 0 ≤ v ∧ v ≤ 1 <;> by_cases ht : c ≤ v + a * u ∧ v + a * u ≤ d <;> simp [hv, ht]
  simp_rw [hinner]
  -- Swap ∫ u in [0,1] and ∫ t in [c,d] via Fubini
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc c d)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hswap_int : Integrable (fun ut : ℝ × ℝ =>
      if ut.2 - a * ut.1 ∈ Set.Icc (0 : ℝ) 1 then f (ut.1, ut.2 - a * ut.1) else 0)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc c d))) := by
    have hmeas : Measurable (fun ut : ℝ × ℝ =>
        if ut.2 - a * ut.1 ∈ Set.Icc (0 : ℝ) 1 then f (ut.1, ut.2 - a * ut.1) else 0) :=
      (hf.comp (by fun_prop : Continuous (fun ut : ℝ × ℝ => (ut.1, ut.2 - a * ut.1)))).measurable.ite
        (measurableSet_Icc.preimage (by fun_prop : Continuous (fun ut : ℝ × ℝ => ut.2 - a * ut.1)).measurable)
        measurable_const
    have hcomp : IsCompact sq := by rw [sq_eq_prod]; exact isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with ut ⟨hu, _⟩
    split_ifs with hv
    · have hmem : (ut.1, ut.2 - a * ut.1) ∈ sq := by rw [sq_eq_prod]; exact ⟨hu, hv⟩
      exact le_trans (hC _ hmem) (le_max_left C 0)
    · rw [norm_zero]; exact le_max_right C 0
  rw [integral_integral_swap hswap_int]
  rw [integral_Icc_eq_intervalIntegral hcd]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hcd] at ht
  have ht_rng : t ∈ Set.Icc (tMin a) (tMax a) := ⟨le_trans hc ht.1, le_trans ht.2 hd⟩
  have hslice_eq : ∫ u in Set.Icc (0 : ℝ) 1, (if t - a * u ∈ Set.Icc (0 : ℝ) 1 then f (u, t - a * u) else 0) =
      ∫ u in Set.Icc (slL a t) (slR a t), f (u, t - a * u) := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    congr 1; ext u
    simp only [Set.indicator]
    have hiff := mem_slice_iff (u := u) ht_rng
    by_cases h1 : u ∈ Set.Icc (0 : ℝ) 1 <;> by_cases h2 : t - a * u ∈ Set.Icc (0 : ℝ) 1
    · have h3 := hiff.mp ⟨h1, h2⟩; simp [h1, h2, h3]
    · have h3 : u ∉ Set.Icc (slL a t) (slR a t) := fun h => h2 (hiff.mpr h).2
      simp [h1, h2, h3]
    · have h3 : u ∉ Set.Icc (slL a t) (slR a t) := fun h => h1 (hiff.mpr h).1
      simp [h1, h2, h3]
    · have h3 : u ∉ Set.Icc (slL a t) (slR a t) := fun h => h1 (hiff.mpr h).1
      simp [h1, h2, h3]
  rw [hslice_eq, integral_Icc_eq_intervalIntegral (slL_le_slR a t ht_rng),
    intervalIntegral_affine_01 (slL_le_slR a t ht_rng)]
  rfl

private lemma volume_strip_eq_integral_slLen {a c d : ℝ}
    (hc : tMin a ≤ c) (hcd : c ≤ d) (hd : d ≤ tMax a) :
    (volume (sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc c d})).toReal = ∫ t in c..d, slLen a t := by
  have h := integral_strip_eq_iterated hc hcd hd (f := fun _ => (1 : ℝ)) continuous_const
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  change (volume _).toReal = _ at h
  rw [h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp

/-! ### Section 4: Lipschitz error bound and telescoping sum ≤ 6 / n -/

private noncomputable def gSlice (a t : ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, K (slicePt a t α) (slicePt a t β)

private lemma continuous_K : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K p.1 p.2) := by
  unfold K; fun_prop

private lemma continuous_gSlice (a : ℝ) : Continuous (gSlice a) := by
  unfold gSlice
  have hinner : Continuous (fun p : ℝ × ℝ => ∫ β in (0 : ℝ)..1, K (slicePt a p.1 p.2) (slicePt a p.1 β)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact continuous_K.comp
      (((continuous_slicePt a).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_slicePt a).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))) |>.comp
        ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner 0 1

private lemma strip_double_integral_lower_bound {a c d : ℝ} {n : ℕ}
    (ha : |a| ≤ 1) (hc : tMin a ≤ c) (hcd : c ≤ d) (hd : d ≤ tMax a)
    (hvol : (volume (sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc c d})).toReal = 1 / (n : ℝ)) :
    let S := sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc c d}
    let E := (d - c) + 2 * |slL a d - slL a c| + 2 * |slR a d - slR a c|
    (n : ℝ) * (∫ t in c..d, slLen a t * gSlice a t) - E ≤
      (n : ℝ) ^ 2 * ∫ p1 in S, ∫ p2 in S, K p1 p2 := by
  intro S E
  by_cases hn0 : n = 0
  · subst hn0
    have hL_int : ∫ t in c..d, slLen a t = 0 := by
      rw [← volume_strip_eq_integral_slLen hc hcd hd, hvol]; simp
    simp only [Nat.cast_zero, zero_mul, zero_pow two_ne_zero, zero_sub]
    have hE_nn : 0 ≤ E := by
      dsimp only [E]
      linarith [sub_nonneg.mpr hcd, abs_nonneg (slL a d - slL a c), abs_nonneg (slR a d - slR a c)]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hL_int : ∫ t in c..d, slLen a t = 1 / (n : ℝ) := by
    rw [← volume_strip_eq_integral_slLen hc hcd hd, hvol]
  -- Rewrite outer and inner integrals over S using `integral_strip_eq_iterated`
  have hinner_eq : ∀ p1 : ℝ × ℝ,
      ∫ p2 in S, K p1 p2 =
        ∫ t2 in c..d, slLen a t2 * ∫ β in (0 : ℝ)..1, K p1 (slicePt a t2 β) := fun p1 =>
    integral_strip_eq_iterated hc hcd hd (f := fun p2 => K p1 p2)
      (continuous_K.comp (continuous_const.prodMk continuous_id))
  simp_rw [hinner_eq]
  have hcont_outer : Continuous (fun p1 : ℝ × ℝ =>
      ∫ t2 in c..d, slLen a t2 * ∫ β in (0 : ℝ)..1, K p1 (slicePt a t2 β)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ c d
    refine ((continuous_slLen a).comp continuous_snd).mul ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact continuous_K.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_slicePt a).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  rw [integral_strip_eq_iterated hc hcd hd hcont_outer]
  -- Pointwise lower bound on the integrand at t1 ∈ [c, d]
  have hpt : ∀ t1 ∈ Set.uIcc c d,
      slLen a t1 * ((1 / (n : ℝ)) * (gSlice a t1 - E)) ≤
        slLen a t1 * ∫ α in (0 : ℝ)..1, ∫ t2 in c..d, slLen a t2 * ∫ β in (0 : ℝ)..1,
          K (slicePt a t1 α) (slicePt a t2 β) := by
    intro t1 ht1
    rw [Set.uIcc_of_le hcd] at ht1
    have ht1_rng : t1 ∈ Set.Icc (tMin a) (tMax a) := ⟨le_trans hc ht1.1, le_trans ht1.2 hd⟩
    refine mul_le_mul_of_nonneg_left ?_ (slLen_nonneg a t1 ht1_rng)
    -- Step A: For each α ∈ [0,1] and t2 ∈ [c, d], bound inner β-integral from below!
    have hstepA : ∀ α ∈ Set.uIcc (0 : ℝ) 1, ∀ t2 ∈ Set.uIcc c d,
        slLen a t2 * ((∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t1 β)) - E) ≤
          slLen a t2 * ∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t2 β) := by
      intro α hα t2 ht2
      rw [Set.uIcc_of_le zero_le_one] at hα
      rw [Set.uIcc_of_le hcd] at ht2
      have ht2_rng : t2 ∈ Set.Icc (tMin a) (tMax a) := ⟨le_trans hc ht2.1, le_trans ht2.2 hd⟩
      refine mul_le_mul_of_nonneg_left ?_ (slLen_nonneg a t2 ht2_rng)
      have hintK1 : IntervalIntegrable (fun β => K (slicePt a t1 α) (slicePt a t1 β)) volume 0 1 := by
        have hcont : Continuous (fun β => K (slicePt a t1 α) (slicePt a t1 β)) :=
          continuous_K.comp (continuous_const.prodMk ((continuous_slicePt a).comp (continuous_const.prodMk continuous_id)))
        exact hcont.intervalIntegrable 0 1
      have hintK2 : IntervalIntegrable (fun β => K (slicePt a t1 α) (slicePt a t2 β)) volume 0 1 := by
        have hcont : Continuous (fun β => K (slicePt a t1 α) (slicePt a t2 β)) :=
          continuous_K.comp (continuous_const.prodMk ((continuous_slicePt a).comp (continuous_const.prodMk continuous_id)))
        exact hcont.intervalIntegrable 0 1
      have hsub_int : (∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t1 β)) - E =
          ∫ β in (0 : ℝ)..1, (K (slicePt a t1 α) (slicePt a t1 β) - E) := by
        rw [intervalIntegral.integral_sub hintK1 intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hsub_int]
      refine intervalIntegral.integral_mono_on zero_le_one (hintK1.sub intervalIntegrable_const) hintK2
        fun β hβ => ?_
      have hlip := K_lip_right (slicePt_mem_sq ht1_rng hα) (slicePt_mem_sq ht1_rng hβ) (slicePt_mem_sq ht2_rng hβ)
      have hu_diff : |(slicePt a t1 β).1 - (slicePt a t2 β).1| ≤
          |slL a d - slL a c| + |slR a d - slR a c| := by
        unfold slicePt
        have heq : ((1 - β) * slL a t1 + β * slR a t1) - ((1 - β) * slL a t2 + β * slR a t2) =
            (1 - β) * (slL a t1 - slL a t2) + β * (slR a t1 - slR a t2) := by ring
        rw [heq]
        have h1 : |slL a t1 - slL a t2| ≤ |slL a d - slL a c| :=
          abs_sub_le_of_mono_or_anti (slL_mono_or_anti a) ht2 ht1
        have h2 : |slR a t1 - slR a t2| ≤ |slR a d - slR a c| :=
          abs_sub_le_of_mono_or_anti (slR_mono_or_anti a) ht2 ht1
        calc |(1 - β) * (slL a t1 - slL a t2) + β * (slR a t1 - slR a t2)|
            ≤ |(1 - β) * (slL a t1 - slL a t2)| + |β * (slR a t1 - slR a t2)| := abs_add_le _ _
          _ = (1 - β) * |slL a t1 - slL a t2| + β * |slR a t1 - slR a t2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hβ.2), abs_of_nonneg hβ.1]
          _ ≤ 1 * |slL a d - slL a c| + 1 * |slR a d - slR a c| := by
              have : (1 - β) * |slL a t1 - slL a t2| ≤ 1 * |slL a d - slL a c| := by
                nlinarith [hβ.1, hβ.2, abs_nonneg (slL a t1 - slL a t2), h1]
              have : β * |slR a t1 - slR a t2| ≤ 1 * |slR a d - slR a c| := by
                nlinarith [hβ.1, hβ.2, abs_nonneg (slR a t1 - slR a t2), h2]
              linarith
          _ = |slL a d - slL a c| + |slR a d - slR a c| := by ring
      have hv_diff : |(slicePt a t1 β).2 - (slicePt a t2 β).2| ≤
          (d - c) + |slL a d - slL a c| + |slR a d - slR a c| := by
        have heq : (slicePt a t1 β).2 - (slicePt a t2 β).2 =
            (t1 - t2) - a * ((slicePt a t1 β).1 - (slicePt a t2 β).1) := by
          unfold slicePt; ring
        rw [heq]
        have ht_diff : |t1 - t2| ≤ d - c := by rw [abs_le]; constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2]
        calc |(t1 - t2) - a * ((slicePt a t1 β).1 - (slicePt a t2 β).1)|
            ≤ |t1 - t2| + |a * ((slicePt a t1 β).1 - (slicePt a t2 β).1)| := abs_sub _ _
          _ = |t1 - t2| + |a| * |(slicePt a t1 β).1 - (slicePt a t2 β).1| := by rw [abs_mul]
          _ ≤ (d - c) + 1 * (|slL a d - slL a c| + |slR a d - slR a c|) := by
              gcongr
          _ = (d - c) + |slL a d - slL a c| + |slR a d - slR a c| := by ring
      have hK_le : K (slicePt a t1 α) (slicePt a t1 β) - K (slicePt a t1 α) (slicePt a t2 β) ≤ E := by
        have := le_trans (le_abs_self _) hlip
        dsimp only [E]
        linarith
      linarith
    -- Step B: Integrate over t2 ∈ [c, d] for each α ∈ [0, 1]
    have hstepB : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        (1 / (n : ℝ)) * ((∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t1 β)) - E) ≤
          ∫ t2 in c..d, slLen a t2 * ∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t2 β) := by
      intro α hα
      have hconst : (1 / (n : ℝ)) * ((∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t1 β)) - E) =
          ∫ t2 in c..d, slLen a t2 * ((∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t1 β)) - E) := by
        rw [intervalIntegral.integral_mul_const, hL_int]
      rw [hconst]
      have hcont_t2 : Continuous (fun t2 => slLen a t2 * ∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t2 β)) := by
        refine (continuous_slLen a).mul ?_
        have hu : Continuous (Function.uncurry (fun t2 β => K (slicePt a t1 α) (slicePt a t2 β))) :=
          continuous_K.comp (continuous_const.prodMk (continuous_slicePt a))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu 0 1
      refine intervalIntegral.integral_mono_on hcd
        (((continuous_slLen a).mul continuous_const).intervalIntegrable c d)
        (hcont_t2.intervalIntegrable c d)
        fun t2 ht2 => hstepA α hα t2 (by rw [Set.uIcc_of_le hcd]; exact ht2)
    -- Step C: Integrate over α ∈ [0, 1]
    have hcont_inner_α : Continuous (fun α => ∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t1 β)) := by
      have hu : Continuous (Function.uncurry (fun α β => K (slicePt a t1 α) (slicePt a t1 β))) :=
        continuous_K.comp (((continuous_slicePt a).comp (continuous_const.prodMk continuous_fst)).prodMk
          ((continuous_slicePt a).comp (continuous_const.prodMk continuous_snd)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu 0 1
    have hcont_rhs_α : Continuous (fun α => ∫ t2 in c..d, slLen a t2 * ∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t2 β)) := by
      exact hcont_outer.comp ((continuous_slicePt a).comp (continuous_const.prodMk continuous_id))
    have hconst2 : (1 / (n : ℝ)) * (gSlice a t1 - E) =
        ∫ α in (0 : ℝ)..1, (1 / (n : ℝ)) * ((∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t1 β)) - E) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hcont_inner_α.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold gSlice; ring
    rw [hconst2]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul (hcont_inner_α.sub continuous_const)).intervalIntegrable 0 1)
      (hcont_rhs_α.intervalIntegrable 0 1)
      fun α hα => hstepB α (by rw [Set.uIcc_of_le zero_le_one]; exact hα)
  -- Integrate hpt over t1 ∈ [c, d] and multiply by n^2
  have hint_lhs : IntervalIntegrable (fun t1 => slLen a t1 * ((1 / (n : ℝ)) * (gSlice a t1 - E))) volume c d :=
    ((continuous_slLen a).mul (continuous_const.mul ((continuous_gSlice a).sub continuous_const))).intervalIntegrable c d
  have hint_rhs : IntervalIntegrable (fun t1 => slLen a t1 * ∫ α in (0 : ℝ)..1,
      ∫ t2 in c..d, slLen a t2 * ∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t2 β)) volume c d := by
    have hu : Continuous (Function.uncurry (fun t1 α =>
        ∫ t2 in c..d, slLen a t2 * ∫ β in (0 : ℝ)..1, K (slicePt a t1 α) (slicePt a t2 β))) :=
      hcont_outer.comp (continuous_slicePt a)
    exact ((continuous_slLen a).mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu 0 1)).intervalIntegrable c d
  have hmain := intervalIntegral.integral_mono_on hcd hint_lhs hint_rhs
    fun t1 ht1 => hpt t1 (by rw [Set.uIcc_of_le hcd]; exact ht1)
  have hlhs_eval : ∫ t1 in c..d, slLen a t1 * ((1 / (n : ℝ)) * (gSlice a t1 - E)) =
      (1 / (n : ℝ)) * (∫ t1 in c..d, slLen a t1 * gSlice a t1) - (1 / (n : ℝ)) ^ 2 * E := by
    have hsplit : ∀ t1 : ℝ, slLen a t1 * ((1 / (n : ℝ)) * (gSlice a t1 - E)) =
        (1 / (n : ℝ)) * (slLen a t1 * gSlice a t1) - (1 / (n : ℝ)) * E * slLen a t1 := fun t1 => by ring
    simp_rw [hsplit]
    have hI1 : IntervalIntegrable (fun t1 => (1 / (n : ℝ)) * (slLen a t1 * gSlice a t1)) volume c d :=
      (continuous_const.mul ((continuous_slLen a).mul (continuous_gSlice a))).intervalIntegrable c d
    have hI2 : IntervalIntegrable (fun t1 => (1 / (n : ℝ)) * E * slLen a t1) volume c d :=
      (continuous_const.mul (continuous_slLen a)).intervalIntegrable c d
    rw [intervalIntegral.integral_sub hI1 hI2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hL_int]
    ring
  rw [hlhs_eval] at hmain
  have hmul := mul_le_mul_of_nonneg_left hmain (sq_nonneg (n : ℝ))
  have hsimp : (n : ℝ) ^ 2 * ((1 / (n : ℝ)) * (∫ t1 in c..d, slLen a t1 * gSlice a t1) - (1 / (n : ℝ)) ^ 2 * E) =
      (n : ℝ) * (∫ t1 in c..d, slLen a t1 * gSlice a t1) - E := by
    field_simp [hn_pos.ne']
  linarith

/-! ### Section 5: Exact evaluation of `gSlice a t` and `∫ tMin..tMax, slLen * gSlice ≥ 5/72` -/

private lemma gSlice_eq_of_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc (tMin a) (tMax a)) :
    let l := slL a t
    let L := slLen a t
    let v0 := t - a * l
    gSlice a t = ((1 - v0) * L + (1 - l) * (a * L)) / 6 - a * L ^ 2 / 12 := by
  intro l L v0
  have hL_nn : 0 ≤ L := slLen_nonneg a t ht
  unfold gSlice
  have hinner : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
      ∫ β in (0 : ℝ)..1, K (slicePt a t α) (slicePt a t β) =
        ((1 - v0) * L / 2) + (-(1 - v0) * L + a * L ^ 2 / 2) * α +
        ((1 - v0) * L / 2 - a * L ^ 2 + a * L * (1 - l) / 2) * α ^ 2 +
        (0) * α ^ 3 := by
    -- Wait: check exact cubic coefficient!
    -- [0, α] gives a*L*(1-l)/2 * α^2 - a*L^2/2 * α^3
    -- [α, 1] gives (1 - v0 + a*L*α) * L * (1 - 2α + α^2)/2
    --        = (1-v0)*L/2 + (a*L^2/2 - (1-v0)*L)*α + ((1-v0)*L/2 - a*L^2)*α^2 + a*L^2/2 * α^3!
    -- WHOA! The α^3 terms CANCEL EXACTLY: -a*L^2/2 + a*L^2/2 = 0!!
    intro α hα
    rw [Set.uIcc_of_le zero_le_one] at hα
    have hint_K : ∀ x y : ℝ, IntervalIntegrable (fun β => K (slicePt a t α) (slicePt a t β)) volume x y :=
      fun x y => (continuous_K.comp (continuous_const.prodMk ((continuous_slicePt a).comp (continuous_const.prodMk continuous_id)))).intervalIntegrable x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_K 0 α) (hint_K α 1)]
    have hpt1 : ∀ β ∈ Set.uIcc (0 : ℝ) α,
        K (slicePt a t α) (slicePt a t β) =
          ((1 - l - α * L) * a * L * α) + (-(1 - l - α * L) * a * L) * β + 0 * β ^ 2 + 0 * β ^ 3 := by
      intro β hβ
      rw [Set.uIcc_of_le hα.1] at hβ
      unfold K slicePt
      have hu_eq : ∀ x : ℝ, (1 - x) * slL a t + x * slR a t = l + x * L := fun x => by dsimp only [l, L, slLen]; ring
      simp only [hu_eq]
      have hmax_u : max (l + α * L) (l + β * L) = l + α * L := max_eq_left (by nlinarith [hβ.2, hL_nn])
      have hmax_v : max (t - a * (l + α * L)) (t - a * (l + β * L)) = t - a * (l + β * L) :=
        max_eq_right (by have := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hβ.2) hL_nn); linarith)
      rw [hmax_u, hmax_v]; ring
    have hpt2 : ∀ β ∈ Set.uIcc α 1,
        K (slicePt a t α) (slicePt a t β) =
          (-(1 - v0 + α * a * L) * L * α) + ((1 - v0 + α * a * L) * L) * β + 0 * β ^ 2 + 0 * β ^ 3 := by
      intro β hβ
      rw [Set.uIcc_of_le hα.2] at hβ
      unfold K slicePt
      have hu_eq : ∀ x : ℝ, (1 - x) * slL a t + x * slR a t = l + x * L := fun x => by dsimp only [l, L, slLen]; ring
      simp only [hu_eq]
      have hmax_u : max (l + α * L) (l + β * L) = l + β * L := max_eq_right (by nlinarith [hβ.1, hL_nn])
      have hmax_v : max (t - a * (l + α * L)) (t - a * (l + β * L)) = t - a * (l + α * L) :=
        max_eq_left (by have := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hβ.1) hL_nn); linarith)
      rw [hmax_u, hmax_v]; dsimp only [v0]; ring
    rw [intervalIntegral.integral_congr hpt1, intervalIntegral.integral_congr hpt2,
      integral_poly_ab, integral_poly_ab]
    ring
  rw [intervalIntegral.integral_congr hinner, integral_poly_ab]
  ring

private lemma gSlice_eq_of_nonpos {a t : ℝ} (ha : a ≤ 0) (ht : t ∈ Set.Icc (tMin a) (tMax a)) :
    let l := slL a t
    let L := slLen a t
    let v0 := t - a * l
    let s := -a
    gSlice a t = ((1 - v0) * L + (1 - l) * (s * L)) / 6 - s * L ^ 2 / 6 := by
  intro l L v0 s
  have hL_nn : 0 ≤ L := slLen_nonneg a t ht
  have hs_nn : 0 ≤ s := by dsimp only [s]; linarith
  unfold gSlice
  have hinner : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
      ∫ β in (0 : ℝ)..1, K (slicePt a t α) (slicePt a t β) =
        ((1 - v0) * L / 2 + (1 - l) * (s * L) / 2 - s * L ^ 2 / 3) +
        (-((1 - v0) * L + (1 - l) * (s * L))) * α +
        (((1 - v0) * L + (1 - l) * (s * L)) / 2 + s * L ^ 2) * α ^ 2 +
        (-2 * s * L ^ 2 / 3) * α ^ 3 := by
    intro α hα
    rw [Set.uIcc_of_le zero_le_one] at hα
    have hint_K : ∀ x y : ℝ, IntervalIntegrable (fun β => K (slicePt a t α) (slicePt a t β)) volume x y :=
      fun x y => (continuous_K.comp (continuous_const.prodMk ((continuous_slicePt a).comp (continuous_const.prodMk continuous_id)))).intervalIntegrable x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_K 0 α) (hint_K α 1)]
    have hpt1 : ∀ β ∈ Set.uIcc (0 : ℝ) α, K (slicePt a t α) (slicePt a t β) = 0 := by
      intro β hβ
      rw [Set.uIcc_of_le hα.1] at hβ
      unfold K slicePt
      have hu_eq : ∀ x : ℝ, (1 - x) * slL a t + x * slR a t = l + x * L := fun x => by dsimp only [l, L, slLen]; ring
      simp only [hu_eq]
      have hmax_u : max (l + α * L) (l + β * L) = l + α * L := max_eq_left (by nlinarith [hβ.2, hL_nn])
      have hmax_v : max (t - a * (l + α * L)) (t - a * (l + β * L)) = t - a * (l + α * L) :=
        max_eq_left (by have := mul_nonpos_of_nonpos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr hβ.2) hL_nn); linarith)
      rw [hmax_u, hmax_v]; ring
    have hpt2 : ∀ β ∈ Set.uIcc α 1,
        K (slicePt a t α) (slicePt a t β) =
          ((1 - l - α * L) * (1 - v0 - α * (s * L)) - (1 - l) * (1 - v0)) +
          ((1 - v0) * L + (1 - l) * (s * L)) * β +
          (-(s * L ^ 2)) * β ^ 2 + 0 * β ^ 3 := by
      intro β hβ
      rw [Set.uIcc_of_le hα.2] at hβ
      unfold K slicePt
      have hu_eq : ∀ x : ℝ, (1 - x) * slL a t + x * slR a t = l + x * L := fun x => by dsimp only [l, L, slLen]; ring
      simp only [hu_eq]
      have hmax_u : max (l + α * L) (l + β * L) = l + β * L := max_eq_right (by nlinarith [hβ.1, hL_nn])
      have hmax_v : max (t - a * (l + α * L)) (t - a * (l + β * L)) = t - a * (l + β * L) :=
        max_eq_right (by have := mul_nonpos_of_nonpos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr hβ.1) hL_nn); linarith)
      rw [hmax_u, hmax_v]; dsimp only [v0, s]; ring
    rw [intervalIntegral.integral_congr hpt1, intervalIntegral.integral_zero, zero_add,
      intervalIntegral.integral_congr hpt2, integral_poly_ab]
    ring
  rw [intervalIntegral.integral_congr hinner, integral_poly_ab]
  ring

private lemma integral_F_ge_five_over_72 {a : ℝ} (ha : |a| ≤ 1) :
    (5 : ℝ) / 72 ≤ ∫ t in tMin a..tMax a, slLen a t * gSlice a t := by
  rw [abs_le] at ha
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun t => slLen a t * gSlice a t) volume x y :=
    fun x y => ((continuous_slLen a).mul (continuous_gSlice a)).intervalIntegrable x y
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · -- Case 1: -1 ≤ a < 0, let s = -a ∈ (0, 1], [tMin a, tMax a] = [-s, 1]
    set s := -a
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hs_le1 : s ≤ 1 := by dsimp only [s]; linarith
    have htMin : tMin a = -s := by unfold tMin; rw [min_eq_right hneg.le]; dsimp only [s]; ring
    have htMax : tMax a = 1 := by unfold tMax; rw [max_eq_left (by linarith)]
    rw [htMin, htMax]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-s) 0) (hint 0 1)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 - s)) (hint (1 - s) 1)]
    -- Piece 1: t ∈ [-s, 0], slL = -t/s, slR = 1, slLen = (t + s)/s, v0 = 0
    have hP1 : ∫ t in (-s)..0, slLen a t * gSlice a t = s / 18 := by
      have hcongr : ∀ t ∈ Set.uIcc (-s) 0,
          slLen a t * gSlice a t =
            (1 / 6) + (1 / (3 * s)) * t + (1 / (6 * s ^ 2)) * t ^ 2 + 0 * t ^ 3 := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht_rng : t ∈ Set.Icc (tMin a) (tMax a) := by rw [htMin, htMax]; exact ⟨ht.1, by linarith [ht.2]⟩
        rw [gSlice_eq_of_nonpos hneg.le ht_rng]
        have ha_eq : a = -s := by dsimp only [s]; ring
        have hL : slL a t = -t / s := by
          unfold slL; rw [if_neg (not_lt.mpr hneg.le), if_pos hneg]
          rw [show t / a = -t / s by rw [ha_eq, div_neg, neg_div]]
          exact max_eq_right (div_nonneg (by linarith [ht.2]) hs_pos.le)
        have hR : slR a t = 1 := by
          unfold slR; rw [if_neg (not_lt.mpr hneg.le), if_pos hneg]
          refine min_eq_left ?_
          rw [show (t - 1) / a = (1 - t) / s by rw [ha_eq]; field_simp [hs_pos.ne']; ring]
          exact (one_le_div hs_pos).mpr (by linarith [ht.2, hs_le1])
        have hLen : slLen a t = (t + s) / s := by
          unfold slLen; rw [hL, hR]; field_simp [hs_pos.ne']; ring
        rw [hLen, hL, ha_eq]; field_simp [hs_pos.ne']; ring
      rw [intervalIntegral.integral_congr hcongr, integral_poly_ab]
      field_simp [hs_pos.ne']; ring
    -- Piece 2: t ∈ [0, 1 - s], slL = 0, slR = 1, slLen = 1, v0 = t
    have hP2 : ∫ t in (0 : ℝ)..(1 - s), slLen a t * gSlice a t = (1 - s ^ 2) / 12 := by
      have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - s),
          slLen a t * gSlice a t = (1 / 6) + (-1 / 6) * t + 0 * t ^ 2 + 0 * t ^ 3 := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht_rng : t ∈ Set.Icc (tMin a) (tMax a) := by
          rw [htMin, htMax]; exact ⟨by linarith [ht.1, hs_pos], by linarith [ht.2, hs_pos]⟩
        rw [gSlice_eq_of_nonpos hneg.le ht_rng]
        have hL : slL a t = 0 := by
          unfold slL; rw [if_neg (not_lt.mpr hneg.le), if_pos hneg]
          exact max_eq_left (div_nonpos_of_nonneg_of_nonpos ht.1 hneg.le)
        have hR : slR a t = 1 := by
          unfold slR; rw [if_neg (not_lt.mpr hneg.le), if_pos hneg]
          refine min_eq_left ?_
          rw [show (t - 1) / a = (1 - t) / s by dsimp only [s]; field_simp [hneg.ne, hs_pos.ne']; ring]
          exact (one_le_div hs_pos).mpr (by linarith [ht.2])
        have hLen : slLen a t = 1 := by unfold slLen; rw [hL, hR]; ring
        rw [hLen, hL]; ring
      rw [intervalIntegral.integral_congr hcongr, integral_poly_ab]
      ring
    -- Piece 3: t ∈ [1 - s, 1], slL = 0, slR = (1 - t)/s, slLen = (1 - t)/s, v0 = t
    have hP3 : ∫ t in (1 - s)..1, slLen a t * gSlice a t = s ^ 2 / 18 := by
      have hcongr : ∀ t ∈ Set.uIcc (1 - s) 1,
          slLen a t * gSlice a t =
            (1 / (6 * s)) + (-1 / (3 * s)) * t + (1 / (6 * s)) * t ^ 2 + 0 * t ^ 3 := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht_rng : t ∈ Set.Icc (tMin a) (tMax a) := by
          rw [htMin, htMax]; exact ⟨by linarith [ht.1, hs_pos, hs_le1], ht.2⟩
        rw [gSlice_eq_of_nonpos hneg.le ht_rng]
        have hL : slL a t = 0 := by
          unfold slL; rw [if_neg (not_lt.mpr hneg.le), if_pos hneg]
          exact max_eq_left (div_nonpos_of_nonneg_of_nonpos (by linarith [ht.1, hs_le1]) hneg.le)
        have hR : slR a t = (1 - t) / s := by
          unfold slR; rw [if_neg (not_lt.mpr hneg.le), if_pos hneg]
          rw [show (t - 1) / a = (1 - t) / s by dsimp only [s]; field_simp [hneg.ne, hs_pos.ne']; ring]
          exact min_eq_right ((div_le_one hs_pos).mpr (by linarith [ht.1]))
        have hLen : slLen a t = (1 - t) / s := by unfold slLen; rw [hL, hR]; ring
        rw [hLen, hL]
        have ha_eq : a = -s := by dsimp only [s]; ring
        rw [ha_eq]; field_simp [hs_pos.ne']; ring
      rw [intervalIntegral.integral_congr hcongr, integral_poly_ab]
      field_simp [hs_pos.ne']; ring
    rw [hP1, hP2, hP3]
    nlinarith [hs_pos, hs_le1]
  · -- Case 2: a = 0, [tMin 0, tMax 0] = [0, 1]
    have htMin : tMin 0 = 0 := by unfold tMin; simp
    have htMax : tMax 0 = 1 := by unfold tMax; simp
    rw [htMin, htMax]
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        slLen 0 t * gSlice 0 t = (1 / 6) + (-1 / 6) * t + 0 * t ^ 2 + 0 * t ^ 3 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have ht_rng : t ∈ Set.Icc (tMin 0) (tMax 0) := by rw [htMin, htMax]; exact ht
      rw [gSlice_eq_of_nonneg le_rfl ht_rng]
      have hL : slL 0 t = 0 := by unfold slL; simp
      have hR : slR 0 t = 1 := by unfold slR; simp
      have hLen : slLen 0 t = 1 := by unfold slLen; rw [hL, hR]; ring
      rw [hLen, hL]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_poly_ab]
    norm_num
  · -- Case 3: 0 < a ≤ 1, [tMin a, tMax a] = [0, 1 + a]
    have ha_le1 : a ≤ 1 := ha.2
    have htMin : tMin a = 0 := by unfold tMin; exact min_eq_left hpos.le
    have htMax : tMax a = 1 + a := by unfold tMax; exact max_eq_right (by linarith)
    rw [htMin, htMax]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a (1 + a))]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint a 1) (hint 1 (1 + a))]
    -- Piece 1: t ∈ [0, a], slL = 0, slR = t/a, slLen = t/a, v0 = t
    have hP1 : ∫ t in (0 : ℝ)..a, slLen a t * gSlice a t = a / 18 - a ^ 2 / 144 := by
      have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) a,
          slLen a t * gSlice a t =
            0 + 0 * t + ((1 + a) / (6 * a ^ 2)) * t ^ 2 + (-1 / (4 * a ^ 2)) * t ^ 3 := by
        intro t ht
        rw [Set.uIcc_of_le hpos.le] at ht
        have ht_rng : t ∈ Set.Icc (tMin a) (tMax a) := by rw [htMin, htMax]; exact ⟨ht.1, by linarith [ht.2]⟩
        rw [gSlice_eq_of_nonneg hpos.le ht_rng]
        have hL : slL a t = 0 := by
          unfold slL; rw [if_pos hpos]
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2, ha_le1]) hpos.le)
        have hR : slR a t = t / a := by
          unfold slR; rw [if_pos hpos]
          exact min_eq_right ((div_le_one hpos).mpr ht.2)
        have hLen : slLen a t = t / a := by unfold slLen; rw [hL, hR]; ring
        rw [hLen, hL]; field_simp [hpos.ne']; ring
      rw [intervalIntegral.integral_congr hcongr, integral_poly_ab]
      field_simp [hpos.ne']; ring
    -- Piece 2: t ∈ [a, 1], slL = 0, slR = 1, slLen = 1, v0 = t
    have hP2 : ∫ t in a..1, slLen a t * gSlice a t = (1 - a) / 12 := by
      have hcongr : ∀ t ∈ Set.uIcc a 1,
          slLen a t * gSlice a t = (1 / 6 + a / 12) + (-1 / 6) * t + 0 * t ^ 2 + 0 * t ^ 3 := by
        intro t ht
        rw [Set.uIcc_of_le ha_le1] at ht
        have ht_rng : t ∈ Set.Icc (tMin a) (tMax a) := by
          rw [htMin, htMax]; exact ⟨by linarith [ht.1, hpos], by linarith [ht.2, hpos]⟩
        rw [gSlice_eq_of_nonneg hpos.le ht_rng]
        have hL : slL a t = 0 := by
          unfold slL; rw [if_pos hpos]
          exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hpos.le)
        have hR : slR a t = 1 := by
          unfold slR; rw [if_pos hpos]
          exact min_eq_left ((one_le_div hpos).mpr ht.1)
        have hLen : slLen a t = 1 := by unfold slLen; rw [hL, hR]; ring
        rw [hLen, hL]; ring
      rw [intervalIntegral.integral_congr hcongr, integral_poly_ab]
      ring
    -- Piece 3: t ∈ [1, 1 + a], slL = (t - 1)/a, slR = 1, slLen = (1 + a - t)/a, v0 = 1
    have hP3 : ∫ t in (1 : ℝ)..(1 + a), slLen a t * gSlice a t = a ^ 2 / 48 := by
      have hcongr : ∀ t ∈ Set.uIcc (1 : ℝ) (1 + a),
          slLen a t * gSlice a t =
            ((1 + a) ^ 3 / (12 * a ^ 2)) + (-3 * (1 + a) ^ 2 / (12 * a ^ 2)) * t +
            (3 * (1 + a) / (12 * a ^ 2)) * t ^ 2 + (-1 / (12 * a ^ 2)) * t ^ 3 := by
        intro t ht
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht_rng : t ∈ Set.Icc (tMin a) (tMax a) := by
          rw [htMin, htMax]; exact ⟨by linarith [ht.1], ht.2⟩
        rw [gSlice_eq_of_nonneg hpos.le ht_rng]
        have hL : slL a t = (t - 1) / a := by
          unfold slL; rw [if_pos hpos]
          exact max_eq_right (div_nonneg (by linarith [ht.1]) hpos.le)
        have hR : slR a t = 1 := by
          unfold slR; rw [if_pos hpos]
          exact min_eq_left ((one_le_div hpos).mpr (by linarith [ht.1, ha_le1]))
        have hLen : slLen a t = (1 + a - t) / a := by
          unfold slLen; rw [hL, hR]; field_simp [hpos.ne']; ring
        rw [hLen, hL]; field_simp [hpos.ne']; ring
      rw [intervalIntegral.integral_congr hcongr, integral_poly_ab]
      field_simp [hpos.ne']; ring
    rw [hP1, hP2, hP3]
    nlinarith [sq_nonneg (1 - a)]

/-! ### Section 6: Assembly for normalized `(a, 1)` and final theorem -/

private lemma normalized_lower_bound {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : |a| ≤ 1)
    {cut : Fin (n + 1) → ℝ} (hpart : parallelPartition' a 1 cut) :
    (5 : ℝ) / 72 - 6 / (n : ℝ) ≤ (n : ℝ) * expectedSquaredDiscrepancy' (strip' a 1 cut) := by
  rcases hpart with ⟨_, hmono, hcov, hvol⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Clamped cuts c_i ∈ [tMin a, tMax a]
  let c : Fin (n + 1) → ℝ := fun i => max (tMin a) (min (tMax a) (cut i))
  have hc_mono : Monotone c := by
    intro i j hij
    exact max_le_max_left _ (min_le_min_left _ (hmono.monotone hij))
  have hc_mem : ∀ i : Fin (n + 1), c i ∈ Set.Icc (tMin a) (tMax a) := by
    intro i
    exact ⟨le_max_left _ _, max_le (tMin_le_tMax a) (min_le_left _ _)⟩
  have hc_0 : c 0 = tMin a := by
    have h00 : (0, 0) ∈ sq := by rw [sq_eq_prod]; simp
    have h10 : (1, 0) ∈ sq := by rw [sq_eq_prod]; simp
    have h1 := (hcov (0, 0) h00).1
    have h2 := (hcov (1, 0) h10).1
    have hle : cut 0 ≤ tMin a := by
      unfold tMin; exact le_min (by simpa using h1) (by simpa using h2)
    dsimp only [c]
    rw [min_eq_right (le_trans hle (tMin_le_tMax a)), max_eq_left hle]
  have hc_last : c (Fin.last n) = tMax a := by
    have h01 : (0, 1) ∈ sq := by rw [sq_eq_prod]; simp
    have h11 : (1, 1) ∈ sq := by rw [sq_eq_prod]; simp
    have h1 := (hcov (0, 1) h01).2
    have h2 := (hcov (1, 1) h11).2
    have hge : tMax a ≤ cut (Fin.last n) := by
      unfold tMax; exact max_le (by linarith [h1]) (by linarith [h2])
    dsimp only [c]
    rw [min_eq_left hge, max_eq_right (tMin_le_tMax a)]
  have hcut_lt_max : ∀ i : Fin n, cut i.castSucc < tMax a := by
    intro i
    by_contra hge; push_neg at hge
    have hsub : strip' a 1 cut i ⊆ sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc (tMax a) (tMax a)} := by
      rintro p ⟨hp, h1, _⟩
      have hpr := mem_Icc_tMin_tMax (a := a) hp
      exact ⟨hp, by linarith [h1], hpr.2⟩
    have hvol0 : (volume (sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc (tMax a) (tMax a)})).toReal = 0 := by
      rw [volume_strip_eq_integral_slLen (tMin_le_tMax a) le_rfl le_rfl, intervalIntegral.integral_same]
    have hle : (volume (strip' a 1 cut i)).toReal ≤ 0 := by
      rw [← hvol0]
      exact ENNReal.toReal_mono (volume_ne_top_of_subset_sq Set.inter_subset_left) (measure_mono hsub)
    rw [hvol i] at hle
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
    linarith
  have hmin_lt_cut : ∀ i : Fin n, tMin a < cut i.succ := by
    intro i
    by_contra hle; push_neg at hle
    have hsub : strip' a 1 cut i ⊆ sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc (tMin a) (tMin a)} := by
      rintro p ⟨hp, _, h2⟩
      have hpr := mem_Icc_tMin_tMax (a := a) hp
      exact ⟨hp, hpr.1, by linarith [h2]⟩
    have hvol0 : (volume (sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc (tMin a) (tMin a)})).toReal = 0 := by
      rw [volume_strip_eq_integral_slLen le_rfl le_rfl (tMin_le_tMax a), intervalIntegral.integral_same]
    have hle0 : (volume (strip' a 1 cut i)).toReal ≤ 0 := by
      rw [← hvol0]
      exact ENNReal.toReal_mono (volume_ne_top_of_subset_sq Set.inter_subset_left) (measure_mono hsub)
    rw [hvol i] at hle0
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
    linarith
  have hstrip_eq : ∀ i : Fin n, strip' a 1 cut i = sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc (c i.castSucc) (c i.succ)} := by
    intro i
    have h1_lt : cut i.castSucc < tMax a := hcut_lt_max i
    have h2_gt : tMin a < cut i.succ := hmin_lt_cut i
    have hc1 : c i.castSucc = max (tMin a) (cut i.castSucc) := by
      dsimp only [c]; rw [min_eq_right h1_lt.le]
    have hc2 : c i.succ = min (tMax a) (cut i.succ) := by
      dsimp only [c]
      exact max_eq_right (le_min (tMin_le_tMax a) h2_gt.le)
    ext p
    simp only [strip', Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, one_mul, hc1, hc2]
    constructor
    · rintro ⟨hp, h1, h2⟩
      have hpr := mem_Icc_tMin_tMax (a := a) hp
      exact ⟨hp, max_le hpr.1 h1, le_min hpr.2 h2⟩
    · rintro ⟨hp, h1, h2⟩
      exact ⟨hp, le_trans (le_max_right _ _) h1, le_trans h2 (min_le_right _ _)⟩
  -- Apply Fubini + Lipschitz lower bound to each strip i
  let E : Fin n → ℝ := fun i =>
    (c i.succ - c i.castSucc) + 2 * |slL a (c i.succ) - slL a (c i.castSucc)| +
      2 * |slR a (c i.succ) - slR a (c i.castSucc)|
  have hterm : ∀ i : Fin n,
      (n : ℝ) * (∫ t in c i.castSucc..c i.succ, slLen a t * gSlice a t) - E i ≤
        ∫ x in sq,
          let rectangle := Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2
          let q := (n : ℝ) * (volume (strip' a 1 cut i ∩ rectangle)).toReal
          q * (1 - q) := by
    intro i
    rw [integral_q_mul_one_sub_q (measurableSet_strip' a 1 cut i) Set.inter_subset_left (hvol i)]
    have hvol_c : (volume (sq ∩ {p | a * p.1 + p.2 ∈ Set.Icc (c i.castSucc) (c i.succ)})).toReal = 1 / (n : ℝ) := by
      rw [← hstrip_eq i]; exact hvol i
    rw [hstrip_eq i]
    exact strip_double_integral_lower_bound ha (hc_mem i.castSucc).1
      (hc_mono (Fin.castSucc_le_succ i)) (hc_mem i.succ).2 hvol_c
  -- Sum over all i : Fin n
  have hsum_le : ∑ i : Fin n, ((n : ℝ) * (∫ t in c i.castSucc..c i.succ, slLen a t * gSlice a t) - E i) ≤
      ∑ i : Fin n, ∫ x in sq,
        let rectangle := Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2
        let q := (n : ℝ) * (volume (strip' a 1 cut i ∩ rectangle)).toReal
        q * (1 - q) :=
    Finset.sum_le_sum fun i _ => hterm i
  -- Telescope the integral sum to ∫ tMin a..tMax a
  have hint_tel : ∑ i : Fin n, ∫ t in c i.castSucc..c i.succ, slLen a t * gSlice a t =
      ∫ t in tMin a..tMax a, slLen a t * gSlice a t := by
    have htel : ∀ m : ℕ, (hm : m ≤ n) →
        ∑ i : Fin m, ∫ t in c ⟨i.val, by omega⟩..c ⟨i.val + 1, by omega⟩, slLen a t * gSlice a t =
          ∫ t in c 0..c ⟨m, by omega⟩, slLen a t * gSlice a t := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        exact intervalIntegral.integral_add_adjacent_intervals
          (((continuous_slLen a).mul (continuous_gSlice a)).intervalIntegrable _ _)
          (((continuous_slLen a).mul (continuous_gSlice a)).intervalIntegrable _ _)
    have hlast := htel n le_rfl
    have h0 : c 0 = tMin a := hc_0
    have hn_last : c ⟨n, Nat.lt_succ_self n⟩ = tMax a := hc_last
    rw [h0, hn_last] at hlast
    exact hlast
  -- Bound ∑ i, E i ≤ 6
  have hE_sum : ∑ i : Fin n, E i ≤ 6 := by
    have hsplit : ∑ i : Fin n, E i =
        (∑ i : Fin n, (c i.succ - c i.castSucc)) +
        2 * (∑ i : Fin n, |slL a (c i.succ) - slL a (c i.castSucc)|) +
        2 * (∑ i : Fin n, |slR a (c i.succ) - slR a (c i.castSucc)|) := by
      dsimp only [E]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, fin_sum_sub c, hc_0, hc_last]
    have h1 : tMax a - tMin a ≤ 2 := tMax_sub_tMin ha
    have h2 : ∑ i : Fin n, |slL a (c i.succ) - slL a (c i.castSucc)| ≤ 1 :=
      sum_abs_sub_le_one (slL_mono_or_anti a) hc_mono (fun i => slL_mem_Icc a (c i) (hc_mem i))
    have h3 : ∑ i : Fin n, |slR a (c i.succ) - slR a (c i.castSucc)| ≤ 1 :=
      sum_abs_sub_le_one (slR_mono_or_anti a) hc_mono (fun i => slR_mem_Icc a (c i) (hc_mem i))
    linarith
  have hF_ge := integral_F_ge_five_over_72 ha
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hint_tel] at hsum_le
  unfold expectedSquaredDiscrepancy'
  have hsimp : (n : ℝ) * ((∑ i : Fin n, ∫ x in sq,
        let rectangle := Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2
        let q := (n : ℝ) * (volume (strip' a 1 cut i ∩ rectangle)).toReal
        q * (1 - q)) / (n : ℝ) ^ 2) =
      (∑ i : Fin n, ∫ x in sq,
        let rectangle := Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2
        let q := (n : ℝ) * (volume (strip' a 1 cut i ∩ rectangle)).toReal
        q * (1 - q)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hsimp, le_div_iff₀ hn_pos]
  have hmul : ((5 : ℝ) / 72 - 6 / (n : ℝ)) * (n : ℝ) = (n : ℝ) * ((5 : ℝ) / 72) - 6 := by
    field_simp [hn_pos.ne']
  rw [hmul]
  nlinarith

private lemma general_lower_bound {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {cut : Fin (n + 1) → ℝ}
    (hpart : parallelPartition' a b cut) :
    (5 : ℝ) / 72 - 6 / (n : ℝ) ≤ (n : ℝ) * expectedSquaredDiscrepancy' (strip' a b cut) := by
  by_cases hab : |a| ≤ |b|
  · have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, abs_zero] at hab
      have ha0 : a = 0 := abs_nonpos_iff.mp hab
      rcases hpart.1 with h | h <;> exact h (by assumption)
    rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
    · have hred := scale_neg_reduction hb_neg hpart
      rw [← hred.2]
      have ha'_le : |a / b| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr hb_ne)]
        exact hab
      exact normalized_lower_bound hn ha'_le hred.1
    · have hred := scale_pos_reduction hb_pos hpart
      rw [← hred.2]
      have ha'_le : |a / b| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr hb_ne)]
        exact hab
      exact normalized_lower_bound hn ha'_le hred.1
  · push_neg at hab
    have hsw_part : parallelPartition' b a cut := swap_parallelPartition hpart
    rw [← swap_discrepancy a b cut]
    have ha_ne : a ≠ 0 := by
      intro ha0; rw [ha0, abs_zero] at hab; linarith [abs_nonneg b]
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have hred := scale_neg_reduction ha_neg hsw_part
      rw [← hred.2]
      have hb'_le : |b / a| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr ha_ne)]
        exact hab.le
      exact normalized_lower_bound hn hb'_le hred.1
    · have hred := scale_pos_reduction ha_pos hsw_part
      rw [← hred.2]
      have hb'_le : |b / a| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr ha_ne)]
        exact hab.le
      exact normalized_lower_bound hn hb'_le hred.1

theorem main_proof :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ (n : ℕ) (a b : ℝ) (cut : Fin (n + 1) → ℝ),
        N ≤ n → parallelPartition' a b cut →
          (5 : ℝ) / 72 - epsilon ≤
            (n : ℝ) * expectedSquaredDiscrepancy' (strip' a b cut) := by
  intro epsilon heps
  refine ⟨max 1 ⌈6 / epsilon⌉₊, ?_⟩
  intro n a b cut hn hpart
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnceil : ⌈6 / epsilon⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h6_le : 6 / (n : ℝ) ≤ epsilon := by
    have h1 : 6 / epsilon ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hnceil)
    rw [div_le_iff₀ hn_pos]
    rw [div_le_iff₀ heps] at h1
    linarith
  have hlb := general_lower_bound hn1 hpart
  linarith

end OMA_Proof_arxiv_2310_13927

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_13927.main :=
  OMA_Proof_arxiv_2310_13927.main_proof

