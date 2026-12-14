import OMAStatements.S_arxiv_2103_15741
import Mathlib

namespace OMA.P_arxiv_2103_15741

open MeasureTheory unitInterval OMA.S_arxiv_2103_15741

/-- The half of `[0,1]` in which a point lies. -/
noncomputable def col (x : I) : Bool := decide ((x : ℝ) < 1 / 2)

lemma measurable_col : Measurable col := by
  refine measurable_to_countable' fun b => ?_
  have hm : MeasurableSet {x : I | (x : ℝ) < 1 / 2} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  cases b
  · have : col ⁻¹' {false} = {x : I | (x : ℝ) < 1 / 2}ᶜ := by
      ext x; simp [col]
    rw [this]; exact hm.compl
  · have : col ⁻¹' {true} = {x : I | (x : ℝ) < 1 / 2} := by
      ext x; simp [col]
    rw [this]; exact hm

/-- The complete bipartite graphon with two halves. -/
noncomputable def bip : GraphFunction where
  g x y := if col x = col y then 0 else 1
  measurable := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_eq_fun (measurable_col.comp measurable_fst)
      (measurable_col.comp measurable_snd)
  nonneg x y := by split_ifs <;> norm_num
  le_one x y := by split_ifs <;> norm_num
  symm x y := by
    by_cases h : col x = col y
    · simp [h]
    · have h' : ¬ col y = col x := fun e => h e.symm
      simp [h, h']

/-- Proper 2-colourings. -/
def Proper {V : Type} (F : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ u v, F.Adj u v → c u ≠ c v

lemma vol_half (b : Bool) : (volume : Measure I) (col ⁻¹' {b}) = 1 / 2 := by
  have hm : MeasurableSet {x : I | (x : ℝ) < 1 / 2} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have htrue : (volume : Measure I) {x : I | (x : ℝ) < 1 / 2} = 1 / 2 := by
    rw [Measure.Subtype.volume_def, comap_subtype_coe_apply measurableSet_Icc]
    have : ((↑) : I → ℝ) '' {x : I | (x : ℝ) < 1 / 2} = Set.Ico 0 (1 / 2) := by
      ext t
      simp only [Set.mem_image, Set.mem_Ico]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2.1, hx⟩
      · rintro ⟨h0, h1⟩
        exact ⟨⟨t, h0, by linarith⟩, h1, rfl⟩
    rw [this, Real.volume_Ico]
    norm_num [ENNReal.ofReal_div_of_pos]
  cases b
  · have : col ⁻¹' {false} = {x : I | (x : ℝ) < 1 / 2}ᶜ := by
      ext x; simp [col]
    rw [this, prob_compl_eq_one_sub hm, htrue]
    rw [one_div, ENNReal.one_sub_inv_two]
  · have : col ⁻¹' {true} = {x : I | (x : ℝ) < 1 / 2} := by
      ext x; simp [col]
    rw [this, htrue]

open Classical in
lemma integrand_eq {V : Type} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (x : V → I) :
    ∏ e ∈ F.edgeFinset,
      Sym2.lift ⟨fun a b => bip.g (x a) (x b), fun a b => bip.symm (x a) (x b)⟩ e =
    if Proper F (fun v => col (x v)) then 1 else 0 := by
  classical
  split_ifs with h
  · refine Finset.prod_eq_one fun e he => ?_
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have := h u v he
      simp [bip, this]
  · simp only [Proper, not_forall, not_not] at h
    obtain ⟨u, v, huv, hc⟩ := h
    refine Finset.prod_eq_zero (i := s(u, v)) ?_ ?_
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact huv
    · simp [bip, hc]

lemma box_eq {V : Type} (c : V → Bool) :
    {x : V → I | (fun v => col (x v)) = c} = Set.univ.pi (fun v => col ⁻¹' {c v}) := by
  ext x
  simp [funext_iff]

open Classical in
/-- Number of proper 2-colourings. -/
noncomputable def N {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) : ℝ :=
  ∑ c : V → Bool, if Proper F c then (1 : ℝ) else 0

lemma density_bip {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) :
    density F bip = N F * (1 / 2) ^ Fintype.card V := by
  classical
  unfold N
  unfold density
  have key : ∀ x : V → I, (∏ e ∈ F.edgeFinset,
      Sym2.lift ⟨fun a b => bip.g (x a) (x b), fun a b => bip.symm (x a) (x b)⟩ e) =
      ∑ c : V → Bool, (if Proper F c then (1 : ℝ) else 0) *
        (Set.univ.pi (fun v => col ⁻¹' {c v})).indicator 1 x := by
    intro x
    convert integrand_eq F x using 1
    · rw [Finset.sum_eq_single (fun v => col (x v))]
      · have : x ∈ Set.univ.pi (fun v => col ⁻¹' {col (x v)}) := by
          simp
        simp
      · intro c _ hc
        have : x ∉ Set.univ.pi (fun v => col ⁻¹' {c v}) := by
          rw [← box_eq]
          exact fun h => hc h.symm
        simp [Set.indicator_of_notMem this]
      · simp
  simp_rw [key]
  have hmeas : ∀ c : V → Bool, MeasurableSet (Set.univ.pi (fun v => col ⁻¹' {c v})) :=
    fun c => MeasurableSet.univ_pi fun v => measurable_col (measurableSet_singleton _)
  rw [integral_finsetSum]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, integral_indicator_one (hmeas c), measureReal_def,
      volume_pi_pi]
    simp_rw [vol_half]
    simp
  · intro c _
    exact ((integrable_const (1 : ℝ)).indicator (hmeas c)).const_mul _



lemma proper_sum {V₁ V₂ : Type} (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂)
    (d : V₁ ⊕ V₂ → Bool) :
    Proper (F₁ ⊕g F₂) d ↔ Proper F₁ (d ∘ Sum.inl) ∧ Proper F₂ (d ∘ Sum.inr) := by
  constructor
  · intro h
    exact ⟨fun u v huv => h (.inl u) (.inl v) (by simpa using huv),
      fun u v huv => h (.inr u) (.inr v) (by simpa using huv)⟩
  · rintro ⟨h₁, h₂⟩ (u | u) (v | v) huv
    · exact h₁ u v (by simpa using huv)
    · simp at huv
    · simp at huv
    · exact h₂ u v (by simpa using huv)

lemma N_sum {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (F₁ : SimpleGraph V₁) (F₂ : SimpleGraph V₂) : N (F₁ ⊕g F₂) = N F₁ * N F₂ := by
  classical
  unfold N
  rw [← (Equiv.sumArrowEquivProdArrow V₁ V₂ Bool).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : ((Equiv.sumArrowEquivProdArrow V₁ V₂ Bool).symm (a, b)) ∘ Sum.inl = a := by
    funext v; simp
  have h2 : ((Equiv.sumArrowEquivProdArrow V₁ V₂ Bool).symm (a, b)) ∘ Sum.inr = b := by
    funext v; simp
  rw [proper_sum, h1, h2]
  split_ifs <;> simp_all

lemma glue_ne {k₁ k₂ : ℕ} (F₁ : SimpleGraph (Fin k₁)) (F₂ : SimpleGraph (Fin k₂))
    (i₁ : Fin k₁) (i₂ : Fin k₂) (u v : Fin k₁ ⊕ Fin k₂) (h : (F₁ ⊕g F₂).Adj u v) :
    glue i₁ i₂ u ≠ glue i₁ i₂ v := by
  rcases u with u | u <;> rcases v with v | v
  · have := F₁.ne_of_adj (by simpa using h)
    simpa [glue] using this
  · simp at h
  · simp at h
  · have huv := F₂.ne_of_adj (by simpa using h)
    by_cases hu : u = i₂ <;> by_cases hv : v = i₂
    · exact absurd (hu.trans hv.symm) huv
    · simp [glue, hu, hv]
    · simp [glue, hu, hv]
    · simp [glue, hu, hv, huv]

lemma proper_join {k₁ k₂ : ℕ} (F₁ : SimpleGraph (Fin k₁)) (F₂ : SimpleGraph (Fin k₂))
    (i₁ : Fin k₁) (i₂ : Fin k₂) (c : Fin k₁ ⊕ {j : Fin k₂ // j ≠ i₂} → Bool) :
    Proper (join F₁ F₂ i₁ i₂) c ↔ Proper (F₁ ⊕g F₂) (c ∘ glue i₁ i₂) := by
  constructor
  · intro h u v huv
    refine h _ _ ?_
    rw [join, SimpleGraph.fromRel_adj]
    exact ⟨glue_ne F₁ F₂ i₁ i₂ u v huv, Or.inl ⟨u, v, rfl, rfl, huv⟩⟩
  · intro h a b hab
    rw [join, SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
    · exact h u v huv
    · exact fun e => h u v huv e.symm

lemma proper_not {V : Type} (F : SimpleGraph V) (c : V → Bool) :
    Proper F (fun v => !c v) ↔ Proper F c := by
  simp [Proper]

lemma N_join {k₁ k₂ : ℕ} (F₁ : SimpleGraph (Fin k₁)) (F₂ : SimpleGraph (Fin k₂))
    (i₁ : Fin k₁) (i₂ : Fin k₂) : 2 * N (join F₁ F₂ i₁ i₂) = N F₁ * N F₂ := by
  classical
  set s := Equiv.piSplitAt i₂ (fun _ : Fin k₂ => Bool)
  let M : Bool → ℝ := fun b => ∑ b' : {j : Fin k₂ // j ≠ i₂} → Bool,
    if Proper F₂ (s.symm (b, b')) then (1 : ℝ) else 0
  have hsplit : ∀ (b : Bool) (b' : {j : Fin k₂ // j ≠ i₂} → Bool),
      s.symm (!b, fun j => !b' j) = fun j => !(s.symm (b, b') j) := by
    intro b b' 
    funext j
    by_cases h : j = i₂
    · subst h; simp [s, Equiv.piSplitAt]
    · simp [s, Equiv.piSplitAt, h]
  have hM : ∀ b, M (!b) = M b := by
    intro b
    let τ : Equiv.Perm ({j : Fin k₂ // j ≠ i₂} → Bool) :=
      ⟨fun f j => !f j, fun f j => !f j, by intro f; funext j; simp,
        by intro f; funext j; simp⟩
    simp only [M]
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [τ, Equiv.coe_fn_mk]
    simp only [hsplit, proper_not]
  have hN2 : N F₂ = M false + M true := by
    unfold N
    rw [← s.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  have hM' : ∀ b, M b = N F₂ / 2 := by
    intro b
    rw [hN2]
    cases b
    · have := hM true; simp at this; rw [this]; ring
    · have := hM true; simp at this; rw [this]; ring
  have hN1 : N F₁ = ∑ a : Fin k₁ → Bool, if Proper F₁ a then (1 : ℝ) else 0 := rfl
  rw [hN1]
  conv_lhs => unfold N
  rw [← (Equiv.sumArrowEquivProdArrow (Fin k₁) {j : Fin k₂ // j ≠ i₂} Bool).symm.sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hg : ∀ b', ((Equiv.sumArrowEquivProdArrow (Fin k₁) {j : Fin k₂ // j ≠ i₂} Bool).symm
      (a, b') ∘ glue i₁ i₂) ∘ Sum.inr = s.symm (a i₁, b') := by
    intro b'
    funext j
    by_cases h : j = i₂
    · subst h; simp [s, Equiv.piSplitAt, glue]
    · simp [s, Equiv.piSplitAt, glue, h]
  have hl : ∀ b', ((Equiv.sumArrowEquivProdArrow (Fin k₁) {j : Fin k₂ // j ≠ i₂} Bool).symm
      (a, b') ∘ glue i₁ i₂) ∘ Sum.inl = a := by
    intro b'
    funext j
    simp [glue]
  simp_rw [proper_join, proper_sum, hg, hl]
  have := hM' (a i₁)
  simp only [M] at this
  by_cases ha : Proper F₁ a
  · simp only [ha, true_and, if_true, one_mul]
    rw [this]; ring
  · simp [ha]

lemma card_ne {k : ℕ} (i : Fin k) : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
  simp [Fintype.card_subtype_compl]

lemma singular_bip : IsSingular bip := by
  intro k₁ k₂ F₁ F₂ hk₁ hk₂
  obtain ⟨m, rfl⟩ : ∃ m, k₂ = m + 1 := ⟨k₂ - 1, by omega⟩
  rw [density_bip]
  have hj : ∀ (i₁ : Fin k₁) (i₂ : Fin (m + 1)), density (join F₁ F₂ i₁ i₂) bip =
      N F₁ * N F₂ * (1 / 2) ^ (k₁ + (m + 1)) := by
    intro i₁ i₂
    rw [density_bip]
    have h2 := N_join F₁ F₂ i₁ i₂
    rw [Fintype.card_sum, card_ne, Fintype.card_fin]
    simp only [Nat.add_sub_cancel]
    have e : N (join F₁ F₂ i₁ i₂) = N F₁ * N F₂ / 2 := by linarith
    rw [e, ← add_assoc, pow_succ]
    ring
  simp_rw [hj]
  rw [N_sum F₁ F₂]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_sum]
  have hk1 : (k₁ : ℝ) ≠ 0 := by exact_mod_cast hk₁.ne'
  have hk2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

lemma not_const (p : ℝ) : ¬ ∀ᵐ z ∂(volume : Measure (I × I)), bip.g z.1 z.2 = p := by
  intro hae
  rw [ae_iff] at hae
  have hprod : ∀ a b : Bool,
      (volume : Measure (I × I)) ((col ⁻¹' {a}) ×ˢ (col ⁻¹' {b})) ≠ 0 := by
    intro a b
    rw [Measure.volume_eq_prod, Measure.prod_prod, vol_half, vol_half]
    simp
  by_cases hp : p = 0
  · refine hprod true false (measure_mono_null ?_ hae)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    simp [bip, hx, hy, hp]
  · refine hprod true true (measure_mono_null ?_ hae)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    simp only [bip, hx, hy, Set.mem_ofPred_eq, if_true]
    exact fun h => hp h.symm

end OMA.P_arxiv_2103_15741

open OMA.P_arxiv_2103_15741 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2103_15741.main) := by
  intro h
  obtain ⟨p, _, hae⟩ := h bip singular_bip
  exact not_const p hae
