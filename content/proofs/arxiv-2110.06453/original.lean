import OMAStatements.S_arxiv_2110_06453

open scoped BigOperators
open OMA.S_arxiv_2110_06453

namespace OMA

private theorem positive_coordinate {G : Type} [Fintype G] {d : ℕ}
    (x : JoinPoint G d) : ∃ v, 0 < x.val v := by
  have hs : 0 < ∑ v, x.val v := by rw [x.property.2.1]; exact zero_lt_one
  obtain ⟨v, _, hv⟩ := (Finset.sum_pos_iff_of_nonneg (fun v _ => x.property.1 v)).mp hs
  exact ⟨v, hv⟩

private theorem continuous_coordinate {G : Type} [Fintype G] {d : ℕ}
    (v : Fin (d + 1) × G) : Continuous (fun x : JoinPoint G d => x.val v) :=
  (continuous_apply v).comp continuous_subtype_val

private noncomputable def joinVertex {G : Type} [Fintype G] {d : ℕ}
    (v : Fin (d + 1) × G) : JoinPoint G d := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, ?_, ?_, ?_⟩
  · intro w
    by_cases h : w = v <;> simp [h]
  · simp
  · intro i a b ha hb
    have heqa : (i, a) = v := by by_contra h; simp [h] at ha
    have heqb : (i, b) = v := by by_contra h; simp [h] at hb
    exact congrArg Prod.snd (heqa.trans heqb.symm)

open Classical in
private theorem joinVertex_val {G : Type} [Fintype G] {d : ℕ}
    (v w : Fin (d + 1) × G) :
    (joinVertex v).val w = (if w = v then 1 else 0) := by
  rfl

private noncomputable def translate {G : Type} [Group G] [Fintype G] {d : ℕ}
    (g : G) (x : JoinPoint G d) : JoinPoint G d := by
  refine ⟨fun v => x.val (v.1, g⁻¹ * v.2), ?_, ?_, ?_⟩
  · intro v
    exact x.property.1 _
  · exact ((Equiv.refl _).prodCongr (Equiv.mulLeft g⁻¹)).sum_comp x.val |>.trans x.property.2.1
  · intro i a b ha hb
    exact mul_left_cancel (x.property.2.2 i _ _ ha hb)

private theorem translate_val {G : Type} [Group G] [Fintype G] {d : ℕ}
    (g : G) (x : JoinPoint G d) (i : Fin (d + 1)) (a : G) :
    (translate g x).val (i, a) = x.val (i, g⁻¹ * a) := rfl

private theorem translate_spec {G : Type} [Group G] [Fintype G] {d : ℕ}
    (g : G) (x : JoinPoint G d) (i : Fin (d + 1)) (a : G) :
    (translate g x).val (i, g * a) = x.val (i, a) := by
  simp [translate_val]

private theorem eq_translate {G : Type} [Group G] [Fintype G] {d : ℕ}
    {g : G} {x y : JoinPoint G d}
    (h : ∀ (i : Fin (d + 1)) (a : G), y.val (i, g * a) = x.val (i, a)) :
    y = translate g x := by
  apply Subtype.ext
  funext v
  obtain ⟨i, a⟩ := v
  rw [translate_val, ← h i (g⁻¹ * a)]
  simp

private theorem translate_one {G : Type} [Group G] [Fintype G] {d : ℕ}
    (x : JoinPoint G d) : translate (1 : G) x = x := by
  apply Subtype.ext
  funext ⟨i, a⟩
  simp [translate_val]

private theorem translate_mul {G : Type} [Group G] [Fintype G] {d : ℕ}
    (g h : G) (x : JoinPoint G d) : translate g (translate h x) = translate (g * h) x := by
  apply Subtype.ext
  funext ⟨i, a⟩
  simp [translate_val, mul_assoc]

private theorem continuous_translate {G : Type} [Group G] [Fintype G] {d : ℕ}
    (g : G) : Continuous (translate g : JoinPoint G d → JoinPoint G d) := by
  apply Continuous.subtype_mk
  exact continuous_pi (fun v => continuous_coordinate (v.1, g⁻¹ * v.2))

private theorem translate_injective {G : Type} [Group G] [Fintype G] {d : ℕ}
    (x : JoinPoint G d) : Function.Injective (fun g : G => translate g x) := by
  intro g h heq
  obtain ⟨⟨i, a⟩, ha⟩ := positive_coordinate x
  have hg : 0 < (translate g x).val (i, g * a) := by simpa only [translate_spec] using ha
  have hh : 0 < (translate h x).val (i, h * a) := by simpa only [translate_spec] using ha
  change translate g x = translate h x at heq
  rw [heq] at hg
  exact mul_right_cancel ((translate h x).property.2.2 i _ _ hg hh)

private theorem card_le_of_cover {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (h : HasCover G d k) : Fintype.card G ≤ k := by
  classical
  obtain ⟨U, _, hU, hsep⟩ := h
  let x : JoinPoint G d := joinVertex (0, 1)
  choose color hcolor using fun g : G => hU (translate g x)
  have hinj : Function.Injective color := by
    intro g h heq
    by_contra hne
    have hne' : h * g⁻¹ ≠ 1 := by
      intro hl
      apply hne
      have := congrArg (· * g) hl
      simpa [mul_assoc, eq_comm] using this
    apply hsep (color g) (h * g⁻¹) hne' _ _ _ (hcolor g)
    · simpa only [heq] using hcolor h
    · intro j a
      rw [← show translate (h * g⁻¹) (translate g x) = translate h x by
        simp [translate_mul, mul_assoc]]
      exact translate_spec _ _ _ _
  simpa using Fintype.card_le_of_injective color hinj

private theorem cover_zero {G : Type} [Group G] [Fintype G] :
    HasCover G 0 (Fintype.card G) := by
  classical
  let e := Fintype.equivFin G
  let U (i : Fin (Fintype.card G)) := {x : JoinPoint G 0 | 0 < x.val (0, e.symm i)}
  refine ⟨U, fun i => isOpen_lt continuous_const (continuous_coordinate _), ?_, ?_⟩
  · intro x
    obtain ⟨⟨j, a⟩, ha⟩ := positive_coordinate x
    have hj : j = 0 := Fin.eq_zero j
    exact ⟨e a, by simpa [U, hj] using ha⟩
  · intro i g hne x y hxy hx hy
    change 0 < x.val (0, e.symm i) at hx
    change 0 < y.val (0, e.symm i) at hy
    have hg : 0 < y.val (0, g * e.symm i) := by simpa only [hxy] using hx
    exact hne ((mul_eq_right.mp (y.property.2.2 0 _ _ hg hy)))

private theorem least_zero (G : Type) [Group G] [Fintype G] :
    IsLeast {k : ℕ | HasCover G 0 k} (Fintype.card G) :=
  ⟨cover_zero, fun _ h => card_le_of_cover h⟩

/- Rows represent the points of an orbit. Each color can have positive weight in at most one row. -/
section UpperBound

private def MatrixGood {R C : Type} (w : R → C → ℝ) : Prop :=
  (∀ r c, 0 ≤ w r c) ∧ (∀ r, ∃ c, 0 < w r c) ∧
    ∀ r s c, 0 < w r c → 0 < w s c → r = s

private abbrev ColorMatrix (R C : Type) := {w : R → C → ℝ // MatrixGood w}

private def Spare {R C : Type} (w : ColorMatrix R C) (e : C → ℝ) : Prop :=
  (∀ c, 0 ≤ e c) ∧ (∃ c, 0 < e c) ∧ ∀ c, 0 < e c → ∀ r, w.val r c = 0

open Classical in
private noncomputable def clearColumn {R C : Type} (b : C) (t : ℝ) (w : R → C → ℝ) (e : C → ℝ) :
    R → C → ℝ :=
  fun r c => if c = b then (1 - t) * w r b else w r c + t * w r b * e c

private theorem clearColumn_good {R C : Type} (b : C) (t : unitInterval)
    (w : ColorMatrix R C) (e : C → ℝ) (he : Spare w e) :
    MatrixGood (clearColumn b t w.val e) := by
  classical
  obtain ⟨hn, hp, hu⟩ := w.property
  obtain ⟨en, ep, ez⟩ := he
  have ht := unitInterval.nonneg t
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr (unitInterval.le_one t)
  have hnon (r : R) (c : C) : 0 ≤ (t : ℝ) * w.val r b * e c := mul_nonneg (mul_nonneg ht (hn r b)) (en c)
  refine ⟨fun r c => ?_, fun r => ?_, fun r s c hr hs => ?_⟩
  · by_cases h : c = b
    · simp [clearColumn, h, mul_nonneg ht' (hn r b)]
    · simp [clearColumn, h, add_nonneg (hn r c) (hnon r c)]
  · obtain ⟨c, hc⟩ := hp r
    by_cases h : c = b
    · subst c
      by_cases ht1 : (t : ℝ) = 1
      · obtain ⟨c, hce⟩ := ep
        have hcb : c ≠ b := by intro heq; rw [heq] at hce; rw [ez b hce r] at hc; exact lt_irrefl _ hc
        refine ⟨c, ?_⟩
        simp only [clearColumn, hcb, if_false, ht1, one_mul]
        exact add_pos_of_nonneg_of_pos (hn r c) (mul_pos hc hce)
      · exact ⟨b, by simpa [clearColumn] using mul_pos (sub_pos.mpr (lt_of_le_of_ne (unitInterval.le_one t) ht1)) hc⟩
    · refine ⟨c, ?_⟩
      simp only [clearColumn, h, if_false]
      exact add_pos_of_pos_of_nonneg hc (hnon r c)
  · by_cases h : c = b
    · subst c
      simp only [clearColumn, if_true] at hr hs
      exact hu r s b
        (pos_of_mul_pos_right hr ht') (pos_of_mul_pos_right hs ht')
    · simp only [clearColumn, h, if_false] at hr hs
      by_cases hce : 0 < e c
      · rw [ez c hce r, zero_add] at hr
        rw [ez c hce s, zero_add] at hs
        exact hu r s b (pos_of_mul_pos_right (pos_of_mul_pos_left hr (en c)) ht)
          (pos_of_mul_pos_right (pos_of_mul_pos_left hs (en c)) ht)
      · have he0 : e c = 0 := le_antisymm (le_of_not_gt hce) (en c)
        simp only [he0, mul_zero, add_zero] at hr hs
        exact hu r s c hr hs

open Classical in
private noncomputable def assignColumn {R C : Type} (r : R) (b : C) (t : ℝ) (w : R → C → ℝ) :
    R → C → ℝ := fun s c =>
  if s = r then (if c = b then t else (1 - t) * w s c) else w s c

private theorem assignColumn_good {R C : Type} (r : R) (b : C) (t : unitInterval)
    (w : ColorMatrix R C) (hb : ∀ s, w.val s b = 0) :
    MatrixGood (assignColumn r b t w.val) := by
  classical
  obtain ⟨hn, hp, hu⟩ := w.property
  have ht := unitInterval.nonneg t
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr (unitInterval.le_one t)
  refine ⟨fun s c => ?_, fun s => ?_, fun s u c hs hu' => ?_⟩
  · by_cases h : s = r <;> by_cases hc : c = b <;>
      simp [assignColumn, h, hc, ht, hn, mul_nonneg ht' (hn r c)]
  · by_cases h : s = r
    · subst s
      by_cases ht0 : 0 < (t : ℝ)
      · exact ⟨b, by simpa [assignColumn] using ht0⟩
      · have ht0' : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht0) ht
        obtain ⟨c, hc⟩ := hp r
        have hcb : c ≠ b := by rintro rfl; simp [hb] at hc
        exact ⟨c, by simpa [assignColumn, hcb, ht0'] using hc⟩
    · obtain ⟨c, hc⟩ := hp s
      exact ⟨c, by simpa [assignColumn, h] using hc⟩
  · by_cases hcb : c = b
    · subst c
      have hpos (a : R) (ha : 0 < assignColumn r b t w.val a b) : a = r := by
        by_contra h
        simp [assignColumn, h, hb] at ha
      exact (hpos s hs).trans (hpos u hu').symm
    · have hpos (a : R) (ha : 0 < assignColumn r b t w.val a c) : 0 < w.val a c := by
        by_cases h : a = r
        · exact pos_of_mul_pos_right (by simpa [assignColumn, h, hcb] using ha) ht'
        · simpa [assignColumn, h] using ha
      exact hu s u c (hpos s hs) (hpos u hu')

private noncomputable def toMatrix {X R C : Type} [TopologicalSpace X]
    (w : X → R → C → ℝ) (hc : ∀ r c, Continuous (fun x => w x r c))
    (hg : ∀ x, MatrixGood (w x)) : C(X, ColorMatrix R C) :=
  ⟨fun x => ⟨w x, hg x⟩, (continuous_pi fun r => continuous_pi (hc r)).subtype_mk _⟩

private theorem matrix_continuous {X R C : Type} [TopologicalSpace X]
    (w : C(X, ColorMatrix R C)) (r : R) (c : C) :
    Continuous (fun x => (w x).val r c) :=
  (continuous_apply c).comp ((continuous_apply r).comp (continuous_subtype_val.comp w.continuous))

/- Move one column into the empty columns, then assign the newly empty column to a chosen row.
The former support of that row supplies empty colors for the next assignment. -/
open Classical in
private theorem clear_and_assign {X R C : Type} [TopologicalSpace X]
    (w : C(X, ColorMatrix R C)) (e : C(X, C → ℝ)) (he : ∀ x, Spare (w x) (e x))
    (r : R) (b : C) : ∃ (w' : C(X, ColorMatrix R C)) (e' : C(X, C → ℝ)),
    Nonempty (w.Homotopy w') ∧ (∀ x, Spare (w' x) (e' x)) ∧
    (∀ x c, (w' x).val r c = if c = b then 1 else 0) ∧
    ∀ x s c, s ≠ r → (w x).val s b = 0 → (w' x).val s c = (w x).val s c := by
  classical
  let W : C(unitInterval × X, ColorMatrix R C) :=
    toMatrix (fun p => clearColumn b p.1 (w p.2).val (e p.2)) (by
      intro s c
      by_cases h : c = b
      · simp only [clearColumn, h, if_true]
        exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((matrix_continuous w s b).comp continuous_snd)
      · simp only [clearColumn, h, if_false]
        exact ((matrix_continuous w s c).comp continuous_snd).add
          (((continuous_subtype_val.comp continuous_fst).mul
            ((matrix_continuous w s b).comp continuous_snd)).mul
              (((continuous_apply c).comp e.continuous).comp continuous_snd)))
    (fun p => clearColumn_good b p.1 (w p.2) (e p.2) (he p.2))
  let w₁ : C(X, ColorMatrix R C) := W.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have hb : ∀ x s, (w₁ x).val s b = 0 := by
    intro x s
    change clearColumn b (↑(1 : unitInterval)) (w x).val (e x) s b = 0
    simp [clearColumn]
  have H₁ : w.Homotopy w₁ := ⟨W, fun x => Subtype.ext (by
    funext s c
    change clearColumn b (↑(0 : unitInterval)) (w x).val (e x) s c = (w x).val s c
    by_cases h : c = b <;> simp [clearColumn, h]), fun _ => rfl⟩
  let V : C(unitInterval × X, ColorMatrix R C) :=
    toMatrix (fun p => assignColumn r b p.1 (w₁ p.2).val) (by
      intro s c
      by_cases h : s = r
      · by_cases hc : c = b
        · simp only [assignColumn, h, hc, if_true]
          exact continuous_subtype_val.comp continuous_fst
        · simp only [assignColumn, h, hc, if_true, if_false]
          exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((matrix_continuous w₁ r c).comp continuous_snd)
      · simp only [assignColumn, h, if_false]
        exact (matrix_continuous w₁ s c).comp continuous_snd)
    (fun p => assignColumn_good r b p.1 (w₁ p.2) (hb p.2))
  let w₂ : C(X, ColorMatrix R C) := V.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  have H₂ : w₁.Homotopy w₂ := ⟨V, fun x => Subtype.ext (by
    funext s c
    change assignColumn r b (↑(0 : unitInterval)) (w₁ x).val s c = (w₁ x).val s c
    by_cases h : s = r <;> by_cases hc : c = b <;> simp [assignColumn, h, hc, hb]), fun _ => rfl⟩
  have h₂ (x : X) (s : R) (c : C) :
      (w₂ x).val s c = if s = r then (if c = b then 1 else 0) else (w₁ x).val s c := by
    change assignColumn r b (↑(1 : unitInterval)) (w₁ x).val s c = _
    by_cases h : s = r <;> by_cases hc : c = b <;> simp [assignColumn, h, hc]
  let e₂ : C(X, C → ℝ) := ⟨fun x c => (w₁ x).val r c, continuous_pi (matrix_continuous w₁ r)⟩
  refine ⟨w₂, e₂, ⟨H₁.trans H₂⟩, fun x => ?_, fun x c => by simp [h₂], ?_⟩
  · refine ⟨(w₁ x).property.1 r, (w₁ x).property.2.1 r, ?_⟩
    intro c hc s
    change 0 < (w₁ x).val r c at hc
    have hcb : c ≠ b := by rintro rfl; simp [hb] at hc
    rw [h₂]
    by_cases hs : s = r
    · simp [hs, hcb]
    · simp only [hs, if_false]
      apply le_antisymm _ ((w₁ x).property.1 s c)
      exact le_of_not_gt (fun hp => hs ((w₁ x).property.2.2 s r c hp hc))
  · intro x s c hs hs0
    rw [h₂, if_neg hs]
    change clearColumn b (↑(1 : unitInterval)) (w x).val (e x) s c = _
    by_cases h : c = b <;> simp [clearColumn, h, hs0]

open Classical in
private noncomputable def assigned {R C : Type} (e : R ↪ C) : ColorMatrix R C :=
  ⟨fun r c => if c = e r then 1 else 0, by
    refine ⟨fun r c => by by_cases h : c = e r <;> simp [h], fun r => ⟨e r, by simp⟩, ?_⟩
    intro r s c hr hs
    have h₁ : c = e r := by by_contra h; simp [h] at hr
    have h₂ : c = e s := by by_contra h; simp [h] at hs
    exact e.injective (h₁.symm.trans h₂)⟩

private theorem contract_with_spare {X R C : Type} [TopologicalSpace X] [Fintype R]
    (dest : R ↪ C) (w : C(X, ColorMatrix R C)) (e : C(X, C → ℝ))
    (he : ∀ x, Spare (w x) (e x)) : Nonempty (w.Homotopy (ContinuousMap.const X (assigned dest))) := by
  classical
  have step (S : Finset R) : ∃ (w' : C(X, ColorMatrix R C)) (e' : C(X, C → ℝ)),
      Nonempty (w.Homotopy w') ∧ (∀ x, Spare (w' x) (e' x)) ∧
        ∀ r ∈ S, ∀ x c, (w' x).val r c = (assigned dest).val r c := by
    induction S using Finset.induction_on with
    | empty => exact ⟨w, e, ⟨ContinuousMap.Homotopy.refl w⟩, he, by simp⟩
    | insert r S hr ih =>
      obtain ⟨w', e', ⟨h⟩, hsp, hf⟩ := ih
      obtain ⟨w'', e'', ⟨hh⟩, he'', hcur, hold⟩ := clear_and_assign w' e' hsp r (dest r)
      refine ⟨w'', e'', ⟨h.trans hh⟩, he'', ?_⟩
      intro s hs x c
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hcur x c
      · have hsr : s ≠ r := fun heq => hr (heq ▸ hs)
        rw [hold x s c hsr]
        · exact hf s hs x c
        · rw [hf s hs x (dest r)]
          exact if_neg (fun heq => hsr (dest.injective heq.symm))
  obtain ⟨w', _, ⟨h⟩, _, hf⟩ := step Finset.univ
  have heq : w' = ContinuousMap.const X (assigned dest) := by
    ext x r c
    exact hf r (Finset.mem_univ _) x c
  exact ⟨heq ▸ h⟩

private theorem join_compact (G : Type) [Fintype G] (d : ℕ) : CompactSpace (JoinPoint G d) := by
  let S : Set ((Fin (d + 1) × G) → ℝ) := {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧
    ∀ (i : Fin (d + 1)) (a b : G), 0 < x (i, a) → 0 < x (i, b) → a = b}
  let T : Set ((Fin (d + 1) × G) → ℝ) :=
    ⋂ i : Fin (d + 1), ⋂ a : G, ⋂ b : G, ⋂ _h : a ≠ b, {x | x (i, a) = 0 ∨ x (i, b) = 0}
  have hT : IsClosed T := by
    refine isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun h => ?_
    exact (isClosed_eq (continuous_apply (i, a)) continuous_const).union
      (isClosed_eq (continuous_apply (i, b)) continuous_const)
  have he : S = stdSimplex ℝ (Fin (d + 1) × G) ∩ T := by
    ext x
    simp only [S, T, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, stdSimplex]
    constructor
    · rintro ⟨hn, hs, hu⟩
      refine ⟨⟨hn, hs⟩, fun i a b hne => ?_⟩
      by_contra! h
      exact hne (hu i a b (lt_of_le_of_ne (hn _) h.1.symm) (lt_of_le_of_ne (hn _) h.2.symm))
    · rintro ⟨⟨hn, hs⟩, hu⟩
      refine ⟨hn, hs, fun i a b ha hb => ?_⟩
      by_contra hne
      rcases hu i a b hne with he | he <;> linarith
  change CompactSpace ↥S
  apply isCompact_iff_compactSpace.mp
  rw [he]
  exact (isCompact_stdSimplex ℝ _).inter_right hT

private def lastMass {G : Type} [Fintype G] {d : ℕ} (y : JoinPoint G (d + 1)) : ℝ :=
  ∑ a, y.val (Fin.last (d + 1), a)

private theorem join_mass {G : Type} [Fintype G] {d : ℕ} (y : JoinPoint G (d + 1)) :
    (∑ v : Fin (d + 1) × G, y.val (v.1.castSucc, v.2)) + lastMass y = 1 := by
  rw [Fintype.sum_prod_type, lastMass]
  change (∑ i : Fin (d + 1), ∑ a : G, y.val (i.castSucc, a)) + (∑ a : G, y.val (Fin.last (d + 1), a)) = 1
  rw [← Fin.sum_univ_castSucc (fun i : Fin (d + 1 + 1) => ∑ a : G, y.val (i, a))]
  simpa only [Fintype.sum_prod_type] using y.property.2.1

open Classical in
private noncomputable def joinCone {G : Type} [Fintype G] {d : ℕ}
    (g : G) (t : unitInterval) (x : JoinPoint G d) : JoinPoint G (d + 1) := by
  let f (v : Fin (d + 1 + 1) × G) : ℝ :=
    Fin.lastCases (if v.2 = g then (t : ℝ) else 0) (fun i => (1 - (t : ℝ)) * x.val (i, v.2)) v.1
  have hf : ∀ a i, f (Fin.castSucc i, a) = (1 - (t : ℝ)) * x.val (i, a) :=
    fun a i => Fin.lastCases_castSucc i
  have hl : ∀ a, f (Fin.last (d + 1), a) = if a = g then (t : ℝ) else 0 :=
    fun a => Fin.lastCases_last
  have hn : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr (unitInterval.le_one t)
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro ⟨i, a⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · by_cases h : a = g <;> simp [hl, h, unitInterval.nonneg t]
    · rw [hf]; exact mul_nonneg hn (x.property.1 _)
  · rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    simp only [hf, hl, ← Finset.mul_sum, ← Fintype.sum_prod_type, x.property.2.1,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro a b ha hb
      have hae : a = g := by by_contra h; simp [hl, h] at ha
      have hbe : b = g := by by_contra h; simp [hl, h] at hb
      exact hae.trans hbe.symm
    · intro a b ha hb
      rw [hf] at ha hb
      exact x.property.2.2 j a b (pos_of_mul_pos_right ha hn) (pos_of_mul_pos_right hb hn)

private theorem joinCone_old {G : Type} [Fintype G] {d : ℕ}
    (g : G) (t : unitInterval) (x : JoinPoint G d) (i : Fin (d + 1)) (a : G) :
    (joinCone g t x).val (i.castSucc, a) = (1 - (t : ℝ)) * x.val (i, a) := by
  simp only [joinCone, Fin.lastCases_castSucc]

open Classical in
private theorem joinCone_last {G : Type} [Fintype G] {d : ℕ}
    (g : G) (t : unitInterval) (x : JoinPoint G d) (a : G) :
    (joinCone g t x).val (Fin.last (d + 1), a) = if a = g then (t : ℝ) else 0 := by
  simp only [joinCone, Fin.lastCases_last]

private theorem joinCone_mass {G : Type} [Fintype G] {d : ℕ}
    (g : G) (t : unitInterval) (x : JoinPoint G d) : lastMass (joinCone g t x) = t := by
  classical
  simp [lastMass, joinCone_last]

private theorem continuous_joinCone {G : Type} [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    {d : ℕ} : Continuous (fun p : G × (unitInterval × JoinPoint G d) => joinCone p.1 p.2.1 p.2.2) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  rintro ⟨i, a⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    have hg : Continuous (fun g : G => (if a = g then 1 else 0 : ℝ)) := continuous_of_discreteTopology
    have ht : Continuous (fun p : G × (unitInterval × JoinPoint G d) => (p.2.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    convert (hg.comp continuous_fst).mul ht using 1
    funext p
    by_cases h : a = p.1 <;> simp [h]
  · simp only [Fin.lastCases_castSucc]
    have ht : Continuous (fun p : G × (unitInterval × JoinPoint G d) => (p.2.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact (continuous_const.sub ht).mul
      ((continuous_coordinate (j, a)).comp (continuous_snd.comp continuous_snd))

private theorem surjective_joinCone {G : Type} [Group G] [Fintype G] {d : ℕ} :
    Function.Surjective (fun p : G × (unitInterval × JoinPoint G d) => joinCone p.1 p.2.1 p.2.2) := by
  classical
  intro y
  have hy := join_mass y
  have hn : 0 ≤ lastMass y := Finset.sum_nonneg fun a _ => y.property.1 _
  have ht : lastMass y ≤ 1 := by
    have h : 0 ≤ ∑ v : Fin (d + 1) × G, y.val (v.1.castSucc, v.2) :=
      Finset.sum_nonneg fun v _ => y.property.1 _
    linarith
  let t : unitInterval := ⟨lastMass y, hn, ht⟩
  obtain ⟨g, hg⟩ : ∃ g : G, ∀ a : G, y.val (Fin.last (d + 1), a) =
      if a = g then lastMass y else 0 := by
    by_cases h : 0 < lastMass y
    · obtain ⟨g, _, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun a _ => y.property.1 _)).mp h
      have hz : ∀ a : G, a ≠ g → y.val (Fin.last (d + 1), a) = 0 := by
        intro a ha
        exact le_antisymm (le_of_not_gt fun hp => ha (y.property.2.2 _ _ _ hp hpos)) (y.property.1 _)
      have hm : lastMass y = y.val (Fin.last (d + 1), g) :=
        Finset.sum_eq_single g (fun a _ ha => hz a ha) (by simp)
      exact ⟨g, fun a => by by_cases ha : a = g <;> simp [ha, hm, hz]⟩
    · have hzero : lastMass y = 0 := le_antisymm (le_of_not_gt h) hn
      refine ⟨1, fun a => ?_⟩
      simp only [hzero, ite_self]
      apply le_antisymm _ (y.property.1 _)
      refine le_of_not_gt fun hp => h ?_
      exact Finset.sum_pos' (fun a _ => y.property.1 _) ⟨a, Finset.mem_univ _, hp⟩
  obtain ⟨x, hx⟩ : ∃ x : JoinPoint G d, ∀ (i : Fin (d + 1)) (a : G),
      (1 - (t : ℝ)) * x.val (i, a) = y.val (i.castSucc, a) := by
    by_cases h : lastMass y = 1
    · refine ⟨joinVertex (0, 1), fun i a => ?_⟩
      have hsum : ∑ v : Fin (d + 1) × G, y.val (v.1.castSucc, v.2) = 0 := by linarith
      have hz : y.val (i.castSucc, a) = 0 := by
        apply le_antisymm _ (y.property.1 _)
        refine le_of_not_gt fun hp => ?_
        have : 0 < ∑ v : Fin (d + 1) × G, y.val (v.1.castSucc, v.2) :=
          Finset.sum_pos' (fun v _ => y.property.1 _) ⟨(i, a), Finset.mem_univ _, hp⟩
        linarith
      simp [t, h, hz]
    · have hpos : 0 < 1 - lastMass y := sub_pos.mpr (lt_of_le_of_ne ht h)
      let x : JoinPoint G d := ⟨fun v => y.val (v.1.castSucc, v.2) / (1 - lastMass y), by
        refine ⟨fun v => div_nonneg (y.property.1 _) hpos.le, ?_, ?_⟩
        · rw [← Finset.sum_div, div_eq_iff (ne_of_gt hpos)]; linarith
        · intro i a b ha hb
          exact y.property.2.2 _ _ _ ((div_pos_iff_of_pos_right hpos).mp ha) ((div_pos_iff_of_pos_right hpos).mp hb)⟩
      refine ⟨x, fun i a => ?_⟩
      change (1 - lastMass y) * (y.val (i.castSucc, a) / (1 - lastMass y)) = _
      field_simp [ne_of_gt hpos]
  refine ⟨(g, t, x), Subtype.ext ?_⟩
  funext ⟨i, a⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [joinCone_last]; exact (hg a).symm
  · rw [joinCone_old]; exact hx _ _

private theorem translate_joinCone {G : Type} [Group G] [Fintype G] {d : ℕ}
    (h g : G) (t : unitInterval) (x : JoinPoint G d) :
    translate h (joinCone g t x) = joinCone (h * g) t (translate h x) := by
  classical
  apply Subtype.ext
  funext ⟨i, a⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [translate_val, joinCone_last]
    have he : h⁻¹ * a = g ↔ a = h * g := inv_mul_eq_iff_eq_mul
    simp [he]
  · simp [translate_val, joinCone_old]

private def moveRows {G C : Type} [Group G] (g : G) (w : ColorMatrix G C) : ColorMatrix G C :=
  ⟨fun r c => w.val (g⁻¹ * r) c,
    ⟨fun r c => w.property.1 _ _, fun r => w.property.2.1 _,
      fun r s c hr hs => mul_left_cancel (w.property.2.2 _ _ c hr hs)⟩⟩

private theorem moveRows_mul {G C : Type} [Group G] (g h : G) (w : ColorMatrix G C) :
    moveRows g (moveRows h w) = moveRows (g * h) w := by
  apply Subtype.ext
  funext r c
  simp [moveRows, mul_assoc]

private noncomputable def addSpare {R : Type} {k : ℕ} (w : ColorMatrix R (Fin k)) :
    ColorMatrix R (Fin (k + 1)) := by
  refine ⟨fun r => Fin.lastCases 0 (w.val r), ?_, ?_, ?_⟩
  · intro r c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp
    · simpa using w.property.1 r i
  · intro r
    obtain ⟨c, hc⟩ := w.property.2.1 r
    exact ⟨c.castSucc, by simpa using hc⟩
  · intro r s c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp
    · simpa using w.property.2.2 r s i

/-- Each new copy of the group gives one cone for each group element. The translated
contractions agree on their common base and are constant at each cone vertex. -/
private theorem exists_colorMatrix (G : Type) [Group G] [Fintype G] (d : ℕ) :
    ∃ w : C(JoinPoint G d, ColorMatrix G (Fin (Fintype.card G + d))),
      ∀ g x, w (translate g x) = moveRows g (w x) := by
  classical
  induction d with
  | zero =>
    let e := Fintype.equivFin G
    refine ⟨toMatrix (fun x r c => x.val (0, r * e.symm c))
      (fun r c => continuous_coordinate _) ?_, ?_⟩
    · intro x
      refine ⟨fun r c => x.property.1 _, fun r => ?_, fun r s c hr hs => ?_⟩
      · obtain ⟨⟨i, a⟩, ha⟩ := positive_coordinate x
        have hi : i = 0 := Fin.eq_zero i
        exact ⟨e (r⁻¹ * a), by simpa [hi] using ha⟩
      · exact mul_right_cancel (x.property.2.2 0 _ _ hr hs)
    · intro g x
      apply Subtype.ext
      funext r c
      simp [toMatrix, moveRows, translate_val, mul_assoc]
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih
    let k := Fintype.card G + d
    have hzero (x : JoinPoint G d) (r : G) : (addSpare (w x)).val r (Fin.last k) = 0 := by
      change Fin.lastCases (motive := fun _ => ℝ) 0 ((w x).val r) (Fin.last (Fintype.card G + d)) = 0
      exact Fin.lastCases_last
    let E : C(JoinPoint G d, ColorMatrix G (Fin (k + 1))) :=
      toMatrix (fun x => (addSpare (w x)).val) (by
        intro r c
        refine Fin.lastCases ?_ (fun i => ?_) c
        · convert (continuous_const : Continuous (fun _ : JoinPoint G d => (0 : ℝ))) using 1
          funext x
          exact hzero x r
        · simpa only [addSpare, Fin.lastCases_castSucc] using matrix_continuous w r i) (fun x => (addSpare (w x)).property)
    let e : C(JoinPoint G d, Fin (k + 1) → ℝ) :=
      ContinuousMap.const _ (fun i => if i = Fin.last k then 1 else 0)
    have he : ∀ x, Spare (E x) (e x) := by
      intro x
      refine ⟨fun i => by by_cases h : i = Fin.last k <;> simp [e, h], ⟨Fin.last k, by simp [e]⟩, ?_⟩
      intro i hi r
      have hi' : i = Fin.last k := by by_contra h; simp [e, h] at hi
      subst i
      exact hzero x r
    let dest : G ↪ Fin (k + 1) := ⟨fun g => (Fintype.equivFin G g).castLE (by dsimp [k]; omega),
      fun _ _ h => (Fintype.equivFin G).injective (Fin.ext (congrArg (fun i : Fin (k + 1) => i.val) h))⟩
    obtain ⟨H⟩ := contract_with_spare dest E e he
    have hE (g : G) (x : JoinPoint G d) : E (translate g x) = moveRows g (E x) := by
      change addSpare (w (translate g x)) = moveRows g (addSpare (w x))
      rw [hw]
      rfl
    letI : TopologicalSpace G := ⊥
    letI : DiscreteTopology G := ⟨rfl⟩
    letI : CompactSpace (JoinPoint G d) := join_compact G d
    letI : T2Space (JoinPoint G (d + 1)) := inferInstanceAs (T2Space (Subtype _))
    let A := G × (unitInterval × JoinPoint G d)
    let q (p : A) := joinCone p.1 p.2.1 p.2.2
    let P (p : A) : ColorMatrix G (Fin (k + 1)) :=
      moveRows p.1 (H (p.2.1, translate p.1⁻¹ p.2.2))
    have h0 (g : G) (x : JoinPoint G d) : P (g, 0, x) = E x := by
      change moveRows g (H.toFun (0, translate g⁻¹ x)) = _
      rw [H.map_zero_left, ← hE, translate_mul, mul_inv_cancel, translate_one]
    have h1 (g : G) (x : JoinPoint G d) : P (g, 1, x) = moveRows g (assigned dest) := by
      change moveRows g (H.toFun (1, translate g⁻¹ x)) = _
      rw [H.map_one_left]
      rfl
    have hP : Continuous P := by
      have hv (g : G) : Continuous (fun p : unitInterval × JoinPoint G d => P (g, p)) := by
        let T : C(unitInterval × JoinPoint G d, ColorMatrix G (Fin (k + 1))) :=
          H.toContinuousMap.comp ⟨fun p => (p.1, translate g⁻¹ p.2),
            continuous_fst.prodMk ((continuous_translate _).comp continuous_snd)⟩
        apply Continuous.subtype_mk
        exact continuous_pi fun r => continuous_pi fun c => matrix_continuous T (g⁻¹ * r) c
      exact continuous_prod_of_discrete_left.mpr hv
    have hfiber (p p' : A) (h : q p = q p') : P p = P p' := by
      obtain ⟨g, t, x⟩ := p
      obtain ⟨g', t', x'⟩ := p'
      change joinCone g t x = joinCone g' t' x' at h
      have hT : t = t' := Subtype.ext (by simpa only [joinCone_mass] using congrArg lastMass h)
      subst t'
      have hX (ht : t ≠ 1) : x = x' := by
        apply Subtype.ext
        funext ⟨i, a⟩
        have hf := congrArg (fun y : JoinPoint G (d + 1) => y.val (i.castSucc, a)) h
        simp only [joinCone_old] at hf
        apply mul_left_cancel₀ _ hf
        exact sub_ne_zero.mpr (Ne.symm (fun he => ht (Subtype.ext he)))
      have hG (ht : t ≠ 0) : g = g' := by
        by_contra hne
        have hf := congrArg (fun y : JoinPoint G (d + 1) => y.val (Fin.last (d + 1), g)) h
        simp only [joinCone_last, if_neg hne] at hf
        exact ht (Subtype.ext hf)
      by_cases ht0 : t = 0
      · subst t
        rw [h0, h0, hX (by intro he; have he' := congrArg (fun t : unitInterval => (t : ℝ)) he; norm_num at he')]
      · have hg := hG ht0
        subst g'
        by_cases ht : t = 1
        · subst t
          rw [h1, h1]
        · rw [hX ht]
    have hq : Topology.IsQuotientMap q :=
      continuous_joinCone.isClosedMap.isQuotientMap continuous_joinCone surjective_joinCone
    obtain ⟨s, hs⟩ := (surjective_joinCone (G := G) (d := d)).hasRightInverse
    let F (x : JoinPoint G (d + 1)) := P (s x)
    have hF (p : A) : F (q p) = P p := hfiber _ _ (hs _)
    have hFc : Continuous F := hq.continuous_iff.mpr (by simpa only [Function.comp_def, hF] using hP)
    refine ⟨⟨F, hFc⟩, fun g y => ?_⟩
    obtain ⟨⟨a, t, x⟩, rfl⟩ := surjective_joinCone y
    change F (translate g (joinCone a t x)) = moveRows g (F (joinCone a t x))
    rw [translate_joinCone]
    rw [show F (joinCone (g * a) t (translate g x)) = P (g * a, t, translate g x) from hF (g * a, t, translate g x),
      show F (joinCone a t x) = P (a, t, x) from hF (a, t, x)]
    simp only [P, moveRows_mul, translate_mul, mul_inv_rev, inv_mul_cancel_right]

private theorem cover_upper (G : Type) [Group G] [Fintype G] (d : ℕ) :
    HasCover G d (Fintype.card G + d) := by
  obtain ⟨w, hw⟩ := exists_colorMatrix G d
  let U (i : Fin (Fintype.card G + d)) := {x : JoinPoint G d | 0 < (w x).val 1 i}
  refine ⟨U, fun i => isOpen_lt continuous_const (matrix_continuous w 1 i), ?_, ?_⟩
  · intro x
    exact (w x).property.2.1 1
  · intro i g hne x y hxy hx hy
    have hy' := eq_translate hxy
    subst y
    change 0 < (w x).val 1 i at hx
    change 0 < (w (translate g x)).val 1 i at hy
    have hg : 0 < (w (translate g x)).val g i := by simpa [hw, moveRows] using hx
    exact hne ((w (translate g x)).property.2.2 g 1 i hg hy)

end UpperBound

section Chains

private abbrev Chains (V : Type) := List V →₀ ℤ

private noncomputable def simplex {V : Type} (s : List V) : Chains V :=
  Finsupp.single s 1

private noncomputable def extend {V : Type} {M : Type} [AddCommGroup M]
    (f : List V → M) : Chains V →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ f

@[simp] private theorem extend_simplex {V : Type} {M : Type} [AddCommGroup M]
    (f : List V → M) (s : List V) : extend f (simplex s) = f s := by
  rw [extend, simplex, Finsupp.linearCombination_single]
  exact one_smul ℤ _

private theorem chains_ext {V : Type} {M : Type} [AddCommGroup M]
    {f g : Chains V →ₗ[ℤ] M} (h : ∀ s, f (simplex s) = g (simplex s)) : f = g := by
  apply Finsupp.lhom_ext
  intro s a
  rw [← show a • simplex s = Finsupp.single s a by simp [simplex, Finsupp.smul_single]]
  simp [h]

private abbrev supported {V : Type} (P : List V → Prop) :=
  Finsupp.supported ℤ ℤ {s | P s}

private theorem simplex_supported {V : Type} {P : List V → Prop} {s : List V} (h : P s) :
    simplex s ∈ supported P := Finsupp.single_mem_supported ℤ 1 h

private theorem map_supported {V W : Type} (f : Chains V →ₗ[ℤ] Chains W)
    {P : List V → Prop} {Q : List W → Prop}
    (h : ∀ s, P s → f (simplex s) ∈ supported Q) {c : Chains V}
    (hc : c ∈ supported P) : f c ∈ supported Q := by
  change c ∈ Finsupp.supported ℤ ℤ {s | P s} at hc
  rw [Finsupp.supported_eq_span_single] at hc
  exact Submodule.span_induction (fun _ ⟨s, hs, heq⟩ => heq ▸ h s hs)
    (by simp) (fun x y _ _ hx hy => by simpa only [map_add] using Submodule.add_mem _ hx hy)
    (fun a x _ hx => by simpa only [map_smul] using Submodule.smul_mem _ a hx) hc

private theorem eq_on_supported {V : Type} {M : Type} [AddCommGroup M]
    {f g : Chains V →ₗ[ℤ] M} {P : List V → Prop}
    (h : ∀ s, P s → f (simplex s) = g (simplex s)) {c : Chains V}
    (hc : c ∈ supported P) : f c = g c := by
  change c ∈ Finsupp.supported ℤ ℤ {s | P s} at hc
  rw [Finsupp.supported_eq_span_single] at hc
  exact Submodule.span_induction (fun _ ⟨s, hs, heq⟩ => heq ▸ h s hs)
    (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
    (fun a x _ hx => by simp [hx]) hc

private noncomputable def cone {V : Type} (v : V) : Chains V →ₗ[ℤ] Chains V :=
  extend fun s => simplex (v :: s)

@[simp] private theorem cone_simplex {V : Type} (v : V) (s : List V) :
    cone v (simplex s) = simplex (v :: s) := extend_simplex _ _

private noncomputable def boundarySimplex {V : Type} : List V → Chains V
  | [] => 0
  | v :: s => simplex s - cone v (boundarySimplex s)

private noncomputable def boundary {V : Type} : Chains V →ₗ[ℤ] Chains V :=
  extend boundarySimplex

private theorem boundary_simplex {V : Type} (s : List V) :
    boundary (simplex s) = boundarySimplex s := extend_simplex _ _

@[simp] private theorem boundary_empty {V : Type} :
    boundary (simplex ([] : List V)) = 0 := by rw [boundary_simplex]; rfl

private theorem boundary_cons {V : Type} (v : V) (s : List V) :
    boundary (simplex (v :: s)) = simplex s - cone v (boundary (simplex s)) := by
  simp only [boundary_simplex, boundarySimplex]

private theorem boundary_cone {V : Type} (v : V) (c : Chains V) :
    boundary (cone v c) = c - cone v (boundary c) := by
  have h : (boundary ∘ₗ cone v) = LinearMap.id - cone v ∘ₗ boundary := by
    apply chains_ext
    intro s
    simpa using boundary_cons v s
  exact LinearMap.congr_fun h c

@[simp] private theorem boundary_boundary {V : Type} (c : Chains V) :
    boundary (boundary c) = 0 := by
  have h : (boundary ∘ₗ boundary : Chains V →ₗ[ℤ] Chains V) = 0 := by
    apply chains_ext
    intro s
    induction s with
    | nil => simp
    | cons v s ih =>
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at ih ⊢
      rw [boundary_cons, map_sub, boundary_cone, ih]
      simp
  exact LinearMap.congr_fun h c

private noncomputable def mapChains {V W : Type} (f : V → W) : Chains V →ₗ[ℤ] Chains W :=
  extend fun s => simplex (s.map f)

@[simp] private theorem mapChains_simplex {V W : Type} (f : V → W) (s : List V) :
    mapChains f (simplex s) = simplex (s.map f) := extend_simplex _ _

private theorem mapChains_cone {V W : Type} (f : V → W) (v : V) (c : Chains V) :
    mapChains f (cone v c) = cone (f v) (mapChains f c) := by
  have h : (mapChains f ∘ₗ cone v) = (cone (f v) ∘ₗ mapChains f) := by
    apply chains_ext
    intro s
    simp
  exact LinearMap.congr_fun h c

private theorem mapChains_boundary {V W : Type} (f : V → W) (c : Chains V) :
    mapChains f (boundary c) = boundary (mapChains f c) := by
  have h : (mapChains f ∘ₗ boundary) = (boundary ∘ₗ mapChains f) := by
    apply chains_ext
    intro s
    induction s with
    | nil => simp
    | cons v s ih =>
      simp only [LinearMap.comp_apply, mapChains_simplex, List.map_cons] at ih ⊢
      rw [boundary_cons, boundary_cons, map_sub, mapChains_cone, ih, mapChains_simplex]
  exact LinearMap.congr_fun h c

private theorem mapChains_comp {U V W : Type} (f : V → W) (g : U → V) :
    mapChains f ∘ₗ mapChains g = mapChains (f ∘ g) := by
  apply chains_ext
  intro s
  simp

private theorem boundary_supported {V : Type} (s : List V) :
    boundary (simplex s) ∈ supported (fun t => t.Sublist s ∧ t.length + 1 = s.length) := by
  induction s with
  | nil => simp
  | cons v s ih =>
    rw [boundary_cons]
    refine Submodule.sub_mem _ (simplex_supported ⟨List.Sublist.cons _ (List.Sublist.refl _), by simp⟩) ?_
    apply map_supported (cone v) _ ih
    intro t ht
    rw [cone_simplex]
    exact simplex_supported ⟨ht.1.cons_cons _, by simp [ht.2]⟩

private noncomputable def conedMap {V W : Type} (label : List V → W) :
    ℕ → Chains V →ₗ[ℤ] Chains W
  | 0 => extend fun s => if s.isEmpty then simplex [] else 0
  | n + 1 => extend fun s => cone (label s) (conedMap label n (boundary (simplex s)))

@[simp] private theorem conedMap_zero {V W : Type} (label : List V → W) :
    conedMap label 0 (simplex []) = simplex [] := by simp [conedMap]

private theorem conedMap_succ {V W : Type} (label : List V → W) (n : ℕ) (s : List V) :
    conedMap label (n + 1) (simplex s) =
      cone (label s) (conedMap label n (boundary (simplex s))) := by simp [conedMap]

private theorem conedMap_boundary {V W : Type} (label : List V → W) (n : ℕ)
    {c : Chains V} (hc : c ∈ supported (fun s => s.length = n + 1)) :
    boundary (conedMap label (n + 1) c) = conedMap label n (boundary c) := by
  induction n generalizing c with
  | zero =>
    refine eq_on_supported (f := boundary ∘ₗ conedMap label 1)
      (g := conedMap label 0 ∘ₗ boundary) ?_ hc
    intro s hs
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hs
    simp [conedMap_succ, boundary_cons]
  | succ n ih =>
    refine eq_on_supported (f := boundary ∘ₗ conedMap label (n + 2))
      (g := conedMap label (n + 1) ∘ₗ boundary) ?_ hc
    intro s hs
    simp only [LinearMap.comp_apply, conedMap_succ, boundary_cone, sub_eq_self]
    have hb : boundary (simplex s) ∈ supported (fun t => t.length = n + 1) := by
      exact (Finsupp.mem_supported ℤ _).mpr fun t ht => by
        have hlen : t.length + 1 = s.length :=
          ((Finsupp.mem_supported ℤ _).mp (boundary_supported s) ht).2
        change t.length = n + 1
        omega
    rw [ih hb, boundary_boundary, map_zero, map_zero]

private theorem conedMap_natural {V W V' W' : Type}
    (label : List V → W) (label' : List V' → W') (f : V → V') (g : W → W')
    (h : ∀ s, label' (s.map f) = g (label s)) (n : ℕ) (c : Chains V) :
    mapChains g (conedMap label n c) = conedMap label' n (mapChains f c) := by
  induction n generalizing c with
  | zero =>
    apply LinearMap.congr_fun (f := mapChains g ∘ₗ conedMap label 0)
      (g := conedMap label' 0 ∘ₗ mapChains f)
    apply chains_ext
    intro s
    cases s <;> simp [conedMap]
  | succ n ih =>
    apply LinearMap.congr_fun (f := mapChains g ∘ₗ conedMap label (n + 1))
      (g := conedMap label' (n + 1) ∘ₗ mapChains f)
    apply chains_ext
    intro s
    simp only [LinearMap.comp_apply, mapChains_simplex, conedMap_succ]
    rw [mapChains_cone, ← h, ih, mapChains_boundary, mapChains_simplex]

private theorem conedMap_supported {V W : Type} (label : List V → W)
    (n : ℕ) (s : List V) (hs : s.length = n) :
    conedMap label n (simplex s) ∈ supported (fun t => t.length = n ∧
      ∃ l : List (List V), t = l.map label ∧
        (∀ u ∈ l, u ≠ [] ∧ u.Sublist s) ∧ l.Pairwise (fun a b => b.Sublist a)) := by
  induction n generalizing s with
  | zero =>
    have : s = [] := List.length_eq_zero_iff.mp hs
    subst s
    rw [conedMap_zero]
    exact simplex_supported ⟨rfl, [], rfl, by simp, by simp⟩
  | succ n ih =>
    rw [conedMap_succ]
    have hb := boundary_supported s
    apply map_supported (cone (label s) ∘ₗ conedMap label n) _ hb
    intro u hu
    have hlen : u.length = n := by omega
    apply map_supported (cone (label s)) _ (ih u hlen)
    intro t ht
    rcases ht with ⟨htlen, l, rfl, hl, hp⟩
    rw [cone_simplex]
    refine simplex_supported ⟨by simp [htlen], s :: l, rfl, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨by rintro rfl; simp at hs, List.Sublist.refl _⟩
      · exact ⟨(hl a ha).1, (hl a ha).2.trans hu.1⟩
    · exact List.pairwise_cons.mpr ⟨fun a ha => (hl a ha).2.trans hu.1, hp⟩

end Chains

section OrderedChains

private noncomputable def normalized {V : Type} : Chains V →ₗ[ℤ] Chains V := by
  classical
  exact extend (fun s => if s.Nodup then simplex s else 0)

open Classical in
private theorem normalized_simplex {V : Type} (s : List V) :
    normalized (simplex s) = (if s.Nodup then simplex s else 0) := by
  classical
  exact extend_simplex _ _

private theorem normalized_cone {V : Type} (a : V) (c : Chains V) :
    normalized (cone a (normalized c)) = normalized (cone a c) := by
  classical
  apply LinearMap.congr_fun (f := normalized ∘ₗ cone a ∘ₗ normalized)
    (g := normalized ∘ₗ cone a)
  apply chains_ext
  intro s
  by_cases h : s.Nodup
  · simp [normalized_simplex, h]
  · have h' : ¬(a :: s).Nodup := fun hn => h (List.nodup_cons.mp hn).2
    simp [normalized_simplex, h, h']

private theorem normalized_double_cone {V : Type} (a : V) (c : Chains V) :
    normalized (cone a (cone a c)) = 0 := by
  classical
  apply LinearMap.congr_fun (f := normalized ∘ₗ cone a ∘ₗ cone a) (g := 0)
  apply chains_ext
  intro s
  simp [normalized_simplex]

private theorem normalized_boundary_of_repeat {V : Type} [PartialOrder V] (s : List V)
    (hs : s.Pairwise (· ≥ ·)) (hn : ¬ s.Nodup) : normalized (boundary (simplex s)) = 0 := by
  classical
  induction s with
  | nil => exact False.elim (hn List.nodup_nil)
  | cons a s ih =>
    cases s with
    | nil => exact False.elim (hn (by simp))
    | cons b t =>
      by_cases hab : a = b
      · subst b
        rw [boundary_cons, boundary_cons, map_sub, map_sub, cone_simplex, map_sub, sub_sub_cancel]
        exact normalized_double_cone a _
      · obtain ⟨has, hbt⟩ := List.pairwise_cons.mp hs
        have ha : a ∉ b :: t := by
          intro h
          rcases List.mem_cons.mp h with h | h
          · exact hab h
          · exact hab (le_antisymm ((List.pairwise_cons.mp hbt).1 a h) (has b (by simp)))
        have hn' : ¬ (b :: t).Nodup := fun h => hn (List.nodup_cons.mpr ⟨ha, h⟩)
        rw [boundary_cons, map_sub, normalized_simplex, if_neg hn', ← normalized_cone,
          ih hbt hn', map_zero, map_zero, sub_zero]

private theorem normalized_boundary {V : Type} [PartialOrder V] {c : Chains V}
    (hc : c ∈ supported (fun s => s.Pairwise (· ≥ ·))) :
    normalized (boundary (normalized c)) = normalized (boundary c) := by
  classical
  refine eq_on_supported (f := normalized ∘ₗ boundary ∘ₗ normalized)
    (g := normalized ∘ₗ boundary) ?_ hc
  intro s hs
  by_cases h : s.Nodup
  · simp [normalized_simplex, h]
  · simpa [normalized_simplex, h] using (normalized_boundary_of_repeat s hs h).symm

private theorem normalized_natural {V W : Type} (f : V → W) (hf : Function.Injective f)
    (c : Chains V) : normalized (mapChains f c) = mapChains f (normalized c) := by
  classical
  apply LinearMap.congr_fun (f := normalized ∘ₗ mapChains f) (g := mapChains f ∘ₗ normalized)
  apply chains_ext
  intro s
  by_cases h : s.Nodup
  · simp [normalized_simplex, h, h.map hf]
  · have h' : ¬ (s.map f).Nodup := fun h' => h (List.Nodup.of_map f h')
    simp [normalized_simplex, h, h']

end OrderedChains

private theorem pairwise_dist_all {E : Type} [PseudoMetricSpace E] (B : ℝ) (hB : 0 ≤ B)
    (L : List E) (h : L.Pairwise (fun a b => dist a b ≤ B)) :
    ∀ a ∈ L, ∀ b ∈ L, dist a b ≤ B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hf, ht⟩ := List.pairwise_cons.mp h
    intro a ha b hb
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      rcases List.mem_cons.mp hb with hb | hb
      · subst b; simpa using hB
      · exact hf b hb
    · rcases List.mem_cons.mp hb with hb | hb
      · subst b; rw [dist_comm]; exact hf a ha
      · exact ih ht a ha b hb

/- Barycentric subdivision sends each simplex to flags of faces and decreases its mesh. -/
section BarycentricSubdivision

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def barycenter (s : List E) : E := (s.length : ℝ)⁻¹ • s.sum

private theorem barycenter_map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗ[ℝ] F) (s : List E) : barycenter (s.map f) = f (barycenter s) := by
  simp [barycenter, map_list_sum]

private theorem barycenter_mem {s : List E} (hs : s ≠ []) {K : Set E} (hK : Convex ℝ K)
    (h : ∀ x ∈ s, x ∈ K) : barycenter s ∈ K := by
  have hlen : (s.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr hs).ne'
  have heq : s.sum = ∑ i : Fin s.length, s.get i := by
    rw [← List.sum_ofFn, List.ofFn_get]
  rw [barycenter, heq, Finset.smul_sum]
  exact hK.sum_mem (fun _ _ => by positivity)
    (by simp [hlen]) (fun i _ => h _ (List.get_mem _ _))

private theorem barycenter_dist_of_sublist {s t : List E} (ht : t ≠ []) (hsub : t.Sublist s)
    {B : ℝ} (hB : 0 ≤ B) (hd : s.Pairwise fun x y => dist x y ≤ B) :
    dist (barycenter s) (barycenter t) ≤ (1 - (s.length : ℝ)⁻¹) * B := by
  obtain ⟨u, hp⟩ := hsub.exists_perm_append
  have hs : s ≠ [] := fun he => ht (List.sublist_nil.mp (he ▸ hsub))
  have hslen : 0 < (s.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hs
  have htlen : 0 < (t.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr ht
  have hls : (s.length : ℝ) = (t.length : ℝ) + (u.length : ℝ) := by
    exact_mod_cast (hp.length_eq.trans List.length_append)
  by_cases hu : u = []
  · subst u
    simp only [List.append_nil] at hp
    rw [show barycenter s = barycenter t by simp [barycenter, hp.sum_eq, hp.length_eq], dist_self]
    apply mul_nonneg _ hB
    have h1 : 1 ≤ (s.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hs
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  · have hul : 0 < (u.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hu
    let K := convexHull ℝ {x | x ∈ s}
    have hkc : Convex ℝ K := convex_convexHull _ _
    have htk : barycenter t ∈ K := barycenter_mem ht hkc fun x hx => subset_convexHull ℝ _ (hsub.subset hx)
    have huk : barycenter u ∈ K := barycenter_mem hu hkc fun x hx =>
      subset_convexHull ℝ _ (hp.mem_iff.mpr (List.mem_append_right _ hx))
    have hbnd : Bornology.IsBounded K := isBounded_convexHull.mpr s.finite_toSet.isBounded
    have hdK : dist (barycenter u) (barycenter t) ≤ B := by
      apply (Metric.dist_le_diam_of_mem hbnd huk htk).trans
      rw [show Metric.diam K = Metric.diam {x | x ∈ s} from convexHull_diam _]
      exact Metric.diam_le_of_forall_dist_le hB (pairwise_dist_all B hB s hd)
    have hb : barycenter s - barycenter t =
        ((u.length : ℝ) / s.length) • (barycenter u - barycenter t) := by
      have hst : (s.length : ℝ)⁻¹ * (t.length : ℝ) - 1 = -((u.length : ℝ) / s.length) := by
        field_simp [hslen.ne']; linarith
      have hTS : t.sum = (t.length : ℝ) • barycenter t := by
        simp [barycenter, smul_smul, mul_inv_cancel₀ htlen.ne']
      have hUS : u.sum = (u.length : ℝ) • barycenter u := by
        simp [barycenter, smul_smul, mul_inv_cancel₀ hul.ne']
      conv_lhs => rw [barycenter, hp.sum_eq, List.sum_append, hTS, hUS, smul_add, smul_smul, smul_smul]
      rw [smul_sub, div_eq_mul_inv, mul_comm (u.length : ℝ)]
      have hst' : (s.length : ℝ)⁻¹ * (t.length : ℝ) - 1 = -((s.length : ℝ)⁻¹ * (u.length : ℝ)) := by
        simpa [div_eq_mul_inv, mul_comm] using hst
      have hsm := congrArg (fun z : ℝ => z • barycenter t) hst'
      simp only [sub_smul, one_smul, neg_smul] at hsm
      calc
        _ = (((s.length : ℝ)⁻¹ * t.length) • barycenter t - barycenter t) +
            ((s.length : ℝ)⁻¹ * u.length) • barycenter u := by abel
        _ = _ := by rw [hsm]; abel
    have hm : (u.length : ℝ) / s.length ≤ 1 - (s.length : ℝ)⁻¹ := by
      have h1 : 1 ≤ (t.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr ht
      rw [div_le_iff₀ hslen]
      rw [sub_mul, one_mul, inv_mul_cancel₀ hslen.ne']
      linarith
    rw [dist_eq_norm, hb, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hul.le hslen.le)]
    rw [dist_eq_norm] at hdK
    exact (mul_le_mul_of_nonneg_left hdK (div_nonneg hul.le hslen.le)).trans
      (mul_le_mul_of_nonneg_right hm hB)

private theorem subdivision_control (n N : ℕ) (hn : n ≤ N + 1) (B : ℝ) (hB : 0 ≤ B)
    (K : Set E) (hK : Convex ℝ K) {s : List E} (hs : s.length = n)
    (hm : ∀ x ∈ s, x ∈ K) (hd : s.Pairwise fun x y => dist x y ≤ B) :
    conedMap barycenter n (simplex s) ∈ supported (fun t => t.length = n ∧
      (∀ x ∈ t, x ∈ K) ∧ t.Pairwise (fun x y => dist x y ≤ (1 - ((N + 1 : ℕ) : ℝ)⁻¹) * B)) := by
  have h := conedMap_supported barycenter n s hs
  refine (Finsupp.mem_supported ℤ _).mpr fun t ht => ?_
  obtain ⟨hl, l, rfl, hlist, hchain⟩ := (Finsupp.mem_supported ℤ _).mp h ht
  refine ⟨hl, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact barycenter_mem (hlist _ hu).1 hK fun y hy => hm _ ((hlist _ hu).2.subset hy)
  · rw [List.pairwise_map]
    clear ht hl
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨hle, hch⟩ := List.pairwise_cons.mp hchain
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih (fun u hu => hlist u (by simp [hu])) hch⟩
      have ha := hlist a (by simp)
      have hb' := hlist b (by simp [hb])
      have haN : (a.length : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (ha.2.length_le.trans (hs ▸ hn))
      exact (barycenter_dist_of_sublist hb'.1 (hle b hb) hB (hd.sublist ha.2)).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (inv_anti₀ (by exact_mod_cast List.length_pos_iff.mpr ha.1) haN) _) hB)

end BarycentricSubdivision

/- A small simplex determines a disjoint allocation of colors to orbit rows. A chain of
strictly nested allocations has at most one allocation of each possible cardinality. -/
section CoverLabels

private abbrev Ambient (G : Type) (d : ℕ) := (Fin (d + 1) × G) → ℝ

private def actAmbient {G : Type} [Group G] {d : ℕ} (g : G) : Ambient G d →ₗ[ℝ] Ambient G d where
  toFun x v := x (v.1, g⁻¹ * v.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem actAmbient_val {G : Type} [Group G] {d : ℕ} (g : G) (x : Ambient G d)
    (v : Fin (d + 1) × G) : actAmbient g x v = x (v.1, g⁻¹ * v.2) := rfl

private theorem isometry_actAmbient {G : Type} [Group G] [Fintype G] {d : ℕ} (g : G) :
    Isometry (actAmbient (d := d) g) := by
  refine isometry_iff_dist_eq.mpr fun x y => le_antisymm ?_ ?_
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro v
    exact (dist_pi_le_iff dist_nonneg).mp (le_refl (dist x y)) (v.1, g⁻¹ * v.2)
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro v
    have h := (dist_pi_le_iff dist_nonneg).mp
      (le_refl (dist (actAmbient g x) (actAmbient g y))) (v.1, g * v.2)
    simpa only [actAmbient_val, inv_mul_cancel_left] using h

private theorem cover_uniform_choice {G : Type} [Group G] [Fintype G] {d k : ℕ}
    {U : Fin k → Set (JoinPoint G d)} (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ δ > 0, ∃ chooseColor : JoinPoint G d → Fin k,
      ∀ x y : JoinPoint G d, dist x.val y.val < δ → y ∈ U (chooseColor x) := by
  letI : MetricSpace (JoinPoint G d) := inferInstanceAs (MetricSpace (Subtype _))
  letI : CompactSpace (JoinPoint G d) := join_compact G d
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := U) isCompact_univ ho (fun x _ =>
    Set.mem_iUnion.mpr (hc x))
  choose f hf using fun x : JoinPoint G d => h x (Set.mem_univ x)
  exact ⟨δ, hδ, f, fun x y hy => hf x (by apply Metric.mem_ball.mpr; rw [dist_comm]; exact hy)⟩

private abbrev Configuration (G : Type) (k : ℕ) := Finset (G × Fin k)

private def ConfigGood {G : Type} {k : ℕ} (B : Configuration G k) : Prop :=
  (∀ g : G, ∃ i, (g, i) ∈ B) ∧
    ∀ g h i, (g, i) ∈ B → (h, i) ∈ B → g = h

private noncomputable def configuration {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (f : JoinPoint G d → Fin k) (L : List (Ambient G d)) : Configuration G k := by
  classical
  exact Finset.univ.filter fun p => ∃ x : JoinPoint G d, x.val ∈ L ∧ f (translate p.1⁻¹ x) = p.2

private theorem mem_configuration {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (f : JoinPoint G d → Fin k) (L : List (Ambient G d)) (g : G) (c : Fin k) :
    (g, c) ∈ configuration f L ↔ ∃ x : JoinPoint G d, x.val ∈ L ∧ f (translate g⁻¹ x) = c := by
  classical
  simp [configuration]

private theorem configuration_mono {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (f : JoinPoint G d → Fin k) {L M : List (Ambient G d)} (h : L.Sublist M) :
    configuration f L ⊆ configuration f M := by
  rintro ⟨g,c⟩ hgc
  rcases (mem_configuration f L g c).mp hgc with ⟨x, hx, hxc⟩
  exact (mem_configuration f M g c).mpr ⟨x, h.subset hx, hxc⟩

private def shiftConfig {G : Type} [Group G] {k : ℕ} (g : G) (B : Configuration G k) :
    Configuration G k := B.map (Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl _)).toEmbedding

private theorem mem_shiftConfig {G : Type} [Group G] {k : ℕ} (g r : G) (i : Fin k)
    (B : Configuration G k) : (g * r, i) ∈ shiftConfig g B ↔ (r, i) ∈ B := by
  change (g * r, i) ∈ B.map (Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl (Fin k))).toEmbedding ↔ _
  rw [Finset.mem_map_equiv]
  simp

private theorem shiftConfig_injective {G : Type} [Group G] {k : ℕ} (g : G) :
    Function.Injective (shiftConfig (k := k) g) := Finset.map_injective _

private theorem configuration_equivariant {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (f : JoinPoint G d → Fin k) (g : G) (L : List (Ambient G d)) :
    configuration f (L.map (actAmbient g)) = shiftConfig g (configuration f L) := by
  ext p
  obtain ⟨r,i⟩ := p
  obtain ⟨r, rfl⟩ := (Equiv.mulLeft g).surjective r
  change (g * r, i) ∈ _ ↔ (g * r, i) ∈ _
  rw [mem_shiftConfig, mem_configuration, mem_configuration]
  constructor
  · rintro ⟨x, hx, hxi⟩
    refine ⟨translate g⁻¹ x, ?_, ?_⟩
    · obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
      have h' : actAmbient g⁻¹ x.val = y := by
        rw [← hxy]
        funext v
        simp [actAmbient_val]
      change actAmbient g⁻¹ x.val ∈ L
      rw [h']; exact hy
    · simpa only [translate_mul, mul_inv_rev] using hxi
  · rintro ⟨x, hx, hxi⟩
    refine ⟨translate g x, List.mem_map.mpr ⟨x.val, hx, rfl⟩, ?_⟩
    simpa [translate_mul, mul_assoc] using hxi

private theorem configuration_good {G : Type} [Group G] [Fintype G] {d k : ℕ}
    {U : Fin k → Set (JoinPoint G d)}
    (hsep : ∀ (i : Fin k) (g : G), g ≠ 1 → ∀ x y : JoinPoint G d,
      (∀ (j : Fin (d + 1)) (a : G), y.val (j, g * a) = x.val (j, a)) →
        x ∈ U i → y ∉ U i)
    (δ : ℝ) (hδ : 0 < δ) (f : JoinPoint G d → Fin k)
    (hf : ∀ x y : JoinPoint G d, dist x.val y.val < δ → y ∈ U (f x))
    (L : List (Ambient G d)) (hne : L ≠ [])
    (hL : ∀ x ∈ L, ∃ a : JoinPoint G d, a.val = x)
    (B : ℝ) (hB : 0 ≤ B) (hsmall : B < δ)
    (hD : L.Pairwise (fun x y => dist x y ≤ B)) : ConfigGood (configuration f L) := by
  refine ⟨?_, ?_⟩
  · intro g
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil L hne
    obtain ⟨x, hx⟩ := hL v hv
    exact ⟨f (translate g⁻¹ x), (mem_configuration _ _ _ _).mpr ⟨x, hx ▸ hv, rfl⟩⟩
  · intro g h i hg hh
    obtain ⟨x, hx, hxi⟩ := (mem_configuration _ _ _ _).mp hg
    obtain ⟨y, hy, hyi⟩ := (mem_configuration _ _ _ _).mp hh
    have hd : dist (translate g⁻¹ x).val (translate g⁻¹ y).val < δ := by
      change dist (actAmbient g⁻¹ x.val) (actAmbient g⁻¹ y.val) < δ
      rw [(isometry_actAmbient g⁻¹).dist_eq]
      exact (pairwise_dist_all B hB L hD _ hx _ hy).trans_lt hsmall
    have hm : translate g⁻¹ y ∈ U i := hxi ▸ hf _ _ hd
    have hn : translate h⁻¹ y ∈ U i := hyi ▸ hf _ _ (by simpa using hδ)
    by_contra hne
    have he : h⁻¹ * g ≠ 1 := by
      intro h1
      apply hne
      exact ((inv_mul_eq_iff_eq_mul).mp h1).trans (mul_one h)
    apply hsep i (h⁻¹ * g) he (translate g⁻¹ y) (translate h⁻¹ y) _ hm hn
    intro j a
    have hT : translate (h⁻¹ * g) (translate g⁻¹ y) = translate h⁻¹ y := by simp [translate_mul, mul_assoc]
    rw [← hT]
    exact translate_spec _ _ _ _

private theorem config_card_bounds {G : Type} [Fintype G] {k : ℕ}
    {B : Configuration G k} (hB : ConfigGood B) : Fintype.card G ≤ B.card ∧ B.card ≤ k := by
  classical
  choose c hc using hB.1
  constructor
  · simpa using Finset.card_le_card_of_injOn (fun g : G => (g, c g))
      (s := Finset.univ) (t := B) (fun g _ => hc g) (fun a _ b _ h => congrArg Prod.fst h)
  · simpa using Finset.card_le_card_of_injOn (fun p : G × Fin k => p.2)
      (s := B) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (by
        rintro ⟨a,i⟩ ha ⟨b,j⟩ hb h
        change i = j at h
        subst j
        exact Prod.ext (hB.2 _ _ _ ha hb) rfl)

private theorem config_chain_length {G : Type} [Fintype G] {k : ℕ}
    (L : List (Configuration G k)) (hn : L.Nodup) (hL : L.Pairwise (· ≥ ·))
    (hm : ∀ B ∈ L, ConfigGood B) : L.length ≤ k + 1 - Fintype.card G := by
  classical
  let f : Configuration G k → ℕ := Finset.card
  have hlt : L.Pairwise (fun a b => f b < f a) := by
    rw [List.pairwise_iff_getElem] at hL ⊢
    have hh : L.Pairwise (· ≠ ·) := hn
    rw [List.pairwise_iff_getElem] at hh
    intro i j hi hj hij
    exact Finset.card_lt_card (lt_of_le_of_ne (hL i j hi hj hij) (Ne.symm (hh i j hi hj hij)))
  have hnod : (L.map f).Nodup := (List.pairwise_map.mpr hlt).imp (fun h => Nat.ne_of_gt h)
  have hs : (L.map f).toFinset ⊆ Finset.Icc (Fintype.card G) k := by
    intro i hi
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_Icc.mpr (config_card_bounds (hm _ hB))
  simpa [List.toFinset_card_of_nodup hnod, Nat.card_Icc] using Finset.card_le_card hs

end CoverLabels

section ColorChains

private def Admissible {G : Type} {k : ℕ} (L : List (Configuration G k)) : Prop :=
  L.Pairwise (· ≥ ·) ∧ ∀ B ∈ L, ConfigGood B

private def Fine {G : Type} [Fintype G] {d : ℕ} (B : ℝ) (L : List (Ambient G d)) : Prop :=
  (∃ K : Set (Ambient G d), Convex ℝ K ∧ K ⊆ Set.range (Subtype.val : JoinPoint G d → Ambient G d) ∧
    ∀ x ∈ L, x ∈ K) ∧ L.Pairwise (fun x y => dist x y ≤ B)

private theorem fine_sublist {G : Type} [Fintype G] {d : ℕ} {B : ℝ}
    {S T : List (Ambient G d)} (hs : S.Sublist T) (ht : Fine B T) : Fine B S := by
  obtain ⟨⟨K, hK, hsub, hmem⟩, hD⟩ := ht
  exact ⟨⟨K, hK, hsub, fun x hx => hmem x (hs.subset hx)⟩, hD.sublist hs⟩

private theorem conf_good_of_fine {G : Type} [Group G] [Fintype G] {d k : ℕ}
    {U : Fin k → Set (JoinPoint G d)}
    (hsep : ∀ (i : Fin k) (g : G), g ≠ 1 → ∀ x y : JoinPoint G d,
      (∀ (j : Fin (d + 1)) (a : G), y.val (j, g * a) = x.val (j, a)) →
        x ∈ U i → y ∉ U i)
    {δ : ℝ} (hδ : 0 < δ) (f : JoinPoint G d → Fin k)
    (hf : ∀ x y : JoinPoint G d, dist x.val y.val < δ → y ∈ U (f x))
    {B : ℝ} (hB : 0 ≤ B) (hsmall : B < δ) {S : List (Ambient G d)}
    (hs : Fine B S) {T : List (Ambient G d)} (ht : T ≠ []) (hsub : T.Sublist S) :
    ConfigGood (configuration f T) := by
  obtain ⟨⟨K, _, hKr, hmem⟩, hD⟩ := fine_sublist hsub hs
  exact configuration_good hsep δ hδ f hf T ht (fun x hx => hKr (hmem x hx)) B hB hsmall hD

private noncomputable def colorChains {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (f : JoinPoint G d → Fin k) (n : ℕ) : Chains (Ambient G d) →ₗ[ℤ] Chains (Configuration G k) :=
  normalized ∘ₗ conedMap (configuration f) n

private theorem colorChains_unnormalized_support {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (f : JoinPoint G d → Fin k) (n : ℕ) (B : ℝ)
    (h : ∀ S, Fine B S → ∀ T, T ≠ [] → T.Sublist S → ConfigGood (configuration f T))
    {a : Chains (Ambient G d)} (ha : a ∈ supported (fun S => S.length = n ∧ Fine B S)) :
    conedMap (configuration f) n a ∈ supported (fun L => L.length = n ∧ Admissible L) := by
  apply map_supported _ _ ha
  intro S hS
  have hs := conedMap_supported (configuration f) n S hS.1
  refine (Finsupp.mem_supported ℤ _).mpr fun L hL => ?_
  obtain ⟨hln, l, rfl, hl, hchain⟩ := (Finsupp.mem_supported ℤ _).mp hs hL
  refine ⟨hln, List.pairwise_map.mpr (hchain.imp fun ht => configuration_mono f ht), ?_⟩
  intro C hC
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hC
  exact h S hS.2 T (hl _ hT).1 (hl _ hT).2

private theorem colorChains_supported {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (f : JoinPoint G d → Fin k) (n : ℕ) (B : ℝ)
    (h : ∀ S, Fine B S → ∀ T, T ≠ [] → T.Sublist S → ConfigGood (configuration f T))
    {a : Chains (Ambient G d)} (ha : a ∈ supported (fun S => S.length = n ∧ Fine B S)) :
    colorChains f n a ∈ supported (fun L => L.length = n ∧ Admissible L ∧ L.Nodup) := by
  classical
  apply map_supported normalized _ (colorChains_unnormalized_support f n B h ha)
  intro S hS
  rw [normalized_simplex]
  split
  · rename_i hn
    exact simplex_supported ⟨hS.1, hS.2, hn⟩
  · exact Submodule.zero_mem _

private theorem colorChains_natural {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (f : JoinPoint G d → Fin k) (n : ℕ) (g : G) (a : Chains (Ambient G d)) :
    colorChains f n (mapChains (actAmbient g) a) = mapChains (shiftConfig g) (colorChains f n a) := by
  simp only [colorChains, LinearMap.comp_apply]
  rw [← conedMap_natural _ _ _ _ (configuration_equivariant f g), normalized_natural _ (shiftConfig_injective g)]

private noncomputable def normalizedBoundary {V : Type} : Chains V →ₗ[ℤ] Chains V :=
  normalized ∘ₗ boundary

private theorem colorChains_boundary {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (f : JoinPoint G d → Fin k) (n : ℕ) (B : ℝ)
    (h : ∀ S, Fine B S → ∀ T, T ≠ [] → T.Sublist S → ConfigGood (configuration f T))
    {a : Chains (Ambient G d)} (ha : a ∈ supported (fun S => S.length = n + 1 ∧ Fine B S)) :
    normalizedBoundary (colorChains f (n + 1) a) = colorChains f n (boundary a) := by
  simp only [colorChains, normalizedBoundary, LinearMap.comp_apply]
  have hm := colorChains_unnormalized_support f (n + 1) B h ha
  have hf : conedMap (configuration f) (n + 1) a ∈ supported (fun s => s.Pairwise (· ≥ ·)) :=
    (Finsupp.mem_supported ℤ _).mpr (fun L hL => ((Finsupp.mem_supported ℤ _).mp hm hL).2.1)
  rw [normalized_boundary hf, conedMap_boundary]
  exact (Finsupp.mem_supported ℤ _).mpr (fun L hL => ((Finsupp.mem_supported ℤ _).mp ha hL).1)

private theorem subdivision_fine {G : Type} [Fintype G] {d n : ℕ}
    (hn : n ≤ d + 1) (B : ℝ) (hB : 0 ≤ B) {a : Chains (Ambient G d)}
    (ha : a ∈ supported (fun S => S.length = n ∧ Fine B S)) :
    conedMap barycenter n a ∈ supported (fun S => S.length = n ∧
      Fine ((1 - ((d + 1 : ℕ) : ℝ)⁻¹) * B) S) := by
  apply map_supported _ _ ha
  intro S hS
  obtain ⟨⟨K, hK, hKr, hmem⟩, hdist⟩ := hS.2
  have hs := subdivision_control n d hn B hB K hK hS.1 hmem hdist
  refine (Finsupp.mem_supported ℤ _).mpr fun T hT => ?_
  obtain ⟨hTn, hTm, hTd⟩ := (Finsupp.mem_supported ℤ _).mp hs hT
  exact ⟨hTn, ⟨K, hK, hKr, hTm⟩, hTd⟩

end ColorChains

section Resolution

private noncomputable def cyclicOp {H V : Type} [Fintype H]
    (act : H → V → V) (g : H) (n : ℕ) : Chains V →ₗ[ℤ] Chains V :=
  if n % 2 = 0 then ∑ h : H, mapChains (act h) else mapChains (act g) - LinearMap.id

private theorem cyclicOp_period {H V : Type} [Fintype H] (act : H → V → V) (g : H) (n : ℕ) :
    cyclicOp act g (n + 2) = cyclicOp act g n := by simp [cyclicOp, show (n + 2) % 2 = n % 2 by omega]

private theorem cyclicOp_natural {H V W : Type} [Fintype H] (act : H → V → V)
    (act' : H → W → W) (g : H) (n : ℕ) (F : Chains V →ₗ[ℤ] Chains W)
    (hF : ∀ h a, F (mapChains (act h) a) = mapChains (act' h) (F a)) (a : Chains V) :
    F (cyclicOp act g n a) = cyclicOp act' g n (F a) := by
  by_cases h : n % 2 = 0 <;> simp [cyclicOp, h, map_sum, hF]

private theorem cyclicOp_boundary {H V : Type} [Fintype H] (act : H → V → V) (g : H)
    (n : ℕ) (a : Chains V) : boundary (cyclicOp act g n a) = cyclicOp act g n (boundary a) :=
  cyclicOp_natural act act g n boundary (fun h a => (mapChains_boundary (act h) a).symm) a

private theorem cyclicOp_cancel {H V : Type} [Group H] [Fintype H] (act : H → V → V)
    (hmul : ∀ h j v, act h (act j v) = act (h * j) v) (g : H) (n : ℕ) (a : Chains V) :
    cyclicOp act g (n + 1) (cyclicOp act g n a) = 0 := by
  have hcomp (h j : H) (a : Chains V) :
      mapChains (act h) (mapChains (act j) a) = mapChains (act (h*j)) a := by
    change ((mapChains (act h)) ∘ₗ (mapChains (act j))) a = _
    rw [mapChains_comp]
    congr 2
    exact funext (hmul h j)
  by_cases hn : n % 2 = 0
  · have hn' : (n+1)%2 ≠ 0 := by omega
    simp only [cyclicOp, hn, hn', if_true, if_false, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.sum_apply, map_sum, hcomp]
    try rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulLeft g) (fun h => mapChains (act h) a))
  · have hn' : (n+1)%2 = 0 := by omega
    simp only [cyclicOp, hn, hn', if_true, if_false, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.sum_apply, map_sub, hcomp]
    try rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulRight g) (fun h => mapChains (act h) a))

private noncomputable def sourceChain {H V : Type} [Fintype H] (act : H → V → V) (g : H)
    (v : ℕ → V) : ℕ → Chains V
  | 0 => simplex [v 0]
  | n + 1 => cone (v (n + 1)) (cyclicOp act g (n + 1) (sourceChain act g v n))

private theorem sourceChain_boundary {H V : Type} [Group H] [Fintype H] (act : H → V → V)
    (hmul : ∀ h j v, act h (act j v) = act (h * j) v) (g : H) (v : ℕ → V) (n : ℕ) :
    boundary (sourceChain act g v (n + 1)) = cyclicOp act g (n + 1) (sourceChain act g v n) := by
  induction n with
  | zero =>
    change boundary (cone (v 1) (cyclicOp act g 1 (simplex [v 0]))) = _
    rw [boundary_cone, cyclicOp_boundary]
    simp [sourceChain, boundary_cons, cyclicOp]
  | succ n ih =>
    rw [sourceChain, boundary_cone, cyclicOp_boundary, ih, cyclicOp_cancel act hmul, map_zero, sub_zero]

private theorem cyclicOp_supported {H V : Type} [Fintype H] (act : H → V → V) (g : H)
    (n : ℕ) {P : List V → Prop} (hP : ∀ h L, P L → P (L.map (act h)))
    {a : Chains V} (ha : a ∈ supported P) : cyclicOp act g n a ∈ supported P := by
  have hs (h : H) : mapChains (act h) a ∈ supported P := by
    apply map_supported _ _ ha
    intro L hL
    rw [mapChains_simplex]
    exact simplex_supported (hP h L hL)
  by_cases h : n % 2 = 0
  · simp only [cyclicOp, h, if_true, LinearMap.sum_apply]
    exact Submodule.sum_mem _ (fun x _ => hs x)
  · simp only [cyclicOp, h, if_false, LinearMap.sub_apply, LinearMap.id_apply]
    exact Submodule.sub_mem _ (hs g) ha

private noncomputable def iterSubdivision {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) : ℕ → Chains E →ₗ[ℤ] Chains E
  | 0 => LinearMap.id
  | i + 1 => conedMap barycenter n ∘ₗ iterSubdivision n i

private theorem iterSubdivision_natural {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →ₗ[ℝ] E) (n i : ℕ) (a : Chains E) :
    iterSubdivision n i (mapChains f a) = mapChains f (iterSubdivision n i a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [iterSubdivision, LinearMap.comp_apply, ih]
    exact (conedMap_natural _ _ _ _ (barycenter_map f) _ _).symm

private theorem iterSubdivision_fine {G : Type} [Fintype G] {d n : ℕ}
    (hn : n ≤ d + 1) (i : ℕ) {a : Chains (Ambient G d)}
    (ha : a ∈ supported (fun S => S.length = n ∧ Fine 1 S)) :
    iterSubdivision n i a ∈ supported (fun S => S.length = n ∧
      Fine ((1 - ((d + 1 : ℕ) : ℝ)⁻¹) ^ i) S) := by
  have hq : 0 ≤ 1 - ((d + 1 : ℕ) : ℝ)⁻¹ := by
    apply sub_nonneg.mpr (inv_le_one_of_one_le₀ _)
    exact_mod_cast Nat.succ_pos d
  induction i with
  | zero => simpa [iterSubdivision] using ha
  | succ i ih =>
    rw [pow_succ', iterSubdivision, LinearMap.comp_apply]
    exact subdivision_fine hn _ (pow_nonneg hq _) ih

private theorem iterSubdivision_boundary {G : Type} [Fintype G] {d n : ℕ}
    (hn : n + 1 ≤ d + 1) (i : ℕ) {a : Chains (Ambient G d)}
    (ha : a ∈ supported (fun S => S.length = n + 1 ∧ Fine 1 S)) :
    boundary (iterSubdivision (n + 1) i a) = iterSubdivision n i (boundary a) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [iterSubdivision, LinearMap.comp_apply]
    rw [conedMap_boundary, ih]
    have h := iterSubdivision_fine hn i ha
    exact (Finsupp.mem_supported ℤ _).mpr (fun L hL => ((Finsupp.mem_supported ℤ _).mp h hL).1)

end Resolution

section JoinChains

private def faceCarrier {G : Type} [Fintype G] {d : ℕ} (a : Fin (d + 1) → G) : Set (Ambient G d) :=
  stdSimplex ℝ (Fin (d + 1) × G) ∩ {x | ∀ i b, b ≠ a i → x (i, b) = 0}

private theorem faceCarrier_convex {G : Type} [Fintype G] {d : ℕ} (a : Fin (d + 1) → G) :
    Convex ℝ (faceCarrier a) := by
  apply (convex_stdSimplex ℝ _).inter
  intro x hx y hy s t hs ht hst i b hb
  change s * x (i,b) + t * y (i,b) = 0
  rw [hx i b hb, hy i b hb, mul_zero, mul_zero, add_zero]

private theorem faceCarrier_subset {G : Type} [Fintype G] {d : ℕ} (a : Fin (d + 1) → G) :
    faceCarrier a ⊆ Set.range (Subtype.val : JoinPoint G d → Ambient G d) := by
  rintro x ⟨⟨hn, hs⟩, hz⟩
  refine ⟨⟨x, hn, hs, fun i b c hb hc => ?_⟩, rfl⟩
  have h₁ : b = a i := by by_contra h; rw [hz i b h] at hb; exact lt_irrefl _ hb
  have h₂ : c = a i := by by_contra h; rw [hz i c h] at hc; exact lt_irrefl _ hc
  exact h₁.trans h₂.symm

private theorem vertex_mem_face {G : Type} [Fintype G] {d : ℕ}
    (a : Fin (d + 1) → G) (v : Fin (d + 1) × G) (hv : v.2 = a v.1) :
    (joinVertex v).val ∈ faceCarrier a := by
  classical
  refine ⟨⟨(joinVertex v).property.1, (joinVertex v).property.2.1⟩, ?_⟩
  intro i b hb
  rw [joinVertex_val, if_neg]
  rintro h
  obtain rfl := congrArg Prod.fst h
  exact hb ((congrArg Prod.snd h).trans hv)

private theorem vertex_dist_le {G : Type} [Fintype G] {d : ℕ} (u v : Fin (d + 1) × G) :
    dist (joinVertex u).val (joinVertex v).val ≤ 1 := by
  classical
  apply (dist_pi_le_iff zero_le_one).mpr
  intro p
  rw [joinVertex_val, joinVertex_val]
  by_cases h₁ : p = u <;> by_cases h₂ : p = v
  · rw [if_pos h₁, if_pos h₂]; norm_num
  · rw [if_pos h₁, if_neg h₂]; norm_num [Real.dist_eq]
  · rw [if_neg h₁, if_pos h₂]; norm_num [Real.dist_eq]
  · rw [if_neg h₁, if_neg h₂]; norm_num

private def shiftVertex {G : Type} [Group G] {d : ℕ} (g : G) (v : Fin (d + 1) × G) :=
  (v.1, g * v.2)

private theorem joinVertex_equivariant {G : Type} [Group G] [Fintype G] {d : ℕ}
    (g : G) (v : Fin (d + 1) × G) :
    (joinVertex (shiftVertex g v)).val = actAmbient g (joinVertex v).val := by
  classical
  funext ⟨i, a⟩
  rw [actAmbient_val, joinVertex_val, joinVertex_val]
  rcases v with ⟨j,b⟩
  simp only [shiftVertex, Prod.mk.injEq, inv_mul_eq_iff_eq_mul]

private def joinApex {G : Type} [Group G] (d i : ℕ) : Fin (d + 1) × G :=
  (if h : i < d + 1 then ⟨i, h⟩ else 0, 1)

private theorem joinSource_good {H G : Type} [Group H] [Fintype H] [Group G] {d : ℕ}
    (ι : H → G) (g : H) (n : ℕ) (hn : n ≤ d) :
    sourceChain (fun h => shiftVertex (d := d) (ι h)) g (joinApex d) n ∈ supported (fun L =>
      L.length = n + 1 ∧ ∃ a : Fin (d + 1) → G, ∀ v ∈ L, v.1.val ≤ n ∧ v.2 = a v.1) := by
  classical
  induction n with
  | zero =>
    apply simplex_supported
    refine ⟨rfl, fun _ => 1, ?_⟩
    intro v hv
    have he : v = joinApex d 0 := by simpa using hv
    subst v
    simp [joinApex]
  | succ n ih =>
    rw [sourceChain]
    have hp := cyclicOp_supported (fun h => shiftVertex (d := d) (ι h)) g (n + 1)
      (P := fun L => L.length = n + 1 ∧ ∃ a : Fin (d + 1) → G, ∀ v ∈ L, v.1.val ≤ n ∧ v.2 = a v.1)
      (fun h L hL => by
        obtain ⟨hl, a, ha⟩ := hL
        refine ⟨by simpa using hl, fun j => ι h * a j, ?_⟩
        intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        have hh := ha w hw
        exact ⟨hh.1, by simp [shiftVertex, hh.2]⟩) (ih (by omega))
    apply map_supported (cone (joinApex d (n + 1))) _ hp
    intro L hL
    obtain ⟨hl, a, ha⟩ := hL
    rw [cone_simplex]
    let i : Fin (d + 1) := ⟨n + 1, by omega⟩
    have hi : joinApex (G := G) d (n + 1) = (i, 1) := by simp [joinApex, i, show n + 1 < d + 1 by omega]
    rw [hi]
    refine simplex_supported ⟨by simp [hl], Function.update a i 1, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [i]
    · obtain ⟨hvn, hva⟩ := ha v hv
      have hvn' : v.1 ≠ i := by
        intro h
        have := congrArg Fin.val h
        change v.1.val = n + 1 at this
        omega
      exact ⟨by omega, by simpa [Function.update_of_ne hvn'] using hva⟩

private theorem joinSource_fine {H G : Type} [Group H] [Fintype H] [Group G] [Fintype G]
    {d : ℕ} (ι : H → G) (g : H) (n : ℕ) (hn : n ≤ d) :
    mapChains (fun v => (joinVertex v).val)
      (sourceChain (fun h => shiftVertex (d := d) (ι h)) g (joinApex d) n) ∈
      supported (fun L => L.length = n + 1 ∧ Fine 1 L) := by
  apply map_supported _ _ (joinSource_good ι g n hn)
  intro S hS
  obtain ⟨hL, a, ha⟩ := hS
  rw [mapChains_simplex]
  refine simplex_supported ⟨by simpa using hL, ⟨faceCarrier a, faceCarrier_convex a, faceCarrier_subset a, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact vertex_mem_face a v (ha v hv).2
  · rw [List.pairwise_map]
    exact List.pairwise_iff_getElem.mpr (fun _ _ _ _ _ => vertex_dist_le _ _)

end JoinChains

section Obstruction

private def TargetDegree {G : Type} {k : ℕ} (n : ℕ) (L : List (Configuration G k)) : Prop :=
  L.length = n + 1 ∧ Admissible L ∧ L.Nodup

private theorem admissible_sublist {G : Type} {k : ℕ} {L M : List (Configuration G k)}
    (h : L.Sublist M) (hM : Admissible M) : Admissible L :=
  ⟨hM.1.sublist h, fun s hs => hM.2 s (h.subset hs)⟩

private theorem targetBoundary_degree {G : Type} {k n : ℕ} {c : Chains (Configuration G k)}
    (hc : c ∈ supported (TargetDegree (n + 1))) :
    normalizedBoundary c ∈ supported (TargetDegree n) := by
  apply map_supported normalizedBoundary _ hc
  intro L hL
  apply map_supported normalized _ (boundary_supported L)
  intro M hM
  classical
  rw [normalized_simplex]
  have hn := hL.2.2.sublist hM.1
  rw [if_pos hn]
  refine simplex_supported ⟨?_, admissible_sublist hM.1 hL.2.1, hn⟩
  have hln := hL.1
  have hmn := hM.2
  omega

private theorem targetBoundary_squared {G : Type} {k n : ℕ} {c : Chains (Configuration G k)}
    (hc : c ∈ supported (TargetDegree n)) : normalizedBoundary (normalizedBoundary c) = 0 := by
  have hb : boundary c ∈ supported (fun L => L.Pairwise (· ≥ ·)) := by
    apply map_supported boundary _ hc
    intro L hL
    exact (Finsupp.mem_supported ℤ _).mpr fun M hm =>
      hL.2.1.1.sublist (((Finsupp.mem_supported ℤ _).mp (boundary_supported L) hm).1)
  simp only [normalizedBoundary, LinearMap.comp_apply]
  rw [normalized_boundary hb, boundary_boundary, map_zero]

private theorem mapChains_empty_coeff {V W : Type} (f : V → W) (c : Chains V) :
    mapChains f c [] = c [] := by
  classical
  refine eq_on_supported
    (f := Finsupp.lapply [] ∘ₗ mapChains f) (g := Finsupp.lapply [])
    (P := fun _ => True) ?_ ((Finsupp.mem_supported ℤ _).mpr fun _ _ => trivial)
  intro L _
  change mapChains f (simplex L) [] = simplex L []
  rw [mapChains_simplex]
  cases L <;> simp [simplex]

/-- On a free cyclic orbit, the norm and the generator minus the identity have
complementary kernels and images over the integers. -/
private theorem cyclic_exact {H V : Type} [CommGroup H] [Fintype H]
    (act : H → V → V) (hone : ∀ v, act 1 v = v)
    (hmul : ∀ a b v, act a (act b v) = act (a * b) v)
    (g : H) (hgen : ∀ h : H, h ∈ Subgroup.zpowers g)
    (P : List V → Prop) (hP : ∀ h L, P L → P (L.map (act h)))
    (hfree : ∀ L, P L → Function.Injective (fun h : H => L.map (act h)))
    (n : ℕ) (c : Chains V) (hc : c ∈ supported P) (hz : cyclicOp act g n c = 0) :
    ∃ a ∈ supported P, cyclicOp act g (n + 1) a = c := by
  classical
  let X := {L : List V // P L}
  letI : MulAction H X := {
    smul := fun h x => ⟨x.val.map (act h), hP h x.val x.property⟩
    one_smul := fun x => Subtype.ext (by change x.val.map (act 1) = x.val; simp [show act 1 = id from funext hone])
    mul_smul := fun h j x => Subtype.ext (by
      change x.val.map (act (h * j)) = (x.val.map (act j)).map (act h)
      rw [List.map_map]
      exact congrArg (fun f => x.val.map f) (funext fun v => (hmul h j v).symm)) }
  let rep (x : X) := (Quotient.mk (MulAction.orbitRel H X) x).out
  have hrep (h : H) (x : X) : rep (h • x) = rep x := by
    exact congrArg Quotient.out (MulAction.orbitRel.Quotient.quotient_smul_eq (g := h) (a := x))
  have hex (x : X) : ∃ h : H, h • rep x = x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel H X) x)).symm
  let phase (x : X) := (hex x).choose
  have hphase (x : X) : phase x • rep x = x := (hex x).choose_spec
  have hph (h : H) (x : X) : phase (h • x) = h * phase x := by
    apply hfree (rep x).val (rep x).property
    change (phase (h • x) • rep x).val = ((h * phase x) • rep x).val
    rw [← hrep h x, hphase, hrep, mul_smul, hphase]
  have hback (x : X) : (phase x)⁻¹ • x = rep x := by
    calc
      _ = (phase x)⁻¹ • (phase x • rep x) := congrArg (fun y : X => (phase x)⁻¹ • y) (hphase x).symm
      _ = _ := inv_smul_smul _ _
  let A (h : H) := mapChains (act h)
  let N : Chains V →ₗ[ℤ] Chains V := ∑ h, A h
  let D : Chains V →ₗ[ℤ] Chains V := A g - LinearMap.id
  let R : Chains V →ₗ[ℤ] Chains V := extend fun L =>
    if h : P L then (if phase ⟨L, h⟩ = 1 then simplex L else 0) else 0
  have hR (x : X) : R (simplex x.val) = if phase x = 1 then simplex x.val else 0 := by
    obtain ⟨L, hL⟩ := x
    simp only [R, extend_simplex, dif_pos hL]
  have hA (h : H) (x : X) : A h (simplex x.val) = simplex (h • x).val := mapChains_simplex _ _
  have hRgood : R c ∈ supported P := by
    apply map_supported _ _ hc
    intro L hL
    rw [hR ⟨L, hL⟩]
    split
    · exact simplex_supported hL
    · exact Submodule.zero_mem _
  have hRN (x : X) : R (N (simplex x.val)) = simplex (rep x).val := by
    simp only [N, LinearMap.sum_apply, map_sum, hA, hR, hph]
    rw [Finset.sum_eq_single (phase x)⁻¹]
    · simp [hback]
    · intro h _ hn
      have hne : h * phase x ≠ 1 := by
        intro he
        exact hn (eq_inv_of_mul_eq_one_left he)
      simp [hne]
    · simp
  have hPow (h : H) : ∃ j : ℕ, g ^ j = h := (mem_powers_iff_mem_zpowers.mpr (hgen h))
  let ix (x : X) := (hPow (phase x)).choose
  have hix (x : X) : g ^ ix x = phase x := (hPow (phase x)).choose_spec
  let W (x : X) := ∑ j ∈ Finset.range (ix x), simplex (g ^ j • rep x).val
  let Y : Chains V →ₗ[ℤ] Chains V := extend fun L => if h : P L then W ⟨L, h⟩ else 0
  have hY (x : X) : Y (simplex x.val) = W x := by
    obtain ⟨L, hL⟩ := x
    simp only [Y, extend_simplex, dif_pos hL]
  have hYgood : Y c ∈ supported P := by
    apply map_supported _ _ hc
    intro L hL
    rw [hY ⟨L, hL⟩]
    exact Submodule.sum_mem _ (fun j _ => simplex_supported (g ^ j • rep ⟨L, hL⟩).property)
  have hDW (x : X) : D (W x) = simplex x.val - simplex (rep x).val := by
    simp only [W, map_sum, D, LinearMap.sub_apply, LinearMap.id_apply, hA, ← mul_smul, ← pow_succ']
    simpa only [hix, hphase, pow_zero, one_smul] using
      (Finset.sum_range_sub (fun j => simplex (g ^ j • rep x).val) (ix x))
  have hRidentity : ∑ h : H, A h (R (A h⁻¹ c)) = c := by
    let T : Chains V →ₗ[ℤ] Chains V := ∑ h : H, A h ∘ₗ R ∘ₗ A h⁻¹
    have hlin : T c = c := by
      refine eq_on_supported (f := T) (g := (LinearMap.id : Chains V →ₗ[ℤ] Chains V)) ?_ hc
      intro L hL
      let x : X := ⟨L, hL⟩
      simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
      change (∑ h : H, A h (R (A h⁻¹ (simplex x.val)))) = simplex x.val
      simp only [hA, hR, hph]
      rw [Finset.sum_eq_single (phase x)]
      · simp [hA]
      · intro h _ hn
        have hne : h⁻¹ * phase x ≠ 1 := by
          intro he
          apply hn
          have := congrArg (h * ·) he
          simpa [← mul_assoc, eq_comm] using this
        simp [hne]
      · simp
    simpa only [T, LinearMap.sum_apply, LinearMap.comp_apply] using hlin
  by_cases hn : n % 2 = 0
  · have hzero : N c = 0 := by simpa only [cyclicOp, hn, if_true] using hz
    have h := eq_on_supported (f := D ∘ₗ Y) (g := LinearMap.id - R ∘ₗ N)
      (fun L hL => by
        let x : X := ⟨L, hL⟩
        change D (Y (simplex x.val)) = simplex x.val - R (N (simplex x.val))
        rw [hY, hDW, hRN]) hc
    change D (Y c) = c - R (N c) at h
    rw [hzero, map_zero, sub_zero] at h
    exact ⟨Y c, hYgood, by simpa only [cyclicOp, show (n+1)%2 ≠ 0 by omega, if_false] using h⟩
  · have hzero : A g c = c := by simpa [cyclicOp, hn, sub_eq_zero] using hz
    have hmulA (a b : H) (u : Chains V) : A a (A b u) = A (a * b) u := by
      change (mapChains (act a) ∘ₗ mapChains (act b)) u = _
      rw [mapChains_comp, show act a ∘ act b = act (a*b) from funext (hmul a b)]
    have honeA : A 1 c = c := by
      apply eq_on_supported (f := A 1) (g := LinearMap.id) (P := fun _ => True) ?_
        ((Finsupp.mem_supported ℤ _).mpr fun _ _ => trivial)
      intro L _
      simp [A, show act 1 = id from funext hone]
    have hInv (h : H) : A h c = c := by
      obtain ⟨j, rfl⟩ := hPow h
      induction j with
      | zero => simpa using honeA
      | succ j ih => rw [pow_succ', ← hmulA, ih, hzero]
    have he : N (R c) = c := by simpa only [N, LinearMap.sum_apply, hInv] using hRidentity
    exact ⟨R c, hRgood, by simpa only [cyclicOp, show (n+1)%2 = 0 by omega, if_true] using he⟩

/-- If the top chain vanishes, descending through the cyclic resolution makes the
augmentation of the first chain divisible by the order of the cyclic group. -/
private theorem resolution_obstruction {H G : Type} [CommGroup H] [Fintype H] {k d : ℕ}
    (act : H → Configuration G k → Configuration G k)
    (g : H) (hcard : 2 ≤ Fintype.card H)
    (v : ℕ → Chains (Configuration G k))
    (hdeg : ∀ n ≤ d, v n ∈ supported (TargetDegree n))
    (hrec : ∀ n, n + 1 ≤ d → normalizedBoundary (v (n + 1)) = cyclicOp act g (n + 1) (v n))
    (hcomm : ∀ n c, normalizedBoundary (cyclicOp act g n c) = cyclicOp act g n (normalizedBoundary c))
    (hex : ∀ j n c, c ∈ supported (TargetDegree j) → cyclicOp act g n c = 0 →
      ∃ a ∈ supported (TargetDegree j), cyclicOp act g (n + 1) a = c)
    (haug : normalizedBoundary (v 0) = simplex []) (htop : v d = 0) : False := by
  have step : ∀ j ≤ d, (∃ y ∈ supported (TargetDegree j), ∃ z ∈ supported (TargetDegree (j + 1)),
      v j = cyclicOp act g (j + 2) y + normalizedBoundary z) → False := by
    intro j
    induction j with
    | zero =>
      rintro _ ⟨y, hy, z, hz, hv⟩
      have ha := congrArg (fun c => normalizedBoundary c ([] : List (Configuration G k))) hv
      simp only [map_add, haug, hcomm, targetBoundary_squared hz, add_zero] at ha
      rw [cyclicOp_period] at ha
      simp [cyclicOp, LinearMap.sum_apply, Finsupp.finsetSum_apply, mapChains_empty_coeff, simplex] at ha
      have hcard' : (2 : ℤ) ≤ (Fintype.card H : ℤ) := by exact_mod_cast hcard
      have hp : (Fintype.card H : ℤ) ∣ 1 := ⟨normalizedBoundary y [], ha⟩
      have he := Int.eq_one_of_dvd_one (show 0 ≤ (Fintype.card H : ℤ) by positivity) hp
      omega
    | succ j ih =>
      rintro hj ⟨y, hy, z, hz, hv⟩
      have he := congrArg normalizedBoundary hv
      simp only [map_add, hcomm, targetBoundary_squared hz, add_zero, hrec j hj] at he
      rw [cyclicOp_period act g (j + 1)] at he
      have hs : v j - normalizedBoundary y ∈ supported (TargetDegree j) :=
        Submodule.sub_mem _ (hdeg j (by omega)) (targetBoundary_degree hy)
      have hz' : cyclicOp act g (j + 1) (v j - normalizedBoundary y) = 0 := by
        rw [map_sub, he, sub_self]
      obtain ⟨a, ha, he⟩ := hex j (j + 1) _ hs hz'
      exact ih (by omega) ⟨a, ha, y, hy, by rw [he]; abel⟩
  exact step d le_rfl ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp [htop]⟩

private theorem shiftConfig_mul {G : Type} [Group G] {k : ℕ} (g h : G) (C : Configuration G k) :
    shiftConfig g (shiftConfig h C) = shiftConfig (g * h) C := by
  ext p
  obtain ⟨r, i⟩ := p
  obtain ⟨r, rfl⟩ := (Equiv.mulLeft (g * h)).surjective r
  change ((g * h) * r, i) ∈ _ ↔ ((g * h) * r, i) ∈ _
  rw [mem_shiftConfig, mul_assoc, mem_shiftConfig, mem_shiftConfig]

private theorem shiftConfig_one {G : Type} [Group G] {k : ℕ} (C : Configuration G k) :
    shiftConfig (1 : G) C = C := by
  ext ⟨g, i⟩
  simpa using mem_shiftConfig 1 g i C

private theorem shiftConfig_good {G : Type} [Group G] {k : ℕ} (g : G) {C : Configuration G k}
    (hC : ConfigGood C) : ConfigGood (shiftConfig g C) := by
  constructor
  · intro r
    obtain ⟨i, hi⟩ := hC.1 (g⁻¹ * r)
    exact ⟨i, by simpa using (mem_shiftConfig g (g⁻¹ * r) i C).mpr hi⟩
  · intro r s i hr hs
    obtain ⟨a, rfl⟩ := (Equiv.mulLeft g).surjective r
    obtain ⟨b, rfl⟩ := (Equiv.mulLeft g).surjective s
    exact congrArg (g * ·) (hC.2 _ _ _ ((mem_shiftConfig _ _ _ _).mp hr) ((mem_shiftConfig _ _ _ _).mp hs))

private theorem shiftConfig_mono {G : Type} [Group G] {k : ℕ} (g : G) :
    Monotone (shiftConfig (k := k) g) := fun _ _ h => Finset.map_subset_map.mpr h

private theorem shiftConfig_free {G : Type} [Group G] {k : ℕ} {C : Configuration G k}
    (hC : ConfigGood C) : Function.Injective (fun g : G => shiftConfig g C) := by
  intro g h he
  obtain ⟨i, hi⟩ := hC.1 1
  have hg := (mem_shiftConfig g 1 i C).mpr hi
  change shiftConfig g C = shiftConfig h C at he
  rw [he, mul_one] at hg
  have hh : (h * (h⁻¹ * g), i) ∈ shiftConfig h C := by simpa using hg
  have hh' := hC.2 _ _ _ ((mem_shiftConfig _ _ _ _).mp hh) hi
  exact ((inv_mul_eq_iff_eq_mul).mp hh').trans (mul_one h)

private theorem shiftConfig_targetDegree {G : Type} [Group G] {k n : ℕ}
    (g : G) (L : List (Configuration G k)) (hL : TargetDegree n L) :
    TargetDegree n (L.map (shiftConfig g)) := by
  refine ⟨by simpa using hL.1, ⟨List.pairwise_map.mpr (hL.2.1.1.imp (fun h => shiftConfig_mono g h)), ?_⟩,
    hL.2.2.map (shiftConfig_injective g)⟩
  intro C hC
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  exact shiftConfig_good g (hL.2.1.2 D hD)

end Obstruction

private theorem cover_lower {G : Type} [Group G] [Fintype G] {d k : ℕ}
    (hG : 2 ≤ Fintype.card G) (hc : HasCover G d k) : Fintype.card G + d ≤ k := by
  classical
  by_contra! hsmall
  obtain ⟨U, ho, hcover, hsep⟩ := hc
  obtain ⟨δ, hδ, f, hf⟩ := cover_uniform_choice ho hcover
  let q : ℝ := 1 - ((d + 1 : ℕ) : ℝ)⁻¹
  have hpos : 0 < ((d + 1 : ℕ) : ℝ) := by positivity
  have hq0 : 0 ≤ q := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos d))
  have hq1 : q < 1 := sub_lt_self _ (inv_pos.mpr hpos)
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hδ hq1
  have hlabels (S : List (Ambient G d)) (hS : Fine (q ^ i) S) (T : List (Ambient G d))
      (hT : T ≠ []) (hST : T.Sublist S) : ConfigGood (configuration f T) :=
    conf_good_of_fine hsep hδ f hf (pow_nonneg hq0 _) hi hS hT hST
  haveI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hG
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  let H := Subgroup.zpowers a
  letI : Fintype H := Fintype.ofFinite H
  letI : CommGroup H := IsCyclic.commGroup
  obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := H)
  have hcard : 2 ≤ Fintype.card H := by
    apply Fintype.one_lt_card_iff_nontrivial.mpr
    exact ⟨⟨⟨a, Subgroup.mem_zpowers a⟩, 1, fun h => ha (congrArg Subtype.val h)⟩⟩
  let ι (a : H) : G := a.val
  let sAct (a : H) := shiftVertex (d := d) (ι a)
  let tAct (a : H) := shiftConfig (k := k) (ι a)
  let vtx (v : Fin (d + 1) × G) := (joinVertex v).val
  let S (n : ℕ) := sourceChain sAct g (joinApex d) n
  let F (n : ℕ) : Chains (Fin (d + 1) × G) →ₗ[ℤ] Chains (Configuration G k) :=
    colorChains f (n + 1) ∘ₗ iterSubdivision (n + 1) i ∘ₗ mapChains vtx
  let V (n : ℕ) := F n (S n)
  have hS (n : ℕ) (hn : n ≤ d) : mapChains vtx (S n) ∈ supported (fun L => L.length = n + 1 ∧ Fine 1 L) :=
    joinSource_fine ι g n hn
  have hD (n : ℕ) (hn : n ≤ d) :
      iterSubdivision (n + 1) i (mapChains vtx (S n)) ∈ supported (fun L => L.length = n + 1 ∧ Fine (q ^ i) L) :=
    iterSubdivision_fine (by omega) i (hS n hn)
  have hdeg n (hn : n ≤ d) : V n ∈ supported (TargetDegree n) :=
    colorChains_supported f (n + 1) (q ^ i) hlabels (hD n hn)
  have hmap (h : H) (c : Chains (Fin (d + 1) × G)) :
      mapChains vtx (mapChains (sAct h) c) = mapChains (actAmbient (ι h)) (mapChains vtx c) := by
    change ((mapChains vtx) ∘ₗ (mapChains (sAct h))) c = ((mapChains (actAmbient (ι h))) ∘ₗ mapChains vtx) c
    rw [mapChains_comp, mapChains_comp]
    congr 2
    exact funext (joinVertex_equivariant (ι h))
  have hnat (n : ℕ) (h : H) (c : Chains (Fin (d + 1) × G)) :
      F n (mapChains (sAct h) c) = mapChains (tAct h) (F n c) := by
    simp only [F, LinearMap.comp_apply]
    rw [hmap, iterSubdivision_natural, colorChains_natural]
  have hrec (n : ℕ) (hn : n + 1 ≤ d) :
      normalizedBoundary (V (n + 1)) = cyclicOp tAct g (n + 1) (V n) := by
    have hb : boundary (S (n + 1)) = cyclicOp sAct g (n + 1) (S n) :=
      sourceChain_boundary sAct (fun x y v => by simp [sAct, shiftVertex, ι, mul_assoc]) g (joinApex d) n
    simp only [V, F, LinearMap.comp_apply]
    rw [colorChains_boundary f (n + 1) (q ^ i) hlabels (hD (n + 1) hn),
      iterSubdivision_boundary (by omega) i (hS (n + 1) hn), ← mapChains_boundary, hb]
    exact cyclicOp_natural sAct tAct g (n + 1) (F n) (hnat n) (S n)
  have hcomm n (c : Chains (Configuration G k)) :
      normalizedBoundary (cyclicOp tAct g n c) = cyclicOp tAct g n (normalizedBoundary c) := by
    apply cyclicOp_natural
    intro h v
    change normalized (boundary (mapChains (tAct h) v)) = mapChains (tAct h) (normalized (boundary v))
    rw [← mapChains_boundary]
    exact normalized_natural _ (shiftConfig_injective (ι h)) _
  have hex (j n : ℕ) (c : Chains (Configuration G k)) (hc : c ∈ supported (TargetDegree j))
      (hz : cyclicOp tAct g n c = 0) :
      ∃ b ∈ supported (TargetDegree j), cyclicOp tAct g (n + 1) b = c := by
    apply cyclic_exact tAct (fun C => shiftConfig_one C)
      (fun h b C => shiftConfig_mul (ι h) (ι b) C) g hgen (TargetDegree j)
      (fun h L hL => shiftConfig_targetDegree (ι h) L hL) _ n c hc hz
    intro L hL h h' he
    cases L with
    | nil => have := hL.1; simp at this
    | cons C L =>
      have hC := hL.2.1.2 C (by simp)
      apply Subtype.ext
      apply shiftConfig_free hC
      exact (List.cons.inj (show shiftConfig (ι h) C :: L.map (tAct h) =
        shiftConfig (ι h') C :: L.map (tAct h') from he)).1
  have hsingleton (x : Ambient G d) : conedMap barycenter 1 (simplex [x]) = simplex [x] := by
    rw [conedMap_succ, boundary_cons, boundary_empty, map_zero, sub_zero, conedMap_zero, cone_simplex]
    simp [barycenter]
  have hiter (r : ℕ) (x : Ambient G d) : iterSubdivision 1 r (simplex [x]) = simplex [x] := by
    induction r with
    | zero => rfl
    | succ r ih => simp [iterSubdivision, ih, hsingleton]
  have haug : normalizedBoundary (V 0) = simplex [] := by
    simp only [V, F, S, sourceChain, LinearMap.comp_apply, mapChains_simplex, List.map_cons, List.map_nil, hiter]
    simp [colorChains, normalizedBoundary, conedMap_succ, boundary_cons, normalized_simplex]
  have htop : V d = 0 := by
    ext L
    by_contra hL
    have hm : L ∈ (V d).support := Finsupp.mem_support_iff.mpr (by simpa using hL)
    have h' : TargetDegree d L := (Finsupp.mem_supported ℤ _).mp (hdeg d le_rfl) hm
    have hl := config_chain_length L h'.2.2 h'.2.1.1 h'.2.1.2
    have hlen := h'.1
    omega
  exact resolution_obstruction tAct g hcard V hdeg hrec hcomm hex haug htop

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_06453.main := by
  intro G _ _ hG d
  exact ⟨OMA.cover_upper G d, fun _ hk => OMA.cover_lower hG hk⟩
