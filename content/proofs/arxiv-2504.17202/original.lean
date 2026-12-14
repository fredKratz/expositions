import OMAStatements.S_arxiv_2504_17202

/-! The counterexample uses a bipartite step kernel with independent sign and binary-vector
labels. The grouped signed count of K₂,₄ has a larger signal-to-noise ratio than the listed tests.
-/

section

open Finset BigOperators

namespace GraphonCharacter

abbrev Bit := ZMod 2

def character (x : Bit) : ℚ := if x = 0 then 1 else -1

theorem character_add (x y : Bit) : character (x + y) = character x * character y := by
  have h : (1 : Bit) + 1 = 0 := rfl
  fin_cases x <;> fin_cases y
  · change character ((0 : Bit) + 0) = character 0 * character 0
    simp [character]
  · change character ((0 : Bit) + 1) = character 0 * character 1
    simp [character]
  · change character ((1 : Bit) + 0) = character 1 * character 0
    simp [character]
  · change character ((1 : Bit) + 1) = character 1 * character 1
    simp [character, h]

theorem character_sum {ι : Type*} (s : Finset ι) (f : ι → Bit) :
    character (∑ i ∈ s, f i) = ∏ i ∈ s, character (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character]
  | insert i s hi ih => simp [hi, character_add, ih]

theorem character_dot_orthogonality {I : Type*} [Fintype I] [DecidableEq I] (u : I → Bit) :
    (∑ v : I → Bit, character (∑ i, u i * v i)) =
      if u = 0 then (Fintype.card (I → Bit) : ℚ) else 0 := by
  classical
  by_cases h : u = 0
  · simp [h, character]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! h'
      exact h (funext h')
    have h1 : u i = 1 := by
      generalize hUi : u i = c at hi ⊢
      fin_cases c
      · exact (hi rfl).elim
      · rfl
    let e : I → Bit := Pi.single i 1
    let equiv : (I → Bit) ≃ (I → Bit) := Equiv.addRight e
    have hd : (∑ j, u j * e j) = 1 := by
      unfold e
      rw [Finset.sum_eq_single i]
      · simp [h1]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    have hf (v : I → Bit) :
        character (∑ j, u j * equiv v j) = - character (∑ j, u j * v j) := by
      change character (∑ j, u j * (v j + e j)) = _
      simp only [mul_add, Finset.sum_add_distrib, hd, character_add]
      norm_num [character]
    have hs := Fintype.sum_equiv equiv
      (fun v => character (∑ j, u j * equiv v j))
      (fun v => character (∑ j, u j * v j)) (fun _ => rfl)
    simp_rw [hf, Finset.sum_neg_distrib] at hs
    linarith

noncomputable def correlation {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → J → Bit) : ℚ :=
  (∑ x : I → Bit, ∑ y : J → Bit, character (∑ j, (∑ i, A i j * x i) * y j)) /
    (Fintype.card (I → Bit) * Fintype.card (J → Bit) : ℚ)

theorem correlation_constraint {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → J → Bit) :
    correlation A =
      ((Finset.univ.filter (fun x : I → Bit => ∀ j, (∑ i, A i j * x i) = 0)).card : ℚ) /
        Fintype.card (I → Bit) := by
  classical
  unfold correlation
  simp_rw [character_dot_orthogonality, funext_iff (g := (0 : J → Bit))]
  have hc : (Fintype.card (J → Bit) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp
  congr 1

end GraphonCharacter

end

section

open Finset BigOperators OMA.S_arxiv_2504_17202 GraphonCharacter

namespace GraphonCharacter

abbrev Label (d : ℕ) := Bool × Bit × (Fin d → Bit)

noncomputable def kernel {d : ℕ} (a : ℝ) (x y : Label d) : ℝ :=
  if x.1 = y.1 then 0 else
    a * (character (x.2.1 + y.2.1 + ∑ j, x.2.2 j * y.2.2 j) : ℚ)

theorem kernel_symm {d : ℕ} (a : ℝ) (x y : Label d) :
    kernel a x y = kernel a y x := by
  unfold kernel
  simp_rw [mul_comm (x.2.2 _)]
  rw [add_comm x.2.1]
  by_cases h : x.1 = y.1
  · simp [h]
  · simp [h, Ne.symm h]

theorem kernel_bound {d : ℕ} {a : ℝ} (ha : |a| ≤ 1) (x y : Label d) :
    |kernel a x y| ≤ 1 := by
  unfold kernel
  split
  · norm_num
  · rw [abs_mul]
    unfold character
    split <;> simpa using ha

noncomputable def uniformMoment {d : ℕ} (a : ℝ) (n : ℕ) (E : Edges n) : ℝ :=
  (∑ x : Fin n → Label d, ∏ e ∈ E, kernel a (x e.1.1) (x e.1.2)) /
    (Fintype.card (Label d) : ℝ)^n

theorem uniformMoment_is_graphon (dim : ℕ → ℕ) (amp : ℕ → ℝ)
    (hamp : ∀ n, |amp n| ≤ 1) :
    FromGraphons (fun n => uniformMoment (d := dim n) (amp n) n) := by
  intro n
  right
  let m := Fintype.card (Label (dim n))
  let e : Label (dim n) ≃ Fin m := Fintype.equivFin _
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Label (dim n)))
  refine ⟨m, fun _ => (m : ℝ)⁻¹, fun i j => kernel (amp n) (e.symm i) (e.symm j),
    fun _ => inv_nonneg.mpr hm.le, ?_, ?_, ?_, ?_⟩
  · simp [hm.ne']
  · intro i j
    exact kernel_symm _ _ _
  · intro i j
    exact kernel_bound (hamp n) _ _
  · intro E
    unfold uniformMoment stepMoment
    have hsum : (∑ x : Fin n → Label (dim n),
      ∏ f ∈ E, kernel (amp n) (x f.1.1) (x f.1.2)) =
        ∑ x : Fin n → Fin m,
          ∏ f ∈ E, kernel (amp n) (e.symm (x f.1.1)) (e.symm (x f.1.2)) := by
      apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ => e))
      intro x
      simp
    dsimp only
    rw [hsum]
    simp only [Finset.prod_const, card_univ, Fintype.card_fin, ← Finset.mul_sum]
    rw [div_eq_inv_mul, ← inv_pow]

def flipLabel (d : ℕ) : Label d ≃ Label d :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl _))

theorem kernel_flip_left {d : ℕ} (a : ℝ) (x y : Label d) :
    kernel a (flipLabel d x) y = -kernel a x y := by
  have hchar (z : Bit) : character (z + 1) = -character z := by
    rw [character_add]
    norm_num [character]
  unfold kernel
  change (if x.1 = y.1 then 0 else
    a * (character (x.2.1 + 1 + y.2.1 + ∑ j, x.2.2 j * y.2.2 j) : ℚ)) = _
  split
  · simp_all
  · have h :
        (x.2.1 + 1 + y.2.1 + ∑ j, x.2.2 j * y.2.2 j) =
          (x.2.1 + y.2.1 + ∑ j, x.2.2 j * y.2.2 j) + 1 := by
      ac_rfl
    simp [h, hchar]

theorem kernel_flip_right {d : ℕ} (a : ℝ) (x y : Label d) :
    kernel a x (flipLabel d y) = -kernel a x y := by
  rw [kernel_symm a x, kernel_flip_left, kernel_symm a y]

theorem uniformMoment_odd_vertex {d n : ℕ} (a : ℝ) (E : Edges n) (i : Fin n)
    (hodd : Odd (E.filter (fun e => i = e.1.1 ∨ i = e.1.2)).card) :
    uniformMoment (d := d) a n E = 0 := by
  classical
  let equiv : (Fin n → Label d) ≃ (Fin n → Label d) :=
    Equiv.piCongrRight (fun j => if j = i then flipLabel d else Equiv.refl _)
  have heq (x : Fin n → Label d) (e : Edge n) :
      kernel a (equiv x e.1.1) (equiv x e.1.2) =
        (if i = e.1.1 ∨ i = e.1.2 then -1 else 1) *
          kernel a (x e.1.1) (x e.1.2) := by
    have hne := e.2.ne
    change kernel a ((if e.1.1 = i then flipLabel d else Equiv.refl _) (x e.1.1))
      ((if e.1.2 = i then flipLabel d else Equiv.refl _) (x e.1.2)) = _
    by_cases h₁ : e.1.1 = i
    · have h₂ : e.1.2 ≠ i := fun h => hne (h₁.trans h.symm)
      simp [h₁, h₂, kernel_flip_left]
    · by_cases h₂ : e.1.2 = i
      · simp [h₁, h₂, kernel_flip_right]
      · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]
  have hsign : (∏ e ∈ E, (if i = e.1.1 ∨ i = e.1.2 then -1 else 1 : ℝ)) = -1 := by
    rw [← Finset.prod_filter]
    simp [hodd.neg_one_pow]
  have hfun (x : Fin n → Label d) :
      (∏ e ∈ E, kernel a (equiv x e.1.1) (equiv x e.1.2)) =
        -(∏ e ∈ E, kernel a (x e.1.1) (x e.1.2)) := by
    simp only [heq, Finset.prod_mul_distrib, hsign, neg_one_mul]
  have hsum := Fintype.sum_equiv equiv
    (fun x => ∏ e ∈ E, kernel a (equiv x e.1.1) (equiv x e.1.2))
    (fun x => ∏ e ∈ E, kernel a (x e.1.1) (x e.1.2)) (fun _ => rfl)
  simp_rw [hfun, Finset.sum_neg_distrib] at hsum
  have hz : (∑ x : Fin n → Label d, ∏ e ∈ E, kernel a (x e.1.1) (x e.1.2)) = 0 := by
    linarith
  simp [uniformMoment, hz]

theorem uniformMoment_without_coloring {d n : ℕ} (a : ℝ) (E : Edges n)
    (h : ¬ ∃ side : Fin n → Bool, ∀ e ∈ E, side e.1.1 ≠ side e.1.2) :
    uniformMoment (d := d) a n E = 0 := by
  unfold uniformMoment
  have hz : ∀ x : Fin n → Label d, (∏ e ∈ E, kernel a (x e.1.1) (x e.1.2)) = 0 := by
    intro x
    have hn : ¬ ∀ e ∈ E, (x e.1.1).1 ≠ (x e.1.2).1 := fun h' => h ⟨fun i => (x i).1, h'⟩
    push Not at hn
    obtain ⟨e, he, heq⟩ := hn
    exact Finset.prod_eq_zero he (by simp [kernel, heq])
  simp [hz]

end GraphonCharacter

end

section

open Finset Filter OMA.S_arxiv_2504_17202
open scoped symmDiff

namespace GraphonCharacter

theorem signedCount_zero_or_one {v n : ℕ} (H : Edges v) (E : Edges n) :
    signedCount H n E = 0 ∨ signedCount H n E = 1 := by
  unfold signedCount
  split <;> simp

theorem signedCount_empty {v : ℕ} {H : Edges v} (hH : H.Nonempty) (n : ℕ) :
    signedCount H n ∅ = 0 := by
  unfold signedCount
  split
  · rename_i h
    obtain ⟨f, hf⟩ := h
    exact ((hH.image _).ne_empty hf).elim
  · rfl

theorem null_mean_signedCount {v : ℕ} {H : Edges v} (hH : H.Nonempty) (n : ℕ) :
    mean nullMoments (signedCount H) n = 0 := by
  classical
  unfold mean nullMoments
  apply sum_eq_zero
  intro E _
  by_cases he : E = ∅
  · simp [he, signedCount_empty hH]
  · simp [he]

theorem null_variance_signedCount {v : ℕ} {H : Edges v} (hH : H.Nonempty) (n : ℕ) :
    variance nullMoments (signedCount H) n = ∑ E, signedCount H n E := by
  classical
  unfold variance
  rw [null_mean_signedCount hH]
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, nullMoments]
  apply sum_congr rfl
  intro E _
  rw [sum_eq_single E]
  · have h := signedCount_zero_or_one H E
    rcases h with hh | hh <;> simp [hh]
  · intro F _ hf
    have hn : E ∆ F ≠ ∅ := by
      intro h
      have hs : E ⊆ F ∧ F ⊆ E := by
        simpa [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset, union_eq_empty] using h
      exact hf (Subset.antisymm hs.2 hs.1)
    simp [hn]
  · simp

theorem test_from_moment_bounds (P : Moments) (f : Statistic) (s : ℕ → ℝ)
    (hs : Tendsto s atTop atTop)
    {c B : ℝ} (hc : 0 < c) (_hB : 0 < B)
    (hpos : ∀ᶠ n in atTop, 1 ≤ s n)
    (hmean : ∀ᶠ n in atTop,
      c * (s n)^27 ≤ mean P f n - mean nullMoments f n)
    (hvar : ∀ᶠ n in atTop,
      max (variance P f n) (variance nullMoments f n) ≤ B * (s n)^53) :
    Distinguishes P f := by
  intro C hC
  have hg : ∀ᶠ n in atTop, C * B / c^2 + 1 ≤ s n :=
    (tendsto_atTop.1 hs) _
  filter_upwards [hpos, hmean, hvar, hg] with n hp hm hv hg'
  have hsn : 0 < s n := by linarith
  have hlam : 0 < c * (s n)^27 := mul_pos hc (pow_pos hsn _)
  refine ⟨hlam.trans_le hm, ?_⟩
  have hcb : C * B < c^2 * s n := by
    have hdiv : C * B / c^2 < s n := by linarith
    exact (div_lt_iff₀ (sq_pos_of_pos hc)).1 hdiv |>.trans_eq (mul_comm _ _)
  calc
    C * max (variance P f n) (variance nullMoments f n)
        ≤ C * (B * (s n)^53) := mul_le_mul_of_nonneg_left hv hC.le
    _ = (C * B) * (s n)^53 := by ring
    _ < (c^2 * s n) * (s n)^53 := mul_lt_mul_of_pos_right hcb (pow_pos hsn _)
    _ = (c * (s n)^27)^2 := by ring
    _ ≤ (mean P f n - mean nullMoments f n)^2 := by gcongr

theorem fails_from_cycle_bounds (P : Moments) (f : Statistic) (s : ℕ → ℝ)
    (hs : Tendsto s atTop atTop)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B)
    (hpos : ∀ᶠ n in atTop, 1 ≤ s n)
    (hmean : ∀ᶠ n in atTop, mean P f n - mean nullMoments f n ≤ B * (s n)^15)
    (hvar : ∀ᶠ n in atTop, b * (s n)^32 ≤ variance nullMoments f n) :
    ¬ Distinguishes P f := by
  intro h
  have he := h 1 zero_lt_one
  have hbig : ∀ᶠ n in atTop, B^2 / b + 1 ≤ s n := (tendsto_atTop.1 hs) _
  have hFalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hpos, hmean, hvar, he, hbig] with n hp hm hv hD hb'
    have hsn : 0 < s n := by linarith
    have hcoef : B^2 < b * (s n)^2 := by
      have hlt : B^2 / b < s n := by linarith
      have hlt' := (div_lt_iff₀ hb).1 hlt
      have hsq : s n ≤ (s n)^2 := by nlinarith [mul_nonneg hsn.le (sub_nonneg.mpr hp)]
      calc
        B^2 < s n * b := hlt'
        _ = b * s n := mul_comm _ _
        _ ≤ b * (s n)^2 := mul_le_mul_of_nonneg_left hsq hb.le
    have hgap : (mean P f n - mean nullMoments f n)^2 ≤ B^2 * (s n)^30 := by
      rw [show B^2 * (s n)^30 = (B * (s n)^15)^2 by ring]
      gcongr
      exact hD.1.le
    have hlower : B^2 * (s n)^30 < b * (s n)^32 := by
      calc
        _ < (b * (s n)^2) * (s n)^30 := mul_lt_mul_of_pos_right hcoef (pow_pos hsn _)
        _ = _ := by ring
    have hgreater : b * (s n)^32 < (mean P f n - mean nullMoments f n)^2 := by
      have hmax := hv.trans (le_max_right (variance P f n) (variance nullMoments f n))
      exact hmax.trans_lt (by simpa using hD.2)
    exact (lt_asymm hgreater (hgap.trans_lt hlower))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hFalse
  exact hN N le_rfl

end GraphonCharacter

end

section

open Finset Filter OMA.S_arxiv_2504_17202

namespace GraphonCharacter

theorem edge_incident_iff {n : ℕ} {i j : Fin n} (h : i ≠ j) (x : Fin n) :
    (x = (edgeOf i j h).1.1 ∨ x = (edgeOf i j h).1.2) ↔ x = i ∨ x = j := by
  rcases lt_or_gt_of_ne h with h₁ | h₂
  · simp [edgeOf, min_eq_left h₁.le, max_eq_right h₁.le]
  · simp [edgeOf, min_eq_right h₂.le, max_eq_left h₂.le, or_comm]

theorem colors_edge_iff {n : ℕ} {i j : Fin n} (h : i ≠ j) (side : Fin n → Bool) :
    side (edgeOf i j h).1.1 ≠ side (edgeOf i j h).1.2 ↔ side i ≠ side j := by
  rcases lt_or_gt_of_ne h with h₁ | h₂
  · simp [edgeOf, min_eq_left h₁.le, max_eq_right h₁.le]
  · simp only [edgeOf, min_eq_right h₂.le, max_eq_left h₂.le]
    exact ne_comm

theorem star_has_leaf {t n : ℕ} (ht : 0 < t) (f : Fin (t+1) ↪ Fin n) :
    ∃ i : Fin n,
      Odd ((imageEdges f (star t)).filter (fun e => i = e.1.1 ∨ i = e.1.2)).card := by
  classical
  let v : Fin (t+1) := ⟨1, by omega⟩
  let z : Fin (t+1) := 0
  have hzv : z < v := by change 0 < 1; decide
  let e : Edge (t+1) := ⟨(z,v), hzv⟩
  let g : Edge n := edgeOf (f z) (f v) (f.injective.ne hzv.ne)
  refine ⟨f v, ?_⟩
  have hEq : (imageEdges f (star t)).filter (fun e => f v = e.1.1 ∨ f v = e.1.2) = {g} := by
    ext E
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hE, hi⟩
      obtain ⟨F,hF,rfl⟩ := mem_image.mp hE
      have hv := (edge_incident_iff (f.injective.ne F.2.ne) (f v)).1 hi
      have hFz : F.1.1 = z := by
        apply Fin.ext
        exact (mem_filter.mp hF).2
      have hvNe : v ≠ z := hzv.ne'
      have hFv : F.1.2 = v := by
        rcases hv with hin | hin
        · exact (hvNe ((f.injective hin).trans hFz)).elim
        · exact (f.injective hin).symm
      simp [g, hFz, hFv]
    · rintro rfl
      constructor
      · apply mem_image.mpr
        exact ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      · exact (edge_incident_iff (f.injective.ne hzv.ne) (f v)).2 (Or.inr rfl)
  simp [hEq]

theorem triangle_not_colorable {n : ℕ} (f : Fin 3 ↪ Fin n) :
    ¬ ∃ side : Fin n → Bool, ∀ e ∈ imageEdges f triangle, side e.1.1 ≠ side e.1.2 := by
  rintro ⟨side, hs⟩
  have hh (i j : Fin 3) (hij : i < j) : side (f i) ≠ side (f j) := by
    let e : Edge 3 := ⟨(i,j), hij⟩
    have he : edgeOf (f i) (f j) (f.injective.ne hij.ne) ∈ imageEdges f triangle :=
      mem_image.mpr ⟨e, mem_univ _, rfl⟩
    exact (colors_edge_iff (f.injective.ne hij.ne) side).1 (hs _ he)
  have h01 := hh 0 1 (by decide)
  have h02 := hh 0 2 (by decide)
  have h12 := hh 1 2 (by decide)
  cases h₀ : side (f 0) <;> cases h₁ : side (f 1) <;> cases h₂ : side (f 2) <;> simp_all

theorem mean_zero_on_stars {t : ℕ} (ht : 0 < t) (dim : ℕ → ℕ) (amp : ℕ → ℝ) (n : ℕ) :
    mean (fun j => uniformMoment (d := dim j) (amp j) j) (signedCount (star t)) n = 0 := by
  classical
  unfold mean signedCount
  apply sum_eq_zero
  intro E _
  split
  · rename_i h
    obtain ⟨f,rfl⟩ := h
    obtain ⟨i,hi⟩ := star_has_leaf ht f
    simp [uniformMoment_odd_vertex _ _ i hi]
  · simp

theorem mean_zero_on_triangles (dim : ℕ → ℕ) (amp : ℕ → ℝ) (n : ℕ) :
    mean (fun j => uniformMoment (d := dim j) (amp j) j) (signedCount triangle) n = 0 := by
  classical
  unfold mean signedCount
  apply sum_eq_zero
  intro E _
  split
  · rename_i h
    obtain ⟨f,rfl⟩ := h
    simp [uniformMoment_without_coloring _ _ (triangle_not_colorable f)]
  · simp

theorem fails_of_zero_mean (P : Moments) {v : ℕ} {H : Edges v}
    (hH : H.Nonempty) (hz : ∀ n, mean P (signedCount H) n = 0) :
    ¬ Distinguishes P (signedCount H) := by
  intro h
  have he := h 1 zero_lt_one
  rcases eventually_atTop.1 he with ⟨N, hN⟩
  have hne := (hN N le_rfl).1
  simp [hz, null_mean_signedCount hH] at hne

theorem stars_fail {t : ℕ} (ht : 0 < t) (dim : ℕ → ℕ) (amp : ℕ → ℝ) :
    ¬ Distinguishes (fun n => uniformMoment (d := dim n) (amp n) n) (signedCount (star t)) := by
  have hStar : (OMA.S_arxiv_2504_17202.star t).Nonempty := by
    let z : Fin (t+1) := 0
    let v : Fin (t+1) := ⟨1, by omega⟩
    refine ⟨⟨(z,v), by change 0 < 1; decide⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  exact fails_of_zero_mean _ hStar (mean_zero_on_stars ht dim amp)

theorem triangles_fail (dim : ℕ → ℕ) (amp : ℕ → ℝ) :
    ¬ Distinguishes (fun n => uniformMoment (d := dim n) (amp n) n) (signedCount triangle) := by
  have hTriangle : triangle.Nonempty := ⟨⟨(0,1), by decide⟩, mem_univ _⟩
  exact fails_of_zero_mean _ hTriangle (mean_zero_on_triangles dim amp)

end GraphonCharacter

end

section

open Finset BigOperators OMA.S_arxiv_2504_17202
namespace GraphonCharacter

noncomputable def avg {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / (Fintype.card I : ℝ)

theorem avg_equiv {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (f : J → ℝ) : avg (fun i => f (e i)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ (fun _ => rfl)]

theorem avg_congr {I : Type*} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i = g i) :
    avg f = avg g := by rw [funext h]

theorem avg_const {I : Type*} [Fintype I] [Nonempty I] (r : ℝ) :
    avg (fun _ : I => r) = r := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, hc]

theorem avg_mul_left {I : Type*} [Fintype I] (r : ℝ) (f : I → ℝ) :
    avg (fun i => r * f i) = r * avg f := by
  rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_prod_type {I J : Type*} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    avg f = avg (fun i => avg (fun j => f (i, j))) := by
  unfold avg
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    div_mul_eq_div_div_swap, Finset.sum_div]

theorem avg_pi_prod {I : Type*} [Fintype I] [DecidableEq I] {J : I → Type*} [∀ i, Fintype (J i)]
    (f : ∀ i, J i → ℝ) :
    avg (fun x : ∀ i, J i => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  classical
  simp only [avg, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Fintype.prod_sum]

theorem avg_mono {I : Type*} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

def prodSplit (I A B : Type*) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv f := rfl
  right_inv p := by cases p; rfl

noncomputable def phase {n : ℕ} (E : Edges n) (v : Fin n → Bit) : ℝ :=
  character (∑ e ∈ E, v e.1.1 * v e.1.2)

noncomputable def sideSign {n : ℕ} (E : Edges n) (b : Fin n → Bool) (s : Fin n → Bit) : ℝ :=
  if ∀ e ∈ E, b e.1.1 ≠ b e.1.2 then
    (character (∑ e ∈ E, (s e.1.1 + s e.1.2)) : ℚ) else 0

noncomputable def signFactor {n : ℕ} (E : Edges n) : ℝ :=
  avg (fun b : Fin n → Bool => avg (sideSign E b))

noncomputable def phaseFactor {n : ℕ} (E : Edges n) : ℝ := avg (phase E)

theorem kernel_prod_coordinates {n d : ℕ} (a : ℝ) (E : Edges n)
    (b : Fin n → Bool) (s : Fin n → Bit) (v : Fin d → Fin n → Bit) :
    (∏ e ∈ E, kernel (d := d) a (b e.1.1, s e.1.1, fun j => v j e.1.1)
      (b e.1.2, s e.1.2, fun j => v j e.1.2)) =
        a ^ E.card * (sideSign E b s * ∏ j, phase E (v j)) := by
  classical
  by_cases h : ∀ e ∈ E, b e.1.1 ≠ b e.1.2
  · simp only [sideSign, if_pos h]
    have hk (e : Edge n) (he : e ∈ E) :
        kernel (d := d) a (b e.1.1, s e.1.1, fun j => v j e.1.1)
            (b e.1.2, s e.1.2, fun j => v j e.1.2) =
          a * ((character (s e.1.1 + s e.1.2) : ℚ) *
            ∏ j : Fin d, (character (v j e.1.1 * v j e.1.2) : ℚ) : ℝ) := by
      simp only [kernel, if_neg (h e he), character_add, character_sum, Rat.cast_mul,
        Rat.cast_prod]
    rw [Finset.prod_congr rfl hk]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib]
    congr 2
    · rw [character_sum, Rat.cast_prod]
    · unfold phase
      simp only [character_sum, Rat.cast_prod]
      rw [Finset.prod_comm]
  · simp only [sideSign, if_neg h, zero_mul, mul_zero]
    push Not at h
    obtain ⟨e, he, heq⟩ := h
    exact Finset.prod_eq_zero he (by simp [kernel, heq])

theorem uniformMoment_factor {n d : ℕ} (a : ℝ) (E : Edges n) :
    uniformMoment (d := d) a n E = a ^ E.card * (signFactor E * phaseFactor E ^ d) := by
  classical
  let split := (prodSplit (Fin n) Bool (Bit × (Fin d → Bit))).trans
    (Equiv.prodCongr (Equiv.refl _) ((prodSplit (Fin n) Bit (Fin d → Bit)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.piComm (fun (_ : Fin n) (_ : Fin d) => Bit)))))
  have huv : uniformMoment (d := d) a n E =
      avg (fun x : Fin n → Label d => ∏ e ∈ E, kernel a (x e.1.1) (x e.1.2)) := by
    simp [uniformMoment, avg, Fintype.card_fun, Nat.cast_pow]
  rw [huv, ← avg_equiv split.symm]
  change avg (fun x : (Fin n → Bool) × ((Fin n → Bit) × (Fin d → Fin n → Bit)) =>
    ∏ e ∈ E, kernel a (x.1 e.1.1, x.2.1 e.1.1, fun j => x.2.2 j e.1.1)
      (x.1 e.1.2, x.2.1 e.1.2, fun j => x.2.2 j e.1.2)) = _
  simp only [kernel_prod_coordinates]
  rw [avg_mul_left, avg_prod_type]
  simp_rw [avg_prod_type (I := Fin n → Bit), avg_mul_left, avg_pi_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  change avg (fun b : Fin n → Bool =>
      avg (fun s : Fin n → Bit => sideSign E b s * phaseFactor E ^ d)) = _
  unfold signFactor
  have hmul {I : Type} [Fintype I] (r : ℝ) (f : I → ℝ) :
      avg (fun i => f i * r) = avg f * r := by
    simp only [mul_comm (f _), avg_mul_left]
    exact mul_comm _ _
  simp only [hmul]

end GraphonCharacter

end

section

open Finset BigOperators OMA.S_arxiv_2504_17202
open scoped symmDiff
namespace GraphonCharacter

theorem avg_restrict {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [Nonempty A]
    (e : I ↪ J) (f : (I → A) → ℝ) :
    avg (fun x : J → A => f (fun i => x (e i))) = avg f := by
  classical
  let E : I ≃ Set.range e := Equiv.ofInjective e e.injective
  let S := Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range e) (fun _ => A)
  rw [← avg_equiv S.symm, avg_prod_type]
  change avg (fun x : Set.range e → A =>
    avg (fun y : {j // j ∉ Set.range e} → A =>
      f (fun i => S.symm (x, y) (e i)))) = _
  have hs (x : Set.range e → A) (y : {j // j ∉ Set.range e} → A) (i : I) :
      S.symm (x, y) (e i) = x (E i) := by
    simp [S, E, Equiv.piEquivPiSubtypeProd]
  simp only [hs, avg_const]
  exact avg_equiv (Equiv.arrowCongr E.symm (Equiv.refl A)) f

theorem edgeOf_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    edgeOf a b hab = edgeOf c d hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hcd with h₂ | h₂ <;>
    simp only [edgeOf, min_eq_left, min_eq_right, max_eq_left, max_eq_right,
      h₁.le, h₂.le, Subtype.mk.injEq, Prod.mk.injEq]
  all_goals
    constructor
    · tauto
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp_all [lt_asymm]

def edgeMap {m n : ℕ} (f : Fin m ↪ Fin n) : Edge m ↪ Edge n where
  toFun e := edgeOf (f e.1.1) (f e.1.2) (f.injective.ne e.2.ne)
  inj' := by
    intro ⟨⟨i,j⟩, hij⟩ ⟨⟨p,q⟩, hpq⟩ h
    change edgeOf (f i) (f j) _ = edgeOf (f p) (f q) _ at h
    rcases (edgeOf_eq_iff _ _).1 h with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · simpa [f.injective hi, f.injective hj]
    · have h₁ := f.injective hi
      have h₂ := f.injective hj
      subst i
      subst j
      exact (lt_asymm hij hpq).elim

theorem imageEdges_map {m n : ℕ} (f : Fin m ↪ Fin n) (E : Edges m) :
    imageEdges f E = E.map (edgeMap f) := by
  rw [map_eq_image]
  rfl

theorem imageEdges_card {m n : ℕ} (f : Fin m ↪ Fin n) (E : Edges m) :
    (imageEdges f E).card = E.card := by
  rw [imageEdges_map, card_map]

theorem imageEdges_diff {m n : ℕ} (f : Fin m ↪ Fin n) (E F : Edges m) :
    imageEdges f (E ∆ F) = imageEdges f E ∆ imageEdges f F := by
  classical
  simp only [imageEdges_map, Finset.symmDiff_def, Finset.map_union, Finset.map_sdiff]

theorem imageEdges_comp {m n k : ℕ} (f : Fin m ↪ Fin n) (g : Fin n ↪ Fin k)
    (E : Edges m) : imageEdges g (imageEdges f E) = imageEdges (f.trans g) E := by
  simp only [imageEdges_map, Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro e
  have hne := f.injective.ne e.2.ne
  change edgeOf (g (edgeMap f e).1.1) (g (edgeMap f e).1.2)
    (g.injective.ne (edgeMap f e).2.ne) =
    edgeOf (g (f e.1.1)) (g (f e.1.2)) (g.injective.ne hne)
  rcases lt_or_gt_of_ne hne with hf | hf
  · simp [edgeMap, edgeOf, min_eq_left hf.le, max_eq_right hf.le]
  · exact (edgeOf_eq_iff _ _).2 (Or.inr (by simp [edgeMap, edgeOf,
      min_eq_right hf.le, max_eq_left hf.le]))

theorem uniformMoment_image {m n d : ℕ} (a : ℝ) (f : Fin m ↪ Fin n) (E : Edges m) :
    uniformMoment (d := d) a n (imageEdges f E) = uniformMoment (d := d) a m E := by
  classical
  have hav (k : ℕ) (F : Edges k) :
      uniformMoment (d := d) a k F =
        avg (fun x : Fin k → Label d => ∏ e ∈ F, kernel a (x e.1.1) (x e.1.2)) := by
    simp [uniformMoment, avg, Nat.cast_pow]
  rw [hav, hav, ← avg_restrict f, imageEdges_map]
  apply avg_congr
  intro x
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e _
  have hne := f.injective.ne e.2.ne
  rcases lt_or_gt_of_ne hne with hf | hf
  · simp [edgeMap, edgeOf, min_eq_left hf.le, max_eq_right hf.le]
  · simp [edgeMap, edgeOf, min_eq_right hf.le, max_eq_left hf.le, kernel_symm a]

end GraphonCharacter

end

section

open Finset BigOperators OMA.S_arxiv_2504_17202
open scoped symmDiff
namespace GraphonCharacter

def bipartite24 : Edges 6 :=
  univ.filter (fun e => e.1.1.val < 2 ∧ 2 ≤ e.1.2.val)

def slot (s : Finset (Fin 6)) (second : Bool) (i : Fin 6) : Fin 12 :=
  ⟨2 * i.val + if second && !(i ∈ s) then 1 else 0, by
    have := i.isLt
    split <;> omega⟩

theorem slot_dbl (s : Finset (Fin 6)) (b : Bool) (i : Fin 6) :
    (slot s b i).val / 2 = i.val := by
  change (2 * i.val + (if b && !(i ∈ s) then 1 else 0)) / 2 = i.val
  split <;> omega

def slotEmb (s : Finset (Fin 6)) (b : Bool) : Fin 6 ↪ Fin 12 where
  toFun := slot s b
  inj' := by
    intro i j h
    apply Fin.ext
    simpa only [slot_dbl] using congrArg (fun z : Fin 12 => z.val / 2) h

def pattern (s : Finset (Fin 6)) : Edges 12 :=
  imageEdges (slotEmb s false) bipartite24 ∆ imageEdges (slotEmb s true) bipartite24

def phaseInt {n : ℕ} (E : Edges n) : ℤ :=
  ∑ v : Fin n → Bit, if (∑ e ∈ E, v e.1.1 * v e.1.2) = 0 then 1 else -1

theorem phaseFactor_eq_int {n : ℕ} (E : Edges n) :
    phaseFactor E = (phaseInt E : ℝ) / 2^n := by
  simp only [phaseFactor, phase, avg, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, phaseInt, Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  unfold character
  split <;> norm_num

def sideInt {n : ℕ} (E : Edges n) : ℤ :=
  ∑ b : Fin n → Bool, ∑ s : Fin n → Bit,
    if ∀ e ∈ E, b e.1.1 ≠ b e.1.2 then
      if (∑ e ∈ E, (s e.1.1 + s e.1.2)) = 0 then 1 else -1
    else 0

theorem signFactor_eq_int {n : ℕ} (E : Edges n) :
    signFactor E = (sideInt E : ℝ) / (2^n * 2^n) := by
  have h (b : Fin n → Bool) (s : Fin n → Bit) :
      sideSign E b s = ((if ∀ e ∈ E, b e.1.1 ≠ b e.1.2 then
        if (∑ e ∈ E, (s e.1.1 + s e.1.2)) = 0 then 1 else -1 else 0 : ℤ) : ℝ) := by
    unfold sideSign character
    split
    · split <;> norm_num
    · norm_num
  unfold signFactor sideInt
  simp only [avg, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, h, Int.cast_sum, div_mul_eq_div_div_swap,
    Finset.sum_div]

theorem signFactor_abs_le {n : ℕ} (E : Edges n) : |signFactor E| ≤ 1 := by
  have hh (b : Fin n → Bool) (s : Fin n → Bit) : |sideSign E b s| ≤ 1 := by
    unfold sideSign character
    split
    · split <;> norm_num
    · norm_num
  have hl : -1 ≤ signFactor E := by
    unfold signFactor
    rw [← avg_const (I := Fin n → Bool) (-1)]
    apply avg_mono
    intro b
    rw [← avg_const (I := Fin n → Bit) (-1)]
    exact avg_mono (fun s => (abs_le.mp (hh b s)).1)
  have hr : signFactor E ≤ 1 := by
    unfold signFactor
    rw [← avg_const (I := Fin n → Bool) 1]
    apply avg_mono
    intro b
    rw [← avg_const (I := Fin n → Bit) 1]
    exact avg_mono (fun s => (abs_le.mp (hh b s)).2)
  exact abs_le.mpr ⟨hl, hr⟩

theorem square_moment {d : ℕ} (a : ℝ) :
    uniformMoment (d := d) a 4 square = a^4 * ((1/8 : ℝ) * (1/2)^d) := by
  rw [uniformMoment_factor, phaseFactor_eq_int, signFactor_eq_int]
  have hcard : square.card = 4 := by decide
  have hphase : phaseInt square = 8 := by decide
  have hside : sideInt square = 32 := by decide
  norm_num [hcard, hphase, hside]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bipartite24_moment {d : ℕ} (a : ℝ) :
    uniformMoment (d := d) a 6 bipartite24 = a^8 * ((1/32 : ℝ) * (1/2)^d) := by
  rw [uniformMoment_factor, phaseFactor_eq_int, signFactor_eq_int]
  have hcard : bipartite24.card = 8 := by decide
  have hphase : phaseInt bipartite24 = 32 := by decide
  have hside : sideInt bipartite24 = 128 := by decide
  norm_num [hcard, hphase, hside]

end GraphonCharacter

end

section

open Finset BigOperators OMA.S_arxiv_2504_17202
open scoped symmDiff
namespace GraphonCharacter

def groupVertex {v m n : ℕ} (h : v*m ≤ n) (i : Fin v) (x : Fin m) : Fin n :=
  ⟨x.val + i.val * m, by
    have hs : (i.val + 1)*m ≤ v*m := Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, one_mul] at hs
    have hx := x.isLt
    omega⟩

theorem group_lookup {v m n : ℕ} (h : v*m ≤ n) (i : Fin v) (x : Fin m) :
    (groupVertex h i x).val / m = i.val := by
  change (x.val + i.val * m) / m = i.val
  rw [Nat.mul_comm i.val, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt), Nat.div_eq_of_lt x.isLt, zero_add]

theorem groupVertex_eq_iff {v m n : ℕ} (h : v*m ≤ n) (i j : Fin v) (x y : Fin m) :
    groupVertex h i x = groupVertex h j y ↔ i = j ∧ x = y := by
  constructor
  · intro he
    have hi : i = j := Fin.ext (by
      simpa only [group_lookup] using congrArg (fun k : Fin n => k.val/m) he)
    subst j
    exact ⟨rfl, Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def groupEmb {v m n : ℕ} (h : v*m ≤ n) (x : Fin v → Fin m) : Fin v ↪ Fin n where
  toFun i := groupVertex h i (x i)
  inj' := fun {i j} he => ((groupVertex_eq_iff h i j _ _).1 he).1

def overlap {m : ℕ} (x y : Fin 6 → Fin m) : Finset (Fin 6) :=
  univ.filter (fun i => x i = y i)

def groupSlot {m : ℕ} (hm : 2 ≤ m) (x y : Fin 6 → Fin m) (j : Fin 12) : Fin m :=
  let i : Fin 6 := ⟨j.val / 2, by have := j.isLt; omega⟩
  if j.val % 2 = 0 then x i
  else if x i ≠ y i then y i else ⟨if (x i).val = 0 then 1 else 0, by split <;> omega⟩

theorem groupSlot_ne {m : ℕ} (hm : 2 ≤ m) (x y : Fin 6 → Fin m) (i : Fin 6) :
    groupSlot hm x y ⟨2*i.val, by have := i.isLt; omega⟩ ≠
      groupSlot hm x y ⟨2*i.val+1, by have := i.isLt; omega⟩ := by
  have hd : (2*i.val)/2 = i.val := by omega
  have hd' : (2*i.val+1)/2 = i.val := by omega
  have h0 : (2*i.val)%2 = 0 := by omega
  have h1 : (2*i.val+1)%2 ≠ 0 := by omega
  simp only [groupSlot, Fin.val_mk, hd, hd', h0, if_true, if_neg h1, Fin.eta]
  split
  · exact Ne.symm ‹x i ≠ y i›.symm
  · intro he
    have hv := congrArg Fin.val he
    change (x i).val = (if (x i).val = 0 then 1 else 0) at hv
    split at hv <;> omega

def groupPatternEmb {m n : ℕ} (h : 6*m ≤ n) (hm : 2 ≤ m)
    (x y : Fin 6 → Fin m) : Fin 12 ↪ Fin n where
  toFun j := groupVertex h ⟨j.val/2, by have := j.isLt; omega⟩ (groupSlot hm x y j)
  inj' := by
    intro i j hij
    have hh := (groupVertex_eq_iff _ _ _ _ _).1 hij
    have hd : i.val/2 = j.val/2 := congrArg Fin.val hh.1
    have hi : i.val = 2*(i.val/2) ∨ i.val = 2*(i.val/2)+1 := by omega
    have hj : j.val = 2*(i.val/2) ∨ j.val = 2*(i.val/2)+1 := by omega
    let p : Fin 6 := ⟨i.val/2, by have := i.isLt; omega⟩
    have hn := groupSlot_ne hm x y p
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact Fin.ext (hi.trans hj.symm)
    · exact (hn ((congrArg (groupSlot hm x y) (Fin.ext hi)).symm.trans
        (hh.2.trans (congrArg (groupSlot hm x y) (Fin.ext hj))))).elim
    · exact (hn ((congrArg (groupSlot hm x y) (Fin.ext hj)).symm.trans
        (hh.2.symm.trans (congrArg (groupSlot hm x y) (Fin.ext hi))))).elim
    · exact Fin.ext (hi.trans hj.symm)

theorem groupPattern_left {m n : ℕ} (h : 6*m ≤ n) (hm : 2 ≤ m)
    (x y : Fin 6 → Fin m) :
    (slotEmb (overlap x y) false).trans (groupPatternEmb h hm x y) = groupEmb h x := by
  apply Function.Embedding.ext
  intro i
  have hd : (2*i.val)/2 = i.val := by omega
  have h0 : (2*i.val)%2 = 0 := by omega
  change groupVertex h ⟨(slot _ false i).val / 2, _⟩ (groupSlot hm x y (slot _ false i)) = groupVertex h i (x i)
  rw [show (⟨(slot (overlap x y) false i).val / 2, by have := (slot (overlap x y) false i).isLt; omega⟩ : Fin 6) = i from Fin.ext (slot_dbl _ _ _)]
  simp [slot, groupSlot, hd, h0]

theorem groupPattern_right {m n : ℕ} (h : 6*m ≤ n) (hm : 2 ≤ m)
    (x y : Fin 6 → Fin m) :
    (slotEmb (overlap x y) true).trans (groupPatternEmb h hm x y) = groupEmb h y := by
  apply Function.Embedding.ext
  intro i
  change groupVertex h ⟨(slot _ true i).val / 2, _⟩ (groupSlot hm x y (slot _ true i)) = groupVertex h i (y i)
  have hd : (2*i.val)/2 = i.val := by omega
  have hd' : (2*i.val+1)/2 = i.val := by omega
  have h0 : (2*i.val)%2 = 0 := by omega
  have h1 : (2*i.val+1)%2 ≠ 0 := by omega
  rw [show (⟨(slot (overlap x y) true i).val / 2, by have := (slot (overlap x y) true i).isLt; omega⟩ : Fin 6) = i from Fin.ext (slot_dbl _ _ _)]
  by_cases he : x i = y i
  · simp [slot, overlap, groupSlot, he, hd, h0]
  · simp [slot, overlap, groupSlot, he, hd', h1]

theorem group_diff_moment {m n d : ℕ} (a : ℝ) (h : 6*m ≤ n) (hm : 2 ≤ m)
    (x y : Fin 6 → Fin m) :
    uniformMoment (d := d) a n
      (imageEdges (groupEmb h x) bipartite24 ∆ imageEdges (groupEmb h y) bipartite24) =
      uniformMoment (d := d) a 12 (pattern (overlap x y)) := by
  rw [← uniformMoment_image a (groupPatternEmb h hm x y), pattern, imageEdges_diff,
    imageEdges_comp, imageEdges_comp, groupPattern_left, groupPattern_right]

def support {n : ℕ} (E : Edges n) : Finset (Fin n) :=
  E.biUnion (fun e => {e.1.1, e.1.2})

theorem support_image {v n : ℕ} (f : Fin v ↪ Fin n) (E : Edges v) :
    support (imageEdges f E) = (support E).map f := by
  ext j
  simp only [support, mem_biUnion, mem_insert, mem_singleton, imageEdges_map, mem_map]
  constructor
  · rintro ⟨e, ⟨w, hw, rfl⟩, he⟩
    rcases (edge_incident_iff (f.injective.ne w.2.ne) j).1 he with h | h
    · exact ⟨w.1.1, ⟨w,hw,Or.inl rfl⟩, h.symm⟩
    · exact ⟨w.1.2, ⟨w,hw,Or.inr rfl⟩, h.symm⟩
  · rintro ⟨k, ⟨w, hw, h | h⟩, rfl⟩
    · exact ⟨edgeMap f w, ⟨w,hw,rfl⟩,
        (edge_incident_iff (f.injective.ne w.2.ne) _).2 (Or.inl (congrArg f h))⟩
    · exact ⟨edgeMap f w, ⟨w,hw,rfl⟩,
        (edge_incident_iff (f.injective.ne w.2.ne) _).2 (Or.inr (congrArg f h))⟩

theorem group_graph_inj {v m n : ℕ} (h : v*m ≤ n) {H : Edges v}
    (hH : support H = univ) :
    Function.Injective (fun x : Fin v → Fin m => imageEdges (groupEmb h x) H) := by
  intro x y he
  have hs := congrArg support he
  simp only [support_image, hH] at hs
  funext i
  have hi : groupEmb h x i ∈ univ.map (groupEmb h x) :=
    mem_map.mpr ⟨i, mem_univ _, rfl⟩
  rw [hs] at hi
  obtain ⟨j, _, hj⟩ := mem_map.mp hi
  obtain ⟨hji, heq⟩ := (groupVertex_eq_iff h _ _ _ _).1 hj
  simpa [hji] using heq.symm

end GraphonCharacter

end

section

open Finset BigOperators OMA.S_arxiv_2504_17202
namespace GraphonCharacter

def crossEdge {l r : ℕ} (i : Fin l) (j : Fin r) : Edge (l+r) :=
  ⟨(Fin.castAdd r i, Fin.natAdd l j), by
    have hi := i.isLt
    change i.val < l + j.val
    omega⟩

def phaseChoices {l r : ℕ} (E : Edges (l+r)) : ℕ :=
  (univ.filter (fun x : Fin l → Bit =>
    ∀ j : Fin r, (∑ i, if crossEdge i j ∈ E then x i else 0) = 0)).card

theorem phaseFactor_eq_choices {l r : ℕ} (E : Edges (l+r))
    (he : ∀ e ∈ E, e.1.1.val < l ∧ l ≤ e.1.2.val) :
    phaseFactor E = phaseChoices E / (2:ℝ)^l := by
  let e : (Fin (l+r) → Bit) ≃ (Fin l → Bit) × (Fin r → Bit) :=
    (Equiv.arrowCongr (finSumFinEquiv (m := l) (n := r)).symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow (Fin l) (Fin r) Bit)
  let A : Fin l → Fin r → Bit := fun i j => if crossEdge i j ∈ E then 1 else 0
  have hp (x : Fin l → Bit) (y : Fin r → Bit) :
      phase E (e.symm (x,y)) =
      (character (∑ j, (∑ i, A i j * x i) * y j) : ℚ) := by
    unfold phase
    congr 2
    simp only [Finset.sum_mul, A]
    rw [Finset.sum_comm]
    let edgeEmb : Fin l × Fin r ↪ Edge (l+r) :=
      ⟨fun p => crossEdge p.1 p.2, by
        intro p q hp
        apply Prod.ext
        · exact Fin.ext (congrArg (fun f : Edge (l+r) => f.1.1.val) hp)
        · have hv := congrArg (fun f : Edge (l+r) => f.1.2.val) hp
          exact Fin.ext (Nat.add_left_cancel hv)⟩
    have hmap : (univ.filter (fun p : Fin l × Fin r => crossEdge p.1 p.2 ∈ E)).map edgeEmb = E := by
      ext f
      simp only [mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨p, hyp, rfl⟩
        exact hyp
      · intro hf
        obtain ⟨h1,h2⟩ := he f hf
        let i : Fin l := ⟨f.1.1.val,h1⟩
        let j : Fin r := ⟨f.1.2.val-l, by have := f.1.2.isLt; omega⟩
        have hj : edgeEmb (i,j) = f := by
          apply Subtype.ext
          apply Prod.ext
          · exact Fin.ext rfl
          · apply Fin.ext
            change l + (f.1.2.val-l) = f.1.2.val
            omega
        refine ⟨(i,j), ?_, hj⟩
        change edgeEmb (i,j) ∈ E
        rwa [hj]
    conv_lhs => rw [← hmap, Finset.sum_map]
    simp only [ite_mul, one_mul, zero_mul, ← Fintype.sum_prod_type'
      (fun (i : Fin l) (j : Fin r) =>
        if crossEdge i j ∈ E then x i * y j else (0 : Bit))]
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    simp [edgeEmb, crossEdge, e] <;> rfl
  unfold phaseFactor
  rw [← avg_equiv e.symm]
  simp only [show (fun p => phase E (e.symm p)) =
    (fun p : (Fin l → Bit) × (Fin r → Bit) =>
      ((character (∑ j, (∑ i, A i j * p.1 i) * p.2 j) : ℚ) : ℝ)) from
    funext (fun p => hp p.1 p.2)]
  have hcast : avg (fun p : (Fin l → Bit) × (Fin r → Bit) =>
      ((character (∑ j, (∑ i, A i j * p.1 i) * p.2 j) : ℚ) : ℝ)) =
      ((correlation A : ℚ) : ℝ) := by
    simp [avg, correlation, Fintype.sum_prod_type, Fintype.card_prod]
  rw [hcast, correlation_constraint]
  push_cast
  simp only [A, ite_mul, one_mul, zero_mul, phaseChoices, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem pattern_is_cross (s : Finset (Fin 6)) :
    ∀ e ∈ pattern s, e.1.1.val < 4 ∧ 4 ≤ e.1.2.val := by
  intro e he
  have check (b : Bool) (h : e ∈ imageEdges (slotEmb s b) bipartite24) :
      e.1.1.val < 4 ∧ 4 ≤ e.1.2.val := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    have hh := (mem_filter.mp hp).2
    change (p.1.1.val < 2 ∧ 2 ≤ p.1.2.val) at hh
    have h1 : (slot s b p.1.1).val < 4 := by
      change 2*p.1.1.val + (if b && !(p.1.1 ∈ s) then 1 else 0) < 4
      split <;> omega
    have h2 : 4 ≤ (slot s b p.1.2).val := by
      change 4 ≤ 2*p.1.2.val + (if b && !(p.1.2 ∈ s) then 1 else 0)
      split <;> omega
    have hlt : slot s b p.1.1 < slot s b p.1.2 := by
      change (slot s b p.1.1).val < (slot s b p.1.2).val
      omega
    change (min (slot s b p.1.1) (slot s b p.1.2)).val < 4 ∧
      4 ≤ (max (slot s b p.1.1) (slot s b p.1.2)).val
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨h1,h2⟩
  rcases Finset.mem_symmDiff.mp he with h | h
  · exact check false h.1
  · exact check true h.1

def patternDecay (s : Finset (Fin 6)) : ℕ :=
  if s.card = 1 then 2 else if s.card ≤ 4 then 1 else 0

def patternEdgesLower (s : Finset (Fin 6)) : ℕ :=
  if s.card = 1 then 16 else if s.card = 2 then 14 else if s.card = 3 then 12
  else if s.card = 4 then 8 else if s.card = 5 then 4 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem pattern_finite_check : ∀ s : Finset (Fin 6), s.Nonempty →
    (pattern s).card ≥ patternEdgesLower s ∧
      phaseChoices (l := 4) (r := 8) (pattern s) * 2 ^ patternDecay s ≤ 16 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem pattern_bound {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (s : Finset (Fin 6)) (hs : s.Nonempty) :
    uniformMoment (d := d) a 12 (pattern s) ≤
      a ^ patternEdgesLower s * ((1/2:ℝ)^patternDecay s)^d := by
  obtain ⟨hc, hq⟩ := pattern_finite_check s hs
  have hq' : (phaseChoices (l := 4) (r := 8) (pattern s) : ℝ) *
      2 ^ patternDecay s ≤ 16 := by exact_mod_cast hq
  have hp : 0 ≤ phaseFactor (pattern s) := by
    rw [phaseFactor_eq_choices (l := 4) (r := 8) _ (pattern_is_cross s)]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hp' : phaseFactor (pattern s) ≤ (1/2:ℝ)^patternDecay s := by
    rw [phaseFactor_eq_choices (l := 4) (r := 8) _ (pattern_is_cross s), div_pow, one_pow]
    have ht : (0:ℝ) < 2^patternDecay s := pow_pos (by norm_num) _
    apply (le_div_iff₀ ht).2
    rw [div_mul_eq_mul_div, show (2:ℝ)^4 = 16 by norm_num]
    exact (div_le_one (by norm_num)).2 hq' 
  rw [uniformMoment_factor]
  calc
    _ ≤ a ^ (pattern s).card * (1 * phaseFactor (pattern s)^d) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (abs_le.mp (signFactor_abs_le _)).2 (pow_nonneg hp d)) (pow_nonneg ha _)
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul (pow_le_pow_of_le_one ha ha' hc)
        (pow_le_pow_left₀ hp hp' d) (pow_nonneg hp d) (pow_nonneg ha _)

end GraphonCharacter

end

section

open Finset BigOperators OMA.S_arxiv_2504_17202
open scoped symmDiff
namespace GraphonCharacter

noncomputable def slotAll : Bool × Fin 6 ≃ Fin 12 :=
  Equiv.ofBijective (fun p => slot ∅ p.1 p.2) (by
    have hi : Function.Injective (fun p : Bool × Fin 6 => slot ∅ p.1 p.2) := by
      intro ⟨b,i⟩ ⟨c,j⟩ h
      have he : i = j := Fin.ext (by
        simpa only [slot_dbl] using congrArg (fun z : Fin 12 => z.val/2) h)
      subst j
      cases b <;> cases c <;> simp_all [slot] <;> omega
    exact ⟨hi, (Finite.injective_iff_surjective_of_equiv
      ((Equiv.boolProdEquivSum (Fin 6)).trans finSumFinEquiv)).1 hi⟩)

theorem avg_mul_right {I : Type*} [Fintype I] (r : ℝ) (f : I → ℝ) :
    avg (fun i => f i * r) = avg f * r := by
  simp only [mul_comm (f _), avg_mul_left]
  exact mul_comm _ _

theorem uniformMoment_avg {n d : ℕ} (a : ℝ) (E : Edges n) :
    uniformMoment (d := d) a n E =
      avg (fun x : Fin n → Label d => ∏ e ∈ E, kernel a (x e.1.1) (x e.1.2)) := by
  simp [uniformMoment, avg, Nat.cast_pow]

theorem pattern_empty_moment {d : ℕ} (a : ℝ) :
    uniformMoment (d := d) a 12 (pattern ∅) =
      (uniformMoment (d := d) a 6 bipartite24)^2 := by
  classical
  let T : (Fin 12 → Label d) ≃ (Fin 6 → Label d) × (Fin 6 → Label d) :=
    ((Equiv.arrowCongr slotAll.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)).trans
      (Equiv.boolArrowEquivProd _)
  let L := imageEdges (slotEmb ∅ false) bipartite24
  let R := imageEdges (slotEmb ∅ true) bipartite24
  have hd : Disjoint L R := by decide +kernel
  have hp (E : Edges 6) (b : Bool) (z : Fin 12 → Label d) :
      (∏ f ∈ imageEdges (slotEmb ∅ b) E, kernel a (z f.1.1) (z f.1.2)) =
        ∏ f ∈ E, kernel a (z (slot ∅ b f.1.1)) (z (slot ∅ b f.1.2)) := by
    rw [imageEdges_map, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro f _
    change kernel a (z (edgeOf (slot ∅ b f.1.1) (slot ∅ b f.1.2)
      ((slotEmb ∅ b).injective.ne f.2.ne)).1.1)
      (z (edgeOf (slot ∅ b f.1.1) (slot ∅ b f.1.2)
      ((slotEmb ∅ b).injective.ne f.2.ne)).1.2) = _
    rcases lt_or_gt_of_ne ((slotEmb ∅ b).injective.ne f.2.ne) with h | h
    · have h' : slot ∅ b f.1.1 < slot ∅ b f.1.2 := h
      simp only [edgeOf, min_eq_left h'.le, max_eq_right h'.le]
    · have h' : slot ∅ b f.1.2 < slot ∅ b f.1.1 := h
      simp only [edgeOf, min_eq_right h'.le, max_eq_left h'.le, kernel_symm a]
  have ht (x : (Fin 6 → Label d) × (Fin 6 → Label d)) (i : Fin 6) :
      T.symm x (slot ∅ false i) = x.1 i ∧ T.symm x (slot ∅ true i) = x.2 i := by
    have hz (b : Bool) : slotAll (b,i) = slot ∅ b i := rfl
    rw [← hz false, ← hz true]
    simp [T, Equiv.arrowCongr, Equiv.curry, Equiv.boolArrowEquivProd]
  have hpat : pattern ∅ = L ∪ R := by
    simp [pattern, L, R, Finset.symmDiff_def, Finset.sdiff_eq_self_of_disjoint hd,
      Finset.sdiff_eq_self_of_disjoint hd.symm]
  rw [uniformMoment_avg, uniformMoment_avg, hpat, ← avg_equiv T.symm]
  simp_rw [Finset.prod_union hd, L, R, hp, (ht _ _).1, (ht _ _).2]
  rw [avg_prod_type]
  simp_rw [avg_mul_left]
  rw [avg_mul_right, pow_two]

end GraphonCharacter

end

section

open Finset BigOperators OMA.S_arxiv_2504_17202
open scoped symmDiff
namespace GraphonCharacter

noncomputable def coefficient {n : ℕ} {X : Type*} [Fintype X]
    (G : X → Edges n) (E : Edges n) : ℝ :=
  ∑ x, if E = G x then 1 else 0

theorem weighted_coefficient {n : ℕ} {X : Type*} [Fintype X]
    (G : X → Edges n) (f : Edges n → ℝ) :
    (∑ E, coefficient G E * f E) = ∑ x, f (G x) := by
  classical
  simp only [coefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]

theorem mean_with_coefficient {n : ℕ} {X : Type*} [Fintype X] (G : X → Edges n)
    (P : Moments) (f : Statistic) (hf : f n = coefficient G) :
    mean P f n = ∑ x, P n (G x) := by
  unfold mean
  rw [hf, weighted_coefficient]

theorem variance_with_coefficient {n : ℕ} {X : Type*} [Fintype X] (G : X → Edges n)
    (P : Moments) (f : Statistic) (hf : f n = coefficient G) :
    variance P f n = ∑ x, ∑ y, (P n (G x ∆ G y) - P n (G x) * P n (G y)) := by
  unfold variance
  rw [mean_with_coefficient G P f hf, pow_two]
  simp only [hf, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · simp_rw [mul_assoc, ← Finset.mul_sum, weighted_coefficient]
  · apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    exact mul_comm _ _

theorem null_group_mean {n : ℕ} {X : Type*} [Fintype X] (G : X → Edges n)
    (hG : ∀ x, (G x).Nonempty) (f : Statistic) (hf : f n = coefficient G) :
    mean nullMoments f n = 0 := by
  rw [mean_with_coefficient G nullMoments f hf]
  simp [nullMoments, fun x => (hG x).ne_empty]

theorem null_group_variance {n : ℕ} {X : Type*} [Fintype X] (G : X → Edges n)
    (hG : ∀ x, (G x).Nonempty) (hinj : Function.Injective G) (f : Statistic)
    (hf : f n = coefficient G) :
    variance nullMoments f n = Fintype.card X := by
  classical
  rw [variance_with_coefficient G nullMoments f hf]
  simp only [nullMoments, fun x => (hG x).ne_empty, if_false, mul_zero, sub_zero,
    Finset.symmDiff_eq_empty, hinj.eq_iff]
  simp

theorem count_sum_le {v n : ℕ} (H : Edges v) :
    (∑ E, signedCount H n E) ≤ (n : ℝ)^v := by
  classical
  let copies := univ.image (fun f : Fin v ↪ Fin n => imageEdges f H)
  have he (E : Edges n) : signedCount H n E = if E ∈ copies then 1 else 0 := by
    simp [signedCount, copies]
  simp_rw [he, ← Finset.sum_filter]
  rw [show univ.filter (· ∈ copies) = copies by ext; simp]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : copies.card ≤ n^v := calc
    copies.card ≤ (univ : Finset (Fin v ↪ Fin n)).card := Finset.card_image_le
    _ = Fintype.card (Fin v ↪ Fin n) := card_univ
    _ ≤ Fintype.card (Fin v → Fin n) :=
      Fintype.card_le_of_injective _ Function.Embedding.coe_injective
    _ = n^v := by simp
  exact_mod_cast hcard

theorem count_sum_ge {v m n : ℕ} {H : Edges v} (hH : support H = univ)
    (h : v*m ≤ n) : (m : ℝ)^v ≤ ∑ E, signedCount H n E := by
  classical
  let G := fun x : Fin v → Fin m => imageEdges (groupEmb h x) H
  let e : (Fin v → Fin m) ↪ Edges n := ⟨G, group_graph_inj h hH⟩
  calc
    (m : ℝ)^v = ∑ x : Fin v → Fin m, signedCount H n (G x) := by
      have hx (x : Fin v → Fin m) : signedCount H n (G x) = 1 := by
        unfold G signedCount
        exact if_pos ⟨groupEmb h x, rfl⟩
      simp [hx]
    _ = ∑ E ∈ univ.map e, signedCount H n E := by rw [Finset.sum_map]; rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun E _ _ => by
      rcases signedCount_zero_or_one H E with hh | hh <;> simp [hh])

theorem count_mean {v n d : ℕ} (H : Edges v) (a : ℝ) (P : Moments)
    (hp : P n = uniformMoment (d := d) a n) :
    mean P (signedCount H) n =
      (∑ E, signedCount H n E) * uniformMoment (d := d) a v H := by
  classical
  unfold mean
  rw [hp, Finset.sum_mul]
  apply sum_congr rfl
  intro E _
  unfold signedCount
  split
  · rename_i h
    obtain ⟨f,rfl⟩ := h
    rw [uniformMoment_image]
  · simp

end GraphonCharacter

end

section

open Finset Filter BigOperators OMA.S_arxiv_2504_17202
namespace GraphonCharacter

def level (n : ℕ) : ℕ := Nat.log 256 (n / 6)
def blockSize (n : ℕ) : ℕ := 256 ^ level n
def dimension (n : ℕ) : ℕ := 13 * level n

noncomputable def scale (n : ℕ) : ℝ := 2 ^ level n
noncomputable def amplitude (n : ℕ) : ℝ := (scale n)⁻¹

theorem scale_ge_one (n : ℕ) : 1 ≤ scale n := one_le_pow₀ (by norm_num) 
theorem scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_ge_one n)
theorem amplitude_nonneg (n : ℕ) : 0 ≤ amplitude n := inv_nonneg.mpr (scale_pos n).le
theorem amplitude_le_one (n : ℕ) : amplitude n ≤ 1 := inv_le_one_of_one_le₀ (scale_ge_one n)

theorem blockSize_cast (n : ℕ) : (blockSize n : ℝ) = scale n ^ 8 := by
  rw [blockSize, scale, Nat.cast_pow, ← pow_mul, Nat.mul_comm,
    pow_mul]
  norm_num

theorem enough_for_groups {n : ℕ} (h : 6 ≤ n) : 6 * blockSize n ≤ n := by
  have hp : blockSize n ≤ n / 6 := Nat.pow_log_le_self _ (by omega)
  omega

theorem not_too_many_vertices (n : ℕ) : (n : ℝ) ≤ 1536 * scale n ^ 8 := by
  rw [← blockSize_cast]
  have hp := Nat.lt_pow_succ_log_self (by decide : 1 < (256 : ℕ)) (n/6)
  rw [pow_succ, show 256 ^ Nat.log 256 (n/6) = blockSize n from rfl] at hp
  exact_mod_cast (show n ≤ 1536 * blockSize n by omega)

theorem scale_tendsto : Tendsto scale atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨k : ℕ, hk⟩ := exists_nat_ge b
  refine eventually_atTop.mpr ⟨6 * 256^k, fun n hn => hk.trans ?_⟩
  have hlog : k ≤ level n := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [Nat.mul_comm 6] using hn))
  calc
    (k:ℝ) ≤ 2^(k:ℕ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_pow_self Nat.one_lt_two))
    _ ≤ scale n := pow_le_pow_right₀ (by norm_num) hlog

theorem eventually_blocks : ∀ᶠ n in atTop, 6 ≤ n ∧ 2 ≤ blockSize n := by
  refine eventually_atTop.mpr ⟨6*256, fun n hn => ⟨by omega, ?_⟩⟩
  have hlog : 1 ≤ level n := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  calc
    2 ≤ 256^1 := by norm_num
    _ ≤ blockSize n := Nat.pow_le_pow_right (by decide) hlog

theorem dimension_power (n r : ℕ) :
    ((1/2:ℝ)^r)^dimension n = (scale n)⁻¹ ^ (13*r) := by
  simp only [dimension, scale, ← inv_pow, ← pow_mul, one_div]
  rw [show r * (13 * level n) = level n * (13 * r) by ac_rfl]

theorem variance_power_bound (n : ℕ) (t e r : ℕ)
    (h : 8*(12-t) ≤ 53 + e + 13*r) :
    (blockSize n : ℝ) ^ (12-t) * (amplitude n ^ e * ((1/2:ℝ)^r)^dimension n)
      ≤ scale n ^ 53 := by
  rw [dimension_power, blockSize_cast, amplitude, ← pow_mul, ← pow_add,
    inv_pow, ← div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos (scale_pos n) _)).2
  rw [← pow_add, ← Nat.add_assoc]
  exact pow_le_pow_right₀ (scale_ge_one n) h

theorem bipartite24_scaled_moment (n : ℕ) :
    uniformMoment (d := dimension n) (amplitude n) 6 bipartite24 =
      (1/32 : ℝ) * (scale n)⁻¹ ^ 21 := by
  rw [bipartite24_moment, ← pow_one (1/2:ℝ), dimension_power, amplitude]
  ring

theorem square_scaled_moment (n : ℕ) :
    uniformMoment (d := dimension n) (amplitude n) 4 square =
      (1/8 : ℝ) * (scale n)⁻¹ ^ 17 := by
  rw [square_moment, ← pow_one (1/2:ℝ), dimension_power, amplitude]
  ring

end GraphonCharacter

end

section

open Finset BigOperators OMA.S_arxiv_2504_17202
namespace GraphonCharacter

abbrev Assignments (m : ℕ) := Fin 6 → Fin m

def overlapPair {m : ℕ} (p : Assignments m × Assignments m) : Finset (Fin 6) :=
  overlap p.1 p.2

theorem overlap_count_le {m : ℕ} (s : Finset (Fin 6)) :
    (univ.filter (fun p : Assignments m × Assignments m => overlapPair p = s)).card
      ≤ m^(12-s.card) := by
  classical
  let X := {p : Assignments m × Assignments m // overlapPair p = s}
  let Y := Assignments m × (↥sᶜ → Fin m)
  let dropShared : X → Y := fun z => (z.1.1, fun i => z.1.2 i.1)
  have hi : Function.Injective dropShared := by
    intro p q hp
    have h1 : p.1.1 = q.1.1 := congrArg (Prod.fst : Y → _) hp
    have h2 : (fun i : ↥sᶜ => p.1.2 i.1) = fun i : ↥sᶜ => q.1.2 i.1 :=
      congrArg (Prod.snd : Y → _) hp
    apply Subtype.ext
    apply Prod.ext h1
    funext i
    by_cases hs : i ∈ s
    · have hmem (z : X) : i ∈ overlapPair z.1 := z.2.symm ▸ hs
      have p' := (mem_filter.mp (show i ∈ univ.filter (fun j => p.1.1 j = p.1.2 j) from hmem p)).2
      have q' := (mem_filter.mp (show i ∈ univ.filter (fun j => q.1.1 j = q.1.2 j) from hmem q)).2
      rw [← p', ← q', h1]
    · exact congrFun h2 ⟨i, mem_compl.mpr hs⟩
  have hcard := Fintype.card_le_of_injective dropShared hi
  change Fintype.card X ≤ Fintype.card Y at hcard
  simp only [X, Y, Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_compl] at hcard
  have hs : s.card ≤ 6 := by simpa using s.card_le_univ
  rw [← pow_add, show 6 + (6-s.card) = 12-s.card by omega] at hcard
  exact hcard

end GraphonCharacter

end

section

open Finset Filter BigOperators OMA.S_arxiv_2504_17202
open scoped symmDiff
namespace GraphonCharacter

noncomputable def planted : Moments :=
  fun n => uniformMoment (d := dimension n) (amplitude n) n

def grouped {n : ℕ} (h : 6 ≤ n) (x : Assignments (blockSize n)) : Edges n :=
  imageEdges (groupEmb (enough_for_groups h) x) bipartite24

noncomputable def witness : Statistic :=
  fun n => if h : 6 ≤ n then coefficient (grouped h) else fun _ => 0

theorem witness_at {n : ℕ} (hn : 6 ≤ n) : witness n = coefficient (grouped hn) :=
  dif_pos hn

theorem grouped_nonempty {n : ℕ} (h : 6 ≤ n) (x : Assignments (blockSize n)) :
    (grouped h x).Nonempty := Finset.Nonempty.image (by decide : bipartite24.Nonempty) _

theorem planted_grouped {n : ℕ} (h : 6 ≤ n) (x : Assignments (blockSize n)) :
    planted n (grouped h x) = (1/32:ℝ) * (scale n)⁻¹ ^ 21 := by
  unfold planted grouped
  rw [uniformMoment_image, bipartite24_scaled_moment]

theorem witness_mean {n : ℕ} (h : 6 ≤ n) :
    mean planted witness n - mean nullMoments witness n = (1/32:ℝ)*scale n^27 := by
  rw [null_group_mean (grouped h) (grouped_nonempty h) _ (witness_at h), sub_zero,
    mean_with_coefficient (grouped h) _ _ (witness_at h)]
  simp only [planted_grouped, Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, blockSize_cast, ← pow_mul, inv_pow]
  have hq := (scale_pos n).ne'
  rw [mul_left_comm, ← div_eq_mul_inv, show (8:ℕ)*6 = 27+21 by decide, pow_add, mul_div_cancel_right₀ _
    (pow_ne_zero _ hq)]

theorem witness_null_var {n : ℕ} (h : 6 ≤ n) : variance nullMoments witness n ≤ scale n^53 := by
  have hinj : Function.Injective (grouped h) :=
    group_graph_inj (enough_for_groups h) (by decide : support bipartite24 = univ)
  rw [null_group_variance (grouped h) (grouped_nonempty h) hinj _ (witness_at h)]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, blockSize_cast, ← pow_mul]
  exact pow_le_pow_right₀ (scale_ge_one n) (by decide)

theorem overlap_power_le (s : Finset (Fin 6)) (hs : s.Nonempty) :
    8 * (12-s.card) ≤ 53 + patternEdgesLower s + 13*patternDecay s := by
  have h1 := Finset.card_pos.mpr hs
  have h2 : s.card ≤ 6 := by simpa using s.card_le_univ
  interval_cases hs' : s.card <;> simp [patternEdgesLower, patternDecay, hs']

theorem witness_planted_var {n : ℕ} (h : 6 ≤ n) (hm : 2 ≤ blockSize n) :
    variance planted witness n ≤ 64*scale n^53 := by
  classical
  rw [variance_with_coefficient (grouped h) _ _ (witness_at h)]
  let cov (p : Assignments (blockSize n) × Assignments (blockSize n)) :=
    planted n (grouped h p.1 ∆ grouped h p.2) - planted n (grouped h p.1) * planted n (grouped h p.2)
  rw [← Fintype.sum_prod_type cov]
  change ∑ p, cov p ≤ _
  rw [← Finset.sum_fiberwise (g := overlapPair)]
  calc
    _ ≤ ∑ _ : Finset (Fin 6), scale n^53 := by
      apply Finset.sum_le_sum
      intro s _
      have hdiff (p : Assignments (blockSize n) × Assignments (blockSize n))
          (hp : p ∈ univ.filter (fun z => overlapPair z = s)) :
          planted n (grouped h p.1 ∆ grouped h p.2) =
            uniformMoment (d := dimension n) (amplitude n) 12 (pattern s) := by
        have he := (mem_filter.mp hp).2
        unfold planted grouped
        rw [group_diff_moment _ (enough_for_groups h) hm, ← he]
        rfl
      by_cases hs : s = ∅
      · have hz (p : Assignments (blockSize n) × Assignments (blockSize n))
            (hp : p ∈ univ.filter (fun z => overlapPair z = s)) : cov p = 0 := by
          dsimp only [cov]
          rw [hdiff p hp, hs, pattern_empty_moment, bipartite24_scaled_moment,
            planted_grouped, planted_grouped, pow_two, sub_self]
        rw [Finset.sum_eq_zero hz]
        exact pow_nonneg (scale_pos n).le _
      · let bound := amplitude n ^ patternEdgesLower s *
          ((1/2:ℝ)^patternDecay s)^dimension n
        have hbound : 0 ≤ bound := mul_nonneg (pow_nonneg (amplitude_nonneg n) _)
          (pow_nonneg (pow_nonneg (by norm_num) _) _)
        have hk (p : Assignments (blockSize n) × Assignments (blockSize n))
            (hp : p ∈ univ.filter (fun z => overlapPair z = s)) : cov p ≤ bound := by
          dsimp only [cov]
          rw [hdiff p hp]
          apply (sub_le_self _ ?_).trans
            (pattern_bound (amplitude_nonneg n) (amplitude_le_one n) s
              (Finset.nonempty_iff_ne_empty.mpr hs))
          rw [planted_grouped, planted_grouped]
          exact mul_nonneg (mul_nonneg (by norm_num)
            (pow_nonneg (inv_nonneg.mpr (scale_pos n).le) _)) (mul_nonneg (by norm_num)
            (pow_nonneg (inv_nonneg.mpr (scale_pos n).le) _))
        refine (Finset.sum_le_sum hk).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hc : (↑(univ.filter (fun p : Assignments (blockSize n) × Assignments (blockSize n) =>
            overlapPair p = s)).card : ℝ) ≤ (blockSize n:ℝ)^(12-s.card) := by
          exact_mod_cast overlap_count_le s
        exact (mul_le_mul_of_nonneg_right hc hbound).trans (variance_power_bound n _ _ _
          (overlap_power_le s (Finset.nonempty_iff_ne_empty.mpr hs)))
    _ = _ := by
      simp [Fintype.card_finset]

theorem witness_degree (n : ℕ) (E : Edges n) (hE : 8 < E.card) :
    witness n E = 0 := by
  classical
  unfold witness
  split
  · unfold coefficient
    refine Finset.sum_eq_zero fun x _ => if_neg ?_
    intro he
    rw [he, grouped, imageEdges_card] at hE
    exact (by decide : ¬ 8 < bipartite24.card) hE
  · rfl

theorem witness_distinguishes : Distinguishes planted witness := by
  apply test_from_moment_bounds planted witness scale scale_tendsto
    (c := 1/32) (B := 64) (by norm_num) (by norm_num)
  · exact Eventually.of_forall scale_ge_one
  · filter_upwards [eventually_blocks] with n h
    exact (witness_mean h.1).ge
  · filter_upwards [eventually_blocks] with n h
    exact max_le (witness_planted_var h.1 h.2) ((witness_null_var h.1).trans
      (le_mul_of_one_le_left (pow_nonneg (scale_pos n).le _) (by norm_num)))

theorem squares_fail : ¬ Distinguishes planted (signedCount square) := by
  have hne : square.Nonempty := by decide
  apply fails_from_cycle_bounds planted _ scale scale_tendsto
    (b := 1) (B := 1536^4/8) (by norm_num) (by norm_num)
  · exact Eventually.of_forall scale_ge_one
  · refine Eventually.of_forall (fun n => ?_)
    rw [null_mean_signedCount hne, sub_zero, count_mean square (amplitude n) planted rfl,
      square_scaled_moment]
    have hp := pow_nonneg (inv_nonneg.mpr (scale_pos n).le) 17
    calc
      _ ≤ (n:ℝ)^4 * ((1/8:ℝ)*(scale n)⁻¹^17) :=
        mul_le_mul_of_nonneg_right (count_sum_le square) (mul_nonneg (by norm_num) hp)
      _ ≤ (1536 * scale n^8)^4 * ((1/8:ℝ)*(scale n)⁻¹^17) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (not_too_many_vertices n) _)
          (mul_nonneg (by norm_num) hp)
      _ = _ := by
        rw [mul_pow, ← pow_mul, inv_pow, show 8*4 = 15+17 by decide, pow_add]
        field_simp [ne_of_gt (scale_pos n)]
  · filter_upwards [eventually_blocks] with n h
    rw [one_mul, null_variance_signedCount hne]
    have hg : 4 * blockSize n ≤ n := by
      have hh := enough_for_groups h.1
      omega
    have hcount := count_sum_ge (by decide : support square = univ) hg
    rwa [blockSize_cast, ← pow_mul] at hcount

end GraphonCharacter

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_17202.main) := by
  intro h
  open GraphonCharacter in
  have hreal : FromGraphons planted :=
    uniformMoment_is_graphon dimension amplitude
      (fun n => by rw [abs_of_nonneg (amplitude_nonneg n)]; exact amplitude_le_one n)
  open GraphonCharacter in
  have hpoly : PolynomialDistinguishes planted := ⟨8, witness, witness_degree, witness_distinguishes⟩
  rcases (h _ hreal).1 hpoly with ⟨t, ht, hs⟩ | hs | hs
  · exact GraphonCharacter.stars_fail ht _ _ hs
  · exact GraphonCharacter.triangles_fail _ _ hs
  · exact GraphonCharacter.squares_fail hs

end
