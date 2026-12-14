import OMAStatements.S_oeis_a400474

/-!
The OEIS entry gives the correspondence between interior points and triples of
angles, and Dergiades gives barycentric coordinates for prescribed angles.
After taking angle floors, decreasing their sum to n − 2 enlarges the allowed
set. Every triple of floors of sum n − 2 is realized by vertex angles
π / n times the respective floor plus 2 / 3.

To optimize, cap failures are pairwise disjoint. Smoothing the floors minimizes
these losses, and the balanced case can then be evaluated by inclusion-exclusion.
-/

namespace A400474Reduction

open OMA.S_oeis_a400474

/-- Express the geometric maximum as a maximum over integer angle floors. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n →
  let count := fun a b c : ℕ =>
    (((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).filter
      (fun ((x, y), z) => 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + a < n ∧ y + b < n ∧ z + c < n)).card
  a n = sSup {m : ℕ | ∃ p q r : ℕ, p + q + r = n - 2 ∧ m = count p q r}

/-- Balancing the three floors of sum n − 2 attains the maximum. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  let count := fun a b c : ℕ =>
    (((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).filter
      (fun ((x, y), z) => 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + a < n ∧ y + b < n ∧ z + c < n)).card
  ∀ p q r : ℕ, p + q + r = n - 2 →
    count p q r ≤ count ((n - 2) / 3) ((n - 2 + 1) / 3) ((n - 2 + 2) / 3)

/-- Evaluate the count at the balanced floors. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n →
  let count := fun a b c : ℕ =>
    (((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).filter
      (fun ((x, y), z) => 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + a < n ∧ y + b < n ∧ z + c < n)).card
  3 * (count ((n - 2) / 3) ((n - 2 + 1) / 3) ((n - 2 + 2) / 3) : ℤ) =
    (n : ℤ) ^ 2 - 4 * n + c n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a400474.main := by
  intro geometry balance evaluate n hn
  have hgeom := geometry n hn
  have hmax := balance n hn
  have hvalue := evaluate n hn
  rw [hgeom]
  convert hvalue using 2
  apply congrArg (fun m : ℕ => (m : ℤ))
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨_, _, _, by omega, rfl⟩
  · rintro m ⟨p, q, r, hsum, rfl⟩
    exact hmax p q r hsum

end A400474Reduction

namespace A400474Coordinates

open scoped RealInnerProductSpace

abbrev Pt := EuclideanSpace ℝ (Fin 2)

def det (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

lemma dot_coords (u v : Pt) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma gram_det (u v : Pt) :
    ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫ = (det u v)^2 := by
  rw [dot_coords, dot_coords, dot_coords]
  unfold det
  ring

lemma sin_angle_norms (u v : Pt) :
    Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) = |det u v| := by
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, gram_det, Real.sqrt_sq_eq_abs]

lemma cot_angle_eq (u v : Pt) :
    Real.cot (InnerProductGeometry.angle u v) = ⟪u, v⟫ / |det u v| := by
  rw [Real.cot_eq_cos_div_sin, ← sin_angle_norms,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  by_cases hw : ‖u‖ * ‖v‖ = 0
  · rcases mul_eq_zero.mp hw with hu | hv
    · simp [norm_eq_zero.mp hu, InnerProductGeometry.angle_zero_left]
    · simp [norm_eq_zero.mp hv, InnerProductGeometry.angle_zero_right]
  · exact (mul_div_mul_right _ _ hw).symm

lemma cot_affine_eq (A P B : Pt) :
    Real.cot (EuclideanGeometry.angle A P B) = ⟪A-P, B-P⟫ / |det (A-P) (B-P)| :=
  cot_angle_eq _ _

lemma bary_det (u v : Pt) (a b c : ℝ) (hs : a + b + c = 1) :
    let w := b • u + c • v
    det (u - w) (v - w) = a * det u v := by
  dsimp only
  have ha : a = 1 - b - c := by linarith
  rw [ha]
  simp only [det, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma bary_dot (u v : Pt) (a b c : ℝ) (hs : a + b + c = 1) :
    let w := b • u + c • v
    a * ⟪u,v⟫ - ⟪u-w,v-w⟫ =
      a * ⟪w,w⟫ + b * ⟪u-w,u-w⟫ + c * ⟪v-w,v-w⟫ := by
  dsimp only
  have ha : a = 1 - b - c := by linarith
  rw [ha]
  simp only [dot_coords, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma cot_difference (u v : Pt) (a b c : ℝ) (hs : a + b + c = 1)
    (ha : 0 < a) (hd : det u v ≠ 0) :
    let w := b • u + c • v
    Real.cot (InnerProductGeometry.angle u v) -
        Real.cot (InnerProductGeometry.angle (u-w) (v-w)) =
      (a * ⟪w,w⟫ + b * ⟪u-w,u-w⟫ + c * ⟪v-w,v-w⟫) / (a * |det u v|) := by
  dsimp only
  rw [cot_angle_eq, cot_angle_eq, bary_det u v a b c hs, abs_mul, abs_of_pos ha,
    ← bary_dot u v a b c hs]
  field_simp [ha.ne', abs_ne_zero.mpr hd]

lemma angle_mem_of_det_ne (u v : Pt) (h : det u v ≠ 0) :
    InnerProductGeometry.angle u v ∈ Set.Ioo 0 Real.pi := by
  have hsin : 0 < Real.sin (InnerProductGeometry.angle u v) := by
    by_contra! hle
    have hnon := mul_nonpos_of_nonpos_of_nonneg hle (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    rw [sin_angle_norms] at hnon
    exact (not_lt_of_ge hnon) (abs_pos.mpr h)
  refine ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg u v) ?_,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi u v) ?_⟩
  · intro hz
    rw [← hz, Real.sin_zero] at hsin
    exact (lt_irrefl 0) hsin
  · intro hz
    rw [hz, Real.sin_pi] at hsin
    exact (lt_irrefl 0) hsin

lemma cot_strictAnti : StrictAntiOn Real.cot (Set.Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    div_lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
      (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  have hs : 0 < Real.sin (y - x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1, hy.2])
  rw [Real.sin_sub] at hs
  linarith

lemma bary_shift (A B C P : Pt) (a b c : ℝ) (hs : a+b+c=1)
    (hp : P = a • A + b • B + c • C) : P-A = b • (B-A) + c • (C-A) := by
  have ha : a = 1-b-c := by linarith
  rw [hp, ha]
  module

lemma affine_angle_split (A B C P : Pt) (b c : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hP : P ≠ A)
    (hp : P-A = b • (B-A) + c • (C-A)) :
    EuclideanGeometry.angle B A C = EuclideanGeometry.angle B A P + EuclideanGeometry.angle P A C := by
  change InnerProductGeometry.angle (B-A) (C-A) =
    InnerProductGeometry.angle (B-A) (P-A) + InnerProductGeometry.angle (P-A) (C-A)
  apply InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span (sub_ne_zero.mpr hP)
  rw [Submodule.mem_span_pair]
  refine ⟨⟨b,hb⟩, ⟨c,hc⟩, ?_⟩
  change b • (B-A) + c • (C-A) = P-A
  exact hp.symm

lemma angles_around_barycenter (A B C P : Pt) (a b c : ℝ) (hs : a+b+c=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : B ≠ A) (hbc : C ≠ B) (hca : A ≠ C)
    (hpa : P ≠ A) (hpb : P ≠ B) (hpc : P ≠ C)
    (hp : P = a • A + b • B + c • C) :
    EuclideanGeometry.angle A P B + EuclideanGeometry.angle B P C +
      EuclideanGeometry.angle C P A = 2 * Real.pi := by
  have hA := affine_angle_split A C B P c b hc hb hpa
    (bary_shift A C B P a c b (by linarith) (by simpa [add_assoc, add_comm, add_left_comm] using hp))
  have hB := affine_angle_split B A C P a c ha hc hpb
    (bary_shift B A C P b a c (by linarith) (by simpa [add_assoc, add_comm, add_left_comm] using hp))
  have hC := affine_angle_split C B A P b a hb ha hpc
    (bary_shift C B A P c b a (by linarith) (by simpa [add_assoc, add_comm, add_left_comm] using hp))
  have hABC := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hab
  have hABP := EuclideanGeometry.angle_add_angle_add_angle_eq_pi P hab
  have hBCP := EuclideanGeometry.angle_add_angle_add_angle_eq_pi P hbc
  have hCAP := EuclideanGeometry.angle_add_angle_add_angle_eq_pi P hca
  rw [EuclideanGeometry.angle_comm B P A] at hABP
  rw [EuclideanGeometry.angle_comm C P B] at hBCP
  rw [EuclideanGeometry.angle_comm A P C] at hCAP
  linarith only [hA,hB,hC,hABC,hABP,hBCP,hCAP]

lemma triangle_det_rotate (A B C : Pt) :
    det (C-B) (A-B) = det (B-A) (C-A) := by
  simp only [det, PiLp.sub_apply]
  ring

lemma triangle_det_ne {A B C : Pt} (h : AffineIndependent ℝ ![A,B,C]) :
    det (B-A) (C-A) ≠ 0 := by
  have hn := affineIndependent_iff_not_collinear_set.mp h
  have hn' : ¬Collinear ℝ ({B,A,C} : Set Pt) := by simpa [Set.insert_comm B A] using hn
  have hsin := EuclideanGeometry.sin_pos_of_not_collinear hn'
  have hb : B ≠ A := (ne₁₂_of_not_collinear hn).symm
  have hc : C ≠ A := (ne₁₃_of_not_collinear hn).symm
  have hp : 0 < Real.sin (InnerProductGeometry.angle (B-A) (C-A)) * (‖B-A‖ * ‖C-A‖) :=
    mul_pos hsin (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hb))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hc)))
  rwa [sin_angle_norms, abs_pos] at hp

private lemma abs_vec_neg (u v : Pt) : ⟪-u,-v⟫ = ⟪u,v⟫ := by simp

lemma cot_diff_vertex (A B C P : Pt) (a b c : ℝ)
    (hs : a+b+c=1) (ha : 0 < a) (hd : det (B-A) (C-A) ≠ 0)
    (hp : P = a • A + b • B + c • C) :
    Real.cot (EuclideanGeometry.angle B A C) - Real.cot (EuclideanGeometry.angle B P C) =
      (a * ⟪A-P,A-P⟫ + b * ⟪B-P,B-P⟫ + c * ⟪C-P,C-P⟫) / (a * |det (B-A) (C-A)|) := by
  have hh := cot_difference (B-A) (C-A) a b c hs ha hd
  dsimp only at hh
  rw [← bary_shift A B C P a b c hs hp] at hh
  have hA : P-A = -(A-P) := by abel
  have hB : (B-A)-(P-A) = B-P := by abel
  have hC : (C-A)-(P-A) = C-P := by abel
  rw [hB, hC, hA, abs_vec_neg] at hh
  exact hh

private noncomputable def triBasis {A B C : Pt} (h : AffineIndependent ℝ ![A,B,C]) :
    AffineBasis (Fin 3) ℝ Pt :=
  ⟨![A,B,C], h, h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

private lemma triBasis_range {A B C : Pt} (h : AffineIndependent ℝ ![A,B,C]) :
    Set.range (triBasis h) = {A,B,C} := by
  change Set.range ![A,B,C] = {A,B,C}
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

lemma interior_bary {A B C P : Pt} (h : AffineIndependent ℝ ![A,B,C]) :
    P ∈ interior (convexHull ℝ {A,B,C}) ↔
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c=1 ∧ P = a • A + b • B + c • C := by
  let t := triBasis h
  rw [← triBasis_range h, (triBasis h).interior_convexHull]
  change (∀ i, 0 < t.coord i P) ↔ _
  constructor
  · intro hP
    refine ⟨t.coord 0 P, t.coord 1 P, t.coord 2 P, hP 0, hP 1, hP 2, ?_, ?_⟩
    · simpa only [Fin.sum_univ_three] using t.sum_coord_apply_eq_one P
    · have ht := t.linear_combination_coord_eq_self P
      rw [Fin.sum_univ_three] at ht
      exact ht.symm
  · rintro ⟨a,b,c,ha,hb,hc,hs,hP⟩ i
    let w : Fin 3 → ℝ := ![a,b,c]
    have hws : ∑ j, w j = 1 := by
      rw [Fin.sum_univ_three]
      exact hs
    have hP' : P = Finset.univ.affineCombination ℝ t w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hws, Fin.sum_univ_three]
      exact hP
    rw [hP', t.coord_apply_combination_of_mem (Finset.mem_univ i) hws]
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

lemma bary_det_vertex (A B C P : Pt) (a b c : ℝ)
    (hs : a+b+c=1) (hp : P = a • A + b • B + c • C) :
    det (B-P) (C-P) = a * det (B-A) (C-A) := by
  have hh := bary_det (B-A) (C-A) a b c hs
  dsimp only at hh
  rw [← bary_shift A B C P a b c hs hp] at hh
  have hB : (B-A)-(P-A) = B-P := by abel
  have hC : (C-A)-(P-A) = C-P := by abel
  rwa [hB, hC] at hh

noncomputable def vertexAngles (A B C : Pt) : ℝ × ℝ × ℝ :=
  (EuclideanGeometry.angle B A C, EuclideanGeometry.angle C B A, EuclideanGeometry.angle A C B)

noncomputable def pointAngles (A B C P : Pt) : ℝ × ℝ × ℝ :=
  (EuclideanGeometry.angle B P C, EuclideanGeometry.angle C P A, EuclideanGeometry.angle A P B)

def angleTriples (A B C : Pt) : Set (ℝ × ℝ × ℝ) :=
  {t | (vertexAngles A B C).1 < t.1 ∧ (vertexAngles A B C).2.1 < t.2.1 ∧
    (vertexAngles A B C).2.2 < t.2.2 ∧ t.1 < Real.pi ∧ t.2.1 < Real.pi ∧ t.2.2 < Real.pi ∧
    t.1 + t.2.1 + t.2.2 = 2 * Real.pi}

lemma vertex_angles_mem {A B C : Pt} (h : AffineIndependent ℝ ![A,B,C]) :
    let x := vertexAngles A B C
    x.1 ∈ Set.Ioo 0 Real.pi ∧ x.2.1 ∈ Set.Ioo 0 Real.pi ∧ x.2.2 ∈ Set.Ioo 0 Real.pi := by
  have hd := triangle_det_ne h
  have hdb := triangle_det_rotate A B C
  have hdc := triangle_det_rotate B C A
  exact ⟨angle_mem_of_det_ne _ _ hd, angle_mem_of_det_ne _ _ (hdb ▸ hd),
    angle_mem_of_det_ne _ _ (hdc ▸ hdb ▸ hd)⟩

lemma bary_properties {A B C P : Pt} (h : AffineIndependent ℝ ![A,B,C]) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a+b+c=1)
    (hp : P = a • A + b • B + c • C) :
    let x := vertexAngles A B C
    let t := pointAngles A B C P
    t ∈ angleTriples A B C ∧ ∃ K : ℝ, 0 < K ∧
      Real.cot x.1 - Real.cot t.1 = K / a ∧
      Real.cot x.2.1 - Real.cot t.2.1 = K / b ∧
      Real.cot x.2.2 - Real.cot t.2.2 = K / c := by
  dsimp only
  have hd := triangle_det_ne h
  have hdb := triangle_det_rotate A B C
  have hdc := triangle_det_rotate B C A
  have hpB : P = b • B + c • C + a • A := by simpa [add_assoc, add_comm, add_left_comm] using hp
  have hpC : P = c • C + a • A + b • B := by simpa [add_assoc, add_comm, add_left_comm] using hp
  have hdA' := bary_det_vertex A B C P a b c hs hp
  have hdB' := bary_det_vertex B C A P b c a (by linarith) hpB
  have hdC' := bary_det_vertex C A B P c a b (by linarith) hpC
  have hda0 : det (B-P) (C-P) ≠ 0 := by rw [hdA']; exact mul_ne_zero ha.ne' hd
  have hdb0 : det (C-P) (A-P) ≠ 0 := by rw [hdB', hdb]; exact mul_ne_zero hb.ne' hd
  have hdc0 : det (A-P) (B-P) ≠ 0 := by rw [hdC', hdc, hdb]; exact mul_ne_zero hc.ne' hd
  have hpa : P ≠ A := by intro he; simp [he, det] at hdb0
  have hpb : P ≠ B := by intro he; simp [he, det] at hda0
  have hpc : P ≠ C := by intro he; simp [he, det] at hda0
  have hn := affineIndependent_iff_not_collinear_set.mp h
  have hsum := angles_around_barycenter A B C P a b c hs ha.le hb.le hc.le
    (ne₁₂_of_not_collinear hn).symm (ne₂₃_of_not_collinear hn).symm
    (ne₁₃_of_not_collinear hn) hpa hpb hpc hp
  obtain ⟨haI,hbI,hcI⟩ := vertex_angles_mem h
  have hta : (pointAngles A B C P).1 ∈ Set.Ioo 0 Real.pi := angle_mem_of_det_ne _ _ hda0
  have htb : (pointAngles A B C P).2.1 ∈ Set.Ioo 0 Real.pi := angle_mem_of_det_ne _ _ hdb0
  have htc : (pointAngles A B C P).2.2 ∈ Set.Ioo 0 Real.pi := angle_mem_of_det_ne _ _ hdc0
  let W := a * ⟪A-P,A-P⟫ + b * ⟪B-P,B-P⟫ + c * ⟪C-P,C-P⟫
  let D := |det (B-A) (C-A)|
  have hD : 0 < D := abs_pos.mpr hd
  have hW : 0 < W := by
    dsimp only [W]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hapos : 0 < a * ‖A-P‖^2 := mul_pos ha (sq_pos_of_ne_zero (by
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpa.symm)))
    have hbpos : 0 ≤ b * ‖B-P‖^2 := mul_nonneg hb.le (sq_nonneg _)
    have hcpos : 0 ≤ c * ‖C-P‖^2 := mul_nonneg hc.le (sq_nonneg _)
    linarith
  have h1 : Real.cot (vertexAngles A B C).1 - Real.cot (pointAngles A B C P).1 = (W / D) / a := by
    change Real.cot (EuclideanGeometry.angle B A C) - Real.cot (EuclideanGeometry.angle B P C) = _
    rw [cot_diff_vertex A B C P a b c hs ha hd hp, div_div, mul_comm D]
  have h2 : Real.cot (vertexAngles A B C).2.1 - Real.cot (pointAngles A B C P).2.1 = (W / D) / b := by
    change Real.cot (EuclideanGeometry.angle C B A) - Real.cot (EuclideanGeometry.angle C P A) = _
    rw [cot_diff_vertex B C A P b c a (by linarith) hb (by rwa [hdb]) hpB, div_div, hdb]
    congr 1 <;> dsimp only [W,D] <;> ring
  have h3 : Real.cot (vertexAngles A B C).2.2 - Real.cot (pointAngles A B C P).2.2 = (W / D) / c := by
    change Real.cot (EuclideanGeometry.angle A C B) - Real.cot (EuclideanGeometry.angle A P B) = _
    rw [cot_diff_vertex C A B P c a b (by linarith) hc (by rwa [hdc, hdb]) hpC,
      div_div, hdc, hdb]
    congr 1 <;> dsimp only [W,D] <;> ring
  have hK : 0 < W / D := div_pos hW hD
  refine ⟨⟨?_,?_,?_,hta.2,htb.2,htc.2,?_⟩, W / D, hK, h1, h2, h3⟩
  · exact (StrictAntiOn.lt_iff_gt cot_strictAnti hta haI).mp (sub_pos.mp (h1 ▸ div_pos hK ha))
  · exact (StrictAntiOn.lt_iff_gt cot_strictAnti htb hbI).mp (sub_pos.mp (h2 ▸ div_pos hK hb))
  · exact (StrictAntiOn.lt_iff_gt cot_strictAnti htc hcI).mp (sub_pos.mp (h3 ▸ div_pos hK hc))
  · change EuclideanGeometry.angle B P C + EuclideanGeometry.angle C P A +
      EuclideanGeometry.angle A P B = _
    linarith

private lemma equal_angles_of_scale {A B C : Pt} (h : AffineIndependent ℝ ![A,B,C])
    {u v : ℝ × ℝ × ℝ} (hu : u ∈ angleTriples A B C) (hv : v ∈ angleTriples A B C)
    (k : ℝ) (h1 : (vertexAngles A B C).1.cot - u.1.cot =
      k * ((vertexAngles A B C).1.cot - v.1.cot))
    (h2 : (vertexAngles A B C).2.1.cot - u.2.1.cot =
      k * ((vertexAngles A B C).2.1.cot - v.2.1.cot))
    (h3 : (vertexAngles A B C).2.2.cot - u.2.2.cot =
      k * ((vertexAngles A B C).2.2.cot - v.2.2.cot)) :
    u = v := by
  obtain ⟨hA,hB,hC⟩ := vertex_angles_mem h
  obtain ⟨hu1,hu2,hu3,hu4,hu5,hu6,hu7⟩ := hu
  obtain ⟨hv1,hv2,hv3,hv4,hv5,hv6,hv7⟩ := hv
  have ua : u.1 ∈ Set.Ioo 0 Real.pi := ⟨hA.1.trans hu1, hu4⟩
  have ub : u.2.1 ∈ Set.Ioo 0 Real.pi := ⟨hB.1.trans hu2, hu5⟩
  have uc : u.2.2 ∈ Set.Ioo 0 Real.pi := ⟨hC.1.trans hu3, hu6⟩
  have va : v.1 ∈ Set.Ioo 0 Real.pi := ⟨hA.1.trans hv1, hv4⟩
  have vb : v.2.1 ∈ Set.Ioo 0 Real.pi := ⟨hB.1.trans hv2, hv5⟩
  have vc : v.2.2 ∈ Set.Ioo 0 Real.pi := ⟨hC.1.trans hv3, hv6⟩
  have da := sub_pos.mpr (cot_strictAnti hA va hv1)
  have db := sub_pos.mpr (cot_strictAnti hB vb hv2)
  have dc := sub_pos.mpr (cot_strictAnti hC vc hv3)
  rcases lt_trichotomy k 1 with hk | rfl | hk
  · have hl {x u' v' : ℝ} (hi : u' ∈ Set.Ioo 0 Real.pi) (hj : v' ∈ Set.Ioo 0 Real.pi)
        (hd : 0 < x.cot - v'.cot) (he : x.cot - u'.cot = k * (x.cot - v'.cot)) : u' < v' := by
      apply (StrictAntiOn.lt_iff_gt cot_strictAnti hj hi).mp
      have hh := mul_lt_mul_of_pos_right hk hd
      rw [one_mul, ← he] at hh
      linarith
    linarith only [hu7, hv7, hl ua va da h1, hl ub vb db h2, hl uc vc dc h3]
  · have he {x u' v' : ℝ} (hi : u' ∈ Set.Ioo 0 Real.pi) (hj : v' ∈ Set.Ioo 0 Real.pi)
        (he : x.cot - u'.cot = 1 * (x.cot - v'.cot)) : u' = v' :=
      ((StrictAntiOn.eq_iff_eq cot_strictAnti hi hj).mp (by linarith)).symm
    exact Prod.ext (he ua va h1) (Prod.ext (he ub vb h2) (he uc vc h3))
  · have hl {x u' v' : ℝ} (hi : u' ∈ Set.Ioo 0 Real.pi) (hj : v' ∈ Set.Ioo 0 Real.pi)
        (hd : 0 < x.cot - v'.cot) (he : x.cot - u'.cot = k * (x.cot - v'.cot)) : v' < u' := by
      apply (StrictAntiOn.lt_iff_gt cot_strictAnti hi hj).mp
      have hh := mul_lt_mul_of_pos_right hk hd
      rw [one_mul, ← he] at hh
      linarith
    linarith only [hu7, hv7, hl ua va da h1, hl ub vb db h2, hl uc vc dc h3]

/-- The three opposite angles at a point of the open triangle determine that point,
and every triple satisfying the corresponding strict bounds occurs. -/
theorem interior_angles_bijOn {A B C : Pt} (h : AffineIndependent ℝ ![A,B,C]) :
    Set.BijOn (pointAngles A B C) (interior (convexHull ℝ {A,B,C})) (angleTriples A B C) := by
  refine ⟨?_,?_,?_⟩
  · intro P hP
    obtain ⟨a,b,c,ha,hb,hc,hs,hp⟩ := (interior_bary h).mp hP
    exact (bary_properties h a b c ha hb hc hs hp).1
  · intro P hP Q hQ he
    obtain ⟨a,b,c,ha,hb,hc,hs,hp⟩ := (interior_bary h).mp hP
    obtain ⟨d,e,f,hd,he',hf,hs',hq⟩ := (interior_bary h).mp hQ
    obtain ⟨_,K,hK,h1,h2,h3⟩ := bary_properties h a b c ha hb hc hs hp
    obtain ⟨_,L,hL,h1',h2',h3'⟩ := bary_properties h d e f hd he' hf hs' hq
    rw [he] at h1 h2 h3
    have hda := (div_eq_div_iff ha.ne' hd.ne').mp (h1.symm.trans h1')
    have heb := (div_eq_div_iff hb.ne' he'.ne').mp (h2.symm.trans h2')
    have hfc := (div_eq_div_iff hc.ne' hf.ne').mp (h3.symm.trans h3')
    have hKL : K = L := by
      calc
        K = K * (d+e+f) := by rw [hs', mul_one]
        _ = L * (a+b+c) := by rw [mul_add, mul_add, mul_add, mul_add, hda, heb, hfc]
        _ = L := by rw [hs,mul_one]
    rw [hKL] at hda heb hfc
    rw [hp, hq, (mul_left_cancel₀ hL.ne' hda).symm,
      (mul_left_cancel₀ hL.ne' heb).symm, (mul_left_cancel₀ hL.ne' hfc).symm]
  · intro t ht
    obtain ⟨hA,hB,hC⟩ := vertex_angles_mem h
    obtain ⟨htA,htB,htC,htA',htB',htC',htsum⟩ := ht
    let d := (vertexAngles A B C).1.cot - t.1.cot
    let e := (vertexAngles A B C).2.1.cot - t.2.1.cot
    let f := (vertexAngles A B C).2.2.cot - t.2.2.cot
    have hd : 0 < d := sub_pos.mpr (cot_strictAnti hA ⟨hA.1.trans htA,htA'⟩ htA)
    have he : 0 < e := sub_pos.mpr (cot_strictAnti hB ⟨hB.1.trans htB,htB'⟩ htB)
    have hf : 0 < f := sub_pos.mpr (cot_strictAnti hC ⟨hC.1.trans htC,htC'⟩ htC)
    let Z := d⁻¹ + e⁻¹ + f⁻¹
    have hZ : 0 < Z := add_pos (add_pos (inv_pos.mpr hd) (inv_pos.mpr he)) (inv_pos.mpr hf)
    let a := d⁻¹ / Z
    let b := e⁻¹ / Z
    let c := f⁻¹ / Z
    have ha : 0 < a := div_pos (inv_pos.mpr hd) hZ
    have hb : 0 < b := div_pos (inv_pos.mpr he) hZ
    have hc : 0 < c := div_pos (inv_pos.mpr hf) hZ
    have hs : a+b+c=1 := by
      dsimp only [a,b,c]
      rw [← add_div, ← add_div]
      exact div_self hZ.ne'
    let P := a • A + b • B + c • C
    refine ⟨P, (interior_bary h).mpr ⟨a,b,c,ha,hb,hc,hs,rfl⟩, ?_⟩
    obtain ⟨hP,K,hK,h1,h2,h3⟩ := bary_properties h a b c ha hb hc hs (P := P) rfl
    apply equal_angles_of_scale h hP ⟨htA,htB,htC,htA',htB',htC',htsum⟩ (K * Z)
    · rw [h1]
      change K / (d⁻¹ / Z) = K * Z * d
      rw [div_div_eq_mul_div, div_inv_eq_mul]
    · rw [h2]
      change K / (e⁻¹ / Z) = K * Z * e
      rw [div_div_eq_mul_div, div_inv_eq_mul]
    · rw [h3]
      change K / (f⁻¹ / Z) = K * Z * f
      rw [div_div_eq_mul_div, div_inv_eq_mul]

theorem interior_angles_bijOn_left {A B C : Pt} (h : AffineIndependent ℝ ![A,B,C]) :
    Set.BijOn (fun P => ((EuclideanGeometry.angle B P C, EuclideanGeometry.angle C P A),
      EuclideanGeometry.angle A P B)) (interior (convexHull ℝ {A,B,C}))
      {t : (ℝ × ℝ) × ℝ | EuclideanGeometry.angle B A C < t.1.1 ∧
        EuclideanGeometry.angle C B A < t.1.2 ∧ EuclideanGeometry.angle A C B < t.2 ∧
        t.1.1 < Real.pi ∧ t.1.2 < Real.pi ∧ t.2 < Real.pi ∧
        t.1.1 + t.1.2 + t.2 = 2 * Real.pi} := by
  have hb := interior_angles_bijOn h
  refine ⟨?_,?_,?_⟩
  · exact hb.mapsTo
  · intro P hP Q hQ he
    exact hb.injOn hP hQ (congrArg (fun t : (ℝ × ℝ) × ℝ => (t.1.1,t.1.2,t.2)) he)
  · rintro ⟨⟨x,y⟩,z⟩ ht
    obtain ⟨P,hP,hh⟩ := hb.surjOn (show (x,y,z) ∈ angleTriples A B C from ht)
    exact ⟨P,hP,congrArg (fun t : ℝ × ℝ × ℝ => ((t.1,t.2.1),t.2.2)) hh⟩

end A400474Coordinates

namespace A400474Triangle

open scoped RealInnerProductSpace
open EuclideanGeometry
open Real

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def vec (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] private lemma vec_first (x y : ℝ) : vec x y 0 = x := rfl
@[simp] private lemma vec_second (x y : ℝ) : vec x y 1 = y := rfl

private lemma vec_norm_sq (x y : ℝ) : ‖vec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

private lemma vec_inner (x y u v : ℝ) :
    ⟪vec x y, vec u v⟫ = x * u + y * v := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, vec]
  ring

private lemma base_angle (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (θ : ℝ) (hθ : θ ∈ Set.Icc 0 π) :
    InnerProductGeometry.angle (vec ε 0) (vec (ε * cos θ) (sin θ)) = θ := by
  have he : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hn₁ : ‖vec ε 0‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [vec_norm_sq, he]
    norm_num
  have hn₂ : ‖vec (ε * cos θ) (sin θ)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [vec_norm_sq, mul_pow, he, one_mul, add_comm, sin_sq_add_cos_sq]
    norm_num
  apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
    InnerProductGeometry.angle_le_pi _ _⟩ hθ
  rw [InnerProductGeometry.cos_angle, vec_inner, hn₁, hn₂]
  simp only [zero_mul, add_zero, mul_one, div_one]
  linear_combination cos θ * he

/-- Any three strictly positive real angles with sum π are the three
vertex angles of an affinely independent Euclidean triangle. -/
theorem exists_triangle (α β γ : ℝ) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ)
    (hs : α + β + γ = π) :
    ∃ A B C : Plane, AffineIndependent ℝ ![A, B, C] ∧
      angle B A C = α ∧ angle A B C = β ∧ angle B C A = γ := by
  have haalt : α < π := by linarith
  have hblt : β < π := by linarith
  have hab : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hasin : 0 < sin α := sin_pos_of_pos_of_lt_pi ha haalt
  have hbsin : 0 < sin β := sin_pos_of_pos_of_lt_pi hb hblt
  let A : Plane := 0
  let B := vec 1 0
  let t := sin β / sin (α + β)
  let s := sin α / sin (α + β)
  let U := vec (cos α) (sin α)
  let W := vec (-(cos β)) (sin β)
  let C := t • U
  have ht : 0 < t := div_pos hbsin hab
  have hs' : 0 < s := div_pos hasin hab
  have sides : C - B = s • W := by
    ext i
    fin_cases i
    · change t * cos α - 1 = s * -cos β
      dsimp [t, s]
      field_simp [hab.ne']
      rw [sin_add]
      ring
    · change t * sin α - 0 = s * sin β
      dsimp [t, s]
      ring
  have angleA : angle B A C = α := by
    change InnerProductGeometry.angle (B - 0) (C - 0) = α
    rw [sub_zero, sub_zero, show C = t • U from rfl,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht]
    simpa [B, U] using base_angle 1 (Or.inl rfl) α ⟨ha.le, haalt.le⟩
  have angleB : angle A B C = β := by
    change InnerProductGeometry.angle (0 - B) (C - B) = β
    have hbase : 0 - B = vec (-1) 0 := by
      ext i
      fin_cases i <;> norm_num [B]
    rw [sides, InnerProductGeometry.angle_smul_right_of_pos _ _ hs', hbase]
    simpa [W] using base_angle (-1) (Or.inr rfl) β ⟨hb.le, hblt.le⟩
  have hbA : B ≠ A := by
    intro h
    have hcoord := congrArg (fun p : Plane => p 0) h
    norm_num [A, B] at hcoord
  have hcA : C ≠ A := by
    intro h
    have hcoord := congrArg (fun p : Plane => p 1) h
    change t * sin α = 0 at hcoord
    exact (mul_pos ht hasin).ne' hcoord
  have hcol : ¬ Collinear ℝ ({B, A, C} : Set Plane) := by
    intro h
    rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.mp h with h | h | h | h
    · exact hbA h
    · exact hcA h
    · linarith
    · linarith
  have hind : AffineIndependent ℝ ![A, B, C] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    simpa only [Set.insert_comm] using hcol
  refine ⟨A, B, C, hind, angleA, angleB, ?_⟩
  have hangles := angle_add_angle_add_angle_eq_pi C hbA
  rw [angle_comm C A B] at hangles
  linarith

end A400474Triangle

namespace A400474Geometry

open OMA.S_oeis_a400474

private def capCount (n p q r : ℕ) : ℕ :=
  (((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).filter
    (fun ((x, y), z) => 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + p < n ∧ y + q < n ∧ z + r < n)).card

private theorem capCount_le (n p q r p' q' r' : ℕ)
    (hp : p' ≤ p) (hq : q' ≤ q) (hr : r' ≤ r) :
    capCount n p q r ≤ capCount n p' q' r' := by
  apply Finset.card_le_card
  rintro ⟨⟨x, y⟩, z⟩ h
  simp only [Finset.mem_filter] at h ⊢
  obtain ⟨hmem, hx, hy, hz, hsum, hxy, hyz, hzx, hxp, hyq, hzr⟩ := h
  exact ⟨hmem, hx, hy, hz, hsum, hxy, hyz, hzx, by omega, by omega, by omega⟩

private theorem trimFloors (s p q r : ℕ) (hs : s ≤ p + q + r) :
    ∃ p' ≤ p, ∃ q' ≤ q, ∃ r' ≤ r, p' + q' + r' = s := by
  refine ⟨min p s, min_le_left .., min q (s - min p s), min_le_left ..,
    s - min p s - min q (s - min p s), ?_, ?_⟩
  · omega
  · omega

/-- Once the cap count and realization are known for triangles, their supremum
is exactly the supremum over floors that sum to n − 2. -/
theorem geometrySup
    (hcounts : ∀ (n : ℕ), 3 ≤ n → ∀ (A B C : Pt), AffineIndependent ℝ ![A, B, C] →
      ∃ p q r : ℕ, n - 2 ≤ p + q + r ∧ cnt n A B C = capCount n p q r)
    (hrealize : ∀ (n p q r : ℕ), 3 ≤ n → p + q + r = n - 2 →
      ∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ cnt n A B C = capCount n p q r) :
    A400474Reduction.H1 := by
  intro n hn
  change sSup {m : ℕ | ∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ m = cnt n A B C} =
    sSup {m : ℕ | ∃ p q r : ℕ, p + q + r = n - 2 ∧ m = capCount n p q r}
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro m ⟨A, B, C, hi, rfl⟩
    obtain ⟨p, q, r, hsum, heq⟩ := hcounts n hn A B C hi
    obtain ⟨p', hp, q', hq, r', hr, hsum'⟩ := trimFloors (n - 2) p q r hsum
    rw [heq]
    exact ⟨capCount n p' q' r', ⟨p', q', r', hsum', rfl⟩, capCount_le n p q r p' q' r' hp hq hr⟩
  · rintro m ⟨p, q, r, hsum, rfl⟩
    obtain ⟨A, B, C, hi, heq⟩ := hrealize n p q r hn hsum
    exact ⟨cnt n A B C, ⟨A, B, C, hi, rfl⟩, heq.ge⟩

/-- The sum of three natural floors can fall short of an integral sum by at most two. -/
theorem floors_sum_lower {n : ℕ} {u v w : ℝ} (hsum : u + v + w = n) :
    n - 2 ≤ ⌊u⌋₊ + ⌊v⌋₊ + ⌊w⌋₊ := by
  have h : (n : ℝ) < (⌊u⌋₊ + ⌊v⌋₊ + ⌊w⌋₊ + 3 : ℕ) := by
    push_cast
    linarith [Nat.lt_floor_add_one u, Nat.lt_floor_add_one v, Nat.lt_floor_add_one w]
  exact_mod_cast (show n - 2 ≤ ⌊u⌋₊ + ⌊v⌋₊ + ⌊w⌋₊ by
    have h' : n < ⌊u⌋₊ + ⌊v⌋₊ + ⌊w⌋₊ + 3 := by exact_mod_cast h
    omega)

/-- Every nonnegative triple of floors with sum n − 2 has positive representatives
with sum n. -/
theorem floor_representatives (n p q r : ℕ) (hn : 3 ≤ n) (hsum : p + q + r = n - 2) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = n ∧
      ⌊u⌋₊ = p ∧ ⌊v⌋₊ = q ∧ ⌊w⌋₊ = r := by
  have hsum' : (p : ℝ) + q + r + 2 = n := by
    exact_mod_cast (show p + q + r + 2 = n by omega)
  have of_floor (d : ℕ) : ⌊(d : ℝ) + 2 / 3⌋₊ = d :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  refine ⟨p + 2 / 3, q + 2 / 3, r + 2 / 3,
    by positivity, by positivity, by positivity, by linarith, of_floor p, of_floor q, of_floor r⟩

open EuclideanGeometry

private noncomputable def pointAngles (A B C P : Pt) : (ℝ × ℝ) × ℝ :=
  ((angle B P C, angle C P A), angle A P B)

private def angleDomain (A B C : Pt) : Set ((ℝ × ℝ) × ℝ) :=
  { t | angle B A C < t.1.1 ∧ angle C B A < t.1.2 ∧ angle A C B < t.2 ∧
    t.1.1 < Real.pi ∧ t.1.2 < Real.pi ∧ t.2 < Real.pi ∧
    t.1.1 + t.1.2 + t.2 = 2 * Real.pi }

private def capSet (n p q r : ℕ) : Set ((ℕ × ℕ) × ℕ) :=
  ↑(((Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n).filter
    (fun ((x, y), z) => 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + p < n ∧ y + q < n ∧ z + r < n))

private theorem mem_capSet {n p q r x y z : ℕ} :
    ((x, y), z) ∈ capSet n p q r ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + p < n ∧ y + q < n ∧ z + r < n := by
  simp only [capSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨hx, hy, hz, hsum, hxy, hyz, hzx, hxp, hyq, hzr⟩ := h
    exact ⟨⟨by omega, by omega⟩, by omega⟩

private noncomputable def ofIndices (n : ℕ) (t : (ℕ × ℕ) × ℕ) : (ℝ × ℝ) × ℝ :=
  (((n - (t.1.1 : ℝ)) * Real.pi / n, (n - (t.1.2 : ℝ)) * Real.pi / n),
    (n - (t.2 : ℝ)) * Real.pi / n)

private theorem ofIndices_injective {n : ℕ} (hn : 0 < n) : Function.Injective (ofIndices n) := by
  have coeff : (0 : ℝ) < Real.pi / n := div_pos Real.pi_pos (by exact_mod_cast hn)
  rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ heq
  have h1 := congrArg (fun t : (ℝ × ℝ) × ℝ => t.1.1) heq
  have h2 := congrArg (fun t : (ℝ × ℝ) × ℝ => t.1.2) heq
  have h3 := congrArg (fun t : (ℝ × ℝ) × ℝ => t.2) heq
  simp only [ofIndices, mul_div_assoc] at h1 h2 h3
  have cancel {a b : ℕ} (h : ((n : ℝ) - a) * (Real.pi / n) =
      ((n : ℝ) - b) * (Real.pi / n)) : a = b := by
    have e : (a : ℝ) = b := sub_right_injective (mul_right_cancel₀ coeff.ne' h)
    exact_mod_cast e
  simp only [Prod.mk.injEq]
  exact ⟨⟨cancel h1, cancel h2⟩, cancel h3⟩

private theorem index_bounds {n i : ℕ} {a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    (a < i * Real.pi / n ∧ (i : ℝ) * Real.pi / n < Real.pi) ↔
      ⌊(n : ℝ) * a / Real.pi⌋₊ < i ∧ i < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_lt (by positivity), div_lt_iff₀ Real.pi_pos,
    lt_div_iff₀ hn', div_lt_iff₀ hn', mul_comm a, mul_comm Real.pi (n : ℝ),
    mul_lt_mul_iff_left₀ Real.pi_pos]
  norm_cast

private theorem index_sub {n i : ℕ} (hi : i ≤ n) :
    (n - ((n - i : ℕ) : ℝ)) * Real.pi / n = i * Real.pi / n := by
  rw [Nat.cast_sub hi]
  ring

private theorem index_sum {n i j k : ℕ} (hn : 0 < n) :
    (i : ℝ) * Real.pi / n + j * Real.pi / n + k * Real.pi / n = 2 * Real.pi ↔ i + j + k = 2 * n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have aux : ((i : ℝ) + j + k) * (Real.pi / n) =
      (i : ℝ) * Real.pi / n + j * Real.pi / n + k * Real.pi / n := by ring
  have aux' : (2 * (n : ℝ)) * (Real.pi / n) = 2 * Real.pi := by field_simp
  have hp : Real.pi / (n : ℝ) ≠ 0 := (div_pos Real.pi_pos (by exact_mod_cast hn)).ne'
  rw [← aux, ← aux', mul_left_inj' hp]
  norm_cast

private theorem image_subset_angles {n : ℕ} (hn : 0 < n) (A B C : Pt) :
    ofIndices n '' capSet n ⌊(n : ℝ) * angle B A C / Real.pi⌋₊
      ⌊(n : ℝ) * angle C B A / Real.pi⌋₊ ⌊(n : ℝ) * angle A C B / Real.pi⌋₊ ⊆
        angleDomain A B C := by
  rintro _ ⟨⟨⟨x, y⟩, z⟩, hmem, rfl⟩
  obtain ⟨hx, hy, hz, hsum, hxy, hyz, hzx, hpx, hqy, hrz⟩ := mem_capSet.mp hmem
  have hx' : x ≤ n := by omega
  have hy' : y ≤ n := by omega
  have hz' : z ≤ n := by omega
  have ax := (index_bounds hn (angle_nonneg B A C) (i := n - x)).mpr ⟨by omega, by omega⟩
  have ay := (index_bounds hn (angle_nonneg C B A) (i := n - y)).mpr ⟨by omega, by omega⟩
  have az := (index_bounds hn (angle_nonneg A C B) (i := n - z)).mpr ⟨by omega, by omega⟩
  have hs := (index_sum hn (i := n - x) (j := n - y) (k := n - z)).mpr (by omega)
  simp only [ofIndices, angleDomain, Set.mem_ofPred_eq, ← Nat.cast_sub hx', ← Nat.cast_sub hy',
    ← Nat.cast_sub hz']
  exact ⟨ax.1, ay.1, az.1, ax.2, ay.2, az.2, hs⟩

/-- Carry the angle bijection through the change of coordinates x = n − i. -/
theorem count_from_angles (n : ℕ) (hn : 0 < n) (A B C : Pt)
    (hgeom : Set.BijOn (pointAngles A B C) (interior (convexHull ℝ {A, B, C}))
      (angleDomain A B C)) :
    cnt n A B C = capCount n ⌊(n : ℝ) * angle B A C / Real.pi⌋₊
      ⌊(n : ℝ) * angle C B A / Real.pi⌋₊ ⌊(n : ℝ) * angle A C B / Real.pi⌋₊ := by
  let p := ⌊(n : ℝ) * angle B A C / Real.pi⌋₊
  let q := ⌊(n : ℝ) * angle C B A / Real.pi⌋₊
  let r := ⌊(n : ℝ) * angle A C B / Real.pi⌋₊
  let I := interior (convexHull ℝ ({A, B, C} : Set Pt))
  let S := capSet n p q r
  let G := ofIndices n '' S
  let f := pointAngles A B C
  have hG : G ⊆ angleDomain A B C := image_subset_angles hn A B C
  have hrestricted : Set.BijOn f (I ∩ f ⁻¹' G) G := by
    refine ⟨fun _ h => h.2, hgeom.injOn.mono Set.inter_subset_left, ?_⟩
    intro t ht
    obtain ⟨P, hP, heq⟩ := hgeom.surjOn (hG ht)
    refine ⟨P, ⟨hP, ?_⟩, heq⟩
    change pointAngles A B C P ∈ G
    rw [heq]
    exact ht
  have hset : {P : Pt | P ∈ I ∧ ∃ i j k : ℕ,
      angle A P B = i * Real.pi / n ∧ angle B P C = j * Real.pi / n ∧
      angle C P A = k * Real.pi / n ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k} = I ∩ f ⁻¹' G := by
    ext P
    constructor
    · rintro ⟨hP, i, j, k, hi, hj, hk, hij, hjk, hik⟩
      refine ⟨hP, ?_⟩
      obtain ⟨hA, hB, hC, hltA, hltB, hltC, hsum⟩ := hgeom.mapsTo hP
      change angle B A C < angle B P C at hA
      change angle C B A < angle C P A at hB
      change angle A C B < angle A P B at hC
      change angle B P C < Real.pi at hltA
      change angle C P A < Real.pi at hltB
      change angle A P B < Real.pi at hltC
      change angle B P C + angle C P A + angle A P B = 2 * Real.pi at hsum
      rw [hj] at hA hltA
      rw [hk] at hB hltB
      rw [hi] at hC hltC
      rw [hj, hk, hi] at hsum
      obtain ⟨hjfloor, hjlt⟩ := (index_bounds hn (angle_nonneg B A C)).mp ⟨hA, hltA⟩
      obtain ⟨hkfloor, hklt⟩ := (index_bounds hn (angle_nonneg C B A)).mp ⟨hB, hltB⟩
      obtain ⟨hifloor, hilt⟩ := (index_bounds hn (angle_nonneg A C B)).mp ⟨hC, hltC⟩
      change p < j at hjfloor
      change q < k at hkfloor
      change r < i at hifloor
      have hs := (index_sum hn).mp hsum
      refine ⟨((n - j, n - k), n - i), mem_capSet.mpr ?_, ?_⟩
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega⟩
      · change ofIndices n ((n - j, n - k), n - i) = pointAngles A B C P
        simp only [ofIndices, pointAngles, index_sub hjlt.le, index_sub hklt.le,
          index_sub hilt.le, hi, hj, hk]
    · rintro ⟨hP, ⟨⟨⟨x, y⟩, z⟩, hmem, heq⟩⟩
      obtain ⟨hx, hy, hz, hsum, hxy, hyz, hzx, hxp, hyq, hzr⟩ := mem_capSet.mp hmem
      have hx' : x ≤ n := by omega
      have hy' : y ≤ n := by omega
      have hz' : z ≤ n := by omega
      change ofIndices n ((x, y), z) = pointAngles A B C P at heq
      simp only [ofIndices, pointAngles, Prod.mk.injEq,
        ← Nat.cast_sub hx', ← Nat.cast_sub hy', ← Nat.cast_sub hz'] at heq
      exact ⟨hP, n - z, n - x, n - y, heq.2.symm, heq.1.1.symm, heq.1.2.symm,
        by omega, by omega, by omega⟩
  unfold cnt
  change Set.ncard _ = capCount n p q r
  rw [hset, hrestricted.ncard_eq, (ofIndices_injective hn).injOn.ncard_image]
  exact Set.ncard_coe_finset _

/-- Complete the geometric step from the angle bijection and the existence of a
triangle with arbitrary positive angles totaling π. -/
theorem geometry_of_angle_bijection
    (hbijection : ∀ (A B C : Pt), AffineIndependent ℝ ![A, B, C] →
      Set.BijOn (pointAngles A B C) (interior (convexHull ℝ {A, B, C})) (angleDomain A B C))
    (htriangle : ∀ (u v w : ℝ), 0 < u → 0 < v → 0 < w → u + v + w = Real.pi →
      ∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ angle B A C = u ∧
        angle A B C = v ∧ angle B C A = w) :
    A400474Reduction.H1 := by
  apply geometrySup
  · intro n hn A B C hind
    have hn' : 0 < n := by omega
    have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
    have hAB : A ≠ B := by
      intro e
      exact (by decide : (0 : Fin 3) ≠ 1) (hind.injective (show ![A, B, C] 0 = ![A, B, C] 1 from e))
    have hsum : angle B A C + angle C B A + angle A C B = Real.pi := by
      linarith [angle_add_angle_add_angle_eq_pi C hAB]
    have hu : (n : ℝ) * angle B A C / Real.pi + (n : ℝ) * angle C B A / Real.pi +
        (n : ℝ) * angle A C B / Real.pi = n := by
      field_simp [Real.pi_ne_zero]
      linear_combination hsum
    exact ⟨_, _, _, floors_sum_lower hu, count_from_angles n hn' A B C (hbijection A B C hind)⟩
  · intro n p q r hn hsum
    have hn' : 0 < n := by omega
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn'
    obtain ⟨u, v, w, hu, hv, hw, huvw, hp, hq, hr⟩ := floor_representatives n p q r hn hsum
    let scale (a : ℝ) := a * Real.pi / n
    have hpos {a : ℝ} (h : 0 < a) : 0 < scale a :=
      div_pos (mul_pos h Real.pi_pos) hnreal
    have hscale : scale u + scale v + scale w = Real.pi := by
      dsimp [scale]
      field_simp [hnreal.ne']
      linear_combination huvw
    have hinv (a : ℝ) : n * scale a / Real.pi = a := by
      dsimp [scale]
      field_simp [hnreal.ne', Real.pi_ne_zero]
    obtain ⟨A, B, C, hind, ha, hb, hc⟩ := htriangle _ _ _ (hpos hu) (hpos hv) (hpos hw) hscale
    refine ⟨A, B, C, hind, ?_⟩
    have hcount := count_from_angles n hn' A B C (hbijection A B C hind)
    rw [angle_comm C B A, angle_comm A C B, ha, hb, hc, hinv, hinv, hinv, hp, hq, hr] at hcount
    exact hcount

end A400474Geometry

namespace A400474Balance

open Finset
open scoped Finset

private abbrev Triple := (ℕ × ℕ) × ℕ

private def base (n : ℕ) : Finset Triple :=
  ((range n ×ˢ range n) ×ˢ range n).filter fun ((x, y), z) =>
    0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x

private def capped (n p q r : ℕ) : Finset Triple :=
  (base n).filter fun ((x, y), z) => x + p < n ∧ y + q < n ∧ z + r < n

private def fail (n d : ℕ) : Finset Triple :=
  (base n).filter fun ((x, _), _) => n ≤ x + d

private def layer (n d : ℕ) : Finset Triple :=
  (base n).filter fun ((x, _), _) => x + d = n

private lemma mem_base (n x y z : ℕ) :
    ((x, y), z) ∈ base n ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  simp only [base, mem_filter, mem_product, mem_range]
  omega

private def slice (n d : ℕ) : Finset ℕ :=
  (Icc 1 (d - 1)).filter fun y =>
    y ≠ d - y ∧ y ≠ n - d ∧ d - y ≠ n - d

private lemma layer_card (n d : ℕ) (hd : d < n) :
    (layer n d).card = (slice n d).card := by
  refine card_nbij' (fun p => p.1.2) (fun y => ((n - d, y), d - y)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, y⟩, z⟩ hp
    simp only [mem_coe, layer, mem_filter, mem_base] at hp
    simp only [mem_coe, slice, mem_filter, mem_Icc]
    omega
  · intro y hy
    simp only [mem_coe, slice, mem_filter, mem_Icc] at hy
    simp only [mem_coe, layer, mem_filter, mem_base]
    omega
  · rintro ⟨⟨x, y⟩, z⟩ hp
    simp only [mem_coe, layer, mem_filter, mem_base] at hp
    apply Prod.ext
    · apply Prod.ext
      · change n - d = x
        omega
      · rfl
    · change d - y = z
      omega
  · intro y _
    rfl

private lemma card_fail_step (n d : ℕ) :
    (fail n (d + 1)).card = (fail n d).card + (layer n (d + 1)).card := by
  have union_eq : fail n (d + 1) = fail n d ∪ layer n (d + 1) := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [fail, layer, mem_filter, mem_union, mem_base]
    omega
  rw [union_eq, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  rintro ⟨⟨x, y⟩, z⟩ hfirst hsecond
  simp only [fail, layer, mem_filter, mem_base] at hfirst hsecond
  omega

private lemma layer_le (n d : ℕ) (hn : d < n) :
    (layer n d).card ≤ d - 1 := by
  rw [layer_card n d hn]
  exact (card_filter_le _ _).trans (by simp)

private lemma layer_lower (n d : ℕ) (hn : d < n) :
    d - (if d % 2 = 0 then 4 else 3) ≤ (layer n d).card := by
  rw [layer_card n d hn]
  let ij := Icc 1 (d - 1)
  let keeps := fun y : ℕ => y ≠ d - y ∧ y ≠ n - d ∧ d - y ≠ n - d
  have hbad : {y ∈ ij | ¬ keeps y} ⊆ ({d / 2, n - d, d - (n - d)} : Finset ℕ) := by
    intro y hy
    simp only [ij, keeps, mem_filter, mem_Icc, mem_insert, mem_singleton] at hy ⊢
    omega
  have part := card_filter_add_card_filter_not (s := ij) keeps
  have ij_card : ij.card = d - 1 := by simp [ij]
  change d - (if d % 2 = 0 then 4 else 3) ≤ (ij.filter keeps).card
  split_ifs with he
  · have bad_le : {y ∈ ij | ¬ keeps y}.card ≤ 3 :=
      (card_le_card hbad).trans card_le_three
    omega
  · have hbad_odd : {y ∈ ij | ¬ keeps y} ⊆ ({n - d, d - (n - d)} : Finset ℕ) := by
      intro y hy
      simp only [ij, keeps, mem_filter, mem_Icc, mem_insert, mem_singleton] at hy ⊢
      omega
    have bad_le : {y ∈ ij | ¬ keeps y}.card ≤ 2 :=
      (card_le_card hbad_odd).trans card_le_two
    omega

private lemma layer_exact (n d : ℕ) (hd : 0 < d) (hsmall : 2 * d ≤ n) :
    (layer n d).card = d - 1 - if d % 2 = 0 then 1 else 0 := by
  rw [layer_card n d (by omega)]
  have hslice : slice n d = (Icc 1 (d - 1)).filter (fun y => y ≠ d - y) := by
    ext y
    simp only [slice, mem_filter, mem_Icc]
    omega
  rw [hslice]
  split_ifs with he
  · have hf : (Icc 1 (d - 1)).filter (fun y => y ≠ d - y) =
        (Icc 1 (d - 1)).erase (d / 2) := by
      ext y
      simp only [mem_filter, mem_Icc, mem_erase]
      omega
    rw [hf, card_erase_of_mem]
    · simp
    · simp only [mem_Icc]
      omega
  · have hf : (Icc 1 (d - 1)).filter (fun y => y ≠ d - y) = Icc 1 (d - 1) := by
      ext y
      simp only [mem_filter, mem_Icc]
      omega
    rw [hf]
    simp

private lemma cap_decomposition (n p q r : ℕ) (hs : p + q + r = n - 2)
    (hn : 3 ≤ n) : (capped n p q r).card + (fail n p).card + (fail n q).card +
      (fail n r).card = (base n).card := by
  let A := (base n).filter fun ((x, _), _) => x + p < n
  let B := A.filter fun ((_, y), _) => y + q < n
  let badB := (base n).filter fun ((_, y), _) => n ≤ y + q
  let badC := (base n).filter fun ((_, _), z) => n ≤ z + r
  have splitA : A.card + (fail n p).card = (base n).card := by
    simpa only [A, fail, Nat.not_lt] using
      card_filter_add_card_filter_not (s := base n) (fun t : Triple => t.1.1 + p < n)
  have restrictB : (A.filter fun t : Triple => ¬ t.1.2 + q < n) = badB := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [A, badB, mem_filter, mem_base, Nat.not_lt]
    omega
  have splitB : B.card + badB.card = A.card := by
    rw [← restrictB]
    exact card_filter_add_card_filter_not (s := A) (fun t : Triple => t.1.2 + q < n)
  have restrictC : (B.filter fun t : Triple => ¬ t.2 + r < n) = badC := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [A, B, badC, mem_filter, mem_base, Nat.not_lt]
    omega
  have passC : (B.filter fun t : Triple => t.2 + r < n) = capped n p q r := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [A, B, capped, mem_filter, mem_base]
    tauto
  have splitC : (capped n p q r).card + badC.card = B.card := by
    rw [← restrictC, ← passC]
    exact card_filter_add_card_filter_not (s := B) (fun t : Triple => t.2 + r < n)
  have badB_card : badB.card = (fail n q).card := by
    let swapB : Triple → Triple := fun ((x, y), z) => ((y, x), z)
    refine card_nbij' swapB swapB ?_ ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, z⟩ h
      simp only [mem_coe, badB, mem_filter, mem_base] at h
      simp only [mem_coe, swapB, fail, mem_filter, mem_base]
      omega
    · rintro ⟨⟨x, y⟩, z⟩ h
      simp only [mem_coe, fail, mem_filter, mem_base] at h
      simp only [mem_coe, swapB, badB, mem_filter, mem_base]
      omega
    · rintro ⟨⟨x, y⟩, z⟩ _
      rfl
    · rintro ⟨⟨x, y⟩, z⟩ _
      rfl
  have badC_card : badC.card = (fail n r).card := by
    let swapC : Triple → Triple := fun ((x, y), z) => ((z, y), x)
    refine card_nbij' swapC swapC ?_ ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, z⟩ h
      simp only [mem_coe, badC, mem_filter, mem_base] at h
      simp only [mem_coe, swapC, fail, mem_filter, mem_base]
      omega
    · rintro ⟨⟨x, y⟩, z⟩ h
      simp only [mem_coe, fail, mem_filter, mem_base] at h
      simp only [mem_coe, swapC, badC, mem_filter, mem_base]
      omega
    · rintro ⟨⟨x, y⟩, z⟩ _
      rfl
    · rintro ⟨⟨x, y⟩, z⟩ _
      rfl
  omega

private def slope (q : ℕ) : ℕ :=
  q - if (q + 1) % 2 = 0 then 1 else 0

private lemma supporting_line (n q d : ℕ) (hsmall : 2 * (q + 2) ≤ n)
    (hd : d ≤ n - 2) :
    (fail n q).card + slope q * d ≤ (fail n d).card + slope q * q := by
  have layer_at_slope : (layer n (q + 1)).card = slope q := by
    rw [layer_exact n (q + 1) (by omega) (by omega)]
    simp [slope]
  have slope_upper : slope q ≤ q := Nat.sub_le ..
  have slope_lower : q - 1 ≤ slope q := by
    unfold slope
    split_ifs <;> omega
  have before (j : ℕ) (hj : j ≤ q) : (layer n j).card ≤ slope q :=
    (layer_le n j (by omega)).trans (by omega)
  have after (j : ℕ) (hj : q + 1 ≤ j) (ht : j ≤ n - 2) :
      slope q ≤ (layer n j).card := by
    by_cases hj₁ : j = q + 1
    · simpa [hj₁] using layer_at_slope.ge
    by_cases hj₂ : j ≤ q + 2
    · rw [layer_exact n j (by omega) (by omega)]
      split_ifs <;> omega
    · have hlo := layer_lower n j (by omega)
      unfold slope
      split_ifs at hlo ⊢ <;> omega
  have below : ∀ k : ℕ, k ≤ q →
      (fail n q).card ≤ (fail n (q - k)).card + slope q * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      have hstep := card_fail_step n (q - (k + 1))
      have he : q - (k + 1) + 1 = q - k := by omega
      rw [he] at hstep
      have hb := before (q - k) (by omega)
      rw [Nat.mul_succ]
      omega
  have above : ∀ k : ℕ, q + k ≤ n - 2 →
      (fail n q).card + slope q * k ≤ (fail n (q + k)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h := ih (by omega)
      have hstep := card_fail_step n (q + k)
      have ha := after (q + k + 1) (by omega) (by omega)
      change (fail n q).card + slope q * (k + 1) ≤ (fail n (q + k + 1)).card
      rw [Nat.mul_succ]
      omega
  by_cases hdq : d ≤ q
  · have h := below (q - d) (by omega)
    rw [show q - (q - d) = d by omega] at h
    have hm : slope q * q = slope q * d + slope q * (q - d) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  · have hh : q + (d - q) = d := by omega
    have h := above (d - q) (by rwa [hh])
    rw [hh] at h
    have hm : slope q * d = slope q * q + slope q * (d - q) := by
      rw [← Nat.mul_add, hh]
    omega

theorem balance (n : ℕ) (hn : 3 ≤ n) (a b c : ℕ) (hs : a + b + c = n - 2) :
    (capped n a b c).card ≤
      (capped n ((n - 2) / 3) ((n - 2 + 1) / 3) ((n - 2 + 2) / 3)).card := by
  by_cases hsmall : n ≤ 5
  · have empty : capped n a b c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨⟨x, y⟩, z⟩ hx
      simp only [capped, mem_filter, mem_base] at hx
      omega
    rw [empty, card_empty]
    exact Nat.zero_le _
  let q := (n - 2) / 3
  let q₁ := (n - 2 + 1) / 3
  let q₂ := (n - 2 + 2) / 3
  have hqsum : q + q₁ + q₂ = n - 2 := by
    dsimp [q, q₁, q₂]
    omega
  have hq₁ : q₁ = q ∨ q₁ = q + 1 := by dsimp [q, q₁]; omega
  have hq₂ : q₂ = q ∨ q₂ = q + 1 := by dsimp [q, q₂]; omega
  have hqsmall : 2 * (q + 2) ≤ n := by dsimp [q]; omega
  have ha := supporting_line n q a hqsmall (by omega)
  have hb := supporting_line n q b hqsmall (by omega)
  have hc := supporting_line n q c hqsmall (by omega)
  have hstep : (fail n (q + 1)).card = (fail n q).card + slope q := by
    rw [card_fail_step, layer_exact n (q + 1) (by omega) (by omega)]
    simp [slope]
  have equal_at_floor (d : ℕ) (hd : d = q ∨ d = q + 1) :
      (fail n q).card + slope q * d = (fail n d).card + slope q * q := by
    rcases hd with rfl | rfl
    · rfl
    · rw [hstep, Nat.mul_succ]
      omega
  have he₁ := equal_at_floor q₁ hq₁
  have he₂ := equal_at_floor q₂ hq₂
  have hprod : slope q * a + slope q * b + slope q * c =
      slope q * q + slope q * q₁ + slope q * q₂ := by
    simp only [← Nat.mul_add, hs, hqsum]
  have hraw := cap_decomposition n a b c hs hn
  have hbalanced := cap_decomposition n q q₁ q₂ hqsum hn
  change (capped n a b c).card ≤ (capped n q q₁ q₂).card
  omega

end A400474Balance

theorem a400474_balance : A400474Reduction.H2 := by
  dsimp [A400474Reduction.H2]
  intro n hn p q r hs
  simpa only [A400474Balance.capped, A400474Balance.base, Finset.filter_filter,
    and_assoc, and_comm, and_left_comm] using A400474Balance.balance n hn p q r hs

namespace A400474Balance

/-- Multiplying the triangular number by two removes its natural-number division. -/
theorem twice_triangular (m : ℕ) :
    2 * ((m * (m - 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  by_cases hm : m = 0
  · simp [hm]
  · have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [← hcast]
    exact_mod_cast (Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd)

/-- The doubled inclusion–exclusion numerator for the three balanced cutoffs. -/
theorem balanced_doubled (n : ℕ) (hn : 3 ≤ n) :
    let dA := (n - 2) / 3
    let dB := (n - 1) / 3
    let dC := n / 3
    let cap (d : ℕ) : ℤ := (d : ℤ) * ((d : ℤ) - 1) - 2 * ((d / 2 : ℕ) : ℤ)
    3 * (((n : ℤ) - 1) * ((n : ℤ) - 2) - 6 * (((n - 1) / 2 : ℕ) : ℤ) +
      2 * (if n % 3 = 0 then 2 else 0) - cap dA - cap dB - cap dC) =
      2 * ((n : ℤ) ^ 2 - 4 * n +
        (match n % 6 with | 0 => 6 | 1 => -3 | 2 => 4 | 3 => 3 | 4 => 0 | _ => -5)) := by
  dsimp only
  generalize hq : (n - 3) / 6 = q
  generalize hr : (n - 3) % 6 = r
  have hr_lt : r < 6 := by omega
  have hn_eq : n = 6 * q + (r + 3) := by omega
  have hn_int : (n : ℤ) = 6 * q + ((r + 3 : ℕ) : ℤ) := by exact_mod_cast hn_eq
  have hdA : (n - 2) / 3 = 2 * q + (r + 1) / 3 := by omega
  have hdB : (n - 1) / 3 = 2 * q + (r + 2) / 3 := by omega
  have hdC : n / 3 = 2 * q + (r + 3) / 3 := by omega
  have hhA : (n - 2) / 3 / 2 = q + (r + 1) / 6 := by omega
  have hhB : (n - 1) / 3 / 2 = q + (r + 2) / 6 := by omega
  have hhC : n / 3 / 2 = q + (r + 3) / 6 := by omega
  have hhalf : (n - 1) / 2 = 3 * q + (r + 2) / 2 := by omega
  have hmod3 : n % 3 = (r + 3) % 3 := by omega
  have hmod6 : n % 6 = (r + 3) % 6 := by omega
  rw [hhA, hhB, hhC, hdA, hdB, hdC, hhalf, hmod3, hmod6, hn_int]
  push_cast
  interval_cases r <;> norm_num <;> ring

/-- Arithmetic closed form for the ordered distinct composition count after
subtracting the three disjoint cap failures at the balanced cutoffs. -/
theorem balanced_arithmetic (n : ℕ) (hn : 3 ≤ n) :
    let dA := (n - 2) / 3
    let dB := (n - 1) / 3
    let dC := n / 3
    let loss (d : ℕ) : ℤ := ((d * (d - 1) / 2 : ℕ) : ℤ) - ((d / 2 : ℕ) : ℤ)
    let total : ℤ := (((n - 1) * (n - 2) / 2 : ℕ) : ℤ) -
      3 * (((n - 1) / 2 : ℕ) : ℤ) + (if n % 3 = 0 then 2 else 0)
    3 * (total - loss dA - loss dB - loss dC) = (n : ℤ) ^ 2 - 4 * n +
      (match n % 6 with | 0 => 6 | 1 => -3 | 2 => 4 | 3 => 3 | 4 => 0 | _ => -5) := by
  dsimp only
  have htotal : 2 * ((((n - 1) * (n - 2)) / 2 : ℕ) : ℤ) =
      ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have hre : n - 1 - 1 = n - 2 := by omega
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
    simpa only [hre, hn1, sub_sub, one_add_one_eq_two] using twice_triangular (n - 1)
  have h := balanced_doubled n hn
  dsimp only at h
  have hA := twice_triangular ((n - 2) / 3)
  have hB := twice_triangular ((n - 1) / 3)
  have hC := twice_triangular (n / 3)
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination h + 3 * htotal - 3 * hA - 3 * hB - 3 * hC

open Finset
open scoped Finset

def positive (n : ℕ) : Finset Triple :=
  ((range n ×ˢ range n) ×ˢ range n).filter fun ((x, y), z) =>
    0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n

theorem mem_positive (n x y z : ℕ) :
    ((x, y), z) ∈ positive n ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n := by
  simp only [positive, mem_filter, mem_product, mem_range]
  omega

/-- Encode a positive triple by the first two partial sums, both shifted down by one. -/
theorem positive_card (n : ℕ) : (positive n).card = (n - 1) * (n - 2) / 2 := by
  let separators := (range (n - 1)).sigma fun i : ℕ => range i
  have count : (positive n).card = separators.card := by
    refine card_nbij' (fun ((x, y), _) => ⟨x + y - 1, x - 1⟩)
      (fun ⟨i, j⟩ => ((j + 1, i - j), n - (i + 1))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, z⟩ ht
      simp only [mem_coe, mem_positive] at ht
      simp only [mem_coe, separators, mem_sigma, mem_range]
      omega
    · rintro ⟨i, j⟩ ht
      simp only [mem_coe, separators, mem_sigma, mem_range] at ht
      simp only [mem_coe, mem_positive]
      omega
    · rintro ⟨⟨x, y⟩, z⟩ ht
      simp only [mem_coe, mem_positive] at ht
      change (((x - 1) + 1, (x + y - 1) - (x - 1)), n - (x + y - 1 + 1)) = ((x, y), z)
      simp only [Prod.mk.injEq]
      omega
    · rintro ⟨i, j⟩ ht
      simp only [mem_coe, separators, mem_sigma, mem_range] at ht
      have hsum : j + 1 + (i - j) - 1 = i := by omega
      change (⟨j + 1 + (i - j) - 1, j + 1 - 1⟩ : Σ _ : ℕ, ℕ) = ⟨i, j⟩
      rw [hsum, Nat.add_sub_cancel]
  rw [count]
  simp only [separators, card_sigma, card_range, sum_range_id, show n - 1 - 1 = n - 2 by omega]

/-- If the first two coordinates agree, their common value determines the triple. -/
theorem first_diagonal_card (n : ℕ) :
    ((positive n).filter fun t => t.1.1 = t.1.2).card = (n - 1) / 2 := by
  have count : ((positive n).filter fun t => t.1.1 = t.1.2).card =
      (Icc 1 ((n - 1) / 2)).card := by
    refine card_nbij' (fun t : Triple => t.1.1) (fun x => ((x, x), n - 2 * x)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, z⟩ ht
      simp only [mem_coe, mem_filter, mem_positive] at ht
      simp only [mem_coe, mem_Icc]
      omega
    · intro x hx
      simp only [mem_coe, mem_Icc] at hx
      simp only [mem_coe, mem_filter, mem_positive]
      exact ⟨by omega, trivial⟩
    · rintro ⟨⟨x, y⟩, z⟩ ht
      simp only [mem_coe, mem_filter, mem_positive] at ht
      change ((x, x), n - 2 * x) = ((x, y), z)
      obtain ⟨hpos, heq⟩ := ht
      change x = y at heq
      subst y
      exact congrArg (fun w => ((x, x), w)) (show n - 2 * x = z by omega)
    · intro x _
      rfl
  rw [count, Nat.card_Icc]
  omega

/-- A cyclic permutation preserves the total count with a predicate on triples. -/
theorem rotate_card (n : ℕ) (P : Triple → Prop) [DecidablePred P] :
    ((positive n).filter fun t => P ((t.1.2, t.2), t.1.1)).card =
      ((positive n).filter P).card := by
  refine card_nbij' (fun t : Triple => ((t.1.2, t.2), t.1.1))
    (fun t : Triple => ((t.2, t.1.1), t.1.2)) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, y⟩, z⟩ h
    simp only [mem_coe, mem_filter, mem_positive] at h ⊢
    exact ⟨by omega, h.2⟩
  · rintro ⟨⟨x, y⟩, z⟩ h
    simp only [mem_coe, mem_filter, mem_positive] at h ⊢
    exact ⟨by omega, h.2⟩
  · rintro ⟨⟨x, y⟩, z⟩ _
    rfl
  · rintro ⟨⟨x, y⟩, z⟩ _
    rfl

/-- There is exactly one all-equal triple when three divides the sum. -/
theorem all_equal_card (n : ℕ) (hn : 3 ≤ n) :
    ((positive n).filter fun t => t.1.1 = t.1.2 ∧ t.1.2 = t.2).card =
      if n % 3 = 0 then 1 else 0 := by
  by_cases hm : n % 3 = 0
  · have h : (positive n).filter (fun t => t.1.1 = t.1.2 ∧ t.1.2 = t.2) =
        {((n / 3, n / 3), n / 3)} := by
      ext ⟨⟨x, y⟩, z⟩
      simp only [mem_filter, mem_positive, mem_singleton, Prod.mk.injEq]
      omega
    simp [h, hm]
  · have h : (positive n).filter (fun t => t.1.1 = t.1.2 ∧ t.1.2 = t.2) = ∅ := by
      ext ⟨⟨x, y⟩, z⟩
      simp only [mem_filter, mem_positive, notMem_empty, iff_false]
      omega
    simp [h, hm]

/-- Inclusion–exclusion for ordered positive compositions with distinct coordinates. -/
theorem distinct_total_card (n : ℕ) (hn : 3 ≤ n) :
    (((positive n).filter (fun t => t.1.1 ≠ t.1.2 ∧ t.1.2 ≠ t.2 ∧ t.2 ≠ t.1.1)).card : ℤ) =
      (((n - 1) * (n - 2) / 2 : ℕ) : ℤ) - 3 * (((n - 1) / 2 : ℕ) : ℤ) +
      (if n % 3 = 0 then 2 else 0) := by
  let X := (positive n).filter fun t => t.1.1 = t.1.2
  let Y := (positive n).filter fun t => t.1.2 = t.2
  let Z := (positive n).filter fun t => t.2 = t.1.1
  let E := (positive n).filter fun t => t.1.1 = t.1.2 ∧ t.1.2 = t.2
  let C := (positive n).filter fun t => t.1.1 ≠ t.1.2 ∧ t.1.2 ≠ t.2 ∧ t.2 ≠ t.1.1
  have hX : X.card = (n - 1) / 2 := first_diagonal_card n
  have hY : Y.card = X.card := rotate_card n (fun t => t.1.1 = t.1.2)
  have hZ : Z.card = Y.card := rotate_card n (fun t => t.1.2 = t.2)
  have hE : E.card = if n % 3 = 0 then 1 else 0 := all_equal_card n hn
  have hXY : X ∩ Y = E := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [X, Y, E, mem_inter, mem_filter]
    tauto
  have hXYZ : (X ∪ Y) ∩ Z = E := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [X, Y, Z, E, mem_union, mem_inter, mem_filter]
    constructor
    · rintro ⟨hxy | hyz, _, hzx⟩
      · exact ⟨hxy.1, hxy.2, hxy.2.symm.trans hzx.symm⟩
      · exact ⟨hyz.1, hzx.symm.trans hyz.2.symm, hyz.2⟩
    · rintro ⟨hp, hxy, hyz⟩
      exact ⟨Or.inl ⟨hp, hxy⟩, hp, hyz.symm.trans hxy.symm⟩
  have hC : positive n \ (X ∪ Y ∪ Z) = C := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [C, X, Y, Z, mem_sdiff, mem_union, mem_filter]
    tauto
  have sub : X ∪ Y ∪ Z ⊆ positive n :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have unionXY := card_union_add_card_inter X Y
  have unionXYZ := card_union_add_card_inter (X ∪ Y) Z
  have partition := card_sdiff_add_card_eq_card sub
  rw [hXY] at unionXY
  rw [hXYZ] at unionXYZ
  rw [hC] at partition
  have sum_eq : C.card + 3 * ((n - 1) / 2) = (positive n).card + 2 * E.card := by omega
  have cast_eq : (C.card : ℤ) + 3 * (((n - 1) / 2 : ℕ) : ℤ) =
      ((positive n).card : ℤ) + 2 * (E.card : ℤ) := by exact_mod_cast sum_eq
  change (C.card : ℤ) = _
  rw [positive_card, hE] at cast_eq
  by_cases hm : n % 3 = 0 <;> simp [hm] at cast_eq ⊢ <;> omega

/-- Below the half-sum, the failure layers contain all positive ordered pairs
except the diagonal. The sum of their sizes is a triangular number minus the
number of even layer indices. -/
private theorem fail_card_small (n : ℕ) (d : ℕ) (hd : 2 * d ≤ n) :
    (fail n d).card + d / 2 = d * (d - 1) / 2 := by
  induction d with
  | zero =>
    have hz : fail n 0 = ∅ := by
      ext ⟨⟨x, y⟩, z⟩
      simp only [fail, mem_filter, mem_base, notMem_empty, iff_false]
      omega
    simp [hz]
  | succ d ih =>
    have ih' := ih (show 2 * d ≤ n by omega)
    have hsum : (d + 1) * (d + 1 - 1) / 2 = d * (d - 1) / 2 + d := by
      calc
        _ = ∑ i ∈ range (d + 1), i := (sum_range_id (d + 1)).symm
        _ = _ := by rw [sum_range_succ, sum_range_id]
    change (fail n (d + 1)).card + (d + 1) / 2 = (d + 1) * (d + 1 - 1) / 2
    rw [card_fail_step, layer_exact n (d + 1) (by omega) hd, hsum]
    split_ifs <;> omega

theorem evaluate : A400474Reduction.H3 := by
  intro n hn
  dsimp only
  rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega]
  let dA := (n - 2) / 3
  let dB := (n - 1) / 3
  let dC := n / 3
  have hA := fail_card_small n dA (by dsimp [dA]; omega)
  have hB := fail_card_small n dB (by dsimp [dB]; omega)
  have hC := fail_card_small n dC (by dsimp [dC]; omega)
  have hsum : dA + dB + dC = n - 2 := by dsimp [dA, dB, dC]; omega
  have cap := cap_decomposition n dA dB dC hsum hn
  have base_eq : base n = (positive n).filter
      (fun t => t.1.1 ≠ t.1.2 ∧ t.1.2 ≠ t.2 ∧ t.2 ≠ t.1.1) := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [mem_base, mem_filter, mem_positive]
    tauto
  let T : ℤ := (((n - 1) * (n - 2) / 2 : ℕ) : ℤ) -
    3 * (((n - 1) / 2 : ℕ) : ℤ) + (if n % 3 = 0 then 2 else 0)
  let loss (d : ℕ) : ℤ := ((d * (d - 1) / 2 : ℕ) : ℤ) - ((d / 2 : ℕ) : ℤ)
  have base_int : ((base n).card : ℤ) = T := by
    rw [base_eq]
    exact distinct_total_card n hn
  have fail_int (d : ℕ) (hd : (fail n d).card + d / 2 = d * (d - 1) / 2) :
      ((fail n d).card : ℤ) = loss d := by
    have he : ((fail n d).card : ℤ) + ((d / 2 : ℕ) : ℤ) =
        ((d * (d - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hd
    dsimp [loss]
    omega
  have cap_int : ((capped n dA dB dC).card : ℤ) + ((fail n dA).card : ℤ) +
      ((fail n dB).card : ℤ) + ((fail n dC).card : ℤ) = ((base n).card : ℤ) := by
    exact_mod_cast cap
  rw [base_int, fail_int dA hA, fail_int dB hB, fail_int dC hC] at cap_int
  have eval : ((capped n dA dB dC).card : ℤ) = T - loss dA - loss dB - loss dC := by
    linarith only [cap_int]
  have capped_eq : (((range n ×ˢ range n) ×ˢ range n).filter
      (fun ((x, y), z) => 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x + dA < n ∧ y + dB < n ∧ z + dC < n)) =
      capped n dA dB dC := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [capped, mem_filter, mem_product, mem_range, mem_base]
    omega
  rw [capped_eq, eval]
  have h := balanced_arithmetic n hn
  dsimp only at h
  dsimp only [dA, dB, dC, T, loss, OMA.S_oeis_a400474.c]
  generalize hm : n % 6 = r at h ⊢
  have hr : r < 6 := by omega
  interval_cases r <;> simpa using h

end A400474Balance

theorem a400474_evaluate : A400474Reduction.H3 := A400474Balance.evaluate

theorem OMA.solution : type_of% @OMA.S_oeis_a400474.main := by
  apply A400474Reduction.main _ a400474_balance a400474_evaluate
  exact A400474Geometry.geometry_of_angle_bijection
    (fun _ _ _ h => A400474Coordinates.interior_angles_bijOn_left h)
    A400474Triangle.exists_triangle
