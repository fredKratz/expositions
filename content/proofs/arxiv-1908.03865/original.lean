import OMAStatements.S_arxiv_1908_03865

/-!
# Linking of three triangles in 3-space (Conjecture 6(a))

Proves E. Kogan's Classification Conjecture (Conjecture 6(a) of
`https://arxiv.org/abs/1908.03865`): every unordered triple of pairwise disjoint non-degenerate
triangle outlines in Euclidean 3-space is trivial, Borromean, or of type 1, 2, or 3, without any
general-position assumption.
-/

namespace Arxiv190803865

open OMA.S_arxiv_1908_03865
open scoped EuclideanGeometry

private def cross3 (u v : E) : E :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private theorem vec3_ext {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  exact PiLp.ext fun i => match i with | 0 => h0 | 1 => h1 | 2 => h2

private theorem inner_eq_sum3 (u v : E) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private theorem inner_cross3_left (u v : E) : inner ℝ (cross3 u v) u = 0 := by
  rw [inner_eq_sum3]
  simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem inner_cross3_right (u v : E) : inner ℝ (cross3 u v) v = 0 := by
  rw [inner_eq_sum3]
  simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem cross3_norm_sq (u v : E) :
    inner ℝ (cross3 u v) (cross3 u v) =
      inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 := by
  simp only [inner_eq_sum3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem cross3_anticomm (u v : E) : cross3 u v = -cross3 v u := by
  refine vec3_ext ?_ ?_ ?_ <;>
    simp only [cross3, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

private theorem cross3_add_right (u v w : E) :
    cross3 u (v + w) = cross3 u v + cross3 u w := by
  refine vec3_ext ?_ ?_ ?_ <;>
    simp only [cross3, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

private theorem cross3_add_left (u v w : E) :
    cross3 (u + v) w = cross3 u w + cross3 v w := by
  refine vec3_ext ?_ ?_ ?_ <;>
    simp only [cross3, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

private theorem cross3_smul_right (r : ℝ) (u v : E) :
    cross3 u (r • v) = r • cross3 u v := by
  refine vec3_ext ?_ ?_ ?_ <;>
    simp only [cross3, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

private theorem cross3_smul_left (r : ℝ) (u v : E) :
    cross3 (r • u) v = r • cross3 u v := by
  refine vec3_ext ?_ ?_ ?_ <;>
    simp only [cross3, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

private theorem cross3_self (u : E) : cross3 u u = 0 := by
  refine vec3_ext ?_ ?_ ?_ <;>
    simp only [cross3, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

private theorem inner_cross3_cycle (u v w : E) :
    inner ℝ (cross3 u v) w = inner ℝ (cross3 v w) u := by
  simp only [inner_eq_sum3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  match i with | 0 => Or.inl rfl | 1 => Or.inr (Or.inl rfl) | 2 => Or.inr (Or.inr rfl)

private theorem real_four_pos : (0 : ℝ) < 4 := by
  rw [show (4 : ℝ) = 2 + 2 from by ring]; exact add_pos zero_lt_two zero_lt_two

private theorem half_pos_one : (0 : ℝ) < 1 / 2 := div_pos zero_lt_one zero_lt_two

private theorem half_lt_one' : (1 / 2 : ℝ) < 1 := half_lt_self zero_lt_one
private theorem neg_one_lt_zero' : (-1 : ℝ) < 0 := neg_neg_of_pos zero_lt_one
private theorem neg_two_lt_neg_one : (-2 : ℝ) < -1 := neg_lt_neg one_lt_two
private theorem neg_half_pos : (-1 / 2 : ℝ) < 0 := by
  rw [neg_div]; exact neg_neg_of_pos half_pos_one
private theorem neg_one_lt_neg_half : (-1 : ℝ) < -1 / 2 := by
  rw [neg_div]; exact neg_lt_neg half_lt_one'
private theorem two_lt_three : (2 : ℝ) < 3 := by
  rw [show (3 : ℝ) = 2 + 1 by ring]; exact lt_add_of_pos_right 2 zero_lt_one
private theorem zero_le_three : (0 : ℝ) ≤ 3 := (zero_lt_two.trans two_lt_three).le
private theorem sub3_1 {a b c : ℝ} (h : a + b + c = 1) : a = 1 - b - c := by
  rw [← h, sub_sub, add_assoc, add_sub_cancel_right]
private theorem eq1_00 {c : ℝ} (h : 0 + 0 + c = 1) : c = 1 := by rwa [zero_add, zero_add] at h
private theorem vec_shrink_sub (A B : E) (δ : ℝ) : (1 - δ) • A + δ • B - A = δ • (B - A) := by
  rw [sub_smul, one_smul, smul_sub, sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]
private theorem vec_seg_sub (A U V : E) {a b : ℝ} (h : a + b = 1) :
    a • U + b • V - A = a • (U - A) + b • (V - A) := by
  rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, h, one_smul]
private theorem vec_bary_sub (A B C : E) {a b c : ℝ} (h : a + b + c = 1) :
    a • A + b • B + c • C - A = b • (B - A) + c • (C - A) := by
  rw [sub3_1 h, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
  exact PiLp.ext fun _ => by dsimp; ring
private theorem add3_pos {u v w x y z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u + v + w = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < u * x + v * y + w * z := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · rcases eq_or_lt_of_le hv with rfl | hv'
    · rwa [eq1_00 hs, zero_mul, zero_mul, one_mul, zero_add, zero_add]
    · exact add_pos_of_pos_of_nonneg (by rw [zero_mul, zero_add]; exact mul_pos hv' hy)
        (mul_nonneg hw hz.le)
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hu' hx) (mul_nonneg hv hy.le))
      (mul_nonneg hw hz.le)
private theorem add3_lt {u v w x y z B : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u + v + w = 1) (hx : x < B) (hy : y < B) (hz : z < B) :
    u * x + v * y + w * z < B := by
  have := add3_pos hu hv hw hs (sub_pos.mpr hx) (sub_pos.mpr hy) (sub_pos.mpr hz)
  simp only [mul_sub] at this
  have hsum : u * B + v * B + w * B = B := by rw [← add_mul, ← add_mul, hs, one_mul]
  exact sub_pos.mp (by rwa [← hsum, show u * B + v * B + w * B - (u * x + v * y + w * z) =
    u * B - u * x + (v * B - v * y) + (w * B - w * z) by ring])
private theorem add3_neg {u v w x y z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u + v + w = 1) (hx : x < 0) (hy : y < 0) (hz : z < 0) :
    u * x + v * y + w * z < 0 := by
  have := add3_pos hu hv hw hs (neg_pos.mpr hx) (neg_pos.mpr hy) (neg_pos.mpr hz)
  simp only [mul_neg, ← neg_add] at this; exact neg_pos.mp this
private theorem add2_pos {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  simpa using add3_pos ha hb le_rfl (show a + b + 0 = 1 by rwa [add_zero]) hx hy zero_lt_one
private theorem add2_neg {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1)
    (hx : x < 0) (hy : y < 0) : a * x + b * y < 0 := by
  have := add2_pos ha hb hs (neg_pos.mpr hx) (neg_pos.mpr hy)
  simp only [mul_neg, ← neg_add] at this; exact neg_pos.mp this

private theorem abs2_add_one_pos (a b : ℝ) : 0 < |a| + |b| + 1 :=
  add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg a) (abs_nonneg b)) zero_lt_one

private theorem two_abs2_add_one_pos (a b : ℝ) : 0 < 2 * (|a| + |b| + 1) :=
  mul_pos zero_lt_two (abs2_add_one_pos a b)

private theorem one_sub_div_mul_add (u v : ℝ) (h : u - v ≠ 0) :
    (1 - u / (u - v)) * u + u / (u - v) * v = 0 := by
  rw [show (1 - u / (u - v)) * u + u / (u - v) * v = u - u / (u - v) * (u - v) by ring,
    div_mul_cancel₀ u h, sub_self]

private theorem div_mul_cancel_mid (a b c d : ℝ) (hd : d ≠ 0) :
    a * d / b * (c / d) = a * c / b := by
  rw [show a * d / b * (c / d) = a * (c / d * d) / b by ring, div_mul_cancel₀ c hd]

private theorem half_div_mul_cancel (a b : ℝ) (hb : b ≠ 0) : a / (2 * b) * b = a / 2 := by
  rw [← div_div, div_mul_cancel₀ _ hb]

private theorem affIndep3_iff_cross3_ne_zero (A B C : E) :
    AffineIndependent ℝ ![A, B, C] ↔ cross3 (B - A) (C - A) ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] (0 : Fin 3)]
  constructor
  · intro hli hc
    have hu : B - A ≠ 0 := by
      intro h0
      have h1 := hli.ne_zero ⟨1, fun k => by cases k⟩
      exact h1 (by simpa [vsub_eq_sub] using h0)
    have hsq : inner ℝ (B - A) (B - A) * inner ℝ (C - A) (C - A) =
        inner ℝ (B - A) (C - A) ^ 2 := by
      have := cross3_norm_sq (B - A) (C - A)
      rw [hc, inner_zero_left] at this
      linarith
    set uu := inner ℝ (B - A) (B - A)
    set uv := inner ℝ (B - A) (C - A)
    have huu : 0 < uu := real_inner_self_pos.mpr hu
    set w : E := uu • (C - A) - uv • (B - A)
    have hw0 : inner ℝ w w = 0 := by
      have : inner ℝ w w =
          uu * (uu * inner ℝ (C - A) (C - A)) - 2 * uu * uv * uv + uv * uv * uu := by
        simp only [w, uu, uv, inner_eq_sum3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [this, hsq]
      ring
    have hw : w = 0 := inner_self_eq_zero.mp hw0
    rw [Fintype.linearIndependent_iff] at hli
    let p1 : {x : Fin 3 // x ≠ 0} := ⟨1, fun h => by cases h⟩
    let p2 : {x : Fin 3 // x ≠ 0} := ⟨2, fun h => by cases h⟩
    let g : {x : Fin 3 // x ≠ 0} → ℝ := fun i => if i.1 = 1 then -uv else uu
    have hsum : ∑ i : {x : Fin 3 // x ≠ 0}, g i • (![A, B, C] i.1 -ᵥ A) = 0 := by
      have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {p1, p2} := by
        refine Finset.ext fun ⟨k, hk⟩ => ?_
        rcases fin3_cases k with rfl | rfl | rfl
        · exact (hk rfl).elim
        · simp [p1]
        · simp [p2]
      rw [huniv, Finset.sum_pair (fun h => by
        have := congrArg (fun q => q.1.val) h; simp [p1, p2] at this)]
      have hgp1 : g p1 = -uv := if_pos rfl
      have hgp2 : g p2 = uu := if_neg (fun h => by have := congrArg Fin.val h; simp [p2] at this)
      have hlhs : g p1 • (![A, B, C] p1.1 -ᵥ A) + g p2 • (![A, B, C] p2.1 -ᵥ A) = w := by
        rw [hgp1, hgp2]
        simp only [p1, p2, vsub_eq_sub, Matrix.cons_val_one, Matrix.cons_val, w]
        refine PiLp.ext fun i => ?_; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlhs, hw]
    exact huu.ne' (hli g hsum p2)
  · intro hc
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    let p1 : {x : Fin 3 // x ≠ 0} := ⟨1, fun h => by cases h⟩
    let p2 : {x : Fin 3 // x ≠ 0} := ⟨2, fun h => by cases h⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {p1, p2} := by
      refine Finset.ext fun ⟨k, hk⟩ => ?_
      rcases fin3_cases k with rfl | rfl | rfl
      · exact (hk rfl).elim
      · simp [p1]
      · simp [p2]
    rw [huniv, Finset.sum_pair (fun h => by
      have := congrArg (fun q => q.1.val) h; simp [p1, p2] at this)] at hsum
    set r1 := g p1
    set r2 := g p2
    have hlin : r1 • (B - A) + r2 • (C - A) = 0 := by
      simpa [p1, p2, vsub_eq_sub] using hsum
    have hr2 : r2 = 0 := by
      by_contra h2
      have hcr : cross3 (B - A) (r1 • (B - A) + r2 • (C - A)) = 0 := by
        rw [hlin]; simp [cross3]
      rw [cross3_add_right, cross3_smul_right, cross3_self, smul_zero, zero_add,
        cross3_smul_right, smul_eq_zero] at hcr
      exact hc (hcr.resolve_left h2)
    have hr1 : r1 = 0 := by
      rw [hr2, zero_smul, add_zero, smul_eq_zero] at hlin
      refine hlin.resolve_right fun h0 => hc ?_
      rw [h0]; simp [cross3]
    rintro ⟨k, hk⟩
    rcases fin3_cases k with rfl | rfl | rfl
    · exact (hk rfl).elim
    · exact hr1
    · exact hr2

private theorem mem_line_iff_smul (A B x : E) :
    x ∈ line[ℝ, A, B] ↔ ∃ r : ℝ, x = A + r • (B - A) := by
  constructor
  · intro hx
    have hle : line[ℝ, A, B] ≤ AffineSubspace.mk' A (Submodule.span ℝ ({B - A} : Set E)) := by
      rw [affineSpan_le]
      rintro y (rfl | rfl)
      · simp [AffineSubspace.mem_mk']
      · simp [AffineSubspace.mem_mk', vsub_eq_sub]
    have hm : x - A ∈ Submodule.span ℝ ({B - A} : Set E) := by
      simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hle hx
    rcases Submodule.mem_span_singleton.mp hm with ⟨r, hr⟩
    exact ⟨r, by rw [hr, add_sub_cancel]⟩
  · rintro ⟨r, rfl⟩
    have hA : A ∈ line[ℝ, A, B] := left_mem_affineSpan_pair ℝ A B
    have hB : B ∈ line[ℝ, A, B] := right_mem_affineSpan_pair ℝ A B
    have hd : r • (B - A) ∈ (line[ℝ, A, B]).direction :=
      Submodule.smul_mem _ r (AffineSubspace.vsub_mem_direction hB hA)
    simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hd hA

private theorem not_mem_line_iff_affIndep3 {A B C' : E} (hAB : A ≠ B) :
    C' ∉ line[ℝ, A, B] ↔ AffineIndependent ℝ ![A, B, C'] := by
  rw [affIndep3_iff_cross3_ne_zero]
  constructor
  · intro hnot hc
    apply hnot
    rw [mem_line_iff_smul]
    have hsq : inner ℝ (B - A) (B - A) * inner ℝ (C' - A) (C' - A) =
        inner ℝ (B - A) (C' - A) ^ 2 := by
      have := cross3_norm_sq (B - A) (C' - A)
      rw [hc, inner_zero_left] at this
      linarith
    have huu : 0 < inner ℝ (B - A) (B - A) := real_inner_self_pos.mpr (sub_ne_zero.mpr hAB.symm)
    set r := inner ℝ (B - A) (C' - A) / inner ℝ (B - A) (B - A)
    refine ⟨r, ?_⟩
    have h0 : inner ℝ (C' - A - r • (B - A)) (C' - A - r • (B - A)) = 0 := by
      have hexp : inner ℝ (C' - A - r • (B - A)) (C' - A - r • (B - A)) =
          inner ℝ (C' - A) (C' - A) - 2 * r * inner ℝ (B - A) (C' - A) +
            r ^ 2 * inner ℝ (B - A) (B - A) := by
        simp only [inner_eq_sum3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hexp]; refine mul_right_cancel₀ huu.ne' ?_
      have hr : r * inner ℝ (B - A) (B - A) = inner ℝ (B - A) (C' - A) :=
        div_mul_cancel₀ _ huu.ne'
      calc (inner ℝ (C' - A) (C' - A) - 2 * r * inner ℝ (B - A) (C' - A) +
            r ^ 2 * inner ℝ (B - A) (B - A)) * inner ℝ (B - A) (B - A)
          = inner ℝ (B - A) (B - A) * inner ℝ (C' - A) (C' - A) -
            2 * (r * inner ℝ (B - A) (B - A)) * inner ℝ (B - A) (C' - A) +
            (r * inner ℝ (B - A) (B - A)) ^ 2 := by ring
        _ = 0 * inner ℝ (B - A) (B - A) := by rw [hr, zero_mul]; linarith
    have heq : C' - A = r • (B - A) := sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    rw [← heq, add_sub_cancel]
  · intro hc hmem
    rcases (mem_line_iff_smul A B C').mp hmem with ⟨r, rfl⟩
    exact hc (by simp [cross3_smul_right, cross3_self])

private theorem affIndep3_perm {A B C : E} (h : AffineIndependent ℝ ![A, B, C]) :
    AffineIndependent ℝ ![A, C, B] ∧ AffineIndependent ℝ ![B, A, C] ∧
    AffineIndependent ℝ ![B, C, A] ∧ AffineIndependent ℝ ![C, A, B] ∧
    AffineIndependent ℝ ![C, B, A] := by
  rw [affIndep3_iff_cross3_ne_zero] at h
  have h1 : cross3 (C - A) (B - A) ≠ 0 := by
    rw [cross3_anticomm, neg_ne_zero]; exact h
  have h2 : cross3 (A - B) (C - B) ≠ 0 := by
    have : cross3 (A - B) (C - B) = -cross3 (B - A) (C - A) := by
      have hc : C - B = (C - A) + (A - B) := (sub_add_sub_cancel C A B).symm
      have ha : A - B = -(1 : ℝ) • (B - A) := by simp
      rw [hc, cross3_add_right, cross3_self, add_zero, ha, cross3_smul_left]; simp
    rw [this, neg_ne_zero]; exact h
  have h3 : cross3 (C - B) (A - B) ≠ 0 := by rw [cross3_anticomm, neg_ne_zero]; exact h2
  have h4 : cross3 (A - C) (B - C) ≠ 0 := by
    have : cross3 (A - C) (B - C) = cross3 (B - A) (C - A) := by
      have hb : B - C = (B - A) + (A - C) := (sub_add_sub_cancel B A C).symm
      have ha : A - C = -(1 : ℝ) • (C - A) := by simp
      rw [hb, cross3_add_right, cross3_self, add_zero, ha, cross3_smul_left,
        cross3_anticomm (C - A) (B - A)]; simp
    rw [this]; exact h
  have h5 : cross3 (B - C) (A - C) ≠ 0 := by rw [cross3_anticomm, neg_ne_zero]; exact h4
  simp only [affIndep3_iff_cross3_ne_zero]
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem affIndep3_ne {A B C : E} (h : AffineIndependent ℝ ![A, B, C]) :
    A ≠ B ∧ B ≠ C ∧ C ≠ A := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq; subst heq
    exact (affIndep3_iff_cross3_ne_zero A A C).mp h (by
      simp [cross3])
  · intro heq; subst heq
    exact (affIndep3_iff_cross3_ne_zero B B A).mp (affIndep3_perm h).2.2.1 (by simp [cross3])
  · intro heq; subst heq
    exact (affIndep3_iff_cross3_ne_zero C C B).mp (affIndep3_perm h).2.2.2.1 (by simp [cross3])

private theorem outline_perm (A B C : E) :
    outline A C B = outline A B C ∧ outline B A C = outline A B C ∧
    outline B C A = outline A B C ∧ outline C A B = outline A B C ∧
    outline C B A = outline A B C := by
  have hs : ∀ X Y : E, segment ℝ X Y = segment ℝ Y X := segment_symm ℝ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [outline]
    rw [hs A C, hs C B, hs B A, Set.union_comm _ (segment ℝ A B),
      Set.union_comm (segment ℝ C A), ← Set.union_assoc]
  · dsimp only [outline]
    rw [hs B A, hs A C, hs C B, Set.union_assoc, Set.union_comm (segment ℝ C A), ← Set.union_assoc]
  · dsimp only [outline]; rw [Set.union_comm _ (segment ℝ A B), ← Set.union_assoc]
  · dsimp only [outline]
    rw [Set.union_comm (segment ℝ C A), Set.union_assoc,
      Set.union_comm (segment ℝ C A), ← Set.union_assoc]
  · dsimp only [outline]; rw [hs C B, hs B A, hs A C, Set.union_comm (segment ℝ B C)]

private theorem mem_convexHull3_iff (A B C x : E) :
    x ∈ convexHull ℝ ({A, B, C} : Set E) ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        x = a • A + b • B + c • C := by
  constructor
  · intro hx
    have hconv : Convex ℝ {y : E | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        y = a • A + b • B + c • C} := by
      rintro y ⟨a1, b1, c1, ha1, hb1, hc1, hs1, rfl⟩ z ⟨a2, b2, c2, ha2, hb2, hc2, hs2, rfl⟩
        u v hu hv huv
      refine ⟨u * a1 + v * a2, u * b1 + v * b2, u * c1 + v * c2, add_nonneg (mul_nonneg hu ha1) (mul_nonneg hv ha2), add_nonneg (mul_nonneg hu hb1) (mul_nonneg hv hb2),
        add_nonneg (mul_nonneg hu hc1) (mul_nonneg hv hc2), by nlinarith, ?_⟩
      simp only [add_smul, smul_add, mul_smul]
      exact PiLp.ext fun _i => by dsimp; ring
    refine convexHull_min ?_ hconv hx
    rintro y (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by simp, by simp⟩
    · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by simp, by simp⟩
    · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by simp, by simp⟩
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (Set.mem_insert _ _)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hC : C ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hc1 : c = 1 := by linarith
      simpa [ha0, hb0, hc1] using hC
    · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
      have hp : (a / (a + b)) • A + (b / (a + b)) • B ∈ convexHull ℝ ({A, B, C} : Set E) :=
        convex_convexHull ℝ _ hA hB (div_nonneg ha hab_pos.le)
          (div_nonneg hb hab_pos.le) (by rw [← add_div, div_self hab_pos.ne'])
      have hq := convex_convexHull ℝ ({A, B, C} : Set E) hp hC hab_pos.le hc hs
      have heq : (a + b) • ((a / (a + b)) • A + (b / (a + b)) • B) + c • C =
          a • A + b • B + c • C := by
        simp only [smul_add, smul_smul]
        rw [mul_div_cancel₀ _ hab_pos.ne', mul_div_cancel₀ _ hab_pos.ne']
      rwa [heq] at hq

private theorem outline_subset_convexHull3 (A B C : E) :
    outline A B C ⊆ convexHull ℝ ({A, B, C} : Set E) := by
  have hA : A ∈ ({A, B, C} : Set E) := Set.mem_insert A _
  have hB : B ∈ ({A, B, C} : Set E) := Set.mem_insert_of_mem A (Set.mem_insert B _)
  have hC : C ∈ ({A, B, C} : Set E) :=
    Set.mem_insert_of_mem A (Set.mem_insert_of_mem B (Set.mem_singleton C))
  rintro x ((hx | hx) | hx)
  · exact segment_subset_convexHull hA hB hx
  · exact segment_subset_convexHull hB hC hx
  · exact segment_subset_convexHull hC hA hx

private theorem vertices_subset_outline (A B C : E) :
    ({A, B, C} : Set E) ⊆ outline A B C := by
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl (Or.inl (left_mem_segment ℝ x B))
  · exact Or.inl (Or.inr (left_mem_segment ℝ x C))
  · exact Or.inr (left_mem_segment ℝ x A)

private theorem convexHull_outline (A B C : E) :
    convexHull ℝ (outline A B C) = convexHull ℝ ({A, B, C} : Set E) :=
  le_antisymm (convexHull_min (outline_subset_convexHull3 A B C) (convex_convexHull ℝ _))
    (convexHull_mono (vertices_subset_outline A B C))

private theorem affineSpan_outline (A B C : E) :
    affineSpan ℝ (outline A B C) = affineSpan ℝ ({A, B, C} : Set E) := by
  refine le_antisymm ?_ (affineSpan_mono ℝ (vertices_subset_outline A B C))
  rw [affineSpan_le]
  exact (outline_subset_convexHull3 A B C).trans (subset_affineSpan ℝ ({A, B, C} : Set E) |>
    fun h => convexHull_min h (affineSpan ℝ ({A, B, C} : Set E)).convex)

private theorem mem_outline_iff_bary (A B C x : E) :
    x ∈ outline A B C ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        (a = 0 ∨ b = 0 ∨ c = 0) ∧ x = a • A + b • B + c • C := by
  constructor
  · rintro ((⟨a, b, ha, hb, hs, rfl⟩ | ⟨b, c, hb, hc, hs, rfl⟩) | ⟨c, a, hc, ha, hs, rfl⟩)
    · exact ⟨a, b, 0, ha, hb, le_rfl, by rwa [add_zero], Or.inr (Or.inr rfl), by simp⟩
    · exact ⟨0, b, c, le_rfl, hb, hc, by rwa [zero_add], Or.inl rfl, by simp⟩
    · exact ⟨a, 0, c, ha, le_rfl, hc, by rwa [add_zero, add_comm], Or.inr (Or.inl rfl), by simp [add_comm]⟩
  · rintro ⟨a, b, c, ha, hb, hc, hs, hzero, rfl⟩
    rcases hzero with rfl | rfl | rfl
    · exact Or.inl (Or.inr ⟨b, c, hb, hc, by rwa [zero_add] at hs, by simp⟩)
    · exact Or.inr ⟨c, a, hc, ha, by rwa [add_zero, add_comm] at hs, by simp [add_comm]⟩
    · exact Or.inl (Or.inl ⟨a, b, ha, hb, by rwa [add_zero] at hs, by simp⟩)

private theorem bary_unique {A B C : E} (h : AffineIndependent ℝ ![A, B, C])
    {a1 b1 c1 a2 b2 c2 : ℝ} (hs1 : a1 + b1 + c1 = 1) (hs2 : a2 + b2 + c2 = 1)
    (heq : a1 • A + b1 • B + c1 • C = a2 • A + b2 • B + c2 • C) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have hlin : (b1 - b2) • (B - A) + (c1 - c2) • (C - A) = 0 := by
    have ha : a1 - a2 = -((b1 - b2) + (c1 - c2)) := by linarith
    have hsub : (a1 - a2) • A + (b1 - b2) • B + (c1 - c2) • C = 0 := by
      rw [← sub_eq_zero] at heq; rw [← heq]; simp only [sub_smul, sub_add_sub_comm]
    rw [ha] at hsub; rw [← hsub]
    rw [smul_sub, smul_sub, neg_smul, add_smul, neg_add,
      sub_eq_add_neg ((b1 - b2) • B), sub_eq_add_neg ((c1 - c2) • C)]
    calc (b1 - b2) • B + -((b1 - b2) • A) + ((c1 - c2) • C + -((c1 - c2) • A))
        = -((b1 - b2) • A) + (b1 - b2) • B + (-((c1 - c2) • A) + (c1 - c2) • C) := by
            rw [add_comm ((b1 - b2) • B), add_comm ((c1 - c2) • C)]
      _ = -((b1 - b2) • A) + -((c1 - c2) • A) + (b1 - b2) • B + (c1 - c2) • C := by
            rw [← add_assoc, add_assoc (-((b1 - b2) • A)),
              add_comm ((b1 - b2) • B) (-((c1 - c2) • A)), ← add_assoc]
  have hc := (affIndep3_iff_cross3_ne_zero A B C).mp h
  have hcr : (c1 - c2) • cross3 (B - A) (C - A) = 0 := by
    have : cross3 (B - A) ((b1 - b2) • (B - A) + (c1 - c2) • (C - A)) = 0 := by
      rw [hlin]; simp [cross3]
    simpa [cross3_add_right, cross3_smul_right, cross3_self] using this
  have hc0 : c1 = c2 := sub_eq_zero.mp ((smul_eq_zero.mp hcr).resolve_right hc)
  have hb0 : b1 = b2 := by
    rw [hc0, sub_self, zero_smul, add_zero, smul_eq_zero] at hlin
    exact sub_eq_zero.mp (hlin.resolve_right (sub_ne_zero.mpr (affIndep3_ne h).1.symm))
  exact ⟨by linarith, hb0, hc0⟩

private theorem mem_affineSpan3_iff_bary {A B C : E} (h : AffineIndependent ℝ ![A, B, C])
    (x : E) :
    x ∈ affineSpan ℝ ({A, B, C} : Set E) ↔
      ∃ a b c : ℝ, a + b + c = 1 ∧ x = a • A + b • B + c • C := by
  have hdir : ∀ y : E, (∃ a b c : ℝ, a + b + c = 1 ∧ y = a • A + b • B + c • C) ↔
      ∃ s t : ℝ, y - A = s • (B - A) + t • (C - A) := by
    intro y
    constructor
    · rintro ⟨a, b, c, hs, rfl⟩
      exact ⟨b, c, vec_bary_sub A B C hs⟩
    · rintro ⟨s, t, hy⟩
      have hst : 1 - s - t + s + t = 1 := by rw [add_assoc, sub_sub, sub_add_cancel]
      exact ⟨1 - s - t, s, t, hst,
        ((eq_add_of_sub_eq' (vec_bary_sub A B C hst)).trans (by rw [← hy, add_sub_cancel])).symm⟩
  rw [hdir]
  constructor
  · intro hx
    have hsub : affineSpan ℝ ({A, B, C} : Set E) ≤
        AffineSubspace.mk' A (Submodule.span ℝ {B - A, C - A}) := by
      rw [affineSpan_le]
      rintro y (rfl | rfl | rfl)
      · simp [AffineSubspace.mem_mk']
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (Set.mem_insert _ _))
      · exact AffineSubspace.mem_mk'.mpr (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    have hm : x - A ∈ Submodule.span ℝ ({B - A, C - A} : Set E) := by
      simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hsub hx
    rw [Submodule.mem_span_pair] at hm
    rcases hm with ⟨s, t, hst⟩
    exact ⟨s, t, hst.symm⟩
  · rintro ⟨s, t, hst⟩
    have _ := h
    have hA : A ∈ affineSpan ℝ ({A, B, C} : Set E) := subset_affineSpan ℝ _ (Set.mem_insert _ _)
    have hBA : B - A ∈ (affineSpan ℝ ({A, B, C} : Set E)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hA
    have hCA : C - A ∈ (affineSpan ℝ ({A, B, C} : Set E)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))) hA
    have hdir_mem : x - A ∈ (affineSpan ℝ ({A, B, C} : Set E)).direction := by
      rw [hst]
      exact Submodule.add_mem _ (Submodule.smul_mem _ s hBA) (Submodule.smul_mem _ t hCA)
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdir_mem hA

private theorem mem_affineSpan3_iff_inner {A B C : E} (h : AffineIndependent ℝ ![A, B, C])
    (x : E) :
    x ∈ affineSpan ℝ ({A, B, C} : Set E) ↔
      inner ℝ (cross3 (B - A) (C - A)) (x - A) = 0 := by
  rw [mem_affineSpan3_iff_bary h]
  set n := cross3 (B - A) (C - A)
  have hn : n ≠ 0 := (affIndep3_iff_cross3_ne_zero A B C).mp h
  constructor
  · rintro ⟨a, b, c, hs, rfl⟩
    have : (a • A + b • B + c • C) - A = b • (B - A) + c • (C - A) :=
      vec_bary_sub A B C hs
    rw [this, inner_add_right, inner_smul_right, inner_smul_right,
      inner_cross3_left, inner_cross3_right, mul_zero, mul_zero, add_zero]
  · intro h0
    set u := B - A
    set v := C - A
    set w := x - A
    have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn
    set s := inner ℝ (cross3 w v) n / inner ℝ n n
    set t := inner ℝ (cross3 u w) n / inner ℝ n n
    have hst : 1 - s - t + s + t = 1 := by rw [add_assoc, sub_sub, sub_add_cancel]
    refine ⟨1 - s - t, s, t, hst, ?_⟩
    suffices hdiff : w = s • u + t • v from
      ((eq_add_of_sub_eq' (vec_bary_sub A B C hst)).trans (by rw [← hdiff]; exact add_sub_cancel A x)).symm
    set d := w - s • u - t • v
    have hdn : inner ℝ n d = 0 := by
      have hnu : inner ℝ n u = 0 := inner_cross3_left u v
      have hnv : inner ℝ n v = 0 := inner_cross3_right u v
      simp only [d, inner_sub_right, inner_smul_right, h0, hnu, hnv, mul_zero, sub_zero]
    have hdu : inner ℝ (cross3 d v) n = 0 := by
      have hcd : cross3 d v = cross3 w v - s • cross3 u v := by
        refine vec3_ext ?_ ?_ ?_ <;>
          simp only [d, cross3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
      have hneq : cross3 u v = n := rfl
      rw [hcd, hneq, inner_sub_left, inner_smul_left, conj_trivial]
      simp only [s, div_mul_cancel₀ _ hnn.ne', sub_self]
    have hdv : inner ℝ (cross3 u d) n = 0 := by
      have hcd : cross3 u d = cross3 u w - t • cross3 u v := by
        refine vec3_ext ?_ ?_ ?_ <;>
          simp only [d, cross3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
      have hneq : cross3 u v = n := rfl
      rw [hcd, hneq, inner_sub_left, inner_smul_left, conj_trivial]
      simp only [t, div_mul_cancel₀ _ hnn.ne', sub_self]
    have hdd : inner ℝ d d = 0 := by
      have hlag : inner ℝ d d * inner ℝ n n =
          inner ℝ n d ^ 2 + inner ℝ (cross3 n d) (cross3 n d) := by
        have := cross3_norm_sq n d; linarith
      have hnd1 : inner ℝ (cross3 n d) u = 0 := by
        rw [inner_cross3_cycle, cross3_anticomm d u, inner_neg_left, hdv, neg_zero]
      have hnd2 : inner ℝ (cross3 n d) v = 0 := by
        rw [inner_cross3_cycle, hdu]
      have hnd3 : inner ℝ (cross3 n d) n = 0 := inner_cross3_left n d
      have hnd0 : cross3 n d = 0 := by
        set q := cross3 n d
        have hqn : inner ℝ q q * inner ℝ n n = 0 := by
          have hkey : inner ℝ q q * inner ℝ (cross3 u v) (cross3 u v) =
              inner ℝ q (cross3 u v) ^ 2 +
                inner ℝ v v * inner ℝ q u ^ 2 + inner ℝ u u * inner ℝ q v ^ 2 -
                2 * inner ℝ u v * inner ℝ q u * inner ℝ q v := by
            simp only [inner_eq_sum3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            ring
          have hneq : cross3 u v = n := rfl
          rw [hneq] at hkey
          rw [hkey, hnd1, hnd2, hnd3]; ring
        exact inner_self_eq_zero.mp ((mul_eq_zero.mp hqn).resolve_right hnn.ne')
      rw [hdn, hnd0, inner_zero_left] at hlag
      have h0' : inner ℝ d d * inner ℝ n n = 0 := by linarith
      exact (mul_eq_zero.mp h0').resolve_right hnn.ne'
    have hd0 : d = 0 := inner_self_eq_zero.mp hdd
    calc w = d + s • u + t • v := by dsimp only [d]; rw [add_assoc, sub_sub, sub_add_cancel]
      _ = s • u + t • v := by rw [hd0, zero_add]

private theorem sOppSide_plane_iff {A B C : E} (h : AffineIndependent ℝ ![A, B, C]) (U V : E) :
    (affineSpan ℝ (outline A B C)).SOppSide U V ↔
      inner ℝ (cross3 (B - A) (C - A)) (U - A) *
        inner ℝ (cross3 (B - A) (C - A)) (V - A) < 0 := by
  rw [affineSpan_outline]
  set P := affineSpan ℝ ({A, B, C} : Set E)
  set n := cross3 (B - A) (C - A)
  have hP : ∀ x, x ∈ P ↔ inner ℝ n (x - A) = 0 := mem_affineSpan3_iff_inner h
  constructor
  · rintro ⟨⟨p1, hp1, p2, hp2, hray⟩, hU, hV⟩
    have hUn : inner ℝ n (U - A) ≠ 0 := fun h0 => hU ((hP U).mpr h0)
    have hVn : inner ℝ n (V - A) ≠ 0 := fun h0 => hV ((hP V).mpr h0)
    have hp1n : inner ℝ n (p1 - A) = 0 := (hP p1).mp hp1
    have hp2n : inner ℝ n (p2 - A) = 0 := (hP p2).mp hp2
    rcases hray.exists_pos (sub_ne_zero.mpr fun heq => hUn (by rw [heq, hp1n]))
      (sub_ne_zero.mpr fun heq => hVn (by rw [← heq, hp2n]))
      with ⟨r, s, hr, hs', hrs⟩
    have heq : r • (U - p1) = s • (p2 - V) := by simpa [vsub_eq_sub] using hrs
    have hin : r * inner ℝ n (U - A) = -(s * inner ℝ n (V - A)) := by
      have h1 : inner ℝ n (U - p1) = inner ℝ n (U - A) := by
        have : U - p1 = (U - A) - (p1 - A) := (sub_sub_sub_cancel_right U p1 A).symm
        rw [this, inner_sub_right, hp1n, sub_zero]
      have h2 : inner ℝ n (p2 - V) = -inner ℝ n (V - A) := by
        have : p2 - V = (p2 - A) - (V - A) := (sub_sub_sub_cancel_right p2 V A).symm
        rw [this, inner_sub_right, hp2n, zero_sub]
      have := congrArg (inner ℝ n) heq
      rw [inner_smul_right, inner_smul_right, h1, h2] at this
      linarith
    have hid : r * (inner ℝ n (U - A) * inner ℝ n (V - A)) = -(s * inner ℝ n (V - A) ^ 2) := by
      calc r * (inner ℝ n (U - A) * inner ℝ n (V - A))
          = (r * inner ℝ n (U - A)) * inner ℝ n (V - A) := by ring
        _ = -(s * inner ℝ n (V - A) ^ 2) := by rw [hin]; ring
    have hneg : r * (inner ℝ n (U - A) * inner ℝ n (V - A)) < 0 := by
      rw [hid]; exact neg_neg_of_pos (mul_pos hs' (sq_pos_of_ne_zero hVn))
    nlinarith
  · intro hmul
    set u := inner ℝ n (U - A)
    set v := inner ℝ n (V - A)
    have hu : u ≠ 0 := fun h0 => by simp [h0] at hmul
    have hv : v ≠ 0 := fun h0 => by simp [h0] at hmul
    have huv : u - v ≠ 0 := by
      intro h0; rw [sub_eq_zero.mp h0] at hmul; exact not_lt_of_ge (mul_self_nonneg v) hmul
    set t := u / (u - v)
    have ht0 : 0 < t := by
      rcases lt_or_gt_of_ne hu with h1 | h1
      · exact div_pos_of_neg_of_neg h1 (sub_neg.mpr (h1.trans (pos_of_mul_neg_right hmul h1.le)))
      · exact div_pos h1 (sub_pos.mpr ((neg_of_mul_neg_right hmul h1.le).trans h1))
    have ht1 : 0 < 1 - t := by
      have : 1 - t = -v / (u - v) := by rw [eq_div_iff huv, sub_mul, one_mul, div_mul_cancel₀ _ huv]; ring
      rw [this]
      rcases lt_or_gt_of_ne hu with h1 | h1
      · have hv : 0 < v := pos_of_mul_neg_right hmul h1.le
        exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hv) (sub_neg.mpr (h1.trans hv))
      · have hv : v < 0 := neg_of_mul_neg_right hmul h1.le
        exact div_pos (neg_pos.mpr hv) (sub_pos.mpr (hv.trans h1))
    set p : E := (1 - t) • U + t • V
    have hp : p ∈ P := by
      rw [hP]
      have : p - A = (1 - t) • (U - A) + t • (V - A) := vec_seg_sub A U V (sub_add_cancel 1 t)
      rw [this, inner_add_right, inner_smul_right, inner_smul_right]
      change (1 - t) * u + t * v = 0
      exact one_sub_div_mul_add u v huv
    refine ⟨⟨p, hp, p, hp, Or.inr (Or.inr ⟨1 - t, t, ht1, ht0, ?_⟩)⟩,
      fun hm => hu ((hP U).mp hm), fun hm => hv ((hP V).mp hm)⟩
    refine PiLp.ext fun i => ?_
    simp only [vsub_eq_sub, p, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private theorem planar_seg_hits_outline {A B C x y : E} (h : AffineIndependent ℝ ![A, B, C])
    (hx : x ∈ convexHull ℝ ({A, B, C} : Set E))
    (hy_plane : y ∈ affineSpan ℝ ({A, B, C} : Set E))
    (hy_out : y ∉ convexHull ℝ ({A, B, C} : Set E)) :
    ¬ Disjoint (segment ℝ x y) (outline A B C) := by
  rw [Set.not_disjoint_iff]
  rcases (mem_convexHull3_iff A B C x).mp hx with ⟨a1, b1, c1, ha1, hb1, hc1, hs1, rfl⟩
  rcases (mem_affineSpan3_iff_bary h y).mp hy_plane with ⟨a2, b2, c2, hs2, rfl⟩
  have hneg : a2 < 0 ∨ b2 < 0 ∨ c2 < 0 := by
    by_contra hnn
    rcases not_or.mp hnn with ⟨h1, h23⟩
    rcases not_or.mp h23 with ⟨h2, h3⟩
    exact hy_out ((mem_convexHull3_iff A B C _).mpr
      ⟨a2, b2, c2, le_of_not_gt h1, le_of_not_gt h2, le_of_not_gt h3, hs2, rfl⟩)
  let ratio (u v : ℝ) : ℝ := if v < 0 then u / (u - v) else 1
  have hr_ge0 : ∀ u v, 0 ≤ u → 0 ≤ ratio u v := by
    intro u v hu; dsimp only [ratio]; by_cases hv : v < 0
    · rw [if_pos hv]; exact div_nonneg hu (sub_pos.mpr (lt_of_lt_of_le hv hu)).le
    · rw [if_neg hv]; exact zero_le_one
  have hr_le1 : ∀ u v, 0 ≤ u → ratio u v ≤ 1 := by
    intro u v hu; dsimp only [ratio]; by_cases hv : v < 0
    · rw [if_pos hv]; exact div_le_one_of_le₀ (sub_eq_add_neg u v ▸ le_add_of_nonneg_right (neg_nonneg.mpr hv.le)) (sub_pos.mpr (lt_of_lt_of_le hv hu)).le
    · rw [if_neg hv]
  set t := min (ratio a1 a2) (min (ratio b1 b2) (ratio c1 c2))
  have ht0 : 0 ≤ t := le_min (hr_ge0 a1 a2 ha1)
    (le_min (hr_ge0 b1 b2 hb1) (hr_ge0 c1 c2 hc1))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (hr_le1 a1 a2 ha1)
  have hcoord_nn : ∀ u v, 0 ≤ u → t ≤ ratio u v → 0 ≤ (1 - t) * u + t * v := by
    intro u v hu htr
    by_cases hv : v < 0
    · simp only [ratio, if_pos hv] at htr
      have hd : 0 < u - v := sub_pos.mpr (lt_of_lt_of_le hv hu)
      have : t * (u - v) ≤ u := (le_div_iff₀ hd).mp htr
      linarith
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hu) (mul_nonneg ht0 (not_lt.mp hv))
  have hcoord_eq : ∀ u v, 0 ≤ u → v < 0 → t = ratio u v → (1 - t) * u + t * v = 0 := by
    intro u v hu hv hte
    simp only [ratio, if_pos hv] at hte
    have hd : u - v ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le hv hu)).ne'
    rw [hte]; exact one_sub_div_mul_add u v hd
  set z : E := (1 - t) • (a1 • A + b1 • B + c1 • C) + t • (a2 • A + b2 • B + c2 • C)
  refine ⟨z, ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 _, rfl⟩, ?_⟩
  rw [mem_outline_iff_bary]
  refine ⟨(1 - t) * a1 + t * a2, (1 - t) * b1 + t * b2, (1 - t) * c1 + t * c2,
    hcoord_nn a1 a2 ha1 (min_le_left _ _),
    hcoord_nn b1 b2 hb1 ((min_le_right _ _).trans (min_le_left _ _)),
    hcoord_nn c1 c2 hc1 ((min_le_right _ _).trans (min_le_right _ _)),
    by nlinarith, ?_, ?_⟩
  · have hlt1 : t < 1 := by
      rcases hneg with ha2 | hb2 | hc2
      · refine lt_of_le_of_lt (min_le_left _ _) ?_
        simp only [ratio, if_pos ha2]; exact (div_lt_one (sub_pos.mpr (lt_of_lt_of_le ha2 ha1))).mpr (sub_eq_add_neg a1 a2 ▸ lt_add_of_pos_right a1 (neg_pos.mpr ha2))
      · refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) ?_
        simp only [ratio, if_pos hb2]; exact (div_lt_one (sub_pos.mpr (lt_of_lt_of_le hb2 hb1))).mpr (sub_eq_add_neg b1 b2 ▸ lt_add_of_pos_right b1 (neg_pos.mpr hb2))
      · refine lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) ?_
        simp only [ratio, if_pos hc2]; exact (div_lt_one (sub_pos.mpr (lt_of_lt_of_le hc2 hc1))).mpr (sub_eq_add_neg c1 c2 ▸ lt_add_of_pos_right c1 (neg_pos.mpr hc2))
    have hchoice : t = ratio a1 a2 ∨ t = ratio b1 b2 ∨ t = ratio c1 c2 := by
      rcases min_cases (ratio a1 a2) (min (ratio b1 b2) (ratio c1 c2)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · rcases min_cases (ratio b1 b2) (ratio c1 c2) with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact Or.inr (Or.inl (h1.trans h2))
        · exact Or.inr (Or.inr (h1.trans h2))
    rcases hchoice with hta | htb | htc
    · have ha2 : a2 < 0 := by by_contra h0; simp only [ratio, if_neg h0] at hta; linarith
      exact Or.inl (hcoord_eq a1 a2 ha1 ha2 hta)
    · have hb2 : b2 < 0 := by by_contra h0; simp only [ratio, if_neg h0] at htb; linarith
      exact Or.inr (Or.inl (hcoord_eq b1 b2 hb1 hb2 htb))
    · have hc2 : c2 < 0 := by by_contra h0; simp only [ratio, if_neg h0] at htc; linarith
      exact Or.inr (Or.inr (hcoord_eq c1 c2 hc1 hc2 htc))
  · simp only [z, add_smul, smul_add, mul_smul]; exact PiLp.ext fun _i => by dsimp; ring

private theorem isCompact_seg (A B : E) : IsCompact (segment ℝ A B) := by
  have heq : segment ℝ A B = (fun t : ℝ => (1 - t) • A + t • B) '' Set.Icc (0 : ℝ) 1 := by
    refine Set.ext fun x => ?_
    constructor
    · rintro ⟨a, b, ha, hb, hs, rfl⟩
      exact ⟨b, ⟨hb, hs ▸ le_add_of_nonneg_left ha⟩, by dsimp only; rw [eq_sub_of_add_eq hs]⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 _, rfl⟩
  rw [heq]
  have hc : Continuous (fun t : ℝ => (1 - t) • A + t • B) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  exact isCompact_Icc.image hc

private theorem isCompact_outline (A B C : E) : IsCompact (outline A B C) :=
  ((isCompact_seg A B).union (isCompact_seg B C)).union (isCompact_seg C A)

private theorem isCompact_of_isTriangle {S : Set E} (hS : IsTriangle S) : IsCompact S := by
  rcases hS with ⟨A, B, C, _, rfl⟩
  exact isCompact_outline A B C

private theorem exists_pos_sep {S T : Set E} (hS : IsCompact S) (hT : IsCompact T)
    (hSne : S.Nonempty) (hdisj : Disjoint S T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ∀ y ∈ T, ε ≤ ‖x - y‖ := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · exact ⟨1, one_pos, fun _ _ _ hy => hy.elim⟩
  · rcases hS.exists_isMinOn hSne (Metric.continuous_infDist_pt T).continuousOn
      with ⟨x0, hx0, hmin⟩
    have hx0_not : x0 ∉ T := Set.disjoint_left.mp hdisj hx0
    have hpos : 0 < Metric.infDist x0 T :=
      (hT.isClosed.notMem_iff_infDist_pos hTne).mp hx0_not
    refine ⟨Metric.infDist x0 T, hpos, fun x hx y hy => ?_⟩
    rw [← dist_eq_norm]
    exact (hmin hx).trans (Metric.infDist_le_dist_of_mem hy)

private theorem elementaryMove_right_isTriangleSet {n : ℕ} {L L' : Fin n → Set E}
    (h : ElementaryMove L L') : IsTriangleSet L' := by
  rcases h with ⟨⟨htri, hdisj⟩, j, A, B, C, C', hABC, hLj, hC', hmiss, rfl⟩
  have hABC' : AffineIndependent ℝ ![A, B, C'] :=
    (not_mem_line_iff_affIndep3 (affIndep3_ne hABC).1).mp hC'
  have hsub : outline A B C' ⊆
      L j ∪ (convexHull ℝ ({A, C, C'} : Set E) ∪ convexHull ℝ ({B, C, C'} : Set E)) := by
    rintro x ((hx | hx) | hx)
    · exact Or.inl (hLj ▸ Or.inl (Or.inl hx))
    · exact Or.inr (Or.inr (segment_subset_convexHull (by simp) (by simp) hx))
    · exact Or.inr (Or.inl (segment_subset_convexHull (by simp) (by simp) hx))
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [Function.update_self]; exact ⟨A, B, C', hABC', rfl⟩
    · simpa [hij] using htri i
  · by_cases hij : i = j
    · subst hij
      have hkj : k ≠ i := hik.symm
      simp only [Function.update_self, Function.update_of_ne hkj]
      exact Disjoint.mono_left hsub ((hdisj i k hik).union_left (hmiss k hkj))
    · by_cases hkj : k = j
      · subst hkj
        simp only [Function.update_self, Function.update_of_ne hij]
        exact (Disjoint.mono_left hsub ((hdisj k i hik.symm).union_left (hmiss i hij))).symm
      · simp only [Function.update_of_ne hij, Function.update_of_ne hkj]
        exact hdisj i k hik

/-- Every elementary single-vertex move is reversible by a single elementary move. -/
theorem elementaryMove_symm {n : ℕ} {L L' : Fin n → Set E}
    (h : ElementaryMove L L') : ElementaryMove L' L := by
  have hL' : IsTriangleSet L' := elementaryMove_right_isTriangleSet h
  rcases h with ⟨_, j, A, B, C, C', hABC, hLj, hC', hmiss, rfl⟩
  have hABC' : AffineIndependent ℝ ![A, B, C'] :=
    (not_mem_line_iff_affIndep3 (affIndep3_ne hABC).1).mp hC'
  have hC : C ∉ line[ℝ, A, B] :=
    (not_mem_line_iff_affIndep3 (affIndep3_ne hABC).1).mpr hABC
  refine ⟨hL', j, A, B, C', C, hABC', by simp, hC, fun i hij => ?_, ?_⟩
  · simp only [Function.update_of_ne hij]
    have h1 : ({A, C', C} : Set E) = {A, C, C'} := by rw [Set.pair_comm C' C]
    have h2 : ({B, C', C} : Set E) = {B, C, C'} := by rw [Set.pair_comm C' C]
    rw [h1, h2]; exact hmiss i hij
  · funext i; refine Set.ext fun x => ?_
    by_cases hij : i = j
    · subst hij; simp [hLj]
    · simp [hij]

private theorem reflTransGen_elementaryMove_symm {n : ℕ} {L M : Fin n → Set E}
    (h : Relation.ReflTransGen ElementaryMove L M) :
    Relation.ReflTransGen ElementaryMove M L := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head (elementaryMove_symm hstep) ih

private theorem combIsotopic_iff_rtg {n : ℕ} {L M : Fin n → Set E} :
    CombIsotopic L M ↔ Relation.ReflTransGen ElementaryMove L M :=
  ⟨fun h => h.elim id reflTransGen_elementaryMove_symm, Or.inl⟩

/-- Ordered combinatorial isotopy is an equivalence relation on `n`-tuples of triangles. -/
theorem combIsotopic_equivalence (n : ℕ) : Equivalence (@CombIsotopic n) where
  refl _ := Or.inl .refl
  symm h := h.symm
  trans h1 h2 := Or.inl ((combIsotopic_iff_rtg.mp h1).trans (combIsotopic_iff_rtg.mp h2))

private def triSweep (A B C C' : E) : Set E :=
  convexHull ℝ ({A, C, C'} : Set E) ∪ convexHull ℝ ({B, C, C'} : Set E)

private theorem isCompact_triSweep (A B C C' : E) : IsCompact (triSweep A B C C') :=
  ((((Set.finite_singleton C').insert C).insert A).isCompact_convexHull ℝ).union
    ((((Set.finite_singleton C').insert C).insert B).isCompact_convexHull ℝ)

private theorem outline_disjoint_of_triSweep {A B C C' : E} {K : Set E}
    (hKd : Disjoint (outline A B C) K) (hsw : Disjoint (triSweep A B C C') K) :
    Disjoint (outline A B C') K := by
  refine Set.disjoint_left.mpr fun p hp hpK => ?_
  rcases hp with (hp | hp) | hp
  · exact Set.disjoint_left.mp hKd (Or.inl (Or.inl hp)) hpK
  · have hB : B ∈ ({B, C, C'} : Set E) := Set.mem_insert B {C, C'}
    have hC' : C' ∈ ({B, C, C'} : Set E) :=
      Set.mem_insert_of_mem B (Set.mem_insert_of_mem C (Set.mem_singleton C'))
    exact Set.disjoint_left.mp hsw (Or.inr (segment_subset_convexHull hB hC' hp)) hpK
  · have hA : A ∈ ({A, C, C'} : Set E) := Set.mem_insert A {C, C'}
    have hC' : C' ∈ ({A, C, C'} : Set E) :=
      Set.mem_insert_of_mem A (Set.mem_insert_of_mem C (Set.mem_singleton C'))
    exact Set.disjoint_left.mp hsw (Or.inl (segment_subset_convexHull hC' hA hp)) hpK

private theorem cross3_perturb_affIndep {A B C C' : E} (hABC : AffineIndependent ℝ ![A, B, C])
    (hlt0 : ‖C' - C‖ < ‖cross3 (B - A) (C - A)‖ / (4 * ‖B - A‖)) :
    AffineIndependent ℝ ![A, B, C'] := by
  set nrm := cross3 (B - A) (C - A)
  have hnrm : 0 < ‖nrm‖ := norm_pos_iff.mpr ((affIndep3_iff_cross3_ne_zero A B C).mp hABC)
  have hBA : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (affIndep3_ne hABC).1.symm)
  rw [affIndep3_iff_cross3_ne_zero]; intro h0
  have hsp : nrm = cross3 (B - A) (C - C') := by
    rw [show nrm = cross3 (B - A) (C - A) from rfl,
      show C - A = (C' - A) + (C - C') from
        ((add_comm _ _).trans (sub_add_sub_cancel C C' A)).symm,
      cross3_add_right, h0, zero_add]
  have hcs : ‖cross3 (B - A) (C - C')‖ ≤ ‖B - A‖ * ‖C - C'‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
      ← real_inner_self_eq_norm_sq, cross3_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    exact sub_le_self _ (sq_nonneg _)
  rw [norm_sub_rev] at hlt0
  have h1 : ‖nrm‖ ≤ ‖B - A‖ * (‖nrm‖ / (4 * ‖B - A‖)) :=
    (hsp ▸ hcs).trans (mul_le_mul_of_nonneg_left hlt0.le hBA.le)
  rw [← div_div, mul_div_cancel₀ _ hBA.ne'] at h1
  linarith

private theorem small_perturb_avoid_compact {A B C : E} {K : Set E}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hKc : IsCompact K)
    (hKd : Disjoint (outline A B C) K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C' : E, ‖C' - C‖ < ε →
      AffineIndependent ℝ ![A, B, C'] ∧ Disjoint (triSweep A B C C') K ∧
        Disjoint (outline A B C') K := by
  have hnrm : 0 < ‖cross3 (B - A) (C - A)‖ :=
    norm_pos_iff.mpr ((affIndep3_iff_cross3_ne_zero A B C).mp hABC)
  have hBA : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (affIndep3_ne hABC).1.symm)
  set ε0 : ℝ := ‖cross3 (B - A) (C - A)‖ / (4 * ‖B - A‖)
  have hε0 : 0 < ε0 := div_pos hnrm (mul_pos real_four_pos hBA)
  rcases exists_pos_sep (isCompact_outline A B C) hKc
    ⟨A, vertices_subset_outline A B C (Set.mem_insert _ _)⟩ hKd with ⟨ε1, hε1, hsep⟩
  refine ⟨min ε0 ε1, lt_min hε0 hε1, fun C' hC' => ?_⟩
  have hlt1 : ‖C' - C‖ < ε1 := hC'.trans_le (min_le_right _ _)
  have hsw : Disjoint (triSweep A B C C') K := by
    refine Set.disjoint_left.mpr fun p hp hpK => ?_
    have hnear : ∀ X : E,
        (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • X + b • C ∈ outline A B C) →
        p ∈ convexHull ℝ ({X, C, C'} : Set E) → False := by
      intro X hseg hpx
      rcases (mem_convexHull3_iff X C C' p).mp hpx with ⟨a, b, c, ha, hb, hc, hs, rfl⟩
      have hq := hseg a (b + c) ha (add_nonneg hb hc) ((add_assoc a b c).symm.trans hs)
      have hd : ‖(a • X + b • C + c • C') - (a • X + (b + c) • C)‖ ≤ ‖C' - C‖ := by
        have hdif : (a • X + b • C + c • C') - (a • X + (b + c) • C) = c • (C' - C) := by
          simp only [add_smul, smul_sub]; exact PiLp.ext fun _i => by dsimp; ring
        rw [hdif, norm_smul, Real.norm_of_nonneg hc]
        exact mul_le_of_le_one_left (norm_nonneg _) (hs ▸ le_add_of_nonneg_left (add_nonneg ha hb))
      rw [norm_sub_rev] at hd; linarith [hsep _ hq _ hpK]
    rcases hp with hp | hp
    · exact hnear A
        (fun a b ha hb hs => Or.inr ⟨b, a, hb, ha, (add_comm b a).trans hs, by rw [add_comm]⟩) hp
    · exact hnear B (fun a b ha hb hs => Or.inl (Or.inr ⟨a, b, ha, hb, hs, rfl⟩)) hp
  exact ⟨cross3_perturb_affIndep hABC (hC'.trans_le (min_le_left _ _)),
    hsw, outline_disjoint_of_triSweep hKd hsw⟩

private theorem small_perturb_move {n : ℕ} {L : Fin n → Set E} (hL : IsTriangleSet L)
    (j : Fin n) {A B C : E} (hABC : AffineIndependent ℝ ![A, B, C]) (hLj : L j = outline A B C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C' : E, ‖C' - C‖ < ε →
      ElementaryMove L (Function.update L j (outline A B C')) := by
  set U : Set E := ⋃ i ∈ ({i : Fin n | i ≠ j} : Set (Fin n)), L i
  rcases small_perturb_avoid_compact hABC
    ((Set.toFinite _).isCompact_biUnion fun i _ => isCompact_of_isTriangle (hL.1 i))
    (hLj ▸ Set.disjoint_iUnion₂_right.mpr fun i hi => hL.2 j i (Ne.symm hi)) with ⟨ε, hε, hmv⟩
  exact ⟨ε, hε, fun C' hC' => ⟨hL, j, A, B, C, C', hABC, hLj,
    (not_mem_line_iff_affIndep3 (affIndep3_ne hABC).1).mpr (hmv C' hC').1,
    fun i hij => (hmv C' hC').2.1.mono_right (Set.subset_biUnion_of_mem hij), rfl⟩⟩

private theorem affineEquiv_apply_comb (Φ : E ≃ᵃ[ℝ] E) {a b : ℝ} (hs : a + b = 1) (A B : E) :
    Φ (a • A + b • B) = a • Φ A + b • Φ B := by
  have ha : a = 1 - b := eq_sub_of_add_eq hs
  have h1 : a • A + b • B = AffineMap.lineMap A B b := by
    rw [ha, AffineMap.lineMap_apply_module]
  have h2 : a • Φ A + b • Φ B = AffineMap.lineMap (Φ A) (Φ B) b := by
    rw [ha, AffineMap.lineMap_apply_module]
  rw [h1, h2]
  exact (Φ : E →ᵃ[ℝ] E).apply_lineMap A B b

private theorem affineEquiv_segment (Φ : E ≃ᵃ[ℝ] E) (A B : E) :
    Φ '' segment ℝ A B = segment ℝ (Φ A) (Φ B) := by
  refine Set.ext fun y => ?_
  constructor
  · rintro ⟨x, ⟨a, b, ha, hb, hs, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, hs, (affineEquiv_apply_comb Φ hs A B).symm⟩
  · rintro ⟨a, b, ha, hb, hs, rfl⟩
    exact ⟨a • A + b • B, ⟨a, b, ha, hb, hs, rfl⟩, affineEquiv_apply_comb Φ hs A B⟩

private theorem affineEquiv_outline (Φ : E ≃ᵃ[ℝ] E) (A B C : E) :
    Φ '' outline A B C = outline (Φ A) (Φ B) (Φ C) := by
  simp only [outline, Set.image_union, affineEquiv_segment]

private theorem affineEquiv_convexHull (Φ : E ≃ᵃ[ℝ] E) (S : Set E) :
    Φ '' convexHull ℝ S = convexHull ℝ (Φ '' S) :=
  (Φ : E →ᵃ[ℝ] E).image_convexHull S

private theorem affineEquiv_affIndep3 (Φ : E ≃ᵃ[ℝ] E) {A B C : E}
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    AffineIndependent ℝ ![Φ A, Φ B, Φ C] := by
  have hcomp : ![Φ A, Φ B, Φ C] = (Φ : E →ᵃ[ℝ] E) ∘ ![A, B, C] := by
    funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  rw [hcomp]
  exact ((Φ : E →ᵃ[ℝ] E).affineIndependent_iff Φ.injective).mpr hABC

private theorem affineEquiv_isTriangle (Φ : E ≃ᵃ[ℝ] E) {S : Set E} (hS : IsTriangle S) :
    IsTriangle (Φ '' S) := by
  rcases hS with ⟨A, B, C, hABC, rfl⟩
  exact ⟨Φ A, Φ B, Φ C, affineEquiv_affIndep3 Φ hABC, affineEquiv_outline Φ A B C⟩

private theorem affineEquiv_isTriangleSet {n : ℕ} (Φ : E ≃ᵃ[ℝ] E) {L : Fin n → Set E}
    (hL : IsTriangleSet L) : IsTriangleSet (fun i => Φ '' L i) :=
  ⟨fun i => affineEquiv_isTriangle Φ (hL.1 i),
    fun i j hij => (Set.disjoint_image_iff Φ.injective).mpr (hL.2 i j hij)⟩

private theorem affineEquiv_elementaryMove {n : ℕ} (Φ : E ≃ᵃ[ℝ] E) {L L' : Fin n → Set E}
    (h : ElementaryMove L L') :
    ElementaryMove (fun i => Φ '' L i) (fun i => Φ '' L' i) := by
  rcases h with ⟨hL, j, A, B, C, C', hABC, hLj, hC', hmiss, rfl⟩
  have hABC' : AffineIndependent ℝ ![A, B, C'] :=
    (not_mem_line_iff_affIndep3 (affIndep3_ne hABC).1).mp hC'
  have hΦABC := affineEquiv_affIndep3 Φ hABC
  have hΦABC' := affineEquiv_affIndep3 Φ hABC'
  refine ⟨affineEquiv_isTriangleSet Φ hL, j, Φ A, Φ B, Φ C, Φ C', hΦABC,
    by dsimp only; rw [hLj, affineEquiv_outline],
    (not_mem_line_iff_affIndep3 (affIndep3_ne hΦABC).1).mpr hΦABC',
    fun i hij => ?_, ?_⟩
  · have hset : ∀ X Y Z : E, Φ '' ({X, Y, Z} : Set E) = {Φ X, Φ Y, Φ Z} := by
      intro X Y Z; refine Set.ext fun _ => ?_; simp [eq_comm]
    have himg : convexHull ℝ ({Φ A, Φ C, Φ C'} : Set E) ∪
        convexHull ℝ ({Φ B, Φ C, Φ C'} : Set E) =
        Φ '' (convexHull ℝ ({A, C, C'} : Set E) ∪ convexHull ℝ ({B, C, C'} : Set E)) := by
      rw [Set.image_union, affineEquiv_convexHull, affineEquiv_convexHull, hset, hset]
    rw [himg]
    exact (Set.disjoint_image_iff Φ.injective).mpr (hmiss i hij)
  · funext i; refine Set.ext fun x => ?_
    by_cases hi : i = j
    · subst hi; simp [affineEquiv_outline]
    · simp [hi]

private theorem affineEquiv_combIsotopic {n : ℕ} (Φ : E ≃ᵃ[ℝ] E) {L M : Fin n → Set E}
    (h : CombIsotopic L M) :
    CombIsotopic (fun i => Φ '' L i) (fun i => Φ '' M i) := by
  rw [combIsotopic_iff_rtg] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (affineEquiv_elementaryMove Φ hstep)

private theorem affineEquiv_uCombIsotopic {n : ℕ} (Φ : E ≃ᵃ[ℝ] E) {L M : Fin n → Set E}
    (h : UCombIsotopic L M) :
    UCombIsotopic (fun i => Φ '' L i) (fun i => Φ '' M i) := by
  rcases h with ⟨σ, hσ⟩
  exact ⟨σ, affineEquiv_combIsotopic Φ hσ⟩

private theorem affineEquiv_isTrivial {n : ℕ} (Φ : E ≃ᵃ[ℝ] E) {L : Fin n → Set E}
    (h : IsTrivial L) : IsTrivial (fun i => Φ '' L i) := by
  rcases h with ⟨M, hM, hdisj, hiso⟩
  refine ⟨fun i => Φ '' M i, affineEquiv_isTriangleSet Φ hM, fun i j hij => ?_,
    affineEquiv_uCombIsotopic Φ hiso⟩
  simp only [← affineEquiv_convexHull]
  exact (Set.disjoint_image_iff Φ.injective).mpr (hdisj i j hij)

private theorem affineEquiv_isLinkedOrd (Φ : E ≃ᵃ[ℝ] E) {Δ₁ Δ₂ : Set E}
    (h : IsLinkedOrd Δ₁ Δ₂) : IsLinkedOrd (Φ '' Δ₁) (Φ '' Δ₂) := by
  rcases h with ⟨P, hP, A, B, C, hABC, rfl, hside⟩
  have hΦABC := affineEquiv_affIndep3 Φ hABC
  have hinter : Φ '' outline A B C ∩ convexHull ℝ (Φ '' Δ₂) = {Φ P} := by
    rw [← affineEquiv_convexHull, ← Set.image_inter Φ.injective, hP, Set.image_singleton]
  refine ⟨Φ P, hinter, Φ A, Φ B, Φ C, hΦABC, affineEquiv_outline Φ A B C, ?_⟩
  have hspan : affineSpan ℝ (Φ '' Δ₂) = (affineSpan ℝ Δ₂).map (Φ : E →ᵃ[ℝ] E) :=
    (AffineSubspace.map_span (Φ : E →ᵃ[ℝ] E) Δ₂).symm
  have hsopp : ∀ U V : E, (affineSpan ℝ Δ₂).SOppSide U V →
      (affineSpan ℝ (Φ '' Δ₂)).SOppSide (Φ U) (Φ V) := by
    intro U V hs
    rw [hspan]
    exact Φ.sOppSide_map_iff.mpr hs
  rcases hside with ⟨rfl, hBC⟩ | ⟨⟨a, b, ha, hb, hs, rfl⟩, hAB⟩
  · exact Or.inl ⟨rfl, hsopp B C hBC⟩
  · exact Or.inr ⟨⟨a, b, ha, hb, hs, (affineEquiv_apply_comb Φ hs A B).symm⟩, hsopp A B hAB⟩

private theorem affineEquiv_isLinkedPair (Φ : E ≃ᵃ[ℝ] E) {Δ₁ Δ₂ : Set E} :
    IsLinkedPair (Φ '' Δ₁) (Φ '' Δ₂) ↔ IsLinkedPair Δ₁ Δ₂ := by
  constructor
  · intro ⟨h1, h2⟩
    have hpre : ∀ S : Set E, Φ.symm '' (Φ '' S) = S := fun S => Set.image_image Φ.symm Φ S ▸
      by simp
    exact ⟨hpre Δ₁ ▸ hpre Δ₂ ▸ affineEquiv_isLinkedOrd Φ.symm h1,
      hpre Δ₂ ▸ hpre Δ₁ ▸ affineEquiv_isLinkedOrd Φ.symm h2⟩
  · exact fun ⟨h1, h2⟩ => ⟨affineEquiv_isLinkedOrd Φ h1, affineEquiv_isLinkedOrd Φ h2⟩

private theorem restrict_combIsotopic {n m : ℕ} {L M : Fin n → Set E}
    (h : CombIsotopic L M) (f : Fin m ↪ Fin n) :
    CombIsotopic (L ∘ f) (M ∘ f) := by
  rw [combIsotopic_iff_rtg] at h ⊢
  induction h with
  | refl => exact .refl
  | @tail P Q _ hstep ih =>
    rcases hstep with ⟨⟨htri, hdisj⟩, j, A, B, C, C', hABC, hPj, hC', hmiss, rfl⟩
    by_cases hj : ∃ k : Fin m, f k = j
    · rcases hj with ⟨k, rfl⟩
      refine ih.tail ⟨⟨fun i => htri (f i), fun i r hir => hdisj (f i) (f r) (f.injective.ne hir)⟩,
        k, A, B, C, C', hABC, hPj, hC',
        fun i hik => hmiss (f i) (f.injective.ne hik), ?_⟩
      funext i; refine Set.ext fun x => ?_
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, f.injective.ne hik]
    · have heq : Function.update P j (outline A B C') ∘ f = P ∘ f := by
        funext i; refine Set.ext fun x => ?_
        have hne : f i ≠ j := fun h0 => hj ⟨i, h0⟩
        simp [hne]
      rw [heq]; exact ih

private theorem uCombIsotopic_equivalence (n : ℕ) : Equivalence (@UCombIsotopic n) where
  refl _ := ⟨Equiv.refl _, Or.inl .refl⟩
  symm := by
    rintro L M ⟨σ, h⟩
    have hr := restrict_combIsotopic ((combIsotopic_equivalence n).symm h) σ.symm.toEmbedding
    have heq : (M ∘ σ) ∘ σ.symm.toEmbedding = M :=
      funext fun i => congrArg M (σ.apply_symm_apply i)
    rw [heq] at hr; exact ⟨σ.symm, hr⟩
  trans := by
    rintro L M N ⟨σ, h1⟩ ⟨τ, h2⟩
    have hr : CombIsotopic (M ∘ σ) (N ∘ σ.trans τ) :=
      restrict_combIsotopic h2 σ.toEmbedding
    exact ⟨σ.trans τ, (combIsotopic_equivalence n).trans h1 hr⟩

private theorem isTrivial_uCombIsotopic_iff {n : ℕ} {L M : Fin n → Set E}
    (h : UCombIsotopic L M) : IsTrivial L ↔ IsTrivial M := by
  constructor
  · rintro ⟨N, hN, hdisj, hLN⟩
    exact ⟨N, hN, hdisj, (uCombIsotopic_equivalence n).trans
      ((uCombIsotopic_equivalence n).symm h) hLN⟩
  · rintro ⟨N, hN, hdisj, hMN⟩
    exact ⟨N, hN, hdisj, (uCombIsotopic_equivalence n).trans h hMN⟩

private theorem isTrivialPair_symm {Δ₁ Δ₂ : Set E} (h : IsTrivialPair Δ₁ Δ₂) :
    IsTrivialPair Δ₂ Δ₁ := by
  refine (isTrivial_uCombIsotopic_iff ⟨Equiv.swap 0 1, ?_⟩).mp h
  have : (![Δ₂, Δ₁] : Fin 2 → Set E) ∘ Equiv.swap 0 1 = ![Δ₁, Δ₂] := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp
  rw [this]; exact Or.inl .refl

/-! ### Section 2: General-Position-Free Signed Linking Number and Triple-Linking Chirality -/

private noncomputable def planeEval (P Q R x : E) : ℝ :=
  inner ℝ (cross3 (Q - P) (R - P)) (x - P)

private noncomputable def planeCrossPt (P Q R U V : E) : E :=
  let u := planeEval P Q R U
  let v := planeEval P Q R V
  (-v / (u - v)) • U + (u / (u - v)) • V

private theorem planeEval_comb (P Q R U V : E) {a b : ℝ} (hs : a + b = 1) :
    planeEval P Q R (a • U + b • V) = a * planeEval P Q R U + b * planeEval P Q R V := by
  simp only [planeEval]
  have : (a • U + b • V) - P = a • (U - P) + b • (V - P) := vec_seg_sub P U V hs
  rw [this, inner_add_right, inner_smul_right, inner_smul_right]

private theorem planeCrossPt_symm (P Q R U V : E) :
    planeCrossPt P Q R V U = planeCrossPt P Q R U V := by
  simp only [planeCrossPt]
  set u := planeEval P Q R U
  set v := planeEval P Q R V
  have h1 : -u / (v - u) = u / (u - v) := by
    by_cases h : u - v = 0
    · have : v - u = 0 := sub_eq_zero.mpr (sub_eq_zero.mp h).symm
      simp [h, this]
    · have hv : v - u = -(u - v) := (neg_sub u v).symm
      rw [hv, div_neg, neg_div, neg_neg]
  have h2 : v / (v - u) = -v / (u - v) := by
    by_cases h : u - v = 0
    · have : v - u = 0 := sub_eq_zero.mpr (sub_eq_zero.mp h).symm
      simp [h, this]
    · have hv : v - u = -(u - v) := (neg_sub u v).symm
      rw [hv, div_neg, neg_div]
  rw [h1, h2, add_comm]

private theorem planeCrossPt_mem_seg {P Q R U V : E}
    (hu : planeEval P Q R U ≤ 0) (hv : 0 < planeEval P Q R V) :
    planeCrossPt P Q R U V ∈ segment ℝ U V ∧
      planeEval P Q R (planeCrossPt P Q R U V) = 0 := by
  set u := planeEval P Q R U
  set v := planeEval P Q R V
  have hd : u - v < 0 := sub_neg.mpr (lt_of_le_of_lt hu hv)
  have ha : 0 ≤ -v / (u - v) := div_nonneg_of_nonpos (neg_nonpos.mpr hv.le) hd.le
  have hb : 0 ≤ u / (u - v) := div_nonneg_of_nonpos hu hd.le
  have hs : -v / (u - v) + u / (u - v) = 1 := by
    rw [← add_div, neg_add_eq_sub v u, div_self hd.ne]
  refine ⟨⟨-v / (u - v), u / (u - v), ha, hb, hs, rfl⟩, ?_⟩
  simp only [planeCrossPt]
  rw [planeEval_comb P Q R U V hs]
  change (-v / (u - v)) * u + (u / (u - v)) * v = 0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, show -v * u + u * v = 0 by ring, zero_div]

private theorem planeCrossPt_unique {P Q R U V x : E}
    (hu : planeEval P Q R U ≤ 0) (hv : 0 < planeEval P Q R V)
    (hx : x ∈ segment ℝ U V) (hx0 : planeEval P Q R x = 0) :
    x = planeCrossPt P Q R U V := by
  rcases hx with ⟨a, b, _, _, hs, rfl⟩
  rw [planeEval_comb P Q R U V hs] at hx0
  set u := planeEval P Q R U
  set v := planeEval P Q R V
  have hd : u - v ≠ 0 := (sub_neg.mpr (lt_of_le_of_lt hu hv)).ne
  have ha : a = -v / (u - v) := by
    rw [eq_div_iff hd]; nlinarith
  have hb : b = u / (u - v) := by
    rw [eq_div_iff hd]; nlinarith
  simp only [planeCrossPt, ha, hb]; rfl

private noncomputable def segSign (P Q R U V : E) : ℤ :=
  open scoped Classical in
  if planeEval P Q R U ≤ 0 ∧ 0 < planeEval P Q R V ∧
      planeCrossPt P Q R U V ∈ convexHull ℝ ({P, Q, R} : Set E) then 1
  else if planeEval P Q R V ≤ 0 ∧ 0 < planeEval P Q R U ∧
      planeCrossPt P Q R U V ∈ convexHull ℝ ({P, Q, R} : Set E) then -1
  else 0

private theorem segSign_swap (P Q R U V : E) :
    segSign P Q R V U = -segSign P Q R U V := by
  classical
  simp only [segSign]
  rw [planeCrossPt_symm P Q R U V]
  by_cases h1 : planeEval P Q R U ≤ 0 ∧ 0 < planeEval P Q R V ∧
      planeCrossPt P Q R U V ∈ convexHull ℝ ({P, Q, R} : Set E)
  · have h2 : ¬ (planeEval P Q R V ≤ 0 ∧ 0 < planeEval P Q R U ∧
        planeCrossPt P Q R U V ∈ convexHull ℝ ({P, Q, R} : Set E)) := fun h => by
      linarith [h1.2.1, h.1]
    rw [if_neg h2, if_pos h1, if_pos h1]
  · by_cases h2 : planeEval P Q R V ≤ 0 ∧ 0 < planeEval P Q R U ∧
        planeCrossPt P Q R U V ∈ convexHull ℝ ({P, Q, R} : Set E)
    · rw [if_pos h2, if_neg h1, if_pos h2]; ring
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2, neg_zero]

private theorem segSign_same_nonpos {P Q R U V : E}
    (hU : planeEval P Q R U ≤ 0) (hV : planeEval P Q R V ≤ 0) :
    segSign P Q R U V = 0 := by
  classical
  simp only [segSign]
  rw [if_neg (fun h => by linarith [h.2.1]), if_neg (fun h => by linarith [h.2.1])]

private theorem segSign_same_pos {P Q R U V : E}
    (hU : 0 < planeEval P Q R U) (hV : 0 < planeEval P Q R V) :
    segSign P Q R U V = 0 := by
  classical
  simp only [segSign]
  rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1])]

private theorem segSign_of_nonpos_pos {P Q R U V : E}
    (hU : planeEval P Q R U ≤ 0) (hV : 0 < planeEval P Q R V) :
    segSign P Q R U V =
      (open scoped Classical in
        if planeCrossPt P Q R U V ∈ convexHull ℝ ({P, Q, R} : Set E) then 1 else 0) := by
  classical
  simp only [segSign]
  by_cases hm : planeCrossPt P Q R U V ∈ convexHull ℝ ({P, Q, R} : Set E)
  · simp [hU, hV, hm]
  · rw [if_neg (fun h => hm h.2.2), if_neg (fun h => by linarith [h.1]), if_neg hm]

private theorem planar_mem_iff_of_seg_disjoint {P Q R x y : E}
    (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hx0 : planeEval P Q R x = 0) (hy0 : planeEval P Q R y = 0)
    (hdisj : Disjoint (segment ℝ x y) (outline P Q R)) :
    x ∈ convexHull ℝ ({P, Q, R} : Set E) ↔ y ∈ convexHull ℝ ({P, Q, R} : Set E) := by
  constructor
  · intro hx
    by_contra hy
    exact planar_seg_hits_outline hPQR hx ((mem_affineSpan3_iff_inner hPQR y).mpr hy0) hy hdisj
  · intro hy
    by_contra hx
    rw [segment_symm ℝ x y] at hdisj
    exact planar_seg_hits_outline hPQR hy ((mem_affineSpan3_iff_inner hPQR x).mpr hx0) hx hdisj

private theorem segSign_tri_12 {P Q R A B C : E} (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hd : Disjoint (convexHull ℝ ({A, B, C} : Set E)) (outline P Q R))
    (hA : planeEval P Q R A ≤ 0) (hB : planeEval P Q R B ≤ 0) (hC : 0 < planeEval P Q R C) :
    segSign P Q R A B + segSign P Q R B C + segSign P Q R C A = 0 := by
  obtain ⟨hmBC, h0BC⟩ := planeCrossPt_mem_seg hB hC
  obtain ⟨hmAC, h0AC⟩ := planeCrossPt_mem_seg hA hC
  have hA0 : A ∈ ({A, B, C} : Set E) := Set.mem_insert A {B, C}
  have hB0 : B ∈ ({A, B, C} : Set E) := Set.mem_insert_of_mem A (Set.mem_insert B {C})
  have hC0 : C ∈ ({A, B, C} : Set E) :=
    Set.mem_insert_of_mem A (Set.mem_insert_of_mem B (Set.mem_singleton C))
  have hseg_sub : segment ℝ (planeCrossPt P Q R B C) (planeCrossPt P Q R A C) ⊆
      convexHull ℝ ({A, B, C} : Set E) :=
    (convex_convexHull ℝ _).segment_subset
      (segment_subset_convexHull hB0 hC0 hmBC) (segment_subset_convexHull hA0 hC0 hmAC)
  have hiff := planar_mem_iff_of_seg_disjoint hPQR h0BC h0AC (Disjoint.mono_left hseg_sub hd)
  rw [segSign_same_nonpos hA hB, segSign_swap P Q R A C,
    segSign_of_nonpos_pos hB hC, segSign_of_nonpos_pos hA hC]
  by_cases h : planeCrossPt P Q R B C ∈ convexHull ℝ ({P, Q, R} : Set E)
  · rw [if_pos h, if_pos (hiff.mp h), zero_add, add_neg_cancel]
  · rw [if_neg h, if_neg (mt hiff.mpr h), zero_add, neg_zero, add_zero]

private theorem segSign_tri_21 {P Q R A B C : E} (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hd : Disjoint (convexHull ℝ ({A, B, C} : Set E)) (outline P Q R))
    (hA : planeEval P Q R A ≤ 0) (hB : 0 < planeEval P Q R B) (hC : 0 < planeEval P Q R C) :
    segSign P Q R A B + segSign P Q R B C + segSign P Q R C A = 0 := by
  obtain ⟨hmAB, h0AB⟩ := planeCrossPt_mem_seg hA hB
  obtain ⟨hmAC, h0AC⟩ := planeCrossPt_mem_seg hA hC
  have hA0 : A ∈ ({A, B, C} : Set E) := Set.mem_insert A {B, C}
  have hB0 : B ∈ ({A, B, C} : Set E) := Set.mem_insert_of_mem A (Set.mem_insert B {C})
  have hC0 : C ∈ ({A, B, C} : Set E) :=
    Set.mem_insert_of_mem A (Set.mem_insert_of_mem B (Set.mem_singleton C))
  have hseg_sub : segment ℝ (planeCrossPt P Q R A B) (planeCrossPt P Q R A C) ⊆
      convexHull ℝ ({A, B, C} : Set E) :=
    (convex_convexHull ℝ _).segment_subset
      (segment_subset_convexHull hA0 hB0 hmAB) (segment_subset_convexHull hA0 hC0 hmAC)
  have hiff := planar_mem_iff_of_seg_disjoint hPQR h0AB h0AC (Disjoint.mono_left hseg_sub hd)
  rw [segSign_same_pos hB hC, segSign_swap P Q R A C,
    segSign_of_nonpos_pos hA hB, segSign_of_nonpos_pos hA hC]
  by_cases h : planeCrossPt P Q R A B ∈ convexHull ℝ ({P, Q, R} : Set E)
  · rw [if_pos h, if_pos (hiff.mp h), add_zero, add_neg_cancel]
  · rw [if_neg h, if_neg (mt hiff.mpr h), add_zero, neg_zero, add_zero]

private theorem segSign_triangle_zero {P Q R : E} (hPQR : AffineIndependent ℝ ![P, Q, R])
    {X Y Z : E} (hdisj : Disjoint (convexHull ℝ ({X, Y, Z} : Set E)) (outline P Q R)) :
    segSign P Q R X Y + segSign P Q R Y Z + segSign P Q R Z X = 0 := by
  have h12 : ∀ {A B C : E}, Disjoint (convexHull ℝ ({A, B, C} : Set E)) (outline P Q R) →
      planeEval P Q R A ≤ 0 → planeEval P Q R B ≤ 0 → 0 < planeEval P Q R C →
      segSign P Q R A B + segSign P Q R B C + segSign P Q R C A = 0 :=
    fun hd hA hB hC => segSign_tri_12 hPQR hd hA hB hC
  have h21 : ∀ {A B C : E}, Disjoint (convexHull ℝ ({A, B, C} : Set E)) (outline P Q R) →
      planeEval P Q R A ≤ 0 → 0 < planeEval P Q R B → 0 < planeEval P Q R C →
      segSign P Q R A B + segSign P Q R B C + segSign P Q R C A = 0 :=
    fun hd hA hB hC => segSign_tri_21 hPQR hd hA hB hC
  have hcyc1 : ({Y, Z, X} : Set E) = {X, Y, Z} := by rw [Set.pair_comm Z X, Set.insert_comm Y X]
  have hcyc2 : ({Z, X, Y} : Set E) = {X, Y, Z} := by rw [Set.insert_comm Z X, Set.pair_comm Z Y]
  rcases le_or_gt (planeEval P Q R X) 0 with hX | hX <;>
    rcases le_or_gt (planeEval P Q R Y) 0 with hY | hY <;>
    rcases le_or_gt (planeEval P Q R Z) 0 with hZ | hZ
  · simp [segSign_same_nonpos hX hY, segSign_same_nonpos hY hZ, segSign_same_nonpos hZ hX]
  · exact h12 hdisj hX hY hZ
  · have := h12 (hcyc2 ▸ hdisj) hZ hX hY; linarith
  · exact h21 hdisj hX hY hZ
  · have := h12 (hcyc1 ▸ hdisj) hY hZ hX; linarith
  · have := h21 (hcyc1 ▸ hdisj) hY hZ hX; linarith
  · have := h21 (hcyc2 ▸ hdisj) hZ hX hY; linarith
  · simp [segSign_same_pos hX hY, segSign_same_pos hY hZ, segSign_same_pos hZ hX]

private noncomputable def oriLink (A B C P Q R : E) : ℤ :=
  segSign P Q R A B + segSign P Q R B C + segSign P Q R C A

private theorem oriLink_cycle1 (A B C P Q R : E) :
    oriLink B C A P Q R = oriLink A B C P Q R := by
  simp only [oriLink]; ring

private theorem oriLink_move1 {A B C C' P Q R : E} (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hmiss : Disjoint (convexHull ℝ ({A, C, C'} : Set E) ∪ convexHull ℝ ({B, C, C'} : Set E))
      (outline P Q R)) :
    oriLink A B C' P Q R = oriLink A B C P Q R := by
  have h1 := segSign_triangle_zero hPQR (Disjoint.mono_left Set.subset_union_left hmiss)
  have h2 := segSign_triangle_zero hPQR (Disjoint.mono_left Set.subset_union_right hmiss)
  simp only [oriLink]
  have hs1 := segSign_swap P Q R A C
  have hs2 := segSign_swap P Q R C' A
  have hs3 := segSign_swap P Q R B C'
  linarith

private theorem oriLink_swap1 (A B C P Q R : E) :
    oriLink A C B P Q R = -oriLink A B C P Q R := by
  simp only [oriLink, segSign_swap P Q R C A, segSign_swap P Q R B C, segSign_swap P Q R A B]
  ring

private theorem vertex_mem_of_outline_eq {A B C A' B' C' : E}
    (h : AffineIndependent ℝ ![A, B, C]) (heq : outline A B C = outline A' B' C') :
    A ∈ ({A', B', C'} : Set E) := by
  have hch : convexHull ℝ ({A, B, C} : Set E) = convexHull ℝ ({A', B', C'} : Set E) := by
    rw [← convexHull_outline, heq, convexHull_outline]
  have hmem : ∀ X : E, X ∈ ({A', B', C'} : Set E) → X = A ∨
      ∃ a b c : ℝ, a + b + c = 1 ∧ a < 1 ∧ X = a • A + b • B + c • C := fun X hX => by
    have hXc : X ∈ convexHull ℝ ({A, B, C} : Set E) := hch.symm ▸ subset_convexHull ℝ _ hX
    rcases (mem_convexHull3_iff A B C X).mp hXc with ⟨a, b, c, _, hb, hc, hs, hXe⟩
    rcases lt_or_eq_of_le (show a ≤ 1 by linarith) with hlt | rfl
    · exact Or.inr ⟨a, b, c, hs, hlt, hXe⟩
    · have hb0 : b = 0 := le_antisymm (by linarith) hb
      have hc0 : c = 0 := le_antisymm (by rw [hb0, add_zero] at hs; exact (add_eq_left.mp hs).le) hc
      exact Or.inl (by rw [hXe, one_smul, hb0, hc0, zero_smul, zero_smul, add_zero, add_zero])
  by_contra hnot
  rcases (hmem A' (Set.mem_insert _ _)).resolve_left (fun e => hnot (e.symm ▸ (Set.mem_insert _ _))) with
    ⟨a1, b1, c1, hs1, hlt1, hA'⟩
  rcases (hmem B' (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).resolve_left (fun e => hnot (e.symm ▸ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))) with
    ⟨a2, b2, c2, hs2, hlt2, hB'⟩
  rcases (hmem C' (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))).resolve_left (fun e => hnot (e.symm ▸ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))) with
    ⟨a3, b3, c3, hs3, hlt3, hC'⟩
  have hAc : A ∈ convexHull ℝ ({A', B', C'} : Set E) := hch ▸ subset_convexHull ℝ _ (Set.mem_insert _ _)
  rcases (mem_convexHull3_iff A' B' C' A).mp hAc with ⟨u, v, w, hu, hv, hw, hsu, hAe⟩
  have hlin : (u * a1 + v * a2 + w * a3) • A + (u * b1 + v * b2 + w * b3) • B +
      (u * c1 + v * c2 + w * c3) • C = (1 : ℝ) • A + (0 : ℝ) • B + (0 : ℝ) • C := by
    rw [one_smul, zero_smul, zero_smul, add_zero, add_zero]
    refine (show _ = u • A' + v • B' + w • C' by
      rw [hA', hB', hC']; exact PiLp.ext fun _ => by dsimp; ring).trans hAe.symm
  have hsum : (u * a1 + v * a2 + w * a3) + (u * b1 + v * b2 + w * b3) +
      (u * c1 + v * c2 + w * c3) = 1 := by
    calc (u * a1 + v * a2 + w * a3) + (u * b1 + v * b2 + w * b3) + (u * c1 + v * c2 + w * c3)
        = u * (a1 + b1 + c1) + v * (a2 + b2 + c2) + w * (a3 + b3 + c3) := by ring
      _ = 1 := by rw [hs1, hs2, hs3, mul_one, mul_one, mul_one, hsu]
  have ha_eq : u * a1 + v * a2 + w * a3 = 1 := (bary_unique h hsum (by rw [add_zero, add_zero]) hlin).1
  have hpos := add3_pos hu hv hw hsu (sub_pos.mpr hlt1) (sub_pos.mpr hlt2) (sub_pos.mpr hlt3)
  have hdif : u * (1 - a1) + v * (1 - a2) + w * (1 - a3) =
      (u + v + w) - (u * a1 + v * a2 + w * a3) := by ring
  linarith

private theorem abs_oriLink_perm1 {A B C A' B' C' : E}
    (h : AffineIndependent ℝ ![A, B, C]) (_h' : AffineIndependent ℝ ![A', B', C'])
    (heq : outline A B C = outline A' B' C') (P Q R : E) :
    |oriLink A B C P Q R| = |oriLink A' B' C' P Q R| := by
  have hA : A ∈ ({A', B', C'} : Set E) := vertex_mem_of_outline_eq h heq
  have hB : B ∈ ({A', B', C'} : Set E) :=
    vertex_mem_of_outline_eq (affIndep3_perm h).2.2.1 ((outline_perm A B C).2.2.1.trans heq)
  have hC : C ∈ ({A', B', C'} : Set E) :=
    vertex_mem_of_outline_eq (affIndep3_perm h).2.2.2.1 ((outline_perm A B C).2.2.2.1.trans heq)
  have hne1 := affIndep3_ne h
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    rcases hC with rfl | rfl | rfl
  all_goals try exact (hne1.1 rfl).elim
  all_goals try exact (hne1.2.1 rfl).elim
  all_goals try exact (hne1.2.2 rfl).elim
  · rfl
  · rw [oriLink_swap1, abs_neg]
  · rw [← oriLink_cycle1, oriLink_swap1, oriLink_cycle1, abs_neg]
  · rw [oriLink_cycle1]
  · rw [oriLink_cycle1, oriLink_cycle1]
  · rw [oriLink_cycle1, oriLink_swap1, abs_neg]

private theorem oriLink_of_isLinkedOrd {A B C P Q R : E}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hlink : IsLinkedOrd (outline A B C) (outline P Q R)) :
    |oriLink A B C P Q R| = 1 := by
  classical
  rcases hlink with ⟨X, hX, A', B', C', hABC', heq, hcases⟩
  rw [abs_oriLink_perm1 hABC hABC' heq]
  rw [heq, convexHull_outline] at hX
  have hXmem : X ∈ outline A' B' C' ∧ X ∈ convexHull ℝ ({P, Q, R} : Set E) := by
    have : X ∈ outline A' B' C' ∩ convexHull ℝ ({P, Q, R} : Set E) := hX.symm ▸ rfl
    exact this
  have hXuniq : ∀ y, y ∈ outline A' B' C' → y ∈ convexHull ℝ ({P, Q, R} : Set E) → y = X := by
    intro y hy1 hy2
    have : y ∈ ({X} : Set E) := hX ▸ ⟨hy1, hy2⟩
    simpa using this
  have hX0 : planeEval P Q R X = 0 :=
    (mem_affineSpan3_iff_inner hPQR X).mp
      (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex hXmem.2)
  have hne := affIndep3_ne hABC'
  rcases hcases with ⟨rfl, hBC⟩ | ⟨hopen, hAB⟩
  · rw [sOppSide_plane_iff hPQR] at hBC
    change planeEval P Q R B' * planeEval P Q R C' < 0 at hBC
    have hsegBC : segSign P Q R B' C' = 0 := by
      simp only [segSign]
      rw [if_neg, if_neg]
      · rintro ⟨hC, hB, hm⟩
        have hxs := (planeCrossPt_mem_seg hC hB).1
        rw [planeCrossPt_symm, segment_symm ℝ C' B'] at hxs
        have heqX := hXuniq _ (Or.inl (Or.inr hxs)) hm
        have hA_in : X ∈ line[ℝ, B', C'] :=
          segment_subset_convexHull (left_mem_affineSpan_pair ℝ B' C')
            (right_mem_affineSpan_pair ℝ B' C') (heqX ▸ hxs) |>
            fun k => convexHull_min (fun _ hz => hz) (line[ℝ, B', C']).convex k
        exact ((not_mem_line_iff_affIndep3 hne.2.1).mpr (affIndep3_perm hABC').2.2.1) hA_in
      · rintro ⟨hB, hC, hm⟩
        have hxs := (planeCrossPt_mem_seg hB hC).1
        have heqX := hXuniq _ (Or.inl (Or.inr hxs)) hm
        have hA_in : X ∈ line[ℝ, B', C'] :=
          convexHull_min (fun _ hz => hz) (line[ℝ, B', C']).convex
            (segment_subset_convexHull (left_mem_affineSpan_pair ℝ B' C')
              (right_mem_affineSpan_pair ℝ B' C') (heqX ▸ hxs))
        exact ((not_mem_line_iff_affIndep3 hne.2.1).mpr (affIndep3_perm hABC').2.2.1) hA_in
    rcases lt_or_gt_of_ne (show planeEval P Q R B' ≠ 0 from fun h0 => by simp [h0] at hBC)
      with hB | hB
    · have hC : 0 < planeEval P Q R C' := by nlinarith
      have hAB0 : segSign P Q R X B' = 0 := segSign_same_nonpos hX0.le hB.le
      have hCA1 : segSign P Q R C' X = -1 := by
        rw [segSign_swap, segSign_of_nonpos_pos hX0.le hC]
        have hpt : X = planeCrossPt P Q R X C' :=
          planeCrossPt_unique hX0.le hC (left_mem_segment ℝ X C') hX0
        rw [← hpt, if_pos hXmem.2]
      simp [oriLink, hAB0, hsegBC, hCA1]
    · have hC : planeEval P Q R C' < 0 := by nlinarith
      have hCA0 : segSign P Q R C' X = 0 := segSign_same_nonpos hC.le hX0.le
      have hAB1 : segSign P Q R X B' = 1 := by
        rw [segSign_of_nonpos_pos hX0.le hB]
        have hpt : X = planeCrossPt P Q R X B' :=
          planeCrossPt_unique hX0.le hB (left_mem_segment ℝ X B') hX0
        rw [← hpt, if_pos hXmem.2]
      simp [oriLink, hAB1, hsegBC, hCA0]
  · rw [sOppSide_plane_iff hPQR] at hAB
    change planeEval P Q R A' * planeEval P Q R B' < 0 at hAB
    have hXseg : X ∈ segment ℝ A' B' := openSegment_subset_segment ℝ A' B' hopen
    have hXnotBC : X ∉ segment ℝ B' C' := by
      intro hmem
      rcases hopen with ⟨a, b, ha, hb, hs, hXeq⟩
      rcases hmem with ⟨b2, c2, hb2, hc2, hs2, hXeq2⟩
      have hcomb : a • A' + b • B' + (0 : ℝ) • C' = (0 : ℝ) • A' + b2 • B' + c2 • C' := by
        simp [hXeq, hXeq2]
      obtain ⟨ha0, _, _⟩ := bary_unique hABC' (by linarith) (by linarith) hcomb
      linarith
    have hXnotCA : X ∉ segment ℝ C' A' := by
      intro hmem
      rcases hopen with ⟨a, b, ha, hb, hs, hXeq⟩
      rcases hmem with ⟨c2, a2, hc2, ha2, hs2, hXeq2⟩
      have hcomb : a • A' + b • B' + (0 : ℝ) • C' = a2 • A' + (0 : ℝ) • B' + c2 • C' := by
        simp [hXeq, ← hXeq2, add_comm]
      obtain ⟨_, hb0, _⟩ := bary_unique hABC' (by linarith) (by linarith) hcomb
      linarith
    have hsegBC : segSign P Q R B' C' = 0 := by
      simp only [segSign]; rw [if_neg, if_neg]
      · rintro ⟨hC, hB, hm⟩
        have hxs := (planeCrossPt_mem_seg hC hB).1
        rw [planeCrossPt_symm, segment_symm ℝ C' B'] at hxs
        exact hXnotBC (hXuniq _ (Or.inl (Or.inr hxs)) hm ▸ hxs)
      · rintro ⟨hB, hC, hm⟩
        have hxs := (planeCrossPt_mem_seg hB hC).1
        exact hXnotBC (hXuniq _ (Or.inl (Or.inr hxs)) hm ▸ hxs)
    have hsegCA : segSign P Q R C' A' = 0 := by
      simp only [segSign]; rw [if_neg, if_neg]
      · rintro ⟨hA, hC, hm⟩
        have hxs := (planeCrossPt_mem_seg hA hC).1
        rw [planeCrossPt_symm, segment_symm ℝ A' C'] at hxs
        exact hXnotCA (hXuniq _ (Or.inr hxs) hm ▸ hxs)
      · rintro ⟨hC, hA, hm⟩
        have hxs := (planeCrossPt_mem_seg hC hA).1
        exact hXnotCA (hXuniq _ (Or.inr hxs) hm ▸ hxs)
    rcases lt_or_gt_of_ne (show planeEval P Q R A' ≠ 0 from fun h0 => by simp [h0] at hAB)
      with hA | hA
    · have hB : 0 < planeEval P Q R B' := by nlinarith
      have hpt := planeCrossPt_unique hA.le hB hXseg hX0
      have hAB1 : segSign P Q R A' B' = 1 := by
        rw [segSign_of_nonpos_pos hA.le hB, ← hpt, if_pos hXmem.2]
      simp [oriLink, hAB1, hsegBC, hsegCA]
    · have hB : planeEval P Q R B' < 0 := by nlinarith
      rw [segment_symm ℝ A' B'] at hXseg
      have hpt := planeCrossPt_unique hB.le hA hXseg hX0
      have hAB1 : segSign P Q R A' B' = -1 := by
        rw [segSign_swap, segSign_of_nonpos_pos hB.le hA, ← hpt, if_pos hXmem.2]
      simp [oriLink, hAB1, hsegBC, hsegCA]

private theorem planeEval_swap23 (P Q R x : E) :
    planeEval P R Q x = -planeEval P Q R x := by
  simp only [planeEval, cross3_anticomm (R - P) (Q - P), inner_neg_left]

private theorem segSign_swap23_of_ne {P Q R U V : E}
    (hU : planeEval P Q R U ≠ 0) (hV : planeEval P Q R V ≠ 0) :
    segSign P R Q U V = -segSign P Q R U V := by
  classical
  have hpt : planeCrossPt P R Q U V = planeCrossPt P Q R U V := by
    have h1 : -(-planeEval P Q R V) / (-planeEval P Q R U - -planeEval P Q R V) =
        -planeEval P Q R V / (planeEval P Q R U - planeEval P Q R V) := by
      by_cases h : planeEval P Q R U - planeEval P Q R V = 0
      · have h' : -planeEval P Q R U - -planeEval P Q R V = 0 := by rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h, neg_zero]
        simp [h, h']
      · rw [show -planeEval P Q R U - -planeEval P Q R V = -(planeEval P Q R U - planeEval P Q R V) by rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub], neg_neg, div_neg, neg_div]
    have h2 : -planeEval P Q R U / (-planeEval P Q R U - -planeEval P Q R V) =
        planeEval P Q R U / (planeEval P Q R U - planeEval P Q R V) := by
      by_cases h : planeEval P Q R U - planeEval P Q R V = 0
      · have h' : -planeEval P Q R U - -planeEval P Q R V = 0 := by rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h, neg_zero]
        simp [h, h']
      · rw [show -planeEval P Q R U - -planeEval P Q R V = -(planeEval P Q R U - planeEval P Q R V) by rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub], neg_div_neg_eq]
    change (-planeEval P R Q V / (planeEval P R Q U - planeEval P R Q V)) • U +
        (planeEval P R Q U / (planeEval P R Q U - planeEval P R Q V)) • V =
      (-planeEval P Q R V / (planeEval P Q R U - planeEval P Q R V)) • U +
        (planeEval P Q R U / (planeEval P Q R U - planeEval P Q R V)) • V
    rw [planeEval_swap23 P Q R U, planeEval_swap23 P Q R V, h1, h2]
  have hset : ({P, R, Q} : Set E) = {P, Q, R} := by rw [Set.pair_comm R Q]
  rcases lt_or_gt_of_ne hU with hu | hu <;> rcases lt_or_gt_of_ne hV with hv | hv
  · rw [segSign_same_nonpos hu.le hv.le,
      segSign_same_pos (by rw [planeEval_swap23]; linarith) (by rw [planeEval_swap23]; linarith),
      neg_zero]
  · rw [segSign_swap P R Q V U, segSign_of_nonpos_pos hu.le hv,
      segSign_of_nonpos_pos (by rw [planeEval_swap23]; linarith)
        (by rw [planeEval_swap23]; linarith),
      planeCrossPt_symm P R Q U V, hpt, hset]
  · rw [segSign_swap P Q R V U, neg_neg, segSign_of_nonpos_pos hv.le hu,
      segSign_of_nonpos_pos (by rw [planeEval_swap23]; linarith)
        (by rw [planeEval_swap23]; linarith),
      planeCrossPt_symm P Q R U V, hpt, hset]
  · rw [segSign_same_pos hu hv,
      segSign_same_nonpos (by rw [planeEval_swap23]; linarith)
        (by rw [planeEval_swap23]; linarith), neg_zero]

private theorem segSign_pos_scale {P Q R U V : E} {c : ℝ} (hc : 0 < c)
    (φ : E → ℝ) (hφ : ∀ x, φ x = c * planeEval P Q R x) :
    (open scoped Classical in
      if φ U ≤ 0 ∧ 0 < φ V ∧
          ((-φ V / (φ U - φ V)) • U + (φ U / (φ U - φ V)) • V) ∈
            convexHull ℝ ({P, Q, R} : Set E) then (1 : ℤ)
      else if φ V ≤ 0 ∧ 0 < φ U ∧
          ((-φ V / (φ U - φ V)) • U + (φ U / (φ U - φ V)) • V) ∈
            convexHull ℝ ({P, Q, R} : Set E) then -1
      else 0) = segSign P Q R U V := by
  classical
  have hle : ∀ x, φ x ≤ 0 ↔ planeEval P Q R x ≤ 0 := fun x => by
    rw [hφ]; exact ⟨fun h => nonpos_of_mul_nonpos_right h hc,
      fun h => mul_nonpos_of_nonneg_of_nonpos hc.le h⟩
  have hgt : ∀ x, 0 < φ x ↔ 0 < planeEval P Q R x := fun x => by
    rw [hφ]; exact ⟨fun h => pos_of_mul_pos_right h hc.le, mul_pos hc⟩
  have hpt : (-φ V / (φ U - φ V)) • U + (φ U / (φ U - φ V)) • V = planeCrossPt P Q R U V := by
    simp only [planeCrossPt, hφ]
    have h1 : -(c * planeEval P Q R V) / (c * planeEval P Q R U - c * planeEval P Q R V) =
        -planeEval P Q R V / (planeEval P Q R U - planeEval P Q R V) := by
      rw [show -(c * planeEval P Q R V) = c * (-planeEval P Q R V) by ring,
        ← mul_sub, mul_div_mul_left _ _ hc.ne']
    have h2 : c * planeEval P Q R U / (c * planeEval P Q R U - c * planeEval P Q R V) =
        planeEval P Q R U / (planeEval P Q R U - planeEval P Q R V) := by
      rw [← mul_sub, mul_div_mul_left _ _ hc.ne']
    rw [h1, h2]
  simp only [segSign, hle, hgt, hpt]

private theorem affineEquiv_sub (Φ : E ≃ᵃ[ℝ] E) (u v : E) :
    Φ u - Φ v = (Φ.linear : E →ₗ[ℝ] E) (u - v) :=
  ((Φ : E →ᵃ[ℝ] E).linearMap_vsub u v).symm

private theorem vec3_decomp (u : E) :
    u = u 0 • (!₂[1, 0, 0] : E) + u 1 • (!₂[0, 1, 0] : E) + u 2 • (!₂[0, 0, 1] : E) := by
  refine vec3_ext ?_ ?_ ?_ <;> simp

private noncomputable def mkBasisFun (n1 n2 n0 v : E) : E :=
  !₂[inner ℝ n1 v, inner ℝ n2 v, inner ℝ n0 v]

private noncomputable def mkBasisInv (n1 n2 n0 w : E) : E :=
  let d := inner ℝ (cross3 n1 n2) n0
  (w 0 / d) • cross3 n2 n0 + (w 1 / d) • cross3 n0 n1 + (w 2 / d) • cross3 n1 n2

private theorem mkBasisFun_add (n1 n2 n0 u v : E) :
    mkBasisFun n1 n2 n0 (u + v) = mkBasisFun n1 n2 n0 u + mkBasisFun n1 n2 n0 v := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [mkBasisFun, inner_add_right]

private theorem mkBasisFun_smul (n1 n2 n0 : E) (c : ℝ) (u : E) :
    mkBasisFun n1 n2 n0 (c • u) = c • mkBasisFun n1 n2 n0 u := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [mkBasisFun, inner_smul_right]

private theorem mkBasis_left_inv {n1 n2 n0 : E} (hdet : inner ℝ (cross3 n1 n2) n0 ≠ 0) (v : E) :
    mkBasisInv n1 n2 n0 (mkBasisFun n1 n2 n0 v) = v := by
  set d := inner ℝ (cross3 n1 n2) n0
  have hid : inner ℝ n1 v • cross3 n2 n0 + inner ℝ n2 v • cross3 n0 n1 +
      inner ℝ n0 v • cross3 n1 n2 = d • v := by
    refine vec3_ext ?_ ?_ ?_ <;>
      simp only [d, inner_eq_sum3, cross3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  have hsc := congrArg ((d⁻¹ : ℝ) • ·) hid
  rw [smul_smul, inv_mul_cancel₀ hdet, one_smul] at hsc
  simp only [mkBasisInv, mkBasisFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, div_eq_inv_mul, ← smul_smul, ← smul_add]
  exact hsc

private theorem mkBasis_right_inv {n1 n2 n0 : E} (hdet : inner ℝ (cross3 n1 n2) n0 ≠ 0) (w : E) :
    mkBasisFun n1 n2 n0 (mkBasisInv n1 n2 n0 w) = w := by
  have hd : ∀ a b c : E, inner ℝ a (cross3 b c) = inner ℝ (cross3 b c) a :=
    fun a b c => real_inner_comm (cross3 b c) a
  have h1 : inner ℝ (cross3 n2 n0) n1 = inner ℝ (cross3 n1 n2) n0 :=
    (inner_cross3_cycle n1 n2 n0).symm
  have h2 : inner ℝ (cross3 n0 n1) n2 = inner ℝ (cross3 n1 n2) n0 :=
    inner_cross3_cycle n0 n1 n2
  refine vec3_ext ?_ ?_ ?_ <;>
    simp only [mkBasisFun, mkBasisInv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, inner_add_right, inner_smul_right, hd, inner_cross3_left,
      inner_cross3_right, h1, h2, mul_zero, add_zero, zero_add, div_mul_cancel₀ _ hdet]

private noncomputable def mkBasisAffineEquiv (n1 n2 n0 A1 A2 A0 : E)
    (hdet : inner ℝ (cross3 n1 n2) n0 ≠ 0) : E ≃ᵃ[ℝ] E :=
  let eL : E ≃ₗ[ℝ] E :=
    { toFun := mkBasisFun n1 n2 n0
      map_add' := mkBasisFun_add n1 n2 n0
      map_smul' := mkBasisFun_smul n1 n2 n0
      invFun := mkBasisInv n1 n2 n0
      left_inv := mkBasis_left_inv hdet
      right_inv := mkBasis_right_inv hdet }
  eL.toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ E !₂[-inner ℝ n1 A1, -inner ℝ n2 A2, -inner ℝ n0 A0])

private theorem mkBasisAffineEquiv_apply (n1 n2 n0 A1 A2 A0 : E)
    (hdet : inner ℝ (cross3 n1 n2) n0 ≠ 0) (p : E) :
    mkBasisAffineEquiv n1 n2 n0 A1 A2 A0 hdet p =
      !₂[inner ℝ n1 (p - A1), inner ℝ n2 (p - A2), inner ℝ n0 (p - A0)] := by
  refine vec3_ext ?_ ?_ ?_ <;>
    simp only [mkBasisAffineEquiv, mkBasisFun, AffineEquiv.trans_apply,
      LinearEquiv.coe_toAffineEquiv, AffineEquiv.constVAdd_apply, vadd_eq_add, PiLp.add_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, inner_sub_right] <;> ring

private theorem planeEval_xzero {P Q R : E} (hP : P 0 = 0) (hQ : Q 0 = 0) (hR : R 0 = 0) (x : E) :
    planeEval P Q R x = (cross3 (Q - P) (R - P)) 0 * x 0 := by
  simp only [planeEval, inner_eq_sum3, cross3, PiLp.sub_apply, hP, hQ, hR,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem axis_interval_two_one {U V W : E}
    (hUz : U 2 = 0) (hVz : V 2 = 0) (hWz : W 2 = 0)
    (hUx : U 0 < 0) (hVx : 0 < V 0) (hWx : 0 < W 0)
    (hor : 0 < (cross3 (V - U) (W - U)) 2) :
    ∃ c d : ℝ, c < d ∧
      {y : ℝ | !₂[0, y, 0] ∈ convexHull ℝ ({U, V, W} : Set E)} = Set.Icc c d ∧
      {y : ℝ | !₂[0, y, 0] ∈ outline U V W} = {c, d} := by
  set c := (-U 0 * V 1 + V 0 * U 1) / (V 0 - U 0)
  set d := (-U 0 * W 1 + W 0 * U 1) / (W 0 - U 0)
  have hdV : 0 < V 0 - U 0 := sub_pos.mpr (hUx.trans hVx)
  have hdW : 0 < W 0 - U 0 := sub_pos.mpr (hUx.trans hWx)
  have hUneg : 0 < -U 0 := neg_pos.mpr hUx
  have hor2 : 0 < (V 0 - U 0) * (W 1 - U 1) - (V 1 - U 1) * (W 0 - U 0) := by
    simpa [cross3] using hor
  have hcd : c < d := by
    simp only [c, d]
    rw [div_lt_div_iff₀ hdV hdW]
    have hid : (-U 0 * W 1 + W 0 * U 1) * (V 0 - U 0) - (-U 0 * V 1 + V 0 * U 1) * (W 0 - U 0) =
        (-U 0) * ((V 0 - U 0) * (W 1 - U 1) - (V 1 - U 1) * (W 0 - U 0)) := by ring
    linarith [mul_pos hUneg hor2]
  have hcpt : (V 0 / (V 0 - U 0)) • U + (-U 0 / (V 0 - U 0)) • V = !₂[0, c, 0] := by
    refine vec3_ext ?_ ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hUz, hVz, c]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, show V 0 * U 0 + -U 0 * V 0 = 0 by ring, zero_div]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; ring
    · ring
  have hdpt : (W 0 / (W 0 - U 0)) • U + (-U 0 / (W 0 - U 0)) • W = !₂[0, d, 0] := by
    refine vec3_ext ?_ ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hUz, hWz, d]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, show W 0 * U 0 + -U 0 * W 0 = 0 by ring, zero_div]
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; ring
    · ring
  have hc_seg : !₂[0, c, 0] ∈ segment ℝ U V :=
    ⟨V 0 / (V 0 - U 0), -U 0 / (V 0 - U 0), div_nonneg hVx.le hdV.le,
      div_nonneg hUneg.le hdV.le, by rw [← add_div, ← sub_eq_add_neg, div_self hdV.ne'], hcpt⟩
  have hd_seg : !₂[0, d, 0] ∈ segment ℝ W U :=
    ⟨-U 0 / (W 0 - U 0), W 0 / (W 0 - U 0), div_nonneg hUneg.le hdW.le,
      div_nonneg hWx.le hdW.le, by rw [← add_div, ← sub_eq_neg_add, div_self hdW.ne'], by rw [add_comm]; exact hdpt⟩
  refine ⟨c, d, hcd, ?_, ?_⟩
  · refine Set.ext fun y => ?_
    constructor
    · intro hy
      rcases (mem_convexHull3_iff U V W !₂[0, y, 0]).mp hy with ⟨a, b, e, _, hb, he, hs, heq⟩
      have hx0 : a * U 0 + b * V 0 + e * W 0 = 0 := by
        have := congrArg (fun p : E => p 0) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
        exact this.symm
      have hy0 : y = a * U 1 + b * V 1 + e * W 1 := by
        have := congrArg (fun p : E => p 1) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one] at this
        exact this
      set s := b * (V 0 - U 0) / (-U 0)
      set t := e * (W 0 - U 0) / (-U 0)
      have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hb hdV.le) hUneg.le
      have ht0 : 0 ≤ t := div_nonneg (mul_nonneg he hdW.le) hUneg.le
      have hlin : b * (V 0 - U 0) + e * (W 0 - U 0) = -U 0 := by
        have ha' : a = 1 - b - e := sub3_1 hs
        rw [ha'] at hx0; linarith
      have hst : s + t = 1 := by
        simp only [s, t, ← add_div, hlin, div_self hUneg.ne']
      have hyeq : y = s * c + t * d := by
        have hsc : s * c = b * (-U 0 * V 1 + V 0 * U 1) / (-U 0) := by
          exact div_mul_cancel_mid b (-U 0) _ (V 0 - U 0) hdV.ne'
        have htd : t * d = e * (-U 0 * W 1 + W 0 * U 1) / (-U 0) := by
          exact div_mul_cancel_mid e (-U 0) _ (W 0 - U 0) hdW.ne'
        rw [hsc, htd, ← add_div, eq_div_iff hUneg.ne', hy0]
        have ha' : a = 1 - b - e := sub3_1 hs
        rw [ha']
        calc ((1 - b - e) * U 1 + b * V 1 + e * W 1) * -U 0
            = b * (-U 0 * V 1 + V 0 * U 1) + e * (-U 0 * W 1 + W 0 * U 1) +
                U 1 * (-U 0 - (b * (V 0 - U 0) + e * (W 0 - U 0))) := by ring
          _ = b * (-U 0 * V 1 + V 0 * U 1) + e * (-U 0 * W 1 + W 0 * U 1) := by
                rw [hlin, sub_self, mul_zero, add_zero]
      refine ⟨?_, ?_⟩
      · have : y - c = t * (d - c) := by rw [hyeq, show s = 1 - t from eq_sub_of_add_eq hst]; ring
        linarith [mul_nonneg ht0 (sub_pos.mpr hcd).le]
      · have : d - y = s * (d - c) := by rw [hyeq, show t = 1 - s from eq_sub_of_add_eq' hst]; ring
        linarith [mul_nonneg hs0 (sub_pos.mpr hcd).le]
    · rintro ⟨hcy, hyd⟩
      have h1 : !₂[0, c, 0] ∈ convexHull ℝ ({U, V, W} : Set E) :=
        segment_subset_convexHull (Set.mem_insert U _)
          (Set.mem_insert_of_mem U (Set.mem_insert V _)) hc_seg
      have h2 : !₂[0, d, 0] ∈ convexHull ℝ ({U, V, W} : Set E) :=
        segment_subset_convexHull
          (Set.mem_insert_of_mem U (Set.mem_insert_of_mem V (Set.mem_singleton W)))
          (Set.mem_insert U _) hd_seg
      have hdcd : 0 < d - c := sub_pos.mpr hcd
      set t := (y - c) / (d - c)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hcy) hdcd.le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (d - y) / (d - c) := by rw [eq_div_iff hdcd.ne', sub_mul, one_mul, div_mul_cancel₀ _ hdcd.ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hyd) hdcd.le
      have hm := convex_convexHull ℝ ({U, V, W} : Set E) h1 h2 ht1 ht0 (sub_add_cancel 1 t)
      have hpt : (1 - t) • (!₂[0, c, 0] : E) + t • (!₂[0, d, 0] : E) = !₂[0, y, 0] := by
        refine vec3_ext ?_ ?_ ?_ <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, t]
        rw [eq_comm, ← sub_eq_zero]; calc y - ((1 - (y - c) / (d - c)) * c + (y - c) / (d - c) * d)
            = y - c - (y - c) / (d - c) * (d - c) := by ring
          _ = 0 := by rw [div_mul_cancel₀ _ hdcd.ne', sub_self]
      rwa [hpt] at hm
  · refine Set.ext fun y => ?_
    constructor
    · rintro ((⟨a, b, ha, hb, hs, heq⟩ | ⟨a, b, ha, hb, hs, heq⟩) | ⟨a, b, ha, hb, hs, heq⟩)
      · have hx0 : a * U 0 + b * V 0 = 0 := by
          simpa using congrArg (fun p : E => p 0) heq
        have hy0 : a * U 1 + b * V 1 = y := by
          simpa using congrArg (fun p : E => p 1) heq
        have hbv : b * (V 0 - U 0) = -U 0 := by rw [show a = 1 - b from eq_sub_of_add_eq hs] at hx0; linarith
        have hyc : y = c := by
          rw [← hy0, show a = 1 - b from eq_sub_of_add_eq hs]; simp only [c]; rw [eq_div_iff hdV.ne']
          calc ((1 - b) * U 1 + b * V 1) * (V 0 - U 0)
              = (b * (V 0 - U 0)) * (V 1 - U 1) + U 1 * (V 0 - U 0) := by ring
            _ = -U 0 * V 1 + V 0 * U 1 := by rw [hbv]; ring
        simp [hyc]
      · have hx0 : a * V 0 + b * W 0 = 0 := by
          simpa using congrArg (fun p : E => p 0) heq
        exact ((add2_pos ha hb hs hVx hWx).ne' hx0).elim
      · have hx0 : a * W 0 + b * U 0 = 0 := by
          simpa using congrArg (fun p : E => p 0) heq
        have hy0 : a * W 1 + b * U 1 = y := by
          simpa using congrArg (fun p : E => p 1) heq
        have haw : a * (W 0 - U 0) = -U 0 := by rw [show b = 1 - a from eq_sub_of_add_eq' hs] at hx0; linarith
        have hyd : y = d := by
          rw [← hy0, show b = 1 - a from eq_sub_of_add_eq' hs]; simp only [d]; rw [eq_div_iff hdW.ne']
          calc (a * W 1 + (1 - a) * U 1) * (W 0 - U 0)
              = (a * (W 0 - U 0)) * (W 1 - U 1) + U 1 * (W 0 - U 0) := by ring
            _ = -U 0 * W 1 + W 0 * U 1 := by rw [haw]; ring
        simp [hyd]
    · rintro (rfl | rfl)
      · exact Or.inl (Or.inl hc_seg)
      · exact Or.inr hd_seg

private theorem axis_interval_one_two {U V W : E}
    (hUz : U 2 = 0) (hVz : V 2 = 0) (hWz : W 2 = 0)
    (hUx : 0 < U 0) (hVx : V 0 < 0) (hWx : W 0 < 0)
    (hor : 0 < (cross3 (V - U) (W - U)) 2) :
    ∃ c d : ℝ, c < d ∧
      {y : ℝ | !₂[0, y, 0] ∈ convexHull ℝ ({U, V, W} : Set E)} = Set.Icc c d ∧
      {y : ℝ | !₂[0, y, 0] ∈ outline U V W} = {c, d} := by
  let neg : E → E := fun p => !₂[-p 0, -p 1, p 2]
  let eNeg : E ≃ₗ[ℝ] E :=
    { toFun := neg
      map_add' := fun u v => by refine vec3_ext ?_ ?_ ?_ <;> simp [neg] <;> ring
      map_smul' := fun s u => by refine vec3_ext ?_ ?_ ?_ <;> simp [neg]
      invFun := neg
      left_inv := fun u => by refine vec3_ext ?_ ?_ ?_ <;> simp [neg]
      right_inv := fun u => by refine vec3_ext ?_ ?_ ?_ <;> simp [neg] }
  let Φ : E ≃ᵃ[ℝ] E := eNeg.toAffineEquiv
  have hcr_neg : 0 < (cross3 (neg V - neg U) (neg W - neg U)) 2 := by
    have : (cross3 (neg V - neg U) (neg W - neg U)) 2 = (cross3 (V - U) (W - U)) 2 := by
      simp only [neg, cross3, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    linarith
  rcases axis_interval_two_one (U := neg U) (V := neg V) (W := neg W)
    hUz hVz hWz (by simp [neg, hUx]) (by simp [neg, hVx]) (by simp [neg, hWx]) hcr_neg
    with ⟨c', d', hc'd', hch', hout'⟩
  have hΦch : ∀ (X Y Z : E) (y : ℝ),
      !₂[0, y, 0] ∈ convexHull ℝ ({neg X, neg Y, neg Z} : Set E) ↔
        !₂[0, -y, 0] ∈ convexHull ℝ ({X, Y, Z} : Set E) := by
    intro X Y Z y
    have hset : ({neg X, neg Y, neg Z} : Set E) = Φ '' {X, Y, Z} := by refine Set.ext fun _ => ?_; simp [Φ, eNeg, eq_comm]
    have hpt : (!₂[0, y, 0] : E) = Φ !₂[0, -y, 0] := by refine vec3_ext ?_ ?_ ?_ <;> simp [Φ, eNeg, neg]
    rw [hset, ← affineEquiv_convexHull, hpt, Φ.injective.mem_set_image]
  have hΦout : ∀ y : ℝ,
      !₂[0, y, 0] ∈ outline (neg U) (neg V) (neg W) ↔ !₂[0, -y, 0] ∈ outline U V W := by
    intro y
    have hpt : (!₂[0, y, 0] : E) = Φ !₂[0, -y, 0] := by refine vec3_ext ?_ ?_ ?_ <;> simp [Φ, eNeg, neg]
    change !₂[0, y, 0] ∈ outline (Φ U) (Φ V) (Φ W) ↔ _
    rw [← affineEquiv_outline, hpt, Φ.injective.mem_set_image]
  refine ⟨-d', -c', neg_lt_neg hc'd', ?_, ?_⟩
  · refine Set.ext fun y => ?_
    change !₂[0, y, 0] ∈ convexHull ℝ ({U, V, W} : Set E) ↔ y ∈ Set.Icc (-d') (-c')
    have h1 := (hΦch U V W (-y)).symm.trans (Set.ext_iff.mp hch' (-y))
    rw [neg_neg] at h1; rw [h1, Set.mem_Icc, Set.mem_Icc]
    exact ⟨fun ⟨k1, k2⟩ => ⟨neg_le.mp k2, le_neg.mp k1⟩, fun ⟨k1, k2⟩ => ⟨le_neg.mpr k2, neg_le.mpr k1⟩⟩
  · refine Set.ext fun y => ?_
    change !₂[0, y, 0] ∈ outline U V W ↔ y ∈ ({-d', -c'} : Set ℝ)
    have h1 := (hΦout (-y)).symm.trans (Set.ext_iff.mp hout' (-y))
    rw [neg_neg] at h1; rw [h1]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => h.elim (fun k => Or.inr (neg_eq_iff_eq_neg.mp k)) (fun k => Or.inl (neg_eq_iff_eq_neg.mp k)),
      fun h => h.elim (fun k => Or.inr (neg_eq_iff_eq_neg.mpr k)) (fun k => Or.inl (neg_eq_iff_eq_neg.mpr k))⟩

private theorem axis_interval_coord {A B C : E}
    (hAz : A 2 = 0) (hBz : B 2 = 0) (hCz : C 2 = 0)
    (hAx : A 0 ≠ 0) (hBx : B 0 ≠ 0) (hCx : C 0 ≠ 0)
    (hpos : 0 < (cross3 (B - A) (C - A)) 2) :
    (∀ p ∈ convexHull ℝ ({A, B, C} : Set E), p 0 ≠ 0) ∨
    ∃ c d : ℝ, c < d ∧
      {y : ℝ | !₂[0, y, 0] ∈ convexHull ℝ ({A, B, C} : Set E)} = Set.Icc c d ∧
      {y : ℝ | !₂[0, y, 0] ∈ outline A B C} = {c, d} := by
  have hcr1 : (cross3 (C - B) (A - B)) 2 = (cross3 (B - A) (C - A)) 2 := by
    simp only [cross3, PiLp.sub_apply, Matrix.cons_val]; ring
  have hcr2 : (cross3 (A - C) (B - C)) 2 = (cross3 (B - A) (C - A)) 2 := by
    simp only [cross3, PiLp.sub_apply, Matrix.cons_val]; ring
  have hset1 : ({B, C, A} : Set E) = {A, B, C} := by rw [Set.pair_comm C A, Set.insert_comm B A]
  have hset2 : ({C, A, B} : Set E) = {A, B, C} := by rw [Set.insert_comm C A, Set.pair_comm C B]
  rcases lt_or_gt_of_ne hAx with hA | hA <;>
    rcases lt_or_gt_of_ne hBx with hB | hB <;>
    rcases lt_or_gt_of_ne hCx with hC | hC
  · refine Or.inl fun p hp => ?_
    rcases (mem_convexHull3_iff A B C p).mp hp with ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    have hlt : a * A 0 + b * B 0 + c * C 0 < 0 := add3_neg ha hb hc hs hA hB hC
    simpa using hlt.ne
  · rcases axis_interval_one_two hCz hAz hBz hC hA hB (hcr2 ▸ hpos) with ⟨c, d, hcd, h1, h2⟩
    exact Or.inr ⟨c, d, hcd, by rwa [hset2] at h1, by rwa [(outline_perm A B C).2.2.2.1] at h2⟩
  · rcases axis_interval_one_two hBz hCz hAz hB hC hA (hcr1 ▸ hpos) with ⟨c, d, hcd, h1, h2⟩
    exact Or.inr ⟨c, d, hcd, by rwa [hset1] at h1, by rwa [(outline_perm A B C).2.2.1] at h2⟩
  · exact Or.inr (axis_interval_two_one hAz hBz hCz hA hB hC hpos)
  · exact Or.inr (axis_interval_one_two hAz hBz hCz hA hB hC hpos)
  · rcases axis_interval_two_one hBz hCz hAz hB hC hA (hcr1 ▸ hpos) with ⟨c, d, hcd, h1, h2⟩
    exact Or.inr ⟨c, d, hcd, by rwa [hset1] at h1, by rwa [(outline_perm A B C).2.2.1] at h2⟩
  · rcases axis_interval_two_one hCz hAz hBz hC hA hB (hcr2 ▸ hpos) with ⟨c, d, hcd, h1, h2⟩
    exact Or.inr ⟨c, d, hcd, by rwa [hset2] at h1, by rwa [(outline_perm A B C).2.2.2.1] at h2⟩
  · refine Or.inl fun p hp => ?_
    rcases (mem_convexHull3_iff A B C p).mp hp with ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    have hgt : 0 < a * A 0 + b * B 0 + c * C 0 := add3_pos ha hb hc hs hA hB hC
    simpa using hgt.ne'

-- ============================================================================
-- Section 3: Linking criterion, coordinate-plane general position, pair
-- dichotomy, and acyclic unlinking
-- ============================================================================

private theorem combIsotopic_refl {n : ℕ} (L : Fin n → Set E) : CombIsotopic L L :=
  (combIsotopic_equivalence n).refl L

private theorem combIsotopic_symm {n : ℕ} {L M : Fin n → Set E} (h : CombIsotopic L M) :
    CombIsotopic M L :=
  (combIsotopic_equivalence n).symm h

private theorem combIsotopic_trans {n : ℕ} {L M K : Fin n → Set E}
    (h1 : CombIsotopic L M) (h2 : CombIsotopic M K) : CombIsotopic L K :=
  (combIsotopic_equivalence n).trans h1 h2

private theorem outline_subset_convexHull (A B C : E) :
    outline A B C ⊆ convexHull ℝ ({A, B, C} : Set E) := by
  rw [← convexHull_outline]; exact subset_convexHull ℝ _

private theorem cross3_zero_right (u : E) : cross3 u 0 = 0 := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [cross3]

private theorem isLinkedOrd_of_oriLink_ne_zero {A B C P Q R : E}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hdisj : Disjoint (outline A B C) (outline P Q R))
    (hne : oriLink A B C P Q R ≠ 0) :
    IsLinkedOrd (outline A B C) (outline P Q R) := by
  classical
  have hsorted : ∀ {X Y Z : E}, AffineIndependent ℝ ![X, Y, Z] →
      Disjoint (outline X Y Z) (outline P Q R) → oriLink X Y Z P Q R ≠ 0 →
      planeEval P Q R X ≤ planeEval P Q R Y → planeEval P Q R Y ≤ planeEval P Q R Z →
      IsLinkedOrd (outline X Y Z) (outline P Q R) := by
    intro X Y Z hXYZ hd ho hXY hYZ
    set u := planeEval P Q R X
    set v := planeEval P Q R Y
    set w := planeEval P Q R Z
    have hch : convexHull ℝ (outline P Q R) = convexHull ℝ ({P, Q, R} : Set E) :=
      convexHull_outline P Q R
    have hmem_zero : ∀ q ∈ convexHull ℝ ({P, Q, R} : Set E), planeEval P Q R q = 0 := fun q hq =>
      (mem_affineSpan3_iff_inner hPQR q).mp
        (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex hq)
    have hopen_cross : ∀ {U V : E}, planeEval P Q R U < 0 → 0 < planeEval P Q R V →
        planeCrossPt P Q R U V ∈ openSegment ℝ U V ∧
          (∀ q ∈ segment ℝ U V, planeEval P Q R q = 0 → q = planeCrossPt P Q R U V) ∧
          (affineSpan ℝ (outline P Q R)).SOppSide U V := by
      intro U V hU hV
      have hdUV : planeEval P Q R U - planeEval P Q R V < 0 := sub_neg.mpr (hU.trans hV)
      refine ⟨⟨-planeEval P Q R V / (planeEval P Q R U - planeEval P Q R V),
          planeEval P Q R U / (planeEval P Q R U - planeEval P Q R V),
          div_pos_of_neg_of_neg (neg_neg_of_pos hV) hdUV, div_pos_of_neg_of_neg hU hdUV,
          by rw [← add_div, neg_add_eq_sub (planeEval P Q R V) (planeEval P Q R U), div_self hdUV.ne], rfl⟩,
        fun q hq hq0 => planeCrossPt_unique hU.le hV hq hq0, ?_⟩
      rw [sOppSide_plane_iff hPQR]
      exact mul_neg_of_neg_of_pos hU hV
    have hseg_same : ∀ {U V : E},
        (planeEval P Q R U < 0 ∧ planeEval P Q R V < 0) ∨
        (0 < planeEval P Q R U ∧ 0 < planeEval P Q R V) →
        ∀ q ∈ segment ℝ U V, planeEval P Q R q ≠ 0 := by
      intro U V hUV q ⟨a, b, ha, hb, hs, hq⟩
      rw [← hq, planeEval_comb P Q R U V hs]
      rcases hUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (add2_neg ha hb hs h1 h2).ne
      · exact (add2_pos ha hb hs h1 h2).ne'
    have hseg_zpos : ∀ {U V : E}, planeEval P Q R U = 0 → 0 < planeEval P Q R V →
        ∀ q ∈ segment ℝ U V, planeEval P Q R q = 0 → q = U := fun hU hV q hq hq0 =>
      (planeCrossPt_unique hU.le hV hq hq0).trans
        (planeCrossPt_unique hU.le hV (left_mem_segment ℝ _ _) hU).symm
    have hseg_negz : ∀ {U V : E}, planeEval P Q R U < 0 → planeEval P Q R V = 0 →
        ∀ q ∈ segment ℝ U V, planeEval P Q R q = 0 → q = V := by
      intro U V hU hV q ⟨a, b, _, _, hs, hq⟩ hq0
      rw [← hq, planeEval_comb P Q R U V hs, hV, mul_zero, add_zero] at hq0
      have ha0 : a = 0 := (mul_eq_zero.mp hq0).resolve_right hU.ne
      rw [← hq, ha0, show b = 1 by linarith, zero_smul, one_smul, zero_add]
    have htwo_pts : ∀ {p1 p2 : E},
        (∀ q, q ∈ outline X Y Z ∧ q ∈ convexHull ℝ ({P, Q, R} : Set E) ↔
          (q = p1 ∨ q = p2) ∧ q ∈ convexHull ℝ ({P, Q, R} : Set E)) →
        (if p1 ∈ convexHull ℝ ({P, Q, R} : Set E) then (1 : ℤ) else 0) -
          (if p2 ∈ convexHull ℝ ({P, Q, R} : Set E) then 1 else 0) ≠ 0 →
        (outline X Y Z ∩ convexHull ℝ (outline P Q R) = {p1}) ∨
        (outline X Y Z ∩ convexHull ℝ (outline P Q R) = {p2}) := by
      intro p1 p2 hiff hdiff
      rw [hch]
      by_cases h1 : p1 ∈ convexHull ℝ ({P, Q, R} : Set E) <;>
        by_cases h2 : p2 ∈ convexHull ℝ ({P, Q, R} : Set E)
      · simp [h1, h2] at hdiff
      · refine Or.inl (Set.ext fun q => ?_)
        change (q ∈ outline X Y Z ∧ q ∈ convexHull ℝ ({P, Q, R} : Set E)) ↔ q = p1
        rw [hiff]
        exact ⟨fun ⟨ho', hq⟩ => ho'.resolve_right fun h => h2 (h ▸ hq),
          fun h => ⟨Or.inl h, h ▸ h1⟩⟩
      · refine Or.inr (Set.ext fun q => ?_)
        change (q ∈ outline X Y Z ∧ q ∈ convexHull ℝ ({P, Q, R} : Set E)) ↔ q = p2
        rw [hiff]
        exact ⟨fun ⟨ho', hq⟩ => ho'.resolve_left fun h => h1 (h ▸ hq),
          fun h => ⟨Or.inr h, h ▸ h2⟩⟩
      · simp [h1, h2] at hdiff
    have hw : 0 < w := by
      by_contra hnw
      have hw0 : w ≤ 0 := le_of_not_gt hnw
      exact ho (by simp [oriLink,
        segSign_same_nonpos (hXY.trans (hYZ.trans hw0)) (hYZ.trans hw0),
        segSign_same_nonpos (hYZ.trans hw0) hw0,
        segSign_same_nonpos hw0 (hXY.trans (hYZ.trans hw0))])
    have hu : u ≤ 0 := by
      by_contra hnu
      have hu0 : 0 < u := lt_of_not_ge hnu
      exact ho (by simp [oriLink, segSign_same_pos hu0 (hu0.trans_le hXY),
        segSign_same_pos (hu0.trans_le hXY) (hu0.trans_le (hXY.trans hYZ)),
        segSign_same_pos (hu0.trans_le (hXY.trans hYZ)) hu0])
    rcases eq_or_lt_of_le hu with hu0 | hun
    · rcases lt_or_eq_of_le (hu0 ▸ hXY : 0 ≤ v) with hvp | hv0
      · have hp1 := (planeCrossPt_unique hu0.le hvp (left_mem_segment ℝ X Y) hu0).symm
        have hp2 := (planeCrossPt_unique hu0.le hw (left_mem_segment ℝ X Z) hu0).symm
        rw [oriLink, segSign_of_nonpos_pos hu0.le hvp, segSign_same_pos hvp hw,
          segSign_swap P Q R X Z, segSign_of_nonpos_pos hu0.le hw, hp1, hp2] at ho
        exact (ho (by ring)).elim
      · have hp1 := (planeCrossPt_unique hv0.symm.le hw (left_mem_segment ℝ Y Z) hv0.symm).symm
        have hp2 := (planeCrossPt_unique hu0.le hw (left_mem_segment ℝ X Z) hu0).symm
        have hiff := planar_mem_iff_of_seg_disjoint hPQR hu0 hv0.symm
          (Disjoint.mono_left (fun _ h => Or.inl (Or.inl h)) hd)
        rw [oriLink, segSign_same_nonpos hu0.le hv0.symm.le,
          segSign_of_nonpos_pos hv0.symm.le hw, segSign_swap P Q R X Z,
          segSign_of_nonpos_pos hu0.le hw, hp1, hp2] at ho
        by_cases hm : X ∈ convexHull ℝ ({P, Q, R} : Set E)
        · exact (ho (by simp [hm, hiff.mp hm])).elim
        · have hmY : Y ∉ convexHull ℝ ({P, Q, R} : Set E) := fun k => hm (hiff.mpr k)
          exact (ho (by simp [hm, hmY])).elim
    · rcases lt_trichotomy v 0 with hvn | hv0 | hvp
      · obtain ⟨ho1, hu1, hs1⟩ := hopen_cross hvn hw
        obtain ⟨ho2, hu2, hs2⟩ := hopen_cross hun hw
        rw [oriLink, segSign_same_nonpos hun.le hvn.le, segSign_of_nonpos_pos hvn.le hw,
          segSign_swap P Q R X Z, segSign_of_nonpos_pos hun.le hw, zero_add,
          ← sub_eq_add_neg] at ho
        have hiff : ∀ q, q ∈ outline X Y Z ∧ q ∈ convexHull ℝ ({P, Q, R} : Set E) ↔
            (q = planeCrossPt P Q R Y Z ∨ q = planeCrossPt P Q R X Z) ∧
              q ∈ convexHull ℝ ({P, Q, R} : Set E) := by
          intro q; constructor
          · rintro ⟨((h | h) | h), hq⟩
            · exact (hseg_same (Or.inl ⟨hun, hvn⟩) q h (hmem_zero q hq)).elim
            · exact ⟨Or.inl (hu1 q h (hmem_zero q hq)), hq⟩
            · rw [segment_symm ℝ Z X] at h; exact ⟨Or.inr (hu2 q h (hmem_zero q hq)), hq⟩
          · rintro ⟨(rfl | rfl), hq⟩
            · exact ⟨Or.inl (Or.inr (openSegment_subset_segment ℝ Y Z ho1)), hq⟩
            · refine ⟨Or.inr ?_, hq⟩
              rw [segment_symm ℝ Z X]; exact openSegment_subset_segment ℝ X Z ho2
        rcases htwo_pts hiff ho with h1 | h2
        · exact ⟨_, h1, Y, Z, X, (affIndep3_perm hXYZ).2.2.1,
            ((outline_perm X Y Z).2.2.1).symm, Or.inr ⟨ho1, hs1⟩⟩
        · exact ⟨_, h2, Z, X, Y, (affIndep3_perm hXYZ).2.2.2.1,
            ((outline_perm X Y Z).2.2.2.1).symm, Or.inr ⟨by rwa [openSegment_symm], hs2.symm⟩⟩
      · obtain ⟨ho2, hu2, hs2⟩ := hopen_cross hun hw
        have hp1 := (planeCrossPt_unique hv0.le hw (left_mem_segment ℝ Y Z) hv0).symm
        rw [oriLink, segSign_same_nonpos hun.le hv0.le, segSign_of_nonpos_pos hv0.le hw, hp1,
          segSign_swap P Q R X Z, segSign_of_nonpos_pos hun.le hw, zero_add,
          ← sub_eq_add_neg] at ho
        have hiff : ∀ q, q ∈ outline X Y Z ∧ q ∈ convexHull ℝ ({P, Q, R} : Set E) ↔
            (q = Y ∨ q = planeCrossPt P Q R X Z) ∧ q ∈ convexHull ℝ ({P, Q, R} : Set E) := by
          intro q; constructor
          · rintro ⟨((h | h) | h), hq⟩
            · exact ⟨Or.inl (hseg_negz hun hv0 q h (hmem_zero q hq)), hq⟩
            · exact ⟨Or.inl (hseg_zpos hv0 hw q h (hmem_zero q hq)), hq⟩
            · rw [segment_symm ℝ Z X] at h; exact ⟨Or.inr (hu2 q h (hmem_zero q hq)), hq⟩
          · rintro ⟨(h | rfl), hq⟩
            · exact ⟨Or.inl (Or.inr (h.symm ▸ left_mem_segment ℝ Y Z)), hq⟩
            · refine ⟨Or.inr ?_, hq⟩
              rw [segment_symm ℝ Z X]; exact openSegment_subset_segment ℝ X Z ho2
        rcases htwo_pts hiff ho with h1 | h2
        · exact ⟨Y, h1, Y, Z, X, (affIndep3_perm hXYZ).2.2.1,
            ((outline_perm X Y Z).2.2.1).symm, Or.inl ⟨rfl, hs2.symm⟩⟩
        · exact ⟨_, h2, Z, X, Y, (affIndep3_perm hXYZ).2.2.2.1,
            ((outline_perm X Y Z).2.2.2.1).symm, Or.inr ⟨by rwa [openSegment_symm], hs2.symm⟩⟩
      · obtain ⟨ho1, hu1, hs1⟩ := hopen_cross hun hvp
        obtain ⟨ho2, hu2, hs2⟩ := hopen_cross hun hw
        rw [oriLink, segSign_of_nonpos_pos hun.le hvp, segSign_same_pos hvp hw,
          segSign_swap P Q R X Z, segSign_of_nonpos_pos hun.le hw, add_zero,
          ← sub_eq_add_neg] at ho
        have hiff : ∀ q, q ∈ outline X Y Z ∧ q ∈ convexHull ℝ ({P, Q, R} : Set E) ↔
            (q = planeCrossPt P Q R X Y ∨ q = planeCrossPt P Q R X Z) ∧
              q ∈ convexHull ℝ ({P, Q, R} : Set E) := by
          intro q; constructor
          · rintro ⟨((h | h) | h), hq⟩
            · exact ⟨Or.inl (hu1 q h (hmem_zero q hq)), hq⟩
            · exact (hseg_same (Or.inr ⟨hvp, hw⟩) q h (hmem_zero q hq)).elim
            · rw [segment_symm ℝ Z X] at h; exact ⟨Or.inr (hu2 q h (hmem_zero q hq)), hq⟩
          · rintro ⟨(rfl | rfl), hq⟩
            · exact ⟨Or.inl (Or.inl (openSegment_subset_segment ℝ X Y ho1)), hq⟩
            · refine ⟨Or.inr ?_, hq⟩
              rw [segment_symm ℝ Z X]; exact openSegment_subset_segment ℝ X Z ho2
        rcases htwo_pts hiff ho with h1 | h2
        · exact ⟨_, h1, X, Y, Z, hXYZ, rfl, Or.inr ⟨ho1, hs1⟩⟩
        · exact ⟨_, h2, Z, X, Y, (affIndep3_perm hXYZ).2.2.2.1,
            ((outline_perm X Y Z).2.2.2.1).symm, Or.inr ⟨by rwa [openSegment_symm], hs2.symm⟩⟩
  have hp := affIndep3_perm hABC
  have hop := outline_perm A B C
  have htry : ∀ {X Y Z : E}, AffineIndependent ℝ ![X, Y, Z] → outline X Y Z = outline A B C →
      planeEval P Q R X ≤ planeEval P Q R Y → planeEval P Q R Y ≤ planeEval P Q R Z →
      IsLinkedOrd (outline A B C) (outline P Q R) := by
    intro X Y Z h1 heq hle1 hle2
    have habs := abs_oriLink_perm1 h1 hABC heq P Q R
    rw [← heq]
    refine hsorted h1 (heq.symm ▸ hdisj) (fun h0 => hne ?_) hle1 hle2
    rw [h0, abs_zero, eq_comm, abs_eq_zero] at habs; exact habs
  rcases le_total (planeEval P Q R A) (planeEval P Q R B) with hAB | hBA <;>
    rcases le_total (planeEval P Q R B) (planeEval P Q R C) with hBC | hCB <;>
    rcases le_total (planeEval P Q R A) (planeEval P Q R C) with hAC | hCA
  · exact htry hABC rfl hAB hBC
  · exact htry hABC rfl hAB hBC
  · exact htry hp.1 hop.1 hAC hCB
  · exact htry hp.2.2.2.1 hop.2.2.2.1 hCA hAB
  · exact htry hp.2.1 hop.2.1 hBA hAC
  · exact htry hp.2.2.1 hop.2.2.1 hBC hCA
  · exact htry hp.2.2.2.2 hop.2.2.2.2 hCB hBA
  · exact htry hp.2.2.2.2 hop.2.2.2.2 hCB hBA

private theorem permLin_add (σ : Fin 3 → Fin 3) (u v : E) :
    (!₂[(u + v) (σ 0), (u + v) (σ 1), (u + v) (σ 2)] : E) =
      !₂[u (σ 0), u (σ 1), u (σ 2)] + !₂[v (σ 0), v (σ 1), v (σ 2)] := by
  refine vec3_ext ?_ ?_ ?_ <;> simp

private theorem permLin_smul (σ : Fin 3 → Fin 3) (c : ℝ) (u : E) :
    (!₂[(c • u) (σ 0), (c • u) (σ 1), (c • u) (σ 2)] : E) =
      c • !₂[u (σ 0), u (σ 1), u (σ 2)] := by
  refine vec3_ext ?_ ?_ ?_ <;> simp

private theorem permLin_inv (σ : Equiv.Perm (Fin 3)) (u : E) :
    (!₂[(!₂[u (σ 0), u (σ 1), u (σ 2)] : E) (σ.symm 0),
        (!₂[u (σ 0), u (σ 1), u (σ 2)] : E) (σ.symm 1),
        (!₂[u (σ 0), u (σ 1), u (σ 2)] : E) (σ.symm 2)] : E) = u := by
  have h : ∀ i : Fin 3, (!₂[u (σ 0), u (σ 1), u (σ 2)] : E) i = u (σ i) := fun i => by
    rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  exact vec3_ext ((h _).trans (by simp)) ((h _).trans (by simp)) ((h _).trans (by simp))

private def permCoordEquiv (σ : Equiv.Perm (Fin 3)) : E ≃ᵃ[ℝ] E :=
  LinearEquiv.toAffineEquiv
    { toFun := fun u => !₂[u (σ 0), u (σ 1), u (σ 2)]
      map_add' := permLin_add σ
      map_smul' := permLin_smul σ
      invFun := fun u => !₂[u (σ.symm 0), u (σ.symm 1), u (σ.symm 2)]
      left_inv := permLin_inv σ
      right_inv := permLin_inv σ.symm }

private def cycEquiv : E ≃ᵃ[ℝ] E := permCoordEquiv (Equiv.addRight (1 : Fin 3))
private def swapXYEquiv : E ≃ᵃ[ℝ] E := permCoordEquiv (Equiv.swap (0 : Fin 3) 1)
private def rotXZEquiv : E ≃ᵃ[ℝ] E := permCoordEquiv (Equiv.swap (0 : Fin 3) 2)

private theorem diag_add (s0 s1 s2 : ℝ) (u v : E) :
    (!₂[s0 * (u + v) 0, s1 * (u + v) 1, s2 * (u + v) 2] : E) =
      !₂[s0 * u 0, s1 * u 1, s2 * u 2] + !₂[s0 * v 0, s1 * v 1, s2 * v 2] := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [mul_add]

private theorem diag_smul (s0 s1 s2 c : ℝ) (u : E) :
    (!₂[s0 * (c • u) 0, s1 * (c • u) 1, s2 * (c • u) 2] : E) =
      c • !₂[s0 * u 0, s1 * u 1, s2 * u 2] := by
  refine vec3_ext ?_ ?_ ?_ <;> simp [mul_left_comm]

private theorem diag_linv {s0 s1 s2 : ℝ} (h0 : s0 ≠ 0) (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (u : E) :
    (!₂[s0⁻¹ * (!₂[s0 * u 0, s1 * u 1, s2 * u 2] : E) 0,
        s1⁻¹ * (!₂[s0 * u 0, s1 * u 1, s2 * u 2] : E) 1,
        s2⁻¹ * (!₂[s0 * u 0, s1 * u 1, s2 * u 2] : E) 2] : E) = u := by
  exact vec3_ext (inv_mul_cancel_left₀ h0 _) (inv_mul_cancel_left₀ h1 _) (inv_mul_cancel_left₀ h2 _)

private theorem diag_rinv {s0 s1 s2 : ℝ} (h0 : s0 ≠ 0) (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (u : E) :
    (!₂[s0 * (!₂[s0⁻¹ * u 0, s1⁻¹ * u 1, s2⁻¹ * u 2] : E) 0,
        s1 * (!₂[s0⁻¹ * u 0, s1⁻¹ * u 1, s2⁻¹ * u 2] : E) 1,
        s2 * (!₂[s0⁻¹ * u 0, s1⁻¹ * u 1, s2⁻¹ * u 2] : E) 2] : E) = u := by
  exact vec3_ext (mul_inv_cancel_left₀ h0 _) (mul_inv_cancel_left₀ h1 _) (mul_inv_cancel_left₀ h2 _)

private noncomputable def diagEquiv (s0 s1 s2 : ℝ)
    (h0 : s0 ≠ 0) (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) : E ≃ᵃ[ℝ] E :=
  LinearEquiv.toAffineEquiv
    { toFun := fun u => !₂[s0 * u 0, s1 * u 1, s2 * u 2]
      map_add' := diag_add s0 s1 s2
      map_smul' := diag_smul s0 s1 s2
      invFun := fun u => !₂[s0⁻¹ * u 0, s1⁻¹ * u 1, s2⁻¹ * u 2]
      left_inv := diag_linv h0 h1 h2
      right_inv := diag_rinv h0 h1 h2 }

private noncomputable def reflXEquiv : E ≃ᵃ[ℝ] E :=
  diagEquiv (-1) 1 1 (neg_ne_zero.mpr one_ne_zero) one_ne_zero one_ne_zero

private def cycTriple (L : Fin 3 → Set E) : Fin 3 → Set E := fun i => cycEquiv '' L (i + 1)
private def uncycTriple (L : Fin 3 → Set E) : Fin 3 → Set E := fun i => cycEquiv.symm '' L (i - 1)
private def swapTriple (L : Fin 3 → Set E) : Fin 3 → Set E :=
  fun i => swapXYEquiv '' L (Equiv.swap (1 : Fin 3) 2 i)

private theorem uncyc_cycTriple (L : Fin 3 → Set E) : uncycTriple (cycTriple L) = L := by
  funext i; refine Set.ext fun p => ?_; simp [uncycTriple, cycTriple]

private theorem cyc_uncycTriple (L : Fin 3 → Set E) : cycTriple (uncycTriple L) = L := by
  funext i; refine Set.ext fun p => ?_; simp only [uncycTriple, cycTriple, Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa using hq,
    fun hp => ⟨cycEquiv.symm p, ⟨p, by simpa using hp, rfl⟩, by simp⟩⟩

private theorem cycTriple_three (L : Fin 3 → Set E) :
    cycTriple (cycTriple (cycTriple L)) = L := by
  funext i; refine Set.ext fun p => ?_
  have hi : i + 1 + 1 + 1 = i := by rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  have hc : ∀ q : E, cycEquiv (cycEquiv (cycEquiv q)) = q := fun _ => vec3_ext rfl rfl rfl
  simp only [cycTriple, hi, Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩; rwa [hc],
    fun hp => ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hc p⟩⟩

private theorem perm_combIsotopic {n : ℕ} (σ : Equiv.Perm (Fin n)) {L M : Fin n → Set E}
    (h : CombIsotopic L M) : CombIsotopic (L ∘ σ) (M ∘ σ) := by
  have hmv : ∀ {P Q : Fin n → Set E}, ElementaryMove P Q → ElementaryMove (P ∘ σ) (Q ∘ σ) := by
    rintro P Q ⟨hP, j, A, B, C, C', hABC, hPj, hC', hmiss, rfl⟩
    refine ⟨⟨fun i => hP.1 (σ i), fun i k hik => hP.2 (σ i) (σ k) (σ.injective.ne hik)⟩,
      σ.symm j, A, B, C, C', hABC, by simp [hPj], hC',
      fun i hi => hmiss (σ i) (fun he => hi (by rw [← he, σ.symm_apply_apply])), ?_⟩
    funext i; refine Set.ext fun x => ?_
    by_cases hi : i = σ.symm j
    · subst hi; simp
    · have hne : σ i ≠ j := fun he => hi (by rw [← he, σ.symm_apply_apply])
      simp [hi, hne]
  have hrtg : ∀ {P Q : Fin n → Set E}, Relation.ReflTransGen ElementaryMove P Q →
      Relation.ReflTransGen ElementaryMove (P ∘ σ) (Q ∘ σ) := by
    intro P Q hr; induction hr with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (hmv hs)
  exact h.elim (fun hr => Or.inl (hrtg hr)) (fun hr => Or.inr (hrtg hr))

private theorem uncycTriple_combIsotopic {L M : Fin 3 → Set E} (h : CombIsotopic L M) :
    CombIsotopic (uncycTriple L) (uncycTriple M) :=
  affineEquiv_combIsotopic cycEquiv.symm (perm_combIsotopic (Equiv.subRight (1 : Fin 3)) h)

private theorem perm_affine_isTrivial {n : ℕ} (Φ : E ≃ᵃ[ℝ] E) (σ : Equiv.Perm (Fin n))
    {L : Fin n → Set E} (h : IsTrivial (fun i => Φ '' L (σ i))) : IsTrivial L := by
  have h1 : IsTrivial (L ∘ σ) := by
    have h2 := affineEquiv_isTrivial Φ.symm h
    have heq : (fun i => Φ.symm '' (Φ '' L (σ i))) = L ∘ σ := funext fun i => Set.ext fun p => ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact (Φ.symm_apply_apply q).symm ▸ hq, fun hp => ⟨Φ p, ⟨p, hp, rfl⟩, Φ.symm_apply_apply p⟩⟩
    rwa [heq] at h2
  refine (isTrivial_uCombIsotopic_iff ⟨σ.symm, Or.inl ?_⟩).mpr h1
  have heq : (L ∘ σ) ∘ σ.symm = L := funext fun i => congrArg L (σ.apply_symm_apply i)
  rw [heq]

private theorem cycTriple_isTrivial {L : Fin 3 → Set E} (h : IsTrivial (cycTriple L)) :
    IsTrivial L :=
  perm_affine_isTrivial cycEquiv (Equiv.addRight (1 : Fin 3)) h

private theorem swapTriple_isTrivial {L : Fin 3 → Set E} (h : IsTrivial (swapTriple L)) :
    IsTrivial L :=
  perm_affine_isTrivial swapXYEquiv (Equiv.swap (1 : Fin 3) 2) h

private def CoordPlanes (L : Fin 3 → Set E) : Prop :=
  IsTriangleSet L ∧ (∀ p ∈ L 0, p 2 = 0) ∧ (∀ p ∈ L 1, p 0 = 0) ∧ (∀ p ∈ L 2, p 1 = 0)

private theorem coord_convexHull_zero {S : Set E} {k : Fin 3} (h : ∀ p ∈ S, p k = 0) :
    ∀ p ∈ convexHull ℝ S, p k = 0 :=
  convexHull_min (s := S) (t := {p : E | p k = 0}) h fun u hu v hv a b _ _ _ => by
    change a * u k + b * v k = 0; rw [hu, hv]; ring

private theorem cycTriple_coordPlanes {L : Fin 3 → Set E} (h : CoordPlanes L) :
    CoordPlanes (cycTriple L) := by
  refine ⟨affineEquiv_isTriangleSet cycEquiv
    ⟨fun i => h.1.1 (i + 1), fun i j hij => h.1.2 _ _ ((Equiv.addRight 1).injective.ne hij)⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact h.2.2.1 p hp
  · rintro _ ⟨p, hp, rfl⟩; exact h.2.2.2 p hp
  · rintro _ ⟨p, hp, rfl⟩; exact h.2.1 p hp

private theorem swapTriple_coordPlanes {L : Fin 3 → Set E} (h : CoordPlanes L) :
    CoordPlanes (swapTriple L) := by
  let σ := Equiv.swap (1 : Fin 3) 2
  refine ⟨affineEquiv_isTriangleSet swapXYEquiv
    ⟨fun i => h.1.1 (σ i), fun i j hij => h.1.2 _ _ (σ.injective.ne hij)⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact h.2.1 p hp
  · rintro _ ⟨p, hp, rfl⟩; exact h.2.2.2 p hp
  · rintro _ ⟨p, hp, rfl⟩; exact h.2.2.1 p hp

private def OffAxes0 (S : Set E) : Prop :=
  ∃ A B C : E, AffineIndependent ℝ ![A, B, C] ∧ S = outline A B C ∧
    A 2 = 0 ∧ B 2 = 0 ∧ C 2 = 0 ∧
    A 0 ≠ 0 ∧ B 0 ≠ 0 ∧ C 0 ≠ 0 ∧
    A 1 ≠ 0 ∧ B 1 ≠ 0 ∧ C 1 ≠ 0 ∧
    (0 : E) ∉ S

private def CoordGenPos (L : Fin 3 → Set E) : Prop :=
  CoordPlanes L ∧ OffAxes0 (L 0) ∧ OffAxes0 (cycTriple L 0) ∧
    OffAxes0 (cycTriple (cycTriple L) 0)

private theorem cycTriple_coordGenPos {L : Fin 3 → Set E} (h : CoordGenPos L) :
    CoordGenPos (cycTriple L) :=
  ⟨cycTriple_coordPlanes h.1, h.2.2.1, h.2.2.2, by rw [cycTriple_three]; exact h.2.1⟩

private theorem swapXY_offAxes0 {S : Set E} (h : OffAxes0 S) : OffAxes0 (swapXYEquiv '' S) := by
  rcases h with ⟨A, B, C, hABC, rfl, hAz, hBz, hCz, hAx, hBx, hCx, hAy, hBy, hCy, hn0⟩
  refine ⟨swapXYEquiv A, swapXYEquiv B, swapXYEquiv C, affineEquiv_affIndep3 swapXYEquiv hABC,
    affineEquiv_outline swapXYEquiv A B C, hAz, hBz, hCz, hAy, hBy, hCy, hAx, hBx, hCx, ?_⟩
  rintro ⟨p, hp, hp0⟩
  have hz : swapXYEquiv 0 = 0 := vec3_ext rfl rfl rfl
  exact hn0 (swapXYEquiv.injective (hp0.trans hz.symm) ▸ hp)

private theorem swapTriple_cyc1 (L : Fin 3 → Set E) :
    cycTriple (swapTriple L) 0 = swapXYEquiv '' (cycTriple (cycTriple L) 0) := by
  change cycEquiv '' (swapXYEquiv '' L 2) = swapXYEquiv '' (cycEquiv '' (cycEquiv '' L 2))
  refine Set.ext fun p => ?_; simp only [Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, vec3_ext rfl rfl rfl⟩,
    by rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, vec3_ext rfl rfl rfl⟩⟩

private theorem swapTriple_cyc2 (L : Fin 3 → Set E) :
    cycTriple (cycTriple (swapTriple L)) 0 = swapXYEquiv '' (cycTriple L 0) := by
  change cycEquiv '' (cycEquiv '' (swapXYEquiv '' L 1)) = swapXYEquiv '' (cycEquiv '' L 1)
  refine Set.ext fun p => ?_; simp only [Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, vec3_ext rfl rfl rfl⟩,
    by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, vec3_ext rfl rfl rfl⟩⟩

private theorem swapTriple_coordGenPos {L : Fin 3 → Set E} (h : CoordGenPos L) :
    CoordGenPos (swapTriple L) :=
  ⟨swapTriple_coordPlanes h.1, swapXY_offAxes0 h.2.1,
    (swapTriple_cyc1 L).symm ▸ swapXY_offAxes0 h.2.2.2,
    (swapTriple_cyc2 L).symm ▸ swapXY_offAxes0 h.2.2.1⟩

private theorem to_coordPlanes {L : Fin 3 → Set E} (hL : IsTriangleSet L) :
    ∃ (Φ : E ≃ᵃ[ℝ] E) (L1 : Fin 3 → Set E),
      CombIsotopic (fun i => Φ '' L i) L1 ∧ CoordPlanes L1 := by
  rcases hL.1 0 with ⟨A0, B0, C0, h0, hL0⟩
  rcases hL.1 1 with ⟨A1, B1, C1, h1, hL1⟩
  set n0 := cross3 (B0 - A0) (C0 - A0)
  have hn0 : n0 ≠ 0 := (affIndep3_iff_cross3_ne_zero A0 B0 C0).mp h0
  have hn0p : 0 < ‖n0‖ := norm_pos_iff.mpr hn0
  have hstep1 : ∃ (La : Fin 3 → Set E) (C1' : E),
      CombIsotopic L La ∧ IsTriangleSet La ∧ La 0 = L 0 ∧
      AffineIndependent ℝ ![A1, B1, C1'] ∧ La 1 = outline A1 B1 C1' ∧
      cross3 n0 (cross3 (B1 - A1) (C1' - A1)) ≠ 0 := by
    by_cases hcr : cross3 n0 (cross3 (B1 - A1) (C1 - A1)) ≠ 0
    · exact ⟨L, C1, combIsotopic_refl L, hL, rfl, h1, hL1, hcr⟩
    · have hcr0 : cross3 n0 (cross3 (B1 - A1) (C1 - A1)) = 0 := not_not.mp hcr
      set n1 := cross3 (B1 - A1) (C1 - A1)
      have hn1 : n1 ≠ 0 := (affIndep3_iff_cross3_ne_zero A1 B1 C1).mp h1
      have hu : B1 - A1 ≠ 0 := sub_ne_zero.mpr (affIndep3_ne h1).1.symm
      have hun0 : inner ℝ (B1 - A1) n0 = 0 := by
        have hsq : inner ℝ n0 n0 * inner ℝ n1 n1 = inner ℝ n0 n1 ^ 2 := by
          have := cross3_norm_sq n0 n1; rw [hcr0, inner_zero_left] at this; linarith
        set c := inner ℝ n0 n1 / inner ℝ n1 n1
        have hn1p : 0 < inner ℝ n1 n1 := real_inner_self_pos.mpr hn1
        have h00 : inner ℝ (n0 - c • n1) (n0 - c • n1) = 0 := by
          have hexp : inner ℝ (n0 - c • n1) (n0 - c • n1) =
              inner ℝ n0 n0 - 2 * c * inner ℝ n0 n1 + c ^ 2 * inner ℝ n1 n1 := by
            simp only [inner_eq_sum3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hexp]; exact mul_right_cancel₀ hn1p.ne' (by
            have hc : c * inner ℝ n1 n1 = inner ℝ n0 n1 := div_mul_cancel₀ _ hn1p.ne'
            calc (inner ℝ n0 n0 - 2 * c * inner ℝ n0 n1 + c ^ 2 * inner ℝ n1 n1) * inner ℝ n1 n1
                = inner ℝ n0 n0 * inner ℝ n1 n1 - 2 * (c * inner ℝ n1 n1) * inner ℝ n0 n1 +
                  (c * inner ℝ n1 n1) ^ 2 := by ring
              _ = 0 * inner ℝ n1 n1 := by rw [hc, zero_mul]; linarith)
        rw [sub_eq_zero.mp (inner_self_eq_zero.mp h00), inner_smul_right,
          real_inner_comm, inner_cross3_left, mul_zero]
      have hucr : cross3 (B1 - A1) n0 ≠ 0 := fun h00 => by
        have := cross3_norm_sq (B1 - A1) n0; rw [h00, inner_zero_left, hun0] at this
        nlinarith [real_inner_self_pos.mpr hu, real_inner_self_pos.mpr hn0]
      have hnew : cross3 n0 (cross3 (B1 - A1) n0) ≠ 0 := fun h00 => by
        have := cross3_norm_sq n0 (cross3 (B1 - A1) n0)
        have h0c : inner ℝ n0 (cross3 (B1 - A1) n0) = 0 := by
          rw [real_inner_comm]; exact inner_cross3_right _ _
        rw [h00, inner_zero_left, h0c] at this
        nlinarith [real_inner_self_pos.mpr hn0, real_inner_self_pos.mpr hucr]
      rcases small_perturb_move hL 1 h1 hL1 with ⟨ε, hε, hmv⟩
      set r := ε / (2 * ‖n0‖)
      have hr : 0 < r := div_pos hε (mul_pos zero_lt_two hn0p)
      set C1' := C1 + r • n0
      have hdist : ‖C1' - C1‖ < ε := by
        have : ‖C1' - C1‖ = ε / 2 := by
          simp only [C1', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, r]
          exact half_div_mul_cancel ε ‖n0‖ hn0p.ne'
        rw [this]; exact half_lt_self hε
      have hem := hmv C1' hdist
      have hLa := elementaryMove_right_isTriangleSet hem
      have hcr' : cross3 n0 (cross3 (B1 - A1) (C1' - A1)) ≠ 0 := by
        rw [show C1' - A1 = (C1 - A1) + r • n0 from add_sub_right_comm C1 (r • n0) A1,
          cross3_add_right, cross3_add_right, hcr0, zero_add,
          cross3_smul_right, cross3_smul_right]
        exact smul_ne_zero hr.ne' hnew
      have h1' : AffineIndependent ℝ ![A1, B1, C1'] :=
        (affIndep3_iff_cross3_ne_zero _ _ _).mpr fun k => hcr' (by rw [k, cross3_zero_right])
      exact ⟨_, C1', Or.inl (.single hem), hLa, by simp, h1', by simp, hcr'⟩
  rcases hstep1 with ⟨La, C1', hiso1, hLa, hLa0, h1', hLa1, hcr01⟩
  set n1 := cross3 (B1 - A1) (C1' - A1)
  set w := cross3 n0 n1
  rcases hLa.1 2 with ⟨A2, B2, C2, h2, hLa2⟩
  have hstep2 : ∃ (Lb : Fin 3 → Set E) (P2 Q2 R2 : E),
      CombIsotopic La Lb ∧ IsTriangleSet Lb ∧ Lb 0 = La 0 ∧ Lb 1 = La 1 ∧
      AffineIndependent ℝ ![P2, Q2, R2] ∧ Lb 2 = outline P2 Q2 R2 ∧
      inner ℝ (cross3 (Q2 - P2) (R2 - P2)) w ≠ 0 := by
    by_cases hdet : inner ℝ (cross3 (B2 - A2) (C2 - A2)) w ≠ 0
    · exact ⟨La, A2, B2, C2, combIsotopic_refl La, hLa, rfl, rfl, h2, hLa2, hdet⟩
    · have hdet0 : inner ℝ (cross3 (B2 - A2) (C2 - A2)) w = 0 := not_not.mp hdet
      have hmem : A2 + w ∈ affineSpan ℝ ({A2, B2, C2} : Set E) :=
        (mem_affineSpan3_iff_inner h2 (A2 + w)).mpr (by simpa using hdet0)
      rcases (mem_affineSpan3_iff_bary h2 (A2 + w)).mp hmem with ⟨a, b, c, hs, heq⟩
      have hw_eq : w = b • (B2 - A2) + c • (C2 - A2) := by
        rw [show w = (A2 + w) - A2 from (add_sub_cancel_left A2 w).symm, heq]; exact vec_bary_sub A2 B2 C2 hs
      have hbc : c ≠ 0 ∨ b ≠ 0 := by
        by_contra hnb; rcases not_or.mp hnb with ⟨hc0, hb0⟩
        exact hcr01 (by simp [w, hw_eq, not_not.mp hb0, not_not.mp hc0])
      have hone : ∀ (U V W : E) (β γ : ℝ), AffineIndependent ℝ ![U, V, W] →
          La 2 = outline U V W → w = β • (V - U) + γ • (W - U) → γ ≠ 0 →
          inner ℝ (cross3 (V - U) (W - U)) w = 0 →
          ∃ (Lb : Fin 3 → Set E) (W' : E),
            CombIsotopic La Lb ∧ IsTriangleSet Lb ∧ Lb 0 = La 0 ∧ Lb 1 = La 1 ∧
            AffineIndependent ℝ ![U, V, W'] ∧ Lb 2 = outline U V W' ∧
            inner ℝ (cross3 (V - U) (W' - U)) w ≠ 0 := by
        intro U V W β γ hUVW hL2 hw' hγ hz
        set n2 := cross3 (V - U) (W - U)
        have hn2 : n2 ≠ 0 := (affIndep3_iff_cross3_ne_zero U V W).mp hUVW
        have hn2p : 0 < ‖n2‖ := norm_pos_iff.mpr hn2
        rcases small_perturb_move hLa 2 hUVW hL2 with ⟨ε, hε, hmv⟩
        set r := ε / (2 * ‖n2‖)
        have hr : 0 < r := div_pos hε (mul_pos zero_lt_two hn2p)
        set W' := W + r • n2
        have hdist : ‖W' - W‖ < ε := by
          have : ‖W' - W‖ = ε / 2 := by
            simp only [W', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, r]
            exact half_div_mul_cancel ε ‖n2‖ hn2p.ne'
          rw [this]; exact half_lt_self hε
        have hem := hmv W' hdist
        have hLb := elementaryMove_right_isTriangleSet hem
        have hnz : inner ℝ (cross3 (V - U) (W' - U)) w ≠ 0 := by
          rw [show W' - U = (W - U) + r • n2 from add_sub_right_comm W (r • n2) U,
            cross3_add_right, inner_add_left, hz, zero_add, cross3_smul_right,
            inner_smul_left, conj_trivial, hw', inner_add_right, inner_smul_right,
            inner_smul_right, inner_cross3_left, mul_zero, zero_add]
          have hterm : inner ℝ (cross3 (V - U) n2) (W - U) = -inner ℝ n2 n2 := by
            rw [cross3_anticomm (V - U) n2, inner_neg_left, inner_cross3_cycle]
          rw [hterm]
          exact mul_ne_zero hr.ne'
            (mul_ne_zero hγ (neg_ne_zero.mpr (real_inner_self_pos.mpr hn2).ne'))
        have hUVW' : AffineIndependent ℝ ![U, V, W'] :=
          (affIndep3_iff_cross3_ne_zero _ _ _).mpr fun k => hnz (by rw [k, inner_zero_left])
        exact ⟨_, W', Or.inl (.single hem), hLb, by simp, by simp, hUVW', by simp, hnz⟩
      rcases hbc with hc | hb
      · rcases hone A2 B2 C2 b c h2 hLa2 hw_eq hc hdet0 with
          ⟨Lb, C2', hi, hs, e0, e1, h2', e2, hnz⟩
        exact ⟨Lb, A2, B2, C2', hi, hs, e0, e1, h2', e2, hnz⟩
      · rcases hone A2 C2 B2 c b (affIndep3_perm h2).1
          (hLa2.trans ((outline_perm A2 B2 C2).1).symm) (by rw [hw_eq, add_comm]) hb
          (by rw [cross3_anticomm, inner_neg_left, hdet0, neg_zero]) with
          ⟨Lb, B2', hi, hs, e0, e1, h2', e2, hnz⟩
        exact ⟨Lb, A2, C2, B2', hi, hs, e0, e1, h2', e2, hnz⟩
  rcases hstep2 with ⟨Lb, A2', B2', C2', hiso2, hLb, hLb0, hLb1, h2', hLb2, hdet2⟩
  set n2 := cross3 (B2' - A2') (C2' - A2')
  have hdet : inner ℝ (cross3 n1 n2) n0 ≠ 0 := by
    rwa [← inner_cross3_cycle n0 n1 n2, real_inner_comm]
  let Φ := mkBasisAffineEquiv n1 n2 n0 A1 A2' A0 hdet
  refine ⟨Φ, fun i => Φ '' Lb i,
    affineEquiv_combIsotopic Φ (combIsotopic_trans hiso1 hiso2),
    affineEquiv_isTriangleSet Φ hLb, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; rw [hLb0, hLa0, hL0] at hp
    simp only [Φ, mkBasisAffineEquiv_apply, Matrix.cons_val]
    exact (mem_affineSpan3_iff_inner h0 p).mp
      (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
        (outline_subset_convexHull A0 B0 C0 hp))
  · rintro _ ⟨p, hp, rfl⟩; rw [hLb1, hLa1] at hp
    simp only [Φ, mkBasisAffineEquiv_apply, Matrix.cons_val_zero]
    exact (mem_affineSpan3_iff_inner h1' p).mp
      (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
        (outline_subset_convexHull A1 B1 C1' hp))
  · rintro _ ⟨p, hp, rfl⟩; rw [hLb2] at hp
    simp only [Φ, mkBasisAffineEquiv_apply, Matrix.cons_val_one]
    exact (mem_affineSpan3_iff_inner h2' p).mp
      (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
        (outline_subset_convexHull A2' B2' C2' hp))

private theorem exists_pos_lt_avoid4 (bound r1 r2 r3 r4 : ℝ) (hb : 0 < bound) :
    ∃ t : ℝ, 0 < t ∧ t < bound ∧ t ≠ r1 ∧ t ≠ r2 ∧ t ≠ r3 ∧ t ≠ r4 := by
  let pos (r : ℝ) : ℝ := if 0 < r then r else bound
  have hp : ∀ r : ℝ, 0 < pos r := fun r => by
    dsimp only [pos]; by_cases h : 0 < r; · rw [if_pos h]; exact h
    · rw [if_neg h]; exact hb
  set m := min bound (min (min (pos r1) (pos r2)) (min (pos r3) (pos r4)))
  have hm : 0 < m :=
    lt_min hb (lt_min (lt_min (hp r1) (hp r2)) (lt_min (hp r3) (hp r4)))
  have hne : ∀ r : ℝ, m ≤ pos r → m / 2 ≠ r := fun r hle heq => by
    have hpr : pos r = r := if_pos (by linarith)
    linarith
  exact ⟨m / 2, half_pos hm, (half_lt_self hm).trans_le (min_le_left _ _),
    hne r1 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
    hne r2 ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
    hne r3 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
    hne r4 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

private theorem perturb_z_avoid {A B C : E} {K : Set E}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hAz : A 2 = 0) (hBz : B 2 = 0) (hCz : C 2 = 0)
    (hKc : IsCompact K) (hKd : Disjoint (outline A B C) K) :
    ∃ A' B' C' : E,
      AffineIndependent ℝ ![A, B, C'] ∧ AffineIndependent ℝ ![C', A, B'] ∧
      AffineIndependent ℝ ![B', C', A'] ∧
      OffAxes0 (outline A' B' C') ∧
      A' 2 = 0 ∧ B' 2 = 0 ∧ C' 2 = 0 ∧
      A' 0 ≠ 0 ∧ B' 0 ≠ 0 ∧ C' 0 ≠ 0 ∧
      A' 1 ≠ 0 ∧ B' 1 ≠ 0 ∧ C' 1 ≠ 0 ∧
      Disjoint (outline A' B' C') K ∧
      Disjoint (triSweep A B C C') K ∧
      Disjoint (triSweep C' A B B') K ∧
      Disjoint (triSweep B' C' A A') K := by
  have hone : ∀ (U V W : E), AffineIndependent ℝ ![U, V, W] →
      U 2 = 0 → V 2 = 0 → W 2 = 0 → Disjoint (outline U V W) K →
      ∃ W' : E, AffineIndependent ℝ ![U, V, W'] ∧
        Disjoint (triSweep U V W W') K ∧ Disjoint (outline U V W') K ∧
        W' 2 = 0 ∧ W' 0 ≠ 0 ∧ W' 1 ≠ 0 ∧
        (U 0 ≠ 0 → (0 : E) ∉ segment ℝ U W') ∧
        (V 0 ≠ 0 → (0 : E) ∉ segment ℝ V W') := by
    intro U V W hUVW _ _ hWz hdU
    rcases small_perturb_avoid_compact hUVW hKc hdU with ⟨ε, hε, hmv⟩
    set m : ℝ := 1 + |U 1 / U 0| + |V 1 / V 0|
    have hm : 0 < m := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)) (abs_nonneg _)
    let d : E := !₂[1, m, 0]
    have hd : 0 < ‖d‖ := norm_pos_iff.mpr fun h0 => by
      have := congrArg (fun v : E => v 0) h0; simp [d] at this
    have hsl : ∀ X Y : E, X 0 ≠ 0 → m = 1 + |X 1 / X 0| + |Y 1 / Y 0| → X 0 * m - X 1 ≠ 0 :=
      fun X Y hX hm' heq => by
        have hdiv : m = X 1 / X 0 := by rw [eq_div_iff hX]; linarith
        linarith [le_abs_self (X 1 / X 0), abs_nonneg (Y 1 / Y 0)]
    rcases exists_pos_lt_avoid4 (ε / (2 * ‖d‖)) (-W 0) (-W 1 / m)
      (-(U 0 * W 1 - U 1 * W 0) / (U 0 * m - U 1))
      (-(V 0 * W 1 - V 1 * W 0) / (V 0 * m - V 1))
      (div_pos hε (mul_pos zero_lt_two hd)) with ⟨t, ht0, htb, hn1, hn2, hn3, hn4⟩
    set W' := W + t • d
    have hdist : ‖W' - W‖ < ε := by
      simp only [W', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      have hlt := mul_lt_mul_of_pos_right htb hd
      rw [← div_div, div_mul_cancel₀ _ hd.ne'] at hlt
      linarith
    obtain ⟨hUVW', hsw, hd'⟩ := hmv W' hdist
    have hnot0 : ∀ X : E, X 0 ≠ 0 → X 0 * m - X 1 ≠ 0 →
        t ≠ -(X 0 * W 1 - X 1 * W 0) / (X 0 * m - X 1) → (0 : E) ∉ segment ℝ X W' := by
      intro X hX hslX hnt ⟨a, b, _, _, hs, heq⟩
      have hx : a * X 0 + b * W' 0 = 0 := congrArg (fun p : E => p 0) heq
      have hy : a * X 1 + b * W' 1 = 0 := congrArg (fun p : E => p 1) heq
      have hb0 : b ≠ 0 := fun h0 => by
        rw [h0, zero_mul, add_zero] at hx; rw [h0, add_zero] at hs
        exact hX ((mul_eq_zero.mp hx).resolve_left (by linarith))
      have hdet : X 0 * W' 1 - X 1 * W' 0 = 0 := (mul_eq_zero.mp (show
        b * (X 0 * W' 1 - X 1 * W' 0) = 0 by
          calc b * (X 0 * W' 1 - X 1 * W' 0)
              = X 0 * (a * X 1 + b * W' 1) - X 1 * (a * X 0 + b * W' 0) := by ring
            _ = 0 := by rw [hx, hy, mul_zero, mul_zero, sub_self])).resolve_left hb0
      have hexp : X 0 * W' 1 - X 1 * W' 0 = (X 0 * W 1 - X 1 * W 0) + t * (X 0 * m - X 1) := by
        change X 0 * (W 1 + t * m) - X 1 * (W 0 + t * 1) = _; ring
      rw [hexp] at hdet; exact hnt (by rw [eq_div_iff hslX]; linarith)
    exact ⟨W', hUVW', hsw, hd', by simp [W', d, hWz],
      fun h0 : W 0 + t * 1 = 0 => hn1 (by linarith),
      fun h0 : W 1 + t * m = 0 => hn2 (by rw [eq_div_iff hm.ne']; linarith),
      fun hU => hnot0 U hU (hsl U V hU rfl) hn3,
      fun hV => hnot0 V hV (hsl V U hV (by dsimp only [m]; ring)) hn4⟩
  rcases hone A B C hABC hAz hBz hCz hKd with ⟨C', h1, d1, hd1, hC'z, hC'0, hC'1, _, _⟩
  rcases hone C' A B (affIndep3_perm h1).2.2.2.1 hC'z hAz hBz
    ((outline_perm A B C').2.2.2.1 ▸ hd1) with ⟨B', h2, d2, hd2, hB'z, hB'0, hB'1, hnCB, _⟩
  rcases hone B' C' A (affIndep3_perm h2).2.2.2.1 hB'z hC'z hAz
    ((outline_perm C' A B').2.2.2.1 ▸ hd2) with ⟨A', h3, d3, hd3, hA'z, hA'0, hA'1, hnBA, hnCA⟩
  have heq : outline B' C' A' = outline A' B' C' := (outline_perm A' B' C').2.2.1
  refine ⟨A', B', C', h1, h2, h3,
    ⟨A', B', C', (affIndep3_perm h3).2.2.2.1, rfl, hA'z, hB'z, hC'z,
      hA'0, hB'0, hC'0, hA'1, hB'1, hC'1, ?_⟩,
    hA'z, hB'z, hC'z, hA'0, hB'0, hC'0, hA'1, hB'1, hC'1, heq ▸ hd3, d1, d2, d3⟩
  rw [← heq]; rintro ((h | h) | h)
  · rw [segment_symm ℝ B' C'] at h; exact hnCB hC'0 h
  · exact hnCA hC'0 h
  · rw [segment_symm ℝ A' B'] at h; exact hnBA hB'0 h

private theorem perturb_offAxes0 {L : Fin 3 → Set E} (hL : CoordPlanes L) :
    ∃ L' : Fin 3 → Set E, CombIsotopic L L' ∧ CoordPlanes L' ∧ OffAxes0 (L' 0) ∧
      L' 1 = L 1 ∧ L' 2 = L 2 := by
  rcases hL.1.1 0 with ⟨A, B, C, hABC, hL0⟩
  have hKc : IsCompact (L 1 ∪ L 2) :=
    (isCompact_of_isTriangle (hL.1.1 1)).union (isCompact_of_isTriangle (hL.1.1 2))
  have hKd : Disjoint (outline A B C) (L 1 ∪ L 2) := hL0 ▸
    (hL.1.2 0 1 (fun k => by cases k)).union_right (hL.1.2 0 2 (fun k => by cases k))
  rcases perturb_z_avoid hABC
    (hL.2.1 A (hL0 ▸ vertices_subset_outline A B C (Set.mem_insert _ _)))
    (hL.2.1 B (hL0 ▸ vertices_subset_outline A B C (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    (hL.2.1 C (hL0 ▸ vertices_subset_outline A B C (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))) hKc hKd
    with ⟨A', B', C', h1, h2, h3, ho, hA'z, hB'z, hC'z, _, _, _, _, _, _, _, d1, d2, d3⟩
  have hstep : ∀ {M : Fin 3 → Set E} {U V W W' : E}, IsTriangleSet M → M 1 = L 1 → M 2 = L 2 →
      AffineIndependent ℝ ![U, V, W] → M 0 = outline U V W → AffineIndependent ℝ ![U, V, W'] →
      Disjoint (triSweep U V W W') (L 1 ∪ L 2) →
      ElementaryMove M (Function.update M 0 (outline U V W')) := by
    intro M U V W W' hM e1 e2 hU hM0 hU' hd
    refine ⟨hM, 0, U, V, W, W', hU, hM0, (not_mem_line_iff_affIndep3 (affIndep3_ne hU).1).mpr hU',
      fun i hi => ?_, rfl⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact (hi rfl).elim
    · exact e1.symm ▸ hd.mono_right Set.subset_union_left
    · exact e2.symm ▸ hd.mono_right Set.subset_union_right
  have em1 := hstep hL.1 rfl rfl hABC hL0 h1 d1
  have em2 := hstep (elementaryMove_right_isTriangleSet em1) rfl rfl (affIndep3_perm h1).2.2.2.1
    ((outline_perm A B C').2.2.2.1).symm h2 d2
  have em3 := hstep (elementaryMove_right_isTriangleSet em2) rfl rfl (affIndep3_perm h2).2.2.2.1
    ((outline_perm C' A B').2.2.2.1).symm h3 d3
  have hM3 := elementaryMove_right_isTriangleSet em3
  have heq : outline B' C' A' = outline A' B' C' := (outline_perm A' B' C').2.2.1
  have hup : Function.update (Function.update (Function.update L 0 (outline A B C'))
      0 (outline C' A B')) 0 (outline B' C' A') = Function.update L 0 (outline A' B' C') := by
    simp only [Function.update_idem, heq]
  refine ⟨Function.update L 0 (outline A' B' C'),
    hup ▸ combIsotopic_trans (combIsotopic_trans (Or.inl (.single em1))
      (Or.inl (.single em2))) (Or.inl (.single em3)),
    ⟨hup ▸ hM3, fun p hp => ?_, hL.2.2.1, hL.2.2.2⟩, by simpa using ho, rfl, rfl⟩
  simp only [Function.update_self] at hp
  exact coord_convexHull_zero (S := {A', B', C'})
    (by rintro q (rfl | rfl | rfl); exacts [hA'z, hB'z, hC'z])
    p (outline_subset_convexHull A' B' C' hp)

private theorem to_coordGenPos {L : Fin 3 → Set E} (hL : IsTriangleSet L) :
    ∃ (Φ : E ≃ᵃ[ℝ] E) (L' : Fin 3 → Set E),
      CombIsotopic (fun i => Φ '' L i) L' ∧ CoordGenPos L' := by
  rcases to_coordPlanes hL with ⟨Φ, L0, hi0, hcp0⟩
  rcases perturb_offAxes0 hcp0 with ⟨L1, hi1, hcp1, ho0, _, _⟩
  rcases perturb_offAxes0 (cycTriple_coordPlanes hcp1) with ⟨M2, hi2, hcp2, ho1, _, e22⟩
  rcases perturb_offAxes0 (cycTriple_coordPlanes hcp2) with ⟨M3, hi3, hcp3, ho2, e31, e32⟩
  have heq : cycTriple M3 = uncycTriple (uncycTriple M3) := by
    rw [← cycTriple_three (uncycTriple (uncycTriple M3)), cyc_uncycTriple, cyc_uncycTriple]
  refine ⟨Φ, cycTriple M3, ?_, cycTriple_coordPlanes hcp3, ?_, ?_, ?_⟩
  · rw [heq]
    have h2 : CombIsotopic L1 (uncycTriple M2) := by
      rw [← uncyc_cycTriple L1]; exact uncycTriple_combIsotopic hi2
    have h3 : CombIsotopic M2 (uncycTriple M3) := by
      rw [← uncyc_cycTriple M2]; exact uncycTriple_combIsotopic hi3
    exact combIsotopic_trans (combIsotopic_trans hi0 hi1)
      (combIsotopic_trans h2 (uncycTriple_combIsotopic h3))
  · have e : cycTriple M3 0 = L1 0 := by
      change cycEquiv '' M3 1 = L1 0; rw [e31]
      change cycEquiv '' (cycEquiv '' M2 2) = L1 0; rw [e22]
      exact congrFun (cycTriple_three L1) 0
    rwa [e]
  · have e : cycTriple (cycTriple M3) 0 = M2 0 := by
      change cycEquiv '' (cycEquiv '' M3 2) = M2 0; rw [e32]
      exact congrFun (cycTriple_three M2) 0
    rwa [e]
  · rwa [cycTriple_three]

private def AxisInterval (S : Set E) (c d : ℝ) : Prop :=
  c < d ∧ {y : ℝ | !₂[0, y, 0] ∈ convexHull ℝ S} = Set.Icc c d ∧
    {y : ℝ | !₂[0, y, 0] ∈ S} = {c, d}

private def AxisNest (S0 S1 : Set E) : Prop :=
  ∃ c0 d0 a1 b1 : ℝ, a1 < c0 ∧ c0 < d0 ∧ d0 < b1 ∧
    AxisInterval S0 c0 d0 ∧ AxisInterval S1 a1 b1

private theorem axisNest_asymm {S0 S1 : Set E} (h1 : AxisNest S0 S1) (h2 : AxisNest S1 S0) :
    False := by
  rcases h1 with ⟨c0, d0, a1, b1, hlt1, hcd0, hlt2, hi0, hi1⟩
  rcases h2 with ⟨a1', b1', c0', d0', k1, hab1', k2, hi1', hi0'⟩
  have hc0 : c0 ≤ c0' :=
    ((Set.mem_Icc.mp ((Set.ext_iff.mp hi0.2.1 c0').mp
      ((Set.ext_iff.mp hi0'.2.1 c0').mpr ⟨le_rfl, (k1.trans (hab1'.trans k2)).le⟩)))).1
  have ha1 : a1' ≤ a1 :=
    ((Set.mem_Icc.mp ((Set.ext_iff.mp hi1'.2.1 a1).mp
      ((Set.ext_iff.mp hi1.2.1 a1).mpr ⟨le_rfl, (hlt1.trans (hcd0.trans hlt2)).le⟩)))).1
  linarith

private theorem axisNest_disjoint {S0 S1 : Set E} (h0z : ∀ p ∈ S0, p 2 = 0)
    (h1x : ∀ p ∈ S1, p 0 = 0) (hn : AxisNest S0 S1) :
    Disjoint (convexHull ℝ S0) S1 := by
  rcases hn with ⟨c0, d0, a1, b1, h1, _, h2, hi0, hi1⟩
  refine Set.disjoint_left.mpr fun p hp0 hp1 => ?_
  have hp : p = !₂[0, p 1, 0] := vec3_ext (h1x p hp1) rfl (coord_convexHull_zero h0z p hp0)
  have hm0 : p 1 ∈ Set.Icc c0 d0 := (Set.ext_iff.mp hi0.2.1 (p 1)).mp (hp ▸ hp0)
  have hm1 : p 1 ∈ ({a1, b1} : Set ℝ) := (Set.ext_iff.mp hi1.2.2 (p 1)).mp (hp ▸ hp1)
  rw [Set.mem_Icc] at hm0; rcases hm1 with rfl | rfl <;> linarith

private theorem axisNest_disjoint_rev {S0 S1 : Set E} (h0z : ∀ p ∈ S0, p 2 = 0)
    (h1x : ∀ p ∈ S1, p 0 = 0) (hn : AxisNest S1 S0) :
    Disjoint (convexHull ℝ S1) S0 := by
  rcases hn with ⟨a1, b1, c0, d0, h1, _, h2, hi1, hi0⟩
  refine Set.disjoint_left.mpr fun p hp1 hp0 => ?_
  have hp : p = !₂[0, p 1, 0] := vec3_ext (coord_convexHull_zero h1x p hp1) rfl (h0z p hp0)
  have hm1 : p 1 ∈ Set.Icc a1 b1 := (Set.ext_iff.mp hi1.2.1 (p 1)).mp (hp ▸ hp1)
  have hm0 : p 1 ∈ ({c0, d0} : Set ℝ) := (Set.ext_iff.mp hi0.2.2 (p 1)).mp (hp ▸ hp0)
  rw [Set.mem_Icc] at hm1; rcases hm0 with rfl | rfl <;> linarith

private theorem axisInterval_x_of_cyc2 {S : Set E} {a b : ℝ}
    (h : AxisInterval (cycEquiv '' (cycEquiv '' S)) a b) :
    {x : ℝ | !₂[x, 0, 0] ∈ convexHull ℝ S} = Set.Icc a b ∧
      {x : ℝ | !₂[x, 0, 0] ∈ S} = {a, b} := by
  let Ψ : E ≃ᵃ[ℝ] E := cycEquiv.trans cycEquiv
  have himg : cycEquiv '' (cycEquiv '' S) = Ψ '' S := by refine Set.ext fun p => ?_; simp [Ψ]
  have hpt : ∀ x : ℝ, Ψ !₂[x, 0, 0] = !₂[0, x, 0] := fun _ => vec3_ext rfl rfl rfl
  refine ⟨?_, ?_⟩
  · rw [← h.2.1]; refine Set.ext fun x => ?_
    change !₂[x, 0, 0] ∈ convexHull ℝ S ↔ !₂[0, x, 0] ∈ convexHull ℝ (cycEquiv '' (cycEquiv '' S))
    rw [himg, ← affineEquiv_convexHull, ← hpt x, Ψ.injective.mem_set_image]
  · rw [← h.2.2]; refine Set.ext fun x => ?_
    change !₂[x, 0, 0] ∈ S ↔ !₂[0, x, 0] ∈ cycEquiv '' (cycEquiv '' S)
    rw [himg, ← hpt x, Ψ.injective.mem_set_image]

private theorem axisNest_rev_to_swap {L : Fin 3 → Set E}
    (h0 : AxisNest (L 1) (L 0))
    (h1 : AxisNest (cycTriple L 1) (cycTriple L 0))
    (h2 : AxisNest (cycTriple (cycTriple L) 1) (cycTriple (cycTriple L) 0)) :
    AxisNest (swapTriple L 0) (swapTriple L 1) ∧
      AxisNest (cycTriple (swapTriple L) 0) (cycTriple (swapTriple L) 1) ∧
      AxisNest (cycTriple (cycTriple (swapTriple L)) 0)
        (cycTriple (cycTriple (swapTriple L)) 1) := by
  have hsw : ∀ {S : Set E} {u v : ℝ}, AxisInterval (cycEquiv '' (cycEquiv '' S)) u v →
      AxisInterval (swapXYEquiv '' S) u v := by
    intro S u v hi
    obtain ⟨hch, hout⟩ := axisInterval_x_of_cyc2 hi
    have hpt : ∀ x : ℝ, swapXYEquiv !₂[x, 0, 0] = !₂[0, x, 0] := fun _ => vec3_ext rfl rfl rfl
    refine ⟨hi.1, ?_, ?_⟩
    · rw [← hch]; refine Set.ext fun x => ?_
      change !₂[0, x, 0] ∈ convexHull ℝ (swapXYEquiv '' S) ↔ !₂[x, 0, 0] ∈ convexHull ℝ S
      rw [← affineEquiv_convexHull, ← hpt x, swapXYEquiv.injective.mem_set_image]
    · rw [← hout]; refine Set.ext fun x => ?_
      change !₂[0, x, 0] ∈ swapXYEquiv '' S ↔ !₂[x, 0, 0] ∈ S
      rw [← hpt x, swapXYEquiv.injective.mem_set_image]
  have hcs : ∀ {S : Set E} {u v : ℝ}, AxisInterval (cycEquiv '' S) u v →
      AxisInterval (cycEquiv '' (swapXYEquiv '' S)) u v := by
    intro S u v hi
    let Ψ : E ≃ᵃ[ℝ] E := cycEquiv.symm.trans (swapXYEquiv.trans cycEquiv)
    have himg : cycEquiv '' (swapXYEquiv '' S) = Ψ '' (cycEquiv '' S) := by refine Set.ext fun p => ?_; simp [Ψ]
    have hpt : ∀ y : ℝ, Ψ !₂[0, y, 0] = !₂[0, y, 0] := fun _ => vec3_ext rfl rfl rfl
    refine ⟨hi.1, ?_, ?_⟩
    · rw [← hi.2.1]; refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ convexHull ℝ (cycEquiv '' (swapXYEquiv '' S)) ↔
        !₂[0, y, 0] ∈ convexHull ℝ (cycEquiv '' S)
      rw [himg, ← affineEquiv_convexHull, ← hpt y, Ψ.injective.mem_set_image, hpt]
    · rw [← hi.2.2]; refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ cycEquiv '' (swapXYEquiv '' S) ↔ !₂[0, y, 0] ∈ cycEquiv '' S
      rw [himg, ← hpt y, Ψ.injective.mem_set_image, hpt]
  have hc2s : ∀ {S : Set E} {u v : ℝ}, AxisInterval S u v →
      AxisInterval (cycEquiv '' (cycEquiv '' (swapXYEquiv '' S))) u v := by
    intro S u v hi
    let Ψ : E ≃ᵃ[ℝ] E := swapXYEquiv.trans (cycEquiv.trans cycEquiv)
    have himg : cycEquiv '' (cycEquiv '' (swapXYEquiv '' S)) = Ψ '' S := by refine Set.ext fun p => ?_; simp [Ψ]
    have hpt : ∀ y : ℝ, Ψ !₂[0, y, 0] = !₂[0, y, 0] := fun _ => vec3_ext rfl rfl rfl
    refine ⟨hi.1, ?_, ?_⟩
    · rw [← hi.2.1]; refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ convexHull ℝ (cycEquiv '' (cycEquiv '' (swapXYEquiv '' S))) ↔
        !₂[0, y, 0] ∈ convexHull ℝ S
      rw [himg, ← affineEquiv_convexHull, ← hpt y, Ψ.injective.mem_set_image, hpt]
    · rw [← hi.2.2]; refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ cycEquiv '' (cycEquiv '' (swapXYEquiv '' S)) ↔ !₂[0, y, 0] ∈ S
      rw [himg, ← hpt y, Ψ.injective.mem_set_image, hpt]
  refine ⟨?_, ?_, ?_⟩
  · rcases h2 with ⟨a0, b0, c2, d2, k1, k2, k3, hi0, hi2⟩
    exact ⟨a0, b0, c2, d2, k1, k2, k3, hsw hi0, hsw hi2⟩
  · rcases h1 with ⟨a2, b2, c1, d1, k1, k2, k3, hi2, hi1⟩
    exact ⟨a2, b2, c1, d1, k1, k2, k3, hcs hi2, hcs hi1⟩
  · rcases h0 with ⟨a1, b1, c0, d0, k1, k2, k3, hi1, hi0⟩
    exact ⟨a1, b1, c0, d0, k1, k2, k3, hc2s hi1, hc2s hi0⟩

private theorem offAxes0_axisInterval {S : Set E} (h : OffAxes0 S) :
    (∀ p ∈ convexHull ℝ S, p 0 ≠ 0) ∨ ∃ c d : ℝ, AxisInterval S c d := by
  rcases h with ⟨A, B, C, hABC, rfl, hAz, hBz, hCz, hAx, hBx, hCx, _, _, _, _⟩
  have hcr : (cross3 (B - A) (C - A)) 2 ≠ 0 := fun h0 =>
    (affIndep3_iff_cross3_ne_zero A B C).mp hABC
      (vec3_ext (by simp [cross3, hAz, hBz, hCz]) (by simp [cross3, hAz, hBz, hCz]) h0)
  rcases lt_or_gt_of_ne hcr with hneg | hpos
  · have hpos' : 0 < (cross3 (C - A) (B - A)) 2 := by rw [cross3_anticomm]; simp [hneg]
    have hset : ({A, C, B} : Set E) = {A, B, C} := by rw [Set.pair_comm C B]
    rcases axis_interval_coord hAz hCz hBz hAx hCx hBx hpos'
      with hno | ⟨c, d, hcd, h1, h2⟩
    · exact Or.inl fun p hp => hno p (by rwa [convexHull_outline, ← hset] at hp)
    · exact Or.inr ⟨c, d, hcd, by rwa [convexHull_outline, ← hset],
        by rwa [← (outline_perm A B C).1]⟩
  · rcases axis_interval_coord hAz hBz hCz hAx hBx hCx hpos
      with hno | ⟨c, d, hcd, h1, h2⟩
    · exact Or.inl fun p hp => hno p (by rwa [convexHull_outline] at hp)
    · exact Or.inr ⟨c, d, hcd, by rwa [convexHull_outline], h2⟩

private theorem offAxes1_axisInterval {S : Set E} (h : OffAxes0 (cycEquiv '' S)) :
    (∀ p ∈ convexHull ℝ S, p 2 ≠ 0) ∨ ∃ a b : ℝ, AxisInterval S a b := by
  have hrot : OffAxes0 (rotXZEquiv '' S) := by
    rcases h with ⟨A, B, C, hABC, heq, hAz, hBz, hCz, hAx, hBx, hCx, hAy, hBy, hCy, hn0⟩
    let Ψ : E ≃ᵃ[ℝ] E := cycEquiv.symm.trans rotXZEquiv
    have hΨS : rotXZEquiv '' S = Ψ '' (cycEquiv '' S) := by refine Set.ext fun p => ?_; simp [Ψ]
    rw [hΨS, heq]
    refine ⟨Ψ A, Ψ B, Ψ C, affineEquiv_affIndep3 Ψ hABC, affineEquiv_outline Ψ A B C,
      hAz, hBz, hCz, hAy, hBy, hCy, hAx, hBx, hCx, ?_⟩
    rintro ⟨p, hp, hp0⟩
    have hz : Ψ 0 = 0 := vec3_ext rfl rfl rfl
    have hpz : p = 0 := Ψ.injective (hp0.trans hz.symm)
    rw [heq] at hn0; exact hn0 (hpz ▸ hp)
  have hfix : ∀ y : ℝ, rotXZEquiv !₂[0, y, 0] = !₂[0, y, 0] := fun _ => vec3_ext rfl rfl rfl
  rcases offAxes0_axisInterval hrot with hno | ⟨a, b, hab, h1, h2⟩
  · exact Or.inl fun p hp =>
      hno (rotXZEquiv p) (by rw [← affineEquiv_convexHull]; exact ⟨p, hp, rfl⟩)
  · refine Or.inr ⟨a, b, hab, ?_, ?_⟩
    · rw [← h1]; refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ convexHull ℝ S ↔ !₂[0, y, 0] ∈ convexHull ℝ (rotXZEquiv '' S)
      rw [← affineEquiv_convexHull, ← hfix y, rotXZEquiv.injective.mem_set_image, hfix]
    · rw [← h2]; refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ S ↔ !₂[0, y, 0] ∈ rotXZEquiv '' S
      rw [← hfix y, rotXZEquiv.injective.mem_set_image, hfix]

private theorem axis_pair_cases_ord {S0 S1 : Set E} (h1 : IsTriangle S1)
    (hdisj : Disjoint S0 S1) (h0z : ∀ p ∈ S0, p 2 = 0) (h1x : ∀ p ∈ S1, p 0 = 0)
    (ho0 : OffAxes0 S0) (ho1 : OffAxes0 (cycEquiv '' S1))
    (hunl : ¬ IsLinkedOrd S0 S1) :
    (Disjoint (convexHull ℝ S0) S1 ∧ Disjoint (convexHull ℝ S1) S0) ∨
    AxisNest S0 S1 ∨ AxisNest S1 S0 := by
  rcases offAxes0_axisInterval ho0 with hno0 | ⟨c0, d0, hi0⟩
  · exact Or.inl ⟨Set.disjoint_left.mpr fun p hp0 hp1 => hno0 p hp0 (h1x p hp1),
      Set.disjoint_left.mpr fun p hp1 hp0 =>
        hno0 p (subset_convexHull ℝ _ hp0) (coord_convexHull_zero h1x p hp1)⟩
  · rcases offAxes1_axisInterval ho1 with hno1 | ⟨a1, b1, hi1⟩
    · exact Or.inl ⟨Set.disjoint_left.mpr fun p hp0 hp1 =>
          hno1 p (subset_convexHull ℝ _ hp1) (coord_convexHull_zero h0z p hp0),
        Set.disjoint_left.mpr fun p hp1 hp0 => hno1 p hp1 (h0z p hp0)⟩
    · have hne : ∀ u ∈ ({c0, d0} : Set ℝ), ∀ v ∈ ({a1, b1} : Set ℝ), u ≠ v := by
        rintro u hu v hv rfl
        exact Set.disjoint_left.mp hdisj
          ((Set.ext_iff.mp hi0.2.2 u).mpr hu) ((Set.ext_iff.mp hi1.2.2 u).mpr hv)
      have hinter : ∀ y0 : ℝ, ({c0, d0} : Set ℝ) ∩ Set.Icc a1 b1 = {y0} → False := by
        intro y0 hy0
        rcases ho0 with ⟨A, B, C, hABC, hL0, _, _, _, hAx, hBx, hCx, _, _, _, _⟩
        rcases h1 with ⟨P, Q, R, hPQR, hL1⟩
        have hPx : P 0 = 0 := h1x P (hL1 ▸ vertices_subset_outline P Q R (Set.mem_insert _ _))
        have hQx : Q 0 = 0 := h1x Q (hL1 ▸ vertices_subset_outline P Q R (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        have hRx : R 0 = 0 := h1x R (hL1 ▸ vertices_subset_outline P Q R (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
        have hcr1 : (cross3 (Q - P) (R - P)) 0 ≠ 0 := fun k =>
          (affIndep3_iff_cross3_ne_zero P Q R).mp hPQR
            (vec3_ext k (by simp [cross3, hPx, hQx, hRx]) (by simp [cross3, hPx, hQx, hRx]))
        have hint : S0 ∩ convexHull ℝ S1 = {!₂[0, y0, 0]} := by
          refine Set.ext fun p => ?_; constructor
          · rintro ⟨hp0, hp1⟩
            have hp : p = !₂[0, p 1, 0] :=
              vec3_ext (coord_convexHull_zero h1x p hp1) rfl (h0z p hp0)
            have hm : p 1 ∈ ({y0} : Set ℝ) := hy0 ▸
              ⟨(Set.ext_iff.mp hi0.2.2 (p 1)).mp (hp ▸ hp0),
               (Set.ext_iff.mp hi1.2.1 (p 1)).mp (hp ▸ hp1)⟩
            rw [Set.mem_singleton_iff] at hm ⊢; rw [hp, hm]
          · rintro rfl
            have hm : y0 ∈ ({c0, d0} : Set ℝ) ∩ Set.Icc a1 b1 := hy0 ▸ Set.mem_singleton y0
            exact ⟨(Set.ext_iff.mp hi0.2.2 y0).mpr hm.1, (Set.ext_iff.mp hi1.2.1 y0).mpr hm.2⟩
        have hmem0 : !₂[0, y0, 0] ∈ outline A B C :=
          hL0 ▸ ((Set.ext_iff.mp hint !₂[0, y0, 0]).mpr rfl).1
        have hedge : ∀ U V W : E, AffineIndependent ℝ ![U, V, W] → S0 = outline U V W →
            U 0 ≠ 0 → V 0 ≠ 0 → !₂[0, y0, 0] ∈ segment ℝ U V → IsLinkedOrd S0 S1 := by
          intro U V W hUVW hU0 hUx hVx ⟨a, b, ha, hb, hs, heq⟩
          have hx : a * U 0 + b * V 0 = 0 := congrArg (fun p : E => p 0) heq
          have ha' : 0 < a := lt_of_le_of_ne ha fun h0 => by
            rw [← h0, zero_mul, zero_add] at hx; rw [← h0, zero_add] at hs
            exact hVx ((mul_eq_zero.mp hx).resolve_left (by linarith))
          have hb' : 0 < b := lt_of_le_of_ne hb fun h0 => by
            rw [← h0, zero_mul, add_zero] at hx; rw [← h0, add_zero] at hs
            exact hUx ((mul_eq_zero.mp hx).resolve_left (by linarith))
          have huv : U 0 * V 0 < 0 := by
            have hid : b * (U 0 * V 0) = -a * U 0 ^ 2 := by
              calc b * (U 0 * V 0) = U 0 * (b * V 0) := by ring
                _ = U 0 * (-a * U 0) := by rw [show b * V 0 = -a * U 0 by linarith]
                _ = -a * U 0 ^ 2 := by ring
            exact neg_of_mul_neg_right (by rw [hid]; nlinarith [sq_pos_of_ne_zero hUx]) hb'.le
          refine ⟨!₂[0, y0, 0], hint, U, V, W, hUVW, hU0, Or.inr ⟨⟨a, b, ha', hb', hs, heq⟩, ?_⟩⟩
          rw [hL1, sOppSide_plane_iff hPQR]
          change planeEval P Q R U * planeEval P Q R V < 0
          rw [planeEval_xzero hPx hQx hRx, planeEval_xzero hPx hQx hRx,
            show (cross3 (Q - P) (R - P)) 0 * U 0 * ((cross3 (Q - P) (R - P)) 0 * V 0) =
              (cross3 (Q - P) (R - P)) 0 ^ 2 * (U 0 * V 0) by ring]
          exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hcr1) huv
        rcases hmem0 with (hs | hs) | hs
        · exact hunl (hedge A B C hABC hL0 hAx hBx hs)
        · exact hunl (hedge B C A (affIndep3_perm hABC).2.2.1
            (hL0.trans ((outline_perm A B C).2.2.1).symm) hBx hCx hs)
        · exact hunl (hedge C A B (affIndep3_perm hABC).2.2.2.1
            (hL0.trans ((outline_perm A B C).2.2.2.1).symm) hCx hAx hs)
      have hdisj_of : Disjoint (Set.Icc c0 d0) (Set.Icc a1 b1) →
          Disjoint (convexHull ℝ S0) S1 ∧ Disjoint (convexHull ℝ S1) S0 :=
        fun hd => ⟨Set.disjoint_left.mpr fun p hp0 hp1 => by
            have hp : p = !₂[0, p 1, 0] := vec3_ext (h1x p hp1) rfl (coord_convexHull_zero h0z p hp0)
            exact Set.disjoint_left.mp hd ((Set.ext_iff.mp hi0.2.1 (p 1)).mp (hp ▸ hp0))
              ((Set.ext_iff.mp hi1.2.1 (p 1)).mp (subset_convexHull ℝ _ (hp ▸ hp1))),
          Set.disjoint_left.mpr fun p hp1 hp0 => by
            have hp : p = !₂[0, p 1, 0] := vec3_ext (coord_convexHull_zero h1x p hp1) rfl (h0z p hp0)
            exact Set.disjoint_left.mp hd
              ((Set.ext_iff.mp hi0.2.1 (p 1)).mp (subset_convexHull ℝ _ (hp ▸ hp0)))
              ((Set.ext_iff.mp hi1.2.1 (p 1)).mp (hp ▸ hp1))⟩
      have hcd := hi0.1; have hab := hi1.1
      rcases lt_or_gt_of_ne (hne c0 (Set.mem_insert _ _) a1 (Set.mem_insert _ _)) with k1 | k1
      · rcases lt_or_gt_of_ne (hne d0 (Set.mem_insert_of_mem _ rfl) a1 (Set.mem_insert _ _)) with k2 | k2
        · exact Or.inl (hdisj_of (Set.disjoint_left.mpr fun _ hx1 hx2 => by
            rw [Set.mem_Icc] at hx1 hx2; linarith))
        · rcases lt_or_gt_of_ne (hne d0 (Set.mem_insert_of_mem _ rfl) b1 (Set.mem_insert_of_mem _ rfl)) with k3 | k3
          · refine (hinter d0 (Set.ext fun x => ?_)).elim
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
            exact ⟨fun ⟨hx, _, _⟩ => hx.resolve_left fun _ => by linarith,
              fun hx => ⟨Or.inr hx, by linarith, by linarith⟩⟩
          · exact Or.inr (Or.inr ⟨a1, b1, c0, d0, k1, hab, k3, hi1, hi0⟩)
      · rcases lt_or_gt_of_ne (hne c0 (Set.mem_insert _ _) b1 (Set.mem_insert_of_mem _ rfl)) with k2 | k2
        · rcases lt_or_gt_of_ne (hne d0 (Set.mem_insert_of_mem _ rfl) b1 (Set.mem_insert_of_mem _ rfl)) with k3 | k3
          · exact Or.inr (Or.inl ⟨c0, d0, a1, b1, k1, hcd, k3, hi0, hi1⟩)
          · refine (hinter c0 (Set.ext fun x => ?_)).elim
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
            exact ⟨fun ⟨hx, _, _⟩ => hx.resolve_right fun _ => by linarith,
              fun hx => ⟨Or.inl hx, by linarith, by linarith⟩⟩
        · exact Or.inl (hdisj_of (Set.disjoint_left.mpr fun _ hx1 hx2 => by
            rw [Set.mem_Icc] at hx1 hx2; linarith))

private theorem oriLink_eq_zero_of_affineEquiv {A B C P Q R : E}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hdisj : Disjoint (outline A B C) (outline P Q R))
    (Φ : E ≃ᵃ[ℝ] E) (h0 : oriLink A B C P Q R = 0) :
    oriLink (Φ A) (Φ B) (Φ C) (Φ P) (Φ Q) (Φ R) = 0 := by
  by_contra hne
  have hd' : Disjoint (outline (Φ A) (Φ B) (Φ C)) (outline (Φ P) (Φ Q) (Φ R)) := by
    rw [← affineEquiv_outline, ← affineEquiv_outline]
    exact Set.disjoint_image_of_injective Φ.injective hdisj
  have hlo := isLinkedOrd_of_oriLink_ne_zero (affineEquiv_affIndep3 Φ hABC)
    (affineEquiv_affIndep3 Φ hPQR) hd' hne
  rw [← affineEquiv_outline, ← affineEquiv_outline] at hlo
  have hlo' : IsLinkedOrd (outline A B C) (outline P Q R) := by
    simpa only [← Set.image_comp, Function.comp_def, AffineEquiv.symm_apply_apply, Set.image_id']
      using affineEquiv_isLinkedOrd Φ.symm hlo
  have habs := oriLink_of_isLinkedOrd hABC hPQR hlo'
  rw [h0, abs_zero] at habs; exact zero_ne_one habs

private theorem planar_conv4_mem {P Q R R' q : E}
    (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hR' : R' ∈ affineSpan ℝ ({P, Q, R} : Set E))
    (hq : q ∈ convexHull ℝ ({P, Q, R} : Set E))
    (hn1 : q ∉ convexHull ℝ ({P, R, R'} : Set E))
    (hn2 : q ∉ convexHull ℝ ({Q, R, R'} : Set E)) :
    q ∈ convexHull ℝ ({P, Q, R'} : Set E) := by
  classical
  rcases (mem_convexHull3_iff P Q R q).mp hq with ⟨u, v, w, hu, hv, hw, hsu, rfl⟩
  rcases (mem_affineSpan3_iff_bary hPQR R').mp hR' with ⟨a, b, c, hsa, hReq⟩
  set m1 : ℝ := if 0 < a then u / a else 0 with hm1
  set m2 : ℝ := if 0 < b then v / b else 0 with hm2
  set m3 : ℝ := if 0 < c then w / c else 0 with hm3
  have h1nn : 0 ≤ m1 := by
    rw [hm1]; by_cases h : 0 < a
    · rw [if_pos h]; exact div_nonneg hu h.le
    · rw [if_neg h]
  have h2nn : 0 ≤ m2 := by
    rw [hm2]; by_cases h : 0 < b
    · rw [if_pos h]; exact div_nonneg hv h.le
    · rw [if_neg h]
  have h3nn : 0 ≤ m3 := by
    rw [hm3]; by_cases h : 0 < c
    · rw [if_pos h]; exact div_nonneg hw h.le
    · rw [if_neg h]
  set M : ℝ := m1 + m2 + m3 + 1 with hM
  let f (x y : ℝ) : ℝ := if 0 < y then x / y else M
  have hf_nn : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ f x y := fun {_ y} hx => by
    dsimp only [f]; by_cases hy : 0 < y
    · rw [if_pos hy]; exact div_nonneg hx hy.le
    · rw [if_neg hy]; linarith [hM, h1nn, h2nn, h3nn]
  set s := min (f u a) (min (f v b) (f w c))
  have hs0 : 0 ≤ s := le_min (hf_nn hu) (le_min (hf_nn hv) (hf_nn hw))
  have hsub : ∀ {x y : ℝ}, 0 ≤ x → s ≤ f x y → 0 ≤ x - s * y := fun {_ y} hx hle => by
    dsimp only [f] at hle; by_cases hy : 0 < y
    · rw [if_pos hy] at hle; have := mul_le_mul_of_nonneg_right hle hy.le
      rw [div_mul_cancel₀ _ hy.ne'] at this; linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos hs0 (not_lt.mp hy)]
  have hu' : 0 ≤ u - s * a := hsub hu (min_le_left _ _)
  have hv' : 0 ≤ v - s * b := hsub hv ((min_le_right _ _).trans (min_le_left _ _))
  have hw' : 0 ≤ w - s * c := hsub hw ((min_le_right _ _).trans (min_le_right _ _))
  have hsM : s < M := by
    by_cases ha : 0 < a
    · refine (min_le_left _ _).trans_lt ?_
      dsimp only [f]; rw [if_pos ha]
      have : m1 = u / a := by rw [hm1, if_pos ha]
      linarith [hM, h2nn, h3nn]
    · by_cases hb : 0 < b
      · refine ((min_le_right _ _).trans (min_le_left _ _)).trans_lt ?_
        dsimp only [f]; rw [if_pos hb]
        have : m2 = v / b := by rw [hm2, if_pos hb]
        linarith [hM, h1nn, h3nn]
      · have hc : 0 < c := by linarith
        refine ((min_le_right _ _).trans (min_le_right _ _)).trans_lt ?_
        dsimp only [f]; rw [if_pos hc]
        have : m3 = w / c := by rw [hm3, if_pos hc]
        linarith [hM, h1nn, h2nn]
  have hzero : ∀ {x y : ℝ}, s = f x y → x - s * y = 0 := fun {_ y} heq => by
    dsimp only [f] at heq; by_cases hy : 0 < y
    · rw [if_pos hy] at heq; rw [heq, div_mul_cancel₀ _ hy.ne', sub_self]
    · rw [if_neg hy] at heq; exact absurd heq hsM.ne
  have hss : s * a + s * b + s * c = s := by rw [← mul_add, ← mul_add, hsa, mul_one]
  have hdec : u • P + v • Q + w • R =
      (u - s * a) • P + (v - s * b) • Q + (w - s * c) • R + s • R' := by
    rw [hReq]; simp only [sub_smul, smul_add, smul_smul]; exact PiLp.ext fun _i => by dsimp; ring
  rcases min_choice (f u a) (min (f v b) (f w c)) with e1 | e23
  · exact (hn2 ((mem_convexHull3_iff Q R R' _).mpr ⟨v - s * b, w - s * c, s, hv', hw', hs0,
      by linarith [hzero e1], by rw [hdec, hzero e1, zero_smul, zero_add]⟩)).elim
  · rcases min_choice (f v b) (f w c) with e2 | e3
    · exact (hn1 ((mem_convexHull3_iff P R R' _).mpr ⟨u - s * a, w - s * c, s, hu', hw', hs0,
        by linarith [hzero (e23.trans e2)],
        by rw [hdec, hzero (e23.trans e2), zero_smul, add_zero]⟩)).elim
    · exact (mem_convexHull3_iff P Q R' _).mpr ⟨u - s * a, v - s * b, s, hu', hv', hs0,
        by linarith [hzero (e23.trans e3)],
        by rw [hdec, hzero (e23.trans e3), zero_smul, add_zero]⟩

private theorem segSign_xzero_pos {P Q R P' Q' R' U V : E}
    (hPx : P 0 = 0) (hQx : Q 0 = 0) (hRx : R 0 = 0)
    (hP'x : P' 0 = 0) (hQ'x : Q' 0 = 0) (hR'x : R' 0 = 0)
    {k : ℝ} (hk : 0 < k)
    (hcr : (cross3 (Q' - P') (R' - P')) 0 = k * (cross3 (Q - P) (R - P)) 0)
    (hc0 : (cross3 (Q - P) (R - P)) 0 ≠ 0)
    (hiff : ∀ q ∈ segment ℝ U V, q 0 = 0 →
      (q ∈ convexHull ℝ ({P', Q', R'} : Set E) ↔ q ∈ convexHull ℝ ({P, Q, R} : Set E))) :
    segSign P' Q' R' U V = segSign P Q R U V := by
  classical
  have hφ : ∀ x : E, planeEval P' Q' R' x = k * planeEval P Q R x := fun x => by
    rw [planeEval_xzero hP'x hQ'x hR'x, planeEval_xzero hPx hQx hRx, hcr, mul_assoc]
  have hq : (planeEval P' Q' R' U ≤ 0 ∧ 0 < planeEval P' Q' R' V) ∨
      (planeEval P' Q' R' V ≤ 0 ∧ 0 < planeEval P' Q' R' U) →
      (planeCrossPt P' Q' R' U V ∈ convexHull ℝ ({P', Q', R'} : Set E) ↔
        planeCrossPt P' Q' R' U V ∈ convexHull ℝ ({P, Q, R} : Set E)) := fun hside => by
    have hms : planeCrossPt P' Q' R' U V ∈ segment ℝ U V ∧
        planeEval P' Q' R' (planeCrossPt P' Q' R' U V) = 0 := by
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact planeCrossPt_mem_seg h1 h2
      · rw [planeCrossPt_symm, segment_symm]; exact planeCrossPt_mem_seg h1 h2
    rw [hφ, planeEval_xzero hPx hQx hRx] at hms
    exact hiff _ hms.1
      ((mul_eq_zero.mp ((mul_eq_zero.mp hms.2).resolve_left hk.ne')).resolve_left hc0)
  rw [← segSign_pos_scale hk (planeEval P' Q' R') hφ]
  let f := planeEval P' Q' R'
  let pt : E := (-f V / (f U - f V)) • U + (f U / (f U - f V)) • V
  change (if f U ≤ 0 ∧ 0 < f V ∧ pt ∈ convexHull ℝ ({P', Q', R'} : Set E) then (1 : ℤ)
      else if f V ≤ 0 ∧ 0 < f U ∧ pt ∈ convexHull ℝ ({P', Q', R'} : Set E) then -1 else 0) =
    (if f U ≤ 0 ∧ 0 < f V ∧ pt ∈ convexHull ℝ ({P, Q, R} : Set E) then 1
      else if f V ≤ 0 ∧ 0 < f U ∧ pt ∈ convexHull ℝ ({P, Q, R} : Set E) then -1 else 0)
  have hq' : (f U ≤ 0 ∧ 0 < f V) ∨ (f V ≤ 0 ∧ 0 < f U) →
      (pt ∈ convexHull ℝ ({P', Q', R'} : Set E) ↔ pt ∈ convexHull ℝ ({P, Q, R} : Set E)) := hq
  by_cases h1 : f U ≤ 0 ∧ 0 < f V ∧ pt ∈ convexHull ℝ ({P', Q', R'} : Set E)
  · have h1' : f U ≤ 0 ∧ 0 < f V ∧ pt ∈ convexHull ℝ ({P, Q, R} : Set E) :=
      ⟨h1.1, h1.2.1, (hq' (Or.inl ⟨h1.1, h1.2.1⟩)).mp h1.2.2⟩
    rw [if_pos h1, if_pos h1']
  · have h1' : ¬ (f U ≤ 0 ∧ 0 < f V ∧ pt ∈ convexHull ℝ ({P, Q, R} : Set E)) :=
      fun h => h1 ⟨h.1, h.2.1, (hq' (Or.inl ⟨h.1, h.2.1⟩)).mpr h.2.2⟩
    rw [if_neg h1, if_neg h1']
    by_cases h2 : f V ≤ 0 ∧ 0 < f U ∧ pt ∈ convexHull ℝ ({P', Q', R'} : Set E)
    · have h2' : f V ≤ 0 ∧ 0 < f U ∧ pt ∈ convexHull ℝ ({P, Q, R} : Set E) :=
        ⟨h2.1, h2.2.1, (hq' (Or.inr ⟨h2.1, h2.2.1⟩)).mp h2.2.2⟩
      rw [if_pos h2, if_pos h2']
    · have h2' : ¬ (f V ≤ 0 ∧ 0 < f U ∧ pt ∈ convexHull ℝ ({P, Q, R} : Set E)) :=
        fun h => h2 ⟨h.1, h.2.1, (hq' (Or.inr ⟨h.1, h.2.1⟩)).mpr h.2.2⟩
      rw [if_neg h2, if_neg h2']

private theorem oriLink_eq_zero_xzero_congr {A B C P Q R P' Q' R' : E}
    (hAx : A 0 ≠ 0) (hBx : B 0 ≠ 0) (hCx : C 0 ≠ 0)
    (hPQR : AffineIndependent ℝ ![P, Q, R]) (hP'Q'R' : AffineIndependent ℝ ![P', Q', R'])
    (hPx : P 0 = 0) (hQx : Q 0 = 0) (hRx : R 0 = 0)
    (hP'x : P' 0 = 0) (hQ'x : Q' 0 = 0) (hR'x : R' 0 = 0)
    (hiff : ∀ q ∈ outline A B C, q 0 = 0 →
      (q ∈ convexHull ℝ ({P', Q', R'} : Set E) ↔ q ∈ convexHull ℝ ({P, Q, R} : Set E))) :
    oriLink A B C P Q R = 0 ↔ oriLink A B C P' Q' R' = 0 := by
  have hnz : ∀ {U V W : E}, AffineIndependent ℝ ![U, V, W] →
      U 0 = 0 → V 0 = 0 → W 0 = 0 → (cross3 (V - U) (W - U)) 0 ≠ 0 :=
    fun h u0 v0 w0 k => (affIndep3_iff_cross3_ne_zero _ _ _).mp h
      (vec3_ext k (by simp [cross3, u0, v0, w0]) (by simp [cross3, u0, v0, w0]))
  have hc := hnz hPQR hPx hQx hRx
  have hc' := hnz hP'Q'R' hP'x hQ'x hR'x
  set k := (cross3 (Q' - P') (R' - P')) 0 / (cross3 (Q - P) (R - P)) 0
  have hcr : (cross3 (Q' - P') (R' - P')) 0 = k * (cross3 (Q - P) (R - P)) 0 :=
    (div_mul_cancel₀ _ hc).symm
  have hAB : ∀ q ∈ segment ℝ A B, q ∈ outline A B C := fun _ h => Or.inl (Or.inl h)
  have hBC : ∀ q ∈ segment ℝ B C, q ∈ outline A B C := fun _ h => Or.inl (Or.inr h)
  have hCA : ∀ q ∈ segment ℝ C A, q ∈ outline A B C := fun _ h => Or.inr h
  rcases lt_or_gt_of_ne (div_ne_zero hc' hc : k ≠ 0) with hk | hk
  · have hcr2 : (cross3 (R' - P') (Q' - P')) 0 = (-k) * (cross3 (Q - P) (R - P)) 0 := by
      rw [cross3_anticomm, PiLp.neg_apply, hcr, neg_mul]
    have hset : ({P', R', Q'} : Set E) = {P', Q', R'} := by rw [Set.pair_comm R' Q']
    have hpe : ∀ {U : E}, U 0 ≠ 0 → planeEval P' Q' R' U ≠ 0 := fun hU => by
      rw [planeEval_xzero hP'x hQ'x hR'x]; exact mul_ne_zero hc' hU
    have e1 := segSign_xzero_pos hPx hQx hRx hP'x hR'x hQ'x (neg_pos.mpr hk) hcr2 hc
      fun q hq hq0 => by rw [hset]; exact hiff q (hAB q hq) hq0
    have e2 := segSign_xzero_pos hPx hQx hRx hP'x hR'x hQ'x (neg_pos.mpr hk) hcr2 hc
      fun q hq hq0 => by rw [hset]; exact hiff q (hBC q hq) hq0
    have e3 := segSign_xzero_pos hPx hQx hRx hP'x hR'x hQ'x (neg_pos.mpr hk) hcr2 hc
      fun q hq hq0 => by rw [hset]; exact hiff q (hCA q hq) hq0
    have hneg : oriLink A B C P' Q' R' = -oriLink A B C P Q R := by
      rw [oriLink, oriLink, ← e1, ← e2, ← e3,
        segSign_swap23_of_ne (hpe hAx) (hpe hBx),
        segSign_swap23_of_ne (hpe hBx) (hpe hCx),
        segSign_swap23_of_ne (hpe hCx) (hpe hAx)]; ring
    rw [hneg, neg_eq_zero]
  · have heq : oriLink A B C P' Q' R' = oriLink A B C P Q R := by
      simp only [oriLink,
        segSign_xzero_pos hPx hQx hRx hP'x hQ'x hR'x hk hcr hc (fun q hq => hiff q (hAB q hq)),
        segSign_xzero_pos hPx hQx hRx hP'x hQ'x hR'x hk hcr hc (fun q hq => hiff q (hBC q hq)),
        segSign_xzero_pos hPx hQx hRx hP'x hQ'x hR'x hk hcr hc (fun q hq => hiff q (hCA q hq))]
    rw [heq]

private theorem oriLink_eq_zero_xzero_step {A B C P Q R R' : E}
    (hAx : A 0 ≠ 0) (hBx : B 0 ≠ 0) (hCx : C 0 ≠ 0)
    (hPQR : AffineIndependent ℝ ![P, Q, R]) (hPQR' : AffineIndependent ℝ ![P, Q, R'])
    (hPx : P 0 = 0) (hQx : Q 0 = 0) (hRx : R 0 = 0) (hR'x : R' 0 = 0)
    (hsw : Disjoint (triSweep P Q R R') (outline A B C)) :
    oriLink A B C P Q R = 0 ↔ oriLink A B C R' P Q = 0 := by
  have hmem : ∀ {U V W X : E}, AffineIndependent ℝ ![U, V, W] →
      U 0 = 0 → V 0 = 0 → W 0 = 0 → X 0 = 0 → X ∈ affineSpan ℝ ({U, V, W} : Set E) :=
    fun h u0 v0 w0 x0 => (mem_affineSpan3_iff_inner h _).mpr
      (by change planeEval _ _ _ _ = 0; rw [planeEval_xzero u0 v0 w0, x0, mul_zero])
  have hset1 : ({P, R', R} : Set E) = {P, R, R'} := by rw [Set.pair_comm R' R]
  have hset2 : ({Q, R', R} : Set E) = {Q, R, R'} := by rw [Set.pair_comm R' R]
  have hset3 : ({R', P, Q} : Set E) = {P, Q, R'} := by rw [Set.insert_comm R' P, Set.pair_comm R' Q]
  exact oriLink_eq_zero_xzero_congr hAx hBx hCx hPQR (affIndep3_perm hPQR').2.2.2.1
    hPx hQx hRx hR'x hPx hQx fun q hq _ => by
      rw [hset3]
      have hn1 : q ∉ convexHull ℝ ({P, R, R'} : Set E) := fun k =>
        Set.disjoint_left.mp hsw (Or.inl k) hq
      have hn2 : q ∉ convexHull ℝ ({Q, R, R'} : Set E) := fun k =>
        Set.disjoint_left.mp hsw (Or.inr k) hq
      exact ⟨fun h => planar_conv4_mem hPQR' (hmem hPQR' hPx hQx hR'x hRx) h
          (by rwa [hset1]) (by rwa [hset2]),
        fun h => planar_conv4_mem hPQR (hmem hPQR hPx hQx hRx hR'x) h hn1 hn2⟩

private theorem oriLink_chain3_left {A B C A' B' C' P Q R : E}
    (hPQR : AffineIndependent ℝ ![P, Q, R])
    (d1 : Disjoint (triSweep A B C C') (outline P Q R))
    (d2 : Disjoint (triSweep C' A B B') (outline P Q R))
    (d3 : Disjoint (triSweep B' C' A A') (outline P Q R)) :
    oriLink A' B' C' P Q R = oriLink A B C P Q R := by
  calc oriLink A' B' C' P Q R
      = oriLink B' C' A' P Q R := (oriLink_cycle1 A' B' C' P Q R).symm
    _ = oriLink B' C' A P Q R := oriLink_move1 hPQR d3
    _ = oriLink C' A B' P Q R := (oriLink_cycle1 B' C' A P Q R).symm
    _ = oriLink C' A B P Q R := oriLink_move1 hPQR d2
    _ = oriLink A B C' P Q R := (oriLink_cycle1 C' A B P Q R).symm
    _ = oriLink A B C P Q R := oriLink_move1 hPQR d1

private theorem oriLink_eq_zero_of_disj_hull {A B C P Q R : E}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hd : Disjoint (outline P Q R) (convexHull ℝ (outline A B C))) :
    oriLink P Q R A B C = 0 := by
  by_contra hne
  rcases isLinkedOrd_of_oriLink_ne_zero hPQR hABC
    (hd.mono_right (subset_convexHull ℝ _)) hne with ⟨p, hp, _⟩
  have hm := (Set.ext_iff.mp hp p).mpr rfl
  exact Set.disjoint_left.mp hd hm.1 hm.2

private theorem oriLink_eq_zero_symm_offAxes {A B C P Q R : E}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hdisj : Disjoint (outline A B C) (outline P Q R))
    (h0z : ∀ p ∈ outline A B C, p 2 = 0) (h1x : ∀ p ∈ outline P Q R, p 0 = 0)
    (hPz : P 2 ≠ 0)
    (ho0 : OffAxes0 (outline A B C)) (ho1 : OffAxes0 (cycEquiv '' outline P Q R))
    (h0 : oriLink A B C P Q R = 0) :
    oriLink P Q R A B C = 0 := by
  have hunl : ¬ IsLinkedOrd (outline A B C) (outline P Q R) := fun hl => by
    have h := oriLink_of_isLinkedOrd hABC hPQR hl; simp [h0] at h
  have hd : Disjoint (convexHull ℝ (outline A B C)) (outline P Q R) ∨
      Disjoint (convexHull ℝ (outline P Q R)) (outline A B C) := by
    rcases axis_pair_cases_ord ⟨P, Q, R, hPQR, rfl⟩ hdisj h0z h1x ho0 ho1 hunl with
      ⟨d, _⟩ | hn | hn
    · exact Or.inl d
    · exact Or.inl (axisNest_disjoint h0z h1x hn)
    · exact Or.inr (axisNest_disjoint_rev h0z h1x hn)
  rcases hd with hd | hd
  · exact oriLink_eq_zero_of_disj_hull hABC hPQR hd.symm
  · set D := |Q 2 - P 2| + |R 2 - P 2| + 1
    have hDp : 0 < D := abs2_add_one_pos _ _
    set δ := min (1 / 2 : ℝ) (|P 2| / (2 * D))
    have hδ0 : 0 < δ := lt_min half_pos_one (div_pos (abs_pos.mpr hPz) (mul_pos zero_lt_two hDp))
    have h1δ : 0 ≤ 1 - δ := by linarith [min_le_left (1 / 2 : ℝ) (|P 2| / (2 * D))]
    set Q' := (1 - δ) • P + δ • Q
    set R' := (1 - δ) • P + δ • R
    have hP : P ∈ convexHull ℝ (outline P Q R) :=
      subset_convexHull ℝ _ (vertices_subset_outline P Q R (Set.mem_insert _ _))
    have hQ : Q ∈ convexHull ℝ (outline P Q R) :=
      subset_convexHull ℝ _ (vertices_subset_outline P Q R (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hR : R ∈ convexHull ℝ (outline P Q R) :=
      subset_convexHull ℝ _ (vertices_subset_outline P Q R (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    have hQ' : Q' ∈ convexHull ℝ (outline P Q R) :=
      convex_convexHull ℝ _ hP hQ h1δ hδ0.le (sub_add_cancel 1 δ)
    have hR' : R' ∈ convexHull ℝ (outline P Q R) :=
      convex_convexHull ℝ _ hP hR h1δ hδ0.le (sub_add_cancel 1 δ)
    have hsub : ∀ {X Y Z : E}, X ∈ convexHull ℝ (outline P Q R) →
        Y ∈ convexHull ℝ (outline P Q R) → Z ∈ convexHull ℝ (outline P Q R) →
        Disjoint (convexHull ℝ ({X, Y, Z} : Set E)) (outline A B C) :=
      fun hx hy hz => hd.mono_left (convexHull_min
        (by rintro _ (rfl | rfl | rfl); exacts [hx, hy, hz]) (convex_convexHull ℝ _))
    have hm1 : oriLink P Q R' A B C = oriLink P Q R A B C :=
      oriLink_move1 hABC ((hsub hP hR hR').union_left (hsub hQ hR hR'))
    have hm2 : oriLink R' P Q' A B C = oriLink R' P Q A B C :=
      oriLink_move1 hABC ((hsub hR' hQ hQ').union_left (hsub hP hQ hQ'))
    have hPQ'R' : AffineIndependent ℝ ![P, Q', R'] := by
      rw [affIndep3_iff_cross3_ne_zero,
        show Q' - P = δ • (Q - P) from vec_shrink_sub P Q δ,
        show R' - P = δ • (R - P) from vec_shrink_sub P R δ,
        cross3_smul_left, cross3_smul_right]
      exact smul_ne_zero hδ0.ne'
        (smul_ne_zero hδ0.ne' ((affIndep3_iff_cross3_ne_zero P Q R).mp hPQR))
    have hd' : Disjoint (outline P Q' R') (convexHull ℝ (outline A B C)) := by
      refine Set.disjoint_left.mpr fun q hq hq0 => ?_
      have hqz : q 2 = 0 := coord_convexHull_zero h0z q hq0
      rcases (mem_convexHull3_iff P Q' R' q).mp (outline_subset_convexHull P Q' R' hq)
        with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
      have hdiff : ((u • P + v • Q' + w • R') 2 - P 2) =
          v * δ * (Q 2 - P 2) + w * δ * (R 2 - P 2) := by
        rw [sub3_1 hs]
        simp only [Q', R', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have habs : |(u • P + v • Q' + w • R') 2 - P 2| ≤ δ * D := by
        rw [hdiff]
        calc |v * δ * (Q 2 - P 2) + w * δ * (R 2 - P 2)|
            ≤ |v * δ * (Q 2 - P 2)| + |w * δ * (R 2 - P 2)| := abs_add_le _ _
          _ = v * δ * |Q 2 - P 2| + w * δ * |R 2 - P 2| := by
              rw [abs_mul (v * δ), abs_mul (w * δ), abs_of_nonneg (mul_nonneg hv hδ0.le),
                abs_of_nonneg (mul_nonneg hw hδ0.le)]
          _ ≤ δ * D := by
              have k1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (show v + w ≤ 1 by linarith) hδ0.le)
                (abs_nonneg (Q 2 - P 2))
              have k2 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (show v + w ≤ 1 by linarith) hδ0.le)
                (abs_nonneg (R 2 - P 2))
              have k3 : 0 ≤ w * δ * |Q 2 - P 2| := mul_nonneg (mul_nonneg hw hδ0.le) (abs_nonneg _)
              have k4 : 0 ≤ v * δ * |R 2 - P 2| := mul_nonneg (mul_nonneg hv hδ0.le) (abs_nonneg _)
              dsimp only [D]; linarith
      have hbd := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) _ : δ ≤ |P 2| / (2 * D)) hDp.le
      rw [half_div_mul_cancel _ _ hDp.ne'] at hbd
      rw [hqz, zero_sub, abs_neg] at habs
      linarith [abs_pos.mpr hPz]
    rw [← hm1, ← oriLink_cycle1 P Q R' A B C, ← oriLink_cycle1 Q R' P A B C,
      ← hm2, oriLink_cycle1 Q' R' P A B C, oriLink_cycle1 P Q' R' A B C]
    exact oriLink_eq_zero_of_disj_hull hABC hPQ'R' hd'

private theorem oriLink_eq_zero_symm {A B C P Q R : E}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hdisj : Disjoint (outline A B C) (outline P Q R))
    (h0 : oriLink A B C P Q R = 0) :
    oriLink P Q R A B C = 0 := by
  set n0 := cross3 (B - A) (C - A)
  set n1 := cross3 (Q - P) (R - P)
  have hn1 : n1 ≠ 0 := (affIndep3_iff_cross3_ne_zero P Q R).mp hPQR
  by_cases hcr : cross3 n0 n1 = 0
  · set c := inner ℝ n0 n1 / inner ℝ n1 n1
    have hn1p : 0 < inner ℝ n1 n1 := real_inner_self_pos.mpr hn1
    have hsq : inner ℝ n0 n0 * inner ℝ n1 n1 = inner ℝ n0 n1 ^ 2 := by
      have := cross3_norm_sq n0 n1; rw [hcr, inner_zero_left] at this; linarith
    have hn0eq : n0 = c • n1 := sub_eq_zero.mp (inner_self_eq_zero.mp (by
      have hexp : inner ℝ (n0 - c • n1) (n0 - c • n1) =
          inner ℝ n0 n0 - 2 * c * inner ℝ n0 n1 + c ^ 2 * inner ℝ n1 n1 := by
        simp only [inner_eq_sum3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hexp]; exact mul_right_cancel₀ hn1p.ne' (by
        have hc : c * inner ℝ n1 n1 = inner ℝ n0 n1 := div_mul_cancel₀ _ hn1p.ne'
        calc (inner ℝ n0 n0 - 2 * c * inner ℝ n0 n1 + c ^ 2 * inner ℝ n1 n1) * inner ℝ n1 n1
            = inner ℝ n0 n0 * inner ℝ n1 n1 - 2 * (c * inner ℝ n1 n1) * inner ℝ n0 n1 +
              (c * inner ℝ n1 n1) ^ 2 := by ring
          _ = 0 * inner ℝ n1 n1 := by rw [hc, zero_mul]; linarith)))
    have hpe : ∀ {X : E}, inner ℝ (X - P) n1 = 0 → planeEval A B C X = planeEval A B C P :=
      fun {X} hX => by
        change inner ℝ n0 (X - A) = inner ℝ n0 (P - A)
        rw [show X - A = (P - A) + (X - P) from
              ((add_comm _ _).trans (sub_add_sub_cancel X P A)).symm,
          inner_add_right, add_eq_left, hn0eq, real_inner_smul_left,
          real_inner_comm (X - P) n1, hX, mul_zero]
    have hQ : planeEval A B C Q = planeEval A B C P := hpe (by
      rw [real_inner_comm]; exact inner_cross3_left (Q - P) (R - P))
    have hR : planeEval A B C R = planeEval A B C P := hpe (by
      rw [real_inner_comm]; exact inner_cross3_right (Q - P) (R - P))
    rcases le_or_gt (planeEval A B C P) 0 with hv | hv
    · simp only [oriLink, segSign_same_nonpos hv (hQ ▸ hv),
        segSign_same_nonpos (hQ ▸ hv) (hR ▸ hv), segSign_same_nonpos (hR ▸ hv) hv, add_zero]
    · simp only [oriLink, segSign_same_pos hv (hQ ▸ hv),
        segSign_same_pos (hQ ▸ hv) (hR ▸ hv), segSign_same_pos (hR ▸ hv) hv, add_zero]
  · set w := cross3 n0 n1
    have hdet : inner ℝ (cross3 n1 w) n0 ≠ 0 := by
      rw [← inner_cross3_cycle n0 n1 w, real_inner_comm]
      exact (real_inner_self_pos.mpr hcr).ne'
    let Φ := mkBasisAffineEquiv n1 w n0 P 0 A hdet
    set A0 := Φ A; set B0 := Φ B; set C0 := Φ C
    set P0 := Φ P; set Q0 := Φ Q; set R0 := Φ R
    have hA0i := affineEquiv_affIndep3 Φ hABC
    have hP0i := affineEquiv_affIndep3 Φ hPQR
    have hd0 : Disjoint (outline A0 B0 C0) (outline P0 Q0 R0) := by
      rw [← affineEquiv_outline, ← affineEquiv_outline]
      exact Set.disjoint_image_of_injective Φ.injective hdisj
    have h0' : oriLink A0 B0 C0 P0 Q0 R0 = 0 :=
      oriLink_eq_zero_of_affineEquiv hABC hPQR hdisj Φ h0
    have hz0 : ∀ X ∈ outline A B C, (Φ X) 2 = 0 := fun X hX => by
      simp only [Φ, mkBasisAffineEquiv_apply, Matrix.cons_val]
      exact (mem_affineSpan3_iff_inner hABC X).mp
        (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
          (outline_subset_convexHull A B C hX))
    have hx0 : ∀ X ∈ outline P Q R, (Φ X) 0 = 0 := fun X hX => by
      simp only [Φ, mkBasisAffineEquiv_apply, Matrix.cons_val_zero]
      exact (mem_affineSpan3_iff_inner hPQR X).mp
        (convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
          (outline_subset_convexHull P Q R hX))
    have hA0z := hz0 A (vertices_subset_outline A B C (Set.mem_insert _ _))
    have hB0z := hz0 B (vertices_subset_outline A B C (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hC0z := hz0 C (vertices_subset_outline A B C (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    have hP0x := hx0 P (vertices_subset_outline P Q R (Set.mem_insert _ _))
    have hQ0x := hx0 Q (vertices_subset_outline P Q R (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    have hR0x := hx0 R (vertices_subset_outline P Q R (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    rcases perturb_z_avoid hA0i hA0z hB0z hC0z (isCompact_outline P0 Q0 R0) hd0
      with ⟨A1, B1, C1, ha1, ha2, ha3, hoA, hA1z, hB1z, hC1z, hA1x, hB1x, hC1x, _, _, _,
        hdA1, dA1, dA2, dA3⟩
    have hA1i : AffineIndependent ℝ ![A1, B1, C1] := (affIndep3_perm ha3).2.2.2.1
    have ho1 : oriLink A1 B1 C1 P0 Q0 R0 = 0 :=
      (oriLink_chain3_left hP0i dA1 dA2 dA3).trans h0'
    set K : Set E := outline A0 B0 C0 ∪ outline A1 B1 C1 ∪
      (triSweep A0 B0 C0 C1 ∪ triSweep C1 A0 B0 B1 ∪ triSweep B1 C1 A0 A1)
    have hKc : IsCompact (cycEquiv '' K) :=
      (((isCompact_outline A0 B0 C0).union (isCompact_outline A1 B1 C1)).union
        (((isCompact_triSweep _ _ _ _).union (isCompact_triSweep _ _ _ _)).union
          (isCompact_triSweep _ _ _ _))).image cycEquiv.continuous_of_finiteDimensional
    have hKd : Disjoint (outline (cycEquiv P0) (cycEquiv Q0) (cycEquiv R0)) (cycEquiv '' K) := by
      rw [← affineEquiv_outline]
      exact Set.disjoint_image_of_injective cycEquiv.injective
        ((hd0.symm.union_right hdA1.symm).union_right
          ((dA1.symm.union_right dA2.symm).union_right dA3.symm))
    rcases perturb_z_avoid (affineEquiv_affIndep3 cycEquiv hP0i) hP0x hQ0x hR0x hKc hKd
      with ⟨P1', Q1', R1', hp1', hp2', hp3', hoP', hP1'z, hQ1'z, hR1'z, _, _, _,
        hP1'y, hQ1'y, hR1'y, hdP1', dP1', dP2', dP3'⟩
    set P1 := cycEquiv.symm P1'; set Q1 := cycEquiv.symm Q1'; set R1 := cycEquiv.symm R1'
    have hpull_sw : ∀ {U V W W' : E},
        Disjoint (triSweep (cycEquiv U) (cycEquiv V) (cycEquiv W) (cycEquiv W')) (cycEquiv '' K) →
        Disjoint (triSweep U V W W') K := fun hd => by
      refine Set.disjoint_left.mpr fun q hq hqK => Set.disjoint_left.mp hd ?_ ⟨q, hqK, rfl⟩
      have hmap : ∀ {X Y Z : E}, q ∈ convexHull ℝ ({X, Y, Z} : Set E) →
          cycEquiv q ∈ convexHull ℝ ({cycEquiv X, cycEquiv Y, cycEquiv Z} : Set E) := fun h => by
        have := Set.mem_image_of_mem cycEquiv h
        rwa [affineEquiv_convexHull, Set.image_insert_eq, Set.image_insert_eq,
          Set.image_singleton] at this
      exact hq.imp hmap hmap
    have eP : cycEquiv P1 = P1' := cycEquiv.apply_symm_apply P1'
    have eQ : cycEquiv Q1 = Q1' := cycEquiv.apply_symm_apply Q1'
    have eR : cycEquiv R1 = R1' := cycEquiv.apply_symm_apply R1'
    have dP1 : Disjoint (triSweep P0 Q0 R0 R1) K := hpull_sw (by rwa [eR])
    have dP2 : Disjoint (triSweep R1 P0 Q0 Q1) K := hpull_sw (by rwa [eR, eQ])
    have dP3 : Disjoint (triSweep Q1 R1 P0 P1) K := hpull_sw (by rwa [eQ, eR, eP])
    have hdP1 : Disjoint (outline P1 Q1 R1) K := by
      have : cycEquiv '' outline P1 Q1 R1 = outline P1' Q1' R1' := by
        rw [affineEquiv_outline, eP, eQ, eR]
      exact Set.disjoint_left.mpr fun q hq hqK =>
        Set.disjoint_left.mp hdP1' (this ▸ ⟨q, hq, rfl⟩) ⟨q, hqK, rfl⟩
    have hpull_ai : ∀ {U V W : E},
        AffineIndependent ℝ ![cycEquiv U, cycEquiv V, cycEquiv W] →
        AffineIndependent ℝ ![U, V, W] := fun hai => by
      have := affineEquiv_affIndep3 cycEquiv.symm hai
      simpa only [AffineEquiv.symm_apply_apply] using this
    have hp1 : AffineIndependent ℝ ![P0, Q0, R1] := hpull_ai (by rwa [eR])
    have hp2 : AffineIndependent ℝ ![R1, P0, Q1] := hpull_ai (by rwa [eR, eQ])
    have hp3 : AffineIndependent ℝ ![Q1, R1, P1] := hpull_ai (by rwa [eQ, eR, eP])
    have hP1i : AffineIndependent ℝ ![P1, Q1, R1] := (affIndep3_perm hp3).2.2.2.1
    have hsubA0 : outline A0 B0 C0 ⊆ K := Set.subset_union_left.trans Set.subset_union_left
    have hsubA1 : outline A1 B1 C1 ⊆ K := Set.subset_union_right.trans Set.subset_union_left
    have ho2 : oriLink A1 B1 C1 P1 Q1 R1 = 0 :=
      (((oriLink_eq_zero_xzero_step hA1x hB1x hC1x hP0i hp1 hP0x hQ0x hR0x hR1'z
        (dP1.mono_right hsubA1)).trans
        (oriLink_eq_zero_xzero_step hA1x hB1x hC1x (affIndep3_perm hp1).2.2.2.1 hp2
          hR1'z hP0x hQ0x hQ1'z (dP2.mono_right hsubA1))).trans
        (oriLink_eq_zero_xzero_step hA1x hB1x hC1x (affIndep3_perm hp2).2.2.2.1 hp3
          hQ1'z hR1'z hP0x hP1'z (dP3.mono_right hsubA1))).mp ho1
    have ho3 : oriLink P1 Q1 R1 A1 B1 C1 = 0 :=
      oriLink_eq_zero_symm_offAxes hA1i hP1i (hdP1.mono_right hsubA1).symm
        (fun p hp => coord_convexHull_zero (S := {A1, B1, C1})
          (by rintro _ (rfl | rfl | rfl); exacts [hA1z, hB1z, hC1z])
          p (outline_subset_convexHull A1 B1 C1 hp))
        (fun p hp => coord_convexHull_zero (S := {P1, Q1, R1})
          (by rintro _ (rfl | rfl | rfl); exacts [hP1'z, hQ1'z, hR1'z])
          p (outline_subset_convexHull P1 Q1 R1 hp))
        hP1'y hoA (by rwa [affineEquiv_outline, eP, eQ, eR]) ho2
    have ho3r : oriLink (rotXZEquiv P1) (rotXZEquiv Q1) (rotXZEquiv R1)
        (rotXZEquiv A1) (rotXZEquiv B1) (rotXZEquiv C1) = 0 :=
      oriLink_eq_zero_of_affineEquiv hP1i hA1i (hdP1.mono_right hsubA1) rotXZEquiv ho3
    have hrot_sw : ∀ {U V W W' : E}, triSweep U V W W' ⊆ K →
        Disjoint (triSweep (rotXZEquiv U) (rotXZEquiv V) (rotXZEquiv W) (rotXZEquiv W'))
          (outline (rotXZEquiv P1) (rotXZEquiv Q1) (rotXZEquiv R1)) := fun hsub => by
      rw [← affineEquiv_outline]
      have hd := (hdP1.mono_right hsub).symm
      refine Set.disjoint_left.mpr fun _ hq hmem => ?_
      rcases hmem with ⟨p, hp, rfl⟩
      refine Set.disjoint_left.mp hd ?_ hp
      have hmap : ∀ {X Y Z : E},
          rotXZEquiv p ∈ convexHull ℝ ({rotXZEquiv X, rotXZEquiv Y, rotXZEquiv Z} : Set E) →
          p ∈ convexHull ℝ ({X, Y, Z} : Set E) := fun h => by
        rw [← Set.image_singleton, ← Set.image_insert_eq, ← Set.image_insert_eq,
          ← affineEquiv_convexHull] at h
        exact (rotXZEquiv.injective.mem_set_image).mp h
      exact hq.imp hmap hmap
    have ho4r : oriLink (rotXZEquiv P1) (rotXZEquiv Q1) (rotXZEquiv R1)
        (rotXZEquiv A0) (rotXZEquiv B0) (rotXZEquiv C0) = 0 :=
      (((oriLink_eq_zero_xzero_step hP1'y hQ1'y hR1'y (affineEquiv_affIndep3 rotXZEquiv hA0i)
          (affineEquiv_affIndep3 rotXZEquiv ha1) hA0z hB0z hC0z hC1z
          (hrot_sw ((Set.subset_union_left.trans Set.subset_union_left).trans
            Set.subset_union_right))).trans
        (oriLink_eq_zero_xzero_step hP1'y hQ1'y hR1'y
          (affIndep3_perm (affineEquiv_affIndep3 rotXZEquiv ha1)).2.2.2.1
          (affineEquiv_affIndep3 rotXZEquiv ha2) hC1z hA0z hB0z hB1z
          (hrot_sw ((Set.subset_union_right.trans Set.subset_union_left).trans
            Set.subset_union_right)))).trans
        (oriLink_eq_zero_xzero_step hP1'y hQ1'y hR1'y
          (affIndep3_perm (affineEquiv_affIndep3 rotXZEquiv ha2)).2.2.2.1
          (affineEquiv_affIndep3 rotXZEquiv ha3) hB1z hC1z hA0z hA1z
          (hrot_sw (Set.subset_union_right.trans Set.subset_union_right)))).mpr ho3r
    have ho4 : oriLink P1 Q1 R1 A0 B0 C0 = 0 := by
      have := oriLink_eq_zero_of_affineEquiv (affineEquiv_affIndep3 rotXZEquiv hP1i)
        (affineEquiv_affIndep3 rotXZEquiv hA0i)
        (by rw [← affineEquiv_outline rotXZEquiv P1 Q1 R1,
                ← affineEquiv_outline rotXZEquiv A0 B0 C0]
            exact (Set.disjoint_image_iff rotXZEquiv.injective).mpr (hdP1.mono_right hsubA0))
        rotXZEquiv.symm ho4r
      simpa only [AffineEquiv.symm_apply_apply] using this
    have ho5 : oriLink P0 Q0 R0 A0 B0 C0 = 0 :=
      (oriLink_chain3_left hA0i (dP1.mono_right hsubA0) (dP2.mono_right hsubA0)
        (dP3.mono_right hsubA0)).symm.trans ho4
    have ho6 := oriLink_eq_zero_of_affineEquiv hP0i hA0i hd0.symm Φ.symm ho5
    simpa only [A0, B0, C0, P0, Q0, R0, AffineEquiv.symm_apply_apply] using ho6

private theorem isLinkedPair_iff_oriLink_ne_zero {A B C P Q R : E}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hPQR : AffineIndependent ℝ ![P, Q, R])
    (hdisj : Disjoint (outline A B C) (outline P Q R)) :
    IsLinkedPair (outline A B C) (outline P Q R) ↔ oriLink A B C P Q R ≠ 0 :=
  ⟨fun ⟨h1, _⟩ h0 => by have h := oriLink_of_isLinkedOrd hABC hPQR h1; simp [h0] at h,
   fun hne => ⟨isLinkedOrd_of_oriLink_ne_zero hABC hPQR hdisj hne,
     isLinkedOrd_of_oriLink_ne_zero hPQR hABC hdisj.symm
       fun h0 => hne (oriLink_eq_zero_symm hPQR hABC hdisj.symm h0)⟩⟩

private theorem axis_pair_cases {L : Fin 3 → Set E} (h : CoordGenPos L)
    (hunl : ¬ IsLinkedPair (L 0) (L 1)) :
    (Disjoint (convexHull ℝ (L 0)) (L 1) ∧ Disjoint (convexHull ℝ (L 1)) (L 0)) ∨
    AxisNest (L 0) (L 1) ∨ AxisNest (L 1) (L 0) :=
  axis_pair_cases_ord (h.1.1.1 1) (h.1.1.2 0 1 (fun k => by cases k))
    h.1.2.1 h.1.2.2.1 h.2.1 h.2.2.1 fun hlo => by
      rcases h.1.1.1 0 with ⟨A, B, C, hABC, h0⟩
      rcases h.1.1.1 1 with ⟨P, Q, R, hPQR, h1⟩
      have hd : Disjoint (outline A B C) (outline P Q R) :=
        h0 ▸ h1 ▸ h.1.1.2 0 1 (fun k => by cases k)
      rw [h0, h1] at hlo hunl
      exact hunl ((isLinkedPair_iff_oriLink_ne_zero hABC hPQR hd).mpr fun hz => by
        have e := oriLink_of_isLinkedOrd hABC hPQR hlo; simp [hz] at e)

private theorem isLinkedPair_elemMove_left {n : ℕ} {L M : Fin n → Set E}
    (hL : IsTriangleSet L) (hM : IsTriangleSet M)
    {k v : Fin n} {A B C C' : E} (huv : k ≠ v)
    (hABC : AffineIndependent ℝ ![A, B, C]) (hLk : L k = outline A B C)
    (hnl : C' ∉ line[ℝ, A, B])
    (hsw : ∀ r, r ≠ k → Disjoint (triSweep A B C C') (L r))
    (hMeq : M = Function.update L k (outline A B C')) :
    IsLinkedPair (L k) (L v) ↔ IsLinkedPair (M k) (M v) := by
  have hABC' : AffineIndependent ℝ ![A, B, C'] :=
    (not_mem_line_iff_affIndep3 (affIndep3_ne hABC).1).mp hnl
  rcases hL.1 v with ⟨P, Q, R, hPQR, hLv⟩
  have hMu : M k = outline A B C' := by rw [hMeq, Function.update_self]
  have hMv : M v = outline P Q R := by rw [hMeq, Function.update_of_ne huv.symm, hLv]
  have hd1 : Disjoint (outline A B C) (outline P Q R) := by rw [← hLk, ← hLv]; exact hL.2 k v huv
  have hd2 : Disjoint (outline A B C') (outline P Q R) := by rw [← hMu, ← hMv]; exact hM.2 k v huv
  have hd3 : Disjoint (triSweep A B C C') (outline P Q R) := by rw [← hLv]; exact hsw v huv.symm
  have he1 := isLinkedPair_iff_oriLink_ne_zero hABC hPQR hd1
  have he2 := isLinkedPair_iff_oriLink_ne_zero hABC' hPQR hd2
  have he3 := oriLink_move1 hPQR hd3
  rw [hLk, hLv, hMu, hMv, he1, he2, he3]

private theorem isLinkedPair_elemMove_iff {n : ℕ} {L M : Fin n → Set E}
    (hem : ElementaryMove L M) {i j : Fin n} (hij : i ≠ j) :
    IsLinkedPair (L i) (L j) ↔ IsLinkedPair (M i) (M j) := by
  have hM := elementaryMove_right_isTriangleSet hem
  rcases hem with ⟨hL, k, A, B, C, C', hABC, hLk, hnl, hsw, hMeq⟩
  by_cases hki : k = i
  · subst hki; exact isLinkedPair_elemMove_left hL hM hij hABC hLk hnl hsw hMeq
  · by_cases hkj : k = j
    · subst hkj
      have hji := isLinkedPair_elemMove_left hL hM hij.symm hABC hLk hnl hsw hMeq
      exact ⟨fun h => ⟨(hji.mp ⟨h.2, h.1⟩).2, (hji.mp ⟨h.2, h.1⟩).1⟩,
        fun h => ⟨(hji.mpr ⟨h.2, h.1⟩).2, (hji.mpr ⟨h.2, h.1⟩).1⟩⟩
    · rw [hMeq, Function.update_of_ne (Ne.symm hki), Function.update_of_ne (Ne.symm hkj)]

private theorem isLinkedPair_combIsotopic_iff {n : ℕ} {L M : Fin n → Set E}
    (_hL : IsTriangleSet L) (h : CombIsotopic L M) {i j : Fin n} (hij : i ≠ j) :
    IsLinkedPair (L i) (L j) ↔ IsLinkedPair (M i) (M j) := by
  have haux : ∀ {A B : Fin n → Set E}, Relation.ReflTransGen ElementaryMove A B →
      (IsLinkedPair (A i) (A j) ↔ IsLinkedPair (B i) (B j)) := fun hrtg => by
    induction hrtg with
    | refl => exact Iff.rfl
    | tail _ hem ih => exact ih.trans (isLinkedPair_elemMove_iff hem hij)
  exact h.elim haux fun k => (haux k).symm

private theorem shrink_to_vertex {n : ℕ} {L : Fin n → Set E} (hL : IsTriangleSet L)
    (j : Fin n) {A B C : E} (hABC : AffineIndependent ℝ ![A, B, C]) (hLj : L j = outline A B C)
    (hfree : ∀ i, i ≠ j → Disjoint (convexHull ℝ (L j)) (L i))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let S' := outline A ((1 - δ) • A + δ • B) ((1 - δ) • A + δ • C)
    CombIsotopic L (Function.update L j S') ∧
      IsTriangleSet (Function.update L j S') ∧
      convexHull ℝ S' ⊆ convexHull ℝ (L j) ∧
      (∀ k : Fin 3, A k ≠ 0 →
        δ ≤ |A k| / (2 * (|B k - A k| + |C k - A k| + 1)) →
        ∀ p ∈ convexHull ℝ S', p k ≠ 0) := by
  set B' := (1 - δ) • A + δ • B
  set C' := (1 - δ) • A + δ • C
  have hsub : convexHull ℝ (L j) = convexHull ℝ ({A, B, C} : Set E) := by
    rw [hLj, convexHull_outline]
  have hA : A ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hB : B ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hC : C ∈ convexHull ℝ ({A, B, C} : Set E) := subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hB' : B' ∈ convexHull ℝ ({A, B, C} : Set E) :=
    convex_convexHull ℝ _ hA hB (sub_nonneg.mpr hδ1.le) hδ0.le (sub_add_cancel 1 δ)
  have hC' : C' ∈ convexHull ℝ ({A, B, C} : Set E) :=
    convex_convexHull ℝ _ hA hC (sub_nonneg.mpr hδ1.le) hδ0.le (sub_add_cancel 1 δ)
  have hABC' : AffineIndependent ℝ ![A, B, C'] := by
    rw [affIndep3_iff_cross3_ne_zero,
      show C' - A = δ • (C - A) from vec_shrink_sub A C δ, cross3_smul_right]
    exact smul_ne_zero hδ0.ne' ((affIndep3_iff_cross3_ne_zero A B C).mp hABC)
  have hm1 : ElementaryMove L (Function.update L j (outline A B C')) := by
    refine ⟨hL, j, A, B, C, C', hABC, hLj,
      (not_mem_line_iff_affIndep3 (affIndep3_ne hABC).1).mpr hABC', fun i hij => ?_, rfl⟩
    refine Disjoint.mono_left ?_ (hsub ▸ hfree i hij)
    rintro p (hp | hp)
    · exact convexHull_min (by rintro q (rfl | rfl | rfl); exacts [hA, hC, hC'])
        (convex_convexHull ℝ _) hp
    · exact convexHull_min (by rintro q (rfl | rfl | rfl); exacts [hB, hC, hC'])
        (convex_convexHull ℝ _) hp
  set L1 := Function.update L j (outline A B C')
  have hAC'B' : AffineIndependent ℝ ![A, C', B'] := by
    rw [affIndep3_iff_cross3_ne_zero,
      show B' - A = δ • (B - A) from vec_shrink_sub A B δ, cross3_smul_right]
    exact smul_ne_zero hδ0.ne'
      ((affIndep3_iff_cross3_ne_zero A C' B).mp (affIndep3_perm hABC').1)
  have hm2 : ElementaryMove L1 (Function.update L j (outline A B' C')) := by
    refine ⟨elementaryMove_right_isTriangleSet hm1, j, A, C', B, B', (affIndep3_perm hABC').1,
      by simp [L1, (outline_perm A B C').1],
      (not_mem_line_iff_affIndep3 (affIndep3_ne (affIndep3_perm hABC').1).1).mpr hAC'B',
      fun i hij => ?_, by simp only [L1, Function.update_idem, (outline_perm A B' C').1]⟩
    simp only [L1, Function.update_of_ne hij]
    refine Disjoint.mono_left ?_ (hsub ▸ hfree i hij)
    rintro p (hp | hp)
    · exact convexHull_min (by rintro q (rfl | rfl | rfl); exacts [hA, hB, hB'])
        (convex_convexHull ℝ _) hp
    · exact convexHull_min (by rintro q (rfl | rfl | rfl); exacts [hC', hB, hB'])
        (convex_convexHull ℝ _) hp
  refine ⟨combIsotopic_trans (Or.inl (.single hm1)) (Or.inl (.single hm2)),
    elementaryMove_right_isTriangleSet hm2, ?_, ?_⟩
  · rw [convexHull_outline, hsub]
    exact convexHull_min (by rintro q (rfl | rfl | rfl); exacts [hA, hB', hC'])
      (convex_convexHull ℝ _)
  · intro k hAk hle p hp hp0
    rw [convexHull_outline] at hp
    rcases (mem_convexHull3_iff A B' C' p).mp hp with ⟨a, b, c, _, hb, hc, hs, heq⟩
    have hdiff : p k - A k = δ * (b * (B k - A k) + c * (C k - A k)) := by
      rw [heq]; simp only [B', C', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [sub3_1 hs]; ring
    have h1 : |A k| ≤ δ * (|B k - A k| + |C k - A k|) := by
      have : |p k - A k| = |A k| := by rw [hp0, zero_sub, abs_neg]
      rw [← this, hdiff, abs_mul, abs_of_pos hδ0]
      refine mul_le_mul_of_nonneg_left ?_ hδ0.le
      calc |b * (B k - A k) + c * (C k - A k)|
          ≤ |b * (B k - A k)| + |c * (C k - A k)| := abs_add_le _ _
        _ = b * |B k - A k| + c * |C k - A k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hc]
        _ ≤ 1 * |B k - A k| + 1 * |C k - A k| :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        _ = |B k - A k| + |C k - A k| := by ring
    have hden : 0 < |B k - A k| + |C k - A k| + 1 := abs2_add_one_pos _ _
    have h2 : δ * (|B k - A k| + |C k - A k|) < |A k| / 2 := by
      calc δ * (|B k - A k| + |C k - A k|)
          ≤ |A k| / (2 * (|B k - A k| + |C k - A k| + 1)) * (|B k - A k| + |C k - A k|) :=
            mul_le_mul_of_nonneg_right hle (add_nonneg (abs_nonneg _) (abs_nonneg _))
        _ < |A k| / (2 * (|B k - A k| + |C k - A k| + 1)) * (|B k - A k| + |C k - A k| + 1) :=
            mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) (div_pos (abs_pos.mpr hAk) (two_abs2_add_one_pos _ _))
        _ = |A k| / 2 := half_div_mul_cancel _ _ hden.ne'
    linarith [abs_pos.mpr hAk]

private theorem shrink0_and_finish {L : Fin 3 → Set E} (hL : IsTriangleSet L)
    (h1x : ∀ p ∈ L 1, p 0 = 0) (h2y : ∀ p ∈ L 2, p 1 = 0)
    {A B C : E} (hABC : AffineIndependent ℝ ![A, B, C]) (hL0 : L 0 = outline A B C)
    (hAx : A 0 ≠ 0) (hAy : A 1 ≠ 0)
    (hd01 : Disjoint (convexHull ℝ (L 0)) (L 1)) (hd02 : Disjoint (convexHull ℝ (L 0)) (L 2))
    (h12 : (OffAxes0 (cycEquiv '' L 1) ∧ Disjoint (convexHull ℝ (L 1)) (L 2)) ∨
      (OffAxes0 (cycEquiv '' (cycEquiv '' L 2)) ∧ Disjoint (convexHull ℝ (L 2)) (L 1))) :
    IsTrivial L := by
  set r0 := |A 0| / (2 * (|B 0 - A 0| + |C 0 - A 0| + 1))
  set r1 := |A 1| / (2 * (|B 1 - A 1| + |C 1 - A 1| + 1))
  set δ := min (1 / 2 : ℝ) (min r0 r1)
  have hδ0 : 0 < δ := lt_min half_pos_one
    (lt_min (div_pos (abs_pos.mpr hAx) (two_abs2_add_one_pos _ _))
            (div_pos (abs_pos.mpr hAy) (two_abs2_add_one_pos _ _)))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt half_lt_one'
  have hfree0 : ∀ i : Fin 3, i ≠ 0 → Disjoint (convexHull ℝ (L 0)) (L i) := fun i hi => by
    rcases fin3_cases i with rfl | rfl | rfl; exacts [(hi rfl).elim, hd01, hd02]
  obtain ⟨hi0, hset1, _, hnz0⟩ := shrink_to_vertex hL 0 hABC hL0 hfree0 hδ0 hδ1
  set S0' := outline A ((1 - δ) • A + δ • B) ((1 - δ) • A + δ • C)
  set L1 := Function.update L 0 S0'
  have hc01 : Disjoint (convexHull ℝ S0') (convexHull ℝ (L 1)) :=
    Set.disjoint_left.mpr fun p hp0 hp1 =>
      hnz0 0 hAx ((min_le_right _ _).trans (min_le_left _ _)) p hp0
        (coord_convexHull_zero h1x p hp1)
  have hc02 : Disjoint (convexHull ℝ S0') (convexHull ℝ (L 2)) :=
    Set.disjoint_left.mpr fun p hp0 hp2 =>
      hnz0 1 hAy ((min_le_right _ _).trans (min_le_right _ _)) p hp0
        (coord_convexHull_zero h2y p hp2)
  have hstep2 : ∀ (j o k : Fin 3), j ≠ 0 → o ≠ 0 → j ≠ o →
      (∀ x : Fin 3, x = 0 ∨ x = j ∨ x = o) → (∀ p ∈ L o, p k = 0) →
      (∃ P Q R : E, AffineIndependent ℝ ![P, Q, R] ∧ L j = outline P Q R ∧ P k ≠ 0) →
      Disjoint (convexHull ℝ (L j)) (L o) →
      Disjoint (convexHull ℝ S0') (convexHull ℝ (L j)) →
      Disjoint (convexHull ℝ S0') (convexHull ℝ (L o)) →
      IsTrivial L1 := by
    intro j o k hj0 ho0 hjo hcases hok ⟨P, Q, R, hPQR, hLj, hPk⟩ hdjo hcj hco
    set η := min (1 / 2 : ℝ) (|P k| / (2 * (|Q k - P k| + |R k - P k| + 1)))
    have hη0 : 0 < η := lt_min half_pos_one (div_pos (abs_pos.mpr hPk) (two_abs2_add_one_pos _ _))
    have hη1 : η < 1 := (min_le_left _ _).trans_lt half_lt_one'
    have hfreej : ∀ i : Fin 3, i ≠ j → Disjoint (convexHull ℝ (L1 j)) (L1 i) := by
      intro i hij
      rcases hcases i with rfl | rfl | rfl
      · simp only [L1, Function.update_of_ne hj0, Function.update_self]
        exact (Disjoint.mono_left (subset_convexHull ℝ _) hcj).symm
      · exact (hij rfl).elim
      · simpa [L1, hj0, ho0] using hdjo
    obtain ⟨hij, hset2, hsubj, hnzj⟩ := shrink_to_vertex hset1 j hPQR
      (by simp [L1, Function.update_of_ne hj0, hLj]) hfreej hη0 hη1
    set Sj' := outline P ((1 - η) • P + η • Q) ((1 - η) • P + η • R)
    dsimp only [L1] at hsubj; rw [Function.update_of_ne hj0] at hsubj
    have hcjo : Disjoint (convexHull ℝ Sj') (convexHull ℝ (L o)) :=
      Set.disjoint_left.mpr fun p hpj hpo =>
        hnzj k hPk (min_le_right _ _) p hpj (coord_convexHull_zero hok p hpo)
    have hc0j' : Disjoint (convexHull ℝ S0') (convexHull ℝ Sj') :=
      Disjoint.mono_right hsubj hcj
    refine ⟨Function.update L1 j Sj', hset2, fun u v huv => ?_, ⟨Equiv.refl _, hij⟩⟩
    rcases hcases u with rfl | rfl | rfl <;> rcases hcases v with rfl | rfl | rfl
    all_goals try exact (huv rfl).elim
    · simpa [L1, hj0, hj0.symm] using hc0j'
    · simpa [L1, hj0, hj0.symm, ho0, ho0.symm, hjo, hjo.symm] using hco
    · simpa [L1, hj0, hj0.symm] using hc0j'.symm
    · simpa [L1, hj0, hj0.symm, ho0, hjo, hjo.symm] using hcjo
    · simpa [L1, hj0, hj0.symm, ho0, ho0.symm, hjo, hjo.symm] using hco.symm
    · simpa [L1, ho0, hjo, hjo.symm] using hcjo.symm
  refine (isTrivial_uCombIsotopic_iff (L := L) (M := L1) ⟨Equiv.refl _, hi0⟩).mpr ?_
  rcases h12 with ⟨h1off, hd12⟩ | ⟨h2off, hd21⟩
  · rcases h1off with ⟨A', B', C', h', heq, _, _, _, hAx', _, _, _, _, _, _⟩
    refine hstep2 1 2 1 (fun k => by cases k) (fun k => by cases k) (fun k => by cases k)
      fin3_cases h2y
      ⟨cycEquiv.symm A', cycEquiv.symm B', cycEquiv.symm C',
        affineEquiv_affIndep3 cycEquiv.symm h', ?_, hAx'⟩ hd12 hc01 hc02
    rw [← affineEquiv_outline, ← heq]; refine Set.ext fun p => ?_; simp
  · rcases h2off with ⟨A', B', C', h', heq, _, _, _, _, _, _, hAy', _, _, _⟩
    let Ψ := (cycEquiv.trans cycEquiv).symm
    refine hstep2 2 1 0 (fun k => by cases k) (fun k => by cases k) (fun k => by cases k)
      (fun x => (fin3_cases x).imp_right Or.symm) h1x
      ⟨Ψ A', Ψ B', Ψ C', affineEquiv_affIndep3 Ψ h', ?_, hAy'⟩ hd21 hc02 hc01
    rw [← affineEquiv_outline, ← heq]
    refine Set.ext fun p => ?_; simp only [Ψ, Set.mem_image]
    have hcan : ∀ q : E, Ψ (cycEquiv (cycEquiv q)) = q := fun q => by
      exact (cycEquiv.symm_apply_apply (cycEquiv q)).symm ▸ cycEquiv.symm_apply_apply q
    exact ⟨fun hp => ⟨cycEquiv (cycEquiv p), ⟨cycEquiv p, ⟨p, hp, rfl⟩, rfl⟩, hcan p⟩,
      by rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩; rwa [hcan]⟩

private theorem pair_linked_or_trivial {Δ₁ Δ₂ : Set E}
    (h1 : IsTriangle Δ₁) (h2 : IsTriangle Δ₂) (hdisj : Disjoint Δ₁ Δ₂)
    (hunl : ¬ IsLinkedPair Δ₁ Δ₂) : IsTrivialPair Δ₁ Δ₂ := by
  have hc1 : IsCompact Δ₁ := by rcases h1 with ⟨A, B, C, _, rfl⟩; exact isCompact_outline A B C
  have hc2 : IsCompact Δ₂ := by rcases h2 with ⟨A, B, C, _, rfl⟩; exact isCompact_outline A B C
  rcases (hc1.union hc2).isBounded.exists_pos_norm_le with ⟨R, _, hbd⟩
  set M := R + 1
  set Δ₃ := outline (!₂[M, 0, 0] : E) !₂[M + 1, 0, 0] !₂[M, 1, 0]
  have h3 : IsTriangle Δ₃ := ⟨_, _, _, (affIndep3_iff_cross3_ne_zero _ _ _).mpr fun h0 => by
    have := congrArg (fun v : E => v 2) h0; simp [cross3] at this, rfl⟩
  have hMlt : ∀ p ∈ Δ₃, R < ‖p‖ := by
    intro p hp
    rcases (mem_convexHull3_iff (!₂[M, 0, 0] : E) !₂[M + 1, 0, 0] !₂[M, 1, 0] p).mp
      (outline_subset_convexHull _ _ _ hp) with ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    set q := a • (!₂[M, 0, 0] : E) + b • !₂[M + 1, 0, 0] + c • !₂[M, 1, 0]
    have hx : R < q 0 := by
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, M]
      nlinarith
    have hle : |q 0| ≤ ‖q‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, ← real_inner_self_eq_norm_sq,
        inner_eq_sum3]
      nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    linarith [le_abs_self (q 0)]
  have hd13 : Disjoint Δ₁ Δ₃ := Set.disjoint_left.mpr fun p hp1 hp3 =>
    lt_irrefl R ((hMlt p hp3).trans_le (hbd p (Or.inl hp1)))
  have hd23 : Disjoint Δ₂ Δ₃ := Set.disjoint_left.mpr fun p hp2 hp3 =>
    lt_irrefl R ((hMlt p hp3).trans_le (hbd p (Or.inr hp2)))
  let L : Fin 3 → Set E := ![Δ₁, Δ₂, Δ₃]
  have hL : IsTriangleSet L :=
    ⟨fun i => by rcases fin3_cases i with rfl | rfl | rfl; exacts [h1, h2, h3],
     fun i j hij => by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals try exact (hij rfl).elim
      exacts [hdisj, hd13, hdisj.symm, hd23, hd13.symm, hd23.symm]⟩
  rcases to_coordGenPos hL with ⟨Φ, L', hiso, hgp⟩
  have hunl' : ¬ IsLinkedPair (L' 0) (L' 1) := fun hl' =>
    hunl ((affineEquiv_isLinkedPair Φ).mp
      ((isLinkedPair_combIsotopic_iff (affineEquiv_isTriangleSet Φ hL) hiso
        (fun h => by cases h)).mpr hl'))
  have hpair_shrink : ∀ {S0 S1 : Set E} (k : Fin 3),
      IsTriangle S0 → IsTriangle S1 → Disjoint S0 S1 → (∀ p ∈ S1, p k = 0) →
      (∃ A B C : E, AffineIndependent ℝ ![A, B, C] ∧ S0 = outline A B C ∧ A k ≠ 0) →
      Disjoint (convexHull ℝ S0) S1 → IsTrivialPair S0 S1 := by
    intro S0 S1 k hS0 hS1 hdS h1k ⟨A, B, C, hABC, hS0eq, hAk⟩ hfree
    let P : Fin 2 → Set E := ![S0, S1]
    have hP : IsTriangleSet P :=
      ⟨fun i => match i with | 0 => hS0 | 1 => hS1,
       fun i j hij => by
        match i, j with | 0, 0 => exact (hij rfl).elim | 0, 1 => exact hdS | 1, 0 => exact hdS.symm | 1, 1 => exact (hij rfl).elim⟩
    set δ := min (1 / 2 : ℝ) (|A k| / (2 * (|B k - A k| + |C k - A k| + 1)))
    have hδ0 : 0 < δ := lt_min half_pos_one (div_pos (abs_pos.mpr hAk) (two_abs2_add_one_pos _ _))
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt half_lt_one'
    obtain ⟨hi, hset, _, hnz⟩ := shrink_to_vertex hP 0 hABC hS0eq
      (fun i hi => by rcases fin2_cases i with rfl | rfl; exacts [(hi rfl).elim, hfree]) hδ0 hδ1
    have hcd : Disjoint
        (convexHull ℝ (outline A ((1 - δ) • A + δ • B) ((1 - δ) • A + δ • C)))
        (convexHull ℝ S1) :=
      Set.disjoint_left.mpr fun p hp0 hp1 =>
        hnz k hAk (min_le_right _ _) p hp0 (coord_convexHull_zero h1k p hp1)
    refine ⟨_, hset, fun i j hij => ?_, ⟨Equiv.refl _, hi⟩⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    exacts [(hij rfl).elim, by simpa [P] using hcd, by simpa [P] using hcd.symm, (hij rfl).elim]
  have htriv' : IsTrivialPair (L' 0) (L' 1) := by
    have hd01 : Disjoint (convexHull ℝ (L' 0)) (L' 1) ∨ Disjoint (convexHull ℝ (L' 1)) (L' 0) := by
      rcases axis_pair_cases hgp hunl' with ⟨h0, _⟩ | hn01 | hn10
      · exact Or.inl h0
      · exact Or.inl (axisNest_disjoint hgp.1.2.1 hgp.1.2.2.1 hn01)
      · exact Or.inr (axisNest_disjoint_rev hgp.1.2.1 hgp.1.2.2.1 hn10)
    rcases hd01 with hd | hd
    · rcases hgp.2.1 with ⟨A, B, C, hABC, heq, _, _, _, hAx, _, _, _, _, _, _⟩
      exact hpair_shrink 0 (hgp.1.1.1 0) (hgp.1.1.1 1)
        (hgp.1.1.2 0 1 (fun h => by cases h)) hgp.1.2.2.1 ⟨A, B, C, hABC, heq, hAx⟩ hd
    · rcases hgp.2.2.1 with ⟨A', B', C', hABC', heq, _, _, _, _, _, _, hAy', _, _, _⟩
      refine isTrivialPair_symm (hpair_shrink 2 (hgp.1.1.1 1) (hgp.1.1.1 0)
        (hgp.1.1.2 1 0 (fun h => by cases h)) hgp.1.2.1
        ⟨cycEquiv.symm A', cycEquiv.symm B', cycEquiv.symm C',
          affineEquiv_affIndep3 cycEquiv.symm hABC', ?_, hAy'⟩ hd)
      rw [← affineEquiv_outline, ← heq]
      exact Set.ext fun p => ⟨fun hp => ⟨cycEquiv p, ⟨p, hp, rfl⟩, cycEquiv.symm_apply_apply p⟩, by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact (cycEquiv.symm_apply_apply q).symm ▸ hq⟩
  have hf23 : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by
    intro i j hij
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      first | rfl | cases hij
  have hres2 : CombIsotopic ![Φ '' Δ₁, Φ '' Δ₂] ![L' 0, L' 1] := by
    have hr := restrict_combIsotopic hiso ⟨![0, 1], hf23⟩
    have eL : (fun i => Φ '' L i) ∘ (⟨![0, 1], hf23⟩ : Fin 2 ↪ Fin 3) = ![Φ '' Δ₁, Φ '' Δ₂] := by
      funext i; refine Set.ext fun p => ?_; rcases fin2_cases i with rfl | rfl <;> rfl
    have eR : L' ∘ (⟨![0, 1], hf23⟩ : Fin 2 ↪ Fin 3) = ![L' 0, L' 1] := by
      funext i; refine Set.ext fun p => ?_; rcases fin2_cases i with rfl | rfl <;> rfl
    rwa [eL, eR] at hr
  have htrivΦ : IsTrivialPair (Φ '' Δ₁) (Φ '' Δ₂) :=
    (isTrivial_uCombIsotopic_iff (L := ![Φ '' Δ₁, Φ '' Δ₂]) (M := ![L' 0, L' 1])
      ⟨Equiv.refl _, hres2⟩).mpr htriv'
  have hback := affineEquiv_isTrivial Φ.symm htrivΦ
  have heq2 : (fun i : Fin 2 => Φ.symm '' (![Φ '' Δ₁, Φ '' Δ₂] i)) = ![Δ₁, Δ₂] := by
    funext i; refine Set.ext fun p => ?_; rcases fin2_cases i with rfl | rfl <;> simp
  rwa [heq2] at hback

private theorem free0_isTrivial {L : Fin 3 → Set E} (h : CoordGenPos L)
    (hd01 : Disjoint (convexHull ℝ (L 0)) (L 1)) (hd02 : Disjoint (convexHull ℝ (L 0)) (L 2))
    (hunl12 : ¬ IsLinkedPair (L 1) (L 2)) : IsTrivial L := by
  have hunl' : ¬ IsLinkedPair (cycTriple L 0) (cycTriple L 1) := fun k =>
    hunl12 ((affineEquiv_isLinkedPair cycEquiv).mp k)
  have hcg := cycTriple_coordGenPos h
  have h12' : Disjoint (convexHull ℝ (cycTriple L 0)) (cycTriple L 1) ∨
      Disjoint (convexHull ℝ (cycTriple L 1)) (cycTriple L 0) := by
    rcases axis_pair_cases hcg hunl' with ⟨k, _⟩ | hn01 | hn10
    · exact Or.inl k
    · exact Or.inl (axisNest_disjoint hcg.1.2.1 hcg.1.2.2.1 hn01)
    · exact Or.inr (axisNest_disjoint_rev hcg.1.2.1 hcg.1.2.2.1 hn10)
  have h12 : Disjoint (convexHull ℝ (L 1)) (L 2) ∨ Disjoint (convexHull ℝ (L 2)) (L 1) := by
    rcases h12' with k | k
    · change Disjoint (convexHull ℝ (cycEquiv '' L 1)) (cycEquiv '' L 2) at k
      rw [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective] at k
      exact Or.inl k
    · change Disjoint (convexHull ℝ (cycEquiv '' L 2)) (cycEquiv '' L 1) at k
      rw [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective] at k
      exact Or.inr k
  rcases h.2.1 with ⟨A, B, C, hABC, hL0, _, _, _, hAx, _, _, hAy, _, _, _⟩
  exact shrink0_and_finish h.1.1 h.1.2.2.1 h.1.2.2.2 hABC hL0 hAx hAy hd01 hd02
    (h12.imp (⟨h.2.2.1, ·⟩) (⟨h.2.2.2, ·⟩))

-- ============================================================================
-- Section 4: Non-concurrent cyclic unlinking (Subcase 2A)
-- ============================================================================

private theorem move0_step {L : Fin 3 → Set E} (hL : IsTriangleSet L)
    {A B C C' : E} (hABC : AffineIndependent ℝ ![A, B, C]) (hL0 : L 0 = outline A B C)
    (hABC' : AffineIndependent ℝ ![A, B, C'])
    (hmiss1 : ∀ p ∈ convexHull ℝ ({A, C, C'} : Set E) ∪ convexHull ℝ ({B, C, C'} : Set E),
      p ∉ L 1)
    (hmiss2 : ∀ p ∈ convexHull ℝ ({A, C, C'} : Set E) ∪ convexHull ℝ ({B, C, C'} : Set E),
      p ∉ L 2) :
    CombIsotopic L (Function.update L 0 (outline A B C')) ∧
      IsTriangleSet (Function.update L 0 (outline A B C')) := by
  have hem : ElementaryMove L (Function.update L 0 (outline A B C')) :=
    ⟨hL, 0, A, B, C, C', hABC, hL0,
      (not_mem_line_iff_affIndep3 (affIndep3_ne hABC).1).mpr hABC',
      fun i hi => by
        rcases fin3_cases i with rfl | rfl | rfl
        exacts [(hi rfl).elim, Set.disjoint_left.mpr hmiss1, Set.disjoint_left.mpr hmiss2], rfl⟩
  exact ⟨Or.inl (.single hem), elementaryMove_right_isTriangleSet hem⟩

private theorem zplane_affIndep {A B C : E}
    (hdet : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0) :
    AffineIndependent ℝ ![A, B, C] :=
  (affIndep3_iff_cross3_ne_zero A B C).mpr fun h0 =>
    hdet (by simpa [cross3] using congrArg (fun v : E => v 2) h0)

private theorem zplane_vertices_order {S : Set E} (hoff : OffAxes0 S)
    {a0 b0 : ℝ} (hab : a0 < b0) (hout : {x : ℝ | !₂[x, 0, 0] ∈ S} = {a0, b0}) :
    ∃ A B C : E, AffineIndependent ℝ ![A, B, C] ∧ S = outline A B C ∧
      A 2 = 0 ∧ B 2 = 0 ∧ C 2 = 0 ∧ A 0 ≠ 0 ∧ B 0 ≠ 0 ∧ C 0 ≠ 0 ∧
      ((0 < A 1 ∧ 0 < B 1 ∧ C 1 < 0) ∨ (A 1 < 0 ∧ B 1 < 0 ∧ 0 < C 1)) ∧
      !₂[b0, 0, 0] ∈ segment ℝ A C ∧ !₂[a0, 0, 0] ∈ segment ℝ B C := by
  rcases hoff with ⟨U, V, W, hUVW, rfl, hUz, hVz, hWz, hUx, hVx, hWx, hUy, hVy, hWy, _⟩
  have hsame_false : (0 < U 1 ∧ 0 < V 1 ∧ 0 < W 1) ∨ (U 1 < 0 ∧ V 1 < 0 ∧ W 1 < 0) → False := by
    intro hsame
    have hm : !₂[a0, 0, 0] ∈ convexHull ℝ ({U, V, W} : Set E) :=
      outline_subset_convexHull U V W ((Set.ext_iff.mp hout a0).mpr (Set.mem_insert _ _))
    rcases (mem_convexHull3_iff U V W !₂[a0, 0, 0]).mp hm with ⟨a, b, c, ha, hb, hc, hs, heq⟩
    have hy : a * U 1 + b * V 1 + c * W 1 = 0 := (congrArg (fun p : E => p 1) heq).symm
    exact hsame.elim (fun ⟨h1, h2, h3⟩ => (add3_pos ha hb hc hs h1 h2 h3).ne' hy)
      (fun ⟨h1, h2, h3⟩ => (add3_neg ha hb hc hs h1 h2 h3).ne hy)
  have htwo1 : ∃ P Q R : E, AffineIndependent ℝ ![P, Q, R] ∧ outline U V W = outline P Q R ∧
      P 2 = 0 ∧ Q 2 = 0 ∧ R 2 = 0 ∧ P 0 ≠ 0 ∧ Q 0 ≠ 0 ∧ R 0 ≠ 0 ∧
      ((0 < P 1 ∧ 0 < Q 1 ∧ R 1 < 0) ∨ (P 1 < 0 ∧ Q 1 < 0 ∧ 0 < R 1)) := by
    have hp := affIndep3_perm hUVW; have ho := outline_perm U V W
    rcases lt_or_gt_of_ne hUy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hVy with h2 | h2 <;>
      rcases lt_or_gt_of_ne hWy with h3 | h3
    · exact (hsame_false (Or.inr ⟨h1, h2, h3⟩)).elim
    · exact ⟨U, V, W, hUVW, rfl, hUz, hVz, hWz, hUx, hVx, hWx, Or.inr ⟨h1, h2, h3⟩⟩
    · exact ⟨W, U, V, hp.2.2.2.1, ho.2.2.2.1.symm, hWz, hUz, hVz, hWx, hUx, hVx,
        Or.inr ⟨h3, h1, h2⟩⟩
    · exact ⟨V, W, U, hp.2.2.1, ho.2.2.1.symm, hVz, hWz, hUz, hVx, hWx, hUx,
        Or.inl ⟨h2, h3, h1⟩⟩
    · exact ⟨V, W, U, hp.2.2.1, ho.2.2.1.symm, hVz, hWz, hUz, hVx, hWx, hUx,
        Or.inr ⟨h2, h3, h1⟩⟩
    · exact ⟨W, U, V, hp.2.2.2.1, ho.2.2.2.1.symm, hWz, hUz, hVz, hWx, hUx, hVx,
        Or.inl ⟨h3, h1, h2⟩⟩
    · exact ⟨U, V, W, hUVW, rfl, hUz, hVz, hWz, hUx, hVx, hWx, Or.inl ⟨h1, h2, h3⟩⟩
    · exact (hsame_false (Or.inl ⟨h1, h2, h3⟩)).elim
  rcases htwo1 with ⟨P, Q, R, hPQR, heq, hPz, hQz, hRz, hPx, hQx, hRx, hsgn⟩
  have hnoPQ : ∀ x : ℝ, !₂[x, 0, 0] ∉ segment ℝ P Q := by
    rintro x ⟨a, b, ha, hb, hs, hq⟩
    have hy : a * P 1 + b * Q 1 = 0 := congrArg (fun p : E => p 1) hq
    exact hsgn.elim (fun ⟨h1, h2, _⟩ => (add2_pos ha hb hs h1 h2).ne' hy)
      (fun ⟨h1, h2, _⟩ => (add2_neg ha hb hs h1 h2).ne hy)
  have huniq : ∀ (X : E) (x1 x2 : ℝ), X 1 * R 1 < 0 →
      !₂[x1, 0, 0] ∈ segment ℝ X R → !₂[x2, 0, 0] ∈ segment ℝ X R → x1 = x2 := by
    intro X x1 x2 hmul ⟨a1, b1, _, _, s1, q1⟩ ⟨a2, b2, _, _, s2, q2⟩
    have hne : X 1 - R 1 ≠ 0 := fun h0 => by
      rw [sub_eq_zero.mp h0] at hmul; exact not_lt_of_ge (mul_self_nonneg (R 1)) hmul
    have y1 : a1 * X 1 + b1 * R 1 = 0 := congrArg (fun p : E => p 1) q1
    have y2 : a2 * X 1 + b2 * R 1 = 0 := congrArg (fun p : E => p 1) q2
    have ha12 : a1 = a2 := mul_right_cancel₀ hne (by
      rw [show b1 = 1 - a1 by linarith] at y1
      rw [show b2 = 1 - a2 by linarith] at y2
      linarith)
    have hb12 : b1 = b2 := by linarith
    have e1 : a1 * X 0 + b1 * R 0 = x1 := congrArg (fun p : E => p 0) q1
    have e2 : a2 * X 0 + b2 * R 0 = x2 := congrArg (fun p : E => p 0) q2
    rw [← e1, ← e2, ha12, hb12]
  have hPR : P 1 * R 1 < 0 :=
    hsgn.elim (fun h => mul_neg_of_pos_of_neg h.1 h.2.2) (fun h => mul_neg_of_neg_of_pos h.1 h.2.2)
  have hQR : Q 1 * R 1 < 0 :=
    hsgn.elim (fun h => mul_neg_of_pos_of_neg h.2.1 h.2.2) (fun h => mul_neg_of_neg_of_pos h.2.1 h.2.2)
  have hma : !₂[a0, 0, 0] ∈ segment ℝ Q R ∨ !₂[a0, 0, 0] ∈ segment ℝ P R := by
    have hm : !₂[a0, 0, 0] ∈ outline P Q R := heq ▸ (Set.ext_iff.mp hout a0).mpr (Set.mem_insert _ _)
    rcases hm with (h | h) | h
    · exact (hnoPQ a0 h).elim
    · exact Or.inl h
    · rw [segment_symm ℝ R P] at h; exact Or.inr h
  have hmb : !₂[b0, 0, 0] ∈ segment ℝ Q R ∨ !₂[b0, 0, 0] ∈ segment ℝ P R := by
    have hm : !₂[b0, 0, 0] ∈ outline P Q R := heq ▸ (Set.ext_iff.mp hout b0).mpr (Set.mem_insert_of_mem _ rfl)
    rcases hm with (h | h) | h
    · exact (hnoPQ b0 h).elim
    · exact Or.inl h
    · rw [segment_symm ℝ R P] at h; exact Or.inr h
  rcases hma with ha | ha <;> rcases hmb with hb | hb
  · exact (hab.ne (huniq Q a0 b0 hQR ha hb)).elim
  · exact ⟨P, Q, R, hPQR, heq, hPz, hQz, hRz, hPx, hQx, hRx, hsgn, hb, ha⟩
  · exact ⟨Q, P, R, (affIndep3_perm hPQR).2.1, heq.trans ((outline_perm P Q R).2.1).symm,
      hQz, hPz, hRz, hQx, hPx, hRx,
      hsgn.imp (fun ⟨k1, k2, k3⟩ => ⟨k2, k1, k3⟩) (fun ⟨k1, k2, k3⟩ => ⟨k2, k1, k3⟩), hb, ha⟩
  · exact (hab.ne (huniq P a0 b0 hPR ha hb)).elim

private theorem seg_xint_eq {U V : E} {x0 : ℝ} (h : !₂[x0, 0, 0] ∈ segment ℝ U V) :
    U 0 * V 1 - U 1 * V 0 = x0 * (V 1 - U 1) := by
  rcases h with ⟨a, b, _, _, hs, hq⟩
  have hx : a * U 0 + b * V 0 = x0 := congrArg (fun p : E => p 0) hq
  have hy : a * U 1 + b * V 1 = 0 := congrArg (fun p : E => p 1) hq
  have ha : a = 1 - b := eq_sub_of_add_eq hs
  rw [ha] at hx hy; rw [← hx]
  calc U 0 * V 1 - U 1 * V 0
      = ((1 - b) * U 0 + b * V 0) * (V 1 - U 1) -
          (V 0 - U 0) * ((1 - b) * U 1 + b * V 1) := by ring
    _ = ((1 - b) * U 0 + b * V 0) * (V 1 - U 1) := by rw [hy, mul_zero, sub_zero]

private theorem pos_cycle_both_pos {L : Fin 3 → Set E} (h : CoordGenPos L)
    {c1 d1 a2 b2 c2 d2 a0 b0 : ℝ} {B C : E}
    (h1z : a2 < c1 ∧ c1 < d1 ∧ d1 < b2)
    (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2 ∧ d2 < b0)
    (hi1z : AxisInterval (cycTriple L 0) c1 d1)
    (hi2z : AxisInterval (cycTriple L 1) a2 b2)
    (h2chx : {x : ℝ | !₂[x, 0, 0] ∈ convexHull ℝ (L 2)} = Set.Icc c2 d2)
    (hBz : B 2 = 0) (hCz : C 2 = 0) (hBCmul : B 1 * C 1 < 0)
    (hBa0 : !₂[a0, 0, 0] ∈ segment ℝ B C) (hboth : 0 < B 0 ∧ 0 < C 0)
    (hL1 : IsTriangleSet (Function.update L 0 (outline B C !₂[b0, 0, 0]))) :
    IsTrivial (cycTriple (Function.update L 0 (outline B C !₂[b0, 0, 0]))) := by
  set A1 : E := !₂[b0, 0, 0]
  set L1 := Function.update L 0 (outline B C A1)
  have h1x := h.1.2.2.1; have h2y := h.1.2.2.2
  have hb0p : 0 < b0 := h2x.1.trans (h2x.2.1.trans (h2x.2.2.1.trans h2x.2.2.2))
  have hL10pos : ∀ p ∈ L1 0, 0 < p 0 := by
    intro p hp; change p ∈ outline B C A1 at hp
    rcases (mem_convexHull3_iff B C A1 p).mp (outline_subset_convexHull B C A1 hp)
      with ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    change 0 < a * B 0 + b * C 0 + c * b0
    exact add3_pos ha hb hc hs hboth.1 hboth.2 hb0p
  have hcyc1 : IsTriangleSet (cycTriple L1) :=
    ⟨fun i => (affineEquiv_isTriangleSet cycEquiv hL1).1 (i + 1),
      fun i j hij => (affineEquiv_isTriangleSet cycEquiv hL1).2 (i + 1) (j + 1)
        ((Equiv.addRight (1 : Fin 3)).injective.ne hij)⟩
  have hc0z : ∀ p ∈ cycTriple L1 0, p 2 = 0 := by rintro _ ⟨p, hp, rfl⟩; exact h1x p hp
  have hc1x : ∀ p ∈ cycTriple L1 1, p 0 = 0 := by rintro _ ⟨p, hp, rfl⟩; exact h2y p hp
  have hc2y : ∀ p ∈ cycTriple L1 2, p 1 = 0 := by
    rintro _ ⟨p, hp, rfl⟩; change p ∈ outline B C A1 at hp
    refine coord_convexHull_zero (k := 2) ?_ p (outline_subset_convexHull B C A1 hp)
    intro q hq; rcases hq with rfl | rfl | rfl; exacts [hBz, hCz, rfl]
  have hd10 : Disjoint (convexHull ℝ (cycTriple L1 0)) (cycTriple L1 1) :=
    axisNest_disjoint hc0z hc1x ⟨c1, d1, a2, b2, h1z.1, h1z.2.1, h1z.2.2, hi1z, hi2z⟩
  have hd12 : Disjoint (convexHull ℝ (cycTriple L1 0)) (cycTriple L1 2) := by
    change Disjoint (convexHull ℝ (cycEquiv '' L 1)) (cycEquiv '' L1 0)
    rw [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective]
    exact Set.disjoint_left.mpr fun p hp1 hp0 =>
      (hL10pos p hp0).ne' (coord_convexHull_zero h1x p hp1)
  have hBCint := seg_xint_eq hBa0
  have hd20 : Disjoint (convexHull ℝ (cycTriple L1 1)) (cycTriple L1 2) := by
    change Disjoint (convexHull ℝ (cycEquiv '' L 2)) (cycEquiv '' L1 0)
    rw [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective]
    refine Set.disjoint_left.mpr fun p hp2 hp0 => ?_
    simp only [L1, Function.update_self] at hp0
    have hpz : p 2 = 0 := coord_convexHull_zero (k := 2)
      (fun q hq => by rcases hq with rfl | rfl | rfl; exacts [hBz, hCz, rfl])
      p (outline_subset_convexHull B C A1 hp0)
    have hp : p = !₂[p 0, 0, 0] := vec3_ext rfl (coord_convexHull_zero h2y p hp2) hpz
    have hm2 : c2 ≤ p 0 ∧ p 0 ≤ d2 := Set.mem_Icc.mp ((Set.ext_iff.mp h2chx (p 0)).mp (hp ▸ hp2))
    have hp0' : !₂[p 0, 0, 0] ∈ outline B C A1 := hp ▸ hp0
    rcases hp0' with (hs | hs) | hs
    · have hne : C 1 - B 1 ≠ 0 := fun k => by
        rw [sub_eq_zero.mp k] at hBCmul; exact not_lt_of_ge (mul_self_nonneg _) hBCmul
      have : p 0 = a0 := mul_right_cancel₀ hne ((seg_xint_eq hs).symm.trans hBCint)
      linarith
    · rcases hs with ⟨u, v, _, _, huv, hq⟩
      have hy : u * C 1 + v * 0 = 0 := congrArg (fun q : E => q 1) hq
      rw [mul_zero, add_zero] at hy
      have hu0 : u = 0 := (mul_eq_zero.mp hy).resolve_right (fun k => by simp [k] at hBCmul)
      have hx : u * C 0 + v * b0 = p 0 := congrArg (fun q : E => q 0) hq
      rw [hu0, zero_mul, zero_add, show v = 1 by linarith, one_mul] at hx
      linarith
    · rcases hs with ⟨u, v, _, _, huv, hq⟩
      have hy : u * 0 + v * B 1 = 0 := congrArg (fun q : E => q 1) hq
      rw [mul_zero, zero_add] at hy
      have hv0 : v = 0 := (mul_eq_zero.mp hy).resolve_right (fun k => by simp [k] at hBCmul)
      have hx : u * b0 + v * B 0 = p 0 := congrArg (fun q : E => q 0) hq
      rw [hv0, zero_mul, add_zero, show u = 1 by linarith, one_mul] at hx
      linarith
  rcases (show OffAxes0 (cycTriple L1 0) from h.2.2.1) with
    ⟨U1, V1, W1, hU1, h1eq, _, _, _, hU1x, _, _, hU1y, _, _, _⟩
  exact shrink0_and_finish hcyc1 hc1x hc2y hU1 h1eq hU1x hU1y hd10 hd12
    (Or.inl ⟨h.2.2.2, hd20⟩)

private theorem pos_cycle_d7_1 {S1 : Set E} (h1x : ∀ p ∈ S1, p 0 = 0)
    {B2 N : E} {xR η Z ε1 c0' B1y : ℝ}
    (hB2z : B2 2 = 0) (hB2x : B2 0 < 0) (hB2y_le : B2 1 ≤ B1y)
    (hNx : 0 < N 0) (hxR_pos : 0 < xR) (hZ : 0 < Z)
    (hZbd : (-B2 0) * Z / min (N 0) xR < ε1)
    (hB2_eq : c0' * (N 0 - B2 0) = N 0 * B2 1 - B2 0 * N 1)
    (hyA : c0' ≤ (xR * B2 1 + B2 0 * η) / (xR - B2 0) ∧
      (xR * B2 1 + B2 0 * η) / (xR - B2 0) ≤ B2 1)
    (hslab1 : ∀ p, p 0 = 0 → c0' ≤ p 1 → p 1 ≤ B1y → |p 2| < ε1 → p ∉ S1) :
    Disjoint (convexHull ℝ (outline B2 !₂[N 0, N 1, -Z] !₂[xR, -η, -Z])) S1 := by
  refine Set.disjoint_left.mpr fun p hp0 hp1 => ?_
  rw [convexHull_outline] at hp0
  rcases (mem_convexHull3_iff B2 !₂[N 0, N 1, -Z] !₂[xR, -η, -Z] p).mp hp0
    with ⟨u, v, w, _, hv, hw, hs, rfl⟩
  have hmNx : 0 < min (N 0) xR := lt_min hNx hxR_pos
  have hx0 : u * B2 0 + v * N 0 + w * xR = 0 := h1x _ hp1
  have hvw_le : v + w ≤ (-B2 0) / min (N 0) xR := (le_div_iff₀ hmNx).mpr (by
    have : (v + w) * min (N 0) xR ≤ v * N 0 + w * xR := by
      rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hw)
    nlinarith [show u ≤ 1 by linarith])
  have hz_lt : |(u • B2 + v • !₂[N 0, N 1, -Z] + w • !₂[xR, -η, -Z]) 2| < ε1 := by
    have hze : (u • B2 + v • !₂[N 0, N 1, -Z] + w • !₂[xR, -η, -Z]) 2 = -((v + w) * Z) := by
      simp [hB2z]; ring
    rw [hze, abs_neg, abs_of_nonneg (mul_nonneg (add_nonneg hv hw) hZ.le)]
    have : (v + w) * Z ≤ (-B2 0) * Z / min (N 0) xR := calc
      (v + w) * Z ≤ (-B2 0) / min (N 0) xR * Z := mul_le_mul_of_nonneg_right hvw_le hZ.le
      _ = (-B2 0) * Z / min (N 0) xR := by ring
    linarith
  have hB2neg : 0 < -B2 0 := neg_pos.mpr hB2x
  set α := v * (N 0 - B2 0) / (-B2 0)
  set β := w * (xR - B2 0) / (-B2 0)
  have hα : 0 ≤ α := div_nonneg (mul_nonneg hv (sub_pos.mpr (hB2x.trans hNx)).le) hB2neg.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hw (sub_pos.mpr (hB2x.trans hxR_pos)).le) hB2neg.le
  have hαβ : α + β = 1 := by
    simp only [α, β, ← add_div]; rw [div_eq_one_iff_eq hB2neg.ne']
    rw [sub3_1 hs] at hx0; linarith
  set yA := (xR * B2 1 + B2 0 * η) / (xR - B2 0)
  have hpy : (u • B2 + v • !₂[N 0, N 1, -Z] + w • !₂[xR, -η, -Z]) 1 = α * c0' + β * yA := by
    have h1 : α * c0' = v * (N 0 * B2 1 - B2 0 * N 1) / (-B2 0) := by
      rw [show α * c0' = v * (c0' * (N 0 - B2 0)) / (-B2 0) by simp only [α]; ring, hB2_eq]
    have h2 : β * yA = w * (xR * B2 1 + B2 0 * η) / (-B2 0) := by
      exact div_mul_cancel_mid w (-B2 0) _ (xR - B2 0) (sub_pos.mpr (hB2x.trans hxR_pos)).ne'
    rw [h1, h2, ← add_div, eq_div_iff hB2neg.ne',
      show (u • B2 + v • !₂[N 0, N 1, -Z] + w • !₂[xR, -η, -Z]) 1 = u * B2 1 + v * N 1 - w * η by
        simp; ring]
    calc (u * B2 1 + v * N 1 - w * η) * -B2 0
        = v * (N 0 * B2 1 - B2 0 * N 1) + w * (xR * B2 1 + B2 0 * η) -
            B2 1 * (u * B2 0 + v * N 0 + w * xR) := by ring
      _ = v * (N 0 * B2 1 - B2 0 * N 1) + w * (xR * B2 1 + B2 0 * η) := by
            rw [hx0, mul_zero, sub_zero]
  have hlo : c0' ≤ (u • B2 + v • !₂[N 0, N 1, -Z] + w • !₂[xR, -η, -Z]) 1 := by
    rw [hpy, show α = 1 - β by linarith]; nlinarith [hyA.1]
  have hhi : (u • B2 + v • !₂[N 0, N 1, -Z] + w • !₂[xR, -η, -Z]) 1 ≤ B1y := by
    rw [hpy, show α = 1 - β by linarith]; nlinarith [hyA.2]
  exact hslab1 _ (h1x _ hp1) hlo hhi hz_lt hp1

private theorem pos_cycle_ray_col {N X Y : E} {c0' a0 r : ℝ} (hNx : 0 < N 0) (hX0 : X 0 < 0)
    (hc : c0' * (N 0 - X 0) = N 0 * X 1 - X 0 * N 1)
    (ha : a0 * (X 1 - N 1) = N 0 * X 1 - X 0 * N 1)
    (hY : Y = (1 - r) • (!₂[0, c0', 0] : E) + r • X) :
    c0' * (N 0 - Y 0) = N 0 * Y 1 - Y 0 * N 1 ∧
      a0 * (Y 1 - N 1) = N 0 * Y 1 - Y 0 * N 1 := by
  have hd : N 0 - X 0 ≠ 0 := (sub_pos.mpr (hX0.trans hNx)).ne'
  have hc' : c0' * (N 0 - Y 0) = N 0 * Y 1 - Y 0 * N 1 := by
    rw [hY]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [congrArg (r * ·) hc]
  have ha0c : a0 * (c0' - N 1) = c0' * N 0 := mul_right_cancel₀ hd (by
    calc a0 * (c0' - N 1) * (N 0 - X 0)
        = a0 * (c0' * (N 0 - X 0) - N 1 * (N 0 - X 0)) := by ring
      _ = a0 * (N 0 * (X 1 - N 1)) := by rw [hc]; ring
      _ = N 0 * (a0 * (X 1 - N 1)) := by ring
      _ = c0' * N 0 * (N 0 - X 0) := by rw [ha, ← hc]; ring)
  refine ⟨hc', ?_⟩
  rw [← hc', hY]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc a0 * ((1 - r) * c0' + r * X 1 - N 1)
      = (1 - r) * (a0 * (c0' - N 1)) + r * (a0 * (X 1 - N 1)) := by ring
    _ = (1 - r) * (c0' * N 0) + r * (c0' * (N 0 - X 0)) := by rw [ha0c, ha, ← hc]
    _ = c0' * (N 0 - ((1 - r) * 0 + r * X 0)) := by ring

private theorem miss1_zplane {S1 : Set E} {a1 b1 : ℝ} (h1x : ∀ p ∈ S1, p 0 = 0)
    (h1out : {y : ℝ | !₂[0, y, 0] ∈ S1} = {a1, b1}) {X Y Z : E}
    (hX : X 2 = 0) (hY : Y 2 = 0) (hZ : Z 2 = 0)
    (hy : ∀ y : ℝ, !₂[0, y, 0] ∈ convexHull ℝ ({X, Y, Z} : Set E) → a1 < y ∧ y < b1) :
    ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ S1 := fun p hp hp1 => by
  have hz := coord_convexHull_zero (k := 2)
    (fun q hq => by rcases hq with rfl | rfl | rfl; exacts [hX, hY, hZ]) p hp
  have hpe : p = !₂[0, p 1, 0] := vec3_ext (h1x p hp1) rfl hz
  have hk := hy (p 1) (hpe ▸ hp)
  rcases (Set.ext_iff.mp h1out (p 1)).mp (hpe ▸ hp1) with e | e <;> (change p 1 = _ at e; linarith)

private theorem miss2_zplane {S2 : Set E} {c2 d2 : ℝ} (h2y : ∀ p ∈ S2, p 1 = 0)
    (hcd : c2 < d2) (h2out : {x : ℝ | !₂[x, 0, 0] ∈ S2} = {c2, d2}) {X Y Z : E}
    (hX : X 2 = 0) (hY : Y 2 = 0) (hZ : Z 2 = 0)
    (hx : ∀ x : ℝ, !₂[x, 0, 0] ∈ convexHull ℝ ({X, Y, Z} : Set E) → x < c2 ∨ d2 < x) :
    ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ S2 := fun p hp hp2 => by
  have hz := coord_convexHull_zero (k := 2)
    (fun q hq => by rcases hq with rfl | rfl | rfl; exacts [hX, hY, hZ]) p hp
  have hpe : p = !₂[p 0, 0, 0] := vec3_ext rfl (h2y p hp2) hz
  have hk := hx (p 0) (hpe ▸ hp)
  rcases (Set.ext_iff.mp h2out (p 0)).mp (hpe ▸ hp2) with e | e <;>
    (change p 0 = _ at e; rcases hk with k | k <;> linarith)

private theorem eq0_of_add_mul_neg {u v x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x < 0) (hy : y < 0) (h : u * x + v * y = 0) : u = 0 ∧ v = 0 := by
  have hu0 : u = 0 := le_antisymm (by_contra fun k =>
    (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (lt_of_not_ge k) hx)
      (mul_nonpos_of_nonneg_of_nonpos hv hy.le)).ne h) hu
  refine ⟨hu0, ?_⟩
  rw [hu0, zero_mul, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_right hy.ne

private theorem q4_miss_helper {L1 L2 : Set E} {R2 xR : ℝ}
    (h1x : ∀ p ∈ L1, p 0 = 0) (h2y : ∀ p ∈ L2, p 1 = 0)
    (h2coord : ∀ p ∈ convexHull ℝ L2, p 0 ≤ R2 ∧ -R2 ≤ p 2)
    (hxR_pos : 0 < xR) (hxR_gtR2 : R2 < xR)
    (X Y : E) (hx1 : 0 < X 0) (hx2 : 0 < Y 0) (hy1 : X 1 < 0) (hy2 : Y 1 < 0) :
    ∀ p ∈ convexHull ℝ ({X, Y, (!₂[xR, 0, 0] : E)} : Set E), p ∉ L1 ∧ p ∉ L2 := by
  intro p hp
  rcases (mem_convexHull3_iff X Y !₂[xR, 0, 0] p).mp hp with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
  refine ⟨fun hp1 => (add3_pos hu hv hw hs hx1 hx2 hxR_pos).ne' (by simpa using h1x _ hp1),
    fun hp2 => ?_⟩
  obtain ⟨hu0, hv0⟩ := eq0_of_add_mul_neg hu hv hy1 hy2 (by simpa using h2y _ hp2)
  have hw1 : w = 1 := by rwa [hu0, hv0, zero_add, zero_add] at hs
  have hx' : (u • X + v • Y + w • (!₂[xR, 0, 0] : E)) 0 = xR := by simp [hu0, hv0, hw1]
  exact (hxR_gtR2.trans_le (hx' ▸ (h2coord _ (subset_convexHull ℝ _ hp2)).1)).false

private theorem pos_cycle_L5_ray2 {L2 : Set E} {a2 b2 c2 d2 a0 : ℝ}
    (h1z_pos : 0 < a2) (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2)
    (hi2z : AxisInterval (cycEquiv '' L2) a2 b2)
    (h2chx : {x : ℝ | !₂[x, 0, 0] ∈ convexHull ℝ L2} = Set.Icc c2 d2) :
    ∀ z : ℝ, z ≤ 0 → !₂[a0, 0, z] ∉ L2 := fun z hz hp2 => by
  have hm : !₂[0, a2, 0] ∈ convexHull ℝ (cycEquiv '' L2) :=
    (Set.ext_iff.mp hi2z.2.1 a2).mpr ⟨le_rfl, hi2z.1.le⟩
  rw [← affineEquiv_convexHull] at hm
  rcases hm with ⟨q, hq, hqe⟩
  have hqa : !₂[0, 0, a2] ∈ convexHull ℝ (L2) := by
    have hqe' : q = !₂[0, 0, a2] := cycEquiv.injective (hqe.trans (vec3_ext rfl rfl rfl))
    rwa [← hqe']
  have hd : 0 < a2 - z := sub_pos.mpr (lt_of_le_of_lt hz h1z_pos)
  set t := a2 / (a2 - z)
  have ht0 : 0 < t := div_pos h1z_pos hd
  have ht1 : t ≤ 1 := (div_le_one hd).mpr (sub_eq_add_neg a2 z ▸ le_add_of_nonneg_right (neg_nonneg.mpr hz))
  have hmc := convex_convexHull ℝ (L2) hqa (subset_convexHull ℝ _ hp2)
    (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
  have hpt : (1 - t) • (!₂[0, 0, a2] : E) + t • !₂[a0, 0, z] = !₂[t * a0, 0, 0] :=
    vec3_ext (by simp) (by simp) (by
      change (1 - t) * a2 + t * z = 0
      exact mul_right_cancel₀ hd.ne' (by
        rw [zero_mul, add_mul, sub_mul, one_mul, sub_mul, mul_right_comm t a2,
          div_mul_cancel₀ a2 hd.ne', mul_right_comm t z, div_mul_cancel₀ a2 hd.ne']; ring))
  have hin := Set.mem_Icc.mp ((Set.ext_iff.mp h2chx (t * a0)).mp
    (by change !₂[t * a0, 0, 0] ∈ convexHull ℝ L2; rwa [← hpt]))
  nlinarith [h2x.1, h2x.2.1]

private theorem pos_cycle_from_L7 {L : Fin 3 → Set E} (h : CoordGenPos L)
    {c1 d1 a2 b2 c0' R2 xR η Mny Z ε1 : ℝ} {B1 B2 N : E}
    (hc0pos : 0 < c0') (hη : 0 < η) (hMny : 0 < Mny) (hZ : 0 < Z)
    (hMny_eq : Mny = max (-N 1) η) (hZ_eq : Z = (c0' + Mny) / c0' * (R2 + 1))
    (h1z : 0 < a2 ∧ a2 < c1 ∧ c1 < d1 ∧ d1 < b2)
    (hi1z : AxisInterval (cycTriple L 0) c1 d1) (hi2z : AxisInterval (cycTriple L 1) a2 b2)
    (h2coord : ∀ p ∈ convexHull ℝ (L 2), p 0 ≤ R2 ∧ -R2 ≤ p 2)
    (hNx : 0 < N 0) (hxR_pos : 0 < xR)
    (hB2z : B2 2 = 0) (hB2x : B2 0 < 0) (hB2y_lo : c0' < B2 1) (hB2y_hi : B2 1 ≤ B1 1)
    (hB2_eq : c0' * (N 0 - B2 0) = N 0 * B2 1 - B2 0 * N 1)
    (hB2_zbd : (-B2 0) * Z / min (N 0) xR < ε1)
    (hyA3 : c0' ≤ (xR * B2 1 + B2 0 * η) / (xR - B2 0) ∧
      (xR * B2 1 + B2 0 * η) / (xR - B2 0) ≤ B2 1)
    (hslab1 : ∀ p : E, p 0 = 0 → c0' ≤ p 1 → p 1 ≤ B1 1 → |p 2| < ε1 → p ∉ L 1)
    (hB2N'A3' : AffineIndependent ℝ ![B2, !₂[N 0, N 1, -Z], !₂[xR, -η, -Z]])
    (hL7 : IsTriangleSet (Function.update L 0
      (outline B2 (!₂[N 0, N 1, -Z] : E) (!₂[xR, -η, -Z] : E)))) :
    IsTrivial (Function.update L 0
      (outline B2 (!₂[N 0, N 1, -Z] : E) (!₂[xR, -η, -Z] : E))) := by
  have h1x := h.1.2.2.1; have h2y := h.1.2.2.2
  set N' : E := !₂[N 0, N 1, -Z]
  set A3' : E := !₂[xR, -η, -Z]
  set L7 := Function.update L 0 (outline B2 N' A3')
  have hd7_1 : Disjoint (convexHull ℝ (L7 0)) (L 1) := by
    simpa only [L7, Function.update_self] using pos_cycle_d7_1 h1x hB2z hB2x hB2y_hi
      hNx hxR_pos hZ hB2_zbd hB2_eq hyA3 hslab1
  have hd7_2 : Disjoint (convexHull ℝ (L7 0)) (L 2) := by
    refine Set.disjoint_left.mpr fun p hp0 hp2 => ?_
    simp only [L7, Function.update_self, convexHull_outline] at hp0
    rcases (mem_convexHull3_iff B2 N' A3' p).mp hp0 with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
    have hy0 : u * B2 1 = v * (-N 1) + w * η := by
      have := h2y _ hp2; simp [N', A3'] at this; linarith
    have hle : (1 - (v + w)) * c0' ≤ (v + w) * Mny :=
      calc (1 - (v + w)) * c0' = u * c0' := by rw [show 1 - (v + w) = u by linarith]
        _ ≤ u * B2 1 := mul_le_mul_of_nonneg_left hB2y_lo.le hu
        _ = v * (-N 1) + w * η := hy0
        _ ≤ v * Mny + w * Mny := add_le_add
            (mul_le_mul_of_nonneg_left (hMny_eq ▸ le_max_left (-N 1) η) hv)
            (mul_le_mul_of_nonneg_left (hMny_eq ▸ le_max_right (-N 1) η) hw)
        _ = (v + w) * Mny := (add_mul v w Mny).symm
    have hvw_ge : c0' / (c0' + Mny) ≤ v + w :=
      (div_le_iff₀ (add_pos hc0pos hMny)).mpr (by linarith)
    have hze : (u • B2 + v • N' + w • A3') 2 = -((v + w) * Z) := by
      change u * B2 2 + v * (-Z) + w * (-Z) = -((v + w) * Z); rw [hB2z]; ring
    have hprod : c0' / (c0' + Mny) * Z = R2 + 1 := by
      have hd0 : c0' + Mny ≠ 0 := (add_pos hc0pos hMny).ne'
      rw [hZ_eq]
      calc c0' / (c0' + Mny) * ((c0' + Mny) / c0' * (R2 + 1))
          = c0' / (c0' + Mny) * (c0' + Mny) / c0' * (R2 + 1) := by ring
        _ = R2 + 1 := by rw [div_mul_cancel₀ _ hd0, div_self hc0pos.ne', one_mul]
    linarith [mul_le_mul_of_nonneg_right hvw_ge hZ.le,
      (h2coord _ (subset_convexHull ℝ _ hp2)).2]
  have hd12 : Disjoint (convexHull ℝ (L7 1)) (L7 2) := by
    simp only [L7, Function.update_of_ne (fun k : (1 : Fin 3) = 0 => by cases k),
      Function.update_of_ne (fun k : (2 : Fin 3) = 0 => by cases k)]
    have hd' := axisNest_disjoint (cycTriple_coordPlanes h.1).2.1
      (cycTriple_coordPlanes h.1).2.2.1
      ⟨c1, d1, a2, b2, h1z.2.1, h1z.2.2.1, h1z.2.2.2, hi1z, hi2z⟩
    change Disjoint (convexHull ℝ (cycEquiv '' L 1)) (cycEquiv '' L 2) at hd'
    rwa [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective] at hd'
  exact shrink0_and_finish hL7 (by simpa [L7] using h1x) (by simpa [L7] using h2y)
    (affIndep3_perm hB2N'A3').2.2.2.1 (by simp [L7, (outline_perm B2 N' A3').2.2.2.1])
    hxR_pos.ne' (neg_ne_zero.mpr hη.ne')
    (by simpa [L7] using hd7_1) (by simpa [L7] using hd7_2)
    (Or.inl ⟨by simpa [L7, cycTriple] using h.2.2.1, hd12⟩)

private theorem pos_cycle_from_L6 {L : Fin 3 → Set E} (h : CoordGenPos L)
    {c1 d1 a2 b2 d2 a0 c0' R2 xR ε1 : ℝ} {B1 B2 N : E}
    (hc0pos : 0 < c0') {c2 : ℝ} (h1z : 0 < a2 ∧ a2 < c1 ∧ c1 < d1 ∧ d1 < b2) (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2)
    (hi1z : AxisInterval (cycTriple L 0) c1 d1) (hi2z : AxisInterval (cycTriple L 1) a2 b2)
    (h2coord : ∀ p ∈ convexHull ℝ (L 2), p 0 ≤ R2 ∧ -R2 ≤ p 2)
    (hNx : 0 < N 0) (hNy : N 1 < 0)
    (hxR_pos : 0 < xR) (hxR_R2 : max d2 R2 < xR / 2) (hxR_B2x : 2 * (-B2 0) < xR)
    (hB2z : B2 2 = 0) (hB2x : B2 0 < 0) (hB2y_lo : c0' < B2 1) (hB2y_hi : B2 1 ≤ B1 1)
    (hB2_eq : c0' * (N 0 - B2 0) = N 0 * B2 1 - B2 0 * N 1)
    (hB2a0_eq : a0 * (B2 1 - N 1) = N 0 * B2 1 - B2 0 * N 1)
    (hxR_slope2 : (-B2 0) * (c0' + c0' / 4) ≤ xR * (B2 1 - c0'))
    (hB2_zbd : (-B2 0) * ((c0' + max (-N 1) (c0' / 4)) / c0' * (R2 + 1)) / min (N 0) xR < ε1)
    (hR2 : 0 < R2)
    (hslab1 : ∀ p : E, p 0 = 0 → c0' ≤ p 1 → p 1 ≤ B1 1 → |p 2| < ε1 → p ∉ L 1)
    (hA2B2N' : AffineIndependent ℝ
      ![(!₂[xR, 0, 0] : E), B2, !₂[N 0, N 1, -((c0' + max (-N 1) (c0' / 4)) / c0' * (R2 + 1))]])
    (hL6 : IsTriangleSet (Function.update L 0 (outline (!₂[xR, 0, 0] : E) B2
      !₂[N 0, N 1, -((c0' + max (-N 1) (c0' / 4)) / c0' * (R2 + 1))]))) :
    IsTrivial (Function.update L 0 (outline (!₂[xR, 0, 0] : E) B2
      !₂[N 0, N 1, -((c0' + max (-N 1) (c0' / 4)) / c0' * (R2 + 1))])) := by
  have h1x := h.1.2.2.1; have h2y := h.1.2.2.2
  set A2 : E := !₂[xR, 0, 0]
  set η := c0' / 4
  have hη : 0 < η := div_pos hc0pos real_four_pos
  set Mny := max (-N 1) η
  have hMny : 0 < Mny := lt_of_lt_of_le hη (le_max_right _ _)
  set Z := (c0' + Mny) / c0' * (R2 + 1)
  have hZ : 0 < Z := mul_pos (div_pos (add_pos hc0pos hMny) hc0pos) (add_pos hR2 zero_lt_one)
  set mNx := min (N 0) xR
  have hmNx : 0 < mNx := lt_min hNx hxR_pos
  have hxR_gtR2 : R2 < xR := by linarith [le_max_right d2 R2]
  set N' : E := !₂[N 0, N 1, -Z]
  set L6 := Function.update L 0 (outline A2 B2 N')
  have hQ4A2 := q4_miss_helper h1x h2y h2coord hxR_pos hxR_gtR2
  have hz_bound : ∀ {w d : ℝ}, 0 ≤ w → d = N 0 ∨ d = xR → w ≤ (-B2 0) / d → w * Z < ε1 := by
    intro w d _ hd hle
    have hmd : mNx ≤ d := hd.elim (fun e => e ▸ min_le_left _ _) (fun e => e ▸ min_le_right _ _)
    exact lt_of_le_of_lt (by rw [← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_right hle hZ.le)
      (lt_of_le_of_lt
        (div_le_div_of_nonneg_left (mul_nonneg (neg_nonneg.mpr hB2x.le) hZ.le) hmNx hmd) hB2_zbd)
  set A3' : E := !₂[xR, -η, -Z]
  have hyint_B2 : ∀ {u v w : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 →
      u * B2 0 + (v + w) * xR = 0 →
      c0' ≤ u * B2 1 + w * (-η) ∧ u * B2 1 + w * (-η) ≤ B2 1 := by
    intro u v w hu hv hw hs hx
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left ?_ hxR_pos),
      (add_le_add (mul_le_of_le_one_left (hc0pos.trans hB2y_lo).le
        (hs ▸ add_assoc u v w ▸ le_add_of_nonneg_right (add_nonneg hv hw)))
        (mul_nonpos_of_nonneg_of_nonpos hw (neg_nonpos.mpr hη.le))).trans_eq (add_zero _)⟩
    have hw_le : w * xR ≤ u * (-B2 0) := by linarith [mul_nonneg hv hxR_pos.le]
    have hu_eq : u * (xR - B2 0) = xR := by
      have hsx := congrArg (· * xR) hs; simp only [add_mul, one_mul] at hsx; linarith
    have hid : u * (xR * (B2 1 - c0') - (-B2 0) * (c0' + η)) =
        u * xR * B2 1 - u * (-B2 0) * η - c0' * (u * (xR - B2 0)) := by ring
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hxR_slope2)]
  have hcoef2 : 0 < xR * (B2 1 - η) / 2 + B2 0 * η := by
    have : 4 * η < B2 1 := by dsimp only [η]; linarith
    nlinarith
  have hB2N'A3' : AffineIndependent ℝ ![B2, N', A3'] :=
    (affIndep3_iff_cross3_ne_zero B2 N' A3').mpr fun h0 => by
      have hz0 : (N 0 - B2 0) * (-η - B2 1) - (N 1 - B2 1) * (xR - B2 0) = 0 := by
        simpa [cross3, N', A3'] using congrArg (fun q : E => q 2) h0
      have hid : B2 1 * ((N 1 - B2 1) * (xR - B2 0) - (N 0 - B2 0) * (-η - B2 1)) =
          -(B2 1 - N 1) * (B2 1 * xR + η * B2 0 - a0 * (B2 1 + η)) := by
        calc B2 1 * ((N 1 - B2 1) * (xR - B2 0) - (N 0 - B2 0) * (-η - B2 1))
            = -(B2 1 - N 1) * (B2 1 * xR + η * B2 0) +
                (N 0 * B2 1 - B2 0 * N 1) * (B2 1 + η) := by ring
          _ = -(B2 1 - N 1) * (B2 1 * xR + η * B2 0 - a0 * (B2 1 + η)) := by
                rw [← hB2a0_eq]; ring
      have hxa : a0 < xR / 2 := by linarith [le_max_left d2 R2]
      have ht1 : 0 < (xR / 2 - a0) * (B2 1 + η) :=
        mul_pos (sub_pos.mpr hxa) (add_pos (hc0pos.trans hB2y_lo) hη)
      have ht2 : η * (-B2 0) < (B2 1 - η) * (xR / 2) :=
        mul_lt_mul'' (by linarith [show η = c0' / 4 from rfl] : η < B2 1 - η)
          (by linarith : -B2 0 < xR / 2) hη.le (neg_nonneg.mpr hB2x.le)
      have hgt : 0 < B2 1 * xR + η * B2 0 - a0 * (B2 1 + η) := by
        have : B2 1 * xR + η * B2 0 - a0 * (B2 1 + η) =
            (xR / 2 - a0) * (B2 1 + η) + ((B2 1 - η) * (xR / 2) - η * (-B2 0)) := by ring
        linarith
      have hneg := mul_pos (sub_pos.mpr (hNy.trans (hc0pos.trans hB2y_lo))) hgt
      have hzero : (N 1 - B2 1) * (xR - B2 0) - (N 0 - B2 0) * (-η - B2 1) = 0 := by linarith
      rw [hzero, mul_zero, neg_mul] at hid; linarith
  have hmv7 : CombIsotopic L6 (Function.update L 0 (outline B2 N' A3')) ∧
      IsTriangleSet (Function.update L 0 (outline B2 N' A3')) := by
    have h1e : L6 1 = L 1 := Function.update_of_ne (fun k : (1 : Fin 3) = 0 => by cases k) ..
    have h2e : L6 2 = L 2 := Function.update_of_ne (fun k : (2 : Fin 3) = 0 => by cases k) ..
    have hm := move0_step hL6 (affIndep3_perm hA2B2N').2.2.1
      ((Function.update_self 0 (outline A2 B2 N') L).trans (outline_perm A2 B2 N').2.2.1.symm)
      hB2N'A3'
      (fun p hp => by
        rw [h1e]; rcases hp with hp | hp
        · rcases (mem_convexHull3_iff B2 A2 A3' p).mp hp with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
          intro hp1
          have hx0 : u * B2 0 + (v + w) * xR = 0 := by
            have := h1x _ hp1; simp [A2, A3'] at this; linarith
          obtain ⟨hlo, hhi⟩ := hyint_B2 hu hv hw hs hx0
          have hye : (u • B2 + v • A2 + w • A3') 1 = u * B2 1 + w * (-η) := by change u * B2 1 + v * 0 + w * (-η) = _; rw [mul_zero, add_zero]
          have hze : |(u • B2 + v • A2 + w • A3') 2| = w * Z := by
            change |u * B2 2 + v * 0 + w * (-Z)| = w * Z
            rw [hB2z, mul_zero, mul_zero, add_zero, zero_add, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hw hZ.le)]
          exact hslab1 _ (h1x _ hp1) (hye.symm ▸ hlo) (hye.symm ▸ hhi.trans hB2y_hi)
            (hze.symm ▸ hz_bound hw (Or.inr rfl)
              ((le_div_iff₀ hxR_pos).mpr (by linarith [add_mul v w xR, mul_nonneg hv hxR_pos.le, mul_le_of_le_one_left (neg_pos.mpr hB2x).le (show u ≤ 1 by linarith)]))) hp1
        · rw [Set.pair_comm A2 A3', Set.insert_comm N' A3'] at hp
          exact (hQ4A2 A3' N' hxR_pos hNx (neg_lt_zero.mpr hη) hNy p hp).1)
      (fun p hp => by
        rw [h2e]; rcases hp with hp | hp
        · rcases (mem_convexHull3_iff B2 A2 A3' p).mp hp with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
          intro hp2
          have hw_eq : w * η = u * B2 1 := by
            have := h2y _ hp2; simp [A2, A3'] at this; linarith
          have hid : ((u • B2 + v • A2 + w • A3') 0 - xR / 2) * η =
              v * (xR * η / 2) + u * (xR * (B2 1 - η) / 2 + B2 0 * η) := by
            change (u * B2 0 + v * xR + w * xR - xR / 2) * η = _
            rw [show xR / 2 = (u + v + w) * (xR / 2) by rw [hs, one_mul]]
            calc (u * B2 0 + v * xR + w * xR - (u + v + w) * (xR / 2)) * η
                = v * (xR * η / 2) + (w * η) * (xR / 2) + u * (B2 0 * η - xR * η / 2) := by ring
              _ = v * (xR * η / 2) + u * (xR * (B2 1 - η) / 2 + B2 0 * η) := by
                    rw [hw_eq]; ring
          have hpos : 0 < ((u • B2 + v • A2 + w • A3') 0 - xR / 2) * η := by
            rw [hid]; have hxh : 0 < xR * η / 2 := half_pos (mul_pos hxR_pos hη)
            rcases eq_or_lt_of_le hu with rfl | hu'
            · have hw0 : w = 0 := (mul_eq_zero.mp (hw_eq.trans (zero_mul _))).resolve_right hη.ne'
              have hv1 : v = 1 := by rwa [zero_add, hw0, add_zero] at hs
              simpa [hv1] using hxh
            · exact add_pos_of_nonneg_of_pos (mul_nonneg hv hxh.le) (mul_pos hu' hcoef2)
          linarith [pos_of_mul_pos_left hpos hη.le,
            (h2coord _ (subset_convexHull ℝ _ hp2)).1, le_max_right d2 R2]
        · rw [Set.pair_comm A2 A3', Set.insert_comm N' A3'] at hp
          exact (hQ4A2 A3' N' hxR_pos hNx (neg_lt_zero.mpr hη) hNy p hp).2)
    dsimp only [L6] at hm; rwa [Function.update_idem] at hm
  have hyA3 : c0' ≤ (xR * B2 1 + B2 0 * η) / (xR - B2 0) ∧
      (xR * B2 1 + B2 0 * η) / (xR - B2 0) ≤ B2 1 := by
    have hd : 0 < xR - B2 0 := sub_pos.mpr (hB2x.trans hxR_pos)
    obtain ⟨k1, k2⟩ := hyint_B2 (div_nonneg hxR_pos.le hd.le) le_rfl
      (div_nonneg (neg_nonneg.mpr hB2x.le) hd.le)
      (by rw [add_zero, ← add_div, ← sub_eq_add_neg, div_self hd.ne'])
      (by rw [zero_add, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
            show xR * B2 0 + -B2 0 * xR = 0 by ring, zero_div])
    have he : xR / (xR - B2 0) * B2 1 + -B2 0 / (xR - B2 0) * -η =
        (xR * B2 1 + B2 0 * η) / (xR - B2 0) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, neg_mul_neg]
    exact ⟨he ▸ k1, he ▸ k2⟩
  exact (isTrivial_uCombIsotopic_iff (L := L6)
      (M := Function.update L 0 (outline B2 N' A3')) ⟨Equiv.refl _, hmv7.1⟩).mpr
    (pos_cycle_from_L7 h hc0pos hη hMny hZ rfl rfl h1z hi1z hi2z h2coord hNx hxR_pos
      hB2z hB2x hB2y_lo hB2y_hi hB2_eq hB2_zbd hyA3 hslab1 hB2N'A3' hmv7.2)

private theorem pos_cycle_from_L5 {L : Fin 3 → Set E} (h : CoordGenPos L)
    {c1 d1 a2 b2 c2 d2 a0 c0' R2 xR ε1 : ℝ} {B1 B2 N : E}
    (hc0pos : 0 < c0') (h1z : 0 < a2 ∧ a2 < c1 ∧ c1 < d1 ∧ d1 < b2)
    (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2)
    (hi1z : AxisInterval (cycTriple L 0) c1 d1) (hi2z : AxisInterval (cycTriple L 1) a2 b2)
    (h2chx : {x : ℝ | !₂[x, 0, 0] ∈ convexHull ℝ (L 2)} = Set.Icc c2 d2)
    (h2coord : ∀ p ∈ convexHull ℝ (L 2), p 0 ≤ R2 ∧ -R2 ≤ p 2)
    (hNz : N 2 = 0) (hNx : 0 < N 0) (hNy : N 1 < 0)
    (hxR_pos : 0 < xR) (hxR_R2 : max d2 R2 < xR / 2) (hxR_B2x : 2 * (-B2 0) < xR)
    (hB2z : B2 2 = 0) (hB2x : B2 0 < 0) (hB2y_lo : c0' < B2 1) (hB2y_hi : B2 1 ≤ B1 1)
    (hB2_eq : c0' * (N 0 - B2 0) = N 0 * B2 1 - B2 0 * N 1)
    (hB2a0_eq : a0 * (B2 1 - N 1) = N 0 * B2 1 - B2 0 * N 1)
    (hxR_slope2 : (-B2 0) * (c0' + c0' / 4) ≤ xR * (B2 1 - c0'))
    (hB2_zbd : (-B2 0) * ((c0' + max (-N 1) (c0' / 4)) / c0' * (R2 + 1)) / min (N 0) xR < ε1)
    (hR2 : 0 < R2)
    (hslab1 : ∀ p : E, p 0 = 0 → c0' ≤ p 1 → p 1 ≤ B1 1 → |p 2| < ε1 → p ∉ L 1)
    (hNA2B2 : AffineIndependent ℝ ![N, !₂[xR, 0, 0], B2])
    (hL5 : IsTriangleSet (Function.update L 0 (outline N !₂[xR, 0, 0] B2))) :
    IsTrivial (Function.update L 0 (outline N !₂[xR, 0, 0] B2)) := by
  have h1x := h.1.2.2.1; have h2y := h.1.2.2.2
  set A2 : E := !₂[xR, 0, 0]
  set η := c0' / 4
  have hη : 0 < η := div_pos hc0pos real_four_pos
  set Mny := max (-N 1) η
  have hMny : 0 < Mny := lt_of_lt_of_le hη (le_max_right _ _)
  set Z := (c0' + Mny) / c0' * (R2 + 1)
  have hZ : 0 < Z := mul_pos (div_pos (add_pos hc0pos hMny) hc0pos) (add_pos hR2 zero_lt_one)
  set mNx := min (N 0) xR
  have hmNx : 0 < mNx := lt_min hNx hxR_pos
  have hxR_gtR2 : R2 < xR := by linarith [le_max_right d2 R2]
  set L5 := Function.update L 0 (outline N A2 B2)
  have hray2 : ∀ z : ℝ, z ≤ 0 → !₂[a0, 0, z] ∉ L 2 :=
    pos_cycle_L5_ray2 h1z.1 h2x hi2z h2chx
  have hQ4A2 := q4_miss_helper h1x h2y h2coord hxR_pos hxR_gtR2
  have hz_bound : ∀ {w d : ℝ}, 0 ≤ w → d = N 0 ∨ d = xR → w ≤ (-B2 0) / d → w * Z < ε1 := by
    intro w d _ hd hle
    have hmd : mNx ≤ d := hd.elim (fun e => e ▸ min_le_left _ _) (fun e => e ▸ min_le_right _ _)
    have h1 : w * Z ≤ (-B2 0) * Z / d := by
      rw [← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_right hle hZ.le
    exact lt_of_le_of_lt h1 (lt_of_le_of_lt
      (div_le_div_of_nonneg_left (mul_nonneg (neg_nonneg.mpr hB2x.le) hZ.le) hmNx hmd) hB2_zbd)
  set N' : E := !₂[N 0, N 1, -Z]
  have hA2B2N' : AffineIndependent ℝ ![A2, B2, N'] :=
    (affIndep3_iff_cross3_ne_zero A2 B2 N').mpr fun h0 => by
      have : B2 1 * (-Z) = 0 := by
        have h1 := congrArg (fun q : E => q 0) h0
        change (B2 1 - 0) * (-Z - 0) - (B2 2 - 0) * (N 1 - 0) = 0 at h1
        rw [hB2z] at h1; linarith
      exact mul_ne_zero (lt_trans hc0pos hB2y_lo).ne' (neg_ne_zero.mpr hZ.ne') this
  have hmv6 : CombIsotopic L5 (Function.update L 0 (outline A2 B2 N')) ∧
      IsTriangleSet (Function.update L 0 (outline A2 B2 N')) := by
    have h1e : L5 1 = L 1 := Function.update_of_ne (fun k : (1 : Fin 3) = 0 => by cases k) ..
    have h2e : L5 2 = L 2 := Function.update_of_ne (fun k : (2 : Fin 3) = 0 => by cases k) ..
    have hm := move0_step hL5 (affIndep3_perm hNA2B2).2.2.1
      ((Function.update_self 0 (outline N A2 B2) L).trans (outline_perm N A2 B2).2.2.1.symm)
      hA2B2N'
      (fun p hp => by
        rw [h1e]; rcases hp with hp | hp
        · rw [Set.pair_comm N N', Set.insert_comm A2 N', Set.pair_comm A2 N] at hp
          exact (hQ4A2 N' N hNx hNx hNy hNy p hp).1
        · rcases (mem_convexHull3_iff B2 N N' p).mp hp with ⟨u, v, w, _, hv, hw, hs, rfl⟩
          intro hp1
          have hx0 : u * B2 0 + (1 - u) * N 0 = 0 := by
            have : u * B2 0 + v * N 0 + w * N 0 = 0 := by simpa [N'] using h1x _ hp1
            rwa [add_assoc, ← add_mul, show v + w = 1 - u by linarith] at this
          have hy_eq : (u • B2 + v • N + w • N') 1 = c0' := by
            change u * B2 1 + v * N 1 + w * N 1 = c0'
            refine mul_right_cancel₀ (sub_pos.mpr (hB2x.trans hNx)).ne' ?_
            rw [hB2_eq]
            calc (u * B2 1 + v * N 1 + w * N 1) * (N 0 - B2 0)
                = (u * B2 1 + (1 - u) * N 1) * (N 0 - B2 0) := by rw [add_assoc, ← add_mul, show v + w = 1 - u by linarith]
              _ = N 0 * B2 1 - B2 0 * N 1 + (N 1 - B2 1) * (u * B2 0 + (1 - u) * N 0) := by ring
              _ = N 0 * B2 1 - B2 0 * N 1 := by rw [hx0, mul_zero, add_zero]
          have hze : |(u • B2 + v • N + w • N') 2| = w * Z := by
            change |u * B2 2 + v * N 2 + w * (-Z)| = w * Z
            simp [hB2z, hNz, abs_of_nonneg (mul_nonneg hw hZ.le)]
          exact hslab1 _ (h1x _ hp1) hy_eq.symm.le (hy_eq.trans_le (hB2y_lo.le.trans hB2y_hi))
            (hze.symm ▸ hz_bound hw (Or.inl rfl) ((le_div_iff₀ hNx).mpr (by
              have hvwN : v * N 0 + w * N 0 = u * (-B2 0) := by
                rw [← add_mul, show v + w = 1 - u by linarith]; linarith [hx0]
              linarith [mul_nonneg hv hNx.le,
                mul_le_of_le_one_left (neg_pos.mpr hB2x).le (show u ≤ 1 by linarith)]))) hp1)
      (fun p hp => by
        rw [h2e]; rcases hp with hp | hp
        · rw [Set.pair_comm N N', Set.insert_comm A2 N', Set.pair_comm A2 N] at hp
          exact (hQ4A2 N' N hNx hNx hNy hNy p hp).2
        · rcases (mem_convexHull3_iff B2 N N' p).mp hp with ⟨u, v, w, _, _, hw, hs, rfl⟩
          intro hp2
          have hy0 : u * B2 1 + (1 - u) * N 1 = 0 := by
            have : u * B2 1 + v * N 1 + w * N 1 = 0 := by simpa [N'] using h2y _ hp2
            rwa [add_assoc, ← add_mul, show v + w = 1 - u by linarith] at this
          have hx_eq : (u • B2 + v • N + w • N') 0 = a0 := by
            change u * B2 0 + v * N 0 + w * N 0 = a0
            refine mul_right_cancel₀ (sub_pos.mpr (hNy.trans (hc0pos.trans hB2y_lo))).ne' ?_
            rw [hB2a0_eq]
            calc (u * B2 0 + v * N 0 + w * N 0) * (B2 1 - N 1)
                = (u * B2 0 + (1 - u) * N 0) * (B2 1 - N 1) := by rw [add_assoc, ← add_mul, show v + w = 1 - u by linarith]
              _ = N 0 * B2 1 - B2 0 * N 1 + (B2 0 - N 0) * (u * B2 1 + (1 - u) * N 1) := by ring
              _ = N 0 * B2 1 - B2 0 * N 1 := by rw [hy0, mul_zero, add_zero]
          have hpeq : u • B2 + v • N + w • N' = !₂[a0, 0, -(w * Z)] :=
            vec3_ext hx_eq (h2y _ hp2) (by simp [hB2z, hNz, N'])
          exact hray2 (-(w * Z)) (neg_nonpos.mpr (mul_nonneg hw hZ.le)) (hpeq ▸ hp2))
    dsimp only [L5] at hm; rwa [Function.update_idem] at hm
  exact (isTrivial_uCombIsotopic_iff ⟨Equiv.refl _, hmv6.1⟩).mpr
    (pos_cycle_from_L6 (B1 := B1) h hc0pos h1z h2x hi1z hi2z h2coord hNx hNy
    hxR_pos hxR_R2 hxR_B2x hB2z hB2x hB2y_lo hB2y_hi hB2_eq hB2a0_eq hxR_slope2 hB2_zbd hR2
    hslab1 hA2B2N' hmv6.2)

private theorem pos_cycle_L3_slab {L1 : Set E} {a1 b1 c0' B1y : ℝ}
    (hi1y : AxisInterval L1 a1 b1) (hc0a : a1 < c0') (hB1y_lo : c0' < B1y) (hB1y_hi : B1y < b1)
    (hL1comp : IsCompact L1) :
    ∃ ε1 > (0 : ℝ), ∀ p : E, p 0 = 0 → c0' ≤ p 1 → p 1 ≤ B1y → |p 2| < ε1 → p ∉ L1 := by
  set P0 : E := !₂[0, c0', 0]
  have hKdisj : Disjoint (segment ℝ P0 !₂[0, B1y, 0]) L1 :=
    Set.disjoint_left.mpr fun p ⟨u, v, hu, hv, hs, hq⟩ hp1 => by
      have hy : p 1 = u * c0' + v * B1y := by simpa [P0] using (congrArg (fun q : E => q 1) hq).symm
      have hp : p = !₂[0, p 1, 0] := by rw [← hq]; refine vec3_ext ?_ ?_ ?_ <;> simp [P0]
      rcases (Set.ext_iff.mp hi1y.2.2 (p 1)).mp (hp ▸ hp1) with e | e <;> change p 1 = _ at e
      · linarith [mul_le_mul_of_nonneg_left hB1y_lo.le hv, show (u + v) * c0' = c0' by rw [hs, one_mul]]
      · linarith [mul_le_mul_of_nonneg_left hB1y_lo.le hu, show (u + v) * B1y = B1y by rw [hs, one_mul]]
  rcases exists_pos_sep (isCompact_seg P0 !₂[0, B1y, 0]) hL1comp
    ⟨P0, left_mem_segment ℝ _ _⟩ hKdisj with ⟨ε1, hε1, hsep1⟩
  refine ⟨ε1, hε1, fun p hp0 hlo hhi hz hp1 => ?_⟩
  have hd : 0 < B1y - c0' := sub_pos.mpr hB1y_lo
  set q : E := !₂[0, p 1, 0]
  have hq : q ∈ segment ℝ P0 !₂[0, B1y, 0] :=
    ⟨(B1y - p 1) / (B1y - c0'), (p 1 - c0') / (B1y - c0'),
      div_nonneg (sub_nonneg.mpr hhi) hd.le, div_nonneg (sub_nonneg.mpr hlo) hd.le,
      by rw [← add_div, show B1y - p 1 + (p 1 - c0') = B1y - c0' by ring, div_self hd.ne'],
      vec3_ext (by simp [P0, q]) (by
        change (B1y - p 1) / (B1y - c0') * c0' + (p 1 - c0') / (B1y - c0') * B1y = p 1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring)
        (by simp [P0, q])⟩
  have hnm : ‖q - p‖ = |p 2| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, ← real_inner_self_eq_norm_sq,
      inner_eq_sum3]; simp [q, hp0]; ring
  linarith [hsep1 q hq p hp1]

private theorem pos_cycle_L3_miss {L1 L2 : Set E} {a1 b1 c2 d2 a0 c0' R2 xR s : ℝ} {B1 B2 N : E}
    (h1x : ∀ p ∈ L1, p 0 = 0) (h2y : ∀ p ∈ L2, p 1 = 0)
    (h1out : {y : ℝ | !₂[0, y, 0] ∈ L1} = {a1, b1})
    (h2out : {x : ℝ | !₂[x, 0, 0] ∈ L2} = {c2, d2})
    (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2)
    (hc0pos : 0 < c0') (hc0a : a1 < c0')
    (hNz : N 2 = 0) (hNx : 0 < N 0) (hNy : N 1 < 0)
    (hB1z : B1 2 = 0) (hB1x : B1 0 < 0) (hB1y_lo : c0' < B1 1) (hB1y_hi : B1 1 < b1)
    (hB1_eq : c0' * (N 0 - B1 0) = N 0 * B1 1 - B1 0 * N 1)
    (hB1a0_eq : a0 * (B1 1 - N 1) = N 0 * B1 1 - B1 0 * N 1)
    (hxR_pos : 0 < xR) (hxR_R2 : max d2 R2 < xR / 2)
    (hxR_slope : (-B1 0) * (c0' + c0' / 4) < xR * (B1 1 - c0'))
    (hs0 : 0 < s) (hB2z : B2 2 = 0) (hB2x_eq : B2 0 = s * B1 0)
    (hB2y_eq : B2 1 - c0' = s * (B1 1 - c0')) (hB2y_lo : c0' < B2 1) (hB2y_hi : B2 1 ≤ B1 1)
    (hB2_seg1 : B2 ∈ segment ℝ B1 N) :
    (∀ p ∈ convexHull ℝ ({N, B1, B2} : Set E) ∪
      convexHull ℝ ({(!₂[xR, 0, 0] : E), B1, B2} : Set E), p ∉ L1) ∧
    (∀ p ∈ convexHull ℝ ({N, B1, B2} : Set E) ∪
      convexHull ℝ ({(!₂[xR, 0, 0] : E), B1, B2} : Set E), p ∉ L2) := by
  set A2 : E := !₂[xR, 0, 0]
  refine ⟨?_, ?_⟩
  · rintro p (hp | hp)
    · refine miss1_zplane h1x h1out hNz hB1z hB2z (fun y hy => ?_) p hp
      have hs' : !₂[0, y, 0] ∈ segment ℝ B1 N := convexHull_min
        (fun q hq => by
          rcases hq with e | e | e <;> rw [e]
          exacts [right_mem_segment ℝ B1 N, left_mem_segment ℝ B1 N, hB2_seg1])
        (convex_segment B1 N) hy
      rcases hs' with ⟨u, v, _, _, hsu, hq⟩
      have hx : u * B1 0 + (1 - u) * N 0 = 0 := by
        simpa [eq_sub_of_add_eq' hsu] using congrArg (fun q : E => q 0) hq
      have hy' : u * B1 1 + (1 - u) * N 1 = y := by
        simpa [eq_sub_of_add_eq' hsu] using congrArg (fun q : E => q 1) hq
      have : y = c0' := mul_right_cancel₀ (sub_pos.mpr (hB1x.trans hNx)).ne' (by
        calc y * (N 0 - B1 0)
            = (u * B1 1 + (1 - u) * N 1) * (N 0 - B1 0) := by rw [hy']
          _ = N 0 * B1 1 - B1 0 * N 1 + (N 1 - B1 1) * (u * B1 0 + (1 - u) * N 0) := by ring
          _ = c0' * (N 0 - B1 0) := by rw [hx, mul_zero, add_zero, hB1_eq])
      exact ⟨by linarith, by linarith⟩
    · refine miss1_zplane h1x h1out rfl hB1z hB2z (fun y hy => ?_) p hp
      rcases (mem_convexHull3_iff A2 B1 B2 !₂[0, y, 0]).mp hy
        with ⟨u, v, w, hu, hv, hw, hsu, hq⟩
      have hux : u * xR = -(v + w * s) * B1 0 := by
        have := congrArg (fun q : E => q 0) hq; simp [A2, hB2x_eq] at this; linarith
      have hy' : v * B1 1 + w * B2 1 = y := by
        simpa [A2] using (congrArg (fun q : E => q 1) hq).symm
      have hhi : y < b1 := by
        calc y = v * B1 1 + w * B2 1 := hy'.symm
          _ ≤ (u + v + w) * B1 1 := by nlinarith
          _ = B1 1 := by rw [hsu, one_mul]
          _ < b1 := hB1y_hi
      have hid : (y - c0') * xR = (v + w * s) * (xR * (B1 1 - c0') + B1 0 * c0') := by
        rw [show y - c0' = v * B1 1 + w * B2 1 - (u + v + w) * c0' by rw [hy', hsu, one_mul]]
        calc (v * B1 1 + w * B2 1 - (u + v + w) * c0') * xR
            = v * (B1 1 - c0') * xR + w * (B2 1 - c0') * xR - u * xR * c0' := by ring
          _ = (v + w * s) * (xR * (B1 1 - c0') + B1 0 * c0') := by rw [hB2y_eq, hux]; ring
      have hcoef : 0 ≤ xR * (B1 1 - c0') + B1 0 * c0' := by
        have hpos : 0 < (-B1 0) * (c0' / 4) :=
          mul_pos (neg_pos.mpr hB1x) (div_pos hc0pos real_four_pos)
        linarith [show (-B1 0) * (c0' + c0' / 4) = -(B1 0 * c0') + (-B1 0) * (c0' / 4) by ring]
      have hlo : 0 ≤ y - c0' := nonneg_of_mul_nonneg_left
        (hid ▸ mul_nonneg (add_nonneg hv (mul_nonneg hw hs0.le)) hcoef) hxR_pos
      exact ⟨by linarith, hhi⟩
  · rintro p (hp | hp)
    · refine miss2_zplane h2y h2x.2.2 h2out hNz hB1z hB2z (fun x hx => Or.inl ?_) p hp
      have hs' : !₂[x, 0, 0] ∈ segment ℝ B1 N := convexHull_min
        (fun q hq => by
          rcases hq with e | e | e <;> rw [e]
          exacts [right_mem_segment ℝ B1 N, left_mem_segment ℝ B1 N, hB2_seg1])
        (convex_segment B1 N) hx
      have : x = a0 := mul_right_cancel₀ (sub_neg.mpr (hNy.trans (hc0pos.trans hB1y_lo))).ne
        (by linarith [seg_xint_eq hs', hB1a0_eq])
      linarith [h2x.2.1]
    · refine miss2_zplane h2y h2x.2.2 h2out rfl hB1z hB2z (fun x hx => Or.inr ?_) p hp
      rcases (mem_convexHull3_iff A2 B1 B2 !₂[x, 0, 0]).mp hx with ⟨u, v, w, _, hv, hw, hsu, hq⟩
      have hy : v * B1 1 + w * B2 1 = 0 := by
        simpa [A2] using (congrArg (fun q : E => q 1) hq).symm
      obtain ⟨hv0, hw0⟩ := eq0_of_add_mul_neg hv hw
        (neg_neg_of_pos (hc0pos.trans hB1y_lo)) (neg_neg_of_pos (hc0pos.trans hB2y_lo))
        (by rw [mul_neg, mul_neg, ← neg_add, hy, neg_zero])
      have hx' : x = xR := by
        simpa [A2, hv0, hw0, show u = 1 by linarith] using congrArg (fun q : E => q 0) hq
      linarith [le_max_left d2 R2]

private theorem pos_cycle_from_L3 {L : Fin 3 → Set E} (h : CoordGenPos L)
    {a1 b1 c1 d1 a2 b2 c2 d2 a0 c0' R2 xR : ℝ} {B1 N : E}
    (ha1 : 0 < a1) (h1z : 0 < a2 ∧ a2 < c1 ∧ c1 < d1 ∧ d1 < b2)
    (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2)
    (hi1y : AxisInterval (L 1) a1 b1)
    (hi1z : AxisInterval (cycTriple L 0) c1 d1) (hi2z : AxisInterval (cycTriple L 1) a2 b2)
    (h2chx : {x : ℝ | !₂[x, 0, 0] ∈ convexHull ℝ (L 2)} = Set.Icc c2 d2)
    (h2outx : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2})
    (hNz : N 2 = 0) (hNx : 0 < N 0) (hNy : N 1 < 0) (hc0a : a1 < c0')
    (hB1z : B1 2 = 0) (hB1x : B1 0 < 0) (hB1y_lo : c0' < B1 1) (hB1y_hi : B1 1 < b1)
    (hB1_eq : c0' * (N 0 - B1 0) = N 0 * B1 1 - B1 0 * N 1)
    (hB1a0_eq : a0 * (B1 1 - N 1) = N 0 * B1 1 - B1 0 * N 1)
    (hR2 : 0 < R2) (h2coord : ∀ p ∈ convexHull ℝ (L 2), p 0 ≤ R2 ∧ -R2 ≤ p 2)
    (hxR_R2 : max d2 R2 < xR / 2) (hxR_B1x : 2 * (-B1 0) < xR)
    (hxR_slope : (-B1 0) * (c0' + c0' / 4) < xR * (B1 1 - c0')) (hxR_pos : 0 < xR)
    (hB1NA2 : AffineIndependent ℝ ![B1, N, !₂[xR, 0, 0]])
    (hL3 : IsTriangleSet (Function.update L 0 (outline B1 N !₂[xR, 0, 0]))) :
    IsTrivial (Function.update L 0 (outline B1 N !₂[xR, 0, 0])) := by
  set P0 : E := !₂[0, c0', 0]
  set A2 : E := !₂[xR, 0, 0]
  have hc0pos : 0 < c0' := ha1.trans hc0a
  set Z := (c0' + max (-N 1) (c0' / 4)) / c0' * (R2 + 1)
  have hZ : 0 < Z := mul_pos (div_pos (add_pos hc0pos (lt_of_lt_of_le (div_pos hc0pos real_four_pos) (le_max_right _ _))) hc0pos) (add_pos hR2 zero_lt_one)
  rcases pos_cycle_L3_slab hi1y hc0a hB1y_lo hB1y_hi (isCompact_of_isTriangle (h.1.1.1 1))
    with ⟨ε1, hε1, hslab1⟩
  set mNx := min (N 0) xR
  have hmNx : 0 < mNx := lt_min hNx hxR_pos
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = min (1 / 2 : ℝ) (ε1 * mNx / (2 * (-B1 0) * Z)) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs_def ▸ lt_min half_pos_one (div_pos (mul_pos hε1 hmNx) (mul_pos (mul_pos zero_lt_two (neg_pos.mpr hB1x)) hZ))
  have hs1 : s < 1 := hs_def ▸ (min_le_left _ _).trans_lt half_lt_one'
  obtain ⟨B2, hB2⟩ : ∃ B2 : E, B2 = (1 - s) • P0 + s • B1 := ⟨_, rfl⟩
  have hB2z : B2 2 = 0 := by
    rw [hB2]; change (1 - s) * 0 + s * B1 2 = 0; rw [hB1z, mul_zero, mul_zero, add_zero]
  have hB2x_eq : B2 0 = s * B1 0 := by
    rw [hB2]; change (1 - s) * 0 + s * B1 0 = s * B1 0; rw [mul_zero, zero_add]
  have hB2y_eq : B2 1 - c0' = s * (B1 1 - c0') := by
    rw [hB2]; change (1 - s) * c0' + s * B1 1 - c0' = _; ring
  have hB2x : B2 0 < 0 := hB2x_eq ▸ mul_neg_of_pos_of_neg hs0 hB1x
  have hB2y_lo : c0' < B2 1 := sub_pos.mp (hB2y_eq ▸ mul_pos hs0 (sub_pos.mpr hB1y_lo))
  have hB2y_hi : B2 1 ≤ B1 1 := by
    linarith [hB2y_eq, mul_le_of_le_one_left (sub_pos.mpr hB1y_lo).le hs1.le]
  have hB2_zbd : (-B2 0) * Z / mNx < ε1 := by
    rw [div_lt_iff₀ hmNx, hB2x_eq]
    have hpos : 0 < (-B1 0) * Z := mul_pos (neg_pos.mpr hB1x) hZ
    have h3 := mul_le_mul_of_nonneg_right (hs_def ▸ min_le_right (1 / 2) _ : s ≤ _) hpos.le
    have h4 : ε1 * mNx / (2 * (-B1 0) * Z) * ((-B1 0) * Z) = ε1 * mNx / 2 := by
      rw [show 2 * (-B1 0) * Z = 2 * ((-B1 0) * Z) by ring, ← div_div,
        div_mul_cancel₀ _ hpos.ne']
    rw [show -(s * B1 0) * Z = s * ((-B1 0) * Z) by ring]
    linarith [mul_pos hε1 hmNx]
  obtain ⟨hB2_eq, hB2a0_eq⟩ := pos_cycle_ray_col hNx hB1x hB1_eq hB1a0_eq hB2
  have hd1 : 0 < N 0 - B1 0 := sub_pos.mpr (hB1x.trans hNx)
  have hP0_seg1 : P0 ∈ segment ℝ B1 N :=
    ⟨N 0 / (N 0 - B1 0), -B1 0 / (N 0 - B1 0), div_nonneg hNx.le hd1.le,
      div_nonneg (neg_nonneg.mpr hB1x.le) hd1.le,
      by rw [← add_div, ← sub_eq_add_neg, div_self hd1.ne'],
      vec3_ext (by change N 0 / _ * B1 0 + -B1 0 / _ * N 0 = 0
                   rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
                     show N 0 * B1 0 + -B1 0 * N 0 = 0 by ring, zero_div])
        (by change N 0 / _ * B1 1 + -B1 0 / _ * N 1 = c0'
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd1.ne']
            linarith [hB1_eq])
        (by simp [P0, hB1z, hNz])⟩
  have hB2_seg1 : B2 ∈ segment ℝ B1 N :=
    (convex_segment B1 N).segment_subset hP0_seg1 (left_mem_segment ℝ B1 N)
      ⟨1 - s, s, sub_nonneg.mpr hs1.le, hs0.le, sub_add_cancel 1 s, hB2.symm⟩
  have hNA2B2 : AffineIndependent ℝ ![N, A2, B2] := (affIndep3_perm (zplane_affIndep (by
    have : (N 0 - B2 0) * (A2 1 - B2 1) - (N 1 - B2 1) * (A2 0 - B2 0) =
        (xR - a0) * (B2 1 - N 1) := by
      simp only [A2, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hB2a0_eq]
    rw [this]; exact mul_ne_zero (by linarith [le_max_left d2 R2]) (by linarith)))).2.2.1
  have hmv5 : CombIsotopic (Function.update L 0 (outline B1 N A2))
      (Function.update L 0 (outline N A2 B2)) ∧
      IsTriangleSet (Function.update L 0 (outline N A2 B2)) := by
    have h1eq : Function.update L 0 (outline B1 N A2) 1 = L 1 :=
      Function.update_of_ne (fun k : (1 : Fin 3) = 0 => by cases k) ..
    have h2eq : Function.update L 0 (outline B1 N A2) 2 = L 2 :=
      Function.update_of_ne (fun k : (2 : Fin 3) = 0 => by cases k) ..
    obtain ⟨hmiss1, hmiss2⟩ := pos_cycle_L3_miss h.1.2.2.1 h.1.2.2.2 hi1y.2.2 h2outx h2x
      hc0pos hc0a hNz hNx hNy hB1z hB1x hB1y_lo hB1y_hi hB1_eq hB1a0_eq hxR_pos hxR_R2
      hxR_slope hs0 hB2z hB2x_eq hB2y_eq hB2y_lo hB2y_hi hB2_seg1
    have hm := move0_step hL3 (affIndep3_perm hB1NA2).2.2.1
      ((Function.update_self 0 (outline B1 N A2) L).trans (outline_perm B1 N A2).2.2.1.symm)
      hNA2B2 (fun p hp => h1eq.symm ▸ hmiss1 p hp) (fun p hp => h2eq.symm ▸ hmiss2 p hp)
    rwa [Function.update_idem] at hm
  exact (isTrivial_uCombIsotopic_iff ⟨Equiv.refl _, hmv5.1⟩).mpr
    (pos_cycle_from_L5 (B1 := B1) h hc0pos h1z h2x hi1z hi2z h2chx h2coord hNz hNx hNy
      hxR_pos hxR_R2
      (by rw [hB2x_eq, show 2 * -(s * B1 0) = s * (2 * -B1 0) by ring]
          exact (mul_lt_of_lt_one_left (mul_pos zero_lt_two (neg_pos.mpr hB1x)) hs1).trans hxR_B1x)
      hB2z hB2x hB2y_lo hB2y_hi hB2_eq hB2a0_eq
      (by rw [hB2x_eq, hB2y_eq, show -(s * B1 0) * (c0' + c0' / 4) =
            s * (-B1 0 * (c0' + c0' / 4)) by ring, mul_left_comm xR s]
          exact mul_le_mul_of_nonneg_left hxR_slope.le hs0.le)
      hB2_zbd hR2 hslab1 hNA2B2 hmv5.2)

private theorem pos_cycle_from_L2 {L : Fin 3 → Set E} (h : CoordGenPos L)
    {a1 b1 c1 d1 a2 b2 c2 d2 a0 b0 c0' : ℝ} {B1 N : E}
    (ha1 : 0 < a1) (h1z : 0 < a2 ∧ a2 < c1 ∧ c1 < d1 ∧ d1 < b2)
    (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2 ∧ d2 < b0)
    (hi1y : AxisInterval (L 1) a1 b1)
    (hi1z : AxisInterval (cycTriple L 0) c1 d1) (hi2z : AxisInterval (cycTriple L 1) a2 b2)
    (h2chx : {x : ℝ | !₂[x, 0, 0] ∈ convexHull ℝ (L 2)} = Set.Icc c2 d2)
    (h2outx : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2})
    (hNz : N 2 = 0) (hNx : 0 < N 0) (hNy : N 1 < 0) (hc0a : a1 < c0')
    (hB1z : B1 2 = 0) (hB1x : B1 0 < 0) (hB1y_lo : c0' < B1 1) (hB1y_hi : B1 1 < b1)
    (hB1_eq : c0' * (N 0 - B1 0) = N 0 * B1 1 - B1 0 * N 1)
    (hB1a0_eq : a0 * (B1 1 - N 1) = N 0 * B1 1 - B1 0 * N 1)
    (hNA1B1 : AffineIndependent ℝ ![N, !₂[b0, 0, 0], B1])
    (hL2 : IsTriangleSet (Function.update L 0 (outline N !₂[b0, 0, 0] B1))) :
    IsTrivial (Function.update L 0 (outline N !₂[b0, 0, 0] B1)) := by
  set A1 : E := !₂[b0, 0, 0]
  have hmv2 : True ∧ IsTriangleSet (Function.update L 0 (outline N A1 B1)) := ⟨trivial, hL2⟩
  set L2 := Function.update L 0 (outline N A1 B1)
  have h2comp : IsCompact (convexHull ℝ (L 2)) := by
    rcases h.1.1.1 2 with ⟨U, V, W, _, heq⟩
    have hc : IsCompact (convexHull ℝ ({U, V, W} : Set E)) :=
      (((Set.finite_singleton W).insert V).insert U).isCompact_convexHull ℝ
    rwa [heq, convexHull_outline U V W]
  rcases h2comp.isBounded.exists_pos_norm_le with ⟨R2, hR2, hR2bd⟩
  have h2coord : ∀ p ∈ convexHull ℝ (L 2), p 0 ≤ R2 ∧ -R2 ≤ p 2 := by
    intro p hp
    have hsq : ‖p‖ ^ 2 ≤ R2 ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR2.le).mpr (hR2bd p hp)
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum3] at hsq
    have h0 : |p 0| ≤ R2 := by
      rw [← sq_le_sq₀ (abs_nonneg _) hR2.le, sq_abs]; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have h2 : |p 2| ≤ R2 := by
      rw [← sq_le_sq₀ (abs_nonneg _) hR2.le, sq_abs]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact ⟨(abs_le.mp h0).2, (abs_le.mp h2).1⟩
  have hxR_ex : ∃ xR : ℝ, b0 < xR ∧ max d2 R2 < xR / 2 ∧ 2 * (-B1 0) < xR ∧
      (-B1 0) * (c0' + c0' / 4) < xR * (B1 1 - c0') := by
    set s0 := 2 * (-B1 0) * (c0' + c0' / 4) / (B1 1 - c0') + 1
    set m1 := max (b0 + 1) (2 * (max d2 R2 + 1))
    set m2 := max (2 * (-B1 0) + 1) s0
    refine ⟨max m1 m2,
      by linarith [(le_max_left (b0 + 1) _).trans (le_max_left m1 m2)],
      by linarith [(le_max_right (b0 + 1) _).trans (le_max_left m1 m2)],
      by linarith [(le_max_left _ s0).trans (le_max_right m1 m2)], ?_⟩
    have hs0 : 2 * (-B1 0) * (c0' + c0' / 4) < s0 * (B1 1 - c0') := by
      dsimp only [s0]
      rw [add_mul, one_mul, div_mul_cancel₀ _ (sub_pos.mpr hB1y_lo).ne']; linarith
    have hm : s0 ≤ max m1 m2 := (le_max_right _ s0).trans (le_max_right m1 m2)
    have hη : 0 < c0' / 4 := div_pos (ha1.trans hc0a) real_four_pos
    nlinarith [mul_le_mul_of_nonneg_right hm (sub_pos.mpr hB1y_lo).le]
  rcases hxR_ex with ⟨xR, hxR_b0, hxR_R2, hxR_B1x, hxR_slope⟩
  have hxR_pos : 0 < xR := (h2x.1.trans (h2x.2.1.trans (h2x.2.2.1.trans h2x.2.2.2))).trans hxR_b0
  set A2 : E := !₂[xR, 0, 0]
  have hB1NA2 : AffineIndependent ℝ ![B1, N, A2] := zplane_affIndep (by
    have : (N 0 - B1 0) * (A2 1 - B1 1) - (N 1 - B1 1) * (A2 0 - B1 0) =
        (xR - a0) * (B1 1 - N 1) := by
      simp only [A2, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hB1a0_eq]
    rw [this]; exact mul_ne_zero (by linarith) (by linarith))
  have hmv3 : CombIsotopic L2 (Function.update L 0 (outline B1 N A2)) ∧
      IsTriangleSet (Function.update L 0 (outline B1 N A2)) := by
    have hm := move0_step hmv2.2 (affIndep3_perm hNA1B1).2.2.2.1
      ((Function.update_self ..).trans ((outline_perm N A1 B1).2.2.2.1).symm) hB1NA2
      (by
        rintro p (hp | hp)
        · refine miss1_zplane h.1.2.2.1 hi1y.2.2 hB1z rfl rfl (fun y hy => ?_) p hp
          rcases (mem_convexHull3_iff B1 A1 A2 !₂[0, y, 0]).mp hy
            with ⟨u, v, w, _, hv, hw, hs, hq⟩
          have hx : u * B1 0 + v * b0 + w * xR = 0 := by
            simpa [A1, A2] using (congrArg (fun q : E => q 0) hq).symm
          have hy' : u * B1 1 = y := by simpa [A1, A2] using (congrArg (fun q : E => q 1) hq).symm
          have hhi : y < b1 := by nlinarith [show u ≤ 1 by linarith]
          have hvw : (1 - u) * b0 ≤ v * b0 + w * xR := by
            rw [show 1 - u = v + w by linarith]; nlinarith
          have hu_ge : b0 ≤ u * (b0 - B1 0) := by linarith
          have hid : (b0 * B1 1 - (b0 - B1 0) * c0') * (N 0 - B1 0) =
              (-B1 0) * (b0 - a0) * (B1 1 - N 1) := by
            calc (b0 * B1 1 - (b0 - B1 0) * c0') * (N 0 - B1 0)
                = b0 * (B1 1 * (N 0 - B1 0) - c0' * (N 0 - B1 0)) +
                    B1 0 * (c0' * (N 0 - B1 0)) := by ring
              _ = b0 * (B1 1 * (N 0 - B1 0) - (N 0 * B1 1 - B1 0 * N 1)) +
                    B1 0 * (a0 * (B1 1 - N 1)) := by rw [hB1_eq, hB1a0_eq]
              _ = (-B1 0) * (b0 - a0) * (B1 1 - N 1) := by ring
          have hgt : (b0 - B1 0) * c0' < b0 * B1 1 := sub_pos.mp (pos_of_mul_pos_left
            (by rw [hid]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
            (by linarith))
          have hlo : c0' < y := lt_of_mul_lt_mul_left
            (show (b0 - B1 0) * c0' < (b0 - B1 0) * y by rw [← hy']; nlinarith) (by linarith)
          exact ⟨by linarith, hhi⟩
        · refine miss1_zplane h.1.2.2.1 hi1y.2.2 hNz rfl rfl (fun y hy => ?_) p hp
          rcases (mem_convexHull3_iff N A1 A2 !₂[0, y, 0]).mp hy
            with ⟨u, v, w, hu, hv, hw, hs, hq⟩
          have hx : u * N 0 + v * b0 + w * xR = 0 := by
            simpa [A1, A2] using (congrArg (fun q : E => q 0) hq).symm
          have hb0p : 0 < b0 := h2x.1.trans (h2x.2.1.trans (h2x.2.2.1.trans h2x.2.2.2))
          exact ((add3_pos hu hv hw hs hNx hb0p hxR_pos).ne' hx).elim)
      (by
        have hmx : ∀ {X : E}, X 2 = 0 → X 1 ≠ 0 →
            ∀ p ∈ convexHull ℝ ({X, A1, A2} : Set E), p ∉ L 2 := fun hXz hXy =>
          miss2_zplane h.1.2.2.2 h2x.2.2.1 h2outx hXz rfl rfl fun x hx => Or.inr (by
            rcases (mem_convexHull3_iff _ A1 A2 !₂[x, 0, 0]).mp hx
              with ⟨u, v, w, _, hv, hw, hs, hq⟩
            have hu0 : u = 0 := (mul_eq_zero.mp
              (by simpa [A1, A2] using (congrArg (fun q : E => q 1) hq).symm)).resolve_right hXy
            have hx' : v * b0 + w * xR = x := by
              simpa [A1, A2, hu0] using (congrArg (fun q : E => q 0) hq).symm
            have hge : (v + w) * b0 ≤ x := by rw [← hx']; linarith [mul_le_mul_of_nonneg_left hxR_b0.le hw]
            rw [show v + w = 1 by linarith, one_mul] at hge; linarith)
        rintro p (hp | hp)
        · exact hmx hB1z (lt_trans (ha1.trans hc0a) hB1y_lo).ne' p hp
        · exact hmx hNz hNy.ne p hp)
    have hup : Function.update L2 0 (outline B1 N A2) = Function.update L 0 (outline B1 N A2) :=
      Function.update_idem ..
    exact ⟨hup ▸ hm.1, hup ▸ hm.2⟩
  exact (isTrivial_uCombIsotopic_iff ⟨Equiv.refl _, hmv3.1⟩).mpr
    (pos_cycle_from_L3 h ha1 h1z ⟨h2x.1, h2x.2.1, h2x.2.2.1⟩ hi1y hi1z hi2z h2chx h2outx
      hNz hNx hNy hc0a hB1z hB1x hB1y_lo hB1y_hi hB1_eq hB1a0_eq hR2 h2coord hxR_R2
      hxR_B1x hxR_slope hxR_pos hB1NA2 hmv3.2)

private theorem pos_cycle_mv2 {L : Fin 3 → Set E} (h : CoordGenPos L)
    {c0 d0 a1 b1 c2 d2 a0 b0 : ℝ} {P N B1 : E}
    (h0y : 0 < a1 ∧ a1 < c0 ∧ c0 < d0 ∧ d0 < b1)
    (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2 ∧ d2 < b0)
    (hi0y : AxisInterval (L 0) c0 d0) (hi1y : AxisInterval (L 1) a1 b1)
    (h2outx : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2})
    (hL1 : IsTriangleSet (Function.update L 0 (outline P N !₂[b0, 0, 0])))
    (hPNA1 : AffineIndependent ℝ ![P, N, !₂[b0, 0, 0]])
    (hNA1B1 : AffineIndependent ℝ ![N, !₂[b0, 0, 0], B1])
    (hPz : P 2 = 0) (hNz : N 2 = 0) (hB1z : B1 2 = 0)
    (hPy : 0 < P 1) (hNy : N 1 < 0) (hB1y : 0 < B1 1)
    (hB1_seg : B1 ∈ segment ℝ P N)
    (hPa0_eq : a0 * (P 1 - N 1) = N 0 * P 1 - P 0 * N 1)
    (hsub1 : convexHull ℝ ({P, N, !₂[b0, 0, 0]} : Set E) ⊆ convexHull ℝ (L 0)) :
    CombIsotopic (Function.update L 0 (outline P N !₂[b0, 0, 0]))
      (Function.update L 0 (outline N !₂[b0, 0, 0] B1)) ∧
      IsTriangleSet (Function.update L 0 (outline N !₂[b0, 0, 0] B1)) := by
  set A1 : E := !₂[b0, 0, 0]
  set L1 := Function.update L 0 (outline P N A1)
  have hPch : P ∈ convexHull ℝ ({P, N, A1} : Set E) := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hNch : N ∈ convexHull ℝ ({P, N, A1} : Set E) :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hAch : A1 ∈ convexHull ℝ ({P, N, A1} : Set E) :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hB1ch : B1 ∈ convexHull ℝ ({P, N, A1} : Set E) :=
    (convex_convexHull ℝ _).segment_subset hPch hNch hB1_seg
  have hm1 : ∀ p ∈ convexHull ℝ ({N, P, B1} : Set E) ∪ convexHull ℝ ({A1, P, B1} : Set E),
      p ∉ L1 1 := by
    rw [show L1 1 = L 1 from Function.update_of_ne (fun k : (1 : Fin 3) = 0 => by cases k) ..]
    rintro p (hp | hp)
    · refine miss1_zplane h.1.2.2.1 hi1y.2.2 hNz hPz hB1z (fun y hy => ?_) p hp
      have := (Set.ext_iff.mp hi0y.2.1 y).mp (hsub1 (convexHull_min
        (by rintro q (rfl | rfl | rfl); exacts [hNch, hPch, hB1ch])
        (convex_convexHull ℝ _) hy))
      rw [Set.mem_Icc] at this; exact ⟨by linarith, by linarith⟩
    · refine miss1_zplane h.1.2.2.1 hi1y.2.2 rfl hPz hB1z (fun y hy => ?_) p hp
      have := (Set.ext_iff.mp hi0y.2.1 y).mp (hsub1 (convexHull_min
        (by rintro q (rfl | rfl | rfl); exacts [hAch, hPch, hB1ch])
        (convex_convexHull ℝ _) hy))
      rw [Set.mem_Icc] at this; exact ⟨by linarith, by linarith⟩
  have hm2 : ∀ p ∈ convexHull ℝ ({N, P, B1} : Set E) ∪ convexHull ℝ ({A1, P, B1} : Set E),
      p ∉ L1 2 := by
    rw [show L1 2 = L 2 from Function.update_of_ne (fun k : (2 : Fin 3) = 0 => by cases k) ..]
    rintro p (hp | hp)
    · refine miss2_zplane h.1.2.2.2 h2x.2.2.1 h2outx hNz hPz hB1z (fun x hx => Or.inl ?_) p hp
      have hs' : !₂[x, 0, 0] ∈ segment ℝ P N := convexHull_min
        (fun q hq => by
          rcases hq with rfl | rfl | rfl
          · exact right_mem_segment ℝ P q
          · exact left_mem_segment ℝ q N
          · exact hB1_seg) (convex_segment P N) hx
      have : x = a0 := mul_right_cancel₀ (sub_neg.mpr (hNy.trans hPy)).ne
        (by linarith [seg_xint_eq hs', hPa0_eq])
      linarith
    · refine miss2_zplane h.1.2.2.2 h2x.2.2.1 h2outx rfl hPz hB1z (fun x hx => Or.inr ?_) p hp
      rcases (mem_convexHull3_iff A1 P B1 !₂[x, 0, 0]).mp hx with ⟨u, v, w, _, hv, hw, hs, hq⟩
      have hy : v * P 1 + w * B1 1 = 0 := by
        have := (congrArg (fun q : E => q 1) hq).symm
        change u * 0 + v * P 1 + w * B1 1 = 0 at this
        linarith
      have hv0 : v = 0 := by nlinarith
      have hw0 : w = 0 := by nlinarith
      have hxe : x = b0 := by
        have := congrArg (fun q : E => q 0) hq
        have hu1 : u = 1 := by linarith
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A1, Matrix.cons_val_zero,
          hv0, hw0, hu1, one_mul, zero_mul, add_zero] at this
        exact this
      linarith
  have hm := move0_step hL1 (affIndep3_perm hPNA1).2.2.1
    ((Function.update_self ..).trans ((outline_perm P N A1).2.2.1).symm) hNA1B1 hm1 hm2
  have hupd : Function.update L1 0 (outline N A1 B1) = Function.update L 0 (outline N A1 B1) :=
    Function.update_idem ..
  exact ⟨hupd ▸ hm.1, hupd ▸ hm.2⟩

private theorem pos_cycle_from_PN {L : Fin 3 → Set E} (h : CoordGenPos L)
    {c0 d0 a1 b1 c1 d1 a2 b2 c2 d2 a0 b0 c0' : ℝ} {P N : E}
    (h0y : 0 < a1 ∧ a1 < c0 ∧ c0 < d0 ∧ d0 < b1)
    (h1z : 0 < a2 ∧ a2 < c1 ∧ c1 < d1 ∧ d1 < b2)
    (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2 ∧ d2 < b0)
    (hi0y : AxisInterval (L 0) c0 d0) (hi1y : AxisInterval (L 1) a1 b1)
    (hi1z : AxisInterval (cycTriple L 0) c1 d1) (hi2z : AxisInterval (cycTriple L 1) a2 b2)
    (h2chx : {x : ℝ | !₂[x, 0, 0] ∈ convexHull ℝ (L 2)} = Set.Icc c2 d2)
    (h2outx : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2})
    (hL1 : IsTriangleSet (Function.update L 0 (outline P N !₂[b0, 0, 0])))
    (hPNA1 : AffineIndependent ℝ ![P, N, !₂[b0, 0, 0]])
    (hPz : P 2 = 0) (hNz : N 2 = 0)
    (hPx : P 0 < 0) (hPy : 0 < P 1) (hNx : 0 < N 0) (hNy : N 1 < 0)
    (hc0a : a1 < c0') (hc0b : c0' < b1)
    (hPc0 : !₂[0, c0', 0] ∈ segment ℝ P N) (hPa0 : !₂[a0, 0, 0] ∈ segment ℝ P N)
    (hsub1 : convexHull ℝ ({P, N, !₂[b0, 0, 0]} : Set E) ⊆ convexHull ℝ (L 0)) :
    IsTrivial (Function.update L 0 (outline P N !₂[b0, 0, 0])) := by
  set A1 : E := !₂[b0, 0, 0]
  have hc0pos : 0 < c0' := h0y.1.trans hc0a
  set P0 : E := !₂[0, c0', 0]
  have hP0_eq : c0' * (N 0 - P 0) = N 0 * P 1 - P 0 * N 1 := by
    rcases hPc0 with ⟨u, v, _, _, hs, hq⟩
    have hx : u * P 0 + v * N 0 = 0 := by simpa [P0] using congrArg (fun q : E => q 0) hq
    have hy : u * P 1 + v * N 1 = c0' := by simpa [P0] using congrArg (fun q : E => q 1) hq
    have hv : v = 1 - u := eq_sub_of_add_eq' hs
    rw [hv] at hx hy; rw [← hy]
    calc (u * P 1 + (1 - u) * N 1) * (N 0 - P 0)
        = N 0 * P 1 - P 0 * N 1 + (N 1 - P 1) * (u * P 0 + (1 - u) * N 0) := by ring
      _ = N 0 * P 1 - P 0 * N 1 := by rw [hx, mul_zero, add_zero]
  have hc0ltP : c0' < P 1 := sub_pos.mp (pos_of_mul_pos_left
    (show 0 < (P 1 - c0') * (N 0 - P 0) by
      rw [show (P 1 - c0') * (N 0 - P 0) = (-P 0) * (P 1 - N 1) by linarith [hP0_eq]]; nlinarith)
    (by linarith))
  have hPa0_eq : a0 * (P 1 - N 1) = N 0 * P 1 - P 0 * N 1 := by linarith [seg_xint_eq hPa0]
  set t1 := min (1 / 2 : ℝ) ((b1 - c0') / (2 * (P 1 - c0')))
  have ht1pos : 0 < t1 := lt_min half_pos_one (div_pos (sub_pos.mpr hc0b) (mul_pos zero_lt_two (sub_pos.mpr hc0ltP)))
  have ht1lt : t1 < 1 := (min_le_left _ _).trans_lt half_lt_one'
  obtain ⟨B1, hB1⟩ : ∃ B1 : E, B1 = (1 - t1) • P0 + t1 • P := ⟨_, rfl⟩
  have hB1z : B1 2 = 0 := by
    rw [hB1]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hPz, mul_zero, add_zero]
    exact mul_zero _
  have hB1x : B1 0 < 0 := by
    rw [hB1]; change (1 - t1) * 0 + t1 * P 0 < 0; rw [mul_zero, zero_add]; exact mul_neg_of_pos_of_neg ht1pos hPx
  have hB1y_lo : c0' < B1 1 := by
    rw [hB1]; change c0' < (1 - t1) * c0' + t1 * P 1
    exact sub_pos.mp (by rw [show (1 - t1) * c0' + t1 * P 1 - c0' = t1 * (P 1 - c0') by ring]; exact mul_pos ht1pos (sub_pos.mpr hc0ltP))
  have hB1y_hi : B1 1 < b1 := by
    have h2 : t1 * (P 1 - c0') ≤ (b1 - c0') / (2 * (P 1 - c0')) * (P 1 - c0') :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_pos.mpr hc0ltP).le
    rw [← div_div, div_mul_cancel₀ _ (sub_pos.mpr hc0ltP).ne'] at h2
    have : B1 1 = (1 - t1) * c0' + t1 * P 1 := by rw [hB1]; rfl
    rw [this]; linarith
  have hB1_seg : B1 ∈ segment ℝ P N :=
    (convex_segment P N).segment_subset hPc0 (left_mem_segment ℝ P N)
      ⟨1 - t1, t1, sub_nonneg.mpr ht1lt.le, ht1pos.le, sub_add_cancel 1 t1, hB1.symm⟩
  obtain ⟨hB1_eq, hB1a0_eq⟩ := pos_cycle_ray_col hNx hPx hP0_eq hPa0_eq hB1
  have hNA1B1 : AffineIndependent ℝ ![N, A1, B1] := zplane_affIndep (by
    have : (A1 0 - N 0) * (B1 1 - N 1) - (A1 1 - N 1) * (B1 0 - N 0) =
        (b0 - a0) * (B1 1 - N 1) := by
      simp only [A1, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hB1a0_eq]
    rw [this]; exact mul_ne_zero (by linarith) (by linarith))
  obtain ⟨hmv2i, hmv2s⟩ := pos_cycle_mv2 h h0y h2x hi0y hi1y h2outx hL1 hPNA1 hNA1B1
    hPz hNz hB1z hPy hNy (hc0pos.trans hB1y_lo) hB1_seg hPa0_eq hsub1
  exact (isTrivial_uCombIsotopic_iff ⟨Equiv.refl _, hmv2i⟩).mpr
    (pos_cycle_from_L2 h h0y.1 h1z h2x hi1y hi1z hi2z h2chx h2outx hNz hNx hNy hc0a
      hB1z hB1x hB1y_lo hB1y_hi hB1_eq hB1a0_eq hNA1B1 hmv2s)

private theorem pos_cycle_isTrivial {L : Fin 3 → Set E} (h : CoordGenPos L)
    {c0 d0 a1 b1 c1 d1 a2 b2 c2 d2 a0 b0 : ℝ}
    (h0y : 0 < a1 ∧ a1 < c0 ∧ c0 < d0 ∧ d0 < b1)
    (h1z : 0 < a2 ∧ a2 < c1 ∧ c1 < d1 ∧ d1 < b2)
    (h2x : 0 < a0 ∧ a0 < c2 ∧ c2 < d2 ∧ d2 < b0)
    (hi0y : AxisInterval (L 0) c0 d0) (hi1y : AxisInterval (L 1) a1 b1)
    (hi1z : AxisInterval (cycTriple L 0) c1 d1) (hi2z : AxisInterval (cycTriple L 1) a2 b2)
    (hi2x : AxisInterval (cycTriple (cycTriple L) 0) c2 d2)
    (hi0x : AxisInterval (cycTriple (cycTriple L) 1) a0 b0) :
    IsTrivial L := by
  obtain ⟨h2chx, h2outx⟩ := axisInterval_x_of_cyc2 hi2x
  obtain ⟨_, h0outx⟩ : {x : ℝ | !₂[x, 0, 0] ∈ convexHull ℝ (L 0)} = Set.Icc a0 b0 ∧
      {x : ℝ | !₂[x, 0, 0] ∈ L 0} = {a0, b0} :=
    axisInterval_x_of_cyc2 (show AxisInterval (cycEquiv '' (cycEquiv '' L 0)) a0 b0 from hi0x)
  have h1x : ∀ p ∈ L 1, p 0 = 0 := h.1.2.2.1
  have h2y : ∀ p ∈ L 2, p 1 = 0 := h.1.2.2.2
  have hmiss1_z : ∀ {S : Set E}, (∀ p ∈ S, p 2 = 0) →
      (∀ y : ℝ, !₂[0, y, 0] ∈ S → a1 < y ∧ y < b1) → ∀ p ∈ S, p ∉ L 1 := by
    intro S hSz hy p hpS hp1
    have hp : p = !₂[0, p 1, 0] := vec3_ext (h1x p hp1) rfl (hSz p hpS)
    obtain ⟨k1, k2⟩ := hy (p 1) (hp ▸ hpS)
    rcases (Set.ext_iff.mp hi1y.2.2 (p 1)).mp (hp ▸ hp1) with rfl | rfl <;> linarith
  have hmiss2_z : ∀ {S : Set E}, (∀ p ∈ S, p 2 = 0) →
      (∀ x : ℝ, !₂[x, 0, 0] ∈ S → x < c2 ∨ d2 < x) → ∀ p ∈ S, p ∉ L 2 := by
    intro S hSz hx p hpS hp2
    have hp : p = !₂[p 0, 0, 0] := vec3_ext rfl (h2y p hp2) (hSz p hpS)
    have hk := hx (p 0) (hp ▸ hpS)
    rcases (Set.ext_iff.mp h2outx (p 0)).mp (hp ▸ hp2) with rfl | rfl <;>
      rcases hk with k | k <;> linarith
  have hz3 : ∀ {X Y Z : E}, X 2 = 0 → Y 2 = 0 → Z 2 = 0 →
      ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p 2 = 0 := fun hX hY hZ =>
    coord_convexHull_zero (by rintro q (rfl | rfl | rfl); exacts [hX, hY, hZ])
  obtain ⟨A, B, C, hABC, hL0, hAz, hBz, hCz, _, hBx, hCx, hsgn, hAb0, hBa0⟩ :=
    zplane_vertices_order h.2.1 (h2x.2.1.trans (h2x.2.2.1.trans h2x.2.2.2)) h0outx
  set A1 : E := !₂[b0, 0, 0]
  have hA1_ch : A1 ∈ convexHull ℝ (L 0) := by
    rw [hL0, convexHull_outline]
    exact outline_subset_convexHull A B C (Or.inr (by rwa [segment_symm ℝ C A]))
  have hsub_L0 : ∀ {X Y Z : E}, X ∈ convexHull ℝ (L 0) → Y ∈ convexHull ℝ (L 0) →
      Z ∈ convexHull ℝ (L 0) → convexHull ℝ ({X, Y, Z} : Set E) ⊆ convexHull ℝ (L 0) :=
    fun hX hY hZ => convexHull_min (by rintro q (rfl | rfl | rfl); exacts [hX, hY, hZ])
      (convex_convexHull ℝ _)
  have hA_ch : A ∈ convexHull ℝ (L 0) :=
    subset_convexHull ℝ _ (hL0 ▸ vertices_subset_outline A B C (Set.mem_insert _ _))
  have hB_ch : B ∈ convexHull ℝ (L 0) :=
    subset_convexHull ℝ _ (hL0 ▸ vertices_subset_outline A B C (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hC_ch : C ∈ convexHull ℝ (L 0) :=
    subset_convexHull ℝ _ (hL0 ▸ vertices_subset_outline A B C (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  have hBCmul : B 1 * C 1 < 0 := by rcases hsgn with ⟨_, k2, k3⟩ | ⟨_, k2, k3⟩ <;> nlinarith
  have hBCint := seg_xint_eq hBa0
  have hBCA1 : AffineIndependent ℝ ![B, C, A1] := zplane_affIndep (by
    have : (C 0 - B 0) * (A1 1 - B 1) - (C 1 - B 1) * (A1 0 - B 0) =
        (b0 - a0) * (B 1 - C 1) := by
      simp only [A1, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hBCint]
    rw [this]; exact mul_ne_zero (by linarith) fun h0 => by
      rw [sub_eq_zero.mp h0] at hBCmul; nlinarith [sq_nonneg (C 1)])
  have hmv1 : CombIsotopic L (Function.update L 0 (outline B C A1)) ∧
      IsTriangleSet (Function.update L 0 (outline B C A1)) :=
    move0_step h.1.1 (affIndep3_perm hABC).2.2.1
      (hL0.trans ((outline_perm A B C).2.2.1).symm) hBCA1
      (by
        rintro p (hp | hp)
        · exact miss1_zplane h.1.2.2.1 hi1y.2.2 hBz hAz rfl (fun y hy => by
            have hm := (Set.ext_iff.mp hi0y.2.1 y).mp (hsub_L0 hB_ch hA_ch hA1_ch hy)
            rw [Set.mem_Icc] at hm; exact ⟨by linarith, by linarith⟩) p hp
        · exact miss1_zplane h.1.2.2.1 hi1y.2.2 hCz hAz rfl (fun y hy => by
            have hm := (Set.ext_iff.mp hi0y.2.1 y).mp (hsub_L0 hC_ch hA_ch hA1_ch hy)
            rw [Set.mem_Icc] at hm; exact ⟨by linarith, by linarith⟩) p hp)
      (by
        rintro p (hp | hp)
        · refine miss2_zplane h.1.2.2.2 h2x.2.2.1 h2outx hBz hAz rfl (fun x hx => Or.inr ?_) p hp
          rcases (mem_convexHull3_iff B A A1 !₂[x, 0, 0]).mp hx with ⟨a, b, c, ha, hb, _, hs, hq⟩
          have hy : a * B 1 + b * A 1 = 0 := by simpa [A1] using (congrArg (fun q : E => q 1) hq).symm
          have hab0 : a = 0 ∧ b = 0 := by
            rcases hsgn with ⟨k1, k2, _⟩ | ⟨k1, k2, _⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
          have hx' : x = b0 := by
            have := congrArg (fun q : E => q 0) hq
            simpa [A1, hab0.1, hab0.2, show c = 1 by linarith] using this
          linarith
        · refine miss2_zplane h.1.2.2.2 h2x.2.2.1 h2outx hCz hAz rfl (fun x hx => Or.inr ?_) p hp
          have hseg : convexHull ℝ ({C, A, A1} : Set E) ⊆ segment ℝ A C :=
            convexHull_min (by
              intro q hq; rcases hq with rfl | rfl | rfl
              · exact right_mem_segment ℝ A q
              · exact left_mem_segment ℝ q C
              · exact hAb0) (convex_segment A C)
          have hACmul : A 1 * C 1 < 0 := by rcases hsgn with ⟨k1, _, k3⟩ | ⟨k1, _, k3⟩ <;> nlinarith
          have hne : C 1 - A 1 ≠ 0 := fun h0 => by
            rw [sub_eq_zero.mp h0] at hACmul; nlinarith [sq_nonneg (C 1)]
          have : x = b0 := mul_right_cancel₀ hne ((seg_xint_eq (hseg hx)).symm.trans (seg_xint_eq hAb0))
          linarith)
  set L1 := Function.update L 0 (outline B C A1)
  have hBCmul : B 1 * C 1 < 0 := by rcases hsgn with ⟨_, k2, k3⟩ | ⟨_, k2, k3⟩ <;> nlinarith
  by_cases hboth : 0 < B 0 ∧ 0 < C 0
  · exact (isTrivial_uCombIsotopic_iff (L := L) (M := L1) ⟨Equiv.refl _, hmv1.1⟩).mpr
      (cycTriple_isTrivial (pos_cycle_both_pos h h1z.2 h2x hi1z hi2z h2chx
        hBz hCz hBCmul hBa0 hboth hmv1.2))
  have hPN : ∃ (P N : E) (c0' : ℝ),
      AffineIndependent ℝ ![P, N, A1] ∧ L1 0 = outline P N A1 ∧
      P 2 = 0 ∧ N 2 = 0 ∧ P 0 < 0 ∧ 0 < P 1 ∧ 0 < N 0 ∧ N 1 < 0 ∧
      a1 < c0' ∧ c0' < b1 ∧ !₂[0, c0', 0] ∈ segment ℝ P N ∧
      !₂[a0, 0, 0] ∈ segment ℝ P N ∧
      convexHull ℝ ({P, N, A1} : Set E) ⊆ convexHull ℝ (L 0) := by
    have hmk : ∀ P N : E, P ∈ convexHull ℝ (L 0) → N ∈ convexHull ℝ (L 0) →
        P 2 = 0 → N 2 = 0 → P 0 ≠ 0 → N 0 ≠ 0 → ¬ (0 < P 0 ∧ 0 < N 0) →
        0 < P 1 → N 1 < 0 → !₂[a0, 0, 0] ∈ segment ℝ P N →
        P 0 < 0 ∧ 0 < N 0 ∧ ∃ c0' : ℝ, a1 < c0' ∧ c0' < b1 ∧ !₂[0, c0', 0] ∈ segment ℝ P N := by
      intro P N hPch hNch hPz hNz hPx hNx hnb hPy hNy ha0s
      have hint := seg_xint_eq ha0s
      have hPN' : P 0 < 0 ∧ 0 < N 0 := by
        rcases lt_or_gt_of_ne hPx with hP | hP <;> rcases lt_or_gt_of_ne hNx with hN | hN
        · rcases ha0s with ⟨u, v, hu, hv, _, hq⟩
          have hx : u * P 0 + v * N 0 = a0 := congrArg (fun q : E => q 0) hq
          linarith [mul_nonpos_of_nonneg_of_nonpos hu hP.le, mul_nonpos_of_nonneg_of_nonpos hv hN.le]
        · exact ⟨hP, hN⟩
        · have hd : 0 < P 0 - N 0 := sub_pos.mpr (hN.trans hP)
          set t := P 0 / (P 0 - N 0)
          set y := (1 - t) * P 1 + t * N 1
          have hpt : (1 - t) • P + t • N = !₂[0, y, 0] := by
            refine vec3_ext ?_ ?_ ?_ <;>
              simp [PiLp.add_apply, PiLp.smul_apply, hPz, hNz, t, y]
            exact one_sub_div_mul_add (P 0) (N 0) hd.ne'
          have hm : !₂[0, y, 0] ∈ convexHull ℝ (L 0) := hpt ▸
            convex_convexHull ℝ _ hPch hNch
              (by simp only [t]; rw [sub_nonneg, div_le_one hd]; linarith)
              (div_nonneg hP.le hd.le) (sub_add_cancel 1 t)
          have hy_in := (Set.ext_iff.mp hi0y.2.1 y).mp hm
          rw [Set.mem_Icc] at hy_in
          have hy_eq : y = a0 * (N 1 - P 1) / (P 0 - N 0) := by
            simp only [y]; rw [eq_div_iff hd.ne']
            calc ((1 - t) * P 1 + t * N 1) * (P 0 - N 0)
                = P 1 * (P 0 - N 0) + t * (P 0 - N 0) * (N 1 - P 1) := by ring
              _ = a0 * (N 1 - P 1) := by rw [div_mul_cancel₀ _ hd.ne']; linarith [hint]
          have hyn : y < 0 := by
            rw [hy_eq]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h2x.1 (by linarith)) hd
          linarith
        · exact (hnb ⟨hP, hN⟩).elim
      have hd : 0 < N 0 - P 0 := sub_pos.mpr (hPN'.1.trans hPN'.2)
      set c0' := (N 0 * P 1 - P 0 * N 1) / (N 0 - P 0)
      have hpt : (N 0 / (N 0 - P 0)) • P + (-P 0 / (N 0 - P 0)) • N = !₂[0, c0', 0] := by
        refine vec3_ext ?_ ?_ ?_ <;>
          simp [PiLp.add_apply, PiLp.smul_apply, hPz, hNz, c0']
        · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, show N 0 * P 0 + -P 0 * N 0 = 0 by ring, zero_div]
        · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; ring
      have hu0 : 0 ≤ N 0 / (N 0 - P 0) := div_nonneg hPN'.2.le hd.le
      have hv0 : 0 ≤ -P 0 / (N 0 - P 0) := div_nonneg (neg_nonneg.mpr hPN'.1.le) hd.le
      have hsu : N 0 / (N 0 - P 0) + -P 0 / (N 0 - P 0) = 1 := by rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
      have hmem0 : !₂[0, c0', 0] ∈ convexHull ℝ (L 0) := by
        rw [← hpt]; exact convex_convexHull ℝ _ hPch hNch hu0 hv0 hsu
      have hm := (Set.ext_iff.mp hi0y.2.1 c0').mp hmem0
      rw [Set.mem_Icc] at hm
      exact ⟨hPN'.1, hPN'.2, c0', by linarith, by linarith, ⟨_, _, hu0, hv0, hsu, hpt⟩⟩
    rcases hsgn with ⟨_, hBy, hCy⟩ | ⟨_, hBy, hCy⟩
    · obtain ⟨hBn, hCp, c0', hc1, hc2, hcs⟩ :=
        hmk B C hB_ch hC_ch hBz hCz hBx hCx hboth hBy hCy hBa0
      exact ⟨B, C, c0', hBCA1, by simp [L1], hBz, hCz, hBn, hBy, hCp, hCy, hc1, hc2, hcs,
        hBa0, hsub_L0 hB_ch hC_ch hA1_ch⟩
    · have hCa0 : !₂[a0, 0, 0] ∈ segment ℝ C B := by rwa [segment_symm ℝ C B]
      obtain ⟨hCn, hBp, c0', hc1, hc2, hcs⟩ :=
        hmk C B hC_ch hB_ch hCz hBz hCx hBx (fun ⟨k1, k2⟩ => hboth ⟨k2, k1⟩) hCy hBy hCa0
      exact ⟨C, B, c0', (affIndep3_perm hBCA1).2.1, by simp [L1, (outline_perm B C A1).2.1],
        hCz, hBz, hCn, hCy, hBp, hBy, hc1, hc2, hcs, hCa0, hsub_L0 hC_ch hB_ch hA1_ch⟩
  rcases hPN with ⟨P, N, c0', hPNA1, hL10, hPz, hNz, hPx, hPy, hNx, hNy,
    hc0a, hc0b, hPc0, hPa0, hsub1⟩
  have hL1_eq : L1 = Function.update L 0 (outline P N A1) := by
    funext i; refine Set.ext fun p => ?_; rcases fin3_cases i with rfl | rfl | rfl
    · change p ∈ L1 0 ↔ p ∈ outline P N A1; rw [hL10]
    · rfl
    · rfl
  exact (isTrivial_uCombIsotopic_iff (L := L) (M := Function.update L 0 (outline P N A1))
    ⟨Equiv.refl _, hL1_eq ▸ hmv1.1⟩).mpr
    (pos_cycle_from_PN h h0y h1z h2x hi0y hi1y hi1z hi2z h2chx h2outx
      (hL1_eq ▸ hmv1.2) hPNA1 hPz hNz hPx hPy hNx hNy hc0a hc0b hPc0 hPa0 hsub1)

private theorem diag_axisInterval {S : Set E} {c d s0 s1 s2 : ℝ}
    (h0 : s0 ≠ 0) (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (hs1 : s1 = 1 ∨ s1 = -1)
    (hi : AxisInterval S c d) :
    AxisInterval (diagEquiv s0 s1 s2 h0 h1 h2 '' S)
      (if s1 = 1 then c else -d) (if s1 = 1 then d else -c) := by
  let Φ := diagEquiv s0 s1 s2 h0 h1 h2
  rcases hs1 with rfl | rfl
  · have hpt : ∀ y : ℝ, Φ !₂[0, y, 0] = !₂[0, y, 0] := fun y => by
      refine vec3_ext ?_ ?_ ?_ <;> simp [Φ, diagEquiv]
    simp only [↓reduceIte]
    refine ⟨hi.1, ?_, ?_⟩
    · rw [← hi.2.1]; refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ convexHull ℝ (Φ '' S) ↔ !₂[0, y, 0] ∈ convexHull ℝ S
      rw [← affineEquiv_convexHull, ← hpt y, Φ.injective.mem_set_image, hpt]
    · rw [← hi.2.2]; refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ Φ '' S ↔ !₂[0, y, 0] ∈ S
      rw [← hpt y, Φ.injective.mem_set_image, hpt]
  · have hne : (-1 : ℝ) ≠ 1 := (lt_trans neg_one_lt_zero' zero_lt_one).ne
    have hpt : ∀ y : ℝ, Φ !₂[0, -y, 0] = !₂[0, y, 0] := fun y => by
      refine vec3_ext ?_ ?_ ?_ <;> simp [Φ, diagEquiv]
    simp only [hne, ↓reduceIte]
    refine ⟨by linarith [hi.1], ?_, ?_⟩
    · refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ convexHull ℝ (Φ '' S) ↔ y ∈ Set.Icc (-d) (-c)
      rw [← affineEquiv_convexHull, ← hpt y, Φ.injective.mem_set_image]
      change (-y) ∈ {z : ℝ | !₂[0, z, 0] ∈ convexHull ℝ S} ↔ y ∈ Set.Icc (-d) (-c)
      rw [hi.2.1, Set.mem_Icc, Set.mem_Icc]
      exact ⟨fun ⟨k1, k2⟩ => ⟨neg_le.mp k2, le_neg.mp k1⟩,
        fun ⟨k1, k2⟩ => ⟨le_neg.mpr k2, neg_le.mpr k1⟩⟩
    · refine Set.ext fun y => ?_
      change !₂[0, y, 0] ∈ Φ '' S ↔ y ∈ ({-d, -c} : Set ℝ)
      rw [← hpt y, Φ.injective.mem_set_image]
      change (-y) ∈ {z : ℝ | !₂[0, z, 0] ∈ S} ↔ y ∈ ({-d, -c} : Set ℝ)
      rw [hi.2.2, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun k => k.elim (fun e => Or.inr (neg_eq_iff_eq_neg.mp e)) (fun e => Or.inl (neg_eq_iff_eq_neg.mp e)),
        fun k => k.elim (fun e => Or.inr (neg_eq_iff_eq_neg.mpr e)) (fun e => Or.inl (neg_eq_iff_eq_neg.mpr e))⟩

private theorem nonconcurrent_cycle_isTrivial {L : Fin 3 → Set E} (h : CoordGenPos L)
    (hn0 : AxisNest (L 0) (L 1))
    (hn1 : AxisNest (cycTriple L 0) (cycTriple L 1))
    (hn2 : AxisNest (cycTriple (cycTriple L) 0) (cycTriple (cycTriple L) 1))
    (hnot0 : (0 : E) ∉ convexHull ℝ (L 0)) : IsTrivial L := by
  have hz0 : (!₂[0, 0, 0] : E) = 0 := vec3_ext rfl rfl rfl
  have hcz : cycEquiv 0 = 0 := vec3_ext rfl rfl rfl
  rcases hn0 with ⟨c0, d0, a1, b1, h0a, h0b, h0c, hi0y, hi1y⟩
  rcases hn1 with ⟨c1, d1, a2, b2, h1a, h1b, h1c, hi1z, hi2z⟩
  rcases hn2 with ⟨c2, d2, a0, b0, h2a, h2b, h2c, hi2x, hi0x⟩
  have hnot_cyc : ∀ {S : Set E}, (0 : E) ∉ convexHull ℝ S →
      (0 : E) ∉ convexHull ℝ (cycEquiv '' S) := fun hn hm => by
    rw [← affineEquiv_convexHull] at hm
    rcases hm with ⟨p, hp, hp0⟩
    exact hn (cycEquiv.injective (hp0.trans hcz.symm) ▸ hp)
  have hnot2 : (0 : E) ∉ convexHull ℝ (L 2) := fun hm => by
    have h0in := (Set.ext_iff.mp hi2x.2.1 0).mp (by
      change !₂[0, 0, 0] ∈ convexHull ℝ (cycEquiv '' (cycEquiv '' L 2))
      rw [hz0, ← affineEquiv_convexHull, ← affineEquiv_convexHull]
      exact ⟨0, ⟨0, hm, hcz⟩, hcz⟩)
    rw [Set.mem_Icc] at h0in
    exact hnot_cyc (hnot_cyc hnot0) (hz0 ▸ (Set.ext_iff.mp hi0x.2.1 0).mpr ⟨h2a.le.trans h0in.1, h0in.2.trans h2c.le⟩)
  have hnot1 : (0 : E) ∉ convexHull ℝ (L 1) := fun hm => by
    have h0in := (Set.ext_iff.mp hi1z.2.1 0).mp (by
      change !₂[0, 0, 0] ∈ convexHull ℝ (cycEquiv '' L 1)
      rw [hz0, ← affineEquiv_convexHull]; exact ⟨0, hm, hcz⟩)
    rw [Set.mem_Icc] at h0in
    exact hnot_cyc hnot2 (hz0 ▸ (Set.ext_iff.mp hi2z.2.1 0).mpr ⟨h1a.le.trans h0in.1, h0in.2.trans h1c.le⟩)
  have ha1_ne : 0 ∉ Set.Icc a1 b1 := fun k => hnot1 (hz0 ▸ (Set.ext_iff.mp hi1y.2.1 0).mpr k)
  have ha2_ne : 0 ∉ Set.Icc a2 b2 := fun k =>
    hnot_cyc hnot2 (hz0 ▸ (Set.ext_iff.mp hi2z.2.1 0).mpr k)
  have ha0_ne : 0 ∉ Set.Icc a0 b0 := fun k =>
    hnot_cyc (hnot_cyc hnot0) (hz0 ▸ (Set.ext_iff.mp hi0x.2.1 0).mpr k)
  have hside : ∀ {a b : ℝ}, 0 ∉ Set.Icc a b → 0 < a ∨ b < 0 := fun hn => by
    by_contra hnb; rcases not_or.mp hnb with ⟨k1, k2⟩
    exact hn ⟨le_of_not_gt k1, le_of_not_gt k2⟩
  set s0 : ℝ := if 0 < a0 then 1 else -1
  set s1 : ℝ := if 0 < a1 then 1 else -1
  set s2 : ℝ := if 0 < a2 then 1 else -1
  have hs0 : s0 = 1 ∨ s0 = -1 := by
    by_cases hk : 0 < a0; · exact Or.inl (if_pos hk)
    · exact Or.inr (if_neg hk)
  have hs1 : s1 = 1 ∨ s1 = -1 := by
    by_cases hk : 0 < a1; · exact Or.inl (if_pos hk)
    · exact Or.inr (if_neg hk)
  have hs2 : s2 = 1 ∨ s2 = -1 := by
    by_cases hk : 0 < a2; · exact Or.inl (if_pos hk)
    · exact Or.inr (if_neg hk)
  have hnz0 : s0 ≠ 0 := by rcases hs0 with e | e <;> simp [e]
  have hnz1 : s1 ≠ 0 := by rcases hs1 with e | e <;> simp [e]
  have hnz2 : s2 ≠ 0 := by rcases hs2 with e | e <;> simp [e]
  let Φ := diagEquiv s0 s1 s2 hnz0 hnz1 hnz2
  let M : Fin 3 → Set E := fun i => Φ '' L i
  have hdoff : ∀ {S : Set E} {u0 u1 u2 : ℝ} (k0 : u0 ≠ 0) (k1 : u1 ≠ 0) (k2 : u2 ≠ 0),
      OffAxes0 S → OffAxes0 (diagEquiv u0 u1 u2 k0 k1 k2 '' S) := by
    rintro S u0 u1 u2 k0 k1 k2 ⟨A, B, C, hA, rfl, az, bz, cz, ax, bx, cx, ay, by', cy, n0⟩
    let D := diagEquiv u0 u1 u2 k0 k1 k2
    have hDz : D 0 = 0 := by refine vec3_ext ?_ ?_ ?_ <;> simp [D, diagEquiv]
    refine ⟨D A, D B, D C, affineEquiv_affIndep3 D hA, affineEquiv_outline D A B C,
      by simp [D, diagEquiv, az], by simp [D, diagEquiv, bz], by simp [D, diagEquiv, cz],
      mul_ne_zero k0 ax, mul_ne_zero k0 bx, mul_ne_zero k0 cx,
      mul_ne_zero k1 ay, mul_ne_zero k1 by', mul_ne_zero k1 cy, ?_⟩
    rintro ⟨p, hp, hp0⟩; exact n0 (D.injective (hp0.trans hDz.symm) ▸ hp)
  have hcyc1_eq : ∀ S : Set E, cycEquiv '' (Φ '' S) =
      diagEquiv s1 s2 s0 hnz1 hnz2 hnz0 '' (cycEquiv '' S) := fun S => by
    refine Set.ext fun p => ?_; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, vec3_ext rfl rfl rfl⟩,
      by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, vec3_ext rfl rfl rfl⟩⟩
  have hcyc2_eq : ∀ S : Set E, cycEquiv '' (cycEquiv '' (Φ '' S)) =
      diagEquiv s2 s0 s1 hnz2 hnz0 hnz1 '' (cycEquiv '' (cycEquiv '' S)) := fun S => by
    refine Set.ext fun p => ?_; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
              exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, vec3_ext rfl rfl rfl⟩,
      by rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
         exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, vec3_ext rfl rfl rfl⟩⟩
  have hMgp : CoordGenPos M := by
    refine ⟨⟨affineEquiv_isTriangleSet Φ h.1.1, ?_, ?_, ?_⟩,
      hdoff hnz0 hnz1 hnz2 h.2.1,
      by change OffAxes0 (cycEquiv '' (Φ '' L 1)); rw [hcyc1_eq]; exact hdoff hnz1 hnz2 hnz0 h.2.2.1,
      by change OffAxes0 (cycEquiv '' (cycEquiv '' (Φ '' L 2))); rw [hcyc2_eq]
         exact hdoff hnz2 hnz0 hnz1 h.2.2.2⟩
    · rintro _ ⟨p, hp, rfl⟩; simp [Φ, diagEquiv, h.1.2.1 p hp]
    · rintro _ ⟨p, hp, rfl⟩; simp [Φ, diagEquiv, h.1.2.2.1 p hp]
    · rintro _ ⟨p, hp, rfl⟩; simp [Φ, diagEquiv, h.1.2.2.2 p hp]
  have hord : ∀ {a c d b : ℝ}, a < c → c < d → d < b → (0 < a ∨ b < 0) →
      let s : ℝ := if 0 < a then 1 else -1
      0 < (if s = 1 then a else -b) ∧
        (if s = 1 then a else -b) < (if s = 1 then c else -d) ∧
        (if s = 1 then c else -d) < (if s = 1 then d else -c) ∧
        (if s = 1 then d else -c) < (if s = 1 then b else -a) := by
    intro a c d b k1 k2 k3 hs'
    rcases hs' with ha | hb
    · simp [ha, k1, k2, k3]
    · have hna : ¬ 0 < a := not_lt.mpr (k1.trans (k2.trans (k3.trans hb))).le
      have hne : (-1 : ℝ) ≠ 1 := (lt_trans neg_one_lt_zero' zero_lt_one).ne
      simp only [hna, ↓reduceIte, hne]
      exact ⟨neg_pos.mpr hb, neg_lt_neg k3, neg_lt_neg k2, neg_lt_neg k1⟩
  have hMtriv : IsTrivial M := pos_cycle_isTrivial hMgp
    (hord h0a h0b h0c (hside ha1_ne))
    (hord h1a h1b h1c (hside ha2_ne))
    (hord h2a h2b h2c (hside ha0_ne))
    (diag_axisInterval hnz0 hnz1 hnz2 hs1 hi0y)
    (diag_axisInterval hnz0 hnz1 hnz2 hs1 hi1y)
    (by change AxisInterval (cycEquiv '' (Φ '' L 1)) _ _; rw [hcyc1_eq]
        exact diag_axisInterval hnz1 hnz2 hnz0 hs2 hi1z)
    (by change AxisInterval (cycEquiv '' (Φ '' L 2)) _ _; rw [hcyc1_eq]
        exact diag_axisInterval hnz1 hnz2 hnz0 hs2 hi2z)
    (by change AxisInterval (cycEquiv '' (cycEquiv '' (Φ '' L 2))) _ _; rw [hcyc2_eq]
        exact diag_axisInterval hnz2 hnz0 hnz1 hs0 hi2x)
    (by change AxisInterval (cycEquiv '' (cycEquiv '' (Φ '' L 0))) _ _; rw [hcyc2_eq]
        exact diag_axisInterval hnz2 hnz0 hnz1 hs0 hi0x)
  have hback := affineEquiv_isTrivial Φ.symm hMtriv
  have hMe : (fun i => Φ.symm '' M i) = L := by funext i; refine Set.ext fun p => ?_; simp [M]
  rwa [hMe] at hback

-- ============================================================================
-- Section 5: Concurrent Borromean normalization, Aff_3(R) invariance of TB,
-- and proof of Conjecture 6(a)
-- ============================================================================

private noncomputable def stdTri0 (R h : ℝ) : Set E :=
  outline !₂[R, 0, 0] !₂[-R, h, 0] !₂[-R, -h, 0]

private theorem stdTri0_affIndep {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    AffineIndependent ℝ ![(!₂[R, 0, 0] : E), !₂[-R, h, 0], !₂[-R, -h, 0]] :=
  zplane_affIndep (by simp; nlinarith)

private theorem stdTri0_z {R h : ℝ} : ∀ p ∈ stdTri0 R h, p 2 = 0 := fun p hp =>
  coord_convexHull_zero (S := {(!₂[R, 0, 0] : E), !₂[-R, h, 0], !₂[-R, -h, 0]})
    (by rintro q (rfl | rfl | rfl) <;> rfl) p
    (outline_subset_convexHull _ _ _ hp)

private theorem stdTri0_axes {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    {y : ℝ | !₂[0, y, 0] ∈ stdTri0 R h} = {-h / 2, h / 2} ∧
      {x : ℝ | !₂[x, 0, 0] ∈ stdTri0 R h} = {-R, R} := by
  refine ⟨Set.ext fun y => ?_, Set.ext fun x => ?_⟩
  · constructor
    · rintro ((⟨a, b, _, _, hs, hq⟩ | ⟨a, b, _, _, hs, hq⟩) | ⟨a, b, _, _, hs, hq⟩)
      · have hx : a * R + b * (-R) = 0 := by simpa using congrArg (fun p : E => p 0) hq
        have hy : b * h = y := by simpa using congrArg (fun p : E => p 1) hq
        have hb : b = 1 / 2 := by nlinarith
        exact Or.inr (Set.mem_singleton_iff.mpr (by rw [← hy, hb]; ring))
      · have hx : (a + b) * (-R) = 0 := by
          have := congrArg (fun p : E => p 0) hq; simp at this; linarith
        rw [hs, one_mul] at hx; linarith
      · have hx : a * (-R) + b * R = 0 := by simpa using congrArg (fun p : E => p 0) hq
        have hy : a * (-h) = y := by simpa using congrArg (fun p : E => p 1) hq
        have ha : a = 1 / 2 := by nlinarith
        exact Or.inl (by rw [← hy, ha]; ring)
    · rintro (rfl | rfl)
      · exact Or.inr ⟨1 / 2, 1 / 2, half_pos_one.le, half_pos_one.le, add_halves (1 : ℝ), by
          refine vec3_ext ?_ ?_ ?_ <;> (simp; try ring)⟩
      · exact Or.inl (Or.inl ⟨1 / 2, 1 / 2, half_pos_one.le, half_pos_one.le, add_halves (1 : ℝ), by
          refine vec3_ext ?_ ?_ ?_ <;> (simp; try ring)⟩)
  · constructor
    · rintro ((⟨a, b, _, _, hs, hq⟩ | ⟨a, b, _, _, hs, hq⟩) | ⟨a, b, _, _, hs, hq⟩)
      · have hy : b * h = 0 := by simpa using congrArg (fun p : E => p 1) hq
        have hb0 : b = 0 := (mul_eq_zero.mp hy).resolve_right hh.ne'
        have hx : a * R = x := by simpa [hb0] using congrArg (fun p : E => p 0) hq
        exact Or.inr (Set.mem_singleton_iff.mpr (by rw [← hx, show a = 1 by linarith, one_mul]))
      · have hx : (a + b) * (-R) = x := by
          have := congrArg (fun p : E => p 0) hq; simp at this; linarith
        rw [hs, one_mul] at hx; exact Or.inl hx.symm
      · have hy : a * (-h) = 0 := by simpa using congrArg (fun p : E => p 1) hq
        have ha0 : a = 0 := by nlinarith
        have hx : b * R = x := by simpa [ha0] using congrArg (fun p : E => p 0) hq
        exact Or.inr (Set.mem_singleton_iff.mpr (by rw [← hx, show b = 1 by linarith, one_mul]))
    · rintro (rfl | rfl)
      · exact Or.inl (Or.inr ⟨1 / 2, 1 / 2, half_pos_one.le, half_pos_one.le, add_halves (1 : ℝ), by
          refine vec3_ext ?_ ?_ ?_ <;> (simp; try ring)⟩)
      · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))

private theorem hz3_zplane {X Y Z : E} (hX : X 2 = 0) (hY : Y 2 = 0) (hZ : Z 2 = 0) :
    ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p 2 = 0 :=
  coord_convexHull_zero (k := 2) fun q hq => by
    rcases hq with rfl | rfl | rfl; exacts [hX, hY, hZ]

private theorem zplane_miss1_bd {L : Fin 3 → Set E} (hcp : CoordPlanes L) {a1 b1 h : ℝ}
    (hha : a1 < -h) (hhb : h < b1) (hout1y : {y : ℝ | !₂[0, y, 0] ∈ L 1} = {a1, b1})
    {X Y Z : E} (hX : X 2 = 0) (hY : Y 2 = 0) (hZ : Z 2 = 0)
    (bX : |X 1| ≤ h) (bY : |Y 1| ≤ h) (bZ : |Z 1| ≤ h) :
    ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ L 1 := by
  intro p hp hp1
  have hpe : p = !₂[0, p 1, 0] := vec3_ext (hcp.2.2.1 p hp1) rfl (hz3_zplane hX hY hZ p hp)
  rcases (mem_convexHull3_iff X Y Z p).mp hp with ⟨u, v, w, hu, hv, hw, hs, hq⟩
  have hye : u * X 1 + v * Y 1 + w * Z 1 = p 1 := by
    simpa using (congrArg (fun q : E => q 1) hq).symm
  rw [abs_le] at bX bY bZ
  have hlo : (u + v + w) * (-h) ≤ p 1 := by rw [← hye]; nlinarith
  have hhi : p 1 ≤ (u + v + w) * h := by rw [← hye]; nlinarith
  rw [hs, one_mul] at hlo hhi
  have hm := (Set.ext_iff.mp hout1y (p 1)).mp (hpe ▸ hp1)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with e | e <;> (change p 1 = _ at e; linarith)

private theorem zplane_miss2_of {L : Fin 3 → Set E} (hcp : CoordPlanes L) {c2 d2 : ℝ}
    (hcd : c2 < d2) (hout2x : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2})
    {X Y Z : E} (hX : X 2 = 0) (hY : Y 2 = 0) (hZ : Z 2 = 0)
    (hx : ∀ x : ℝ, !₂[x, 0, 0] ∈ convexHull ℝ ({X, Y, Z} : Set E) → x < c2 ∨ d2 < x) :
    ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ L 2 := by
  intro p hp hp2
  have hpe : p = !₂[p 0, 0, 0] := vec3_ext rfl (hcp.2.2.2 p hp2) (hz3_zplane hX hY hZ p hp)
  have hk := hx (p 0) (hpe ▸ hp)
  have hm := (Set.ext_iff.mp hout2x (p 0)).mp (hpe ▸ hp2)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with e | e <;> (change p 0 = _ at e; rcases hk with k | k <;> linarith)

private theorem zplane_miss_left {L : Fin 3 → Set E} (hcp : CoordPlanes L) {c2 d2 : ℝ}
    (hc2n : c2 < 0) (hd2p : 0 < d2) (hout2x : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2})
    {X Y Z : E} (hX : X 2 = 0) (hY : Y 2 = 0) (hZ : Z 2 = 0)
    (bX : X 0 < c2) (bY : Y 0 < c2) (bZ : Z 0 < c2) :
    ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ L 1 ∧ p ∉ L 2 := by
  intro p hp
  rcases (mem_convexHull3_iff X Y Z p).mp hp with ⟨u, v, w, hu, hv, hw, hs, hq⟩
  have hxe : u * X 0 + v * Y 0 + w * Z 0 = p 0 := by
    simpa using (congrArg (fun q : E => q 0) hq).symm
  have hlt : p 0 < c2 := hxe ▸ add3_lt hu hv hw hs bX bY bZ
  exact ⟨fun hp1 => by linarith [hcp.2.2.1 p hp1], fun hp2 => by
    have hpe : p = !₂[p 0, 0, 0] := vec3_ext rfl (hcp.2.2.2 p hp2) (hz3_zplane hX hY hZ p hp)
    have hm := (Set.ext_iff.mp hout2x (p 0)).mp (hpe ▸ hp2)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with e | e <;> (change p 0 = _ at e; linarith)⟩

private theorem zplane_miss2_sameY {L : Fin 3 → Set E} (hcp : CoordPlanes L) {c2 d2 : ℝ}
    (hcd : c2 < d2) (hout2x : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2})
    {P X Y : E} (hPz : P 2 = 0) (hPy : P 1 = 0) (hPx : d2 < P 0)
    (hXz : X 2 = 0) (hYz : Y 2 = 0) (hXY : 0 < X 1 * Y 1) :
    ∀ p ∈ convexHull ℝ ({P, X, Y} : Set E), p ∉ L 2 :=
  zplane_miss2_of hcp hcd hout2x hPz hXz hYz fun x hx => Or.inr (by
    rcases (mem_convexHull3_iff P X Y !₂[x, 0, 0]).mp hx with ⟨u, v, w, _, hv, hw, hs, hq⟩
    have hy : v * X 1 + w * Y 1 = 0 := by simpa [hPy] using (congrArg (fun q : E => q 1) hq).symm
    have hid : (v * X 1 + w * Y 1) * X 1 = v * X 1 ^ 2 + w * (X 1 * Y 1) := by ring
    rw [hy, zero_mul] at hid
    have hw0 : w = 0 := by nlinarith [sq_nonneg (X 1)]
    have hX1 : X 1 ≠ 0 := fun k => by simp [k] at hXY
    rw [hw0, zero_mul, add_zero] at hy
    have hv0 : v = 0 := (mul_eq_zero.mp hy).resolve_right hX1
    have hxe : x = P 0 := by
      have := congrArg (fun q : E => q 0) hq
      simpa [hv0, hw0, show u = 1 by linarith] using this
    linarith)

private theorem normalize0_expand_std {L : Fin 3 → Set E} (hcp : CoordPlanes L)
    {a1 b1 c2 d2 b0 R h : ℝ} {B1 C1 : E}
    (hPhiB1C1 : AffineIndependent ℝ ![(!₂[b0, 0, 0] : E), B1, C1])
    (hL0 : L 0 = outline !₂[b0, 0, 0] B1 C1)
    (hB1z : B1 2 = 0) (hC1z : C1 2 = 0)
    (hB1x : B1 0 < c2) (hC1x : C1 0 < c2)
    (hB1y_bd : |B1 1| ≤ h) (hC1y_bd : |C1 1| ≤ h)
    (hB1C1mul : B1 1 * C1 1 < 0)
    (hha : a1 < -h) (hhb : h < b1) (hh0 : 0 < h)
    (hc2n : c2 < 0) (hd2p : 0 < d2) (hd2b0 : d2 < b0) (hRb : b0 < R) (hRa : -R < c2)
    (hout1y : {y : ℝ | !₂[0, y, 0] ∈ L 1} = {a1, b1})
    (hout2x : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2}) :
    CombIsotopic L (Function.update L 0 (stdTri0 R h)) ∧
      IsTriangleSet (Function.update L 0 (stdTri0 R h)) := by
  set Phi : E := !₂[b0, 0, 0]
  set AR : E := !₂[R, 0, 0]
  have hcd : c2 < d2 := hc2n.trans hd2p
  have hd2R : d2 < R := hd2b0.trans hRb
  have hB1ne : B1 1 ≠ 0 := fun k => by simp [k] at hB1C1mul
  have hC1ne : C1 1 ≠ 0 := fun k => by simp [k] at hB1C1mul
  have h0bd : |(0 : ℝ)| ≤ h := by simpa using hh0.le
  have hB1C1AR : AffineIndependent ℝ ![B1, C1, AR] := zplane_affIndep (by
    have h1 : B1 0 - R < 0 := sub_neg.mpr (hB1x.trans (hc2n.trans (hd2p.trans hd2R)))
    have h2 : C1 0 - R < 0 := sub_neg.mpr (hC1x.trans (hc2n.trans (hd2p.trans hd2R)))
    change (C1 0 - B1 0) * (0 - B1 1) - (C1 1 - B1 1) * (R - B1 0) ≠ 0
    rcases lt_or_gt_of_ne hB1ne with hb | hb
    · have hc : 0 < C1 1 := by
        by_contra k; have k := le_of_not_gt k; linarith [mul_nonneg_of_nonpos_of_nonpos hb.le k]
      nlinarith
    · have hc : C1 1 < 0 := by by_contra k; have k := le_of_not_gt k; linarith [mul_nonneg hb.le k]
      nlinarith)
  have hPhiR : ∀ {W : E}, W 2 = 0 → W 1 ≠ 0 →
      ∀ p ∈ convexHull ℝ ({W, Phi, AR} : Set E), p ∉ L 2 := by
    intro W hWz hWy
    exact zplane_miss2_of hcp hcd hout2x hWz rfl rfl fun x hx => Or.inr (by
      rcases (mem_convexHull3_iff W Phi AR !₂[x, 0, 0]).mp hx with ⟨u, v, w, _, hv, hw, hs, hq⟩
      have hy : u * W 1 = 0 := by simpa [Phi, AR] using (congrArg (fun q : E => q 1) hq).symm
      have hu0 : u = 0 := (mul_eq_zero.mp hy).resolve_right hWy
      have hxe : v * b0 + w * R = x := by
        simpa [Phi, AR, hu0] using (congrArg (fun q : E => q 0) hq).symm
      nlinarith)
  have hmv4 := move0_step hcp.1 (affIndep3_perm hPhiB1C1).2.2.1
    (hL0.trans ((outline_perm Phi B1 C1).2.2.1).symm) hB1C1AR
    (by rintro p (hp | hp)
        · exact zplane_miss1_bd hcp hha hhb hout1y hB1z rfl rfl hB1y_bd h0bd h0bd p hp
        · exact zplane_miss1_bd hcp hha hhb hout1y hC1z rfl rfl hC1y_bd h0bd h0bd p hp)
    (by rintro p (hp | hp); exacts [hPhiR hB1z hB1ne p hp, hPhiR hC1z hC1ne p hp])
  set L4 := Function.update L 0 (outline B1 C1 AR)
  have hcp4 : CoordPlanes L4 := ⟨hmv4.2,
    fun p hp => hz3_zplane hB1z hC1z rfl p (outline_subset_convexHull B1 C1 AR (by simpa [L4] using hp)),
    by simpa [L4] using hcp.2.2.1, by simpa [L4] using hcp.2.2.2⟩
  have h1y4 : {y : ℝ | !₂[0, y, 0] ∈ L4 1} = {a1, b1} := hout1y
  have h2x4 : {x : ℝ | !₂[x, 0, 0] ∈ L4 2} = {c2, d2} := hout2x
  obtain ⟨sg, hsg_abs, hsg_B1, hsg_C1, hsg_std⟩ :
      ∃ sg : ℝ, |sg| = 1 ∧ 0 < B1 1 * (sg * h) ∧ 0 < C1 1 * (-sg * h) ∧
        outline AR !₂[-R, sg * h, 0] !₂[-R, -sg * h, 0] = stdTri0 R h := by
    rcases lt_or_gt_of_ne hB1ne with hn | hp
    · have hc : 0 < C1 1 := by
        by_contra k; have k := le_of_not_gt k; linarith [mul_nonneg_of_nonpos_of_nonpos hn.le k]
      refine ⟨-1, by rw [abs_neg, abs_one], by nlinarith, by nlinarith, ?_⟩
      simp only [neg_one_mul, neg_neg, one_mul, stdTri0, AR]; exact (outline_perm _ _ _).1
    · have hc : C1 1 < 0 := by by_contra k; have k := le_of_not_gt k; linarith [mul_nonneg hp.le k]
      refine ⟨1, abs_one, by nlinarith, by nlinarith, ?_⟩
      simp only [one_mul, neg_one_mul, stdTri0, AR]
  set B2 : E := !₂[-R, sg * h, 0]
  set C2 : E := !₂[-R, -sg * h, 0]
  have hB2bd : |B2 1| ≤ h := by change |sg * h| ≤ h; rw [abs_mul, hsg_abs, one_mul, abs_of_pos hh0]
  have hC2bd : |C2 1| ≤ h := by
    change |-sg * h| ≤ h; rw [abs_mul, abs_neg, hsg_abs, one_mul, abs_of_pos hh0]
  have hC1ARB2 : AffineIndependent ℝ ![C1, AR, B2] := zplane_affIndep (by
    change (R - C1 0) * (sg * h - C1 1) - (0 - C1 1) * (-R - C1 0) ≠ 0
    have h1 : C1 0 - R < 0 := sub_neg.mpr (hC1x.trans (hc2n.trans (hd2p.trans hd2R)))
    have h2 : -R - R < 0 := sub_neg.mpr (lt_trans (neg_neg_of_pos (hd2p.trans hd2R)) (hd2p.trans hd2R))
    have hne0 : C1 1 * (sg * h) < 0 := by linarith
    by_cases hsp : 0 < sg * h
    · have hc : C1 1 < 0 := by by_contra k; have k := le_of_not_gt k; linarith [mul_nonneg k hsp.le]
      nlinarith
    · have hsn : sg * h < 0 := lt_of_le_of_ne (le_of_not_gt hsp) fun k => by rw [k, mul_zero] at hsg_B1; exact lt_irrefl 0 hsg_B1
      have hc : 0 < C1 1 := by
        by_contra k; have k := le_of_not_gt k; linarith [mul_nonneg_of_nonpos_of_nonpos k hsn.le]
      nlinarith)
  have hmv5 : CombIsotopic L4 (Function.update L 0 (outline C1 AR B2)) ∧
      IsTriangleSet (Function.update L 0 (outline C1 AR B2)) := by
    have hm := move0_step hmv4.2 (affIndep3_perm hB1C1AR).2.2.1
      (by simp [L4, (outline_perm B1 C1 AR).2.2.1]) hC1ARB2
      (by rintro p (hp | hp)
          · exact (zplane_miss_left hcp4 hc2n hd2p h2x4 hC1z hB1z rfl hC1x hB1x hRa p hp).1
          · exact zplane_miss1_bd hcp4 hha hhb h1y4 rfl hB1z rfl h0bd hB1y_bd hB2bd p hp)
      (by rintro p (hp | hp)
          · exact (zplane_miss_left hcp4 hc2n hd2p h2x4 hC1z hB1z rfl hC1x hB1x hRa p hp).2
          · exact zplane_miss2_sameY hcp4 hcd h2x4 rfl rfl hd2R hB1z rfl hsg_B1 p hp)
    simpa only [L4, Function.update_idem] using hm
  set L5 := Function.update L 0 (outline C1 AR B2)
  have hcp5 : CoordPlanes L5 := ⟨hmv5.2,
    fun p hp => hz3_zplane hC1z rfl rfl p (outline_subset_convexHull C1 AR B2 (by simpa [L5] using hp)),
    by simpa [L5] using hcp.2.2.1, by simpa [L5] using hcp.2.2.2⟩
  have hARB2C2 : AffineIndependent ℝ ![AR, B2, C2] := zplane_affIndep (by
    change (-R - R) * (-sg * h - 0) - (sg * h - 0) * (-R - R) ≠ 0
    have hsg0 : sg ≠ 0 := fun k => by simp [k] at hsg_abs
    have hR0 : R ≠ 0 := (hd2p.trans hd2R).ne'
    have : (-R - R) * (-sg * h - 0) - (sg * h - 0) * (-R - R) = 4 * R * sg * h := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero real_four_pos.ne' hR0) hsg0) hh0.ne')
  have hmv6 : CombIsotopic L5 (Function.update L 0 (stdTri0 R h)) ∧
      IsTriangleSet (Function.update L 0 (stdTri0 R h)) := by
    have hm := move0_step hmv5.2 (affIndep3_perm hC1ARB2).2.2.1
      (by simp [L5, (outline_perm C1 AR B2).2.2.1]) hARB2C2
      (by rintro p (hp | hp)
          · exact zplane_miss1_bd hcp5 hha hhb hout1y rfl hC1z rfl h0bd hC1y_bd hC2bd p hp
          · exact (zplane_miss_left hcp5 hc2n hd2p hout2x rfl hC1z rfl hRa hC1x hRa p hp).1)
      (by rintro p (hp | hp)
          · exact zplane_miss2_sameY hcp5 hcd hout2x rfl rfl hd2R hC1z rfl hsg_C1 p hp
          · exact (zplane_miss_left hcp5 hc2n hd2p hout2x rfl hC1z rfl hRa hC1x hRa p hp).2)
    rw [hsg_std] at hm; simpa only [L5, Function.update_idem] using hm
  exact ⟨combIsotopic_trans hmv4.1 (combIsotopic_trans hmv5.1 hmv6.1), hmv6.2⟩

private theorem exists_slide_param {a0 c2 h : ℝ} (hac : a0 < c2) (hh0 : 0 < h) (bx by' : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) * a0 + t * bx < c2 ∧ |t * by'| ≤ h := by
  set t := min (1 / 2 : ℝ) (min ((c2 - a0) / (2 * (|bx - a0| + 1))) (h / (|by'| + 1)))
  have hd1 : 0 < |bx - a0| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hd2 : 0 < |by'| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have ht0 : 0 < t := lt_min half_pos_one
    (lt_min (div_pos (sub_pos.mpr hac) (mul_pos zero_lt_two hd1)) (div_pos hh0 hd2))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt half_lt_one'
  have hx1 : t ≤ (c2 - a0) / (2 * (|bx - a0| + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htx : t * (bx - a0) < c2 - a0 := calc
    t * (bx - a0) ≤ t * |bx - a0| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
    _ ≤ (c2 - a0) / (2 * (|bx - a0| + 1)) * |bx - a0| :=
        mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
    _ < (c2 - a0) / (2 * (|bx - a0| + 1)) * (|bx - a0| + 1) :=
        mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) (div_pos (sub_pos.mpr hac) (mul_pos zero_lt_two hd1))
    _ = (c2 - a0) / 2 := half_div_mul_cancel _ _ hd1.ne'
    _ < c2 - a0 := half_lt_self (sub_pos.mpr hac)
  have hy1 : t ≤ h / (|by'| + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hty : |t * by'| ≤ h := by
    rw [abs_mul, abs_of_pos ht0]
    calc t * |by'| ≤ h / (|by'| + 1) * |by'| := mul_le_mul_of_nonneg_right hy1 (abs_nonneg _)
      _ ≤ h / (|by'| + 1) * (|by'| + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (div_pos hh0 hd2).le
      _ = h := div_mul_cancel₀ h hd2.ne'
  exact ⟨t, ht0, ht1, by linarith, hty⟩

private theorem slide_vertex_toward_xint {L : Fin 3 → Set E} (hcp : CoordPlanes L)
    {c0 d0 a1 b1 c2 d2 a0 b0 h : ℝ} {U W : E}
    (hy_ord : a1 < c0 ∧ d0 < b1) (hx_ord : a0 < c2 ∧ c2 < d2 ∧ d2 < b0) (hh0 : 0 < h)
    (hch0y : {y : ℝ | !₂[0, y, 0] ∈ convexHull ℝ (L 0)} = Set.Icc c0 d0)
    (hout1y : {y : ℝ | !₂[0, y, 0] ∈ L 1} = {a1, b1})
    (hout2x : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2})
    (hUz : U 2 = 0) (hWz : W 2 = 0) (hUWmul : U 1 * W 1 < 0)
    (hUch : U ∈ convexHull ℝ (L 0)) (hWch : W ∈ convexHull ℝ (L 0))
    (hPhich : !₂[b0, 0, 0] ∈ convexHull ℝ (L 0))
    (hseg0 : !₂[a0, 0, 0] ∈ segment ℝ U W)
    (hcur : IsTriangleSet (Function.update L 0 (outline U W !₂[b0, 0, 0])))
    (hind : AffineIndependent ℝ ![U, W, !₂[b0, 0, 0]]) :
    ∃ U1 : E, U1 2 = 0 ∧ U1 ∈ convexHull ℝ (L 0) ∧ U1 0 < c2 ∧ |U1 1| ≤ h ∧
      0 < U 1 * U1 1 ∧ U1 1 * W 1 < 0 ∧ !₂[a0, 0, 0] ∈ segment ℝ U1 W ∧
      AffineIndependent ℝ ![W, !₂[b0, 0, 0], U1] ∧
      CombIsotopic (Function.update L 0 (outline U W !₂[b0, 0, 0]))
        (Function.update L 0 (outline W !₂[b0, 0, 0] U1)) ∧
      IsTriangleSet (Function.update L 0 (outline W !₂[b0, 0, 0] U1)) := by
  set Phi : E := !₂[b0, 0, 0]
  set Plo : E := !₂[a0, 0, 0]
  have hUne : U 1 ≠ 0 := fun k => by simp [k] at hUWmul
  have hPloch : Plo ∈ convexHull ℝ (L 0) :=
    (convex_convexHull ℝ _).segment_subset hUch hWch hseg0
  obtain ⟨t, ht0, ht1, htx, hty⟩ := exists_slide_param hx_ord.1 hh0 (U 0) (U 1)
  set U1 : E := (1 - t) • Plo + t • U
  have hU1z : U1 2 = 0 := by change (1 - t) * 0 + t * U 2 = 0; rw [hUz]; ring
  have hU1ch : U1 ∈ convexHull ℝ (L 0) :=
    convex_convexHull ℝ _ hPloch hUch (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  have hU1seg : U1 ∈ segment ℝ U W :=
    (convex_segment U W).segment_subset hseg0 (left_mem_segment ℝ U W)
      ⟨1 - t, t, sub_nonneg.mpr ht1.le, ht0.le, sub_add_cancel 1 t, rfl⟩
  have hU1bd : |U1 1| ≤ h := by
    have hye : U1 1 = t * U 1 := by change (1 - t) * 0 + t * U 1 = _; ring
    rwa [hye]
  have hU1sgn : 0 < U 1 * U1 1 := by
    have he : U 1 * U1 1 = t * U 1 ^ 2 := by change U 1 * ((1 - t) * 0 + t * U 1) = _; ring
    rw [he]; exact mul_pos ht0 (sq_pos_of_ne_zero hUne)
  have hU1Wmul : U1 1 * W 1 < 0 := by
    have he : U1 1 * W 1 = t * (U 1 * W 1) := by
      change ((1 - t) * 0 + t * U 1) * W 1 = _; ring
    rw [he]; exact mul_neg_of_pos_of_neg ht0 hUWmul
  have hU1Wseg : Plo ∈ segment ℝ U1 W := by
    rcases hseg0 with ⟨u, v, hu, hv, hs, hq⟩
    set d := t + u * (1 - t)
    have hd : 0 < d := add_pos_of_pos_of_nonneg ht0 (mul_nonneg hu (sub_nonneg.mpr ht1.le))
    have hsum : u + t * v = d := by dsimp only [d]; rw [eq_sub_of_add_eq' hs]; ring
    refine ⟨u / d, t * v / d, div_nonneg hu hd.le, div_nonneg (mul_nonneg ht0.le hv) hd.le,
      by rw [← add_div, hsum, div_self hd.ne'], ?_⟩
    have hUW : (u / d * t) • U + (t * v / d) • W = (t / d) • Plo := by
      rw [← hq, smul_add, smul_smul, smul_smul]; congr 2 <;> ring
    have h1 : u / d * (1 - t) + t / d = 1 := by
      rw [div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hd.ne']; dsimp only [d]; ring
    calc (u / d) • U1 + (t * v / d) • W
        = (u / d * (1 - t)) • Plo + ((u / d * t) • U + (t * v / d) • W) := by
            simp only [U1, smul_add, smul_smul, add_assoc]
      _ = Plo := by rw [hUW, ← add_smul, h1, one_smul]
  have hWind : AffineIndependent ℝ ![W, Phi, U1] := zplane_affIndep (by
    have he : (Phi 0 - W 0) * (U1 1 - W 1) - (Phi 1 - W 1) * (U1 0 - W 0) =
        (b0 - a0) * (U1 1 - W 1) := by
      change (b0 - W 0) * (U1 1 - W 1) - (0 - W 1) * (U1 0 - W 0) = _
      linarith [seg_xint_eq hU1Wseg]
    rw [he]
    have hba : b0 - a0 ≠ 0 := sub_ne_zero.mpr (hx_ord.1.trans (hx_ord.2.1.trans hx_ord.2.2)).ne'
    exact mul_ne_zero hba fun k => by rw [sub_eq_zero.mp k] at hU1Wmul; nlinarith [sq_nonneg (W 1)])
  have hm1_ch : ∀ {X Y Z : E}, X ∈ convexHull ℝ (L 0) → Y ∈ convexHull ℝ (L 0) →
      Z ∈ convexHull ℝ (L 0) → ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ L 1 := by
    intro X Y Z hX hY hZ p hp hp1
    have hsub : p ∈ convexHull ℝ (L 0) := convexHull_min
      (fun q hq => by rcases hq with rfl | rfl | rfl; exacts [hX, hY, hZ])
      (convex_convexHull ℝ _) hp
    have hpe : p = !₂[0, p 1, 0] :=
      vec3_ext (hcp.2.2.1 p hp1) rfl (coord_convexHull_zero hcp.2.1 p hsub)
    have h0m : c0 ≤ p 1 ∧ p 1 ≤ d0 := Set.mem_Icc.mp ((Set.ext_iff.mp hch0y (p 1)).mp (hpe ▸ hsub))
    have h1m := (Set.ext_iff.mp hout1y (p 1)).mp (hpe ▸ hp1)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h1m
    rcases h1m with e | e <;> (change p 1 = _ at e; linarith)
  have hm := move0_step hcur (affIndep3_perm hind).2.2.1
    (by simp [(outline_perm U W Phi).2.2.1]) hWind
    (by rintro p (hp | hp); exacts [hm1_ch hWch hUch hU1ch p hp, hm1_ch hPhich hUch hU1ch p hp])
    (by rintro p (hp | hp)
        · refine zplane_miss2_of hcp hx_ord.2.1 hout2x hWz hUz hU1z (fun x hx => Or.inl ?_) p hp
          have hs : !₂[x, 0, 0] ∈ segment ℝ U W := convexHull_min
            (fun q hq => by
              rcases hq with rfl | rfl | rfl
              · exact right_mem_segment ℝ U q
              · exact left_mem_segment ℝ q W
              · exact hU1seg) (convex_segment U W) hx
          have hne : W 1 - U 1 ≠ 0 := fun k => by
            rw [sub_eq_zero.mp k] at hUWmul; nlinarith [sq_nonneg (W 1)]
          have : x = a0 := mul_right_cancel₀ hne ((seg_xint_eq hs).symm.trans (seg_xint_eq hseg0))
          linarith
        · exact zplane_miss2_sameY hcp hx_ord.2.1 hout2x rfl rfl hx_ord.2.2 hUz hU1z hU1sgn p hp)
  simp only [Function.update_idem] at hm
  exact ⟨U1, hU1z, hU1ch, htx, hU1bd, hU1sgn, hU1Wmul, hU1Wseg, hWind, hm.1, hm.2⟩

private theorem normalize0_to_stdTri0 {L : Fin 3 → Set E} (hcp : CoordPlanes L)
    (hoff0 : OffAxes0 (L 0)) {c0 d0 a1 b1 c2 d2 a0 b0 R h : ℝ}
    (hy_ord : a1 < c0 ∧ c0 < 0 ∧ 0 < d0 ∧ d0 < b1)
    (hx_ord : a0 < c2 ∧ c2 < 0 ∧ 0 < d2 ∧ d2 < b0)
    (hch0y : {y : ℝ | !₂[0, y, 0] ∈ convexHull ℝ (L 0)} = Set.Icc c0 d0)
    (hout1y : {y : ℝ | !₂[0, y, 0] ∈ L 1} = {a1, b1})
    (hout2x : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2})
    (hout0x : {x : ℝ | !₂[x, 0, 0] ∈ L 0} = {a0, b0})
    (hR : max b0 (-a0) < R) (hh0 : 0 < h) (hh1 : h < min (-a1) b1) :
    CombIsotopic L (Function.update L 0 (stdTri0 R h)) ∧
      CoordPlanes (Function.update L 0 (stdTri0 R h)) := by
  have hRb : b0 < R := (le_max_left _ _).trans_lt hR
  have hRa : -R < a0 := neg_lt.mp ((le_max_right b0 (-a0)).trans_lt hR)
  have hRpos : 0 < R := (hx_ord.2.2.1.trans hx_ord.2.2.2).trans hRb
  have hha : a1 < -h := lt_neg.mp (hh1.trans_le (min_le_left (-a1) b1))
  have hhb : h < b1 := hh1.trans_le (min_le_right _ _)
  have hcd : c2 < d2 := hx_ord.2.1.trans hx_ord.2.2.1
  have hm1_ch : ∀ {X Y Z : E}, X ∈ convexHull ℝ (L 0) → Y ∈ convexHull ℝ (L 0) →
      Z ∈ convexHull ℝ (L 0) → ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ L 1 := by
    intro X Y Z hX hY hZ p hp hp1
    have hsub : p ∈ convexHull ℝ (L 0) := convexHull_min
      (fun q hq => by rcases hq with rfl | rfl | rfl; exacts [hX, hY, hZ])
      (convex_convexHull ℝ _) hp
    have hpe : p = !₂[0, p 1, 0] :=
      vec3_ext (hcp.2.2.1 p hp1) rfl (coord_convexHull_zero hcp.2.1 p hsub)
    have h0m : c0 ≤ p 1 ∧ p 1 ≤ d0 := Set.mem_Icc.mp ((Set.ext_iff.mp hch0y (p 1)).mp (hpe ▸ hsub))
    have h1m := (Set.ext_iff.mp hout1y (p 1)).mp (hpe ▸ hp1)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h1m
    rcases h1m with e | e <;> (change p 1 = _ at e; linarith)
  have hm2 : ∀ {X Y Z : E}, X 2 = 0 → Y 2 = 0 → Z 2 = 0 →
      (∀ x : ℝ, !₂[x, 0, 0] ∈ convexHull ℝ ({X, Y, Z} : Set E) → x < c2 ∨ d2 < x) →
      ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ L 2 :=
    fun hX hY hZ hx => zplane_miss2_of hcp hcd hout2x hX hY hZ hx
  have hm2_sameY : ∀ {P X Y : E}, P 2 = 0 → P 1 = 0 → d2 < P 0 →
      X 2 = 0 → Y 2 = 0 → 0 < X 1 * Y 1 →
      ∀ p ∈ convexHull ℝ ({P, X, Y} : Set E), p ∉ L 2 :=
    fun hPz hPy hPx hXz hYz hXY =>
      zplane_miss2_sameY hcp hcd hout2x hPz hPy hPx hXz hYz hXY
  obtain ⟨A, B, C, hABC, hL0, hAz, hBz, hCz, _, _, _, hsgn, hAb0, hBa0⟩ :=
    zplane_vertices_order hoff0 (hx_ord.1.trans (hx_ord.2.1.trans (hx_ord.2.2.1.trans hx_ord.2.2.2))) hout0x
  have hAch : A ∈ convexHull ℝ (L 0) :=
    subset_convexHull ℝ _ (hL0 ▸ vertices_subset_outline A B C (Set.mem_insert _ _))
  have hBch : B ∈ convexHull ℝ (L 0) :=
    subset_convexHull ℝ _ (hL0 ▸ vertices_subset_outline A B C (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hCch : C ∈ convexHull ℝ (L 0) :=
    subset_convexHull ℝ _ (hL0 ▸ vertices_subset_outline A B C (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  set Phi : E := !₂[b0, 0, 0]
  set Plo : E := !₂[a0, 0, 0]
  have hPhich : Phi ∈ convexHull ℝ (L 0) :=
    (convex_convexHull ℝ _).segment_subset hAch hCch hAb0
  have hPloch : Plo ∈ convexHull ℝ (L 0) :=
    (convex_convexHull ℝ _).segment_subset hBch hCch hBa0
  have hBCmul : B 1 * C 1 < 0 := by rcases hsgn with ⟨_, k2, k3⟩ | ⟨_, k2, k3⟩ <;> nlinarith
  have hABmul : 0 < A 1 * B 1 := by rcases hsgn with ⟨k1, k2, _⟩ | ⟨k1, k2, _⟩ <;> nlinarith
  have hACmul : A 1 * C 1 < 0 := by rcases hsgn with ⟨k1, _, k3⟩ | ⟨k1, _, k3⟩ <;> nlinarith
  have hB1ne : B 1 ≠ 0 := fun k => by simp [k] at hBCmul
  have hC1ne : C 1 ≠ 0 := fun k => by simp [k] at hBCmul
  -- Move 1: A -> Phi = (b0, 0, 0)
  have hBCPhi : AffineIndependent ℝ ![B, C, Phi] := zplane_affIndep (by
    have : (C 0 - B 0) * (Phi 1 - B 1) - (C 1 - B 1) * (Phi 0 - B 0) =
        (b0 - a0) * (B 1 - C 1) := by
      simp only [Phi, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [seg_xint_eq hBa0]
    rw [this]; exact mul_ne_zero (by linarith) fun k => by
      rw [sub_eq_zero.mp k] at hBCmul; nlinarith [sq_nonneg (C 1)])
  have hmv1 := move0_step hcp.1 (affIndep3_perm hABC).2.2.1
    (hL0.trans ((outline_perm A B C).2.2.1).symm) hBCPhi
    (by rintro p (hp | hp); exacts [hm1_ch hBch hAch hPhich p hp, hm1_ch hCch hAch hPhich p hp])
    (by
      rintro p (hp | hp)
      · have hset : ({B, A, Phi} : Set E) = {Phi, A, B} := by rw [Set.pair_comm A Phi, Set.insert_comm B Phi, Set.pair_comm B A]
        exact hm2_sameY rfl rfl hx_ord.2.2.2 hAz hBz hABmul p (hset ▸ hp)
      · refine hm2 hCz hAz rfl (fun x hx => Or.inr ?_) p hp
        have hs : !₂[x, 0, 0] ∈ segment ℝ A C := convexHull_min
          (by
            intro q hq; rcases hq with rfl | rfl | rfl
            · exact right_mem_segment ℝ A q
            · exact left_mem_segment ℝ q C
            · exact hAb0) (convex_segment A C) hx
        have hne : C 1 - A 1 ≠ 0 := fun k => by
          rw [sub_eq_zero.mp k] at hACmul; nlinarith [sq_nonneg (C 1)]
        have : x = b0 := mul_right_cancel₀ hne ((seg_xint_eq hs).symm.trans (seg_xint_eq hAb0))
        linarith)
  set L1 := Function.update L 0 (outline B C Phi)
  -- Move 2: slide B toward Plo = (a0, 0, 0)
  obtain ⟨B1, hB1z, hB1_ch, hB1x, hB1y_bd, _, hB1Cmul, hB1C_seg, hCPhiB1, hmv2_1, hmv2_2⟩ :=
    slide_vertex_toward_xint hcp ⟨hy_ord.1, hy_ord.2.2.2⟩ ⟨hx_ord.1, hcd, hx_ord.2.2.2⟩ hh0
      hch0y hout1y hout2x hBz hCz hBCmul hBch hCch hPhich hBa0 hmv1.2 hBCPhi
  -- Move 3: slide C toward Plo = (a0, 0, 0)
  have hCB1seg : !₂[a0, 0, 0] ∈ segment ℝ C B1 := by rwa [segment_symm ℝ C B1]
  have hCB1Phi : AffineIndependent ℝ ![C, B1, Phi] := (affIndep3_perm hCPhiB1).1
  have hcur2 : IsTriangleSet (Function.update L 0 (outline C B1 Phi)) := by
    simpa only [Phi, (outline_perm C !₂[b0, 0, 0] B1).1] using hmv2_2
  obtain ⟨C1, hC1z, _, hC1x, hC1y_bd, _, hC1B1mul, _, hB1PhiC1, hmv3_1, hmv3_2⟩ :=
    slide_vertex_toward_xint hcp ⟨hy_ord.1, hy_ord.2.2.2⟩ ⟨hx_ord.1, hcd, hx_ord.2.2.2⟩ hh0
      hch0y hout1y hout2x hCz hB1z (by rwa [mul_comm]) hCch hB1_ch hPhich hCB1seg hcur2 hCB1Phi
  have hB1C1mul : B1 1 * C1 1 < 0 := by rwa [mul_comm]
  have hPhiB1C1 : AffineIndependent ℝ ![Phi, B1, C1] := (affIndep3_perm hB1PhiC1).2.1
  have hmv3 : CombIsotopic (Function.update L 0 (outline C Phi B1))
      (Function.update L 0 (outline Phi B1 C1)) ∧
      IsTriangleSet (Function.update L 0 (outline Phi B1 C1)) := by
    have hlhs : outline C B1 !₂[b0, 0, 0] = outline C Phi B1 := (outline_perm C Phi B1).1
    have hrhs : outline B1 !₂[b0, 0, 0] C1 = outline Phi B1 C1 := (outline_perm Phi B1 C1).2.1
    rw [hlhs, hrhs] at hmv3_1; rw [hrhs] at hmv3_2; exact ⟨hmv3_1, hmv3_2⟩
  have hmv2 : CombIsotopic L1 (Function.update L 0 (outline C Phi B1)) := hmv2_1
  set L3 := Function.update L 0 (outline Phi B1 C1)
  have hcp3 : CoordPlanes L3 := ⟨hmv3.2,
    fun p hp => hz3_zplane rfl hB1z hC1z p (outline_subset_convexHull Phi B1 C1 (by simpa [L3] using hp)),
    by simpa [L3] using hcp.2.2.1, by simpa [L3] using hcp.2.2.2⟩
  have hexp := normalize0_expand_std hcp3 hPhiB1C1 (by simp [L3, Phi]) hB1z hC1z hB1x hC1x
    hB1y_bd hC1y_bd hB1C1mul hha hhb hh0 hx_ord.2.1 hx_ord.2.2.1 hx_ord.2.2.2 hRb (by linarith)
    (by simpa [L3] using hout1y) (by simpa [L3] using hout2x)
  simp only [L3, Function.update_idem] at hexp
  refine ⟨combIsotopic_trans hmv1.1 (combIsotopic_trans hmv2 (combIsotopic_trans hmv3.1 hexp.1)),
    hexp.2, by simpa using stdTri0_z, by simpa using hcp.2.2.1, by simpa using hcp.2.2.2⟩

private theorem stdTri0_to_two_one {L : Fin 3 → Set E} (hcp : CoordPlanes L)
    {R h a1 b1 c2 d2 : ℝ} (hL0 : L 0 = stdTri0 R h) (hR : 2 < R) (hh0 : 0 < h) (hh1 : h < 1)
    (ha1 : a1 < -1) (hb1 : 1 < b1) (hc2 : -1 < c2 ∧ c2 < 0) (hd2 : 0 < d2 ∧ d2 < 1)
    (hout1y : {y : ℝ | !₂[0, y, 0] ∈ L 1} = {a1, b1})
    (hout2x : {x : ℝ | !₂[x, 0, 0] ∈ L 2} = {c2, d2}) :
    CombIsotopic L (Function.update L 0 (stdTri0 2 1)) ∧
      CoordPlanes (Function.update L 0 (stdTri0 2 1)) := by
  have hm1_one : ∀ {X Y Z : E}, X 2 = 0 → Y 2 = 0 → Z 2 = 0 →
      |X 1| ≤ 1 → |Y 1| ≤ 1 → |Z 1| ≤ 1 →
      ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ L 1 :=
    zplane_miss1_bd hcp ha1 hb1 hout1y
  have hm_left : ∀ {X Y Z : E}, X 2 = 0 → Y 2 = 0 → Z 2 = 0 →
      X 0 < -1 → Y 0 < -1 → Z 0 < -1 →
      ∀ p ∈ convexHull ℝ ({X, Y, Z} : Set E), p ∉ L 1 ∧ p ∉ L 2 :=
    fun hX hY hZ bX bY bZ p hp =>
      zplane_miss_left hcp hc2.2 hd2.1 hout2x hX hY hZ (bX.trans hc2.1) (bY.trans hc2.1) (bZ.trans hc2.1) p hp
  have hm2_right : ∀ {W P Q : E}, W 2 = 0 → W 1 ≠ 0 → P 2 = 0 → Q 2 = 0 →
      P 1 = 0 → Q 1 = 0 → 1 < P 0 → 1 < Q 0 →
      ∀ p ∈ convexHull ℝ ({W, P, Q} : Set E), p ∉ L 2 := by
    intro W P Q hWz hWy hPz hQz hPy hQy hPx hQx p hp hp2
    have hpe : p = !₂[p 0, 0, 0] := vec3_ext rfl (hcp.2.2.2 p hp2) (hz3_zplane hWz hPz hQz p hp)
    rcases (mem_convexHull3_iff W P Q p).mp hp with ⟨u, v, w, _, hv, hw, hs, hq⟩
    have hy : u * W 1 = 0 := by
      simpa [hPy, hQy, hcp.2.2.2 p hp2] using congrArg (fun q : E => q 1) hq
    have hu0 : u = 0 := (mul_eq_zero.mp hy).resolve_right hWy
    have hxe : v * P 0 + w * Q 0 = p 0 := by simpa [hu0] using (congrArg (fun q : E => q 0) hq).symm
    have hgt : 1 < p 0 := by
      have := add2_pos hv hw (by simpa [hu0] using hs) (sub_pos.mpr hPx) (sub_pos.mpr hQx)
      rwa [mul_sub, mul_sub, mul_one, mul_one, sub_add_sub_comm, hxe,
        show v + w = 1 by simpa [hu0] using hs, sub_pos] at this
    rcases (Set.ext_iff.mp hout2x (p 0)).mp (hpe ▸ hp2) with e | e <;> (change p 0 = _ at e; linarith)
  have hm2_Apex : ∀ {X Y : E}, X 2 = 0 → Y 2 = 0 → 0 < X 1 * Y 1 →
      ∀ p ∈ convexHull ℝ ({(!₂[2, 0, 0] : E), X, Y} : Set E), p ∉ L 2 :=
    zplane_miss2_sameY hcp (hc2.2.trans hd2.1) hout2x rfl rfl (hd2.2.trans one_lt_two)
  have hh_abs : |h| ≤ 1 := by rw [abs_of_pos hh0]; exact hh1.le
  -- Move 1: (R, 0, 0) -> (2, 0, 0)
  have h1ind : AffineIndependent ℝ ![(!₂[-R, h, 0] : E), !₂[-R, -h, 0], !₂[2, 0, 0]] :=
    zplane_affIndep (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith)
  have hmv1 := move0_step hcp.1 (affIndep3_perm (stdTri0_affIndep (zero_lt_two.trans hR) hh0)).2.2.1
    (hL0.trans ((outline_perm _ _ _).2.2.1).symm) h1ind
    (by rintro p (hp | hp)
        · exact hm1_one rfl rfl rfl (by simpa) (by simp) (by simp) p hp
        · exact hm1_one rfl rfl rfl (by simpa) (by simp) (by simp) p hp)
    (by rintro p (hp | hp)
        · exact hm2_right rfl hh0.ne' rfl rfl rfl rfl (lt_trans one_lt_two hR) one_lt_two p hp
        · exact hm2_right rfl (by simp; exact hh0.ne') rfl rfl rfl rfl
            (lt_trans one_lt_two hR) one_lt_two p hp)
  -- Move 2: (-R, h, 0) -> (-2, 1, 0)
  have h2ind : AffineIndependent ℝ ![(!₂[-R, -h, 0] : E), !₂[2, 0, 0], !₂[-2, 1, 0]] :=
    zplane_affIndep (by simp; nlinarith)
  have hmv2 := move0_step hmv1.2 (affIndep3_perm h1ind).2.2.1
    (by simp [(outline_perm _ _ _).2.2.1]) h2ind
    (by rintro p (hp | hp)
        · exact (hm_left rfl rfl rfl (by simp; linarith) (by simp; linarith)
            neg_two_lt_neg_one p hp).1
        · exact hm1_one rfl rfl rfl (by simp) (by simpa) (by simp) p hp)
    (by rintro p (hp | hp)
        · exact (hm_left rfl rfl rfl (by simp; linarith) (by simp; linarith)
            neg_two_lt_neg_one p hp).2
        · exact hm2_Apex rfl rfl (by simp [hh0]) p hp)
  -- Move 3: (-R, -h, 0) -> (-2, -1, 0)
  have h3ind : AffineIndependent ℝ ![(!₂[2, 0, 0] : E), !₂[-2, 1, 0], !₂[-2, -1, 0]] :=
    stdTri0_affIndep zero_lt_two zero_lt_one
  have hmv3 := move0_step hmv2.2 (affIndep3_perm h2ind).2.2.1
    (by simp [(outline_perm _ _ _).2.2.1]) h3ind
    (by rintro p (hp | hp)
        · exact hm1_one rfl rfl rfl (by simp) (by simpa) (by simp) p hp
        · exact (hm_left rfl rfl rfl neg_two_lt_neg_one (by simp; linarith) neg_two_lt_neg_one p hp).1)
    (by rintro p (hp | hp)
        · exact hm2_Apex rfl rfl (by simp [hh0]) p hp
        · exact (hm_left rfl rfl rfl neg_two_lt_neg_one (by simp; linarith) neg_two_lt_neg_one p hp).2)
  simp only [Function.update_idem] at hmv2 hmv3
  exact ⟨combIsotopic_trans hmv1.1 (combIsotopic_trans hmv2.1 hmv3.1),
    hmv3.2, by simpa using stdTri0_z, by simpa using hcp.2.2.1, by simpa using hcp.2.2.2⟩

private theorem cycTriple_std (R0 h0 R1 h1 R2 h2 : ℝ) :
    let K : Fin 3 → Set E :=
      ![stdTri0 R0 h0, cycEquiv.symm '' stdTri0 R1 h1, cycEquiv '' stdTri0 R2 h2]
    cycTriple K = ![stdTri0 R1 h1, cycEquiv.symm '' stdTri0 R2 h2, cycEquiv '' stdTri0 R0 h0] := by
  funext i; refine Set.ext fun p => ?_; rcases fin3_cases i with rfl | rfl | rfl
  · change p ∈ cycEquiv '' (cycEquiv.symm '' stdTri0 R1 h1) ↔ p ∈ stdTri0 R1 h1
    exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa using hq,
      fun hp => ⟨cycEquiv.symm p, ⟨p, hp, rfl⟩, by simp⟩⟩
  · change p ∈ cycEquiv '' (cycEquiv '' stdTri0 R2 h2) ↔ p ∈ cycEquiv.symm '' stdTri0 R2 h2
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, vec3_ext rfl rfl rfl⟩,
      by rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, vec3_ext rfl rfl rfl⟩⟩
  · rfl

private theorem stdTriple_eq_TB :
    (![stdTri0 2 1, cycEquiv.symm '' stdTri0 2 1, cycEquiv '' stdTri0 2 1] : Fin 3 → Set E) =
      TB := by
  funext i; refine Set.ext fun p => ?_; rcases fin3_cases i with rfl | rfl | rfl
  · rfl
  · change p ∈ cycEquiv.symm '' stdTri0 2 1 ↔
        p ∈ outline !₂[0, 2, 0] !₂[0, -2, 1] !₂[0, -2, -1]
    rw [stdTri0, affineEquiv_outline,
      show cycEquiv.symm !₂[2, 0, 0] = !₂[0, 2, 0] from vec3_ext rfl rfl rfl,
      show cycEquiv.symm !₂[-2, 1, 0] = !₂[0, -2, 1] from vec3_ext rfl rfl rfl,
      show cycEquiv.symm !₂[-2, -1, 0] = !₂[0, -2, -1] from vec3_ext rfl rfl rfl]
  · change p ∈ cycEquiv '' stdTri0 2 1 ↔
        p ∈ outline !₂[0, 0, 2] !₂[1, 0, -2] !₂[-1, 0, -2]
    rw [stdTri0, affineEquiv_outline,
      show cycEquiv !₂[2, 0, 0] = !₂[0, 0, 2] from vec3_ext rfl rfl rfl,
      show cycEquiv !₂[-2, 1, 0] = !₂[1, 0, -2] from vec3_ext rfl rfl rfl,
      show cycEquiv !₂[-2, -1, 0] = !₂[-1, 0, -2] from vec3_ext rfl rfl rfl]

private theorem concurrent_cycle_to_TB {L : Fin 3 → Set E} (h : CoordGenPos L)
    (hn0 : AxisNest (L 0) (L 1))
    (hn1 : AxisNest (cycTriple L 0) (cycTriple L 1))
    (hn2 : AxisNest (cycTriple (cycTriple L) 0) (cycTriple (cycTriple L) 1))
    (h0mem : (0 : E) ∈ convexHull ℝ (L 0)) : CombIsotopic L TB := by
  have hz0 : (!₂[0, 0, 0] : E) = 0 := vec3_ext rfl rfl rfl
  have hcz : cycEquiv 0 = 0 := vec3_ext rfl rfl rfl
  rcases hn0 with ⟨c0, d0, a1, b1, h0a, _, h0c, hi0y, hi1y⟩
  rcases hn1 with ⟨c1, d1, a2, b2, h1a, _, h1c, hi1z, hi2z⟩
  rcases hn2 with ⟨c2, d2, a0, b0, h2a, _, h2c, hi2x, hi0x⟩
  have h0_split : ∀ {S : Set E} {c d : ℝ}, AxisInterval S c d →
      (0 : E) ∈ convexHull ℝ S → (0 : E) ∉ S → c < 0 ∧ 0 < d := by
    intro S c d hi hm hn
    have h1 := (Set.ext_iff.mp hi.2.1 0).mp (by change !₂[0, 0, 0] ∈ convexHull ℝ S; rwa [hz0])
    rw [Set.mem_Icc] at h1
    have hnc : c ≠ 0 := fun e => hn (hz0 ▸ (Set.ext_iff.mp hi.2.2 0).mpr (Or.inl e.symm))
    have hnd : d ≠ 0 := fun e => hn (hz0 ▸ (Set.ext_iff.mp hi.2.2 0).mpr (Or.inr e.symm))
    exact ⟨lt_of_le_of_ne h1.1 hnc, lt_of_le_of_ne h1.2 hnd.symm⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h0not⟩ := h.2.1
  obtain ⟨hc0n, hd0p⟩ := h0_split hi0y h0mem h0not
  have h1mem : (0 : E) ∈ convexHull ℝ (L 1) :=
    hz0 ▸ (Set.ext_iff.mp hi1y.2.1 0).mpr ⟨(h0a.trans hc0n).le, (hd0p.trans h0c).le⟩
  have h1cmem : (0 : E) ∈ convexHull ℝ (cycTriple L 0) := by
    change (0 : E) ∈ convexHull ℝ (cycEquiv '' L 1)
    rw [← affineEquiv_convexHull]; exact ⟨0, h1mem, hcz⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1not⟩ := h.2.2.1
  obtain ⟨hc1n, hd1p⟩ := h0_split hi1z h1cmem h1not
  have h2cmem : (0 : E) ∈ convexHull ℝ (cycTriple L 1) :=
    hz0 ▸ (Set.ext_iff.mp hi2z.2.1 0).mpr ⟨(h1a.trans hc1n).le, (hd1p.trans h1c).le⟩
  have h2c2mem : (0 : E) ∈ convexHull ℝ (cycTriple (cycTriple L) 0) := by
    change (0 : E) ∈ convexHull ℝ (cycEquiv '' cycTriple L 1)
    rw [← affineEquiv_convexHull]; exact ⟨0, h2cmem, hcz⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h2not⟩ := h.2.2.2
  obtain ⟨hc2n, hd2p⟩ := h0_split hi2x h2c2mem h2not
  set M12 := max (max b1 (-a1)) (max b2 (-a2))
  set M012 := max (max b0 (-a0)) M12
  set R := max 3 M012 + 1
  have hR_gt0 : max b0 (-a0) < R := lt_add_of_le_of_pos ((le_max_left _ M12).trans (le_max_right 3 M012)) zero_lt_one
  have hR_gt1 : max b1 (-a1) < R := lt_add_of_le_of_pos ((le_max_left _ _).trans ((le_max_right _ M12).trans (le_max_right 3 M012))) zero_lt_one
  have hR_gt2 : max b2 (-a2) < R := lt_add_of_le_of_pos ((le_max_right _ _).trans ((le_max_right _ M12).trans (le_max_right 3 M012))) zero_lt_one
  set hm_all := min (min (-a1) b1) (min (min (-a2) b2) (min (-a0) b0))
  have hhm_pos : 0 < hm_all := lt_min (lt_min (neg_pos.mpr (h0a.trans hc0n)) (hd0p.trans h0c))
    (lt_min (lt_min (neg_pos.mpr (h1a.trans hc1n)) (hd1p.trans h1c)) (lt_min (neg_pos.mpr (h2a.trans hc2n)) (hd2p.trans h2c)))
  set hs := min (1 / 2 : ℝ) (hm_all / 2)
  have hhs0 : 0 < hs := lt_min half_pos_one (half_pos hhm_pos)
  have hhs1 : hs < 1 := (min_le_left _ _).trans_lt half_lt_one'
  have hR2 : 2 < R := two_lt_three.trans (lt_add_of_le_of_pos (le_max_left 3 M012) zero_lt_one)
  have hRpos : 0 < R := zero_lt_two.trans hR2
  have hhs_lt : hs < hm_all := (min_le_right _ _).trans_lt (half_lt_self hhm_pos)
  have hstd_y : {y : ℝ | !₂[0, y, 0] ∈ cycEquiv.symm '' stdTri0 R hs} = {-R, R} := by
    rw [← (stdTri0_axes hRpos hhs0).2]; refine Set.ext fun y => ?_
    have hpt : (!₂[0, y, 0] : E) = cycEquiv.symm !₂[y, 0, 0] := vec3_ext rfl rfl rfl
    change !₂[0, y, 0] ∈ cycEquiv.symm '' stdTri0 R hs ↔ !₂[y, 0, 0] ∈ stdTri0 R hs
    rw [hpt, cycEquiv.symm.injective.mem_set_image]
  have hstd_x : {x : ℝ | !₂[x, 0, 0] ∈ cycEquiv '' stdTri0 R hs} = {-hs / 2, hs / 2} := by
    rw [← (stdTri0_axes hRpos hhs0).1]; refine Set.ext fun x => ?_
    have hpt : (!₂[x, 0, 0] : E) = cycEquiv !₂[0, x, 0] := vec3_ext rfl rfl rfl
    change !₂[x, 0, 0] ∈ cycEquiv '' stdTri0 R hs ↔ !₂[0, x, 0] ∈ stdTri0 R hs
    rw [hpt, cycEquiv.injective.mem_set_image]
  -- Normalize 0, then 1 (via cycTriple), then 2 (via cycTriple^2) to stdTri0 R hs
  obtain ⟨hiA, hcpA⟩ := normalize0_to_stdTri0 h.1 h.2.1
    ⟨h0a, hc0n, hd0p, h0c⟩ ⟨h2a, hc2n, hd2p, h2c⟩ hi0y.2.1 hi1y.2.2
    (axisInterval_x_of_cyc2 hi2x).2
    (axisInterval_x_of_cyc2 (show AxisInterval (cycEquiv '' (cycEquiv '' L 0)) a0 b0 from hi0x)).2
    hR_gt0 hhs0
    (hhs_lt.trans_le (min_le_left _ _))
  set LA := Function.update L 0 (stdTri0 R hs)
  have hLA2x : {x : ℝ | !₂[x, 0, 0] ∈ cycTriple LA 2} = {-hs / 2, hs / 2} := by
    simpa [cycTriple, LA] using hstd_x
  obtain ⟨hiB, hcpB⟩ := normalize0_to_stdTri0 (cycTriple_coordPlanes hcpA) h.2.2.1
    ⟨h1a, hc1n, hd1p, h1c⟩
    ⟨by have k : hs < -a1 := (hhs_lt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _); linarith,
      by linarith, by linarith,
      by have k : hs < b1 := (hhs_lt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _); linarith⟩
    hi1z.2.1 hi2z.2.2 hLA2x (axisInterval_x_of_cyc2
      (show AxisInterval (cycEquiv '' (cycEquiv '' (cycEquiv '' L 1))) a1 b1 by
        have e : cycEquiv '' (cycEquiv '' (cycEquiv '' L 1)) = L 1 :=
          congrFun (cycTriple_three L) 1
        rwa [e])).2
    hR_gt1
    hhs0 (hhs_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  set MB := Function.update (cycTriple LA) 0 (stdTri0 R hs)
  have hMB1y : {y : ℝ | !₂[0, y, 0] ∈ cycTriple MB 1} = {-R, R} := by
    have e : cycTriple MB 1 = cycEquiv.symm '' stdTri0 R hs := by
      change cycEquiv '' (cycEquiv '' stdTri0 R hs) = _
      refine Set.ext fun p => ?_; simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, vec3_ext rfl rfl rfl⟩,
        by rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, vec3_ext rfl rfl rfl⟩⟩
    rw [e]; exact hstd_y
  have hMB2x : {x : ℝ | !₂[x, 0, 0] ∈ cycTriple MB 2} = {-hs / 2, hs / 2} := by
    simpa [cycTriple, MB] using hstd_x
  obtain ⟨hiC, hcpC⟩ := normalize0_to_stdTri0 (cycTriple_coordPlanes hcpB) h.2.2.2
    ⟨by linarith [le_max_right b0 (-a0), hR_gt0], hc2n, hd2p,
      by linarith [le_max_left b0 (-a0), hR_gt0]⟩
    ⟨by have k : hs < -a2 := ((hhs_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).trans_le (min_le_left _ _); linarith,
      by linarith, by linarith,
      by have k : hs < b2 := ((hhs_lt.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).trans_le (min_le_right _ _); linarith⟩
    hi2x.2.1 hMB1y hMB2x (axisInterval_x_of_cyc2
      (show AxisInterval (cycEquiv '' (cycEquiv '' (cycEquiv '' (cycEquiv '' L 2)))) a2 b2 by
        have e : cycEquiv '' (cycEquiv '' (cycEquiv '' (cycEquiv '' L 2))) = cycEquiv '' L 2 :=
          congrFun (cycTriple_three (cycTriple L)) 1
        rwa [e])).2
    hR_gt2 hhs0 (by rw [neg_neg, min_self]; linarith [le_max_left (3 : ℝ) M012])
  set K0 : Fin 3 → Set E :=
    ![stdTri0 R hs, cycEquiv.symm '' stdTri0 R hs, cycEquiv '' stdTri0 R hs]
  have hMC_eq : Function.update (cycTriple MB) 0 (stdTri0 R hs) = K0 := by
    funext i; refine Set.ext fun p => ?_; rcases fin3_cases i with rfl | rfl | rfl
    · rfl
    · change p ∈ cycEquiv '' (cycEquiv '' stdTri0 R hs) ↔ p ∈ cycEquiv.symm '' stdTri0 R hs
      simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, vec3_ext rfl rfl rfl⟩,
        by rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, vec3_ext rfl rfl rfl⟩⟩
    · rfl
  have hcycK0 : cycTriple K0 = K0 := cycTriple_std R hs R hs R hs
  have hiso_K0 : CombIsotopic L K0 := by
    have h2 : CombIsotopic LA (uncycTriple MB) := by
      rw [← uncyc_cycTriple LA]; exact uncycTriple_combIsotopic hiB
    have h3 : CombIsotopic MB (uncycTriple K0) := by
      rw [← uncyc_cycTriple MB, ← hMC_eq]; exact uncycTriple_combIsotopic hiC
    have huK0 : uncycTriple (uncycTriple K0) = K0 := by
      rw [← cycTriple_three (uncycTriple (uncycTriple K0)), cyc_uncycTriple, cyc_uncycTriple,
        hcycK0]
    exact combIsotopic_trans hiA (combIsotopic_trans h2 (huK0 ▸ uncycTriple_combIsotopic h3))
  have hcpK0 : CoordPlanes K0 := hMC_eq ▸ hcpC
  -- Shrink (R, hs) -> (2, 1) on 0, 1, 2
  have hstd21_y : {y : ℝ | !₂[0, y, 0] ∈ cycEquiv.symm '' stdTri0 2 1} = {-2, 2} := by
    rw [← (stdTri0_axes zero_lt_two zero_lt_one).2]; refine Set.ext fun y => ?_
    have hpt : (!₂[0, y, 0] : E) = cycEquiv.symm !₂[y, 0, 0] := vec3_ext rfl rfl rfl
    change !₂[0, y, 0] ∈ cycEquiv.symm '' stdTri0 2 1 ↔ !₂[y, 0, 0] ∈ stdTri0 2 1
    rw [hpt, cycEquiv.symm.injective.mem_set_image]
  have hstd21_x : {x : ℝ | !₂[x, 0, 0] ∈ cycEquiv '' stdTri0 2 1} = {-(1 : ℝ) / 2, 1 / 2} := by
    rw [← (stdTri0_axes zero_lt_two zero_lt_one).1]; refine Set.ext fun x => ?_
    have hpt : (!₂[x, 0, 0] : E) = cycEquiv !₂[0, x, 0] := vec3_ext rfl rfl rfl
    change !₂[x, 0, 0] ∈ cycEquiv '' stdTri0 2 1 ↔ !₂[0, x, 0] ∈ stdTri0 2 1
    rw [hpt, cycEquiv.injective.mem_set_image]
  set K1 : Fin 3 → Set E :=
    ![stdTri0 2 1, cycEquiv.symm '' stdTri0 R hs, cycEquiv '' stdTri0 R hs]
  have hup1 : Function.update K0 0 (stdTri0 2 1) = K1 := by funext i; refine Set.ext fun p => ?_; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  obtain ⟨hs1, hcp1⟩ := stdTri0_to_two_one hcpK0 rfl hR2 hhs0 hhs1
    (neg_lt_neg (one_lt_two.trans hR2)) (one_lt_two.trans hR2) ⟨by linarith [hhs1], by linarith [hhs0]⟩ ⟨half_pos hhs0, (half_lt_self hhs0).trans hhs1⟩ hstd_y hstd_x
  rw [hup1] at hs1 hcp1
  set K1c : Fin 3 → Set E :=
    ![stdTri0 R hs, cycEquiv.symm '' stdTri0 R hs, cycEquiv '' stdTri0 2 1]
  have hc1 : cycTriple K1 = K1c := cycTriple_std 2 1 R hs R hs
  set K2c : Fin 3 → Set E :=
    ![stdTri0 2 1, cycEquiv.symm '' stdTri0 R hs, cycEquiv '' stdTri0 2 1]
  have hup2 : Function.update K1c 0 (stdTri0 2 1) = K2c := by funext i; refine Set.ext fun p => ?_; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  obtain ⟨hs2, hcp2⟩ := stdTri0_to_two_one (hc1 ▸ cycTriple_coordPlanes hcp1) rfl hR2 hhs0 hhs1
    (neg_lt_neg (one_lt_two.trans hR2)) (one_lt_two.trans hR2) ⟨neg_one_lt_neg_half, neg_half_pos⟩ ⟨half_pos_one, half_lt_one'⟩ hstd_y hstd21_x
  rw [hup2] at hs2 hcp2
  set K2cc : Fin 3 → Set E :=
    ![stdTri0 R hs, cycEquiv.symm '' stdTri0 2 1, cycEquiv '' stdTri0 2 1]
  have hc2 : cycTriple K2c = K2cc := cycTriple_std 2 1 R hs 2 1
  have hup3 : Function.update K2cc 0 (stdTri0 2 1) = TB := by
    rw [← stdTriple_eq_TB]; funext i; refine Set.ext fun p => ?_; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  obtain ⟨hs3, _⟩ := stdTri0_to_two_one (hc2 ▸ cycTriple_coordPlanes hcp2) rfl hR2 hhs0 hhs1
    neg_two_lt_neg_one one_lt_two ⟨neg_one_lt_neg_half, neg_half_pos⟩ ⟨half_pos_one, half_lt_one'⟩ hstd21_y hstd21_x
  rw [hup3] at hs3
  have hs2' : CombIsotopic K1 (uncycTriple K2c) := by
    rw [← uncyc_cycTriple K1, hc1]; exact uncycTriple_combIsotopic hs2
  have hs3' : CombIsotopic K2c (uncycTriple TB) := by
    rw [← uncyc_cycTriple K2c, hc2]; exact uncycTriple_combIsotopic hs3
  have huTB : uncycTriple (uncycTriple TB) = TB := by
    have hcycTB : cycTriple TB = TB := by
      rw [← stdTriple_eq_TB]; exact cycTriple_std 2 1 2 1 2 1
    rw [← cycTriple_three (uncycTriple (uncycTriple TB)), cyc_uncycTriple, cyc_uncycTriple, hcycTB]
  exact combIsotopic_trans hiso_K0
    (combIsotopic_trans hs1 (combIsotopic_trans hs2' (huTB ▸ uncycTriple_combIsotopic hs3')))

private theorem coordPlanes_TB : CoordPlanes TB := by
  have h01 : Disjoint (TB 0) (TB 1) := by
    refine Set.disjoint_left.mpr fun p hp0 hp1 => ?_
    have hz : p 2 = 0 := stdTri0_z p hp0
    rw [← stdTriple_eq_TB] at hp1
    rcases hp1 with ⟨q, hq, rfl⟩
    have hx : (cycEquiv.symm q) 0 = 0 := stdTri0_z q hq
    have hpe : cycEquiv.symm q = !₂[0, q 0, 0] := vec3_ext hx rfl hz
    have hqe : q = !₂[q 0, 0, 0] := vec3_ext rfl hz hx
    have m0 := (Set.ext_iff.mp (stdTri0_axes zero_lt_two zero_lt_one).1 (q 0)).mp
      (show !₂[0, q 0, 0] ∈ stdTri0 2 1 from hpe ▸ hp0)
    have m1 := (Set.ext_iff.mp (stdTri0_axes zero_lt_two zero_lt_one).2 (q 0)).mp
      (show !₂[q 0, 0, 0] ∈ stdTri0 2 1 from hqe ▸ hq)
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at m0 m1
    rcases m0 with e0 | e0 <;> rcases m1 with e1 | e1 <;> linarith
  have hcycTB : cycTriple TB = TB := by
    rw [← stdTriple_eq_TB]; exact cycTriple_std 2 1 2 1 2 1
  have h12 : Disjoint (TB 1) (TB 2) := by
    have : Disjoint (cycTriple TB 0) (cycTriple TB 1) := hcycTB.symm ▸ h01
    exact (Set.disjoint_image_iff cycEquiv.injective).mp this
  have h20 : Disjoint (TB 2) (TB 0) := by
    have : Disjoint (cycTriple TB 1) (cycTriple TB 2) := hcycTB.symm ▸ h12
    exact (Set.disjoint_image_iff cycEquiv.injective).mp this
  have ht0 : IsTriangle (TB 0) :=
    ⟨_, _, _, stdTri0_affIndep zero_lt_two zero_lt_one, rfl⟩
  have ht1 : IsTriangle (TB 1) := by
    rw [← stdTriple_eq_TB]; exact affineEquiv_isTriangle cycEquiv.symm ht0
  have ht2 : IsTriangle (TB 2) := by
    rw [← stdTriple_eq_TB]; exact affineEquiv_isTriangle cycEquiv ht0
  refine ⟨⟨fun i => by rcases fin3_cases i with rfl | rfl | rfl; exacts [ht0, ht1, ht2],
    fun i j hij => by
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
      all_goals try exact (hij rfl).elim
      exacts [h01, h20.symm, h01.symm, h12, h20, h12.symm]⟩,
    stdTri0_z, ?_, ?_⟩
  · rw [← stdTriple_eq_TB]; rintro _ ⟨q, hq, rfl⟩; exact stdTri0_z q hq
  · rw [← stdTriple_eq_TB]; rintro _ ⟨q, hq, rfl⟩; exact stdTri0_z q hq

private def IsoFix (Φ : E ≃ᵃ[ℝ] E) : Prop := CombIsotopic (fun i => Φ '' TB i) TB

private theorem isoFix_refl : IsoFix (AffineEquiv.refl ℝ E) := by
  unfold IsoFix
  have : (fun i => (AffineEquiv.refl ℝ E) '' TB i) = TB := funext fun i => Set.image_id (TB i)
  rw [this]; exact combIsotopic_refl TB

private theorem isoFix_trans {Φ Ψ : E ≃ᵃ[ℝ] E} (hΦ : IsoFix Φ) (hΨ : IsoFix Ψ) :
    IsoFix (Φ.trans Ψ) := by
  unfold IsoFix
  have heq : (fun i => (Φ.trans Ψ) '' TB i) = fun i => Ψ '' (Φ '' TB i) := by
    funext i; refine Set.ext fun p => ?_; simp [Set.image_image]
  rw [heq]; exact combIsotopic_trans (affineEquiv_combIsotopic Ψ hΦ) hΨ

private theorem isoFix_symm {Φ : E ≃ᵃ[ℝ] E} (hΦ : IsoFix Φ) : IsoFix Φ.symm := by
  have := combIsotopic_symm (affineEquiv_combIsotopic Φ.symm hΦ)
  have heq : (fun i => Φ.symm '' (Φ '' TB i)) = TB := funext fun i => Set.ext fun p => ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact (Φ.symm_apply_apply q).symm ▸ hq, fun hp => ⟨Φ p, ⟨p, hp, rfl⟩, Φ.symm_apply_apply p⟩⟩
  rwa [heq] at this

private theorem isoFix_reflX : IsoFix reflXEquiv := by
  unfold IsoFix
  have h1eq : reflXEquiv '' TB 1 = TB 1 := by
    rw [← stdTriple_eq_TB]; change reflXEquiv '' (cycEquiv.symm '' stdTri0 2 1) = _
    refine Set.ext fun p => ?_; simp only [Set.mem_image]
    have hfix : ∀ q ∈ stdTri0 2 1, reflXEquiv (cycEquiv.symm q) = cycEquiv.symm q := fun q hq => by
      have hz : (cycEquiv.symm q) 0 = 0 := stdTri0_z q hq
      refine vec3_ext ?_ ?_ ?_ <;> simp [reflXEquiv, diagEquiv, hz]
    exact ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, (hfix q hq).symm⟩,
      by rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨q, hq, rfl⟩, hfix q hq⟩⟩
  have h2eq : reflXEquiv '' TB 2 = TB 2 := by
    change reflXEquiv '' outline !₂[0, 0, 2] !₂[1, 0, -2] !₂[-1, 0, -2] =
      outline !₂[0, 0, 2] !₂[1, 0, -2] !₂[-1, 0, -2]
    rw [affineEquiv_outline]
    have e1 : reflXEquiv !₂[0, 0, 2] = !₂[0, 0, 2] := by
      refine vec3_ext ?_ ?_ ?_ <;> simp [reflXEquiv, diagEquiv]
    have e2 : reflXEquiv !₂[1, 0, -2] = !₂[-1, 0, -2] := by
      refine vec3_ext ?_ ?_ ?_ <;> simp [reflXEquiv, diagEquiv]
    have e3 : reflXEquiv !₂[-1, 0, -2] = !₂[1, 0, -2] := by
      refine vec3_ext ?_ ?_ ?_ <;> simp [reflXEquiv, diagEquiv]
    rw [e1, e2, e3]; exact (outline_perm (!₂[0, 0, 2] : E) !₂[1, 0, -2] !₂[-1, 0, -2]).1
  have h0eq : reflXEquiv '' TB 0 = outline !₂[2, 1, 0] !₂[2, -1, 0] !₂[-2, 0, 0] := by
    change reflXEquiv '' outline !₂[2, 0, 0] !₂[-2, 1, 0] !₂[-2, -1, 0] = _
    rw [affineEquiv_outline]
    have e1 : reflXEquiv !₂[2, 0, 0] = !₂[-2, 0, 0] := by
      refine vec3_ext ?_ ?_ ?_ <;> simp [reflXEquiv, diagEquiv]
    have e2 : reflXEquiv !₂[-2, 1, 0] = !₂[2, 1, 0] := by
      refine vec3_ext ?_ ?_ ?_ <;> simp [reflXEquiv, diagEquiv]
    have e3 : reflXEquiv !₂[-2, -1, 0] = !₂[2, -1, 0] := by
      refine vec3_ext ?_ ?_ ?_ <;> simp [reflXEquiv, diagEquiv]
    rw [e1, e2, e3]; exact ((outline_perm (!₂[-2, 0, 0] : E) !₂[2, 1, 0] !₂[2, -1, 0]).2.2.1).symm
  have hcp := coordPlanes_TB
  have h1y : {y : ℝ | !₂[0, y, 0] ∈ TB 1} = {-2, 2} := by
    rw [← stdTriple_eq_TB, ← (stdTri0_axes zero_lt_two zero_lt_one).2]; refine Set.ext fun y => ?_
    have hpt : (!₂[0, y, 0] : E) = cycEquiv.symm !₂[y, 0, 0] := vec3_ext rfl rfl rfl
    change !₂[0, y, 0] ∈ cycEquiv.symm '' stdTri0 2 1 ↔ !₂[y, 0, 0] ∈ stdTri0 2 1
    rw [hpt, cycEquiv.symm.injective.mem_set_image]
  have h2x : {x : ℝ | !₂[x, 0, 0] ∈ TB 2} = {-1 / 2, 1 / 2} := by
    rw [← stdTriple_eq_TB, ← (stdTri0_axes zero_lt_two zero_lt_one).1]; refine Set.ext fun x => ?_
    have hpt : (!₂[x, 0, 0] : E) = cycEquiv !₂[0, x, 0] := vec3_ext rfl rfl rfl
    change !₂[x, 0, 0] ∈ cycEquiv '' stdTri0 2 1 ↔ !₂[0, x, 0] ∈ stdTri0 2 1
    rw [hpt, cycEquiv.injective.mem_set_image]
  -- 1 move: (-2, 0, 0) -> (-2, 1/2, 0) (y-interval [-1/2, 3/4] ⊂ (-2,2), x-interval [-2/3, 2] ⊃ (-1/2,1/2))
  let Lr : Fin 3 → Set E := fun i => reflXEquiv '' TB i
  have hLr : IsTriangleSet Lr := affineEquiv_isTriangleSet reflXEquiv hcp.1
  set P : E := !₂[2, 1, 0]; set Q : E := !₂[2, -1, 0]
  set R0 : E := !₂[-2, 0, 0]; set R1 : E := !₂[-2, (1 : ℝ) / 2, 0]
  have hPQR0 : AffineIndependent ℝ ![P, Q, R0] := zplane_affIndep (by
    change (2 - 2) * (0 - 1) - (-1 - 1) * (-2 - 2) ≠ (0 : ℝ); linarith)
  have hPQR1 : AffineIndependent ℝ ![P, Q, R1] := zplane_affIndep (by
    change (2 - 2) * ((1 : ℝ) / 2 - 1) - (-1 - 1) * (-2 - 2) ≠ (0 : ℝ); linarith)
  have hmv1 := move0_step hLr hPQR0 h0eq hPQR1
    (by
      rintro p (hp | hp) hp1
      · rw [show Lr 1 = TB 1 from h1eq] at hp1
        rcases (mem_convexHull3_iff P R0 R1 p).mp hp with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
        have hpe : u • P + v • R0 + w • R1 = !₂[0, u * 1 + w * (1 / 2), 0] :=
          vec3_ext (hcp.2.2.1 _ hp1) (by simp [P, R0, R1]) (by simp [P, R0, R1])
        have hm := (Set.ext_iff.mp h1y _).mp (hpe ▸ hp1); rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; rcases hm with e | e <;> (change _ = _ at e; linarith)
      · rw [show Lr 1 = TB 1 from h1eq] at hp1
        rcases (mem_convexHull3_iff Q R0 R1 p).mp hp with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
        have hpe : u • Q + v • R0 + w • R1 = !₂[0, -(u * 1) + w * (1 / 2), 0] :=
          vec3_ext (hcp.2.2.1 _ hp1) (by simp [Q, R0, R1]) (by simp [Q, R0, R1])
        have hm := (Set.ext_iff.mp h1y _).mp (hpe ▸ hp1); rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; rcases hm with e | e <;> (change _ = _ at e; linarith))
    (by
      rintro p (hp | hp) hp2
      · rw [show Lr 2 = TB 2 from h2eq] at hp2
        rcases (mem_convexHull3_iff P R0 R1 p).mp hp with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
        have hy : u + w * (1 / 2) = 0 := by simpa [P, R0, R1] using hcp.2.2.2 _ hp2
        have hu0 : u = 0 := by linarith
        have hw0 : w = 0 := by linarith
        have hpe : u • P + v • R0 + w • R1 = !₂[-2, 0, 0] :=
          vec3_ext (by simp [P, R0, R1, hu0, hw0, show v = 1 by linarith])
            (hcp.2.2.2 _ hp2) (by simp [P, R0, R1])
        have hm := (Set.ext_iff.mp h2x _).mp (hpe ▸ hp2); rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; rcases hm with e | e <;> (change _ = _ at e; linarith)
      · rw [show Lr 2 = TB 2 from h2eq] at hp2
        rcases (mem_convexHull3_iff Q R0 R1 p).mp hp with ⟨u, v, w, hu, hv, hw, hs, rfl⟩
        have hy : -u + w * (1 / 2) = 0 := by
          have := hcp.2.2.2 _ hp2; simp [Q, R0, R1] at this; linarith
        have hxe : (u • Q + v • R0 + w • R1) 0 = 2 * u - 2 * v - 2 * w := by
          simp [Q, R0, R1]; ring
        have hpe : u • Q + v • R0 + w • R1 = !₂[(u • Q + v • R0 + w • R1) 0, 0, 0] :=
          vec3_ext rfl (hcp.2.2.2 _ hp2) (by simp [Q, R0, R1])
        have hlt : (u • Q + v • R0 + w • R1) 0 < -1 / 2 := by linarith
        have hm := (Set.ext_iff.mp h2x _).mp (hpe ▸ hp2); rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; rcases hm with e | e <;> (change (u • Q + v • R0 + w • R1) 0 = _ at e; linarith))
  set L1 := Function.update TB 0 (outline P Q R1)
  have hup_eq : Function.update Lr 0 (outline P Q R1) = L1 := by
    funext i; refine Set.ext fun p => ?_; rcases fin3_cases i with rfl | rfl | rfl <;> simp [L1, Lr, h1eq, h2eq]
  rw [hup_eq] at hmv1
  have hcp1 : CoordPlanes L1 := ⟨hmv1.2,
    fun p hp => coord_convexHull_zero (S := ({P, Q, R1} : Set E))
      (by rintro q (rfl | rfl | rfl) <;> rfl) p (outline_subset_convexHull P Q R1 hp),
    by simpa [L1] using hcp.2.2.1, by simpa [L1] using hcp.2.2.2⟩
  have hoff1 : OffAxes0 (L1 0) :=
    ⟨P, Q, R1, hPQR1, rfl, rfl, rfl, rfl,
      by simp [P], by simp [Q], by simp [R1], by simp [P], by simp [Q], by simp [R1], by
        rintro ((⟨a, b, ha, hb, hs, hq⟩ | ⟨a, b, ha, hb, hs, hq⟩) | ⟨a, b, ha, hb, hs, hq⟩)
        · have := congrArg (fun q : E => q 0) hq; simp [P, Q] at this; linarith
        · have hx : 2 * a - 2 * b = 0 := by
            have := congrArg (fun q : E => q 0) hq; simp [Q, R1] at this; linarith
          have hy : -a + b / 2 = 0 := by
            have := congrArg (fun q : E => q 1) hq; simp [Q, R1] at this; linarith
          linarith
        · have := congrArg (fun q : E => q 1) hq; simp [R1, P] at this; linarith⟩
  have hch1y : {y : ℝ | !₂[0, y, 0] ∈ convexHull ℝ (L1 0)} = Set.Icc (-(1 : ℝ) / 4) (3 / 4) := by
    refine Set.ext fun y => ?_; constructor
    · intro hy; simp only [L1, Function.update_self, convexHull_outline] at hy
      rcases (mem_convexHull3_iff P Q R1 !₂[0, y, 0]).mp hy with ⟨u, v, w, hu, hv, hw, hs, hq⟩
      have hx : 2 * u + 2 * v - 2 * w = 0 := by
        have := congrArg (fun q : E => q 0) hq; simp [P, Q, R1] at this; linarith
      have hy' : u - v + w / 2 = y := by
        have := congrArg (fun q : E => q 1) hq; simp [P, Q, R1] at this; linarith
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩; simp only [L1, Function.update_self, convexHull_outline]
      exact (mem_convexHull3_iff P Q R1 !₂[0, y, 0]).mpr
        ⟨(2 * y + 1 / 2) / 4, (3 / 2 - 2 * y) / 4, 1 / 2,
          by linarith, by linarith, half_pos_one.le, by ring,
          by refine vec3_ext ?_ ?_ ?_ <;> simp [P, Q, R1] <;> ring⟩
  have hout1x : {x : ℝ | !₂[x, 0, 0] ∈ L1 0} = {-(2 : ℝ) / 3, 2} := by
    refine Set.ext fun x => ?_; simp only [L1, Function.update_self, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ((⟨a, b, _, _, hs, hq⟩ | ⟨a, b, _, _, hs, hq⟩) | ⟨a, b, ha, hb, hs, hq⟩)
      · have hx : 2 * a + 2 * b = x := by
          have := congrArg (fun q : E => q 0) hq; simp [P, Q] at this; linarith
        exact Or.inr (by linarith)
      · have hy : -a + b / 2 = 0 := by
          have := congrArg (fun q : E => q 1) hq; simp [Q, R1] at this; linarith
        have hx : 2 * a - 2 * b = x := by
          have := congrArg (fun q : E => q 0) hq; simp [Q, R1] at this; linarith
        exact Or.inl (by linarith)
      · have hy : a / 2 + b = 0 := by
          have := congrArg (fun q : E => q 1) hq; simp [R1, P] at this; linarith
        linarith
    · rintro (rfl | rfl)
      · exact Or.inl (Or.inr ⟨1 / 3, 2 / 3, div_nonneg zero_le_one zero_le_three, div_nonneg zero_lt_two.le zero_le_three, by ring,
          by refine vec3_ext ?_ ?_ ?_ <;> simp [Q, R1] <;> ring⟩)
      · exact Or.inl (Or.inl ⟨1 / 2, 1 / 2, half_pos_one.le, half_pos_one.le, add_halves (1 : ℝ),
          by refine vec3_ext ?_ ?_ ?_ <;> (simp [P, Q]; try ring)⟩)
  obtain ⟨hi2, hcp2⟩ := normalize0_to_stdTri0 hcp1 hoff1
    (c0 := -(1 : ℝ) / 4) (d0 := 3 / 4) (a1 := -2) (b1 := 2)
    (c2 := -1 / 2) (d2 := 1 / 2) (a0 := -(2 : ℝ) / 3) (b0 := 2)
    ⟨by linarith, div_neg_of_neg_of_pos neg_one_lt_zero' real_four_pos, div_pos (zero_lt_two.trans two_lt_three) real_four_pos, by linarith⟩
    ⟨by linarith, neg_half_pos, half_pos_one, half_lt_one'.trans one_lt_two⟩
    hch1y (by simpa [L1] using h1y) (by simpa [L1] using h2x) hout1x
    (R := 3) (h := 1 / 2) (max_lt two_lt_three (by linarith)) half_pos_one
    (lt_min ((neg_neg (2 : ℝ)).symm ▸ half_lt_one'.trans one_lt_two) (half_lt_one'.trans one_lt_two))
  simp only [L1, Function.update_idem] at hi2 hcp2
  obtain ⟨hi3, _⟩ := stdTri0_to_two_one hcp2 (R := 3) (h := 1 / 2)
    (a1 := -2) (b1 := 2) (c2 := -1 / 2) (d2 := 1 / 2) rfl
    two_lt_three half_pos_one half_lt_one'
    neg_two_lt_neg_one one_lt_two ⟨neg_one_lt_neg_half, neg_half_pos⟩ ⟨half_pos_one, half_lt_one'⟩
    (by simpa using h1y) (by simpa using h2x)
  have hfin : Function.update TB 0 (stdTri0 2 1) = TB := Function.update_eq_self 0 TB
  rw [Function.update_idem, hfin] at hi3
  exact combIsotopic_trans hmv1.1 (combIsotopic_trans hi2 hi3)

private theorem close_affIndep_of_cross8 {A B C A' B' C' : E}
    (hu5 : ‖B - A‖ ≤ 4 + 1) (hv5 : ‖C - A‖ ≤ 4 + 1) (hcr8 : ‖cross3 (B - A) (C - A)‖ = 4 + 4)
    (hA : ‖A' - A‖ < 1 / 4) (hB : ‖B' - B‖ < 1 / 4) (hC : ‖C' - C‖ < 1 / 4) :
    AffineIndependent ℝ ![A', B', C'] := by
  rw [affIndep3_iff_cross3_ne_zero]; intro h0
  set u := B - A; set v := C - A; set du := (B' - A') - u; set dv := (C' - A') - v
  have hdu : ‖du‖ < 1 / 2 := calc
    ‖du‖ = ‖(B' - B) - (A' - A)‖ := congrArg norm (sub_sub_sub_comm B' A' B A)
    _ ≤ ‖B' - B‖ + ‖A' - A‖ := norm_sub_le _ _
    _ < 1 / 2 := by linarith
  have hdv : ‖dv‖ < 1 / 2 := calc
    ‖dv‖ = ‖(C' - C) - (A' - A)‖ := congrArg norm (sub_sub_sub_comm C' A' C A)
    _ ≤ ‖C' - C‖ + ‖A' - A‖ := norm_sub_le _ _
    _ < 1 / 2 := by linarith
  have hcs : ∀ x y : E, ‖cross3 x y‖ ≤ ‖x‖ * ‖y‖ := fun x y => by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
      ← real_inner_self_eq_norm_sq, cross3_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    exact sub_le_self _ (sq_nonneg _)
  have hexp : cross3 u v = -(cross3 u dv + (cross3 du v + cross3 du dv)) := by
    have hz : cross3 (u + du) (v + dv) = 0 := by rw [add_sub_cancel, add_sub_cancel]; exact h0
    rw [cross3_add_left, cross3_add_right, cross3_add_right] at hz
    rw [eq_neg_iff_add_eq_zero]
    calc cross3 u v + (cross3 u dv + (cross3 du v + cross3 du dv))
        = (cross3 u v + cross3 u dv) + (cross3 du v + cross3 du dv) := by
            rw [← add_assoc (cross3 u v)]
      _ = 0 := hz
  have h5nn : (0 : ℝ) ≤ 4 + 1 := (add_pos real_four_pos zero_lt_one).le
  have h1 : ‖u‖ * ‖dv‖ ≤ (4 + 1) * (1 / 2) := mul_le_mul hu5 hdv.le (norm_nonneg dv) h5nn
  have h2 : ‖du‖ * ‖v‖ ≤ (1 / 2) * (4 + 1) := mul_le_mul hdu.le hv5 (norm_nonneg v) half_pos_one.le
  have h3 : ‖du‖ * ‖dv‖ ≤ (1 / 2) * (1 / 2) :=
    mul_le_mul hdu.le hdv.le (norm_nonneg dv) half_pos_one.le
  have hlt : ‖cross3 u v‖ ≤ (4 + 1) * (1 / 2) + ((1 / 2) * (4 + 1) + (1 / 2) * (1 / 2)) := calc
    ‖cross3 u v‖ = ‖cross3 u dv + (cross3 du v + cross3 du dv)‖ := by rw [hexp, norm_neg]
    _ ≤ ‖cross3 u dv‖ + ‖cross3 du v + cross3 du dv‖ := norm_add_le _ _
    _ ≤ ‖cross3 u dv‖ + (‖cross3 du v‖ + ‖cross3 du dv‖) := add_le_add le_rfl (norm_add_le _ _)
    _ ≤ ‖u‖ * ‖dv‖ + (‖du‖ * ‖v‖ + ‖du‖ * ‖dv‖) :=
        add_le_add (hcs u dv) (add_le_add (hcs du v) (hcs du dv))
    _ ≤ (4 + 1) * (1 / 2) + ((1 / 2) * (4 + 1) + (1 / 2) * (1 / 2)) :=
        add_le_add h1 (add_le_add h2 h3)
  linarith

private theorem isoFix_near_id :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Φ : E ≃ᵃ[ℝ] E, (∀ p : E, ‖p‖ ≤ 3 → ‖Φ p - p‖ < δ) → IsoFix Φ := by
  have hTB := coordPlanes_TB.1
  have hsep_pair : ∀ i j : Fin 3, i ≠ j →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ TB i, ∀ q ∈ TB j, ε ≤ ‖p - q‖ := by
    intro i j hij
    have hc : ∀ k : Fin 3, IsCompact (TB k) ∧ (TB k).Nonempty := fun k => by
      rcases hTB.1 k with ⟨A, B, C, _, heq⟩
      exact ⟨heq ▸ isCompact_outline A B C, ⟨A, heq ▸ vertices_subset_outline A B C (Set.mem_insert _ _)⟩⟩
    exact exists_pos_sep (hc i).1 (hc j).1 (hc i).2 (hTB.2 i j hij)
  rcases hsep_pair 0 1 (fun k => by cases k) with ⟨e01, he01, hs01⟩
  rcases hsep_pair 1 2 (fun k => by cases k) with ⟨e12, he12, hs12⟩
  rcases hsep_pair 2 0 (fun k => by cases k) with ⟨e20, he20, hs20⟩
  set ε0 := min e01 (min e12 e20)
  have hε0 : 0 < ε0 := lt_min he01 (lt_min he12 he20)
  have hsep : ∀ i j : Fin 3, i ≠ j → ∀ p ∈ TB i, ∀ q ∈ TB j, ε0 ≤ ‖p - q‖ := by
    intro i j hij p hp q hq
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
    all_goals try exact (hij rfl).elim
    · exact (min_le_left _ _).trans (hs01 p hp q hq)
    · rw [norm_sub_rev]
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hs20 q hq p hp)
    · rw [norm_sub_rev]; exact (min_le_left _ _).trans (hs01 q hq p hp)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hs12 p hp q hq)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hs20 p hp q hq)
    · rw [norm_sub_rev]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hs12 q hq p hp)
  set δ := min (ε0 / 4) (1 / 4)
  refine ⟨δ, lt_min (div_pos hε0 real_four_pos) (div_pos zero_lt_one real_four_pos), fun Φ hΦ => ?_⟩
  let V : Fin 3 → Fin 3 → E :=
    ![![!₂[2, 0, 0], !₂[-2, 1, 0], !₂[-2, -1, 0]],
      ![!₂[0, 2, 0], !₂[0, -2, 1], !₂[0, -2, -1]],
      ![!₂[0, 0, 2], !₂[1, 0, -2], !₂[-1, 0, -2]]]
  have hVTB : ∀ i : Fin 3, TB i = outline (V i 0) (V i 1) (V i 2) := fun i => by
    rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  have hVbd : ∀ i k : Fin 3, ‖Φ (V i k) - V i k‖ < δ := by
    intro i k; refine hΦ _ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_three,
      ← real_inner_self_eq_norm_sq, inner_eq_sum3]
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
      (simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith)
  have hcr_close : ∀ (i : Fin 3) (A' B' C' : E),
      ‖A' - V i 0‖ < 1 / 4 → ‖B' - V i 1‖ < 1 / 4 → ‖C' - V i 2‖ < 1 / 4 →
      AffineIndependent ℝ ![A', B', C'] := by
    intro i A' B' C' hA hB hC
    refine close_affIndep_of_cross8 ?_ ?_ ?_ hA hB hC
    · rw [← sq_le_sq₀ (norm_nonneg _) (add_pos real_four_pos zero_lt_one).le,
        ← real_inner_self_eq_norm_sq, inner_eq_sum3]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        (simp only [V, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; linarith)
    · rw [← sq_le_sq₀ (norm_nonneg _) (add_pos real_four_pos zero_lt_one).le,
        ← real_inner_self_eq_norm_sq, inner_eq_sum3]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        (simp only [V, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; linarith)
    · rw [← sq_eq_sq₀ (norm_nonneg _) (add_pos real_four_pos real_four_pos).le,
        ← real_inner_self_eq_norm_sq, inner_eq_sum3]
      rcases fin3_cases i with rfl | rfl | rfl <;>
        (simp only [V, cross3, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; linarith)
  have hout_near : ∀ (i : Fin 3) (A' B' C' : E),
      ‖A' - V i 0‖ < δ → ‖B' - V i 1‖ < δ → ‖C' - V i 2‖ < δ →
      ∀ p ∈ outline A' B' C', ∃ q ∈ TB i, ‖p - q‖ < δ := by
    intro i A' B' C' hA hB hC p hp
    rcases (mem_outline_iff_bary A' B' C' p).mp hp with ⟨a, b, c, ha, hb, hc, hs, hz, rfl⟩
    refine ⟨a • V i 0 + b • V i 1 + c • V i 2,
      (hVTB i).symm ▸ (mem_outline_iff_bary _ _ _ _).mpr ⟨a, b, c, ha, hb, hc, hs, hz, rfl⟩, ?_⟩
    rw [show a • A' + b • B' + c • C' - (a • V i 0 + b • V i 1 + c • V i 2) =
      a • (A' - V i 0) + b • (B' - V i 1) + c • (C' - V i 2) by simp only [smul_sub]; exact PiLp.ext fun _i => by dsimp; ring]
    calc ‖a • (A' - V i 0) + b • (B' - V i 1) + c • (C' - V i 2)‖
        ≤ ‖a • (A' - V i 0) + b • (B' - V i 1)‖ + ‖c • (C' - V i 2)‖ := norm_add_le _ _
      _ ≤ ‖a • (A' - V i 0)‖ + ‖b • (B' - V i 1)‖ + ‖c • (C' - V i 2)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = a * ‖A' - V i 0‖ + b * ‖B' - V i 1‖ + c * ‖C' - V i 2‖ := by
          simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
      _ < δ := add3_lt ha hb hc hs hA hB hC
  have hnear_disj : ∀ {i j : Fin 3}, i ≠ j → ∀ {S T : Set E},
      (∀ p ∈ S, ∃ p0 ∈ TB i, ‖p - p0‖ < δ) → (∀ q ∈ T, ∃ q0 ∈ TB j, ‖q - q0‖ < δ) →
      Disjoint S T := by
    intro i j hij S T hS hT; refine Set.disjoint_left.mpr fun p hpS hpT => ?_
    rcases hS p hpS with ⟨p0, hp0, dp⟩; rcases hT p hpT with ⟨q0, hq0, dq⟩
    have htri : ‖p0 - q0‖ ≤ ‖p - p0‖ + ‖p - q0‖ := by
      rw [show p0 - q0 = (p0 - p) + (p - q0) from (sub_add_sub_cancel p0 p q0).symm, norm_sub_rev p p0]; exact norm_add_le _ _
    linarith [hsep i j hij p0 hp0 q0 hq0, min_le_left (ε0 / 4) (1 / 4)]
  have htri_move : ∀ (M : Fin 3 → Set E) (j : Fin 3),
      IsTriangleSet M → M j = TB j →
      (∀ i, i ≠ j → ∀ q ∈ M i, ∃ q0 ∈ TB i, ‖q - q0‖ < δ) →
      CombIsotopic M (Function.update M j (Φ '' TB j)) ∧
        IsTriangleSet (Function.update M j (Φ '' TB j)) := by
    intro M j hM hMj hMnear
    have hδ0 : 0 < δ := lt_min (div_pos hε0 real_four_pos) (div_pos zero_lt_one real_four_pos)
    have hδq : ∀ {x : ℝ}, x < δ → x < 1 / 4 := fun h => h.trans_le (min_le_right _ _)
    have hsw : ∀ {X X0 Y0 Y1 : E}, ‖X - X0‖ < δ → ‖Y1 - Y0‖ < δ →
        (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • X0 + b • Y0 ∈ TB j) →
        ∀ p ∈ convexHull ℝ ({X, Y0, Y1} : Set E), ∃ p0 ∈ TB j, ‖p - p0‖ < δ := by
      intro X X0 Y0 Y1 dX dY hseg p hp
      rcases (mem_convexHull3_iff X Y0 Y1 p).mp hp with ⟨a, b, c, ha, hb, hc, hs, rfl⟩
      refine ⟨a • X0 + (b + c) • Y0, hseg a (b + c) ha (add_nonneg hb hc) ((add_assoc a b c).symm.trans hs), ?_⟩
      rw [show a • X + b • Y0 + c • Y1 - (a • X0 + (b + c) • Y0) =
        a • (X - X0) + c • (Y1 - Y0) by simp only [add_smul, smul_sub]; exact PiLp.ext fun _i => by dsimp; ring]
      calc ‖a • (X - X0) + c • (Y1 - Y0)‖
          ≤ ‖a • (X - X0)‖ + ‖c • (Y1 - Y0)‖ := norm_add_le _ _
        _ = a * ‖X - X0‖ + c * ‖Y1 - Y0‖ := by simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hc]
        _ < δ := by
            simpa only [mul_zero, add_zero] using add3_lt ha hb hc hs dX hδ0 dY
    set A := V j 0; set B := V j 1; set C := V j 2
    have h0 : ‖A - A‖ < δ := by simp [hδ0]
    have h1 : ‖B - B‖ < δ := by simp [hδ0]
    have h2 : ‖C - C‖ < δ := by simp [hδ0]
    have i0 := hcr_close j A B C (hδq h0) (hδq h1) (hδq h2)
    have i1 := hcr_close j A B (Φ C) (hδq h0) (hδq h1) (hδq (hVbd j 2))
    have i2 := hcr_close j A (Φ B) (Φ C) (hδq h0) (hδq (hVbd j 1)) (hδq (hVbd j 2))
    have i3 := hcr_close j (Φ A) (Φ B) (Φ C) (hδq (hVbd j 0)) (hδq (hVbd j 1)) (hδq (hVbd j 2))
    have e1 : ElementaryMove M (Function.update M j (outline A B (Φ C))) :=
      ⟨hM, j, A, B, C, Φ C, i0, hMj.trans (hVTB j),
        (not_mem_line_iff_affIndep3 (affIndep3_ne i0).1).mpr i1, fun i hij =>
          hnear_disj hij.symm (by
            rintro p (hp | hp)
            · exact hsw h0 (hVbd j 2) (fun a b ha hb hs => (hVTB j).symm ▸
                Or.inr ⟨b, a, hb, ha, (add_comm b a).trans hs, by rw [add_comm]⟩) p hp
            · exact hsw h1 (hVbd j 2) (fun a b ha hb hs => (hVTB j).symm ▸
                Or.inl (Or.inr ⟨a, b, ha, hb, hs, rfl⟩)) p hp) (hMnear i hij), rfl⟩
    have e2 : ElementaryMove (Function.update M j (outline A B (Φ C)))
        (Function.update M j (outline A (Φ B) (Φ C))) :=
      ⟨elementaryMove_right_isTriangleSet e1, j, Φ C, A, B, Φ B, (affIndep3_perm i1).2.2.2.1,
        by simp [(outline_perm A B (Φ C)).2.2.2.1],
        (not_mem_line_iff_affIndep3 (affIndep3_ne (affIndep3_perm i1).2.2.2.1).1).mpr
          (affIndep3_perm i2).2.2.2.1,
        fun i hij => by
          rw [Function.update_of_ne hij]
          exact hnear_disj hij.symm (by
            rintro p (hp | hp)
            · exact hsw (hVbd j 2) (hVbd j 1) (fun a b ha hb hs => (hVTB j).symm ▸
                Or.inl (Or.inr ⟨b, a, hb, ha, (add_comm b a).trans hs, by rw [add_comm]⟩)) p hp
            · exact hsw h0 (hVbd j 1) (fun a b ha hb hs => (hVTB j).symm ▸
                Or.inl (Or.inl ⟨a, b, ha, hb, hs, rfl⟩)) p hp) (hMnear i hij),
        by simp [(outline_perm A (Φ B) (Φ C)).2.2.2.1]⟩
    have e3 : ElementaryMove (Function.update M j (outline A (Φ B) (Φ C)))
        (Function.update M j (Φ '' TB j)) :=
      ⟨elementaryMove_right_isTriangleSet e2, j, Φ B, Φ C, A, Φ A, (affIndep3_perm i2).2.2.1,
        by simp [(outline_perm A (Φ B) (Φ C)).2.2.1],
        (not_mem_line_iff_affIndep3 (affIndep3_ne (affIndep3_perm i2).2.2.1).1).mpr
          (affIndep3_perm i3).2.2.1,
        fun i hij => by
          rw [Function.update_of_ne hij]
          exact hnear_disj hij.symm (by
            rintro p (hp | hp)
            · exact hsw (hVbd j 1) (hVbd j 0) (fun a b ha hb hs => (hVTB j).symm ▸
                Or.inl (Or.inl ⟨b, a, hb, ha, (add_comm b a).trans hs, by rw [add_comm]⟩)) p hp
            · exact hsw (hVbd j 2) (hVbd j 0) (fun a b ha hb hs => (hVTB j).symm ▸
                Or.inr ⟨a, b, ha, hb, hs, rfl⟩) p hp) (hMnear i hij),
        by dsimp only [A, B, C]; simp [hVTB j, affineEquiv_outline, (outline_perm (Φ (V j 0)) (Φ (V j 1)) (Φ (V j 2))).2.2.1]⟩
    exact ⟨combIsotopic_trans (Or.inl (.single e1))
      (combIsotopic_trans (Or.inl (.single e2)) (Or.inl (.single e3))),
      elementaryMove_right_isTriangleSet e3⟩
  have hδ0 : 0 < δ := lt_min (div_pos hε0 real_four_pos) (div_pos zero_lt_one real_four_pos)
  have hself : ∀ i : Fin 3, ∀ q ∈ TB i, ∃ q0 ∈ TB i, ‖q - q0‖ < δ :=
    fun i q hq => ⟨q, hq, by rwa [sub_self, norm_zero]⟩
  have himg : ∀ i : Fin 3, ∀ q ∈ Φ '' TB i, ∃ q0 ∈ TB i, ‖q - q0‖ < δ := fun i q hq => by
    rw [hVTB i, affineEquiv_outline] at hq
    exact hout_near i _ _ _ (hVbd i 0) (hVbd i 1) (hVbd i 2) q hq
  obtain ⟨m0, s0⟩ := htri_move TB 0 hTB rfl (fun i _ => hself i)
  set M1 := Function.update TB 0 (Φ '' TB 0)
  obtain ⟨m1, s1⟩ := htri_move M1 1 s0 rfl (fun i hi => by
    rcases fin3_cases i with rfl | rfl | rfl; exacts [himg 0, (hi rfl).elim, hself 2])
  set M2 := Function.update M1 1 (Φ '' TB 1)
  obtain ⟨m2, _⟩ := htri_move M2 2 s1 rfl (fun i hi => by
    rcases fin3_cases i with rfl | rfl | rfl; exacts [himg 0, himg 1, (hi rfl).elim])
  have hfin : Function.update M2 2 (Φ '' TB 2) = fun i => Φ '' TB i := by
    funext i; refine Set.ext fun p => ?_; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  rw [hfin] at m2
  exact combIsotopic_symm (combIsotopic_trans m0 (combIsotopic_trans m1 m2))

private def stdBasis (i : Fin 3) : E :=
  match i with
  | 0 => !₂[1, 0, 0]
  | 1 => !₂[0, 1, 0]
  | 2 => !₂[0, 0, 1]

private theorem transv_add (i j : Fin 3) (t : ℝ) (u v : E) :
    u + v + (t * (u + v) j) • stdBasis i =
      (u + (t * u j) • stdBasis i) + (v + (t * v j) • stdBasis i) := by
  exact PiLp.ext fun k => by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem transv_smul (i j : Fin 3) (t c : ℝ) (u : E) :
    c • u + (t * (c • u) j) • stdBasis i = c • (u + (t * u j) • stdBasis i) := by
  simp only [PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]; congr 2; ring

private theorem transv_inv (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (u : E) :
    let w := u + (t * u j) • stdBasis i
    w + (-t * w j) • stdBasis i = u := by
  intro w
  have hij0 : (stdBasis i) j = 0 := by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> first | exact (hij rfl).elim | rfl
  have hwj : w j = u j := by simp [w, hij0]
  simp only [hwj, w, add_assoc, ← add_smul, neg_mul, add_neg_cancel, zero_smul, add_zero]

private noncomputable def transvLin (i j : Fin 3) (hij : i ≠ j) (t : ℝ) : E ≃ₗ[ℝ] E :=
  { toFun := fun u => u + (t * u j) • stdBasis i
    map_add' := transv_add i j t
    map_smul' := transv_smul i j t
    invFun := fun u => u + (-t * u j) • stdBasis i
    left_inv := transv_inv i j hij t
    right_inv := fun u => by simpa using transv_inv i j hij (-t) u }

private theorem coord_abs_le_norm (p : E) (j : Fin 3) : |p j| ≤ ‖p‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, ← real_inner_self_eq_norm_sq,
    inner_eq_sum3]
  rcases fin3_cases j with rfl | rfl | rfl <;> (dsimp; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)])

private theorem isoFix_addHom (F : ℝ → E ≃ᵃ[ℝ] E) (h0 : F 0 = AffineEquiv.refl ℝ E)
    (hadd : ∀ a b, (F a).trans (F b) = F (a + b)) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x, |x| < 1 / 2 → ∀ p : E, ‖p‖ ≤ 3 → ‖F x p - p‖ ≤ C * |x|) (t : ℝ) :
    IsoFix (F t) := by
  rcases isoFix_near_id with ⟨δ, hδ, hnear⟩
  set ε := min (1 / 2) (δ / (C + 1))
  have hε : 0 < ε := lt_min half_pos_one (div_pos hδ (add_pos_of_nonneg_of_pos hC zero_lt_one))
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| / ε)
  have hNp : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
  set s := t / ((N : ℝ) + 1)
  have hs : |s| < ε := by
    rw [abs_div, abs_of_pos hNp, div_lt_iff₀ hNp]; linarith [(div_lt_iff₀ hε).mp hN]
  have hone : IsoFix (F s) := hnear _ fun p hp =>
    (hbd s (hs.trans_le (min_le_left _ _)) p hp).trans_lt (calc
      C * |s| ≤ (C + 1) * |s| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < (C + 1) * (δ / (C + 1)) :=
          mul_lt_mul_of_pos_left (hs.trans_le (min_le_right _ _)) (add_pos_of_nonneg_of_pos hC zero_lt_one)
      _ = δ := mul_div_cancel₀ δ (add_pos_of_nonneg_of_pos hC zero_lt_one).ne')
  have hpow : ∀ k : ℕ, IsoFix (F ((k : ℝ) * s)) := fun k => by
    induction k with
    | zero => simpa [h0] using isoFix_refl
    | succ k ih =>
      have := isoFix_trans ih hone
      rwa [hadd, show (k : ℝ) * s + s = (((k + 1 : ℕ) : ℝ)) * s by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]] at this
  have hpN := hpow (N + 1)
  rwa [show (((N + 1 : ℕ) : ℝ)) * s = t by
    simp only [s, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hNp.ne']] at hpN

private theorem isoFix_constVAdd (v : E) : IsoFix (AffineEquiv.constVAdd ℝ E v) := by
  simpa only [one_smul] using isoFix_addHom (fun x => AffineEquiv.constVAdd ℝ E (x • v))
    (AffineEquiv.ext fun p => PiLp.ext fun i => by simp) (fun a b => AffineEquiv.ext fun p => PiLp.ext fun i => by simp [add_smul]; ring) (norm_nonneg v)
    (fun x _ p _ => by simp [norm_smul, mul_comm]) 1

private theorem isoFix_transv (i j : Fin 3) (hij : i ≠ j) (t : ℝ) :
    IsoFix (transvLin i j hij t).toAffineEquiv := by
  have hij0 : (stdBasis i) j = 0 := by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> first | exact (hij rfl).elim | rfl
  have hne : ‖stdBasis i‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le, ← real_inner_self_eq_norm_sq, inner_eq_sum3]
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [stdBasis]
  exact isoFix_addHom (fun x => (transvLin i j hij x).toAffineEquiv)
    (AffineEquiv.ext fun p => by simp [transvLin])
    (fun a b => AffineEquiv.ext fun p => by
      change (p + (a * p j) • stdBasis i) + (b * (p + (a * p j) • stdBasis i) j) • stdBasis i =
        p + ((a + b) * p j) • stdBasis i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hij0, mul_zero, add_zero,
        add_assoc, ← add_smul, add_mul])
    zero_le_three
    (fun x _ p hp => by
      change ‖p + (x * p j) • stdBasis i - p‖ ≤ 3 * |x|
      rw [add_sub_cancel_left, norm_smul, hne, mul_one, Real.norm_eq_abs, abs_mul, mul_comm 3]
      exact mul_le_mul_of_nonneg_left ((coord_abs_le_norm p j).trans hp) (abs_nonneg x)) t

private theorem isoFix_swapXY : IsoFix swapXYEquiv := by
  have h01 : (0 : Fin 3) ≠ 1 := fun k => by cases k
  have h10 : (1 : Fin 3) ≠ 0 := fun k => by cases k
  have heq : ((reflXEquiv.trans (transvLin 0 1 h01 1).toAffineEquiv).trans
      (transvLin 1 0 h10 (-1)).toAffineEquiv).trans (transvLin 0 1 h01 1).toAffineEquiv =
      swapXYEquiv := by
    refine AffineEquiv.ext fun p => ?_; refine vec3_ext ?_ ?_ ?_ <;>
      (simp [reflXEquiv, diagEquiv, transvLin, stdBasis, swapXYEquiv, permCoordEquiv]; try rfl)
  exact heq ▸ isoFix_trans
    (isoFix_trans (isoFix_trans isoFix_reflX (isoFix_transv 0 1 h01 1))
      (isoFix_transv 1 0 h10 (-1))) (isoFix_transv 0 1 h01 1)

private theorem isoFix_rotXZ : IsoFix rotXZEquiv := by
  have h02 : (0 : Fin 3) ≠ 2 := fun k => by cases k
  have h20 : (2 : Fin 3) ≠ 0 := fun k => by cases k
  have heq : ((reflXEquiv.trans (transvLin 0 2 h02 1).toAffineEquiv).trans
      (transvLin 2 0 h20 (-1)).toAffineEquiv).trans (transvLin 0 2 h02 1).toAffineEquiv =
      rotXZEquiv := by
    refine AffineEquiv.ext fun p => ?_; refine vec3_ext ?_ ?_ ?_ <;>
      (simp [reflXEquiv, diagEquiv, transvLin, stdBasis, rotXZEquiv, permCoordEquiv]; try rfl)
  exact heq ▸ isoFix_trans
    (isoFix_trans (isoFix_trans isoFix_reflX (isoFix_transv 0 2 h02 1))
      (isoFix_transv 2 0 h20 (-1))) (isoFix_transv 0 2 h02 1)

private theorem isoFix_swap12 : IsoFix (permCoordEquiv (Equiv.swap (1 : Fin 3) 2)) := by
  have heq : (swapXYEquiv.trans rotXZEquiv).trans swapXYEquiv =
      permCoordEquiv (Equiv.swap (1 : Fin 3) 2) := by
    refine AffineEquiv.ext fun p => ?_; refine vec3_ext ?_ ?_ ?_ <;> rfl
  exact heq ▸ isoFix_trans (isoFix_trans isoFix_swapXY isoFix_rotXZ) isoFix_swapXY

private theorem isoFix_diag0 {s : ℝ} (hs : s ≠ 0) :
    IsoFix (diagEquiv s 1 1 hs one_ne_zero one_ne_zero) := by
  have hpos : ∀ {a : ℝ} (ha : 0 < a), IsoFix (diagEquiv a 1 1 ha.ne' one_ne_zero one_ne_zero) := by
    intro a ha
    have h1 := isoFix_addHom
      (fun x => diagEquiv (Real.exp x) 1 1 (Real.exp_ne_zero x) one_ne_zero one_ne_zero)
      (AffineEquiv.ext fun p => by refine vec3_ext ?_ ?_ ?_ <;> simp [diagEquiv])
      (fun u v => AffineEquiv.ext fun p => vec3_ext
        (by change Real.exp v * (Real.exp u * p 0) = Real.exp (u + v) * p 0
            rw [Real.exp_add]; ring)
        (by simp [diagEquiv]) (by simp [diagEquiv]))
      (add_nonneg zero_le_three zero_le_three)
      (fun x hx p hp => by
        have hre : |Real.exp x - 1| ≤ 2 * |x| := abs_le.mpr
          ⟨by linarith [Real.add_one_le_exp x, neg_abs_le x, abs_nonneg x], by
            have hx1 : x < 1 / 2 := (le_abs_self x).trans_lt hx
            have h2 : Real.exp x * (1 - x) ≤ 1 := by
              calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
                    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-x)])
                      (Real.exp_pos x).le
                _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            rcases le_or_gt (Real.exp x - 1) 0 with hle | hgt
            · linarith [abs_nonneg x]
            · linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ 1 - x) hgt.le,
                le_abs_self x]⟩
        have hsq : ‖diagEquiv (Real.exp x) 1 1 (Real.exp_ne_zero x) one_ne_zero one_ne_zero p - p‖ =
            |Real.exp x - 1| * |p 0| := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
            ← real_inner_self_eq_norm_sq, inner_eq_sum3, mul_pow, sq_abs, sq_abs]
          change (Real.exp x * p 0 - p 0) * (Real.exp x * p 0 - p 0) +
            (1 * p 1 - p 1) * (1 * p 1 - p 1) + (1 * p 2 - p 2) * (1 * p 2 - p 2) = _
          ring
        rw [hsq]
        nlinarith [(coord_abs_le_norm p 0).trans hp, abs_nonneg (Real.exp x - 1), abs_nonneg (p 0)])
      (Real.log a)
    have hdeq : ∀ (b : ℝ) (hb : b ≠ 0), b = a →
        diagEquiv b 1 1 hb one_ne_zero one_ne_zero =
          diagEquiv a 1 1 ha.ne' one_ne_zero one_ne_zero := by rintro _ _ rfl; rfl
    rwa [hdeq _ _ (Real.exp_log ha)] at h1
  rcases lt_or_gt_of_ne hs with hn | hp
  · have hns : 0 < -s := neg_pos.mpr hn
    have heq : reflXEquiv.trans (diagEquiv (-s) 1 1 hns.ne' one_ne_zero one_ne_zero) =
        diagEquiv s 1 1 hs one_ne_zero one_ne_zero :=
      AffineEquiv.ext fun p => vec3_ext (by change -s * (-1 * p 0) = s * p 0; ring)
        (by simp [reflXEquiv, diagEquiv]) (by simp [reflXEquiv, diagEquiv])
    exact heq ▸ isoFix_trans isoFix_reflX (hpos hns)
  · exact hpos hp

private theorem isoFix_diag {s0 s1 s2 : ℝ} (h0 : s0 ≠ 0) (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) :
    IsoFix (diagEquiv s0 s1 s2 h0 h1 h2) := by
  have hd1 : IsoFix (diagEquiv 1 s1 1 one_ne_zero h1 one_ne_zero) := by
    have heq : (swapXYEquiv.trans (diagEquiv s1 1 1 h1 one_ne_zero one_ne_zero)).trans
        swapXYEquiv = diagEquiv 1 s1 1 one_ne_zero h1 one_ne_zero := by
      refine AffineEquiv.ext fun p => ?_; refine vec3_ext ?_ ?_ ?_ <;> (simp [swapXYEquiv, permCoordEquiv, diagEquiv]; try rfl)
    exact heq ▸ isoFix_trans (isoFix_trans isoFix_swapXY (isoFix_diag0 h1)) isoFix_swapXY
  have hd2 : IsoFix (diagEquiv 1 1 s2 one_ne_zero one_ne_zero h2) := by
    have heq : (rotXZEquiv.trans (diagEquiv s2 1 1 h2 one_ne_zero one_ne_zero)).trans
        rotXZEquiv = diagEquiv 1 1 s2 one_ne_zero one_ne_zero h2 := by
      refine AffineEquiv.ext fun p => ?_; refine vec3_ext ?_ ?_ ?_ <;> (simp [rotXZEquiv, permCoordEquiv, diagEquiv]; try rfl)
    exact heq ▸ isoFix_trans (isoFix_trans isoFix_rotXZ (isoFix_diag0 h2)) isoFix_rotXZ
  have heq : ((diagEquiv s0 1 1 h0 one_ne_zero one_ne_zero).trans
      (diagEquiv 1 s1 1 one_ne_zero h1 one_ne_zero)).trans
      (diagEquiv 1 1 s2 one_ne_zero one_ne_zero h2) = diagEquiv s0 s1 s2 h0 h1 h2 := by
    refine AffineEquiv.ext fun p => ?_; refine vec3_ext ?_ ?_ ?_ <;> simp [diagEquiv]
  exact heq ▸ isoFix_trans (isoFix_trans (isoFix_diag0 h0) hd1) hd2

private theorem isoFix_linear (e : E ≃ₗ[ℝ] E) : IsoFix e.toAffineEquiv := by
  have hleft : ∀ {f g : E ≃ₗ[ℝ] E}, IsoFix g.toAffineEquiv →
      IsoFix (f.trans g).toAffineEquiv → IsoFix f.toAffineEquiv := by
    intro f g hg hfg
    have heq : (f.trans g).toAffineEquiv.trans g.toAffineEquiv.symm = f.toAffineEquiv :=
      AffineEquiv.ext fun p => g.symm_apply_apply (f p)
    exact heq ▸ isoFix_trans hfg (isoFix_symm hg)
  have h01 : (0 : Fin 3) ≠ 1 := fun k => by cases k
  have h10 : (1 : Fin 3) ≠ 0 := fun k => by cases k
  have h02 : (0 : Fin 3) ≠ 2 := fun k => by cases k
  have h20 : (2 : Fin 3) ≠ 0 := fun k => by cases k
  have h12 : (1 : Fin 3) ≠ 2 := fun k => by cases k
  have h21 : (2 : Fin 3) ≠ 1 := fun k => by cases k
  -- Step 1: pivot column 0 so (e1 e0) 0 ≠ 0
  have he0_ne : e (stdBasis 0) ≠ 0 := fun h0 => by
    have := e.injective (h0.trans (map_zero e).symm)
    have := congrArg (fun v : E => v 0) this; simp [stdBasis] at this
  have hpiv0 : ∃ g0 : E ≃ₗ[ℝ] E, IsoFix g0.toAffineEquiv ∧
      ((e.trans g0) (stdBasis 0)) 0 ≠ 0 := by
    by_cases k0 : (e (stdBasis 0)) 0 ≠ 0
    · exact ⟨LinearEquiv.refl ℝ E, isoFix_refl, k0⟩
    · by_cases k1 : (e (stdBasis 0)) 1 ≠ 0
      · exact ⟨swapXYEquiv.linear, isoFix_swapXY, k1⟩
      · have k2 : (e (stdBasis 0)) 2 ≠ 0 := fun k2 =>
          he0_ne (vec3_ext (not_not.mp k0) (not_not.mp k1) k2)
        exact ⟨rotXZEquiv.linear, isoFix_rotXZ, k2⟩
  rcases hpiv0 with ⟨g0, hg0, hc0⟩
  refine hleft hg0 ?_
  set e1 := e.trans g0
  set c0 := (e1 (stdBasis 0)) 0
  -- Eliminate (1, 0) and (2, 0)
  let t10 := transvLin 1 0 h10 (-(e1 (stdBasis 0)) 1 / c0)
  let t20 := transvLin 2 0 h20 (-(e1 (stdBasis 0)) 2 / c0)
  refine hleft (f := e1) (g := t10) (isoFix_transv 1 0 h10 _) (hleft (f := e1.trans t10) (g := t20) (isoFix_transv 2 0 h20 _) ?_)
  set e2 := (e1.trans t10).trans t20
  have he2_0 : e2 (stdBasis 0) = !₂[c0, 0, 0] := by
    have hdiv1 : -(e1 (stdBasis 0)) 1 / c0 * c0 = -(e1 (stdBasis 0)) 1 := div_mul_cancel₀ _ hc0
    have hdiv2 : -(e1 (stdBasis 0)) 2 / c0 * c0 = -(e1 (stdBasis 0)) 2 := div_mul_cancel₀ _ hc0
    change t20 (t10 (e1 (stdBasis 0))) = !₂[c0, 0, 0]
    refine vec3_ext ?_ ?_ ?_ <;> (simp only [t10, t20, transvLin, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; dsimp only [c0, stdBasis] at hdiv1 hdiv2 ⊢; linarith)
  -- Step 2: pivot column 1 among rows {1, 2}
  have he2_1ne : (e2 (stdBasis 1)) 1 ≠ 0 ∨ (e2 (stdBasis 1)) 2 ≠ 0 := by
    by_contra hnb; rcases not_or.mp hnb with ⟨k1, k2⟩
    have heq : e2 (stdBasis 1) = e2 (((e2 (stdBasis 1)) 0 / c0) • stdBasis 0) := by
      rw [map_smul, he2_0]
      refine vec3_ext ?_ ?_ ?_ <;>
        simp [not_not.mp k1, not_not.mp k2, div_mul_cancel₀ _ hc0]
    have := congrArg (fun v : E => v 1) (e2.injective heq); simp [stdBasis] at this
  have hpiv1 : ∃ g1 : E ≃ₗ[ℝ] E, IsoFix g1.toAffineEquiv ∧
      (e2.trans g1) (stdBasis 0) = !₂[c0, 0, 0] ∧ ((e2.trans g1) (stdBasis 1)) 1 ≠ 0 := by
    by_cases k1 : (e2 (stdBasis 1)) 1 ≠ 0
    · exact ⟨LinearEquiv.refl ℝ E, isoFix_refl, he2_0, k1⟩
    · exact ⟨(permCoordEquiv (Equiv.swap (1 : Fin 3) 2)).linear, isoFix_swap12,
        by simp [he2_0]; exact vec3_ext rfl rfl rfl, he2_1ne.resolve_left k1⟩
  rcases hpiv1 with ⟨g1, hg1, he3_0, hc1⟩
  refine hleft hg1 ?_
  set e3 := e2.trans g1
  set c1 := (e3 (stdBasis 1)) 1
  let t01 := transvLin 0 1 h01 (-(e3 (stdBasis 1)) 0 / c1)
  let t21 := transvLin 2 1 h21 (-(e3 (stdBasis 1)) 2 / c1)
  refine hleft (f := e3) (g := t01) (isoFix_transv 0 1 h01 _) (hleft (f := e3.trans t01) (g := t21) (isoFix_transv 2 1 h21 _) ?_)
  set e4 := (e3.trans t01).trans t21
  have he4_0 : e4 (stdBasis 0) = !₂[c0, 0, 0] := by
    change t21 (t01 (e3 (stdBasis 0))) = !₂[c0, 0, 0]; rw [he3_0]
    refine vec3_ext ?_ ?_ ?_ <;> simp [t01, t21, transvLin, stdBasis]
  have he4_1 : e4 (stdBasis 1) = !₂[0, c1, 0] := by
    have hdiv0 : -(e3 (stdBasis 1)) 0 / c1 * c1 = -(e3 (stdBasis 1)) 0 := div_mul_cancel₀ _ hc1
    have hdiv2 : -(e3 (stdBasis 1)) 2 / c1 * c1 = -(e3 (stdBasis 1)) 2 := div_mul_cancel₀ _ hc1
    change t21 (t01 (e3 (stdBasis 1))) = !₂[0, c1, 0]
    refine vec3_ext ?_ ?_ ?_ <;> (simp only [t01, t21, transvLin, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; dsimp only [c1, stdBasis] at hdiv0 hdiv2 ⊢; linarith)
  -- Step 3: eliminate (0, 2) and (1, 2), leaving diagEquiv c0 c1 c2
  set c2 := (e4 (stdBasis 2)) 2
  have hc2 : c2 ≠ 0 := fun k2 => by
    have heq : e4 (stdBasis 2) =
        e4 (((e4 (stdBasis 2)) 0 / c0) • stdBasis 0 +
            ((e4 (stdBasis 2)) 1 / c1) • stdBasis 1) := by
      rw [map_add, map_smul, map_smul, he4_0, he4_1]
      refine vec3_ext ?_ ?_ ?_ <;>
        simp [show (e4 (stdBasis 2)) 2 = 0 from k2, div_mul_cancel₀ _ hc0, div_mul_cancel₀ _ hc1]
    have := congrArg (fun v : E => v 2) (e4.injective heq); simp [stdBasis] at this
  let t02 := transvLin 0 2 h02 (-(e4 (stdBasis 2)) 0 / c2)
  let t12 := transvLin 1 2 h12 (-(e4 (stdBasis 2)) 1 / c2)
  refine hleft (f := e4) (g := t02) (isoFix_transv 0 2 h02 _) (hleft (f := e4.trans t02) (g := t12) (isoFix_transv 1 2 h12 _) ?_)
  set e5 := (e4.trans t02).trans t12
  have he5_0 : e5 (stdBasis 0) = !₂[c0, 0, 0] := by
    change t12 (t02 (e4 (stdBasis 0))) = !₂[c0, 0, 0]; rw [he4_0]
    refine vec3_ext ?_ ?_ ?_ <;> simp [t02, t12, transvLin, stdBasis]
  have he5_1 : e5 (stdBasis 1) = !₂[0, c1, 0] := by
    change t12 (t02 (e4 (stdBasis 1))) = !₂[0, c1, 0]; rw [he4_1]
    refine vec3_ext ?_ ?_ ?_ <;> simp [t02, t12, transvLin, stdBasis]
  have he5_2 : e5 (stdBasis 2) = !₂[0, 0, c2] := by
    have hdiv0 : -(e4 (stdBasis 2)) 0 / c2 * c2 = -(e4 (stdBasis 2)) 0 := div_mul_cancel₀ _ hc2
    have hdiv1 : -(e4 (stdBasis 2)) 1 / c2 * c2 = -(e4 (stdBasis 2)) 1 := div_mul_cancel₀ _ hc2
    change t12 (t02 (e4 (stdBasis 2))) = !₂[0, 0, c2]
    refine vec3_ext ?_ ?_ ?_ <;> (simp only [t02, t12, transvLin, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; dsimp only [c2, stdBasis] at hdiv0 hdiv1 ⊢; linarith)
  have he5_eq : e5.toAffineEquiv = diagEquiv c0 c1 c2 hc0 hc1 hc2 := by
    refine AffineEquiv.ext fun p => ?_
    have hp := congrArg e5 (vec3_decomp p)
    simp only [map_add, map_smul] at hp
    change e5 p = !₂[c0 * p 0, c1 * p 1, c2 * p 2]
    rw [hp]; change p 0 • e5 (stdBasis 0) + p 1 • e5 (stdBasis 1) + p 2 • e5 (stdBasis 2) = _
    rw [he5_0, he5_1, he5_2]
    refine vec3_ext ?_ ?_ ?_ <;> simp [mul_comm]
  exact he5_eq ▸ isoFix_diag hc0 hc1 hc2

private theorem isoFix_all (Φ : E ≃ᵃ[ℝ] E) : IsoFix Φ := by
  have heq : Φ.linear.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (Φ 0)) = Φ := by
    refine AffineEquiv.ext fun p => ?_
    have hsub := affineEquiv_sub Φ p 0
    simp only [sub_zero] at hsub
    change Φ 0 + (Φ.linear : E →ₗ[ℝ] E) p = Φ p
    rw [add_comm, ← hsub, sub_add_cancel]
  exact heq ▸ isoFix_trans (isoFix_linear Φ.linear) (isoFix_constVAdd (Φ 0))

private theorem unlinked_coordGenPos_classify {L : Fin 3 → Set E} (h : CoordGenPos L)
    (hunl : ∀ i j : Fin 3, i ≠ j → ¬ IsLinkedPair (L i) (L j)) :
    IsTrivial L ∨ IsBorromean L := by
  have hcyc_classify : ∀ {M : Fin 3 → Set E}, CoordGenPos M →
      AxisNest (M 0) (M 1) → AxisNest (cycTriple M 0) (cycTriple M 1) →
      AxisNest (cycTriple (cycTriple M) 0) (cycTriple (cycTriple M) 1) →
      IsTrivial M ∨ CombIsotopic M TB := by
    intro M hM n0 n1 n2
    by_cases h0 : (0 : E) ∈ convexHull ℝ (M 0)
    · exact Or.inr (concurrent_cycle_to_TB hM n0 n1 n2 h0)
    · exact Or.inl (nonconcurrent_cycle_isTrivial hM n0 n1 n2 h0)
  have hu01 : ¬ IsLinkedPair (L 0) (L 1) := hunl 0 1 (fun k => by cases k)
  have hu12 : ¬ IsLinkedPair (cycTriple L 0) (cycTriple L 1) := fun k =>
    hunl 1 2 (fun e => by cases e) ((affineEquiv_isLinkedPair cycEquiv).mp k)
  have hu20 : ¬ IsLinkedPair (cycTriple (cycTriple L) 0) (cycTriple (cycTriple L) 1) := fun k =>
    hunl 2 0 (fun e => by cases e)
      ((affineEquiv_isLinkedPair cycEquiv).mp ((affineEquiv_isLinkedPair cycEquiv).mp k))
  have hcg1 := cycTriple_coordGenPos h
  have hcg2 := cycTriple_coordGenPos hcg1
  have c0 := axis_pair_cases h hu01
  have c1 := axis_pair_cases hcg1 hu12
  have c2 := axis_pair_cases hcg2 hu20
  have hpull1 : ∀ {K : Fin 3 → Set E} {i j : Fin 3},
      Disjoint (convexHull ℝ (cycTriple K i)) (cycTriple K j) →
      Disjoint (convexHull ℝ (K (i + 1))) (K (j + 1)) := fun hd => by
    change Disjoint (convexHull ℝ (cycEquiv '' _)) (cycEquiv '' _) at hd
    rwa [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective] at hd
  have hpull2 : ∀ {i j : Fin 3},
      Disjoint (convexHull ℝ (cycTriple (cycTriple L) i)) (cycTriple (cycTriple L) j) →
      Disjoint (convexHull ℝ (L (i + 1 + 1))) (L (j + 1 + 1)) := fun hd =>
    hpull1 (hpull1 hd)
  -- Check if any vertex i ∈ {0, 1, 2} has hull disjoint from both others
  by_cases hf0 : Disjoint (convexHull ℝ (L 0)) (L 1) ∧ Disjoint (convexHull ℝ (L 0)) (L 2)
  · exact Or.inl (free0_isTrivial h hf0.1 hf0.2 (hunl 1 2 (fun k => by cases k)))
  by_cases hf1 : Disjoint (convexHull ℝ (cycTriple L 0)) (cycTriple L 1) ∧
      Disjoint (convexHull ℝ (cycTriple L 0)) (cycTriple L 2)
  · exact Or.inl (cycTriple_isTrivial (free0_isTrivial hcg1 hf1.1 hf1.2
      (fun k => hunl 2 0 (fun e => by cases e) ((affineEquiv_isLinkedPair cycEquiv).mp k))))
  by_cases hf2 : Disjoint (convexHull ℝ (cycTriple (cycTriple L) 0)) (cycTriple (cycTriple L) 1) ∧
      Disjoint (convexHull ℝ (cycTriple (cycTriple L) 0)) (cycTriple (cycTriple L) 2)
  · exact Or.inl (cycTriple_isTrivial (cycTriple_isTrivial (free0_isTrivial hcg2 hf2.1 hf2.2
      (fun k => hunl 0 1 (fun e => by cases e)
        ((affineEquiv_isLinkedPair cycEquiv).mp ((affineEquiv_isLinkedPair cycEquiv).mp k))))))
  have hd01_of : Disjoint (convexHull ℝ (L 0)) (L 1) ∨ AxisNest (L 1) (L 0) :=
    c0.elim (fun k => Or.inl k.1)
      (fun k => k.elim (fun n => Or.inl (axisNest_disjoint h.1.2.1 h.1.2.2.1 n)) Or.inr)
  have hd10_of : Disjoint (convexHull ℝ (cycTriple L 0)) (cycTriple L 2) ∨ AxisNest (L 0) (L 1) :=
    c0.elim (fun k => Or.inl (by
        change Disjoint (convexHull ℝ (cycEquiv '' L 1)) (cycEquiv '' L 0)
        rw [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective]; exact k.2))
      (fun k => k.elim Or.inr fun n => Or.inl (by
        change Disjoint (convexHull ℝ (cycEquiv '' L 1)) (cycEquiv '' L 0)
        rw [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective]
        exact axisNest_disjoint_rev h.1.2.1 h.1.2.2.1 n))
  have hd12_of : Disjoint (convexHull ℝ (cycTriple L 0)) (cycTriple L 1) ∨
      AxisNest (cycTriple L 1) (cycTriple L 0) :=
    c1.elim (fun k => Or.inl k.1)
      (fun k => k.elim (fun n => Or.inl (axisNest_disjoint hcg1.1.2.1 hcg1.1.2.2.1 n)) Or.inr)
  have hd21_of : Disjoint (convexHull ℝ (cycTriple (cycTriple L) 0)) (cycTriple (cycTriple L) 2) ∨
      AxisNest (cycTriple L 0) (cycTriple L 1) :=
    c1.elim (fun k => Or.inl (by
        change Disjoint (convexHull ℝ (cycEquiv '' cycTriple L 1)) (cycEquiv '' cycTriple L 0)
        rw [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective]; exact k.2))
      (fun k => k.elim Or.inr fun n => Or.inl (by
        change Disjoint (convexHull ℝ (cycEquiv '' cycTriple L 1)) (cycEquiv '' cycTriple L 0)
        rw [← affineEquiv_convexHull, Set.disjoint_image_iff cycEquiv.injective]
        exact axisNest_disjoint_rev hcg1.1.2.1 hcg1.1.2.2.1 n))
  have hd20_of : Disjoint (convexHull ℝ (cycTriple (cycTriple L) 0)) (cycTriple (cycTriple L) 1) ∨
      AxisNest (cycTriple (cycTriple L) 1) (cycTriple (cycTriple L) 0) :=
    c2.elim (fun k => Or.inl k.1)
      (fun k => k.elim (fun n => Or.inl (axisNest_disjoint hcg2.1.2.1 hcg2.1.2.2.1 n)) Or.inr)
  have hd02_of : Disjoint (convexHull ℝ (L 0)) (L 2) ∨
      AxisNest (cycTriple (cycTriple L) 0) (cycTriple (cycTriple L) 1) :=
    c2.elim (fun k => Or.inl (hpull2 k.2))
      (fun k => k.elim Or.inr fun n =>
        Or.inl (hpull2 (axisNest_disjoint_rev hcg2.1.2.1 hcg2.1.2.2.1 n)))
  have hcycles : (AxisNest (L 0) (L 1) ∧ AxisNest (cycTriple L 0) (cycTriple L 1) ∧
      AxisNest (cycTriple (cycTriple L) 0) (cycTriple (cycTriple L) 1)) ∨
    (AxisNest (L 1) (L 0) ∧ AxisNest (cycTriple L 1) (cycTriple L 0) ∧
      AxisNest (cycTriple (cycTriple L) 1) (cycTriple (cycTriple L) 0)) := by
    rcases hd01_of with d01 | r0
    · refine Or.inl ?_
      have n2 := hd02_of.resolve_left fun d02 => hf0 ⟨d01, d02⟩
      have d20 := hd20_of.resolve_right (axisNest_asymm n2)
      have n1 := hd21_of.resolve_left fun d21 => hf2 ⟨d20, d21⟩
      have d12 := hd12_of.resolve_right (axisNest_asymm n1)
      exact ⟨hd10_of.resolve_left fun d10 => hf1 ⟨d12, d10⟩, n1, n2⟩
    · refine Or.inr ?_
      have d10 := hd10_of.resolve_right fun n0 => axisNest_asymm n0 r0
      have r1 := hd12_of.resolve_left fun d12 => hf1 ⟨d12, d10⟩
      have d21 := hd21_of.resolve_right fun n1 => axisNest_asymm n1 r1
      exact ⟨r0, r1, hd20_of.resolve_left fun d20 => hf2 ⟨d20, d21⟩⟩
  rcases hcycles with ⟨n0, n1, n2⟩ | ⟨r0, r1, r2⟩
  · exact (hcyc_classify h n0 n1 n2).imp id fun hc => ⟨Equiv.refl _, hc⟩
  · obtain ⟨s0, s1, s2⟩ := axisNest_rev_to_swap r0 r1 r2
    rcases hcyc_classify (swapTriple_coordGenPos h) s0 s1 s2 with ht | hc
    · exact Or.inl (swapTriple_isTrivial ht)
    · refine Or.inr ⟨Equiv.swap (1 : Fin 3) 2, ?_⟩
      have h1 := affineEquiv_combIsotopic swapXYEquiv.symm hc
      have heq : (fun i => swapXYEquiv.symm '' swapTriple L i) =
          L ∘ Equiv.swap (1 : Fin 3) 2 := by funext i; refine Set.ext fun p => ?_; simp [swapTriple]
      rw [heq] at h1
      have h2 := combIsotopic_trans h1 (isoFix_all swapXYEquiv.symm)
      have h3 := perm_combIsotopic (Equiv.swap (1 : Fin 3) 2) h2
      have hll : (L ∘ Equiv.swap (1 : Fin 3) 2) ∘ Equiv.swap (1 : Fin 3) 2 = L := by
        funext i; refine Set.ext fun p => ?_; simp
      rwa [hll] at h3

/-- **Conjecture 6(a)** (E. Kogan, Classification Conjecture): every unordered triple of pairwise
disjoint non-degenerate triangles in 3-space is trivial, Borromean, or of type 1, 2 or 3. -/
theorem arxiv_1908_03865 : ∀ L : Fin 3 → Set E, IsTriangleSet L →
    IsTrivial L ∨ IsBorromean L ∨ IsOfType 1 L ∨ IsOfType 2 L ∨ IsOfType 3 L := by
  intro L hL
  have hpair : ∀ j k : Fin 3, j < k → ¬ IsLinkedPair (L j) (L k) → IsTrivialPair (L j) (L k) :=
    fun j k hjk => pair_linked_or_trivial (hL.1 j) (hL.1 k) (hL.2 j k hjk.ne)
  set S : Set (Fin 3 × Fin 3) := {p | p.1 < p.2 ∧ IsLinkedPair (L p.1) (L p.2)}
  let U : Set (Fin 3 × Fin 3) := {(0, 1), (0, 2), (1, 2)}
  have hsub : S ⊆ U := by
    rintro ⟨j, k⟩ ⟨hjk, _⟩
    rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
    · exact (lt_irrefl _ hjk).elim
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact absurd hjk (fun h => by cases h)
    · exact (lt_irrefl _ hjk).elim
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact absurd hjk (fun h => by cases h)
    · exact absurd (Nat.le_of_lt (show (2 : ℕ) < 1 from hjk)) (Nat.not_succ_le_self 1)
    · exact (lt_irrefl _ hjk).elim
  have hUfin : U.Finite :=
    ((Set.finite_singleton _).insert _).insert _
  have hUle : S.ncard ≤ 3 := calc
    S.ncard ≤ U.ncard := Set.ncard_le_ncard hsub hUfin
    _ ≤ ({(0, 2), (1, 2)} : Set (Fin 3 × Fin 3)).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ ({((1 : Fin 3), (2 : Fin 3))} : Set (Fin 3 × Fin 3)).ncard + 1 + 1 :=
        add_le_add (Set.ncard_insert_le _ _) le_rfl
    _ = 3 := by rw [Set.ncard_singleton]
  have hcases : S.ncard = 0 ∨ S.ncard = 1 ∨ S.ncard = 2 ∨ S.ncard = 3 :=
    match S.ncard, hUle with
    | 0, _ => Or.inl rfl
    | 1, _ => Or.inr (Or.inl rfl)
    | 2, _ => Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => Or.inr (Or.inr (Or.inr rfl))
    | n + 4, hk => absurd (le_trans (Nat.le_add_left 4 n) hk) (Nat.not_succ_le_self 3)
  rcases hcases with h0 | h1 | h2 | h3
  · have hemp : S = ∅ := (Set.ncard_eq_zero (hUfin.subset hsub)).mp h0
    have hunl_lt : ∀ j k : Fin 3, j < k → ¬ IsLinkedPair (L j) (L k) := fun j k hjk hl => by
      have : (j, k) ∈ (∅ : Set (Fin 3 × Fin 3)) := hemp ▸ ⟨hjk, hl⟩
      exact Set.notMem_empty _ this
    have hunl : ∀ j k : Fin 3, j ≠ k → ¬ IsLinkedPair (L j) (L k) := fun j k hjk =>
      (lt_or_gt_of_ne hjk).elim (hunl_lt j k) fun hkj ⟨a, b⟩ => hunl_lt k j hkj ⟨b, a⟩
    rcases to_coordGenPos hL with ⟨Φ, L', hiso, hgp⟩
    have hunl' : ∀ j k : Fin 3, j ≠ k → ¬ IsLinkedPair (L' j) (L' k) := fun j k hjk hl' =>
      hunl j k hjk ((affineEquiv_isLinkedPair Φ).mp
        ((isLinkedPair_combIsotopic_iff (affineEquiv_isTriangleSet Φ hL) hiso hjk).mpr hl'))
    rcases unlinked_coordGenPos_classify hgp hunl' with htriv | ⟨σ, hbor⟩
    · have h1 : IsTrivial (fun i => Φ '' L i) :=
        (isTrivial_uCombIsotopic_iff ⟨Equiv.refl _, hiso⟩).mpr htriv
      have h2 := affineEquiv_isTrivial Φ.symm h1
      have heq : (fun i => Φ.symm '' (Φ '' L i)) = L := funext fun i => Set.ext fun p => ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact (Φ.symm_apply_apply q).symm ▸ hq, fun hp => ⟨Φ p, ⟨p, hp, rfl⟩, Φ.symm_apply_apply p⟩⟩
      exact Or.inl (heq ▸ h2)
    · refine Or.inr (Or.inl ⟨σ, ?_⟩)
      have h1 := affineEquiv_combIsotopic Φ.symm (combIsotopic_trans hiso hbor)
      have heq1 : (fun i => Φ.symm '' (Φ '' L i)) = L := funext fun i => Set.ext fun p => ⟨by rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact (Φ.symm_apply_apply q).symm ▸ hq, fun hp => ⟨Φ p, ⟨p, hp, rfl⟩, Φ.symm_apply_apply p⟩⟩
      have heq2 : (fun i => Φ.symm '' (TB ∘ σ) i) = (fun i => Φ.symm '' TB i) ∘ σ := rfl
      rw [heq1, heq2] at h1
      exact combIsotopic_trans h1 (perm_combIsotopic σ (isoFix_all Φ.symm))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, hpair⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hpair⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, hpair⟩)))

end Arxiv190803865

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03865.main :=
  Arxiv190803865.arxiv_1908_03865
