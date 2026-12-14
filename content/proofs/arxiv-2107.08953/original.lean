import OMAStatements.S_arxiv_2107_08953

namespace Sol_arxiv_2107_08953

open OMA.S_arxiv_2107_08953
open scoped unitInterval Real

noncomputable section

/-! ### Section 1: The 11-vertex counterexample `G = G₁ ⊔ K₁` (half-stellated octahedron + isolated vertex) -/

/-- Adjacency predicate for `G₁ ⊔ K₁` on `Fin 11`:
- `0..5` are the octahedron vertices `±e₀, ±e₁, ±e₂` (adjacent iff `i / 2 ≠ j / 2`).
- `6..9` are the 4 even-octant apices:
  `6 ↔ {0, 2, 4}`, `7 ↔ {0, 3, 5}`, `8 ↔ {1, 2, 5}`, `9 ↔ {1, 3, 4}`.
- `10` is an isolated vertex. -/
private def gAdj (i j : Fin 11) : Bool :=
  if i == j then false
  else if i.1 < 6 && j.1 < 6 then (i.1 / 2 != j.1 / 2)
  else
    let a := if i.1 < j.1 then i.1 else j.1
    let b := if i.1 < j.1 then j.1 else i.1
    (b == 6 && (a == 0 || a == 2 || a == 4)) ||
    (b == 7 && (a == 0 || a == 3 || a == 5)) ||
    (b == 8 && (a == 1 || a == 2 || a == 5)) ||
    (b == 9 && (a == 1 || a == 3 || a == 4))

private lemma gAdj_symm : ∀ i j : Fin 11, gAdj i j = gAdj j i := by decide
private lemma gAdj_loopless : ∀ i : Fin 11, gAdj i i = false := by decide

private def G11 : SimpleGraph (Fin 11) where
  Adj i j := gAdj i j = true
  symm := ⟨fun _ _ h => by rwa [gAdj_symm]⟩
  loopless := ⟨fun _ h => by rw [gAdj_loopless] at h; cases h⟩

private instance : DecidableRel G11.Adj := fun i j => inferInstanceAs (Decidable (gAdj i j = true))

/-- Integer coordinates of the 11 vertices in `ℤ³ \ {0}`. -/
private def rawPtZ (v : Fin 11) : Fin 3 → Int :=
  match v with
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![0, 0, -1]
  | 6 => ![1, 1, 1]
  | 7 => ![1, -1, -1]
  | 8 => ![-1, 1, -1]
  | 9 => ![-1, -1, 1]
  | 10 => ![-1, -1, -1]

/-- Explicit 3D coordinates of the 11 vertices in `ℝ³ \ {0}`. -/
private def rawPt (v : Fin 11) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (rawPtZ v i : ℝ))

private lemma norm_sq_euc3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_ne_zero_of_coords {x : EuclideanSpace ℝ (Fin 3)}
    (h : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0) : x ≠ 0 := by
  intro hx
  rw [hx] at h
  simp at h

private def normalize3 (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) : Sphere 2 :=
  ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma normalize3_eq_iff {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalize3 x hx = normalize3 y hy ↔ ∃ c : ℝ, 0 < c ∧ x = c • y := by
  constructor
  · intro h
    have hval : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := congrArg Subtype.val h
    refine ⟨‖x‖ / ‖y‖, div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy), ?_⟩
    calc x = ‖x‖ • (‖x‖⁻¹ • x) := by
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      _ = ‖x‖ • (‖y‖⁻¹ • y) := by rw [hval]
      _ = (‖x‖ / ‖y‖) • y := by rw [smul_smul, div_eq_mul_inv]
  · rintro ⟨c, hc, rfl⟩
    apply Subtype.ext
    show ‖c • y‖⁻¹ • (c • y) = ‖y‖⁻¹ • y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
    congr 1
    field_simp [hc.ne', norm_ne_zero_iff.mpr hy]

private lemma rawPtZ_ne_zero : ∀ v : Fin 11, ∃ i : Fin 3, rawPtZ v i ≠ 0 := by decide

private lemma rawPt_ne_zero (v : Fin 11) : rawPt v ≠ 0 := by
  obtain ⟨i, hi⟩ := rawPtZ_ne_zero v
  intro h0
  have hcoord : rawPt v i = 0 := by rw [h0]; rfl
  have : (rawPtZ v i : ℝ) = 0 := hcoord
  exact hi (Int.cast_eq_zero.mp this)

private lemma rawPtZ_det_ne_zero :
    ∀ u v : Fin 11, gAdj u v = true →
      ∃ i j : Fin 3, rawPtZ u i * rawPtZ v j - rawPtZ u j * rawPtZ v i ≠ 0 := by decide

/-- For every edge `(u, v)` of `G11`, `rawPt u` and `rawPt v` are linearly independent in `ℝ³`. -/
private lemma rawPt_linIndep {u v : Fin 11} (h : G11.Adj u v) :
    ∀ a b : ℝ, a • rawPt u + b • rawPt v = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  obtain ⟨i, j, hdetZ⟩ := rawPtZ_det_ne_zero u v h
  have hi : a * (rawPtZ u i : ℝ) + b * (rawPtZ v i : ℝ) = 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hab
    simpa [rawPt] using this
  have hj : a * (rawPtZ u j : ℝ) + b * (rawPtZ v j : ℝ) = 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x j) hab
    simpa [rawPt] using this
  have hdet : (rawPtZ u i : ℝ) * (rawPtZ v j : ℝ) - (rawPtZ u j : ℝ) * (rawPtZ v i : ℝ) ≠ 0 := by
    exact_mod_cast hdetZ
  have ha : ((rawPtZ u i : ℝ) * (rawPtZ v j : ℝ) - (rawPtZ u j : ℝ) * (rawPtZ v i : ℝ)) * a = 0 := by
    linear_combination (rawPtZ v j : ℝ) * hi - (rawPtZ v i : ℝ) * hj
  have hb : ((rawPtZ u i : ℝ) * (rawPtZ v j : ℝ) - (rawPtZ u j : ℝ) * (rawPtZ v i : ℝ)) * b = 0 := by
    linear_combination (rawPtZ u i : ℝ) * hj - (rawPtZ u j : ℝ) * hi
  exact ⟨(mul_eq_zero.mp ha).resolve_left hdet, (mul_eq_zero.mp hb).resolve_left hdet⟩

private lemma rawSeg_ne_zero {u v : Fin 11} (h : G11.Adj u v) (t : I) :
    (1 - (t : ℝ)) • rawPt u + (t : ℝ) • rawPt v ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := rawPt_linIndep h (1 - (t : ℝ)) (t : ℝ) h0
  linarith

/-- Scale-invariant sign function on `ℝ` and `ℤ`. -/
private def sign3 (r : ℝ) : Int :=
  if 0 < r then 1 else if r < 0 then -1 else 0

private def sign3Z (n : Int) : Int :=
  if 0 < n then 1 else if n < 0 then -1 else 0

private lemma sign3_intCast (n : Int) : sign3 (n : ℝ) = sign3Z n := by
  unfold sign3 sign3Z
  by_cases h1 : 0 < n
  · rw [if_pos (by exact_mod_cast h1), if_pos h1]
  · rw [if_neg (by exact_mod_cast h1), if_neg h1]
    by_cases h2 : n < 0
    · rw [if_pos (by exact_mod_cast h2), if_pos h2]
    · rw [if_neg (by exact_mod_cast h2), if_neg h2]

private lemma sign3_smul {c : ℝ} (hc : 0 < c) (r : ℝ) : sign3 (c * r) = sign3 r := by
  unfold sign3
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · have h1 : ¬ 0 < c * r := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le hneg.le)
    have h2 : c * r < 0 := mul_neg_of_pos_of_neg hc hneg
    simp [hneg, h1, h2, not_lt.mpr hneg.le]
  · simp
  · have h1 : 0 < c * r := mul_pos hc hpos
    simp [hpos, h1]

private lemma sign3_convex_of_mul_nonneg {a b : Int} (hab : 0 ≤ a * b)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    sign3 ((1 - t) * (a : ℝ) + t * (b : ℝ)) = sign3Z (a + b) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  unfold sign3 sign3Z
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hb_le : b ≤ 0 := by nlinarith
    have hsum_neg : a + b < 0 := by omega
    have hval_neg : (1 - t) * (a : ℝ) + t * (b : ℝ) < 0 := by
      have ha' : (a : ℝ) < 0 := by exact_mod_cast ha_neg
      have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb_le
      nlinarith
    rw [if_neg (not_lt.mpr hval_neg.le), if_pos hval_neg, if_neg (by omega), if_pos hsum_neg]
  · simp only [Int.cast_zero, mul_zero, zero_add]
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have hb' : t * (b : ℝ) < 0 := mul_neg_of_pos_of_neg ht0 (by exact_mod_cast hb_neg)
      rw [if_neg (not_lt.mpr hb'.le), if_pos hb', if_neg (by omega), if_pos hb_neg]
    · simp
    · have hb' : 0 < t * (b : ℝ) := mul_pos ht0 (by exact_mod_cast hb_pos)
      rw [if_pos hb', if_pos hb_pos]
  · have hb_ge : 0 ≤ b := by nlinarith
    have hsum_pos : 0 < a + b := by omega
    have hval_pos : 0 < (1 - t) * (a : ℝ) + t * (b : ℝ) := by
      have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge
      nlinarith
    rw [if_pos hval_pos, if_pos hsum_pos]

private lemma abs_convex_of_mul_nonneg {a b : Int} (hab : 0 ≤ a * b)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 - t) * (a : ℝ) + t * (b : ℝ)| = (1 - t) * ((|a| : Int) : ℝ) + t * ((|b| : Int) : ℝ) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  by_cases ha : 0 ≤ a
  · by_cases ha0 : a = 0
    · subst ha0; simp [abs_mul, abs_of_nonneg ht0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb : 0 ≤ b := by nlinarith
      have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      rw [abs_of_nonneg (by nlinarith), Int.cast_abs, Int.cast_abs, abs_of_nonneg ha', abs_of_nonneg hb']
  · have ha_neg : a < 0 := lt_of_not_ge ha
    have hb : b ≤ 0 := by nlinarith
    have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha_neg.le
    have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    rw [abs_of_nonpos (by nlinarith), Int.cast_abs, Int.cast_abs, abs_of_nonpos ha', abs_of_nonpos hb']
    ring

private lemma abs_add_of_mul_nonneg {a b : Int} (hab : 0 ≤ a * b) :
    |a + b| = |a| + |b| := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hb : b ≤ 0 := by nlinarith
    rw [abs_of_nonpos (by omega), abs_of_nonpos ha.le, abs_of_nonpos hb]; omega
  · simp
  · have hb : 0 ≤ b := by nlinarith
    rw [abs_of_nonneg (by omega), abs_of_nonneg ha.le, abs_of_nonneg hb]

/-- Scale-invariant geometric signature distinguishing all 11 vertices and all 24 open edge interiors
of `G11`. Comparison bits are active only when all 3 coordinates are nonzero (apex vertices & apex edges). -/
private def sig3 (x : EuclideanSpace ℝ (Fin 3)) : Fin 6 → Int :=
  let s0 := sign3 (x 0)
  let s1 := sign3 (x 1)
  let s2 := sign3 (x 2)
  if s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0 then
    ![s0, s1, s2, sign3 (|x 0| - |x 1|), sign3 (|x 1| - |x 2|), sign3 (|x 0| - |x 2|)]
  else
    ![s0, s1, s2, 0, 0, 0]

private def sig3Z (x : Fin 3 → Int) : Fin 6 → Int :=
  let s0 := sign3Z (x 0)
  let s1 := sign3Z (x 1)
  let s2 := sign3Z (x 2)
  if s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0 then
    ![s0, s1, s2, sign3Z (|x 0| - |x 1|), sign3Z (|x 1| - |x 2|), sign3Z (|x 0| - |x 2|)]
  else
    ![s0, s1, s2, 0, 0, 0]

private lemma sig3_smul {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin 3)) :
    sig3 (c • x) = sig3 x := by
  have hs : ∀ i : Fin 3, sign3 ((c • x) i) = sign3 (x i) := fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul, sign3_smul hc]
  have habs : ∀ i : Fin 3, |(c • x) i| = c * |x i| := fun i => by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
  unfold sig3
  dsimp only
  simp only [hs, habs, ← mul_sub, sign3_smul hc]

private lemma sig3_rawPt_eq (v : Fin 11) : sig3 (rawPt v) = sig3Z (rawPtZ v) := by
  unfold sig3 sig3Z
  dsimp only
  have hc : ∀ i : Fin 3, rawPt v i = (rawPtZ v i : ℝ) := fun _ => rfl
  simp only [hc, sign3_intCast]
  have habs : ∀ i j : Fin 3, sign3 (|(rawPtZ v i : ℝ)| - |(rawPtZ v j : ℝ)|) =
      sign3Z (|rawPtZ v i| - |rawPtZ v j|) := fun i j => by
    rw [← Int.cast_abs, ← Int.cast_abs, ← Int.cast_sub, sign3_intCast]
  simp only [habs]

private def edgeMidSigZ (u v : Fin 11) : Fin 6 → Int :=
  sig3Z (fun i => rawPtZ u i + rawPtZ v i)

private lemma rawPtZ_adj_mul_nonneg :
    ∀ u v : Fin 11, gAdj u v = true → ∀ i : Fin 3, 0 ≤ rawPtZ u i * rawPtZ v i := by decide

private lemma rawPtZ_adj_abs_diff_mul_nonneg :
    ∀ u v : Fin 11, gAdj u v = true →
      sign3Z (rawPtZ u 0 + rawPtZ v 0) ≠ 0 →
      sign3Z (rawPtZ u 1 + rawPtZ v 1) ≠ 0 →
      sign3Z (rawPtZ u 2 + rawPtZ v 2) ≠ 0 →
      ∀ i j : Fin 3, 0 ≤ (|rawPtZ u i| - |rawPtZ u j|) * (|rawPtZ v i| - |rawPtZ v j|) := by decide

private lemma sig3_rawSeg_eq_mid {u v : Fin 11} (h : G11.Adj u v) (t : I)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    sig3 ((1 - (t : ℝ)) • rawPt u + (t : ℝ) • rawPt v) = edgeMidSigZ u v := by
  have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h0 => ht0 (Subtype.ext h0.symm))
  have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h1 => ht1 (Subtype.ext h1))
  let seg : EuclideanSpace ℝ (Fin 3) := (1 - (t : ℝ)) • rawPt u + (t : ℝ) • rawPt v
  have hmul := rawPtZ_adj_mul_nonneg u v h
  have hseg : ∀ i : Fin 3, seg i = (1 - (t : ℝ)) * (rawPtZ u i : ℝ) + (t : ℝ) * (rawPtZ v i : ℝ) :=
    fun i => rfl
  have hs : ∀ i : Fin 3, sign3 (seg i) = sign3Z (rawPtZ u i + rawPtZ v i) := fun i => by
    rw [hseg i]; exact sign3_convex_of_mul_nonneg (hmul i) ht_pos ht_lt
  change sig3 seg = sig3Z (fun i => rawPtZ u i + rawPtZ v i)
  unfold sig3 sig3Z
  dsimp only
  simp only [hs]
  split_ifs with hcond
  · rcases hcond with ⟨hc0, hc1, hc2⟩
    have hdiff := rawPtZ_adj_abs_diff_mul_nonneg u v h hc0 hc1 hc2
    have hcmp : ∀ i j : Fin 3,
        sign3 (|seg i| - |seg j|) = sign3Z (|rawPtZ u i + rawPtZ v i| - |rawPtZ u j + rawPtZ v j|) := by
      intro i j
      rw [hseg i, hseg j, abs_convex_of_mul_nonneg (hmul i) t.2.1 t.2.2,
        abs_convex_of_mul_nonneg (hmul j) t.2.1 t.2.2,
        abs_add_of_mul_nonneg (hmul i), abs_add_of_mul_nonneg (hmul j)]
      have hrearr : ((1 - (t : ℝ)) * ((|rawPtZ u i| : Int) : ℝ) + (t : ℝ) * ((|rawPtZ v i| : Int) : ℝ)) -
          ((1 - (t : ℝ)) * ((|rawPtZ u j| : Int) : ℝ) + (t : ℝ) * ((|rawPtZ v j| : Int) : ℝ)) =
          (1 - (t : ℝ)) * ((|rawPtZ u i| - |rawPtZ u j| : Int) : ℝ) +
          (t : ℝ) * ((|rawPtZ v i| - |rawPtZ v j| : Int) : ℝ) := by
        push_cast; ring
      have hrearrZ : (|rawPtZ u i| + |rawPtZ v i|) - (|rawPtZ u j| + |rawPtZ v j|) =
          (|rawPtZ u i| - |rawPtZ u j|) + (|rawPtZ v i| - |rawPtZ v j|) := by omega
      rw [hrearr, hrearrZ]
      exact sign3_convex_of_mul_nonneg (hdiff i j) ht_pos ht_lt
    simp only [hcmp]
  · rfl

private lemma rawPt_sig_distinct :
    ∀ u v : Fin 11, u ≠ v → sig3Z (rawPtZ u) ≠ sig3Z (rawPtZ v) := by decide

private lemma edgeMidSig_ne_vertex :
    ∀ u v w : Fin 11, gAdj u v = true → edgeMidSigZ u v ≠ sig3Z (rawPtZ w) := by decide

private lemma edgeMidSig_distinct :
    ∀ u₁ v₁ u₂ v₂ : Fin 11, u₁ < v₁ → gAdj u₁ v₁ = true →
      u₂ < v₂ → gAdj u₂ v₂ = true → (u₁, v₁) ≠ (u₂, v₂) →
      edgeMidSigZ u₁ v₁ ≠ edgeMidSigZ u₂ v₂ := by decide

private def G11Drawing : SphericalDrawing G11 where
  vertex v := normalize3 (rawPt v) (rawPt_ne_zero v)
  arc e t := normalize3 ((1 - (t : ℝ)) • rawPt e.val.1 + (t : ℝ) • rawPt e.val.2)
    (rawSeg_ne_zero e.2.2 t)
  vertex_injective := by
    intro u v h
    by_contra huv
    rw [normalize3_eq_iff] at h
    rcases h with ⟨c, hc, hce⟩
    have hsig := congrArg sig3 hce
    rw [sig3_smul hc, sig3_rawPt_eq u, sig3_rawPt_eq v] at hsig
    exact rawPt_sig_distinct u v huv hsig
  arc_continuous := by
    intro e
    refine Continuous.subtype_mk ?_ _
    have hseg : Continuous (fun t : I => (1 - (t : ℝ)) • rawPt e.val.1 + (t : ℝ) • rawPt e.val.2) :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    exact (hseg.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (rawSeg_ne_zero e.2.2 t))).smul hseg
  arc_injective := by
    intro e t s hts
    rw [normalize3_eq_iff] at hts
    rcases hts with ⟨c, hc, hce⟩
    have h0 : ((1 - (t : ℝ)) - c * (1 - (s : ℝ))) • rawPt e.val.1 +
        ((t : ℝ) - c * (s : ℝ)) • rawPt e.val.2 = 0 := by
      have hsub := sub_eq_zero.mpr hce
      rw [smul_add, smul_smul, smul_smul] at hsub
      calc ((1 - (t : ℝ)) - c * (1 - (s : ℝ))) • rawPt e.val.1 +
            ((t : ℝ) - c * (s : ℝ)) • rawPt e.val.2
          = ((1 - (t : ℝ)) • rawPt e.val.1 + (t : ℝ) • rawPt e.val.2) -
            ((c * (1 - (s : ℝ))) • rawPt e.val.1 + (c * (s : ℝ)) • rawPt e.val.2) := by
            rw [sub_smul (1 - (t : ℝ)), sub_smul (t : ℝ)]; abel
        _ = 0 := hsub
    obtain ⟨h1, h2⟩ := rawPt_linIndep e.2.2 _ _ h0
    have hc1 : c = 1 := by linarith
    rw [hc1, one_mul] at h2
    apply Subtype.ext
    linarith
  arc_start := by
    intro e
    apply Subtype.ext
    simp [normalize3]
  arc_end := by
    intro e
    apply Subtype.ext
    simp [normalize3]
  interior_avoids_vertices := by
    intro e
    rw [Set.disjoint_left]
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ ⟨w, hw⟩
    rw [normalize3_eq_iff] at hw
    rcases hw with ⟨c, hc, hce⟩
    have hsig := congrArg sig3 hce
    rw [sig3_smul hc, sig3_rawSeg_eq_mid e.2.2 t ht0 ht1, sig3_rawPt_eq w] at hsig
    exact edgeMidSig_ne_vertex e.val.1 e.val.2 w e.2.2 hsig.symm
  interiors_disjoint := by
    intro e₁ e₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ⟨ht10, ht11⟩, rfl⟩ ⟨t₂, ⟨ht20, ht21⟩, heq⟩
    rw [normalize3_eq_iff] at heq
    rcases heq with ⟨c, hc, hce⟩
    have hsig := congrArg sig3 hce
    rw [sig3_smul hc, sig3_rawSeg_eq_mid e₁.2.2 t₁ ht10 ht11,
      sig3_rawSeg_eq_mid e₂.2.2 t₂ ht20 ht21] at hsig
    exact edgeMidSig_distinct e₁.val.1 e₁.val.2 e₂.val.1 e₂.val.2
      e₁.2.1 e₁.2.2 e₂.2.1 e₂.2.2 (fun h => hne (Subtype.ext h)) hsig.symm

/-! ### Section 2: Stereographic projection `Sphere 2 \ {p} → ℂ` -/

private lemma sphere2_norm_eq_one (q : Sphere 2) : ‖q.1‖ = 1 := by
  have h := q.2
  rw [Metric.mem_sphere, dist_zero_right] at h
  exact h

private lemma sphere2_sq_sum (q : Sphere 2) :
    q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
  have := norm_sq_euc3 q.1
  rw [sphere2_norm_eq_one q, one_pow] at this
  exact this.symm

private def dot3 (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

private lemma dot3_self (q : Sphere 2) : dot3 q.1 q.1 = 1 := by
  have := sphere2_sq_sum q
  unfold dot3
  linarith [sq (q.1 0), sq (q.1 1), sq (q.1 2)]

private lemma dot3_lt_one_of_ne {p q : Sphere 2} (hne : q ≠ p) : dot3 q.1 p.1 < 1 := by
  have hdiff : (q.1 0 - p.1 0) ^ 2 + (q.1 1 - p.1 1) ^ 2 + (q.1 2 - p.1 2) ^ 2 =
      2 * (1 - dot3 q.1 p.1) := by
    have hq := sphere2_sq_sum q
    have hp := sphere2_sq_sum p
    unfold dot3
    nlinarith
  have hpos : 0 < (q.1 0 - p.1 0) ^ 2 + (q.1 1 - p.1 1) ^ 2 + (q.1 2 - p.1 2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : q.1 0 = p.1 0 := by nlinarith [sq_nonneg (q.1 0 - p.1 0), sq_nonneg (q.1 1 - p.1 1), sq_nonneg (q.1 2 - p.1 2)]
    have h1 : q.1 1 = p.1 1 := by nlinarith [sq_nonneg (q.1 0 - p.1 0), sq_nonneg (q.1 1 - p.1 1), sq_nonneg (q.1 2 - p.1 2)]
    have h2 : q.1 2 = p.1 2 := by nlinarith [sq_nonneg (q.1 0 - p.1 0), sq_nonneg (q.1 1 - p.1 1), sq_nonneg (q.1 2 - p.1 2)]
    apply hne
    apply Subtype.ext
    ext i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  linarith

private lemma dot3_le_one (p q : Sphere 2) : dot3 q.1 p.1 ≤ 1 := by
  by_cases h : q = p
  · subst h; rw [dot3_self]
  · exact (dot3_lt_one_of_ne h).le

private lemma exists_onb_of_sphere2 (p : Sphere 2) :
    ∃ u v : EuclideanSpace ℝ (Fin 3),
      dot3 u u = 1 ∧ dot3 v v = 1 ∧
      dot3 u p.1 = 0 ∧ dot3 v p.1 = 0 ∧ dot3 u v = 0 := by
  let e : EuclideanSpace ℝ (Fin 3) :=
    if |p.1 0| < 1 / 2 then WithLp.toLp 2 ![1, 0, 0] else WithLp.toLp 2 ![0, 1, 0]
  have he_not_par : 0 < dot3 e e - (dot3 e p.1) ^ 2 := by
    have hp := sphere2_sq_sum p
    by_cases h0 : |p.1 0| < 1 / 2
    · have : e = WithLp.toLp 2 ![1, 0, 0] := if_pos h0
      rw [this]
      simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hsq : p.1 0 ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp h0]
      nlinarith
    · have : e = WithLp.toLp 2 ![0, 1, 0] := if_neg h0
      rw [this]
      simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hsq : 1 / 4 ≤ p.1 0 ^ 2 := by
        have hge : 1 / 2 ≤ |p.1 0| := not_lt.mp h0
        nlinarith [sq_abs (p.1 0)]
      nlinarith
  let w : EuclideanSpace ℝ (Fin 3) := e - dot3 e p.1 • p.1
  have hw_dot_p : dot3 w p.1 = 0 := by
    have hp := dot3_self p
    dsimp only [w]
    unfold dot3 at hp ⊢
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(e 0 * p.1 0 + e 1 * p.1 1 + e 2 * p.1 2) * hp
  have hw_pos : 0 < dot3 w w := by
    have hp := dot3_self p
    have heq : dot3 w w = dot3 e e - (dot3 e p.1) ^ 2 := by
      dsimp only [w]
      unfold dot3 at hp ⊢
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (e 0 * p.1 0 + e 1 * p.1 1 + e 2 * p.1 2) ^ 2 * hp
    linarith
  let r := Real.sqrt (dot3 w w)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  have hr2 : r ^ 2 = dot3 w w := Real.sq_sqrt hw_pos.le
  let u : EuclideanSpace ℝ (Fin 3) := r⁻¹ • w
  let v : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![p.1 1 * u 2 - p.1 2 * u 1, p.1 2 * u 0 - p.1 0 * u 2, p.1 0 * u 1 - p.1 1 * u 0]
  have huu : dot3 u u = 1 := by
    have h1 : dot3 u u = r⁻¹ ^ 2 * dot3 w w := by
      unfold dot3 u
      simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1, ← hr2]
    field_simp [hr_pos.ne']
  have hup : dot3 u p.1 = 0 := by
    have h1 : dot3 u p.1 = r⁻¹ * dot3 w p.1 := by
      unfold dot3 u; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1, hw_dot_p, mul_zero]
  have hvp : dot3 v p.1 = 0 := by
    unfold dot3 v
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have huv : dot3 u v = 0 := by
    unfold dot3 v
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hvv : dot3 v v = 1 := by
    have hlag : dot3 v v = dot3 p.1 p.1 * dot3 u u - (dot3 u p.1) ^ 2 := by
      unfold dot3 v
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hlag, dot3_self p, huu, hup]
    norm_num
  exact ⟨u, v, huu, hvv, hup, hvp, huv⟩

private structure StereoFrame (p : Sphere 2) where
  u : EuclideanSpace ℝ (Fin 3)
  v : EuclideanSpace ℝ (Fin 3)
  huu : dot3 u u = 1
  hvv : dot3 v v = 1
  hup : dot3 u p.1 = 0
  hvp : dot3 v p.1 = 0
  huv : dot3 u v = 0

private def StereoFrame.proj {p : Sphere 2} (F : StereoFrame p) (q : Sphere 2) : ℂ :=
  ⟨dot3 q.1 F.u / (1 - dot3 q.1 p.1), dot3 q.1 F.v / (1 - dot3 q.1 p.1)⟩

private lemma dot3_continuous (a : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun q : Sphere 2 => dot3 q.1 a) := by
  unfold dot3
  have hc : ∀ i : Fin 3, Continuous (fun q : Sphere 2 => q.1 i) := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  exact (((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
    ((hc 2).mul continuous_const)

private lemma StereoFrame.proj_continuousOn {p : Sphere 2} (F : StereoFrame p) :
    ContinuousOn F.proj {q : Sphere 2 | q ≠ p} := by
  intro q hq
  have hden : 1 - dot3 q.1 p.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (dot3_lt_one_of_ne hq))
  have hre : ContinuousAt (fun x : Sphere 2 => dot3 x.1 F.u / (1 - dot3 x.1 p.1)) q :=
    (dot3_continuous F.u).continuousAt.div (continuousAt_const.sub (dot3_continuous p.1).continuousAt) hden
  have him : ContinuousAt (fun x : Sphere 2 => dot3 x.1 F.v / (1 - dot3 x.1 p.1)) q :=
    (dot3_continuous F.v).continuousAt.div (continuousAt_const.sub (dot3_continuous p.1).continuousAt) hden
  exact ((Complex.continuous_ofReal.continuousAt.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.comp him).mul (continuousAt_const (y := Complex.I)))).congr
    (Filter.Eventually.of_forall fun x => by
      apply Complex.ext <;>
        simp only [StereoFrame.proj, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, sub_zero, add_zero, zero_add]) |>.continuousWithinAt

/-- Any vector in `ℝ³` orthogonal to 3 orthonormal vectors is `0` (elementary Lagrange cross-product identity). -/
private lemma dot3_ortho_zero {u v p w : EuclideanSpace ℝ (Fin 3)}
    (huu : dot3 u u = 1) (hvv : dot3 v v = 1) (hpp : dot3 p p = 1)
    (hup : dot3 u p = 0) (hvp : dot3 v p = 0) (huv : dot3 u v = 0)
    (hwu : dot3 w u = 0) (hwv : dot3 w v = 0) (hwp : dot3 w p = 0) :
    dot3 w w = 0 := by
  unfold dot3 at *
  generalize u 0 = u0, u 1 = u1, u 2 = u2, v 0 = v0, v 1 = v1, v 2 = v2,
    p 0 = p0, p 1 = p1, p 2 = p2, w 0 = w0, w 1 = w1, w 2 = w2 at *
  set c0 := u1 * v2 - u2 * v1
  set c1 := u2 * v0 - u0 * v2
  set c2 := u0 * v1 - u1 * v0
  have hcc : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 = 1 := by
    have hlag : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 =
        (u0 * u0 + u1 * u1 + u2 * u2) * (v0 * v0 + v1 * v1 + v2 * v2) -
        (u0 * v0 + u1 * v1 + u2 * v2) ^ 2 := by ring
    rw [hlag, huu, hvv, huv]; norm_num
  -- Triple cross product `p × (u × v) = (p · v) u - (p · u) v = 0`
  have hpc0 : p1 * c2 - p2 * c1 = 0 := by
    have h : p1 * c2 - p2 * c1 = (v0 * p0 + v1 * p1 + v2 * p2) * u0 - (u0 * p0 + u1 * p1 + u2 * p2) * v0 := by
      dsimp only [c1, c2]; ring
    rw [h, hvp, hup]; ring
  have hpc1 : p2 * c0 - p0 * c2 = 0 := by
    have h : p2 * c0 - p0 * c2 = (v0 * p0 + v1 * p1 + v2 * p2) * u1 - (u0 * p0 + u1 * p1 + u2 * p2) * v1 := by
      dsimp only [c0, c2]; ring
    rw [h, hvp, hup]; ring
  have hpc2 : p0 * c1 - p1 * c0 = 0 := by
    have h : p0 * c1 - p1 * c0 = (v0 * p0 + v1 * p1 + v2 * p2) * u2 - (u0 * p0 + u1 * p1 + u2 * p2) * v2 := by
      dsimp only [c0, c1]; ring
    rw [h, hvp, hup]; ring
  set cp := c0 * p0 + c1 * p1 + c2 * p2
  have hcp : cp ^ 2 = 1 := by
    have hlag : (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) * (p0 * p0 + p1 * p1 + p2 * p2) =
        cp ^ 2 + (p1 * c2 - p2 * c1) ^ 2 + (p2 * c0 - p0 * c2) ^ 2 + (p0 * c1 - p1 * c0) ^ 2 := by
      dsimp only [cp]; ring
    rw [hcc, hpp, hpc0, hpc1, hpc2] at hlag
    linarith only [hlag]
  have hdiff : (c0 - cp * p0) ^ 2 + (c1 - cp * p1) ^ 2 + (c2 - cp * p2) ^ 2 = 0 := by
    have h1 : (c0 - cp * p0) ^ 2 + (c1 - cp * p1) ^ 2 + (c2 - cp * p2) ^ 2 =
        (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) - 2 * cp * (c0 * p0 + c1 * p1 + c2 * p2) +
        cp ^ 2 * (p0 * p0 + p1 * p1 + p2 * p2) := by ring
    rw [h1, hcc, hpp]; dsimp only [cp] at hcp ⊢; linarith only [hcp]
  have hzero : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z h
    have hx := sq_nonneg x; have hy := sq_nonneg y; have hz := sq_nonneg z
    exact ⟨by nlinarith only [h, hx, hy, hz], by nlinarith only [h, hx, hy, hz], by nlinarith only [h, hx, hy, hz]⟩
  obtain ⟨hd0, hd1, hd2⟩ := hzero _ _ _ hdiff
  have hc0 : c0 = cp * p0 := sub_eq_zero.mp hd0
  have hc1 : c1 = cp * p1 := sub_eq_zero.mp hd1
  have hc2 : c2 = cp * p2 := sub_eq_zero.mp hd2
  have hcw : c0 * w0 + c1 * w1 + c2 * w2 = 0 := by
    rw [hc0, hc1, hc2]
    have : cp * p0 * w0 + cp * p1 * w1 + cp * p2 * w2 = cp * (w0 * p0 + w1 * p1 + w2 * p2) := by ring
    rw [this, hwp, mul_zero]
  -- Triple cross product `w × (u × v) = (w · v) u - (w · u) v = 0`
  have hwc0 : w1 * c2 - w2 * c1 = 0 := by
    have h : w1 * c2 - w2 * c1 = (w0 * v0 + w1 * v1 + w2 * v2) * u0 - (w0 * u0 + w1 * u1 + w2 * u2) * v0 := by
      dsimp only [c1, c2]; ring
    rw [h, hwv, hwu]; ring
  have hwc1 : w2 * c0 - w0 * c2 = 0 := by
    have h : w2 * c0 - w0 * c2 = (w0 * v0 + w1 * v1 + w2 * v2) * u1 - (w0 * u0 + w1 * u1 + w2 * u2) * v1 := by
      dsimp only [c0, c2]; ring
    rw [h, hwv, hwu]; ring
  have hwc2 : w0 * c1 - w1 * c0 = 0 := by
    have h : w0 * c1 - w1 * c0 = (w0 * v0 + w1 * v1 + w2 * v2) * u2 - (w0 * u0 + w1 * u1 + w2 * u2) * v2 := by
      dsimp only [c0, c1]; ring
    rw [h, hwv, hwu]; ring
  have hlagw : (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) * (w0 * w0 + w1 * w1 + w2 * w2) =
      (c0 * w0 + c1 * w1 + c2 * w2) ^ 2 +
      (w1 * c2 - w2 * c1) ^ 2 + (w2 * c0 - w0 * c2) ^ 2 + (w0 * c1 - w1 * c0) ^ 2 := by ring
  rw [hcc, hcw, hwc0, hwc1, hwc2] at hlagw
  linarith only [hlagw]

private lemma StereoFrame.norm_sq_proj {p : Sphere 2} (F : StereoFrame p) {q : Sphere 2} (hq : q ≠ p) :
    ‖F.proj q‖ ^ 2 = (1 + dot3 q.1 p.1) / (1 - dot3 q.1 p.1) := by
  have hden : 0 < 1 - dot3 q.1 p.1 := sub_pos.mpr (dot3_lt_one_of_ne hq)
  have hparseval : (dot3 q.1 F.u) ^ 2 + (dot3 q.1 F.v) ^ 2 + (dot3 q.1 p.1) ^ 2 = 1 := by
    let w : EuclideanSpace ℝ (Fin 3) :=
      q.1 - dot3 q.1 F.u • F.u - dot3 q.1 F.v • F.v - dot3 q.1 p.1 • p.1
    have hwu : dot3 w F.u = 0 := by
      have huu := F.huu; have huv := F.huv; have hup := F.hup
      dsimp only [w]
      unfold dot3 at huu huv hup ⊢
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(q.1 0 * F.u 0 + q.1 1 * F.u 1 + q.1 2 * F.u 2) * huu -
        (q.1 0 * F.v 0 + q.1 1 * F.v 1 + q.1 2 * F.v 2) * huv -
        (q.1 0 * p.1 0 + q.1 1 * p.1 1 + q.1 2 * p.1 2) * hup
    have hwv : dot3 w F.v = 0 := by
      have hvv := F.hvv; have huv := F.huv; have hvp := F.hvp
      dsimp only [w]
      unfold dot3 at hvv huv hvp ⊢
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(q.1 0 * F.u 0 + q.1 1 * F.u 1 + q.1 2 * F.u 2) * huv -
        (q.1 0 * F.v 0 + q.1 1 * F.v 1 + q.1 2 * F.v 2) * hvv -
        (q.1 0 * p.1 0 + q.1 1 * p.1 1 + q.1 2 * p.1 2) * hvp
    have hwp : dot3 w p.1 = 0 := by
      have hpp := dot3_self p; have hup := F.hup; have hvp := F.hvp
      dsimp only [w]
      unfold dot3 at hpp hup hvp ⊢
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -(q.1 0 * F.u 0 + q.1 1 * F.u 1 + q.1 2 * F.u 2) * hup -
        (q.1 0 * F.v 0 + q.1 1 * F.v 1 + q.1 2 * F.v 2) * hvp -
        (q.1 0 * p.1 0 + q.1 1 * p.1 1 + q.1 2 * p.1 2) * hpp
    have hww : dot3 w w = 0 :=
      dot3_ortho_zero F.huu F.hvv (dot3_self p) F.hup F.hvp F.huv hwu hwv hwp
    have hexp : dot3 w w = dot3 q.1 q.1 - (dot3 q.1 F.u) ^ 2 - (dot3 q.1 F.v) ^ 2 - (dot3 q.1 p.1) ^ 2 := by
      have huu := F.huu; have hvv := F.hvv; have hpp := dot3_self p
      have hup := F.hup; have hvp := F.hvp; have huv := F.huv
      dsimp only [w]
      unfold dot3 at huu hvv hpp hup hvp huv ⊢
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        (q.1 0 * F.u 0 + q.1 1 * F.u 1 + q.1 2 * F.u 2) ^ 2 * huu +
        (q.1 0 * F.v 0 + q.1 1 * F.v 1 + q.1 2 * F.v 2) ^ 2 * hvv +
        (q.1 0 * p.1 0 + q.1 1 * p.1 1 + q.1 2 * p.1 2) ^ 2 * hpp +
        2 * (q.1 0 * F.u 0 + q.1 1 * F.u 1 + q.1 2 * F.u 2) *
          (q.1 0 * F.v 0 + q.1 1 * F.v 1 + q.1 2 * F.v 2) * huv +
        2 * (q.1 0 * F.u 0 + q.1 1 * F.u 1 + q.1 2 * F.u 2) *
          (q.1 0 * p.1 0 + q.1 1 * p.1 1 + q.1 2 * p.1 2) * hup +
        2 * (q.1 0 * F.v 0 + q.1 1 * F.v 1 + q.1 2 * F.v 2) *
          (q.1 0 * p.1 0 + q.1 1 * p.1 1 + q.1 2 * p.1 2) * hvp
    rw [hww, dot3_self q] at hexp
    linarith only [hexp]
  have hnorm : ‖F.proj q‖ ^ 2 = (F.proj q).re ^ 2 + (F.proj q).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm]
  simp only [StereoFrame.proj]
  have hnum : (dot3 q.1 F.u) ^ 2 + (dot3 q.1 F.v) ^ 2 = (1 - dot3 q.1 p.1) * (1 + dot3 q.1 p.1) := by
    nlinarith
  field_simp [hden.ne']
  linarith

private lemma StereoFrame.proj_injOn {p : Sphere 2} (F : StereoFrame p) :
    Set.InjOn F.proj {q : Sphere 2 | q ≠ p} := by
  intro q₁ hq₁ q₂ hq₂ heq
  have hden₁ : 0 < 1 - dot3 q₁.1 p.1 := sub_pos.mpr (dot3_lt_one_of_ne hq₁)
  have hden₂ : 0 < 1 - dot3 q₂.1 p.1 := sub_pos.mpr (dot3_lt_one_of_ne hq₂)
  have hns : (1 + dot3 q₁.1 p.1) / (1 - dot3 q₁.1 p.1) =
      (1 + dot3 q₂.1 p.1) / (1 - dot3 q₂.1 p.1) := by
    rw [← F.norm_sq_proj hq₁, ← F.norm_sq_proj hq₂, heq]
  have hdp : dot3 q₁.1 p.1 = dot3 q₂.1 p.1 := by
    have hcross : (1 + dot3 q₁.1 p.1) * (1 - dot3 q₂.1 p.1) =
        (1 + dot3 q₂.1 p.1) * (1 - dot3 q₁.1 p.1) := by
      rwa [div_eq_div_iff hden₁.ne' hden₂.ne'] at hns
    linarith
  have hdu : dot3 q₁.1 F.u = dot3 q₂.1 F.u := by
    have hre := congrArg Complex.re heq
    simp only [StereoFrame.proj, hdp] at hre
    exact (div_left_inj' hden₂.ne').mp hre
  have hdv : dot3 q₁.1 F.v = dot3 q₂.1 F.v := by
    have him := congrArg Complex.im heq
    simp only [StereoFrame.proj, hdp] at him
    exact (div_left_inj' hden₂.ne').mp him
  let w : EuclideanSpace ℝ (Fin 3) := q₁.1 - q₂.1
  have hwu : dot3 w F.u = 0 := by
    dsimp only [w]; unfold dot3 at hdu ⊢; simp only [PiLp.sub_apply]; linarith
  have hwv : dot3 w F.v = 0 := by
    dsimp only [w]; unfold dot3 at hdv ⊢; simp only [PiLp.sub_apply]; linarith
  have hwp : dot3 w p.1 = 0 := by
    dsimp only [w]; unfold dot3 at hdp ⊢; simp only [PiLp.sub_apply]; linarith
  have hww : dot3 w w = 0 :=
    dot3_ortho_zero F.huu F.hvv (dot3_self p) F.hup F.hvp F.huv hwu hwv hwp
  apply Subtype.ext
  ext i
  dsimp only [w] at hww
  unfold dot3 at hww
  simp only [PiLp.sub_apply] at hww
  match i with
  | 0 => nlinarith [sq_nonneg (q₁.1 0 - q₂.1 0), sq_nonneg (q₁.1 1 - q₂.1 1), sq_nonneg (q₁.1 2 - q₂.1 2)]
  | 1 => nlinarith [sq_nonneg (q₁.1 0 - q₂.1 0), sq_nonneg (q₁.1 1 - q₂.1 1), sq_nonneg (q₁.1 2 - q₂.1 2)]
  | 2 => nlinarith [sq_nonneg (q₁.1 0 - q₂.1 0), sq_nonneg (q₁.1 1 - q₂.1 1), sq_nonneg (q₁.1 2 - q₂.1 2)]

/-! ### Section 3: Continuous angle lifting, `angleChange`, `angleChange_square`, and winding numbers -/

/-- The complex unit vector `z / ‖z‖`. -/
private def unitC (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private lemma unitC_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    unitC (z * w) = unitC z * unitC w := by
  unfold unitC
  rw [norm_mul, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz),
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)]

private lemma unitC_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    unitC (z / w) = unitC z / unitC w := by
  unfold unitC
  rw [norm_div, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz),
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)]

private lemma unitC_neg (z : ℂ) : unitC (-z) = -unitC z := by
  unfold unitC; rw [norm_neg, neg_div]

private lemma exp_log_im_eq_unitC {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (((Complex.log z).im : ℝ) * Complex.I) = unitC z := by
  have h1 : Complex.exp (Complex.log z) = z := Complex.exp_log hz
  have hdecomp : Complex.log z = ((Complex.log z).re : ℂ) + ((Complex.log z).im : ℂ) * Complex.I :=
    (Complex.re_add_im (Complex.log z)).symm
  rw [hdecomp, Complex.exp_add, Complex.log_re, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr hz)] at h1
  unfold unitC
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm]
  exact h1

/-- If `‖z - w‖ < ‖w‖` (with `w ≠ 0`), then `0 < (z / w).re`. -/
private lemma div_re_pos_of_norm_sub_lt {z w : ℂ} (hw : w ≠ 0) (h : ‖z - w‖ < ‖w‖) :
    0 < (z / w).re := by
  have h1 : ‖z / w - 1‖ < 1 := by
    rw [show z / w - 1 = (z - w) / w by field_simp [hw], norm_div, div_lt_one (norm_pos_iff.mpr hw)]
    exact h
  have hre : |(z / w).re - 1| ≤ ‖z / w - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z / w - 1)
  linarith [(abs_lt.mp (lt_of_le_of_lt hre h1)).1]

/-- Any continuous path `γ : I → ℂ` avoiding `0` admits a continuous angle lift `θ : I → ℝ`. -/
private lemma exists_angle_lift_I {γ : I → ℂ} (hcont : Continuous γ) (hne : ∀ t : I, γ t ≠ 0) :
    ∃ θ : I → ℝ, Continuous θ ∧ ∀ t : I, unitC (γ t) = Complex.exp ((θ t : ℂ) * Complex.I) := by
  -- Lower bound `δ ≤ ‖γ t‖` on compact `I`
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.norm.continuousOn
  let δ := ‖γ t₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hne t₀)
  have hge : ∀ t : I, δ ≤ ‖γ t‖ := fun t => ht₀ (Set.mem_univ t)
  -- Uniform continuity of `γ` on compact `I`
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨ε, hε, hε_spec⟩ := huc δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    by_contra h0
    have hNz : N = 0 := by omega
    rw [hNz, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hε]
  have hstep : ∀ s t : I, |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) → ‖γ s - γ t‖ < δ := by
    intro s t hst
    rw [← dist_eq_norm]
    apply hε_spec
    rw [Subtype.dist_eq, Real.dist_eq]
    have h1N : 1 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
      rw [div_lt_iff₀ hε] at hN
      linarith
    exact lt_of_le_of_lt hst h1N
  -- Build a continuous lift on `{t : I | (t : ℝ) ≤ (k : ℝ) / N}` by induction on `k ≤ N`
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ θ : I → ℝ, ContinuousOn θ {t : I | (t : ℝ) ≤ (k : ℝ) / (N : ℝ)} ∧
        ∀ t : I, (t : ℝ) ≤ (k : ℝ) / (N : ℝ) → unitC (γ t) = Complex.exp ((θ t : ℂ) * Complex.I) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => (Complex.log (γ 0)).im, continuousOn_const, fun t ht => ?_⟩
      have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
      rw [ht0, exp_log_im_eq_unitC (hne 0)]
    | succ k ih =>
      obtain ⟨θprev, hcont_prev, hlift_prev⟩ := ih (Nat.le_of_succ_le hk)
      let tk : I := ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N),
        div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_succ_le hk) (Nat.cast_nonneg N)⟩
      let θnew : I → ℝ := fun t =>
        if (t : ℝ) ≤ (k : ℝ) / (N : ℝ) then θprev t
        else θprev tk + (Complex.log (γ t / γ tk)).im
      have hre_pos : ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) →
          0 < (γ t / γ tk).re := by
        intro t hlo hhi
        apply div_re_pos_of_norm_sub_lt (hne tk)
        refine lt_of_lt_of_le (hstep t tk ?_) (hge tk)
        rw [abs_le]
        have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
        have hdiff : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; ring
        constructor <;> dsimp only [tk] <;> linarith
      have hright_lift : ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) →
          unitC (γ t) = Complex.exp (((θprev tk + (Complex.log (γ t / γ tk)).im : ℝ) : ℂ) * Complex.I) := by
        intro t hlo hhi
        have hdiv_ne : γ t / γ tk ≠ 0 := div_ne_zero (hne t) (hne tk)
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← hlift_prev tk le_rfl,
          exp_log_im_eq_unitC hdiv_ne, unitC_div (hne t) (hne tk)]
        have hu : unitC (γ tk) ≠ 0 := by
          unfold unitC; exact div_ne_zero (hne tk) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne tk)))
        field_simp [hu]
      have hright_cont : ContinuousOn (fun t : I => θprev tk + (Complex.log (γ t / γ tk)).im)
          {t : I | (k : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)} := by
        intro t ⟨hlo, hhi⟩
        have hmem : γ t / γ tk ∈ Complex.slitPlane := Or.inl (hre_pos t hlo hhi)
        have hc1 : ContinuousAt (fun x : I => γ x / γ tk) t :=
          hcont.continuousAt.div_const (γ tk)
        have hc2 : ContinuousAt (fun x : I => (Complex.log (γ x / γ tk)).im) t :=
          Complex.continuous_im.continuousAt.comp
            (ContinuousAt.comp (f := fun x : I => γ x / γ tk) (g := Complex.log) (continuousAt_clog hmem) hc1)
        exact (continuousAt_const.add hc2).continuousWithinAt
      have hagree : ∀ t : I, (t : ℝ) = (k : ℝ) / (N : ℝ) →
          θprev t = θprev tk + (Complex.log (γ t / γ tk)).im := by
        intro t ht
        have htk : t = tk := Subtype.ext ht
        rw [htk, div_self (hne tk), Complex.log_one, Complex.zero_im, add_zero]
      refine ⟨θnew, ?_, ?_⟩
      · let S₁ : Set I := {t : I | (t : ℝ) ≤ (k : ℝ) / (N : ℝ)}
        let S₂ : Set I := {t : I | (k : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)}
        have hS₁ : IsClosed S₁ := isClosed_le continuous_subtype_val continuous_const
        have hS₂ : IsClosed S₂ :=
          (isClosed_le continuous_const continuous_subtype_val).inter
            (isClosed_le continuous_subtype_val continuous_const)
        have hsub : {t : I | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)} ⊆ S₁ ∪ S₂ := by
          intro t ht
          rcases le_total (t : ℝ) ((k : ℝ) / (N : ℝ)) with hle | hge'
          · exact Or.inl hle
          · exact Or.inr ⟨hge', ht⟩
        have hc₁ : ContinuousOn θnew S₁ :=
          hcont_prev.congr fun t ht => if_pos ht
        have hc₂ : ContinuousOn θnew S₂ := by
          refine hright_cont.congr fun t ⟨hlo, _⟩ => ?_
          dsimp only [θnew]
          by_cases hle : (t : ℝ) ≤ (k : ℝ) / (N : ℝ)
          · rw [if_pos hle, hagree t (le_antisymm hle hlo)]
          · rw [if_neg hle]
        exact (hc₁.union_of_isClosed hc₂ hS₁ hS₂).mono hsub
      · intro t ht
        dsimp only [θnew]
        by_cases hle : (t : ℝ) ≤ (k : ℝ) / (N : ℝ)
        · rw [if_pos hle]; exact hlift_prev t hle
        · rw [if_neg hle]; exact hright_lift t (le_of_not_ge hle) ht
  obtain ⟨θ, hcontθ, hliftθ⟩ := hind N le_rfl
  have hNN : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hNpos.ne')
  have huniv : {t : I | (t : ℝ) ≤ (N : ℝ) / (N : ℝ)} = Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hNN]
    exact t.2.2
  rw [huniv] at hcontθ
  exact ⟨θ, continuousOn_univ.mp hcontθ, fun t => hliftθ t (by rw [hNN]; exact t.2.2)⟩

/-- Two continuous angle lifts of the same nonzero path on `I` differ by a constant. -/
private lemma angle_lift_sub_const {γ : I → ℂ} {θ₁ θ₂ : I → ℝ}
    (h1 : Continuous θ₁) (h2 : Continuous θ₂)
    (hl1 : ∀ t, unitC (γ t) = Complex.exp ((θ₁ t : ℂ) * Complex.I))
    (hl2 : ∀ t, unitC (γ t) = Complex.exp ((θ₂ t : ℂ) * Complex.I)) :
    ∀ t : I, θ₁ t - θ₂ t = θ₁ 0 - θ₂ 0 := by
  have hexp : ∀ t : I, ∃ n : ℤ, θ₁ t - θ₂ t = (n : ℝ) * (2 * Real.pi) := by
    intro t
    have he : Complex.exp (((θ₁ t - θ₂ t : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← hl1 t, ← hl2 t]
      have : Complex.exp ((θ₂ t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      rw [hl2 t, div_self this]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
    refine ⟨n, ?_⟩
    have h1' : ((θ₁ t - θ₂ t : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi) := by
      have : ((θ₁ t - θ₂ t : ℝ) : ℂ) * Complex.I = ((n : ℂ) * (2 * Real.pi)) * Complex.I := by
        rw [hn]; ring
      exact mul_right_cancel₀ Complex.I_ne_zero this
    exact Complex.ofReal_injective (by simpa using h1')
  let f : I → ℤ := fun t => (hexp t).choose
  have hf_eq : ∀ t : I, θ₁ t - θ₂ t = (f t : ℝ) * (2 * Real.pi) := fun t => (hexp t).choose_spec
  have hf_cont : Continuous f := by
    rw [continuous_discrete_rng]
    intro n
    have heq : f ⁻¹' {n} = (fun t => θ₁ t - θ₂ t) ⁻¹' Set.Ioo (((n : ℝ) - 1 / 2) * (2 * Real.pi))
        (((n : ℝ) + 1 / 2) * (2 * Real.pi)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo, hf_eq t]
      have h2pi : 0 < 2 * Real.pi := by positivity
      constructor
      · rintro rfl; constructor <;> nlinarith
      · rintro ⟨hlo, hhi⟩
        have h1' : (n : ℝ) - 1 / 2 < (f t : ℝ) := by nlinarith
        have h2' : (f t : ℝ) < (n : ℝ) + 1 / 2 := by nlinarith
        have hlt : n - 1 < f t := by
          have : ((n - 1 : ℤ) : ℝ) < (f t : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hgt : f t < n + 1 := by
          have : (f t : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    rw [heq]
    exact isOpen_Ioo.preimage (h1.sub h2)
  have hconst : ∀ t : I, f t = f 0 := fun t =>
    isPreconnected_univ.constant hf_cont.continuousOn (Set.mem_univ t) (Set.mem_univ 0)
  intro t
  rw [hf_eq t, hf_eq 0, hconst t]

/-- Total continuous angle change along a path `γ : I → ℂ` avoiding `0`. -/
private def angleChange (γ : I → ℂ) : ℝ := by
  classical
  exact if h : Continuous γ ∧ ∀ t : I, γ t ≠ 0 then
    let θ := (exists_angle_lift_I h.1 h.2).choose
    θ 1 - θ 0
  else 0

private lemma angleChange_eq_of_lift {γ : I → ℂ} (hcont : Continuous γ) (hne : ∀ t : I, γ t ≠ 0)
    {θ : I → ℝ} (hθ : Continuous θ)
    (hlift : ∀ t : I, unitC (γ t) = Complex.exp ((θ t : ℂ) * Complex.I)) :
    angleChange γ = θ 1 - θ 0 := by
  unfold angleChange
  rw [dif_pos ⟨hcont, hne⟩]
  have hspec := (exists_angle_lift_I hcont hne).choose_spec
  have hconst := angle_lift_sub_const hspec.1 hθ hspec.2 hlift 1
  linarith

private lemma exp_angleChange {γ : I → ℂ} (hcont : Continuous γ) (hne : ∀ t : I, γ t ≠ 0) :
    Complex.exp ((angleChange γ : ℂ) * Complex.I) = unitC (γ 1) / unitC (γ 0) := by
  obtain ⟨θ, hθ, hlift⟩ := exists_angle_lift_I hcont hne
  rw [angleChange_eq_of_lift hcont hne hθ hlift, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    ← hlift 1, ← hlift 0]

private lemma angleChange_neg {γ : I → ℂ} (hcont : Continuous γ) (hne : ∀ t : I, γ t ≠ 0) :
    angleChange (fun t => -γ t) = angleChange γ := by
  obtain ⟨θ, hθ, hlift⟩ := exists_angle_lift_I hcont hne
  rw [angleChange_eq_of_lift hcont hne hθ hlift]
  have hlift' : ∀ t : I, unitC (-γ t) = Complex.exp (((θ t + Real.pi : ℝ) : ℂ) * Complex.I) := by
    intro t
    rw [unitC_neg, hlift t, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hneg_c : Continuous (fun t : I => -γ t) := continuous_neg.comp hcont
  have hθp_c : Continuous (fun t : I => θ t + Real.pi) := hθ.add continuous_const
  rw [angleChange_eq_of_lift hneg_c (fun t => neg_ne_zero.mpr (hne t)) hθp_c hlift']
  ring

private lemma angleChange_symm {γ : I → ℂ} (hcont : Continuous γ) (hne : ∀ t : I, γ t ≠ 0) :
    angleChange (fun t => γ (unitInterval.symm t)) = -angleChange γ := by
  obtain ⟨θ, hθ, hlift⟩ := exists_angle_lift_I hcont hne
  rw [angleChange_eq_of_lift hcont hne hθ hlift]
  have hcont' : Continuous (fun t : I => γ (unitInterval.symm t)) := hcont.comp unitInterval.continuous_symm
  have hθ' : Continuous (fun t : I => θ (unitInterval.symm t)) := hθ.comp unitInterval.continuous_symm
  rw [angleChange_eq_of_lift hcont' (fun t => hne _) hθ' (fun t => hlift _)]
  simp only [unitInterval.symm_one, unitInterval.symm_zero]
  ring

private lemma angleChange_const {z : ℂ} (hz : z ≠ 0) :
    angleChange (fun _ : I => z) = 0 := by
  rw [angleChange_eq_of_lift continuous_const (fun _ => hz) continuous_const
    (fun _ => (exp_log_im_eq_unitC hz).symm)]
  ring

/-- Subdividing a path on `[a, b]` + `[b, c]` adds `angleChange`. -/
private lemma angleChange_sub_add {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Set.Icc a c)) (hne : ∀ x ∈ Set.Icc a c, f x ≠ 0) :
    angleChange (fun t : I => f (a + (t : ℝ) * (c - a))) =
    angleChange (fun t : I => f (a + (t : ℝ) * (b - a))) +
    angleChange (fun t : I => f (b + (t : ℝ) * (c - b))) := by
  have hac : a ≤ c := le_trans hab hbc
  have hmap_ac : ∀ t : I, a + (t : ℝ) * (c - a) ∈ Set.Icc a c := fun t =>
    ⟨by nlinarith [t.2.1, hac], by nlinarith [t.2.2, hac]⟩
  have hmap_ab : ∀ t : I, a + (t : ℝ) * (b - a) ∈ Set.Icc a c := fun t =>
    ⟨by nlinarith [t.2.1, hab], by nlinarith [t.2.2, hab, hbc]⟩
  have hmap_bc : ∀ t : I, b + (t : ℝ) * (c - b) ∈ Set.Icc a c := fun t =>
    ⟨by nlinarith [t.2.1, hab, hbc], by nlinarith [t.2.2, hbc]⟩
  have hcont_ac : Continuous (fun t : I => f (a + (t : ℝ) * (c - a))) :=
    hf.comp_continuous (continuous_const.add (continuous_subtype_val.mul continuous_const)) hmap_ac
  have hcont_ab : Continuous (fun t : I => f (a + (t : ℝ) * (b - a))) :=
    hf.comp_continuous (continuous_const.add (continuous_subtype_val.mul continuous_const)) hmap_ab
  have hcont_bc : Continuous (fun t : I => f (b + (t : ℝ) * (c - b))) :=
    hf.comp_continuous (continuous_const.add (continuous_subtype_val.mul continuous_const)) hmap_bc
  by_cases hca : a = c
  · have hba : a = b := le_antisymm hab (hca ▸ hbc)
    have hcb : b = c := le_antisymm hbc (hca ▸ hab)
    subst hba; subst hcb
    simp only [sub_self, mul_zero, add_zero]
    rw [angleChange_const (hne a ⟨le_rfl, le_rfl⟩), add_zero]
  · have hlt : a < c := lt_of_le_of_ne hac hca
    obtain ⟨θ, hθ, hlift⟩ := exists_angle_lift_I hcont_ac (fun t => hne _ (hmap_ac t))
    rw [angleChange_eq_of_lift hcont_ac (fun t => hne _ (hmap_ac t)) hθ hlift]
    let p₁ : I → I := fun t => ⟨(t : ℝ) * ((b - a) / (c - a)),
      mul_nonneg t.2.1 (div_nonneg (sub_nonneg.mpr hab) (sub_pos.mpr hlt).le),
      by
        have hle1 : (b - a) / (c - a) ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
        nlinarith [t.2.1, t.2.2, div_nonneg (sub_nonneg.mpr hab) (sub_pos.mpr hlt).le]⟩
    let p₂ : I → I := fun t => ⟨(b - a) / (c - a) + (t : ℝ) * ((c - b) / (c - a)),
      add_nonneg (div_nonneg (sub_nonneg.mpr hab) (sub_pos.mpr hlt).le)
        (mul_nonneg t.2.1 (div_nonneg (sub_nonneg.mpr hbc) (sub_pos.mpr hlt).le)),
      by
        have h1 : (b - a) / (c - a) + (c - b) / (c - a) = 1 := by
          rw [← add_div, show b - a + (c - b) = c - a by ring, div_self (sub_pos.mpr hlt).ne']
        nlinarith [t.2.2, div_nonneg (sub_nonneg.mpr hbc) (sub_pos.mpr hlt).le]⟩
    have hp₁_cont : Continuous p₁ :=
      Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
    have hp₂_cont : Continuous p₂ :=
      Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
    have h1_eq : ∀ t : I, a + ((p₁ t : I) : ℝ) * (c - a) = a + (t : ℝ) * (b - a) := fun t => by
      dsimp only [p₁]; field_simp [(sub_pos.mpr hlt).ne']
    have h2_eq : ∀ t : I, a + ((p₂ t : I) : ℝ) * (c - a) = b + (t : ℝ) * (c - b) := fun t => by
      dsimp only [p₂]; field_simp [(sub_pos.mpr hlt).ne']; ring
    rw [angleChange_eq_of_lift hcont_ab (fun t => hne _ (hmap_ab t)) (hθ.comp hp₁_cont)
      (fun t => by simpa only [Function.comp_apply, h1_eq t] using hlift (p₁ t))]
    rw [angleChange_eq_of_lift hcont_bc (fun t => hne _ (hmap_bc t)) (hθ.comp hp₂_cont)
      (fun t => by simpa only [Function.comp_apply, h2_eq t] using hlift (p₂ t))]
    have hp10 : p₁ 0 = 0 := Subtype.ext (by simp [p₁])
    have hp11_p20 : p₁ 1 = p₂ 0 := Subtype.ext (by simp [p₁, p₂])
    have hp21 : p₂ 1 = 1 := Subtype.ext (by
      simp only [p₂, Set.Icc.coe_one, one_mul]
      rw [← add_div, show b - a + (c - b) = c - a by ring, div_self (sub_pos.mpr hlt).ne'])
    simp only [Function.comp_apply, hp10, hp11_p20, hp21]
    ring

/-- Concatenation of two paths `γ₁, γ₂ : I → ℂ` with `γ₁ 1 = γ₂ 0`. -/
private def concatPath (γ₁ γ₂ : I → ℂ) (t : I) : ℂ :=
  if h : (t : ℝ) ≤ 1 / 2 then
    γ₁ ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩
  else
    γ₂ ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩

private lemma concatPath_continuous {γ₁ γ₂ : I → ℂ} (h1 : Continuous γ₁) (h2 : Continuous γ₂)
    (hmid : γ₁ 1 = γ₂ 0) : Continuous (concatPath γ₁ γ₂) := by
  let S₁ : Set I := {t : I | (t : ℝ) ≤ 1 / 2}
  let S₂ : Set I := {t : I | 1 / 2 ≤ (t : ℝ)}
  have hS₁ : IsClosed S₁ := isClosed_le continuous_subtype_val continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const continuous_subtype_val
  have huniv : S₁ ∪ S₂ = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂]
    exact le_total (t : ℝ) (1 / 2)
  have hc₁ : ContinuousOn (concatPath γ₁ γ₂) S₁ := by
    let g₁ : I → ℂ := fun t => γ₁ (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)))
    have hg₁ : Continuous g₁ := h1.comp (continuous_projIcc.comp (continuous_const.mul continuous_subtype_val))
    refine hg₁.continuousOn.congr fun t ht => ?_
    have ht' : (t : ℝ) ≤ 1 / 2 := ht
    dsimp only [concatPath, g₁]
    rw [dif_pos ht', Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩]
  have hc₂ : ContinuousOn (concatPath γ₁ γ₂) S₂ := by
    let g₂ : I → ℂ := fun t => γ₂ (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))
    have hg₂ : Continuous g₂ := h2.comp (continuous_projIcc.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    refine hg₂.continuousOn.congr fun t ht => ?_
    have ht' : 1 / 2 ≤ (t : ℝ) := ht
    dsimp only [concatPath, g₂]
    by_cases hle : (t : ℝ) ≤ 1 / 2
    · have hhalf : (t : ℝ) = 1 / 2 := le_antisymm hle ht'
      rw [dif_pos hle]
      have h1' : (⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩ : I) = 1 :=
        Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)
      have h0' : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) = 0 := by
        rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩]
        exact Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)
      rw [h1', h0', hmid]
    · rw [dif_neg hle, Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩]
  rw [← continuousOn_univ, ← huniv]
  exact hc₁.union_of_isClosed hc₂ hS₁ hS₂

private lemma angleChange_concat {γ₁ γ₂ : I → ℂ} (h1 : Continuous γ₁) (h2 : Continuous γ₂)
    (hne1 : ∀ t, γ₁ t ≠ 0) (hne2 : ∀ t, γ₂ t ≠ 0) (hmid : γ₁ 1 = γ₂ 0) :
    angleChange (concatPath γ₁ γ₂) = angleChange γ₁ + angleChange γ₂ := by
  have hc := concatPath_continuous h1 h2 hmid
  have hne : ∀ t : I, concatPath γ₁ γ₂ t ≠ 0 := fun t => by
    unfold concatPath; split_ifs; exact hne1 _; exact hne2 _
  let f : ℝ → ℂ := fun x => concatPath γ₁ γ₂ (Set.projIcc 0 1 zero_le_one x)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := (hc.comp continuous_projIcc).continuousOn
  have hf_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≠ 0 := fun x _ => hne _
  have hsub := angleChange_sub_add (a := 0) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) hf_cont hf_ne
  have heq0 : (fun t : I => f (0 + (t : ℝ) * (1 - 0))) = concatPath γ₁ γ₂ := by
    ext t; simp only [f, zero_add, sub_zero, mul_one, Set.projIcc_val]
  have heq1 : (fun t : I => f (0 + (t : ℝ) * (1 / 2 - 0))) = γ₁ := by
    ext t
    simp only [f, zero_add, sub_zero]
    rw [Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
    unfold concatPath
    rw [dif_pos (by dsimp only; linarith [t.2.2])]
    congr 1; apply Subtype.ext; dsimp only; ring
  have heq2 : (fun t : I => f (1 / 2 + (t : ℝ) * (1 - 1 / 2))) = γ₂ := by
    ext t
    simp only [f]
    rw [Set.projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
    unfold concatPath
    by_cases ht0 : (t : ℝ) = 0
    · rw [dif_pos (by dsimp only; linarith)]
      have h1' : (⟨2 * (1 / 2 + (t : ℝ) * (1 - 1 / 2)), by linarith [t.2.1], by linarith⟩ : I) = 1 :=
        Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)
      rw [h1', hmid]; congr 1; exact Subtype.ext ht0.symm
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      rw [dif_neg (by dsimp only; linarith)]
      congr 1; apply Subtype.ext; dsimp only; ring
  rw [heq0, heq1, heq2] at hsub
  exact hsub

/-- **Square Homotopy Theorem**: For any continuous `H : I × I → ℂ` avoiding `0`,
the signed sum of `angleChange` around the boundary of `I × I` is `0`. -/
private lemma angleChange_square {H : I × I → ℂ} (hcont : Continuous H) (hne : ∀ p : I × I, H p ≠ 0) :
    angleChange (fun s : I => H (s, 0)) + angleChange (fun t : I => H (1, t)) -
    angleChange (fun s : I => H (s, 1)) - angleChange (fun t : I => H (0, t)) = 0 := by
  -- Lower bound `δ ≤ ‖H p‖` on compact `I × I`
  obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.norm.continuousOn
  let δ := ‖H p₀‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hne p₀)
  have hge : ∀ p : I × I, δ ≤ ‖H p‖ := fun p => hp₀ (Set.mem_univ p)
  have huc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨ε, hε, hε_spec⟩ := huc δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    by_contra h0
    have hNz : N = 0 := by omega
    rw [hNz, Nat.cast_zero] at hN
    linarith [div_pos zero_lt_one hε]
  have h1N_lt : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    rw [div_lt_iff₀ hε] at hN
    linarith
  -- Extend `H` to `ℝ × ℝ` via `projIcc`
  let He : ℝ → ℝ → ℂ := fun x y => H (Set.projIcc 0 1 zero_le_one x, Set.projIcc 0 1 zero_le_one y)
  have hHe_cont : Continuous (fun p : ℝ × ℝ => He p.1 p.2) :=
    hcont.comp ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have hHe_ne : ∀ x y : ℝ, He x y ≠ 0 := fun x y => hne _
  -- Grid edge angle changes: horizontal `hEdge i j` on `[i/N, (i+1)/N] × {j/N}` and vertical `vEdge i j` on `{i/N} × [j/N, (j+1)/N]`
  let grid (k : ℕ) : ℝ := (k : ℝ) / (N : ℝ)
  let hEdge (i j : ℕ) : ℝ :=
    angleChange (fun t : I => He (grid i + (t : ℝ) * (grid (i + 1) - grid i)) (grid j))
  let vEdge (i j : ℕ) : ℝ :=
    angleChange (fun t : I => He (grid i) (grid j + (t : ℝ) * (grid (j + 1) - grid j)))
  -- Each grid cell `(i, j)` with `i < N, j < N` has zero boundary sum because `He / He(i/N, j/N)` stays in `{re > 0}`!
  have hcell : ∀ i < N, ∀ j < N,
      hEdge i j + vEdge (i + 1) j - hEdge i (j + 1) - vEdge i j = 0 := by
    intro i hi j hj
    let p_ij : I × I := (Set.projIcc 0 1 zero_le_one (grid i), Set.projIcc 0 1 zero_le_one (grid j))
    let z₀ : ℂ := H p_ij
    have hz₀ : z₀ ≠ 0 := hne p_ij
    let θ₀ : ℝ := (Complex.log z₀).im
    have hθ₀ : unitC z₀ = Complex.exp ((θ₀ : ℂ) * Complex.I) := (exp_log_im_eq_unitC hz₀).symm
    have hre_cell : ∀ x ∈ Set.Icc (grid i) (grid (i + 1)), ∀ y ∈ Set.Icc (grid j) (grid (j + 1)),
        0 < (He x y / z₀).re := by
      intro x hx y hy
      apply div_re_pos_of_norm_sub_lt hz₀
      have hdist : dist (Set.projIcc 0 1 zero_le_one x, Set.projIcc 0 1 zero_le_one y) p_ij < ε := by
        rw [Prod.dist_eq, max_lt_iff]
        have hg_diff : ∀ k : ℕ, grid (k + 1) - grid k = 1 / (N : ℝ) := fun k => by
          dsimp only [grid]; push_cast; ring
        have hx_in : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N)) hx.1,
          le_trans hx.2 (div_le_one_of_le₀ (by exact_mod_cast hi) (Nat.cast_nonneg N))⟩
        have hy_in : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg N)) hy.1,
          le_trans hy.2 (div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg N))⟩
        have hgi_in : grid i ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N),
          div_le_one_of_le₀ (by exact_mod_cast hi.le) (Nat.cast_nonneg N)⟩
        have hgj_in : grid j ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg N),
          div_le_one_of_le₀ (by exact_mod_cast hj.le) (Nat.cast_nonneg N)⟩
        constructor
        · dsimp only [p_ij]
          rw [Subtype.dist_eq, Real.dist_eq, Set.projIcc_of_mem zero_le_one hx_in,
            Set.projIcc_of_mem zero_le_one hgi_in]
          dsimp only
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
          linarith [hx.2, hg_diff i]
        · dsimp only [p_ij]
          rw [Subtype.dist_eq, Real.dist_eq, Set.projIcc_of_mem zero_le_one hy_in,
            Set.projIcc_of_mem zero_le_one hgj_in]
          dsimp only
          rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
          linarith [hy.2, hg_diff j]
      refine lt_of_lt_of_le ?_ (hge p_ij)
      rw [← dist_eq_norm]
      exact hε_spec hdist
    let Φ : ℝ → ℝ → ℝ := fun x y => θ₀ + (Complex.log (He x y / z₀)).im
    have hΦ_lift : ∀ x ∈ Set.Icc (grid i) (grid (i + 1)), ∀ y ∈ Set.Icc (grid j) (grid (j + 1)),
        unitC (He x y) = Complex.exp ((Φ x y : ℂ) * Complex.I) := by
      intro x hx y hy
      have hdiv_ne : He x y / z₀ ≠ 0 := div_ne_zero (hHe_ne x y) hz₀
      dsimp only [Φ]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← hθ₀, exp_log_im_eq_unitC hdiv_ne,
        unitC_div (hHe_ne x y) hz₀]
      have hu : unitC z₀ ≠ 0 := by
        unfold unitC; exact div_ne_zero hz₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀))
      field_simp [hu]
    have hΦ_cont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2)
        (Set.Icc (grid i) (grid (i + 1)) ×ˢ Set.Icc (grid j) (grid (j + 1))) := by
      intro p ⟨hx, hy⟩
      have hmem : He p.1 p.2 / z₀ ∈ Complex.slitPlane := Or.inl (hre_cell p.1 hx p.2 hy)
      have hc1 : ContinuousAt (fun q : ℝ × ℝ => He q.1 q.2 / z₀) p :=
        hHe_cont.continuousAt.div_const z₀
      have hc2 : ContinuousAt (fun q : ℝ × ℝ => (Complex.log (He q.1 q.2 / z₀)).im) p :=
        Complex.continuous_im.continuousAt.comp
          (ContinuousAt.comp (f := fun q : ℝ × ℝ => He q.1 q.2 / z₀) (g := Complex.log)
            (continuousAt_clog hmem) hc1)
      exact (continuousAt_const.add hc2).continuousWithinAt
    have hgi_le : grid i ≤ grid (i + 1) := by
      dsimp only [grid]; gcongr; exact Nat.le_succ i
    have hgj_le : grid j ≤ grid (j + 1) := by
      dsimp only [grid]; gcongr; exact Nat.le_succ j
    have hh_eval : ∀ (y : ℝ), y ∈ Set.Icc (grid j) (grid (j + 1)) →
        angleChange (fun t : I => He (grid i + (t : ℝ) * (grid (i + 1) - grid i)) y) =
        Φ (grid (i + 1)) y - Φ (grid i) y := by
      intro y hy
      let seg : I → ℝ × ℝ := fun t => (grid i + (t : ℝ) * (grid (i + 1) - grid i), y)
      have hseg_c : Continuous seg :=
        (continuous_const.add (continuous_subtype_val.mul continuous_const)).prodMk continuous_const
      have hseg_m : ∀ t : I, seg t ∈ Set.Icc (grid i) (grid (i + 1)) ×ˢ Set.Icc (grid j) (grid (j + 1)) :=
        fun t => ⟨⟨by nlinarith [t.2.1, hgi_le], by nlinarith [t.2.2, hgi_le]⟩, hy⟩
      change angleChange ((fun p : ℝ × ℝ => He p.1 p.2) ∘ seg) = _
      rw [angleChange_eq_of_lift (hHe_cont.comp hseg_c) (fun t => hHe_ne _ _)
        (hΦ_cont.comp_continuous hseg_c hseg_m) (fun t => hΦ_lift _ (hseg_m t).1 _ (hseg_m t).2)]
      simp only [Function.comp_apply, seg, Set.Icc.coe_one, one_mul, add_sub_cancel,
        Set.Icc.coe_zero, zero_mul, add_zero]
    have hv_eval : ∀ (x : ℝ), x ∈ Set.Icc (grid i) (grid (i + 1)) →
        angleChange (fun t : I => He x (grid j + (t : ℝ) * (grid (j + 1) - grid j))) =
        Φ x (grid (j + 1)) - Φ x (grid j) := by
      intro x hx
      let seg : I → ℝ × ℝ := fun t => (x, grid j + (t : ℝ) * (grid (j + 1) - grid j))
      have hseg_c : Continuous seg :=
        continuous_const.prodMk (continuous_const.add (continuous_subtype_val.mul continuous_const))
      have hseg_m : ∀ t : I, seg t ∈ Set.Icc (grid i) (grid (i + 1)) ×ˢ Set.Icc (grid j) (grid (j + 1)) :=
        fun t => ⟨hx, ⟨by nlinarith [t.2.1, hgj_le], by nlinarith [t.2.2, hgj_le]⟩⟩
      change angleChange ((fun p : ℝ × ℝ => He p.1 p.2) ∘ seg) = _
      rw [angleChange_eq_of_lift (hHe_cont.comp hseg_c) (fun t => hHe_ne _ _)
        (hΦ_cont.comp_continuous hseg_c hseg_m) (fun t => hΦ_lift _ (hseg_m t).1 _ (hseg_m t).2)]
      simp only [Function.comp_apply, seg, Set.Icc.coe_one, one_mul, add_sub_cancel,
        Set.Icc.coe_zero, zero_mul, add_zero]
    dsimp only [hEdge, vEdge]
    rw [hh_eval (grid j) ⟨le_rfl, hgj_le⟩, hh_eval (grid (j + 1)) ⟨hgj_le, le_rfl⟩,
      hv_eval (grid i) ⟨le_rfl, hgi_le⟩, hv_eval (grid (i + 1)) ⟨hgi_le, le_rfl⟩]
    ring
  -- Telescope across all `N × N` cells!
  have hsum_cells : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (hEdge i j + vEdge (i + 1) j - hEdge i (j + 1) - vEdge i j) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      hcell i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have htele : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      (hEdge i j + vEdge (i + 1) j - hEdge i (j + 1) - vEdge i j)) =
      (∑ i ∈ Finset.range N, hEdge i 0) + (∑ j ∈ Finset.range N, vEdge N j) -
      (∑ i ∈ Finset.range N, hEdge i N) - (∑ j ∈ Finset.range N, vEdge 0 j) := by
    have hsplit : ∀ i j : ℕ, hEdge i j + vEdge (i + 1) j - hEdge i (j + 1) - vEdge i j =
        (hEdge i j - hEdge i (j + 1)) + (vEdge (i + 1) j - vEdge i j) := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (hEdge i j - hEdge i (j + 1))) =
        (∑ i ∈ Finset.range N, hEdge i 0) - (∑ i ∈ Finset.range N, hEdge i N) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := Finset.sum_range_sub' (fun j => hEdge i j) N
      linarith
    have h2 : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (vEdge (i + 1) j - vEdge i j)) =
        (∑ j ∈ Finset.range N, vEdge N j) - (∑ j ∈ Finset.range N, vEdge 0 j) := by
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_range_sub (fun i => vEdge i j) N
    rw [h1, h2]; ring
  -- Glue horizontal and vertical grid sums using `angleChange_sub_add`
  have hsum_h : ∀ (y : ℝ) (k : ℕ),
      (∑ i ∈ Finset.range k, angleChange (fun t : I => He (grid i + (t : ℝ) * (grid (i + 1) - grid i)) y)) =
      angleChange (fun t : I => He (0 + (t : ℝ) * (grid k - 0)) y) := by
    intro y k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, grid, Nat.cast_zero, zero_div, sub_self,
        mul_zero, add_zero]
      exact (angleChange_const (hHe_ne 0 y)).symm
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h0k : (0 : ℝ) ≤ grid k := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have hkk1 : grid k ≤ grid (k + 1) := by dsimp only [grid]; gcongr; exact Nat.le_succ k
      exact (angleChange_sub_add (f := fun x => He x y) h0k hkk1
        (hHe_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun x _ => hHe_ne x y)).symm
  have hsum_v : ∀ (x : ℝ) (k : ℕ),
      (∑ j ∈ Finset.range k, angleChange (fun t : I => He x (grid j + (t : ℝ) * (grid (j + 1) - grid j)))) =
      angleChange (fun t : I => He x (0 + (t : ℝ) * (grid k - 0))) := by
    intro x k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, grid, Nat.cast_zero, zero_div, sub_self,
        mul_zero, add_zero]
      exact (angleChange_const (hHe_ne x 0)).symm
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h0k : (0 : ℝ) ≤ grid k := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
      have hkk1 : grid k ≤ grid (k + 1) := by dsimp only [grid]; gcongr; exact Nat.le_succ k
      exact (angleChange_sub_add (f := fun y => He x y) h0k hkk1
        (hHe_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y _ => hHe_ne x y)).symm
  have hg0 : grid 0 = 0 := by simp [grid]
  have hgN : grid N = 1 := by simp [grid, Nat.cast_ne_zero.mpr hNpos.ne']
  have hHe0 : ∀ s : I, He (0 + (s : ℝ) * (1 - 0)) 0 = H (s, 0) := fun s => by
    simp only [He, zero_add, sub_zero, mul_one, Set.projIcc_val]
    congr 1; exact Prod.ext rfl (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
  have hHe1 : ∀ s : I, He (0 + (s : ℝ) * (1 - 0)) 1 = H (s, 1) := fun s => by
    simp only [He, zero_add, sub_zero, mul_one, Set.projIcc_val]
    congr 1; exact Prod.ext rfl (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
  have hVe0 : ∀ t : I, He 0 (0 + (t : ℝ) * (1 - 0)) = H (0, t) := fun t => by
    simp only [He, zero_add, sub_zero, mul_one, Set.projIcc_val]
    congr 1; exact Prod.ext (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩) rfl
  have hVe1 : ∀ t : I, He 1 (0 + (t : ℝ) * (1 - 0)) = H (1, t) := fun t => by
    simp only [He, zero_add, sub_zero, mul_one, Set.projIcc_val]
    congr 1; exact Prod.ext (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩) rfl
  have hH0 : (∑ i ∈ Finset.range N, hEdge i 0) = angleChange (fun s : I => H (s, 0)) := by
    dsimp only [hEdge]; rw [hg0, hsum_h 0 N, hgN]; congr 1; ext s; exact hHe0 s
  have hH1 : (∑ i ∈ Finset.range N, hEdge i N) = angleChange (fun s : I => H (s, 1)) := by
    dsimp only [hEdge]; rw [hgN, hsum_h 1 N, hgN]; congr 1; ext s; exact hHe1 s
  have hV0 : (∑ j ∈ Finset.range N, vEdge 0 j) = angleChange (fun t : I => H (0, t)) := by
    dsimp only [vEdge]; rw [hg0, hsum_v 0 N, hgN]; congr 1; ext t; exact hVe0 t
  have hV1 : (∑ j ∈ Finset.range N, vEdge N j) = angleChange (fun t : I => H (1, t)) := by
    dsimp only [vEdge]; rw [hgN, hsum_v 1 N, hgN]; congr 1; ext t; exact hVe1 t
  rw [htele, hH0, hH1, hV0, hV1] at hsum_cells
  exact hsum_cells

private lemma cont_sub_const {f : I → ℂ} (hf : Continuous f) (p : ℂ) :
    Continuous (fun t : I => f t - p) := hf.sub continuous_const

/-- Winding number of a closed 3-arc loop `(a₁, a₂, a₃)` around `p ∈ ℂ`. -/
private def triAngle (a₁ a₂ a₃ : I → ℂ) (p : ℂ) : ℝ :=
  angleChange (fun t => a₁ t - p) + angleChange (fun t => a₂ t - p) + angleChange (fun t => a₃ t - p)

private lemma exists_triWinding {a₁ a₂ a₃ : I → ℂ} {p : ℂ}
    (hc1 : Continuous a₁) (hc2 : Continuous a₂) (hc3 : Continuous a₃)
    (he12 : a₁ 1 = a₂ 0) (he23 : a₂ 1 = a₃ 0) (he31 : a₃ 1 = a₁ 0)
    (hn1 : ∀ t, a₁ t ≠ p) (hn2 : ∀ t, a₂ t ≠ p) (hn3 : ∀ t, a₃ t ≠ p) :
    ∃ k : ℤ, triAngle a₁ a₂ a₃ p = (k : ℝ) * (2 * Real.pi) := by
  have hexp : Complex.exp ((triAngle a₁ a₂ a₃ p : ℂ) * Complex.I) = 1 := by
    unfold triAngle
    rw [Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      exp_angleChange (cont_sub_const hc1 p) (fun t => sub_ne_zero.mpr (hn1 t)),
      exp_angleChange (cont_sub_const hc2 p) (fun t => sub_ne_zero.mpr (hn2 t)),
      exp_angleChange (cont_sub_const hc3 p) (fun t => sub_ne_zero.mpr (hn3 t)),
      he12, he23, he31]
    have hu1 : unitC (a₁ 0 - p) ≠ 0 := by
      unfold unitC; exact div_ne_zero (sub_ne_zero.mpr (hn1 0))
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn1 0))))
    have hu2 : unitC (a₂ 0 - p) ≠ 0 := by
      unfold unitC; exact div_ne_zero (sub_ne_zero.mpr (hn2 0))
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn2 0))))
    have hu3 : unitC (a₃ 0 - p) ≠ 0 := by
      unfold unitC; exact div_ne_zero (sub_ne_zero.mpr (hn3 0))
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn3 0))))
    field_simp [hu1, hu2, hu3]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨k, ?_⟩
  have h1 : ((triAngle a₁ a₂ a₃ p : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi) := by
    have : ((triAngle a₁ a₂ a₃ p : ℝ) : ℂ) * Complex.I = ((k : ℂ) * (2 * Real.pi)) * Complex.I := by
      rw [hk]; ring
    exact mul_right_cancel₀ Complex.I_ne_zero this
  exact Complex.ofReal_injective (by simpa using h1)

private def triWinding (a₁ a₂ a₃ : I → ℂ) (p : ℂ) : ℤ :=
  round (triAngle a₁ a₂ a₃ p / (2 * Real.pi))

private lemma triAngle_eq_winding {a₁ a₂ a₃ : I → ℂ} {p : ℂ}
    (hc1 : Continuous a₁) (hc2 : Continuous a₂) (hc3 : Continuous a₃)
    (he12 : a₁ 1 = a₂ 0) (he23 : a₂ 1 = a₃ 0) (he31 : a₃ 1 = a₁ 0)
    (hn1 : ∀ t, a₁ t ≠ p) (hn2 : ∀ t, a₂ t ≠ p) (hn3 : ∀ t, a₃ t ≠ p) :
    triAngle a₁ a₂ a₃ p = (triWinding a₁ a₂ a₃ p : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := exists_triWinding hc1 hc2 hc3 he12 he23 he31 hn1 hn2 hn3
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : triAngle a₁ a₂ a₃ p / (2 * Real.pi) = (k : ℝ) := by
    rw [hk, mul_div_cancel_right₀ _ h2pi]
  have hwk : triWinding a₁ a₂ a₃ p = k := by
    unfold triWinding; rw [hdiv, round_intCast]
  rw [hwk, hk]

/-- Along any continuous path `β : I → ℂ` disjoint from `a₁ ∪ a₂ ∪ a₃`, `triAngle` is constant. -/
private lemma triAngle_const_along_path {a₁ a₂ a₃ β : I → ℂ}
    (hc1 : Continuous a₁) (hc2 : Continuous a₂) (hc3 : Continuous a₃) (hcβ : Continuous β)
    (he12 : a₁ 1 = a₂ 0) (he23 : a₂ 1 = a₃ 0) (he31 : a₃ 1 = a₁ 0)
    (hd1 : ∀ s t : I, a₁ s ≠ β t) (hd2 : ∀ s t : I, a₂ s ≠ β t) (hd3 : ∀ s t : I, a₃ s ≠ β t) :
    triAngle a₁ a₂ a₃ (β 0) = triAngle a₁ a₂ a₃ (β 1) := by
  have hsq1 := angleChange_square (H := fun p : I × I => a₁ p.1 - β p.2)
    ((hc1.comp continuous_fst).sub (hcβ.comp continuous_snd)) (fun p => sub_ne_zero.mpr (hd1 p.1 p.2))
  have hsq2 := angleChange_square (H := fun p : I × I => a₂ p.1 - β p.2)
    ((hc2.comp continuous_fst).sub (hcβ.comp continuous_snd)) (fun p => sub_ne_zero.mpr (hd2 p.1 p.2))
  have hsq3 := angleChange_square (H := fun p : I × I => a₃ p.1 - β p.2)
    ((hc3.comp continuous_fst).sub (hcβ.comp continuous_snd)) (fun p => sub_ne_zero.mpr (hd3 p.1 p.2))
  dsimp only at hsq1 hsq2 hsq3
  rw [he12] at hsq1
  rw [he23] at hsq2
  rw [he31] at hsq3
  unfold triAngle
  linarith

/-- For `‖p‖` strictly larger than `max ‖a_i t‖`, `triAngle a₁ a₂ a₃ p = 0`. -/
private lemma triAngle_eq_zero_of_large {a₁ a₂ a₃ : I → ℂ} {p : ℂ}
    (hc1 : Continuous a₁) (hc2 : Continuous a₂) (hc3 : Continuous a₃)
    (he12 : a₁ 1 = a₂ 0) (he23 : a₂ 1 = a₃ 0) (he31 : a₃ 1 = a₁ 0)
    (h1 : ∀ t, ‖a₁ t‖ < ‖p‖) (h2 : ∀ t, ‖a₂ t‖ < ‖p‖) (h3 : ∀ t, ‖a₃ t‖ < ‖p‖) :
    triAngle a₁ a₂ a₃ p = 0 := by
  have hp : p ≠ 0 := fun h => by have := h1 0; simp [h] at this; linarith [norm_nonneg (a₁ 0)]
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  let θ₀ := (Complex.log (-p)).im
  have hθ₀ : unitC (-p) = Complex.exp ((θ₀ : ℂ) * Complex.I) := (exp_log_im_eq_unitC hnp).symm
  have hpart : ∀ (a : I → ℂ), Continuous a → (∀ t, ‖a t‖ < ‖p‖) →
      angleChange (fun t => a t - p) =
      (θ₀ + (Complex.log ((a 1 - p) / (-p))).im) - (θ₀ + (Complex.log ((a 0 - p) / (-p))).im) := by
    intro a hca ha
    have hne : ∀ t, a t - p ≠ 0 := fun t h => by
      have heq : a t = p := sub_eq_zero.mp h
      have hlt := ha t
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    have hre : ∀ t, 0 < ((a t - p) / (-p)).re := fun t => by
      apply div_re_pos_of_norm_sub_lt hnp
      simpa [sub_neg_eq_add, norm_neg] using ha t
    have hθc : Continuous (fun t => θ₀ + (Complex.log ((a t - p) / (-p))).im) := by
      refine continuous_const.add (continuous_iff_continuousAt.mpr fun t => ?_)
      have hmem : (a t - p) / (-p) ∈ Complex.slitPlane := Or.inl (hre t)
      have hc1 : ContinuousAt (fun x : I => (a x - p) / (-p)) t :=
        (cont_sub_const hca p).continuousAt.div_const (-p)
      exact Complex.continuous_im.continuousAt.comp
        (ContinuousAt.comp (f := fun x : I => (a x - p) / (-p)) (g := Complex.log)
          (continuousAt_clog hmem) hc1)
    have hlift : ∀ t, unitC (a t - p) =
        Complex.exp (((θ₀ + (Complex.log ((a t - p) / (-p))).im : ℝ) : ℂ) * Complex.I) := by
      intro t
      have hdiv_ne : (a t - p) / (-p) ≠ 0 := div_ne_zero (hne t) hnp
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← hθ₀, exp_log_im_eq_unitC hdiv_ne,
        unitC_div (hne t) hnp]
      have hu : unitC (-p) ≠ 0 := by
        unfold unitC; exact div_ne_zero hnp (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnp))
      field_simp [hu]
    exact angleChange_eq_of_lift (cont_sub_const hca p) hne hθc hlift
  unfold triAngle
  rw [hpart a₁ hc1 h1, hpart a₂ hc2 h2, hpart a₃ hc3 h3, he12, he23, he31]
  ring

/-- **Separation Theorem on `Sphere 2`**: If `a₁, a₂, a₃ : I → Sphere 2` form a closed triangle `T`
avoiding `pInf`, and `b ≠ pInf` satisfies `triWinding (F.proj ∘ a_i) (F.proj b) ≠ 0`, then NO
connected subset `U ⊆ Tᶜ` can contain both `pInf` and `b`. -/
private lemma not_connected_avoiding_tri {pInf b : Sphere 2} (F : StereoFrame pInf)
    {a₁ a₂ a₃ : I → Sphere 2}
    (hc1 : Continuous a₁) (hc2 : Continuous a₂) (hc3 : Continuous a₃)
    (he12 : a₁ 1 = a₂ 0) (he23 : a₂ 1 = a₃ 0) (he31 : a₃ 1 = a₁ 0)
    (hp1 : ∀ t, a₁ t ≠ pInf) (hp2 : ∀ t, a₂ t ≠ pInf) (hp3 : ∀ t, a₃ t ≠ pInf)
    (hb : b ≠ pInf)
    (hw : triWinding (F.proj ∘ a₁) (F.proj ∘ a₂) (F.proj ∘ a₃) (F.proj b) ≠ 0)
    {U : Set (Sphere 2)} (hU_conn : IsConnected U)
    (hpU : pInf ∈ U) (hbU : b ∈ U)
    (hdisj : ∀ t : I, a₁ t ∉ U ∧ a₂ t ∉ U ∧ a₃ t ∉ U) : False := by
  let c₁ := F.proj ∘ a₁
  let c₂ := F.proj ∘ a₂
  let c₃ := F.proj ∘ a₃
  have hcc1 : Continuous c₁ := F.proj_continuousOn.comp_continuous hc1 hp1
  have hcc2 : Continuous c₂ := F.proj_continuousOn.comp_continuous hc2 hp2
  have hcc3 : Continuous c₃ := F.proj_continuousOn.comp_continuous hc3 hp3
  have hce12 : c₁ 1 = c₂ 0 := congrArg F.proj he12
  have hce23 : c₂ 1 = c₃ 0 := congrArg F.proj he23
  have hce31 : c₃ 1 = c₁ 0 := congrArg F.proj he31
  -- Compact upper bound `R` on `‖c_i t‖`
  obtain ⟨t₁, _, ht₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcc1.norm.continuousOn
  obtain ⟨t₂, _, ht₂⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcc2.norm.continuousOn
  obtain ⟨t₃, _, ht₃⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcc3.norm.continuousOn
  let R : ℝ := max (max ‖c₁ t₁‖ ‖c₂ t₂‖) ‖c₃ t₃‖ + 1
  have hR1 : ∀ t, ‖c₁ t‖ < R := fun t => by
    have hle : ‖c₁ t‖ ≤ ‖c₁ t₁‖ := ht₁ (Set.mem_univ t)
    dsimp only [R]; linarith [le_max_left ‖c₁ t₁‖ ‖c₂ t₂‖, le_max_left (max ‖c₁ t₁‖ ‖c₂ t₂‖) ‖c₃ t₃‖]
  have hR2 : ∀ t, ‖c₂ t‖ < R := fun t => by
    have hle : ‖c₂ t‖ ≤ ‖c₂ t₂‖ := ht₂ (Set.mem_univ t)
    dsimp only [R]; linarith [le_max_right ‖c₁ t₁‖ ‖c₂ t₂‖, le_max_left (max ‖c₁ t₁‖ ‖c₂ t₂‖) ‖c₃ t₃‖]
  have hR3 : ∀ t, ‖c₃ t‖ < R := fun t => by
    have hle : ‖c₃ t‖ ≤ ‖c₃ t₃‖ := ht₃ (Set.mem_univ t)
    dsimp only [R]; linarith [le_max_right (max ‖c₁ t₁‖ ‖c₂ t₂‖) ‖c₃ t₃‖]
  have hRpos : 0 < R := by linarith [norm_nonneg (c₁ 0), hR1 0]
  -- Define `Wtilde : Sphere 2 → ℤ` (0 at `pInf`, `triWinding` elsewhere) and prove `ContinuousOn Wtilde U`!
  let Wtilde : Sphere 2 → ℤ := fun q => if q = pInf then 0 else triWinding c₁ c₂ c₃ (F.proj q)
  have hW_cont : ContinuousOn Wtilde U := by
    intro q hqU
    rw [ContinuousWithinAt, nhds_discrete, Filter.tendsto_pure]
    by_cases hqp : q = pInf
    · rw [hqp]
      -- Near `pInf`: `{x | dot3 x pInf > (R² - 1)/(R² + 1)}` is open, contains `pInf`, and has `Wtilde = 0`!
      let thresh : ℝ := (R ^ 2 - 1) / (R ^ 2 + 1)
      let O : Set (Sphere 2) := {x : Sphere 2 | thresh < dot3 x.1 pInf.1}
      have hO_open : IsOpen O := isOpen_lt continuous_const (dot3_continuous pInf.1)
      have hp_O : pInf ∈ O := by
        show thresh < dot3 pInf.1 pInf.1
        rw [dot3_self pInf]
        dsimp only [thresh]
        rw [div_lt_one (by positivity)]
        linarith
      refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hO_open.mem_nhds hp_O)) ?_
      intro x hxO
      dsimp only [Wtilde]
      rw [if_pos rfl]
      by_cases hxp : x = pInf
      · rw [if_pos hxp]
      · rw [if_neg hxp]
        have hden : 0 < 1 - dot3 x.1 pInf.1 := sub_pos.mpr (dot3_lt_one_of_ne hxp)
        have hRlt : R < ‖F.proj x‖ := by
          have hsq : R ^ 2 < ‖F.proj x‖ ^ 2 := by
            rw [F.norm_sq_proj hxp, lt_div_iff₀ hden]
            have hth : (R ^ 2 - 1) / (R ^ 2 + 1) < dot3 x.1 pInf.1 := hxO
            rw [div_lt_iff₀ (by positivity)] at hth
            nlinarith
          nlinarith [norm_nonneg (F.proj x)]
        have h0 : triAngle c₁ c₂ c₃ (F.proj x) = 0 :=
          triAngle_eq_zero_of_large hcc1 hcc2 hcc3 hce12 hce23 hce31
            (fun t => lt_trans (hR1 t) hRlt) (fun t => lt_trans (hR2 t) hRlt)
            (fun t => lt_trans (hR3 t) hRlt)
        simp [triWinding, h0]
    · -- Away from `pInf`: `q ∈ U` avoids `a₁, a₂, a₃`, so `F.proj q` has positive distance `r` from `c₁, c₂, c₃`!
      have hq1 : ∀ t, c₁ t ≠ F.proj q := fun t heq => (hdisj t).1 (F.proj_injOn (hp1 t) hqp heq ▸ hqU)
      have hq2 : ∀ t, c₂ t ≠ F.proj q := fun t heq => (hdisj t).2.1 (F.proj_injOn (hp2 t) hqp heq ▸ hqU)
      have hq3 : ∀ t, c₃ t ≠ F.proj q := fun t heq => (hdisj t).2.2 (F.proj_injOn (hp3 t) hqp heq ▸ hqU)
      obtain ⟨s₁, _, hs₁⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        (cont_sub_const hcc1 (F.proj q)).norm.continuousOn
      obtain ⟨s₂, _, hs₂⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        (cont_sub_const hcc2 (F.proj q)).norm.continuousOn
      obtain ⟨s₃, _, hs₃⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        (cont_sub_const hcc3 (F.proj q)).norm.continuousOn
      let r := min (min ‖c₁ s₁ - F.proj q‖ ‖c₂ s₂ - F.proj q‖) ‖c₃ s₃ - F.proj q‖
      have hr : 0 < r := lt_min (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr (hq1 s₁)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hq2 s₂))))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hq3 s₃)))
      have hproj_cont : ContinuousAt F.proj q :=
        (F.proj_continuousOn q hqp).continuousAt (isOpen_ne.mem_nhds hqp)
      have hball : ∀ᶠ x in nhds q, x ≠ pInf ∧ ‖F.proj x - F.proj q‖ < r := by
        refine Filter.Eventually.and (isOpen_ne.mem_nhds hqp) ?_
        have h1 : ContinuousAt (fun x => ‖F.proj x - F.proj q‖) q :=
          (hproj_cont.sub continuousAt_const).norm
        have h2 : ‖F.proj q - F.proj q‖ < r := by simpa using hr
        exact h1.eventually (Iio_mem_nhds h2)
      refine Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hball) ?_
      intro x ⟨hxp, hlt⟩
      dsimp only [Wtilde]
      rw [if_neg hxp, if_neg hqp]
      let β : I → ℂ := fun t => (1 - (t : ℝ)) • F.proj q + (t : ℝ) • F.proj x
      have hβc : Continuous β :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      have hβ_dist : ∀ t : I, ‖β t - F.proj q‖ < r := fun t => by
        have : β t - F.proj q = (t : ℝ) • (F.proj x - F.proj q) := by
          dsimp only [β]; simp [Complex.real_smul]; ring
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.2.2) hlt
      have hdisj_seg : ∀ (c : I → ℂ), (∀ s, r ≤ ‖c s - F.proj q‖) → ∀ s t : I, c s ≠ β t := by
        intro c hc s t heq
        have h1 : ‖c s - F.proj q‖ = ‖β t - F.proj q‖ := by rw [heq]
        linarith [hc s, hβ_dist t]
      have hconst := triAngle_const_along_path hcc1 hcc2 hcc3 hβc hce12 hce23 hce31
        (hdisj_seg c₁ (fun s => le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (hs₁ (Set.mem_univ s))))
        (hdisj_seg c₂ (fun s => le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (hs₂ (Set.mem_univ s))))
        (hdisj_seg c₃ (fun s => le_trans (min_le_right _ _) (hs₃ (Set.mem_univ s))))
      have hβ0 : β 0 = F.proj q := by simp [β]
      have hβ1 : β 1 = F.proj x := by simp [β]
      rw [hβ0, hβ1] at hconst
      unfold triWinding
      rw [hconst]
  have heq_W := hU_conn.isPreconnected.constant hW_cont hbU hpU
  dsimp only [Wtilde] at heq_W
  rw [if_neg hb, if_pos rfl] at heq_W
  exact hw heq_W

/-- Gluing 3 simple arcs forming a triangle in a `SphericalDrawing` gives `IsCircle`. -/
private lemma isCircle_of_three_arcs {a₁ a₂ a₃ : I → Sphere 2}
    (hc1 : Continuous a₁) (hc2 : Continuous a₂) (hc3 : Continuous a₃)
    (hi1 : Function.Injective a₁) (hi2 : Function.Injective a₂) (hi3 : Function.Injective a₃)
    (he12 : a₁ 1 = a₂ 0) (he23 : a₂ 1 = a₃ 0) (he31 : a₃ 1 = a₁ 0)
    (hv12 : a₁ 0 ≠ a₂ 0) (hv23 : a₂ 0 ≠ a₃ 0) (hv31 : a₃ 0 ≠ a₁ 0)
    (hd12 : Disjoint (edgeInterior a₁) (edgeInterior a₂))
    (hd23 : Disjoint (edgeInterior a₂) (edgeInterior a₃))
    (hd31 : Disjoint (edgeInterior a₃) (edgeInterior a₁))
    (hv_int1 : ∀ t : I, t ≠ 0 → t ≠ 1 → a₁ t ≠ a₁ 0 ∧ a₁ t ≠ a₂ 0 ∧ a₁ t ≠ a₃ 0)
    (hv_int2 : ∀ t : I, t ≠ 0 → t ≠ 1 → a₂ t ≠ a₁ 0 ∧ a₂ t ≠ a₂ 0 ∧ a₂ t ≠ a₃ 0)
    (hv_int3 : ∀ t : I, t ≠ 0 → t ≠ 1 → a₃ t ≠ a₁ 0 ∧ a₃ t ≠ a₂ 0 ∧ a₃ t ≠ a₃ 0) :
    IsCircle (Set.range a₁ ∪ Set.range a₂ ∪ Set.range a₃) := by
  -- Map `Sphere 1` onto `a₁ ∪ a₂ ∪ a₃` via 3 closed thirds using `arccos` and `arcsin`!
  let S₁ : Set (Sphere 1) := {z : Sphere 1 | 0 ≤ z.1 1 ∧ -(1 / 2 : ℝ) ≤ z.1 0}
  let S₂ : Set (Sphere 1) := {z : Sphere 1 | z.1 0 ≤ -(1 / 2 : ℝ)}
  let S₃ : Set (Sphere 1) := {z : Sphere 1 | z.1 1 ≤ 0 ∧ -(1 / 2 : ℝ) ≤ z.1 0}
  let g₁ : Sphere 1 → ℝ := fun z => Real.arccos (z.1 0) / (2 * Real.pi / 3)
  let g₂ : Sphere 1 → ℝ := fun z => (Real.pi / 3 - Real.arcsin (z.1 1)) / (2 * Real.pi / 3)
  let g₃ : Sphere 1 → ℝ := fun z => 1 - Real.arccos (z.1 0) / (2 * Real.pi / 3)
  let p₁ : Sphere 1 → Sphere 2 := fun z => a₁ (Set.projIcc 0 1 zero_le_one (g₁ z))
  let p₂ : Sphere 1 → Sphere 2 := fun z => a₂ (Set.projIcc 0 1 zero_le_one (g₂ z))
  let p₃ : Sphere 1 → Sphere 2 := fun z => a₃ (Set.projIcc 0 1 zero_le_one (g₃ z))
  let f : Sphere 1 → Sphere 2 := fun z =>
    if z.1 0 ≤ -(1 / 2 : ℝ) then p₂ z else if 0 ≤ z.1 1 then p₁ z else p₃ z
  have hs1_sq : ∀ z : Sphere 1, z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := fun z => by
    have h := EuclideanSpace.norm_sq_eq z.1
    have hn : ‖z.1‖ = 1 := by
      have hz := z.2
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact hz
    rw [hn, one_pow, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  have hpi : 0 < 2 * Real.pi / 3 := by positivity
  have harccos_neg_half : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
    rw [Real.arccos_neg, show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three],
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    ring
  have harcsin_pos : Real.arcsin (Real.sqrt 3 / 2) = Real.pi / 3 := by
    rw [← Real.sin_pi_div_three, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have harcsin_neg : Real.arcsin (-(Real.sqrt 3 / 2)) = -(Real.pi / 3) := by
    rw [Real.arcsin_neg, harcsin_pos]
  -- Bounds of `g₁, g₂, g₃` on `S₁, S₂, S₃`
  have hg₁_mem : ∀ z ∈ S₁, g₁ z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z ⟨_, hx⟩
    refine ⟨div_nonneg (Real.arccos_nonneg _) hpi.le, (div_le_one hpi).mpr ?_⟩
    rw [← harccos_neg_half]
    exact Real.arccos_le_arccos hx
  have hg₂_mem : ∀ z ∈ S₂, g₂ z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hx
    have hx' : z.1 0 ≤ -(1 / 2 : ℝ) := hx
    have hy_sq : z.1 1 ^ 2 ≤ 3 / 4 := by nlinarith [hs1_sq z]
    have hy_le : z.1 1 ≤ Real.sqrt 3 / 2 := by
      have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have hy_ge : -(Real.sqrt 3 / 2) ≤ z.1 1 := by
      have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have h1 : Real.arcsin (z.1 1) ≤ Real.pi / 3 := by
      rw [← harcsin_pos]; exact Real.arcsin_le_arcsin hy_le
    have h2 : -(Real.pi / 3) ≤ Real.arcsin (z.1 1) := by
      rw [← harcsin_neg]; exact Real.arcsin_le_arcsin hy_ge
    refine ⟨div_nonneg (by linarith) hpi.le, (div_le_one hpi).mpr (by linarith)⟩
  have hg₃_mem : ∀ z ∈ S₃, g₃ z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z ⟨_, hx⟩
    have h1 : g₁ z ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Real.arccos_nonneg _) hpi.le, (div_le_one hpi).mpr ?_⟩
      rw [← harccos_neg_half]; exact Real.arccos_le_arccos hx
    exact ⟨by dsimp only [g₃, g₁] at *; linarith [h1.2], by dsimp only [g₃, g₁] at *; linarith [h1.1]⟩
  -- Overlap identities at the 3 junction points!
  have h12_eq : ∀ z : Sphere 1, z.1 0 = -(1 / 2 : ℝ) → 0 ≤ z.1 1 → p₁ z = p₂ z := by
    intro z hx hy
    have hy_val : z.1 1 = Real.sqrt 3 / 2 := by
      have hsq : z.1 1 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith [hs1_sq z]
      nlinarith [Real.sqrt_nonneg 3]
    have h1 : g₁ z = 1 := by dsimp only [g₁]; rw [hx, harccos_neg_half, div_self hpi.ne']
    have h2 : g₂ z = 0 := by dsimp only [g₂]; rw [hy_val, harcsin_pos, sub_self, zero_div]
    dsimp only [p₁, p₂]; rw [h1, h2, Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩,
      Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
    exact he12
  have h23_eq : ∀ z : Sphere 1, z.1 0 = -(1 / 2 : ℝ) → z.1 1 ≤ 0 → p₂ z = p₃ z := by
    intro z hx hy
    have hy_val : z.1 1 = -(Real.sqrt 3 / 2) := by
      have hsq : z.1 1 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith [hs1_sq z]
      nlinarith [Real.sqrt_nonneg 3]
    have h2 : g₂ z = 1 := by
      dsimp only [g₂]; rw [hy_val, harcsin_neg, sub_neg_eq_add,
        show Real.pi / 3 + Real.pi / 3 = 2 * Real.pi / 3 by ring, div_self hpi.ne']
    have h3 : g₃ z = 0 := by dsimp only [g₃]; rw [hx, harccos_neg_half, div_self hpi.ne', sub_self]
    dsimp only [p₂, p₃]; rw [h2, h3, Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩,
      Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
    exact he23
  have h31_eq : ∀ z : Sphere 1, -(1 / 2 : ℝ) ≤ z.1 0 → z.1 1 = 0 → p₁ z = p₃ z := by
    intro z hx hy
    have hx_val : z.1 0 = 1 := by nlinarith [hs1_sq z]
    have h1 : g₁ z = 0 := by dsimp only [g₁]; rw [hx_val, Real.arccos_one, zero_div]
    have h3 : g₃ z = 1 := by dsimp only [g₃]; rw [hx_val, Real.arccos_one, zero_div, sub_zero]
    dsimp only [p₁, p₃]; rw [h1, h3, Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩,
      Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
    exact he31.symm
  have hf_on_S₁ : ∀ z ∈ S₁, f z = p₁ z := fun z ⟨hy, hx⟩ => by
    dsimp only [f]
    by_cases hle : z.1 0 ≤ -(1 / 2 : ℝ)
    · rw [if_pos hle, (h12_eq z (le_antisymm hle hx) hy).symm]
    · rw [if_neg hle, if_pos hy]
  have hf_on_S₂ : ∀ z ∈ S₂, f z = p₂ z := fun z hx => by
    have hx' : z.1 0 ≤ -(1 / 2 : ℝ) := hx
    dsimp only [f]; rw [if_pos hx']
  have hf_on_S₃ : ∀ z ∈ S₃, f z = p₃ z := fun z ⟨hy, hx⟩ => by
    dsimp only [f]
    by_cases hle : z.1 0 ≤ -(1 / 2 : ℝ)
    · rw [if_pos hle, h23_eq z (le_antisymm hle hx) hy]
    · rw [if_neg hle]
      by_cases hy0 : 0 ≤ z.1 1
      · rw [if_pos hy0, h31_eq z hx (le_antisymm hy hy0)]
      · rw [if_neg hy0]
  have hc_coord : ∀ i : Fin 2, Continuous (fun z : Sphere 1 => z.1 i) := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  have hp₁_c : Continuous p₁ :=
    hc1.comp (continuous_projIcc.comp ((Real.continuous_arccos.comp (hc_coord 0)).div_const _))
  have hp₂_c : Continuous p₂ :=
    hc2.comp (continuous_projIcc.comp ((continuous_const.sub (Real.continuous_arcsin.comp (hc_coord 1))).div_const _))
  have hp₃_c : Continuous p₃ :=
    hc3.comp (continuous_projIcc.comp (continuous_const.sub ((Real.continuous_arccos.comp (hc_coord 0)).div_const _)))
  have hf_cont : Continuous f := by
    have hS₁c : IsClosed S₁ :=
      (isClosed_le continuous_const (hc_coord 1)).inter (isClosed_le continuous_const (hc_coord 0))
    have hS₂c : IsClosed S₂ := isClosed_le (hc_coord 0) continuous_const
    have hS₃c : IsClosed S₃ :=
      (isClosed_le (hc_coord 1) continuous_const).inter (isClosed_le continuous_const (hc_coord 0))
    have huniv : S₁ ∪ S₂ ∪ S₃ = Set.univ := by
      ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂, S₃]
      rcases le_total (z.1 0) (-(1 / 2 : ℝ)) with hx | hx
      · exact Or.inl (Or.inr hx)
      · rcases le_total 0 (z.1 1) with hy | hy
        · exact Or.inl (Or.inl ⟨hy, hx⟩)
        · exact Or.inr ⟨hy, hx⟩
    rw [← continuousOn_univ, ← huniv]
    exact ((hp₁_c.continuousOn.congr fun z hz => hf_on_S₁ z hz).union_of_isClosed
      (hp₂_c.continuousOn.congr fun z hz => hf_on_S₂ z hz) hS₁c hS₂c).union_of_isClosed
      (hp₃_c.continuousOn.congr fun z hz => hf_on_S₃ z hz) (hS₁c.union hS₂c) hS₃c
  -- Helper: classify each point `z ∈ Sphere 1` into one of the 3 vertices or 3 open arc interiors!
  have hmem_S : ∀ z : Sphere 1, z ∈ S₁ ∨ z ∈ S₂ ∨ z ∈ S₃ := fun z => by
    rcases le_total (z.1 0) (-(1 / 2 : ℝ)) with hx | hx
    · exact Or.inr (Or.inl hx)
    · rcases le_total 0 (z.1 1) with hy | hy
      · exact Or.inl ⟨hy, hx⟩
      · exact Or.inr (Or.inr ⟨hy, hx⟩)
  -- Injectivity on each third + disjointness of the 3 open thirds + 3 endpoints!
  have h_g1_inj : ∀ z w : Sphere 1, z ∈ S₁ → w ∈ S₁ → g₁ z = g₁ w → z = w := by
    intro z w ⟨hyz, _⟩ ⟨hyw, _⟩ hg
    have harc : Real.arccos (z.1 0) = Real.arccos (w.1 0) :=
      (div_left_inj' hpi.ne').mp hg
    have hx0 : z.1 0 = w.1 0 := by
      have hz1 : z.1 0 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hs1_sq z, sq_nonneg (z.1 1)],
        by nlinarith only [hs1_sq z, sq_nonneg (z.1 1)]⟩
      have hw1 : w.1 0 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hs1_sq w, sq_nonneg (w.1 1)],
        by nlinarith only [hs1_sq w, sq_nonneg (w.1 1)]⟩
      have hcos := congrArg Real.cos harc
      rwa [Real.cos_arccos hz1.1 hz1.2, Real.cos_arccos hw1.1 hw1.2] at hcos
    have hy0 : z.1 1 = w.1 1 := by
      have h1 := hs1_sq z; have h2 := hs1_sq w; rw [hx0] at h1
      nlinarith only [h1, h2, hyz, hyw]
    apply Subtype.ext; ext i; match i with | 0 => exact hx0 | 1 => exact hy0
  have h_g2_inj : ∀ z w : Sphere 1, z ∈ S₂ → w ∈ S₂ → g₂ z = g₂ w → z = w := by
    intro z w hxz hxw hg
    have hxz' : z.1 0 ≤ -(1 / 2 : ℝ) := hxz
    have hxw' : w.1 0 ≤ -(1 / 2 : ℝ) := hxw
    have harc : Real.arcsin (z.1 1) = Real.arcsin (w.1 1) := by
      have := (div_left_inj' hpi.ne').mp hg; linarith
    have hy0 : z.1 1 = w.1 1 := by
      have hz1 : z.1 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hs1_sq z, sq_nonneg (z.1 0)],
        by nlinarith only [hs1_sq z, sq_nonneg (z.1 0)]⟩
      have hw1 : w.1 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hs1_sq w, sq_nonneg (w.1 0)],
        by nlinarith only [hs1_sq w, sq_nonneg (w.1 0)]⟩
      have hsin := congrArg Real.sin harc
      rwa [Real.sin_arcsin hz1.1 hz1.2, Real.sin_arcsin hw1.1 hw1.2] at hsin
    have hx0 : z.1 0 = w.1 0 := by
      have h1 := hs1_sq z; have h2 := hs1_sq w; rw [hy0] at h1
      nlinarith only [h1, h2, hxz', hxw']
    apply Subtype.ext; ext i; match i with | 0 => exact hx0 | 1 => exact hy0
  have h_g3_inj : ∀ z w : Sphere 1, z ∈ S₃ → w ∈ S₃ → g₃ z = g₃ w → z = w := by
    intro z w ⟨hyz, _⟩ ⟨hyw, _⟩ hg
    have harc : Real.arccos (z.1 0) = Real.arccos (w.1 0) := by
      have : Real.arccos (z.1 0) / (2 * Real.pi / 3) = Real.arccos (w.1 0) / (2 * Real.pi / 3) := by
        dsimp only [g₃] at hg; linarith
      exact (div_left_inj' hpi.ne').mp this
    have hx0 : z.1 0 = w.1 0 := by
      have hz1 : z.1 0 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hs1_sq z, sq_nonneg (z.1 1)],
        by nlinarith only [hs1_sq z, sq_nonneg (z.1 1)]⟩
      have hw1 : w.1 0 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hs1_sq w, sq_nonneg (w.1 1)],
        by nlinarith only [hs1_sq w, sq_nonneg (w.1 1)]⟩
      have hcos := congrArg Real.cos harc
      rwa [Real.cos_arccos hz1.1 hz1.2, Real.cos_arccos hw1.1 hw1.2] at hcos
    have hy0 : z.1 1 = w.1 1 := by
      have h1 := hs1_sq z; have h2 := hs1_sq w; rw [hx0] at h1
      nlinarith only [h1, h2, hyz, hyw]
    apply Subtype.ext; ext i; match i with | 0 => exact hx0 | 1 => exact hy0
  -- Characterize endpoints of `g₁, g₂, g₃`
  have mkS1 : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → WithLp.toLp 2 ![x, y] ∈ Sphere 1 := by
    intro x y hxy
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [hxy, Real.sqrt_one]
  let zA : Sphere 1 := ⟨WithLp.toLp 2 ![1, 0], mkS1 1 0 (by norm_num)⟩
  let zB : Sphere 1 := ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2],
    mkS1 _ _ (by rw [neg_sq, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)⟩
  let zC : Sphere 1 := ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)],
    mkS1 _ _ (by rw [neg_sq, neg_sq, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)⟩
  have hzA_S1 : zA ∈ S₁ := ⟨le_rfl, by norm_num [zA]⟩
  have hzA_S3 : zA ∈ S₃ := ⟨le_rfl, by norm_num [zA]⟩
  have hzB_S1 : zB ∈ S₁ := ⟨show 0 ≤ Real.sqrt 3 / 2 by positivity, le_rfl⟩
  have hzB_S2 : zB ∈ S₂ := show -(1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) from le_rfl
  have hzC_S2 : zC ∈ S₂ := show -(1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) from le_rfl
  have hzC_S3 : zC ∈ S₃ := ⟨by show -(Real.sqrt 3 / 2) ≤ 0; linarith [Real.sqrt_nonneg 3], le_rfl⟩
  have hg1A : g₁ zA = 0 := by simp [g₁, zA]
  have hg1B : g₁ zB = 1 := by
    show Real.arccos (-(1 / 2 : ℝ)) / (2 * Real.pi / 3) = 1
    rw [harccos_neg_half, div_self hpi.ne']
  have hg2B : g₂ zB = 0 := by simp [g₂, zB, harcsin_pos]
  have hg2C : g₂ zC = 1 := by
    show (Real.pi / 3 - Real.arcsin (-(Real.sqrt 3 / 2))) / (2 * Real.pi / 3) = 1
    rw [harcsin_neg, sub_neg_eq_add,
      show Real.pi / 3 + Real.pi / 3 = 2 * Real.pi / 3 by ring, div_self hpi.ne']
  have hg3C : g₃ zC = 0 := by
    show 1 - Real.arccos (-(1 / 2 : ℝ)) / (2 * Real.pi / 3) = 0
    rw [harccos_neg_half, div_self hpi.ne', sub_self]
  have hg3A : g₃ zA = 1 := by simp [g₃, zA]
  have hf_inj : Function.Injective f := by
    intro z w heq
    have proj_val : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x :=
      fun hx => by rw [Set.projIcc_of_mem zero_le_one hx]
    have hcase : ∀ u : Sphere 1,
        (u = zA ∧ f u = a₁ 0) ∨ (u = zB ∧ f u = a₂ 0) ∨ (u = zC ∧ f u = a₃ 0) ∨
        (u ∈ S₁ ∧ g₁ u ∈ Set.Ioo (0 : ℝ) 1 ∧ f u ∈ edgeInterior a₁) ∨
        (u ∈ S₂ ∧ g₂ u ∈ Set.Ioo (0 : ℝ) 1 ∧ f u ∈ edgeInterior a₂) ∨
        (u ∈ S₃ ∧ g₃ u ∈ Set.Ioo (0 : ℝ) 1 ∧ f u ∈ edgeInterior a₃) := by
      intro u
      rcases hmem_S u with hu1 | hu2 | hu3
      · have hmem := hg₁_mem u hu1
        by_cases h0 : g₁ u = 0
        · left; refine ⟨h_g1_inj u zA hu1 hzA_S1 (h0.trans hg1A.symm), ?_⟩
          rw [hf_on_S₁ u hu1]; dsimp only [p₁]; rw [h0, Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]; rfl
        · by_cases h1 : g₁ u = 1
          · right; left; refine ⟨h_g1_inj u zB hu1 hzB_S1 (h1.trans hg1B.symm), ?_⟩
            rw [hf_on_S₁ u hu1]; dsimp only [p₁]; rw [h1, Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]; exact he12
          · right; right; right; left
            refine ⟨hu1, ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), lt_of_le_of_ne hmem.2 h1⟩, ?_⟩
            rw [hf_on_S₁ u hu1]; dsimp only [p₁]
            exact ⟨Set.projIcc 0 1 zero_le_one (g₁ u),
              ⟨fun ht => h0 (by rw [← proj_val hmem, ht]; rfl),
               fun ht => h1 (by rw [← proj_val hmem, ht]; rfl)⟩, rfl⟩
      · have hmem := hg₂_mem u hu2
        by_cases h0 : g₂ u = 0
        · right; left; refine ⟨h_g2_inj u zB hu2 hzB_S2 (h0.trans hg2B.symm), ?_⟩
          rw [hf_on_S₂ u hu2]; dsimp only [p₂]; rw [h0, Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]; rfl
        · by_cases h1 : g₂ u = 1
          · right; right; left; refine ⟨h_g2_inj u zC hu2 hzC_S2 (h1.trans hg2C.symm), ?_⟩
            rw [hf_on_S₂ u hu2]; dsimp only [p₂]; rw [h1, Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]; exact he23
          · right; right; right; right; left
            refine ⟨hu2, ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), lt_of_le_of_ne hmem.2 h1⟩, ?_⟩
            rw [hf_on_S₂ u hu2]; dsimp only [p₂]
            exact ⟨Set.projIcc 0 1 zero_le_one (g₂ u),
              ⟨fun ht => h0 (by rw [← proj_val hmem, ht]; rfl),
               fun ht => h1 (by rw [← proj_val hmem, ht]; rfl)⟩, rfl⟩
      · have hmem := hg₃_mem u hu3
        by_cases h0 : g₃ u = 0
        · right; right; left; refine ⟨h_g3_inj u zC hu3 hzC_S3 (h0.trans hg3C.symm), ?_⟩
          rw [hf_on_S₃ u hu3]; dsimp only [p₃]; rw [h0, Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]; rfl
        · by_cases h1 : g₃ u = 1
          · left; refine ⟨h_g3_inj u zA hu3 hzA_S3 (h1.trans hg3A.symm), ?_⟩
            rw [hf_on_S₃ u hu3]; dsimp only [p₃]; rw [h1, Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]; exact he31
          · right; right; right; right; right
            refine ⟨hu3, ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), lt_of_le_of_ne hmem.2 h1⟩, ?_⟩
            rw [hf_on_S₃ u hu3]; dsimp only [p₃]
            exact ⟨Set.projIcc 0 1 zero_le_one (g₃ u),
              ⟨fun ht => h0 (by rw [← proj_val hmem, ht]; rfl),
               fun ht => h1 (by rw [← proj_val hmem, ht]; rfl)⟩, rfl⟩
    have hnot_v1 : ∀ {x}, x ∈ edgeInterior a₁ → x ≠ a₁ 0 ∧ x ≠ a₂ 0 ∧ x ≠ a₃ 0 := by
      rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩; exact hv_int1 t h0 h1
    have hnot_v2 : ∀ {x}, x ∈ edgeInterior a₂ → x ≠ a₁ 0 ∧ x ≠ a₂ 0 ∧ x ≠ a₃ 0 := by
      rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩; exact hv_int2 t h0 h1
    have hnot_v3 : ∀ {x}, x ∈ edgeInterior a₃ → x ≠ a₁ 0 ∧ x ≠ a₂ 0 ∧ x ≠ a₃ 0 := by
      rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩; exact hv_int3 t h0 h1
    rcases hcase z with ⟨rfl, hfz⟩ | ⟨rfl, hfz⟩ | ⟨rfl, hfz⟩ | ⟨hzS, hzI, hfz⟩ | ⟨hzS, hzI, hfz⟩ | ⟨hzS, hzI, hfz⟩ <;>
    rcases hcase w with ⟨rfl, hfw⟩ | ⟨rfl, hfw⟩ | ⟨rfl, hfw⟩ | ⟨hwS, hwI, hfw⟩ | ⟨hwS, hwI, hfw⟩ | ⟨hwS, hwI, hfw⟩
    all_goals try rfl
    all_goals try (exfalso; rw [heq, hfw] at hfz; first | exact hv12 hfz | exact hv12 hfz.symm | exact hv23 hfz | exact hv23 hfz.symm | exact hv31 hfz | exact hv31 hfz.symm)
    all_goals try (exfalso; first
      | (rw [heq] at hfz; exact (hnot_v1 hfz).1 hfw)
      | (rw [heq] at hfz; exact (hnot_v1 hfz).2.1 hfw)
      | (rw [heq] at hfz; exact (hnot_v1 hfz).2.2 hfw)
      | (rw [heq] at hfz; exact (hnot_v2 hfz).1 hfw)
      | (rw [heq] at hfz; exact (hnot_v2 hfz).2.1 hfw)
      | (rw [heq] at hfz; exact (hnot_v2 hfz).2.2 hfw)
      | (rw [heq] at hfz; exact (hnot_v3 hfz).1 hfw)
      | (rw [heq] at hfz; exact (hnot_v3 hfz).2.1 hfw)
      | (rw [heq] at hfz; exact (hnot_v3 hfz).2.2 hfw)
      | (rw [← heq] at hfw; exact (hnot_v1 hfw).1 hfz)
      | (rw [← heq] at hfw; exact (hnot_v1 hfw).2.1 hfz)
      | (rw [← heq] at hfw; exact (hnot_v1 hfw).2.2 hfz)
      | (rw [← heq] at hfw; exact (hnot_v2 hfw).1 hfz)
      | (rw [← heq] at hfw; exact (hnot_v2 hfw).2.1 hfz)
      | (rw [← heq] at hfw; exact (hnot_v2 hfw).2.2 hfz)
      | (rw [← heq] at hfw; exact (hnot_v3 hfw).1 hfz)
      | (rw [← heq] at hfw; exact (hnot_v3 hfw).2.1 hfz)
      | (rw [← heq] at hfw; exact (hnot_v3 hfw).2.2 hfz)
      | exact Set.disjoint_left.mp hd12 hfz (heq ▸ hfw)
      | exact Set.disjoint_right.mp hd12 hfz (heq ▸ hfw)
      | exact Set.disjoint_left.mp hd23 hfz (heq ▸ hfw)
      | exact Set.disjoint_right.mp hd23 hfz (heq ▸ hfw)
      | exact Set.disjoint_left.mp hd31 hfz (heq ▸ hfw)
      | exact Set.disjoint_right.mp hd31 hfz (heq ▸ hfw))
    · rw [hf_on_S₁ z hzS, hf_on_S₁ w hwS] at heq
      have hpr := hi1 heq
      have hge := congrArg Subtype.val hpr
      rw [proj_val ⟨hzI.1.le, hzI.2.le⟩, proj_val ⟨hwI.1.le, hwI.2.le⟩] at hge
      exact h_g1_inj z w hzS hwS hge
    · rw [hf_on_S₂ z hzS, hf_on_S₂ w hwS] at heq
      have hpr := hi2 heq
      have hge := congrArg Subtype.val hpr
      rw [proj_val ⟨hzI.1.le, hzI.2.le⟩, proj_val ⟨hwI.1.le, hwI.2.le⟩] at hge
      exact h_g2_inj z w hzS hwS hge
    · rw [hf_on_S₃ z hzS, hf_on_S₃ w hwS] at heq
      have hpr := hi3 heq
      have hge := congrArg Subtype.val hpr
      rw [proj_val ⟨hzI.1.le, hzI.2.le⟩, proj_val ⟨hwI.1.le, hwI.2.le⟩] at hge
      exact h_g3_inj z w hzS hwS hge
  -- Range of `f` equals `range a₁ ∪ range a₂ ∪ range a₃`
  have hf_range : Set.range f = Set.range a₁ ∪ Set.range a₂ ∪ Set.range a₃ := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      rcases hmem_S z with hz | hz | hz
      · rw [hf_on_S₁ z hz]; exact Or.inl (Or.inl ⟨_, rfl⟩)
      · rw [hf_on_S₂ z hz]; exact Or.inl (Or.inr ⟨_, rfl⟩)
      · rw [hf_on_S₃ z hz]; exact Or.inr ⟨_, rfl⟩
    · rintro ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
      · let α := (t : ℝ) * (2 * Real.pi / 3)
        let z : Sphere 1 := ⟨WithLp.toLp 2 ![Real.cos α, Real.sin α],
          mkS1 _ _ (Real.cos_sq_add_sin_sq α)⟩
        have hα0 : 0 ≤ α := mul_nonneg t.2.1 hpi.le
        have hα1 : α ≤ 2 * Real.pi / 3 := mul_le_of_le_one_left hpi.le t.2.2
        have hzS : z ∈ S₁ := ⟨Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos]),
          by
            show -(1 / 2 : ℝ) ≤ Real.cos α
            have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
              rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
            rw [← hcos]
            exact Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos]) hα1⟩
        refine ⟨z, ?_⟩
        rw [hf_on_S₁ z hzS]; dsimp only [p₁, g₁, z]
        have hgt : Real.arccos (Real.cos α) / (2 * Real.pi / 3) = (t : ℝ) := by
          rw [Real.arccos_cos hα0 (by linarith [Real.pi_pos])]
          dsimp only [α]; field_simp [hpi.ne']
        simp only [Matrix.cons_val_zero, hgt, Set.projIcc_val]
      · let α := Real.pi / 3 - (t : ℝ) * (2 * Real.pi / 3)
        let z : Sphere 1 := ⟨WithLp.toLp 2 ![-Real.cos α, Real.sin α],
          mkS1 _ _ (by rw [neg_sq, Real.cos_sq_add_sin_sq])⟩
        have hα_hi : α ≤ Real.pi / 3 := by dsimp only [α]; nlinarith [t.2.1, Real.pi_pos]
        have hα_lo : -(Real.pi / 3) ≤ α := by dsimp only [α]; nlinarith [t.2.2, Real.pi_pos]
        have hzS : z ∈ S₂ := by
          show -Real.cos α ≤ -(1 / 2 : ℝ)
          have hcos : 1 / 2 ≤ Real.cos α := by
            rw [← Real.cos_pi_div_three]
            rcases le_total 0 α with h0 | h0
            · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) hα_hi
            · rw [← Real.cos_neg α]
              exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr h0) (by linarith [Real.pi_pos]) (by linarith)
          linarith
        refine ⟨z, ?_⟩
        rw [hf_on_S₂ z hzS]; dsimp only [p₂, g₂, z]
        have hgt : (Real.pi / 3 - Real.arcsin (Real.sin α)) / (2 * Real.pi / 3) = (t : ℝ) := by
          rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
          dsimp only [α]; field_simp [hpi.ne']; ring
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hgt, Set.projIcc_val]
      · let α := (1 - (t : ℝ)) * (2 * Real.pi / 3)
        let z : Sphere 1 := ⟨WithLp.toLp 2 ![Real.cos α, -Real.sin α],
          mkS1 _ _ (by rw [neg_sq, Real.cos_sq_add_sin_sq])⟩
        have hα0 : 0 ≤ α := mul_nonneg (sub_nonneg.mpr t.2.2) hpi.le
        have hα1 : α ≤ 2 * Real.pi / 3 := mul_le_of_le_one_left hpi.le (by linarith [t.2.1])
        have hzS : z ∈ S₃ := ⟨neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])),
          by
            show -(1 / 2 : ℝ) ≤ Real.cos α
            have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
              rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
            rw [← hcos]
            exact Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos]) hα1⟩
        refine ⟨z, ?_⟩
        rw [hf_on_S₃ z hzS]; dsimp only [p₃, g₃, z]
        have hgt : 1 - Real.arccos (Real.cos α) / (2 * Real.pi / 3) = (t : ℝ) := by
          rw [Real.arccos_cos hα0 (by linarith [Real.pi_pos])]
          dsimp only [α]; field_simp [hpi.ne']; ring
        simp only [Matrix.cons_val_zero, hgt, Set.projIcc_val]
  exact ⟨f, hf_cont, hf_inj, hf_range⟩


/-! ### Section 4: `K₄` Winding Parity Theorem and Non-Splitting Lemma -/

private def revPath {α : Type*} (a : I → α) : I → α :=
  fun t => a (unitInterval.symm t)

private lemma revPath_continuous {α : Type*} [TopologicalSpace α] {a : I → α} (h : Continuous a) :
    Continuous (revPath a) := h.comp unitInterval.continuous_symm

private lemma revPath_zero {α : Type*} (a : I → α) : revPath a 0 = a 1 := by
  simp [revPath]

private lemma revPath_one {α : Type*} (a : I → α) : revPath a 1 = a 0 := by
  simp [revPath]

/-- Three arcs connecting `u → v → w → u` (each avoiding the opposite vertex) have total
staircase angle change equal to an ODD multiple of `π`. -/
private lemma exists_odd_tri_staircase {u v w : ℂ} {a₁ a₂ a₃ : I → ℂ}
    (hc1 : Continuous a₁) (hc2 : Continuous a₂) (hc3 : Continuous a₃)
    (h10 : a₁ 0 = u) (h11 : a₁ 1 = v) (hn1 : ∀ t, a₁ t ≠ w)
    (h20 : a₂ 0 = v) (h21 : a₂ 1 = w) (hn2 : ∀ t, a₂ t ≠ u)
    (h30 : a₃ 0 = w) (h31 : a₃ 1 = u) (hn3 : ∀ t, a₃ t ≠ v) :
    ∃ m : ℤ, Odd m ∧
      angleChange (fun t => a₁ t - w) + angleChange (fun t => a₂ t - u) +
      angleChange (fun t => a₃ t - v) = (m : ℝ) * Real.pi := by
  let S : ℝ := angleChange (fun t => a₁ t - w) + angleChange (fun t => a₂ t - u) +
    angleChange (fun t => a₃ t - v)
  have huw : u - w ≠ 0 := by rw [← h10]; exact sub_ne_zero.mpr (hn1 0)
  have hvu : v - u ≠ 0 := by rw [← h20]; exact sub_ne_zero.mpr (hn2 0)
  have hwv : w - v ≠ 0 := by rw [← h30]; exact sub_ne_zero.mpr (hn3 0)
  have hu1 : unitC (u - w) ≠ 0 := by
    unfold unitC; exact div_ne_zero huw (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr huw))
  have hu2 : unitC (v - u) ≠ 0 := by
    unfold unitC; exact div_ne_zero hvu (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvu))
  have hu3 : unitC (w - v) ≠ 0 := by
    unfold unitC; exact div_ne_zero hwv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwv))
  have hexpS : Complex.exp ((S : ℂ) * Complex.I) = -1 := by
    dsimp only [S]
    rw [Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      exp_angleChange (cont_sub_const hc1 w) (fun t => sub_ne_zero.mpr (hn1 t)),
      exp_angleChange (cont_sub_const hc2 u) (fun t => sub_ne_zero.mpr (hn2 t)),
      exp_angleChange (cont_sub_const hc3 v) (fun t => sub_ne_zero.mpr (hn3 t)),
      h10, h11, h20, h21, h30, h31]
    have hn_vw : unitC (v - w) = -unitC (w - v) := by
      rw [show v - w = -(w - v) by ring, unitC_neg]
    have hn_wu : unitC (w - u) = -unitC (u - w) := by
      rw [show w - u = -(u - w) by ring, unitC_neg]
    have hn_uv : unitC (u - v) = -unitC (v - u) := by
      rw [show u - v = -(v - u) by ring, unitC_neg]
    rw [hn_vw, hn_wu, hn_uv]
    field_simp [hu1, hu2, hu3]
  have hexp1 : Complex.exp (((S - Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexpS, Complex.exp_pi_mul_I]
    norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hreal : S - Real.pi = (k : ℝ) * (2 * Real.pi) := by
    have hc : ((S - Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi) := by
      have : ((S - Real.pi : ℝ) : ℂ) * Complex.I = ((k : ℂ) * (2 * Real.pi)) * Complex.I := by
        rw [hk]; ring
      exact mul_right_cancel₀ Complex.I_ne_zero this
    exact Complex.ofReal_injective (by simpa using hc)
  refine ⟨2 * k + 1, ⟨k, rfl⟩, ?_⟩
  push_cast
  linarith

/-- **Elementary `K₄` Winding Parity Theorem (Zero Jordan Curve Theorem!)**:
Given 4 points `v₀, v₁, v₂, v₃ ∈ ℂ` and 6 continuous arcs whose 3 opposite pairs are disjoint,
the sum of the 4 face winding numbers around the opposite vertices is ODD. -/
private lemma K4_winding_odd {v₀ v₁ v₂ v₃ : ℂ}
    {a01 a02 a03 a12 a23 a31 : I → ℂ}
    (hc01 : Continuous a01) (hc02 : Continuous a02) (hc03 : Continuous a03)
    (hc12 : Continuous a12) (hc23 : Continuous a23) (hc31 : Continuous a31)
    (h01_0 : a01 0 = v₀) (h01_1 : a01 1 = v₁)
    (h02_0 : a02 0 = v₀) (h02_1 : a02 1 = v₂)
    (h03_0 : a03 0 = v₀) (h03_1 : a03 1 = v₃)
    (h12_0 : a12 0 = v₁) (h12_1 : a12 1 = v₂)
    (h23_0 : a23 0 = v₂) (h23_1 : a23 1 = v₃)
    (h31_0 : a31 0 = v₃) (h31_1 : a31 1 = v₁)
    (hd1 : ∀ s t : I, a01 s ≠ a23 t)
    (hd2 : ∀ s t : I, a02 s ≠ a31 t)
    (hd3 : ∀ s t : I, a03 s ≠ a12 t) :
    Odd (triWinding a12 a23 a31 v₀ +
      triWinding a03 (revPath a23) (revPath a02) v₁ +
      triWinding a01 (revPath a31) (revPath a03) v₂ +
      triWinding a02 (revPath a12) (revPath a01) v₃) := by
  -- Vertex avoidance deduced immediately from opposite-edge disjointness
  have hn_01_2 : ∀ s, a01 s ≠ v₂ := fun s => h23_0 ▸ hd1 s 0
  have hn_01_3 : ∀ s, a01 s ≠ v₃ := fun s => h23_1 ▸ hd1 s 1
  have hn_23_0 : ∀ t, a23 t ≠ v₀ := fun t => (h01_0 ▸ hd1 0 t).symm
  have hn_23_1 : ∀ t, a23 t ≠ v₁ := fun t => (h01_1 ▸ hd1 1 t).symm
  have hn_02_3 : ∀ s, a02 s ≠ v₃ := fun s => h31_0 ▸ hd2 s 0
  have hn_02_1 : ∀ s, a02 s ≠ v₁ := fun s => h31_1 ▸ hd2 s 1
  have hn_31_0 : ∀ t, a31 t ≠ v₀ := fun t => (h02_0 ▸ hd2 0 t).symm
  have hn_31_2 : ∀ t, a31 t ≠ v₂ := fun t => (h02_1 ▸ hd2 1 t).symm
  have hn_03_1 : ∀ s, a03 s ≠ v₁ := fun s => h12_0 ▸ hd3 s 0
  have hn_03_2 : ∀ s, a03 s ≠ v₂ := fun s => h12_1 ▸ hd3 s 1
  have hn_12_0 : ∀ t, a12 t ≠ v₀ := fun t => (h03_0 ▸ hd3 0 t).symm
  have hn_12_3 : ∀ t, a12 t ≠ v₃ := fun t => (h03_1 ▸ hd3 1 t).symm
  -- Three square-homotopy identities from the 3 pairs of opposite edges
  have hsq1 := angleChange_square (H := fun p : I × I => a01 p.1 - a23 p.2)
    ((hc01.comp continuous_fst).sub (hc23.comp continuous_snd)) (fun p => sub_ne_zero.mpr (hd1 p.1 p.2))
  have hsq2 := angleChange_square (H := fun p : I × I => a02 p.1 - a31 p.2)
    ((hc02.comp continuous_fst).sub (hc31.comp continuous_snd)) (fun p => sub_ne_zero.mpr (hd2 p.1 p.2))
  have hsq3 := angleChange_square (H := fun p : I × I => a03 p.1 - a12 p.2)
    ((hc03.comp continuous_fst).sub (hc12.comp continuous_snd)) (fun p => sub_ne_zero.mpr (hd3 p.1 p.2))
  dsimp only at hsq1 hsq2 hsq3
  simp only [h01_0, h01_1, h02_0, h02_1, h03_0, h03_1, h12_0, h12_1, h23_0, h23_1, h31_0, h31_1] at hsq1 hsq2 hsq3
  -- Flip `v - a t` to `a t - v` using `angleChange_neg`
  have hflip : ∀ (a : I → ℂ) (v : ℂ), Continuous a → (∀ t, a t ≠ v) →
      angleChange (fun t => v - a t) = angleChange (fun t => a t - v) := by
    intro a v ha hna
    have : (fun t => v - a t) = (fun t => -(a t - v)) := by ext t; ring
    rw [this, angleChange_neg (cont_sub_const ha v) (fun t => sub_ne_zero.mpr (hna t))]
  rw [hflip a23 v₁ hc23 hn_23_1, hflip a23 v₀ hc23 hn_23_0] at hsq1
  rw [hflip a31 v₂ hc31 hn_31_2, hflip a31 v₀ hc31 hn_31_0] at hsq2
  rw [hflip a12 v₃ hc12 hn_12_3, hflip a12 v₀ hc12 hn_12_0] at hsq3
  -- One staircase on the outer triangle `(v₁, v₂, v₃)`
  obtain ⟨ms, hms_odd, hstair⟩ := exists_odd_tri_staircase hc12 hc23 hc31
    h12_0 h12_1 hn_12_3 h23_0 h23_1 hn_23_1 h31_0 h31_1 hn_31_2
  -- Express the 4 `triAngle`s via `angleChange_symm`
  have hrev : ∀ (a : I → ℂ) (v : ℂ), Continuous a → (∀ t, a t ≠ v) →
      angleChange (fun t => revPath a t - v) = -angleChange (fun t => a t - v) := by
    intro a v ha hna
    exact angleChange_symm (cont_sub_const ha v) (fun t => sub_ne_zero.mpr (hna t))
  have hW0 := triAngle_eq_winding hc12 hc23 hc31 (h12_1.trans h23_0.symm)
    (h23_1.trans h31_0.symm) (h31_1.trans h12_0.symm) hn_12_0 hn_23_0 hn_31_0
  have hW1 := triAngle_eq_winding hc03 (revPath_continuous hc23) (revPath_continuous hc02)
    (by simp [revPath, h03_1, h23_1]) (by simp [revPath, h23_0, h02_1]) (by simp [revPath, h02_0, h03_0])
    hn_03_1 (fun t => hn_23_1 _) (fun t => hn_02_1 _)
  have hW2 := triAngle_eq_winding hc01 (revPath_continuous hc31) (revPath_continuous hc03)
    (by simp [revPath, h01_1, h31_1]) (by simp [revPath, h31_0, h03_1]) (by simp [revPath, h03_0, h01_0])
    hn_01_2 (fun t => hn_31_2 _) (fun t => hn_03_2 _)
  have hW3 := triAngle_eq_winding hc02 (revPath_continuous hc12) (revPath_continuous hc01)
    (by simp [revPath, h02_1, h12_1]) (by simp [revPath, h12_0, h01_1]) (by simp [revPath, h01_0, h02_0])
    hn_02_3 (fun t => hn_12_3 _) (fun t => hn_01_3 _)
  unfold triAngle at hW0 hW1 hW2 hW3
  rw [hrev a23 v₁ hc23 hn_23_1, hrev a02 v₁ hc02 hn_02_1] at hW1
  rw [hrev a31 v₂ hc31 hn_31_2, hrev a03 v₂ hc03 hn_03_2] at hW2
  rw [hrev a12 v₃ hc12 hn_12_3, hrev a01 v₃ hc01 hn_01_3] at hW3
  -- Exact cancellation: `(T₀ - T₁ - T₂ - T₃) + (Sq₁ + Sq₂ + Sq₃) = 2 * S₀ = 2 * ms * π`!
  set W0 := triWinding a12 a23 a31 v₀
  set W1 := triWinding a03 (revPath a23) (revPath a02) v₁
  set W2 := triWinding a01 (revPath a31) (revPath a03) v₂
  set W3 := triWinding a02 (revPath a12) (revPath a01) v₃
  have hrel_real : ((W0 - W1 - W2 - W3 : ℤ) : ℝ) * (2 * Real.pi) = (ms : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrel_int : W0 - W1 - W2 - W3 = ms := by
    exact_mod_cast mul_right_cancel₀ h2pi hrel_real
  rcases hms_odd with ⟨k, hk⟩
  refine ⟨k + W1 + W2 + W3, ?_⟩
  omega

/-- If two triangles `T₀, T₁` both avoid `pInf`, and a point `b ≠ pInf` has nonzero winding number
around BOTH `T₀` and `T₁`, then the 3-piece link `(T₀, T₁, {pInf, b})` is NOT split! -/
private lemma not_isSplit_of_two_tris {pInf b : Sphere 2} (F : StereoFrame pInf) (hb : b ≠ pInf)
    {a₁ a₂ a₃ b₁ b₂ b₃ : I → Sphere 2}
    (ha1 : Continuous a₁) (ha2 : Continuous a₂) (ha3 : Continuous a₃)
    (hae12 : a₁ 1 = a₂ 0) (hae23 : a₂ 1 = a₃ 0) (hae31 : a₃ 1 = a₁ 0)
    (hap1 : ∀ t, a₁ t ≠ pInf) (hap2 : ∀ t, a₂ t ≠ pInf) (hap3 : ∀ t, a₃ t ≠ pInf)
    (hwa : triWinding (F.proj ∘ a₁) (F.proj ∘ a₂) (F.proj ∘ a₃) (F.proj b) ≠ 0)
    (hb1 : Continuous b₁) (hb2 : Continuous b₂) (hb3 : Continuous b₃)
    (hbe12 : b₁ 1 = b₂ 0) (hbe23 : b₂ 1 = b₃ 0) (hbe31 : b₃ 1 = b₁ 0)
    (hbp1 : ∀ t, b₁ t ≠ pInf) (hbp2 : ∀ t, b₂ t ≠ pInf) (hbp3 : ∀ t, b₃ t ≠ pInf)
    (hwb : triWinding (F.proj ∘ b₁) (F.proj ∘ b₂) (F.proj ∘ b₃) (F.proj b) ≠ 0) :
    ¬ IsSplit ![Set.range a₁ ∪ Set.range a₂ ∪ Set.range a₃,
                Set.range b₁ ∪ Set.range b₂ ∪ Set.range b₃,
                {pInf, b}] := by
  rintro ⟨C, U, V, _, _, _, hU_conn, hV_conn, hUV_disj, _, hsub, ⟨iU, hiU⟩, ⟨iV, hiV⟩⟩
  let P : Fin 3 → Set (Sphere 2) :=
    ![Set.range a₁ ∪ Set.range a₂ ∪ Set.range a₃,
      Set.range b₁ ∪ Set.range b₂ ∪ Set.range b₃,
      {pInf, b}]
  -- Helper: if `{pInf, b} ⊆ W` (connected) and `P 0` or `P 1` is disjoint from `W`, contradiction!
  have hcontra : ∀ W : Set (Sphere 2), IsConnected W → ({pInf, b} : Set (Sphere 2)) ⊆ W →
      (Disjoint W (P 0) ∨ Disjoint W (P 1)) → False := by
    intro W hW_conn hW_pts hdisj
    have hpW : pInf ∈ W := hW_pts (Set.mem_insert pInf {b})
    have hbW : b ∈ W := hW_pts (Set.mem_insert_of_mem pInf rfl)
    rcases hdisj with hd0 | hd1
    · refine not_connected_avoiding_tri F ha1 ha2 ha3 hae12 hae23 hae31 hap1 hap2 hap3 hb hwa
        hW_conn hpW hbW fun t => ?_
      refine ⟨fun h => Set.disjoint_left.mp hd0 h (Or.inl (Or.inl ⟨t, rfl⟩)),
              fun h => Set.disjoint_left.mp hd0 h (Or.inl (Or.inr ⟨t, rfl⟩)),
              fun h => Set.disjoint_left.mp hd0 h (Or.inr ⟨t, rfl⟩)⟩
    · refine not_connected_avoiding_tri F hb1 hb2 hb3 hbe12 hbe23 hbe31 hbp1 hbp2 hbp3 hb hwb
        hW_conn hpW hbW fun t => ?_
      refine ⟨fun h => Set.disjoint_left.mp hd1 h (Or.inl (Or.inl ⟨t, rfl⟩)),
              fun h => Set.disjoint_left.mp hd1 h (Or.inl (Or.inr ⟨t, rfl⟩)),
              fun h => Set.disjoint_left.mp hd1 h (Or.inr ⟨t, rfl⟩)⟩
  rcases hsub 2 with h2U | h2V
  · -- `P 2 ⊆ U`; use `iV` with `P iV ⊆ V` (must be `0` or `1` since `U ∩ V = ∅` and `pInf ∈ P 2`)
    match iV with
    | 0 => exact hcontra U hU_conn h2U (Or.inl (hUV_disj.mono_right hiV))
    | 1 => exact hcontra U hU_conn h2U (Or.inr (hUV_disj.mono_right hiV))
    | 2 => exact Set.disjoint_left.mp hUV_disj (h2U (Set.mem_insert pInf {b})) (hiV (Set.mem_insert pInf {b}))
  · -- `P 2 ⊆ V`; use `iU` with `P iU ⊆ U`
    match iU with
    | 0 => exact hcontra V hV_conn h2V (Or.inl (hUV_disj.symm.mono_right hiU))
    | 1 => exact hcontra V hV_conn h2V (Or.inr (hUV_disj.symm.mono_right hiU))
    | 2 => exact Set.disjoint_left.mp hUV_disj (hiU (Set.mem_insert pInf {b})) (h2V (Set.mem_insert pInf {b}))

/-! ### Section 5: `G11` is Intrinsically Type I Spherical 3-Linked -/

private lemma gAdj_ne_ten : ∀ u v : Fin 11, gAdj u v = true → u ≠ 10 ∧ v ≠ 10 := by decide

/-- Oriented arc for any directed edge `(u, v)` of `G11` in a `SphericalDrawing G11`. -/
private def dArc (D : SphericalDrawing G11) (u v : Fin 11) (h : G11.Adj u v) : I → Sphere 2 :=
  if hlt : u < v then
    D.arc ⟨(u, v), hlt, h⟩
  else
    revPath (D.arc ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) (G11.ne_of_adj h).symm, h.symm⟩)

private lemma dArc_continuous (D : SphericalDrawing G11) {u v : Fin 11} (h : G11.Adj u v) :
    Continuous (dArc D u v h) := by
  unfold dArc; split_ifs
  · exact D.arc_continuous _
  · exact revPath_continuous (D.arc_continuous _)

private lemma dArc_injective (D : SphericalDrawing G11) {u v : Fin 11} (h : G11.Adj u v) :
    Function.Injective (dArc D u v h) := by
  unfold dArc; split_ifs
  · exact D.arc_injective _
  · exact (D.arc_injective _).comp (fun _ _ hxy => by
      simpa using congrArg unitInterval.symm hxy)

private lemma dArc_zero (D : SphericalDrawing G11) {u v : Fin 11} (h : G11.Adj u v) :
    dArc D u v h 0 = D.vertex u := by
  unfold dArc; split_ifs
  · exact D.arc_start _
  · simp [revPath, D.arc_end]

private lemma dArc_one (D : SphericalDrawing G11) {u v : Fin 11} (h : G11.Adj u v) :
    dArc D u v h 1 = D.vertex v := by
  unfold dArc; split_ifs
  · exact D.arc_end _
  · simp [revPath, D.arc_start]

private lemma dArc_symm (D : SphericalDrawing G11) {u v : Fin 11} (h : G11.Adj u v) (t : I) :
    dArc D v u h.symm t = revPath (dArc D u v h) t := by
  unfold dArc revPath
  by_cases hlt : u < v
  · have hnlt : ¬ v < u := not_lt.mpr hlt.le
    rw [dif_pos hlt, dif_neg hnlt]
  · have hvlt : v < u := lt_of_le_of_ne (not_lt.mp hlt) (G11.ne_of_adj h).symm
    rw [dif_neg hlt, dif_pos hvlt, unitInterval.symm_symm]

private lemma edgeInterior_revPath (f : I → Sphere 2) :
    edgeInterior (revPath f) = edgeInterior f := by
  ext x
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨unitInterval.symm t,
      ⟨fun h => h1 (by simpa using congrArg unitInterval.symm h),
       fun h => h0 (by simpa using congrArg unitInterval.symm h)⟩, rfl⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨unitInterval.symm t,
      ⟨fun h => h1 (by simpa using congrArg unitInterval.symm h),
       fun h => h0 (by simpa using congrArg unitInterval.symm h)⟩, ?_⟩
    simp [revPath]

private lemma dArc_edgeInterior_eq (D : SphericalDrawing G11) {u v : Fin 11} (h : G11.Adj u v) :
    ∃ e : Edge G11, (e.val = (u, v) ∨ e.val = (v, u)) ∧ edgeInterior (dArc D u v h) = edgeInterior (D.arc e) := by
  unfold dArc
  by_cases hlt : u < v
  · rw [dif_pos hlt]; exact ⟨⟨(u, v), hlt, h⟩, Or.inl rfl, rfl⟩
  · rw [dif_neg hlt]
    exact ⟨⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) (G11.ne_of_adj h).symm, h.symm⟩, Or.inr rfl,
      edgeInterior_revPath _⟩

private lemma dArc_mem_carrier (D : SphericalDrawing G11) {u v : Fin 11} (h : G11.Adj u v) (t : I) :
    dArc D u v h t ∈ D.carrier := by
  by_cases h0 : t = 0
  · rw [h0, dArc_zero]; exact Or.inl ⟨u, rfl⟩
  · by_cases h1 : t = 1
    · rw [h1, dArc_one]; exact Or.inl ⟨v, rfl⟩
    · obtain ⟨e, _, heq⟩ := dArc_edgeInterior_eq D h
      have hmem : dArc D u v h t ∈ edgeInterior (D.arc e) := heq ▸ ⟨t, ⟨h0, h1⟩, rfl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨e, hmem⟩)

private lemma dArc_interior_avoids_vertex (D : SphericalDrawing G11) {u v : Fin 11} (h : G11.Adj u v)
    (t : I) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (w : Fin 11) : dArc D u v h t ≠ D.vertex w := by
  obtain ⟨e, _, heq⟩ := dArc_edgeInterior_eq D h
  have hmem : dArc D u v h t ∈ edgeInterior (D.arc e) := heq ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  intro hw
  exact Set.disjoint_left.mp (D.interior_avoids_vertices e) hmem ⟨w, hw.symm⟩

private lemma dArc_ne_vertex (D : SphericalDrawing G11) {u v w : Fin 11} (h : G11.Adj u v)
    (hwu : w ≠ u) (hwv : w ≠ v) (t : I) : dArc D u v h t ≠ D.vertex w := by
  by_cases h0 : t = 0
  · rw [h0, dArc_zero]; exact fun heq => hwu (D.vertex_injective heq).symm
  · by_cases h1 : t = 1
    · rw [h1, dArc_one]; exact fun heq => hwv (D.vertex_injective heq).symm
    · exact dArc_interior_avoids_vertex D h t h0 h1 w

private lemma dArc_interiors_disjoint (D : SphericalDrawing G11) {u₁ v₁ u₂ v₂ : Fin 11}
    (ha₁ : G11.Adj u₁ v₁) (ha₂ : G11.Adj u₂ v₂)
    (hne1 : (u₁, v₁) ≠ (u₂, v₂)) (hne2 : (u₁, v₁) ≠ (v₂, u₂)) :
    Disjoint (edgeInterior (dArc D u₁ v₁ ha₁)) (edgeInterior (dArc D u₂ v₂ ha₂)) := by
  obtain ⟨e₁, he1, hi1⟩ := dArc_edgeInterior_eq D ha₁
  obtain ⟨e₂, he2, hi2⟩ := dArc_edgeInterior_eq D ha₂
  rw [hi1, hi2]
  apply D.interiors_disjoint
  intro heq
  have hval : e₁.val = e₂.val := congrArg Subtype.val heq
  rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
  · exact hne1 (h1.symm.trans (hval.trans h2))
  · exact hne2 (h1.symm.trans (hval.trans h2))
  · exact hne2 (by
      have := h1.symm.trans (hval.trans h2)
      exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this))
  · exact hne1 (by
      have := h1.symm.trans (hval.trans h2)
      exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this))

private lemma dArc_disjoint (D : SphericalDrawing G11) {u₁ v₁ u₂ v₂ : Fin 11}
    (ha₁ : G11.Adj u₁ v₁) (ha₂ : G11.Adj u₂ v₂)
    (h1 : u₁ ≠ u₂) (h2 : u₁ ≠ v₂) (h3 : v₁ ≠ u₂) (h4 : v₁ ≠ v₂) (s t : I) :
    dArc D u₁ v₁ ha₁ s ≠ dArc D u₂ v₂ ha₂ t := by
  by_cases hs0 : s = 0
  · rw [hs0, dArc_zero]; exact (dArc_ne_vertex D ha₂ h1 h2 t).symm
  · by_cases hs1 : s = 1
    · rw [hs1, dArc_one]; exact (dArc_ne_vertex D ha₂ h3 h4 t).symm
    · by_cases ht0 : t = 0
      · rw [ht0, dArc_zero]; exact dArc_interior_avoids_vertex D ha₁ s hs0 hs1 u₂
      · by_cases ht1 : t = 1
        · rw [ht1, dArc_one]; exact dArc_interior_avoids_vertex D ha₁ s hs0 hs1 v₂
        · intro heq
          have hd := dArc_interiors_disjoint D ha₁ ha₂
            (fun h => h1 (congrArg Prod.fst h)) (fun h => h2 (congrArg Prod.fst h))
          exact Set.disjoint_left.mp hd ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ⟨ht0, ht1⟩, heq.symm⟩

private lemma dArc_ne_ten (D : SphericalDrawing G11) {u v : Fin 11} (h : G11.Adj u v) (t : I) :
    dArc D u v h t ≠ D.vertex 10 := by
  obtain ⟨hu, hv⟩ := gAdj_ne_ten u v h
  exact dArc_ne_vertex D h hu.symm hv.symm t

/-- Stereographically projected arc in `ℂ` for any directed edge `(u, v)` of `G11`. -/
private def cArc (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    (u v : Fin 11) (h : G11.Adj u v) : I → ℂ :=
  F.proj ∘ dArc D u v h

private lemma cArc_continuous (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {u v : Fin 11} (h : G11.Adj u v) : Continuous (cArc D F u v h) :=
  F.proj_continuousOn.comp_continuous (dArc_continuous D h) (dArc_ne_ten D h)

private lemma cArc_zero (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {u v : Fin 11} (h : G11.Adj u v) : cArc D F u v h 0 = F.proj (D.vertex u) := by
  simp [cArc, dArc_zero]

private lemma cArc_one (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {u v : Fin 11} (h : G11.Adj u v) : cArc D F u v h 1 = F.proj (D.vertex v) := by
  simp [cArc, dArc_one]

private lemma cArc_symm (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {u v : Fin 11} (h : G11.Adj u v) (t : I) :
    cArc D F v u h.symm t = revPath (cArc D F u v h) t :=
  congrArg F.proj (dArc_symm D h t)

private lemma cArc_ne_vertex (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {u v w : Fin 11} (h : G11.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) (hw10 : w ≠ 10) (t : I) :
    cArc D F u v h t ≠ F.proj (D.vertex w) := by
  intro heq
  have hw_ne : D.vertex w ≠ D.vertex 10 := fun h' => hw10 (D.vertex_injective h')
  exact dArc_ne_vertex D h hwu hwv t (F.proj_injOn (dArc_ne_ten D h t) hw_ne heq)

private lemma cArc_disjoint (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {u₁ v₁ u₂ v₂ : Fin 11} (ha₁ : G11.Adj u₁ v₁) (ha₂ : G11.Adj u₂ v₂)
    (h1 : u₁ ≠ u₂) (h2 : u₁ ≠ v₂) (h3 : v₁ ≠ u₂) (h4 : v₁ ≠ v₂) (s t : I) :
    cArc D F u₁ v₁ ha₁ s ≠ cArc D F u₂ v₂ ha₂ t := by
  intro heq
  exact dArc_disjoint D ha₁ ha₂ h1 h2 h3 h4 s t
    (F.proj_injOn (dArc_ne_ten D ha₁ s) (dArc_ne_ten D ha₂ t) heq)

/-- Winding number of a triangle `(x, y, z)` in `G11` around vertex `p` under `StereoFrame (D.vertex 10)`. -/
private def W_tri (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    (x y z : Fin 11) (hxy : G11.Adj x y) (hyz : G11.Adj y z) (hzx : G11.Adj z x)
    (p : Fin 11) : ℤ :=
  triWinding (cArc D F x y hxy) (cArc D F y z hyz) (cArc D F z x hzx) (F.proj (D.vertex p))

private lemma W_tri_mul_two_pi (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {x y z p : Fin 11} (hxy : G11.Adj x y) (hyz : G11.Adj y z) (hzx : G11.Adj z x)
    (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z) (hp10 : p ≠ 10) :
    triAngle (cArc D F x y hxy) (cArc D F y z hyz) (cArc D F z x hzx) (F.proj (D.vertex p)) =
      (W_tri D F x y z hxy hyz hzx p : ℝ) * (2 * Real.pi) :=
  triAngle_eq_winding (cArc_continuous D F hxy) (cArc_continuous D F hyz) (cArc_continuous D F hzx)
    ((cArc_one D F hxy).trans (cArc_zero D F hyz).symm)
    ((cArc_one D F hyz).trans (cArc_zero D F hzx).symm)
    ((cArc_one D F hzx).trans (cArc_zero D F hxy).symm)
    (cArc_ne_vertex D F hxy hpx hpy hp10)
    (cArc_ne_vertex D F hyz hpy hpz hp10)
    (cArc_ne_vertex D F hzx hpz hpx hp10)

private lemma W_tri_eq_of_adj (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {x y z p q : Fin 11} (hxy : G11.Adj x y) (hyz : G11.Adj y z) (hzx : G11.Adj z x)
    (hpq : G11.Adj p q)
    (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z)
    (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) :
    W_tri D F x y z hxy hyz hzx p = W_tri D F x y z hxy hyz hzx q := by
  have hconst := triAngle_const_along_path
    (cArc_continuous D F hxy) (cArc_continuous D F hyz) (cArc_continuous D F hzx)
    (cArc_continuous D F hpq)
    ((cArc_one D F hxy).trans (cArc_zero D F hyz).symm)
    ((cArc_one D F hyz).trans (cArc_zero D F hzx).symm)
    ((cArc_one D F hzx).trans (cArc_zero D F hxy).symm)
    (cArc_disjoint D F hxy hpq hpx.symm hqx.symm hpy.symm hqy.symm)
    (cArc_disjoint D F hyz hpq hpy.symm hqy.symm hpz.symm hqz.symm)
    (cArc_disjoint D F hzx hpq hpz.symm hqz.symm hpx.symm hqx.symm)
  rw [cArc_zero, cArc_one] at hconst
  unfold W_tri triWinding
  rw [hconst]

private lemma W_tri_apex_decomp (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {a u v w p : Fin 11}
    (hau : G11.Adj a u) (hav : G11.Adj a v) (haw : G11.Adj a w)
    (huv : G11.Adj u v) (hvw : G11.Adj v w) (hwu : G11.Adj w u)
    (hpa : p ≠ a) (hpu : p ≠ u) (hpv : p ≠ v) (hpw : p ≠ w) (hp10 : p ≠ 10) :
    W_tri D F u v w huv hvw hwu p =
      W_tri D F a u v hau huv hav.symm p +
      W_tri D F a v w hav hvw haw.symm p +
      W_tri D F a w u haw hwu hau.symm p := by
  have h0 := W_tri_mul_two_pi D F huv hvw hwu hpu hpv hpw hp10
  have h1 := W_tri_mul_two_pi D F hau huv hav.symm hpa hpu hpv hp10
  have h2 := W_tri_mul_two_pi D F hav hvw haw.symm hpa hpv hpw hp10
  have h3 := W_tri_mul_two_pi D F haw hwu hau.symm hpa hpw hpu hp10
  have hsym : ∀ {r s : Fin 11} (hrs : G11.Adj r s) (hpr : p ≠ r) (hps : p ≠ s),
      angleChange (fun t => cArc D F s r hrs.symm t - F.proj (D.vertex p)) =
      -angleChange (fun t => cArc D F r s hrs t - F.proj (D.vertex p)) := by
    intro r s hrs hpr hps
    have heq : (fun t => cArc D F s r hrs.symm t - F.proj (D.vertex p)) =
        (fun t => (fun q => cArc D F r s hrs q - F.proj (D.vertex p)) (unitInterval.symm t)) := by
      ext t; exact congrArg (· - F.proj (D.vertex p)) (cArc_symm D F hrs t)
    rw [heq]
    exact angleChange_symm (cont_sub_const (cArc_continuous D F hrs) (F.proj (D.vertex p)))
      (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F hrs hpr hps hp10 t))
  unfold triAngle at h0 h1 h2 h3
  rw [hsym hav hpa hpv] at h1
  rw [hsym haw hpa hpw] at h2
  rw [hsym hau hpa hpu] at h3
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmul : ((W_tri D F u v w huv hvw hwu p : ℤ) : ℝ) * (2 * Real.pi) =
      (((W_tri D F a u v hau huv hav.symm p +
         W_tri D F a v w hav hvw haw.symm p +
         W_tri D F a w u haw hwu hau.symm p : ℤ) : ℝ)) * (2 * Real.pi) := by
    push_cast; linarith
  exact_mod_cast mul_right_cancel₀ h2pi hmul

private lemma W_tri_K4_odd (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {a u v w : Fin 11}
    (hau : G11.Adj a u) (hav : G11.Adj a v) (haw : G11.Adj a w)
    (huv : G11.Adj u v) (hvw : G11.Adj v w) (hwu : G11.Adj w u) :
    Odd (W_tri D F u v w huv hvw hwu a +
      W_tri D F a u v hau huv hav.symm w +
      W_tri D F a v w hav hvw haw.symm u +
      W_tri D F a w u haw hwu hau.symm v) := by
  have ha_u : a ≠ u := G11.ne_of_adj hau
  have ha_v : a ≠ v := G11.ne_of_adj hav
  have ha_w : a ≠ w := G11.ne_of_adj haw
  have hu_v : u ≠ v := G11.ne_of_adj huv
  have hv_w : v ≠ w := G11.ne_of_adj hvw
  have hw_u : w ≠ u := G11.ne_of_adj hwu
  have hodd := K4_winding_odd
    (v₀ := F.proj (D.vertex a)) (v₁ := F.proj (D.vertex u))
    (v₂ := F.proj (D.vertex v)) (v₃ := F.proj (D.vertex w))
    (a01 := cArc D F a u hau) (a02 := cArc D F a v hav) (a03 := cArc D F a w haw)
    (a12 := cArc D F u v huv) (a23 := cArc D F v w hvw) (a31 := cArc D F w u hwu)
    (cArc_continuous D F hau) (cArc_continuous D F hav) (cArc_continuous D F haw)
    (cArc_continuous D F huv) (cArc_continuous D F hvw) (cArc_continuous D F hwu)
    (cArc_zero D F hau) (cArc_one D F hau)
    (cArc_zero D F hav) (cArc_one D F hav)
    (cArc_zero D F haw) (cArc_one D F haw)
    (cArc_zero D F huv) (cArc_one D F huv)
    (cArc_zero D F hvw) (cArc_one D F hvw)
    (cArc_zero D F hwu) (cArc_one D F hwu)
    (cArc_disjoint D F hau hvw ha_v ha_w hu_v hw_u.symm)
    (cArc_disjoint D F hav hwu ha_w ha_u hv_w hu_v.symm)
    (cArc_disjoint D F haw huv ha_u ha_v hw_u hv_w.symm)
  -- Identify the 3 reversed face windings with `-W_tri`
  have h10 := gAdj_ne_ten a u hau
  have h10' := gAdj_ne_ten v w hvw
  have hneg_tri : ∀ {p q r s : Fin 11} (hpq : G11.Adj p q) (hqr : G11.Adj q r) (hrp : G11.Adj r p)
      (hsp : s ≠ p) (hsq : s ≠ q) (hsr : s ≠ r) (hs10 : s ≠ 10),
      triWinding (cArc D F p r hrp.symm) (revPath (cArc D F q r hqr)) (revPath (cArc D F p q hpq))
        (F.proj (D.vertex s)) = -W_tri D F p q r hpq hqr hrp s := by
    intro p q r s hpq hqr hrp hsp hsq hsr hs10
    have hA := triAngle_eq_winding (cArc_continuous D F hrp.symm)
      (revPath_continuous (cArc_continuous D F hqr)) (revPath_continuous (cArc_continuous D F hpq))
      (by simp [revPath, cArc_one]) (by simp [revPath, cArc_one, cArc_zero])
      (by simp [revPath, cArc_zero])
      (cArc_ne_vertex D F hrp.symm hsp hsr hs10)
      (fun t => cArc_ne_vertex D F hqr hsq hsr hs10 _)
      (fun t => cArc_ne_vertex D F hpq hsp hsq hs10 _)
    have hB := W_tri_mul_two_pi D F hpq hqr hrp hsp hsq hsr hs10
    have hr1 : angleChange (fun t => cArc D F p r hrp.symm t - F.proj (D.vertex s)) =
        -angleChange (fun t => cArc D F r p hrp t - F.proj (D.vertex s)) := by
      have : (fun t => cArc D F p r hrp.symm t - F.proj (D.vertex s)) =
          (fun t => (fun q' => cArc D F r p hrp q' - F.proj (D.vertex s)) (unitInterval.symm t)) := by
        ext t; exact congrArg (· - F.proj (D.vertex s)) (cArc_symm D F hrp t)
      rw [this]
      exact angleChange_symm (cont_sub_const (cArc_continuous D F hrp) (F.proj (D.vertex s)))
        (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F hrp hsr hsp hs10 t))
    have hr2 : angleChange (fun t => revPath (cArc D F q r hqr) t - F.proj (D.vertex s)) =
        -angleChange (fun t => cArc D F q r hqr t - F.proj (D.vertex s)) :=
      angleChange_symm (cont_sub_const (cArc_continuous D F hqr) (F.proj (D.vertex s)))
        (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F hqr hsq hsr hs10 t))
    have hr3 : angleChange (fun t => revPath (cArc D F p q hpq) t - F.proj (D.vertex s)) =
        -angleChange (fun t => cArc D F p q hpq t - F.proj (D.vertex s)) :=
      angleChange_symm (cont_sub_const (cArc_continuous D F hpq) (F.proj (D.vertex s)))
        (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F hpq hsp hsq hs10 t))
    unfold triAngle at hA hB
    rw [hr1, hr2, hr3] at hA
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hmul : ((triWinding (cArc D F p r hrp.symm) (revPath (cArc D F q r hqr))
        (revPath (cArc D F p q hpq)) (F.proj (D.vertex s)) : ℤ) : ℝ) * (2 * Real.pi) =
        ((-W_tri D F p q r hpq hqr hrp s : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; linarith
    exact_mod_cast mul_right_cancel₀ h2pi hmul
  have he1 := hneg_tri hav hvw haw.symm ha_u.symm hu_v hw_u.symm h10.2
  have he2 := hneg_tri haw hwu hau.symm ha_v.symm hv_w hu_v.symm h10'.1
  have he3 := hneg_tri hau huv hav.symm ha_w.symm hw_u hv_w.symm h10'.2
  change Odd (W_tri D F u v w huv hvw hwu a +
    triWinding (cArc D F a w haw) (revPath (cArc D F v w hvw)) (revPath (cArc D F a v hav)) (F.proj (D.vertex u)) +
    triWinding (cArc D F a u hau) (revPath (cArc D F w u hwu)) (revPath (cArc D F a w haw)) (F.proj (D.vertex v)) +
    triWinding (cArc D F a v hav) (revPath (cArc D F u v huv)) (revPath (cArc D F a u hau)) (F.proj (D.vertex w))) at hodd
  rw [he1, he2, he3] at hodd
  rcases hodd with ⟨k, hk⟩
  refine ⟨k + W_tri D F a u v hau huv hav.symm w +
      W_tri D F a v w hav hvw haw.symm u +
      W_tri D F a w u haw hwu hau.symm v, ?_⟩
  omega

/-- The 16 triangular faces of the planar triangulation `G₁` on `{0..9}`. -/
private def faceVerts (f : Fin 16) : Fin 11 × Fin 11 × Fin 11 :=
  match f.1 with
  | 0 => (6, 0, 2)
  | 1 => (6, 2, 4)
  | 2 => (6, 4, 0)
  | 3 => (7, 0, 3)
  | 4 => (7, 3, 5)
  | 5 => (7, 5, 0)
  | 6 => (8, 1, 2)
  | 7 => (8, 2, 5)
  | 8 => (8, 5, 1)
  | 9 => (9, 1, 3)
  | 10 => (9, 3, 4)
  | 11 => (9, 4, 1)
  | 12 => (1, 3, 5)
  | 13 => (1, 2, 4)
  | 14 => (0, 3, 4)
  | _ => (0, 2, 5)

private lemma faceVerts_adj : ∀ f : Fin 16,
    G11.Adj (faceVerts f).1 (faceVerts f).2.1 ∧
    G11.Adj (faceVerts f).2.1 (faceVerts f).2.2 ∧
    G11.Adj (faceVerts f).2.2 (faceVerts f).1 := by decide

/-- Canonical hub vertex in `{0, 1} \ faceVerts f` (distance ≤ 2 to all of `Fin 10 \ faceVerts f`!). -/
private def faceHub (f : Fin 16) : Fin 11 :=
  let (x, y, z) := faceVerts f
  if x == 0 || y == 0 || z == 0 then 1 else 0

private lemma faceHub_valid : ∀ f : Fin 16,
    (faceHub f).1 < 10 ∧ faceHub f ≠ (faceVerts f).1 ∧
    faceHub f ≠ (faceVerts f).2.1 ∧ faceHub f ≠ (faceVerts f).2.2 := by decide

private lemma faceHub_dist_le_two : ∀ (f : Fin 16) (p : Fin 11),
    p.1 < 10 → p ≠ (faceVerts f).1 → p ≠ (faceVerts f).2.1 → p ≠ (faceVerts f).2.2 →
    p = faceHub f ∨ G11.Adj p (faceHub f) ∨
      ∃ m : Fin 11, m.1 < 10 ∧ m ≠ (faceVerts f).1 ∧ m ≠ (faceVerts f).2.1 ∧ m ≠ (faceVerts f).2.2 ∧
        G11.Adj p m ∧ G11.Adj m (faceHub f) := by decide

/-- Winding number of face `f : Fin 16` around any (equivalently, all) external vertices of `G₁`. -/
private def faceWinding (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10)) (f : Fin 16) : ℤ :=
  W_tri D F (faceVerts f).1 (faceVerts f).2.1 (faceVerts f).2.2
    (faceVerts_adj f).1 (faceVerts_adj f).2.1 (faceVerts_adj f).2.2 (faceHub f)

private lemma W_tri_face_eq (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    (f : Fin 16) {p : Fin 11} (hp10 : p.1 < 10)
    (hpx : p ≠ (faceVerts f).1) (hpy : p ≠ (faceVerts f).2.1) (hpz : p ≠ (faceVerts f).2.2) :
    W_tri D F (faceVerts f).1 (faceVerts f).2.1 (faceVerts f).2.2
      (faceVerts_adj f).1 (faceVerts_adj f).2.1 (faceVerts_adj f).2.2 p = faceWinding D F f := by
  have hh := faceHub_valid f
  rcases faceHub_dist_le_two f p hp10 hpx hpy hpz with rfl | hadj | ⟨m, _, hmx, hmy, hmz, hpm, hmh⟩
  · rfl
  · exact W_tri_eq_of_adj D F (faceVerts_adj f).1 (faceVerts_adj f).2.1 (faceVerts_adj f).2.2
      hadj hpx hpy hpz hh.2.1 hh.2.2.1 hh.2.2.2
  · exact (W_tri_eq_of_adj D F (faceVerts_adj f).1 (faceVerts_adj f).2.1 (faceVerts_adj f).2.2
      hpm hpx hpy hpz hmx hmy hmz).trans
      (W_tri_eq_of_adj D F (faceVerts_adj f).1 (faceVerts_adj f).2.1 (faceVerts_adj f).2.2
        hmh hmx hmy hmz hh.2.1 hh.2.2.1 hh.2.2.2)

/-- **5th `K₄` (Subdivided Octahedron `K₄` on `{0, 1, 2, 4}` with subdivided edge `0—3—1`)**:
The sum of the 16 face winding numbers of `G₁` is ALWAYS ODD! -/
private lemma faces16_sum_odd (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10)) :
    Odd (∑ f : Fin 16, faceWinding D F f) := by
  have h03 : G11.Adj 0 3 := by decide
  have h31 : G11.Adj 3 1 := by decide
  have h02 : G11.Adj 0 2 := by decide
  have h04 : G11.Adj 0 4 := by decide
  have h12 : G11.Adj 1 2 := by decide
  have h24 : G11.Adj 2 4 := by decide
  have h41 : G11.Adj 4 1 := by decide
  have h34 : G11.Adj 3 4 := by decide
  have h25 : G11.Adj 2 5 := by decide
  have h50 : G11.Adj 5 0 := by decide
  have h15 : G11.Adj 1 5 := by decide
  have h35 : G11.Adj 3 5 := by decide
  let a01 : I → ℂ := concatPath (cArc D F 0 3 h03) (cArc D F 3 1 h31)
  have ha01_c : Continuous a01 := concatPath_continuous (cArc_continuous D F h03)
    (cArc_continuous D F h31) ((cArc_one D F h03).trans (cArc_zero D F h31).symm)
  have ha01_0 : a01 0 = F.proj (D.vertex 0) := by
    dsimp only [a01, concatPath]
    rw [dif_pos (by norm_num)]
    have hz : (⟨2 * ((0 : I) : ℝ), by norm_num, by norm_num⟩ : I) = 0 :=
      Subtype.ext (by simp only [Set.Icc.coe_zero]; norm_num)
    rw [hz, cArc_zero]
  have ha01_1 : a01 1 = F.proj (D.vertex 1) := by
    dsimp only [a01, concatPath]
    rw [dif_neg (by norm_num)]
    have ho : (⟨2 * ((1 : I) : ℝ) - 1, by norm_num, by norm_num⟩ : I) = 1 :=
      Subtype.ext (by simp only [Set.Icc.coe_one]; norm_num)
    rw [ho, cArc_one]
  have hd_a01_24 : ∀ s t : I, a01 s ≠ cArc D F 2 4 h24 t := by
    intro s t; dsimp only [a01, concatPath]; split_ifs
    · exact cArc_disjoint D F h03 h24 (by decide) (by decide) (by decide) (by decide) _ t
    · exact cArc_disjoint D F h31 h24 (by decide) (by decide) (by decide) (by decide) _ t
  have hK4 := K4_winding_odd
    (v₀ := F.proj (D.vertex 0)) (v₁ := F.proj (D.vertex 1))
    (v₂ := F.proj (D.vertex 2)) (v₃ := F.proj (D.vertex 4))
    (a01 := a01) (a02 := cArc D F 0 2 h02) (a03 := cArc D F 0 4 h04)
    (a12 := cArc D F 1 2 h12) (a23 := cArc D F 2 4 h24) (a31 := cArc D F 4 1 h41)
    ha01_c (cArc_continuous D F h02) (cArc_continuous D F h04)
    (cArc_continuous D F h12) (cArc_continuous D F h24) (cArc_continuous D F h41)
    ha01_0 ha01_1
    (cArc_zero D F h02) (cArc_one D F h02)
    (cArc_zero D F h04) (cArc_one D F h04)
    (cArc_zero D F h12) (cArc_one D F h12)
    (cArc_zero D F h24) (cArc_one D F h24)
    (cArc_zero D F h41) (cArc_one D F h41)
    hd_a01_24
    (cArc_disjoint D F h02 h41 (by decide) (by decide) (by decide) (by decide))
    (cArc_disjoint D F h04 h12 (by decide) (by decide) (by decide) (by decide))
  set fw := faceWinding D F
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  -- Helper for flipping `angleChange` on reversed edges
  have hsym : ∀ {r s p : Fin 11} (hrs : G11.Adj r s) (hpr : p ≠ r) (hps : p ≠ s) (hp10 : p ≠ 10),
      angleChange (fun t => cArc D F s r hrs.symm t - F.proj (D.vertex p)) =
      -angleChange (fun t => cArc D F r s hrs t - F.proj (D.vertex p)) := by
    intro r s p hrs hpr hps hp10
    have heq : (fun t => cArc D F s r hrs.symm t - F.proj (D.vertex p)) =
        (fun t => (fun q => cArc D F r s hrs q - F.proj (D.vertex p)) (unitInterval.symm t)) := by
      ext t; exact congrArg (· - F.proj (D.vertex p)) (cArc_symm D F hrs t)
    rw [heq]
    exact angleChange_symm (cont_sub_const (cArc_continuous D F hrs) (F.proj (D.vertex p)))
      (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F hrs hpr hps hp10 t))
  have hrev_c : ∀ {r s p : Fin 11} (hrs : G11.Adj r s) (hpr : p ≠ r) (hps : p ≠ s) (hp10 : p ≠ 10),
      angleChange (fun t => revPath (cArc D F r s hrs) t - F.proj (D.vertex p)) =
      -angleChange (fun t => cArc D F r s hrs t - F.proj (D.vertex p)) := by
    intro r s p hrs hpr hps hp10
    exact angleChange_symm (cont_sub_const (cArc_continuous D F hrs) (F.proj (D.vertex p)))
      (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F hrs hpr hps hp10 t))
  -- Identify the 4 terms of `hK4` in terms of `fw 0 .. fw 15`!
  -- Term 0: `(1, 2, 4)` around `0` = `fw 13`
  have hT0 : triWinding (cArc D F 1 2 h12) (cArc D F 2 4 h24) (cArc D F 4 1 h41)
      (F.proj (D.vertex 0)) = fw 13 :=
    W_tri_face_eq D F 13 (by decide) (by decide) (by decide) (by decide)
  -- Term 1: `(0→4→2→0)` around `1` = `-W_tri 0 2 4 1 = -(fw 0 + fw 1 + fw 2)`
  have hT1 : triWinding (cArc D F 0 4 h04) (revPath (cArc D F 2 4 h24)) (revPath (cArc D F 0 2 h02))
      (F.proj (D.vertex 1)) = -(fw 0 + fw 1 + fw 2) := by
    have hA := triAngle_eq_winding (cArc_continuous D F h04)
      (revPath_continuous (cArc_continuous D F h24)) (revPath_continuous (cArc_continuous D F h02))
      (by simp [revPath, cArc_one]) (by simp [revPath, cArc_one, cArc_zero])
      (by simp [revPath, cArc_zero])
      (cArc_ne_vertex D F h04 (w := 1) (by decide) (by decide) (by decide))
      (fun t => cArc_ne_vertex D F h24 (w := 1) (by decide) (by decide) (by decide) _)
      (fun t => cArc_ne_vertex D F h02 (w := 1) (by decide) (by decide) (by decide) _)
    have hB := W_tri_mul_two_pi D F h02 h24 h04.symm (p := 1) (by decide) (by decide) (by decide) (by decide)
    unfold triAngle at hA hB
    rw [hrev_c h24 (by decide) (by decide) (by decide),
      hrev_c h02 (by decide) (by decide) (by decide)] at hA
    rw [hsym h04 (by decide) (by decide) (by decide)] at hB
    have hneg : triWinding (cArc D F 0 4 h04) (revPath (cArc D F 2 4 h24))
        (revPath (cArc D F 0 2 h02)) (F.proj (D.vertex 1)) =
        -W_tri D F 0 2 4 h02 h24 h04.symm 1 := by
      have hm : ((triWinding (cArc D F 0 4 h04) (revPath (cArc D F 2 4 h24))
          (revPath (cArc D F 0 2 h02)) (F.proj (D.vertex 1)) : ℤ) : ℝ) * (2 * Real.pi) =
          ((-W_tri D F 0 2 4 h02 h24 h04.symm 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith
      exact_mod_cast mul_right_cancel₀ h2pi hm
    have hdec := W_tri_apex_decomp D F (a := 6) (u := 0) (v := 2) (w := 4) (p := 1)
      (by decide) (by decide) (by decide) h02 h24 h04.symm
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hf0 : W_tri D F 6 0 2 (by decide) h02 (by decide) 1 = fw 0 :=
      W_tri_face_eq D F 0 (by decide) (by decide) (by decide) (by decide)
    have hf1 : W_tri D F 6 2 4 (by decide) h24 (by decide) 1 = fw 1 :=
      W_tri_face_eq D F 1 (by decide) (by decide) (by decide) (by decide)
    have hf2 : W_tri D F 6 4 0 (by decide) h04.symm (by decide) 1 = fw 2 :=
      W_tri_face_eq D F 2 (by decide) (by decide) (by decide) (by decide)
    rw [hneg, hdec, hf0, hf1, hf2]
  -- Term 2: `(0→3→1→4→0)` around `2` = `fw 14 - (fw 9 + fw 10 + fw 11)`
  have hT2 : triWinding a01 (revPath (cArc D F 4 1 h41)) (revPath (cArc D F 0 4 h04))
      (F.proj (D.vertex 2)) = fw 14 - (fw 9 + fw 10 + fw 11) := by
    have ha01_ne2 : ∀ t, a01 t ≠ F.proj (D.vertex 2) := fun t => by
      dsimp only [a01, concatPath]; split_ifs
      · exact cArc_ne_vertex D F h03 (by decide) (by decide) (by decide) _
      · exact cArc_ne_vertex D F h31 (by decide) (by decide) (by decide) _
    have hA := triAngle_eq_winding ha01_c
      (revPath_continuous (cArc_continuous D F h41)) (revPath_continuous (cArc_continuous D F h04))
      (by simp [revPath, ha01_1, cArc_one]) (by simp [revPath, cArc_zero, cArc_one])
      (by simp [revPath, cArc_zero, ha01_0])
      ha01_ne2
      (fun t => cArc_ne_vertex D F h41 (by decide) (by decide) (by decide) _)
      (fun t => cArc_ne_vertex D F h04 (by decide) (by decide) (by decide) _)
    have hcat2 : angleChange (fun t => a01 t - F.proj (D.vertex 2)) =
        angleChange (fun t => cArc D F 0 3 h03 t - F.proj (D.vertex 2)) +
        angleChange (fun t => cArc D F 3 1 h31 t - F.proj (D.vertex 2)) := by
      have heq : (fun t => a01 t - F.proj (D.vertex 2)) =
          concatPath (fun t => cArc D F 0 3 h03 t - F.proj (D.vertex 2))
                     (fun t => cArc D F 3 1 h31 t - F.proj (D.vertex 2)) := by
        ext t; dsimp only [a01, concatPath]; split_ifs <;> rfl
      rw [heq]
      exact angleChange_concat (cont_sub_const (cArc_continuous D F h03) (F.proj (D.vertex 2)))
        (cont_sub_const (cArc_continuous D F h31) (F.proj (D.vertex 2)))
        (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F h03 (by decide) (by decide) (by decide) t))
        (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F h31 (by decide) (by decide) (by decide) t))
        (by rw [cArc_one, cArc_zero])
    have hW14 := W_tri_mul_two_pi D F h03 h34 h04.symm (p := 2) (by decide) (by decide) (by decide) (by decide)
    have hWT9 := W_tri_mul_two_pi D F h31.symm h34 h41 (p := 2) (by decide) (by decide) (by decide) (by decide)
    unfold triAngle at hA hW14 hWT9
    rw [hcat2, hrev_c h41 (by decide) (by decide) (by decide),
      hrev_c h04 (by decide) (by decide) (by decide)] at hA
    rw [hsym h04 (by decide) (by decide) (by decide)] at hW14
    rw [hsym h31 (by decide) (by decide) (by decide)] at hWT9
    have hrel : triWinding a01 (revPath (cArc D F 4 1 h41)) (revPath (cArc D F 0 4 h04))
        (F.proj (D.vertex 2)) =
        W_tri D F 0 3 4 h03 h34 h04.symm 2 - W_tri D F 1 3 4 h31.symm h34 h41 2 := by
      have hm : ((triWinding a01 (revPath (cArc D F 4 1 h41)) (revPath (cArc D F 0 4 h04))
          (F.proj (D.vertex 2)) : ℤ) : ℝ) * (2 * Real.pi) =
          (((W_tri D F 0 3 4 h03 h34 h04.symm 2 - W_tri D F 1 3 4 h31.symm h34 h41 2 : ℤ) : ℝ)) *
          (2 * Real.pi) := by
        push_cast; linarith
      exact_mod_cast mul_right_cancel₀ h2pi hm
    have hf14 : W_tri D F 0 3 4 h03 h34 h04.symm 2 = fw 14 :=
      W_tri_face_eq D F 14 (by decide) (by decide) (by decide) (by decide)
    have hdec9 := W_tri_apex_decomp D F (a := 9) (u := 1) (v := 3) (w := 4) (p := 2)
      (by decide) (by decide) (by decide) h31.symm h34 h41
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hf9 : W_tri D F 9 1 3 (by decide) h31.symm (by decide) 2 = fw 9 :=
      W_tri_face_eq D F 9 (by decide) (by decide) (by decide) (by decide)
    have hf10 : W_tri D F 9 3 4 (by decide) h34 (by decide) 2 = fw 10 :=
      W_tri_face_eq D F 10 (by decide) (by decide) (by decide) (by decide)
    have hf11 : W_tri D F 9 4 1 (by decide) h41 (by decide) 2 = fw 11 :=
      W_tri_face_eq D F 11 (by decide) (by decide) (by decide) (by decide)
    rw [hrel, hf14, hdec9, hf9, hf10, hf11]
  -- Term 3: `(0→2→1→3→0)` around `4` = `fw 15 - (fw 6+fw 7+fw 8) + fw 12 - (fw 3+fw 4+fw 5)`
  have hT3 : triWinding (cArc D F 0 2 h02) (revPath (cArc D F 1 2 h12)) (revPath a01)
      (F.proj (D.vertex 4)) =
      fw 15 - (fw 6 + fw 7 + fw 8) + fw 12 - (fw 3 + fw 4 + fw 5) := by
    have ha01_ne4 : ∀ t, a01 t ≠ F.proj (D.vertex 4) := fun t => by
      dsimp only [a01, concatPath]; split_ifs
      · exact cArc_ne_vertex D F h03 (by decide) (by decide) (by decide) _
      · exact cArc_ne_vertex D F h31 (by decide) (by decide) (by decide) _
    have hA := triAngle_eq_winding (cArc_continuous D F h02)
      (revPath_continuous (cArc_continuous D F h12)) (revPath_continuous ha01_c)
      (by simp [revPath, cArc_one]) (by simp [revPath, cArc_zero, ha01_1])
      (by simp [revPath, ha01_0, cArc_zero])
      (cArc_ne_vertex D F h02 (by decide) (by decide) (by decide))
      (fun t => cArc_ne_vertex D F h12 (by decide) (by decide) (by decide) _)
      (fun t => ha01_ne4 _)
    have hcat4 : angleChange (fun t => revPath a01 t - F.proj (D.vertex 4)) =
        -(angleChange (fun t => cArc D F 0 3 h03 t - F.proj (D.vertex 4)) +
          angleChange (fun t => cArc D F 3 1 h31 t - F.proj (D.vertex 4))) := by
      unfold revPath
      rw [angleChange_symm (cont_sub_const ha01_c (F.proj (D.vertex 4))) (fun t => sub_ne_zero.mpr (ha01_ne4 t))]
      have heq : (fun t => a01 t - F.proj (D.vertex 4)) =
          concatPath (fun t => cArc D F 0 3 h03 t - F.proj (D.vertex 4))
                     (fun t => cArc D F 3 1 h31 t - F.proj (D.vertex 4)) := by
        ext t; dsimp only [a01, concatPath]; split_ifs <;> rfl
      rw [heq, angleChange_concat (cont_sub_const (cArc_continuous D F h03) (F.proj (D.vertex 4)))
        (cont_sub_const (cArc_continuous D F h31) (F.proj (D.vertex 4)))
        (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F h03 (by decide) (by decide) (by decide) t))
        (fun t => sub_ne_zero.mpr (cArc_ne_vertex D F h31 (by decide) (by decide) (by decide) t))
        (by rw [cArc_one, cArc_zero])]
    have hW15 := W_tri_mul_two_pi D F h02 h25 h50 (p := 4) (by decide) (by decide) (by decide) (by decide)
    have hWT8 := W_tri_mul_two_pi D F h12 h25 h15.symm (p := 4) (by decide) (by decide) (by decide) (by decide)
    have hW12 := W_tri_mul_two_pi D F h31.symm h35 h15.symm (p := 4) (by decide) (by decide) (by decide) (by decide)
    have hWT7 := W_tri_mul_two_pi D F h03 h35 h50 (p := 4) (by decide) (by decide) (by decide) (by decide)
    unfold triAngle at hA hW15 hWT8 hW12 hWT7
    rw [hrev_c h12 (by decide) (by decide) (by decide), hcat4] at hA
    rw [hsym h15 (by decide) (by decide) (by decide)] at hWT8 hW12
    rw [hsym h31 (by decide) (by decide) (by decide)] at hW12
    have hrel : triWinding (cArc D F 0 2 h02) (revPath (cArc D F 1 2 h12)) (revPath a01)
        (F.proj (D.vertex 4)) =
        W_tri D F 0 2 5 h02 h25 h50 4 - W_tri D F 1 2 5 h12 h25 h15.symm 4 +
        W_tri D F 1 3 5 h31.symm h35 h15.symm 4 - W_tri D F 0 3 5 h03 h35 h50 4 := by
      have hm : ((triWinding (cArc D F 0 2 h02) (revPath (cArc D F 1 2 h12)) (revPath a01)
          (F.proj (D.vertex 4)) : ℤ) : ℝ) * (2 * Real.pi) =
          (((W_tri D F 0 2 5 h02 h25 h50 4 - W_tri D F 1 2 5 h12 h25 h15.symm 4 +
             W_tri D F 1 3 5 h31.symm h35 h15.symm 4 - W_tri D F 0 3 5 h03 h35 h50 4 : ℤ) : ℝ)) *
          (2 * Real.pi) := by
        push_cast; linarith
      exact_mod_cast mul_right_cancel₀ h2pi hm
    have hf15 : W_tri D F 0 2 5 h02 h25 h50 4 = fw 15 :=
      W_tri_face_eq D F 15 (by decide) (by decide) (by decide) (by decide)
    have hf12 : W_tri D F 1 3 5 h31.symm h35 h15.symm 4 = fw 12 :=
      W_tri_face_eq D F 12 (by decide) (by decide) (by decide) (by decide)
    have hdec8 := W_tri_apex_decomp D F (a := 8) (u := 1) (v := 2) (w := 5) (p := 4)
      (by decide) (by decide) (by decide) h12 h25 h15.symm
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hf6 : W_tri D F 8 1 2 (by decide) h12 (by decide) 4 = fw 6 :=
      W_tri_face_eq D F 6 (by decide) (by decide) (by decide) (by decide)
    have hf7 : W_tri D F 8 2 5 (by decide) h25 (by decide) 4 = fw 7 :=
      W_tri_face_eq D F 7 (by decide) (by decide) (by decide) (by decide)
    have hf8 : W_tri D F 8 5 1 (by decide) h15.symm (by decide) 4 = fw 8 :=
      W_tri_face_eq D F 8 (by decide) (by decide) (by decide) (by decide)
    have hdec7 := W_tri_apex_decomp D F (a := 7) (u := 0) (v := 3) (w := 5) (p := 4)
      (by decide) (by decide) (by decide) h03 h35 h50
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hf3 : W_tri D F 7 0 3 (by decide) h03 (by decide) 4 = fw 3 :=
      W_tri_face_eq D F 3 (by decide) (by decide) (by decide) (by decide)
    have hf4 : W_tri D F 7 3 5 (by decide) h35 (by decide) 4 = fw 4 :=
      W_tri_face_eq D F 4 (by decide) (by decide) (by decide) (by decide)
    have hf5 : W_tri D F 7 5 0 (by decide) h50 (by decide) 4 = fw 5 :=
      W_tri_face_eq D F 5 (by decide) (by decide) (by decide) (by decide)
    rw [hrel, hf15, hf12, hdec8, hf6, hf7, hf8, hdec7, hf3, hf4, hf5]
  rw [hT0, hT1, hT2, hT3] at hK4
  have hsum : (∑ f : Fin 16, fw f) =
      fw 0 + fw 1 + fw 2 + fw 3 + fw 4 + fw 5 + fw 6 + fw 7 +
      fw 8 + fw 9 + fw 10 + fw 11 + fw 12 + fw 13 + fw 14 + fw 15 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [show (∑ f : Fin 16, faceWinding D F f) = ∑ f : Fin 16, fw f from rfl, hsum]
  rcases hK4 with ⟨k, hk⟩
  refine ⟨k + (fw 0 + fw 1 + fw 2 + fw 3 + fw 4 + fw 5 + fw 6 + fw 7 + fw 8 + fw 9 + fw 10 + fw 11), ?_⟩
  omega

/-- The 4 apex `K₄` subgraphs `(a, u, v, w)` and their 3 incident face indices in `Fin 16`. -/
private def apexData : Fin 4 → (Fin 11 × Fin 11 × Fin 11 × Fin 11) × (Fin 16 × Fin 16 × Fin 16)
  | 0 => ((6, 0, 2, 4), (0, 1, 2))
  | 1 => ((7, 0, 3, 5), (3, 4, 5))
  | 2 => ((8, 1, 2, 5), (6, 7, 8))
  | 3 => ((9, 1, 3, 4), (9, 10, 11))

/-- For each of the 16 faces `f`, an apex `k : Fin 4` whose `K₄` is vertex-disjoint from `f`. -/
private def disjointApex (f : Fin 16) : Fin 4 :=
  match f.1 with
  | 0 => 3 | 1 => 1 | 2 => 2
  | 3 => 2 | 4 => 0 | 5 => 3
  | 6 => 1 | 7 => 3 | 8 => 0
  | 9 => 0 | 10 => 2 | 11 => 1
  | 12 => 0 | 13 => 1 | 14 => 2 | _ => 3

private lemma apexData_spec : ∀ k : Fin 4,
    let ((a, u, v, w), (f0, f1, f2)) := apexData k
    a.1 < 10 ∧ u.1 < 10 ∧ v.1 < 10 ∧ w.1 < 10 ∧
    G11.Adj a u ∧ G11.Adj a v ∧ G11.Adj a w ∧ G11.Adj u v ∧ G11.Adj v w ∧ G11.Adj w u ∧
    faceVerts f0 = (a, u, v) ∧ faceVerts f1 = (a, v, w) ∧ faceVerts f2 = (a, w, u) := by decide

private lemma disjointApex_disj : ∀ f : Fin 16,
    let (x, y, z) := faceVerts f
    let ((a, u, v, w), _) := apexData (disjointApex f)
    x ≠ a ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w ∧
    y ≠ a ∧ y ≠ u ∧ y ≠ v ∧ y ≠ w ∧
    z ≠ a ∧ z ≠ u ∧ z ≠ v ∧ z ≠ w := by decide

private lemma exists_common_ext_vertex : ∀ (f g : Fin 16),
    let (x1, y1, z1) := faceVerts f
    let (x2, y2, z2) := faceVerts g
    ∃ c : Fin 11, c.1 < 10 ∧
      c ≠ x1 ∧ c ≠ y1 ∧ c ≠ z1 ∧ c ≠ x2 ∧ c ≠ y2 ∧ c ≠ z2 := by decide

/-- Construct a `HasTypeILink D` witness from two vertex-disjoint triangles of `G11`
and a vertex `b < 10` around which BOTH triangles have nonzero winding number! -/
private lemma hasTypeILink_of_two_tris (D : SphericalDrawing G11) (F : StereoFrame (D.vertex 10))
    {x₁ y₁ z₁ x₂ y₂ z₂ b : Fin 11}
    (h1xy : G11.Adj x₁ y₁) (h1yz : G11.Adj y₁ z₁) (h1zx : G11.Adj z₁ x₁)
    (h2xy : G11.Adj x₂ y₂) (h2yz : G11.Adj y₂ z₂) (h2zx : G11.Adj z₂ x₂)
    (hb10 : b ≠ 10)
    (hbx1 : b ≠ x₁) (hby1 : b ≠ y₁) (hbz1 : b ≠ z₁)
    (hbx2 : b ≠ x₂) (hby2 : b ≠ y₂) (hbz2 : b ≠ z₂)
    (hd11 : x₁ ≠ x₂) (hd12 : x₁ ≠ y₂) (hd13 : x₁ ≠ z₂)
    (hd21 : y₁ ≠ x₂) (hd22 : y₁ ≠ y₂) (hd23 : y₁ ≠ z₂)
    (hd31 : z₁ ≠ x₂) (hd32 : z₁ ≠ y₂) (hd33 : z₁ ≠ z₂)
    (hw1 : W_tri D F x₁ y₁ z₁ h1xy h1yz h1zx b ≠ 0)
    (hw2 : W_tri D F x₂ y₂ z₂ h2xy h2yz h2zx b ≠ 0) :
    HasTypeILink D := by
  let a₁ := dArc D x₁ y₁ h1xy
  let a₂ := dArc D y₁ z₁ h1yz
  let a₃ := dArc D z₁ x₁ h1zx
  let b₁ := dArc D x₂ y₂ h2xy
  let b₂ := dArc D y₂ z₂ h2yz
  let b₃ := dArc D z₂ x₂ h2zx
  let P : Fin 3 → Set (Sphere 2) :=
    ![Set.range a₁ ∪ Set.range a₂ ∪ Set.range a₃,
      Set.range b₁ ∪ Set.range b₂ ∪ Set.range b₃,
      {D.vertex 10, D.vertex b}]
  have hmk_circle : ∀ {x y z : Fin 11} (hxy : G11.Adj x y) (hyz : G11.Adj y z) (hzx : G11.Adj z x),
      IsCircle (Set.range (dArc D x y hxy) ∪ Set.range (dArc D y z hyz) ∪ Set.range (dArc D z x hzx)) := by
    intro x y z hxy hyz hzx
    have hne_xy : x ≠ y := G11.ne_of_adj hxy
    have hne_yz : y ≠ z := G11.ne_of_adj hyz
    have hne_zx : z ≠ x := G11.ne_of_adj hzx
    exact isCircle_of_three_arcs
      (dArc_continuous D hxy) (dArc_continuous D hyz) (dArc_continuous D hzx)
      (dArc_injective D hxy) (dArc_injective D hyz) (dArc_injective D hzx)
      ((dArc_one D hxy).trans (dArc_zero D hyz).symm)
      ((dArc_one D hyz).trans (dArc_zero D hzx).symm)
      ((dArc_one D hzx).trans (dArc_zero D hxy).symm)
      (by rw [dArc_zero, dArc_zero]; exact fun h => hne_xy (D.vertex_injective h))
      (by rw [dArc_zero, dArc_zero]; exact fun h => hne_yz (D.vertex_injective h))
      (by rw [dArc_zero, dArc_zero]; exact fun h => hne_zx (D.vertex_injective h))
      (dArc_interiors_disjoint D hxy hyz (fun h => hne_xy (congrArg Prod.fst h))
        (fun h => hne_zx (congrArg Prod.fst h).symm))
      (dArc_interiors_disjoint D hyz hzx (fun h => hne_yz (congrArg Prod.fst h))
        (fun h => hne_xy (congrArg Prod.fst h).symm))
      (dArc_interiors_disjoint D hzx hxy (fun h => hne_zx (congrArg Prod.fst h))
        (fun h => hne_yz (congrArg Prod.fst h).symm))
      (fun t h0 h1 => by
        rw [dArc_zero, dArc_zero, dArc_zero]
        exact ⟨dArc_interior_avoids_vertex D hxy t h0 h1 x,
               dArc_interior_avoids_vertex D hxy t h0 h1 y,
               dArc_interior_avoids_vertex D hxy t h0 h1 z⟩)
      (fun t h0 h1 => by
        rw [dArc_zero, dArc_zero, dArc_zero]
        exact ⟨dArc_interior_avoids_vertex D hyz t h0 h1 x,
               dArc_interior_avoids_vertex D hyz t h0 h1 y,
               dArc_interior_avoids_vertex D hyz t h0 h1 z⟩)
      (fun t h0 h1 => by
        rw [dArc_zero, dArc_zero, dArc_zero]
        exact ⟨dArc_interior_avoids_vertex D hzx t h0 h1 x,
               dArc_interior_avoids_vertex D hzx t h0 h1 y,
               dArc_interior_avoids_vertex D hzx t h0 h1 z⟩)
  refine ⟨P, 10, b, hb10.symm, hmk_circle h1xy h1yz h1zx, hmk_circle h2xy h2yz h2zx, rfl, ?_, ?_, ?_⟩
  · intro i
    match i with
    | 0 =>
      rintro _ ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
      · exact dArc_mem_carrier D h1xy t
      · exact dArc_mem_carrier D h1yz t
      · exact dArc_mem_carrier D h1zx t
    | 1 =>
      rintro _ ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
      · exact dArc_mem_carrier D h2xy t
      · exact dArc_mem_carrier D h2yz t
      · exact dArc_mem_carrier D h2zx t
    | 2 =>
      rintro _ (rfl | rfl)
      · exact Or.inl ⟨10, rfl⟩
      · exact Or.inl ⟨b, rfl⟩
  · have h01 : Disjoint (P 0) (P 1) := by
      rw [Set.disjoint_left]
      rintro _ ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩) ((⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩)
      · exact dArc_disjoint D h1xy h2xy hd11 hd12 hd21 hd22 s t ht.symm
      · exact dArc_disjoint D h1xy h2yz hd12 hd13 hd22 hd23 s t ht.symm
      · exact dArc_disjoint D h1xy h2zx hd13 hd11 hd23 hd21 s t ht.symm
      · exact dArc_disjoint D h1yz h2xy hd21 hd22 hd31 hd32 s t ht.symm
      · exact dArc_disjoint D h1yz h2yz hd22 hd23 hd32 hd33 s t ht.symm
      · exact dArc_disjoint D h1yz h2zx hd23 hd21 hd33 hd31 s t ht.symm
      · exact dArc_disjoint D h1zx h2xy hd31 hd32 hd11 hd12 s t ht.symm
      · exact dArc_disjoint D h1zx h2yz hd32 hd33 hd12 hd13 s t ht.symm
      · exact dArc_disjoint D h1zx h2zx hd33 hd31 hd13 hd11 s t ht.symm
    have h02 : Disjoint (P 0) (P 2) := by
      rw [Set.disjoint_left]
      rintro _ ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩) (h | h)
      · exact dArc_ne_ten D h1xy s h
      · exact dArc_ne_vertex D h1xy hbx1 hby1 s h
      · exact dArc_ne_ten D h1yz s h
      · exact dArc_ne_vertex D h1yz hby1 hbz1 s h
      · exact dArc_ne_ten D h1zx s h
      · exact dArc_ne_vertex D h1zx hbz1 hbx1 s h
    have h12 : Disjoint (P 1) (P 2) := by
      rw [Set.disjoint_left]
      rintro _ ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩) (h | h)
      · exact dArc_ne_ten D h2xy s h
      · exact dArc_ne_vertex D h2xy hbx2 hby2 s h
      · exact dArc_ne_ten D h2yz s h
      · exact dArc_ne_vertex D h2yz hby2 hbz2 s h
      · exact dArc_ne_ten D h2zx s h
      · exact dArc_ne_vertex D h2zx hbz2 hbx2 s h
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 0, 1 => exact h01
    | 0, 2 => exact h02
    | 1, 0 => exact h01.symm
    | 1, 1 => exact absurd rfl hij
    | 1, 2 => exact h12
    | 2, 0 => exact h02.symm
    | 2, 1 => exact h12.symm
    | 2, 2 => exact absurd rfl hij
  · exact not_isSplit_of_two_tris F (fun h => hb10 (D.vertex_injective h))
      (dArc_continuous D h1xy) (dArc_continuous D h1yz) (dArc_continuous D h1zx)
      ((dArc_one D h1xy).trans (dArc_zero D h1yz).symm)
      ((dArc_one D h1yz).trans (dArc_zero D h1zx).symm)
      ((dArc_one D h1zx).trans (dArc_zero D h1xy).symm)
      (dArc_ne_ten D h1xy) (dArc_ne_ten D h1yz) (dArc_ne_ten D h1zx) hw1
      (dArc_continuous D h2xy) (dArc_continuous D h2yz) (dArc_continuous D h2zx)
      ((dArc_one D h2xy).trans (dArc_zero D h2yz).symm)
      ((dArc_one D h2yz).trans (dArc_zero D h2zx).symm)
      ((dArc_one D h2zx).trans (dArc_zero D h2xy).symm)
      (dArc_ne_ten D h2xy) (dArc_ne_ten D h2yz) (dArc_ne_ten D h2zx) hw2

/-- **Main Topological Theorem**: `G11` is intrinsically Type I spherical 3-linked! -/
private lemma intrinsicallyTypeILinked_G11 : IntrinsicallyTypeILinked G11 := by
  refine ⟨⟨G11Drawing⟩, fun D => ?_⟩
  obtain ⟨uF, vF, huu, hvv, hup, hvp, huv⟩ := exists_onb_of_sphere2 (D.vertex 10)
  let F : StereoFrame (D.vertex 10) := ⟨uF, vF, huu, hvv, hup, hvp, huv⟩
  -- Step 1: Some face `f : Fin 16` has ODD winding number!
  have hsum_odd := faces16_sum_odd D F
  have hex_odd : ∃ f : Fin 16, Odd (faceWinding D F f) := by
    by_contra hall
    push Not at hall
    have heven : ∀ f : Fin 16, ∃ k : ℤ, faceWinding D F f = 2 * k := by
      intro f
      rcases Int.even_or_odd (faceWinding D F f) with ⟨k, hk⟩ | hodd
      · exact ⟨k, by omega⟩
      · exact absurd hodd (hall f)
    choose kf hkf using heven
    have hsum_even : ∑ f : Fin 16, faceWinding D F f = 2 * ∑ f : Fin 16, kf f := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => hkf f
    rcases hsum_odd with ⟨m, hm⟩
    omega
  obtain ⟨f, hf_odd⟩ := hex_odd
  -- Step 2: Take the apex `k := disjointApex f` whose `K₄ = {a, u, v, w}` is disjoint from `f`!
  let k := disjointApex f
  have hspec := apexData_spec k
  have hdisj := disjointApex_disj f
  rcases hfv : faceVerts f with ⟨x, y, z⟩
  rcases had : apexData k with ⟨⟨a, u, v, w⟩, ⟨f0, f1, f2⟩⟩
  rw [had] at hspec
  rw [hfv, had] at hdisj
  dsimp only at hspec hdisj
  obtain ⟨ha10, hu10, hv10, hw10, hau, hav, haw, huv, hvw, hwu, hf0v, hf1v, hf2v⟩ := hspec
  obtain ⟨hxa, hxu, hxv, hxw, hya, hyu, hyv, hyw, hza, hzu, hzv, hzw⟩ := hdisj
  have hf_adj := faceVerts_adj f
  rw [hfv] at hf_adj
  dsimp only at hf_adj
  obtain ⟨hxy, hyz, hzx⟩ := hf_adj
  have hW_f : ∀ p : Fin 11, p.1 < 10 → p ≠ x → p ≠ y → p ≠ z →
      W_tri D F x y z hxy hyz hzx p = faceWinding D F f := by
    intro p hp10 hpx hpy hpz
    have := W_tri_face_eq D F f hp10 (by rw [hfv]; exact hpx) (by rw [hfv]; exact hpy) (by rw [hfv]; exact hpz)
    simpa [hfv] using this
  -- Step 3: Apply `W_tri_K4_odd` to the apex `K₄` on `{a, u, v, w}`!
  have hK4_a := W_tri_K4_odd D F hau hav haw huv hvw hwu
  have hW_f0 : W_tri D F a u v hau huv hav.symm w = faceWinding D F f0 := by
    have := W_tri_face_eq D F f0 hw10 (by rw [hf0v]; exact (G11.ne_of_adj haw).symm)
      (by rw [hf0v]; exact G11.ne_of_adj hwu) (by rw [hf0v]; exact (G11.ne_of_adj hvw).symm)
    simpa [hf0v] using this
  have hW_f1 : W_tri D F a v w hav hvw haw.symm u = faceWinding D F f1 := by
    have := W_tri_face_eq D F f1 hu10 (by rw [hf1v]; exact (G11.ne_of_adj hau).symm)
      (by rw [hf1v]; exact G11.ne_of_adj huv) (by rw [hf1v]; exact (G11.ne_of_adj hwu).symm)
    simpa [hf1v] using this
  have hW_f2 : W_tri D F a w u haw hwu hau.symm v = faceWinding D F f2 := by
    have := W_tri_face_eq D F f2 hv10 (by rw [hf2v]; exact (G11.ne_of_adj hav).symm)
      (by rw [hf2v]; exact G11.ne_of_adj hvw) (by rw [hf2v]; exact (G11.ne_of_adj huv).symm)
    simpa [hf2v] using this
  rw [hW_f0, hW_f1, hW_f2] at hK4_a
  have hne_of_odd : ∀ n : ℤ, Odd n → n ≠ 0 := by rintro _ ⟨m, rfl⟩; omega
  -- Step 4: Either the base triangle `(u, v, w)` winds oddly around `a`, OR one of `f0, f1, f2` winds oddly!
  rcases Int.even_or_odd (W_tri D F u v w huv hvw hwu a) with ⟨m_base, hm_base⟩ | hbase_odd
  · -- One of `f0, f1, f2` has ODD winding number!
    have htri_odd : Odd (faceWinding D F f0) ∨ Odd (faceWinding D F f1) ∨ Odd (faceWinding D F f2) := by
      rcases Int.even_or_odd (faceWinding D F f0) with ⟨m0, hm0⟩ | h0
      · rcases Int.even_or_odd (faceWinding D F f1) with ⟨m1, hm1⟩ | h1
        · rcases Int.even_or_odd (faceWinding D F f2) with ⟨m2, hm2⟩ | h2
          · exfalso; rcases hK4_a with ⟨m, hm⟩; omega
          · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl h1)
      · exact Or.inl h0
    -- Helper to finish for any `g ∈ {f0, f1, f2}` with `Odd (faceWinding D F g)`
    have hfinish : ∀ g : Fin 16, Odd (faceWinding D F g) →
        (let (x2, y2, z2) := faceVerts g
         x ≠ x2 ∧ x ≠ y2 ∧ x ≠ z2 ∧ y ≠ x2 ∧ y ≠ y2 ∧ y ≠ z2 ∧ z ≠ x2 ∧ z ≠ y2 ∧ z ≠ z2) →
        HasTypeILink D := by
      intro g hg_odd hdg
      have hexc := exists_common_ext_vertex f g
      rcases hgv : faceVerts g with ⟨x2, y2, z2⟩
      rw [hfv, hgv] at hexc
      rw [hgv] at hdg
      dsimp only at hexc hdg
      obtain ⟨c, hc10, hcx1, hcy1, hcz1, hcx2, hcy2, hcz2⟩ := hexc
      obtain ⟨hd11, hd12, hd13, hd21, hd22, hd23, hd31, hd32, hd33⟩ := hdg
      have hg_adj := faceVerts_adj g
      rw [hgv] at hg_adj
      dsimp only at hg_adj
      obtain ⟨h2xy, h2yz, h2zx⟩ := hg_adj
      have hW_g : W_tri D F x2 y2 z2 h2xy h2yz h2zx c = faceWinding D F g := by
        have := W_tri_face_eq D F g hc10 (by rw [hgv]; exact hcx2) (by rw [hgv]; exact hcy2) (by rw [hgv]; exact hcz2)
        simpa [hgv] using this
      exact hasTypeILink_of_two_tris D F hxy hyz hzx h2xy h2yz h2zx (by omega)
        hcx1 hcy1 hcz1 hcx2 hcy2 hcz2 hd11 hd12 hd13 hd21 hd22 hd23 hd31 hd32 hd33
        (by rw [hW_f c hc10 hcx1 hcy1 hcz1]; exact hne_of_odd _ hf_odd)
        (by rw [hW_g]; exact hne_of_odd _ hg_odd)
    rcases htri_odd with h0 | h1 | h2
    · exact hfinish f0 h0 (by rw [hf0v]; exact ⟨hxa, hxu, hxv, hya, hyu, hyv, hza, hzu, hzv⟩)
    · exact hfinish f1 h1 (by rw [hf1v]; exact ⟨hxa, hxv, hxw, hya, hyv, hyw, hza, hzv, hzw⟩)
    · exact hfinish f2 h2 (by rw [hf2v]; exact ⟨hxa, hxw, hxu, hya, hyw, hyu, hza, hzw, hzu⟩)
  · -- Base triangle `(u, v, w)` winds oddly around `a`, AND `f` winds oddly around `a`!
    exact hasTypeILink_of_two_tris D F hxy hyz hzx huv hvw hwu (by omega)
      hxa.symm hya.symm hza.symm (G11.ne_of_adj hau) (G11.ne_of_adj hav) (G11.ne_of_adj haw)
      hxu hxv hxw hyu hyv hyw hzu hzv hzw
      (by rw [hW_f a ha10 hxa.symm hya.symm hza.symm]; exact hne_of_odd _ hf_odd)
      (hne_of_odd _ hbase_odd)

/-! ### Section 6: `G11` Has No Forbidden Minor & Well-Founded Descent to `OMA.disproof` -/

private def HasMinorIn {V : Type*} (H : SimpleGraph V) (S : Finset (Fin 11)) : Prop :=
  ∃ B : V → Set (Fin 11),
    (∀ i, ∀ x ∈ B i, x ∈ S) ∧
    (∀ i, (G11.induce (B i)).Connected) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    ∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G11.Adj x y

private def SmallSet (S : Finset (Fin 11)) : Prop :=
  (S.filter (fun v => v.1 < 6)).card ≤ 3 ∧
  ∀ a ∈ S, 6 ≤ a.1 → (S.filter (fun v => G11.Adj a v)).card ≤ 2

private lemma apex_nbrs_lt_six : ∀ a v : Fin 11, 6 ≤ a.1 → gAdj a v = true → v.1 < 6 := by decide
private lemma apex_deg_three : ∀ a : Fin 11, 6 ≤ a.1 → a.1 < 10 →
    (Finset.univ.filter (fun v : Fin 11 => G11.Adj a v)).card = 3 := by decide
private lemma apex_nbrs_intersect : ∀ a₁ a₂ : Fin 11, 6 ≤ a₁.1 → a₁.1 < 10 →
    6 ≤ a₂.1 → a₂.1 < 10 → ∃ w : Fin 11, G11.Adj a₁ w ∧ G11.Adj a₂ w := by decide
private lemma no_two_apices_two_common_nbrs : ∀ a₁ a₂ x₀ x₁ : Fin 11,
    6 ≤ a₁.1 → 6 ≤ a₂.1 → a₁ ≠ a₂ → x₀ ≠ x₁ →
    ¬ (G11.Adj a₁ x₀ ∧ G11.Adj a₁ x₁ ∧ G11.Adj a₂ x₀ ∧ G11.Adj a₂ x₁) := by decide
private lemma no_three_apices_one_nbr : ∀ x a₀ a₁ a₂ : Fin 11,
    a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ → 6 ≤ a₀.1 → 6 ≤ a₁.1 → 6 ≤ a₂.1 →
    ¬ (G11.Adj a₀ x ∧ G11.Adj a₁ x ∧ G11.Adj a₂ x) := by decide
private lemma octa_card_six : (Finset.univ.filter (fun v : Fin 11 => v.1 < 6)).card = 6 := by decide

private lemma exists_small_side {S₁ S₂ : Finset (Fin 11)} (hdisj : Disjoint S₁ S₂)
    (h1 : ∀ x ∈ S₁, x.1 < 10) (h2 : ∀ x ∈ S₂, x.1 < 10) :
    SmallSet S₁ ∨ SmallSet S₂ := by
  let O := Finset.univ.filter (fun v : Fin 11 => v.1 < 6)
  have hO1 : S₁.filter (fun v => v.1 < 6) = S₁ ∩ O := by ext v; simp [O]
  have hO2 : S₂.filter (fun v => v.1 < 6) = S₂ ∩ O := by ext v; simp [O]
  have hsum_le : (S₁.filter (fun v => v.1 < 6)).card + (S₂.filter (fun v => v.1 < 6)).card ≤ 6 := by
    rw [hO1, hO2, ← Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
    have hsub : (S₁ ∩ O) ∪ (S₂ ∩ O) ⊆ O := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    exact (Finset.card_le_card hsub).trans octa_card_six.le
  have hnbr_sub : ∀ (S : Finset (Fin 11)) (a : Fin 11), 6 ≤ a.1 →
      S.filter (fun v => G11.Adj a v) ⊆ S.filter (fun v => v.1 < 6) := by
    intro S a ha v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, apex_nbrs_lt_six a v ha hv.2⟩
  by_cases hc1 : (S₁.filter (fun v => v.1 < 6)).card ≤ 2
  · left
    refine ⟨by omega, fun a _ ha => (Finset.card_le_card (hnbr_sub S₁ a ha)).trans hc1⟩
  · by_cases hc2 : (S₂.filter (fun v => v.1 < 6)).card ≤ 2
    · right
      refine ⟨by omega, fun a _ ha => (Finset.card_le_card (hnbr_sub S₂ a ha)).trans hc2⟩
    · -- Both have `card = 3` in `O`!
      have heq1 : (S₁.filter (fun v => v.1 < 6)).card = 3 := by omega
      have heq2 : (S₂.filter (fun v => v.1 < 6)).card = 3 := by omega
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hbad1, hbad2⟩
      unfold SmallSet at hbad1 hbad2
      push Not at hbad1 hbad2
      obtain ⟨a₁, ha1S, ha1ge, ha1card⟩ := hbad1 heq1.le
      obtain ⟨a₂, ha2S, ha2ge, ha2card⟩ := hbad2 heq2.le
      have hfull : ∀ (S : Finset (Fin 11)) (a : Fin 11), a ∈ S → 6 ≤ a.1 → a.1 < 10 →
          2 < (S.filter (fun v => G11.Adj a v)).card → ∀ w : Fin 11, G11.Adj a w → w ∈ S := by
        intro S a _ hge hlt hgt w haw
        have hsub : S.filter (fun v => G11.Adj a v) ⊆ Finset.univ.filter (fun v => G11.Adj a v) := by
          intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.2
        have heq_f : S.filter (fun v => G11.Adj a v) = Finset.univ.filter (fun v => G11.Adj a v) :=
          Finset.eq_of_subset_of_card_le hsub (by rw [apex_deg_three a hge hlt]; omega)
        have hmem : w ∈ S.filter (fun v => G11.Adj a v) := by
          rw [heq_f]; simp [haw]
        exact (Finset.mem_filter.mp hmem).1
      obtain ⟨w, hw1, hw2⟩ := apex_nbrs_intersect a₁ a₂ ha1ge (h1 a₁ ha1S) ha2ge (h2 a₂ ha2S)
      exact Finset.disjoint_left.mp hdisj
        (hfull S₁ a₁ ha1S ha1ge (h1 a₁ ha1S) ha1card w hw1)
        (hfull S₂ a₂ ha2S ha2ge (h2 a₂ ha2S) ha2card w hw2)

/-- If a connected branch set `B` in `G11` contains only vertices `≥ 6`, it MUST be a singleton `{a}`! -/
private lemma branch_eq_singleton_of_ge_six {B : Set (Fin 11)}
    (hconn : (G11.induce B).Connected) (hge : ∀ x ∈ B, 6 ≤ x.1) :
    ∃ a : Fin 11, 6 ≤ a.1 ∧ B = {a} := by
  obtain ⟨⟨a, haB⟩⟩ := hconn.nonempty
  refine ⟨a, hge a haB, ?_⟩
  ext x
  constructor
  · intro hxB
    by_contra hxa
    obtain ⟨w⟩ := hconn.preconnected ⟨a, haB⟩ ⟨x, hxB⟩
    cases w with
    | nil => exact hxa rfl
    | @cons _ b _ hadj _ =>
      have hlt := apex_nbrs_lt_six a b.1 (hge a haB) hadj
      have hge_b := hge b.1 b.2
      omega
  · rintro rfl; exact haB

private lemma not_hasMinorIn_K4_of_small {S : Finset (Fin 11)} (hS : SmallSet S) :
    ¬ HasMinorIn K4 S := by
  rintro ⟨B, hBsub, hBconn, hBdisj, hBadj⟩
  -- At least one branch set `B i` must be disjoint from `{v | v.1 < 6}` (pigeonhole: `4 > 3`)
  have hex_ap : ∃ i : Fin 4, ∀ x ∈ B i, 6 ≤ x.1 := by
    by_contra hall
    push Not at hall
    choose f hfB hflt using hall
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact Set.disjoint_left.mp (hBdisj hne) (hfB i) (hij ▸ hfB j)
    have himg : Finset.univ.image f ⊆ S.filter (fun v => v.1 < 6) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨hBsub i (f i) (hfB i), hflt i⟩
    have h4 : 4 ≤ (S.filter (fun v => v.1 < 6)).card := by
      calc 4 = (Finset.univ : Finset (Fin 4)).card := by decide
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ (S.filter (fun v => v.1 < 6)).card := Finset.card_le_card himg
    linarith [hS.1]
  obtain ⟨i, hi_ge⟩ := hex_ap
  obtain ⟨a, ha_ge, hBi_eq⟩ := branch_eq_singleton_of_ge_six (hBconn i) hi_ge
  have haS : a ∈ S := hBsub i a (by rw [hBi_eq]; rfl)
  -- Each of the 3 vertices `j ≠ i` gives a distinct neighbor of `a` in `S`
  have hnbr : ∀ j : Fin 4, j ≠ i → ∃ y ∈ B j, G11.Adj a y := by
    intro j hji
    obtain ⟨x, hx, y, hy, hxy⟩ := hBadj i j hji.symm
    rw [hBi_eq] at hx
    exact ⟨y, hy, hx ▸ hxy⟩
  let others : Finset (Fin 4) := Finset.univ.erase i
  have hothers_card : others.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; decide
  let g : Fin 4 → Fin 11 := fun j => if h : j ≠ i then (hnbr j h).choose else a
  have hginj : Set.InjOn g others := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
    have h2 : j₂ ≠ i := (Finset.mem_erase.mp hj₂).1
    dsimp only [g] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    by_contra hne
    exact Set.disjoint_left.mp (hBdisj hne) (hnbr j₁ h1).choose_spec.1
      (heq ▸ (hnbr j₂ h2).choose_spec.1)
  have hgsub : others.image g ⊆ S.filter (fun v => G11.Adj a v) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    dsimp only [g]; rw [dif_pos hji]
    exact Finset.mem_filter.mpr ⟨hBsub j _ (hnbr j hji).choose_spec.1, (hnbr j hji).choose_spec.2⟩
  have h3 : 3 ≤ (S.filter (fun v => G11.Adj a v)).card := by
    calc 3 = others.card := hothers_card.symm
      _ = (others.image g).card := (Finset.card_image_of_injOn hginj).symm
      _ ≤ (S.filter (fun v => G11.Adj a v)).card := Finset.card_le_card hgsub
  linarith [hS.2 a haS ha_ge]

private lemma not_hasMinorIn_K32_of_small {S : Finset (Fin 11)} (hS : SmallSet S) :
    ¬ HasMinorIn K32 S := by
  classical
  rintro ⟨B, hBsub, hBconn, hBdisj, hBadj⟩
  -- For any `v : Fin 3 ⊕ Fin 2`, let `Opart v` be the octahedron vertices in `B v`
  let Opart (v : Fin 3 ⊕ Fin 2) : Finset (Fin 11) :=
    S.filter (fun x => x ∈ B v ∧ x.1 < 6)
  have hOpart_sub : ∀ v, Opart v ⊆ S.filter (fun x => x.1 < 6) := fun v x hx => by
    simp only [Opart, Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
  have hOpart_disj : Pairwise (fun u v => Disjoint (Opart u) (Opart v)) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact Set.disjoint_left.mp (hBdisj huv) (Finset.mem_filter.mp hxu).2.1 (Finset.mem_filter.mp hxv).2.1
  have hsum_O : ∑ v : Fin 3 ⊕ Fin 2, (Opart v).card ≤ 3 := by
    have hbi : (Finset.univ.biUnion Opart).card = ∑ v : Fin 3 ⊕ Fin 2, (Opart v).card :=
      Finset.card_biUnion (fun u _ v _ huv => hOpart_disj huv)
    rw [← hbi]
    have hsub : Finset.univ.biUnion Opart ⊆ S.filter (fun x => x.1 < 6) :=
      Finset.biUnion_subset.mpr fun v _ => hOpart_sub v
    exact (Finset.card_le_card hsub).trans hS.1
  -- Neither right vertex `Sum.inr j` can have `Opart = ∅` (else singleton apex with 3 neighbors!)
  have hR_pos : ∀ j : Fin 2, 1 ≤ (Opart (Sum.inr j)).card := by
    intro j
    by_contra h0
    have hemp : Opart (Sum.inr j) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hge : ∀ x ∈ B (Sum.inr j), 6 ≤ x.1 := by
      intro x hx
      by_contra hlt
      have hmem : x ∈ Opart (Sum.inr j) := Finset.mem_filter.mpr ⟨hBsub _ x hx, hx, by omega⟩
      rw [hemp] at hmem; exact Finset.notMem_empty x hmem
    obtain ⟨a, ha_ge, hBeq⟩ := branch_eq_singleton_of_ge_six (hBconn (Sum.inr j)) hge
    have haS : a ∈ S := hBsub _ a (by rw [hBeq]; rfl)
    have hnbr : ∀ i : Fin 3, ∃ y ∈ B (Sum.inl i), G11.Adj a y := by
      intro i
      obtain ⟨x, hx, y, hy, hxy⟩ := hBadj (Sum.inr j) (Sum.inl i) (Or.inr ⟨rfl, rfl⟩)
      rw [hBeq] at hx; exact ⟨y, hy, hx ▸ hxy⟩
    let g : Fin 3 → Fin 11 := fun i => (hnbr i).choose
    have hginj : Function.Injective g := by
      intro i₁ i₂ heq
      dsimp only [g] at heq
      by_contra hne
      exact Set.disjoint_left.mp (hBdisj (fun h => hne (Sum.inl.inj h)))
        (hnbr i₁).choose_spec.1 (heq ▸ (hnbr i₂).choose_spec.1)
    have hgsub : Finset.univ.image g ⊆ S.filter (fun v => G11.Adj a v) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨hBsub _ _ (hnbr i).choose_spec.1, (hnbr i).choose_spec.2⟩
    have h3 : 3 ≤ (S.filter (fun v => G11.Adj a v)).card := by
      calc 3 = (Finset.univ : Finset (Fin 3)).card := by decide
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hginj).symm
        _ ≤ (S.filter (fun v => G11.Adj a v)).card := Finset.card_le_card hgsub
    linarith [hS.2 a haS ha_ge]
  -- Expand the sum over `Fin 3 ⊕ Fin 2`
  have hsum_exp : (Opart (Sum.inl 0)).card + (Opart (Sum.inl 1)).card + (Opart (Sum.inl 2)).card +
      (Opart (Sum.inr 0)).card + (Opart (Sum.inr 1)).card ≤ 3 := by
    have : (∑ v : Fin 3 ⊕ Fin 2, (Opart v).card) =
        (Opart (Sum.inl 0)).card + (Opart (Sum.inl 1)).card + (Opart (Sum.inl 2)).card +
        (Opart (Sum.inr 0)).card + (Opart (Sum.inr 1)).card := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]; ring
    linarith
  have hR0 := hR_pos 0
  have hR1 := hR_pos 1
  -- Helper: if `Opart (Sum.inl i) = ∅`, then `B (Sum.inl i) = {a}` (`6 ≤ a.1`) and `a` has a neighbor in `Opart (Sum.inr j)`!
  have hL_apex : ∀ i : Fin 3, (Opart (Sum.inl i)).card = 0 →
      ∃ a : Fin 11, 6 ≤ a.1 ∧ B (Sum.inl i) = {a} ∧
        ∀ j : Fin 2, ∃ x ∈ Opart (Sum.inr j), G11.Adj a x := by
    intro i hi0
    have hemp : Opart (Sum.inl i) = ∅ := Finset.card_eq_zero.mp hi0
    have hge : ∀ x ∈ B (Sum.inl i), 6 ≤ x.1 := by
      intro x hx
      by_contra hlt
      have hmem : x ∈ Opart (Sum.inl i) := Finset.mem_filter.mpr ⟨hBsub _ x hx, hx, by omega⟩
      rw [hemp] at hmem; exact Finset.notMem_empty x hmem
    obtain ⟨a, ha_ge, hBeq⟩ := branch_eq_singleton_of_ge_six (hBconn (Sum.inl i)) hge
    refine ⟨a, ha_ge, hBeq, fun j => ?_⟩
    obtain ⟨u, hu, x, hx, hux⟩ := hBadj (Sum.inl i) (Sum.inr j) (Or.inl ⟨rfl, rfl⟩)
    rw [hBeq] at hu
    have hax : G11.Adj a x := hu ▸ hux
    exact ⟨x, Finset.mem_filter.mpr ⟨hBsub _ x hx, hx, apex_nbrs_lt_six a x ha_ge hax⟩, hax⟩
  -- Split into Subcase A (`R0 = 1, R1 = 1`) vs Subcase B (`R0 + R1 = 3`)!
  by_cases hR11 : (Opart (Sum.inr 0)).card = 1 ∧ (Opart (Sum.inr 1)).card = 1
  · -- At least 2 of `L0, L1, L2` have card 0!
    have hex2 : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ (Opart (Sum.inl i₁)).card = 0 ∧ (Opart (Sum.inl i₂)).card = 0 := by
      by_cases h0 : (Opart (Sum.inl 0)).card = 0
      · by_cases h1 : (Opart (Sum.inl 1)).card = 0
        · exact ⟨0, 1, by decide, h0, h1⟩
        · exact ⟨0, 2, by decide, h0, by omega⟩
      · exact ⟨1, 2, by decide, by omega, by omega⟩
    obtain ⟨i₁, i₂, hi12, hc1, hc2⟩ := hex2
    obtain ⟨a₁, ha1_ge, hB1, hn1⟩ := hL_apex i₁ hc1
    obtain ⟨a₂, ha2_ge, hB2, hn2⟩ := hL_apex i₂ hc2
    have ha12 : a₁ ≠ a₂ := fun heq =>
      Set.disjoint_left.mp (hBdisj (fun h => hi12 (Sum.inl.inj h)))
        (by rw [hB1]; rfl) (by rw [hB2, heq]; rfl)
    obtain ⟨x₀, hx0_eq⟩ := Finset.card_eq_one.mp hR11.1
    obtain ⟨x₁, hx1_eq⟩ := Finset.card_eq_one.mp hR11.2
    have hx01 : x₀ ≠ x₁ := fun heq =>
      Finset.disjoint_left.mp (hOpart_disj (show (Sum.inr 0 : Fin 3 ⊕ Fin 2) ≠ Sum.inr 1 by decide))
        (show x₀ ∈ Opart (Sum.inr 0) by rw [hx0_eq]; simp)
        (show x₀ ∈ Opart (Sum.inr 1) by rw [hx1_eq, heq]; simp)
    obtain ⟨u0, hu0, ha1x0⟩ := hn1 0
    obtain ⟨u1, hu1, ha1x1⟩ := hn1 1
    obtain ⟨v0, hv0, ha2x0⟩ := hn2 0
    obtain ⟨v1, hv1, ha2x1⟩ := hn2 1
    rw [hx0_eq, Finset.mem_singleton] at hu0 hv0
    rw [hx1_eq, Finset.mem_singleton] at hu1 hv1
    exact no_two_apices_two_common_nbrs a₁ a₂ x₀ x₁ ha1_ge ha2_ge ha12 hx01
      ⟨hu0 ▸ ha1x0, hu1 ▸ ha1x1, hv0 ▸ ha2x0, hv1 ▸ ha2x1⟩
  · -- `R0 + R1 = 3`, so ALL THREE `L0, L1, L2` have card 0, and one of `R0, R1` has card 1!
    have hL0 : (Opart (Sum.inl 0)).card = 0 := by omega
    have hL1 : (Opart (Sum.inl 1)).card = 0 := by omega
    have hL2 : (Opart (Sum.inl 2)).card = 0 := by omega
    obtain ⟨a₀, ha0_ge, hB0, hn0⟩ := hL_apex 0 hL0
    obtain ⟨a₁, ha1_ge, hB1, hn1⟩ := hL_apex 1 hL1
    obtain ⟨a₂, ha2_ge, hB2, hn2⟩ := hL_apex 2 hL2
    have ha01 : a₀ ≠ a₁ := fun heq =>
      Set.disjoint_left.mp (hBdisj (show (Sum.inl 0 : Fin 3 ⊕ Fin 2) ≠ Sum.inl 1 by decide))
        (by rw [hB0]; rfl) (by rw [hB1, heq]; rfl)
    have ha02 : a₀ ≠ a₂ := fun heq =>
      Set.disjoint_left.mp (hBdisj (show (Sum.inl 0 : Fin 3 ⊕ Fin 2) ≠ Sum.inl 2 by decide))
        (by rw [hB0]; rfl) (by rw [hB2, heq]; rfl)
    have ha12 : a₁ ≠ a₂ := fun heq =>
      Set.disjoint_left.mp (hBdisj (show (Sum.inl 1 : Fin 3 ⊕ Fin 2) ≠ Sum.inl 2 by decide))
        (by rw [hB1]; rfl) (by rw [hB2, heq]; rfl)
    have hex_j : ∃ j : Fin 2, (Opart (Sum.inr j)).card = 1 := by
      by_cases h0 : (Opart (Sum.inr 0)).card = 1
      · exact ⟨0, h0⟩
      · exact ⟨1, by omega⟩
    obtain ⟨j, hj1⟩ := hex_j
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hj1
    obtain ⟨u0, hu0, ha0x⟩ := hn0 j
    obtain ⟨u1, hu1, ha1x⟩ := hn1 j
    obtain ⟨u2, hu2, ha2x⟩ := hn2 j
    rw [hx_eq, Finset.mem_singleton] at hu0 hu1 hu2
    exact no_three_apices_one_nbr x a₀ a₁ a₂ ha01 ha02 ha12 ha0_ge ha1_ge ha2_ge
      ⟨hu0 ▸ ha0x, hu1 ▸ ha1x, hu2 ▸ ha2x⟩

/-- A minor of `H₁.sum H₂` in `G11` (when `H₁, H₂` have no isolated vertices) splits into
disjoint subsets `S₁, S₂ ⊆ {0..9}` supporting `H₁` and `H₂` minors respectively. -/
private lemma minor_sum_split {m : ℕ} {H : SimpleGraph (Fin m)} {V₁ V₂ : Type*}
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (hmin : IsMinor H G11) (e : H ≃g H₁.sum H₂)
    (hdeg1 : ∀ i : V₁, ∃ j : V₁, H₁.Adj i j)
    (hdeg2 : ∀ i : V₂, ∃ j : V₂, H₂.Adj i j) :
    ∃ S₁ S₂ : Finset (Fin 11), Disjoint S₁ S₂ ∧
      (∀ x ∈ S₁, x.1 < 10) ∧ (∀ x ∈ S₂, x.1 < 10) ∧
      HasMinorIn H₁ S₁ ∧ HasMinorIn H₂ S₂ := by
  classical
  rcases hmin with ⟨branch, hconn, hdisj, hadj⟩
  let B : V₁ ⊕ V₂ → Set (Fin 11) := fun v => branch (e.symm v)
  have hBconn : ∀ v, (G11.induce (B v)).Connected := fun v => hconn (e.symm v)
  have hBdisj : Pairwise (fun u v => Disjoint (B u) (B v)) := fun u v huv =>
    hdisj (fun heq => huv (e.symm.injective heq))
  have hBadj : ∀ u v, (H₁.sum H₂).Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G11.Adj x y := by
    intro u v huv
    exact hadj (e.symm u) (e.symm v) (by simpa using e.symm.map_rel_iff.mpr huv)
  have hno10 : ∀ v : V₁ ⊕ V₂, ∀ x ∈ B v, x.1 < 10 := by
    intro v x hx
    by_contra hge
    have hx10 : x = 10 := Fin.ext (by omega)
    subst hx10
    have hdeg_v : ∃ w : V₁ ⊕ V₂, (H₁.sum H₂).Adj v w := by
      cases v with
      | inl i => obtain ⟨j, hij⟩ := hdeg1 i; exact ⟨Sum.inl j, by simpa using hij⟩
      | inr i => obtain ⟨j, hij⟩ := hdeg2 i; exact ⟨Sum.inr j, by simpa using hij⟩
    obtain ⟨w, hvw⟩ := hdeg_v
    obtain ⟨a, haB, b, _, hab⟩ := hBadj v w hvw
    have ha10 : a = 10 := by
      obtain ⟨p⟩ := (hBconn v).preconnected ⟨10, hx⟩ ⟨a, haB⟩
      cases p with
      | nil => rfl
      | @cons _ c _ h10c _ => exact absurd (gAdj_ne_ten 10 c.1 h10c).1 (not_not.mpr rfl)
    exact (gAdj_ne_ten 10 b (ha10 ▸ hab)).1 rfl
  let S₁ : Finset (Fin 11) := Finset.univ.filter (fun x => ∃ i : V₁, x ∈ B (Sum.inl i))
  let S₂ : Finset (Fin 11) := Finset.univ.filter (fun x => ∃ j : V₂, x ∈ B (Sum.inr j))
  refine ⟨S₁, S₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx1).2
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx2).2
    exact Set.disjoint_left.mp (hBdisj (by simp)) hi hj
  · intro x hx
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    exact hno10 (Sum.inl i) x hi
  · intro x hx
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx).2
    exact hno10 (Sum.inr j) x hj
  · refine ⟨fun i => B (Sum.inl i),
      fun i x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, i, hx⟩,
      fun i => hBconn (Sum.inl i),
      fun i j hij => hBdisj (fun h => hij (Sum.inl.inj h)),
      fun i j hij => hBadj (Sum.inl i) (Sum.inl j) (by simpa using hij)⟩
  · refine ⟨fun j => B (Sum.inr j),
      fun j x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, j, hx⟩,
      fun j => hBconn (Sum.inr j),
      fun i j hij => hBdisj (fun h => hij (Sum.inr.inj h)),
      fun i j hij => hBadj (Sum.inr i) (Sum.inr j) (by simpa using hij)⟩

private lemma K4_no_isolated : ∀ i : Fin 4, ∃ j : Fin 4, K4.Adj i j := by
  intro i; match i with
  | 0 => exact ⟨1, by decide⟩
  | 1 => exact ⟨0, by decide⟩
  | 2 => exact ⟨0, by decide⟩
  | 3 => exact ⟨0, by decide⟩

private lemma K32_no_isolated : ∀ i : Fin 3 ⊕ Fin 2, ∃ j : Fin 3 ⊕ Fin 2, K32.Adj i j := by
  intro i; cases i with
  | inl a => exact ⟨Sum.inr 0, Or.inl ⟨rfl, rfl⟩⟩
  | inr b => exact ⟨Sum.inl 0, Or.inr ⟨rfl, rfl⟩⟩

private lemma no_forbidden_minor_G11 {m : ℕ} {H : SimpleGraph (Fin m)} (hmin : IsMinor H G11) :
    ¬ (Nonempty (H ≃g K4.sum K4) ∨ Nonempty (H ≃g K32.sum K32) ∨ Nonempty (H ≃g K4.sum K32)) := by
  rintro (h | h | h)
  · obtain ⟨e⟩ := h
    obtain ⟨S₁, S₂, hdisj, h1, h2, hm1, hm2⟩ := minor_sum_split hmin e K4_no_isolated K4_no_isolated
    rcases exists_small_side hdisj h1 h2 with hs1 | hs2
    · exact not_hasMinorIn_K4_of_small hs1 hm1
    · exact not_hasMinorIn_K4_of_small hs2 hm2
  · obtain ⟨e⟩ := h
    obtain ⟨S₁, S₂, hdisj, h1, h2, hm1, hm2⟩ := minor_sum_split hmin e K32_no_isolated K32_no_isolated
    rcases exists_small_side hdisj h1 h2 with hs1 | hs2
    · exact not_hasMinorIn_K32_of_small hs1 hm1
    · exact not_hasMinorIn_K32_of_small hs2 hm2
  · obtain ⟨e⟩ := h
    obtain ⟨S₁, S₂, hdisj, h1, h2, hm1, hm2⟩ := minor_sum_split hmin e K4_no_isolated K32_no_isolated
    rcases exists_small_side hdisj h1 h2 with hs1 | hs2
    · exact not_hasMinorIn_K4_of_small hs1 hm1
    · exact not_hasMinorIn_K32_of_small hs2 hm2

/-! #### Minor order reflexivity, transitivity, strict descent, and existence of minor-minimal minor -/

private lemma IsMinor_refl {n : ℕ} (G : SimpleGraph (Fin n)) : IsMinor G G := by
  refine ⟨fun i => {i}, fun i => ?_, fun i j hij => Set.disjoint_singleton.mpr hij,
    fun i j hij => ⟨i, rfl, j, rfl, hij⟩⟩
  refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_, nonempty := ⟨⟨i, rfl⟩⟩ }
  have heq : (⟨u, hu⟩ : ({i} : Set (Fin n))) = ⟨v, hv⟩ := Subtype.ext (hu.trans hv.symm)
  rw [heq]

private lemma IsMinor_trans {k m n : ℕ} {F : SimpleGraph (Fin k)} {H : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin n)} (h1 : IsMinor F H) (h2 : IsMinor H G) : IsMinor F G := by
  rcases h1 with ⟨b1, hc1, hd1, ha1⟩
  rcases h2 with ⟨b2, hc2, hd2, ha2⟩
  refine ⟨fun i => ⋃ j ∈ b1 i, b2 j, fun i => ?_, ?_, ?_⟩
  · -- Connectedness of `⋃ j ∈ b1 i, b2 j`
    obtain ⟨⟨j₀, hj₀⟩⟩ := (hc1 i).nonempty
    obtain ⟨⟨x₀, hx₀⟩⟩ := (hc2 j₀).nonempty
    have hlift_sub : ∀ {j : Fin m} (hj : j ∈ b1 i) {u v : Fin n} (hu : u ∈ b2 j) (hv : v ∈ b2 j),
        (G.induce (⋃ j' ∈ b1 i, b2 j')).Reachable
          ⟨u, Set.mem_biUnion hj hu⟩ ⟨v, Set.mem_biUnion hj hv⟩ := by
      intro j hj u v hu hv
      obtain ⟨p⟩ := (hc2 j).preconnected ⟨u, hu⟩ ⟨v, hv⟩
      let φ : G.induce (b2 j) →g G.induce (⋃ j' ∈ b1 i, b2 j') :=
        ⟨fun x => ⟨x.1, Set.mem_biUnion hj x.2⟩, fun h => h⟩
      exact ⟨p.map φ⟩
    refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_, nonempty := ⟨⟨x₀, Set.mem_biUnion hj₀ hx₀⟩⟩ }
    rcases Set.mem_iUnion₂.mp hx with ⟨j₁, hj₁, hxj₁⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨j₂, hj₂, hyj₂⟩
    obtain ⟨w⟩ := (hc1 i).preconnected ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have hwalk : ∀ {a b : b1 i} (p : (H.induce (b1 i)).Walk a b)
        {u v : Fin n} (hu : u ∈ b2 a.1) (hv : v ∈ b2 b.1),
        (G.induce (⋃ j' ∈ b1 i, b2 j')).Reachable
          ⟨u, Set.mem_biUnion a.2 hu⟩ ⟨v, Set.mem_biUnion b.2 hv⟩ := by
      intro a b p
      induction p with
      | @nil a => intro u v hu hv; exact hlift_sub a.2 hu hv
      | @cons a c b hac q ih =>
        intro u v hu hv
        obtain ⟨u', hu', c', hc', hadj'⟩ := ha2 a.1 c.1 hac
        have hr1 := hlift_sub a.2 hu hu'
        have hr2 : (G.induce (⋃ j' ∈ b1 i, b2 j')).Reachable
            ⟨u', Set.mem_biUnion a.2 hu'⟩ ⟨c', Set.mem_biUnion c.2 hc'⟩ :=
          SimpleGraph.Adj.reachable hadj'
        exact (hr1.trans hr2).trans (ih hc' hv)
    exact hwalk w hxj₁ hyj₂
  · -- Pairwise disjointness
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases Set.mem_iUnion₂.mp hx1 with ⟨j₁, hj₁, hxj₁⟩
    rcases Set.mem_iUnion₂.mp hx2 with ⟨j₂, hj₂, hxj₂⟩
    have hj : j₁ = j₂ := by
      by_contra hjne
      exact Set.disjoint_left.mp (hd2 hjne) hxj₁ hxj₂
    exact Set.disjoint_left.mp (hd1 hne) hj₁ (hj ▸ hj₂)
  · -- Adjacency preservation
    intro i₁ i₂ hij
    obtain ⟨j₁, hj₁, j₂, hj₂, hjj⟩ := ha1 i₁ i₂ hij
    obtain ⟨x, hx, y, hy, hxy⟩ := ha2 j₁ j₂ hjj
    exact ⟨x, Set.mem_biUnion hj₁ hx, y, Set.mem_biUnion hj₂ hy, hxy⟩

private lemma IsMinor_iso_or_lt {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hmin : IsMinor H G) (hnot : ¬ Nonempty (H ≃g G)) :
    m < n ∨ (m = n ∧ H.edgeFinset.card < G.edgeFinset.card) := by
  rcases hmin with ⟨branch, hconn, hdisj, hadj⟩
  let f : Fin m → Fin n := fun i => ((hconn i).nonempty.some).1
  have hfB : ∀ i, f i ∈ branch i := fun i => ((hconn i).nonempty.some).2
  have hfinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hfB i) (heq ▸ hfB j)
  have hle : m ≤ n := by
    simpa using Fintype.card_le_of_injective f hfinj
  by_cases hlt : m < n
  · exact Or.inl hlt
  · have hmn : m = n := by omega
    subst hmn
    right
    refine ⟨rfl, ?_⟩
    have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
    let e : Fin m ≃ Fin m := Equiv.ofBijective f hfbij
    have hsingle : ∀ i : Fin m, ∀ x ∈ branch i, x = e i := by
      intro i x hx
      obtain ⟨j, hj⟩ := hfbij.2 x
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hx (hj ▸ hfB j)
      rw [← hj, ← hij]; rfl
    have hmap_adj : ∀ i j : Fin m, H.Adj i j → G.Adj (e i) (e j) := by
      intro i j hij
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
      rwa [hsingle i x hx, hsingle j y hy] at hxy
    let symEquiv : Sym2 (Fin m) ≃ Sym2 (Fin m) :=
      ⟨Sym2.map e, Sym2.map e.symm,
        fun s => by simp [Sym2.map_map], fun s => by simp [Sym2.map_map]⟩
    have himg_sub : H.edgeFinset.map symEquiv.toEmbedding ⊆ G.edgeFinset := by
      intro s hs
      rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
      induction t using Sym2.ind with
      | _ i j =>
        rw [SimpleGraph.mem_edgeFinset] at ht ⊢
        exact hmap_adj i j ht
    have hcard_le : H.edgeFinset.card ≤ G.edgeFinset.card := by
      simpa using Finset.card_le_card himg_sub
    by_contra hnotlt
    have hcard_eq : (H.edgeFinset.map symEquiv.toEmbedding).card = G.edgeFinset.card := by
      rw [Finset.card_map]; omega
    have hset_eq : H.edgeFinset.map symEquiv.toEmbedding = G.edgeFinset :=
      Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
    apply hnot
    refine ⟨⟨e, ?_⟩⟩
    intro i j
    constructor
    · intro hG
      have hmem : symEquiv s(i, j) ∈ H.edgeFinset.map symEquiv.toEmbedding := by
        rw [hset_eq, SimpleGraph.mem_edgeFinset]; exact hG
      rcases Finset.mem_map.mp hmem with ⟨t, ht, hteq⟩
      have htij : t = s(i, j) := symEquiv.injective hteq
      rw [htij, SimpleGraph.mem_edgeFinset] at ht
      exact ht
    · exact hmap_adj i j

private lemma exists_minor_minimal_of_linked {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : IntrinsicallyTypeILinked G) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsMinor H G ∧ IsMinorMinimalTypeI H := by
  classical
  -- Outer strong induction on `n`, inner strong induction on `edgeFinset.card`
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    suffices hinner : ∀ (k : ℕ) (G : SimpleGraph (Fin n)),
        G.edgeFinset.card = k → IntrinsicallyTypeILinked G →
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsMinor H G ∧ IsMinorMinimalTypeI H by
      exact hinner G.edgeFinset.card G rfl hG
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih_k =>
      intro G hk hG
      by_cases hmin : IsMinorMinimalTypeI G
      · exact ⟨n, G, IsMinor_refl G, hmin⟩
      · unfold IsMinorMinimalTypeI at hmin
        push Not at hmin
        obtain ⟨m, H, hHG, hH_linked, hnot_iso⟩ := hmin hG
        rcases IsMinor_iso_or_lt hHG (not_nonempty_iff.mpr hnot_iso) with hlt_n | ⟨rfl, hlt_e⟩
        · obtain ⟨m', H', hH'H, hH'min⟩ := ih_n m hlt_n H hH_linked
          exact ⟨m', H', IsMinor_trans hH'H hHG, hH'min⟩
        · obtain ⟨m', H', hH'H, hH'min⟩ := ih_k H.edgeFinset.card (hk ▸ hlt_e) H rfl hH_linked
          exact ⟨m', H', IsMinor_trans hH'H hHG, hH'min⟩

private lemma main_disproof :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      IsMinorMinimalTypeI G ↔
        Nonempty (G ≃g K4.sum K4) ∨
        Nonempty (G ≃g K32.sum K32) ∨
        Nonempty (G ≃g K4.sum K32)) := by
  intro hmain
  obtain ⟨m, H, hHG, hHmin⟩ := exists_minor_minimal_of_linked G11 intrinsicallyTypeILinked_G11
  exact no_forbidden_minor_G11 hHG ((hmain m H).mp hHmin)

end

end Sol_arxiv_2107_08953

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2107_08953.main) :=
  Sol_arxiv_2107_08953.main_disproof
