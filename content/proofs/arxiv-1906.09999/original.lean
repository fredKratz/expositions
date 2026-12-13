import OMAStatements.S_arxiv_1906_09999

open scoped BigOperators RealInnerProductSpace
open Set OMA.S_arxiv_1906_09999

namespace OMA.P_arxiv_1906_09999

def T : Mesh ℝ 1 4 3 where
  point := ![0, 10, 20, 21]
  vertex := fun t j => ⟨t.1 + j.1, by omega⟩

lemma vertices_0 : T.vertices 0 = {0, 1} := by
  ext i
  fin_cases i <;> decide

lemma vertices_1 : T.vertices 1 = {1, 2} := by
  ext i
  fin_cases i <;> decide

lemma vertices_2 : T.vertices 2 = {2, 3} := by
  ext i
  fin_cases i <;> decide

lemma simplex_0 : T.simplex 0 = Icc (0 : ℝ) 10 := by
  unfold Mesh.simplex
  rw [vertices_0]
  have h : T.point '' (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) = {(0 : ℝ), 10} := by
    ext x
    simp [T, eq_comm]
  rw [h, convexHull_pair, segment_eq_Icc (by norm_num)]

lemma simplex_1 : T.simplex 1 = Icc (10 : ℝ) 20 := by
  unfold Mesh.simplex
  rw [vertices_1]
  have h : T.point '' (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) = {(10 : ℝ), 20} := by
    ext x
    simp [T, eq_comm]
  rw [h, convexHull_pair, segment_eq_Icc (by norm_num)]

lemma simplex_2 : T.simplex 2 = Icc (20 : ℝ) 21 := by
  unfold Mesh.simplex
  rw [vertices_2]
  have h : T.point '' (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) = {(20 : ℝ), 21} := by
    ext x
    simp [T, eq_comm]
  rw [h, convexHull_pair, segment_eq_Icc (by norm_num)]

lemma region_eq : T.region = Icc (0 : ℝ) 21 := by
  ext x
  simp only [Mesh.region, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨t, ht⟩
    match t with
    | 0 => rw [simplex_0, mem_Icc] at ht; constructor <;> linarith
    | 1 => rw [simplex_1, mem_Icc] at ht; constructor <;> linarith
    | 2 => rw [simplex_2, mem_Icc] at ht; constructor <;> linarith
  · rintro ⟨h1, h2⟩
    by_cases hx1 : x ≤ 10
    · exact ⟨0, by rw [simplex_0, mem_Icc]; exact ⟨h1, hx1⟩⟩
    · by_cases hx2 : x ≤ 20
      · exact ⟨1, by rw [simplex_1, mem_Icc]; exact ⟨by linarith, hx2⟩⟩
      · exact ⟨2, by rw [simplex_2, mem_Icc]; exact ⟨by linarith, h2⟩⟩

lemma interior_region_eq : interior T.region = Ioo (0 : ℝ) 21 := by
  rw [region_eq, interior_Icc]

lemma edge_0 : T.edge 0 0 = 10 := by
  simp [Mesh.edge, T]

lemma edge_1 : T.edge 1 0 = 10 := by
  simp [Mesh.edge, T]
  norm_num

lemma edge_2 : T.edge 2 0 = 1 := by
  simp [Mesh.edge, T]
  norm_num

lemma gram_det_0 : (T.gram 0).det = 100 := by
  rw [Matrix.det_fin_one]
  simp [Mesh.gram, edge_0]
  norm_num

lemma gram_det_1 : (T.gram 1).det = 100 := by
  rw [Matrix.det_fin_one]
  simp [Mesh.gram, edge_1]
  norm_num

lemma gram_det_2 : (T.gram 2).det = 1 := by
  rw [Matrix.det_fin_one]
  simp [Mesh.gram, edge_2]

lemma cellVolume_0 : T.cellVolume 0 = 10 := by
  unfold Mesh.cellVolume
  rw [gram_det_0]
  norm_num

lemma cellVolume_1 : T.cellVolume 1 = 10 := by
  unfold Mesh.cellVolume
  rw [gram_det_1]
  norm_num

lemma cellVolume_2 : T.cellVolume 2 = 1 := by
  unfold Mesh.cellVolume
  rw [gram_det_2]
  norm_num

lemma conforming_T : T.Conforming := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [T] at hij <;> try rfl
  · intro i
    fin_cases i
    · exact ⟨0, by rw [vertices_0]; simp⟩
    · exact ⟨0, by rw [vertices_0]; simp⟩
    · exact ⟨1, by rw [vertices_1]; simp⟩
    · exact ⟨2, by rw [vertices_2]; simp⟩
  · intro t
    match t with
    | 0 => rw [gram_det_0]; norm_num
    | 1 => rw [gram_det_1]; norm_num
    | 2 => rw [gram_det_2]; norm_num
  · intro s t hst
    match s, t with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 => rw [vertices_0, vertices_1] at hst; exact absurd hst (by decide)
    | 0, 2 => rw [vertices_0, vertices_2] at hst; exact absurd hst (by decide)
    | 1, 0 => rw [vertices_1, vertices_0] at hst; exact absurd hst (by decide)
    | 1, 2 => rw [vertices_1, vertices_2] at hst; exact absurd hst (by decide)
    | 2, 0 => rw [vertices_2, vertices_0] at hst; exact absurd hst (by decide)
    | 2, 1 => rw [vertices_2, vertices_1] at hst; exact absurd hst (by decide)
  · intro s t
    match s, t with
    | 0, 0 => simp [Mesh.simplex]
    | 0, 1 =>
      rw [simplex_0, simplex_1, vertices_0, vertices_1]
      have hint : ({0, 1} : Finset (Fin 4)) ∩ {1, 2} = {1} := by decide
      rw [hint]
      have himg : T.point '' (({1} : Finset (Fin 4)) : Set (Fin 4)) = {(10 : ℝ)} := by
        ext x; simp [T]
      rw [himg, convexHull_singleton]
      ext x; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; linarith
      · rintro rfl; norm_num
    | 0, 2 =>
      rw [simplex_0, simplex_2, vertices_0, vertices_2]
      have hint : ({0, 1} : Finset (Fin 4)) ∩ {2, 3} = ∅ := by decide
      rw [hint]
      simp only [Finset.coe_empty, image_empty, convexHull_empty]
      ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; linarith
    | 1, 0 =>
      rw [simplex_1, simplex_0, vertices_1, vertices_0]
      have hint : ({1, 2} : Finset (Fin 4)) ∩ {0, 1} = {1} := by decide
      rw [hint]
      have himg : T.point '' (({1} : Finset (Fin 4)) : Set (Fin 4)) = {(10 : ℝ)} := by
        ext x; simp [T]
      rw [himg, convexHull_singleton]
      ext x; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; linarith
      · rintro rfl; norm_num
    | 1, 1 => simp [Mesh.simplex]
    | 1, 2 =>
      rw [simplex_1, simplex_2, vertices_1, vertices_2]
      have hint : ({1, 2} : Finset (Fin 4)) ∩ {2, 3} = {2} := by decide
      rw [hint]
      have himg : T.point '' (({2} : Finset (Fin 4)) : Set (Fin 4)) = {(20 : ℝ)} := by
        ext x; simp [T]
      rw [himg, convexHull_singleton]
      ext x; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; linarith
      · rintro rfl; norm_num
    | 2, 0 =>
      rw [simplex_2, simplex_0, vertices_2, vertices_0]
      have hint : ({2, 3} : Finset (Fin 4)) ∩ {0, 1} = ∅ := by decide
      rw [hint]
      simp only [Finset.coe_empty, image_empty, convexHull_empty]
      ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; linarith
    | 2, 1 =>
      rw [simplex_2, simplex_1, vertices_2, vertices_1]
      have hint : ({2, 3} : Finset (Fin 4)) ∩ {1, 2} = {2} := by decide
      rw [hint]
      have himg : T.point '' (({2} : Finset (Fin 4)) : Set (Fin 4)) = {(20 : ℝ)} := by
        ext x; simp [T]
      rw [himg, convexHull_singleton]
      ext x; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; linarith
      · rintro rfl; norm_num
    | 2, 2 => simp [Mesh.simplex]
  · rw [region_eq]
    exact convex_Icc 0 21
  · rw [interior_region_eq]
    exact ⟨1, by norm_num⟩

def v : Fin 4 → ℝ := ![0, 7150, 6500, 0]
def z : Fin 4 → ℝ := ![0, -363, 1920, 0]
def g : Fin 3 → ℝ := ![715, -65, -6500]
noncomputable def h : Fin 3 → ℝ := ![-363 / 10, 2283 / 10, -1920]

lemma zeroBoundary_v : T.ZeroBoundary v := by
  intro i hi
  rw [interior_region_eq] at hi
  fin_cases i
  · rfl
  · exfalso; apply hi; simp [T]; norm_num
  · exfalso; apply hi; simp [T]; norm_num
  · rfl

lemma zeroBoundary_z : T.ZeroBoundary z := by
  intro i hi
  rw [interior_region_eq] at hi
  fin_cases i
  · rfl
  · exfalso; apply hi; simp [T]; norm_num
  · exfalso; apply hi; simp [T]; norm_num
  · rfl

lemma hasGradients_v : T.HasGradients v g := by
  intro t j
  fin_cases j
  fin_cases t <;> simp [Mesh.edge, T, v, g, RCLike.inner_apply] <;> norm_num

lemma hasGradients_z : T.HasGradients z h := by
  intro t j
  fin_cases j
  fin_cases t <;> simp [Mesh.edge, T, z, h, RCLike.inner_apply] <;> norm_num

lemma mass_eq_stiffness : ∀ (w : Fin 4 → ℝ) (k : Fin 3 → ℝ),
    T.ZeroBoundary w → T.HasGradients w k → T.mass z w = T.stiffness g k := by
  intro w k hw hk
  have hw0 : w 0 = 0 := hw 0 (by rw [interior_region_eq]; simp [T])
  have hw3 : w 3 = 0 := hw 3 (by rw [interior_region_eq]; simp [T])
  have hk0 : k 0 = w 1 / 10 := by
    have h0 := hk 0 0
    rw [edge_0] at h0
    simp only [RCLike.inner_apply, conj_trivial, T] at h0
    change 10 * k 0 = w 1 - w 0 at h0
    linarith
  have hk1 : k 1 = (w 2 - w 1) / 10 := by
    have h1 := hk 1 0
    rw [edge_1] at h1
    simp only [RCLike.inner_apply, conj_trivial, T] at h1
    change 10 * k 1 = w 2 - w 1 at h1
    linarith
  have hk2 : k 2 = -w 2 := by
    have h2 := hk 2 0
    rw [edge_2] at h2
    simp only [RCLike.inner_apply, conj_trivial, T] at h2
    change 1 * k 2 = w 3 - w 2 at h2
    linarith
  unfold Mesh.mass Mesh.stiffness
  rw [Fin.sum_univ_three, Fin.sum_univ_three, cellVolume_0, cellVolume_1, cellVolume_2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, RCLike.inner_apply, conj_trivial,
    Nat.cast_one]
  change (10 : ℝ) / ((1 + 1) * (1 + 2)) *
      ((0 + -363) * (w 0 + w 1) + (0 * w 0 + -363 * w 1)) +
    10 / ((1 + 1) * (1 + 2)) *
      ((-363 + 1920) * (w 1 + w 2) + (-363 * w 1 + 1920 * w 2)) +
    1 / ((1 + 1) * (1 + 2)) *
      ((1920 + 0) * (w 2 + w 3) + (1920 * w 2 + 0 * w 3)) =
    10 * (k 0 * 715) + 10 * (k 1 * -65) + 1 * (k 2 * -6500)
  rw [hw0, hw3, hk0, hk1, hk2]
  ring

lemma pairing_neg : T.pairing 1 g h < 0 := by
  unfold Mesh.pairing
  rw [Fin.sum_univ_three, cellVolume_0, cellVolume_1, cellVolume_2]
  simp only [RCLike.inner_apply, conj_trivial]
  have hs0 : Real.sqrt ((715 : ℝ) * 715 + 1 ^ 2) < 716 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs0_pos : 0 < Real.sqrt ((715 : ℝ) * 715 + 1 ^ 2) := by
    apply Real.sqrt_pos.mpr; norm_num
  have hs1 : Real.sqrt ((-65 : ℝ) * -65 + 1 ^ 2) < 66 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs1_pos : 0 < Real.sqrt ((-65 : ℝ) * -65 + 1 ^ 2) := by
    apply Real.sqrt_pos.mpr; norm_num
  have hs2 : (6500 : ℝ) < Real.sqrt ((-6500 : ℝ) * -6500 + 1 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have ht0 : (-259545 : ℝ) / Real.sqrt (715 * 715 + 1 ^ 2) < -259545 / 716 := by
    rw [div_lt_div_iff₀ hs0_pos (by norm_num)]
    linarith
  have ht1 : (-148395 : ℝ) / Real.sqrt (-65 * -65 + 1 ^ 2) < -148395 / 66 := by
    rw [div_lt_div_iff₀ hs1_pos (by norm_num)]
    linarith
  have ht2 : (12480000 : ℝ) / Real.sqrt (-6500 * -6500 + 1 ^ 2) < 1920 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hg0 : g 0 = 715 := rfl
  have hg1 : g 1 = -65 := rfl
  have hg2 : g 2 = -6500 := rfl
  have hh0 : h 0 = -363 / 10 := rfl
  have hh1 : h 1 = 2283 / 10 := rfl
  have hh2 : h 2 = -1920 := rfl
  rw [hg0, hg1, hg2, hh0, hh1, hh2]
  have hgoal :
      10 * (-363 / 10 * (715 : ℝ)) / Real.sqrt (715 * 715 + 1 ^ 2) +
      10 * (2283 / 10 * -65) / Real.sqrt (-65 * -65 + 1 ^ 2) +
      1 * (-1920 * -6500) / Real.sqrt (-6500 * -6500 + 1 ^ 2) =
      (-259545 : ℝ) / Real.sqrt (715 * 715 + 1 ^ 2) +
      (-148395 : ℝ) / Real.sqrt (-65 * -65 + 1 ^ 2) +
      (12480000 : ℝ) / Real.sqrt (-6500 * -6500 + 1 ^ 2) := by
    ring
  rw [hgoal]
  linarith

end OMA.P_arxiv_1906_09999

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09999.main) := by
  intro H
  have h0 := H ℝ 1 4 3 (le_refl 1) (Module.finrank_self ℝ)
    OMA.P_arxiv_1906_09999.T OMA.P_arxiv_1906_09999.conforming_T
    OMA.P_arxiv_1906_09999.v OMA.P_arxiv_1906_09999.z
    OMA.P_arxiv_1906_09999.g OMA.P_arxiv_1906_09999.h
    1 (by norm_num)
    OMA.P_arxiv_1906_09999.zeroBoundary_v
    OMA.P_arxiv_1906_09999.zeroBoundary_z
    OMA.P_arxiv_1906_09999.hasGradients_v
    OMA.P_arxiv_1906_09999.hasGradients_z
    OMA.P_arxiv_1906_09999.mass_eq_stiffness
  linarith [OMA.P_arxiv_1906_09999.pairing_neg]
