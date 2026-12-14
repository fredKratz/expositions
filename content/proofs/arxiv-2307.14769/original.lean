import OMAStatements.S_arxiv_2307_14769

open OMA.S_arxiv_2307_14769

noncomputable def pVertex : Fin 5 → Vec3 :=
  ![(1, 0, 0), (0, 1, 0), (-12/17, -8/17, -9/17), (-4/5, -9/25, -12/25), (0, -4/5, 3/5)]

noncomputable def pNormal : Fin 5 → Vec3 :=
  ![(0, 0, 1), (-3/5, 0, 4/5), (3/13, 36/65, -4/5), (-3/5, 12/25, 16/25), (0, 3/5, 4/5)]

noncomputable def pSine : Fin 5 → ℝ := ![1, 15/17, 13/85, 1, 1]

noncomputable def p : SphericalPolygon 5 where
  vertex := pVertex
  normal := pNormal
  edgeSine := pSine
  vertex_unit := by
    intro i
    fin_cases i <;> norm_num [dot, pVertex]
  normal_unit := by
    intro i
    fin_cases i <;> norm_num [dot, pNormal]
  sine_pos := by
    intro i
    fin_cases i <;> norm_num [pSine]
  cross_eq := by
    intro i
    fin_cases i <;> norm_num [cross, scale, nextIndex, pVertex, pNormal, pSine, Prod.mk.injEq]
  distinct_great_circles := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [dot, pNormal, abs_lt]

noncomputable def qVertex : Fin 5 → Vec3 :=
  ![(1, 0, 0), (-120/169, 119/169, 0), (-36/221, -184/221, -9/17), (-12/17, -281/425, -108/425),
    (8/17, -12/17, 9/17)]

noncomputable def qNormal : Fin 5 → Vec3 :=
  ![(0, 0, 1), (-357/845, -72/169, 4/5), (-3/13, 36/65, -4/5), (-9/17, 108/425, 344/425), (0, 3/5, 4/5)]

noncomputable def qSine : Fin 5 → ℝ := ![119/169, 15/17, 3/5, 1, 15/17]

noncomputable def q : SphericalPolygon 5 where
  vertex := qVertex
  normal := qNormal
  edgeSine := qSine
  vertex_unit := by
    intro i
    fin_cases i <;> norm_num [dot, qVertex]
  normal_unit := by
    intro i
    fin_cases i <;> norm_num [dot, qNormal]
  sine_pos := by
    intro i
    fin_cases i <;> norm_num [qSine]
  cross_eq := by
    intro i
    fin_cases i <;> norm_num [cross, scale, nextIndex, qVertex, qNormal, qSine, Prod.mk.injEq]
  distinct_great_circles := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [dot, qNormal, abs_lt]


def prescribed : Finset (Fin 5) := {1, 3}

lemma lengths_match : ∀ i ∈ prescribed, lengthCos p i = lengthCos q i := by
  intro i h
  fin_cases i <;> norm_num [prescribed, Fin.ext_iff] at h <;>
    norm_num [lengthCos, p, q, dot, pVertex, qVertex, nextIndex]

lemma turns_match : ∀ i, turn p i = turn q i := by
  intro i
  fin_cases i <;> norm_num [turn, p, q, dot, cross, pNormal, qNormal, pVertex, qVertex,
    nextIndex, Prod.mk.injEq]

lemma new_distance : ∀ i j, dot (p.vertex i) (p.vertex j) ≠ dot (q.vertex 0) (q.vertex 1) := by
  intro i j
  have hq : dot (q.vertex 0) (q.vertex 1) = (-120 / 169 : ℝ) := by
    norm_num [q, dot, qVertex]
  rw [hq]
  change dot (pVertex i) (pVertex j) ≠ (-120 / 169 : ℝ)
  fin_cases i <;> fin_cases j <;> norm_num [dot, pVertex]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_14769.main) := by
  intro h
  have hcard : prescribed.card = 5 - 3 := by decide
  obtain ⟨σ, _, hg⟩ := h 5 (by decide) p q prescribed hcard lengths_match turns_match
  apply new_distance (σ.symm 0) (σ.symm 1)
  simpa only [Equiv.apply_symm_apply] using hg (σ.symm 0) (σ.symm 1)