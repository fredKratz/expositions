import OMAStatements.S_arxiv_2009_06565

/-!
The eight-vertex obstruction uses the cyclic tripartite orientation from
Fleming and Foisy, arXiv:2009.06565, Proposition 3.1. The finite
projected crossing sum is invariant under edge replacement. A
separating ball would supply a mesh filling with zero crossing sum.
The score multiplicity argument follows the idea in the site note by
@chenran818. The denominator is bounded using weak compositions and
the realization of monotone scores satisfying the prefix inequalities.
-/

namespace TetrahedronCrossing

private inductive SignChange
  | staysOutside
  | staysInside
  | enters
  | exits
  deriving DecidableEq

private instance : Fintype SignChange where
  elems := {.staysOutside, .staysInside, .enters, .exits}
  complete sign := by cases sign <;> decide

private def SignChange.initialInside : SignChange → Bool
  | .staysInside | .exits => true
  | _ => false

private def SignChange.finalInside : SignChange → Bool
  | .staysInside | .enters => true
  | _ => false

private def SignChange.switches (sign : SignChange) : Prop :=
  sign = .enters ∨ sign = .exits

private instance (sign : SignChange) : Decidable sign.switches := by
  unfold SignChange.switches
  infer_instance

private def SignChange.insideAt (sign : SignChange) (j i : Fin 4) : Prop :=
  match sign with
  | .staysOutside => False
  | .staysInside => True
  | .enters => j < i
  | .exits => i < j

private instance (sign : SignChange) (j i : Fin 4) : Decidable (sign.insideAt j i) := by
  cases sign <;> unfold SignChange.insideAt <;> infer_instance

private def codedFaces (signs : Fin 4 → SignChange) : Finset (Fin 4) :=
  Finset.univ.filter fun i => (signs i).switches ∧ ∀ j, j ≠ i → (signs j).insideAt j i

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 30000 in
private def occupancy_parity : ∀ signs : Fin 4 → SignChange,
    (codedFaces signs).card % 2 =
      (Bool.toNat (decide (∀ i, (signs i).initialInside = true)) +
       Bool.toNat (decide (∀ i, (signs i).finalInside = true))) % 2 := by
  decide

private def interpolate (u v t : ℝ) : ℝ := (1 - t) * u + t * v

private noncomputable def crossingTime (u v : ℝ) : ℝ := u / (u - v)

private noncomputable def classify (u v : ℝ) : SignChange :=
  if 0 < u then if 0 < v then .staysInside else .exits
  else if 0 < v then .enters else .staysOutside

private theorem classify_initial (u v : ℝ) : (classify u v).initialInside = true ↔ 0 < u := by
  unfold classify
  split <;> split <;> simp_all [SignChange.initialInside]

private theorem classify_final (u v : ℝ) : (classify u v).finalInside = true ↔ 0 < v := by
  unfold classify
  split <;> split <;> simp_all [SignChange.finalInside]

private theorem factor {u v : ℝ} (hne : u ≠ v) (t : ℝ) :
    interpolate u v t = (u - v) * (crossingTime u v - t) := by
  unfold interpolate crossingTime
  field_simp
  <;> ring

private theorem crossingTime_mem {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : (classify u v).switches) : crossingTime u v ∈ Set.Ioo 0 1 := by
  by_cases hp : 0 < u <;> by_cases hq : 0 < v
  · simp [classify, hp, hq, SignChange.switches] at hs
  · have hn : v < 0 := lt_of_le_of_ne (le_of_not_gt hq) hv
    have hd : 0 < u - v := by linarith
    exact ⟨div_pos hp hd, (div_lt_iff₀ hd).2 (by linarith)⟩
  · have hn : u < 0 := lt_of_le_of_ne (le_of_not_gt hp) hu
    have hd : u - v < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hn hd, (div_lt_iff_of_neg hd).2 (by linarith)⟩
  · simp [classify, hp, hq, SignChange.switches] at hs

private theorem zero_iff_switch_time {u v t : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (ht : t ∈ Set.Ioo 0 1) :
    interpolate u v t = 0 ↔ (classify u v).switches ∧ t = crossingTime u v := by
  have h₀ := ht.1
  have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
  by_cases hp : 0 < u <;> by_cases hq : 0 < v
  · have hpos : 0 < interpolate u v t := add_pos (mul_pos h₁ hp) (mul_pos h₀ hq)
    simp [classify, hp, hq, SignChange.switches, ne_of_gt hpos]
  · have hn : v < 0 := lt_of_le_of_ne (le_of_not_gt hq) hv
    have hd : u - v ≠ 0 := by linarith
    rw [factor (sub_ne_zero.mp hd)]
    simp [classify, hp, hq, SignChange.switches, hd, sub_eq_zero, eq_comm (a := crossingTime u v)]
  · have hn : u < 0 := lt_of_le_of_ne (le_of_not_gt hp) hu
    have hd : u - v ≠ 0 := by linarith
    rw [factor (sub_ne_zero.mp hd)]
    simp [classify, hp, hq, SignChange.switches, hd, sub_eq_zero, eq_comm (a := crossingTime u v)]
  · have hn : u < 0 := lt_of_le_of_ne (le_of_not_gt hp) hu
    have hm : v < 0 := lt_of_le_of_ne (le_of_not_gt hq) hv
    have hneg : interpolate u v t < 0 := add_neg (mul_neg_of_pos_of_neg h₁ hn)
      (mul_neg_of_pos_of_neg h₀ hm)
    simp [classify, hp, hq, SignChange.switches, ne_of_lt hneg]

private theorem positive_at_cut {u v t : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (ht : t ∈ Set.Ioo 0 1) :
    (0 < interpolate u v t) ↔
      match classify u v with
      | .staysOutside => False
      | .staysInside => True
      | .enters => crossingTime u v < t
      | .exits => t < crossingTime u v := by
  have h₀ := ht.1
  have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
  by_cases hp : 0 < u <;> by_cases hq : 0 < v
  · have hpos : 0 < interpolate u v t := add_pos (mul_pos h₁ hp) (mul_pos h₀ hq)
    simp [classify, hp, hq, hpos]
  · have hn : v < 0 := lt_of_le_of_ne (le_of_not_gt hq) hv
    have hd : 0 < u - v := by linarith
    rw [factor (sub_ne_zero.mp (ne_of_gt hd))]
    simp [classify, hp, hq, mul_pos_iff_of_pos_left hd, sub_pos]
  · have hn : u < 0 := lt_of_le_of_ne (le_of_not_gt hp) hu
    have hd : u - v < 0 := by linarith
    rw [factor (sub_ne_zero.mp (ne_of_lt hd))]
    simp [classify, hp, hq, mul_pos_iff, hd, not_lt_of_gt hd, sub_neg]
  · have hn : u < 0 := lt_of_le_of_ne (le_of_not_gt hp) hu
    have hm : v < 0 := lt_of_le_of_ne (le_of_not_gt hq) hv
    have hneg : interpolate u v t < 0 := add_neg (mul_neg_of_pos_of_neg h₁ hn)
      (mul_neg_of_pos_of_neg h₀ hm)
    simp [classify, hp, hq, not_lt_of_gt hneg]

private def crossesFace (u v : Fin 4 → ℝ) (i : Fin 4) : Prop :=
  ∃ t ∈ Set.Ioo (0 : ℝ) 1, interpolate (u i) (v i) t = 0 ∧
    ∀ j, j ≠ i → 0 < interpolate (u j) (v j) t

private noncomputable def geometricFaces (u v : Fin 4 → ℝ) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter (crossesFace u v)

private theorem crossesFace_iff_code {u v : Fin 4 → ℝ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hDistinct : ∀ i j, i ≠ j → (classify (u i) (v i)).switches →
      (classify (u j) (v j)).switches → crossingTime (u i) (v i) ≠ crossingTime (u j) (v j))
    (σ : Equiv.Perm (Fin 4))
    (hSorted : Monotone fun i => crossingTime (u (σ i)) (v (σ i))) (i : Fin 4) :
    crossesFace u v (σ i) ↔
      (classify (u (σ i)) (v (σ i))).switches ∧
        ∀ j, j ≠ i → (classify (u (σ j)) (v (σ j))).insideAt j i := by
  let time (j : Fin 4) := crossingTime (u (σ j)) (v (σ j))
  let sign (j : Fin 4) := classify (u (σ j)) (v (σ j))
  change crossesFace u v (σ i) ↔ (sign i).switches ∧ ∀ j, j ≠ i → (sign j).insideAt j i
  have htimes {a b : Fin 4} (ha : (sign a).switches) (hb : (sign b).switches) :
      time a < time b ↔ a < b := by
    constructor
    · intro h
      exact lt_of_not_ge fun hba => (not_lt_of_ge (hSorted hba)) h
    · intro h
      exact lt_of_le_of_ne (hSorted h.le)
        (hDistinct _ _ (fun he => h.ne (σ.injective he)) ha hb)
  have hpos (hi : (sign i).switches) (j : Fin 4) :
      (0 < interpolate (u (σ j)) (v (σ j)) (time i)) ↔ (sign j).insideAt j i := by
    have ht : time i ∈ Set.Ioo 0 1 := crossingTime_mem (hu _) (hv _) hi
    rw [positive_at_cut (hu _) (hv _) ht]
    change (match sign j with
      | .staysOutside => False
      | .staysInside => True
      | .enters => time j < time i
      | .exits => time i < time j) ↔ (sign j).insideAt j i
    cases hs : sign j with
    | staysOutside => rfl
    | staysInside => rfl
    | enters => exact htimes (Or.inl hs) hi
    | exits => exact htimes hi (Or.inr hs)
  constructor
  · rintro ⟨t, ht, hz, hP⟩
    obtain ⟨hs, rfl⟩ := (zero_iff_switch_time (hu _) (hv _) ht).mp hz
    exact ⟨hs, fun j hj => (hpos hs j).mp (hP _ (fun he => hj (σ.injective he)))⟩
  · rintro ⟨hs, hP⟩
    have ht : time i ∈ Set.Ioo 0 1 := crossingTime_mem (hu _) (hv _) hs
    refine ⟨time i, ht, (zero_iff_switch_time (hu _) (hv _) ht).2 ⟨hs, rfl⟩, ?_⟩
    intro j hj
    obtain ⟨k, rfl⟩ := σ.surjective j
    exact (hpos hs k).2 (hP k (fun he => hj (congrArg σ he)))

private theorem geometric_parity (u v : Fin 4 → ℝ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hDistinct : ∀ i j, i ≠ j → (classify (u i) (v i)).switches →
      (classify (u j) (v j)).switches → crossingTime (u i) (v i) ≠ crossingTime (u j) (v j)) :
    (geometricFaces u v).card % 2 =
      ((if ∀ i, 0 < u i then 1 else 0) + (if ∀ i, 0 < v i then 1 else 0)) % 2 := by
  classical
  let roots (i : Fin 4) := crossingTime (u i) (v i)
  let σ := Tuple.sort roots
  let signs (i : Fin 4) := classify (u (σ i)) (v (σ i))
  have hCard : (codedFaces signs).card = (geometricFaces u v).card := by
    refine Finset.card_bijective σ σ.bijective fun i => ?_
    simpa only [codedFaces, geometricFaces, Finset.mem_filter, Finset.mem_univ, true_and]
      using (crossesFace_iff_code hu hv hDistinct σ (Tuple.monotone_sort roots) i).symm
  have hU : (∀ i, (signs i).initialInside = true) ↔ ∀ i, 0 < u i := by
    simp only [signs, classify_initial]
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact h j
    · exact fun h i => h (σ i)
  have hV : (∀ i, (signs i).finalInside = true) ↔ ∀ i, 0 < v i := by
    simp only [signs, classify_final]
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact h j
    · exact fun h i => h (σ i)
  rw [← hCard, occupancy_parity]
  by_cases hU' : ∀ i, 0 < u i <;> by_cases hV' : ∀ i, 0 < v i <;>
    simp [hU, hV, hU', hV']

private theorem mem_span_iff_coords {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (b : AffineBasis ι ℝ E) (s : Set ι) (x : E) :
    x ∈ affineSpan ℝ ((fun i => b i) '' s) ↔ ∀ i ∉ s, b.coord i x = 0 := by
  constructor
  · intro hx i hi
    obtain ⟨T, w, hT, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_image hx
    exact b.coord_apply_combination_of_notMem (fun hiT => hi (hT hiT)) hw
  · intro h
    have hmem := affineCombination_mem_affineSpan_image (s' := s)
      (b.sum_coord_apply_eq_one x) (fun i _ hi => h i hi) (fun i => b i)
    simpa only [b.affineCombination_coord_eq_self] using hmem

private theorem coord_line {ι E : Type} [AddCommGroup E] [Module ℝ E]
    (b : AffineBasis ι ℝ E) (i : ι) (x y : E) (t : ℝ) :
    b.coord i (AffineMap.lineMap x y t) = interpolate (b.coord i x) (b.coord i y) t := by
  rw [(b.coord i).apply_lineMap, AffineMap.lineMap_apply_ring]
  rfl

private theorem affine_crossing_parity {E : Type} [AddCommGroup E] [Module ℝ E]
    (b : AffineBasis (Fin 4) ℝ E) (x y : E)
    (hx : ∀ i, x ∉ affineSpan ℝ ((fun k => b k) '' {j | j ≠ i}))
    (hy : ∀ i, y ∉ affineSpan ℝ ((fun k => b k) '' {j | j ≠ i}))
    (hskew : ∀ i j : Fin 4, i ≠ j →
      Disjoint (affineSpan ℝ ({x, y} : Set E) : Set E)
        (affineSpan ℝ ((fun k => b k) '' {k | k ≠ i ∧ k ≠ j}) : Set E)) :
    (geometricFaces (fun i => b.coord i x) fun i => b.coord i y).card % 2 =
      ((if ∀ i, 0 < b.coord i x then 1 else 0) + (if ∀ i, 0 < b.coord i y then 1 else 0)) % 2 := by
  have endpoint {z : E} (hz : ∀ i, z ∉ affineSpan ℝ ((fun k => b k) '' {j | j ≠ i})) :
      ∀ i, b.coord i z ≠ 0 := by
    intro i hi
    apply hz i
    apply (mem_span_iff_coords b _ _).2
    intro j hj
    have he : j = i := by simpa using hj
    simpa [he] using hi
  refine geometric_parity _ _ (endpoint hx) (endpoint hy) ?_
  intro i j hij hi hj he
  let t := crossingTime (b.coord i x) (b.coord i y)
  let z := AffineMap.lineMap x y t
  have ht : t ∈ Set.Ioo 0 1 := crossingTime_mem (endpoint hx i) (endpoint hy i) hi
  have hzi : b.coord i z = 0 :=
    (coord_line b i x y t).trans ((zero_iff_switch_time (endpoint hx i) (endpoint hy i) ht).2
      ⟨hi, rfl⟩)
  have hzj : b.coord j z = 0 :=
    (coord_line b j x y t).trans ((zero_iff_switch_time (endpoint hx j) (endpoint hy j) ht).2
      ⟨hj, he⟩)
  have hzxy : z ∈ affineSpan ℝ ({x, y} : Set E) := by
    exact AffineMap.lineMap_mem_affineSpan_pair t x y
  have hzface : z ∈ affineSpan ℝ ((fun k => b k) '' {k | k ≠ i ∧ k ≠ j}) := by
    apply (mem_span_iff_coords b _ _).2
    intro k hk
    have hki : k = i ∨ k = j := by simpa only [Set.mem_ofPred_eq, not_and_or, not_not] using hk
    rcases hki with rfl | rfl
    · exact hzi
    · exact hzj
  exact Set.disjoint_left.mp (hskew i j hij) hzxy hzface

section ProjectedCrossings

open scoped BigOperators

variable {E : Type} [AddCommGroup E] [Module ℝ E]

private theorem coord_ext (b : AffineBasis (Fin 3) ℝ E) {x y : E}
    (h : ∀ i, b.coord i x = b.coord i y) : x = y := by
  calc
    x = Finset.univ.affineCombination ℝ b (fun i => b.coord i x) :=
      (b.affineCombination_coord_eq_self x).symm
    _ = Finset.univ.affineCombination ℝ b (fun i => b.coord i y) := by rw [funext h]
    _ = y := b.affineCombination_coord_eq_self y

private theorem face_indices : ∀ i j : Fin 3,
    j ≠ i → j = i.succAbove 0 ∨ j = i.succAbove 1 := by decide

private theorem face_indices_distinct (i : Fin 3) : i.succAbove 0 ≠ i.succAbove 1 :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)

private theorem face_param (b : AffineBasis (Fin 3) ℝ E) (i : Fin 3) (x : E) :
    (b.coord i x = 0 ∧ ∀ j, j ≠ i → 0 < b.coord j x) ↔
      ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        x = AffineMap.lineMap (b (i.succAbove 0)) (b (i.succAbove 1)) s := by
  let j := i.succAbove 0
  let k := i.succAbove 1
  have hji : j ≠ i := Fin.succAbove_ne _ _
  have hki : k ≠ i := Fin.succAbove_ne _ _
  have hjk : j ≠ k := face_indices_distinct i
  have hsum := b.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_succAbove (fun i => b.coord i x) i, Fin.sum_univ_two] at hsum
  change b.coord i x + (b.coord j x + b.coord k x) = 1 at hsum
  have hline (s : ℝ) :
      b.coord i (AffineMap.lineMap (b j) (b k) s) = 0 ∧
      b.coord j (AffineMap.lineMap (b j) (b k) s) = 1 - s ∧
      b.coord k (AffineMap.lineMap (b j) (b k) s) = s := by
    simp [b.coord_apply, Ne.symm hji, Ne.symm hki, hjk, Ne.symm hjk,
      AffineMap.lineMap_apply_ring]
  constructor
  · intro ⟨h0, hpos⟩
    have hpj := hpos j hji
    have hpk := hpos k hki
    refine ⟨b.coord k x, ⟨hpk, by linarith⟩, coord_ext b ?_⟩
    intro a
    by_cases ha : a = i
    · subst a
      exact h0.trans (hline _).1.symm
    · rcases face_indices i a ha with ha' | ha'
      · change a = j at ha'
        subst a
        rw [(hline _).2.1]
        linarith
      · change a = k at ha'
        subst a
        exact (hline _).2.2.symm
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(hline s).1, fun a ha => ?_⟩
    rcases face_indices i a ha with ha' | ha'
    · change a = j at ha'
      rw [ha', (hline s).2.1]
      exact sub_pos.mpr hs.2
    · change a = k at ha'
      rw [ha', (hline s).2.2]
      exact hs.1

private noncomputable def triangleHeight (b : AffineBasis (Fin 3) ℝ E)
    (H : Fin 3 → ℝ) (p : E) : ℝ :=
  ∑ i, b.coord i p * H i

private theorem triangleHeight_line (b : AffineBasis (Fin 3) ℝ E)
    (H : Fin 3 → ℝ) (x y : E) (t : ℝ) :
    triangleHeight b H (AffineMap.lineMap x y t) =
      interpolate (triangleHeight b H x) (triangleHeight b H y) t := by
  simp only [triangleHeight, coord_line, interpolate, add_mul, Finset.sum_add_distrib,
    mul_assoc, Finset.mul_sum]

private theorem triangleHeight_vertex (b : AffineBasis (Fin 3) ℝ E)
    (H : Fin 3 → ℝ) (i : Fin 3) : triangleHeight b H (b i) = H i := by
  simp [triangleHeight, b.coord_apply, ite_mul]

private noncomputable def projectedCoords (b : AffineBasis (Fin 3) ℝ E)
    (H : Fin 3 → ℝ) (p : E × ℝ) : Fin 4 → ℝ :=
  Fin.cases (triangleHeight b H p.1 - p.2) (fun i => b.coord i p.1)

private def aboveCrossing (a b c d : E × ℝ) : Prop :=
  ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    AffineMap.lineMap a.1 b.1 s = AffineMap.lineMap c.1 d.1 t ∧
      interpolate c.2 d.2 t < interpolate a.2 b.2 s

private theorem projected_coord_line (b : AffineBasis (Fin 3) ℝ E) (H : Fin 3 → ℝ)
    (x y : E × ℝ) (t : ℝ) (i : Fin 4) :
    interpolate (projectedCoords b H x i) (projectedCoords b H y i) t =
      projectedCoords b H (AffineMap.lineMap x.1 y.1 t, interpolate x.2 y.2 t) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [projectedCoords, Fin.cases_zero, triangleHeight_line, interpolate]
    ring
  · simp only [projectedCoords, Fin.cases_succ, coord_line]

private theorem projected_face_cross (b : AffineBasis (Fin 3) ℝ E) (H : Fin 3 → ℝ)
    (x y : E × ℝ) (i : Fin 3) :
    crossesFace (projectedCoords b H x) (projectedCoords b H y) i.succ ↔
      aboveCrossing (b (i.succAbove 0), H (i.succAbove 0))
        (b (i.succAbove 1), H (i.succAbove 1)) x y := by
  have hf (s : ℝ) :
      triangleHeight b H (AffineMap.lineMap (b (i.succAbove 0)) (b (i.succAbove 1)) s) =
        interpolate (H (i.succAbove 0)) (H (i.succAbove 1)) s := by
    simp [triangleHeight_line, triangleHeight_vertex]
  constructor
  · rintro ⟨t, ht, hz, hpos⟩
    rw [projected_coord_line] at hz
    have hface : ∀ j, j ≠ i → 0 < b.coord j (AffineMap.lineMap x.1 y.1 t) := by
      intro j hj
      have hp := hpos j.succ (fun h => hj (Fin.succ_injective _ h))
      rw [projected_coord_line] at hp
      exact hp
    obtain ⟨s, hs, h⟩ := (face_param b i _).mp ⟨hz, hface⟩
    change AffineMap.lineMap x.1 y.1 t = _ at h
    use s, hs, t, ht, h.symm
    have hh := hpos 0 (Fin.succ_ne_zero i).symm
    rw [projected_coord_line] at hh
    change 0 < triangleHeight b H (AffineMap.lineMap x.1 y.1 t) - interpolate x.2 y.2 t at hh
    rw [h, hf] at hh
    exact sub_pos.mp hh
  · rintro ⟨s, hs, t, ht, h, hheight⟩
    have hface := (face_param b i (AffineMap.lineMap x.1 y.1 t)).2 ⟨s, hs, h.symm⟩
    refine ⟨t, ht, ?_, ?_⟩
    · rw [projected_coord_line]
      exact hface.1
    · intro j
      refine Fin.cases (fun _ => ?_) (fun k hk => ?_) j
      · rw [projected_coord_line]
        change 0 < triangleHeight b H (AffineMap.lineMap x.1 y.1 t) - interpolate x.2 y.2 t
        rw [← h, hf]
        exact sub_pos.mpr hheight
      · rw [projected_coord_line]
        exact hface.2 k (fun he => hk (congrArg Fin.succ he))

private theorem triangleLift_eq_sum (b : AffineBasis (Fin 3) ℝ E) (H : Fin 3 → ℝ) (p : E) :
    ∑ i, b.coord i p • (b i, H i) = (p, triangleHeight b H p) := by
  let w (i : Fin 3) := b.coord i p
  let P (i : Fin 3) := (b i, H i)
  have hw : ∑ i, w i = 1 := b.sum_coord_apply_eq_one p
  have hp : ∑ i, w i • b i = p := by
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw]
    exact b.affineCombination_coord_eq_self p
  apply Prod.ext
  · change (LinearMap.fst ℝ E ℝ) (∑ i, w i • P i) = p
    rw [map_sum]
    exact hp
  · change (LinearMap.snd ℝ E ℝ) (∑ i, w i • P i) = triangleHeight b H p
    rw [map_sum]
    rfl

private theorem triangleLift_mem (b : AffineBasis (Fin 3) ℝ E) (H : Fin 3 → ℝ)
    (p : E) (h : ∀ i, 0 ≤ b.coord i p) :
    (p, triangleHeight b H p) ∈ convexHull ℝ (Set.range (fun i => (b i, H i))) := by
  rw [← triangleLift_eq_sum]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => h i) (b.sum_coord_apply_eq_one p)
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

private theorem triangleLift_mem_span (b : AffineBasis (Fin 3) ℝ E) (H : Fin 3 → ℝ)
    (p : E) (s : Set (Fin 3)) (h : ∀ i ∉ s, b.coord i p = 0) :
    (p, triangleHeight b H p) ∈ affineSpan ℝ ((fun i => (b i, H i)) '' s) := by
  have hm := affineCombination_mem_affineSpan_image (s' := s)
    (b.sum_coord_apply_eq_one p) (fun i _ hi => h i hi) (fun i => (b i, H i))
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one p),
    triangleLift_eq_sum] at hm
  exact hm

private noncomputable def projectedCrossings (b : AffineBasis (Fin 3) ℝ E) (H : Fin 3 → ℝ)
    (x y : E × ℝ) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun i : Fin 3 =>
    aboveCrossing (b (i.succAbove 0), H (i.succAbove 0))
      (b (i.succAbove 1), H (i.succAbove 1)) x y

private theorem projected_parity (b : AffineBasis (Fin 3) ℝ E) (H : Fin 3 → ℝ)
    (x y : E × ℝ)
    (hAvoid : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (AffineMap.lineMap x.1 y.1 t, interpolate x.2 y.2 t) ∉
        convexHull ℝ (Set.range (fun i => (b i, H i)))) :
    let u := projectedCoords b H x
    let v := projectedCoords b H y
    let faces := projectedCrossings b H x y
    (∀ i, u i ≠ 0) → (∀ i, v i ≠ 0) →
    (∀ i j, i ≠ j → (classify (u i) (v i)).switches →
      (classify (u j) (v j)).switches → crossingTime (u i) (v i) ≠ crossingTime (u j) (v j)) →
    faces.card % 2 =
      ((if ∀ i, 0 < u i then 1 else 0) + (if ∀ i, 0 < v i then 1 else 0)) % 2 := by
  classical
  intro u v faces hu hv hDistinct
  have hNoZero : 0 ∉ geometricFaces u v := by
    simp only [geometricFaces, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨t, ht, hz, hpos⟩
    change interpolate (projectedCoords b H x 0) (projectedCoords b H y 0) t = 0 at hz
    rw [projected_coord_line] at hz
    change triangleHeight b H (AffineMap.lineMap x.1 y.1 t) - interpolate x.2 y.2 t = 0 at hz
    apply hAvoid t ht
    rw [← sub_eq_zero.mp hz]
    apply triangleLift_mem
    intro i
    have hi := hpos i.succ (Fin.succ_ne_zero i)
    change 0 < interpolate (projectedCoords b H x i.succ) (projectedCoords b H y i.succ) t at hi
    rw [projected_coord_line] at hi
    exact le_of_lt hi
  have hFaces : geometricFaces u v = faces.map (Fin.succEmb 3) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hNoZero, Finset.mem_map, false_iff, not_exists, not_and]
      intro j _
      exact Fin.succ_ne_zero j
    · change _ ↔ Fin.succEmb 3 j ∈ faces.map (Fin.succEmb 3)
      rw [Finset.mem_map']
      simp only [geometricFaces, faces, projectedCrossings, Finset.mem_filter, Finset.mem_univ, true_and]
      exact projected_face_cross b H x y j
  simpa only [hFaces, Finset.card_map] using geometric_parity u v hu hv hDistinct

end ProjectedCrossings

end TetrahedronCrossing

namespace ProjectedLinkingGeneric

open Polynomial

abbrev Point := Fin 3 → ℝ

private def augmented (k : Fin 4) (p : Point) : Fin (k.val + 1) → ℝ :=
  Fin.cases 1 (fun j => p (Fin.castLE (by omega : k.val ≤ 3) j))

private def positionMatrix {α : Type} (p : α → Point) (k : Fin 4)
    (f : Fin (k.val + 1) ↪ α) : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) ℝ :=
  Matrix.of (fun i => augmented k (p (f i)))

def Generic {α : Type} (p : α → Point) : Prop :=
  ∀ (k : Fin 4) (f : Fin (k.val + 1) ↪ α), (positionMatrix p k f).det ≠ 0

private def moment (t : ℝ) : Point := fun i => t ^ (i.val + 1)

theorem generic_moment {α : Type} (t : α → ℝ) (ht : Function.Injective t) :
    Generic (fun i => moment (t i)) := by
  intro k f
  have hM : positionMatrix (fun i => moment (t i)) k f = Matrix.vandermonde (t ∘ f) := by
    ext i j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [positionMatrix, augmented, Matrix.vandermonde_apply]
    · rfl
  rw [hM, Matrix.det_vandermonde_ne_zero_iff]
  exact ht.comp f.injective

private def blend {α : Type} (p q : α → Point) (s : ℝ) (i : α) : Point :=
  fun j => p i j + s * (q i j - p i j)

private theorem blend_one {α : Type} (p q : α → Point) : blend p q 1 = q := by
  funext i j
  simp [blend]

private noncomputable def determinantPolynomial {α : Type} (p q : α → Point) (k : Fin 4)
    (f : Fin (k.val + 1) ↪ α) : ℝ[X] :=
  (Matrix.of (fun i j => C (augmented k (p (f i)) j) +
    X * C (augmented k (q (f i)) j - augmented k (p (f i)) j))).det

private theorem evaluate_determinantPolynomial {α : Type} (p q : α → Point) (k : Fin 4)
    (f : Fin (k.val + 1) ↪ α) (s : ℝ) :
    (determinantPolynomial p q k f).eval s = (positionMatrix (blend p q s) k f).det := by
  unfold determinantPolynomial
  change (evalRingHom s) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [Matrix.map_apply, positionMatrix, augmented]
  · simp [Matrix.map_apply, positionMatrix, augmented, blend]

theorem exists_generic_blend {α : Type} [Finite α] (p q : α → Point) (hq : Generic q)
    {δ : ℝ} (hδ : 0 < δ) : ∃ s ∈ Set.Ioo 0 δ, Generic (blend p q s) := by
  classical
  let Index := Σ k : Fin 4, Fin (k.val + 1) ↪ α
  letI : Fintype Index := Fintype.ofFinite Index
  let pol (i : Index) : ℝ[X] := determinantPolynomial p q i.1 i.2
  let forbidden : Finset ℝ := Finset.univ.biUnion fun i => (pol i).roots.toFinset
  obtain ⟨s, hs, hsf⟩ := (Set.Ioo_infinite hδ).exists_notMem_finset forbidden
  refine ⟨s, hs, fun k f => ?_⟩
  let i : Index := ⟨k, f⟩
  have hne : pol i ≠ 0 := by
    intro hz
    have hz' := evaluate_determinantPolynomial p q k f 1
    change (pol i).eval 1 = _ at hz'
    rw [hz, eval_zero, blend_one] at hz'
    exact hq k f hz'.symm
  intro hd
  have hroot : s ∈ (pol i).roots := (mem_roots hne).2
    ((evaluate_determinantPolynomial p q k f s).trans hd)
  exact hsf (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr hroot⟩)

theorem exists_generic_nearby {α : Type} [Fintype α] (p q : α → Point) (hq : Generic q)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : α → Point, Generic r ∧
      (∀ i, dist (r i) (p i) < ε) ∧ (∀ i, p i = q i → r i = q i) := by
  classical
  let M := 1 + ∑ i, ‖q i - p i‖
  have hM : 0 < M := by
    change 0 < 1 + ∑ i, ‖q i - p i‖
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨t, ht, hG⟩ := exists_generic_blend p q hq (div_pos hε hM)
  refine ⟨blend p q t, hG, ?_, ?_⟩
  · intro i
    have hnorm : ‖q i - p i‖ ≤ M :=
      (Finset.single_le_sum (fun j _ => norm_nonneg (q j - p j)) (Finset.mem_univ i)).trans
        (by dsimp [M]; linarith)
    have he : blend p q t i - p i = t • (q i - p i) := by
      funext j
      simp [blend, smul_eq_mul]
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left hnorm ht.1.le).trans_lt ((lt_div_iff₀ hM).1 ht.2)
  · intro i hi
    funext j
    simp [blend, congrFun hi j]

def initialCoordinates (k : Fin 4) (p : Point) : Fin k.val → ℝ :=
  fun j => p (Fin.castLE (by omega : k.val ≤ 3) j)

theorem affineIndependent_prefix {α : Type} {p : α → Point} (hp : Generic p)
    (k : Fin 4) (f : Fin (k.val + 1) ↪ α) :
    AffineIndependent ℝ (fun i => initialCoordinates k (p (f i))) := by
  have hlin : LinearIndependent ℝ (fun i => augmented k (p (f i))) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (hp k f)
  rw [affineIndependent_iff]
  intro S w hsum hvec
  apply (linearIndependent_iff'.1 hlin) S w
  funext j
  refine Fin.cases ?_ (fun a => ?_) j
  · simpa [augmented, Finset.sum_apply] using hsum
  · have he := congrFun hvec a
    simpa [augmented, initialCoordinates, Finset.sum_apply] using he

theorem affineIndependent_prefix_equiv {α ι : Type} {p : α → Point} (hp : Generic p)
    (k : Fin 4) (e : Fin (k.val + 1) ≃ ι) (f : ι ↪ α) :
    AffineIndependent ℝ (fun i => initialCoordinates k (p (f i))) :=
  (affineIndependent_equiv (k := ℝ) e).1 (affineIndependent_prefix hp k (e.toEmbedding.trans f))

def asPair : Point ≃ₗ[ℝ] (Fin 2 → ℝ) × ℝ where
  toFun p := (fun j => p j.castSucc, p (Fin.last 2))
  invFun p := Fin.lastCases p.2 p.1
  left_inv p := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change (Fin.lastCases (p (Fin.last 2)) (fun i => p i.castSucc) : Point) (Fin.last 2) = _
      exact Fin.lastCases_last
    · simp
  right_inv p := by
    apply Prod.ext
    · funext j
      simp
    · change (Fin.lastCases p.2 p.1 : Point) (Fin.last 2) = _
      exact Fin.lastCases_last
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem affineIndependent_spatial {α ι : Type} {p : α → Point} (hp : Generic p)
    (e : Fin 4 ≃ ι) (f : ι ↪ α) :
    AffineIndependent ℝ (fun i => asPair (p (f i))) := by
  have h : AffineIndependent ℝ (fun i => p (f i)) := affineIndependent_prefix_equiv hp 3 e f
  exact (asPair.toAffineEquiv.affineIndependent_iff).2 h

theorem affineIndependent_planar {α ι : Type} {p : α → Point} (hp : Generic p)
    (e : Fin 3 ≃ ι) (f : ι ↪ α) :
    AffineIndependent ℝ (fun i => (asPair (p (f i))).1) :=
  affineIndependent_prefix_equiv hp 2 e f

noncomputable def planarBasis {α : Type} {p : α → Point} (hp : Generic p)
    (f : Fin 3 ↪ α) : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ) where
  toFun i := (asPair (p (f i))).1
  ind' := affineIndependent_planar hp (Equiv.refl _) f
  tot' := (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one
    (affineIndependent_planar hp (Equiv.refl _) f)).2 (by simp)

def disjointEmbedding {α ι κ : Type} (f : ι ↪ α) (g : κ ↪ α)
    (h : Disjoint (Set.range f) (Set.range g)) : (ι ⊕ κ) ↪ α :=
  ⟨Sum.elim f g, by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (f.injective he)
    · exact False.elim (Set.disjoint_left.mp h ⟨a, rfl⟩ ⟨b, he.symm⟩)
    · exact False.elim (Set.disjoint_left.mp h ⟨b, rfl⟩ ⟨a, he⟩)
    · exact congrArg Sum.inr (g.injective he)⟩

end ProjectedLinkingGeneric

namespace ProjectedLinkingChains

abbrev Parity := ZMod 2
abbrev Segment (V : Type) := V × V
abbrev Chain (V : Type) := List (Segment V)

def tally {ι : Type} (f : ι → Parity) (S : List ι) : Parity := (S.map f).sum

@[simp] theorem tally_nil {ι : Type} (f : ι → Parity) : tally f [] = 0 := rfl

@[simp] theorem tally_cons {ι : Type} (f : ι → Parity) (a : ι) (S : List ι) :
    tally f (a :: S) = f a + tally f S := rfl

@[simp] theorem tally_append {ι : Type} (f : ι → Parity) (S T : List ι) :
    tally f (S ++ T) = tally f S + tally f T := by simp [tally]

theorem tally_add {ι : Type} (f g : ι → Parity) (S : List ι) :
    tally (fun i => f i + g i) S = tally f S + tally g S := by
  induction S with
  | nil => simp
  | cons i S ih => simp only [tally_cons, ih]; ac_rfl

theorem tally_zero {ι : Type} (f : ι → Parity) {S : List ι} (h : ∀ i ∈ S, f i = 0) :
    tally f S = 0 := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    rw [tally_cons, h i (by simp), ih (fun j hj => h j (by simp [hj])), zero_add]

theorem tally_congr {ι : Type} {f g : ι → Parity} {S : List ι} (h : ∀ i ∈ S, f i = g i) :
    tally f S = tally g S := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    simp only [tally_cons, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem tally_comm {ι κ : Type} (f : ι → κ → Parity) (S : List ι) (T : List κ) :
    tally (fun i => tally (f i) T) S = tally (fun j => tally (fun i => f i j) S) T := by
  induction S with
  | nil =>
    simp only [tally_nil]
    exact (tally_zero _ fun _ _ => rfl).symm
  | cons i S ih =>
    rw [tally_cons, ih]
    simp only [tally_cons, tally_add]

private theorem add_self_zero (x : Parity) : x + x = 0 := by
  have ht : (2 : Parity) = 0 := by decide
  rw [← two_mul, ht, zero_mul]

def Boundary {V : Type} (S : Chain V) (a b : V) : Prop :=
  ∀ f : V → Parity, tally (fun e => f e.1 + f e.2) S = f a + f b

def Closed {V : Type} (S : Chain V) : Prop :=
  ∀ f : V → Parity, tally (fun e => f e.1 + f e.2) S = 0

theorem boundary_single {V : Type} (a b : V) : Boundary [(a, b)] a b := by
  intro f
  simp

theorem boundary_append {V : Type} {S T : Chain V} {a b c : V}
    (hS : Boundary S a b) (hT : Boundary T b c) : Boundary (S ++ T) a c := by
  intro f
  rw [tally_append, hS, hT]
  calc
    (f a + f b) + (f b + f c) = (f a + f c) + (f b + f b) := by ac_rfl
    _ = f a + f c := by rw [add_self_zero, add_zero]

theorem boundary_closed {V : Type} {S : Chain V} {a : V} (h : Boundary S a a) : Closed S := by
  intro f
  rw [h, add_self_zero]

def link {V : Type} (crossingWeight : Segment V → Segment V → Parity) (S T : Chain V) : Parity :=
  tally (fun e => tally (crossingWeight e) T) S

def projection {V : Type} (crossingWeight : Segment V → Segment V → Parity)
    (e f : Segment V) : Parity := crossingWeight e f + crossingWeight f e

theorem link_projection {V : Type} (crossingWeight : Segment V → Segment V → Parity) (S T : Chain V) :
    link (projection crossingWeight) S T = link crossingWeight S T + link crossingWeight T S := by
  unfold link projection
  simp_rw [tally_add]
  rw [tally_comm (fun e f => crossingWeight f e) S T]

theorem link_append_left {V : Type} (crossingWeight : Segment V → Segment V → Parity) (S T U : Chain V) :
    link crossingWeight (S ++ T) U = link crossingWeight S U + link crossingWeight T U := tally_append _ _ _

theorem link_append_right {V : Type} (crossingWeight : Segment V → Segment V → Parity) (S T U : Chain V) :
    link crossingWeight S (T ++ U) = link crossingWeight S T + link crossingWeight S U := by
  simp only [link, tally_append, tally_add]

theorem link_symmetry_via_cone {V : Type} (crossingWeight : Segment V → Segment V → Parity)
    {S T : Chain V} (q : V) (hS : Closed S)
    (hCone : ∀ e ∈ S, link (projection crossingWeight) [e, (q, e.1), (q, e.2)] T = 0) :
    link crossingWeight S T = link crossingWeight T S := by
  let f (v : V) := tally (projection crossingWeight (q, v)) T
  have hz := tally_zero
    (fun e => tally (projection crossingWeight e) T + (f e.1 + f e.2)) (S := S) (by
      intro e he
      exact (by simpa [link, f] using hCone e he))
  rw [tally_add, hS f, add_zero] at hz
  have hs : link crossingWeight S T + link crossingWeight T S = 0 := by
    rw [← link_projection]
    exact hz
  calc
    link crossingWeight S T = link crossingWeight S T + (link crossingWeight T S + link crossingWeight T S) := by rw [add_self_zero, add_zero]
    _ = (link crossingWeight S T + link crossingWeight T S) + link crossingWeight T S := (add_assoc _ _ _).symm
    _ = link crossingWeight T S := by rw [hs, zero_add]

theorem link_zero_from_endpoint_parity {V : Type} (crossingWeight : Segment V → Segment V → Parity)
    (S : Chain V) {T : Chain V} (hT : Closed T) (inside : V → Parity)
    (hTriangle : ∀ e ∈ T, tally (fun f => crossingWeight f e) S = inside e.1 + inside e.2) :
    link crossingWeight S T = 0 := by
  unfold link
  rw [tally_comm]
  rw [tally_congr hTriangle]
  exact hT inside

end ProjectedLinkingChains

namespace ProjectedLinkingGeometry

open ProjectedLinkingGeneric TetrahedronCrossing

private theorem sum_spans_disjoint {ι κ E : Type} [AddCommGroup E] [Module ℝ E]
    {g : ι ⊕ κ → E} (h : AffineIndependent ℝ g) :
    Disjoint (affineSpan ℝ (Set.range fun i => g (Sum.inl i)) : Set E)
      (affineSpan ℝ (Set.range fun i => g (Sum.inr i)) : Set E) := by
  have hdisj : Disjoint (Set.range (Sum.inl : ι → ι ⊕ κ)) (Set.range (Sum.inr : κ → ι ⊕ κ)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    cases hb
  simpa only [← Set.range_comp'] using h.affineSpan_disjoint_of_disjoint hdisj

private theorem planar_spans_disjoint {α ι κ : Type} {p : α → Point} (hp : Generic p)
    (size : Fin 3 ≃ ι ⊕ κ) (f : ι ↪ α) (g : κ ↪ α)
    (hdisj : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (affineSpan ℝ (Set.range fun i => (asPair (p (f i))).1) : Set (Fin 2 → ℝ))
      (affineSpan ℝ (Set.range fun i => (asPair (p (g i))).1) : Set (Fin 2 → ℝ)) :=
  sum_spans_disjoint (affineIndependent_planar hp size (disjointEmbedding f g hdisj))

private theorem spatial_spans_disjoint {α ι κ : Type} {p : α → Point} (hp : Generic p)
    (size : Fin 4 ≃ ι ⊕ κ) (f : ι ↪ α) (g : κ ↪ α)
    (hdisj : Disjoint (Set.range f) (Set.range g)) :
    Disjoint (affineSpan ℝ (Set.range fun i => asPair (p (f i))) : Set ((Fin 2 → ℝ) × ℝ))
      (affineSpan ℝ (Set.range fun i => asPair (p (g i))) : Set ((Fin 2 → ℝ) × ℝ)) :=
  sum_spans_disjoint (affineIndependent_spatial hp size (disjointEmbedding f g hdisj))

private def vertex {α : Type} (a : α) : Unit ↪ α :=
  ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩

private def face {α : Type} (t : Fin 3 ↪ α) (i : Fin 3) : Fin 2 ↪ α :=
  ⟨fun j => t (i.succAbove j), fun _ _ h => Fin.succAbove_right_injective (t.injective h)⟩

private theorem face_range {α E : Type} (q : α → E) (t : Fin 3 ↪ α) (i : Fin 3) :
    Set.range (fun j => q (face t i j)) = (fun j => q (t j)) '' {j | j ≠ i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨i.succAbove j, Fin.succAbove_ne _ _, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hj
    exact ⟨l, congrArg (fun v => q (t v)) hl⟩

private theorem face_subset {α : Type} (t : Fin 3 ↪ α) (i : Fin 3) :
    Set.range (face t i) ⊆ Set.range t := by
  rintro _ ⟨a, rfl⟩
  exact ⟨i.succAbove a, rfl⟩

private theorem vertex_subset {α ι : Type} (e : ι ↪ α) (i : ι) :
    Set.range (vertex (e i)) ⊆ Set.range e := by
  rintro _ ⟨_, rfl⟩
  exact ⟨i, rfl⟩

private noncomputable def size21 : Fin 3 ≃ Fin 2 ⊕ Unit :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private noncomputable def size31 : Fin 4 ≃ Fin 3 ⊕ Unit :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private noncomputable def size22 : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  (Fintype.equivFinOfCardEq (by simp)).symm

variable {α : Type} {p : α → Point} (hp : Generic p)

private noncomputable def pointCoords (t : Fin 3 ↪ α) (a : α) : Fin 4 → ℝ :=
  projectedCoords (planarBasis hp t) (fun i => (asPair (p (t i))).2) (asPair (p a))

private theorem endpoint_nonzero (t : Fin 3 ↪ α) (e : Fin 2 ↪ α)
    (hdisj : Disjoint (Set.range t) (Set.range e)) (j : Fin 2) (i : Fin 4) :
    pointCoords hp t (e j) i ≠ 0 := by
  let b := planarBasis hp t
  let H (i : Fin 3) := (asPair (p (t i))).2
  let x := asPair (p (e j))
  have hx : e j ∈ Set.range e := ⟨j, rfl⟩
  refine Fin.cases ?_ (fun k => ?_) i
  · intro hz
    change triangleHeight b H x.1 - x.2 = 0 at hz
    have hspan := triangleLift_mem_span b H x.1 Set.univ (by simp)
    rw [sub_eq_zero.mp hz, Set.image_univ] at hspan
    have hsep := spatial_spans_disjoint hp size31 t (vertex (e j))
      (hdisj.mono_right (vertex_subset e j))
    exact Set.disjoint_left.mp hsep hspan (mem_affineSpan _ ⟨(), rfl⟩)
  · intro hz
    change b.coord k x.1 = 0 at hz
    have hspan : x.1 ∈ affineSpan ℝ ((fun i => b i) '' {i | i ≠ k}) := by
      apply (mem_span_iff_coords b _ _).2
      intro i hi
      have hi' : i = k := by simpa using hi
      simpa only [hi'] using hz
    have hsep := planar_spans_disjoint hp size21 (face t k) (vertex (e j))
      (hdisj.mono (face_subset t k) (vertex_subset e j))
    rw [face_range (fun a => (asPair (p a)).1) t k] at hsep
    exact Set.disjoint_left.mp hsep hspan (mem_affineSpan _ ⟨(), rfl⟩)

private def Along (e : Fin 2 ↪ α) (r : ℝ) : (Fin 2 → ℝ) × ℝ :=
  AffineMap.lineMap (asPair (p (e 0))) (asPair (p (e 1))) r

private theorem along_eq (e : Fin 2 ↪ α) (r : ℝ) :
    Along (p := p) e r =
      (AffineMap.lineMap (asPair (p (e 0))).1 (asPair (p (e 1))).1 r,
       interpolate (asPair (p (e 0))).2 (asPair (p (e 1))).2 r) := by
  simp only [Along, AffineMap.lineMap_apply_module, interpolate]
  rfl

private theorem along_span (e : Fin 2 ↪ α) (r : ℝ) :
    Along (p := p) e r ∈ affineSpan ℝ (Set.range fun j => asPair (p (e j))) :=
  AffineMap.lineMap_mem r (mem_affineSpan _ (Set.mem_range_self 0))
    (mem_affineSpan _ (Set.mem_range_self 1))

private theorem along_planar_span (e : Fin 2 ↪ α) (r : ℝ) :
    (Along (p := p) e r).1 ∈ affineSpan ℝ (Set.range fun j => (asPair (p (e j))).1) := by
  rw [along_eq]
  exact AffineMap.lineMap_mem r (mem_affineSpan _ (Set.mem_range_self 0))
    (mem_affineSpan _ (Set.mem_range_self 1))

private theorem third_index : ∀ i j : Fin 3, i ≠ j →
    ∃ k : Fin 3, ∀ l, (l ≠ i ∧ l ≠ j) ↔ l = k := by decide

private theorem two_planar_zeros (t : Fin 3 ↪ α) (e : Fin 2 ↪ α)
    (hdisj : Disjoint (Set.range t) (Set.range e)) (r : ℝ) (i j : Fin 3) (hij : i ≠ j)
    (hi : (planarBasis hp t).coord i (Along (p := p) e r).1 = 0)
    (hj : (planarBasis hp t).coord j (Along (p := p) e r).1 = 0) : False := by
  let b := planarBasis hp t
  obtain ⟨k, hk⟩ := third_index i j hij
  have hspan : (Along (p := p) e r).1 ∈
      affineSpan ℝ ((fun l => b l) '' {l | l ≠ i ∧ l ≠ j}) := by
    apply (mem_span_iff_coords b _ _).2
    intro l hl
    have h : l = i ∨ l = j := by simpa only [Set.mem_ofPred_eq, not_and_or, not_not] using hl
    rcases h with rfl | rfl
    · exact hi
    · exact hj
  have hset : {l | l ≠ i ∧ l ≠ j} = ({k} : Set (Fin 3)) := Set.ext hk
  rw [hset, Set.image_singleton] at hspan
  have hsep := planar_spans_disjoint hp size21 e (vertex (t k))
    (hdisj.symm.mono_right (vertex_subset t k))
  have hrange : (Set.range fun a : Unit => (asPair (p (vertex (t k) a))).1) = {b k} := by
    ext x
    constructor
    · rintro ⟨_, rfl⟩
      exact Set.mem_singleton _
    · intro hx
      have he : x = b k := hx
      exact ⟨(), he.symm⟩
  rw [hrange] at hsep
  exact Set.disjoint_left.mp hsep (along_planar_span e r) hspan

private theorem height_and_planar_zero (t : Fin 3 ↪ α) (e : Fin 2 ↪ α)
    (hdisj : Disjoint (Set.range t) (Set.range e)) (r : ℝ) (i : Fin 3)
    (hi : (planarBasis hp t).coord i (Along (p := p) e r).1 = 0)
    (hh : triangleHeight (planarBasis hp t) (fun j => (asPair (p (t j))).2)
      (Along (p := p) e r).1 - (Along (p := p) e r).2 = 0) : False := by
  let b := planarBasis hp t
  let H (i : Fin 3) := (asPair (p (t i))).2
  let z := Along (p := p) e r
  have hpos : ∀ j ∉ {j : Fin 3 | j ≠ i}, b.coord j z.1 = 0 := by
    intro j hj
    have he : j = i := by simpa using hj
    simpa only [he] using hi
  have hspan := triangleLift_mem_span b H z.1 {j | j ≠ i} hpos
  change triangleHeight b H z.1 - z.2 = 0 at hh
  rw [sub_eq_zero.mp hh, Prod.mk.eta] at hspan
  have hsep := spatial_spans_disjoint hp size22 (face t i) e
    (hdisj.mono_left (face_subset t i))
  rw [face_range (fun a => asPair (p a)) t i] at hsep
  exact Set.disjoint_left.mp hsep hspan (along_span e r)

private theorem crossing_time_distinct (t : Fin 3 ↪ α) (e : Fin 2 ↪ α)
    (hdisj : Disjoint (Set.range t) (Set.range e))
    (i j : Fin 4) (hij : i ≠ j)
    (hi : (classify (pointCoords hp t (e 0) i) (pointCoords hp t (e 1) i)).switches)
    (hj : (classify (pointCoords hp t (e 0) j) (pointCoords hp t (e 1) j)).switches) :
    crossingTime (pointCoords hp t (e 0) i) (pointCoords hp t (e 1) i) ≠
      crossingTime (pointCoords hp t (e 0) j) (pointCoords hp t (e 1) j) := by
  intro he
  let r := crossingTime (pointCoords hp t (e 0) i) (pointCoords hp t (e 1) i)
  have ht : r ∈ Set.Ioo 0 1 := crossingTime_mem
    (endpoint_nonzero hp t e hdisj 0 i) (endpoint_nonzero hp t e hdisj 1 i) hi
  have hzero (k : Fin 4)
      (hs : (classify (pointCoords hp t (e 0) k) (pointCoords hp t (e 1) k)).switches)
      (hr : r = crossingTime (pointCoords hp t (e 0) k) (pointCoords hp t (e 1) k)) :
      projectedCoords (planarBasis hp t) (fun j => (asPair (p (t j))).2) (Along (p := p) e r) k = 0 := by
    have hx := (zero_iff_switch_time (endpoint_nonzero hp t e hdisj 0 k)
      (endpoint_nonzero hp t e hdisj 1 k) ht).mpr ⟨hs, hr⟩
    unfold pointCoords at hx
    rw [along_eq, ← projected_coord_line]
    exact hx
  have hzi := hzero i hi rfl
  have hzj := hzero j hj he
  generalize hr : r = u at hzi hzj
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact hij rfl
    | succ j => exact height_and_planar_zero hp t e hdisj u j hzj hzi
  | succ i =>
    cases j using Fin.cases with
    | zero => exact height_and_planar_zero hp t e hdisj u i hzi hzj
    | succ j => exact two_planar_zeros hp t e hdisj u i j (fun h => hij (congrArg Fin.succ h)) hzi hzj

private theorem projected_parity_generic (t : Fin 3 ↪ α) (e : Fin 2 ↪ α)
    (hdisj : Disjoint (Set.range t) (Set.range e))
    (hAvoid : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Along (p := p) e r ∉ convexHull ℝ (Set.range fun i => asPair (p (t i)))) :
    (projectedCrossings (planarBasis hp t) (fun i => (asPair (p (t i))).2)
      (asPair (p (e 0))) (asPair (p (e 1)))).card % 2 =
      ((if ∀ i, 0 < pointCoords hp t (e 0) i then 1 else 0) +
       (if ∀ i, 0 < pointCoords hp t (e 1) i then 1 else 0)) % 2 := by
  refine projected_parity (planarBasis hp t) (fun i => (asPair (p (t i))).2)
    (asPair (p (e 0))) (asPair (p (e 1))) ?_
    (endpoint_nonzero hp t e hdisj 0) (endpoint_nonzero hp t e hdisj 1)
    (crossing_time_distinct hp t e hdisj)
  intro r hr
  rw [← along_eq]
  exact hAvoid r hr

end ProjectedLinkingGeometry

namespace ProjectedCrossingOperations

open TetrahedronCrossing ProjectedLinkingGeneric ProjectedLinkingGeometry
open scoped BigOperators

variable {E : Type} [AddCommGroup E] [Module ℝ E]

private theorem interpolate_reverse (a b t : ℝ) : interpolate a b (1 - t) = interpolate b a t := by
  unfold interpolate
  ring

private theorem complement_unit {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : 1 - t ∈ Set.Ioo 0 1 :=
  ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩

theorem over_reverse_left (a b c d : E × ℝ) :
    aboveCrossing a b c d ↔ aboveCrossing b a c d := by
  have reverse (x y : E × ℝ) (h : aboveCrossing x y c d) : aboveCrossing y x c d := by
    obtain ⟨s, hs, t, ht, hxy, hz⟩ := h
    refine ⟨1 - s, complement_unit hs, t, ht, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply_one_sub]
      exact hxy
    · rw [interpolate_reverse]
      exact hz
  exact ⟨reverse a b, reverse b a⟩

theorem over_reverse_right (a b c d : E × ℝ) :
    aboveCrossing a b c d ↔ aboveCrossing a b d c := by
  have reverse (x y : E × ℝ) (h : aboveCrossing a b x y) : aboveCrossing a b y x := by
    obtain ⟨s, hs, t, ht, hxy, hz⟩ := h
    refine ⟨s, hs, 1 - t, complement_unit ht, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply_one_sub]
      exact hxy
    · rw [interpolate_reverse]
      exact hz
  exact ⟨reverse c d, reverse d c⟩

private def PlanarMeet (a b c d : E) : Prop :=
  ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    AffineMap.lineMap a b s = AffineMap.lineMap c d t

private noncomputable def indicator (P : Prop) : ZMod 2 := by
  classical
  exact if P then 1 else 0

private theorem crossing_unique {a b c d : E} (hab : a ≠ b)
    (hc : c ∉ affineSpan ℝ ({a, b} : Set E)) {s t u v : ℝ}
    (h1 : AffineMap.lineMap a b s = AffineMap.lineMap c d t)
    (h2 : AffineMap.lineMap a b u = AffineMap.lineMap c d v) : s = u ∧ t = v := by
  by_cases h : t = v
  · exact ⟨(AffineMap.lineMap_injective ℝ hab) (h1.trans (h ▸ h2.symm)), h⟩
  · let q := crossingTime t v
    have hq : AffineMap.lineMap t v q = 0 := by
      rw [AffineMap.lineMap_apply_ring]
      change interpolate t v q = 0
      rw [factor h]
      change (t - v) * (q - q) = 0
      rw [sub_self, mul_zero]
    have hp := (AffineMap.lineMap c d).apply_lineMap t v q
    rw [hq, AffineMap.lineMap_apply_zero, ← h1, ← h2] at hp
    have hc' : AffineMap.lineMap (AffineMap.lineMap a b s) (AffineMap.lineMap a b u) q ∈
        affineSpan ℝ ({a, b} : Set E) :=
      AffineMap.lineMap_mem _ (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
        (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
    exact False.elim (hc (hp.symm ▸ hc'))

private theorem common_projection_count {a b c d : E × ℝ} (hab : a.1 ≠ b.1)
    (hc : c.1 ∉ affineSpan ℝ ({a.1, b.1} : Set E))
    (hspace : Disjoint (affineSpan ℝ ({a, b} : Set (E × ℝ)) : Set (E × ℝ))
      (affineSpan ℝ ({c, d} : Set (E × ℝ)) : Set (E × ℝ))) :
    indicator (aboveCrossing a b c d) + indicator (aboveCrossing c d a b) =
      indicator (PlanarMeet a.1 b.1 c.1 d.1) := by
  classical
  by_cases hm : PlanarMeet a.1 b.1 c.1 d.1
  · have hm' := hm
    obtain ⟨s, hs, t, ht, hxy⟩ := hm'
    have hne : interpolate a.2 b.2 s ≠ interpolate c.2 d.2 t := by
      intro hEq
      have hPoint : AffineMap.lineMap a b s = AffineMap.lineMap c d t := by
        apply Prod.ext
        · rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
          change (1 - s) • a.1 + s • b.1 = (1 - t) • c.1 + t • d.1
          simpa only [AffineMap.lineMap_apply_module] using hxy
        · rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
          exact hEq
      have hp : AffineMap.lineMap a b s ∈ affineSpan ℝ ({c, d} : Set (E × ℝ)) :=
        hPoint ▸ AffineMap.lineMap_mem_affineSpan_pair t c d
      exact Set.disjoint_left.mp hspace (AffineMap.lineMap_mem_affineSpan_pair s a b) hp
    rcases lt_or_gt_of_ne hne with h | h
    · have had : aboveCrossing c d a b := ⟨t, ht, s, hs, hxy.symm, h⟩
      have hnad : ¬ aboveCrossing a b c d := by
        rintro ⟨u, _, v, _, hxy', hlt⟩
        obtain ⟨rfl, rfl⟩ := crossing_unique hab hc hxy hxy'
        exact not_lt_of_gt h hlt
      simp [indicator, hm, had, hnad]
    · have had : aboveCrossing a b c d := ⟨s, hs, t, ht, hxy, h⟩
      have hnad : ¬ aboveCrossing c d a b := by
        rintro ⟨v, _, u, _, hxy', hlt⟩
        obtain ⟨rfl, rfl⟩ := crossing_unique hab hc hxy hxy'.symm
        exact not_lt_of_gt h hlt
      simp [indicator, hm, had, hnad]
  · have habove : ¬ aboveCrossing a b c d := fun ⟨s, hs, t, ht, h, _⟩ => hm ⟨s, hs, t, ht, h⟩
    have hbelow : ¬ aboveCrossing c d a b := fun ⟨t, ht, s, hs, h, _⟩ => hm ⟨s, hs, t, ht, h.symm⟩
    simp [indicator, hm, habove, hbelow]

private theorem lift_detects_planar (a b c d : E) :
    aboveCrossing (a, (1 : ℝ)) (b, 1) (c, 0) (d, 0) ↔ PlanarMeet a b c d := by
  constructor
  · rintro ⟨s, hs, t, ht, hxy, _⟩
    exact ⟨s, hs, t, ht, hxy⟩
  · rintro ⟨s, hs, t, ht, hxy⟩
    refine ⟨s, hs, t, ht, hxy, ?_⟩
    change interpolate 0 0 t < interpolate 1 1 s
    simp [interpolate] <;> linarith

omit [AddCommGroup E] [Module ℝ E] in
private theorem span_range_pair (f : Fin 2 → E) : Set.range f = ({f 0, f 1} : Set E) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    have hi : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    rcases hi with rfl | rfl <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private theorem common_projection_count_generic {α : Type} {p : α → Point} (hp : Generic p)
    (e f : Fin 2 ↪ α) (hdisj : Disjoint (Set.range e) (Set.range f)) :
    let a := asPair (p (e 0))
    let b := asPair (p (e 1))
    let c := asPair (p (f 0))
    let d := asPair (p (f 1))
    indicator (aboveCrossing a b c d) + indicator (aboveCrossing c d a b) =
      indicator (PlanarMeet a.1 b.1 c.1 d.1) := by
  intro a b c d
  have hplanar := planar_spans_disjoint hp size21 e (vertex (f 0))
    (hdisj.mono_right (vertex_subset f 0))
  have hspatial := spatial_spans_disjoint hp size22 e f hdisj
  rw [span_range_pair, span_range_pair] at hspatial
  have hab : a.1 ≠ b.1 := by
    have hdisj' : Disjoint (Set.range (vertex (e 0))) (Set.range (vertex (e 1))) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨i, rfl⟩ ⟨j, h⟩
      exact (by decide : (1 : Fin 2) ≠ 0) (e.injective h)
    let eqv : Fin 2 ≃ Unit ⊕ Unit := (Fintype.equivFinOfCardEq (by simp)).symm
    have hlin := affineIndependent_prefix_equiv hp 1 eqv
      (disjointEmbedding (vertex (e 0)) (vertex (e 1)) hdisj')
    intro he
    have h := hlin.injective (a₁ := Sum.inl ()) (a₂ := Sum.inr ()) (by
      funext i
      let k : Fin 2 := Fin.castLE (by decide : (1 : Fin 4).val ≤ 2) i
      change (a.1 : Fin 2 → ℝ) k = b.1 k
      rw [he])
    cases h
  have hc : c.1 ∉ affineSpan ℝ ({a.1, b.1} : Set (Fin 2 → ℝ)) := by
    rw [span_range_pair] at hplanar
    intro hm
    exact Set.disjoint_left.mp hplanar hm (mem_affineSpan _ ⟨(), rfl⟩)
  exact common_projection_count hab hc hspatial

private theorem flat_projection_parity {α : Type} {p : α → Point} (hp : Generic p)
    (t : Fin 3 ↪ α) (e : Fin 2 ↪ α) (hdisj : Disjoint (Set.range t) (Set.range e)) :
    let b := planarBasis hp t
    let x : (Fin 2 → ℝ) × ℝ := ((asPair (p (e 0))).1, 0)
    let y : (Fin 2 → ℝ) × ℝ := ((asPair (p (e 1))).1, 0)
    (projectedCrossings b (fun _ => 1) x y).card % 2 =
      ((if ∀ i, 0 < b.coord i x.1 then 1 else 0) +
       (if ∀ i, 0 < b.coord i y.1 then 1 else 0)) % 2 := by
  intro b x y
  let H (_ : Fin 3) : ℝ := 1
  let u := projectedCoords b H x
  let v := projectedCoords b H y
  have hzero (z : Fin 2 → ℝ) : projectedCoords b H (z, 0) 0 = 1 := by
    change triangleHeight b H z - 0 = 1
    rw [sub_zero, triangleHeight]
    simpa [H] using b.sum_coord_apply_eq_one z
  have hu0 : u 0 = 1 := hzero _
  have hv0 : v 0 = 1 := hzero _
  have hu (i : Fin 4) : u i ≠ 0 := by
    cases i using Fin.cases with
    | zero => rw [hu0]; exact one_ne_zero
    | succ j => exact endpoint_nonzero hp t e hdisj 0 j.succ
  have hv (i : Fin 4) : v i ≠ 0 := by
    cases i using Fin.cases with
    | zero => rw [hv0]; exact one_ne_zero
    | succ j => exact endpoint_nonzero hp t e hdisj 1 j.succ
  have hNoSwitch : ¬ (classify (u 0) (v 0)).switches := by
    rw [hu0, hv0]
    simp [classify, SignChange.switches]
  have hDistinct (i j : Fin 4) (hij : i ≠ j)
      (hi : (classify (u i) (v i)).switches) (hj : (classify (u j) (v j)).switches) :
      crossingTime (u i) (v i) ≠ crossingTime (u j) (v j) := by
    cases i using Fin.cases with
    | zero => exact (hNoSwitch hi).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (hNoSwitch hj).elim
      | succ j => exact crossing_time_distinct hp t e hdisj i.succ j.succ hij hi hj
  have hAvoid (r : ℝ) (_hr : r ∈ Set.Ioo (0 : ℝ) 1) :
      (AffineMap.lineMap x.1 y.1 r, interpolate x.2 y.2 r) ∉
        convexHull ℝ (Set.range (fun i => (b i, H i))) := by
    have hconv : Convex ℝ {z : (Fin 2 → ℝ) × ℝ | z.2 = 1} := by
      intro z hz w hw a c _ha _hc hac
      change z.2 = 1 at hz
      change w.2 = 1 at hw
      change a * z.2 + c * w.2 = 1
      simpa [hz, hw] using hac
    have incl : Set.range (fun i => (b i, H i)) ⊆ {z : (Fin 2 → ℝ) × ℝ | z.2 = 1} := by
      rintro _ ⟨i, rfl⟩
      rfl
    intro hm
    have hz := convexHull_min incl hconv hm
    change interpolate 0 0 r = 1 at hz
    simp [interpolate] at hz
  have hu' : (∀ i, 0 < u i) ↔ ∀ j, 0 < b.coord j x.1 := by
    constructor
    · exact fun h j => h j.succ
    · intro h i
      cases i using Fin.cases with
      | zero => rw [hu0]; exact zero_lt_one
      | succ j => exact h j
  have hv' : (∀ i, 0 < v i) ↔ ∀ j, 0 < b.coord j y.1 := by
    constructor
    · exact fun h j => h j.succ
    · intro h i
      cases i using Fin.cases with
      | zero => rw [hv0]; exact zero_lt_one
      | succ j => exact h j
  have hp := projected_parity b H x y hAvoid hu hv hDistinct
  change (projectedCrossings b H x y).card % 2 =
    ((if ∀ i, 0 < u i then 1 else 0) + (if ∀ i, 0 < v i then 1 else 0)) % 2 at hp
  simpa only [hu', hv'] using hp

private theorem cast_face_count (b : AffineBasis (Fin 3) ℝ E) (H : Fin 3 → ℝ)
    (x y : E × ℝ) :
    ((projectedCrossings b H x y).card : ZMod 2) =
      ∑ i : Fin 3, indicator (aboveCrossing (b (i.succAbove 0), H (i.succAbove 0))
        (b (i.succAbove 1), H (i.succAbove 1)) x y) := by
  classical
  unfold projectedCrossings
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold indicator
  split <;> simp_all

private theorem cast_mod_two {n : ℕ} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : n % 2 = ((if P then 1 else 0) + (if Q then 1 else 0)) % 2) :
    (n : ZMod 2) = indicator P + indicator Q := by
  have h' := (ZMod.natCast_eq_natCast_iff' n _ 2).2 h
  have htwo : (1 : ZMod 2) + 1 = 2 := by decide
  by_cases hp : P <;> by_cases hq : Q <;> simpa [indicator, hp, hq, Nat.cast_add, htwo] using h'

private noncomputable def crossingWeight {α : Type} (p : α → Point) (e f : α × α) : ZMod 2 :=
  indicator (aboveCrossing (asPair (p e.1)) (asPair (p e.2)) (asPair (p f.1)) (asPair (p f.2)))

private theorem over_symm_left {α : Type} (p : α → Point) (a b : α) (e : α × α) :
    crossingWeight p (a, b) e = crossingWeight p (b, a) e := by
  unfold crossingWeight
  rw [over_reverse_left (asPair (p a)) (asPair (p b))]

private theorem over_symm_right {α : Type} (p : α → Point) (a b : α) (e : α × α) :
    crossingWeight p e (a, b) = crossingWeight p e (b, a) := by
  unfold crossingWeight
  rw [over_reverse_right (asPair (p e.1)) (asPair (p e.2)) (asPair (p a)) (asPair (p b))]

private theorem sum_three_faces {V : Type} (g : V → V → ZMod 2)
    (hg : ∀ a b, g a b = g b a) (t : Fin 3 → V) :
    (∑ i : Fin 3, g (t (i.succAbove 0)) (t (i.succAbove 1))) =
      g (t 0) (t 1) + g (t 1) (t 2) + g (t 2) (t 0) := by
  rw [Fin.sum_univ_three]
  rw [show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide,
    hg (t 0) (t 2)]
  simp only [add_comm, add_left_comm, add_assoc]

private theorem actual_triangle_parity {α : Type} {p : α → Point} (hp : Generic p)
    (t : Fin 3 ↪ α) (e : Fin 2 ↪ α) (hdisj : Disjoint (Set.range t) (Set.range e))
    (hAvoid : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Along (p := p) e r ∉ convexHull ℝ (Set.range fun i => asPair (p (t i)))) :
    let g (a b : α) := crossingWeight p (a, b) (e 0, e 1)
    g (t 0) (t 1) + g (t 1) (t 2) + g (t 2) (t 0) =
      indicator (∀ i, 0 < pointCoords hp t (e 0) i) +
      indicator (∀ i, 0 < pointCoords hp t (e 1) i) := by
  intro g
  have h := cast_mod_two (projected_parity_generic hp t e hdisj hAvoid)
  rw [cast_face_count] at h
  change (∑ i : Fin 3, g (t (i.succAbove 0)) (t (i.succAbove 1))) = _ at h
  rwa [sum_three_faces g (fun a b => over_symm_left p a b _) t] at h

private theorem projection_triangle_parity {α : Type} {p : α → Point} (hp : Generic p)
    (t : Fin 3 ↪ α) (e : Fin 2 ↪ α) (hdisj : Disjoint (Set.range t) (Set.range e)) :
    let g (a b : α) := ProjectedLinkingChains.projection (crossingWeight p) (a, b) (e 0, e 1)
    g (t 0) (t 1) + g (t 1) (t 2) + g (t 2) (t 0) =
      indicator (∀ i, 0 < (planarBasis hp t).coord i (asPair (p (e 0))).1) +
      indicator (∀ i, 0 < (planarBasis hp t).coord i (asPair (p (e 1))).1) := by
  intro g
  have h := cast_mod_two (flat_projection_parity hp t e hdisj)
  rw [cast_face_count] at h
  have hterm (i : Fin 3) :
      indicator (aboveCrossing ((planarBasis hp t) (i.succAbove 0), 1)
        ((planarBasis hp t) (i.succAbove 1), 1)
        ((asPair (p (e 0))).1, 0) ((asPair (p (e 1))).1, 0)) =
      g (t (i.succAbove 0)) (t (i.succAbove 1)) := by
    rw [lift_detects_planar]
    have hd : Disjoint (Set.range (face t i)) (Set.range e) := hdisj.mono_left (face_subset t i)
    exact (common_projection_count_generic hp (face t i) e hd).symm
  simp_rw [hterm] at h
  have hgsym (a b : α) : g a b = g b a := by
    unfold g ProjectedLinkingChains.projection
    rw [over_symm_left p a b, over_symm_right p a b]
  rwa [sum_three_faces g hgsym t] at h

end ProjectedCrossingOperations

namespace ProjectedLinkingMesh

open scoped BigOperators

abbrev Parity := ZMod 2

private theorem add_self_zero (x : Parity) : x + x = 0 := by
  have ht : (2 : Parity) = 0 := by decide
  rw [← two_mul, ht, zero_mul]

private theorem eq_of_add_zero {x y : Parity} (h : x + y = 0) : x = y := by
  calc
    x = x + (y + y) := by rw [add_self_zero, add_zero]
    _ = (x + y) + y := (add_assoc _ _ _).symm
    _ = y := by rw [h, zero_add]

def ringCount {V ι : Type} [Fintype ι] (count : V → V → Parity) (next : Equiv.Perm ι)
    (ring : ι → V) : Parity := ∑ i, count (ring i) (ring (next i))

def triangleCount {V : Type} (count : V → V → Parity) (a b c : V) : Parity :=
  count a b + count b c + count c a

theorem strip_counts {V ι : Type} [Fintype ι] (count : V → V → Parity)
    (sym : ∀ a b, count a b = count b a) (next : Equiv.Perm ι) (r s : ι → V)
    (h₁ : ∀ i, triangleCount count (r i) (r (next i)) (s i) = 0)
    (h₂ : ∀ i, triangleCount count (r (next i)) (s (next i)) (s i) = 0) :
    ringCount count next r = ringCount count next s := by
  have hp (i : ι) :
      count (r i) (r (next i)) + count (s i) (s (next i)) +
        (count (r i) (s i) + count (r (next i)) (s (next i))) = 0 := by
    have hh : triangleCount count (r i) (r (next i)) (s i) +
        triangleCount count (r (next i)) (s (next i)) (s i) = 0 := by rw [h₁, h₂, add_zero]
    rw [triangleCount, triangleCount, sym (s i) (r i), sym (s (next i)) (s i),
      sym (s i) (r (next i))] at hh
    calc
      _ = (count (r i) (r (next i)) + count (s i) (s (next i)) +
          (count (r i) (s i) + count (r (next i)) (s (next i)))) +
          (count (r (next i)) (s i) + count (r (next i)) (s i)) := by rw [add_self_zero, add_zero]
      _ = _ := by convert hh using 1 <;> ac_rfl
  have h := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp next (fun i => count (r i) (s i)), add_self_zero, add_zero] at h
  exact eq_of_add_zero h

theorem cap_zero {V ι : Type} [Fintype ι] (count : V → V → Parity)
    (sym : ∀ a b, count a b = count b a) (next : Equiv.Perm ι) (r : ι → V) (apex : V)
    (h : ∀ i, triangleCount count (r i) (r (next i)) apex = 0) : ringCount count next r = 0 := by
  have hp (i : ι) := h i
  simp only [triangleCount, sym apex (r _)] at hp
  have hz := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => hp i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Equiv.sum_comp next (fun i => count (r i) apex)] at hz
  change (ringCount count next r + ∑ i, count (r i) apex) + ∑ i, count (r i) apex = 0 at hz
  simpa only [add_assoc, add_self_zero, add_zero] using hz

theorem filled_ring_zero {V ι : Type} [Fintype ι] (count : V → V → Parity)
    (sym : ∀ a b, count a b = count b a) (next : Equiv.Perm ι)
    (ring : ℕ → ι → V) (n : ℕ) (apex : V)
    (h₁ : ∀ k < n, ∀ i,
      triangleCount count (ring k i) (ring k (next i)) (ring (k + 1) i) = 0)
    (h₂ : ∀ k < n, ∀ i,
      triangleCount count (ring k (next i)) (ring (k + 1) (next i)) (ring (k + 1) i) = 0)
    (hcap : ∀ i, triangleCount count (ring n i) (ring n (next i)) apex = 0) :
    ringCount count next (ring 0) = 0 := by
  have hi (k : ℕ) (hk : k ≤ n) : ringCount count next (ring 0) = ringCount count next (ring k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (ih (by omega)).trans (strip_counts count sym next _ _ (h₁ k (by omega)) (h₂ k (by omega)))
  exact (hi n le_rfl).trans (cap_zero count sym next _ apex hcap)

end ProjectedLinkingMesh

namespace ProjectedLinkingLoops

open TetrahedronCrossing ProjectedLinkingGeneric ProjectedLinkingGeometry
open ProjectedLinkingChains ProjectedCrossingOperations

private def edgeEmbedding {V : Type} (e : V × V) (hne : e.1 ≠ e.2) : Fin 2 ↪ V where
  toFun := Fin.cases e.1 (fun _ => e.2)
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hne h)
    · exact False.elim (hne h.symm)
    · rfl

private def triangleEmbedding {V : Type} (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Fin 3 ↪ V where
  toFun := Fin.cases a (Fin.cases b (fun _ => c))
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hab h)
    · exact False.elim (hca h.symm)
    · exact False.elim (hab h.symm)
    · rfl
    · exact False.elim (hbc h)
    · exact False.elim (hca h)
    · exact False.elim (hbc h.symm)
    · rfl

private theorem edgeEmbedding_zero {V : Type} (e : V × V) (hne : e.1 ≠ e.2) :
    edgeEmbedding e hne 0 = e.1 := rfl

private theorem edgeEmbedding_one {V : Type} (e : V × V) (hne : e.1 ≠ e.2) :
    edgeEmbedding e hne 1 = e.2 := rfl

private theorem triangle_at_zero {V : Type} (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    triangleEmbedding a b c hab hbc hca 0 = a := rfl

private theorem triangle_at_one {V : Type} (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    triangleEmbedding a b c hab hbc hca 1 = b := rfl

private theorem triangle_at_two {V : Type} (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    triangleEmbedding a b c hab hbc hca 2 = c := rfl

private theorem edgeEmbedding_range {V : Type} (e : V × V) (hne : e.1 ≠ e.2) :
    Set.range (edgeEmbedding e hne) = {e.1, e.2} := by
  rw [span_range_pair]
  rfl

private theorem triangleEmbedding_range {V : Type} (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Set.range (triangleEmbedding a b c hab hbc hca) = {a, b, c} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [triangle_at_zero, triangle_at_one, triangle_at_two]
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private def triangleBoundary {V : Type} (t : Fin 3 ↪ V) : Chain V :=
  [(t 0, t 1), (t 1, t 2), (t 2, t 0)]

private theorem triangle_projection_zero {α : Type} {p : α → Point} (hp : Generic p)
    (t : Fin 3 ↪ α) {S : Chain α} (hc : Closed S)
    (he : ∀ e ∈ S, e.1 ≠ e.2 ∧ Disjoint (Set.range t) ({e.1, e.2} : Set α)) :
    link (projection (crossingWeight p)) (triangleBoundary t) S = 0 := by
  apply link_zero_from_endpoint_parity _ _ hc
    (fun a => indicator (∀ i, 0 < (planarBasis hp t).coord i (asPair (p a)).1))
  intro e hmem
  obtain ⟨hne, hdisj⟩ := he e hmem
  let f := edgeEmbedding e hne
  have hdisj' : Disjoint (Set.range t) (Set.range f) := by rwa [edgeEmbedding_range]
  have h := projection_triangle_parity hp t f hdisj'
  simpa only [triangleBoundary, tally_cons, tally_nil, add_zero, add_assoc,
    f, edgeEmbedding_zero, edgeEmbedding_one, Prod.mk.eta] using h

private theorem triangle_spatial_zero {α : Type} {p : α → Point} (hp : Generic p)
    (t : Fin 3 ↪ α) {S : Chain α} (hc : Closed S)
    (he : ∀ e ∈ S, e.1 ≠ e.2 ∧ Disjoint (Set.range t) ({e.1, e.2} : Set α) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        AffineMap.lineMap (asPair (p e.1)) (asPair (p e.2)) r ∉
          convexHull ℝ (Set.range fun i => asPair (p (t i)))) :
    link (crossingWeight p) (triangleBoundary t) S = 0 := by
  apply link_zero_from_endpoint_parity _ _ hc (fun a => indicator (∀ i, 0 < pointCoords hp t a i))
  intro e hmem
  obtain ⟨hne, hdisj, hAvoid⟩ := he e hmem
  let f := edgeEmbedding e hne
  have hdisj' : Disjoint (Set.range t) (Set.range f) := by rwa [edgeEmbedding_range]
  have h := actual_triangle_parity hp t f hdisj' hAvoid
  simpa only [triangleBoundary, tally_cons, tally_nil, add_zero, add_assoc,
    f, edgeEmbedding_zero, edgeEmbedding_one, Prod.mk.eta] using h

private theorem spatial_link_symmetric {α : Type} {p : α → Point} (hp : Generic p)
    {S T : Chain α} (hS : Closed S) (hT : Closed T) (q : α)
    (hA : ∀ e ∈ S, e.1 ≠ e.2 ∧ q ≠ e.1 ∧ q ≠ e.2)
    (hB : ∀ e ∈ S, ∀ f ∈ T, f.1 ≠ f.2 ∧ Disjoint ({q, e.1, e.2} : Set α) {f.1, f.2}) :
    link (crossingWeight p) S T = link (crossingWeight p) T S := by
  apply link_symmetry_via_cone _ q hS
  intro e he
  obtain ⟨heN, hqa, hqb⟩ := hA e he
  let t := triangleEmbedding q e.1 e.2 hqa heN hqb.symm
  have hzero := triangle_projection_zero hp t hT (fun f hf => by
    unfold t
    rw [triangleEmbedding_range]
    exact hB e he f hf)
  let weight (e : α × α) := tally (projection (crossingWeight p) e) T
  have hswap : weight (e.2, q) = weight (q, e.2) := by
    apply tally_congr
    intro f _
    unfold projection
    rw [over_symm_left p e.2 q, over_symm_right p e.2 q]
  change weight (q, e.1) + (weight e + (weight (e.2, q) + 0)) = 0 at hzero
  rw [hswap, add_zero, add_left_comm] at hzero
  simpa only [link, tally_cons, tally_nil, add_zero] using hzero

end ProjectedLinkingLoops

namespace MomentCurveProjection

open TetrahedronCrossing

private def momentPoint (a : ℝ) : (Fin 2 → ℝ) × ℝ :=
  (fun i => if i = 0 then a else a ^ 2, a ^ 3)

private theorem chord_y (a b s : ℝ) :
    interpolate (a ^ 2) (b ^ 2) s = (a + b) * interpolate a b s - a * b := by
  unfold interpolate
  ring

private theorem chord_z (a b s : ℝ) :
    interpolate (a ^ 3) (b ^ 3) s =
      (a + b) * interpolate (a ^ 2) (b ^ 2) s - a * b * interpolate a b s := by
  unfold interpolate
  ring

private theorem chord_plane_y (a b s : ℝ) (x : Fin 2) :
    AffineMap.lineMap (momentPoint a).1 (momentPoint b).1 s x =
      if x = 0 then interpolate a b s else interpolate (a ^ 2) (b ^ 2) s := by
  by_cases h : x = 0 <;> simp [momentPoint, AffineMap.lineMap_apply_module, interpolate, h]

private theorem height_difference (a b c d s t : ℝ)
    (hx : interpolate a b s = interpolate c d t)
    (hy : interpolate (a ^ 2) (b ^ 2) s = interpolate (c ^ 2) (d ^ 2) t) :
    interpolate (c ^ 3) (d ^ 3) t - interpolate (a ^ 3) (b ^ 3) s =
      t * (d - c) * ((d - a) * (d - b)) := by
  have hzero : (1 - t) * ((c - a) * (c - b)) + t * ((d - a) * (d - b)) = 0 := by
    calc
      _ = interpolate (c ^ 2) (d ^ 2) t - (a + b) * interpolate c d t + a * b := by
        unfold interpolate
        ring
      _ = 0 := by rw [← hx, ← hy, chord_y]; ring
  calc
    _ = (1 - t) * c * ((c - a) * (c - b)) + t * d * ((d - a) * (d - b)) := by
      rw [chord_z a b s, hx, hy]
      unfold interpolate
      ring
    _ = _ := by
      have hh := congrArg (fun q : ℝ => c * q) hzero
      nlinarith [hh]

private theorem moment_above (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    aboveCrossing (momentPoint a) (momentPoint b) (momentPoint c) (momentPoint d) ↔
      c < a ∧ a < d ∧ d < b := by
  constructor
  · rintro ⟨s, hs, t, ht, hxy, hz⟩
    have hx : interpolate a b s = interpolate c d t := by
      simpa only [chord_plane_y, eq_self, if_true] using congrFun hxy (0 : Fin 2)
    have hy : interpolate (a ^ 2) (b ^ 2) s = interpolate (c ^ 2) (d ^ 2) t := by
      simpa only [chord_plane_y, if_neg (by decide : (1 : Fin 2) ≠ 0)] using congrFun hxy (1 : Fin 2)
    change interpolate (c ^ 3) (d ^ 3) t < interpolate (a ^ 3) (b ^ 3) s at hz
    have hdif := height_difference a b c d s t hx hy
    have hdneg : (d - a) * (d - b) < 0 := by
      have hprod : t * (d - c) * ((d - a) * (d - b)) < 0 := by linarith
      by_contra! h
      exact not_lt_of_ge (mul_nonneg (mul_pos ht.1 (sub_pos.mpr hcd)).le h) hprod
    have had : a < d := by
      rcases mul_neg_iff.mp hdneg with h | h <;> linarith [h.1, h.2]
    have hdb : d < b := by
      rcases mul_neg_iff.mp hdneg with h | h <;> linarith [h.1, h.2]
    have hcpos : 0 < (c - a) * (c - b) := by
      have he : (1 - t) * ((c - a) * (c - b)) + t * ((d - a) * (d - b)) = 0 := by
        calc
          _ = interpolate (c ^ 2) (d ^ 2) t - (a + b) * interpolate c d t + a * b := by
            unfold interpolate
            ring
          _ = 0 := by rw [← hx, ← hy, chord_y]; ring
      have hleft : 0 < (1 - t) * ((c - a) * (c - b)) := by
        linarith [mul_neg_of_pos_of_neg ht.1 hdneg]
      exact (mul_pos_iff_of_pos_left (sub_pos.mpr ht.2)).mp hleft
    have hca : c < a := by
      rcases mul_pos_iff.mp hcpos with h | h <;> linarith [h.1, h.2]
    exact ⟨hca, had, hdb⟩
  · rintro ⟨hca, had, hdb⟩
    let h (x : ℝ) := (x - a) * (x - b)
    have hc : 0 < h c := mul_pos_of_neg_of_neg (sub_neg.mpr hca) (sub_neg.mpr (by linarith))
    have hd : h d < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr had) (sub_neg.mpr hdb)
    let t := crossingTime (h c) (h d)
    have ht : t ∈ Set.Ioo 0 1 :=
      crossingTime_mem (ne_of_gt hc) (ne_of_lt hd) (by
        simp [classify, hc, not_lt_of_gt hd, SignChange.switches])
    have hz : interpolate (h c) (h d) t = 0 := by
      rw [factor (by linarith : h c ≠ h d)]
      change (h c - h d) * (t - t) = 0
      rw [sub_self, mul_zero]
    let x := interpolate c d t
    let diff (q : ℝ) := (a + b - c - d) * q - a * b + c * d
    have hx : diff x = 0 := by
      calc
        _ = -interpolate (h c) (h d) t := by
          unfold diff x h interpolate
          ring
        _ = 0 := by simp [hz]
    have hA : diff a < 0 := by
      have hId : diff a = (a - c) * (a - d) := by unfold diff; ring
      rw [hId]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hca) (sub_neg.mpr had)
    have hB : 0 < diff b := by
      have hId : diff b = (b - c) * (b - d) := by unfold diff; ring
      rw [hId]
      exact mul_pos (sub_pos.mpr (by linarith : c < b)) (sub_pos.mpr hdb)
    have mono : StrictMono diff := by
      intro u v huv
      unfold diff
      linarith [mul_lt_mul_of_pos_left huv (by linarith : 0 < a + b - c - d)]
    have hax : a < x := mono.lt_iff_lt.mp (by rwa [hx])
    have hxb : x < b := mono.lt_iff_lt.mp (by rwa [hx])
    let s := (x - a) / (b - a)
    have hs : s ∈ Set.Ioo 0 1 :=
      ⟨div_pos (sub_pos.mpr hax) (sub_pos.mpr hab),
        (div_lt_iff₀ (sub_pos.mpr hab)).2 (by linarith)⟩
    have hxs : interpolate a b s = interpolate c d t := by
      change interpolate a b s = x
      unfold interpolate s
      field_simp [ne_of_gt (sub_pos.mpr hab)]
      <;> ring
    have hys : interpolate (a ^ 2) (b ^ 2) s = interpolate (c ^ 2) (d ^ 2) t := by
      rw [chord_y, chord_y, hxs]
      change (a + b) * x - a * b = (c + d) * x - c * d
      unfold diff at hx
      linarith
    refine ⟨s, hs, t, ht, ?_, ?_⟩
    · funext i
      simp only [chord_plane_y]
      split <;> assumption
    · change interpolate (c ^ 3) (d ^ 3) t < interpolate (a ^ 3) (b ^ 3) s
      have hp := mul_neg_of_pos_of_neg (mul_pos ht.1 (sub_pos.mpr hcd)) hd
      have he := height_difference a b c d s t hxs hys
      linarith

end MomentCurveProjection

namespace TournamentLinking

open scoped BigOperators

inductive Edge
  | ab (a b : Fin 3)
  | ac (a : Fin 3) (c : Fin 2)
  | bc (b : Fin 3) (c : Fin 2)
  deriving DecidableEq, Fintype

private structure TrianglePair where
  a₀ : Fin 3
  b₀ : Fin 3
  a₁ : Fin 3
  b₁ : Fin 3
  deriving DecidableEq, Fintype

private def trianglePairs : Finset TrianglePair :=
  Finset.univ.filter fun p => p.a₀ ≠ p.a₁ ∧ p.b₀ ≠ p.b₁

private def TrianglePair.onFirst (p : TrianglePair) : Edge → Bool
  | .ab a b => a == p.a₀ && b == p.b₀
  | .ac a c => a == p.a₀ && c == 0
  | .bc b c => b == p.b₀ && c == 0

private def TrianglePair.onSecond (p : TrianglePair) : Edge → Bool
  | .ab a b => a == p.a₁ && b == p.b₁
  | .ac a c => a == p.a₁ && c == 1
  | .bc b c => b == p.b₁ && c == 1

private def pairedCount (e f : Edge) : ℕ :=
  (trianglePairs.filter fun p =>
    (p.onFirst e && p.onSecond f) || (p.onFirst f && p.onSecond e)).card

set_option maxHeartbeats 1800000 in
private def incidence_certificate : ∀ e f, pairedCount e f % 2 = 0 := by
  decide

private theorem edge_pair_incidence (e f : Edge) : pairedCount e f % 2 = 0 :=
  incidence_certificate e f

private theorem reference_intersection_count :
    (trianglePairs.filter fun p => p.a₀ < p.a₁ ∧ p.b₀ < p.b₁).card = 9 := by
  decide

private def Edge.momentLabels : Edge → ℕ × ℕ
  | .ab a b => (a.val, 3 + b.val)
  | .ac a c => (a.val, 6 + c.val)
  | .bc b c => (3 + b.val, 6 + c.val)

private def refAbove (e f : Edge) : Bool :=
  let (a, b) := e.momentLabels
  let (c, d) := f.momentLabels
  decide (c < a ∧ a < d ∧ d < b)

private def referenceCount : ℕ :=
  ∑ p ∈ trianglePairs, ((Finset.univ : Finset (Edge × Edge)).filter fun ef =>
    p.onFirst ef.1 && p.onSecond ef.2 && refAbove ef.1 ef.2).card

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private def reference_above_count : referenceCount = 45 := by
  decide

end TournamentLinking

namespace TournamentLinking

open scoped BigOperators

private def firstEdges (p : TrianglePair) : Finset Edge := Finset.univ.filter fun e => p.onFirst e = true
private def secondEdges (p : TrianglePair) : Finset Edge := Finset.univ.filter fun e => p.onSecond e = true

private theorem paired_edges_disjoint : ∀ p, p ∈ trianglePairs →
    Disjoint (firstEdges p) (secondEdges p) := by decide

private def coupled (p : TrianglePair) (e f : Edge) : Prop :=
  (e ∈ firstEdges p ∧ f ∈ secondEdges p) ∨ (e ∈ secondEdges p ∧ f ∈ firstEdges p)

local instance (p : TrianglePair) (e f : Edge) : Decidable (coupled p e f) := by
  unfold coupled
  infer_instance

private theorem coupled_count (e f : Edge) : (trianglePairs.filter (coupled · e f)).card = pairedCount e f := by
  unfold pairedCount
  congr 1
  ext p
  simp [coupled, firstEdges, secondEdges, and_comm, or_comm]

private theorem zero_double (x : ZMod 2) : x + x = 0 := by
  have htw : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, htw, zero_mul]

private theorem eq_of_mod_two_add_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  calc
    x = x + (y + y) := by rw [zero_double, add_zero]
    _ = (x + y) + y := (add_assoc _ _ _).symm
    _ = y := by rw [h, zero_add]

private def diagramSum {X : Type} (cross : X → X → ZMod 2) (paths : Edge → X)
    (A B : Finset Edge) : ZMod 2 := ∑ a ∈ A, ∑ b ∈ B, cross (paths a) (paths b)

private theorem change_first {X : Type} (cross : X → X → ZMod 2) (paths : Edge → X)
    (A B : Finset Edge) (e : Edge) (q : X) (hB : e ∉ B) :
    diagramSum cross (Function.update paths e q) A B + diagramSum cross paths A B =
      if e ∈ A then ∑ f ∈ B, (cross q (paths f) + cross (paths e) (paths f)) else 0 := by
  unfold diagramSum
  rw [← Finset.sum_add_distrib]
  have hrow (a : Edge) :
      (∑ b ∈ B, cross (Function.update paths e q a) (Function.update paths e q b)) +
        ∑ b ∈ B, cross (paths a) (paths b) =
          if a = e then ∑ f ∈ B, (cross q (paths f) + cross (paths e) (paths f)) else 0 := by
    rw [← Finset.sum_add_distrib]
    by_cases he : a = e
    · subst a
      simp only [if_true, Function.update_self]
      apply Finset.sum_congr rfl
      intro b hb
      have hn : b ≠ e := fun he => hB (he ▸ hb)
      rw [Function.update_of_ne hn]
    · rw [if_neg he]
      apply Finset.sum_eq_zero
      intro b hb
      have hn : b ≠ e := fun he' => hB (he' ▸ hb)
      rw [Function.update_of_ne he, Function.update_of_ne hn, zero_double]
  simp_rw [hrow]
  simp

private theorem change_pair {X : Type} (cross : X → X → ZMod 2) (paths : Edge → X)
    (p : TrianglePair) (hp : p ∈ trianglePairs) (e : Edge) (q : X)
    (hOld : diagramSum cross paths (firstEdges p) (secondEdges p) =
      diagramSum cross paths (secondEdges p) (firstEdges p))
    (hNew : diagramSum cross (Function.update paths e q) (firstEdges p) (secondEdges p) =
      diagramSum cross (Function.update paths e q) (secondEdges p) (firstEdges p)) :
    diagramSum cross (Function.update paths e q) (firstEdges p) (secondEdges p) +
      diagramSum cross paths (firstEdges p) (secondEdges p) =
        ∑ f : Edge, if coupled p e f then cross q (paths f) + cross (paths e) (paths f) else 0 := by
  by_cases h₁ : e ∈ firstEdges p
  · have h₂ : e ∉ secondEdges p := fun h => (Finset.disjoint_left.mp (paired_edges_disjoint p hp)) h₁ h
    rw [change_first cross paths _ _ e q h₂, if_pos h₁]
    simp only [coupled, h₁, h₂, true_and, false_and, or_false]
    rw [← Finset.sum_filter]
    congr 1
    ext f
    simp
  · by_cases h₂ : e ∈ secondEdges p
    · rw [hNew, hOld, change_first cross paths _ _ e q h₁, if_pos h₂]
      simp only [coupled, h₁, h₂, true_and, false_and, false_or]
      rw [← Finset.sum_filter]
      congr 1
      ext f
      simp
    · rw [change_first cross paths _ _ e q h₂, if_neg h₁]
      simp [coupled, h₁, h₂]

private def total {X : Type} (cross : X → X → ZMod 2) (paths : Edge → X) : ZMod 2 :=
  ∑ p ∈ trianglePairs, diagramSum cross paths (firstEdges p) (secondEdges p)

private theorem change_total {X : Type} (cross : X → X → ZMod 2) (paths : Edge → X) (e : Edge) (q : X)
    (hOld : ∀ p ∈ trianglePairs, diagramSum cross paths (firstEdges p) (secondEdges p) =
      diagramSum cross paths (secondEdges p) (firstEdges p))
    (hNew : ∀ p ∈ trianglePairs,
      diagramSum cross (Function.update paths e q) (firstEdges p) (secondEdges p) =
        diagramSum cross (Function.update paths e q) (secondEdges p) (firstEdges p)) :
    total cross (Function.update paths e q) = total cross paths := by
  apply eq_of_mod_two_add_zero
  unfold total
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ p ∈ trianglePairs, ∑ f : Edge,
        if coupled p e f then cross q (paths f) + cross (paths e) (paths f) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact change_pair cross paths p hp e q (hOld p hp) (hNew p hp)
    _ = ∑ f : Edge, ∑ p ∈ trianglePairs,
        if coupled p e f then cross q (paths f) + cross (paths e) (paths f) else 0 := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro f _
      rw [← Finset.sum_filter]
      have hc : ((trianglePairs.filter (coupled · e f)).card : ZMod 2) = 0 := by
        rw [coupled_count, ← ZMod.natCast_mod (pairedCount e f) 2, edge_pair_incidence, Nat.cast_zero]
      simp [Finset.sum_const, nsmul_eq_mul, hc]

private def mix {X : Type} (original reference : Edge → X) (R : Finset Edge) (e : Edge) : X :=
  if e ∈ R then reference e else original e

private theorem total_invariant {X : Type} (cross : X → X → ZMod 2) (original reference : Edge → X)
    (hsym : ∀ (R : Finset Edge) (p : TrianglePair), p ∈ trianglePairs →
      diagramSum cross (mix original reference R) (firstEdges p) (secondEdges p) =
        diagramSum cross (mix original reference R) (secondEdges p) (firstEdges p)) :
    total cross original = total cross reference := by
  have hm (R : Finset Edge) (e : Edge) : mix original reference (insert e R) =
      Function.update (mix original reference R) e (reference e) := by
    funext f
    by_cases h : f = e <;> simp [mix, Function.update, h]
  have hsteps (R : Finset Edge) : total cross (mix original reference R) = total cross original := by
    induction R using Finset.induction_on with
    | empty =>
      have he : mix original reference ∅ = original := funext fun e => by simp [mix]
      rw [he]
    | insert e R _ ih =>
      rw [hm]
      have h := change_total cross (mix original reference R) e (reference e)
        (hsym R) (fun p hp => by rw [← hm]; exact hsym (insert e R) p hp)
      exact h.trans ih
  have he : mix original reference Finset.univ = reference := funext fun e => by simp [mix]
  rw [← he]
  exact (hsteps Finset.univ).symm

end TournamentLinking

namespace TournamentLinking

open OMA.S_arxiv_2009_06565
open Set
open scoped unitInterval

private def aVertex (i : Fin 3) : Fin 8 := ⟨i.val, by omega⟩
private def bVertex (i : Fin 3) : Fin 8 := ⟨3 + i.val, by omega⟩
private def cVertex (i : Fin 2) : Fin 8 := ⟨6 + i.val, by omega⟩

private def part (i : Fin 8) : Fin 3 := if i.val < 3 then 0 else if i.val < 6 then 1 else 2

private def arc8 (i j : Fin 8) : Prop :=
  if part i = part j then i < j else part j = part i + 1

local instance (i j : Fin 8) : Decidable (arc8 i j) := by
  unfold arc8
  infer_instance

private def directed8 : Tournament 8 where
  arc := arc8
  loopless := by decide
  orientation := by decide

private def triangleVertices (a b : Fin 3) (c : Fin 2) : Fin 3 → Fin 8 :=
  Fin.cases (aVertex a) (Fin.cases (bVertex b) (fun _ => cVertex c))

private theorem triangleVertices_inj : ∀ a b c,
    Function.Injective (triangleVertices a b c) := by decide

private def directedTriangle (a b : Fin 3) (c : Fin 2) : Fin 3 ↪ Fin 8 :=
  ⟨triangleVertices a b c, triangleVertices_inj a b c⟩

private theorem isDirectedTriangle (a b : Fin 3) (c : Fin 2) :
    IsDirectedCycle (k := 0) directed8 (directedTriangle a b c) := by
  revert a b c
  change ∀ (a b : Fin 3) (c : Fin 2) (i : Fin 3),
    arc8 (triangleVertices a b c i) (triangleVertices a b c (i + 1))
  decide

private def TrianglePair.leftCycle (p : TrianglePair) : Fin 3 ↪ Fin 8 := directedTriangle p.a₀ p.b₀ 0
private def TrianglePair.rightCycle (p : TrianglePair) : Fin 3 ↪ Fin 8 := directedTriangle p.a₁ p.b₁ 1

private theorem disjoint_triangle_labels : ∀ p, p ∈ trianglePairs → ∀ v : Fin 8,
    (∃ i : Fin 3, p.leftCycle i = v) → ¬ (∃ j : Fin 3, p.rightCycle j = v) := by decide

private theorem disjoint_cycle_labels (p : TrianglePair) (hp : p ∈ trianglePairs) :
    Disjoint (range p.leftCycle) (range p.rightCycle) :=
  Set.disjoint_left.2 (disjoint_triangle_labels p hp)

private def orientedArc (g : SpatialEmbedding 8) (i j : Fin 8) : Path (g.vertex i) (g.vertex j) :=
  if h : i < j then g.path ⟨(i, j), h⟩ else
  if h' : j < i then (g.path ⟨(j, i), h'⟩).symm else
    by rw [show j = i by omega]

private theorem arc_range (g : SpatialEmbedding 8) (i j : Fin 8) :
    range (orientedArc g i j) = edgeImage g i j := by
  by_cases hi : i < j
  · simp [orientedArc, edgeImage, hi]
  · by_cases hj : j < i
    · simp [orientedArc, edgeImage, hi, hj, Path.symm_range]
    · have he : i = j := by omega
      subst j
      simp [orientedArc, edgeImage, Path.refl_range]

private def cycleParam (g : SpatialEmbedding 8) (c : Fin 3 ↪ Fin 8) (z : Fin 3 × I) : Space :=
  orientedArc g (c z.1) (c (z.1 + 1)) z.2

private theorem cycleParam_continuous (g : SpatialEmbedding 8) (c : Fin 3 ↪ Fin 8) :
    Continuous (cycleParam g c) :=
  continuous_prod_of_discrete_left.2 fun i => (orientedArc g (c i) (c (i + 1))).continuous

private theorem cycleParam_range (g : SpatialEmbedding 8) (c : Fin 3 ↪ Fin 8) :
    range (cycleParam g c) = cycleImage (k := 0) g c := by
  ext x
  simp only [cycleImage, Set.mem_iUnion, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, (arc_range _ _ _).symm ▸ ⟨t, rfl⟩⟩
  · rintro ⟨i, hi⟩
    rw [← arc_range] at hi
    obtain ⟨t, rfl⟩ := hi
    exact ⟨i, t, rfl⟩

private theorem cycleParam_wrap (g : SpatialEmbedding 8) (c : Fin 3 ↪ Fin 8) (i : Fin 3) :
    cycleParam g c (i, 1) = cycleParam g c (i + 1, 0) := by
  simp [cycleParam]

private theorem directed8_separations (h : IsLinkless directed8) :
    ∃ g : SpatialEmbedding 8, ∀ p ∈ trianglePairs,
      BallSeparates (range (cycleParam g p.leftCycle)) (range (cycleParam g p.rightCycle)) ∨
      BallSeparates (range (cycleParam g p.rightCycle)) (range (cycleParam g p.leftCycle)) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun p hp => ?_⟩
  simp only [cycleParam_range]
  exact hg 0 0 p.leftCycle p.rightCycle (isDirectedTriangle _ _ _) (isDirectedTriangle _ _ _)
    (disjoint_cycle_labels p hp)

end TournamentLinking

namespace TournamentLinking

open ProjectedLinkingChains
open scoped BigOperators

private def Edge.start : Edge → Fin 8
  | .ab a _ => aVertex a
  | .ac _ c => cVertex c
  | .bc b _ => bVertex b

private def Edge.finish : Edge → Fin 8
  | .ab _ b => bVertex b
  | .ac a _ => aVertex a
  | .bc _ c => cVertex c

private def triangleEdge (a b : Fin 3) (c : Fin 2) : Fin 3 → Edge :=
  Fin.cases (.ab a b) (Fin.cases (.bc b c) (fun _ => .ac a c))

private theorem triangle_edge_vertices : ∀ a b c i,
    (triangleEdge a b c i).start = directedTriangle a b c i ∧
    (triangleEdge a b c i).finish = directedTriangle a b c (i + 1) := by decide

private theorem edge_neq_ends : ∀ e : Edge, e.start ≠ e.finish := by decide

private abbrev AdmissiblePair := ↥trianglePairs

private inductive SampleLabel (n : ℕ)
  | vertex (i : Fin 8)
  | arc (e : Edge) (j : Fin n)
  | face (p : AdmissiblePair) (k : Fin n) (i : Fin 3) (j : Fin (n + 1))
  | cap (p : AdmissiblePair)
  | reference (i : Fin 8)
  | cone
  deriving DecidableEq, Fintype

private def arcLabel (n : ℕ) (e : Edge) (i : Fin (n + 2)) : SampleLabel n :=
  if h₀ : i.val = 0 then .vertex e.start else
  if h₁ : i.val = n + 1 then .vertex e.finish else
  .arc e ⟨i.val - 1, by have := i.isLt; omega⟩

private theorem arcLabel_zero (n : ℕ) (e : Edge) : arcLabel n e 0 = .vertex e.start := by
  simp [arcLabel]

private theorem arcLabel_last (n : ℕ) (e : Edge) : arcLabel n e (Fin.last (n + 1)) = .vertex e.finish := by
  simp [arcLabel]

private def ringNext (n : ℕ) (a : Fin 3 × Fin (n + 1)) : Fin 3 × Fin (n + 1) :=
  if h : a.2.val < n then (a.1, ⟨a.2.val + 1, by omega⟩) else (a.1 + 1, 0)

private def ringPrev (n : ℕ) (a : Fin 3 × Fin (n + 1)) : Fin 3 × Fin (n + 1) :=
  if h : 0 < a.2.val then (a.1, ⟨a.2.val - 1, by have := a.2.isLt; omega⟩)
  else (a.1 - 1, Fin.last n)

private def ringPermutation (n : ℕ) : Equiv.Perm (Fin 3 × Fin (n + 1)) where
  toFun := ringNext n
  invFun := ringPrev n
  left_inv := by
    rintro ⟨a, j⟩
    by_cases h : j.val < n
    · unfold ringNext ringPrev
      rw [dif_pos h]
      have hx : 0 < j.val + 1 := by omega
      rw [dif_pos hx]
      exact Prod.ext rfl (Fin.ext (by simp))
    · unfold ringNext ringPrev
      rw [dif_neg h, dif_neg (by simp : ¬ 0 < (0 : Fin (n + 1)).val)]
      exact Prod.ext (by simp) (Fin.ext (by change n = j.val; have := j.isLt; omega))
  right_inv := by
    rintro ⟨a, j⟩
    by_cases h : 0 < j.val
    · unfold ringNext ringPrev
      rw [dif_pos h]
      have hx : j.val - 1 < n := by have := j.isLt; omega
      rw [dif_pos hx]
      exact Prod.ext rfl (Fin.ext (by change j.val - 1 + 1 = j.val; omega))
    · unfold ringNext ringPrev
      rw [dif_neg h, dif_neg (by simp : ¬ (Fin.last n).val < n)]
      exact Prod.ext (by simp) (Fin.ext (by change 0 = j.val; omega))

private def chainOfNodes {V : Type} (n : ℕ) (v : Fin (n + 2) → V) : Chain V :=
  List.ofFn fun i : Fin (n + 1) => (v i.castSucc, v i.succ)

private theorem chainOfNodes_boundary {V : Type} (n : ℕ) (v : Fin (n + 2) → V) :
    Boundary (chainOfNodes n v) (v 0) (v (Fin.last (n + 1))) := by
  classical
  intro f
  let a (j : ℕ) : Parity := if h : j < n + 2 then f (v ⟨j, h⟩) else 0
  have hA (j : Fin (n + 2)) : a j.val = f (v j) := by unfold a; rw [dif_pos j.isLt]
  have neg_eq (x : Parity) : -x = x := by
    have ht : (2 : Parity) = 0 := by decide
    have hh : x + x = 0 := by rw [← two_mul, ht, zero_mul]
    exact neg_eq_of_add_eq_zero_right hh
  have he₀ : a 0 = f (v 0) := hA 0
  have he₁ : a (n + 1) = f (v (Fin.last (n + 1))) := hA (Fin.last (n + 1))
  unfold tally chainOfNodes
  simp only [List.map_ofFn, List.sum_ofFn]
  calc
    _ = ∑ i : Fin (n + 1), (a (i.val + 1) - a i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sub_eq_add_neg, neg_eq]
      exact (add_comm _ _).trans (congrArg₂ (· + ·) (hA i.succ).symm (hA i.castSucc).symm)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => a (j + 1) - a j) (n + 1),
        Finset.sum_range_sub, he₀, he₁, sub_eq_add_neg, neg_eq, add_comm]

private def arcChain (n : ℕ) (e : Edge) : Chain (SampleLabel n) := chainOfNodes n (arcLabel n e)

private theorem arcChain_boundary (n : ℕ) (e : Edge) :
    Boundary (arcChain n e) (.vertex e.start) (.vertex e.finish) := by
  simpa only [arcChain, arcLabel_zero, arcLabel_last] using chainOfNodes_boundary n (arcLabel n e)

private def referenceChain (n : ℕ) (e : Edge) : Chain (SampleLabel n) :=
  [(.vertex e.start, .reference e.start), (.reference e.start, .reference e.finish),
    (.reference e.finish, .vertex e.finish)]

private theorem referenceChain_boundary (n : ℕ) (e : Edge) :
    Boundary (referenceChain n e) (.vertex e.start) (.vertex e.finish) := by
  exact boundary_append (boundary_single _ _) (boundary_append (boundary_single _ _) (boundary_single _ _))

private def triangleChain {V : Type} (paths : Edge → Chain V) (a b : Fin 3) (c : Fin 2) : Chain V :=
  paths (.ab a b) ++ paths (.bc b c) ++ paths (.ac a c)

private theorem triangleChain_closed {V : Type} (vertex : Fin 8 → V) (paths : Edge → Chain V)
    (hpaths : ∀ e, Boundary (paths e) (vertex e.start) (vertex e.finish))
    (a b : Fin 3) (c : Fin 2) : Closed (triangleChain paths a b c) := by
  apply boundary_closed (a := vertex (aVertex a))
  exact boundary_append (boundary_append (hpaths (.ab a b)) (hpaths (.bc b c))) (hpaths (.ac a c))

private theorem first_edges_eq (p : TrianglePair) : firstEdges p =
    {.ab p.a₀ p.b₀, .bc p.b₀ 0, .ac p.a₀ 0} := by
  ext e
  simp only [firstEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  cases e <;> simp [TrianglePair.onFirst]

private theorem second_edges_eq (p : TrianglePair) : secondEdges p =
    {.ab p.a₁ p.b₁, .bc p.b₁ 1, .ac p.a₁ 1} := by
  ext e
  simp only [secondEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  cases e <;> simp [TrianglePair.onSecond]

private theorem diagram_as_chains {V : Type} (crossingWeight : Segment V → Segment V → Parity)
    (paths : Edge → Chain V) (p : TrianglePair) :
    diagramSum (link crossingWeight) paths (firstEdges p) (secondEdges p) =
      link crossingWeight (triangleChain paths p.a₀ p.b₀ 0) (triangleChain paths p.a₁ p.b₁ 1) := by
  simp [diagramSum, first_edges_eq, second_edges_eq, triangleChain, link_append_left,
    link_append_right, Finset.sum_insert, add_assoc]
  <;> ac_rfl

private theorem reverse_diagram_as_chains {V : Type} (crossingWeight : Segment V → Segment V → Parity)
    (paths : Edge → Chain V) (p : TrianglePair) :
    diagramSum (link crossingWeight) paths (secondEdges p) (firstEdges p) =
      link crossingWeight (triangleChain paths p.a₁ p.b₁ 1) (triangleChain paths p.a₀ p.b₀ 0) := by
  simp [diagramSum, first_edges_eq, second_edges_eq, triangleChain, link_append_left,
    link_append_right, Finset.sum_insert, add_assoc]
  <;> ac_rfl

private def pureReference (n : ℕ) (e : Edge) : Chain (SampleLabel n) :=
  [(.reference e.start, .reference e.finish)]

private theorem track_parity (a b c x y z : Parity) :
    a + (x + b) + (b + (y + c)) + (c + (z + a)) = x + y + z := by
  calc
    _ = (x + y + z) + ((a + a) + (b + b) + (c + c)) := by ac_rfl
    _ = _ := by simp [zero_double]

private theorem tracks_cancel {n : ℕ} (f : Segment (SampleLabel n) → Parity)
    (hsym : ∀ a b, f (a, b) = f (b, a)) (a b : Fin 3) (c : Fin 2) :
    tally f (triangleChain (referenceChain n) a b c) = tally f (triangleChain (pureReference n) a b c) := by
  simp only [triangleChain, referenceChain, pureReference, tally_append, tally_cons, tally_nil,
    add_zero, Edge.start, Edge.finish]
  rw [hsym (SampleLabel.reference (aVertex a)) (.vertex (aVertex a)),
    hsym (SampleLabel.reference (bVertex b)) (.vertex (bVertex b)),
    hsym (SampleLabel.reference (cVertex c)) (.vertex (cVertex c))]
  exact track_parity _ _ _ _ _ _

private theorem reference_tracks_link {n : ℕ} (crossingWeight : Segment (SampleLabel n) → Segment (SampleLabel n) → Parity)
    (hleft : ∀ a b e, crossingWeight (a, b) e = crossingWeight (b, a) e)
    (hright : ∀ a b e, crossingWeight e (a, b) = crossingWeight e (b, a))
    (a b d e : Fin 3) (c f : Fin 2) :
    link crossingWeight (triangleChain (referenceChain n) a b c) (triangleChain (referenceChain n) d e f) =
      link crossingWeight (triangleChain (pureReference n) a b c) (triangleChain (pureReference n) d e f) := by
  unfold link
  rw [tracks_cancel _ (fun x y => tally_congr (fun k _ => hleft x y k)) a b c]
  apply tally_congr
  intro k _
  exact tracks_cancel (crossingWeight k) (fun x y => hright x y k) d e f

end TournamentLinking

namespace TournamentLinking

open ProjectedLinkingChains ProjectedLinkingGeneric ProjectedLinkingLoops ProjectedCrossingOperations
open Set

private def edgeEnds (e : Edge) : Set (Fin 8) := {e.start, e.finish}

private def labelSupport {n : ℕ} (e : Edge) : SampleLabel n → Prop
  | .vertex i => i ∈ edgeEnds e
  | .arc f _ => f = e
  | .reference i => i ∈ edgeEnds e
  | _ => False

private theorem supports_disjoint {n : ℕ} {e f : Edge} (hd : Disjoint (edgeEnds e) (edgeEnds f))
    (x : SampleLabel n) (he : labelSupport e x) (hf : labelSupport f x) : False := by
  cases x with
  | vertex i => exact Set.disjoint_left.mp hd he hf
  | arc g j =>
    have h : e = f := he.symm.trans hf
    have hm : e.start ∈ edgeEnds e := Set.mem_insert _ _
    have hm' : e.start ∈ edgeEnds f := by rw [← h]; exact hm
    exact Set.disjoint_left.mp hd hm hm'
  | face => exact he
  | cap => exact he
  | reference i => exact Set.disjoint_left.mp hd he hf
  | cone => exact he

private theorem arcLabel_support (n : ℕ) (e : Edge) (i : Fin (n + 2)) :
    labelSupport e (arcLabel n e i) := by
  unfold arcLabel
  split
  · exact Set.mem_insert _ _
  · split
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rfl

private theorem arcLabel_injective (n : ℕ) (e : Edge) : Function.Injective (arcLabel n e) := by
  intro i j h
  unfold arcLabel at h
  split at h
  next hi =>
    split at h
    next hj => exact Fin.ext (by omega)
    next hj =>
      split at h
      next hj' => exact False.elim (edge_neq_ends e (SampleLabel.vertex.inj h))
      next hj' => cases h
  next hi =>
    split at h
    next hi' =>
      split at h
      next hj => exact False.elim (edge_neq_ends e (SampleLabel.vertex.inj h).symm)
      next hj =>
        split at h
        next hj' => exact Fin.ext (by omega)
        next hj' => cases h
    next hi' =>
      split at h
      next hj => cases h
      next hj =>
        split at h
        next hj' => cases h
        next hj' =>
          have eq : i.val - 1 = j.val - 1 := congrArg Fin.val (SampleLabel.arc.inj h).2
          exact Fin.ext (by omega)

private theorem arcChain_valid (n : ℕ) (e : Edge) (k : Segment (SampleLabel n)) (hk : k ∈ arcChain n e) :
    k.1 ≠ k.2 ∧ labelSupport e k.1 ∧ labelSupport e k.2 := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have he' : arcLabel n e j.castSucc = arcLabel n e j.succ := he
    have hj : j.castSucc = j.succ := arcLabel_injective n e he'
    have h := congrArg Fin.val hj
    change j.val = j.val + 1 at h
    omega
  · exact arcLabel_support n e j.castSucc
  · exact arcLabel_support n e j.succ

private theorem referenceChain_valid (n : ℕ) (e : Edge) (k : Segment (SampleLabel n))
    (hk : k ∈ referenceChain n e) : k.1 ≠ k.2 ∧ labelSupport e k.1 ∧ labelSupport e k.2 := by
  simp only [referenceChain, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · simp [labelSupport, edgeEnds]
  · simp [labelSupport, edgeEnds, edge_neq_ends]
  · simp [labelSupport, edgeEnds]

private theorem triangle_edges_support (p : TrianglePair) (left : Bool) (e : Edge)
    (h : e ∈ if left then firstEdges p else secondEdges p) :
    edgeEnds e ⊆ if left then range p.leftCycle else range p.rightCycle := by
  cases left with
  | true =>
    simp only [if_true, first_edges_eq, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl
    · exact Set.insert_subset_iff.mpr ⟨⟨0, rfl⟩, Set.singleton_subset_iff.mpr ⟨1, rfl⟩⟩
    · exact Set.insert_subset_iff.mpr ⟨⟨1, rfl⟩, Set.singleton_subset_iff.mpr ⟨2, rfl⟩⟩
    · exact Set.insert_subset_iff.mpr ⟨⟨2, rfl⟩, Set.singleton_subset_iff.mpr ⟨0, rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true, if_false, second_edges_eq, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl
    · exact Set.insert_subset_iff.mpr ⟨⟨0, rfl⟩, Set.singleton_subset_iff.mpr ⟨1, rfl⟩⟩
    · exact Set.insert_subset_iff.mpr ⟨⟨1, rfl⟩, Set.singleton_subset_iff.mpr ⟨2, rfl⟩⟩
    · exact Set.insert_subset_iff.mpr ⟨⟨2, rfl⟩, Set.singleton_subset_iff.mpr ⟨0, rfl⟩⟩

private theorem triangleChain_mem {V : Type} (paths : Edge → Chain V) (a b : Fin 3) (c : Fin 2)
    (x : Segment V) (hx : x ∈ triangleChain paths a b c) :
    ∃ e ∈ ({.ab a b, .bc b c, .ac a c} : Finset Edge), x ∈ paths e := by
  simp only [triangleChain, List.mem_append] at hx
  rcases hx with (h | h) | h
  · exact ⟨.ab a b, by simp, h⟩
  · exact ⟨.bc b c, by simp, h⟩
  · exact ⟨.ac a c, by simp, h⟩

private theorem mixed_link_symmetric {n : ℕ} {p : SampleLabel n → Point} (hp : Generic p)
    (R : Finset Edge) (q : TrianglePair) (hq : q ∈ trianglePairs) :
    diagramSum (link (crossingWeight p)) (mix (arcChain n) (referenceChain n) R) (firstEdges q) (secondEdges q) =
      diagramSum (link (crossingWeight p)) (mix (arcChain n) (referenceChain n) R) (secondEdges q) (firstEdges q) := by
  let paths := mix (arcChain n) (referenceChain n) R
  have hPath (e : Edge) : Boundary (paths e) (.vertex e.start) (.vertex e.finish) := by
    by_cases he : e ∈ R
    · simpa [paths, mix, he] using referenceChain_boundary n e
    · simpa [paths, mix, he] using arcChain_boundary n e
  have hValid (e : Edge) (x : Segment (SampleLabel n)) (hx : x ∈ paths e) :
      x.1 ≠ x.2 ∧ labelSupport e x.1 ∧ labelSupport e x.2 := by
    by_cases he : e ∈ R
    · exact referenceChain_valid _ _ _ (by simpa [paths, mix, he] using hx)
    · exact arcChain_valid _ _ _ (by simpa [paths, mix, he] using hx)
  have hLeft (x : Segment (SampleLabel n)) (hx : x ∈ triangleChain paths q.a₀ q.b₀ 0) :
      ∃ e ∈ firstEdges q, x.1 ≠ x.2 ∧ labelSupport e x.1 ∧ labelSupport e x.2 := by
    obtain ⟨e, hE, hX⟩ := triangleChain_mem paths _ _ _ _ hx
    exact ⟨e, first_edges_eq q ▸ hE, hValid e x hX⟩
  have hRight (x : Segment (SampleLabel n)) (hx : x ∈ triangleChain paths q.a₁ q.b₁ 1) :
      ∃ e ∈ secondEdges q, x.1 ≠ x.2 ∧ labelSupport e x.1 ∧ labelSupport e x.2 := by
    obtain ⟨e, hE, hX⟩ := triangleChain_mem paths _ _ _ _ hx
    exact ⟨e, second_edges_eq q ▸ hE, hValid e x hX⟩
  change diagramSum (link (crossingWeight p)) paths (firstEdges q) (secondEdges q) = _
  rw [diagram_as_chains, reverse_diagram_as_chains]
  apply spatial_link_symmetric hp (triangleChain_closed SampleLabel.vertex paths hPath _ _ _)
    (triangleChain_closed SampleLabel.vertex paths hPath _ _ _) (.cone : SampleLabel n)
  · intro x hx
    obtain ⟨e, _, hN, h1, h2⟩ := hLeft x hx
    exact ⟨hN, fun he => by rw [← he] at h1; exact h1, fun he => by rw [← he] at h2; exact h2⟩
  · intro x hx y hy
    obtain ⟨e, he, _, h1, h2⟩ := hLeft x hx
    obtain ⟨f, hf, hn, h3, h4⟩ := hRight y hy
    have hd : Disjoint (edgeEnds e) (edgeEnds f) := (disjoint_cycle_labels q hq).mono
      (triangle_edges_support q true e he) (triangle_edges_support q false f hf)
    refine ⟨hn, Set.disjoint_left.mpr ?_⟩
    intro z hz hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz'
    have hh : labelSupport f z := by rcases hz' with rfl | rfl; exact h3; exact h4
    rcases hz with rfl | rfl | rfl
    · exact hh
    · exact supports_disjoint hd _ h1 hh
    · exact supports_disjoint hd _ h2 hh

end TournamentLinking

namespace ProjectedLinkingFilling

open Set
open scoped unitInterval

theorem continuous_filling {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] {f : (Metric.closedBall (0 : E) 1 : Set E) → E}
    (hf : Topology.IsEmbedding f) {p : K → E} (hp : Continuous p)
    (hin : ∀ k, p k ∈ Set.range f) :
    ∃ F : I × K → E, Continuous F ∧ (∀ k, F (0, k) = p k) ∧
      (∃ c, ∀ k, F (1, k) = c) ∧ (∀ x, F x ∈ Set.range f) ∧
      ∀ s k l, p k = p l → F (s, k) = F (s, l) := by
  let B := Metric.closedBall (0 : E) 1
  let homeo := hf.toHomeomorph
  let lifted (k : K) : B := homeo.symm ⟨p k, hin k⟩
  have hlift : Continuous lifted := homeo.symm.continuous.comp (hp.subtype_mk hin)
  have hback (k : K) : f (lifted k) = p k := by
    exact congrArg Subtype.val (homeo.apply_symm_apply ⟨p k, hin k⟩)
  let F (u : I × K) : B :=
    ⟨(1 - (u.1 : ℝ)) • (lifted u.2 : E), by
      have h := (convex_closedBall (0 : E) 1).lineMap_mem (lifted u.2).property
        (Metric.mem_closedBall_self (by norm_num)) u.1.property
      simpa only [AffineMap.lineMap_apply_module, smul_zero, add_zero] using h⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((continuous_subtype_val.comp hlift).comp continuous_snd))
  let center : B := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  refine ⟨f ∘ F, hf.continuous.comp hF, ?_, ⟨f center, ?_⟩, ?_, ?_⟩
  · intro k
    have he : F (0, k) = lifted k := Subtype.ext (by simp [F])
    exact (congrArg f he).trans (hback k)
  · intro k
    have he : F (1, k) = center := Subtype.ext (by simp [F, center])
    exact congrArg f he
  · intro x
    exact ⟨F x, rfl⟩
  · intro s k l hkl
    have he : lifted k = lifted l := congrArg homeo.symm (Subtype.ext hkl)
    apply congrArg f
    apply Subtype.ext
    change (1 - (s : ℝ)) • (lifted k : E) = (1 - (s : ℝ)) • (lifted l : E)
    rw [he]

theorem separated_small_hulls {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hA : IsCompact A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ ε > (0 : ℝ), ∀ a ∈ A, ∀ b ∈ B, ∀ {P Q : Set E},
      P ⊆ Metric.closedBall a ε → Q ⊆ Metric.closedBall b ε →
       Disjoint (convexHull ℝ P) (convexHull ℝ Q) := by
  obtain ⟨d, hd, hdis⟩ := Metric.exists_pos_forall_lt_edist hA hB hAB
  have hd_real : 0 < (d : ℝ) := hd
  refine ⟨(d : ℝ) / 3, by positivity, ?_⟩
  intro a ha b hb P Q hp hq
  refine Set.disjoint_left.mpr fun z hzP hzQ => ?_
  have hza := convexHull_min hp (convex_closedBall a _) hzP
  have hzb := convexHull_min hq (convex_closedBall b _) hzQ
  have hdlt : (d : ℝ) < dist a b := by
    have he := (ENNReal.toReal_lt_toReal (by simp) (edist_ne_top a b)).2 (hdis a ha b hb)
    simpa [edist_dist] using he
  have hza' : dist a z ≤ (d : ℝ) / 3 := by simpa [dist_comm] using hza
  have hzb' : dist z b ≤ (d : ℝ) / 3 := hzb
  linarith [dist_triangle a z b]

end ProjectedLinkingFilling

namespace ProjectedLinkingSampling

open Set
open scoped unitInterval

noncomputable def grid (n : ℕ) (i : Fin (n + 2)) : I :=
  ⟨(i.val : ℝ) / (n + 1), by
    have hden : (0 : ℝ) < n + 1 := by positivity
    have hi : i.val ≤ n + 1 := by have := i.isLt; omega
    refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).2 ?_⟩
    exact_mod_cast hi⟩

theorem grid_zero (n : ℕ) : grid n 0 = 0 := by
  apply Subtype.ext
  simp [grid]

theorem grid_last (n : ℕ) : grid n (Fin.last (n + 1)) = 1 := by
  apply Subtype.ext
  change ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1
  push_cast
  apply div_self
  positivity

theorem grid_nearby (n : ℕ) (i j : Fin (n + 2))
    (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1) :
    dist (grid n i) (grid n j) ≤ 1 / ((n : ℝ) + 1) := by
  change dist ((i.val : ℝ) / (n + 1)) ((j.val : ℝ) / (n + 1)) ≤ _
  have hden : (0 : ℝ) < n + 1 := by positivity
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ hden.le
  apply abs_le.mpr
  have h₁ : (i.val : ℝ) ≤ j.val + 1 := by exact_mod_cast hij
  have h₂ : (j.val : ℝ) ≤ i.val + 1 := by exact_mod_cast hji
  constructor <;> linarith

theorem finite_uniform_mesh {ι X Y : Type} [Fintype ι] [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] (F : ι → X → Y) (hF : ∀ i, Continuous (F i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ i x y, dist x y ≤ 1 / ((n : ℝ) + 1) → dist (F i x) (F i y) < ε := by
  classical
  have hδ (i : ι) : ∃ δ > 0, ∀ x y, dist x y < δ → dist (F i x) (F i y) < ε :=
    (Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous (hF i))) ε hε
  choose δ δpos δcont using hδ
  let bounds : Finset ℝ := insert 1 (Finset.univ.image δ)
  obtain ⟨δ₀, hδ₀, hmin⟩ := Finset.exists_min_image bounds id (by simp [bounds])
  have hδpos : 0 < δ₀ := by
    rcases Finset.mem_insert.mp hδ₀ with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact δpos i
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδpos
  refine ⟨n, fun i x y hxy => δcont i x y ?_⟩
  exact (hxy.trans_lt hn).trans_le (hmin (δ i) (by simp [bounds]))

theorem finite_positive_min {ι : Type} [Fintype ι] (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ ε > (0 : ℝ), ∀ i, ε ≤ δ i := by
  classical
  let bounds : Finset ℝ := insert 1 (Finset.univ.image δ)
  obtain ⟨ε, he, hmin⟩ := Finset.exists_min_image bounds id (by simp [bounds])
  refine ⟨ε, ?_, fun i => hmin (δ i) (by simp [bounds])⟩
  rcases Finset.mem_insert.mp he with h | h
  · rw [h]; exact zero_lt_one
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hδ i

end ProjectedLinkingSampling

namespace TournamentLinking

open OMA.S_arxiv_2009_06565 ProjectedLinkingGeneric ProjectedLinkingFilling ProjectedLinkingSampling
open Set
open scoped unitInterval

private def selectedCycle (p : TrianglePair) (left : Bool) : Fin 3 ↪ Fin 8 :=
  if left then p.leftCycle else p.rightCycle

private def selectedEdge (p : TrianglePair) (left : Bool) (i : Fin 3) : Edge :=
  if left then triangleEdge p.a₀ p.b₀ 0 i else triangleEdge p.a₁ p.b₁ 1 i

private theorem selectedEdge_start (p : TrianglePair) (left : Bool) (i : Fin 3) :
    (selectedEdge p left i).start = selectedCycle p left i := by
  cases left <;> simp [selectedCycle, selectedEdge, TrianglePair.leftCycle, TrianglePair.rightCycle,
    (triangle_edge_vertices _ _ _ _).1]

private theorem selectedEdge_finish (p : TrianglePair) (left : Bool) (i : Fin 3) :
    (selectedEdge p left i).finish = selectedCycle p left (i + 1) := by
  cases left <;> simp [selectedCycle, selectedEdge, TrianglePair.leftCycle, TrianglePair.rightCycle,
    (triangle_edge_vertices _ _ _ _).2]

private noncomputable def toCoordinates : Space ≃L[ℝ] Point :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

private def arcParam (g : SpatialEmbedding 8) (e : Edge) (t : I) : Space :=
  orientedArc g e.start e.finish t

private theorem arcParam_selected (g : SpatialEmbedding 8) (p : TrianglePair) (left : Bool)
    (i : Fin 3) (t : I) : arcParam g (selectedEdge p left i) t = cycleParam g (selectedCycle p left) (i, t) := by
  unfold arcParam cycleParam
  change orientedArc g (selectedEdge p left i).start (selectedEdge p left i).finish t = _
  rw [selectedEdge_start, selectedEdge_finish]

private structure ContractionData (g : SpatialEmbedding 8) (p : TrianglePair) where
  inside : Bool
  surface : I × (Fin 3 × I) → Point
  continuous_surface : Continuous surface
  center : Point
  base : ∀ x, surface (0, x) = toCoordinates (cycleParam g (selectedCycle p inside) x)
  top : ∀ x, surface (1, x) = center
  seam : ∀ s i, surface (s, (i, 1)) = surface (s, (i + 1, 0))
  radius : ℝ
  radius_pos : 0 < radius
  separation : ∀ u v, ∀ {A B : Set Point},
    A ⊆ Metric.closedBall (surface u) radius →
    B ⊆ Metric.closedBall (toCoordinates (cycleParam g (selectedCycle p (!inside)) v)) radius →
      Disjoint (convexHull ℝ A) (convexHull ℝ B)

private theorem contraction_of_separation (g : SpatialEmbedding 8) (p : TrianglePair) (left : Bool)
    (h : BallSeparates (range (cycleParam g (selectedCycle p left)))
      (range (cycleParam g (selectedCycle p (!left))))) : Nonempty (ContractionData g p) := by
  obtain ⟨f, hf, hin, hd⟩ := h
  have hm (x : Fin 3 × I) : cycleParam g (selectedCycle p left) x ∈ range f :=
    interior_subset (hin ⟨x, rfl⟩)
  obtain ⟨F, hF, base, ⟨center, top⟩, hRange, hGlue⟩ :=
    continuous_filling hf (cycleParam_continuous g (selectedCycle p left)) hm
  let A := range (toCoordinates ∘ F)
  let B := range (toCoordinates ∘ cycleParam g (selectedCycle p (!left)))
  have hAc : IsCompact A := isCompact_range (toCoordinates.continuous.comp hF)
  have hBc : IsClosed B :=
    (isCompact_range (toCoordinates.continuous.comp (cycleParam_continuous g _))).isClosed
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro z ⟨a, rfl⟩ ⟨b, hb⟩
    change toCoordinates (cycleParam g (selectedCycle p (!left)) b) = toCoordinates (F a) at hb
    have hEq := toCoordinates.injective hb
    have hB : F a ∈ range (cycleParam g (selectedCycle p (!left))) := ⟨b, hEq⟩
    exact Set.disjoint_left.mp hd hB (hRange a)
  obtain ⟨r, hr, hsep⟩ := separated_small_hulls hAc hBc hAB
  refine ⟨⟨left, toCoordinates ∘ F, toCoordinates.continuous.comp hF,
    toCoordinates center, ?_, ?_, ?_, r, hr, ?_⟩⟩
  · intro x
    exact congrArg toCoordinates (base x)
  · intro x
    exact congrArg toCoordinates (top x)
  · intro s i
    exact congrArg toCoordinates (hGlue s _ _ (cycleParam_wrap g _ i))
  · intro u v A' B' hA' hB'
    exact hsep _ (Set.mem_range_self u) _ (Set.mem_range_self v) hA' hB'

private theorem paired_contractions (h : IsLinkless directed8) :
    ∃ g : SpatialEmbedding 8, ∀ p : AdmissiblePair, Nonempty (ContractionData g p.val) := by
  obtain ⟨g, hg⟩ := directed8_separations h
  refine ⟨g, fun p => ?_⟩
  rcases hg p.val p.property with h | h
  · exact contraction_of_separation g p.val true h
  · exact contraction_of_separation g p.val false h

end TournamentLinking

namespace TournamentLinking

open OMA.S_arxiv_2009_06565 ProjectedLinkingSampling ProjectedLinkingGeneric
open Set
open scoped unitInterval

private noncomputable def rawPoint {g : SpatialEmbedding 8} (D : ∀ p : AdmissiblePair, ContractionData g p.val)
    (n : ℕ) : SampleLabel n → Point
  | .vertex a => toCoordinates (g.vertex a)
  | .arc e k => toCoordinates (arcParam g e (grid n (k.succ.castSucc)))
  | .face p k i j => (D p).surface (grid n (k.succ.castSucc), (i, grid n j.castSucc))
  | .cap p => (D p).center
  | .reference a => moment (a.val : ℝ)
  | .cone => 0

private theorem raw_arc {g : SpatialEmbedding 8} (D : ∀ p : AdmissiblePair, ContractionData g p.val)
    (n : ℕ) (e : Edge) (i : Fin (n + 2)) :
    rawPoint D n (arcLabel n e i) = toCoordinates (arcParam g e (grid n i)) := by
  unfold arcLabel
  split
  next hi =>
    have h : i = 0 := Fin.ext hi
    subst i
    simp [rawPoint, arcParam, grid_zero]
  next hi =>
    split
    next hl =>
      have h : i = Fin.last (n + 1) := Fin.ext hl
      subst i
      simp [rawPoint, arcParam, grid_last]
    next hl =>
      let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
      change toCoordinates (arcParam g e (grid n j.succ.castSucc)) = _
      have he : j.succ.castSucc = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      rw [he]

private def ringLabel {g : SpatialEmbedding 8} (D : ∀ p : AdmissiblePair, ContractionData g p.val)
    (n : ℕ) (p : AdmissiblePair) (k : Fin (n + 1)) (z : Fin 3 × Fin (n + 1)) : SampleLabel n :=
  if h : k.val = 0 then arcLabel n (selectedEdge p.val (D p).inside z.1) z.2.castSucc
  else .face p ⟨k.val - 1, by have := k.isLt; omega⟩ z.1 z.2

private theorem raw_ring {g : SpatialEmbedding 8} (D : ∀ p : AdmissiblePair, ContractionData g p.val)
    (n : ℕ) (p : AdmissiblePair) (k : Fin (n + 1)) (z : Fin 3 × Fin (n + 1)) :
    rawPoint D n (ringLabel D n p k z) = (D p).surface (grid n k.castSucc, (z.1, grid n z.2.castSucc)) := by
  unfold ringLabel
  split
  next hk =>
    have hK : k.castSucc = 0 := Fin.ext hk
    rw [hK, grid_zero, (D p).base, raw_arc, arcParam_selected]
  next hk =>
    let j : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
    change (D p).surface (grid n j.succ.castSucc, (z.1, grid n z.2.castSucc)) = _
    have hK : j.succ.castSucc = k.castSucc := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
    rw [hK]

private theorem raw_ring_next {g : SpatialEmbedding 8} (D : ∀ p : AdmissiblePair, ContractionData g p.val)
    (n : ℕ) (p : AdmissiblePair) (k : Fin (n + 1)) (z : Fin 3 × Fin (n + 1)) :
    rawPoint D n (ringLabel D n p k (ringPermutation n z)) =
      (D p).surface (grid n k.castSucc, (z.1, grid n z.2.succ)) := by
  rw [raw_ring]
  change _ = (D p).surface (grid n k.castSucc, (z.1, grid n z.2.succ))
  have he : ringPermutation n z = ringNext n z := rfl
  rw [he]
  unfold ringNext
  split
  next h => rfl
  next h =>
    have hl : z.2.succ = Fin.last (n + 1) := Fin.ext (by
      change z.2.val + 1 = n + 1
      have := z.2.isLt
      omega)
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
    simp only [Prod.fst, Prod.snd, hl, h0, grid_last, grid_zero]
    exact ((D p).seam _ z.1).symm

private def referenceTag {n : ℕ} : SampleLabel n → Option (Fin 8)
  | .reference a => some a
  | _ => none

private theorem referenceTag_eq {n : ℕ} {a : Fin 8} {l : SampleLabel n}
    (h : referenceTag l = some a) : l = .reference a := by
  cases l <;> simp_all [referenceTag]

private noncomputable def referenceIndex {n : ℕ} (l : SampleLabel n) : ℕ :=
  match referenceTag l with
  | some a => a.val
  | none => 8 + (Fintype.equivFin (SampleLabel n) l).val

private theorem referenceIndex_injective (n : ℕ) : Function.Injective (@referenceIndex n) := by
  intro a b he
  unfold referenceIndex at he
  cases ha : referenceTag a with
  | none =>
    cases hb : referenceTag b with
    | none =>
      simp only [ha, hb, Nat.add_left_cancel_iff] at he
      exact (Fintype.equivFin _).injective (Fin.ext he)
    | some i =>
      simp only [ha, hb] at he
      have hi := i.isLt
      omega
  | some i =>
    cases hb : referenceTag b with
    | none =>
      simp only [ha, hb] at he
      have hi := i.isLt
      omega
    | some j =>
      simp only [ha, hb] at he
      rw [referenceTag_eq ha, referenceTag_eq hb, Fin.ext he]

private noncomputable def referencePositions (n : ℕ) (l : SampleLabel n) : Point :=
  moment (referenceIndex l : ℝ)

private theorem referencePositions_generic (n : ℕ) : Generic (referencePositions n) :=
  generic_moment _ (Nat.cast_injective.comp (referenceIndex_injective n))

private theorem fix_reference_point {g : SpatialEmbedding 8} (D : ∀ p : AdmissiblePair, ContractionData g p.val)
    (n : ℕ) (a : Fin 8) : rawPoint D n (.reference a) = referencePositions n (.reference a) := rfl

private noncomputable def samplingFamily {g : SpatialEmbedding 8} (D : ∀ p : AdmissiblePair, ContractionData g p.val) :
    Edge ⊕ (AdmissiblePair × Fin 3) → I × I → Point
  | .inl e, z => toCoordinates (arcParam g e z.2)
  | .inr q, z => (D q.1).surface (z.1, (q.2, z.2))

private theorem samplingFamily_continuous {g : SpatialEmbedding 8}
    (D : ∀ p : AdmissiblePair, ContractionData g p.val) (q : Edge ⊕ (AdmissiblePair × Fin 3)) :
    Continuous (samplingFamily D q) := by
  cases q with
  | inl e => exact toCoordinates.continuous.comp ((orientedArc g e.start e.finish).continuous.comp continuous_snd)
  | inr q =>
    exact (D q.1).continuous_surface.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

private structure SampledDiagram {g : SpatialEmbedding 8} (D : ∀ p : AdmissiblePair, ContractionData g p.val)
    (n : ℕ) where
  position : SampleLabel n → Point
  generic : Generic position
  radius : ℝ
  radius_pos : 0 < radius
  within_pair_radius : ∀ p : AdmissiblePair, radius ≤ (D p).radius
  near_raw : ∀ l, dist (position l) (rawPoint D n l) < radius / 3
  controls : ∀ q x y, dist x y ≤ 1 / ((n : ℝ) + 1) →
    dist (samplingFamily D q x) (samplingFamily D q y) < radius / 3
  reference_fixed : ∀ a : Fin 8, position (.reference a) = moment (a.val : ℝ)

private theorem sampled_diagram_exists {g : SpatialEmbedding 8}
    (D : ∀ p : AdmissiblePair, ContractionData g p.val) : ∃ n, Nonempty (SampledDiagram D n) := by
  obtain ⟨r, hr, hR⟩ := finite_positive_min (fun p : AdmissiblePair => (D p).radius)
    (fun p => (D p).radius_pos)
  have hr' : 0 < r / 3 := div_pos hr (by norm_num)
  obtain ⟨n, hn⟩ := finite_uniform_mesh (samplingFamily D) (samplingFamily_continuous D)
    hr'
  obtain ⟨p, hp, hnear, hfix⟩ := exists_generic_nearby (rawPoint D n) (referencePositions n)
    (referencePositions_generic n) hr'
  refine ⟨n, ⟨⟨p, hp, r, hr, hR, hnear, hn, fun a => ?_⟩⟩⟩
  exact hfix (.reference a) (fix_reference_point D n a)

end TournamentLinking

namespace TournamentLinking

open ProjectedLinkingGeneric ProjectedLinkingChains ProjectedCrossingOperations MomentCurveProjection
open TetrahedronCrossing
open scoped BigOperators

private theorem moment_as_pair (a : ℝ) : asPair (moment a) = momentPoint a := by
  apply Prod.ext
  · funext i
    fin_cases i <;> norm_num [asPair, moment, momentPoint]
  · rfl

private theorem momentLabels_order (e : Edge) : e.momentLabels.1 < e.momentLabels.2 := by
  cases e <;> simp only [Edge.momentLabels] <;> omega

private theorem momentLabels_endpoints (e : Edge) :
    (e.start.val, e.finish.val) = e.momentLabels ∨ (e.finish.val, e.start.val) = e.momentLabels := by
  cases e
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem over_reference {n : ℕ} {pos : SampleLabel n → Point}
    (hfix : ∀ a : Fin 8, pos (.reference a) = moment (a.val : ℝ)) (e f : Edge) :
    link (crossingWeight pos) (pureReference n e) (pureReference n f) = indicator (refAbove e f = true) := by
  simp only [pureReference, link, tally_cons, tally_nil, add_zero, crossingWeight, hfix, moment_as_pair]
  have hE := momentLabels_endpoints e
  have hF := momentLabels_endpoints f
  let a : ℝ := e.momentLabels.1
  let b : ℝ := e.momentLabels.2
  let c : ℝ := f.momentLabels.1
  let d : ℝ := f.momentLabels.2
  have hab : a < b := by dsimp [a, b]; exact_mod_cast momentLabels_order e
  have hcd : c < d := by dsimp [c, d]; exact_mod_cast momentLabels_order f
  have hnorm : indicator (aboveCrossing (momentPoint a) (momentPoint b) (momentPoint c) (momentPoint d)) =
      indicator (refAbove e f = true) := by
    rw [moment_above a b c d hab hcd]
    unfold refAbove
    cases he : e.momentLabels with
    | mk x y =>
      cases hf : f.momentLabels with
      | mk z w => simp [a, b, c, d, he, hf]
  dsimp [a, b, c, d] at hnorm
  rcases hE with he | he <;> rcases hF with hf | hf
  · have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    have hf₁ := congrArg Prod.fst hf
    have hf₂ := congrArg Prod.snd hf
    simpa only [← he₁, ← he₂, ← hf₁, ← hf₂] using hnorm
  · have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    have hf₁ := congrArg Prod.fst hf
    have hf₂ := congrArg Prod.snd hf
    rw [over_reverse_right]
    simpa only [← he₁, ← he₂, ← hf₁, ← hf₂] using hnorm
  · have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    have hf₁ := congrArg Prod.fst hf
    have hf₂ := congrArg Prod.snd hf
    rw [over_reverse_left]
    simpa only [← he₁, ← he₂, ← hf₁, ← hf₂] using hnorm
  · have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    have hf₁ := congrArg Prod.fst hf
    have hf₂ := congrArg Prod.snd hf
    rw [over_reverse_left, over_reverse_right]
    simpa only [← he₁, ← he₂, ← hf₁, ← hf₂] using hnorm

private theorem reference_edges_count {n : ℕ} {pos : SampleLabel n → Point}
    (hfix : ∀ a : Fin 8, pos (.reference a) = moment (a.val : ℝ)) (p : TrianglePair) :
    diagramSum (link (crossingWeight pos)) (pureReference n) (firstEdges p) (secondEdges p) =
      (((Finset.univ : Finset (Edge × Edge)).filter fun ef =>
        p.onFirst ef.1 && p.onSecond ef.2 && refAbove ef.1 ef.2).card : ZMod 2) := by
  unfold diagramSum firstEdges secondEdges
  simp only [Finset.sum_filter, over_reference hfix, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : p.onFirst e = true
  · simp only [he, if_true]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hF : p.onSecond f = true <;> by_cases hr : refAbove e f = true <;>
      simp_all [indicator, Bool.and_eq_true]
  · simp_all [indicator, Bool.and_eq_true]

private theorem reference_total {n : ℕ} {pos : SampleLabel n → Point}
    (hfix : ∀ a : Fin 8, pos (.reference a) = moment (a.val : ℝ)) :
    total (link (crossingWeight pos)) (referenceChain n) = (45 : ZMod 2) := by
  have he (p : TrianglePair) : diagramSum (link (crossingWeight pos)) (referenceChain n) (firstEdges p) (secondEdges p) =
      diagramSum (link (crossingWeight pos)) (pureReference n) (firstEdges p) (secondEdges p) := by
    rw [diagram_as_chains, diagram_as_chains]
    exact reference_tracks_link _ (over_symm_left pos) (over_symm_right pos) _ _ _ _ _ _
  unfold total
  simp_rw [he, reference_edges_count hfix]
  rw [← Nat.cast_sum]
  exact congrArg (fun k : ℕ => (k : ZMod 2)) reference_above_count

private theorem diagram_has_odd_total {n : ℕ} {pos : SampleLabel n → Point} (hp : Generic pos)
    (hfix : ∀ a : Fin 8, pos (.reference a) = moment (a.val : ℝ)) :
    total (link (crossingWeight pos)) (arcChain n) ≠ 0 := by
  rw [total_invariant _ (arcChain n) (referenceChain n) (mixed_link_symmetric hp), reference_total hfix]
  decide

end TournamentLinking

namespace TournamentLinking

open OMA.S_arxiv_2009_06565 ProjectedLinkingChains ProjectedLinkingMesh
open Set
open scoped BigOperators

private def selectedChain {V : Type} (paths : Edge → Chain V) (p : TrianglePair) (left : Bool) : Chain V :=
  if left then triangleChain paths p.a₀ p.b₀ 0 else triangleChain paths p.a₁ p.b₁ 1

private def selectedEdges (p : TrianglePair) (left : Bool) : Finset Edge :=
  if left then firstEdges p else secondEdges p

private theorem selectedEdge_mem (p : TrianglePair) (left : Bool) (i : Fin 3) :
    selectedEdge p left i ∈ selectedEdges p left := by
  cases left <;> fin_cases i <;> simp [selectedEdge, selectedEdges, first_edges_eq, second_edges_eq, triangleEdge]
  <;> first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem selectedEdges_index (p : TrianglePair) (left : Bool) (e : Edge)
    (he : e ∈ selectedEdges p left) : ∃ i : Fin 3, e = selectedEdge p left i := by
  cases left with
  | true =>
    simp only [selectedEdges, if_true, first_edges_eq, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  | false =>
    simp only [selectedEdges, Bool.false_eq_true, if_false, second_edges_eq,
      Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private theorem selectedChain_mem {V : Type} (paths : Edge → Chain V) (p : TrianglePair) (left : Bool)
    (x : Segment V) (hx : x ∈ selectedChain paths p left) :
    ∃ e ∈ selectedEdges p left, x ∈ paths e := by
  cases left with
  | true =>
    simpa only [selectedEdges, if_true, first_edges_eq] using triangleChain_mem paths p.a₀ p.b₀ 0 x hx
  | false =>
    simpa only [selectedEdges, Bool.false_eq_true, if_false, second_edges_eq] using
      triangleChain_mem paths p.a₁ p.b₁ 1 x hx

private theorem selected_arc_samples (n : ℕ) (p : TrianglePair) (left : Bool)
    (x : Segment (SampleLabel n)) (hx : x ∈ selectedChain (arcChain n) p left) :
    ∃ i : Fin 3, ∃ j : Fin (n + 1),
      x = (arcLabel n (selectedEdge p left i) j.castSucc, arcLabel n (selectedEdge p left i) j.succ) := by
  obtain ⟨e, he, hX⟩ := selectedChain_mem (arcChain n) p left x hx
  obtain ⟨i, rfl⟩ := selectedEdges_index p left e he
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp hX
  exact ⟨i, j, hj.symm⟩

private theorem ringBase_next {g : SpatialEmbedding 8}
    (D : ∀ p : AdmissiblePair, ContractionData g p.val) (n : ℕ) (p : AdmissiblePair)
    (z : Fin 3 × Fin (n + 1)) :
    ringLabel D n p 0 (ringPermutation n z) = arcLabel n (selectedEdge p.val (D p).inside z.1) z.2.succ := by
  have hNext : ringPermutation n z = ringNext n z := rfl
  unfold ringLabel
  rw [dif_pos (show (0 : Fin (n + 1)).val = 0 from rfl), hNext]
  unfold ringNext
  split
  next => rfl
  next h =>
    have hl : z.2.succ = Fin.last (n + 1) := Fin.ext (by
      change z.2.val + 1 = n + 1
      have := z.2.isLt
      omega)
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext rfl
    rw [hl, h0, arcLabel_zero, arcLabel_last, selectedEdge_start, selectedEdge_finish]

private theorem ringPermutation_ne (n : ℕ) (z : Fin 3 × Fin (n + 1)) : ringPermutation n z ≠ z := by
  rintro h
  change ringNext n z = z at h
  unfold ringNext at h
  split at h
  next h' =>
    have hv := congrArg (fun z : Fin 3 × Fin (n + 1) => z.2.val) h
    change z.2.val + 1 = z.2.val at hv
    omega
  next h' =>
    have he := congrArg Prod.fst h
    exact (by decide : ∀ i : Fin 3, i + 1 ≠ i) z.1 he

private theorem ringLabel_next_ne {g : SpatialEmbedding 8}
    (D : ∀ p : AdmissiblePair, ContractionData g p.val) (n : ℕ) (p : AdmissiblePair)
    (k : Fin (n + 1)) (z : Fin 3 × Fin (n + 1)) :
    ringLabel D n p k z ≠ ringLabel D n p k (ringPermutation n z) := by
  by_cases h : k.val = 0
  · have hk : k = 0 := Fin.ext h
    subst k
    rw [ringBase_next]
    intro he
    have he' : arcLabel n (selectedEdge p.val (D p).inside z.1) z.2.castSucc =
        arcLabel n (selectedEdge p.val (D p).inside z.1) z.2.succ := he
    have hz := congrArg Fin.val (arcLabel_injective n _ he')
    change z.2.val = z.2.val + 1 at hz
    omega
  · intro he
    simp only [ringLabel, dif_neg h, SampleLabel.face.injEq, true_and] at he
    exact ringPermutation_ne n z (Prod.ext he.1.symm he.2.symm)

end TournamentLinking

namespace TournamentLinking

open OMA.S_arxiv_2009_06565 ProjectedLinkingGeneric ProjectedLinkingSampling
open ProjectedLinkingChains ProjectedCrossingOperations ProjectedLinkingLoops ProjectedLinkingMesh
open Set
open scoped unitInterval

private theorem perturb_in_ball {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) (l : SampleLabel n) (x : Point) (h : dist (rawPoint D n l) x < Q.radius / 3) :
    Q.position l ∈ Metric.closedBall x (D p).radius := by
  rw [Metric.mem_closedBall]
  have ha := Q.near_raw l
  have hb := dist_triangle (Q.position l) (rawPoint D n l) x
  have hc := Q.within_pair_radius p
  have hp := Q.radius_pos
  linarith

private noncomputable def cellCenter (n : ℕ) (i : Fin (n + 1)) (z : Fin 3 × Fin (n + 1)) : I × (Fin 3 × I) :=
  (grid n i.castSucc, (z.1, grid n z.2.castSucc))

private theorem ring_corner_in_ball {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) (i k : Fin (n + 1)) (hik : i.val ≤ k.val + 1) (hki : k.val ≤ i.val + 1)
    (z : Fin 3 × Fin (n + 1)) (step : Bool) :
    Q.position (ringLabel D n p k (if step then ringPermutation n z else z)) ∈
      Metric.closedBall ((D p).surface (cellCenter n i z)) (D p).radius := by
  apply perturb_in_ball Q p
  let q : Edge ⊕ (AdmissiblePair × Fin 3) := .inr (p, z.1)
  let x : I × I := (grid n i.castSucc, grid n z.2.castSucc)
  let j : Fin (n + 2) := if step then z.2.succ else z.2.castSucc
  let y : I × I := (grid n k.castSucc, grid n j)
  have hj₁ : j.val ≤ z.2.castSucc.val + 1 := by cases step <;> simp [j]
  have hj₂ : z.2.castSucc.val ≤ j.val + 1 := by cases step <;> simp [j] <;> omega
  have hdist : dist y x ≤ 1 / ((n : ℝ) + 1) := by
    rw [Prod.dist_eq]
    exact max_le (grid_nearby n k.castSucc i.castSucc hki hik) (grid_nearby n j z.2.castSucc hj₁ hj₂)
  have hraw : rawPoint D n (ringLabel D n p k (if step then ringPermutation n z else z)) = samplingFamily D q y := by
    cases step with
    | false => exact raw_ring D n p k z
    | true => exact raw_ring_next D n p k z
  rw [hraw]
  exact Q.controls q y x hdist

private theorem cap_in_ball {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) (z : Fin 3 × Fin (n + 1)) :
    Q.position (.cap p) ∈ Metric.closedBall ((D p).surface (cellCenter n (Fin.last n) z)) (D p).radius := by
  apply perturb_in_ball Q p
  let q : Edge ⊕ (AdmissiblePair × Fin 3) := .inr (p, z.1)
  let x : I × I := (grid n (Fin.last n).castSucc, grid n z.2.castSucc)
  let y : I × I := (grid n (Fin.last (n + 1)), grid n z.2.castSucc)
  have hdist : dist y x ≤ 1 / ((n : ℝ) + 1) := by
    rw [Prod.dist_eq]
    exact max_le (grid_nearby n (Fin.last (n + 1)) (Fin.last n).castSucc (by simp) (by simp <;> omega))
      (grid_nearby n z.2.castSucc z.2.castSucc (by omega) (by omega))
  have hraw : rawPoint D n (.cap p) = samplingFamily D q y := by
    change (D p).center = (D p).surface (grid n (Fin.last (n + 1)), (z.1, grid n z.2.castSucc))
    rw [grid_last, (D p).top]
  rw [hraw]
  exact Q.controls q y x hdist

private theorem outside_samples_near {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) (i : Fin 3) (j : Fin (n + 1)) :
    {Q.position (arcLabel n (selectedEdge p.val (!(D p).inside) i) j.castSucc),
      Q.position (arcLabel n (selectedEdge p.val (!(D p).inside) i) j.succ)} ⊆
      Metric.closedBall (toCoordinates (cycleParam g (selectedCycle p.val (!(D p).inside)) (i, grid n j.castSucc)))
        (D p).radius := by
  let e := selectedEdge p.val (!(D p).inside) i
  let q : Edge ⊕ (AdmissiblePair × Fin 3) := .inl e
  let x : I × I := (0, grid n j.castSucc)
  have hpoint (k : Fin (n + 2)) (hk₁ : k.val ≤ j.castSucc.val + 1) (hk₂ : j.castSucc.val ≤ k.val + 1) :
      Q.position (arcLabel n e k) ∈ Metric.closedBall
        (toCoordinates (cycleParam g (selectedCycle p.val (!(D p).inside)) (i, grid n j.castSucc))) (D p).radius := by
    apply perturb_in_ball Q p
    rw [raw_arc, ← arcParam_selected]
    apply Q.controls q (0, grid n k) x
    rw [Prod.dist_eq]
    refine max_le ?_ (grid_nearby n k j.castSucc hk₁ hk₂)
    change dist (0 : I) 0 ≤ _
    rw [dist_self]
    positivity
  exact Set.insert_subset_iff.mpr ⟨hpoint j.castSucc (by omega) (by omega),
    Set.singleton_subset_iff.mpr (hpoint j.succ (by simp) (by simp <;> omega))⟩

private def ringLayer {n : ℕ} : SampleLabel n → ℕ
  | .face _ k _ _ => k.val + 1
  | .cap _ => n + 1
  | _ => 0

private theorem arc_label_layer (n : ℕ) (e : Edge) (i : Fin (n + 2)) : ringLayer (arcLabel n e i) = 0 := by
  unfold arcLabel
  split
  · rfl
  · split <;> rfl

private theorem ring_label_layer {g : SpatialEmbedding 8}
    (D : ∀ p : AdmissiblePair, ContractionData g p.val) (n : ℕ) (p : AdmissiblePair)
    (k : Fin (n + 1)) (z : Fin 3 × Fin (n + 1)) : ringLayer (ringLabel D n p k z) = k.val := by
  unfold ringLabel
  split
  next h => rw [arc_label_layer, h]
  next h => change k.val - 1 + 1 = k.val; omega

private theorem different_ring_layers {g : SpatialEmbedding 8}
    (D : ∀ p : AdmissiblePair, ContractionData g p.val) {n : ℕ} (p : AdmissiblePair)
    {i j : Fin (n + 1)} (h : i ≠ j) (x y : Fin 3 × Fin (n + 1)) :
    ringLabel D n p i x ≠ ringLabel D n p j y := by
  intro he
  have hv := congrArg ringLayer he
  rw [ring_label_layer, ring_label_layer] at hv
  exact h (Fin.ext hv)

private theorem cap_ne_ring {g : SpatialEmbedding 8}
    (D : ∀ p : AdmissiblePair, ContractionData g p.val) {n : ℕ} (p : AdmissiblePair)
    (i : Fin (n + 1)) (z : Fin 3 × Fin (n + 1)) : .cap p ≠ ringLabel D n p i z := by
  intro he
  have hv := congrArg ringLayer he
  rw [ring_label_layer] at hv
  exact (Nat.ne_of_gt i.isLt) hv

private theorem selectedChain_closed {V : Type} (vertex : Fin 8 → V) (paths : Edge → Chain V)
    (hpaths : ∀ e, Boundary (paths e) (vertex e.start) (vertex e.finish)) (p : TrianglePair) (left : Bool) :
    Closed (selectedChain paths p left) := by
  cases left <;> simp only [selectedChain, if_true, Bool.false_eq_true, if_false] <;>
    exact triangleChain_closed vertex paths hpaths _ _ _

private noncomputable def outsideCount {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) (a b : SampleLabel n) : ZMod 2 :=
  tally (crossingWeight Q.position (a, b)) (selectedChain (arcChain n) p.val (!(D p).inside))

private theorem outsideCount_symm {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) (a b : SampleLabel n) : outsideCount Q p a b = outsideCount Q p b a := by
  unfold outsideCount
  exact tally_congr (fun e _ => over_symm_left _ a b e)

private theorem mesh_face_zero {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) (a b c : SampleLabel n) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (u : I × (Fin 3 × I))
    (hA : {Q.position a, Q.position b, Q.position c} ⊆ Metric.closedBall ((D p).surface u) (D p).radius) :
    triangleCount (outsideCount Q p) a b c = 0 := by
  let S := selectedChain (arcChain n) p.val (!(D p).inside)
  let f := triangleEmbedding a b c hab hbc hca
  have hclosed : Closed S := selectedChain_closed SampleLabel.vertex _ (arcChain_boundary n) _ _
  have hz := triangle_spatial_zero Q.generic f hclosed (fun e he => by
    obtain ⟨i, j, rfl⟩ := selected_arc_samples n _ _ e he
    let ed := selectedEdge p.val (!(D p).inside) i
    let x := arcLabel n ed j.castSucc
    let y := arcLabel n ed j.succ
    let A : Set Point := {Q.position a, Q.position b, Q.position c}
    let B : Set Point := {Q.position x, Q.position y}
    have hd : Disjoint (convexHull ℝ A) (convexHull ℝ B) :=
      (D p).separation u (i, grid n j.castSucc) hA (outside_samples_near Q p i j)
    have hAB : Disjoint A B := hd.mono (subset_convexHull ℝ A) (subset_convexHull ℝ B)
    have hN : x ≠ y := (arcChain_valid n ed (x, y) (List.mem_ofFn.mpr ⟨j, rfl⟩)).1
    refine ⟨hN, ?_, ?_⟩
    · rw [show range f = {a, b, c} from triangleEmbedding_range a b c hab hbc hca]
      change Disjoint ({a, b, c} : Set (SampleLabel n)) {x, y}
      apply Set.disjoint_left.mpr
      intro l hl ht
      have hl' : Q.position l ∈ A := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
        rcases hl with rfl | rfl | rfl <;> simp [A]
      have ht' : Q.position l ∈ B := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl <;> simp [B]
      exact Set.disjoint_left.mp hAB hl' ht'
    · intro r hr hR
      have hImage : (asPair : Point → (Fin 2 → ℝ) × ℝ) '' A = range (fun i => asPair (Q.position (f i))) := by
        have hEq : Q.position '' range f = A := by
          rw [show range f = {a, b, c} from triangleEmbedding_range a b c hab hbc hca]
          rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
        rw [← hEq, Set.image_image, ← Set.range_comp]
        rfl
      have hImgHull : (asPair : Point → (Fin 2 → ℝ) × ℝ) '' convexHull ℝ A =
          convexHull ℝ (range (fun i => asPair (Q.position (f i)))) := by
        rw [← hImage]
        exact asPair.toLinearMap.image_convexHull A
      change AffineMap.lineMap (asPair (Q.position x)) (asPair (Q.position y)) r ∈ _ at hR
      rw [← hImgHull] at hR
      obtain ⟨v, hv, heq⟩ := hR
      have hl : asPair (AffineMap.lineMap (Q.position x) (Q.position y) r) =
          AffineMap.lineMap (asPair (Q.position x)) (asPair (Q.position y)) r := by
        simp [AffineMap.lineMap_apply]
      rw [← hl] at heq
      have hv' : v ∈ convexHull ℝ B := by
        rw [asPair.injective heq]
        exact (convex_convexHull ℝ B).lineMap_mem
          (subset_convexHull ℝ B (Set.mem_insert _ _))
          (subset_convexHull ℝ B (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          ⟨hr.1.le, hr.2.le⟩
      exact Set.disjoint_left.mp hd hv hv')
  simpa only [f, triangleBoundary, triangle_at_zero, triangle_at_one, triangle_at_two, link,
    tally_cons, tally_nil, add_zero, triangleCount, add_assoc, outsideCount, S] using hz

end TournamentLinking

namespace TournamentLinking

open OMA.S_arxiv_2009_06565 ProjectedLinkingGeneric ProjectedLinkingChains
open ProjectedCrossingOperations ProjectedLinkingMesh
open Set
open scoped BigOperators

private theorem strip_faces_zero {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) (k : Fin n) (z : Fin 3 × Fin (n + 1)) :
    triangleCount (outsideCount Q p) (ringLabel D n p k.castSucc z)
      (ringLabel D n p k.castSucc (ringPermutation n z)) (ringLabel D n p k.succ z) = 0 ∧
    triangleCount (outsideCount Q p) (ringLabel D n p k.castSucc (ringPermutation n z))
      (ringLabel D n p k.succ (ringPermutation n z)) (ringLabel D n p k.succ z) = 0 := by
  have hdiff : k.castSucc ≠ k.succ := by
    intro h
    have h' := congrArg Fin.val h
    change k.val = k.val + 1 at h'
    omega
  have near0 (step : Bool) := ring_corner_in_ball Q p k.castSucc k.castSucc (by omega) (by omega) z step
  have near1 (step : Bool) := ring_corner_in_ball Q p k.castSucc k.succ (by simp <;> omega) (by simp) z step
  have h₀ := ringLabel_next_ne D n p k.castSucc z
  have h₁ := ringLabel_next_ne D n p k.succ z
  refine ⟨?_, ?_⟩
  · apply mesh_face_zero Q p _ _ _ h₀ (different_ring_layers D p hdiff _ _)
      (different_ring_layers D p hdiff.symm _ _) (cellCenter n k.castSucc z)
    exact Set.insert_subset_iff.mpr ⟨near0 false, Set.insert_subset_iff.mpr
      ⟨near0 true, Set.singleton_subset_iff.mpr (near1 false)⟩⟩
  · apply mesh_face_zero Q p _ _ _ (different_ring_layers D p hdiff _ _) h₁.symm
      (different_ring_layers D p hdiff.symm _ _) (cellCenter n k.castSucc z)
    exact Set.insert_subset_iff.mpr ⟨near0 true, Set.insert_subset_iff.mpr
      ⟨near1 true, Set.singleton_subset_iff.mpr (near1 false)⟩⟩

private theorem cap_faces_zero {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) (z : Fin 3 × Fin (n + 1)) :
    triangleCount (outsideCount Q p) (ringLabel D n p (Fin.last n) z)
      (ringLabel D n p (Fin.last n) (ringPermutation n z)) (.cap p) = 0 := by
  let k := Fin.last n
  have hnear (step : Bool) := ring_corner_in_ball Q p k k (by omega) (by omega) z step
  exact mesh_face_zero Q p _ _ _ (ringLabel_next_ne D n p k z) (cap_ne_ring D p k _).symm
    (cap_ne_ring D p k _) (cellCenter n k z) (Set.insert_subset_iff.mpr
      ⟨hnear false, Set.insert_subset_iff.mpr ⟨hnear true, Set.singleton_subset_iff.mpr (cap_in_ball Q p z)⟩⟩)

private theorem filled_cycle_base_zero {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) : ringCount (outsideCount Q p) (ringPermutation n) (ringLabel D n p 0) = 0 := by
  let ring (k : ℕ) := ringLabel D n p (⟨min k n, by have := min_le_right k n; omega⟩ : Fin (n + 1))
  have ring_eq {k : ℕ} (i : Fin (n + 1)) (h : i.val = k) : ring k = ringLabel D n p i := by
    have hm : min k n = i.val := by rw [← h, min_eq_left (by have := i.isLt; omega)]
    exact congrArg (ringLabel D n p) (Fin.ext hm)
  have hz := filled_ring_zero (outsideCount Q p) (outsideCount_symm Q p) (ringPermutation n) ring n (.cap p)
    (fun k hk z => by
      let i : Fin n := ⟨k, hk⟩
      rw [ring_eq (k := k) i.castSucc rfl, ring_eq (k := k + 1) i.succ rfl]
      exact (strip_faces_zero Q p i z).1)
    (fun k hk z => by
      let i : Fin n := ⟨k, hk⟩
      rw [ring_eq (k := k) i.castSucc rfl, ring_eq (k := k + 1) i.succ rfl]
      exact (strip_faces_zero Q p i z).2)
    (fun z => by rw [ring_eq (k := n) (Fin.last n) rfl]; exact cap_faces_zero Q p z)
  rwa [ring_eq (k := 0) 0 rfl] at hz

private theorem base_count_eq_link {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) : ringCount (outsideCount Q p) (ringPermutation n) (ringLabel D n p 0) =
      link (crossingWeight Q.position) (selectedChain (arcChain n) p.val (D p).inside)
        (selectedChain (arcChain n) p.val (!(D p).inside)) := by
  have hbase (z : Fin 3 × Fin (n + 1)) : ringLabel D n p 0 z =
      arcLabel n (selectedEdge p.val (D p).inside z.1) z.2.castSucc := by
    unfold ringLabel
    rw [dif_pos (show (0 : Fin (n + 1)).val = 0 from rfl)]
  unfold ringCount
  simp_rw [ringBase_next, hbase]
  let w (e : Segment (SampleLabel n)) := outsideCount Q p e.1 e.2
  have hTally (left : Bool) :
      (∑ z : Fin 3 × Fin (n + 1), w (arcLabel n (selectedEdge p.val left z.1) z.2.castSucc,
        arcLabel n (selectedEdge p.val left z.1) z.2.succ)) = tally w (selectedChain (arcChain n) p.val left) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    cases left
    all_goals
      simp only [selectedChain, if_true, Bool.false_eq_true, if_false, triangleChain, tally_append, arcChain, chainOfNodes]
      simp only [tally, List.map_ofFn, List.sum_ofFn]
      first | rfl | (simp only [add_assoc]; rfl)
  exact hTally (D p).inside

private theorem sampled_pair_zero {g : SpatialEmbedding 8}
    {D : ∀ p : AdmissiblePair, ContractionData g p.val} {n : ℕ} (Q : SampledDiagram D n)
    (p : AdmissiblePair) : diagramSum (link (crossingWeight Q.position)) (arcChain n) (firstEdges p.val) (secondEdges p.val) = 0 := by
  have hz := filled_cycle_base_zero Q p
  rw [base_count_eq_link] at hz
  cases he : (D p).inside with
  | true =>
    rw [diagram_as_chains]
    simpa [he, selectedChain] using hz
  | false =>
    have hS := mixed_link_symmetric Q.generic ∅ p.val p.property
    have hm : mix (arcChain n) (referenceChain n) ∅ = arcChain n := funext fun e => by simp [mix]
    rw [hm] at hS
    rw [hS, reverse_diagram_as_chains]
    simpa [he, selectedChain] using hz

theorem directed8_not_linkless : ¬ IsLinkless directed8 := by
  intro h
  obtain ⟨g, hD⟩ := paired_contractions h
  let D (p : AdmissiblePair) : ContractionData g p.val := Classical.choice (hD p)
  obtain ⟨n, ⟨Q⟩⟩ := sampled_diagram_exists D
  apply diagram_has_odd_total Q.generic Q.reference_fixed
  unfold total
  exact Finset.sum_eq_zero (fun p hp => sampled_pair_zero Q ⟨p, hp⟩)

end TournamentLinking

namespace TournamentLinking

open OMA.S_arxiv_2009_06565 Set

private def restrictTournament {m n : ℕ} (T : Tournament n) (f : Fin m ↪o Fin n) : Tournament m where
  arc a b := T.arc (f a) (f b)
  loopless a := T.loopless (f a)
  orientation a b hab := T.orientation (f a) (f b) (fun he => hab (f.injective he))

private theorem tournaments_eq {n : ℕ} {T U : Tournament n} (h : T.arc = U.arc) : T = U := by
  cases T
  cases U
  cases h
  rfl

private def restrictEdge {m n : ℕ} (f : Fin m ↪o Fin n) (e : OMA.S_arxiv_2009_06565.Edge m) :
    OMA.S_arxiv_2009_06565.Edge n :=
  ⟨(f e.val.1, f e.val.2), f.strictMono e.property⟩

private theorem restrictEdge_injective {m n : ℕ} (f : Fin m ↪o Fin n) : Function.Injective (restrictEdge f) := by
  intro e d h
  apply Subtype.ext
  exact Prod.ext (f.injective (congrArg (fun x => x.val.1) h)) (f.injective (congrArg (fun x => x.val.2) h))

private def restrictSpatial {m n : ℕ} (g : SpatialEmbedding n) (f : Fin m ↪o Fin n) : SpatialEmbedding m where
  vertex := g.vertex ∘ f
  path e := g.path (restrictEdge f e)
  vertex_injective := g.vertex_injective.comp f.injective
  path_injective e := g.path_injective (restrictEdge f e)
  polygonal e := g.polygonal (restrictEdge f e)
  vertex_on_edge e i hi := by
    rcases g.vertex_on_edge (restrictEdge f e) (f i) hi with h | h
    · exact Or.inl (f.injective h)
    · exact Or.inr (f.injective h)
  edges_meet e d hne x hx := by
    have he : restrictEdge f e ≠ restrictEdge f d := fun h => hne (restrictEdge_injective f h)
    obtain ⟨i, hE, hD, hX⟩ := g.edges_meet _ _ he x hx
    have select (j : Fin m) (hj : i = f j) (he : j = e.val.1 ∨ j = e.val.2) :
        ∃ j : Fin m, (j = e.val.1 ∨ j = e.val.2) ∧ (j = d.val.1 ∨ j = d.val.2) ∧ x = (g.vertex ∘ f) j := by
      refine ⟨j, he, ?_, hX.trans (congrArg g.vertex hj)⟩
      rcases hD with hd | hd
      · exact Or.inl (f.injective (hj.symm.trans hd))
      · exact Or.inr (f.injective (hj.symm.trans hd))
    rcases hE with h | h
    · exact select e.val.1 h (Or.inl rfl)
    · exact select e.val.2 h (Or.inr rfl)

private theorem restrict_edge_image {m n : ℕ} (g : SpatialEmbedding n) (f : Fin m ↪o Fin n) (a b : Fin m) :
    edgeImage (restrictSpatial g f) a b = edgeImage g (f a) (f b) := by
  unfold edgeImage
  by_cases h₁ : a < b
  · rw [dif_pos h₁, dif_pos (f.strictMono h₁)]
    rfl
  · have h₁' : ¬ f a < f b := fun h => h₁ (f.lt_iff_lt.mp h)
    rw [dif_neg h₁, dif_neg h₁']
    by_cases h₂ : b < a
    · rw [dif_pos h₂, dif_pos (f.strictMono h₂)]
      rfl
    · have h₂' : ¬ f b < f a := fun h => h₂ (f.lt_iff_lt.mp h)
      rw [dif_neg h₂, dif_neg h₂']
      rfl

private theorem restrict_cycle_image {m n k : ℕ} (g : SpatialEmbedding n) (f : Fin m ↪o Fin n)
    (c : Fin (k + 3) ↪ Fin m) : cycleImage (restrictSpatial g f) c = cycleImage g (c.trans f.toEmbedding) := by
  unfold cycleImage
  simp only [restrict_edge_image]
  rfl

private theorem linkless_restrict {m n : ℕ} {T : Tournament n} (h : IsLinkless T) (f : Fin m ↪o Fin n) :
    IsLinkless (restrictTournament T f) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨restrictSpatial g f, fun k l c d hC hD hDis => ?_⟩
  have hd : Disjoint (range (c.trans f.toEmbedding)) (range (d.trans f.toEmbedding)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Set.disjoint_left.mp hDis ⟨i, rfl⟩ ⟨j, f.injective hj⟩
  simpa only [restrict_cycle_image] using hg k l (c.trans f.toEmbedding) (d.trans f.toEmbedding) hC hD hd

local instance (i j : Fin 8) : Decidable (arc8 i j) := by unfold arc8; infer_instance

private def regularArc (i j : Fin 17) : Prop :=
  if hi : i.val < 8 then
    if hj : j.val < 8 then arc8 ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else if hj' : j.val < 16 then
      let a : Fin 8 := ⟨i.val, hi⟩
      let b : Fin 8 := ⟨j.val - 8, by omega⟩
      a = b ∨ ¬ arc8 a b
    else False
  else if hi' : i.val < 16 then
    if hj : j.val < 8 then
      let a : Fin 8 := ⟨i.val - 8, by omega⟩
      let b : Fin 8 := ⟨j.val, hj⟩
      a ≠ b ∧ ¬ arc8 a b
    else if hj' : j.val < 16 then arc8 ⟨i.val - 8, by omega⟩ ⟨j.val - 8, by omega⟩
    else True
  else j.val < 8

local instance (i j : Fin 17) : Decidable (regularArc i j) := by
  unfold regularArc
  infer_instance

private def regular17 : Tournament 17 where
  arc := regularArc
  loopless := by decide
  orientation := by decide

private def include8 : Fin 8 ↪o Fin 17 where
  toFun i := ⟨i.val, i.isLt.trans (by decide)⟩
  inj' _ _ h := Fin.ext (congrArg (fun i : Fin 17 => i.val) h)
  map_rel_iff' := Iff.rfl

private theorem regular_contains_directed8 : restrictTournament regular17 include8 = directed8 := by
  apply tournaments_eq
  funext i j
  change regularArc (include8 i) (include8 j) = arc8 i j
  unfold regularArc
  rw [dif_pos (show (include8 i).val < 8 from i.isLt), dif_pos (show (include8 j).val < 8 from j.isLt)]
  rfl

private theorem regular17_not_linkless (h8 : ¬ IsLinkless directed8) : ¬ IsLinkless regular17 := by
  intro h
  apply h8
  rw [← regular_contains_directed8]
  exact linkless_restrict h include8

private theorem regular17_card : ∀ i : Fin 17, (Finset.univ.filter (regularArc i)).card = 8 := by decide

end TournamentLinking

namespace TournamentScoreCounting

open scoped BigOperators

private theorem sum_take_drop_shift (a : List ℤ) (j k : ℕ) (hj : j ≤ a.length) :
    (a.take (j + k)).sum = (a.take j).sum + ((a.drop j).take k).sum := by
  have htake : a.take (j + k) = a.take j ++ (a.drop j).take k := by
    calc
      a.take (j + k) = (a.take j ++ a.drop j).take (j + k) := by rw [List.take_append_drop]
      _ = _ := by
        rw [List.take_append, List.length_take, Nat.min_eq_left hj,
          Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_right (Nat.le_add_right j k)]
  rw [htake, List.sum_append]

theorem rotate_at_minimum (a : List ℤ) (ha : a.sum = 0) :
    ∃ j ≤ a.length, ∀ k ≤ a.length, 0 ≤ (((a.drop j) ++ a.take j).take k).sum := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (a.length + 1))
    (fun i => (a.take i).sum) ⟨0, by simp⟩
  have hjl : j ≤ a.length := by simpa [Finset.mem_range] using hj
  have hsum : (a.take j).sum + (a.drop j).sum = 0 := by
    rw [← List.sum_append, List.take_append_drop, ha]
  refine ⟨j, hjl, fun k hk => ?_⟩
  by_cases h : k ≤ (a.drop j).length
  · have hkj : j + k ∈ Finset.range (a.length + 1) := by
      rw [List.length_drop] at h
      exact Finset.mem_range.mpr (by omega)
    have hp := hmin (j + k) hkj
    rw [sum_take_drop_shift a j k hjl] at hp
    rw [List.take_append_of_le_length h]
    linarith
  · have hkd : (a.drop j).length ≤ k := by omega
    let n := k - (a.drop j).length
    have hn : n ≤ j := by
      unfold n
      rw [List.length_drop]
      omega
    have hp := hmin n (Finset.mem_range.mpr (by omega))
    rw [List.take_append, List.take_of_length_le hkd, List.sum_append, List.take_take,
      Nat.min_eq_left hn]
    linarith

theorem weight_surjective (n : ℕ) (hn : 0 < n) (r : ZMod n) :
    ∃ i : Fin n, ((n - 1 - i.val : ℕ) : ZMod n) = r := by
  letI : NeZero n := ⟨ne_of_gt hn⟩
  have h := ZMod.val_lt r
  refine ⟨⟨n - 1 - r.val, by omega⟩, ?_⟩
  change ((n - 1 - (n - 1 - r.val) : ℕ) : ZMod n) = r
  rw [show n - 1 - (n - 1 - r.val) = r.val by omega, ZMod.natCast_zmod_val]

private def weight {n : ℕ} (v : Fin n → ℕ) : ℤ :=
  ∑ i, ((n - 1 - i.val : ℕ) : ℤ) * ((v i : ℤ) - 1)

theorem correct_residue {n : ℕ} (hn : 0 < n) (v : Fin n → ℕ) (hv : ∑ i, v i = n - 1) :
    ∃ j : Fin n, let w := fun i => v i + if i = j then 1 else 0
      (∑ i, w i = n) ∧ (n : ℤ) ∣ weight w := by
  obtain ⟨j, hj⟩ := weight_surjective n hn (- (weight v : ZMod n))
  refine ⟨j, ?_⟩
  let w (i : Fin n) := v i + if i = j then 1 else 0
  change (∑ i, w i = n) ∧ (n : ℤ) ∣ weight w
  constructor
  · have hsum : ∑ i, w i = (n - 1) + 1 := by
      simp [w, Finset.sum_add_distrib, hv]
    omega
  · have hdiff : weight w = weight v + ((n - 1 - j.val : ℕ) : ℤ) := by
      unfold weight
      have hsingle : (∑ i : Fin n, if i = j then ((n - 1 - i.val : ℕ) : ℤ) else 0) =
          ((n - 1 - j.val : ℕ) : ℤ) := by simp
      rw [← hsingle, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = j <;> simp [w, hi, Nat.cast_add] <;> ring
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simp only [hdiff, Int.cast_add, Int.cast_natCast, hj, add_neg_cancel]

theorem sum_of_prefix_sums (a : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, a j) =
      ∑ j ∈ Finset.range n, ((n : ℤ) - 1 - j) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range i, a j), ih,
      Finset.sum_range_succ (fun j => (((n + 1 : ℕ) : ℤ) - 1 - j) * a j)]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_self, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring

private def next (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val + 1 < n + 1 then ⟨i.val + 1, h⟩ else 0

theorem centered_cycle (n : ℕ) (v : Fin (n + 1) → ℕ) (hv : ∑ i, v i = n) :
    ∃ j : Fin (n + 1), ∃ a : Fin (n + 1) → ℤ,
      (∑ i, a i = 0) ∧ ∀ i, a (next n i) - a i = (v i : ℤ) + (if i = j then 1 else 0) - 1 := by
  obtain ⟨j, hj⟩ := correct_residue (Nat.succ_pos n) v (by simpa using hv)
  let w (i : Fin (n + 1)) := v i + if i = j then 1 else 0
  change (∑ i, w i = n + 1) ∧ (((n + 1 : ℕ) : ℤ) ∣ weight w) at hj
  obtain ⟨hW, k, hk⟩ := hj
  let d (i : ℕ) : ℤ := if h : i < n + 1 then (w ⟨i, h⟩ : ℤ) - 1 else 0
  have hd (i : Fin (n + 1)) : d i = (w i : ℤ) - 1 := by
    unfold d
    rw [dif_pos i.isLt]
  let a₀ (i : ℕ) := ∑ l ∈ Finset.range i, d l
  have hstep (i : ℕ) : a₀ (i + 1) = a₀ i + d i := Finset.sum_range_succ _ _
  have hperiod : a₀ (n + 1) = 0 := by
    unfold a₀
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hd, Finset.sum_sub_distrib]
    have hc : (∑ i : Fin (n + 1), (w i : ℤ)) = ((n + 1 : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, hW]
    simp [hc]
  have hsum : (∑ i : Fin (n + 1), a₀ i.val) = ((n + 1 : ℕ) : ℤ) * k := by
    rw [Fin.sum_univ_eq_sum_range]
    unfold a₀
    rw [sum_of_prefix_sums, ← Fin.sum_univ_eq_sum_range, ← hk]
    unfold weight
    apply Finset.sum_congr rfl
    intro i _
    rw [hd]
    congr 1
    have hi := i.isLt
    omega
  let a (i : Fin (n + 1)) := a₀ i.val - k
  refine ⟨j, a, ?_, ?_⟩
  · simp [a, Finset.sum_sub_distrib, hsum, nsmul_eq_mul]
  · intro i
    have hi : d i.val = (v i : ℤ) + (if i = j then 1 else 0) - 1 := by
      rw [hd]
      unfold w
      split <;> push_cast <;> rfl
    rw [← hi]
    unfold next
    split
    · change (a₀ (i.val + 1) - k) - (a₀ i.val - k) = d i.val
      rw [hstep]
      ring
    · have hfinal : i.val + 1 = n + 1 := by have := i.isLt; omega
      have hp := hstep i.val
      rw [hfinal, hperiod] at hp
      change (a₀ 0 - k) - (a₀ i.val - k) = d i.val
      have he : a₀ 0 = 0 := by simp [a₀]
      linarith

def prefixSum {n : ℕ} (v : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k), v i

theorem choose_transfer {n : ℕ} (v : Fin n → ℤ) (hs : ∑ i, v i = 0)
    (hp : ∀ k, 0 ≤ prefixSum v k) (hne : ∃ i, v i ≠ 0) :
    ∃ i j : Fin n, i < j ∧ 0 < v i ∧ v j < 0 ∧
      ∀ k : ℕ, i.val < k → k ≤ j.val → 1 ≤ prefixSum v k := by
  let marks := (Finset.univ : Finset (Fin n)).filter fun i => v i ≠ 0
  have hm : marks.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [marks, hi]⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image marks id hm
  have hvi : v i ≠ 0 := by simpa [marks] using hi
  have hprev (a : Fin n) (ha : a < i) : v a = 0 := by
    by_contra h
    exact not_le_of_gt ha (hmin a (by simp [marks, h]))
  have hiMem : i ∈ (Finset.univ : Finset (Fin n)).filter (fun a => a.val < i.val + 1) := by simp
  have hl : prefixSum v (i.val + 1) = v i := by
    unfold prefixSum
    apply Finset.sum_eq_single_of_mem i hiMem
    intro a ha hia
    have hlt := (Finset.mem_filter.mp ha).2
    have hstrict : a.val < i.val := by
      by_contra! h
      exact hia (Fin.ext (by omega))
    exact hprev a hstrict
  have hipos : 0 < v i := by
    have h := hp (i.val + 1)
    rw [hl] at h
    exact lt_of_le_of_ne h hvi.symm
  have hneg : ∃ j, v j < 0 := by
    by_contra! h
    have hpos : (0 : ℤ) < ∑ a : Fin n, v a :=
      Finset.sum_pos' (fun a _ => h a) ⟨i, Finset.mem_univ _, hipos⟩
    rw [hs] at hpos
    exact (lt_irrefl _) hpos
  let neg := (Finset.univ : Finset (Fin n)).filter fun j => v j < 0
  have hneg' : neg.Nonempty := by
    obtain ⟨j, hj⟩ := hneg
    exact ⟨j, by simp [neg, hj]⟩
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image neg id hneg'
  have hn : v j < 0 := by simpa [neg] using hj
  have hij : i < j := by
    by_contra! h
    rcases lt_or_eq_of_le h with hji | hji
    · rw [hprev j hji] at hn
      exact (lt_irrefl _) hn
    · subst j
      exact (not_lt_of_ge hipos.le) hn
  refine ⟨i, j, hij, hipos, hn, fun k hik hkj => ?_⟩
  unfold prefixSum
  have ha (a : Fin n) (hm : a ∈ (Finset.univ : Finset (Fin n)).filter (fun b => b.val < k)) :
      0 ≤ v a := by
    by_contra! h
    have h1 : j ≤ a := hjmin a (by simp [neg, h])
    have h2 := (Finset.mem_filter.mp hm).2
    change j.val ≤ a.val at h1
    omega
  have hib : i ∈ (Finset.univ : Finset (Fin n)).filter (fun a => a.val < k) := by simp [hik]
  exact le_trans (by omega : 1 ≤ v i) (Finset.single_le_sum ha hib)

private def cyclicValue (n : ℕ) (f : Fin (n + 1) → ℤ) (k : ℕ) : ℤ :=
  f ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem cyclicValue_fin (n : ℕ) (f : Fin (n + 1) → ℤ) (k : Fin (n + 1)) :
    cyclicValue n f k.val = f k := by
  unfold cyclicValue
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt k.isLt)

private theorem prefixSum_as_range (n : ℕ) (f : Fin (n + 1) → ℤ) (k : ℕ) :
    prefixSum f k = ∑ i ∈ Finset.range (min k (n + 1)), cyclicValue n f i := by
  unfold prefixSum
  rw [Finset.sum_filter]
  simp_rw [← cyclicValue_fin n f]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then cyclicValue n f i else 0),
    ← Finset.sum_filter]
  congr 1
  ext i
  simp [lt_min_iff, and_comm]

private def rotateFin (n : ℕ) (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (i : Fin (n + 1)) : ℤ :=
  cyclicValue n f (j.val + i.val)

theorem cyclic_rotate_nonneg (n : ℕ) (f : Fin (n + 1) → ℤ) (hf : ∑ i, f i = 0) :
    ∃ j : Fin (n + 1), (∀ k, 0 ≤ prefixSum (rotateFin n f j) k) ∧
      (∑ i, rotateFin n f j i) = 0 := by
  let B (k : ℕ) := ∑ i ∈ Finset.range k, cyclicValue n f i
  have hB0 : B 0 = 0 := by simp [B]
  have hBN : B (n + 1) = 0 := by
    unfold B
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [cyclicValue_fin] using hf
  have hBadd (a b : ℕ) : B (a + b) = B a + ∑ i ∈ Finset.range b, cyclicValue n f (a + i) := by
    unfold B
    simpa [Nat.add_comm] using Finset.sum_range_add (cyclicValue n f) a b
  have hBperiod (k : ℕ) : B (n + 1 + k) = B k := by
    rw [hBadd, hBN, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    unfold cyclicValue
    congr 1
    exact Fin.ext (by simp)
  obtain ⟨index, hindex, hmin⟩ := Finset.exists_min_image (Finset.range (n + 1)) B ⟨0, by simp⟩
  let j : Fin (n + 1) := ⟨index, Finset.mem_range.mp hindex⟩
  have hprefix (k : ℕ) : prefixSum (rotateFin n f j) k = B (j.val + min k (n + 1)) - B j.val := by
    rw [prefixSum_as_range]
    have he : (∑ i ∈ Finset.range (min k (n + 1)), cyclicValue n (rotateFin n f j) i) =
        ∑ i ∈ Finset.range (min k (n + 1)), cyclicValue n f (j.val + i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := (lt_min_iff.mp (Finset.mem_range.mp hi)).2
      change cyclicValue n f (j.val + i % (n + 1)) = cyclicValue n f (j.val + i)
      rw [Nat.mod_eq_of_lt h]
    rw [he, hBadd]
    ring
  refine ⟨j, ?_, ?_⟩
  · intro k
    rw [hprefix]
    apply sub_nonneg.mpr
    let m := min k (n + 1)
    change B j.val ≤ B (j.val + m)
    by_cases hm : j.val + m < n + 1
    · exact hmin _ (Finset.mem_range.mpr hm)
    · have hm' : j.val + m - (n + 1) < n + 1 := by
        have := j.isLt
        have : m ≤ n + 1 := min_le_right _ _
        omega
      calc
        _ ≤ B (j.val + m - (n + 1)) := hmin _ (Finset.mem_range.mpr hm')
        _ = B ((n + 1) + (j.val + m - (n + 1))) := (hBperiod _).symm
        _ = _ := congrArg B (by omega)
  · have htotal := hprefix (n + 1)
    simp only [prefixSum, min_self, Fin.isLt, Finset.filter_true_of_mem] at htotal
    rw [Nat.add_comm j.val (n + 1), hBperiod, sub_self] at htotal
    simpa using htotal

end TournamentScoreCounting

namespace TournamentScoreCounting

open scoped BigOperators

private theorem next_apply (n : ℕ) (i : Fin (n + 1)) : next n i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  have hOne : (1 : Fin (n + 1)).val = 1 % (n + 1) := rfl
  rw [hOne, Nat.add_mod_mod]
  unfold next
  split
  next h => exact (Nat.mod_eq_of_lt h).symm
  next h =>
    have he : i.val + 1 = n + 1 := by have := i.isLt; omega
    simp [he]

private theorem rotate_apply (n : ℕ) (f : Fin (n + 1) → ℤ) (j i : Fin (n + 1)) :
    rotateFin n f j i = f (j + i) := rfl

private theorem prefix_one (n : ℕ) (f : Fin (n + 1) → ℤ) : prefixSum f 1 = f 0 := by
  unfold prefixSum
  apply Finset.sum_eq_single_of_mem 0 (by simp)
  intro i hi hne
  have h := (Finset.mem_filter.mp hi).2
  exact False.elim (hne (Fin.ext (by simpa using h)))

theorem encode_composition (n : ℕ) (v : Fin (n + 1) → ℕ) (hv : ∑ i, v i = n) :
    ∃ j k : Fin (n + 1), ∃ s : Fin (n + 1) → ℕ, Monotone s ∧
      (∑ i : Fin (n + 1), (s i : ℤ)) = ∑ i : Fin (n + 1), (i.val : ℤ) ∧
      (∀ m, 0 ≤ prefixSum (fun i : Fin (n + 1) => (s i : ℤ) - i.val) m) ∧
      ∀ i : Fin (n + 1), (v i : ℤ) =
        ((s ((i - j) + 1) : ℤ) - (((i - j) + 1 : Fin (n + 1)).val : ℤ)) -
          ((s (i - j) : ℤ) - ((i - j : Fin (n + 1)).val : ℤ)) + 1 - (if i = k then 1 else 0) := by
  obtain ⟨k, a, haSum, haDiff⟩ := centered_cycle n v hv
  obtain ⟨j, hRotate, hSum⟩ := cyclic_rotate_nonneg n a haSum
  let b := rotateFin n a j
  let sZ (i : Fin (n + 1)) := b i + (i.val : ℤ)
  have hDiff (i : Fin (n + 1)) : -1 ≤ b (i + 1) - b i := by
    unfold b
    simp only [rotate_apply]
    rw [← add_assoc, ← next_apply, haDiff]
    split <;> omega
  have hMono : Monotone sZ := by
    apply Fin.monotone_iff_le_succ.2
    intro i
    have hstep : i.castSucc + 1 = i.succ := by
      rw [← next_apply]
      unfold next
      have h : (i.castSucc : Fin (n + 1)).val + 1 < n + 1 := by
        change i.val + 1 < n + 1
        omega
      rw [dif_pos h]
      rfl
    have hb := hDiff i.castSucc
    rw [hstep] at hb
    change b i.castSucc + i.val ≤ b i.succ + ((i.val + 1 : ℕ) : ℤ)
    omega
  have hzero : 0 ≤ sZ 0 := by
    have h := hRotate 1
    rw [prefix_one] at h
    simpa [sZ, b] using h
  have hNonneg (i : Fin (n + 1)) : 0 ≤ sZ i := hzero.trans (hMono (Fin.zero_le i))
  let s (i : Fin (n + 1)) := (sZ i).toNat
  have hcast (i : Fin (n + 1)) : (s i : ℤ) = sZ i := Int.toNat_of_nonneg (hNonneg i)
  refine ⟨j, k, s, ?_, ?_, ?_, ?_⟩
  · intro i l h
    have h' := hMono h
    exact_mod_cast (show (s i : ℤ) ≤ (s l : ℤ) by simpa only [hcast] using h')
  · simp_rw [hcast, sZ, Finset.sum_add_distrib]
    rw [show (∑ i, b i) = 0 from hSum, zero_add]
  · intro m
    have he : (fun i : Fin (n + 1) => (s i : ℤ) - i.val) = b := by
      funext i
      rw [hcast]
      simp [sZ]
    simpa only [he] using hRotate m
  · intro i
    have ha₁ : b (i - j) = a i := by
      change rotateFin n a j (i - j) = a i
      rw [rotate_apply, add_comm j (i - j), sub_add_cancel]
    have ha₂ : b ((i - j) + 1) = a (next n i) := by
      change rotateFin n a j ((i - j) + 1) = a (next n i)
      rw [rotate_apply, ← add_assoc, add_comm j (i - j), sub_add_cancel, next_apply]
    simp only [hcast, sZ, add_sub_cancel_right, ha₁, ha₂, haDiff]
    ring

end TournamentScoreCounting

namespace TournamentDegreeTransfer

open OMA.S_arxiv_2009_06565
open scoped BigOperators

private noncomputable def outgoing {n : ℕ} (T : Tournament n) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (T.arc i)

private noncomputable def degree {n : ℕ} (T : Tournament n) (i : Fin n) : ℕ :=
  (outgoing T i).card

@[simp] private theorem mem_outgoing {n : ℕ} (T : Tournament n) (i j : Fin n) :
    j ∈ outgoing T i ↔ T.arc i j := by
  simp [outgoing]

private def flipArc {n : ℕ} (T : Tournament n) (u v : Fin n) (hne : u ≠ v) : Tournament n where
  arc x y := if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then ¬ T.arc x y else T.arc x y
  loopless x := by
    have he : ¬ ((x = u ∧ x = v) ∨ (x = v ∧ x = u)) := by
      rintro (⟨hu, hv⟩ | ⟨hv, hu⟩) <;> exact hne (hu.symm.trans hv)
    simp [he, T.loopless]
  orientation x y hxy := by
    have hswap : ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↔
        ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by
      constructor
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact Or.inr ⟨h₂, h₁⟩
        · exact Or.inl ⟨h₂, h₁⟩
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact Or.inr ⟨h₂, h₁⟩
        · exact Or.inl ⟨h₂, h₁⟩
    by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · simp [h, hswap.1 h, T.orientation y x hxy.symm]
    · have hr : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := fun h' => h (hswap.2 h')
      simp [h, hr, T.orientation x y hxy]

private theorem flip_arc_source {n : ℕ} (T : Tournament n) (u v : Fin n) (huv : u ≠ v)
    (h : T.arc u v) : outgoing (flipArc T u v huv) u = (outgoing T u).erase v := by
  ext x
  by_cases hx : x = v
  · subst x
    simp [flipArc, h]
  · simp [flipArc, huv, hx]

private theorem flip_arc_target {n : ℕ} (T : Tournament n) (u v : Fin n) (huv : u ≠ v)
    (h : T.arc u v) : outgoing (flipArc T u v huv) v = insert u (outgoing T v) := by
  have h' : ¬ T.arc v u := (T.orientation u v huv).1 h
  ext x
  by_cases hx : x = u
  · subst x
    simp [flipArc, h']
  · simp [flipArc, huv.symm, hx]

private theorem flip_arc_other {n : ℕ} (T : Tournament n) (u v x : Fin n) (huv : u ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) : outgoing (flipArc T u v huv) x = outgoing T x := by
  ext y
  simp [flipArc, hxu, hxv]

private theorem flip_degree {n : ℕ} (T : Tournament n) (u v : Fin n) (huv : u ≠ v)
    (h : T.arc u v) (x : Fin n) :
    ((degree (flipArc T u v huv) x : ℕ) : ℤ) =
      (degree T x : ℤ) - (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  by_cases hxu : x = u
  · subst x
    have hv : v ∈ outgoing T u := (mem_outgoing T u v).2 h
    have hc := Finset.card_erase_add_one hv
    unfold degree
    rw [flip_arc_source T u v huv h]
    simp [huv]
    omega
  · by_cases hxv : x = v
    · subst x
      have hu : u ∉ outgoing T v := by simpa using (T.orientation u v huv).1 h
      unfold degree
      rw [flip_arc_target T u v huv h, Finset.card_insert_of_notMem hu]
      simp [hxu]
    · unfold degree
      rw [flip_arc_other T u v x huv hxu hxv]
      simp [hxu, hxv]

theorem degree_transfer {n : ℕ} (T : Tournament n) (u v : Fin n) (hdeg : degree T v < degree T u) :
    ∃ U : Tournament n, ∀ x : Fin n,
      (degree U x : ℤ) = (degree T x : ℤ) - (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  have huv : u ≠ v := by intro he; subst v; exact (lt_irrefl _) hdeg
  by_cases h : T.arc u v
  · exact ⟨flipArc T u v huv, flip_degree T u v huv h⟩
  have hvu : T.arc v u := (T.orientation v u huv.symm).2 h
  have hpath : ∃ w : Fin n, T.arc u w ∧ T.arc w v := by
    by_contra! hn
    have hsub : insert u (outgoing T u) ⊆ outgoing T v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with he | hz
      · rw [he]
        exact (mem_outgoing T v u).2 hvu
      · have huz : T.arc u z := (mem_outgoing T u z).1 hz
        have hzv : z ≠ v := by intro he; subst z; exact h huz
        exact (mem_outgoing T v z).2 ((T.orientation v z hzv.symm).2 (hn z huz))
    have hc := Finset.card_le_card hsub
    have hne : u ∉ outgoing T u := by simpa using T.loopless u
    rw [Finset.card_insert_of_notMem hne] at hc
    unfold degree at hdeg
    omega
  obtain ⟨w, hu, hv⟩ := hpath
  have huw : u ≠ w := by intro he; subst w; exact T.loopless u hu
  have hwv : w ≠ v := by intro he; subst w; exact T.loopless v hv
  let U := flipArc T u w huw
  have hnew : U.arc w v := by simpa [U, flipArc, huw.symm, huv.symm] using hv
  refine ⟨flipArc U w v hwv, fun x => ?_⟩
  rw [flip_degree U w v hwv hnew, flip_degree T u w huw hu]
  ring

private def transitive (n : ℕ) : Tournament n where
  arc i j := j < i
  loopless := lt_irrefl
  orientation i j h :=
    ⟨fun hlt => not_lt_of_gt hlt, fun hlt => lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

private theorem transitive_degree (n : ℕ) (i : Fin n) : degree (transitive n) i = i.val := by
  unfold degree
  rw [← Fintype.card_fin i.val]
  symm
  refine Finset.card_bij (s := (Finset.univ : Finset (Fin i.val)))
    (fun j _ => ⟨j.val, j.isLt.trans i.isLt⟩) ?_ ?_ ?_
  · intro j _
    exact (mem_outgoing _ _ _).2 j.isLt
  · intro j _ k _ h
    exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
  · intro j hj
    have hlt : j.val < i.val := (mem_outgoing _ _ _).1 hj
    exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩

private theorem sum_degree_invariant {n : ℕ} (T U : Tournament n) :
    (∑ i : Fin n, (degree T i : ℤ)) = ∑ i : Fin n, (degree U i : ℤ) := by
  classical
  let hit (T : Tournament n) (i j : Fin n) : ℤ := if T.arc i j then 1 else 0
  have hcount (V : Tournament n) (i : Fin n) : degree V i = ∑ j : Fin n, hit V i j := by
    unfold degree outgoing
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : V.arc i j <;> simp [hit, h]
  have hpair (V : Tournament n) (i j : Fin n) :
      hit V i j + hit V j i = if i = j then 0 else 1 := by
    by_cases he : i = j
    · subst j
      simp [hit, V.loopless]
    · by_cases ha : V.arc i j
      · simp [hit, he, ha, (V.orientation i j he).1 ha]
      · simp [hit, he, ha, (V.orientation j i (Ne.symm he)).2 ha]
  have hdouble (V : Tournament n) :
      (∑ i : Fin n, (degree V i : ℤ)) + ∑ i : Fin n, (degree V i : ℤ) =
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else 1) := by
    simp_rw [hcount]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, hit V i j) = ∑ i : Fin n, ∑ j : Fin n, hit V j i :=
      Finset.sum_comm
    calc
      _ = (∑ i : Fin n, ∑ j : Fin n, hit V i j) + ∑ i : Fin n, ∑ j : Fin n, hit V j i :=
        congrArg (fun z => (∑ i : Fin n, ∑ j : Fin n, hit V i j) + z) hswap
      _ = _ := by
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hpair V i j
  linarith [hdouble T, hdouble U]

end TournamentDegreeTransfer

namespace TournamentDegreeTransfer

open OMA.S_arxiv_2009_06565 TournamentScoreCounting
open scoped BigOperators

theorem realize_degrees {n : ℕ} (s : Fin n → ℕ) (hmono : Monotone s)
    (htotal : (∑ i : Fin n, (s i : ℤ)) = ∑ i : Fin n, (i.val : ℤ))
    (hprefix : ∀ k, 0 ≤ prefixSum (fun i : Fin n => (s i : ℤ) - i.val) k) :
    ∃ T : Tournament n, ∀ i : Fin n, degree T i = s i := by
  classical
  let err (T : Tournament n) (i : Fin n) : ℤ := (s i : ℤ) - degree T i
  let feasible (T : Tournament n) : Prop := ∀ k, 0 ≤ prefixSum (err T) k
  let cost (T : Tournament n) : ℕ := ∑ i, (err T i).natAbs
  have hStart : feasible (transitive n) := by
    intro k
    simpa [err, transitive_degree] using hprefix k
  have hExists : ∃ r : ℕ, ∃ T : Tournament n, feasible T ∧ cost T = r :=
    ⟨cost (transitive n), transitive n, hStart, rfl⟩
  obtain ⟨T, hf, hmin⟩ := Nat.find_spec hExists
  by_cases hError : ∃ i, err T i ≠ 0
  · have hSum : ∑ i, err T i = 0 := by
      unfold err
      rw [Finset.sum_sub_distrib, sum_degree_invariant T (transitive n)]
      simp [transitive_degree, htotal]
    obtain ⟨i, j, hij, hi, hj, hslack⟩ := choose_transfer (err T) hSum hf hError
    have hijN : i ≠ j := ne_of_lt hij
    have hdeg : degree T i < degree T j := by
      have hs := hmono hij.le
      change 0 < (s i : ℤ) - degree T i at hi
      change (s j : ℤ) - degree T j < 0 at hj
      omega
    obtain ⟨U, hdegU⟩ := degree_transfer T j i hdeg
    have hchange (a : Fin n) :
        err U a = err T a + (if a = j then 1 else 0) - (if a = i then 1 else 0) := by
      unfold err
      rw [hdegU]
      ring
    have hfeasU : feasible U := by
      intro k
      have hc : prefixSum (err U) k =
          prefixSum (err T) k + (if j.val < k then 1 else 0) - (if i.val < k then 1 else 0) := by
        unfold prefixSum
        simp_rw [hchange, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp [Finset.mem_filter]
      rw [hc]
      have hbase := hf k
      have hlt : i.val < j.val := hij
      by_cases hleft : i.val < k <;> by_cases hright : j.val < k
      · simp [hleft, hright, hbase]
      · have hpos := hslack k hleft (by omega)
        simp [hleft, hright]
        omega
      · omega
      · simp [hleft, hright, hbase]
    have decrease (a : Fin n) : (err U a).natAbs + (if a = i then 1 else 0) +
        (if a = j then 1 else 0) = (err T a).natAbs := by
      by_cases hi' : a = i
      · subst a
        have hc : err U i = err T i - 1 := by simpa [hijN] using hchange i
        have hU : 0 ≤ err U i := by omega
        have hAbs : ((err U i).natAbs : ℤ) + 1 = ((err T i).natAbs : ℤ) := by
          rw [Int.natAbs_of_nonneg hU, Int.natAbs_of_nonneg hi.le]
          omega
        simp only [if_pos rfl, if_neg hijN, add_zero]
        exact_mod_cast hAbs
      · by_cases hj' : a = j
        · subst a
          have hc : err U j = err T j + 1 := by simpa [hi'] using hchange j
          have hU : err U j ≤ 0 := by omega
          have hAbs : ((err U j).natAbs : ℤ) + 1 = ((err T j).natAbs : ℤ) := by
            rw [Int.ofNat_natAbs_of_nonpos hU, Int.ofNat_natAbs_of_nonpos hj.le]
            omega
          simp only [if_pos rfl, if_neg hi', add_zero]
          exact_mod_cast hAbs
        · have hc : err U a = err T a := by simpa [hi', hj'] using hchange a
          simp [hc, hi', hj']
    have hc : cost U + 1 + 1 = cost T := by
      have he := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun a _ => decrease a)
      simpa [cost, Finset.sum_add_distrib] using he
    have hbest : Nat.find hExists ≤ cost U := Nat.find_min' hExists ⟨U, hfeasU, rfl⟩
    omega
  · refine ⟨T, fun i => ?_⟩
    have hEq : err T i = 0 := by
      by_contra h
      exact hError ⟨i, h⟩
    change (s i : ℤ) - degree T i = 0 at hEq
    omega

end TournamentDegreeTransfer

namespace TournamentDegreeTransfer

open OMA.S_arxiv_2009_06565 TournamentScoreCounting
open Set
open scoped BigOperators

private theorem finite_scores (n : ℕ) : (range (score (n := n))).Finite := by
  classical
  let code (T : Tournament n) (i j : Fin n) : Bool := decide (T.arc i j)
  have hcode : Function.Injective code := by
    intro T U h
    have he : T.arc = U.arc := by
      funext i j
      have heq : code T i j = code U i j := congrFun (congrFun h i) j
      apply propext
      change decide (T.arc i j) = decide (U.arc i j) at heq
      exact decide_eq_decide.mp heq
    cases T
    cases U
    cases he
    rfl
  letI : Finite (Tournament n) := Finite.of_injective code hcode
  exact Set.finite_range _

private theorem score_as_list {n : ℕ} (T : Tournament n) :
    score T = ((List.ofFn (degree T) : List ℕ) : Multiset ℕ) := by
  have hList : ((List.finRange n : List (Fin n)) : Multiset (Fin n)) = Finset.univ.val := by
    rw [← Fin.sort_univ]
    exact Multiset.sort_eq _ _
  change Finset.univ.val.map (degree T) = _
  rw [← hList, Multiset.map_coe]
  simp only [List.finRange, List.map_ofFn]
  rfl

private theorem sorted_degrees_eq {n : ℕ} (T U : Tournament n)
    (hT : Monotone (degree T)) (hU : Monotone (degree U)) (hs : score T = score U) :
    degree T = degree U := by
  rw [score_as_list, score_as_list] at hs
  have hPerm := Multiset.coe_eq_coe.mp hs
  have hEq := hPerm.eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr fun _ _ h => hT h.le) (List.pairwise_ofFn.mpr fun _ _ h => hU h.le)
  funext i
  have h := congrArg (fun l : List ℕ => l[i.val]?) hEq
  simpa [i.isLt] using h

private def compositionCounts {n : ℕ} (c : Sym (Fin (n + 1)) n) (i : Fin (n + 1)) : ℕ :=
  (c : Multiset (Fin (n + 1))).count i

private theorem compositionCounts_sum {n : ℕ} (c : Sym (Fin (n + 1)) n) : ∑ i, compositionCounts c i = n :=
  (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).trans c.property

private theorem composition_injection (n : ℕ) :
    ∃ f : Sym (Fin (n + 1)) n → (range (score (n := n + 1))) × Fin (n + 1) × Fin (n + 1),
      Function.Injective f := by
  classical
  have hEnc (c : Sym (Fin (n + 1)) n) : ∃ j k : Fin (n + 1), ∃ T : Tournament (n + 1),
      Monotone (degree T) ∧ ∀ i : Fin (n + 1), (compositionCounts c i : ℤ) =
        ((degree T ((i - j) + 1) : ℤ) - (((i - j) + 1 : Fin (n + 1)).val : ℤ)) -
          ((degree T (i - j) : ℤ) - ((i - j : Fin (n + 1)).val : ℤ)) + 1 - (if i = k then 1 else 0) := by
    obtain ⟨j, k, s, hMono, hSum, hPrefix, hRecover⟩ :=
      encode_composition n (compositionCounts c) (compositionCounts_sum c)
    obtain ⟨T, hT⟩ := realize_degrees s hMono hSum hPrefix
    have hD : degree T = s := funext hT
    refine ⟨j, k, T, ?_, ?_⟩
    · rwa [hD]
    · rwa [hD]
  choose j k T hMono hRecover using hEnc
  let f (c : Sym (Fin (n + 1)) n) : (range (score (n := n + 1))) × Fin (n + 1) × Fin (n + 1) :=
    (⟨score (T c), Set.mem_range_self (T c)⟩, j c, k c)
  refine ⟨f, ?_⟩
  intro a b h
  have hS : score (T a) = score (T b) := congrArg (fun x => x.1.val) h
  have hJ : j a = j b := congrArg (fun x => x.2.1) h
  have hK : k a = k b := congrArg (fun x => x.2.2) h
  have hd := sorted_degrees_eq (T a) (T b) (hMono a) (hMono b) hS
  apply Sym.ext
  apply Multiset.ext.mpr
  intro i
  have hC := hRecover a i
  rw [hJ, hK, hd, ← hRecover b i] at hC
  exact_mod_cast hC

theorem score_count_lower (n : ℕ) :
    n.centralBinom ≤ (range (score (n := n + 1))).ncard * (n + 1)^2 := by
  classical
  letI : Finite ↥(range (score (n := n + 1))) := (finite_scores (n + 1)).to_subtype
  obtain ⟨f, hf⟩ := composition_injection n
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin] at h
  have hSize : Nat.card (Sym (Fin (n + 1)) n) = (2 * n).choose n := by
    rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin, show n + 1 + n - 1 = 2 * n by omega]
  rw [hSize] at h
  simpa only [Nat.centralBinom, Nat.card_coe_set_eq, pow_two] using h

end TournamentDegreeTransfer

namespace TournamentDegreeTransfer

open OMA.S_arxiv_2009_06565 TournamentLinking Set
open scoped BigOperators

private def block {m n : ℕ} (f : Fin m ↪o Fin n) : Finset (Fin n) := Finset.univ.map f.toEmbedding

private theorem mem_block {m n : ℕ} (f : Fin m ↪o Fin n) (a : Fin n) :
    a ∈ block f ↔ ∃ i, f i = a := by simp [block]

private theorem image_mem_block {m n : ℕ} (f : Fin m ↪o Fin n) (i : Fin m) : f i ∈ block f :=
  (mem_block f _).2 ⟨i, rfl⟩

private noncomputable def blockIndex {m n : ℕ} (f : Fin m ↪o Fin n) {a : Fin n}
    (h : a ∈ block f) : Fin m := Classical.choose ((mem_block f _).1 h)

private theorem blockIndex_eq {m n : ℕ} (f : Fin m ↪o Fin n) {a : Fin n} (h : a ∈ block f) :
    f (blockIndex f h) = a := Classical.choose_spec ((mem_block f _).1 h)

private theorem blockIndex_image {m n : ℕ} (f : Fin m ↪o Fin n) (i : Fin m) (h : f i ∈ block f) :
    blockIndex f h = i := f.injective (blockIndex_eq f h)

private noncomputable def replaceBlock {m n : ℕ} (T : Tournament n) (R : Tournament m) (f : Fin m ↪o Fin n) :
    Tournament n where
  arc a b := if ha : a ∈ block f then
    if hb : b ∈ block f then R.arc (blockIndex f ha) (blockIndex f hb) else T.arc a b
    else T.arc a b
  loopless a := by
    by_cases ha : a ∈ block f <;> simp [ha, T.loopless, R.loopless]
  orientation a b hab := by
    by_cases ha : a ∈ block f <;> by_cases hb : b ∈ block f
    · have hi : blockIndex f ha ≠ blockIndex f hb := by
        intro h
        exact hab ((blockIndex_eq f ha).symm.trans ((congrArg f h).trans (blockIndex_eq f hb)))
      simpa only [dif_pos ha, dif_pos hb] using R.orientation _ _ hi
    · simpa only [dif_pos ha, dif_neg hb] using T.orientation a b hab
    · simpa only [dif_neg ha, dif_pos hb] using T.orientation a b hab
    · simpa only [dif_neg ha, dif_neg hb] using T.orientation a b hab

private theorem replaceBlock_external {m n : ℕ} (T : Tournament n) (R : Tournament m) (f : Fin m ↪o Fin n)
    (a : Fin n) (ha : a ∉ block f) : degree (replaceBlock T R f) a = degree T a := by
  have h : outgoing (replaceBlock T R f) a = outgoing T a := by
    ext b
    simp [replaceBlock, ha]
  exact congrArg Finset.card h

private theorem replaceBlock_internal {m n : ℕ} (T : Tournament n) (R : Tournament m) (f : Fin m ↪o Fin n)
    (i j : Fin m) : (replaceBlock T R f).arc (f i) (f j) ↔ R.arc i j := by
  simp only [replaceBlock, dif_pos (image_mem_block f i), dif_pos (image_mem_block f j), blockIndex_image]

private noncomputable def externalOutgoing {n : ℕ} (T : Tournament n) (S : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) := (outgoing T a).filter fun b => b ∉ S

@[simp] private theorem mem_external {n : ℕ} (T : Tournament n) (S : Finset (Fin n)) (a b : Fin n) :
    b ∈ externalOutgoing T S a ↔ T.arc a b ∧ b ∉ S := by simp [externalOutgoing]

private theorem internal_degree_split {m n : ℕ} (U : Tournament n) (R : Tournament m) (f : Fin m ↪o Fin n)
    (h : ∀ i j, U.arc (f i) (f j) ↔ R.arc i j) (i : Fin m) :
    degree U (f i) = degree R i + (externalOutgoing U (block f) (f i)).card := by
  let p (a : Fin n) : Prop := a ∈ block f
  have hEq : (outgoing U (f i)).filter p = (outgoing R i).map f.toEmbedding := by
    ext a
    constructor
    · intro ha
      obtain ⟨hA, hB⟩ := Finset.mem_filter.mp ha
      obtain ⟨j, rfl⟩ := (mem_block f a).1 hB
      exact Finset.mem_map.mpr ⟨j, (mem_outgoing R i j).2 ((h i j).1 ((mem_outgoing U _ _).1 hA)), rfl⟩
    · rintro ha
      obtain ⟨j, hJ, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_filter.mpr ⟨(mem_outgoing _ _ _).2 ((h i j).2 ((mem_outgoing R _ _).1 hJ)), image_mem_block f j⟩
  have hSplit := Finset.card_filter_add_card_filter_not (s := outgoing U (f i)) p
  rw [hEq, Finset.card_map] at hSplit
  exact hSplit.symm

private theorem signs_of_sum_zero {n : ℕ} (v : Fin n → ℤ) (hs : ∑ i, v i = 0) (z : Fin n) (hz : v z ≠ 0) :
    (∃ u, 0 < v u) ∧ (∃ w, v w < 0) := by
  constructor
  · by_contra! hn
    have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
      (f := v) (g := fun _ => (0 : ℤ)) (fun i _ => hn i) ⟨z, Finset.mem_univ z, lt_of_le_of_ne (hn z) hz⟩
    simpa [hs] using hlt
  · by_contra! hn
    have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => (0 : ℤ)) (g := v) (fun i _ => hn i)
      ⟨z, Finset.mem_univ z, lt_of_le_of_ne (hn z) hz.symm⟩
    simpa [hs] using hlt

private theorem exterior_transfer {m n : ℕ} (U : Tournament n) (R : Tournament m) (f : Fin m ↪o Fin n)
    (h : ∀ i j, U.arc (f i) (f j) ↔ R.arc i j) (d : ℕ) (hReg : ∀ i, degree R i = d)
    (u v : Fin n) (hu : u ∈ block f) (hv : v ∈ block f) (hlt : degree U v < degree U u) :
    ∃ V : Tournament n, (∀ i j, V.arc (f i) (f j) ↔ R.arc i j) ∧ ∀ x : Fin n,
      (degree V x : ℤ) = (degree U x : ℤ) - (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  obtain ⟨i, rfl⟩ := (mem_block f u).1 hu
  obtain ⟨j, rfl⟩ := (mem_block f v).1 hv
  have hCard : (externalOutgoing U (block f) (f j)).card < (externalOutgoing U (block f) (f i)).card := by
    rw [internal_degree_split U R f h, internal_degree_split U R f h, hReg, hReg] at hlt
    omega
  obtain ⟨w, hW, hN⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
  obtain ⟨hwA, hw⟩ := (mem_external _ _ _ _).1 hW
  have hiw : f i ≠ w := fun he => hw (he ▸ hu)
  have hwj : w ≠ f j := fun he => hw (he.symm ▸ hv)
  have hij : f i ≠ f j := by intro he; rw [he] at hlt; exact (lt_irrefl _) hlt
  have hwB : U.arc w (f j) := (U.orientation w (f j) hwj).2 (fun he => hN ((mem_external _ _ _ _).2 ⟨he, hw⟩))
  let W := flipArc U (f i) w hiw
  have hNew : W.arc w (f j) := by simpa [W, flipArc, hiw.symm, hij.symm] using hwB
  let V := flipArc W w (f j) hwj
  refine ⟨V, ?_, fun x => ?_⟩
  · intro a b
    have hAw : f a ≠ w := fun he => hw (he ▸ image_mem_block f a)
    have hBw : f b ≠ w := fun he => hw (he ▸ image_mem_block f b)
    simpa [V, W, flipArc, hAw, hBw] using h a b
  · dsimp only [V, W]
    rw [flip_degree _ _ _ _ hNew, flip_degree _ _ _ _ hwA]
    ring

private theorem replacement_preserves_scores {m n : ℕ} (T : Tournament n) (R : Tournament m) (f : Fin m ↪o Fin n)
    (d : ℕ) (hReg : ∀ i, degree R i = d) (e : ℕ) (hEq : ∀ a ∈ block f, degree T a = e) :
    ∃ V : Tournament n, score V = score T ∧ restrictTournament V f = R := by
  classical
  let err (U : Tournament n) (i : Fin n) : ℤ := (degree U i : ℤ) - degree T i
  let cost (U : Tournament n) : ℕ := ∑ i, (err U i).natAbs
  let feasible (U : Tournament n) : Prop :=
    (∀ i ∉ block f, degree U i = degree T i) ∧ ∀ i j, U.arc (f i) (f j) ↔ R.arc i j
  have hFeas : feasible (replaceBlock T R f) := ⟨replaceBlock_external T R f, replaceBlock_internal T R f⟩
  have hex : ∃ v : ℕ, ∃ U : Tournament n, feasible U ∧ cost U = v := ⟨_, _, hFeas, rfl⟩
  obtain ⟨U, hU, hMin⟩ := Nat.find_spec hex
  by_cases hz : ∃ i, err U i ≠ 0
  · exfalso
    obtain ⟨z, hz⟩ := hz
    have hsum : ∑ i, err U i = 0 := by
      simp only [err, Finset.sum_sub_distrib, sum_degree_invariant U T, sub_self]
    obtain ⟨⟨u, hPos⟩, ⟨v, hNeg⟩⟩ := signs_of_sum_zero (err U) hsum z hz
    have hZero (i : Fin n) (hi : i ∉ block f) : err U i = 0 := by simp [err, hU.1 i hi]
    have hu : u ∈ block f := by by_contra h; have := hZero u h; omega
    have hv : v ∈ block f := by by_contra h; have := hZero v h; omega
    have hUV : degree U v < degree U u := by
      have hu' : 0 < (degree U u : ℤ) - e := by simpa [err, hEq u hu] using hPos
      have hv' : (degree U v : ℤ) - e < 0 := by simpa [err, hEq v hv] using hNeg
      omega
    have huv : u ≠ v := by intro h; rw [h] at hUV; exact (lt_irrefl _) hUV
    obtain ⟨V, hIn, hChange⟩ := exterior_transfer U R f hU.2 d hReg u v hu hv hUV
    have hDelta (x : Fin n) : err V x = err U x - (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
      unfold err
      rw [hChange]
      ring
    have hNew : feasible V := by
      refine ⟨fun x hx => ?_, hIn⟩
      have hxU : x ≠ u := fun he => hx (he.symm ▸ hu)
      have hxV : x ≠ v := fun he => hx (he.symm ▸ hv)
      have h0 := hDelta x
      simp [hxU, hxV, hZero x hx] at h0
      change (degree V x : ℤ) - degree T x = 0 at h0
      omega
    have hAbs (x : Fin n) : (err V x).natAbs + (if x = u then 1 else 0) + (if x = v then 1 else 0) =
        (err U x).natAbs := by
      by_cases hx : x = u
      · subst x
        have hE : err V u = err U u - 1 := by simpa [huv] using hDelta u
        have hV : 0 ≤ err V u := by omega
        have hz' : ((err V u).natAbs : ℤ) + 1 = ((err U u).natAbs : ℤ) := by
          rw [Int.natAbs_of_nonneg hV, Int.natAbs_of_nonneg hPos.le]
          omega
        rw [if_pos rfl, if_neg huv, add_zero]
        exact_mod_cast hz'
      · by_cases hy : x = v
        · subst x
          have hE : err V v = err U v + 1 := by simpa [hx] using hDelta v
          have hV : err V v ≤ 0 := by omega
          have hz' : ((err V v).natAbs : ℤ) + 1 = ((err U v).natAbs : ℤ) := by
            rw [Int.ofNat_natAbs_of_nonpos hV, Int.ofNat_natAbs_of_nonpos hNeg.le]
            omega
          rw [if_neg hx, if_pos rfl, add_zero]
          exact_mod_cast hz'
        · have hE : err V x = err U x := by simpa [hx, hy] using hDelta x
          simp [hx, hy, hE]
    have hDecrease : cost V + 1 + 1 = cost U := by
      have he := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun x _ => hAbs x)
      simpa [cost, Finset.sum_add_distrib] using he
    have hBest : Nat.find hex ≤ cost V := Nat.find_min' hex ⟨V, hNew, rfl⟩
    omega
  · have hDeg : degree U = degree T := by
      funext x
      have hx : err U x = 0 := by by_contra h; exact hz ⟨x, h⟩
      change (degree U x : ℤ) - degree T x = 0 at hx
      omega
    have hArc : (restrictTournament U f).arc = R.arc := funext fun i => funext fun j => propext (hU.2 i j)
    exact ⟨U, by simp only [score_as_list, hDeg], tournaments_eq hArc⟩

end TournamentDegreeTransfer

namespace TournamentDegreeTransfer

open OMA.S_arxiv_2009_06565 TournamentLinking Set
open scoped BigOperators

private theorem regular17_degree (i : Fin 17) : degree regular17 i = 8 := by
  have h (dec : DecidablePred (regularArc i)) :
      outgoing regular17 i = @Finset.filter _ (regularArc i) dec Finset.univ := by
    ext j
    simp [regular17]
  exact (congrArg Finset.card (h _)).trans (regular17_card i)

private theorem degree_lt_size {n : ℕ} (T : Tournament n) (i : Fin n) : degree T i < n := by
  have he := Finset.card_erase_add_one (Finset.mem_univ i)
  have hs : outgoing T i ⊆ (Finset.univ : Finset (Fin n)).erase i := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    subst j
    exact T.loopless i ((mem_outgoing T i i).1 hj)
  have hc := Finset.card_le_card hs
  simp only [Finset.card_univ, Fintype.card_fin] at he
  unfold degree
  omega

private theorem score_mem_lt {n : ℕ} (T : Tournament n) {d : ℕ} (h : d ∈ score T) : d < n := by
  rw [score_as_list, Multiset.mem_coe, List.mem_ofFn] at h
  obtain ⟨i, rfl⟩ := h
  exact degree_lt_size T i

private theorem score_card {n : ℕ} (T : Tournament n) : (score T).card = n := by rw [score_as_list]; simp

private theorem score_count_card {n : ℕ} (T : Tournament n) (d : ℕ) : (score T).count d =
    (Finset.univ.filter fun i => d = degree T i).card := by
  change (Finset.univ.val.map (degree T)).count d = _
  rw [Multiset.count_map]
  rfl

private theorem multiplicity_bound (h8 : ¬ IsLinkless directed8) {n : ℕ} {s : Multiset ℕ}
    (hs : s ∈ linklessScores n) (d : ℕ) : s.count d < 17 := by
  classical
  by_contra! hC
  obtain ⟨⟨T, rfl⟩, hAll⟩ := hs
  let S : Finset (Fin n) := Finset.univ.filter fun i => d = degree T i
  have hS : 17 ≤ S.card := (score_count_card T d) ▸ hC
  let f := S.orderEmbOfCardLe hS
  have hDeg : ∀ a ∈ block f, degree T a = d := by
    intro a ha
    obtain ⟨i, rfl⟩ := (mem_block f a).1 ha
    exact (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem S hS i)).2.symm
  obtain ⟨V, hVs, hV⟩ := replacement_preserves_scores T regular17 f 8 regular17_degree d hDeg
  exact regular17_not_linkless h8 (hV ▸ linkless_restrict (hAll V hVs) f)

private def balancedCounts (n : ℕ) : Finset (Fin n → Fin 17) :=
  Finset.univ.filter fun f => (∑ i, (f i).val) = n

private theorem linkless_counts_bound (h8 : ¬ IsLinkless directed8) (n : ℕ) :
    (linklessScores n).ncard ≤ (balancedCounts n).card := by
  classical
  let f (s : ↥(linklessScores n)) (i : Fin n) : Fin 17 := ⟨s.val.count i.val, multiplicity_bound h8 s.property _⟩
  have hMem (s : ↥(linklessScores n)) {a : ℕ} (ha : a ∈ s.val) : a < n := by
    obtain ⟨T, hT⟩ := s.property.1
    exact score_mem_lt T (hT ▸ ha)
  have hSum (s : ↥(linklessScores n)) : ∑ i : Fin n, (f s i).val = n := by
    have h : ∀ a ∈ s.val, a ∈ Finset.range n := fun _ ha => Finset.mem_range.mpr (hMem s ha)
    obtain ⟨T, hT⟩ := s.property.1
    change (∑ i : Fin n, s.val.count i.val) = n
    rw [Fin.sum_univ_eq_sum_range (s.val.count ·), Multiset.sum_count_eq_card h, ← hT, score_card]
  let enc (s : ↥(linklessScores n)) : ↥(balancedCounts n) := ⟨f s, by simp [balancedCounts, hSum]⟩
  have hInj : Function.Injective enc := by
    intro a b h
    have hf : f a = f b := congrArg Subtype.val h
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro d
    by_cases hd : d < n
    · exact congrArg Fin.val (congrFun hf ⟨d, hd⟩)
    · have ha : d ∉ a.val := fun he => hd (hMem a he)
      have hb : d ∉ b.val := fun he => hd (hMem b he)
      rw [Multiset.count_eq_zero_of_notMem ha, Multiset.count_eq_zero_of_notMem hb]
  have h := Nat.card_le_card_of_injective enc hInj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

private noncomputable def decay : ℝ := 1 - (1 / 2 : ℝ)^17

private theorem weighted_counts_bound (n : ℕ) : ((balancedCounts n).card : ℝ) ≤ (4 * decay)^n := by
  classical
  let w (f : Fin n → Fin 17) : ℝ := ∏ i : Fin n, (1 / 2 : ℝ)^((f i).val)
  have hw (f : Fin n → Fin 17) (hf : f ∈ balancedCounts n) : w f = (1 / 2 : ℝ)^n := by
    have he := (Finset.mem_filter.mp hf).2
    change (∑ i : Fin n, (f i).val) = n at he
    unfold w
    rw [Finset.prod_pow_eq_pow_sum, he]
  have hW : ((balancedCounts n).card : ℝ) * (1 / 2 : ℝ)^n ≤ (2 * decay)^n := by
    calc
      _ = ∑ f ∈ balancedCounts n, w f := by
        rw [Finset.sum_congr (rfl : balancedCounts n = balancedCounts n) hw, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f : Fin n → Fin 17, w f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun f _ _ => by unfold w; positivity)
      _ = _ := by
        have hsum : (∑ k : Fin 17, (1 / 2 : ℝ)^k.val) = 2 * decay := by norm_num [decay, Fin.sum_univ_succ]
        simpa only [hsum] using (Fintype.sum_pow (fun k : Fin 17 => (1 / 2 : ℝ)^k.val) n).symm
  calc
    ((balancedCounts n).card : ℝ) = (((balancedCounts n).card : ℝ) * (1 / 2 : ℝ)^n) * 2^n := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    _ ≤ ((2 * decay)^n) * 2^n := mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by rw [← mul_pow]; ring_nf

theorem score_count_upper (h8 : ¬ IsLinkless directed8) (n : ℕ) :
    ((linklessScores n).ncard : ℝ) ≤ (4 * decay)^n :=
  (by exact_mod_cast linkless_counts_bound h8 n : ((linklessScores n).ncard : ℝ) ≤ ((balancedCounts n).card : ℝ)).trans
    (weighted_counts_bound n)

end TournamentDegreeTransfer

namespace TournamentDegreeTransfer

open OMA.S_arxiv_2009_06565 TournamentLinking Set Filter

private theorem score_pow_lower (n : ℕ) : (4 : ℝ)^(n + 1) ≤
    8 * ((n : ℝ) + 1)^3 * ((range (score (n := n + 1))).ncard : ℝ) := by
  let D : ℕ := (range (score (n := n + 1))).ncard
  have h₁ : (4 : ℕ)^n ≤ (2 * n + 1) * n.centralBinom := by
    calc
      (4 : ℕ)^n = ∑ i ∈ Finset.range (2 * n + 1), (2 * n).choose i := by
        rw [Nat.sum_range_choose, pow_mul] <;> norm_num
      _ ≤ ∑ _i ∈ Finset.range (2 * n + 1), n.centralBinom :=
        Finset.sum_le_sum (fun i _ => Nat.choose_le_centralBinom i n)
      _ = _ := by simp
  have h₂ := Nat.mul_le_mul_left (2 * n + 1) (score_count_lower n)
  have h₃ : (4 : ℕ)^n ≤ (2 * n + 1) * (D * (n + 1)^2) := h₁.trans h₂
  have h₄ : (4 : ℝ)^n ≤ (2 * (n : ℝ) + 1) * ((D : ℝ) * ((n : ℝ) + 1)^2) := by exact_mod_cast h₃
  calc
    (4 : ℝ)^(n + 1) = 4 * 4^n := by rw [pow_succ, mul_comm]
    _ ≤ 4 * ((2 * (n : ℝ) + 1) * ((D : ℝ) * ((n : ℝ) + 1)^2)) := mul_le_mul_of_nonneg_left h₄ (by norm_num)
    _ = (4 * (2 * (n : ℝ) + 1)) * ((D : ℝ) * ((n : ℝ) + 1)^2) := by ring
    _ ≤ (8 * ((n : ℝ) + 1)) * ((D : ℝ) * ((n : ℝ) + 1)^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by change _ = 8 * ((n : ℝ) + 1)^3 * (D : ℝ); ring

private theorem ratio_bound (h8 : ¬ IsLinkless directed8) (n : ℕ) :
    ((linklessScores (n + 1)).ncard : ℝ) / ((range (score (n := n + 1))).ncard : ℝ) ≤
      8 * ((n : ℝ) + 1)^3 * decay^(n + 1) := by
  let A : ℝ := (linklessScores (n + 1)).ncard
  let D : ℝ := (range (score (n := n + 1))).ncard
  let P : ℝ := 8 * ((n : ℝ) + 1)^3
  have hL : (4 : ℝ)^(n + 1) ≤ P * D := score_pow_lower n
  have h₄ : 0 < (4 : ℝ)^(n + 1) := by positivity
  have hd : 0 < D := (mul_pos_iff_of_pos_left (show 0 < P by dsimp [P]; positivity)).1 (h₄.trans_le hL)
  have hInv : 1 / D ≤ P / (4 : ℝ)^(n + 1) := by
    apply (div_le_div_iff₀ hd h₄).2
    rwa [one_mul]
  have hU : A ≤ (4 * decay)^(n + 1) := score_count_upper h8 (n + 1)
  have hUn : 0 ≤ (4 * decay)^(n + 1) := (show 0 ≤ A by dsimp [A]; positivity).trans hU
  change A / D ≤ P * decay^(n + 1)
  calc
    A / D = A * (1 / D) := by rw [mul_one_div]
    _ ≤ (4 * decay)^(n + 1) * (P / (4 : ℝ)^(n + 1)) :=
      mul_le_mul hU hInv (by positivity) hUn
    _ = P * decay^(n + 1) := by
      rw [mul_pow]
      field_simp [ne_of_gt h₄] <;> ring

theorem linkless_ratio_limit (h8 : ¬ IsLinkless directed8) :
    Tendsto (fun n : ℕ =>
      ((linklessScores n).ncard : ℝ) / ((range (score (n := n))).ncard : ℝ)) atTop (nhds 0) := by
  have hD : |decay| < 1 := by norm_num [decay]
  have hG := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3 hD
  have hT : Tendsto (fun n : ℕ => 8 * (n : ℝ)^3 * decay^n) atTop (nhds 0) := by
    simpa only [mul_assoc, mul_zero] using
      (tendsto_const_nhds (x := (8 : ℝ))).mul hG
  apply squeeze_zero' _ _ hT
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    cases n with
    | zero => omega
    | succ n => simpa only [Nat.cast_succ] using ratio_bound h8 n

end TournamentDegreeTransfer

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_06565.main :=
  TournamentDegreeTransfer.linkless_ratio_limit TournamentLinking.directed8_not_linkless
