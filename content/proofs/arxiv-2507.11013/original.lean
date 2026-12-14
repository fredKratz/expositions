import OMAStatements.S_arxiv_2507_11013

namespace OMA.S_arxiv_2507_11013

open Set

private abbrev E := Space 3

private def vec (a b c : ℝ) : E := WithLp.toLp 2 ![a, b, c]

private def raw (i : Fin 6) : E :=
  ![vec 1 0 0, vec 0 1 0, vec 0 0 1, vec 1 1 1, vec 0 (-2) (-5), vec (-1) (-2) (-5)] i

private def offset (i : Fin 6) : ℝ := ![1, 1, 1, 0, 1, 2] i

private noncomputable def value (i : Fin 6) (x : E) : ℝ := inner ℝ (raw i) x

private theorem value_vec (i : Fin 6) (a b c : ℝ) :
    value i (vec a b c) = ![a, b, c, a+b+c, -2*b-5*c, -a-2*b-5*c] i := by
  fin_cases i <;>
    norm_num [value, raw, vec, PiLp.inner_apply, Fin.sum_univ_succ, real_inner_comm,
      Real.inner_apply] <;> ring

private theorem vec_coords (x : E) : vec (x.ofLp 0) (x.ofLp 1) (x.ofLp 2) = x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

private theorem value_coords (i : Fin 6) (x : E) :
    value i x =
      ![x.ofLp 0, x.ofLp 1, x.ofLp 2, x.ofLp 0+x.ofLp 1+x.ofLp 2,
        -2*x.ofLp 1-5*x.ofLp 2, -x.ofLp 0-2*x.ofLp 1-5*x.ofLp 2] i := by
  nth_rw 1 [← vec_coords x]
  apply value_vec

private theorem value_sub (i : Fin 6) (x t : E) :
    value i (x - t) = value i x - value i t := inner_sub_right ..

private theorem value_add (i : Fin 6) (x t : E) :
    value i (x + t) = value i x + value i t := inner_add_right ..

private theorem value_smul (i : Fin 6) (r : ℝ) (x : E) :
    value i (r • x) = r * value i x := real_inner_smul_right ..

@[local simp] private theorem value_zero (i : Fin 6) : value i 0 = 0 := inner_zero_right ..

private theorem value_continuous (i : Fin 6) : Continuous (value i) :=
  continuous_const.inner continuous_id

private theorem value_sum (x : E) : value 3 x = value 0 x + value 1 x + value 2 x := by
  simp [value_coords]

private theorem value_cycle (x : E) : value 5 x + value 0 x + 2 * value 1 x + 5 * value 2 x = 0 := by
  simp [value_coords]
  ring

private theorem value_cycle' (x : E) : value 4 x + 2 * value 1 x + 5 * value 2 x = 0 := by
  simp [value_coords]
  ring

private theorem value_relation (x : E) : value 4 x = value 5 x + value 0 x := by
  simp [value_coords]
  ring

private def K : Set E := {x | ∀ i, value i x ≤ offset i}

private noncomputable def point (i : Fin 5) : E :=
  ![vec 1 (-2) (9/10), vec (-2) 1 (9/10), vec (-2) (9/10) 1,
    vec (1/4) (-5/4) (1/2), vec (-1/4) (-1) (9/20)] i

private noncomputable def shift (i : Fin 5) : E :=
  ![vec (-1/20) 0 0, vec 0 (-1/20) 0, vec 0 0 (-1/20),
    vec 0 (11/20) 0, vec (21/10) 0 0] i

private noncomputable def facetPoint (i : Fin 6) : E :=
  ![vec 1 (-2) (9/10), vec (-2) 1 (9/10), vec (-2) (9/10) 1,
    vec 0 0 0, vec 0 (-1/2) 0, vec (-2) 0 0] i

private theorem facetPoint_eq (i : Fin 6) : value i (facetPoint i) = offset i := by
  fin_cases i <;> norm_num [facetPoint, value_vec, offset, Matrix.cons_val_succ',
    Matrix.cons_val_zero']

set_option maxHeartbeats 1000000 in
private theorem facetPoint_lt (i j : Fin 6) (h : j ≠ i) : value j (facetPoint i) < offset j := by
  fin_cases i <;> fin_cases j <;> first | contradiction |
    norm_num [facetPoint, value_vec, offset, Matrix.cons_val_succ', Matrix.cons_val_zero']

private theorem center_lt (i : Fin 6) : value i (vec (-1/10) (-1/10) (-1/10)) < offset i := by
  fin_cases i <;> norm_num [value_vec, offset]

private theorem K_closed : IsClosed K := by
  have eq : K = ⋂ i, {x | value i x ≤ offset i} := by ext; simp [K]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_le (value_continuous i) continuous_const

private theorem K_compact : IsCompact K := by
  let C := Set.Icc (fun _ : Fin 3 => (-9 : ℝ)) (fun _ => (1 : ℝ))
  have hc : IsCompact ((WithLp.toLp 2 : (Fin 3 → ℝ) → E) '' C) :=
    isCompact_Icc.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous
  apply hc.of_isClosed_subset K_closed
  intro x hx
  refine ⟨x.ofLp, ?_, rfl⟩
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h5 := hx 5
  simp [value_coords, offset] at h0 h1 h2 h5
  constructor
  · change ∀ i : Fin 3, -9 ≤ x.ofLp i
    intro i
    fin_cases i
    · change -9 ≤ x.ofLp 0
      linarith
    · change -9 ≤ x.ofLp 1
      linarith
    · change -9 ≤ x.ofLp 2
      linarith
  · intro i
    fin_cases i <;> assumption

private theorem interior_nonempty : (interior K).Nonempty := by
  let U := ⋂ i, {x | value i x < offset i}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt (value_continuous i) continuous_const
  have hs : U ⊆ K := by
    intro x hx i
    exact ((Set.mem_iInter.mp hx) i).le
  exact ⟨_, interior_maximal hs ho (Set.mem_iInter.mpr center_lt)⟩

private theorem raw_ne_zero (i : Fin 6) : raw i ≠ 0 := by
  intro h
  have hz (x : E) : value i x = 0 := by simp [value, h]
  have h' := center_lt i
  have h'' := facetPoint_eq i
  rw [hz] at h' h''
  linarith

private noncomputable def normal (i : Fin 6) : E := ‖raw i‖⁻¹ • raw i

private theorem scale_pos (i : Fin 6) : 0 < ‖raw i‖⁻¹ :=
  inv_pos.mpr (norm_pos_iff.mpr (raw_ne_zero i))

private theorem normal_value (i : Fin 6) (x : E) :
    inner ℝ (normal i) x = ‖raw i‖⁻¹ * value i x := real_inner_smul_left ..

private theorem normal_injective : Function.Injective normal := by
  intro i j hij
  by_contra hne
  have hv (x : E) : ‖raw i‖⁻¹ * value i x = ‖raw j‖⁻¹ * value j x := by
    rw [← normal_value, ← normal_value, hij]
  have h₁ := mul_lt_mul_of_pos_left (facetPoint_lt i j (Ne.symm hne)) (scale_pos j)
  have h₂ := mul_lt_mul_of_pos_left (facetPoint_lt j i hne) (scale_pos i)
  rw [← hv, facetPoint_eq] at h₁
  rw [hv, facetPoint_eq] at h₂
  exact (lt_asymm h₁ h₂)

private noncomputable def normals : Finset E := Finset.univ.image normal

private theorem normals_card : normals.card = 6 := by
  classical
  simp [normals, Finset.card_image_of_injective _ normal_injective]

private theorem normal_mem (i : Fin 6) : normal i ∈ normals := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem K_has_normals : HasFacetNormals K normals := by
  classical
  let b : E → ℝ := fun u => if h : ∃ i, normal i = u then
    ‖raw (Classical.choose h)‖⁻¹ * offset (Classical.choose h) else 0
  have hb (i : Fin 6) : b (normal i) = ‖raw i‖⁻¹ * offset i := by
    have hi : ∃ j, normal j = normal i := ⟨i, rfl⟩
    have he := normal_injective (Classical.choose_spec hi)
    simp only [b, dif_pos hi, he]
  refine ⟨K_compact, interior_nonempty, ?_, b, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    rw [normal, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos i),
      inv_mul_cancel₀ (ne_of_gt (norm_pos_iff.mpr (raw_ne_zero i)))]
  · ext x
    constructor
    · intro hx u hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      rw [normal_value, hb]
      exact mul_le_mul_of_nonneg_left (hx i) (scale_pos i).le
    · intro hx i
      have hi := hx (normal i) (normal_mem i)
      rw [normal_value, hb] at hi
      exact le_of_mul_le_mul_left hi (scale_pos i)
  · intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨facetPoint i, by rw [normal_value, hb, facetPoint_eq], ?_⟩
    intro v hv hvi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    rw [normal_value, hb]
    exact mul_lt_mul_of_pos_left (facetPoint_lt i j (fun e => hvi (congrArg normal e))) (scale_pos j)

private theorem point_mem_K (i : Fin 5) : point i ∈ K := by
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [point, value_vec, offset, Matrix.cons_val_succ', Matrix.cons_val_zero']

private theorem origin_in_hull : InStrongHull K (Set.range point) 0 := by
  intro t ht
  have h0 := ht (point 0) (mem_range_self 0) 0
  have h1 := ht (point 1) (mem_range_self 1) 1
  have h2 := ht (point 2) (mem_range_self 2) 2
  simp [value_sub, point, value_vec, offset] at h0 h1 h2
  have h4 := ht (point 3) (mem_range_self 3) 4
  have h5 := ht (point 4) (mem_range_self 4) 5
  simp [value_sub, point, value_vec, offset] at h4 h5
  norm_num at h4 h5
  intro j
  simp only [value_sub, value_zero]
  fin_cases j <;> simp [offset]
  · linarith
  · linarith
  · linarith
  · have h := value_sum t
    linarith
  · linarith
  · linarith

set_option maxHeartbeats 1000000 in
private theorem shift_covers (i j : Fin 5) (h : j ≠ i) : point j - shift i ∈ K := by
  intro k
  fin_cases i <;> fin_cases j
  all_goals
    first | contradiction |
      (fin_cases k <;>
        norm_num [point, shift, value_sub, value_vec, offset, Matrix.cons_val_succ',
          Matrix.cons_val_zero'])

private theorem shift_excludes_origin (i : Fin 5) : 0 - shift i ∉ K := by
  intro h
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp only [value_sub, value_zero] at h3 h4 h5
  fin_cases i
  all_goals
    simp [shift, value_vec, offset] at h3 h4 h5
  · norm_num at h3
  · norm_num at h3
  · norm_num at h3
  · norm_num at h4
  · norm_num at h5

private theorem point_injective : Function.Injective point := by
  intro i j h
  by_contra hij
  apply shift_excludes_origin i
  apply origin_in_hull
  rintro _ ⟨k, rfl⟩
  by_cases hki : k = i
  · rw [hki, h]
    exact shift_covers i j (Ne.symm hij)
  · exact shift_covers i k hki

private theorem bound_at_least_five (k : ℕ) (hk : StrongCaratheodoryBound K k) : 5 ≤ k := by
  classical
  obtain ⟨Y, hsub, hcard, hhull⟩ :=
    hk (Set.range point) (Set.finite_range point).isClosed
      ⟨0, by rintro _ ⟨i, rfl⟩; simpa using point_mem_K i⟩ 0 origin_in_hull
  have hmem (i : Fin 5) : point i ∈ Y := by
    by_contra hi
    apply shift_excludes_origin i
    apply hhull
    intro y hy
    obtain ⟨j, rfl⟩ := hsub hy
    exact shift_covers i j (fun e => hi (e ▸ hy))
  have hle : (Finset.univ.image point).card ≤ Y.card :=
    Finset.card_le_card (by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hmem i)
  rw [Finset.card_image_of_injective _ point_injective, Finset.card_univ, Fintype.card_fin] at hle
  exact hle.trans hcard

private theorem value_of_interpolate (i : Fin 6) (t s : E) (r : ℝ) :
    value i (t + r • (s - t)) = (1-r) * value i t + r * value i s := by
  rw [value_add, value_smul, value_sub]
  ring

private theorem bound_five : StrongCaratheodoryBound K 5 := by
  classical
  intro X hX ⟨t₀, ht₀⟩ x hx
  by_cases hne : X.Nonempty
  swap
  · have he : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst X
    exact ⟨∅, by simp, by simp, by simpa using hx⟩
  have hcompact : IsCompact X := K_compact.image (continuous_id.add continuous_const)
    |>.of_isClosed_subset hX (by
      intro y hy
      exact ⟨y - t₀, ht₀ y hy, sub_add_cancel y t₀⟩)
  have hchoose (i : Fin 6) : ∃ p ∈ X, ∀ y ∈ X, value i y ≤ value i p := by
    obtain ⟨p, hp, hm⟩ := hcompact.exists_isMaxOn hne (value_continuous i).continuousOn
    exact ⟨p, hp, isMaxOn_iff.mp hm⟩
  choose p hp hmax using hchoose
  let sample (j : Fin 6) := (Finset.univ.erase j).image p
  have hsample (j : Fin 6) (hs : InStrongHull K (↑(sample j) : Set E) x) :
      ∃ Y : Finset E, (↑Y : Set E) ⊆ X ∧ Y.card ≤ 5 ∧ InStrongHull K (↑Y : Set E) x := by
    refine ⟨sample j, ?_, ?_, hs⟩
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hp i
    · exact Finset.card_image_le.trans (by simp [Finset.card_erase_of_mem])
  have covers (j i : Fin 6) (hij : i ≠ j) (t : E)
      (ht : ∀ y ∈ (↑(sample j) : Set E), y - t ∈ K) :
      value i (p i) - value i t ≤ offset i := by
    rw [← value_sub]
    exact ht (p i) (Finset.mem_image.mpr ⟨i, by simp [hij], rfl⟩) i
  by_cases hmissing : ∃ j, value j (p j) < value j x
  · obtain ⟨j, hj⟩ := hmissing
    apply hsample j
    intro t ht
    have htj : value j (p j) - value j t ≤ offset j := by
      by_contra! hv
      let f : ℝ → ℝ := fun r => value j (t₀ + r • (t - t₀))
      have hf : Continuous f := (value_continuous j).comp
        (continuous_const.add (continuous_id.smul continuous_const))
      have hstart : value j (p j) - offset j ≤ f 0 := by
        have h := ht₀ (p j) (hp j) j
        rw [value_sub] at h
        dsimp [f]
        simp only [zero_smul, add_zero]
        linarith
      have hend : f 1 ≤ value j (p j) - offset j := by
        dsimp [f]
        rw [value_of_interpolate]
        simp
        linarith
      obtain ⟨r, hr, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
        hf.continuousOn ⟨hend, hstart⟩
      let s := t₀ + r • (t - t₀)
      change value j s = value j (p j) - offset j at he
      have hs : ∀ y ∈ X, y - s ∈ K := by
        intro y hy i
        rw [value_sub]
        have hm := hmax i y hy
        by_cases hij : i = j
        · subst i
          linarith
        · have hleft := ht₀ (p i) (hp i) i
          rw [value_sub] at hleft
          have hright := covers j i hij t ht
          have hl := mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hr.2)
          have hh := mul_le_mul_of_nonneg_left hright hr.1
          dsimp [s]
          rw [value_of_interpolate]
          linarith only [hm, hl, hh]
      have hxj := hx s hs j
      rw [value_sub, he] at hxj
      linarith
    apply hx t
    intro y hy i
    rw [value_sub]
    have hm := hmax i y hy
    by_cases hi : i = j
    · subst i
      linarith
    · linarith [covers j i hi t ht]
  · push Not at hmissing
    have hj : ∃ j : Fin 6, j ≠ 3 ∧ value j x ≤ value j (p 3) := by
      by_contra! h
      have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      have h5 := h 5 (by decide)
      linarith [value_cycle x, value_cycle (p 3)]
    obtain ⟨j, hj, hcover⟩ := hj
    apply hsample j
    intro t ht i
    rw [value_sub]
    by_cases hi : i = j
    · subst i
      have h := ht (p 3) (Finset.mem_image.mpr ⟨3, by simp [Ne.symm hj], rfl⟩) j
      rw [value_sub] at h
      linarith
    · linarith [covers j i hi t ht, hmissing i]

private theorem pyramid_apex {P : Set E} (B : Fin 6 → ℝ)
    (hP : ∀ z : E, z ∈ P ↔ ∀ i, value i z ≤ B i)
    (hfacet : ∀ i, ∃ q, value i q = B i ∧ ∀ j, j ≠ i → value j q < B j)
    {v apex : E} {height : ℝ} (hv : v ≠ 0)
    (hpyr : P = convexHull ℝ (insert apex (P ∩ {x | inner ℝ v x = height}))) :
    apex ∈ P ∧ ∀ i j, value i apex < B i → value j apex < B j → i = j := by
  let base := P ∩ {x | inner ℝ v x = height}
  have hapex : apex ∈ P := by
    rw [hpyr]
    exact subset_convexHull ℝ _ (mem_insert _ _)
  have hconvex : Convex ℝ base := by
    intro p hp q hq a b ha hb hab
    refine ⟨(hP _).mpr (fun i => ?_), ?_⟩
    · rw [value_add, value_smul, value_smul]
      have hp' := mul_le_mul_of_nonneg_left ((hP p).mp hp.1 i) ha
      have hq' := mul_le_mul_of_nonneg_left ((hP q).mp hq.1 i) hb
      have hsum : a * B i + b * B i = B i := by rw [← add_mul, hab, one_mul]
      linarith only [hp', hq', hsum]
    · change inner ℝ v (a • p + b • q) = height
      have hp' : inner ℝ v p = height := hp.2
      have hq' : inner ℝ v q = height := hq.2
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hp', hq', ← add_mul,
        hab, one_mul]
  have in_base (i : Fin 6) (hi : value i apex < B i) {z : E} (hz : z ∈ P)
      (he : value i z = B i) : inner ℝ v z = height := by
    have hs : base.Nonempty := by
      by_contra hn
      have he' := Set.not_nonempty_iff_eq_empty.mp hn
      have hh : P = {apex} := by
        change P = convexHull ℝ (insert apex base) at hpyr
        simpa [he'] using hpyr
      rw [hh, Set.mem_singleton_iff] at hz
      rw [hz] at he
      exact hi.ne he
    change P = convexHull ℝ (insert apex base) at hpyr
    rw [hpyr, convexHull_insert hs, hconvex.convexHull_eq, mem_convexJoin] at hz
    obtain ⟨p, hp, q, hq, hseg⟩ := hz
    have hp' : p = apex := hp
    subst p
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hqi := (hP q).mp hq.1 i
    rw [value_add, value_smul, value_smul] at he
    have ha' : a = 0 := by
      by_contra hne
      have hlt := mul_lt_mul_of_pos_left hi (lt_of_le_of_ne ha (Ne.symm hne))
      have hle := mul_le_mul_of_nonneg_left hqi hb
      have hsum : a * B i + b * B i = B i := by rw [← add_mul, hab, one_mul]
      linarith only [hlt, hle, he, hsum]
    have hb' : b = 1 := by linarith
    simpa [ha', hb'] using hq.2
  refine ⟨hapex, ?_⟩
  intro i j hi hj
  by_contra hij
  obtain ⟨p, hp, hprest⟩ := hfacet i
  obtain ⟨q, hq, hqrest⟩ := hfacet j
  have facet_mem (k : Fin 6) (z : E) (he : value k z = B k)
      (hlt : ∀ l, l ≠ k → value l z < B l) : z ∈ P := by
    apply (hP z).mpr
    intro l
    by_cases hl : l = k
    · subst l
      exact he.le
    · exact (hlt l hl).le
  have pheight := in_base i hi (facet_mem i p hp hprest) hp
  have qheight := in_base j hj (facet_mem j q hq hqrest) hq
  have tangent (w : E) (hw : value i w = 0) : inner ℝ v w = 0 := by
    let U := ⋂ k : {k : Fin 6 // k ≠ i}, {r : ℝ | value k (p + r • w) < B k}
    have hU : IsOpen U := isOpen_iInter_of_finite fun k =>
      isOpen_lt ((value_continuous k).comp
        (continuous_const.add (continuous_id.smul continuous_const))) continuous_const
    have hz : (0 : ℝ) ∈ U := by
      apply Set.mem_iInter.mpr
      intro k
      simpa using hprest k k.property
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 hz
    let r := ε / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hrU : r ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
      dsimp [r]
      linarith)
    have hplane : value i (p + r • w) = B i := by
      simp [value_add, value_smul, hw, hp]
    have hheight : inner ℝ v (p + r • w) = height :=
      in_base i hi (facet_mem i _ hplane (fun k hk => Set.mem_iInter.mp hrU ⟨k, hk⟩)) hplane
    rw [inner_add_right, real_inner_smul_right, pheight] at hheight
    exact (mul_eq_zero.mp (by linarith : r * inner ℝ v w = 0)).resolve_left hr.ne'
  let w := q - p
  have hwi : value i w ≠ 0 := by
    dsimp [w]
    rw [value_sub, hp]
    exact sub_ne_zero.mpr (hqrest i hij).ne
  have hwv : inner ℝ v w = 0 := by simp [w, inner_sub_right, pheight, qheight]
  have hzero := tangent (v - (value i v / value i w) • w) (by
    rw [value_sub, value_smul, div_mul_cancel₀ _ hwi, sub_self])
  rw [inner_sub_right, real_inner_smul_right, hwv, mul_zero, sub_zero,
    real_inner_self_eq_norm_mul_norm] at hzero
  exact (mul_ne_zero (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hv)) hzero

private theorem no_pyramid (P : Set E) (hP : HasFacetNormals P normals) : ¬ IsPyramid P := by
  rintro ⟨v, apex, height, hv, _, hpyr⟩
  obtain ⟨_, _, _, b, hb, hf⟩ := hP
  let B (i : Fin 6) := b (normal i) / ‖raw i‖⁻¹
  have hdesc (z : E) : z ∈ P ↔ ∀ i, value i z ≤ B i := by
    rw [hb]
    constructor
    · intro hz i
      have hi := hz (normal i) (normal_mem i)
      rw [normal_value] at hi
      exact (le_div_iff₀ (scale_pos i)).mpr (by simpa [mul_comm] using hi)
    · intro hz u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      rw [normal_value]
      exact by simpa [mul_comm] using (le_div_iff₀ (scale_pos i)).mp (hz i)
  have hfacet (i : Fin 6) : ∃ q, value i q = B i ∧ ∀ j, j ≠ i → value j q < B j := by
    obtain ⟨q, hq, hstrict⟩ := hf _ (normal_mem i)
    refine ⟨q, ?_, ?_⟩
    · rw [normal_value] at hq
      exact (eq_div_iff (scale_pos i).ne').mpr (by simpa [mul_comm] using hq)
    · intro j hj
      have h := hstrict _ (normal_mem j) (fun he => hj (normal_injective he))
      rw [normal_value] at h
      exact (lt_div_iff₀ (scale_pos j)).mpr (by simpa [mul_comm] using h)
  obtain ⟨ha, huniq⟩ := pyramid_apex B hdesc hfacet hv hpyr
  have active (i j : Fin 6) (hij : i ≠ j) (hj : value j apex < B j) : value i apex = B i :=
    le_antisymm ((hdesc _).mp ha i) (le_of_not_gt (fun hi => hij (huniq i j hi hj)))
  obtain ⟨q, _, hq⟩ := hfacet 3
  have q0 := hq 0 (by decide)
  have q1 := hq 1 (by decide)
  have q2 := hq 2 (by decide)
  have q4 := hq 4 (by decide)
  have q5 := hq 5 (by decide)
  by_cases h4 : value 4 apex < B 4
  · have a0 := active 0 4 (by decide) h4
    have a1 := active 1 4 (by decide) h4
    have a2 := active 2 4 (by decide) h4
    have a5 := active 5 4 (by decide) h4
    linarith [value_cycle apex, value_cycle q]
  · have a4 : value 4 apex = B 4 := le_antisymm ((hdesc _).mp ha 4) (le_of_not_gt h4)
    have hslack : ∃ j : Fin 6, (j = 1 ∨ j = 2) ∧ value j apex < B j := by
      by_contra! h
      have a1 := h 1 (Or.inl rfl)
      have a2 := h 2 (Or.inr rfl)
      linarith [value_cycle' apex, value_cycle' q]
    obtain ⟨j, hj, hlt⟩ := hslack
    have a0 := active 0 j (by rcases hj with rfl | rfl <;> decide) hlt
    have a5 := active 5 j (by rcases hj with rfl | rfl <;> decide) hlt
    obtain ⟨s, hs, hstrict⟩ := hfacet 4
    have s0 := hstrict 0 (by decide)
    have s5 := hstrict 5 (by decide)
    linarith [value_relation apex, value_relation s]

end OMA.S_arxiv_2507_11013

open OMA.S_arxiv_2507_11013

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_11013.main) := by
  intro h
  have hleast : IsLeast {k | StrongCaratheodoryBound K k} (normals.card - 1) := by
    rw [normals_card]
    exact ⟨bound_five, fun k hk => bound_at_least_five k hk⟩
  obtain ⟨P, hP, hcases⟩ := h 3 (by decide) K normals K_has_normals hleast
  rcases hcases with ⟨S, u, b, hS, hcard, hcut⟩ | ⟨hpyr, _⟩
  · rw [normals_card] at hcard
    omega
  · exact no_pyramid P hP hpyr
