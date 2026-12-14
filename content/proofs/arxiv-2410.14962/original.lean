import OMAStatements.S_arxiv_2410_14962

-- Crux. Let T be the set of (x,y) in ℝ² with x ≥ 0, y ≥ 0 and x+y < 1/4.
-- Let I(a,b) be the Lebesgue integral of 1 / max(u,v) over (a,b) + T.
-- The closed inequality is (I(1,0) + I(0,1)) / 2 < I(1/2,1/2).

open Set OMA.S_arxiv_2410_14962
open MeasureTheory hiding covolume
open scoped Pointwise ENNReal

namespace OMA

private def xy (a b : ℝ) : Vec 2 := ![a, b]

private def orthant : Set (Vec 2) := {x | ∀ i, 0 ≤ x i}

private def cut (z : Vec 2) : Set (Vec 2) :=
  {x | (∀ i, z i ≤ x i) ∧ z 0 + z 1 + 1 / 4 ≤ x 0 + x 1}

private def triangle : Set (Vec 2) :=
  {x | x ∈ orthant ∧ x 0 + x 1 < 1 / 4}

private noncomputable def density (x : Vec 2) : ℝ :=
  (max (x 0) (x 1))⁻¹

private lemma orthant_closed : IsClosed orthant := by
  rw [show orthant = ⋂ i : Fin 2, {x : Vec 2 | 0 ≤ x i} by
    ext x
    simp [orthant]]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

private lemma orthant_pointed : PointedCone orthant := by
  refine ⟨orthant_closed, ?_, ?_, ?_, ?_, ?_⟩
  · let U : Set (Vec 2) := {x | 0 < x 0} ∩ {x | 0 < x 1}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt continuous_const (continuous_apply 1))
    have hsub : U ⊆ orthant := by
      intro x hx
      exact Fin.forall_fin_two.mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    exact ⟨xy 1 1, interior_maximal hsub hU (by norm_num [U, xy])⟩
  · rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · intro i
    exact le_refl 0
  · intro x hx t ht i
    exact mul_nonneg ht (hx i)
  · intro x hx hneg
    funext i
    exact le_antisymm (nonpos_of_neg_nonneg (hneg i)) (hx i)

private lemma cut_arm₀ (z : Vec 2) : z + xy 0 (1 / 4) ∈ cut z := by
  constructor
  · rw [Fin.forall_fin_two]
    simp [xy]
  · simp [xy, Pi.add_apply]
    linarith

private lemma cut_arm₁ (z : Vec 2) : z + xy (1 / 4) 0 ∈ cut z := by
  constructor
  · rw [Fin.forall_fin_two]
    simp [xy]
  · simp [xy, Pi.add_apply]
    linarith

private lemma cut_closed (z : Vec 2) : IsClosed (cut z) := by
  rw [show cut z = (⋂ i : Fin 2, {x : Vec 2 | z i ≤ x i}) ∩
      {x : Vec 2 | z 0 + z 1 + 1 / 4 ≤ x 0 + x 1} by
    ext x
    simp [cut]]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 1)))

private lemma cut_combo {z w x y : Vec 2} {a b : ℝ}
    (hx : x ∈ cut z) (hy : y ∈ cut w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ cut (a • z + b • w) := by
  refine ⟨fun i => ?_, ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
      (mul_le_mul_of_nonneg_left (hy.1 i) hb)
  · have h := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)
    change (a * z 0 + b * w 0) + (a * z 1 + b * w 1) + 1 / 4 ≤
      (a * x 0 + b * y 0) + (a * x 1 + b * y 1)
    linarith

private lemma cut_mono {z x y : Vec 2} (hx : x ∈ cut z) (hxy : ∀ i, x i ≤ y i) :
    y ∈ cut z :=
  ⟨fun i => (hx.1 i).trans (hxy i), hx.2.trans (add_le_add (hxy 0) (hxy 1))⟩

private lemma cut_pseudo {z : Vec 2} (hz : z ∈ orthant) : PseudoCone orthant (cut z) := by
  refine ⟨⟨_, cut_arm₀ z⟩, cut_closed z, ?_, ?_, ?_, ?_, ?_⟩
  · rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    have h : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
    simpa only [h] using cut_combo hx hy ha hb hab
  · intro h
    have hs := h.2
    change z 0 + z 1 + 1 / 4 ≤ (0 : ℝ) + 0 at hs
    linarith [hz 0, hz 1]
  · intro x hx i
    exact (hz i).trans (hx.1 i)
  · intro x hx t ht
    apply cut_mono hx
    intro i
    change x i ≤ t * x i
    exact le_mul_of_one_le_left ((hz i).trans (hx.1 i)) ht
  · ext v
    constructor
    · intro hv x hx
      exact cut_mono hx fun i => le_add_of_nonneg_left (hv i)
    · intro hv
      have h₀ := (hv _ (cut_arm₀ z)).1 0
      have h₁ := (hv _ (cut_arm₁ z)).1 1
      change z 0 ≤ v 0 + (z 0 + 0) at h₀
      change z 1 ≤ v 1 + (z 1 + 0) at h₁
      exact Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩

private lemma polar_orthant :
    polar orthant = {v : Vec 2 | v 0 ≤ 0 ∧ v 1 ≤ 0} := by
  ext v
  constructor
  · intro hv
    have h₀ := hv (xy 1 0) (by norm_num [orthant, Fin.forall_fin_two, xy])
    have h₁ := hv (xy 0 1) (by norm_num [orthant, Fin.forall_fin_two, xy])
    simpa [dotProduct, Fin.sum_univ_two, xy] using And.intro h₀ h₁
  · intro hv x hx
    exact (by
      simpa [dotProduct, Fin.sum_univ_two] using
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hx 0) hv.1)
          (mul_nonpos_of_nonneg_of_nonpos (hx 1) hv.2))

private lemma cut_starts {z : Vec 2} (hz : z ∈ orthant) : StartsAt orthant (cut z) z := by
  refine ⟨hz, fun v hv => ?_⟩
  have hclosed : IsClosed (polar orthant) := by
    rw [polar_orthant]
    exact (isClosed_le (continuous_apply 0) continuous_const).inter
      (isClosed_le (continuous_apply 1) continuous_const)
  have hmem : v ∈ polar orthant := hclosed.closure_eq ▸ frontier_subset_closure hv
  rw [polar_orthant] at hmem
  have hvzero : v 0 = 0 ∨ v 1 = 0 := by
    by_contra! hn
    let U : Set (Vec 2) := {u | u 0 < 0} ∩ {u | u 1 < 0}
    have hU : IsOpen U :=
      (isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt (continuous_apply 1) continuous_const)
    have hsub : U ⊆ polar orthant := by
      rw [polar_orthant]
      intro u hu
      exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    exact hv.2 (interior_maximal hsub hU
      ⟨lt_of_le_of_ne hmem.1 hn.1, lt_of_le_of_ne hmem.2 hn.2⟩)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa [dotProduct, Fin.sum_univ_two, ← add_assoc] using
      add_le_add (mul_le_mul_of_nonpos_right (hx.1 0) hmem.1)
        (mul_le_mul_of_nonpos_right (hx.1 1) hmem.2)
  · intro b hb
    apply hb
    rcases hvzero with h₀ | h₁
    · exact ⟨_, cut_arm₁ z, by simp [dotProduct, Fin.sum_univ_two, xy, Pi.add_apply, h₀]⟩
    · exact ⟨_, cut_arm₀ z, by simp [dotProduct, Fin.sum_univ_two, xy, Pi.add_apply, h₁]⟩

private lemma cut_mix (z w : Vec 2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • cut z + b • cut w = cut (a • z + b • w) := by
  ext x
  constructor
  · rintro ⟨u, ⟨y, hy, rfl⟩, v, ⟨t, ht, rfl⟩, rfl⟩
    exact cut_combo hy ht ha hb hab
  · intro hx
    let m := a • z + b • w
    have hm (u : Vec 2) : u + (x - m) ∈ cut u := by
      constructor
      · intro i
        change u i ≤ u i + (x i - m i)
        exact le_add_of_nonneg_right (sub_nonneg.mpr (hx.1 i))
      · change u 0 + u 1 + 1 / 4 ≤ u 0 + (x 0 - m 0) + (u 1 + (x 1 - m 1))
        have h : m 0 + m 1 + 1 / 4 ≤ x 0 + x 1 := hx.2
        linarith
    refine ⟨a • (z + (x - m)), ⟨_, hm z, rfl⟩,
      b • (w + (x - m)), ⟨_, hm w, rfl⟩, ?_⟩
    change a • (z + (x - m)) + b • (w + (x - m)) = x
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    change m + (x - m) = x
    abel

private lemma shifted_triangle (z : Vec 2) :
    (fun y => z + y) '' orthant \ cut z = (fun y => z + y) '' triangle := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    by_contra! hsum
    apply h
    refine ⟨fun i => le_add_of_nonneg_right (hy i), ?_⟩
    change z 0 + z 1 + 1 / 4 ≤ z 0 + y 0 + (z 1 + y 1)
    linarith
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, hy.1, rfl⟩, fun h => ?_⟩
    have hsum : z 0 + z 1 + 1 / 4 ≤ z 0 + y 0 + (z 1 + y 1) := h.2
    exact (not_lt_of_ge (by linarith : 1 / 4 ≤ y 0 + y 1)) hy.2

private lemma max_pos_of_mem {x : Vec 2} (hx : x ∈ orthant \ {0}) :
    0 < max (x 0) (x 1) := by
  by_contra! h
  apply hx.2
  apply Set.mem_singleton_iff.mpr
  funext i
  have h₀ : x 0 = 0 := le_antisymm ((le_max_left _ _).trans h) (hx.1 0)
  have h₁ : x 1 = 0 := le_antisymm ((le_max_right _ _).trans h) (hx.1 1)
  exact (Fin.forall_fin_two (p := fun j => x j = 0)).mpr ⟨h₀, h₁⟩ i

private lemma density_weight : Weight orthant 1 density := by
  refine ⟨?_, fun x hx => inv_pos.mpr (max_pos_of_mem hx), ?_⟩
  · exact ((continuous_apply 0).max (continuous_apply 1)).continuousOn.inv₀
      (fun _ hx => (max_pos_of_mem hx).ne')
  · intro x _ t ht
    change (max (t * x 0) (t * x 1))⁻¹ = t ^ (-(1 : ℝ)) * (max (x 0) (x 1))⁻¹
    rw [← mul_max_of_nonneg _ _ ht.le, mul_inv, Real.rpow_neg_one]

private lemma triangle_measurable : MeasurableSet triangle :=
  orthant_closed.measurableSet.inter
    (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const).measurableSet

private lemma triangle_pos : 0 < volume triangle := by
  let U : Set (Vec 2) := ({x | 0 < x 0} ∩ {x | 0 < x 1}) ∩ {x | x 0 + x 1 < 1 / 4}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const)
  have hsub : U ⊆ triangle := by
    intro x hx
    exact ⟨Fin.forall_fin_two.mpr ⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩
  have hn : U.Nonempty := ⟨xy (1 / 16) (1 / 16), by norm_num [U, xy]⟩
  exact (hU.measure_pos volume hn).trans_le (measure_mono hsub)

private lemma triangle_finite : volume triangle < ∞ := by
  have hs : triangle ⊆ Icc (0 : Vec 2) (fun _ => 1 / 4) := by
    intro x hx
    refine ⟨hx.1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · change x 0 ≤ 1 / 4
      have h : x 0 + x 1 < 1 / 4 := hx.2
      linarith [hx.1 1]
    · change x 1 ≤ 1 / 4
      have h : x 0 + x 1 < 1 / 4 := hx.2
      linarith [hx.1 0]
  exact (measure_mono hs).trans_lt isCompact_Icc.measure_lt_top

private lemma shifted_measure (z : Vec 2) :
    volume ((fun y => z + y) '' triangle) = volume triangle := by
  let e := MeasurableEquiv.addLeft z
  have hp : MeasurePreserving e volume volume := measurePreserving_add_left volume z
  have h := hp.measure_preimage (e.measurableSet_image.mpr triangle_measurable).nullMeasurableSet
  rw [Set.preimage_image_eq _ e.injective] at h
  exact h.symm

private lemma density_measurable : Measurable (fun x => ENNReal.ofReal (density x)) :=
  ENNReal.measurable_ofReal.comp (((continuous_apply 0).max (continuous_apply 1)).measurable.inv)

private lemma covolume_upper {z : Vec 2} (hz : 1 ≤ max (z 0) (z 1)) :
    covolume orthant (cut z) z density ≤ volume triangle := by
  unfold covolume
  rw [shifted_triangle, ← shifted_measure z, ← one_mul (volume ((fun y => z + y) '' triangle)),
    ← setLIntegral_const]
  apply setLIntegral_mono measurable_const
  rintro _ ⟨y, hy, rfl⟩
  have hmax : 1 ≤ max ((z + y) 0) ((z + y) 1) :=
    hz.trans (max_le_max (le_add_of_nonneg_right (hy.1 0)) (le_add_of_nonneg_right (hy.1 1)))
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact inv_le_one_of_one_le₀ hmax

private lemma covolume_lower :
    ENNReal.ofReal (4 / 3) * volume triangle ≤
      covolume orthant (cut (xy (1 / 2) (1 / 2))) (xy (1 / 2) (1 / 2)) density := by
  let z := xy (1 / 2) (1 / 2)
  change ENNReal.ofReal (4 / 3) * volume triangle ≤ covolume orthant (cut z) z density
  unfold covolume
  rw [shifted_triangle, ← shifted_measure z, ← setLIntegral_const]
  apply setLIntegral_mono density_measurable
  rintro _ ⟨y, hy, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  have hsum : y 0 + y 1 < 1 / 4 := hy.2
  have hn₀ := hy.1 0
  have hn₁ := hy.1 1
  have h₀ : (z + y) 0 = 1 / 2 + y 0 := rfl
  have h₁ : (z + y) 1 = 1 / 2 + y 1 := rfl
  have hu : max ((z + y) 0) ((z + y) 1) ≤ 3 / 4 := by
    rw [h₀, h₁]
    exact max_le (by linarith) (by linarith)
  have hp : 0 < max ((z + y) 0) ((z + y) 1) := by
    apply lt_of_lt_of_le _ (le_max_left _ _)
    rw [h₀]
    linarith
  calc
    (4 / 3 : ℝ) = 1 / (3 / 4) := by norm_num
    _ ≤ 1 / max ((z + y) 0) ((z + y) 1) := one_div_le_one_div_of_le hp hu
    _ = density (z + y) := one_div _

private lemma strict_bound :
    volume triangle <
      covolume orthant (cut (xy (1 / 2) (1 / 2))) (xy (1 / 2) (1 / 2)) density := by
  apply lt_of_lt_of_le _ covolume_lower
  have hc : (1 : ℝ≥0∞) < ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  simpa only [one_mul] using
    ENNReal.mul_lt_mul_left triangle_pos.ne' triangle_finite.ne hc

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_14962.main) := by
  intro h
  let z₁ := xy 1 0
  let z₂ := xy 0 1
  have hz₁ : z₁ ∈ orthant := by norm_num [orthant, Fin.forall_fin_two, z₁, xy]
  have hz₂ : z₂ ∈ orthant := by norm_num [orthant, Fin.forall_fin_two, z₂, xy]
  have hne₁ : z₁ ≠ 0 := by
    intro he
    have he₀ := congrFun he 0
    change (1 : ℝ) = 0 at he₀
    norm_num at he₀
  have hne₂ : z₂ ≠ 0 := by
    intro he
    have he₁ := congrFun he 1
    change (1 : ℝ) = 0 at he₁
    norm_num at he₁
  have hineq := h 2 orthant (cut z₁) (cut z₂) z₁ z₂ density 1 (1 / 2)
    orthant_pointed (cut_pseudo hz₁) (cut_pseudo hz₂) (cut_starts hz₁) (cut_starts hz₂)
    hne₁ hne₂ (by norm_num) (by norm_num) density_weight (by norm_num) (by norm_num)
  have hexp : 1 / (((2 : ℕ) : ℝ) - 1) = (1 : ℝ) := by norm_num
  have hmix := cut_mix z₁ z₂ (a := (1 / 2 : ℝ)) (b := 1 - 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • z₁ + (1 - (1 / 2 : ℝ)) • z₂ = xy (1 / 2) (1 / 2) := by
    funext i
    fin_cases i <;> norm_num [z₁, z₂, xy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hexp, ENNReal.rpow_one, hmix, hmid] at hineq
  have hupper₁ : covolume orthant (cut z₁) z₁ density ≤ volume triangle :=
    covolume_upper (by norm_num [z₁, xy])
  have hupper₂ : covolume orthant (cut z₂) z₂ density ≤ volume triangle :=
    covolume_upper (by norm_num [z₂, xy])
  have hcoeff : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 - 1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    have he : (1 / 2 : ℝ) + (1 - 1 / 2) = 1 := by ring
    rw [he, ENNReal.ofReal_one]
  apply (not_le_of_gt strict_bound)
  calc
    _ ≤ _ := hineq
    _ ≤ ENNReal.ofReal (1 / 2) * volume triangle +
        ENNReal.ofReal (1 - 1 / 2) * volume triangle :=
      add_le_add (mul_le_mul_of_nonneg_left hupper₁ zero_le)
        (mul_le_mul_of_nonneg_left hupper₂ zero_le)
    _ = volume triangle := by rw [← add_mul, hcoeff, one_mul]
