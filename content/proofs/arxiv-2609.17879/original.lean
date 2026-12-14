import OMAStatements.S_arxiv_2609_17879

/-!
On the compact cylinder take the square root of the interval coordinate and
fix the circle coordinate. Monotonicity bounds the size of dynamical covers
linearly in the number of iterates. A continuous embedded arc oscillates
between zero and shrinking positive peaks near one endpoint. Iteration
magnifies at least four to the n disjoint peak-to-trough crossings to a
quarter of the cylinder height at time n.
-/

open Set Filter Function Dynamics ExpGrowth
open scoped ENNReal Topology

namespace CylinderExample

universe u

private abbrev I := Set.Icc (0 : ℝ) 1
private abbrev UC := ULift.{u} Circle
private abbrev Cyl := I × UC.{u}
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Splitting off the boundary-normal coordinate gives the usual cylinder charts.
private noncomputable def model : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 1 × E 1 where
  toFun x := (⟨WithLp.toLp 2 (fun _ => x.val 0), x.property⟩,
    WithLp.toLp 2 (fun _ => x.val 1))
  invFun x := ⟨WithLp.toLp 2 ![x.1.val 0, x.2 0], x.1.property⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      ext i
      fin_cases i
      rfl
    · ext i
      fin_cases i
      rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable abbrev atlasCyl : ChartedSpace (EuclideanHalfSpace 2) Cyl := by
  letI : ChartedSpace (EuclideanHalfSpace 1) I := inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : ChartedSpace (E 1) Circle := inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle)
  letI : ChartedSpace (E 1) UC.{u} := (Homeomorph.ulift : UC.{u} ≃ₜ Circle).symm.chartedSpace
  letI : ChartedSpace (EuclideanHalfSpace 2) (EuclideanHalfSpace 1 × E 1) :=
    model.chartedSpace
  letI : ChartedSpace (EuclideanHalfSpace 1 × E 1) Cyl := prodChartedSpace _ _ _ _
  exact ChartedSpace.comp (EuclideanHalfSpace 2) (EuclideanHalfSpace 1 × E 1) Cyl.{u}

private noncomputable def rootMap : I ≃ₜ I where
  toFun x := ⟨Real.sqrt x, Real.sqrt_nonneg _, (Real.sqrt_le_one.mpr x.2.2)⟩
  invFun x := ⟨(x : ℝ)^2, sq_nonneg _, by nlinarith [x.2.1, x.2.2, mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)]⟩
  left_inv x := Subtype.ext <| Real.sq_sqrt x.2.1
  right_inv x := Subtype.ext <| Real.sqrt_sq x.2.1
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def dynamics : Cyl.{u} ≃ₜ Cyl := rootMap.prodCongr (Homeomorph.refl UC.{u})

private lemma orbit (k : ℕ) (x : Cyl.{u}) :
    (dynamics : Cyl.{u} → Cyl.{u})^[k] x = ((rootMap : I → I)^[k] x.1, x.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply' (f := (rootMap : I → I)), ih]
    rfl

private lemma rootMono : Monotone (rootMap : I → I) :=
  fun _ _ h => Real.sqrt_le_sqrt h

-- The first coordinate oscillates with amplitude at most t, so the arc is continuous at zero.
private noncomputable def wave (t : I) : I :=
  ⟨(t : ℝ) * (1 + Real.cos ((t : ℝ)⁻¹ * Real.pi)) / 2,
   by have := Real.neg_one_le_cos ((t : ℝ)⁻¹ * Real.pi)
      exact div_nonneg (mul_nonneg t.2.1 (by linarith)) (by norm_num),
   by have := Real.cos_le_one ((t : ℝ)⁻¹ * Real.pi)
      nlinarith [t.2.2, mul_nonneg t.2.1 (sub_nonneg.mpr this)]⟩

private lemma wave_le (t : I) : (wave t : ℝ) ≤ t := by
  have h := Real.cos_le_one ((t : ℝ)⁻¹ * Real.pi)
  change _ * (1 + _) / 2 ≤ _
  nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr h)]

private lemma waveContinuous : Continuous wave := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : (t : ℝ) = 0
  · have hw : (wave t : ℝ) = 0 := le_antisymm ((wave_le t).trans h.le) (wave t).2.1
    change Tendsto (fun s : I => (wave s : ℝ)) _ (𝓝 (wave t : ℝ))
    rw [hw]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun s : I => (s : ℝ)) _ (𝓝 0) by rw [← h]; exact continuous_subtype_val.continuousAt)
    · exact fun s => (wave s).2.1
    · exact wave_le
  · change ContinuousAt (fun s : I => (s : ℝ) * (1 + Real.cos ((s : ℝ)⁻¹ * Real.pi)) / 2) t
    fun_prop (disch := assumption)

private noncomputable def arc : I ↪ Cyl.{u} where
  toFun t := (wave t, ULift.up (Circle.exp (t : ℝ)))
  inj' := by
    intro x y h
    apply Subtype.ext
    apply Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.pi_gt_three]) x.2 y.2
    exact congrArg (fun z : Cyl.{u} => z.2.down) h

private lemma arcContinuous : Continuous arc.{u} :=
  waveContinuous.prodMk (by fun_prop)

private noncomputable def tick (k : ℕ) (h : 0 < k) : I :=
  ⟨(k : ℝ)⁻¹, inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by exact_mod_cast h)⟩

private lemma tick_anti {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a < b) :
    tick b hb < tick a ha := by
  change (b : ℝ)⁻¹ < (a : ℝ)⁻¹
  apply inv_lt_inv₀ (by exact_mod_cast hb) (by exact_mod_cast ha) |>.mpr
  exact_mod_cast h

private lemma wave_tick (k : ℕ) (hk : 0 < k) :
    (wave (tick k hk) : ℝ) = (k : ℝ)⁻¹ * (1 + (-1 : ℝ)^k) / 2 := by
  simp [wave, tick, Real.cos_nat_mul_pi]


private lemma root_lower (n : ℕ) (x : I)
    (hx : 1 / 4 ≤ (4 : ℝ)^n * (x : ℝ)) :
    1 / 4 ≤ (((rootMap : I → I)^[n] x : I) : ℝ) := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [iterate_succ_apply]
    apply ih
    change 1 / 4 ≤ (4 : ℝ)^n * Real.sqrt x
    have hp : (1 : ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
    by_cases h : 1 / 4 ≤ Real.sqrt (x : ℝ)
    · exact h.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hp)
    · have h' : (x : ℝ) * 4 ≤ Real.sqrt x := by
        have hs := Real.sq_sqrt x.2.1
        nlinarith [mul_nonneg (Real.sqrt_nonneg (x : ℝ)) (sub_nonneg.mpr (le_of_not_ge h))]
      rw [pow_succ] at hx
      calc 1 / 4 ≤ 4 ^ n * 4 * (x : ℝ) := hx
           _ = 4 ^ n * ((x : ℝ) * 4) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)

private lemma root_zero (n : ℕ) : (rootMap : I → I)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    exact Subtype.ext Real.sqrt_zero

private lemma many_crossings (n : ℕ) :
    (4 : ℝ≥0∞)^n ≤ OMA.S_arxiv_2609_17879.epsilonLength
      ((dynamics : Cyl.{u} → Cyl.{u})^[n] ∘ arc) (1 / 4) := by
  let lo (i : Fin (4^n)) : I := tick (2*i.val+3) (by omega)
  let hi (i : Fin (4^n)) : I := tick (2*i.val+2) (by omega)
  have ord (i) : lo i ≤ hi i := (tick_anti _ _ (by omega)).le
  have sep {i j : Fin (4^n)} (h : i < j) : hi j < lo i := by
    apply tick_anti
    have : i.val < j.val := h
    omega
  have disj : Pairwise fun i j => Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact Set.disjoint_left.mpr fun x hx hy => (sep h).not_ge (hx.1.trans hy.2)
    · exact Set.disjoint_left.mpr fun x hx hy => (sep h).not_ge (hy.1.trans hx.2)
  have crosses (i : Fin (4^n)) :
      1 / 4 ≤ Metric.diam (((dynamics : Cyl.{u} → Cyl.{u})^[n] ∘ arc) '' Icc (lo i) (hi i)) := by
    have zero_at : wave (lo i) = 0 := by
      apply Subtype.ext
      rw [show (wave (lo i) : ℝ) = _ from wave_tick _ _]
      norm_num [pow_add, pow_mul]
    have peak_at : (wave (hi i) : ℝ) = ((2*i.val+2 : ℕ) : ℝ)⁻¹ := by
      rw [show (wave (hi i) : ℝ) = _ from wave_tick _ _]
      simp [pow_add, pow_mul]
      ring
    have peak : 1 / 4 ≤ (((rootMap : I → I)^[n] (wave (hi i)) : I) : ℝ) := by
      apply root_lower
      rw [peak_at, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity)).mpr
      have hh : ((i.val : ℝ) + 1) ≤ (4 : ℝ)^n := by exact_mod_cast i.isLt
      push_cast
      linarith
    have hdiam := Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
      (Set.mem_image_of_mem ((dynamics : Cyl.{u} → Cyl.{u})^[n] ∘ arc) (Set.right_mem_Icc.mpr (ord i)))
      (Set.mem_image_of_mem ((dynamics : Cyl.{u} → Cyl.{u})^[n] ∘ arc) (Set.left_mem_Icc.mpr (ord i)))
    apply le_trans _ hdiam
    simp only [Function.comp_apply, orbit, Prod.dist_eq]
    apply le_max_of_le_left
    change 1 / 4 ≤ dist ((rootMap : I → I)^[n] (wave (hi i))) ((rootMap : I → I)^[n] (wave (lo i)))
    rw [zero_at, root_zero, Subtype.dist_eq, Real.dist_eq]
    simpa [abs_of_nonneg (by positivity : 0 ≤ (((rootMap : I → I)^[n] (wave (hi i)) : I) : ℝ))] using peak
  unfold OMA.S_arxiv_2609_17879.epsilonLength
  calc (4 : ℝ≥0∞)^n = ((4^n : ℕ) : ℝ≥0∞) := by norm_cast
       _ ≤ _ := le_iSup_of_le (4^n : ℕ) (by rw [if_pos ⟨lo, hi, disj, crosses⟩])


private noncomputable def orbitSum (n : ℕ) (x : I) : ℝ :=
  ∑ j ∈ Finset.range n, (((rootMap : I → I)^[j] x : I) : ℝ)

private lemma orbitSum_nonneg (n : ℕ) (x : I) : 0 ≤ orbitSum n x :=
  Finset.sum_nonneg fun j _ => ((rootMap : I → I)^[j] x).2.1

private lemma orbitSum_le (n : ℕ) (x : I) : orbitSum n x ≤ n := by
  calc orbitSum n x ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
         Finset.sum_le_sum fun j _ => ((rootMap : I → I)^[j] x).2.2
       _ = _ := by simp

private lemma orbitDist (n k : ℕ) (hk : k < n) (x y : I) :
    dist ((rootMap : I → I)^[k] x) ((rootMap : I → I)^[k] y) ≤ |orbitSum n x - orbitSum n y| := by
  have aux {a b : I} (hab : a ≤ b) :
      dist ((rootMap : I → I)^[k] b) ((rootMap : I → I)^[k] a) ≤ orbitSum n b - orbitSum n a := by
    have mono (j : ℕ) : (((rootMap : I → I)^[j] a : I) : ℝ) ≤ ((rootMap : I → I)^[j] b : I) :=
      rootMono.iterate j hab
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (mono k))]
    unfold orbitSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.single_le_sum (f := fun j => (((rootMap : I → I)^[j] b : I) : ℝ) - ((rootMap : I → I)^[j] a : I))
      (fun j _ => sub_nonneg.mpr (mono j)) (Finset.mem_range.mpr hk)
  rcases le_total y x with h | h
  · exact (aux h).trans (le_abs_self _)
  · rw [dist_comm, abs_sub_comm]
    exact (aux h).trans (le_abs_self _)

-- Points in one bin of the orbit sum stay close at each of the n times.
private lemma bin_cover (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ n : ℕ, coverMincard (dynamics : Cyl.{u} → Cyl.{u}) Set.univ
      {z : Cyl.{u} × Cyl.{u} | dist z.1 z.2 < δ} n ≤ ((B * 2^n : ℕ) : ℕ∞) := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hMδ : 1 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM
  have hMpos : 0 < (M : ℝ) := lt_trans (by positivity : 0 < 1 / δ) hM
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := UC.{u})).totallyBounded δ hδ
  refine ⟨(M+1) * ht.toFinset.card, ?_⟩
  intro n
  let bin (x : I) : ℕ := ⌊(M : ℝ) * orbitSum n x⌋₊
  let idx (x : I) : Fin (M*n+1) := ⟨bin x, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (orbitSum_le n x) hMpos.le⟩
  let rep (b : Fin (M*n+1)) : I := if h : ∃ x, idx x = b then h.choose else 0
  have rep_id (x : I) : bin (rep (idx x)) = bin x := by
    have h : ∃ y, idx y = idx x := ⟨x, rfl⟩
    exact congrArg Fin.val (show idx (rep (idx x)) = idx x by dsimp only [rep]; rw [dif_pos h]; exact h.choose_spec)
  let c := (Finset.univ.image rep).product ht.toFinset
  have cov : IsDynCoverOf (dynamics : Cyl.{u} → Cyl.{u}) Set.univ
       {z : Cyl.{u} × Cyl.{u} | dist z.1 z.2 < δ} n c := by
    rintro ⟨x, z⟩ _
    obtain ⟨w, hw, hzw⟩ : ∃ w ∈ t, dist z w < δ := by
      simpa only [Set.mem_iUnion, exists_prop, Metric.mem_ball] using hcover (Set.mem_univ z)
    let y := rep (idx x)
    refine ⟨(y,w), Finset.mem_product.mpr ⟨Finset.mem_image_of_mem rep (Finset.mem_univ _),
      ht.mem_toFinset.mpr hw⟩, mem_dynEntourage.mpr ?_⟩
    intro k hk
    change dist ((dynamics : Cyl.{u} → Cyl.{u})^[k] (x,z)) ((dynamics : Cyl.{u} → Cyl.{u})^[k] (y,w)) < δ
    rw [orbit, orbit, Prod.dist_eq, max_lt_iff]
    refine ⟨(orbitDist n k hk x y).trans_lt ?_, hzw⟩
    have hn (a : I) : (bin a : ℝ) ≤ (M : ℝ) * orbitSum n a :=
      Nat.floor_le (mul_nonneg hMpos.le (orbitSum_nonneg _ _))
    have hu (a : I) : (M : ℝ) * orbitSum n a < (bin a : ℝ) + 1 := Nat.lt_floor_add_one _
    have same : (bin y : ℝ) = bin x := by exact_mod_cast rep_id x
    have ha := hn x
    have hb := hn y
    have hc := hu x
    have hd := hu y
    rw [abs_lt]
    constructor <;> apply (mul_lt_mul_iff_right₀ hMpos).mp <;> nlinarith
  apply cov.coverMincard_le_card.trans
  norm_cast
  have hsize : (Finset.univ.image rep).card ≤ M*n+1 := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := rep))
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  dsimp [c]
  rw [Finset.card_product]
  calc (Finset.univ.image rep).card * ht.toFinset.card ≤ (M*n+1) * ht.toFinset.card := by gcongr
       _ ≤ ((M + 1) * 2^n) * ht.toFinset.card := by
         apply Nat.mul_le_mul_right
         have h1 : 1 ≤ 2^n := Nat.one_le_two_pow
         nlinarith [Nat.mul_le_mul_left M hn.le]
       _ = _ := by ring

private lemma entropy_upper : coverEntropy (dynamics : Cyl.{u} → Cyl.{u}) Set.univ ≤ ENNReal.log 2 := by
  apply iSup₂_le
  intro U hU
  obtain ⟨δ, hδ, hsub⟩ := (Metric.uniformity_basis_dist (α := Cyl.{u})).mem_iff.mp hU
  apply (coverEntropyEntourage_antitone (dynamics : Cyl.{u} → Cyl.{u}) Set.univ hsub).trans
  obtain ⟨B,hB⟩ := bin_cover δ hδ
  unfold coverEntropyEntourage
  rw [← expGrowthSup_pow (b := (2 : ℝ≥0∞))]
  apply expGrowthSup_le_of_eventually_le (b := (B : ℝ≥0∞)) (by simp)
  apply Filter.Eventually.of_forall
  intro n
  simpa using ENat.toENNReal_mono (hB n)


private theorem contradiction_from_claim (hyp : type_of% @OMA.S_arxiv_2609_17879.main.{u}) : False := by
  let _ := atlasCyl.{u}
  have h := hyp (S := Cyl.{u}) dynamics arc arcContinuous (1 / 4) (by norm_num)
  have lower := expGrowthSup_monotone many_crossings.{u}
  rw [expGrowthSup_pow] at lower
  exact (ENNReal.log_lt_log (by norm_num : (2 : ℝ≥0∞) < 4)).not_ge
    (lower.trans (h.trans entropy_upper))

end CylinderExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_17879.main) :=
  CylinderExample.contradiction_from_claim

