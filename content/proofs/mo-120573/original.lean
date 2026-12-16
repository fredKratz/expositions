import OMAStatements.S_mo_120573

open TrivSqZeroExt

namespace MO120573Disproof

open Filter

private abbrev S := PowerSeries ℚ
private abbrev R := DualNumber S

private lemma nontrivial_R : Nontrivial R :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg fst h)⟩⟩

private lemma isLocalRing_R : IsLocalRing R := by
  have : Nontrivial R := nontrivial_R
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add (fun x y hxy => ?_)
  rw [isUnit_iff_isUnit_fst, fst_add] at hxy
  rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst]
  exact IsLocalRing.isUnit_or_isUnit_of_isUnit_add hxy

private lemma isNoetherianRing_R : IsNoetherianRing R := by
  classical
  have hfin : Module.Finite S R := by
    refine ⟨⟨({inl 1, inr 1} : Finset R), ?_⟩⟩
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = x.fst • inl 1 + x.snd • inr 1 := by
      apply ext <;> simp
    rw [hx]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) <;> simp
  exact IsNoetherianRing.of_finite S R

local instance : IsLocalRing R := isLocalRing_R
local instance : IsNoetherianRing R := isNoetherianRing_R

private noncomputable def g : S →+* S :=
  (PowerSeries.expand 2 (by norm_num) : S →ₐ[ℚ] S).toRingHom

private lemma g_apply (s : S) : g s = PowerSeries.expand 2 (by norm_num) s := rfl

private noncomputable def f : R →+* R where
  toFun x := inl (g x.fst) + inr (g x.snd * PowerSeries.X)
  map_one' := by apply ext <;> simp
  map_mul' x y := by
    apply ext
    · simp [map_mul]
    · simp only [snd_add, snd_inl, snd_inr,
        snd_mul, fst_mul, fst_add,
        fst_inl, fst_inr, zero_add, add_zero,
        smul_eq_mul, op_smul_eq_smul, map_add, map_mul]
      ring
  map_zero' := by apply ext <;> simp
  map_add' x y := by
    apply ext
    · simp [map_add]
    · simp [map_add, add_mul]

private lemma f_apply (x : R) :
    f x = inl (g x.fst) + inr (g x.snd * PowerSeries.X) := rfl

private lemma g_ne_zero {y : S} (hy : y ≠ 0) : g y ≠ 0 := by
  intro hgy
  apply hy
  apply PowerSeries.ext
  intro k
  have hk2 := congrArg (PowerSeries.coeff (2 * k)) hgy
  simpa [g_apply, PowerSeries.coeff_expand_mul] using hk2

private noncomputable def x₁ : R := inl PowerSeries.X
private noncomputable def x₂ : R := inr 1

private lemma x₁_mem_m : x₁ ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]
  change ¬ IsUnit (PowerSeries.X : S)
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.subset_span rfl

private lemma x₂_mem_m : x₂ ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]
  change ¬ IsUnit (0 : S)
  exact not_isUnit_zero

private lemma m_eq_span : IsLocalRing.maximalIdeal R = Ideal.span {x₁, x₂} := by
  apply le_antisymm
  · intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst,
      ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
      PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, hr⟩
    have hdecomp : x = inl r * x₁ + inl x.snd * x₂ := by
      apply ext
      · simpa [x₁, x₂, mul_comm] using hr
      · simp [x₁, x₂]
    rw [hdecomp]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · exact x₁_mem_m
    · exact x₂_mem_m

private lemma f_x₁ : f x₁ = x₁ ^ 2 := by
  apply ext <;> simp [f_apply, x₁, g_apply, PowerSeries.expand_X]

private lemma f_x₂ : f x₂ = x₁ * x₂ := by
  apply ext <;> simp [f_apply, x₁, x₂, g_apply]

private lemma x₂_sq : x₂ ^ 2 = 0 := by
  apply ext <;> simp [x₂]

private lemma map_m_le_m : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal R := by
  conv_lhs => rw [m_eq_span, Ideal.map_span]
  rw [Ideal.span_le]
  rintro y ⟨z, hz, rfl⟩
  rcases hz with rfl | rfl
  · rw [f_x₁, pow_two]
    exact Ideal.mul_mem_left _ _ x₁_mem_m
  · rw [f_x₂]
    exact Ideal.mul_mem_left _ _ x₂_mem_m

private lemma rad_map_m :
    ((IsLocalRing.maximalIdeal R).map f).radical = IsLocalRing.maximalIdeal R := by
  apply le_antisymm
  · calc
      ((IsLocalRing.maximalIdeal R).map f).radical ≤
          (IsLocalRing.maximalIdeal R).radical := Ideal.radical_mono map_m_le_m
      _ = IsLocalRing.maximalIdeal R := Ideal.IsPrime.radical inferInstance
  · conv_lhs => rw [m_eq_span]
    rw [Ideal.span_le]
    rintro y (rfl | rfl)
    · refine ⟨2, ?_⟩
      rw [← f_x₁]
      exact Ideal.mem_map_of_mem _ x₁_mem_m
    · refine ⟨2, ?_⟩
      rw [x₂_sq]
      exact Ideal.zero_mem _

private lemma map_m_le_sq :
    (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal R ^ 2 := by
  conv_lhs => rw [m_eq_span, Ideal.map_span]
  rw [Ideal.span_le]
  rintro y ⟨z, hz, rfl⟩
  rcases hz with rfl | rfl
  · rw [f_x₁, pow_two, pow_two]
    exact Ideal.mul_mem_mul x₁_mem_m x₁_mem_m
  · rw [f_x₂, pow_two]
    exact Ideal.mul_mem_mul x₁_mem_m x₂_mem_m

private lemma map_m_ev : ∀ᶠ n in atTop,
    (IsLocalRing.maximalIdeal R).map (OMA.S_mo_120573.ringIter f n) ≤
      IsLocalRing.maximalIdeal R ^ 2 := by
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => simpa [OMA.S_mo_120573.ringIter] using map_m_le_sq
  | succ k ih =>
    have hcomp : OMA.S_mo_120573.ringIter f (k + 1 + 1) =
        f.comp (OMA.S_mo_120573.ringIter f (k + 1)) := rfl
    rw [hcomp, ← Ideal.map_map]
    calc
      ((IsLocalRing.maximalIdeal R).map (OMA.S_mo_120573.ringIter f (k + 1))).map f ≤
          (IsLocalRing.maximalIdeal R ^ 2).map f := Ideal.map_mono ih
      _ = ((IsLocalRing.maximalIdeal R).map f) ^ 2 := Ideal.map_pow _ _ _
      _ ≤ IsLocalRing.maximalIdeal R ^ 2 := by
        rw [pow_two ((IsLocalRing.maximalIdeal R).map f), pow_two (IsLocalRing.maximalIdeal R)]
        exact Ideal.mul_mono map_m_le_m map_m_le_m

private noncomputable def a : Ideal R := Ideal.span {x₂}

private lemma a_sq : a ^ 2 = ⊥ := by
  dsimp [a]
  rw [pow_two, Ideal.span_mul_span, Set.singleton_mul_singleton, Ideal.span_singleton_eq_bot]
  simpa [pow_two] using x₂_sq

private lemma a_map_le : a.map f ≤ a := by
  dsimp [a]
  rw [Ideal.map_span, Set.image_singleton, f_x₂, Ideal.span_singleton_le_iff_mem]
  exact Ideal.mul_mem_left _ x₁ (Ideal.subset_span rfl)

private lemma a_rad : (a.map f).radical = a.radical := by
  apply le_antisymm
  · exact Ideal.radical_mono a_map_le
  · rw [Ideal.radical_le_radical_iff]
    dsimp [a]
    rw [Ideal.span_singleton_le_iff_mem]
    refine ⟨2, ?_⟩
    rw [x₂_sq]
    exact Ideal.zero_mem _

private lemma iter_x₂_snd_ne_zero (n : ℕ) : (OMA.S_mo_120573.ringIter f n x₂).snd ≠ 0 := by
  induction n with
  | zero => simp [OMA.S_mo_120573.ringIter, x₂]
  | succ n ih =>
    change (f (OMA.S_mo_120573.ringIter f n x₂)).snd ≠ 0
    rw [f_apply]
    simpa using mul_ne_zero (g_ne_zero ih) PowerSeries.X_ne_zero

end MO120573Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120573.main) := by
  intro hmain
  have hbad := @hmain MO120573Disproof.R _
    MO120573Disproof.isLocalRing_R MO120573Disproof.isNoetherianRing_R
    MO120573Disproof.f MO120573Disproof.a
    MO120573Disproof.rad_map_m MO120573Disproof.map_m_ev
    MO120573Disproof.a_map_le MO120573Disproof.a_rad
  rcases hbad.exists with ⟨n, hn⟩
  rw [MO120573Disproof.a_sq, le_bot_iff] at hn
  have hmem : OMA.S_mo_120573.ringIter MO120573Disproof.f n MO120573Disproof.x₂ ∈
      MO120573Disproof.a.map (OMA.S_mo_120573.ringIter MO120573Disproof.f n) :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  rw [hn, Ideal.mem_bot] at hmem
  exact MO120573Disproof.iter_x₂_snd_ne_zero n (by simp [hmem])
