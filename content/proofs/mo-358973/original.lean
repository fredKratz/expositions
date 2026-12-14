import OMAStatements.S_mo_358973

namespace OMA.P_mo_358973

open CategoryTheory groupCohomology OMA.S_mo_358973

noncomputable section

/-!
## Section 1: The 2-generated left-ordered group `G0 = Γ_ℤ ⋊ ℤ` and `Φ : G0 → ZMod 2`
-/

/-- The sign `(-1)^(∑_{i < j} y i) ∈ {1, -1}` used in the twisted multiplication on `Γ_ℤ`. -/
private def signBefore (y : ℤ →₀ ℤ) (j : ℤ) : ℤ :=
  if Even ((y.support.filter (· < j)).sum y) then 1 else -1

private lemma signBefore_eq_one_or_neg_one (y : ℤ →₀ ℤ) (j : ℤ) :
    signBefore y j = 1 ∨ signBefore y j = -1 := by
  unfold signBefore; split_ifs <;> simp

private lemma signBefore_sq (y : ℤ →₀ ℤ) (j : ℤ) :
    signBefore y j * signBefore y j = 1 := by
  rcases signBefore_eq_one_or_neg_one y j with h | h <;> simp [h]

private lemma signBefore_zero (j : ℤ) : signBefore 0 j = 1 := by
  simp [signBefore]

private lemma sum_filter_eq_of_subset (y : ℤ →₀ ℤ) (j : ℤ) (S : Finset ℤ)
    (hS : y.support ⊆ S) :
    (y.support.filter (· < j)).sum y = (S.filter (· < j)).sum y := by
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hS hi.1, hi.2⟩
  · intro i hi hnot
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hi hnot
    by_contra hne
    exact hnot hne hi.2

private lemma even_sign_mul (s a : ℤ) (hs : s = 1 ∨ s = -1) :
    Even (s * a) ↔ Even a := by
  rcases hs with rfl | rfl <;> simp

private lemma even_sum_congr {ι : Type*} (S : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ S, Even (f i) ↔ Even (g i)) :
    Even (S.sum f) ↔ Even (S.sum g) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.even_add, Int.even_add]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    tauto

/-- Carrier of `Γ_ℤ`: finitely supported functions `ℤ →₀ ℤ` with twisted multiplication
`(x * y) j = signBefore y j * x j + y j`. -/
private structure GammaZ where
  val : ℤ →₀ ℤ

private lemma GammaZ.ext {x y : GammaZ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private def gammaMulFun (x y : ℤ →₀ ℤ) : ℤ →₀ ℤ :=
  Finsupp.onFinset (x.support ∪ y.support)
    (fun j => signBefore y j * x j + y j)
    (fun j hj => by
      by_contra hnot
      simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
      exact hj (by simp [hnot.1, hnot.2]))

private lemma gammaMulFun_apply (x y : ℤ →₀ ℤ) (j : ℤ) :
    gammaMulFun x y j = signBefore y j * x j + y j := rfl

private lemma signBefore_gammaMulFun (x y : ℤ →₀ ℤ) (j : ℤ) :
    signBefore (gammaMulFun x y) j = signBefore x j * signBefore y j := by
  let S : Finset ℤ := x.support ∪ y.support
  have hSxy : (gammaMulFun x y).support ⊆ S := by
    intro i hi
    simp only [Finsupp.mem_support_iff, gammaMulFun_apply] at hi
    by_contra hnot
    simp only [S, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
    exact hi (by simp [hnot.1, hnot.2])
  have hSx : x.support ⊆ S := Finset.subset_union_left
  have hSy : y.support ⊆ S := Finset.subset_union_right
  have hev : Even (((gammaMulFun x y).support.filter (· < j)).sum (gammaMulFun x y)) ↔
      Even ((x.support.filter (· < j)).sum x + (y.support.filter (· < j)).sum y) := by
    rw [sum_filter_eq_of_subset _ j S hSxy, sum_filter_eq_of_subset _ j S hSx,
      sum_filter_eq_of_subset _ j S hSy, ← Finset.sum_add_distrib]
    apply even_sum_congr
    intro i _
    rw [gammaMulFun_apply, Int.even_add, Int.even_add,
      even_sign_mul _ _ (signBefore_eq_one_or_neg_one y i)]
  unfold signBefore
  have hev' : Even ((gammaMulFun x y).support.filter (· < j) |>.sum (gammaMulFun x y)) ↔
      (Even ((x.support.filter (· < j)).sum x) ↔ Even ((y.support.filter (· < j)).sum y)) := by
    rw [hev, Int.even_add]
  by_cases hx : Even ((x.support.filter (· < j)).sum x) <;>
    by_cases hy : Even ((y.support.filter (· < j)).sum y)
  · have hxy : Even (((gammaMulFun x y).support.filter (· < j)).sum (gammaMulFun x y)) :=
      hev'.mpr (iff_of_true hx hy)
    simp [hx, hy, hxy]
  · have hxy : ¬ Even (((gammaMulFun x y).support.filter (· < j)).sum (gammaMulFun x y)) := by
      rw [hev']; tauto
    simp [hx, hy, hxy]
  · have hxy : ¬ Even (((gammaMulFun x y).support.filter (· < j)).sum (gammaMulFun x y)) := by
      rw [hev']; tauto
    simp [hx, hy, hxy]
  · have hxy : Even (((gammaMulFun x y).support.filter (· < j)).sum (gammaMulFun x y)) := by
      rw [hev']; tauto
    simp [hx, hy, hxy]

private def gammaInvFun (x : ℤ →₀ ℤ) : ℤ →₀ ℤ :=
  Finsupp.onFinset x.support
    (fun j => -signBefore x j * x j)
    (fun j hj => by
      by_contra hnot
      simp only [Finsupp.mem_support_iff, not_not] at hnot
      exact hj (by simp [hnot]))

private lemma gammaInvFun_apply (x : ℤ →₀ ℤ) (j : ℤ) :
    gammaInvFun x j = -signBefore x j * x j := rfl

private instance : Group GammaZ where
  mul x y := ⟨gammaMulFun x.val y.val⟩
  one := ⟨0⟩
  inv x := ⟨gammaInvFun x.val⟩
  mul_assoc x y z := by
    apply GammaZ.ext
    ext j
    change signBefore z.val j * (signBefore y.val j * x.val j + y.val j) + z.val j =
      signBefore (gammaMulFun y.val z.val) j * x.val j + (signBefore z.val j * y.val j + z.val j)
    rw [signBefore_gammaMulFun]
    ring
  one_mul x := by
    apply GammaZ.ext; ext j
    change signBefore x.val j * 0 + x.val j = x.val j
    ring
  mul_one x := by
    apply GammaZ.ext; ext j
    change signBefore 0 j * x.val j + 0 = x.val j
    rw [signBefore_zero]; ring
  inv_mul_cancel x := by
    apply GammaZ.ext; ext j
    change signBefore x.val j * (-signBefore x.val j * x.val j) + x.val j = 0
    have hsq := signBefore_sq x.val j
    calc signBefore x.val j * (-signBefore x.val j * x.val j) + x.val j
        = -(signBefore x.val j * signBefore x.val j) * x.val j + x.val j := by ring
      _ = -1 * x.val j + x.val j := by rw [hsq]
      _ = 0 := by ring

private lemma GammaZ.mul_val (x y : GammaZ) (j : ℤ) :
    (x * y).val j = signBefore y.val j * x.val j + y.val j := rfl

private lemma GammaZ.one_val (j : ℤ) : (1 : GammaZ).val j = 0 := rfl

private lemma GammaZ.inv_val (x : GammaZ) (j : ℤ) :
    (x⁻¹).val j = -signBefore x.val j * x.val j := rfl

/-- Shift automorphism of `Γ_ℤ`: `(shift k x).val j = x.val (j - k)`. -/
private def gammaShiftFun (k : ℤ) (x : ℤ →₀ ℤ) : ℤ →₀ ℤ :=
  Finsupp.equivMapDomain (Equiv.addRight k) x

private lemma gammaShiftFun_apply (k : ℤ) (x : ℤ →₀ ℤ) (j : ℤ) :
    gammaShiftFun k x j = x (j - k) := by
  unfold gammaShiftFun
  rw [Finsupp.equivMapDomain_apply]
  rfl

private lemma signBefore_gammaShiftFun (k : ℤ) (y : ℤ →₀ ℤ) (j : ℤ) :
    signBefore (gammaShiftFun k y) j = signBefore y (j - k) := by
  unfold signBefore
  have hsum : ((gammaShiftFun k y).support.filter (· < j)).sum (gammaShiftFun k y) =
      (y.support.filter (· < j - k)).sum y := by
    refine Finset.sum_bij (fun i _ => i - k) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, gammaShiftFun_apply] at hi ⊢
      exact ⟨hi.1, by omega⟩
    · intro a _ b _ hab; omega
    · intro b hb
      simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hb
      refine ⟨b + k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, gammaShiftFun_apply]
      exact ⟨by simpa using hb.1, by omega⟩
    · intro i _; exact gammaShiftFun_apply k y i
  rw [hsum]

private def gammaShift (k : ℤ) (x : GammaZ) : GammaZ :=
  ⟨gammaShiftFun k x.val⟩

private lemma gammaShift_mul (k : ℤ) (x y : GammaZ) :
    gammaShift k (x * y) = gammaShift k x * gammaShift k y := by
  apply GammaZ.ext; ext j
  simp only [gammaShift, GammaZ.mul_val, gammaShiftFun_apply, signBefore_gammaShiftFun]

private lemma gammaShift_zero (x : GammaZ) : gammaShift 0 x = x := by
  apply GammaZ.ext; ext j
  simp [gammaShift, gammaShiftFun_apply]

private lemma gammaShift_add (k₁ k₂ : ℤ) (x : GammaZ) :
    gammaShift (k₁ + k₂) x = gammaShift k₁ (gammaShift k₂ x) := by
  apply GammaZ.ext; ext j
  simp only [gammaShift, gammaShiftFun_apply]
  congr 1; ring

private lemma gammaShift_one (k : ℤ) : gammaShift k 1 = 1 := by
  apply GammaZ.ext; ext j
  simp [gammaShift, gammaShiftFun_apply, GammaZ.one_val]

/-- The 2-generated group `G0 = Γ_ℤ ⋊ ℤ`. -/
private structure G0 where
  f : GammaZ
  k : ℤ

private lemma G0.ext {x y : G0} (hf : x.f = y.f) (hk : x.k = y.k) : x = y := by
  cases x; cases y; congr

private instance : Group G0 where
  mul x y := ⟨x.f * gammaShift x.k y.f, x.k + y.k⟩
  one := ⟨1, 0⟩
  inv x := ⟨gammaShift (-x.k) x.f⁻¹, -x.k⟩
  mul_assoc x y z := by
    apply G0.ext
    · change (x.f * gammaShift x.k y.f) * gammaShift (x.k + y.k) z.f =
        x.f * gammaShift x.k (y.f * gammaShift y.k z.f)
      simp only [gammaShift_mul, gammaShift_add, mul_assoc]
    · change (x.k + y.k) + z.k = x.k + (y.k + z.k); ring
  one_mul x := by
    apply G0.ext
    · change 1 * gammaShift 0 x.f = x.f; simp [gammaShift_zero]
    · change 0 + x.k = x.k; ring
  mul_one x := by
    apply G0.ext
    · change x.f * gammaShift x.k 1 = x.f; simp [gammaShift_one]
    · change x.k + 0 = x.k; ring
  inv_mul_cancel x := by
    apply G0.ext
    · change gammaShift (-x.k) x.f⁻¹ * gammaShift (-x.k) x.f = 1
      simp only [← gammaShift_mul, inv_mul_cancel, gammaShift_one]
    · change -x.k + x.k = 0; ring

private lemma G0.mul_f (x y : G0) : (x * y).f = x.f * gammaShift x.k y.f := rfl
private lemma G0.mul_k (x y : G0) : (x * y).k = x.k + y.k := rfl
private lemma G0.one_f : (1 : G0).f = 1 := rfl
private lemma G0.one_k : (1 : G0).k = 0 := rfl
private lemma G0.inv_f (x : G0) : (x⁻¹).f = gammaShift (-x.k) x.f⁻¹ := rfl
private lemma G0.inv_k (x : G0) : (x⁻¹).k = -x.k := rfl

/-- The two generators `a` and `t` of `G0`. -/
private def genA : G0 := ⟨⟨Finsupp.single 0 1⟩, 0⟩
private def genT : G0 := ⟨1, 1⟩

private lemma genT_zpow (n : ℤ) : genT ^ n = ⟨1, n⟩ := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [zpow_add, ih, zpow_one]
    apply G0.ext
    · change 1 * gammaShift (m : ℤ) 1 = 1; simp [gammaShift_one]
    · change (m : ℤ) + 1 = (m : ℤ) + 1; rfl
  | pred m ih =>
    rw [zpow_sub, ih, zpow_one]
    apply G0.ext
    · change 1 * gammaShift (-(m : ℤ)) (gammaShift (-1) (1 : GammaZ)⁻¹) = 1
      simp [gammaShift_one]
    · change -(m : ℤ) + -1 = -(m : ℤ) - 1; ring

private lemma genA_single_zpow (i c : ℤ) :
    (⟨⟨Finsupp.single i 1⟩, 0⟩ : G0) ^ c = ⟨⟨Finsupp.single i c⟩, 0⟩ := by
  have hmul : ∀ a b : ℤ, (⟨⟨Finsupp.single i a⟩, 0⟩ : G0) * ⟨⟨Finsupp.single i b⟩, 0⟩ =
      ⟨⟨Finsupp.single i (a + b)⟩, 0⟩ := by
    intro a b
    apply G0.ext
    · apply GammaZ.ext; ext j
      simp only [G0.mul_f, gammaShift_zero, GammaZ.mul_val]
      have hsb : signBefore (Finsupp.single i b) j = if i < j ∧ ¬ Even b then -1 else 1 := by
        unfold signBefore
        by_cases hb : b = 0
        · subst hb; simp
        · have hsupp : (Finsupp.single i b).support = {i} := by
            ext x; simp [hb]
          rw [hsupp]
          by_cases hij : i < j
          · have hfilt : ({i} : Finset ℤ).filter (· < j) = {i} := by
              ext x; simp; omega
            rw [hfilt, Finset.sum_singleton, Finsupp.single_eq_same]
            by_cases heb : Even b <;> simp [hij, heb]
          · have hfilt : ({i} : Finset ℤ).filter (· < j) = ∅ := by
              ext x; simp; omega
            rw [hfilt]
            simp [hij]
      by_cases hji : j = i
      · subst hji
        rw [hsb]; simp [Finsupp.single_eq_same]
      · simp [Finsupp.single_eq_of_ne hji]
    · change (0 : ℤ) + 0 = 0; ring
  induction c using Int.induction_on with
  | zero =>
    apply G0.ext
    · exact GammaZ.ext (by ext j; simp [G0.one_f, GammaZ.one_val])
    · rfl
  | succ m ih =>
    rw [zpow_add, ih, zpow_one, hmul]
  | pred m ih =>
    have hinv : (⟨⟨Finsupp.single i 1⟩, 0⟩ : G0)⁻¹ = ⟨⟨Finsupp.single i (-1)⟩, 0⟩ := by
      apply inv_eq_of_mul_eq_one_left
      rw [hmul]; apply G0.ext
      · exact GammaZ.ext (by ext j; simp [G0.one_f, GammaZ.one_val])
      · rfl
    rw [zpow_sub, ih, zpow_one, hinv, hmul]; rfl

private lemma G0_generated_by_two : Subgroup.closure ({genA, genT} : Set G0) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hA : genA ∈ Subgroup.closure ({genA, genT} : Set G0) :=
    Subgroup.subset_closure (by simp)
  have hT : genT ∈ Subgroup.closure ({genA, genT} : Set G0) :=
    Subgroup.subset_closure (by simp)
  have hsingle : ∀ i c : ℤ, (⟨⟨Finsupp.single i c⟩, 0⟩ : G0) ∈
      Subgroup.closure ({genA, genT} : Set G0) := by
    intro i c
    have hconj : genT ^ i * genA * (genT ^ i)⁻¹ = ⟨⟨Finsupp.single i 1⟩, 0⟩ := by
      rw [genT_zpow]
      apply G0.ext
      · apply GammaZ.ext; ext j
        have hinv1 : ({ f := (1 : GammaZ), k := i } : G0)⁻¹ = { f := 1, k := -i } := by
          apply G0.ext
          · simp [G0.inv_f, gammaShift_one]
          · rfl
        rw [hinv1]
        change ((1 * gammaShift i ⟨Finsupp.single 0 1⟩) * gammaShift (i + 0) 1).val j =
          Finsupp.single i 1 j
        rw [one_mul, gammaShift_one, mul_one]
        simp only [gammaShift, gammaShiftFun_apply, Finsupp.single_apply]
        by_cases h : i = j
        · subst h; simp
        · have hne : (0 : ℤ) ≠ j - i := by omega
          simp [h, hne]
      · change (i + 0) + (-i) = 0; ring
    have h1 : (⟨⟨Finsupp.single i 1⟩, 0⟩ : G0) ∈ Subgroup.closure ({genA, genT} : Set G0) := by
      rw [← hconj]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hT i) hA)
        (Subgroup.inv_mem _ (Subgroup.zpow_mem _ hT i))
    rw [← genA_single_zpow i c]
    exact Subgroup.zpow_mem _ h1 c
  have hf_mem : ∀ (S : Finset ℤ) (f : ℤ →₀ ℤ), f.support ⊆ S →
      (⟨⟨f⟩, 0⟩ : G0) ∈ Subgroup.closure ({genA, genT} : Set G0) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro f hfS
      by_cases hne : S.Nonempty
      · let m := S.min' hne
        have hmS : m ∈ S := Finset.min'_mem S hne
        let f' : ℤ →₀ ℤ := f - Finsupp.single m (f m)
        have hf'_supp : f'.support ⊆ S.erase m := by
          intro j hj
          simp only [Finset.mem_erase, Finsupp.mem_support_iff, f', Finsupp.sub_apply,
            Finsupp.single_apply] at hj ⊢
          by_cases hjm : j = m
          · subst hjm; simp at hj
          · refine ⟨hjm, hfS (Finsupp.mem_support_iff.mpr ?_)⟩
            have hmne : m ≠ j := Ne.symm hjm
            simpa [hmne] using hj
        have hlt : S.erase m ⊂ S := Finset.erase_ssubset hmS
        have hf'_mem : (⟨⟨f'⟩, 0⟩ : G0) ∈ Subgroup.closure ({genA, genT} : Set G0) :=
          ih (S.erase m) hlt f' hf'_supp
        have hdecomp : (⟨⟨f⟩, 0⟩ : G0) = ⟨⟨Finsupp.single m (f m)⟩, 0⟩ * ⟨⟨f'⟩, 0⟩ := by
          apply G0.ext
          · apply GammaZ.ext; ext j
            simp only [G0.mul_f, gammaShift_zero, GammaZ.mul_val]
            have hsb : signBefore f' m = 1 := by
              unfold signBefore
              have hemp : f'.support.filter (· < m) = ∅ := by
                ext i
                simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro hi him
                have hiS : i ∈ S := Finset.mem_of_mem_erase (hf'_supp hi)
                exact not_lt_of_ge (Finset.min'_le S i hiS) him
              simp [hemp]
            by_cases hjm : j = m
            · subst hjm
              rw [hsb]
              simp [f']
            · simp [f', Ne.symm hjm]
          · change (0 : ℤ) = 0 + 0; ring
        rw [hdecomp]
        exact Subgroup.mul_mem _ (hsingle m (f m)) hf'_mem
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        have hf0 : f = 0 := by
          ext j
          by_contra h
          exact Finset.notMem_empty j (hfS (Finsupp.mem_support_iff.mpr h))
        subst hf0
        exact Subgroup.one_mem _
  have hg : g = ⟨g.f, 0⟩ * genT ^ g.k := by
    rw [genT_zpow]
    apply G0.ext
    · simp [G0.mul_f, gammaShift_one]
    · simp [G0.mul_k]
  rw [hg]
  exact Subgroup.mul_mem _ (hf_mem g.f.val.support g.f.val (Finset.Subset.refl _))
    (Subgroup.zpow_mem _ hT g.k)

/-- Positive cone for a left-invariant total order on `G0`. -/
private def G0Pos (g : G0) : Prop :=
  0 < g.k ∨ (g.k = 0 ∧ ∃ m : ℤ, 0 < g.f.val m ∧ ∀ i < m, g.f.val i = 0)

private lemma G0Pos_mul {x y : G0} (hx : G0Pos x) (hy : G0Pos y) : G0Pos (x * y) := by
  rcases hx with hxk | ⟨hxk, mx, hmx_pos, hmx_min⟩
  · rcases hy with hyk | ⟨hyk, _⟩
    · left; change 0 < x.k + y.k; omega
    · left; change 0 < x.k + y.k; omega
  · rcases hy with hyk | ⟨hyk, my, hmy_pos, hmy_min⟩
    · left; change 0 < x.k + y.k; omega
    · right
      refine ⟨by change x.k + y.k = 0; omega, ?_⟩
      have hmul : ∀ j, (x * y).f.val j = signBefore y.f.val j * x.f.val j + y.f.val j := by
        intro j; simp [G0.mul_f, hxk, gammaShift_zero, GammaZ.mul_val]
      have hsb_le : ∀ j ≤ my, signBefore y.f.val j = 1 := by
        intro j hj
        unfold signBefore
        have hemp : y.f.val.support.filter (· < j) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.notMem_empty,
            iff_false, not_and]
          intro hi hij
          exact hi (hmy_min i (lt_of_lt_of_le hij hj))
        simp [hemp]
      rcases lt_trichotomy mx my with hlt | heq | hgt
      · refine ⟨mx, ?_, ?_⟩
        · rw [hmul, hsb_le mx (le_of_lt hlt), hmy_min mx hlt]; omega
        · intro i him
          rw [hmul, hmx_min i him, hmy_min i (lt_trans him hlt)]; ring
      · subst heq
        refine ⟨mx, ?_, ?_⟩
        · rw [hmul, hsb_le mx le_rfl]; omega
        · intro i him
          rw [hmul, hmx_min i him, hmy_min i him]; ring
      · refine ⟨my, ?_, ?_⟩
        · rw [hmul, hmx_min my hgt]; omega
        · intro i him
          rw [hmul, hmx_min i (lt_trans him hgt), hmy_min i him]; ring

private lemma not_G0Pos_one : ¬ G0Pos 1 := by
  rintro (h | ⟨_, m, hm, _⟩)
  · simp [G0.one_k] at h
  · simp [G0.one_f, GammaZ.one_val] at hm

private lemma G0Pos_trichotomy (g : G0) : g = 1 ∨ G0Pos g ∨ G0Pos g⁻¹ := by
  rcases lt_trichotomy 0 g.k with hpos | hzero | hneg
  · exact Or.inr (Or.inl (Or.inl hpos))
  · have hk : g.k = 0 := hzero.symm
    by_cases hf : g.f.val = 0
    · left; apply G0.ext
      · exact GammaZ.ext hf
      · exact hk
    · have hne : g.f.val.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
      let m := g.f.val.support.min' hne
      have hm_supp : m ∈ g.f.val.support := Finset.min'_mem _ hne
      have hm_ne : g.f.val m ≠ 0 := Finsupp.mem_support_iff.mp hm_supp
      have hm_min : ∀ i < m, g.f.val i = 0 := by
        intro i him
        by_contra h
        exact not_lt_of_ge (Finset.min'_le _ i (Finsupp.mem_support_iff.mpr h)) him
      rcases lt_or_gt_of_ne hm_ne with hneg_m | hpos_m
      · right; right; right
        refine ⟨by simp [G0.inv_k, hk], m, ?_, ?_⟩
        · have hsb : signBefore g.f.val m = 1 := by
            unfold signBefore
            have hemp : g.f.val.support.filter (· < m) = ∅ := by
              ext i
              simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.notMem_empty,
                iff_false, not_and]
              intro hi him; exact hi (hm_min i him)
            simp [hemp]
          simp [G0.inv_f, hk, gammaShift_zero, GammaZ.inv_val, hsb]; omega
        · intro i him
          simp [G0.inv_f, hk, gammaShift_zero, GammaZ.inv_val, hm_min i him]
      · right; left; right
        exact ⟨hk, m, hpos_m, hm_min⟩
  · right; right; left
    change 0 < -g.k; omega

private lemma not_G0Pos_and_inv {g : G0} (hg : G0Pos g) : ¬ G0Pos g⁻¹ := by
  intro hinv
  have h1 := G0Pos_mul hg hinv
  rw [mul_inv_cancel] at h1
  exact not_G0Pos_one h1

private lemma G0_torsionFree (g : G0) (n : ℕ) (hn : 0 < n) (hgn : g ^ n = 1) : g = 1 := by
  have hpow : ∀ x : G0, G0Pos x → ∀ m : ℕ, 0 < m → G0Pos (x ^ m) := by
    intro x hx m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simpa using hx
      · rw [pow_succ]
        exact G0Pos_mul (ih (Nat.succ_pos m)) hx
  rcases G0Pos_trichotomy g with rfl | hpos | hinv
  · rfl
  · exfalso
    have := hpow g hpos n hn
    rw [hgn] at this
    exact not_G0Pos_one this
  · exfalso
    have h1 : (g⁻¹) ^ n = 1 := by rw [inv_pow, hgn, inv_one]
    have := hpow g⁻¹ hinv n hn
    rw [h1] at this
    exact not_G0Pos_one this

/-- The left-invariant strict order on `G0`: `x < y ↔ G0Pos (x⁻¹ * y)`. -/
private def g0Lt (x y : G0) : Prop := G0Pos (x⁻¹ * y)

private lemma g0Lt_irrefl (x : G0) : ¬ g0Lt x x := by
  unfold g0Lt; rw [inv_mul_cancel]; exact not_G0Pos_one

private lemma g0Lt_trans {x y z : G0} (hxy : g0Lt x y) (hyz : g0Lt y z) : g0Lt x z := by
  unfold g0Lt at *
  have h := G0Pos_mul hxy hyz
  rwa [mul_assoc, ← mul_assoc y, mul_inv_cancel, one_mul] at h

private lemma g0Lt_trichotomy (x y : G0) : x = y ∨ g0Lt x y ∨ g0Lt y x := by
  rcases G0Pos_trichotomy (x⁻¹ * y) with h | h | h
  · left
    have := congrArg (x * ·) h
    simpa [← mul_assoc] using this.symm
  · exact Or.inr (Or.inl h)
  · right; right
    unfold g0Lt
    simpa [mul_inv_rev] using h

private lemma g0Lt_mul_left (g x y : G0) : g0Lt (g * x) (g * y) ↔ g0Lt x y := by
  unfold g0Lt
  have : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by group
  rw [this]

/-- The surjective homomorphism `Φ : G0 → ZMod 2`, summing all coordinates of `f` mod 2. -/
private def phi (g : G0) : ZMod 2 :=
  ((g.f.val.sum fun _ v => v : ℤ) : ZMod 2)

private lemma phi_one : phi 1 = 0 := by
  change (((0 : ℤ →₀ ℤ).sum fun _ v => v : ℤ) : ZMod 2) = 0
  simp

private lemma phi_mul (x y : G0) : phi (x * y) = phi x + phi y := by
  unfold phi
  have hshift_sum : (gammaShift x.k y.f).val.sum (fun _ v => v) = y.f.val.sum (fun _ v => v) := by
    unfold gammaShift gammaShiftFun
    simp [Finsupp.sum_equivMapDomain]
  let S : Finset ℤ := x.f.val.support ∪ (gammaShift x.k y.f).val.support
  have h1 : (x * y).f.val.sum (fun _ v => v) = S.sum (fun i => (x * y).f.val i) := by
    rw [Finsupp.sum]
    apply Finset.sum_subset
    · intro i hi
      simp only [G0.mul_f, GammaZ.mul_val, Finsupp.mem_support_iff] at hi
      by_contra hnot
      simp only [S, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
      exact hi (by simp [hnot.1, hnot.2])
    · intro i _ hi; simp only [Finsupp.mem_support_iff, not_not] at hi; exact hi
  have h2 : x.f.val.sum (fun _ v => v) = S.sum (fun i => x.f.val i) := by
    rw [Finsupp.sum]
    apply Finset.sum_subset Finset.subset_union_left
    intro i _ hi; simp only [Finsupp.mem_support_iff, not_not] at hi; exact hi
  have h3 : (gammaShift x.k y.f).val.sum (fun _ v => v) =
      S.sum (fun i => (gammaShift x.k y.f).val i) := by
    rw [Finsupp.sum]
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi; simp only [Finsupp.mem_support_iff, not_not] at hi; exact hi
  rw [← hshift_sum, h1, h2, h3]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [G0.mul_f, GammaZ.mul_val]
  push_cast
  rcases signBefore_eq_one_or_neg_one (gammaShift x.k y.f).val i with hs | hs
  · simp [hs]
  · rw [hs]
    have hneg : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    rw [hneg]; ring

private lemma phi_inv (x : G0) : phi x⁻¹ = phi x := by
  have h := phi_mul x⁻¹ x
  rw [inv_mul_cancel, phi_one] at h
  have h2 : phi x + phi x = 0 := CharTwo.add_self_eq_zero (phi x)
  calc phi x⁻¹ = phi x⁻¹ + (phi x + phi x) := by rw [h2, add_zero]
    _ = (phi x⁻¹ + phi x) + phi x := by rw [add_assoc]
    _ = 0 + phi x := by rw [← h]
    _ = phi x := zero_add _

private lemma phi_genA : phi genA = 1 := by
  simp [phi, genA]

private lemma phi_genT : phi genT = 0 := by
  change (((0 : ℤ →₀ ℤ).sum fun _ v => v : ℤ) : ZMod 2) = 0
  simp

private def K0 : Subgroup G0 where
  carrier := { g | phi g = 0 }
  one_mem' := phi_one
  mul_mem' := by
    intro a b ha hb
    change phi (a * b) = 0
    rw [phi_mul, ha, hb, add_zero]
  inv_mem' := by
    intro a ha
    change phi a⁻¹ = 0
    rw [phi_inv]; exact ha

private instance : Countable GammaZ :=
  Function.Injective.countable (f := GammaZ.val) (fun _ _ h => GammaZ.ext h)

private instance : Countable G0 :=
  Function.Injective.countable (f := fun g : G0 => (g.f, g.k)) (fun _ _ h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact G0.ext h1 h2)

/-!
## Section 2: Faithful order-preserving action of `K0 = ker Φ` on `[0, 1/2]`
-/

private def k0Lt (x y : K0) : Prop := g0Lt x.1 y.1

private lemma k0Lt_irrefl (x : K0) : ¬ k0Lt x x := g0Lt_irrefl x.1
private lemma k0Lt_trans {x y z : K0} (h1 : k0Lt x y) (h2 : k0Lt y z) : k0Lt x z :=
  g0Lt_trans h1 h2
private lemma k0Lt_trichotomy (x y : K0) : x = y ∨ k0Lt x y ∨ k0Lt y x := by
  rcases g0Lt_trichotomy x.1 y.1 with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
private lemma k0Lt_mul_left (g x y : K0) : k0Lt (g * x) (g * y) ↔ k0Lt x y :=
  g0Lt_mul_left g.1 x.1 y.1

private def k0Enc : K0 → ℕ :=
  Classical.choose (Countable.exists_injective_nat K0)

private lemma k0Enc_injective : Function.Injective k0Enc :=
  Classical.choose_spec (Countable.exists_injective_nat K0)

private def wK (x : K0) : ℝ := (1 / 3 : ℝ) ^ (k0Enc x)

private lemma wK_pos (x : K0) : 0 < wK x := by
  unfold wK; positivity

private lemma wK_nonneg (x : K0) : 0 ≤ wK x := le_of_lt (wK_pos x)

private lemma wK_summable : Summable wK := by
  have hgeo : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact hgeo.comp_injective k0Enc_injective

private lemma wK_mul_summable (g : K0) : Summable (fun x : K0 => wK (g * x)) :=
  wK_summable.comp_injective (mul_right_injective g)

private def totalW : ℝ := ∑' x : K0, wK x

private lemma totalW_pos : 0 < totalW := by
  have hle : wK 1 ≤ totalW :=
    wK_summable.le_tsum 1 (fun x _ => wK_nonneg x)
  linarith [wK_pos 1]

open Classical in
private def aEnd (x : K0) : ℝ :=
  ∑' y : K0, if k0Lt y x then wK y else 0

private def bEnd (x : K0) : ℝ := aEnd x + wK x

private lemma summable_ite_wK (P : K0 → Prop) [DecidablePred P] :
    Summable (fun y : K0 => if P y then wK y else 0) :=
  wK_summable.of_nonneg_of_le (fun y => by split_ifs <;> linarith [wK_nonneg y])
    (fun y => by split_ifs <;> linarith [wK_nonneg y])

private lemma aEnd_nonneg (x : K0) : 0 ≤ aEnd x :=
  tsum_nonneg fun y => by split_ifs <;> linarith [wK_nonneg y]

open Classical in
private lemma bEnd_eq_tsum (x : K0) :
    bEnd x = ∑' y : K0, if k0Lt y x ∨ y = x then wK y else 0 := by
  have hsum := summable_ite_wK (fun y : K0 => k0Lt y x ∨ y = x)
  rw [hsum.tsum_eq_add_tsum_ite x]
  simp only [or_true, ↓reduceIte]
  unfold bEnd aEnd
  rw [add_comm]
  congr 1
  refine tsum_congr fun y => ?_
  by_cases hyx : y = x
  · subst hyx; simp [k0Lt_irrefl]
  · simp [hyx]

private lemma bEnd_le_totalW (x : K0) : bEnd x ≤ totalW := by
  classical
  rw [bEnd_eq_tsum]
  refine (summable_ite_wK (fun y : K0 => k0Lt y x ∨ y = x)).tsum_le_tsum ?_ wK_summable
  intro y
  split_ifs <;> linarith [wK_nonneg y]

private lemma bEnd_le_aEnd_of_lt {x y : K0} (hxy : k0Lt x y) : bEnd x ≤ aEnd y := by
  classical
  rw [bEnd_eq_tsum]
  unfold aEnd
  refine (summable_ite_wK (fun z : K0 => k0Lt z x ∨ z = x)).tsum_le_tsum ?_
    (summable_ite_wK (fun z : K0 => k0Lt z y))
  intro z
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    rcases h1 with hzx | rfl
    · exact k0Lt_trans hzx hxy
    · exact hxy
  · exact wK_nonneg z
  · exact le_rfl

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _

private lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma clamp01_of_le_zero {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 := by
  unfold clamp01
  rw [min_eq_right (by linarith), max_eq_left ht]

private lemma clamp01_of_one_le {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  unfold clamp01
  rw [min_eq_left ht, max_eq_right (by norm_num)]

private lemma clamp01_of_mem_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right h1, max_eq_right h0]

private def psiK (x : K0) (t : ℝ) : ℝ := clamp01 ((t - aEnd x) / wK x)

private lemma continuous_psiK (x : K0) : Continuous (psiK x) :=
  continuous_clamp01.comp ((continuous_id.sub continuous_const).div_const _)

private def rawAlpha (g : K0) (t : ℝ) : ℝ :=
  ∑' x : K0, wK (g * x) * psiK x t

private lemma continuous_rawAlpha (g : K0) : Continuous (rawAlpha g) := by
  refine continuous_tsum (fun x => continuous_const.mul (continuous_psiK x))
    (wK_mul_summable g) (fun x t => ?_)
  rw [Real.norm_eq_abs, psiK, abs_of_nonneg (mul_nonneg (wK_nonneg _) (clamp01_nonneg _))]
  exact mul_le_of_le_one_right (wK_nonneg _) (clamp01_le_one _)

private lemma rawAlpha_zero (g : K0) : rawAlpha g 0 = 0 := by
  unfold rawAlpha
  have h0 : ∀ x : K0, wK (g * x) * psiK x 0 = 0 := by
    intro x
    have hle : (0 - aEnd x) / wK x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [aEnd_nonneg x]) (wK_nonneg x)
    rw [psiK, clamp01_of_le_zero hle, mul_zero]
  simp [h0]

private lemma rawAlpha_totalW (g : K0) : rawAlpha g totalW = totalW := by
  unfold rawAlpha
  have h1 : ∀ x : K0, wK (g * x) * psiK x totalW = wK (g * x) := by
    intro x
    have hge : 1 ≤ (totalW - aEnd x) / wK x := by
      rw [one_le_div (wK_pos x)]
      linarith [bEnd_le_totalW x, show bEnd x = aEnd x + wK x from rfl]
    simp [psiK, clamp01_of_one_le hge]
  simp_rw [h1]
  exact (Equiv.mulLeft g).tsum_eq wK

private lemma rawAlpha_monotone (g : K0) : Monotone (rawAlpha g) := by
  intro t₁ t₂ ht
  have hsum : ∀ t, Summable (fun x : K0 => wK (g * x) * psiK x t) := fun t =>
    (wK_mul_summable g).of_nonneg_of_le
      (fun x => mul_nonneg (wK_nonneg _) (clamp01_nonneg _))
      (fun x => mul_le_of_le_one_right (wK_nonneg _) (clamp01_le_one _))
  refine (hsum t₁).tsum_le_tsum (fun x => ?_) (hsum t₂)
  refine mul_le_mul_of_nonneg_left ?_ (wK_nonneg _)
  unfold psiK clamp01
  exact max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_right (by linarith) (wK_nonneg x)))

private lemma rawAlpha_on_Icc (g x₀ : K0) {t : ℝ} (ha : aEnd x₀ ≤ t) (hb : t ≤ bEnd x₀) :
    rawAlpha g t = aEnd (g * x₀) + wK (g * x₀) * ((t - aEnd x₀) / wK x₀) := by
  classical
  unfold rawAlpha
  have hsum : Summable (fun x : K0 => wK (g * x) * psiK x t) :=
    (wK_mul_summable g).of_nonneg_of_le
      (fun x => mul_nonneg (wK_nonneg _) (clamp01_nonneg _))
      (fun x => mul_le_of_le_one_right (wK_nonneg _) (clamp01_le_one _))
  rw [hsum.tsum_eq_add_tsum_ite x₀]
  have hmid : psiK x₀ t = (t - aEnd x₀) / wK x₀ := by
    apply clamp01_of_mem_Icc
    · exact div_nonneg (by linarith) (wK_nonneg x₀)
    · rw [div_le_one (wK_pos x₀)]
      linarith [show bEnd x₀ = aEnd x₀ + wK x₀ from rfl]
  rw [hmid, add_comm]
  congr 1
  have hrest : (∑' x : K0, if x = x₀ then 0 else wK (g * x) * psiK x t) =
      ∑' x : K0, if k0Lt x x₀ then wK (g * x) else 0 := by
    refine tsum_congr fun x => ?_
    rcases k0Lt_trichotomy x x₀ with rfl | hlt | hgt
    · simp [k0Lt_irrefl]
    · have hne : x ≠ x₀ := fun h => by subst h; exact k0Lt_irrefl x hlt
      have hge : 1 ≤ (t - aEnd x) / wK x := by
        rw [one_le_div (wK_pos x)]
        linarith [bEnd_le_aEnd_of_lt hlt, show bEnd x = aEnd x + wK x from rfl]
      simp [hne, hlt, psiK, clamp01_of_one_le hge]
    · have hne : x ≠ x₀ := fun h => by subst h; exact k0Lt_irrefl x hgt
      have hnot : ¬ k0Lt x x₀ := fun h => k0Lt_irrefl x (k0Lt_trans h hgt)
      have hle : (t - aEnd x) / wK x ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [bEnd_le_aEnd_of_lt hgt]) (wK_nonneg x)
      simp [hne, hnot, psiK, clamp01_of_le_zero hle]
  rw [hrest]
  unfold aEnd
  rw [← (Equiv.mulLeft g).tsum_eq (fun y => if k0Lt y (g * x₀) then wK y else 0)]
  refine tsum_congr fun x => ?_
  change (if k0Lt x x₀ then wK (g * x) else 0) = if k0Lt (g * x) (g * x₀) then wK (g * x) else 0
  rw [k0Lt_mul_left]

private lemma finset_exists_max_k0 (F : Finset K0) (hF : F.Nonempty) :
    ∃ m ∈ F, ∀ y ∈ F, k0Lt y m ∨ y = m := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨m, hm, hmax⟩
      rcases k0Lt_trichotomy a m with rfl | hlt | hgt
      · exact ⟨a, Finset.mem_insert_self _ _, fun y hy => by
          rcases Finset.mem_insert.mp hy with rfl | hys
          · exact Or.inr rfl
          · exact hmax y hys⟩
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact Or.inl hlt
        · exact hmax y hys
      · refine ⟨a, Finset.mem_insert_self _ _, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact Or.inr rfl
        · rcases hmax y hys with hym | rfl
          · exact Or.inl (k0Lt_trans hym hgt)
          · exact Or.inl hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun y hy => Or.inr (Finset.mem_singleton.mp hy)⟩

private lemma finset_exists_min_k0 (F : Finset K0) (hF : F.Nonempty) :
    ∃ m ∈ F, ∀ y ∈ F, k0Lt m y ∨ y = m := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨m, hm, hmin⟩
      rcases k0Lt_trichotomy a m with rfl | hlt | hgt
      · exact ⟨a, Finset.mem_insert_self _ _, fun y hy => by
          rcases Finset.mem_insert.mp hy with rfl | hys
          · exact Or.inr rfl
          · exact hmin y hys⟩
      · refine ⟨a, Finset.mem_insert_self _ _, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact Or.inr rfl
        · rcases hmin y hys with hmy | rfl
          · exact Or.inl (k0Lt_trans hlt hmy)
          · exact Or.inl hlt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact Or.inl hgt
        · exact hmin y hys
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun y hy => Or.inr (Finset.mem_singleton.mp hy)⟩

private lemma union_Icc_dense {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ totalW) :
    ∃ x : K0, ∃ t : ℝ, u < t ∧ t < v ∧ aEnd x ≤ t ∧ t ≤ bEnd x := by
  classical
  by_contra hnone
  push Not at hnone
  have hdisj : ∀ x : K0, bEnd x ≤ u ∨ v ≤ aEnd x := by
    intro x
    by_contra hnot
    push Not at hnot
    let t := (max u (aEnd x) + min v (bEnd x)) / 2
    have hlt : max u (aEnd x) < min v (bEnd x) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨huv, hnot.2⟩, ⟨hnot.1, by unfold bEnd; linarith [wK_pos x]⟩⟩
    have h1 : u < t := by dsimp only [t]; linarith [le_max_left u (aEnd x)]
    have h2 : t < v := by dsimp only [t]; linarith [min_le_left v (bEnd x)]
    have h3 : aEnd x ≤ t := by dsimp only [t]; linarith [le_max_right u (aEnd x)]
    have h4 : t ≤ bEnd x := by dsimp only [t]; linarith [min_le_right v (bEnd x)]
    linarith [hnone x t h1 h2 h3]
  have hS_le : (∑' x : K0, if bEnd x ≤ u then wK x else 0) ≤ u := by
    refine (summable_ite_wK (fun x => bEnd x ≤ u)).tsum_le_of_sum_le fun F => ?_
    let F' := F.filter (fun x => bEnd x ≤ u)
    have hsum_eq : (∑ x ∈ F, if bEnd x ≤ u then wK x else 0) = ∑ x ∈ F', wK x := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    by_cases hne : F'.Nonempty
    · rcases finset_exists_max_k0 F' hne with ⟨m, hm, hmax⟩
      have hbm : bEnd m ≤ u := (Finset.mem_filter.mp hm).2
      have hle : ∑ x ∈ F', wK x ≤ ∑' y : K0, if k0Lt y m ∨ y = m then wK y else 0 := by
        calc ∑ x ∈ F', wK x
            = ∑ x ∈ F', (if k0Lt x m ∨ x = m then wK x else 0) :=
              Finset.sum_congr rfl fun x hx => by simp [hmax x hx]
          _ ≤ ∑' y : K0, if k0Lt y m ∨ y = m then wK y else 0 :=
              (summable_ite_wK _).sum_le_tsum F' (fun y _ => by split_ifs <;> linarith [wK_nonneg y])
      rw [← bEnd_eq_tsum] at hle
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne, hu]
  have hT_le : (∑' x : K0, if v ≤ aEnd x then wK x else 0) ≤ totalW - v := by
    refine (summable_ite_wK (fun x => v ≤ aEnd x)).tsum_le_of_sum_le fun F => ?_
    let F' := F.filter (fun x => v ≤ aEnd x)
    have hsum_eq : (∑ x ∈ F, if v ≤ aEnd x then wK x else 0) = ∑ x ∈ F', wK x := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    by_cases hne : F'.Nonempty
    · rcases finset_exists_min_k0 F' hne with ⟨m, hm, hmin⟩
      have ham : v ≤ aEnd m := (Finset.mem_filter.mp hm).2
      have hsum_disj : (∑ x ∈ F', wK x) + aEnd m ≤ totalW := by
        have hF'_tsum : ∑ x ∈ F', wK x = ∑' y : K0, if y ∈ F' then wK y else 0 := by
          rw [tsum_eq_sum (s := F') (fun y hy => if_neg hy)]
          exact Finset.sum_congr rfl fun y hy => (if_pos hy).symm
        rw [hF'_tsum, aEnd, ← (summable_ite_wK (· ∈ F')).tsum_add (summable_ite_wK (fun y => k0Lt y m))]
        refine ((summable_ite_wK (· ∈ F')).add (summable_ite_wK (fun y => k0Lt y m))).tsum_le_tsum
          (fun y => ?_) wK_summable
        by_cases hy : y ∈ F'
        · have hnotlt : ¬ k0Lt y m := by
            intro hlt
            rcases hmin y hy with hmy | rfl
            · exact k0Lt_irrefl y (k0Lt_trans hlt hmy)
            · exact k0Lt_irrefl y hlt
          simp [hy, hnotlt]
        · simp only [hy, ↓reduceIte, zero_add]
          split_ifs <;> linarith [wK_nonneg y]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]; linarith
  have hsplit : totalW = (∑' x : K0, if bEnd x ≤ u then wK x else 0) +
      (∑' x : K0, if v ≤ aEnd x then wK x else 0) := by
    rw [← (summable_ite_wK (fun x => bEnd x ≤ u)).tsum_add (summable_ite_wK (fun x => v ≤ aEnd x))]
    unfold totalW
    refine tsum_congr fun x => ?_
    rcases hdisj x with h1 | h2
    · have hnot2 : ¬ v ≤ aEnd x := by unfold bEnd at h1; linarith [wK_pos x]
      simp [h1, hnot2]
    · have hnot1 : ¬ bEnd x ≤ u := by unfold bEnd; linarith [wK_pos x]
      simp [hnot1, h2]
  linarith

private lemma eq_on_Icc_of_eq_on_intervals {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq : ∀ x : K0, ∀ t : ℝ, aEnd x ≤ t → t ≤ bEnd x → f₁ t = f₂ t) :
    ∀ t : ℝ, 0 ≤ t → t ≤ totalW → f₁ t = f₂ t := by
  intro t ht0 htW
  by_contra hne
  have hcont : Continuous (fun s => f₁ s - f₂ s) := hf₁.sub hf₂
  have hpos : 0 < |f₁ t - f₂ t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases Metric.continuous_iff.mp hcont t (|f₁ t - f₂ t| / 2) (by linarith) with ⟨δ, hδpos, hδ⟩
  let u := max 0 (t - δ / 2)
  let v := min totalW (t + δ / 2)
  have hu : 0 ≤ u := le_max_left _ _
  have hv : v ≤ totalW := min_le_left _ _
  have huv : u < v := by
    simp only [u, v, lt_min_iff, max_lt_iff]
    exact ⟨⟨totalW_pos, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rcases union_Icc_dense hu huv hv with ⟨x, s, hus, hsv, has, hbs⟩
  have hdist : dist s t < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right 0 (t - δ / 2), min_le_right totalW (t + δ / 2)]
  have hclose := hδ s hdist
  rw [Real.dist_eq, heq x s has hbs, sub_self, zero_sub, abs_neg] at hclose
  linarith

private lemma rawAlpha_one (t : ℝ) (h0 : 0 ≤ t) (hW : t ≤ totalW) : rawAlpha 1 t = t := by
  refine eq_on_Icc_of_eq_on_intervals (continuous_rawAlpha 1) continuous_id (fun x s ha hb => ?_) t h0 hW
  rw [rawAlpha_on_Icc 1 x ha hb, one_mul, mul_div_cancel₀ _ (ne_of_gt (wK_pos x))]
  simp only [id_eq]; ring

private lemma rawAlpha_mem_Icc (g : K0) {t : ℝ} (h0 : 0 ≤ t) (hW : t ≤ totalW) :
    0 ≤ rawAlpha g t ∧ rawAlpha g t ≤ totalW := by
  constructor
  · rw [← rawAlpha_zero g]; exact rawAlpha_monotone g h0
  · rw [← rawAlpha_totalW g]; exact rawAlpha_monotone g hW

private lemma rawAlpha_mul (g₁ g₂ : K0) (t : ℝ) (h0 : 0 ≤ t) (hW : t ≤ totalW) :
    rawAlpha (g₁ * g₂) t = rawAlpha g₁ (rawAlpha g₂ t) := by
  refine eq_on_Icc_of_eq_on_intervals (continuous_rawAlpha (g₁ * g₂))
    ((continuous_rawAlpha g₁).comp (continuous_rawAlpha g₂)) (fun x s ha hb => ?_) t h0 hW
  simp only [Function.comp_apply]
  rw [rawAlpha_on_Icc (g₁ * g₂) x ha hb, rawAlpha_on_Icc g₂ x ha hb]
  have hratio0 : 0 ≤ (s - aEnd x) / wK x := div_nonneg (by linarith) (wK_nonneg x)
  have hratio1 : (s - aEnd x) / wK x ≤ 1 := by
    rw [div_le_one (wK_pos x)]; linarith [show bEnd x = aEnd x + wK x from rfl]
  have ha' : aEnd (g₂ * x) ≤ aEnd (g₂ * x) + wK (g₂ * x) * ((s - aEnd x) / wK x) := by
    nlinarith [wK_pos (g₂ * x)]
  have hb' : aEnd (g₂ * x) + wK (g₂ * x) * ((s - aEnd x) / wK x) ≤ bEnd (g₂ * x) := by
    unfold bEnd; nlinarith [wK_pos (g₂ * x)]
  rw [rawAlpha_on_Icc g₁ (g₂ * x) ha' hb', mul_assoc]
  have hsimp : (aEnd (g₂ * x) + wK (g₂ * x) * ((s - aEnd x) / wK x) - aEnd (g₂ * x)) / wK (g₂ * x) =
      (s - aEnd x) / wK x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (ne_of_gt (wK_pos (g₂ * x)))]
  rw [hsimp]

private lemma rawAlpha_strictMonoOn (g : K0) :
    StrictMonoOn (rawAlpha g) (Set.Icc 0 totalW) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hle : rawAlpha g t₁ ≤ rawAlpha g t₂ := rawAlpha_monotone g (le_of_lt hlt)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hinv : t₁ = t₂ := by
    calc t₁ = rawAlpha 1 t₁ := (rawAlpha_one t₁ ht₁.1 ht₁.2).symm
      _ = rawAlpha (g⁻¹ * g) t₁ := by rw [inv_mul_cancel]
      _ = rawAlpha g⁻¹ (rawAlpha g t₁) := rawAlpha_mul g⁻¹ g t₁ ht₁.1 ht₁.2
      _ = rawAlpha g⁻¹ (rawAlpha g t₂) := by rw [heq]
      _ = rawAlpha (g⁻¹ * g) t₂ := (rawAlpha_mul g⁻¹ g t₂ ht₂.1 ht₂.2).symm
      _ = rawAlpha 1 t₂ := by rw [inv_mul_cancel]
      _ = t₂ := rawAlpha_one t₂ ht₂.1 ht₂.2
  linarith

private lemma rawAlpha_faithful (g : K0) (h : ∀ t ∈ Set.Icc 0 totalW, rawAlpha g t = t) : g = 1 := by
  have ha1 : aEnd 1 ∈ Set.Icc 0 totalW :=
    ⟨aEnd_nonneg 1, le_trans (by unfold bEnd; linarith [wK_pos 1]) (bEnd_le_totalW 1)⟩
  have hval := h (aEnd 1) ha1
  rw [rawAlpha_on_Icc g 1 le_rfl (by unfold bEnd; linarith [wK_pos 1]), mul_one,
    sub_self, zero_div, mul_zero, add_zero] at hval
  rcases k0Lt_trichotomy g 1 with rfl | hlt | hgt
  · rfl
  · exfalso
    have := bEnd_le_aEnd_of_lt hlt
    unfold bEnd at this
    linarith [wK_pos g]
  · exfalso
    have := bEnd_le_aEnd_of_lt hgt
    unfold bEnd at this
    linarith [wK_pos 1]

/-- Rescaled action of `K0` on `[0, 1/2]`. -/
private def alpha (g : K0) (t : ℝ) : ℝ :=
  rawAlpha g (2 * totalW * t) / (2 * totalW)

private lemma two_totalW_pos : 0 < 2 * totalW := by linarith [totalW_pos]

private lemma continuous_alpha (g : K0) : Continuous (alpha g) :=
  ((continuous_rawAlpha g).comp (continuous_const.mul continuous_id)).div_const _

private lemma alpha_zero (g : K0) : alpha g 0 = 0 := by
  simp [alpha, rawAlpha_zero]

private lemma alpha_half (g : K0) : alpha g (1 / 2) = 1 / 2 := by
  have h1 : 2 * totalW * (1 / 2 : ℝ) = totalW := by ring
  unfold alpha
  rw [h1, rawAlpha_totalW]
  have hne : totalW ≠ 0 := ne_of_gt totalW_pos
  field_simp

private lemma alpha_mem_Icc (g : K0) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    0 ≤ alpha g t ∧ alpha g t ≤ 1 / 2 := by
  have harg0 : 0 ≤ 2 * totalW * t := by nlinarith [totalW_pos]
  have hargW : 2 * totalW * t ≤ totalW := by nlinarith [totalW_pos]
  rcases rawAlpha_mem_Icc g harg0 hargW with ⟨hr0, hrW⟩
  unfold alpha
  constructor
  · exact div_nonneg hr0 (le_of_lt two_totalW_pos)
  · rw [div_le_iff₀ two_totalW_pos]; linarith

private lemma alpha_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : alpha 1 t = t := by
  unfold alpha
  rw [rawAlpha_one (2 * totalW * t) (by nlinarith [totalW_pos]) (by nlinarith [totalW_pos])]
  have hne : totalW ≠ 0 := ne_of_gt totalW_pos
  field_simp

private lemma alpha_mul (g₁ g₂ : K0) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    alpha (g₁ * g₂) t = alpha g₁ (alpha g₂ t) := by
  unfold alpha
  have hne : (2 * totalW) ≠ 0 := ne_of_gt two_totalW_pos
  rw [mul_div_cancel₀ _ hne]
  rw [rawAlpha_mul g₁ g₂ (2 * totalW * t) (by nlinarith [totalW_pos]) (by nlinarith [totalW_pos])]

private lemma alpha_strictMonoOn (g : K0) :
    StrictMonoOn (alpha g) (Set.Icc 0 (1 / 2)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  unfold alpha
  apply div_lt_div_of_pos_right _ two_totalW_pos
  exact rawAlpha_strictMonoOn g
    ⟨by nlinarith [totalW_pos, ht₁.1], by nlinarith [totalW_pos, ht₁.2]⟩
    ⟨by nlinarith [totalW_pos, ht₂.1], by nlinarith [totalW_pos, ht₂.2]⟩
    (by nlinarith [totalW_pos])

private lemma alpha_faithful (g : K0) (h : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), alpha g t = t) : g = 1 := by
  apply rawAlpha_faithful g
  intro s hs
  have ht : s / (2 * totalW) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    constructor
    · exact div_nonneg hs.1 (le_of_lt two_totalW_pos)
    · rw [div_le_iff₀ two_totalW_pos]; linarith [hs.2]
  have h1 := h (s / (2 * totalW)) ht
  unfold alpha at h1
  have hne : (2 * totalW) ≠ 0 := ne_of_gt two_totalW_pos
  rw [mul_div_cancel₀ _ hne] at h1
  exact (div_left_inj' hne).mp h1

/-!
## Section 3: Embedding `G0` into `HomeoPlusS1` with Euler 2-cocycle `(g₁, g₂) ↦ Φ(g₁) · Φ(g₂) mod 2`
-/

private def sSq : K0 := ⟨genA * genA, by
  change phi (genA * genA) = 0
  rw [phi_mul, phi_genA]
  decide⟩

private def conjS (k : K0) : K0 := ⟨genA⁻¹ * k.1 * genA, by
  change phi (genA⁻¹ * k.1 * genA) = 0
  rw [phi_mul, phi_mul, phi_inv, phi_genA, k.2]
  decide⟩

private lemma conjS_mul (k₁ k₂ : K0) : conjS (k₁ * k₂) = conjS k₁ * conjS k₂ := by
  apply Subtype.ext; change genA⁻¹ * (k₁.1 * k₂.1) * genA = (genA⁻¹ * k₁.1 * genA) * (genA⁻¹ * k₂.1 * genA)
  group

private lemma conjS_sSq : conjS sSq = sSq := by
  apply Subtype.ext; change genA⁻¹ * (genA * genA) * genA = genA * genA
  group

private lemma conjS_conjS (k : K0) : conjS (conjS k) = sSq⁻¹ * k * sSq := by
  apply Subtype.ext
  change genA⁻¹ * (genA⁻¹ * k.1 * genA) * genA = (genA * genA)⁻¹ * k.1 * (genA * genA)
  group

private def tildeRhoK (k : K0) (x : ℝ) : ℝ :=
  let n : ℤ := ⌊x⌋
  let u : ℝ := x - (n : ℝ)
  if u < 1 / 2 then (n : ℝ) + alpha k u else (n : ℝ) + 1 / 2 + alpha (conjS k) (u - 1 / 2)

private def tildeRhoS (x : ℝ) : ℝ :=
  let n : ℤ := ⌊x⌋
  let u : ℝ := x - (n : ℝ)
  if u < 1 / 2 then (n : ℝ) + 1 / 2 + u else (n : ℝ) + 1 + alpha sSq (u - 1 / 2)

private lemma mem_K0_of_phi_ne_zero {g : G0} (h : phi g ≠ 0) : genA⁻¹ * g ∈ K0 := by
  change phi (genA⁻¹ * g) = 0
  rw [phi_mul, phi_inv, phi_genA]
  have h1 : phi g = 1 := by
    generalize hz : phi g = z at h ⊢
    fin_cases z
    · exact absurd rfl h
    · rfl
  rw [h1]; decide

private def tildeRho (g : G0) (x : ℝ) : ℝ :=
  if h : phi g = 0 then tildeRhoK ⟨g, h⟩ x
  else tildeRhoS (tildeRhoK ⟨genA⁻¹ * g, mem_K0_of_phi_ne_zero h⟩ x)

private lemma tildeRhoK_add_one (k : K0) (x : ℝ) : tildeRhoK k (x + 1) = tildeRhoK k x + 1 := by
  unfold tildeRhoK
  have hfl : ⌊x + 1⌋ = ⌊x⌋ + 1 := Int.floor_add_one x
  simp only [hfl, Int.cast_add, Int.cast_one]
  have hu : x + 1 - ((⌊x⌋ : ℝ) + 1) = x - (⌊x⌋ : ℝ) := by ring
  rw [hu]
  split_ifs <;> ring

private lemma tildeRhoS_add_one (x : ℝ) : tildeRhoS (x + 1) = tildeRhoS x + 1 := by
  unfold tildeRhoS
  have hfl : ⌊x + 1⌋ = ⌊x⌋ + 1 := Int.floor_add_one x
  simp only [hfl, Int.cast_add, Int.cast_one]
  have hu : x + 1 - ((⌊x⌋ : ℝ) + 1) = x - (⌊x⌋ : ℝ) := by ring
  rw [hu]
  split_ifs <;> ring

private lemma tildeRho_add_one (g : G0) (x : ℝ) : tildeRho g (x + 1) = tildeRho g x + 1 := by
  unfold tildeRho
  split_ifs with h
  · exact tildeRhoK_add_one _ x
  · rw [tildeRhoK_add_one, tildeRhoS_add_one]

private lemma periodic_add_int {F : ℝ → ℝ} (hper : ∀ x, F (x + 1) = F x + 1) (m : ℤ) (x : ℝ) :
    F (x + m) = F x + m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : x + ((n : ℤ) + 1 : ℤ) = (x + (n : ℤ)) + 1 := by push_cast; ring
    rw [h1, hper, ih]; push_cast; ring
  | pred n ih =>
    have h1 : F (x + (-(n : ℤ) - 1 : ℤ)) + 1 = F ((x + (-(n : ℤ) - 1 : ℤ)) + 1) := (hper _).symm
    have h2 : (x + (-(n : ℤ) - 1 : ℤ)) + 1 = x + (-(n : ℤ) : ℤ) := by push_cast; ring
    rw [h2, ih] at h1
    push_cast at h1 ⊢; linarith

private lemma continuous_of_periodic_Icc {F : ℝ → ℝ}
    (hper : ∀ x, F (x + 1) = F x + 1) (hcont : ContinuousOn F (Set.Icc 0 1)) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  let n : ℤ := ⌊x⌋
  have hshift : ∀ m : ℤ, ContinuousOn F (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro m
    have heq : Set.EqOn F (fun t => F (t - m) + m) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
      intro t _
      have := periodic_add_int hper m (t - m)
      simpa using this
    refine (ContinuousOn.add (hcont.comp (continuous_id.sub continuous_const).continuousOn ?_)
      continuousOn_const).congr heq
    intro t ht
    change 0 ≤ t - (m : ℝ) ∧ t - (m : ℝ) ≤ 1
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc2 : ContinuousOn F (Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1)) := by
    have hunion : Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1) =
        Set.Icc (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1) ∪ Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
      ext t; simp only [Set.mem_Icc, Set.mem_union, Int.cast_sub, Int.cast_one]
      constructor
      · intro ht; rcases le_total t n with h | h
        · left; exact ⟨ht.1, by linarith⟩
        · right; exact ⟨h, ht.2⟩
      · rintro (ht | ht) <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hunion]
    exact (hshift (n - 1)).union_of_isClosed (hshift n) isClosed_Icc isClosed_Icc
  have hmem : x ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1) :=
    ⟨by linarith [Int.floor_le x], Int.lt_floor_add_one x⟩
  exact hIcc2.continuousAt (Icc_mem_nhds hmem.1 hmem.2)

private lemma tildeRhoK_on_Icc_left (k : K0) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    tildeRhoK k x = alpha k x := by
  unfold tildeRhoK
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by norm_num; linarith⟩
  simp only [hfl, Int.cast_zero, sub_zero, zero_add]
  by_cases hlt : x < 1 / 2
  · rw [if_pos hlt]
  · have hx : x = 1 / 2 := le_antisymm h1 (le_of_not_gt hlt)
    subst hx
    rw [if_neg hlt, sub_self, alpha_zero, add_zero, alpha_half]

private lemma tildeRhoK_on_Icc_right (k : K0) {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) :
    tildeRhoK k x = 1 / 2 + alpha (conjS k) (x - 1 / 2) := by
  by_cases hx1 : x = 1
  · subst hx1
    have := tildeRhoK_add_one k 0
    rw [zero_add, tildeRhoK_on_Icc_left k le_rfl (by norm_num), alpha_zero, zero_add] at this
    rw [this]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, alpha_half]; norm_num
  · have hlt1 : x < 1 := lt_of_le_of_ne h1 hx1
    unfold tildeRhoK
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    simp only [hfl, Int.cast_zero, sub_zero, zero_add]
    rw [if_neg (not_lt_of_ge h0)]

private lemma tildeRhoS_on_Icc_left {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    tildeRhoS x = 1 / 2 + x := by
  unfold tildeRhoS
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by norm_num; linarith⟩
  simp only [hfl, Int.cast_zero, sub_zero, zero_add]
  by_cases hlt : x < 1 / 2
  · rw [if_pos hlt]
  · have hx : x = 1 / 2 := le_antisymm h1 (le_of_not_gt hlt)
    subst hx
    rw [if_neg hlt, sub_self, alpha_zero, add_zero]; norm_num

private lemma tildeRhoS_on_Icc_right {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) :
    tildeRhoS x = 1 + alpha sSq (x - 1 / 2) := by
  by_cases hx1 : x = 1
  · subst hx1
    have := tildeRhoS_add_one 0
    rw [zero_add, tildeRhoS_on_Icc_left le_rfl (by norm_num), add_zero] at this
    rw [this]
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub, alpha_half]; norm_num
  · have hlt1 : x < 1 := lt_of_le_of_ne h1 hx1
    unfold tildeRhoS
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    simp only [hfl, Int.cast_zero, sub_zero, zero_add]
    rw [if_neg (not_lt_of_ge h0)]

private lemma continuous_tildeRhoK (k : K0) : Continuous (tildeRhoK k) := by
  apply continuous_of_periodic_Icc (tildeRhoK_add_one k)
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
    ext t; simp only [Set.mem_Icc, Set.mem_union]; constructor
    · intro ht; rcases le_total t (1 / 2) with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h, ht.2⟩
    · rintro (ht | ht) <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact (continuous_alpha k).continuousOn.congr fun t ht => tildeRhoK_on_Icc_left k ht.1 ht.2
  · exact (continuous_const.add ((continuous_alpha (conjS k)).comp
      (continuous_id.sub continuous_const))).continuousOn.congr fun t ht =>
      tildeRhoK_on_Icc_right k ht.1 ht.2

private lemma continuous_tildeRhoS : Continuous tildeRhoS := by
  apply continuous_of_periodic_Icc tildeRhoS_add_one
  have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
    ext t; simp only [Set.mem_Icc, Set.mem_union]; constructor
    · intro ht; rcases le_total t (1 / 2) with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h, ht.2⟩
    · rintro (ht | ht) <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact (continuous_const.add continuous_id).continuousOn.congr fun t ht =>
      tildeRhoS_on_Icc_left ht.1 ht.2
  · exact (continuous_const.add ((continuous_alpha sSq).comp
      (continuous_id.sub continuous_const))).continuousOn.congr fun t ht =>
      tildeRhoS_on_Icc_right ht.1 ht.2

private lemma continuous_tildeRho (g : G0) : Continuous (tildeRho g) := by
  unfold tildeRho
  split_ifs with h
  · exact continuous_tildeRhoK _
  · exact continuous_tildeRhoS.comp (continuous_tildeRhoK _)

private lemma strictMono_of_periodic_Icc {F : ℝ → ℝ}
    (hper : ∀ x, F (x + 1) = F x + 1) (hmono : StrictMonoOn F (Set.Icc 0 1)) :
    StrictMono F := by
  have hshift : ∀ m : ℤ, StrictMonoOn F (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro m a ha b hb hab
    have h1 := periodic_add_int hper m (a - m)
    have h2 := periodic_add_int hper m (b - m)
    simp only [sub_add_cancel] at h1 h2
    rw [h1, h2]
    have hlt := hmono (a := a - m) (b := b - m) ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
    linarith
  have hstep : ∀ (a : ℝ) (n : ℕ), F a ≤ F (a + n) := by
    intro a n
    have := periodic_add_int hper n a
    push_cast at this ⊢; linarith
  intro a b hab
  let na : ℤ := ⌊a⌋
  let nb : ℤ := ⌊b⌋
  have hna_le : na ≤ nb := Int.floor_mono (le_of_lt hab)
  rcases eq_or_lt_of_le hna_le with heq | hlt
  · exact hshift na ⟨Int.floor_le a, le_of_lt (Int.lt_floor_add_one a)⟩
      ⟨by rw [heq]; exact Int.floor_le b, by rw [heq]; exact le_of_lt (Int.lt_floor_add_one b)⟩ hab
  · have h1 : F a < F ((na : ℝ) + 1) :=
      hshift na ⟨Int.floor_le a, le_of_lt (Int.lt_floor_add_one a)⟩
        ⟨by linarith, le_rfl⟩ (Int.lt_floor_add_one a)
    have h2 : F ((na : ℝ) + 1) ≤ F (nb : ℝ) := by
      have hdiff : 0 ≤ nb - (na + 1) := by omega
      have := periodic_add_int hper (nb - (na + 1)) ((na : ℝ) + 1)
      have heq1 : ((na : ℝ) + 1) + ((nb - (na + 1) : ℤ) : ℝ) = (nb : ℝ) := by push_cast; ring
      rw [heq1] at this
      have hnonneg : (0 : ℝ) ≤ ((nb - (na + 1) : ℤ) : ℝ) := by exact_mod_cast hdiff
      linarith
    have h3 : F (nb : ℝ) ≤ F b := by
      rcases eq_or_lt_of_le (Int.floor_le b) with hbe | hblt
      · rw [hbe]
      · exact le_of_lt (hshift nb ⟨le_rfl, by linarith⟩
          ⟨Int.floor_le b, le_of_lt (Int.lt_floor_add_one b)⟩ hblt)
    linarith

private lemma strictMono_tildeRhoK (k : K0) : StrictMono (tildeRhoK k) := by
  apply strictMono_of_periodic_Icc (tildeRhoK_add_one k)
  intro x hx y hy hxy
  rcases le_total x (1 / 2) with hx1 | hx2 <;> rcases le_total y (1 / 2) with hy1 | hy2
  · rw [tildeRhoK_on_Icc_left k hx.1 hx1, tildeRhoK_on_Icc_left k hy.1 hy1]
    exact alpha_strictMonoOn k ⟨hx.1, hx1⟩ ⟨hy.1, hy1⟩ hxy
  · rw [tildeRhoK_on_Icc_left k hx.1 hx1, tildeRhoK_on_Icc_right k hy2 hy.2]
    rcases eq_or_lt_of_le hx1 with rfl | hxlt
    · rw [alpha_half]
      have hylt : (1 / 2 : ℝ) < y := by linarith
      have := alpha_strictMonoOn (conjS k) ⟨le_rfl, by norm_num⟩
        ⟨by linarith, by linarith [hy.2]⟩ (show (0 : ℝ) < y - 1 / 2 by linarith)
      rw [alpha_zero] at this; linarith
    · have h1 := alpha_strictMonoOn k ⟨hx.1, hx1⟩ ⟨by norm_num, le_rfl⟩ hxlt
      rw [alpha_half] at h1
      have h2 := (alpha_mem_Icc (conjS k) (t := y - 1 / 2) (by linarith) (by linarith [hy.2])).1
      linarith
  · linarith
  · rw [tildeRhoK_on_Icc_right k hx2 hx.2, tildeRhoK_on_Icc_right k hy2 hy.2]
    have := alpha_strictMonoOn (conjS k) (a := x - 1 / 2) (b := y - 1 / 2)
      ⟨by linarith, by linarith [hx.2]⟩ ⟨by linarith, by linarith [hy.2]⟩ (by linarith)
    linarith

private lemma strictMono_tildeRhoS : StrictMono tildeRhoS := by
  apply strictMono_of_periodic_Icc tildeRhoS_add_one
  intro x hx y hy hxy
  rcases le_total x (1 / 2) with hx1 | hx2 <;> rcases le_total y (1 / 2) with hy1 | hy2
  · rw [tildeRhoS_on_Icc_left hx.1 hx1, tildeRhoS_on_Icc_left hy.1 hy1]; linarith
  · rw [tildeRhoS_on_Icc_left hx.1 hx1, tildeRhoS_on_Icc_right hy2 hy.2]
    rcases eq_or_lt_of_le hx1 with rfl | hxlt
    · have := alpha_strictMonoOn sSq ⟨le_rfl, by norm_num⟩
        ⟨by linarith, by linarith [hy.2]⟩ (show (0 : ℝ) < y - 1 / 2 by linarith)
      rw [alpha_zero] at this; linarith
    · have h2 := (alpha_mem_Icc sSq (t := y - 1 / 2) (by linarith) (by linarith [hy.2])).1
      linarith
  · linarith
  · rw [tildeRhoS_on_Icc_right hx2 hx.2, tildeRhoS_on_Icc_right hy2 hy.2]
    have := alpha_strictMonoOn sSq (a := x - 1 / 2) (b := y - 1 / 2)
      ⟨by linarith, by linarith [hx.2]⟩ ⟨by linarith, by linarith [hy.2]⟩ (by linarith)
    linarith

private lemma strictMono_tildeRho (g : G0) : StrictMono (tildeRho g) := by
  unfold tildeRho
  split_ifs with h
  · exact strictMono_tildeRhoK _
  · exact strictMono_tildeRhoS.comp (strictMono_tildeRhoK _)

private lemma tildeRhoK_comp_tildeRhoK (k₁ k₂ : K0) (x : ℝ) :
    tildeRhoK k₁ (tildeRhoK k₂ x) = tildeRhoK (k₁ * k₂) x := by
  let n : ℤ := ⌊x⌋
  let u : ℝ := x - n
  have hu0 : 0 ≤ u := by linarith [Int.floor_le x]
  have hu1 : u ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have hx : x = u + n := by ring
  rw [hx, periodic_add_int (tildeRhoK_add_one k₂), periodic_add_int (tildeRhoK_add_one k₁),
    periodic_add_int (tildeRhoK_add_one (k₁ * k₂))]
  congr 1
  rcases le_total u (1 / 2) with huL | huR
  · rw [tildeRhoK_on_Icc_left k₂ hu0 huL, tildeRhoK_on_Icc_left (k₁ * k₂) hu0 huL]
    have hm := alpha_mem_Icc k₂ hu0 huL
    rw [tildeRhoK_on_Icc_left k₁ hm.1 hm.2, alpha_mul k₁ k₂ hu0 huL]
  · rw [tildeRhoK_on_Icc_right k₂ huR hu1, tildeRhoK_on_Icc_right (k₁ * k₂) huR hu1]
    have hm := alpha_mem_Icc (conjS k₂) (t := u - 1 / 2) (by linarith) (by linarith)
    rw [tildeRhoK_on_Icc_right k₁ (by linarith [hm.1]) (by linarith [hm.2])]
    simp only [add_sub_cancel_left]
    rw [conjS_mul, alpha_mul (conjS k₁) (conjS k₂) (by linarith) (by linarith)]

private lemma tildeRhoS_comp_tildeRhoS (x : ℝ) :
    tildeRhoS (tildeRhoS x) = tildeRhoK sSq x + 1 := by
  let n : ℤ := ⌊x⌋
  let u : ℝ := x - n
  have hu0 : 0 ≤ u := by linarith [Int.floor_le x]
  have hu1 : u ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have hx : x = u + n := by ring
  rw [hx, periodic_add_int tildeRhoS_add_one, periodic_add_int tildeRhoS_add_one,
    periodic_add_int (tildeRhoK_add_one sSq)]
  suffices h : tildeRhoS (tildeRhoS u) = tildeRhoK sSq u + 1 by linarith
  rcases le_total u (1 / 2) with huL | huR
  · rw [tildeRhoS_on_Icc_left hu0 huL, tildeRhoK_on_Icc_left sSq hu0 huL]
    rw [tildeRhoS_on_Icc_right (by linarith) (by linarith)]
    simp only [add_sub_cancel_left]; ring
  · rw [tildeRhoS_on_Icc_right huR hu1, tildeRhoK_on_Icc_right sSq huR hu1]
    have hm := alpha_mem_Icc sSq (t := u - 1 / 2) (by linarith) (by linarith)
    have h1 : 1 + alpha sSq (u - 1 / 2) = alpha sSq (u - 1 / 2) + 1 := by ring
    rw [h1, tildeRhoS_add_one, tildeRhoS_on_Icc_left hm.1 hm.2, conjS_sSq]

private lemma tildeRhoK_comp_tildeRhoS (k : K0) (x : ℝ) :
    tildeRhoK k (tildeRhoS x) = tildeRhoS (tildeRhoK (conjS k) x) := by
  let n : ℤ := ⌊x⌋
  let u : ℝ := x - n
  have hu0 : 0 ≤ u := by linarith [Int.floor_le x]
  have hu1 : u ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have hx : x = u + n := by ring
  rw [hx, periodic_add_int tildeRhoS_add_one, periodic_add_int (tildeRhoK_add_one k),
    periodic_add_int (tildeRhoK_add_one (conjS k)), periodic_add_int tildeRhoS_add_one]
  congr 1
  rcases le_total u (1 / 2) with huL | huR
  · rw [tildeRhoS_on_Icc_left hu0 huL, tildeRhoK_on_Icc_left (conjS k) hu0 huL]
    have hm := alpha_mem_Icc (conjS k) hu0 huL
    rw [tildeRhoK_on_Icc_right k (by linarith) (by linarith), tildeRhoS_on_Icc_left hm.1 hm.2]
    simp only [add_sub_cancel_left]
  · rw [tildeRhoS_on_Icc_right huR hu1, tildeRhoK_on_Icc_right (conjS k) huR hu1]
    have hm1 := alpha_mem_Icc sSq (t := u - 1 / 2) (by linarith) (by linarith)
    have hm2 := alpha_mem_Icc (conjS (conjS k)) (t := u - 1 / 2) (by linarith) (by linarith)
    have h1 : 1 + alpha sSq (u - 1 / 2) = alpha sSq (u - 1 / 2) + 1 := by ring
    rw [h1, tildeRhoK_add_one, tildeRhoK_on_Icc_left k hm1.1 hm1.2,
      tildeRhoS_on_Icc_right (by linarith [hm2.1]) (by linarith [hm2.2])]
    simp only [add_sub_cancel_left]
    rw [← alpha_mul k sSq (by linarith) (by linarith),
      ← alpha_mul sSq (conjS (conjS k)) (by linarith) (by linarith), conjS_conjS]
    have heq : sSq * (sSq⁻¹ * k * sSq) = k * sSq := by group
    rw [heq]; ring

private lemma tildeRho_comp (g₁ g₂ : G0) (x : ℝ) :
    tildeRho g₁ (tildeRho g₂ x) =
      tildeRho (g₁ * g₂) x + if phi g₁ = 1 ∧ phi g₂ = 1 then (1 : ℝ) else 0 := by
  have hphi_cases : ∀ g : G0, phi g = 0 ∨ phi g = 1 := fun g => by
    generalize phi g = z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hphi_cases g₁ with h1 | h1 <;> rcases hphi_cases g₂ with h2 | h2
  · have h12 : phi (g₁ * g₂) = 0 := by rw [phi_mul, h1, h2, add_zero]
    have hne : ¬ (phi g₁ = 1 ∧ phi g₂ = 1) := by simp [h1]
    rw [if_neg hne, add_zero]
    simp only [tildeRho, h1, h2, h12, ↓reduceDIte]
    exact tildeRhoK_comp_tildeRhoK ⟨g₁, h1⟩ ⟨g₂, h2⟩ x
  · have h2ne : phi g₂ ≠ 0 := by rw [h2]; decide
    have h12 : phi (g₁ * g₂) = 1 := by rw [phi_mul, h1, h2, zero_add]
    have h12ne : phi (g₁ * g₂) ≠ 0 := by rw [h12]; decide
    have hne : ¬ (phi g₁ = 1 ∧ phi g₂ = 1) := by simp [h1]
    rw [if_neg hne, add_zero]
    simp only [tildeRho, h1, h2ne, h12ne, ↓reduceDIte]
    rw [tildeRhoK_comp_tildeRhoS, tildeRhoK_comp_tildeRhoK]
    congr 2
    apply Subtype.ext
    change (genA⁻¹ * g₁ * genA) * (genA⁻¹ * g₂) = genA⁻¹ * (g₁ * g₂)
    group
  · have h1ne : phi g₁ ≠ 0 := by rw [h1]; decide
    have h12 : phi (g₁ * g₂) = 1 := by rw [phi_mul, h1, h2, add_zero]
    have h12ne : phi (g₁ * g₂) ≠ 0 := by rw [h12]; decide
    have hne : ¬ (phi g₁ = 1 ∧ phi g₂ = 1) := by simp [h2]
    rw [if_neg hne, add_zero]
    simp only [tildeRho, h1ne, h2, h12ne, ↓reduceDIte]
    rw [tildeRhoK_comp_tildeRhoK]
    congr 2
    apply Subtype.ext
    change (genA⁻¹ * g₁) * g₂ = genA⁻¹ * (g₁ * g₂)
    group
  · have h1ne : phi g₁ ≠ 0 := by rw [h1]; decide
    have h2ne : phi g₂ ≠ 0 := by rw [h2]; decide
    have h12 : phi (g₁ * g₂) = 0 := by rw [phi_mul, h1, h2]; decide
    rw [if_pos ⟨h1, h2⟩]
    simp only [tildeRho, h1ne, h2ne, h12, ↓reduceDIte]
    rw [tildeRhoK_comp_tildeRhoS, tildeRhoS_comp_tildeRhoS, tildeRhoK_comp_tildeRhoK,
      tildeRhoK_comp_tildeRhoK]
    refine congrArg (· + 1) (congrArg (fun k => tildeRhoK k x) ?_)
    apply Subtype.ext
    change (genA * genA) * (genA⁻¹ * (genA⁻¹ * g₁) * genA) * (genA⁻¹ * g₂) = g₁ * g₂
    group

private lemma tildeRho_one (x : ℝ) : tildeRho 1 x = x := by
  have h1 : tildeRho 1 x = tildeRhoK 1 x := dif_pos phi_one
  rw [h1]
  let n : ℤ := ⌊x⌋
  let u : ℝ := x - n
  have hu0 : 0 ≤ u := by linarith [Int.floor_le x]
  have hu1 : u ≤ 1 := by linarith [Int.lt_floor_add_one x]
  have hx : x = u + n := by ring
  rw [hx, periodic_add_int (tildeRhoK_add_one 1)]
  congr 1
  rcases le_total u (1 / 2) with huL | huR
  · rw [tildeRhoK_on_Icc_left 1 hu0 huL, alpha_one hu0 huL]
  · rw [tildeRhoK_on_Icc_right 1 huR hu1]
    have hc1 : conjS 1 = 1 := by apply Subtype.ext; change genA⁻¹ * 1 * genA = 1; group
    rw [hc1, alpha_one (by linarith) (by linarith)]; ring

private def tildeRhoHomeo (g : G0) : ℝ ≃ₜ ℝ where
  toFun := tildeRho g
  invFun x := tildeRho g⁻¹ x - if phi g = 1 then (1 : ℝ) else 0
  left_inv x := by
    have h1 := tildeRho_comp g⁻¹ g x
    rw [inv_mul_cancel, tildeRho_one, phi_inv] at h1
    by_cases hp : phi g = 1
    · simp only [hp, and_self, ↓reduceIte] at h1 ⊢; linarith
    · simp only [hp, and_self, ↓reduceIte, add_zero, sub_zero] at h1 ⊢; exact h1
  right_inv x := by
    have h1 := tildeRho_comp g g⁻¹ x
    rw [mul_inv_cancel, tildeRho_one, phi_inv] at h1
    by_cases hp : phi g = 1
    · simp only [hp, and_self, ↓reduceIte] at h1 ⊢
      have h2 := periodic_add_int (tildeRho_add_one g) (-1) (tildeRho g⁻¹ x)
      push_cast at h2
      have h3 : tildeRho g⁻¹ x - 1 = tildeRho g⁻¹ x + -1 := by ring
      rw [h3, h2]; linarith
    · simp only [hp, and_self, ↓reduceIte, add_zero, sub_zero] at h1 ⊢; exact h1
  continuous_toFun := continuous_tildeRho g
  continuous_invFun := (continuous_tildeRho g⁻¹).sub continuous_const

private lemma tildeRho_zero_val (g : G0) :
    tildeRho g 0 = if phi g = 0 then (0 : ℝ) else 1 / 2 := by
  unfold tildeRho
  split_ifs with h
  · rw [tildeRhoK_on_Icc_left _ le_rfl (by norm_num), alpha_zero]
  · rw [tildeRhoK_on_Icc_left _ le_rfl (by norm_num), alpha_zero,
      tildeRhoS_on_Icc_left le_rfl (by norm_num), add_zero]

/-- Descend a 1-periodic homeomorphism `F : ℝ ≃ₜ ℝ` to `AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)`. -/
private def descendHomeo (F : ℝ ≃ₜ ℝ) (hper : ∀ x, F (x + 1) = F x + 1) :
    AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) :=
  let toF : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
    Quotient.lift (fun x : ℝ => (F x : AddCircle (1 : ℝ))) fun a b hab => by
      have hmem : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := by
        simpa [QuotientAddGroup.leftRel_apply] using hab
      rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨m, hm⟩
      have hb : b = a + m := by
        have : (m : ℝ) = -a + b := by simpa using hm
        linarith
      rw [hb, periodic_add_int hper m a, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨m, ?_⟩
      simp
  let hper_inv : ∀ x, F.symm (x + 1) = F.symm x + 1 := fun x => by
    apply F.injective; rw [F.apply_symm_apply, hper, F.apply_symm_apply]
  let invF : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
    Quotient.lift (fun x : ℝ => (F.symm x : AddCircle (1 : ℝ))) fun a b hab => by
      have hmem : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) := by
        simpa [QuotientAddGroup.leftRel_apply] using hab
      rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨m, hm⟩
      have hb : b = a + m := by
        have : (m : ℝ) = -a + b := by simpa using hm
        linarith
      rw [hb, periodic_add_int hper_inv m a, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨m, ?_⟩
      simp
  { toFun := toF
    invFun := invF
    left_inv := fun q => Quotient.inductionOn' q fun x => by
      change (F.symm (F x) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
      rw [F.symm_apply_apply]
    right_inv := fun q => Quotient.inductionOn' q fun x => by
      change (F (F.symm x) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
      rw [F.apply_symm_apply]
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp F.continuous)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp F.symm.continuous) }

private def rhoFun (g : G0) : HomeoPlusS1 :=
  ⟨descendHomeo (tildeRhoHomeo g) (tildeRho_add_one g),
    ⟨tildeRhoHomeo g, strictMono_tildeRho g, tildeRho_add_one g, fun _ => rfl⟩⟩

private def rho : G0 →* HomeoPlusS1 where
  toFun := rhoFun
  map_one' := by
    apply Subtype.ext
    ext q
    refine Quotient.inductionOn' q fun x => ?_
    change (tildeRho 1 x : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
    rw [tildeRho_one]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    ext q
    refine Quotient.inductionOn' q fun x => ?_
    change (tildeRho (g₁ * g₂) x : AddCircle (1 : ℝ)) =
      (tildeRho g₁ (tildeRho g₂ x) : AddCircle (1 : ℝ))
    rw [tildeRho_comp]
    split_ifs
    · rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨1, by simp⟩
    · simp

private lemma rho_injective : Function.Injective rho := by
  intro g₁ g₂ h
  have h1 : rho (g₁⁻¹ * g₂) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  suffices hsuff : ∀ g : G0, rho g = 1 → g = 1 by
    have := hsuff (g₁⁻¹ * g₂) h1
    calc g₁ = g₁ * 1 := (mul_one g₁).symm
      _ = g₁ * (g₁⁻¹ * g₂) := by rw [this]
      _ = g₂ := by group
  intro g hg
  have hq : ∀ x : ℝ, (tildeRho g x : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := fun x => by
    have := congrArg (fun f : HomeoPlusS1 => f.1 (x : AddCircle (1 : ℝ))) hg
    exact this
  have hphi0 : phi g = 0 := by
    by_contra hne
    have h0 := hq 0
    rw [tildeRho_zero_val, if_neg hne, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h0
    rcases h0 with ⟨m, hm⟩
    have hm' : (m : ℝ) = -(1 / 2 : ℝ) := by simpa using hm
    have h2 : (2 * m : ℤ) = -1 := by
      have : ((2 * m : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have htr : ∀ x : ℝ, tildeRho g x = x := by
    have h0 := hq 0
    rw [tildeRho_zero_val, if_pos hphi0] at h0
    have hint : ∀ x : ℝ, ∃ m : ℤ, tildeRho g x - x = m := fun x => by
      have hx := hq x
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hx
      rcases hx with ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      have : (m : ℝ) = -tildeRho g x + x := by simpa using hm
      push_cast; linarith
    intro x
    by_contra hne
    rcases hint x with ⟨m, hm⟩
    have hmne : m ≠ 0 := by intro h0'; subst h0'; push_cast at hm; apply hne; linarith
    have hcont : Continuous (fun t : ℝ => tildeRho g t - t) :=
      (continuous_tildeRho g).sub continuous_id
    have hz0 : tildeRho g 0 - 0 = 0 := by rw [tildeRho_zero_val, if_pos hphi0, sub_zero]
    have hmid : ∃ y : ℝ, tildeRho g y - y = (min 0 m : ℤ) + (1 / 2 : ℝ) := by
      have hmem : ∀ a b : ℤ, a < b →
          ((min a b : ℤ) : ℝ) + (1 / 2 : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := fun a b hab => by
        have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hab
        rw [min_eq_left (le_of_lt hab)]
        exact ⟨by linarith, by linarith⟩
      rcases le_total 0 x with h0x | hx0
      · rcases lt_or_gt_of_ne hmne with hmlt | hmgt
        · have hmem' : ((min 0 m : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc (tildeRho g x - x) (tildeRho g 0 - 0) := by
            rw [hz0, hm, min_comm]; simpa using hmem m 0 hmlt
          rcases intermediate_value_Icc' h0x hcont.continuousOn hmem' with ⟨y, _, hy⟩
          exact ⟨y, hy⟩
        · have hmem' : ((min 0 m : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc (tildeRho g 0 - 0) (tildeRho g x - x) := by
            rw [hz0, hm]; simpa using hmem 0 m hmgt
          rcases intermediate_value_Icc h0x hcont.continuousOn hmem' with ⟨y, _, hy⟩
          exact ⟨y, hy⟩
      · rcases lt_or_gt_of_ne hmne with hmlt | hmgt
        · have hmem' : ((min 0 m : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc (tildeRho g x - x) (tildeRho g 0 - 0) := by
            rw [hz0, hm, min_comm]; simpa using hmem m 0 hmlt
          rcases intermediate_value_Icc hx0 hcont.continuousOn hmem' with ⟨y, _, hy⟩
          exact ⟨y, hy⟩
        · have hmem' : ((min 0 m : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc (tildeRho g 0 - 0) (tildeRho g x - x) := by
            rw [hz0, hm]; simpa using hmem 0 m hmgt
          rcases intermediate_value_Icc' hx0 hcont.continuousOn hmem' with ⟨y, _, hy⟩
          exact ⟨y, hy⟩
    rcases hmid with ⟨y, hy⟩
    rcases hint y with ⟨my, hmy⟩
    let k0 : ℤ := min 0 m
    have hk : (my : ℝ) = (k0 : ℝ) + 1 / 2 := by dsimp [k0]; linarith
    have h2 : (2 * my : ℤ) = 2 * k0 + 1 := by
      have : ((2 * my : ℤ) : ℝ) = ((2 * k0 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hk_id : (⟨g, hphi0⟩ : K0) = 1 := by
    apply alpha_faithful
    intro t ht
    have := htr t
    simp only [tildeRho, hphi0, ↓reduceDIte] at this
    rwa [tildeRhoK_on_Icc_left ⟨g, hphi0⟩ ht.1 ht.2] at this
  exact congrArg Subtype.val hk_id

private lemma canonicalLift_rho (g : G0) : canonicalLift (rho g) = tildeRhoHomeo g := by
  have hspec : IsOrientationPreservingLift (rho g).1 (canonicalLift (rho g)) ∧
      0 ≤ canonicalLift (rho g) 0 ∧ canonicalLift (rho g) 0 < 1 :=
    Classical.choose_spec (show ∃ F : ℝ ≃ₜ ℝ,
      IsOrientationPreservingLift (rho g).1 F ∧ 0 ≤ F 0 ∧ F 0 < 1 by
        refine ⟨tildeRhoHomeo g, ⟨strictMono_tildeRho g, tildeRho_add_one g, fun _ => rfl⟩, ?_, ?_⟩
        · change 0 ≤ tildeRho g 0; rw [tildeRho_zero_val]; split_ifs <;> norm_num
        · change tildeRho g 0 < 1; rw [tildeRho_zero_val]; split_ifs <;> norm_num)
  have htr_bounds : 0 ≤ tildeRhoHomeo g 0 ∧ tildeRhoHomeo g 0 < 1 := by
    change 0 ≤ tildeRho g 0 ∧ tildeRho g 0 < 1
    rw [tildeRho_zero_val]; split_ifs <;> norm_num
  have hint : ∀ x : ℝ, ∃ m : ℤ, canonicalLift (rho g) x - tildeRhoHomeo g x = m := fun x => by
    have hq : (canonicalLift (rho g) x : AddCircle (1 : ℝ)) =
        (tildeRhoHomeo g x : AddCircle (1 : ℝ)) := by
      rw [hspec.1.2.2]; rfl
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    rcases hq with ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have : (m : ℝ) = -(canonicalLift (rho g) x) + tildeRhoHomeo g x := by simpa using hm
    push_cast; linarith
  have h0 : canonicalLift (rho g) 0 - tildeRhoHomeo g 0 = 0 := by
    rcases hint 0 with ⟨m, hm⟩
    have hlt1 : (m : ℝ) < 1 := by linarith [hspec.2.2, htr_bounds.1]
    have hgt1 : (-1 : ℝ) < (m : ℝ) := by linarith [hspec.2.1, htr_bounds.2]
    have hm0 : m = 0 := by
      have h1 : m < 1 := by exact_mod_cast hlt1
      have h2 : -1 < m := by exact_mod_cast hgt1
      omega
    rw [hm, hm0]; norm_num
  ext x
  by_contra hne
  rcases hint x with ⟨m, hm⟩
  have hmne : m ≠ 0 := by intro h0'; subst h0'; push_cast at hm; apply hne; linarith
  have hcont : Continuous (fun t : ℝ => canonicalLift (rho g) t - tildeRhoHomeo g t) :=
    (canonicalLift (rho g)).continuous.sub (tildeRhoHomeo g).continuous
  have hmid : ∃ y : ℝ, canonicalLift (rho g) y - tildeRhoHomeo g y = (min 0 m : ℤ) + (1 / 2 : ℝ) := by
    have hmem : ∀ a b : ℤ, a < b →
        ((min a b : ℤ) : ℝ) + (1 / 2 : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := fun a b hab => by
      have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hab
      rw [min_eq_left (le_of_lt hab)]
      exact ⟨by linarith, by linarith⟩
    rcases le_total 0 x with h0x | hx0
    · rcases lt_or_gt_of_ne hmne with hmlt | hmgt
      · have hmem' : ((min 0 m : ℤ) : ℝ) + 1 / 2 ∈
            Set.Icc (canonicalLift (rho g) x - tildeRhoHomeo g x)
              (canonicalLift (rho g) 0 - tildeRhoHomeo g 0) := by
          rw [h0, hm, min_comm]; simpa using hmem m 0 hmlt
        rcases intermediate_value_Icc' h0x hcont.continuousOn hmem' with ⟨y, _, hy⟩
        exact ⟨y, hy⟩
      · have hmem' : ((min 0 m : ℤ) : ℝ) + 1 / 2 ∈
            Set.Icc (canonicalLift (rho g) 0 - tildeRhoHomeo g 0)
              (canonicalLift (rho g) x - tildeRhoHomeo g x) := by
          rw [h0, hm]; simpa using hmem 0 m hmgt
        rcases intermediate_value_Icc h0x hcont.continuousOn hmem' with ⟨y, _, hy⟩
        exact ⟨y, hy⟩
    · rcases lt_or_gt_of_ne hmne with hmlt | hmgt
      · have hmem' : ((min 0 m : ℤ) : ℝ) + 1 / 2 ∈
            Set.Icc (canonicalLift (rho g) x - tildeRhoHomeo g x)
              (canonicalLift (rho g) 0 - tildeRhoHomeo g 0) := by
          rw [h0, hm, min_comm]; simpa using hmem m 0 hmlt
        rcases intermediate_value_Icc hx0 hcont.continuousOn hmem' with ⟨y, _, hy⟩
        exact ⟨y, hy⟩
      · have hmem' : ((min 0 m : ℤ) : ℝ) + 1 / 2 ∈
            Set.Icc (canonicalLift (rho g) 0 - tildeRhoHomeo g 0)
              (canonicalLift (rho g) x - tildeRhoHomeo g x) := by
          rw [h0, hm]; simpa using hmem 0 m hmgt
        rcases intermediate_value_Icc' hx0 hcont.continuousOn hmem' with ⟨y, _, hy⟩
        exact ⟨y, hy⟩
  rcases hmid with ⟨y, hy⟩
  rcases hint y with ⟨my, hmy⟩
  let k0 : ℤ := min 0 m
  have hk : (my : ℝ) = (k0 : ℝ) + 1 / 2 := by dsimp [k0]; linarith
  have h2 : (2 * my : ℤ) = 2 * k0 + 1 := by
    have : ((2 * my : ℤ) : ℝ) = ((2 * k0 + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma eulerCocycle_rho_range (g₁ g₂ : G0) :
    ((eulerCocycle rho.range ![⟨rho g₁, ⟨g₁, rfl⟩⟩, ⟨rho g₂, ⟨g₂, rfl⟩⟩] : ℤ) : ZMod 2) =
      phi g₁ * phi g₂ := by
  have heval : eulerCocycle rho.range ![⟨rho g₁, ⟨g₁, rfl⟩⟩, ⟨rho g₂, ⟨g₂, rfl⟩⟩] =
      if phi g₁ = 1 ∧ phi g₂ = 1 then (1 : ℤ) else 0 := by
    unfold eulerCocycle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, canonicalLift_rho]
    change ⌊tildeRho g₁ (tildeRho g₂ 0)⌋ = _
    rw [tildeRho_comp, tildeRho_zero_val]
    split_ifs with h1 h2 h3
    · rw [Int.floor_eq_iff]; norm_num
    · rw [Int.floor_eq_iff]; norm_num
    · rw [Int.floor_eq_iff]; norm_num
    · rw [Int.floor_eq_iff]; norm_num
  rw [heval]
  generalize phi g₁ = z₁; generalize phi g₂ = z₂
  fin_cases z₁ <;> fin_cases z₂ <;> decide

/-!
## Section 4: Nonvanishing of `χ^k ∈ H^{2k}(G; ℤ)` via an explicit `𝔽₂`-cubical fundamental cycle
-/

private lemma even_iff_zmod2_eq_zero (z : ℤ) : Even z ↔ (z : ZMod 2) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  norm_cast

/-- The subgroup `H_n ≤ G0` of elements with `k = 0` and support contained in `{j : ℤ | j < n}`. -/
private def Hn (n : ℕ) : Subgroup G0 where
  carrier := { g : G0 | g.k = 0 ∧ ∀ j : ℤ, g.f.val j ≠ 0 → j < (n : ℤ) }
  one_mem' := ⟨rfl, fun _ hj => absurd rfl hj⟩
  mul_mem' := by
    rintro a b ⟨hak, ha⟩ ⟨hbk, hb⟩
    refine ⟨by change a.k + b.k = 0; omega, fun j hj => ?_⟩
    change (a.f * gammaShift a.k b.f).val j ≠ 0 at hj
    rw [hak, gammaShift_zero, GammaZ.mul_val] at hj
    by_cases hbj : b.f.val j = 0
    · rw [hbj, add_zero] at hj
      have haj : a.f.val j ≠ 0 := fun h => hj (by simp [h])
      exact ha j haj
    · exact hb j hbj
  inv_mem' := by
    rintro a ⟨hak, ha⟩
    refine ⟨by change -a.k = 0; omega, fun j hj => ?_⟩
    change (gammaShift (-a.k) a.f⁻¹).val j ≠ 0 at hj
    rw [hak, neg_zero, gammaShift_zero, GammaZ.inv_val] at hj
    have haj : a.f.val j ≠ 0 := fun h => hj (by simp [h])
    exact ha j haj

private def phiH (n : ℕ) (h : Hn n) : ZMod 2 := phi h.1

private lemma phiH_one (n : ℕ) : phiH n 1 = 0 := phi_one
private lemma phiH_mul (n : ℕ) (a b : Hn n) : phiH n (a * b) = phiH n a + phiH n b :=
  phi_mul a.1 b.1
private lemma phiH_inv (n : ℕ) (a : Hn n) : phiH n a⁻¹ = phiH n a := phi_inv a.1

private lemma phiH_cases (n : ℕ) (h : Hn n) : phiH n h = 0 ∨ phiH n h = 1 := by
  generalize phiH n h = z
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The `n`-th basis generator `e_n ∈ H_{n+1}`. -/
private def eH (n : ℕ) : Hn (n + 1) :=
  ⟨⟨⟨Finsupp.single (n : ℤ) 1⟩, 0⟩, ⟨rfl, fun j hj => by
    change Finsupp.single (n : ℤ) 1 j ≠ 0 at hj
    by_cases hjn : j = (n : ℤ)
    · subst hjn; omega
    · exact absurd (Finsupp.single_eq_of_ne hjn) hj⟩⟩

private lemma phiH_eH (n : ℕ) : phiH (n + 1) (eH n) = 1 := by
  change (((Finsupp.single (n : ℤ) (1 : ℤ)).sum fun _ v => v : ℤ) : ZMod 2) = 1
  simp

/-- Inclusion homomorphism `H_n →* H_{n+1}`. -/
private def ιH (n : ℕ) : Hn n →* Hn (n + 1) where
  toFun h := ⟨h.1, ⟨h.2.1, fun j hj => lt_trans (h.2.2 j hj) (by omega)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma phiH_ιH (n : ℕ) (h : Hn n) : phiH (n + 1) (ιH n h) = phiH n h := rfl

private lemma eH_inv_val (n : ℕ) :
    ((eH n)⁻¹ : Hn (n + 1)).1 = ⟨⟨Finsupp.single (n : ℤ) (-1)⟩, 0⟩ := by
  apply inv_eq_of_mul_eq_one_left
  have h := genA_single_zpow (n : ℤ) (-1)
  have h1 : (⟨⟨Finsupp.single (n : ℤ) 1⟩, 0⟩ : G0) ^ (-1 : ℤ) =
      (⟨⟨Finsupp.single (n : ℤ) 1⟩, 0⟩ : G0)⁻¹ := zpow_neg_one _
  rw [h1] at h
  rw [← h]
  exact inv_mul_cancel _

private lemma eH_mul_ιH (n : ℕ) (h : Hn n) :
    eH n * ιH n h = if phiH n h = 0 then ιH n h * eH n else ιH n h * (eH n)⁻¹ := by
  have hsb_single : ∀ (c : ℤ) (j : ℤ), j < (n : ℤ) →
      signBefore (Finsupp.single (n : ℤ) c) j = 1 := by
    intro c j hjn
    unfold signBefore
    have hemp : (Finsupp.single (n : ℤ) c).support.filter (· < j) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.notMem_empty,
        iff_false, not_and]
      intro hi hij
      by_cases hin : i = (n : ℤ)
      · omega
      · exact hi (Finsupp.single_eq_of_ne hin)
    simp [hemp]
  have hsb_h : signBefore h.1.f.val (n : ℤ) = if phiH n h = 0 then 1 else -1 := by
    unfold signBefore
    have hfilt : h.1.f.val.support.filter (· < (n : ℤ)) = h.1.f.val.support := by
      ext i
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, and_iff_left_iff_imp]
      exact h.2.2 i
    rw [hfilt]
    have hsum : h.1.f.val.support.sum h.1.f.val = h.1.f.val.sum (fun _ v => v) := rfl
    rw [hsum]
    simp only [even_iff_zmod2_eq_zero]
    rfl
  split_ifs with hp
  · apply Subtype.ext; apply G0.ext
    · apply GammaZ.ext; ext j
      change signBefore (gammaShift 0 h.1.f).val j * (Finsupp.single (n : ℤ) 1 j) +
          (gammaShift 0 h.1.f).val j =
        signBefore (gammaShift h.1.k ⟨Finsupp.single (n : ℤ) 1⟩).val j * h.1.f.val j +
          (gammaShift h.1.k ⟨Finsupp.single (n : ℤ) 1⟩).val j
      rw [h.2.1, gammaShift_zero, gammaShift_zero]
      by_cases hjn : j = (n : ℤ)
      · subst hjn
        have hhn : h.1.f.val (n : ℤ) = 0 := by
          by_contra hne; exact lt_irrefl (n : ℤ) (h.2.2 _ hne)
        rw [hhn, hsb_h, if_pos hp, Finsupp.single_eq_same]; ring
      · rw [Finsupp.single_eq_of_ne hjn]
        by_cases hhj : h.1.f.val j = 0
        · simp [hhj]
        · rw [hsb_single 1 j (h.2.2 j hhj)]; ring
    · change (0 : ℤ) + h.1.k = h.1.k + 0; omega
  · apply Subtype.ext; apply G0.ext
    · apply GammaZ.ext; ext j
      have hinv := eH_inv_val n
      change signBefore (gammaShift 0 h.1.f).val j * (Finsupp.single (n : ℤ) 1 j) +
          (gammaShift 0 h.1.f).val j =
        signBefore (gammaShift h.1.k ((eH n)⁻¹ : Hn (n + 1)).1.f).val j * h.1.f.val j +
          (gammaShift h.1.k ((eH n)⁻¹ : Hn (n + 1)).1.f).val j
      rw [h.2.1, gammaShift_zero, gammaShift_zero, hinv]
      by_cases hjn : j = (n : ℤ)
      · subst hjn
        have hhn : h.1.f.val (n : ℤ) = 0 := by
          by_contra hne; exact lt_irrefl (n : ℤ) (h.2.2 _ hne)
        rw [hhn, hsb_h, if_neg hp, Finsupp.single_eq_same, Finsupp.single_eq_same]; ring
      · rw [Finsupp.single_eq_of_ne hjn, Finsupp.single_eq_of_ne hjn]
        by_cases hhj : h.1.f.val j = 0
        · simp [hhj]
        · rw [hsb_single (-1) j (h.2.2 j hhj)]; ring
    · have hinv := eH_inv_val n
      change (0 : ℤ) + h.1.k = h.1.k + ((eH n)⁻¹ : Hn (n + 1)).1.k
      rw [hinv]; change (0 : ℤ) + h.1.k = h.1.k + 0; omega

private lemma eH_inv_mul_ιH (n : ℕ) (h : Hn n) :
    (eH n)⁻¹ * ιH n h = if phiH n h = 0 then ιH n h * (eH n)⁻¹ else ιH n h * eH n := by
  have h1 := eH_mul_ιH n h
  split_ifs with hp
  · rw [if_pos hp] at h1
    calc (eH n)⁻¹ * ιH n h = (eH n)⁻¹ * (ιH n h * eH n) * (eH n)⁻¹ := by group
      _ = (eH n)⁻¹ * (eH n * ιH n h) * (eH n)⁻¹ := by rw [← h1]
      _ = ιH n h * (eH n)⁻¹ := by group
  · rw [if_neg hp] at h1
    calc (eH n)⁻¹ * ιH n h = (eH n)⁻¹ * (ιH n h * (eH n)⁻¹) * eH n := by group
      _ = (eH n)⁻¹ * (eH n * ιH n h) * eH n := by rw [← h1]
      _ = ιH n h * eH n := by group

/-- The twisted homomorphism `ψ_n : H_n →* H_{n+1}` satisfying `ψ_n(h) · (e_n + 1) = (e_n + 1) · h`
in `𝔽₂[H_{n+1}]` and `Φ(ψ_n(h)) = 0`. -/
private def ψH (n : ℕ) : Hn n →* Hn (n + 1) where
  toFun h := if phiH n h = 0 then ιH n h else ιH n h * (eH n)⁻¹
  map_one' := by simp [phiH_one]
  map_mul' a b := by
    rcases phiH_cases n a with ha | ha <;> rcases phiH_cases n b with hb | hb
    · have hab : phiH n (a * b) = 0 := by rw [phiH_mul, ha, hb, add_zero]
      simp [ha, hb, hab]
    · have hbne : phiH n b ≠ 0 := by rw [hb]; decide
      have hab : phiH n (a * b) ≠ 0 := by rw [phiH_mul, ha, hb, zero_add]; decide
      simp only [ha, hbne, hab, ↓reduceIte, map_mul, mul_assoc]
    · have hane : phiH n a ≠ 0 := by rw [ha]; decide
      have hab : phiH n (a * b) ≠ 0 := by rw [phiH_mul, ha, hb, add_zero]; decide
      simp only [hane, hb, hab, ↓reduceIte, map_mul]
      calc ιH n a * ιH n b * (eH n)⁻¹ = ιH n a * (ιH n b * (eH n)⁻¹) := by group
        _ = ιH n a * ((eH n)⁻¹ * ιH n b) := by rw [eH_inv_mul_ιH, if_pos hb]
        _ = ιH n a * (eH n)⁻¹ * ιH n b := by group
    · have hane : phiH n a ≠ 0 := by rw [ha]; decide
      have hbne : phiH n b ≠ 0 := by rw [hb]; decide
      have hab : phiH n (a * b) = 0 := by rw [phiH_mul, ha, hb]; decide
      simp only [hane, hbne, hab, ↓reduceIte, map_mul]
      calc ιH n a * ιH n b = ιH n a * (ιH n b * eH n) * (eH n)⁻¹ := by group
        _ = ιH n a * ((eH n)⁻¹ * ιH n b) * (eH n)⁻¹ := by rw [eH_inv_mul_ιH, if_neg hbne]
        _ = (ιH n a * (eH n)⁻¹) * (ιH n b * (eH n)⁻¹) := by group

private lemma phiH_ψH (n : ℕ) (h : Hn n) : phiH (n + 1) (ψH n h) = 0 := by
  change phiH (n + 1) (if phiH n h = 0 then ιH n h else ιH n h * (eH n)⁻¹) = 0
  rcases phiH_cases n h with hp | hp
  · rw [if_pos hp, phiH_ιH, hp]
  · have hne : phiH n h ≠ 0 := by rw [hp]; decide
    rw [if_neg hne, phiH_mul, phiH_ιH, phiH_inv, phiH_eH, hp]
    decide

/-!
### Bar resolution chains over `𝔽₂[G]` with contracting homotopy
-/

private abbrev BarChain (G : Type) (k : ℕ) := (G × (Fin k → G)) →₀ ZMod 2

private def smulG {G : Type} [Group G] {k : ℕ} (g : G) (c : BarChain G k) : BarChain G k :=
  c.mapDomain fun p => (g * p.1, p.2)

private lemma smulG_single {G : Type} [Group G] {k : ℕ} (g : G) (p : G × (Fin k → G))
    (v : ZMod 2) : smulG g (Finsupp.single p v) = Finsupp.single (g * p.1, p.2) v :=
  Finsupp.mapDomain_single

private lemma smulG_zero {G : Type} [Group G] {k : ℕ} (g : G) :
    smulG g (0 : BarChain G k) = 0 := Finsupp.mapDomain_zero

private lemma smulG_add {G : Type} [Group G] {k : ℕ} (g : G) (c₁ c₂ : BarChain G k) :
    smulG g (c₁ + c₂) = smulG g c₁ + smulG g c₂ := Finsupp.mapDomain_add

private lemma smulG_smul {G : Type} [Group G] {k : ℕ} (g : G) (v : ZMod 2) (c : BarChain G k) :
    smulG g (v • c) = v • smulG g c := Finsupp.mapDomain_smul v c

private lemma smulG_one {G : Type} [Group G] {k : ℕ} (c : BarChain G k) :
    smulG (1 : G) c = c := by
  unfold smulG
  have : (fun p : G × (Fin k → G) => ((1 : G) * p.1, p.2)) = id := by
    funext p; simp
  rw [this, Finsupp.mapDomain_id]

private lemma smulG_mul {G : Type} [Group G] {k : ℕ} (g₁ g₂ : G) (c : BarChain G k) :
    smulG (g₁ * g₂) c = smulG g₁ (smulG g₂ c) := by
  unfold smulG
  rw [← Finsupp.mapDomain_comp]
  congr 1; funext p; simp [mul_assoc]

private def mapChain {G₁ G₂ : Type} [Group G₁] [Group G₂] {k : ℕ}
    (f : G₁ →* G₂) (c : BarChain G₁ k) : BarChain G₂ k :=
  c.mapDomain fun p => (f p.1, fun i => f (p.2 i))

private lemma mapChain_single {G₁ G₂ : Type} [Group G₁] [Group G₂] {k : ℕ}
    (f : G₁ →* G₂) (p : G₁ × (Fin k → G₁)) (v : ZMod 2) :
    mapChain f (Finsupp.single p v) = Finsupp.single (f p.1, fun i => f (p.2 i)) v :=
  Finsupp.mapDomain_single

private lemma mapChain_zero {G₁ G₂ : Type} [Group G₁] [Group G₂] {k : ℕ}
    (f : G₁ →* G₂) : mapChain f (0 : BarChain G₁ k) = 0 := Finsupp.mapDomain_zero

private lemma mapChain_add {G₁ G₂ : Type} [Group G₁] [Group G₂] {k : ℕ}
    (f : G₁ →* G₂) (c₁ c₂ : BarChain G₁ k) :
    mapChain f (c₁ + c₂) = mapChain f c₁ + mapChain f c₂ := Finsupp.mapDomain_add

private lemma mapChain_smul {G₁ G₂ : Type} [Group G₁] [Group G₂] {k : ℕ}
    (f : G₁ →* G₂) (v : ZMod 2) (c : BarChain G₁ k) :
    mapChain f (v • c) = v • mapChain f c := Finsupp.mapDomain_smul v c

private lemma mapChain_smulG {G₁ G₂ : Type} [Group G₁] [Group G₂] {k : ℕ}
    (f : G₁ →* G₂) (g : G₁) (c : BarChain G₁ k) :
    mapChain f (smulG g c) = smulG (f g) (mapChain f c) := by
  unfold mapChain smulG
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; funext p; simp [map_mul]

private lemma fin_contractNth_comp_hom {G₁ G₂ : Type} [Group G₁] [Group G₂] {k : ℕ}
    (f : G₁ →* G₂) (x : Fin (k + 1)) (g : Fin (k + 1) → G₁) :
    Fin.contractNth x (· * ·) (fun i => f (g i)) = fun i => f (Fin.contractNth x (· * ·) g i) := by
  funext i
  simp only [Fin.contractNth]
  split_ifs <;> simp [map_mul]

private def bdBasis {G : Type} [Group G] {k : ℕ} (p : G × (Fin (k + 1) → G)) : BarChain G k :=
  Finsupp.single (p.1 * p.2 0, fun i => p.2 i.succ) 1 +
    ∑ x : Fin (k + 1), Finsupp.single (p.1, Fin.contractNth x (· * ·) p.2) 1

private def bd {G : Type} [Group G] {k : ℕ} : BarChain G (k + 1) →ₗ[ZMod 2] BarChain G k :=
  Finsupp.linearCombination (ZMod 2) bdBasis

private lemma bd_single {G : Type} [Group G] {k : ℕ} (p : G × (Fin (k + 1) → G)) (v : ZMod 2) :
    bd (Finsupp.single p v) = v • bdBasis p := by
  unfold bd
  rw [Finsupp.linearCombination_single]

private lemma bd_smulG {G : Type} [Group G] {k : ℕ} (g : G) (c : BarChain G (k + 1)) :
    bd (smulG g c) = smulG g (bd c) := by
  induction c using Finsupp.induction with
  | zero => simp [smulG_zero]
  | single_add p v c' _ _ ih =>
    rw [smulG_add, map_add, map_add, smulG_add, ih, smulG_single, bd_single, bd_single, smulG_smul]
    congr 1
    simp only [bdBasis, smulG_add, smulG_single, mul_assoc]
    congr 1
    rw [show smulG g (∑ x : Fin (k + 1), Finsupp.single (p.1, Fin.contractNth x (· * ·) p.2) 1) =
        ∑ x : Fin (k + 1), smulG g (Finsupp.single (p.1, Fin.contractNth x (· * ·) p.2) 1) from by
      unfold smulG; rw [Finsupp.mapDomain_finsetSum]]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [smulG_single]

private lemma bd_mapChain {G₁ G₂ : Type} [Group G₁] [Group G₂] {k : ℕ}
    (f : G₁ →* G₂) (c : BarChain G₁ (k + 1)) :
    bd (mapChain f c) = mapChain f (bd c) := by
  induction c using Finsupp.induction with
  | zero => simp [mapChain_zero]
  | single_add p v c' _ _ ih =>
    rw [mapChain_add, map_add, map_add, mapChain_add, ih, mapChain_single, bd_single, bd_single,
      mapChain_smul]
    congr 1
    simp only [bdBasis, mapChain_add, mapChain_single, map_mul]
    congr 1
    rw [show mapChain f (∑ x : Fin (k + 1), Finsupp.single (p.1, Fin.contractNth x (· * ·) p.2) 1) =
        ∑ x : Fin (k + 1), mapChain f (Finsupp.single (p.1, Fin.contractNth x (· * ·) p.2) 1) from by
      unfold mapChain; rw [Finsupp.mapDomain_finsetSum]]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by
      rw [mapChain_single, fin_contractNth_comp_hom]

private def homotopyBasis {G : Type} [Group G] {k : ℕ} (p : G × (Fin k → G)) :
    BarChain G (k + 1) :=
  Finsupp.single (1, Fin.cons p.1 p.2) 1

private def homotopy {G : Type} [Group G] {k : ℕ} : BarChain G k →ₗ[ZMod 2] BarChain G (k + 1) :=
  Finsupp.linearCombination (ZMod 2) homotopyBasis

private lemma homotopy_single {G : Type} [Group G] {k : ℕ} (p : G × (Fin k → G)) (v : ZMod 2) :
    homotopy (Finsupp.single p v) = Finsupp.single (1, Fin.cons p.1 p.2) v := by
  unfold homotopy homotopyBasis
  rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma finsupp_add_self_eq_zero {α : Type*} (x : α →₀ ZMod 2) : x + x = 0 := by
  ext a
  simp only [Finsupp.add_apply, Finsupp.zero_apply]
  exact CharTwo.add_self_eq_zero (x a)

private lemma homotopy_anchored {G : Type} [Group G] {k : ℕ} (c : BarChain G k) :
    ∀ p ∈ (homotopy c).support, p.1 = 1 := by
  classical
  induction c using Finsupp.induction with
  | zero => simp
  | single_add q v c' _ _ ih =>
    intro p hp
    rw [map_add, homotopy_single] at hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
    · have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
      rw [heq]
    · exact ih p h2

private lemma bd_homotopy_zero {G : Type} [Group G] (g₀ : G) :
    bd (homotopy (Finsupp.single (g₀, ![]) 1)) =
      Finsupp.single (g₀, ![]) 1 + Finsupp.single (1, ![]) 1 := by
  rw [homotopy_single, bd_single, one_smul]
  unfold bdBasis
  rw [Fin.sum_univ_one, one_mul]
  refine congrArg₂ (· + ·)
    (congrArg (fun p => Finsupp.single p (1 : ZMod 2)) (Prod.ext rfl (funext fun i => Fin.elim0 i)))
    (congrArg (fun p => Finsupp.single p (1 : ZMod 2)) (Prod.ext rfl (funext fun i => Fin.elim0 i)))

private lemma contractNth_zero_cons {G : Type} [Group G] {k : ℕ} (g₀ : G) (g : Fin (k + 1) → G) :
    Fin.contractNth (0 : Fin (k + 2)) (· * ·) (Fin.cons g₀ g) =
      Fin.cons (g₀ * g 0) (fun i => g i.succ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Fin.contractNth]
  · simp [Fin.contractNth]

private lemma contractNth_succ_cons {G : Type} [Group G] {k : ℕ} (x : Fin (k + 1))
    (g₀ : G) (g : Fin (k + 1) → G) :
    Fin.contractNth x.succ (· * ·) (Fin.cons g₀ g) =
      Fin.cons g₀ (Fin.contractNth x (· * ·) g) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Fin.contractNth]
  · simp only [Fin.contractNth, Fin.val_succ, Fin.cons_succ, Nat.add_lt_add_iff_right,
      Nat.add_right_cancel_iff]
    split_ifs <;> rfl

private lemma bd_homotopy_add_homotopy_bd {G : Type} [Group G] {k : ℕ}
    (c : BarChain G (k + 1)) : bd (homotopy c) + homotopy (bd c) = c := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add p v c' _ _ ih =>
    rw [map_add, map_add, map_add, map_add]
    have h1 : bd (homotopy (Finsupp.single p v)) + homotopy (bd (Finsupp.single p v)) =
        Finsupp.single p v := by
      rw [homotopy_single, bd_single, bd_single, map_smul, ← smul_add]
      have hunit : bdBasis (1, Fin.cons p.1 p.2) + homotopy (bdBasis p) = Finsupp.single p 1 := by
        unfold bdBasis
        rw [Fin.sum_univ_succ, map_add, map_sum, homotopy_single]
        have hhead : ((1 : G) * (Fin.cons p.1 p.2 : Fin (k + 2) → G) 0,
            fun i : Fin (k + 1) => (Fin.cons p.1 p.2 : Fin (k + 2) → G) i.succ) = p := by
          apply Prod.ext
          · simp
          · funext i; simp
        rw [hhead, contractNth_zero_cons]
        have htail : (∑ x : Fin (k + 1),
            Finsupp.single ((1 : G), Fin.contractNth x.succ (· * ·) (Fin.cons p.1 p.2)) (1 : ZMod 2)) =
            ∑ x : Fin (k + 1), homotopy (Finsupp.single (p.1, Fin.contractNth x (· * ·) p.2) 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [homotopy_single, contractNth_succ_cons]
        rw [htail]
        set A := Finsupp.single ((1 : G), (Fin.cons (p.1 * p.2 0) (fun i => p.2 i.succ) : Fin (k + 1) → G)) (1 : ZMod 2)
        set B := ∑ x : Fin (k + 1), homotopy (Finsupp.single (p.1, Fin.contractNth x (· * ·) p.2) 1)
        have hAB : (A + B) + (A + B) = 0 := finsupp_add_self_eq_zero (A + B)
        calc Finsupp.single p 1 + (A + B) + (A + B)
            = Finsupp.single p 1 + ((A + B) + (A + B)) := by rw [add_assoc]
          _ = Finsupp.single p 1 + 0 := by rw [hAB]
          _ = Finsupp.single p 1 := add_zero _
      rw [hunit, Finsupp.smul_single, smul_eq_mul, mul_one]
    calc bd (homotopy (Finsupp.single p v)) + bd (homotopy c') +
          (homotopy (bd (Finsupp.single p v)) + homotopy (bd c'))
        = (bd (homotopy (Finsupp.single p v)) + homotopy (bd (Finsupp.single p v))) +
            (bd (homotopy c') + homotopy (bd c')) := by abel
      _ = Finsupp.single p v + c' := by rw [h1, ih]

/-!
### Pairing between `ZMod 2` cochains and bar chains
-/

private def pair {G : Type} {k : ℕ} (f : (Fin k → G) → ZMod 2) (c : BarChain G k) : ZMod 2 :=
  c.sum fun p v => v * f p.2

private lemma pair_zero {G : Type} {k : ℕ} (f : (Fin k → G) → ZMod 2) :
    pair f (0 : BarChain G k) = 0 := Finsupp.sum_zero_index

private lemma pair_single {G : Type} {k : ℕ} (f : (Fin k → G) → ZMod 2)
    (p : G × (Fin k → G)) (v : ZMod 2) : pair f (Finsupp.single p v) = v * f p.2 :=
  Finsupp.sum_single_index (by simp)

private lemma pair_add {G : Type} {k : ℕ} (f : (Fin k → G) → ZMod 2) (c₁ c₂ : BarChain G k) :
    pair f (c₁ + c₂) = pair f c₁ + pair f c₂ :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private lemma pair_smul {G : Type} {k : ℕ} (f : (Fin k → G) → ZMod 2) (a : ZMod 2)
    (c : BarChain G k) : pair f (a • c) = a * pair f c := by
  induction c using Finsupp.induction with
  | zero => simp [pair_zero]
  | single_add p v c' _ _ ih =>
    rw [smul_add, pair_add, pair_add, mul_add, ih, Finsupp.smul_single, pair_single, pair_single]
    simp [mul_assoc]

private lemma pair_smulG {G : Type} [Group G] {k : ℕ} (f : (Fin k → G) → ZMod 2)
    (g : G) (c : BarChain G k) : pair f (smulG g c) = pair f c := by
  induction c using Finsupp.induction with
  | zero => simp [smulG_zero, pair_zero]
  | single_add p v c' _ _ ih =>
    rw [smulG_add, pair_add, pair_add, ih, smulG_single, pair_single, pair_single]

private lemma pair_mapChain {G₁ G₂ : Type} [Group G₁] [Group G₂] {k : ℕ}
    (φ : G₁ →* G₂) (f : (Fin k → G₂) → ZMod 2) (c : BarChain G₁ k) :
    pair f (mapChain φ c) = pair (fun g => f (fun i => φ (g i))) c := by
  induction c using Finsupp.induction with
  | zero => simp [mapChain_zero, pair_zero]
  | single_add p v c' _ _ ih =>
    rw [mapChain_add, pair_add, pair_add, ih, mapChain_single, pair_single, pair_single]

private def d2 {G : Type} [Group G] {k : ℕ} (f : (Fin k → G) → ZMod 2) :
    (Fin (k + 1) → G) → ZMod 2 :=
  fun g => f (fun i => g i.succ) + ∑ x : Fin (k + 1), f (Fin.contractNth x (· * ·) g)

private lemma pair_d2 {G : Type} [Group G] {k : ℕ} (f : (Fin k → G) → ZMod 2)
    (c : BarChain G (k + 1)) : pair (d2 f) c = pair f (bd c) := by
  induction c using Finsupp.induction with
  | zero => simp [pair_zero]
  | single_add p v c' _ _ ih =>
    rw [map_add, pair_add, pair_add, ih, pair_single, bd_single, pair_smul]
    congr 1
    congr 1
    unfold bdBasis d2
    rw [pair_add, pair_single, one_mul]
    refine congrArg (f (fun i => p.2 i.succ) + ·) ?_
    have hsum : ∀ (S : Finset (Fin (k + 1))),
        pair f (∑ x ∈ S, Finsupp.single (p.1, Fin.contractNth x (· * ·) p.2) 1) =
          ∑ x ∈ S, f (Fin.contractNth x (· * ·) p.2) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [pair_zero]
      | cons a s ha ihs =>
        rw [Finset.sum_cons, Finset.sum_cons, pair_add, pair_single, one_mul, ihs]
    exact (hsum Finset.univ).symm

private def phiPow {G : Type} (φ : G → ZMod 2) (k : ℕ) (g : Fin k → G) : ZMod 2 :=
  ∏ i : Fin k, φ (g i)

private lemma pair_phiPow_homotopy {G : Type} [Group G] (φ : G → ZMod 2) {k : ℕ}
    (c : BarChain G k) :
    pair (phiPow φ (k + 1)) (homotopy c) = c.sum fun p v => v * (φ p.1 * phiPow φ k p.2) := by
  induction c using Finsupp.induction with
  | zero => simp [pair_zero]
  | single_add p v c' hp hv ih =>
    rw [map_add, pair_add, homotopy_single, pair_single, ih,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
      Finsupp.sum_single_index (by simp)]
    congr 1
    unfold phiPow
    rw [Fin.prod_univ_succ]
    simp

private lemma pair_phiPow_homotopy_add {G : Type} [Group G] (φ : G → ZMod 2)
    (hφ_mul : ∀ a b, φ (a * b) = φ a + φ b) (e : G) (he : φ e = 1) {k : ℕ}
    (c : BarChain G k) :
    pair (phiPow φ (k + 1)) (homotopy (smulG e c + c)) = pair (phiPow φ k) c := by
  induction c using Finsupp.induction with
  | zero => simp [smulG_zero, pair_zero]
  | single_add p v c' _ _ ih =>
    have hsplit : smulG e (Finsupp.single p v + c') + (Finsupp.single p v + c') =
        (smulG e (Finsupp.single p v) + Finsupp.single p v) + (smulG e c' + c') := by
      rw [smulG_add]; abel
    rw [hsplit, map_add, pair_add, ih, pair_add, map_add, pair_add, smulG_single,
      pair_phiPow_homotopy, pair_phiPow_homotopy,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), pair_single]
    congr 1
    rw [hφ_mul, he]
    have hcancel : φ p.1 + φ p.1 = 0 := CharTwo.add_self_eq_zero (φ p.1)
    calc v * ((1 + φ p.1) * phiPow φ k p.2) + v * (φ p.1 * phiPow φ k p.2)
        = v * ((1 + (φ p.1 + φ p.1)) * phiPow φ k p.2) := by ring
      _ = v * ((1 + 0) * phiPow φ k p.2) := by rw [hcancel]
      _ = v * phiPow φ k p.2 := by ring

private lemma pair_phiPow_homotopy_eq_zero {G : Type} [Group G] (φ : G → ZMod 2) {k : ℕ}
    (c : BarChain G k) (hzero : ∀ p ∈ c.support, φ p.1 = 0) :
    pair (phiPow φ (k + 1)) (homotopy c) = 0 := by
  rw [pair_phiPow_homotopy]
  exact Finset.sum_eq_zero fun p hp => by dsimp only; rw [hzero p hp, zero_mul, mul_zero]

/-!
### The cubical resolution `Cell n k` and its chain map `barOf` to `BarChain (Hn n) k`
-/

private inductive Cell : ℕ → ℕ → Type
  | base : Cell 0 0
  | inl {n k} : Cell n k → Cell (n + 1) k
  | inr {n k} : Cell n k → Cell (n + 1) (k + 1)

private def topCell : (n : ℕ) → Cell n n
  | 0 => .base
  | n + 1 => .inr (topCell n)

private abbrev CellChain (n k : ℕ) := (Hn n × Cell n k) →₀ ZMod 2

private def smulCell {n k : ℕ} (h : Hn n) (z : CellChain n k) : CellChain n k :=
  z.mapDomain fun p => (h * p.1, p.2)

private lemma smulCell_single {n k : ℕ} (h : Hn n) (p : Hn n × Cell n k) (v : ZMod 2) :
    smulCell h (Finsupp.single p v) = Finsupp.single (h * p.1, p.2) v :=
  Finsupp.mapDomain_single

private lemma smulCell_zero {n k : ℕ} (h : Hn n) : smulCell h (0 : CellChain n k) = 0 :=
  Finsupp.mapDomain_zero

private lemma smulCell_add {n k : ℕ} (h : Hn n) (z₁ z₂ : CellChain n k) :
    smulCell h (z₁ + z₂) = smulCell h z₁ + smulCell h z₂ :=
  Finsupp.mapDomain_add

private lemma smulCell_smul {n k : ℕ} (h : Hn n) (v : ZMod 2) (z : CellChain n k) :
    smulCell h (v • z) = v • smulCell h z :=
  Finsupp.mapDomain_smul v z

private lemma smulCell_one {n k : ℕ} (z : CellChain n k) : smulCell (1 : Hn n) z = z := by
  unfold smulCell
  have : (fun p : Hn n × Cell n k => ((1 : Hn n) * p.1, p.2)) = id := by funext p; simp
  rw [this, Finsupp.mapDomain_id]

private lemma smulCell_mul {n k : ℕ} (h₁ h₂ : Hn n) (z : CellChain n k) :
    smulCell (h₁ * h₂) z = smulCell h₁ (smulCell h₂ z) := by
  unfold smulCell
  rw [← Finsupp.mapDomain_comp]
  congr 1; funext p; simp [mul_assoc]

private def mapCell {n₁ n₂ k₁ k₂ : ℕ} (f : Hn n₁ →* Hn n₂) (g : Cell n₁ k₁ → Cell n₂ k₂)
    (z : CellChain n₁ k₁) : CellChain n₂ k₂ :=
  z.mapDomain fun p => (f p.1, g p.2)

private lemma mapCell_single {n₁ n₂ k₁ k₂ : ℕ} (f : Hn n₁ →* Hn n₂)
    (g : Cell n₁ k₁ → Cell n₂ k₂) (p : Hn n₁ × Cell n₁ k₁) (v : ZMod 2) :
    mapCell f g (Finsupp.single p v) = Finsupp.single (f p.1, g p.2) v :=
  Finsupp.mapDomain_single

private lemma mapCell_zero {n₁ n₂ k₁ k₂ : ℕ} (f : Hn n₁ →* Hn n₂)
    (g : Cell n₁ k₁ → Cell n₂ k₂) : mapCell f g (0 : CellChain n₁ k₁) = 0 :=
  Finsupp.mapDomain_zero

private lemma mapCell_add {n₁ n₂ k₁ k₂ : ℕ} (f : Hn n₁ →* Hn n₂)
    (g : Cell n₁ k₁ → Cell n₂ k₂) (z₁ z₂ : CellChain n₁ k₁) :
    mapCell f g (z₁ + z₂) = mapCell f g z₁ + mapCell f g z₂ :=
  Finsupp.mapDomain_add

private lemma mapCell_smul {n₁ n₂ k₁ k₂ : ℕ} (f : Hn n₁ →* Hn n₂)
    (g : Cell n₁ k₁ → Cell n₂ k₂) (v : ZMod 2) (z : CellChain n₁ k₁) :
    mapCell f g (v • z) = v • mapCell f g z :=
  Finsupp.mapDomain_smul v z

private lemma mapCell_smulCell {n₁ n₂ k₁ k₂ : ℕ} (f : Hn n₁ →* Hn n₂)
    (g : Cell n₁ k₁ → Cell n₂ k₂) (h : Hn n₁) (z : CellChain n₁ k₁) :
    mapCell f g (smulCell h z) = smulCell (f h) (mapCell f g z) := by
  unfold mapCell smulCell
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; funext p; simp [map_mul]

private lemma ψH_comm_eH_cell {n k : ℕ} (h : Hn n) (c : Cell n k) :
    smulCell (ψH n h) (Finsupp.single (eH n, Cell.inl c) 1 + Finsupp.single (1, Cell.inl c) 1) =
      smulCell (eH n) (Finsupp.single (ιH n h, Cell.inl c) 1) +
        Finsupp.single (ιH n h, Cell.inl c) 1 := by
  rw [smulCell_add, smulCell_single, smulCell_single, smulCell_single, mul_one]
  change Finsupp.single ((if phiH n h = 0 then ιH n h else ιH n h * (eH n)⁻¹) * eH n, Cell.inl c) 1 +
      Finsupp.single (if phiH n h = 0 then ιH n h else ιH n h * (eH n)⁻¹, Cell.inl c) 1 =
    Finsupp.single (eH n * ιH n h, Cell.inl c) 1 + Finsupp.single (ιH n h, Cell.inl c) 1
  have hcomm := eH_mul_ιH n h
  split_ifs with hp
  · rw [if_pos hp] at hcomm
    rw [hcomm]
  · rw [if_neg hp] at hcomm
    rw [hcomm, inv_mul_cancel_right]
    exact add_comm _ _

private def cellBdBasis : ∀ {n k : ℕ}, Cell n (k + 1) → CellChain n k
  | 0, _, c => nomatch c
  | n + 1, _, .inl c => mapCell (ιH n) .inl (cellBdBasis c)
  | n + 1, 0, .inr c => Finsupp.single (eH n, .inl c) 1 + Finsupp.single (1, .inl c) 1
  | n + 1, _ + 1, .inr c =>
    Finsupp.single (eH n, .inl c) 1 + Finsupp.single (1, .inl c) 1 +
      mapCell (ψH n) .inr (cellBdBasis c)

private def cellBd {n k : ℕ} : CellChain n (k + 1) →ₗ[ZMod 2] CellChain n k :=
  Finsupp.linearCombination (ZMod 2) (fun p => smulCell p.1 (cellBdBasis p.2))

private lemma cellBd_single {n k : ℕ} (h : Hn n) (c : Cell n (k + 1)) (v : ZMod 2) :
    cellBd (Finsupp.single (h, c) v) = v • smulCell h (cellBdBasis c) := by
  unfold cellBd
  rw [Finsupp.linearCombination_single]

private lemma cellBd_smulCell {n k : ℕ} (h : Hn n) (z : CellChain n (k + 1)) :
    cellBd (smulCell h z) = smulCell h (cellBd z) := by
  induction z using Finsupp.induction with
  | zero => simp [smulCell_zero]
  | single_add p v z' _ _ ih =>
    rw [smulCell_add, map_add, map_add, smulCell_add, ih, smulCell_single,
      cellBd_single, cellBd_single, smulCell_smul, smulCell_mul]

private lemma cellBd_mapCell_inl {n k : ℕ} (z : CellChain n (k + 1)) :
    cellBd (mapCell (ιH n) .inl z) = mapCell (ιH n) .inl (cellBd z) := by
  induction z using Finsupp.induction with
  | zero => simp [mapCell_zero]
  | single_add p v z' _ _ ih =>
    rw [mapCell_add, map_add, map_add, mapCell_add, ih, mapCell_single,
      cellBd_single, cellBd_single, mapCell_smul, mapCell_smulCell]
    rfl

private lemma cellBd_mapCell_inr_zero {n : ℕ} (z : CellChain n 0) :
    cellBd (mapCell (ψH n) .inr z) =
      smulCell (eH n) (mapCell (ιH n) .inl z) + mapCell (ιH n) .inl z := by
  induction z using Finsupp.induction with
  | zero => simp [mapCell_zero, smulCell_zero]
  | single_add p v z' _ _ ih =>
    rw [mapCell_add, map_add, ih, mapCell_add, smulCell_add, mapCell_single, cellBd_single,
      mapCell_single, smulCell_single]
    change v • smulCell (ψH n p.1)
        (Finsupp.single (eH n, Cell.inl p.2) 1 + Finsupp.single (1, Cell.inl p.2) 1) +
        (smulCell (eH n) (mapCell (ιH n) .inl z') + mapCell (ιH n) .inl z') =
      Finsupp.single (eH n * ιH n p.1, Cell.inl p.2) v + smulCell (eH n) (mapCell (ιH n) .inl z') +
        (Finsupp.single (ιH n p.1, Cell.inl p.2) v + mapCell (ιH n) .inl z')
    rw [ψH_comm_eH_cell, smulCell_single, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp only [smul_eq_mul, mul_one]
    abel

private lemma cellBd_mapCell_inr_succ {n k : ℕ} (z : CellChain n (k + 1)) :
    cellBd (mapCell (ψH n) .inr z) =
      smulCell (eH n) (mapCell (ιH n) .inl z) + mapCell (ιH n) .inl z +
        mapCell (ψH n) .inr (cellBd z) := by
  induction z using Finsupp.induction with
  | zero => simp [mapCell_zero, smulCell_zero]
  | single_add p v z' _ _ ih =>
    rw [mapCell_add, map_add, ih, mapCell_add, smulCell_add, map_add, mapCell_add,
      mapCell_single, cellBd_single, mapCell_single, cellBd_single, mapCell_smul,
      mapCell_smulCell, smulCell_single]
    change v • smulCell (ψH n p.1)
        ((Finsupp.single (eH n, Cell.inl p.2) 1 + Finsupp.single (1, Cell.inl p.2) 1) +
          mapCell (ψH n) .inr (cellBdBasis p.2)) +
        (smulCell (eH n) (mapCell (ιH n) .inl z') + mapCell (ιH n) .inl z' +
          mapCell (ψH n) .inr (cellBd z')) =
      Finsupp.single (eH n * ιH n p.1, Cell.inl p.2) v + smulCell (eH n) (mapCell (ιH n) .inl z') +
        (Finsupp.single (ιH n p.1, Cell.inl p.2) v + mapCell (ιH n) .inl z') +
        (v • smulCell (ψH n p.1) (mapCell (ψH n) .inr (cellBdBasis p.2)) +
          mapCell (ψH n) .inr (cellBd z'))
    rw [smulCell_add, ψH_comm_eH_cell, smulCell_single, smul_add, smul_add,
      Finsupp.smul_single, Finsupp.smul_single]
    simp only [smul_eq_mul, mul_one]
    abel

private lemma cellBd_cellBdBasis : ∀ {n k : ℕ} (c : Cell n (k + 2)),
    cellBd (cellBdBasis c) = 0
  | 0, _, c => nomatch c
  | n + 1, k, .inl c => by
    change cellBd (mapCell (ιH n) .inl (cellBdBasis c)) = 0
    rw [cellBd_mapCell_inl, cellBd_cellBdBasis c, mapCell_zero]
  | n + 1, 0, .inr c => by
    change cellBd (Finsupp.single (eH n, Cell.inl c) 1 + Finsupp.single (1, Cell.inl c) 1 +
      mapCell (ψH n) .inr (cellBdBasis c)) = 0
    rw [map_add, map_add, cellBd_single, cellBd_single, one_smul, one_smul, smulCell_one,
      cellBd_mapCell_inr_zero]
    change smulCell (eH n) (mapCell (ιH n) .inl (cellBdBasis c)) +
        mapCell (ιH n) .inl (cellBdBasis c) +
        (smulCell (eH n) (mapCell (ιH n) .inl (cellBdBasis c)) +
          mapCell (ιH n) .inl (cellBdBasis c)) = 0
    exact finsupp_add_self_eq_zero _
  | n + 1, k + 1, .inr c => by
    change cellBd (Finsupp.single (eH n, Cell.inl c) 1 + Finsupp.single (1, Cell.inl c) 1 +
      mapCell (ψH n) .inr (cellBdBasis c)) = 0
    rw [map_add, map_add, cellBd_single, cellBd_single, one_smul, one_smul, smulCell_one,
      cellBd_mapCell_inr_succ, cellBd_cellBdBasis c, mapCell_zero, add_zero]
    change smulCell (eH n) (mapCell (ιH n) .inl (cellBdBasis c)) +
        mapCell (ιH n) .inl (cellBdBasis c) +
        (smulCell (eH n) (mapCell (ιH n) .inl (cellBdBasis c)) +
          mapCell (ιH n) .inl (cellBdBasis c)) = 0
    exact finsupp_add_self_eq_zero _

private def forgetG {n k : ℕ} : CellChain n k →ₗ[ZMod 2] (Cell n k →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.snd

private lemma forgetG_single {n k : ℕ} (h : Hn n) (c : Cell n k) (v : ZMod 2) :
    forgetG (Finsupp.single (h, c) v) = Finsupp.single c v := by
  change Finsupp.mapDomain Prod.snd (Finsupp.single (h, c) v) = Finsupp.single c v
  exact Finsupp.mapDomain_single

private lemma forgetG_mapCell {n₁ n₂ k₁ k₂ : ℕ} (f : Hn n₁ →* Hn n₂)
    (g : Cell n₁ k₁ → Cell n₂ k₂) (z : CellChain n₁ k₁) :
    forgetG (mapCell f g z) = (forgetG z).mapDomain g := by
  change Finsupp.mapDomain Prod.snd (Finsupp.mapDomain (fun p => (f p.1, g p.2)) z) =
    Finsupp.mapDomain g (Finsupp.mapDomain Prod.snd z)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

private lemma forgetG_cellBdBasis : ∀ {n k : ℕ} (c : Cell n (k + 1)),
    forgetG (cellBdBasis c) = 0
  | 0, _, c => nomatch c
  | n + 1, _, .inl c => by
    change forgetG (mapCell (ιH n) .inl (cellBdBasis c)) = 0
    rw [forgetG_mapCell, forgetG_cellBdBasis c, Finsupp.mapDomain_zero]
  | n + 1, 0, .inr c => by
    change forgetG (Finsupp.single (eH n, Cell.inl c) 1 + Finsupp.single (1, Cell.inl c) 1) = 0
    rw [map_add, forgetG_single, forgetG_single]
    exact finsupp_add_self_eq_zero _
  | n + 1, _ + 1, .inr c => by
    change forgetG (Finsupp.single (eH n, Cell.inl c) 1 + Finsupp.single (1, Cell.inl c) 1 +
      mapCell (ψH n) .inr (cellBdBasis c)) = 0
    rw [map_add, map_add, forgetG_single, forgetG_single, forgetG_mapCell,
      forgetG_cellBdBasis c, Finsupp.mapDomain_zero, add_zero]
    exact finsupp_add_self_eq_zero _

/-- Chain map `barOf : Cell n k → BarChain (Hn n) k`, constructed inductively via the
bar contracting homotopy. -/
private def barOf : ∀ {n k : ℕ}, Cell n k → BarChain (Hn n) k
  | 0, 0, .base => Finsupp.single (1, ![]) 1
  | n + 1, _, .inl c => mapChain (ιH n) (barOf c)
  | n + 1, 1, .inr c =>
    homotopy (smulG (eH n) (mapChain (ιH n) (barOf c)) + mapChain (ιH n) (barOf c))
  | n + 1, _ + 2, .inr c =>
    homotopy (
      smulG (eH n) (mapChain (ιH n) (barOf c)) + mapChain (ιH n) (barOf c) +
      (cellBdBasis c).sum fun p v => v • smulG (ψH n p.1) (barOf (.inr p.2)))
termination_by n k _ => (n, k)

private def evalBar {n k : ℕ} : CellChain n k →ₗ[ZMod 2] BarChain (Hn n) k :=
  Finsupp.linearCombination (ZMod 2) (fun p => smulG p.1 (barOf p.2))

private lemma evalBar_single {n k : ℕ} (h : Hn n) (c : Cell n k) (v : ZMod 2) :
    evalBar (Finsupp.single (h, c) v) = v • smulG h (barOf c) := by
  unfold evalBar
  rw [Finsupp.linearCombination_single]

private lemma evalBar_smulCell {n k : ℕ} (h : Hn n) (z : CellChain n k) :
    evalBar (smulCell h z) = smulG h (evalBar z) := by
  induction z using Finsupp.induction with
  | zero => simp [smulCell_zero, smulG_zero]
  | single_add p v z' _ _ ih =>
    rw [smulCell_add, map_add, map_add, smulG_add, ih, smulCell_single,
      evalBar_single, evalBar_single, smulG_smul, smulG_mul]

private lemma evalBar_mapCell_inl {n k : ℕ} (z : CellChain n k) :
    evalBar (mapCell (ιH n) .inl z) = mapChain (ιH n) (evalBar z) := by
  induction z using Finsupp.induction with
  | zero => simp [mapCell_zero, mapChain_zero]
  | single_add p v z' _ _ ih =>
    rw [mapCell_add, map_add, map_add, mapChain_add, ih, mapCell_single,
      evalBar_single, evalBar_single, mapChain_smul, mapChain_smulG, barOf]

private lemma barOf_deg_zero : ∀ {n : ℕ} (c : Cell n 0),
    barOf c = Finsupp.single (1, ![]) 1
  | 0, .base => by rw [barOf]
  | n + 1, .inl c => by
    rw [barOf, barOf_deg_zero c, mapChain_single]
    congr 1; apply Prod.ext
    · exact map_one (ιH n)
    · funext i; exact Fin.elim0 i

private lemma barOf_inr_eq {n k : ℕ} (c : Cell n k) :
    barOf (.inr c) = homotopy (evalBar (cellBdBasis (.inr c))) := by
  cases k with
  | zero =>
    rw [barOf]
    change homotopy (smulG (eH n) (mapChain (ιH n) (barOf c)) + mapChain (ιH n) (barOf c)) =
      homotopy (evalBar (Finsupp.single (eH n, Cell.inl c) 1 + Finsupp.single (1, Cell.inl c) 1))
    congr 1
    rw [map_add, evalBar_single, evalBar_single, one_smul, one_smul, smulG_one, barOf]
  | succ k =>
    rw [barOf]
    change homotopy (smulG (eH n) (mapChain (ιH n) (barOf c)) + mapChain (ιH n) (barOf c) +
        (cellBdBasis c).sum fun p v => v • smulG (ψH n p.1) (barOf (.inr p.2))) =
      homotopy (evalBar (Finsupp.single (eH n, Cell.inl c) 1 + Finsupp.single (1, Cell.inl c) 1 +
        mapCell (ψH n) .inr (cellBdBasis c)))
    congr 1
    rw [map_add, map_add, evalBar_single, evalBar_single, one_smul, one_smul, smulG_one, barOf]
    congr 1
    have hsum : ∀ (z : CellChain n k),
        (z.sum fun p v => v • smulG (ψH n p.1) (barOf (.inr p.2))) =
          evalBar (mapCell (ψH n) .inr z) := by
      intro z
      induction z using Finsupp.induction with
      | zero => simp [mapCell_zero]
      | single_add p v z' _ _ ih =>
        rw [mapCell_add, map_add, mapCell_single, evalBar_single, ← ih,
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
          Finsupp.sum_single_index (by simp)]
    exact hsum (cellBdBasis c)

private lemma bd_barOf : ∀ {n k : ℕ} (c : Cell n (k + 1)),
    bd (barOf c) = evalBar (cellBdBasis c)
  | 0, _, c => nomatch c
  | n + 1, k, .inl c => by
    rw [barOf]
    change bd (mapChain (ιH n) (barOf c)) = evalBar (mapCell (ιH n) .inl (cellBdBasis c))
    rw [bd_mapChain, bd_barOf c, evalBar_mapCell_inl]
  | n + 1, 0, .inr c => by
    rw [barOf_inr_eq c]
    have hev : evalBar (cellBdBasis (Cell.inr c)) =
        Finsupp.single (eH n, ![]) 1 + Finsupp.single (1, ![]) 1 := by
      change evalBar (Finsupp.single (eH n, Cell.inl c) 1 + Finsupp.single (1, Cell.inl c) 1) = _
      rw [map_add, evalBar_single, evalBar_single, one_smul, one_smul, barOf_deg_zero,
        smulG_single, smulG_single, mul_one, one_mul]
    rw [hev, map_add, map_add, bd_homotopy_zero, bd_homotopy_zero]
    have h11 : Finsupp.single ((1 : Hn (n + 1)), (![] : Fin 0 → Hn (n + 1))) (1 : ZMod 2) +
        Finsupp.single ((1 : Hn (n + 1)), (![] : Fin 0 → Hn (n + 1))) (1 : ZMod 2) = 0 :=
      finsupp_add_self_eq_zero _
    rw [h11, add_zero]
  | n + 1, k + 1, .inr c => by
    rw [barOf_inr_eq c]
    have hbd_eval : ∀ (z : CellChain (n + 1) (k + 1)), bd (evalBar z) = evalBar (cellBd z) := by
      intro z
      induction z using Finsupp.induction with
      | zero => simp
      | single_add p v z' _ _ ih =>
        rw [map_add, map_add, map_add, map_add, ih, evalBar_single, cellBd_single,
          map_smul, map_smul, bd_smulG, bd_barOf p.2, evalBar_smulCell]
    have h0 : bd (evalBar (cellBdBasis (Cell.inr c))) = 0 := by
      rw [hbd_eval, cellBd_cellBdBasis (Cell.inr c), map_zero]
    have hhtpy := bd_homotopy_add_homotopy_bd (evalBar (cellBdBasis (Cell.inr c)))
    rw [h0, map_zero, add_zero] at hhtpy
    exact hhtpy
termination_by n k _ => (n, k)

private lemma pair_evalBar_eq_forgetG {n k : ℕ} (f : (Fin k → Hn n) → ZMod 2)
    (z : CellChain n k) :
    pair f (evalBar z) = (forgetG z).sum fun c v => v * pair f (barOf c) := by
  induction z using Finsupp.induction with
  | zero => simp [pair_zero]
  | single_add p v z' _ _ ih =>
    rw [map_add, map_add, pair_add, ih, evalBar_single, pair_smul, pair_smulG, forgetG_single,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
      Finsupp.sum_single_index (by simp)]

private lemma pair_d2_barOf {n k : ℕ} (c : Cell n (k + 1)) (f : (Fin k → Hn n) → ZMod 2) :
    pair (d2 f) (barOf c) = 0 := by
  rw [pair_d2, bd_barOf c, pair_evalBar_eq_forgetG, forgetG_cellBdBasis c, Finsupp.sum_zero_index]

private lemma pair_phiPow_topCell (n : ℕ) :
    pair (phiPow (phiH n) n) (barOf (topCell n)) = 1 := by
  induction n with
  | zero =>
    rw [topCell, barOf, pair_single]
    simp [phiPow]
  | succ m ih =>
    cases m with
    | zero =>
      rw [topCell, topCell, barOf]
      rw [pair_phiPow_homotopy_add (phiH 1) (phiH_mul 1) (eH 0) (phiH_eH 0), pair_mapChain]
      exact ih
    | succ r =>
      rw [topCell, barOf]
      rw [map_add, pair_add,
        pair_phiPow_homotopy_add (phiH (r + 2)) (phiH_mul (r + 2)) (eH (r + 1)) (phiH_eH (r + 1)),
        pair_mapChain]
      have hterm1 : pair (fun g => phiPow (phiH (r + 2)) (r + 1) (fun i => ιH (r + 1) (g i)))
          (barOf (topCell (r + 1))) = 1 := by
        have : (fun g : Fin (r + 1) → Hn (r + 1) =>
            phiPow (phiH (r + 2)) (r + 1) (fun i => ιH (r + 1) (g i))) =
            phiPow (phiH (r + 1)) (r + 1) := by
          funext g; rfl
        rw [this]; exact ih
      have hterm2 : pair (phiPow (phiH (r + 2)) (r + 2))
          (homotopy ((cellBdBasis (topCell (r + 1))).sum fun p v =>
            v • smulG (ψH (r + 1) p.1) (barOf (.inr p.2)))) = 0 := by
        classical
        apply pair_phiPow_homotopy_eq_zero
        have hsupp : ∀ (z : CellChain (r + 1) r),
            ∀ q ∈ (z.sum fun p v => v • smulG (ψH (r + 1) p.1) (barOf (.inr p.2))).support,
              phiH (r + 2) q.1 = 0 := by
          intro z
          induction z using Finsupp.induction with
          | zero => simp
          | single_add p v z' _ _ ihz =>
            intro q hq
            rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
              Finsupp.sum_single_index (by simp)] at hq
            rcases Finset.mem_union.mp (Finsupp.support_add hq) with h1 | h2
            · have h1' : q ∈ (smulG (ψH (r + 1) p.1) (barOf (.inr p.2))).support :=
                Finsupp.support_smul h1
              rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1') with ⟨q₀, hq₀, hqq₀⟩
              have hanch : q₀.1 = 1 := by
                rw [barOf_inr_eq] at hq₀
                exact homotopy_anchored _ q₀ hq₀
              have hq1 : q.1 = ψH (r + 1) p.1 := by
                have := congrArg Prod.fst hqq₀
                simpa [hanch] using this.symm
              rw [hq1, phiH_ψH]
            · exact ihz q h2
        exact hsupp (cellBdBasis (topCell (r + 1)))
      rw [hterm1, hterm2, add_zero]

/-!
### Bridge to `groupCohomology` and final theorem
-/

private def rhoSub : G0 →* rho.range where
  toFun g := ⟨rho g, ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (map_one rho)
  map_mul' a b := Subtype.ext (map_mul rho a b)

private def rhoH (n : ℕ) : Hn n →* rho.range :=
  rhoSub.comp (Hn n).subtype

private lemma eulerCocyclePow_rho_mod2 (k : ℕ) (g : Fin (2 * k) → G0) :
    ((eulerCocyclePow rho.range k (fun i => rhoSub (g i)) : ℤ) : ZMod 2) =
      phiPow phi (2 * k) g := by
  induction k with
  | zero =>
    change ((1 : ℤ) : ZMod 2) = ∏ i : Fin 0, phi (g i)
    simp
  | succ k ih =>
    change ((cochainCup (eulerCocyclePow rho.range k) (eulerCocycle rho.range)
      (fun i => rhoSub (g i)) : ℤ) : ZMod 2) = phiPow phi (2 * (k + 1)) g
    unfold cochainCup
    push_cast
    rw [ih (fun i => g (Fin.castAdd 2 i))]
    have h2 : (fun j : Fin 2 => rhoSub (g (Fin.natAdd (2 * k) j))) =
        ![rhoSub (g (Fin.natAdd (2 * k) 0)), rhoSub (g (Fin.natAdd (2 * k) 1))] := by
      funext j; fin_cases j <;> rfl
    rw [h2, show rhoSub (g (Fin.natAdd (2 * k) 0)) =
        ⟨rho (g (Fin.natAdd (2 * k) 0)), ⟨g (Fin.natAdd (2 * k) 0), rfl⟩⟩ from rfl,
      show rhoSub (g (Fin.natAdd (2 * k) 1)) =
        ⟨rho (g (Fin.natAdd (2 * k) 1)), ⟨g (Fin.natAdd (2 * k) 1), rfl⟩⟩ from rfl,
      eulerCocycle_rho_range]
    unfold phiPow
    have hprod : (∏ i : Fin (2 * (k + 1)), phi (g i)) =
        (∏ i : Fin (2 * k), phi (g (Fin.castAdd 2 i))) *
          (phi (g (Fin.natAdd (2 * k) 0)) * phi (g (Fin.natAdd (2 * k) 1))) := by
      change (∏ i : Fin (2 * k + 2), phi (g i)) = _
      rw [Fin.prod_univ_add (a := 2 * k) (b := 2) (f := fun i => phi (g i)), Fin.prod_univ_two]
    exact hprod.symm

private lemma eulerClassPow_rho_range_ne_zero (k : ℕ) :
    eulerClassPow rho.range k ≠ 0 := by
  let A := Rep.trivial ℤ rho.range ℤ
  let K := inhomogeneousCochains A
  let S := K.sc (2 * k)
  let Llin : ((Fin (2 * k) → rho.range) → A) →ₗ[ℤ] ZMod 2 :=
    { toFun := fun f =>
        pair (fun g => ((f (fun i => rhoH (2 * k) (g i)) : ℤ) : ZMod 2)) (barOf (topCell (2 * k)))
      map_add' := fun f₁ f₂ => by
        have h : ∀ (c : BarChain (Hn (2 * k)) (2 * k)),
            pair (fun g => (((f₁ + f₂) (fun i => rhoH (2 * k) (g i)) : ℤ) : ZMod 2)) c =
              pair (fun g => ((f₁ (fun i => rhoH (2 * k) (g i)) : ℤ) : ZMod 2)) c +
              pair (fun g => ((f₂ (fun i => rhoH (2 * k) (g i)) : ℤ) : ZMod 2)) c := by
          intro c
          induction c using Finsupp.induction with
          | zero => simp [pair_zero]
          | single_add p v c' _ _ ih =>
            rw [pair_add, pair_add, pair_add, ih, pair_single, pair_single, pair_single]
            have hadd : ((f₁ + f₂) (fun i => rhoH (2 * k) (p.2 i)) : ℤ) =
                (f₁ (fun i => rhoH (2 * k) (p.2 i)) : ℤ) +
                (f₂ (fun i => rhoH (2 * k) (p.2 i)) : ℤ) := rfl
            rw [hadd, Int.cast_add]; ring
        exact h _
      map_smul' := fun r f => by
        simp only [RingHom.id_apply]
        have h : ∀ (c : BarChain (Hn (2 * k)) (2 * k)),
            pair (fun g => (((r • f) (fun i => rhoH (2 * k) (g i)) : ℤ) : ZMod 2)) c =
              r • pair (fun g => ((f (fun i => rhoH (2 * k) (g i)) : ℤ) : ZMod 2)) c := by
          intro c
          induction c using Finsupp.induction with
          | zero => simp [pair_zero]
          | single_add p v c' _ _ ih =>
            rw [pair_add, pair_add, smul_add, ih, pair_single, pair_single]
            have hsmul : ((r • f) (fun i => rhoH (2 * k) (p.2 i)) : ℤ) =
                r * (f (fun i => rhoH (2 * k) (p.2 i)) : ℤ) := rfl
            rw [hsmul, Int.cast_mul, zsmul_eq_mul]; ring
        exact h _ }
  let L : S.X₂ ⟶ ModuleCat.of ℤ (ZMod 2) := ModuleCat.ofHom Llin
  have hSf : S.f ≫ L = 0 := by
    cases k with
    | zero =>
      have hzero : S.f = 0 := by
        change K.d ((ComplexShape.up ℕ).prev 0) 0 = 0
        exact K.shape _ _ (by simp)
      rw [hzero, Limits.zero_comp]
    | succ m =>
      ext b
      have hprev : (ComplexShape.up ℕ).prev (2 * (m + 1)) = 2 * m + 1 :=
        CochainComplex.prev_nat_succ (2 * m + 1)
      have hstep : ∀ (p : ℕ) (hp : p = 2 * m + 1) (b' : K.X p),
          Llin (K.d p (2 * (m + 1)) b') = 0 := by
        rintro _ rfl b'
        let b2 : (Fin (2 * m + 1) → Hn (2 * (m + 1))) → ZMod 2 :=
          fun g => ((b' (fun i => rhoH (2 * (m + 1)) (g i)) : ℤ) : ZMod 2)
        have hfun : (fun g : Fin (2 * (m + 1)) → Hn (2 * (m + 1)) =>
            (((K.d (2 * m + 1) (2 * (m + 1)) b') (fun i => rhoH (2 * (m + 1)) (g i)) : ℤ) : ZMod 2)) =
            d2 b2 := by
          funext g
          have hd : ((K.d (2 * m + 1) (2 * (m + 1)) b') (fun i => rhoH (2 * (m + 1)) (g i)) : ℤ) =
              (inhomogeneousCochains.d A (2 * m + 1) b' (fun i => rhoH (2 * (m + 1)) (g i)) : ℤ) := by
            have hd' : K.d (2 * m + 1) (2 * (m + 1)) = inhomogeneousCochains.d A (2 * m + 1) := by
              change (inhomogeneousCochains A).d (2 * m + 1) ((2 * m + 1) + 1) =
                inhomogeneousCochains.d A (2 * m + 1)
              simp [inhomogeneousCochains, CochainComplex.of_d]
            rw [hd']
            rfl
          rw [hd, inhomogeneousCochains.d_hom_apply]
          have htriv : (A.ρ (rhoH (2 * (m + 1)) (g 0))
              (b' (fun i => rhoH (2 * (m + 1)) (g i.succ))) : ℤ) =
              (b' (fun i => rhoH (2 * (m + 1)) (g i.succ)) : ℤ) := rfl
          change ((A.ρ (rhoH (2 * (m + 1)) (g 0))
                (b' (fun i => rhoH (2 * (m + 1)) (g i.succ))) +
              ∑ x : Fin (2 * m + 2), (-1 : ℤ) ^ ((x : ℕ) + 1) •
                b' (Fin.contractNth x (· * ·) (fun i => rhoH (2 * (m + 1)) (g i))) : ℤ) : ZMod 2) =
            d2 b2 g
          rw [htriv, Int.cast_add, Int.cast_sum]
          unfold d2 b2
          refine congrArg (_ + ·) ?_
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [fin_contractNth_comp_hom]
          set z : ℤ := b' (fun i => rhoH (2 * (m + 1)) (Fin.contractNth x (· * ·) g i))
          change (((-1 : ℤ) ^ ((x : ℕ) + 1) * z : ℤ) : ZMod 2) = (z : ZMod 2)
          rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
          have hneg : (-1 : ZMod 2) = 1 := by decide
          rw [hneg, one_pow, one_mul]
        exact (congrArg (fun fn => pair fn (barOf (topCell (2 * (m + 1))))) hfun).trans
          (pair_d2_barOf (topCell (2 * (m + 1))) b2)
      exact hstep ((ComplexShape.up ℕ).prev (2 * (m + 1))) hprev b
  have hcomp0 : S.toCycles ≫ S.iCycles ≫ L = 0 := by
    rw [← Category.assoc, S.toCycles_i, hSf]
  let desc : S.homology ⟶ ModuleCat.of ℤ (ZMod 2) :=
    S.descHomology (S.iCycles ≫ L) hcomp0
  intro hzero
  unfold eulerClassPow at hzero
  generalize_proofs hcoc at hzero
  have h1 : desc (S.homologyπ (cocyclesMk (eulerCocyclePow rho.range k) hcoc)) = 0 := by
    have hzero' : (S.homologyπ (cocyclesMk (eulerCocyclePow rho.range k) hcoc) : S.homology) =
        (0 : S.homology) := hzero
    rw [hzero']
    exact map_zero desc.hom
  have h2 : desc (S.homologyπ (cocyclesMk (eulerCocyclePow rho.range k) hcoc)) =
      L (iCocycles A (2 * k) (cocyclesMk (eulerCocyclePow rho.range k) hcoc)) := by
    have hcomp := congrArg (fun (φ : S.cycles ⟶ ModuleCat.of ℤ (ZMod 2)) =>
      φ (cocyclesMk (eulerCocyclePow rho.range k) hcoc))
      (S.π_descHomology (S.iCycles ≫ L) hcomp0)
    exact hcomp
  rw [groupCohomology.iCocycles_mk] at h2
  have h3 : L (eulerCocyclePow rho.range k) = 1 := by
    change pair (fun g => ((eulerCocyclePow rho.range k (fun i => rhoH (2 * k) (g i)) : ℤ) : ZMod 2))
        (barOf (topCell (2 * k))) = 1
    have heq : (fun g : Fin (2 * k) → Hn (2 * k) =>
        ((eulerCocyclePow rho.range k (fun i => rhoH (2 * k) (g i)) : ℤ) : ZMod 2)) =
        phiPow (phiH (2 * k)) (2 * k) := by
      funext g
      exact eulerCocyclePow_rho_mod2 k (fun i => (g i).1)
    rw [heq]
    exact pair_phiPow_topCell (2 * k)
  rw [h3] at h2
  have : (0 : ZMod 2) = 1 := h1.symm.trans h2
  exact zero_ne_one this

private lemma rho_range_FG : rho.range.FG := by
  classical
  refine ⟨{rho genA, rho genT}, ?_⟩
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨genA, rfl⟩
    · exact ⟨genT, rfl⟩
  · rintro _ ⟨g, rfl⟩
    have hg : g ∈ Subgroup.closure ({genA, genT} : Set G0) := by
      rw [G0_generated_by_two]; trivial
    have hmap : rho g ∈ Subgroup.map rho (Subgroup.closure ({genA, genT} : Set G0)) :=
      ⟨g, hg, rfl⟩
    rw [MonoidHom.map_closure] at hmap
    simpa [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton] using hmap

private lemma rho_range_torsionFree (g : rho.range) (n : ℕ) (hn : 0 < n) (hgn : g ^ n = 1) :
    g = 1 := by
  rcases g.2 with ⟨x, hx⟩
  have hxpow : rho (x ^ n) = rho 1 := by
    rw [map_pow, map_one, hx]
    exact congrArg Subtype.val hgn
  have hx1 : x ^ n = 1 := rho_injective hxpow
  have hx_eq : x = 1 := G0_torsionFree x n hn hx1
  apply Subtype.ext
  rw [← hx, hx_eq, map_one]
  rfl

theorem solution_main :
    ∃ G : Subgroup HomeoPlusS1,
      G.FG ∧
      (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) ∧
      (∀ k : ℕ, eulerClassPow G k ≠ 0) :=
  ⟨rho.range, rho_range_FG, rho_range_torsionFree, eulerClassPow_rho_range_ne_zero⟩

end

end OMA.P_mo_358973

theorem OMA.solution : type_of% @OMA.S_mo_358973.main :=
  OMA.P_mo_358973.solution_main
