import OMAStatements.S_arxiv_2012_14380

open Module
open scoped Pointwise

namespace OMAProof

lemma lattice_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Submodule ℝ (ι → ℝ))
    (hpos : ∀ c ∈ R, (fun i => max (c i) 0) ∈ R)
    (hsupp : ∀ c ∈ R, ∀ i, (∀ j, j ≠ i → c j = 0) → c = 0) :
    2 * finrank ℝ R ≤ Fintype.card ι := by
  classical
  have hmin : ∀ a ∈ R, ∀ b ∈ R, (fun i => min (a i) (b i)) ∈ R := by
    intro a ha b hb
    have h1 : (fun i => max ((a - b) i) 0) ∈ R := hpos _ (R.sub_mem ha hb)
    have h2 := R.sub_mem ha h1
    convert h2 using 1
    funext i
    simp only [Pi.sub_apply]
    rcases le_total (a i) (b i) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  let Inj : Finset ι → Prop := fun P => ∀ c ∈ R, (∀ i ∈ P, c i = 0) → c = 0
  have hInjuniv : Inj Finset.univ := by
    intro c _ hc; funext i; exact hc i (Finset.mem_univ i)
  obtain ⟨P, hPmem, hPmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Finset ι)).filter Inj) Finset.card
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hInjuniv⟩⟩
  have hP : Inj P := (Finset.mem_filter.1 hPmem).2
  have hrank : finrank ℝ R ≤ P.card := by
    let f : R →ₗ[ℝ] (P → ℝ) :=
      { toFun := fun c i => (c : ι → ℝ) i
        map_add' := by intro a b; rfl
        map_smul' := by intro r a; rfl }
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      have : (c : ι → ℝ) = 0 := hP c c.2 (fun i hi => congrFun hc ⟨i, hi⟩)
      exact Subtype.ext this
    have := LinearMap.finrank_le_finrank_of_injective hf
    simpa using this
  have hb : ∀ p ∈ P, ∃ b ∈ R, b p = 1 ∧ ∀ i ∈ P, i ≠ p → b i = 0 := by
    intro p hp
    have hnot : ¬ Inj (P.erase p) := by
      intro h
      have := hPmin (P.erase p) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have := Finset.card_erase_lt_of_mem hp
      omega
    simp only [Inj, not_forall] at hnot
    obtain ⟨c, hcR, hc0, hcne⟩ := hnot
    have hcp : c p ≠ 0 := by
      intro hcp
      apply hcne
      apply hP c hcR
      intro i hi
      by_cases hip : i = p
      · rw [hip]; exact hcp
      · exact hc0 i (Finset.mem_erase.2 ⟨hip, hi⟩)
    refine ⟨(c p)⁻¹ • c, R.smul_mem _ hcR, ?_, ?_⟩
    · simp [hcp]
    · intro i hi hip
      simp [hc0 i (Finset.mem_erase.2 ⟨hip, hi⟩)]
  choose! b hbR hbp hb0 using hb
  have hbnn : ∀ p ∈ P, ∀ i, 0 ≤ b p i := by
    intro p hp
    have hneg : (fun i => max ((-(b p)) i) 0) ∈ R := hpos _ (R.neg_mem (hbR p hp))
    have hz := hP _ hneg (by
      intro i hi
      by_cases hip : i = p
      · subst hip; simp [hbp i hp]
      · simp [hb0 p hp i hi hip])
    intro i
    have h1 := congrFun hz i
    have h2 := le_max_left ((-(b p)) i) 0
    simp only [Pi.zero_apply] at h1
    rw [h1] at h2
    simp only [Pi.neg_apply] at h2
    linarith
  have hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ i, b p i = 0 ∨ b q i = 0 := by
    intro p hp q hq hpq i
    have hm := hmin _ (hbR p hp) _ (hbR q hq)
    have hz := hP _ hm (by
      intro j hj
      by_cases hjp : j = p
      · subst hjp
        rw [hbp j hp, hb0 q hq j hj hpq]; simp
      · by_cases hjq : j = q
        · subst hjq
          rw [hbp j hq, hb0 p hp j hj hjp]; simp
        · rw [hb0 p hp j hj hjp, hb0 q hq j hj hjq]; simp)
    have h1 := congrFun hz i
    simp only [Pi.zero_apply] at h1
    rcases min_choice (b p i) (b q i) with h | h
    · left; rw [h] at h1; exact h1
    · right; rw [h] at h1; exact h1
  let S : ι → Finset ι := fun p => Finset.univ.filter (fun i => b p i ≠ 0)
  have hS2 : ∀ p ∈ P, 2 ≤ (S p).card := by
    intro p hp
    have : ∃ j, j ≠ p ∧ b p j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := hsupp _ (hbR p hp) p hcon
      have h1 := hbp p hp
      rw [this] at h1
      simp at h1
    obtain ⟨j, hjp, hj⟩ := this
    have : 1 < (S p).card := Finset.one_lt_card.2
      ⟨p, by simp [S, hbp p hp], j, by simp [S, hj], fun h => hjp h.symm⟩
    omega
  have hpd : (P : Set ι).PairwiseDisjoint S := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    simp only [S, Finset.mem_filter] at hi hi'
    rcases hdisj p hp q hq hpq i with h | h
    · exact hi.2 h
    · exact hi'.2 h
  have hcard := Finset.card_biUnion hpd
  have hle : (P.biUnion S).card ≤ Fintype.card ι := Finset.card_le_univ _
  have hsum : 2 * P.card ≤ ∑ u ∈ P, (S u).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hS2
  omega

open OMA.S_arxiv_2012_14380 in
lemma no_single_pos {d : ℕ} [DecidableEq (Fin d → ℝ)] {s : Finset (Fin d → ℝ)} (hV : Vertices s)
    (α : (Fin d → ℝ) → ℝ) (h0 : ∑ u ∈ s, α u = 0) (h1 : ∑ u ∈ s, α u • u = 0)
    {x : Fin d → ℝ} (hx : x ∈ s) (hpos : 0 < α x) (hneg : ∀ u ∈ s, u ≠ x → α u ≤ 0) : False := by
  apply hV x hx
  have hs0 : ∑ u ∈ s.erase x, (-α u) = α x := by
    have := Finset.add_sum_erase s α hx
    rw [Finset.sum_neg_distrib]; linarith
  have hs1 : ∑ u ∈ s.erase x, (-α u) • u = α x • x := by
    have := Finset.add_sum_erase s (fun u => α u • u) hx
    simp only [neg_smul, Finset.sum_neg_distrib]
    rw [h1] at this
    exact (eq_neg_of_add_eq_zero_left this).symm
  have hmem := Finset.centerMass_mem_convexHull (R := ℝ) (s.erase x) (w := fun u => -α u)
    (z := id) (s := ((s.erase x : Finset _) : Set (Fin d → ℝ)))
    (fun i hi => by
      have := hneg i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi); linarith)
    (by rw [hs0]; exact hpos) (fun i hi => hi)
  rw [Finset.centerMass, hs0] at hmem
  simp only [id] at hmem
  rw [hs1, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hmem
  exact hmem

open OMA.S_arxiv_2012_14380 in
lemma nonedge_wit {d : ℕ} [DecidableEq (Fin d → ℝ)] {s : Finset (Fin d → ℝ)} (hV : Vertices s)
    {x y : Fin d → ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (hne : ¬ face s {x, y}) :
    ∃ α : (Fin d → ℝ) → ℝ, ∑ u ∈ s, α u = 0 ∧ ∑ u ∈ s, α u • u = 0 ∧ 0 < α x ∧ 0 < α y ∧
      ∀ u ∈ s, u ≠ x → u ≠ y → α u ≤ 0 := by
  by_contra hcon
  apply hne
  have hsub : ({x, y} : Finset _) ⊆ s := Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩
  set R := (s.erase x).erase y with hRdef
  have hmemR : ∀ z ∈ s, z ∉ ({x, y} : Finset _) → z ∈ R := by
    intro z hz hz'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    exact Finset.mem_erase.2 ⟨hz'.2, Finset.mem_erase.2 ⟨hz'.1, hz⟩⟩
  have hRs : R ⊆ s := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hxR : x ∉ R := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
  have hyR : y ∉ R := fun h => (Finset.ne_of_mem_erase h) rfl
  rcases R.eq_empty_or_nonempty with hR | ⟨r0, hr0⟩
  · refine ⟨hsub, 0, 0, fun z hz => ⟨fun _ => rfl, fun hz' => ?_⟩⟩
    have := hmemR z hz hz'; rw [hR] at this; simp at this
  set K := convexHull ℝ (R : Set (Fin d → ℝ))
  set L := (ℝ ∙ (y - x))
  set C := K + (L : Set (Fin d → ℝ))
  by_cases hxC : x ∈ C
  · exfalso
    obtain ⟨r, hr, l, hl, hrl⟩ := Set.mem_add.1 hxC
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hl
    obtain ⟨w, hw0, hw1, hwr⟩ := Finset.mem_convexHull'.1 hr
    let α : (Fin d → ℝ) → ℝ := fun u =>
      (if u = x then 1 + t else 0) + (if u = y then -t else 0) - (if u ∈ R then w u else 0)
    have hsR : s ∩ R = R := Finset.inter_eq_right.2 hRs
    have h0 : ∑ u ∈ s, α u = 0 := by
      simp only [α, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', hx, hy,
        if_true, Finset.sum_ite_mem, hsR, hw1]
      ring
    have h1 : ∑ u ∈ s, α u • u = 0 := by
      simp only [α, add_smul, sub_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', hx, hy, if_true]
      have hr' : r = x - t • (y - x) := eq_sub_of_add_eq hrl
      rw [Finset.sum_ite_mem, hsR, hwr, hr']
      module
    have hαx : α x = 1 + t := by simp [α, hxy, hxR]
    have hαy : α y = -t := by simp [α, Ne.symm hxy, hyR]
    have hαo : ∀ u ∈ s, u ≠ x → u ≠ y → α u ≤ 0 := by
      intro u hu hux huy
      have : u ∈ R := hmemR u hu (by simp [hux, huy])
      simp [α, hux, huy, this, hw0 u this]
    by_cases ht1 : 0 < 1 + t
    · by_cases ht2 : 0 < -t
      · exact hcon ⟨α, h0, h1, by rw [hαx]; exact ht1, by rw [hαy]; exact ht2, hαo⟩
      · refine no_single_pos hV α h0 h1 hx (by rw [hαx]; exact ht1) ?_
        intro u hu hux
        by_cases huy : u = y
        · rw [huy, hαy]; linarith
        · exact hαo u hu hux huy
    · refine no_single_pos hV α h0 h1 hy (by rw [hαy]; linarith) ?_
      intro u hu huy
      by_cases hux : u = x
      · rw [hux, hαx]; linarith
      · exact hαo u hu hux huy
  · have hCc : Convex ℝ C := (convex_convexHull ℝ _).add (Submodule.convex L)
    have hCcl : IsClosed C :=
      IsClosed.add_left_of_isCompact (Submodule.closed_of_finiteDimensional _)
        (R.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point hCc hCcl hxC
    have hr0K : r0 ∈ K := subset_convexHull ℝ _ (by simpa using hr0)
    have hf : f (y - x) = 0 := by
      by_contra hf
      have hmem : r0 + ((u - f r0) / f (y - x)) • (y - x) ∈ C :=
        Set.add_mem_add hr0K (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      have := hfu _ hmem
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hf] at this
      linarith
    have hfxy : f y = f x := by rw [map_sub] at hf; linarith
    refine ⟨hsub, -(f : (Fin d → ℝ) →ₗ[ℝ] ℝ), -f x, fun z hz => ⟨fun hz' => ?_, fun hz' => ?_⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · simp
      · simp [hfxy]
    · have hzR := hmemR z hz hz'
      have hzC : z ∈ C := by
        have := Set.add_mem_add (subset_convexHull ℝ _ (by simpa using hzR) : z ∈ K)
          (Submodule.zero_mem L)
        simpa using this
      have := hfu z hzC
      simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
      linarith

noncomputable def depSpace {d : ℕ} (s : Finset (Fin d → ℝ)) (u0 : Fin d → ℝ) :
    Submodule ℝ (s → ℝ) :=
  LinearMap.ker (Fintype.linearCombination ℝ (fun u : s => (u : Fin d → ℝ) - u0)) ⊓
    LinearMap.ker (Fintype.linearCombination ℝ (fun _ : s => (1 : ℝ)))

open OMA.S_arxiv_2012_14380 in
lemma dep_dim {d : ℕ} (s : Finset (Fin d → ℝ)) (u0 : Fin d → ℝ) (hu0 : u0 ∈ s)
    (hdim : dimension s = d) : finrank ℝ (depSpace s u0) + d + 1 ≤ s.card := by
  classical
  set M := Fintype.linearCombination ℝ (fun u : s => (u : Fin d → ℝ) - u0)
  have hrange : d ≤ finrank ℝ (LinearMap.range M) := by
    calc d = dimension s := hdim.symm
      _ ≤ _ := ?_
    rw [dimension]
    apply Submodule.finrank_mono
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show u0 ∈ (s : Set (Fin d → ℝ)) from hu0),
      Fintype.range_linearCombination]
    apply Submodule.span_mono
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, by simp [vsub_eq_sub]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker M
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  have hlt : depSpace s u0 < LinearMap.ker M := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hδ : (Pi.single (⟨u0, hu0⟩ : s) (1 : ℝ)) ∈ LinearMap.ker M := by
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single]; simp
    rw [← heq] at hδ
    have := (Submodule.mem_inf.1 hδ).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single] at this
    simp at this
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

lemma mem_depSpace {d : ℕ} {s : Finset (Fin d → ℝ)} (u0 : Fin d → ℝ) (α : (Fin d → ℝ) → ℝ)
    (h0 : ∑ u ∈ s, α u = 0) (h1 : ∑ u ∈ s, α u • u = 0) :
    (fun u : s => α u) ∈ depSpace s u0 := by
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    simp only [smul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_coe_sort s (fun u => α u • u),
      Finset.sum_coe_sort s (fun u => α u • u0), ← Finset.sum_smul, h0, h1]
    simp
  · rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    simp only [smul_eq_mul, mul_one]
    rw [Finset.sum_coe_sort s α, h0]

def Wit {d : ℕ} (s : Finset (Fin d → ℝ)) (x y : Fin d → ℝ) (α : (Fin d → ℝ) → ℝ) : Prop :=
  ∑ u ∈ s, α u = 0 ∧ ∑ u ∈ s, α u • u = 0 ∧ 0 < α x ∧ 0 < α y ∧
      ∀ u ∈ s, u ≠ x → u ≠ y → α u ≤ 0

open OMA.S_arxiv_2012_14380 in
lemma star_bound {d : ℕ} [DecidableEq (Fin d → ℝ)] {s : Finset (Fin d → ℝ)} (hV : Vertices s)
    (u0 : Fin d → ℝ) (x : Fin d → ℝ) (hx : x ∈ s) (Y : Finset (Fin d → ℝ))
    (α : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (hα : ∀ y ∈ Y, Wit s x y (α y))
    (_hYx : ∀ y ∈ Y, y ≠ x) :
    Y.card ≤ finrank ℝ (depSpace s u0) := by
  classical
  let v : Y → depSpace s u0 := fun y =>
    ⟨fun u : s => α y u, mem_depSpace u0 _ (hα y y.2).1 (hα y y.2).2.1⟩
  have key : ∀ g : Y → ℝ, (∀ u ∈ s, ∑ y : Y, g y * α y u = 0) → ∀ y, g y ≤ 0 := by
    intro g hg y0
    by_contra hy0
    push Not at hy0
    let β : (Fin d → ℝ) → ℝ := fun u => ∑ y : Y, max (g y) 0 * α y u
    have h0 : ∑ u ∈ s, β u = 0 := by
      simp only [β]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro y _
      rw [← Finset.mul_sum, (hα y y.2).1, mul_zero]
    have h1 : ∑ u ∈ s, β u • u = 0 := by
      simp only [β, Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro y _
      simp only [mul_smul]
      rw [← Finset.smul_sum, (hα y y.2).2.1, smul_zero]
    have hβx : 0 < β x := by
      simp only [β]
      apply Finset.sum_pos' (fun (y : Y) _ => mul_nonneg (le_max_right _ _) (hα y y.2).2.2.1.le)
      exact ⟨y0, Finset.mem_univ _, mul_pos (lt_max_of_lt_left hy0) (hα y0 y0.2).2.2.1⟩
    refine no_single_pos hV β h0 h1 hx hβx ?_
    intro u hu hux
    by_cases hc : ∃ yu : Y, (yu : Fin d → ℝ) = u ∧ 0 < g yu
    · obtain ⟨yu, hyu, hgyu⟩ := hc
      have heq : β u = ∑ y : Y, max (-g y) 0 * α y u := by
        have := hg u hu
        have h2 : ∀ y : Y, max (g y) 0 * α y u =
            g y * α y u + max (-g y) 0 * α y u := by
          intro y
          rcases le_total (g y) 0 with h | h
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        simp only [β]
        rw [Finset.sum_congr rfl (fun y _ => h2 y), Finset.sum_add_distrib, this, zero_add]
      rw [heq]
      apply Finset.sum_nonpos
      intro y _
      by_cases hyy : y = yu
      · subst hyy; exact le_of_eq (by rw [max_eq_right (by linarith), zero_mul])
      · apply mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
        apply (hα y y.2).2.2.2.2 u hu hux
        intro h; apply hyy; apply Subtype.ext; rw [← h, hyu]
    · push Not at hc
      apply Finset.sum_nonpos
      intro y _
      by_cases hyu : (y : Fin d → ℝ) = u
      · exact le_of_eq (by rw [max_eq_right (hc y hyu), zero_mul])
      · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
          ((hα y y.2).2.2.2.2 u hu hux (Ne.symm hyu))
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hpt : ∀ g : Y → ℝ, ∑ i, g i • v i = 0 → ∀ u ∈ s, ∑ y : Y, g y * α y u = 0 := by
      intro g hg u hu
      have := congrArg (fun z : depSpace s u0 => (z : s → ℝ) ⟨u, hu⟩) hg
      simpa [v, Submodule.coe_sum, Finset.sum_apply] using this
    intro i
    have h1 := key g (hpt g hg) i
    have h2 := key (-g) (hpt (-g) (by
      rw [show ∑ i, (-g) i • v i = -(∑ i, g i • v i) by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun j _ => neg_smul (g j) (v j)), hg, neg_zero])) i
    simp at h2
    linarith
  have := hli.fintype_card_le_finrank
  simpa using this

lemma matching_bound {d : ℕ} {s : Finset (Fin d → ℝ)} (u0 : Fin d → ℝ)
    (M : Finset ((Fin d → ℝ) × (Fin d → ℝ)))
    (α : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (hα : ∀ p ∈ M, Wit s p.1 p.2 (α p))
    (hMs : ∀ p ∈ M, p.1 ∈ s)
    (hM : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    M.card ≤ 2 * finrank ℝ (depSpace s u0) := by
  classical
  let T := Fintype.linearCombination ℝ (fun p : M => (fun u : s => α p u))
  have hTapp : ∀ c : M → ℝ, ∀ u : s, T c u = ∑ p : M, c p * α p u := by
    intro c u
    simp [T, Fintype.linearCombination_apply, Finset.sum_apply]
  have hrange : LinearMap.range T ≤ depSpace s u0 := by
    rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact mem_depSpace u0 _ (hα p p.2).1 (hα p p.2).2.1
  have hr := Submodule.finrank_mono hrange
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  have hlat := lattice_bound (LinearMap.ker T) ?_ ?_
  · rw [Fintype.card_coe] at hlat
    omega
  · intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have hc' : ∀ u ∈ s, ∑ p : M, c p * α p u = 0 := by
      intro u hu; rw [← hTapp c ⟨u, hu⟩, hc]; rfl
    let β : (Fin d → ℝ) → ℝ := fun u => ∑ p : M, max (c p) 0 * α p u
    have hβle : ∀ u ∈ s, β u ≤ 0 := by
      intro u hu
      by_cases hex : ∃ p : M, 0 < c p ∧ (p.1.1 = u ∨ p.1.2 = u)
      · obtain ⟨p0, hp0, hp0u⟩ := hex
        have heq : β u = ∑ p : M, max (-c p) 0 * α p u := by
          have := hc' u hu
          have h2 : ∀ p : M, max (c p) 0 * α p u =
              c p * α p u + max (-c p) 0 * α p u := by
            intro p
            rcases le_total (c p) 0 with h | h
            · rw [max_eq_right h, max_eq_left (by linarith)]; ring
            · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          simp only [β]
          rw [Finset.sum_congr rfl (fun p _ => h2 p), Finset.sum_add_distrib, this, zero_add]
        rw [heq]
        apply Finset.sum_nonpos
        intro p _
        by_cases hpp : p = p0
        · subst hpp; exact le_of_eq (by rw [max_eq_right (by linarith), zero_mul])
        · apply mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
          have hne := hM p p.2 p0 p0.2 (fun h => hpp (Subtype.ext h))
          apply (hα p p.2).2.2.2.2 u hu
          · rcases hp0u with h | h <;> rw [← h] <;> tauto
          · rcases hp0u with h | h <;> rw [← h] <;> tauto
      · push Not at hex
        apply Finset.sum_nonpos
        intro p _
        by_cases hcp : 0 < c p
        · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
            ((hα p p.2).2.2.2.2 u hu (Ne.symm (hex p hcp).1) (Ne.symm (hex p hcp).2))
        · exact le_of_eq (by rw [max_eq_right (by linarith), zero_mul])
    have hβsum : ∑ u ∈ s, β u = 0 := by
      simp only [β]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro p _
      rw [← Finset.mul_sum, (hα p p.2).1, mul_zero]
    have hβ0 := (Finset.sum_eq_zero_iff_of_nonpos hβle).1 hβsum
    funext u
    rw [hTapp]
    exact hβ0 u u.2
  · intro c hc i hci
    rw [LinearMap.mem_ker] at hc
    have h := hTapp c ⟨i.1.1, hMs i i.2⟩
    rw [hc] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hci j hj, zero_mul])
      (fun h => absurd (Finset.mem_univ i) h)] at h
    have hpos := (hα i i.2).2.2.1
    have hci0 : c i = 0 := by
      have : c i * α i i.1.1 = 0 := h.symm
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · linarith
    funext j
    by_cases hj : j = i
    · rw [hj, hci0]; rfl
    · exact hci j hj


open OMA.S_arxiv_2012_14380 in
lemma key {d : ℕ} [DecidableEq (Fin d → ℝ)] (s : Finset (Fin d → ℝ)) (hV : Vertices s)
    (hdim : dimension s = d) :
    s.card * s.card ≤ s.card + darts s + 8 * (s.card - d - 1) ^ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with hs | ⟨u0, hu0⟩
  · simp [hs]
  have hD := dep_dim s u0 hu0 hdim
  set D := finrank ℝ (depSpace s u0) with hDdef
  have hDle : D ≤ s.card - d - 1 := by omega
  have hwit : ∀ x y, ∃ a : (Fin d → ℝ) → ℝ, x ∈ s → y ∈ s → x ≠ y → ¬ face s {x, y} →
      Wit s x y a := by
    intro x y
    by_cases h : x ∈ s ∧ y ∈ s ∧ x ≠ y ∧ ¬ face s {x, y}
    · obtain ⟨a, ha⟩ := nonedge_wit hV h.1 h.2.1 h.2.2.1 h.2.2.2
      exact ⟨a, fun _ _ _ _ => ha⟩
    · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose A hA using hwit
  set NE := (s ×ˢ s).filter (fun xy => xy.1 ≠ xy.2 ∧ ¬ face s {xy.1, xy.2}) with hNE
  have hstar : ∀ v ∈ s, (s.filter (fun y => y ≠ v ∧ ¬ face s {v, y})).card ≤ D := by
    intro v hv
    apply star_bound hV u0 v hv _ (A v)
    · intro y hy
      simp only [Finset.mem_filter] at hy
      exact hA v y hv hy.1 (Ne.symm hy.2.1) hy.2.2
    · intro y hy; exact (Finset.mem_filter.1 hy).2.1
  have h1 : ∀ v ∈ s, (NE.filter (fun e => e.1 = v)).card ≤ D := by
    intro v hv
    refine le_trans ?_ (hstar v hv)
    apply Finset.card_le_card_of_injOn (fun e => e.2)
    · intro e he
      simp only [hNE, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_product] at he ⊢
      obtain ⟨⟨⟨_, h2⟩, h3, h4⟩, rfl⟩ := he
      exact ⟨h2, Ne.symm h3, h4⟩
    · intro e he e' he' hee
      simp only [hNE, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at he he'
      exact Prod.ext (he.2.trans he'.2.symm) hee
  have h2 : ∀ v ∈ s, (NE.filter (fun e => e.2 = v)).card ≤ D := by
    intro v hv
    refine le_trans ?_ (hstar v hv)
    apply Finset.card_le_card_of_injOn (fun e => e.1)
    · intro e he
      simp only [hNE, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_product] at he ⊢
      obtain ⟨⟨⟨h2, _⟩, h3, h4⟩, rfl⟩ := he
      refine ⟨h2, h3, ?_⟩
      rw [Finset.pair_comm]; exact h4
    · intro e he e' he' hee
      simp only [hNE, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at he he'
      exact Prod.ext hee (he.2.trans he'.2.symm)
  let isM : Finset ((Fin d → ℝ) × (Fin d → ℝ)) → Prop := fun M =>
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image (NE.powerset.filter isM) Finset.card
    ⟨∅, by simp [isM]⟩
  obtain ⟨hMsub, hMm⟩ := Finset.mem_filter.1 hMmem
  rw [Finset.mem_powerset] at hMsub
  have hMcard : M.card ≤ 2 * D := by
    apply matching_bound u0 M (fun p => A p.1 p.2)
    · intro p hp
      have := hMsub hp
      simp only [hNE, Finset.mem_filter, Finset.mem_product] at this
      exact hA _ _ this.1.1 this.1.2 this.2.1 this.2.2
    · intro p hp; exact (Finset.mem_product.1 (Finset.mem_filter.1 (hMsub hp)).1).1
    · exact hMm
  have hcover : NE ⊆ M.biUnion (fun m => NE.filter (fun e => e.1 = m.1) ∪
      NE.filter (fun e => e.1 = m.2) ∪ NE.filter (fun e => e.2 = m.1) ∪
      NE.filter (fun e => e.2 = m.2)) := by
    intro e he
    by_contra hcon
    have hc : ∀ m ∈ M, e.1 ≠ m.1 ∧ e.1 ≠ m.2 ∧ e.2 ≠ m.1 ∧ e.2 ≠ m.2 := by
      intro m hm
      refine ⟨fun h => hcon ?_, fun h => hcon ?_, fun h => hcon ?_, fun h => hcon ?_⟩ <;>
        exact Finset.mem_biUnion.2 ⟨m, hm, by simp [he, h]⟩
    have heM : e ∉ M := fun h => (hc e h).1 rfl
    have hins : insert e M ∈ NE.powerset.filter isM := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset he hMsub), ?_⟩
      intro p hp q hq hpq
      rw [Finset.mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact absurd rfl hpq
      · exact hc q hq
      · obtain ⟨a, b, c, e⟩ := hc p hp
        exact ⟨Ne.symm a, Ne.symm c, Ne.symm b, Ne.symm e⟩
      · exact hMm p hp q hq hpq
    have := hMmax _ hins
    rw [Finset.card_insert_of_notMem heM] at this
    omega
  have hNEcard : NE.card ≤ 8 * D ^ 2 := by
    refine le_trans (Finset.card_le_card hcover) (le_trans Finset.card_biUnion_le ?_)
    have : ∀ m ∈ M, (NE.filter (fun e => e.1 = m.1) ∪
      NE.filter (fun e => e.1 = m.2) ∪ NE.filter (fun e => e.2 = m.1) ∪
      NE.filter (fun e => e.2 = m.2)).card ≤ 4 * D := by
      intro m hm
      have hm1 : m.1 ∈ s := (Finset.mem_product.1 (Finset.mem_filter.1 (hMsub hm)).1).1
      have hm2 : m.2 ∈ s := (Finset.mem_product.1 (Finset.mem_filter.1 (hMsub hm)).1).2
      refine le_trans (Finset.card_union_le _ _) ?_
      refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) ?_
      have := h1 _ hm1; have := h1 _ hm2; have := h2 _ hm1; have := h2 _ hm2
      omega
    refine le_trans (Finset.sum_le_sum this) ?_
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith
  have hsplit : s ×ˢ s ⊆ ((s ×ˢ s).filter (fun xy => xy.1 = xy.2)) ∪
      ((s ×ˢ s).filter (fun xy => edge s xy.1 xy.2)) ∪ NE := by
    intro e he
    simp only [Finset.mem_union]
    by_cases h1 : e.1 = e.2
    · exact Or.inl (Or.inl (Finset.mem_filter.2 ⟨he, h1⟩))
    · by_cases h2 : face s {e.1, e.2}
      · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨he, h1, h2⟩))
      · exact Or.inr (Finset.mem_filter.2 ⟨he, h1, h2⟩)
  have hdiag : ((s ×ˢ s).filter (fun xy => xy.1 = xy.2)).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn (fun e => e.1)
    · intro e he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at he
      exact he.1.1
    · intro e he e' he' hee
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he he'
      have h' : e.1 = e'.1 := hee
      exact Prod.ext h' (he.2.symm.trans (h'.trans he'.2))
  have hdarts : ((s ×ˢ s).filter (fun xy => edge s xy.1 xy.2)).card = darts s := by
    unfold darts
    convert rfl
  have hcard := Finset.card_le_card hsplit
  rw [Finset.card_product] at hcard
  have hu := Finset.card_union_le (((s ×ˢ s).filter (fun xy => xy.1 = xy.2)) ∪
      ((s ×ˢ s).filter (fun xy => edge s xy.1 xy.2))) NE
  have hu2 := Finset.card_union_le ((s ×ˢ s).filter (fun xy => xy.1 = xy.2))
      ((s ×ˢ s).filter (fun xy => edge s xy.1 xy.2))
  have hD2 : D ^ 2 ≤ (s.card - d - 1) ^ 2 := Nat.pow_le_pow_left hDle 2
  omega

end OMAProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_14380.main) := by
  rintro ⟨h4, -⟩
  obtain ⟨s, hV, hdim, hcard, hdarts⟩ := h4 200 206 21014 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Nat.choose_two_right]) (by norm_num)
  have := OMAProof.key s hV hdim
  rw [hcard, hdarts] at this
  norm_num at this
