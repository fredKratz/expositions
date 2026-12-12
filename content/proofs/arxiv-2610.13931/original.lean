import OMAStatements.S_arxiv_2610_13931

/-!
# Proof of Beshkov's Conjecture (arXiv:2610.13931, Section 2.4)

We prove both parts of the conjecture for all `d ≥ 1`:
1. The explicit `(d, d+1, d+1)` ReLU network `conjecturedNet d` maps both `ℝ^d` and the compact
   contractible box `[-1, 2]^d` onto the boundary `∂T_{d+1}` of the standard `(d+1)`-simplex, which
   is explicitly homeomorphic to `S^d` via radial projection from the barycenter `c = (d+2)⁻¹ · 1`.
2. For any `(d, d, d+1)` ReLU network `net`, choosing a nonzero `α ∈ ker(W₂ᵀ)` and setting
   `v_i = sgn(α_i)` yields a continuous linear projection `π : ℝ^(d+1) → ℝ^d` with `ker(π) = ℝ·v`
   that is injective on the entire output layer `u ↦ ReLU(W₂ u + b₂)`. Hence no subset of the image
   can be homeomorphic to `S^d`, by a self-contained proof of the Borsuk–Ulam theorem (via a
   Freund–Todd fixed-point-free involution proof of combinatorial Tucker's Lemma on `{-N,...,N}^d`).
-/

namespace OMA.P_arxiv_2610_13931

open OMA.S_arxiv_2610_13931

/-! ## Part 1: Explicit image = boundary of `(d+1)`-simplex ≃ₜ `S^d` -/

private def simplexBdy (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  { y | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ 1 ∧ ((∑ i, y i) = 1 ∨ ∃ i, y i = 0) }

private def compactBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 2)

private lemma conjecturedNet_hidden_castSucc {d : ℕ} (x : Fin d → ℝ) (l : Fin d) :
    (conjecturedNet d).hidden x l.castSucc = max 0 (x l) := by
  unfold ReLUNet.hidden conjecturedNet
  simp only [Fin.val_castSucc, ne_of_lt l.isLt, ↓reduceIte, add_zero]
  congr 1
  have hsum : (∑ l' : Fin d, (if (l : ℕ) = (l' : ℕ) then (1 : ℝ) else 0) * x l') = x l := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hne
      have hval : (l : ℕ) ≠ (l' : ℕ) := fun h => hne (Fin.ext h).symm
      simp [hval]
    · intro h; exact (h (Finset.mem_univ l)).elim
  exact hsum

private lemma conjecturedNet_hidden_last {d : ℕ} (x : Fin d → ℝ) :
    (conjecturedNet d).hidden x (Fin.last d) = max 0 (1 - ∑ l : Fin d, x l) := by
  unfold ReLUNet.hidden conjecturedNet
  simp only [Fin.val_last, ↓reduceIte]
  congr 1
  have hsum : (∑ l : Fin d, (if d = (l : ℕ) then (1 : ℝ) else -1) * x l) = -(∑ l : Fin d, x l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hne : d ≠ (l : ℕ) := ne_of_gt l.isLt
    simp [hne]
  rw [hsum]; ring

private lemma conjecturedNet_eval_eq {d : ℕ} (x : Fin d → ℝ) (i : Fin (d + 1)) :
    (conjecturedNet d).eval x i =
      max 0 ((conjecturedNet d).hidden x i + 2 * (1 - ∑ j : Fin (d + 1), (conjecturedNet d).hidden x j)) := by
  unfold ReLUNet.eval
  change max 0 ((∑ j : Fin (d + 1), ((if i = j then (1 : ℝ) else 0) - 2) * (conjecturedNet d).hidden x j) + 2) = _
  congr 1
  have h1 : (∑ j : Fin (d + 1), ((if i = j then (1 : ℝ) else 0) - 2) * (conjecturedNet d).hidden x j) =
      (∑ j : Fin (d + 1), (if i = j then (1 : ℝ) else 0) * (conjecturedNet d).hidden x j) -
      (∑ j : Fin (d + 1), 2 * (conjecturedNet d).hidden x j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ j : Fin (d + 1), (if i = j then (1 : ℝ) else 0) * (conjecturedNet d).hidden x j) =
      (conjecturedNet d).hidden x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [h1, h2, ← Finset.mul_sum]
  ring

private lemma conjecturedNet_hidden_nonneg {d : ℕ} (x : Fin d → ℝ) (j : Fin (d + 1)) :
    0 ≤ (conjecturedNet d).hidden x j :=
  le_max_left _ _

private lemma conjecturedNet_sum_hidden_ge_one {d : ℕ} (x : Fin d → ℝ) :
    1 ≤ ∑ j : Fin (d + 1), (conjecturedNet d).hidden x j := by
  rw [Fin.sum_univ_castSucc, conjecturedNet_hidden_last]
  have h1 : ∑ l : Fin d, x l ≤ ∑ l : Fin d, (conjecturedNet d).hidden x l.castSucc := by
    refine Finset.sum_le_sum fun l _ => ?_
    rw [conjecturedNet_hidden_castSucc]
    exact le_max_right _ _
  have h2 : 1 - ∑ l : Fin d, x l ≤ max 0 (1 - ∑ l : Fin d, x l) := le_max_right _ _
  linarith

private lemma conjecturedNet_eval_mem_simplexBdy {d : ℕ} (x : Fin d → ℝ) :
    (conjecturedNet d).eval x ∈ simplexBdy d := by
  set h := (conjecturedNet d).hidden x
  set S := ∑ j : Fin (d + 1), h j
  set p := (conjecturedNet d).eval x
  have hS : 1 ≤ S := conjecturedNet_sum_hidden_ge_one x
  have hp_eq : ∀ i, p i = max 0 (h i + 2 * (1 - S)) := conjecturedNet_eval_eq x
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => by rw [hp_eq i]; exact le_max_left _ _
  refine ⟨hp_nonneg, ?_, ?_⟩
  · -- ∑ i, p i ≤ 1
    let A := Finset.univ.filter (fun i : Fin (d + 1) => 0 < p i)
    by_cases hA : A = ∅
    · have hzero : ∀ i, p i = 0 := by
        intro i
        have hi : i ∉ A := by simp [hA]
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hp_nonneg i)
      simp [hzero]
    · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      have hcard : (1 : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr hAne
      have hsum_eq : ∑ i : Fin (d + 1), p i = ∑ i ∈ A, (h i + 2 * (1 - S)) := by
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hpos : 0 < p i := (Finset.mem_filter.mp hi).2
          rw [hp_eq i] at hpos ⊢
          exact max_eq_right (le_of_lt (lt_of_le_of_lt (le_refl 0) (by
            rcases max_choice 0 (h i + 2 * (1 - S)) with h0 | h1
            · linarith
            · linarith)))
        · intro i _ hi
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact le_antisymm hi (hp_nonneg i)
      rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hsub_sum : ∑ i ∈ A, h i ≤ S :=
        Finset.sum_le_univ_sum_of_nonneg (conjecturedNet_hidden_nonneg x)
      have hmul : (A.card : ℝ) * (2 * (1 - S)) ≤ 1 * (2 * (1 - S)) :=
        mul_le_mul_of_nonpos_right hcard (by linarith)
      linarith
  · -- ∑ i, p i = 1 ∨ ∃ i, p i = 0
    by_cases hzero : ∃ i, p i = 0
    · exact Or.inr hzero
    · left
      push Not at hzero
      have hp_pos : ∀ i, 0 < p i := fun i => lt_of_le_of_ne (hp_nonneg i) (Ne.symm (hzero i))
      have hh_pos : ∀ i, 0 < h i := by
        intro i
        have hi := hp_pos i
        rw [hp_eq i] at hi
        have hlin : 0 < h i + 2 * (1 - S) := by
          rcases max_choice 0 (h i + 2 * (1 - S)) with h0 | h1 <;> linarith
        linarith
      have hx_eq : ∀ l : Fin d, h l.castSucc = x l := by
        intro l
        have hl := hh_pos l.castSucc
        rw [show h l.castSucc = max 0 (x l) from conjecturedNet_hidden_castSucc x l] at hl ⊢
        rcases max_choice 0 (x l) with h0 | h1 <;> linarith
      have hlast_eq : h (Fin.last d) = 1 - ∑ l : Fin d, x l := by
        have hl := hh_pos (Fin.last d)
        rw [show h (Fin.last d) = max 0 (1 - ∑ l : Fin d, x l) from conjecturedNet_hidden_last x] at hl ⊢
        rcases max_choice 0 (1 - ∑ l : Fin d, x l) with h0 | h1 <;> linarith
      have hS1 : S = 1 := by
        show ∑ j : Fin (d + 1), h j = 1
        rw [Fin.sum_univ_castSucc, hlast_eq]
        simp_rw [hx_eq]
        ring
      have hp_eq_h : ∀ i, p i = h i := by
        intro i
        rw [hp_eq i, hS1]
        simpa using max_eq_right (le_of_lt (hh_pos i))
      simp_rw [hp_eq_h]
      exact hS1

private lemma conjecturedNet_surj_compactBox {d : ℕ} (hd : 1 ≤ d) {y : Fin (d + 1) → ℝ}
    (hy : y ∈ simplexBdy d) :
    ∃ x ∈ compactBox d, (conjecturedNet d).eval x = y := by
  rcases hy with ⟨hy_nonneg, hy_sum_le, hy_bdy⟩
  set σ := ∑ i : Fin (d + 1), y i
  by_cases hσ1 : σ = 1
  · -- Case 1: ∑ y_i = 1
    let x : Fin d → ℝ := fun l => y l.castSucc
    refine ⟨x, ?_, ?_⟩
    · intro l _
      have hle : y l.castSucc ≤ σ := Finset.single_le_sum (fun i _ => hy_nonneg i) (Finset.mem_univ _)
      exact ⟨by linarith [hy_nonneg l.castSucc], by linarith⟩
    · have hsum_x : ∑ l : Fin d, x l = 1 - y (Fin.last d) := by
        have hsplit : σ = (∑ l : Fin d, y l.castSucc) + y (Fin.last d) := Fin.sum_univ_castSucc y
        linarith
      have hh : ∀ j : Fin (d + 1), (conjecturedNet d).hidden x j = y j := by
        intro j
        refine Fin.lastCases ?_ (fun l => ?_) j
        · rw [conjecturedNet_hidden_last, hsum_x]
          have : 1 - (1 - y (Fin.last d)) = y (Fin.last d) := by ring
          rw [this]
          exact max_eq_right (hy_nonneg (Fin.last d))
        · rw [conjecturedNet_hidden_castSucc]
          exact max_eq_right (hy_nonneg l.castSucc)
      funext i
      rw [conjecturedNet_eval_eq]
      simp_rw [hh]
      rw [show (∑ j : Fin (d + 1), y j) = 1 from hσ1]
      simpa using max_eq_right (hy_nonneg i)
  · -- Case 2: σ < 1 and ∃ i, y i = 0
    have hσ_lt : σ < 1 := lt_of_le_of_ne hy_sum_le hσ1
    have hzero_ex : ∃ i, y i = 0 := hy_bdy.resolve_left hσ1
    let J := Finset.univ.filter (fun i : Fin (d + 1) => 0 < y i)
    by_cases hJ : J = ∅
    · -- Subcase 2.0: y = 0
      have hy0 : ∀ i, y i = 0 := by
        intro i
        have hi : i ∉ J := by simp [hJ]
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hy_nonneg i)
      let l₀ : Fin d := ⟨0, hd⟩
      let x : Fin d → ℝ := fun l => if l = l₀ then 2 else 0
      refine ⟨x, ?_, ?_⟩
      · intro l _
        dsimp [x]
        split_ifs <;> constructor <;> norm_num
      · have hS2 : 2 ≤ ∑ j : Fin (d + 1), (conjecturedNet d).hidden x j := by
          have h1 : (conjecturedNet d).hidden x l₀.castSucc = 2 := by
            rw [conjecturedNet_hidden_castSucc]
            simp [x]
          calc (2 : ℝ) = (conjecturedNet d).hidden x l₀.castSucc := h1.symm
            _ ≤ ∑ j : Fin (d + 1), (conjecturedNet d).hidden x j :=
              Finset.single_le_sum (fun j _ => conjecturedNet_hidden_nonneg x j) (Finset.mem_univ _)
        funext i
        rw [conjecturedNet_eval_eq, hy0 i]
        have hi_le : (conjecturedNet d).hidden x i ≤ ∑ j : Fin (d + 1), (conjecturedNet d).hidden x j :=
          Finset.single_le_sum (fun j _ => conjecturedNet_hidden_nonneg x j) (Finset.mem_univ _)
        exact max_eq_left (by linarith)
    · -- Subcase 2.1: J is nonempty
      have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
      set m : ℝ := (J.card : ℝ)
      have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Finset.one_le_card.mpr hJne
      have h2m : 1 ≤ 2 * m - 1 := by linarith
      set t : ℝ := (1 - σ) / (2 * m - 1)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      have hσ_nonneg : 0 ≤ σ := Finset.sum_nonneg fun i _ => hy_nonneg i
      have ht_le : t ≤ 1 - σ := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * m - 1)]
        nlinarith
      have hsumJ : ∑ i ∈ J, y i = σ := by
        dsimp [σ]
        rw [Finset.sum_subset (Finset.subset_univ J)]
        intro i _ hi
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hy_nonneg i)
      have hsum_hstar : ∑ i ∈ J, (y i + 2 * t) = 1 + t := by
        rw [Finset.sum_add_distrib, hsumJ, Finset.sum_const, nsmul_eq_mul]
        have hmul : (2 * m - 1) * t = 1 - σ := mul_div_cancel₀ (1 - σ) (by linarith)
        linarith
      have hsum_ite : ∑ i : Fin (d + 1), (if i ∈ J then y i + 2 * t else 0) = 1 + t := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact hsum_hstar
      have hbound_hstar : ∀ i ∈ J, y i + 2 * t ≤ 2 := by
        intro i _
        have hyle : y i ≤ σ := Finset.single_le_sum (fun j _ => hy_nonneg j) (Finset.mem_univ _)
        linarith
      by_cases hlastJ : Fin.last d ∈ J
      · -- Subcase 2.1b: last ∈ J; pick k₀ : Fin d with k₀.castSucc ∉ J
        obtain ⟨i₀, hi₀⟩ := hzero_ex
        have hi₀_notJ : i₀ ∉ J := by simp [J, hi₀]
        have hi₀_ne_last : i₀ ≠ Fin.last d := fun h => hi₀_notJ (h ▸ hlastJ)
        let k₀ : Fin d := ⟨i₀.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.2) (fun h => hi₀_ne_last (Fin.ext h))⟩
        have hk₀_eq : k₀.castSucc = i₀ := Fin.ext rfl
        have hk₀_notJ : k₀.castSucc ∉ J := hk₀_eq ▸ hi₀_notJ
        let x : Fin d → ℝ := fun l =>
          if l.castSucc ∈ J then y l.castSucc + 2 * t
          else if l = k₀ then -t else 0
        refine ⟨x, ?_, ?_⟩
        · intro l _
          dsimp [x]
          split_ifs with h1 h2
          · exact ⟨by linarith [hy_nonneg l.castSucc], hbound_hstar _ h1⟩
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by norm_num, by norm_num⟩
        · have hh_cast : ∀ l : Fin d, (conjecturedNet d).hidden x l.castSucc =
              if l.castSucc ∈ J then y l.castSucc + 2 * t else 0 := by
            intro l
            rw [conjecturedNet_hidden_castSucc]
            dsimp [x]
            split_ifs with h1 h2
            · exact max_eq_right (by linarith [hy_nonneg l.castSucc])
            · exact max_eq_left (by linarith)
            · simp
          have hsum_x : ∑ l : Fin d, x l = 1 - (y (Fin.last d) + 2 * t) := by
            have hsplit : ∑ l : Fin d, x l =
                (∑ l : Fin d, if l.castSucc ∈ J then y l.castSucc + 2 * t else 0) +
                (∑ l : Fin d, if l = k₀ then -t else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              dsimp [x]
              by_cases h1 : l.castSucc ∈ J
              · have hne : l ≠ k₀ := fun h => hk₀_notJ (h ▸ h1)
                simp [h1, hne]
              · simp [h1]
            have h1 : (∑ l : Fin d, if l.castSucc ∈ J then y l.castSucc + 2 * t else 0) +
                (y (Fin.last d) + 2 * t) = 1 + t := by
              have := Fin.sum_univ_castSucc (fun i : Fin (d + 1) => if i ∈ J then y i + 2 * t else 0)
              rw [if_pos hlastJ] at this
              linarith
            have h2 : ∑ l : Fin d, (if l = k₀ then (-t) else 0) = -t := by simp
            linarith
          have hh_last : (conjecturedNet d).hidden x (Fin.last d) = y (Fin.last d) + 2 * t := by
            rw [conjecturedNet_hidden_last, hsum_x]
            have : 1 - (1 - (y (Fin.last d) + 2 * t)) = y (Fin.last d) + 2 * t := by ring
            rw [this]
            exact max_eq_right (by linarith [hy_nonneg (Fin.last d)])
          have hh_all : ∀ i : Fin (d + 1), (conjecturedNet d).hidden x i =
              if i ∈ J then y i + 2 * t else 0 := by
            intro i
            refine Fin.lastCases ?_ (fun l => hh_cast l) i
            rw [hh_last, if_pos hlastJ]
          have hS : ∑ j : Fin (d + 1), (conjecturedNet d).hidden x j = 1 + t := by
            simp_rw [hh_all]
            exact hsum_ite
          funext i
          rw [conjecturedNet_eval_eq, hS, hh_all i]
          by_cases hiJ : i ∈ J
          · rw [if_pos hiJ]
            have : y i + 2 * t + 2 * (1 - (1 + t)) = y i := by ring
            rw [this]
            exact max_eq_right (hy_nonneg i)
          · rw [if_neg hiJ]
            have hyi : y i = 0 := by
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiJ
              exact le_antisymm hiJ (hy_nonneg i)
            rw [hyi]
            exact max_eq_left (by linarith)
      · -- Subcase 2.1a: last ∉ J
        let x : Fin d → ℝ := fun l =>
          if l.castSucc ∈ J then y l.castSucc + 2 * t else 0
        refine ⟨x, ?_, ?_⟩
        · intro l _
          dsimp [x]
          split_ifs with h1
          · exact ⟨by linarith [hy_nonneg l.castSucc], hbound_hstar _ h1⟩
          · exact ⟨by norm_num, by norm_num⟩
        · have hh_cast : ∀ l : Fin d, (conjecturedNet d).hidden x l.castSucc = x l := by
            intro l
            rw [conjecturedNet_hidden_castSucc]
            dsimp [x]
            split_ifs with h1
            · exact max_eq_right (by linarith [hy_nonneg l.castSucc])
            · simp
          have hsum_x : ∑ l : Fin d, x l = 1 + t := by
            have := Fin.sum_univ_castSucc (fun i : Fin (d + 1) => if i ∈ J then y i + 2 * t else 0)
            rw [if_neg hlastJ, add_zero] at this
            dsimp [x]
            linarith
          have hh_last : (conjecturedNet d).hidden x (Fin.last d) = 0 := by
            rw [conjecturedNet_hidden_last, hsum_x]
            exact max_eq_left (by linarith)
          have hh_all : ∀ i : Fin (d + 1), (conjecturedNet d).hidden x i =
              if i ∈ J then y i + 2 * t else 0 := by
            intro i
            refine Fin.lastCases ?_ (fun l => hh_cast l) i
            rw [hh_last, if_neg hlastJ]
          have hS : ∑ j : Fin (d + 1), (conjecturedNet d).hidden x j = 1 + t := by
            simp_rw [hh_all]
            exact hsum_ite
          funext i
          rw [conjecturedNet_eval_eq, hS, hh_all i]
          by_cases hiJ : i ∈ J
          · rw [if_pos hiJ]
            have : y i + 2 * t + 2 * (1 - (1 + t)) = y i := by ring
            rw [this]
            exact max_eq_right (hy_nonneg i)
          · rw [if_neg hiJ]
            have hyi : y i = 0 := by
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiJ
              exact le_antisymm hiJ (hy_nonneg i)
            rw [hyi]
            exact max_eq_left (by linarith)

private lemma conjecturedNet_range_eq {d : ℕ} (hd : 1 ≤ d) :
    Set.range (conjecturedNet d).eval = simplexBdy d := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact conjecturedNet_eval_mem_simplexBdy x
  · intro hy
    obtain ⟨x, _, hx⟩ := conjecturedNet_surj_compactBox hd hy
    exact ⟨x, hx⟩

private lemma conjecturedNet_image_box_eq {d : ℕ} (hd : 1 ≤ d) :
    (conjecturedNet d).eval '' compactBox d = simplexBdy d := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩; exact conjecturedNet_eval_mem_simplexBdy x
  · intro hy
    obtain ⟨x, hxb, hx⟩ := conjecturedNet_surj_compactBox hd hy
    exact ⟨x, hxb, hx⟩

/-! ## Explicit Radial Homeomorphism `simplexBdy d ≃ₜ Sphere d` -/

private noncomputable def bdyGauge {d : ℕ} (u : Fin (d + 1) → ℝ) : ℝ :=
  max (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => -u i)) (∑ i : Fin (d + 1), u i)

private lemma bdyGauge_pos_of_ne_zero {d : ℕ} {u : Fin (d + 1) → ℝ} (hu : u ≠ 0) :
    0 < bdyGauge u := by
  by_contra hle
  push Not at hle
  have h1 : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => -u i) ≤ 0 :=
    le_trans (le_max_left _ _) hle
  have h2 : ∑ i : Fin (d + 1), u i ≤ 0 :=
    le_trans (le_max_right _ _) hle
  have hnonneg : ∀ i : Fin (d + 1), 0 ≤ u i := by
    intro i
    have := Finset.le_sup' (f := fun i => -u i) (Finset.mem_univ i)
    linarith
  have hsum0 : ∑ i : Fin (d + 1), u i = 0 :=
    le_antisymm h2 (Finset.sum_nonneg fun i _ => hnonneg i)
  have hall0 : ∀ i : Fin (d + 1), u i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hsum0 i (Finset.mem_univ i)
  exact hu (funext hall0)

private lemma bdyGauge_smul_pos {d : ℕ} {r : ℝ} (hr : 0 < r) (u : Fin (d + 1) → ℝ) :
    bdyGauge (r • u) = r * bdyGauge u := by
  unfold bdyGauge
  rw [mul_max_of_nonneg _ _ (le_of_lt hr)]
  congr 1
  · apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      have hle : -u i ≤ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j => -u j) :=
        Finset.le_sup' (f := fun j => -u j) (Finset.mem_univ i)
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ (fun j => -u j)
      rw [hi]
      have hle : -(r * u i) ≤ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j => -(r • u) j) :=
        Finset.le_sup' (f := fun j => -(r • u) j) (Finset.mem_univ i)
      linarith
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp

private lemma bdyGauge_continuous {d : ℕ} : Continuous (@bdyGauge d) := by
  unfold bdyGauge
  refine Continuous.max ?_ (continuous_finsetSum _ fun i _ => continuous_apply i)
  have : ∀ (s : Finset (Fin (d + 1))) (hs : s.Nonempty),
      Continuous (fun u : Fin (d + 1) → ℝ => s.sup' hs (fun i => -u i)) := by
    intro s hs
    refine Finset.Nonempty.cons_induction ?_ ?_ hs
    · intro a
      have hfun : (fun u : Fin (d + 1) → ℝ => ({a} : Finset (Fin (d + 1))).sup'
          (Finset.singleton_nonempty a) (fun i => -u i)) = fun u => -u a := by
        funext u; simp
      rw [hfun]
      exact (continuous_apply a).neg
    · intro a t hna ht ih
      have hfun : (fun u : Fin (d + 1) → ℝ => (t.cons a hna).sup' (Finset.cons_nonempty hna) (fun i => -u i)) =
          fun u => max (-u a) (t.sup' ht (fun i => -u i)) := by
        funext u; exact Finset.sup'_cons (f := fun i => -u i) ht
      rw [hfun]
      exact (continuous_apply a).neg.max ih
  exact this Finset.univ ⟨0, Finset.mem_univ 0⟩

private noncomputable def simplexBdyHomeomorphSphere (d : ℕ) : simplexBdy d ≃ₜ Sphere d := by
  let c0 : ℝ := 1 / ((d : ℝ) + 2)
  have hc0_pos : 0 < c0 := by positivity
  let c : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun _ => c0)
  have hne_c : ∀ y : simplexBdy d, WithLp.toLp 2 y.1 - c ≠ 0 := by
    intro y heq
    have hyc : ∀ i, y.1 i = c0 := by
      intro i
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v.ofLp i) heq
      simpa [c] using sub_eq_zero.mp this
    rcases y.2.2.2 with hsum | ⟨i, hi⟩
    · simp only [hyc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one] at hsum
      have hden : ((d : ℝ) + 2) ≠ 0 := by positivity
      have : ((d : ℝ) + 1) * (1 / ((d : ℝ) + 2)) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      linarith
    · rw [hyc i] at hi
      linarith
  let toFun : simplexBdy d → Sphere d := fun y =>
    ⟨(‖WithLp.toLp 2 y.1 - c‖)⁻¹ • (WithLp.toLp 2 y.1 - c), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne_c y))]⟩
  have hM_pos : ∀ z : Sphere d, 0 < bdyGauge z.1.ofLp := by
    intro z
    refine bdyGauge_pos_of_ne_zero ?_
    intro h0
    have hz1 : ‖z.1‖ = 1 := by have h := z.2; simp only [Metric.mem_sphere, dist_zero_right] at h; exact h
    have hz0 : z.1 = 0 := by
      ext i
      exact congrFun h0 i
    rw [hz0, norm_zero] at hz1
    norm_num at hz1
  let invFun : Sphere d → simplexBdy d := fun z =>
    ⟨fun i => c0 + z.1.ofLp i / (((d : ℝ) + 2) * bdyGauge z.1.ofLp), by
      have hM := hM_pos z
      have hden : 0 < ((d : ℝ) + 2) * bdyGauge z.1.ofLp := by positivity
      have hM_ge_neg : ∀ i, -z.1.ofLp i ≤ bdyGauge z.1.ofLp := fun i =>
        le_trans (Finset.le_sup' (f := fun j => -z.1.ofLp j) (Finset.mem_univ i)) (le_max_left _ _)
      have hM_ge_sum : ∑ i : Fin (d + 1), z.1.ofLp i ≤ bdyGauge z.1.ofLp := le_max_right _ _
      have hnonneg : ∀ i, 0 ≤ c0 + z.1.ofLp i / (((d : ℝ) + 2) * bdyGauge z.1.ofLp) := by
        intro i
        have h1 : c0 + z.1.ofLp i / (((d : ℝ) + 2) * bdyGauge z.1.ofLp) =
            (bdyGauge z.1.ofLp + z.1.ofLp i) / (((d : ℝ) + 2) * bdyGauge z.1.ofLp) := by
          dsimp [c0]; field_simp
        rw [h1]
        exact div_nonneg (by linarith [hM_ge_neg i]) (le_of_lt hden)
      have hsum_eq : (∑ i : Fin (d + 1), (c0 + z.1.ofLp i / (((d : ℝ) + 2) * bdyGauge z.1.ofLp))) =
          (((d : ℝ) + 1) * bdyGauge z.1.ofLp + ∑ i, z.1.ofLp i) / (((d : ℝ) + 2) * bdyGauge z.1.ofLp) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_div]
        dsimp [c0]
        push_cast
        field_simp
      refine ⟨hnonneg, ?_, ?_⟩
      · rw [hsum_eq, div_le_one hden]
        linarith
      · rcases max_choice (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => -z.1.ofLp i))
            (∑ i : Fin (d + 1), z.1.ofLp i) with hmax1 | hmax2
        · right
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ (fun j => -z.1.ofLp j)
          refine ⟨i, ?_⟩
          have hMi : bdyGauge z.1.ofLp = -z.1.ofLp i := by unfold bdyGauge; rw [hmax1, hi]
          have h1 : c0 + z.1.ofLp i / (((d : ℝ) + 2) * bdyGauge z.1.ofLp) =
              (bdyGauge z.1.ofLp + z.1.ofLp i) / (((d : ℝ) + 2) * bdyGauge z.1.ofLp) := by
            dsimp [c0]; field_simp
          change c0 + z.1.ofLp i / (((d : ℝ) + 2) * bdyGauge z.1.ofLp) = 0
          rw [h1, hMi, neg_add_cancel, zero_div]
        · left
          have hMs : bdyGauge z.1.ofLp = ∑ i : Fin (d + 1), z.1.ofLp i := hmax2
          rw [hsum_eq, ← hMs]
          have hnum : ((d : ℝ) + 1) * bdyGauge z.1.ofLp + bdyGauge z.1.ofLp =
              ((d : ℝ) + 2) * bdyGauge z.1.ofLp := by ring
          rw [hnum, div_self (ne_of_gt hden)]⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro y
        apply Subtype.ext
        funext i
        set u : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 y.1 - c
        set r : ℝ := ‖u‖
        have hr_pos : 0 < r := norm_pos_iff.mpr (hne_c y)
        have hu_ofLp : u.ofLp = fun j => y.1 j - c0 := by funext j; simp [u, c]
        -- Compute bdyGauge u.ofLp = c0
        have hMu : bdyGauge u.ofLp = c0 := by
          unfold bdyGauge
          have h1 : Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun j => -u.ofLp j) ≤ c0 := by
            refine Finset.sup'_le _ _ fun j _ => ?_
            rw [hu_ofLp]; linarith [y.2.1 j]
          have h2 : ∑ j : Fin (d + 1), u.ofLp j ≤ c0 := by
            rw [hu_ofLp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            have hc1 : ((d : ℝ) + 1) * c0 + c0 = 1 := by
              dsimp [c0]; field_simp; ring
            push_cast
            linarith [y.2.2.1]
          apply le_antisymm (max_le h1 h2)
          rcases y.2.2.2 with hsum | ⟨j, hj⟩
          · refine le_trans ?_ (le_max_right _ _)
            rw [hu_ofLp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, hsum]
            have hc1 : ((d : ℝ) + 1) * c0 + c0 = 1 := by
              dsimp [c0]; field_simp; ring
            push_cast
            linarith
          · refine le_trans ?_ (le_max_left _ _)
            have hle := Finset.le_sup' (f := fun k => -u.ofLp k) (Finset.mem_univ j)
            have hjval : -u.ofLp j = c0 := by rw [hu_ofLp]; linarith
            linarith
        have hM_scaled : bdyGauge (r⁻¹ • u).ofLp = r⁻¹ * c0 := by
          have hsmul : (r⁻¹ • u).ofLp = r⁻¹ • u.ofLp := rfl
          rw [hsmul, bdyGauge_smul_pos (inv_pos.mpr hr_pos), hMu]
        change c0 + (r⁻¹ • u).ofLp i / (((d : ℝ) + 2) * bdyGauge (r⁻¹ • u).ofLp) = y.1 i
        rw [hM_scaled]
        have hval : (r⁻¹ • u).ofLp i = r⁻¹ * (y.1 i - c0) := by simp [hu_ofLp]
        rw [hval]
        have hden : ((d : ℝ) + 2) * (r⁻¹ * c0) = r⁻¹ := by
          dsimp [c0]; field_simp
        rw [hden, mul_div_cancel_left₀ _ (ne_of_gt (inv_pos.mpr hr_pos))]
        ring
      right_inv := by
        intro z
        apply Subtype.ext
        set lam : ℝ := 1 / (((d : ℝ) + 2) * bdyGauge z.1.ofLp)
        have hlam_pos : 0 < lam := by have := hM_pos z; positivity
        have hdiff : WithLp.toLp 2 (invFun z).1 - c = lam • z.1 := by
          ext i
          simp only [invFun, c, lam, WithLp.ofLp_sub, WithLp.ofLp_smul,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hz1 : ‖z.1‖ = 1 := by have h := z.2; simp only [Metric.mem_sphere, dist_zero_right] at h; exact h
        have hnorm : ‖WithLp.toLp 2 (invFun z).1 - c‖ = lam := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos), hz1, mul_one]
        change (‖WithLp.toLp 2 (invFun z).1 - c‖)⁻¹ • (WithLp.toLp 2 (invFun z).1 - c) = z.1
        rw [hnorm, hdiff, inv_smul_smul₀ (ne_of_gt hlam_pos)]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hsub : Continuous (fun y : simplexBdy d => WithLp.toLp 2 y.1 - c) :=
          ((PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp continuous_subtype_val).sub
            continuous_const
        exact (hsub.norm.inv₀ fun y => norm_ne_zero_iff.mpr (hne_c y)).smul hsub
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun i => continuous_const.add ?_
        have hofLp : Continuous (fun z : Sphere d => z.1.ofLp) :=
          (PiLp.continuous_ofLp 2 (fun _ : Fin (d + 1) => ℝ)).comp continuous_subtype_val
        refine ((continuous_apply i).comp hofLp).div ?_ ?_
        · exact continuous_const.mul (bdyGauge_continuous.comp hofLp)
        · intro z; have := hM_pos z; positivity }

theorem part1_result (d : ℕ) (hd : 1 ≤ d) :
    Nonempty (Set.range (conjecturedNet d).eval ≃ₜ Sphere d) ∧
    ∃ X : Set (Fin d → ℝ), IsCompact X ∧ ContractibleSpace X ∧
      Nonempty (((conjecturedNet d).eval '' X) ≃ₜ Sphere d) := by
  have he1 : Set.range (conjecturedNet d).eval ≃ₜ Sphere d :=
    (Homeomorph.setCongr (conjecturedNet_range_eq hd)).trans (simplexBdyHomeomorphSphere d)
  have he2 : ((conjecturedNet d).eval '' compactBox d) ≃ₜ Sphere d :=
    (Homeomorph.setCongr (conjecturedNet_image_box_eq hd)).trans (simplexBdyHomeomorphSphere d)
  have hcomp : IsCompact (compactBox d) := isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ (compactBox d) := convex_pi fun _ _ => convex_Icc (-1 : ℝ) 2
  have hne : (compactBox d).Nonempty := ⟨fun _ => 0, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have hcontr : ContractibleSpace (compactBox d) := hconv.contractibleSpace hne
  exact ⟨⟨he1⟩, compactBox d, hcomp, hcontr, ⟨he2⟩⟩

/-! ## Combinatorial Parity Lemma -/

private lemma even_card_of_involutive_ne_aux {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α) (f : α → α),
      s.card = n →
      (∀ a ∈ s, f a ∈ s) →
      (∀ a ∈ s, f (f a) = a) →
      (∀ a ∈ s, f a ≠ a) →
      Even s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s f hcard hmem hinv hne
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hfa : f a ∈ s := hmem a ha
      have hne_a : f a ≠ a := hne a ha
      let s' := (s.erase a).erase (f a)
      have hfa_in : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa_in
        have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      have hlt : s'.card < n := by omega
      have hmem' : ∀ b ∈ s', f b ∈ s' := by
        intro b hb
        have hb1 : b ≠ f a := (Finset.mem_erase.mp hb).1
        have hb2 : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        have hbs : b ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem b hbs⟩⟩
        · intro heq
          apply hb2
          have := congrArg f heq
          rw [hinv b hbs, hinv a ha] at this
          exact this
        · intro heq
          apply hb1
          have := congrArg f heq
          rw [hinv b hbs] at this
          exact this
      have hinv' : ∀ b ∈ s', f (f b) = b := fun b hb =>
        hinv b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
      have hne' : ∀ b ∈ s', f b ≠ b := fun b hb =>
        hne b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
      have hev := ih s'.card hlt s' f rfl hmem' hinv' hne'
      rw [← hcard']
      exact hev.add even_two

private lemma even_card_of_involutive_ne {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hinv : Function.Involutive f) (hne : ∀ a, f a ≠ a) :
    Even (Fintype.card α) := by
  simpa [Finset.card_univ] using
    even_card_of_involutive_ne_aux (Finset.univ : Finset α).card Finset.univ f rfl
      (fun _ _ => Finset.mem_univ _) (fun a _ => hinv a) (fun a _ => hne a)

/-! ## Helper operations on lists -/

private def swapAdj {α : Type*} : ℕ → List α → List α
  | 0, a :: b :: t => b :: a :: t
  | j + 1, a :: t => a :: swapAdj j t
  | _, l => l

private lemma swapAdj_length {α : Type*} : ∀ (j : ℕ) (l : List α), (swapAdj j l).length = l.length
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | j + 1, _ :: t => by simp [swapAdj, swapAdj_length j t]

private lemma swapAdj_involutive {α : Type*} :
    ∀ (j : ℕ) (l : List α), swapAdj j (swapAdj j l) = l
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | j + 1, _ :: t => by simp [swapAdj, swapAdj_involutive j t]

private lemma swapAdj_perm {α : Type*} : ∀ (j : ℕ) (l : List α), (swapAdj j l).Perm l
  | 0, [] => List.Perm.refl _
  | 0, [_] => List.Perm.refl _
  | 0, _ :: _ :: _ => List.Perm.swap _ _ _
  | _ + 1, [] => List.Perm.refl _
  | j + 1, _ :: t => List.Perm.cons _ (swapAdj_perm j t)

private lemma swapAdj_nodup {α : Type*} {j : ℕ} {l : List α} (h : l.Nodup) :
    (swapAdj j l).Nodup :=
  (swapAdj_perm j l).nodup_iff.mpr h

private lemma swapAdj_mem {α : Type*} {j : ℕ} {l : List α} {x : α} :
    x ∈ swapAdj j l ↔ x ∈ l :=
  (swapAdj_perm j l).mem_iff

private lemma swapAdj_ne_self {α : Type*} :
    ∀ (j : ℕ) (l : List α), l.Nodup → j + 1 < l.length → swapAdj j l ≠ l
  | 0, a :: b :: t, hnd, _ => by
    intro heq
    have hab : b = a := (List.cons.inj heq).1
    have hnot : a ∉ b :: t := (List.nodup_cons.mp hnd).1
    exact hnot (by simp [hab])
  | j + 1, a :: t, hnd, hlt => by
    intro heq
    have htl : swapAdj j t = t := (List.cons.inj heq).2
    exact swapAdj_ne_self j t (List.nodup_cons.mp hnd).2 (by simpa using hlt) htl
  | 0, [], _, hlt => by simp at hlt
  | 0, [_], _, hlt => by simp at hlt
  | _ + 1, [], _, hlt => by simp at hlt

private lemma swapAdj_take_mem {α : Type*} :
    ∀ (j r : ℕ) (l : List α) (x : α), r ≠ j + 1 →
      (x ∈ (swapAdj j l).take r ↔ x ∈ l.take r)
  | 0, 0, _, _, _ => by simp
  | 0, 1, _, _, hne => (hne rfl).elim
  | 0, r + 2, a :: b :: t, x, _ => by
    simp [swapAdj, List.take_succ_cons]
    tauto
  | 0, _ + 2, [], _, _ => by simp [swapAdj]
  | 0, _ + 2, [_], _, _ => by simp [swapAdj]
  | _ + 1, 0, _, _, _ => by simp
  | _ + 1, _ + 1, [], _, _ => by simp [swapAdj]
  | j + 1, r + 1, a :: t, x, hne => by
    simp only [swapAdj, List.take_succ_cons, List.mem_cons]
    have hne' : r ≠ j + 1 := fun h => hne (by omega)
    rw [swapAdj_take_mem j r t x hne']

private def rotLeft {α : Type*} : List α → List α
  | [] => []
  | a :: t => t ++ [a]

private def rotRight {α : Type*} (l : List α) : List α :=
  if h : l = [] then [] else l.getLast h :: l.dropLast

private lemma dropLast_append_single {α : Type*} : ∀ (t : List α) (a : α), (t ++ [a]).dropLast = t
  | [], _ => rfl
  | b :: bs, a => by
    cases bs with
    | nil => rfl
    | cons c cs =>
      change b :: ((c :: cs) ++ [a]).dropLast = b :: c :: cs
      rw [dropLast_append_single (c :: cs) a]

private lemma rotLeft_rotRight {α : Type*} : ∀ (l : List α), rotLeft (rotRight l) = l
  | [] => rfl
  | a :: t => by
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    simp only [rotRight, dif_neg hne, rotLeft]
    exact List.dropLast_append_getLast hne

private lemma rotRight_rotLeft {α : Type*} : ∀ (l : List α), rotRight (rotLeft l) = l
  | [] => rfl
  | a :: t => by
    have hne : t ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil t (List.cons_ne_nil a [])
    simp only [rotLeft, rotRight, dif_neg hne, List.getLast_append_singleton, dropLast_append_single]

private lemma rotLeft_perm {α : Type*} : ∀ (l : List α), (rotLeft l).Perm l
  | [] => List.Perm.refl _
  | a :: t => by simp [rotLeft, List.perm_append_singleton]

private lemma rotRight_perm {α : Type*} (l : List α) : (rotRight l).Perm l := by
  have h := rotLeft_perm (rotRight l)
  rw [rotLeft_rotRight] at h
  exact h.symm

/-! ## Labels, Signs, and Simplices on `{-N, ..., N}^d` -/

private def negLabel {d : ℕ} (l : Fin d × Bool) : Fin d × Bool := (l.1, !l.2)

private lemma negLabel_involutive {d : ℕ} : Function.Involutive (@negLabel d) := by
  intro ⟨i, b⟩; cases b <;> rfl

private lemma negLabel_ne {d : ℕ} (l : Fin d × Bool) : negLabel l ≠ l := by
  rcases l with ⟨i, b⟩; cases b <;> simp [negLabel]

private def sgnInt : Option Bool → ℤ
  | none => 0
  | some true => 1
  | some false => -1

private def negSign {d : ℕ} (s : Fin d → Option Bool) : Fin d → Option Bool :=
  fun i => (s i).map (!·)

private lemma sgnInt_negSign {d : ℕ} (s : Fin d → Option Bool) (i : Fin d) :
    sgnInt (negSign s i) = -sgnInt (s i) := by
  unfold negSign sgnInt
  cases s i with
  | none => rfl
  | some b => cases b <;> rfl

private lemma negSign_involutive {d : ℕ} : Function.Involutive (@negSign d) := by
  intro s
  funext i
  unfold negSign
  cases s i with
  | none => rfl
  | some b => cases b <;> rfl

private def signLabels {d : ℕ} (s : Fin d → Option Bool) : Finset (Fin d × Bool) :=
  Finset.univ.filter (fun l => s l.1 = some l.2)

private lemma mem_signLabels {d : ℕ} {s : Fin d → Option Bool} {l : Fin d × Bool} :
    l ∈ signLabels s ↔ s l.1 = some l.2 := by
  simp [signLabels]

private lemma card_signLabels {d : ℕ} (s : Fin d → Option Bool) :
    (signLabels s).card = (Finset.univ.filter (fun i : Fin d => (s i).isSome)).card := by
  refine Finset.card_bij (fun l _ => l.1) ?_ ?_ ?_
  · intro l hl
    rw [mem_signLabels] at hl
    simp [hl]
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [mem_signLabels] at hl₁ hl₂
    rcases l₁ with ⟨i₁, b₁⟩
    rcases l₂ with ⟨i₂, b₂⟩
    dsimp at heq
    subst heq
    rw [hl₁] at hl₂
    cases hl₂
    rfl
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h : s i with
    | none => simp [h] at hi
    | some b => exact ⟨(i, b), by simp [signLabels, h], rfl⟩

private lemma signLabels_negSign {d : ℕ} (s : Fin d → Option Bool) :
    signLabels (negSign s) = (signLabels s).image negLabel := by
  ext ⟨i, b⟩
  simp only [mem_signLabels, Finset.mem_image, negLabel, negSign]
  constructor
  · intro h
    cases hs : s i with
    | none => simp [hs] at h
    | some b' =>
      simp only [hs, Option.map_some, Option.some.injEq] at h
      exact ⟨(i, b'), hs, Prod.ext rfl h⟩
  · rintro ⟨⟨i', b'⟩, hs, heq⟩
    have hi : i' = i := congrArg Prod.fst heq
    have hb : (!b') = b := congrArg Prod.snd heq
    subst hi
    dsimp at hs
    rw [hs, Option.map_some, hb]

private structure Simplex (d N : ℕ) where
  v0 : Fin d → ℤ
  s : Fin d → Option Bool
  π : List (Fin d)
  nodup : π.Nodup
  supp : ∀ i, i ∈ π ↔ (s i).isSome
  zero_off : ∀ i, s i = none → v0 i = 0
  in_box : ∀ i, s i ≠ none → 0 ≤ sgnInt (s i) * v0 i ∧ sgnInt (s i) * v0 i ≤ (N : ℤ) - 1

private lemma Simplex.ext' {d N : ℕ} {σ₁ σ₂ : Simplex d N}
    (hv : σ₁.v0 = σ₂.v0) (hs : σ₁.s = σ₂.s) (hπ : σ₁.π = σ₂.π) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂; simp only [Simplex.mk.injEq]; exact ⟨hv, hs, hπ⟩

private lemma Simplex.abs_v0_le {d N : ℕ} (σ : Simplex d N) (i : Fin d) :
    |σ.v0 i| ≤ (N : ℤ) := by
  cases hs : σ.s i with
  | none =>
    rw [σ.zero_off i hs]
    simp
  | some b =>
    have hb := σ.in_box i (by simp [hs])
    rw [hs] at hb
    rw [abs_le]
    cases b <;> simp only [sgnInt] at hb <;> omega

private lemma Simplex.card_signLabels_eq_length {d N : ℕ} (σ : Simplex d N) :
    (signLabels σ.s).card = σ.π.length := by
  rw [card_signLabels]
  have h1 : σ.π.toFinset = Finset.univ.filter (fun i : Fin d => (σ.s i).isSome) := by
    ext i
    simp [σ.supp i]
  rw [← h1, List.toFinset_card_of_nodup σ.nodup]

private lemma Simplex.length_le {d N : ℕ} (σ : Simplex d N) : σ.π.length ≤ d := by
  rw [← σ.card_signLabels_eq_length, card_signLabels]
  calc (Finset.univ.filter (fun i : Fin d => (σ.s i).isSome)).card
      ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = d := by simp

private instance instFiniteSimplex (d N : ℕ) : Finite (Simplex d N) := by
  let enc : Simplex d N →
      (Fin d → Set.Icc (-(N : ℤ)) (N : ℤ)) ×
      (Fin d → Option Bool) ×
      (Fin d → Option (Fin d)) :=
    fun σ =>
      (fun i => ⟨σ.v0 i, abs_le.mp (σ.abs_v0_le i)⟩,
       σ.s,
       fun k => if h : k.1 < σ.π.length then some (σ.π[k.1]'h) else none)
  refine Finite.of_injective enc ?_
  intro σ₁ σ₂ h
  have hv : σ₁.v0 = σ₂.v0 := funext fun i => congrArg (fun p => (p.1 i).1) h
  have hs : σ₁.s = σ₂.s := congrArg (fun p => p.2.1) h
  have hlen : σ₁.π.length = σ₂.π.length := by
    rw [← σ₁.card_signLabels_eq_length, ← σ₂.card_signLabels_eq_length, hs]
  have hπ : σ₁.π = σ₂.π := by
    refine List.ext_getElem hlen fun n hn₁ hn₂ => ?_
    have hnd : n < d := lt_of_lt_of_le hn₁ σ₁.length_le
    have hkn := congrArg (fun p => p.2.2 ⟨n, hnd⟩) h
    dsimp [enc] at hkn
    rw [dif_pos hn₁, dif_pos hn₂] at hkn
    exact Option.some.inj hkn
  exact Simplex.ext' hv hs hπ

private def Simplex.vert {d N : ℕ} (σ : Simplex d N) (r : ℕ) : Fin d → ℤ :=
  fun i => σ.v0 i + if i ∈ σ.π.take r then sgnInt (σ.s i) else 0

private lemma Simplex.vert_in_box {d N : ℕ} (σ : Simplex d N) (r : ℕ) (i : Fin d) :
    |σ.vert r i| ≤ (N : ℤ) := by
  unfold Simplex.vert
  cases hs : σ.s i with
  | none =>
    have h0 := σ.zero_off i hs
    simp [h0, sgnInt]
  | some b =>
    have hb := σ.in_box i (by simp [hs])
    rw [hs] at hb
    rw [abs_le]
    split_ifs <;> cases b <;> simp only [sgnInt] at hb ⊢ <;> omega

private lemma Simplex.vert_diff_le_one {d N : ℕ} (σ : Simplex d N) (r₁ r₂ : ℕ) (i : Fin d) :
    |σ.vert r₁ i - σ.vert r₂ i| ≤ 1 := by
  unfold Simplex.vert
  rw [abs_le]
  cases hs : σ.s i with
  | none =>
    simp only [sgnInt, ite_self, add_zero, sub_self]
    omega
  | some b =>
    cases b <;> dsimp only [sgnInt] <;> split_ifs <;> omega

private def Simplex.labels {d N : ℕ} (lam : (Fin d → ℤ) → Fin d × Bool)
    (σ : Simplex d N) : Finset (Fin d × Bool) :=
  (Finset.range (σ.π.length + 1)).image (fun r => lam (σ.vert r))

private def Simplex.facetLabels {d N : ℕ} (lam : (Fin d → ℤ) → Fin d × Bool)
    (σ : Simplex d N) (j : ℕ) : Finset (Fin d × Bool) :=
  ((Finset.range (σ.π.length + 1)).erase j).image (fun r => lam (σ.vert r))

private def originSimplex (d N : ℕ) : Simplex d N where
  v0 := fun _ => 0
  s := fun _ => none
  π := []
  nodup := List.nodup_nil
  supp := by intro i; simp
  zero_off := by intro i _; rfl
  in_box := by intro i h; exact (h rfl).elim

private lemma eq_origin_of_length_zero {d N : ℕ} {σ : Simplex d N} (h : σ.π.length = 0) :
    σ = originSimplex d N := by
  have hπ : σ.π = [] := List.eq_nil_of_length_eq_zero h
  have hs : σ.s = fun _ => none := by
    funext i
    have hi : i ∉ σ.π := by simp [hπ]
    have := mt (σ.supp i).mpr hi
    simpa [Option.isSome_iff_ne_none] using this
  have hv : σ.v0 = fun _ => 0 := by
    funext i
    exact σ.zero_off i (congrFun hs i)
  exact Simplex.ext' hv hs hπ

/-! ## Valid Doors and Within-Simplex Door Count -/

private def IsValidDoor {d N : ℕ} (lam : (Fin d → ℤ) → Fin d × Bool)
    (p : Simplex d N × Option ℕ) : Prop :=
  match p.2 with
  | none => signLabels p.1.s ⊆ p.1.labels lam ∧ (p.1.labels lam).card = p.1.π.length + 1
  | some j => j ≤ p.1.π.length ∧ 1 ≤ p.1.π.length ∧ p.1.facetLabels lam j = signLabels p.1.s

private lemma exists_unique_dup_of_surj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {B : Finset β} {f : α → β}
    (himg : A.image f = B) (hcard : A.card = B.card + 1) :
    (A.filter (fun a => (A.erase a).image f = B)).card = 2 := by
  have hnotinj : ¬ Set.InjOn f A := by
    intro hinj
    have := Finset.card_image_of_injOn hinj
    rw [himg] at this
    omega
  rw [Set.InjOn] at hnotinj
  push Not at hnotinj
  obtain ⟨a₁, ha₁, a₂, ha₂, hfa, hne⟩ := hnotinj
  have hsub : A.filter (fun a => (A.erase a).image f = B) = {a₁, a₂} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hfa_eq⟩
      by_contra hnot
      push Not at hnot
      have ha₁' : a₁ ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hnot.1, ha₁⟩
      have ha₂' : a₂ ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hnot.2, ha₂⟩
      have hcard_er : (A.erase a).card = B.card := by
        have := Finset.card_erase_add_one ha
        omega
      have hinj_er : Set.InjOn f (A.erase a) :=
        Finset.injOn_of_card_image_eq (by rw [hfa_eq, hcard_er])
      exact hne (hinj_er ha₁' ha₂' hfa)
    · rintro (rfl | rfl)
      · refine ⟨ha₁, ?_⟩
        refine Finset.Subset.antisymm ?_ ?_
        · rw [← himg]; exact Finset.image_subset_image (Finset.erase_subset _ _)
        · intro b hb
          rw [← himg] at hb
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
          by_cases hxa : x = a
          · subst hxa
            exact Finset.mem_image.mpr ⟨a₂, Finset.mem_erase.mpr ⟨Ne.symm hne, ha₂⟩, hfa.symm⟩
          · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩, rfl⟩
      · refine ⟨ha₂, ?_⟩
        refine Finset.Subset.antisymm ?_ ?_
        · rw [← himg]; exact Finset.image_subset_image (Finset.erase_subset _ _)
        · intro b hb
          rw [← himg] at hb
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
          by_cases hxa : x = a
          · subst hxa
            exact Finset.mem_image.mpr ⟨a₁, Finset.mem_erase.mpr ⟨hne, ha₁⟩, hfa⟩
          · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩, rfl⟩
  rw [hsub, Finset.card_pair hne]

private lemma exists_unique_extra_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {B : Finset β} {f : α → β}
    (hsub : B ⊆ A.image f) (hcardA : A.card = B.card + 1) (hcardImg : (A.image f).card = A.card) :
    (A.filter (fun a => (A.erase a).image f = B)).card = 1 := by
  have hinj : Set.InjOn f A := Finset.injOn_of_card_image_eq hcardImg
  have hdiff : (A.image f \ B).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcardImg, hcardA]
    omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hdiff
  have hm_mem : m ∈ A.image f \ B := by rw [hm]; exact Finset.mem_singleton_self m
  have hm_img : m ∈ A.image f := (Finset.mem_sdiff.mp hm_mem).1
  have hm_notB : m ∉ B := (Finset.mem_sdiff.mp hm_mem).2
  obtain ⟨a₀, ha₀, hfa₀⟩ := Finset.mem_image.mp hm_img
  have heq : A.filter (fun a => (A.erase a).image f = B) = {a₀} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hfeq⟩
      by_contra hne
      have ha₀_in : a₀ ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, ha₀⟩
      have : m ∈ (A.erase a).image f := Finset.mem_image.mpr ⟨a₀, ha₀_in, hfa₀⟩
      rw [hfeq] at this
      exact hm_notB this
    · rintro rfl
      refine ⟨ha₀, ?_⟩
      ext b
      constructor
      · intro hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
        have hfx_img : f x ∈ A.image f := Finset.mem_image.mpr ⟨x, hxA, rfl⟩
        by_contra hnotB
        have : f x ∈ A.image f \ B := Finset.mem_sdiff.mpr ⟨hfx_img, hnotB⟩
        rw [hm, Finset.mem_singleton] at this
        exact hxa (hinj hxA ha₀ (this.trans hfa₀.symm))
      · intro hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hsub hb)
        have hxa : x ≠ a := by
          rintro rfl
          rw [hfa₀] at hb
          exact hm_notB hb
        exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩, rfl⟩
  rw [heq, Finset.card_singleton]

private lemma card_valid_doors_simplex {d N : ℕ} (lam : (Fin d → ℤ) → Fin d × Bool)
    (σ : Simplex d N) :
    letI := Classical.decPred (fun o : Option (Fin (σ.π.length + 1)) => IsValidDoor lam (σ, o.map Fin.val))
    let doors := (Finset.univ : Finset (Option (Fin (σ.π.length + 1)))).filter
      (fun o => IsValidDoor lam (σ, o.map Fin.val))
    (σ = originSimplex d N → doors.card = 1) ∧
    (σ ≠ originSimplex d N → doors.card = 0 ∨ doors.card = 2) := by
  classical
  intro doors
  let facetDoors := (Finset.range (σ.π.length + 1)).filter
    (fun j => 1 ≤ σ.π.length ∧ σ.facetLabels lam j = signLabels σ.s)
  have hcount : doors.card =
      (if signLabels σ.s ⊆ σ.labels lam ∧ (σ.labels lam).card = σ.π.length + 1 then 1 else 0) +
      facetDoors.card := by
    let upSet : Finset (Option (Fin (σ.π.length + 1))) :=
      if signLabels σ.s ⊆ σ.labels lam ∧ (σ.labels lam).card = σ.π.length + 1 then {none} else ∅
    let facSet : Finset (Option (Fin (σ.π.length + 1))) :=
      ((Finset.univ : Finset (Fin (σ.π.length + 1))).filter
        (fun j => 1 ≤ σ.π.length ∧ σ.facetLabels lam j.1 = signLabels σ.s)).image some
    have h1 : doors = upSet ∪ facSet := by
      ext o
      simp only [doors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases o with
      | none =>
        change IsValidDoor lam (σ, none) ↔ none ∈ upSet ∨ none ∈ facSet
        have hnotf : none ∉ facSet := by simp [facSet]
        simp only [hnotf, or_false, upSet, IsValidDoor]
        split_ifs with h <;> simp [h]
      | some j =>
        have hj : j.1 ≤ σ.π.length := Nat.lt_succ_iff.mp j.2
        change IsValidDoor lam (σ, some j.1) ↔ some j ∈ upSet ∨ some j ∈ facSet
        have hnotu : some j ∉ upSet := by dsimp [upSet]; split_ifs <;> simp
        simp only [hnotu, false_or, facSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Option.some.injEq, exists_eq_right, IsValidDoor, hj, true_and]
    have hdisj : Disjoint upSet facSet := by
      rw [Finset.disjoint_left]
      intro o ho₁ ho₂
      dsimp [upSet] at ho₁
      split_ifs at ho₁
      · simp only [Finset.mem_singleton] at ho₁
        subst ho₁
        simp [facSet] at ho₂
      · simp at ho₁
    rw [h1, Finset.card_union_of_disjoint hdisj]
    congr 1
    · dsimp [upSet]; split_ifs <;> simp
    · dsimp [facSet]
      rw [Finset.card_image_of_injective _ (Option.some_injective _)]
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, hj⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro j hj
        simp only [facetDoors, Finset.mem_filter, Finset.mem_range] at hj
        exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩
  constructor
  · intro hσ
    subst hσ
    have hlab : (originSimplex d N).labels lam = {lam (fun _ => 0)} := by
      unfold Simplex.labels originSimplex
      simp only [List.length_nil, zero_add, Finset.range_one, Finset.image_singleton]
      rfl
    have hsign : signLabels (originSimplex d N).s = ∅ := by
      ext l; simp [signLabels, originSimplex]
    have hfd : facetDoors = ∅ := by
      ext j; simp [facetDoors, originSimplex]
    rw [hcount, hfd, Finset.card_empty, add_zero, hsign, hlab]
    simp [originSimplex]
  · intro hne
    have hlen_pos : 1 ≤ σ.π.length := by
      by_contra h0
      exact hne (eq_origin_of_length_zero (by omega))
    have hfd_eq : facetDoors =
        (Finset.range (σ.π.length + 1)).filter
          (fun j => σ.facetLabels lam j = signLabels σ.s) := by
      ext j; simp [facetDoors, hlen_pos]
    by_cases hsub : signLabels σ.s ⊆ σ.labels lam
    · have hcard_le : (σ.labels lam).card ≤ σ.π.length + 1 := by
        simpa [Simplex.labels] using Finset.card_image_le (s := Finset.range (σ.π.length + 1))
      have hcard_ge : σ.π.length ≤ (σ.labels lam).card := by
        rw [← σ.card_signLabels_eq_length]
        exact Finset.card_le_card hsub
      by_cases heq_card : (σ.labels lam).card = σ.π.length + 1
      · right
        rw [hcount, if_pos ⟨hsub, heq_card⟩, hfd_eq]
        have h1 := exists_unique_extra_of_inj
          (A := Finset.range (σ.π.length + 1)) (B := signLabels σ.s)
          (f := fun r => lam (σ.vert r)) hsub
          (by rw [Finset.card_range, σ.card_signLabels_eq_length])
          (by rw [Finset.card_range]; exact heq_card)
        change 1 + ((Finset.range (σ.π.length + 1)).filter
          (fun j => ((Finset.range (σ.π.length + 1)).erase j).image (fun r => lam (σ.vert r)) =
            signLabels σ.s)).card = 2
        omega
      · right
        have hcard_eq : (σ.labels lam).card = σ.π.length := by omega
        have himg_eq : σ.labels lam = signLabels σ.s := by
          refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
          rw [σ.card_signLabels_eq_length, hcard_eq]
        rw [hcount, if_neg (by tauto), zero_add, hfd_eq]
        exact exists_unique_dup_of_surj
          (A := Finset.range (σ.π.length + 1)) (B := signLabels σ.s)
          (f := fun r => lam (σ.vert r)) himg_eq
          (by rw [Finset.card_range, σ.card_signLabels_eq_length])
    · left
      rw [hcount, if_neg (fun h => hsub h.1), zero_add]
      have hfd_empty : facetDoors = ∅ := by
        ext j
        simp only [facetDoors, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, hfeq⟩
        apply hsub
        rw [← hfeq]
        exact Finset.image_subset_image (Finset.erase_subset _ _)
      rw [hfd_empty, Finset.card_empty]

/-! ## The 5-Case Cross-Simplex Steps -/

private lemma extra_label_of_up {d N : ℕ} (lam : (Fin d → ℤ) → Fin d × Bool)
    (σ : Simplex d N)
    (hup : signLabels σ.s ⊆ σ.labels lam ∧ (σ.labels lam).card = σ.π.length + 1) :
    ∃! m : Fin d × Bool, m ∈ σ.labels lam \ signLabels σ.s := by
  have hcard : (σ.labels lam \ signLabels σ.s).card = 1 := by
    rw [Finset.card_sdiff_of_subset hup.1, hup.2, σ.card_signLabels_eq_length]
    omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
  refine ⟨m, by rw [hm]; exact Finset.mem_singleton_self m, ?_⟩
  intro y hy
  rw [hm, Finset.mem_singleton] at hy
  exact hy

private lemma extra_coord_not_mem {d N : ℕ} (lam : (Fin d → ℤ) → Fin d × Bool)
    (hno : ∀ u w : Fin d → ℤ, (∀ i, |u i| ≤ (N : ℤ)) → (∀ i, |w i| ≤ (N : ℤ)) →
      (∀ i, |u i - w i| ≤ 1) → lam u ≠ negLabel (lam w))
    (σ : Simplex d N)
    (hsub : signLabels σ.s ⊆ σ.labels lam)
    {m : Fin d × Bool} (hm : m ∈ σ.labels lam \ signLabels σ.s) :
    σ.s m.1 = none := by
  have hm_lab : m ∈ σ.labels lam := (Finset.mem_sdiff.mp hm).1
  have hm_not : m ∉ signLabels σ.s := (Finset.mem_sdiff.mp hm).2
  cases hs : σ.s m.1 with
  | none => rfl
  | some b =>
    exfalso
    by_cases hb : b = m.2
    · subst hb
      exact hm_not (mem_signLabels.mpr hs)
    · have hb' : b = !m.2 := by cases b <;> cases hm2 : m.2 <;> simp_all
      have hneg_mem : negLabel m ∈ signLabels σ.s := by
        rw [mem_signLabels]
        simp [negLabel, hs, hb']
      have hneg_lab : negLabel m ∈ σ.labels lam := hsub hneg_mem
      obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hm_lab
      obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hneg_lab
      have hcontra := hno (σ.vert r₁) (σ.vert r₂)
        (σ.vert_in_box r₁) (σ.vert_in_box r₂) (σ.vert_diff_le_one r₁ r₂)
      rw [hr₁, hr₂, negLabel_involutive] at hcontra
      exact hcontra rfl

private def stepUp {d N : ℕ} (hN : 1 ≤ N) (σ : Simplex d N) (m : Fin d × Bool)
    (hnone : σ.s m.1 = none) : Simplex d N where
  v0 := σ.v0
  s := Function.update σ.s m.1 (some m.2)
  π := σ.π ++ [m.1]
  nodup := by
    rw [List.nodup_append]
    refine ⟨σ.nodup, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    intro heq
    have hx' : m.1 ∈ σ.π := (heq.trans hy) ▸ hx
    have := (σ.supp m.1).mp hx'
    simp [hnone] at this
  supp := by
    intro i
    by_cases hi : i = m.1
    · subst hi; simp
    · simp [hi, σ.supp i]
  zero_off := by
    intro i hi
    by_cases him : i = m.1
    · subst him; simp at hi
    · rw [Function.update_of_ne him] at hi
      exact σ.zero_off i hi
  in_box := by
    intro i hi
    by_cases him : i = m.1
    · subst him
      rw [σ.zero_off m.1 hnone]
      simp only [mul_zero, le_refl, true_and]
      omega
    · rw [Function.update_of_ne him] at hi ⊢
      exact σ.in_box i hi

private def stepDown {d N : ℕ} (σ : Simplex d N) (hlen : 1 ≤ σ.π.length)
    (hzero : σ.v0 (σ.π.getLast (List.ne_nil_of_length_pos hlen)) = 0) : Simplex d N :=
  let a := σ.π.getLast (List.ne_nil_of_length_pos hlen)
  { v0 := σ.v0
    s := Function.update σ.s a none
    π := σ.π.dropLast
    nodup := σ.nodup.sublist (List.dropLast_sublist σ.π)
    supp := by
      intro i
      have hne : σ.π ≠ [] := List.ne_nil_of_length_pos hlen
      by_cases hi : i = a
      · rw [hi]
        simp only [Function.update_self, Option.isSome_none, Bool.false_eq_true, iff_false]
        have hsplit := (List.dropLast_append_getLast hne).symm
        have hnd := σ.nodup
        rw [hsplit, List.nodup_append] at hnd
        intro hmem
        exact hnd.2.2 a hmem a (List.mem_singleton_self a) rfl
      · rw [Function.update_of_ne hi, ← σ.supp i]
        have hsplit := (List.dropLast_append_getLast hne).symm
        constructor
        · intro h; exact (List.dropLast_sublist σ.π).subset h
        · intro h
          rw [hsplit, List.mem_append, List.mem_singleton] at h
          exact h.resolve_right hi
    zero_off := by
      intro i hi
      by_cases hia : i = a
      · subst hia; exact hzero
      · rw [Function.update_of_ne hia] at hi
        exact σ.zero_off i hi
    in_box := by
      intro i hi
      by_cases hia : i = a
      · subst hia; simp at hi
      · rw [Function.update_of_ne hia] at hi ⊢
        exact σ.in_box i hi }

private def stepSwap {d N : ℕ} (σ : Simplex d N) (j : ℕ) : Simplex d N where
  v0 := σ.v0
  s := σ.s
  π := swapAdj (j - 1) σ.π
  nodup := swapAdj_nodup σ.nodup
  supp := by intro i; rw [swapAdj_mem, σ.supp i]
  zero_off := σ.zero_off
  in_box := σ.in_box

private def stepShiftRight {d N : ℕ} (σ : Simplex d N) (hlen : 1 ≤ σ.π.length)
    (hlt : sgnInt (σ.s (σ.π.head (List.ne_nil_of_length_pos hlen))) *
      σ.v0 (σ.π.head (List.ne_nil_of_length_pos hlen)) < (N : ℤ) - 1) : Simplex d N :=
  let a := σ.π.head (List.ne_nil_of_length_pos hlen)
  { v0 := Function.update σ.v0 a (σ.v0 a + sgnInt (σ.s a))
    s := σ.s
    π := rotLeft σ.π
    nodup := (rotLeft_perm σ.π).nodup_iff.mpr σ.nodup
    supp := by intro i; rw [(rotLeft_perm σ.π).mem_iff, σ.supp i]
    zero_off := by
      intro i hi
      have hia : i ≠ a := by
        rintro rfl
        have ha_mem : a ∈ σ.π := List.head_mem (List.ne_nil_of_length_pos hlen)
        have := (σ.supp a).mp ha_mem
        simp [hi] at this
      rw [Function.update_of_ne hia]
      exact σ.zero_off i hi
    in_box := by
      intro i hi
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self]
        have hb := σ.in_box a hi
        cases hs : σ.s a with
        | none => exact (hi hs).elim
        | some b =>
          have hb' : 0 ≤ sgnInt (some b) * σ.v0 a ∧ sgnInt (some b) * σ.v0 a ≤ (N : ℤ) - 1 := by
            rwa [hs] at hb
          have hlt' : sgnInt (some b) * σ.v0 a < (N : ℤ) - 1 := by rwa [hs] at hlt
          cases b <;> simp only [sgnInt] at hb' hlt' ⊢ <;> omega
      · rw [Function.update_of_ne hia]
        exact σ.in_box i hi }

private def stepShiftLeft {d N : ℕ} (σ : Simplex d N) (hlen : 1 ≤ σ.π.length)
    (hgt : 0 < sgnInt (σ.s (σ.π.getLast (List.ne_nil_of_length_pos hlen))) *
      σ.v0 (σ.π.getLast (List.ne_nil_of_length_pos hlen))) : Simplex d N :=
  let a := σ.π.getLast (List.ne_nil_of_length_pos hlen)
  { v0 := Function.update σ.v0 a (σ.v0 a - sgnInt (σ.s a))
    s := σ.s
    π := rotRight σ.π
    nodup := (rotRight_perm σ.π).nodup_iff.mpr σ.nodup
    supp := by intro i; rw [(rotRight_perm σ.π).mem_iff, σ.supp i]
    zero_off := by
      intro i hi
      have hia : i ≠ a := by
        rintro rfl
        have ha_mem : a ∈ σ.π := List.getLast_mem (List.ne_nil_of_length_pos hlen)
        have := (σ.supp a).mp ha_mem
        simp [hi] at this
      rw [Function.update_of_ne hia]
      exact σ.zero_off i hi
    in_box := by
      intro i hi
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self]
        have hb := σ.in_box a hi
        cases hs : σ.s a with
        | none => exact (hi hs).elim
        | some b =>
          have hb' : 0 ≤ sgnInt (some b) * σ.v0 a ∧ sgnInt (some b) * σ.v0 a ≤ (N : ℤ) - 1 := by
            rwa [hs] at hb
          have hgt' : 0 < sgnInt (some b) * σ.v0 a := by rwa [hs] at hgt
          cases b <;> simp only [sgnInt] at hb' hgt' ⊢ <;> omega
      · rw [Function.update_of_ne hia]
        exact σ.in_box i hi }

private def stepNeg {d N : ℕ} (σ : Simplex d N) : Simplex d N where
  v0 := -σ.v0
  s := negSign σ.s
  π := σ.π
  nodup := σ.nodup
  supp := by
    intro i
    rw [σ.supp i]
    unfold negSign
    cases σ.s i <;> simp
  zero_off := by
    intro i hi
    have hnone : σ.s i = none := by
      unfold negSign at hi
      cases hs : σ.s i with
      | none => rfl
      | some b => simp [hs] at hi
    simp [σ.zero_off i hnone]
  in_box := by
    intro i hi
    have hne : σ.s i ≠ none := by
      intro hnone; apply hi; simp [negSign, hnone]
    have hb := σ.in_box i hne
    rw [sgnInt_negSign]
    simpa [Pi.neg_apply] using hb

/-! ## Vertex Agreement Lemmas for Each Step -/

private lemma stepUp_vert {d N : ℕ} (hN : 1 ≤ N) (σ : Simplex d N) (m : Fin d × Bool)
    (hnone : σ.s m.1 = none) {r : ℕ} (hr : r ≤ σ.π.length) :
    (stepUp hN σ m hnone).vert r = σ.vert r := by
  funext i
  simp only [Simplex.vert, stepUp, List.take_append_of_le_length hr]
  by_cases hi : i = m.1
  · subst hi
    have hnot : m.1 ∉ σ.π.take r := fun h => by
      have := (σ.supp m.1).mp (List.mem_of_mem_take h)
      simp [hnone] at this
    simp [hnot]
  · simp [Function.update_of_ne hi]

private lemma stepDown_vert {d N : ℕ} (σ : Simplex d N) (hlen : 1 ≤ σ.π.length)
    (hzero : σ.v0 (σ.π.getLast (List.ne_nil_of_length_pos hlen)) = 0)
    {r : ℕ} (hr : r ≤ σ.π.length - 1) :
    (stepDown σ hlen hzero).vert r = σ.vert r := by
  funext i
  have hne : σ.π ≠ [] := List.ne_nil_of_length_pos hlen
  have hsplit := (List.dropLast_append_getLast hne).symm
  have hdl_len : σ.π.dropLast.length = σ.π.length - 1 := List.length_dropLast
  have htake : σ.π.take r = σ.π.dropLast.take r := by
    conv_lhs => rw [hsplit]
    rw [List.take_append_of_le_length (by omega)]
  set a := σ.π.getLast hne
  simp only [Simplex.vert, stepDown, htake]
  by_cases hi : i = a
  · subst hi
    have hnot : a ∉ σ.π.dropLast.take r := fun h => by
      have hmem : a ∈ σ.π.dropLast := List.mem_of_mem_take h
      have hnd := σ.nodup
      rw [hsplit, List.nodup_append] at hnd
      exact hnd.2.2 a hmem a (List.mem_singleton_self a) rfl
    simp [hnot]
  · have hi' : i ≠ σ.π.getLast (List.ne_nil_of_length_pos hlen) := hi
    simp [Function.update_of_ne hi']

private lemma stepSwap_vert {d N : ℕ} (σ : Simplex d N) {j r : ℕ} (hj : 1 ≤ j) (hne : r ≠ j) :
    (stepSwap σ j).vert r = σ.vert r := by
  funext i
  simp only [Simplex.vert, stepSwap]
  have hne' : r ≠ (j - 1) + 1 := by omega
  simp [swapAdj_take_mem (j - 1) r σ.π i hne']

private lemma stepShiftRight_vert {d N : ℕ} (σ : Simplex d N) (hlen : 1 ≤ σ.π.length)
    (hlt : sgnInt (σ.s (σ.π.head (List.ne_nil_of_length_pos hlen))) *
      σ.v0 (σ.π.head (List.ne_nil_of_length_pos hlen)) < (N : ℤ) - 1)
    {r : ℕ} (hr : r ≤ σ.π.length - 1) :
    (stepShiftRight σ hlen hlt).vert r = σ.vert (r + 1) := by
  funext i
  cases hπ : σ.π with
  | nil => simp [hπ] at hlen
  | cons a t =>
    have hr' : r ≤ t.length := by simp [hπ] at hr; omega
    have ha_not_t : a ∉ t := (List.nodup_cons.mp (hπ ▸ σ.nodup)).1
    have htake1 : (rotLeft (a :: t)).take r = t.take r := by
      simp [rotLeft, List.take_append_of_le_length hr']
    have htake2 : (a :: t).take (r + 1) = a :: t.take r := rfl
    simp only [Simplex.vert, stepShiftRight, hπ, List.head_cons, htake1, htake2, List.mem_cons]
    by_cases hi : i = a
    · rw [hi]
      have hnot : a ∉ t.take r := fun h => ha_not_t (List.mem_of_mem_take h)
      simp [Function.update_self, hnot]
    · simp [hi]

private lemma stepShiftLeft_vert {d N : ℕ} (σ : Simplex d N) (hlen : 1 ≤ σ.π.length)
    (hgt : 0 < sgnInt (σ.s (σ.π.getLast (List.ne_nil_of_length_pos hlen))) *
      σ.v0 (σ.π.getLast (List.ne_nil_of_length_pos hlen)))
    {r : ℕ} (hr : r ≤ σ.π.length - 1) :
    (stepShiftLeft σ hlen hgt).vert (r + 1) = σ.vert r := by
  funext i
  have hne : σ.π ≠ [] := List.ne_nil_of_length_pos hlen
  have hsplit := (List.dropLast_append_getLast hne).symm
  set a := σ.π.getLast hne
  have hrot : rotRight σ.π = a :: σ.π.dropLast := by
    simp only [rotRight, dif_neg hne, a]
  have htake1 : (rotRight σ.π).take (r + 1) = a :: σ.π.dropLast.take r := by
    rw [hrot]; rfl
  have htake2 : σ.π.take r = σ.π.dropLast.take r := by
    conv_lhs => rw [hsplit]
    rw [List.take_append_of_le_length (by rw [List.length_dropLast]; omega)]
  have ha_not : a ∉ σ.π.dropLast := by
    have hnd := σ.nodup
    rw [hsplit, List.nodup_append] at hnd
    intro hmem
    exact hnd.2.2 a hmem a (List.mem_singleton_self a) rfl
  simp only [Simplex.vert, stepShiftLeft, htake1, htake2, List.mem_cons]
  by_cases hi : i = a
  · subst hi
    have hnot : a ∉ σ.π.dropLast.take r := fun h => ha_not (List.mem_of_mem_take h)
    simp [a, Function.update_self, hnot]
  · simp [a, hi]

private lemma stepNeg_vert {d N : ℕ} (σ : Simplex d N) (r : ℕ) :
    (stepNeg σ).vert r = -(σ.vert r) := by
  funext i
  simp only [Simplex.vert, stepNeg, Pi.neg_apply, sgnInt_negSign]
  split_ifs <;> ring

private lemma facet_eq_image_range {d N : ℕ} (lam : (Fin d → ℤ) → Fin d × Bool)
    (σ : Simplex d N) (j : ℕ) (hj : j = σ.π.length) :
    σ.facetLabels lam j = (Finset.range σ.π.length).image (fun r => lam (σ.vert r)) := by
  subst hj
  unfold Simplex.facetLabels
  congr 1
  ext r
  simp only [Finset.mem_erase, Finset.mem_range]
  omega

private lemma facet_zero_eq_image_succ {d N : ℕ} (lam : (Fin d → ℤ) → Fin d × Bool)
    (σ : Simplex d N) :
    σ.facetLabels lam 0 = (Finset.range σ.π.length).image (fun r => lam (σ.vert (r + 1))) := by
  unfold Simplex.facetLabels
  ext l
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range]
  constructor
  · rintro ⟨r, ⟨hr0, hrl⟩, rfl⟩
    exact ⟨r - 1, by omega, by congr 2; omega⟩
  · rintro ⟨r, hrl, rfl⟩
    exact ⟨r + 1, ⟨by omega, by omega⟩, rfl⟩

/-! ## Clean Pattern-Matched Cross-Simplex Transition `stepDoor` -/

private noncomputable def stepDoor {d N : ℕ} (hN : 1 ≤ N)
    (lam : (Fin d → ℤ) → Fin d × Bool)
    (hno : ∀ u w : Fin d → ℤ, (∀ i, |u i| ≤ (N : ℤ)) → (∀ i, |w i| ≤ (N : ℤ)) →
      (∀ i, |u i - w i| ≤ 1) → lam u ≠ negLabel (lam w)) :
    ∀ (σ : Simplex d N) (o : Option ℕ), IsValidDoor lam (σ, o) → Simplex d N × Option ℕ
  | σ, none, hv =>
    let m := (extra_label_of_up lam σ hv).choose
    have hm : m ∈ σ.labels lam \ signLabels σ.s := (extra_label_of_up lam σ hv).choose_spec.1
    have hnone : σ.s m.1 = none := extra_coord_not_mem lam hno σ hv.1 hm
    (stepUp hN σ m hnone, some (σ.π.length + 1))
  | σ, some j, hv =>
    if hj0 : j = 0 then
      let a := σ.π.head (List.ne_nil_of_length_pos hv.2.1)
      if hlt : sgnInt (σ.s a) * σ.v0 a < (N : ℤ) - 1 then
        (stepShiftRight σ hv.2.1 hlt, some σ.π.length)
      else
        (stepNeg σ, some 0)
    else if hjk : j = σ.π.length then
      let a := σ.π.getLast (List.ne_nil_of_length_pos hv.2.1)
      if hgt : 0 < sgnInt (σ.s a) * σ.v0 a then
        (stepShiftLeft σ hv.2.1 hgt, some 0)
      else
        have hzero : σ.v0 a = 0 := by
          have ha_mem : a ∈ σ.π := List.getLast_mem (List.ne_nil_of_length_pos hv.2.1)
          have hne : σ.s a ≠ none := Option.isSome_iff_ne_none.mp ((σ.supp a).mp ha_mem)
          have hbox := σ.in_box a hne
          have h0 : sgnInt (σ.s a) * σ.v0 a = 0 := by omega
          cases hs : σ.s a with
          | none => exact (hne hs).elim
          | some b =>
            have h0' : sgnInt (some b) * σ.v0 a = 0 := by rwa [hs] at h0
            cases b <;> simp only [sgnInt] at h0' <;> omega
        (stepDown σ hv.2.1 hzero, none)
    else
      (stepSwap σ j, some j)

private lemma stepDoor_valid {d N : ℕ} (hN : 1 ≤ N)
    (lam : (Fin d → ℤ) → Fin d × Bool)
    (hanti : ∀ v : Fin d → ℤ, (∀ i, |v i| ≤ (N : ℤ)) → (∃ i, |v i| = (N : ℤ)) →
      lam (-v) = negLabel (lam v))
    (hno : ∀ u w : Fin d → ℤ, (∀ i, |u i| ≤ (N : ℤ)) → (∀ i, |w i| ≤ (N : ℤ)) →
      (∀ i, |u i - w i| ≤ 1) → lam u ≠ negLabel (lam w)) :
    ∀ (σ : Simplex d N) (o : Option ℕ) (hv : IsValidDoor lam (σ, o)),
      IsValidDoor lam (stepDoor hN lam hno σ o hv)
  | σ, none, hv => by
    dsimp only [stepDoor]
    set m := (extra_label_of_up lam σ hv).choose
    have hm : m ∈ σ.labels lam \ signLabels σ.s := (extra_label_of_up lam σ hv).choose_spec.1
    have hnone : σ.s m.1 = none := extra_coord_not_mem lam hno σ hv.1 hm
    set σ' := stepUp hN σ m hnone
    have hlen' : σ'.π.length = σ.π.length + 1 := by simp [σ', stepUp]
    change σ.π.length + 1 ≤ σ'.π.length ∧ 1 ≤ σ'.π.length ∧
      σ'.facetLabels lam (σ.π.length + 1) = signLabels σ'.s
    refine ⟨by omega, by omega, ?_⟩
    rw [facet_eq_image_range lam σ' (σ.π.length + 1) hlen'.symm, hlen']
    have himg : (Finset.range (σ.π.length + 1)).image (fun r => lam (σ'.vert r)) = σ.labels lam := by
      unfold Simplex.labels
      refine Finset.image_congr fun r hr => ?_
      rw [stepUp_vert hN σ m hnone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    rw [himg]
    have hs' : signLabels σ'.s = insert m (signLabels σ.s) := by
      ext ⟨i, b⟩
      simp only [mem_signLabels, Finset.mem_insert, σ', stepUp]
      by_cases hi : i = m.1
      · subst hi
        simp only [Function.update_self, Option.some.injEq, hnone, reduceCtorEq, or_false]
        rcases m with ⟨m1, m2⟩
        simp [eq_comm]
      · simp [Prod.ext_iff, hi]
    rw [hs']
    have hsub' : insert m (signLabels σ.s) ⊆ σ.labels lam :=
      Finset.insert_subset (Finset.mem_sdiff.mp hm).1 hv.1
    refine (Finset.eq_of_subset_of_card_le hsub' ?_).symm
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hm).2, σ.card_signLabels_eq_length, hv.2]
  | σ, some j, hv => by
    dsimp only [stepDoor]
    split_ifs with hj0 hlt hjk hgt
    · -- Subcase 3a: j = 0, shift right
      set σ' := stepShiftRight σ hv.2.1 hlt
      have hlen' : σ'.π.length = σ.π.length := (rotLeft_perm σ.π).length_eq
      have hlen_pos : 1 ≤ σ.π.length := hv.2.1
      change σ.π.length ≤ σ'.π.length ∧ 1 ≤ σ'.π.length ∧
        σ'.facetLabels lam σ.π.length = signLabels σ'.s
      refine ⟨by omega, by omega, ?_⟩
      rw [facet_eq_image_range lam σ' σ.π.length hlen'.symm, hlen']
      have himg : (Finset.range σ.π.length).image (fun r => lam (σ'.vert r)) =
          σ.facetLabels lam 0 := by
        rw [facet_zero_eq_image_succ]
        refine Finset.image_congr fun r hr => ?_
        have hr' : r ≤ σ.π.length - 1 := by have := Finset.mem_range.mp hr; omega
        rw [stepShiftRight_vert σ hv.2.1 hlt hr']
      rw [himg, ← hj0, hv.2.2]
      rfl
    · -- Subcase 3b: j = 0, boundary antipodal
      set σ' := stepNeg σ
      have hlen' : σ'.π.length = σ.π.length := rfl
      change 0 ≤ σ'.π.length ∧ 1 ≤ σ'.π.length ∧ σ'.facetLabels lam 0 = signLabels σ'.s
      refine ⟨Nat.zero_le _, hv.2.1, ?_⟩
      rw [facet_zero_eq_image_succ, hlen']
      let a := σ.π.head (List.ne_nil_of_length_pos hv.2.1)
      have ha_mem : a ∈ σ.π := List.head_mem (List.ne_nil_of_length_pos hv.2.1)
      have ha_ne : σ.s a ≠ none := Option.isSome_iff_ne_none.mp ((σ.supp a).mp ha_mem)
      have hbox := σ.in_box a ha_ne
      have heqN : sgnInt (σ.s a) * σ.v0 a = (N : ℤ) - 1 := by
        have hlt' : ¬ (sgnInt (σ.s a) * σ.v0 a < (N : ℤ) - 1) := hlt
        omega
      have himg : (Finset.range σ.π.length).image (fun r => lam (σ'.vert (r + 1))) =
          (σ.facetLabels lam 0).image negLabel := by
        rw [facet_zero_eq_image_succ, Finset.image_image]
        refine Finset.image_congr fun r _ => ?_
        dsimp only [Function.comp_apply]
        rw [stepNeg_vert]
        refine hanti (σ.vert (r + 1)) (σ.vert_in_box (r + 1)) ⟨a, ?_⟩
        have ha_in_take : a ∈ σ.π.take (r + 1) := by
          have aux : ∀ (l : List (Fin d)) (hl : l ≠ []), l.head hl ∈ l.take (r + 1) := by
            intro l hl
            cases l with
            | nil => exact (hl rfl).elim
            | cons x xs => exact List.mem_cons_self
          exact aux σ.π (List.ne_nil_of_length_pos hv.2.1)
        unfold Simplex.vert
        rw [if_pos ha_in_take]
        cases hs : σ.s a with
        | none => exact (ha_ne hs).elim
        | some b =>
          have heqN' : sgnInt (some b) * σ.v0 a = (N : ℤ) - 1 := by rwa [hs] at heqN
          cases b with
          | true =>
            simp only [sgnInt, one_mul] at heqN' ⊢
            have : σ.v0 a + 1 = (N : ℤ) := by omega
            rw [this, abs_of_nonneg (by omega)]
          | false =>
            simp only [sgnInt] at heqN' ⊢
            have : σ.v0 a + (-1) = -(N : ℤ) := by omega
            rw [this, abs_neg, abs_of_nonneg (by omega)]
      rw [himg, ← hj0, hv.2.2]
      exact (signLabels_negSign σ.s).symm
    · -- Subcase 4a: j = k, shift left
      set σ' := stepShiftLeft σ hv.2.1 hgt
      have hlen' : σ'.π.length = σ.π.length := (rotRight_perm σ.π).length_eq
      have hlen_pos : 1 ≤ σ.π.length := hv.2.1
      change 0 ≤ σ'.π.length ∧ 1 ≤ σ'.π.length ∧ σ'.facetLabels lam 0 = signLabels σ'.s
      refine ⟨Nat.zero_le _, by omega, ?_⟩
      rw [facet_zero_eq_image_succ, hlen']
      have himg : (Finset.range σ.π.length).image (fun r => lam (σ'.vert (r + 1))) =
          σ.facetLabels lam σ.π.length := by
        rw [facet_eq_image_range lam σ σ.π.length rfl]
        refine Finset.image_congr fun r hr => ?_
        have hr' : r ≤ σ.π.length - 1 := by have := Finset.mem_range.mp hr; omega
        rw [stepShiftLeft_vert σ hv.2.1 hgt hr']
      rw [himg, ← hjk, hv.2.2]
      rfl
    · -- Subcase 4b: j = k, step down
      set a := σ.π.getLast (List.ne_nil_of_length_pos hv.2.1)
      have ha_mem : a ∈ σ.π := List.getLast_mem (List.ne_nil_of_length_pos hv.2.1)
      have ha_ne : σ.s a ≠ none := Option.isSome_iff_ne_none.mp ((σ.supp a).mp ha_mem)
      have hbox := σ.in_box a ha_ne
      have hzero : σ.v0 a = 0 := by
        have hgt' : ¬ (0 < sgnInt (σ.s a) * σ.v0 a) := hgt
        have h0 : sgnInt (σ.s a) * σ.v0 a = 0 := by omega
        cases hs : σ.s a with
        | none => exact (ha_ne hs).elim
        | some b =>
          have h0' : sgnInt (some b) * σ.v0 a = 0 := by rwa [hs] at h0
          cases b <;> simp only [sgnInt] at h0' <;> omega
      set σ' := stepDown σ hv.2.1 hzero
      have hlen' : σ'.π.length = σ.π.length - 1 := List.length_dropLast
      have hlab' : σ'.labels lam = signLabels σ.s := by
        unfold Simplex.labels
        have h1 : σ'.π.length + 1 = σ.π.length := by have := hv.2.1; omega
        rw [h1]
        have h2 : (Finset.range σ.π.length).image (fun r => lam (σ'.vert r)) =
            σ.facetLabels lam σ.π.length := by
          rw [facet_eq_image_range lam σ σ.π.length rfl]
          refine Finset.image_congr fun r hr => ?_
          have hr' : r ≤ σ.π.length - 1 := by have := Finset.mem_range.mp hr; omega
          rw [stepDown_vert σ hv.2.1 hzero hr']
        rw [h2, ← hjk, hv.2.2]
      change signLabels σ'.s ⊆ σ'.labels lam ∧ (σ'.labels lam).card = σ'.π.length + 1
      rw [hlab', σ.card_signLabels_eq_length]
      refine ⟨?_, by have := hv.2.1; omega⟩
      intro l hl
      rw [mem_signLabels] at hl ⊢
      change Function.update σ.s a none l.1 = some l.2 at hl
      by_cases hia : l.1 = a
      · rw [hia, Function.update_self] at hl; cases hl
      · rwa [Function.update_of_ne hia] at hl
    · -- Case 2: 1 ≤ j ≤ k - 1, swap
      set σ' := stepSwap σ j
      have hlen' : σ'.π.length = σ.π.length := swapAdj_length (j - 1) σ.π
      have hj1 : 1 ≤ j := by omega
      have hj_le : j ≤ σ.π.length := hv.1
      have hlen_pos : 1 ≤ σ.π.length := hv.2.1
      change j ≤ σ'.π.length ∧ 1 ≤ σ'.π.length ∧ σ'.facetLabels lam j = signLabels σ'.s
      refine ⟨by omega, by omega, ?_⟩
      unfold Simplex.facetLabels
      rw [hlen']
      have himg : ((Finset.range (σ.π.length + 1)).erase j).image (fun r => lam (σ'.vert r)) =
          σ.facetLabels lam j := by
        unfold Simplex.facetLabels
        refine Finset.image_congr fun r hr => ?_
        rw [stepSwap_vert σ hj1 (Finset.mem_erase.mp hr).1]
      rw [himg, hv.2.2]
      rfl

private lemma stepDoor_ne {d N : ℕ} (hN : 1 ≤ N)
    (lam : (Fin d → ℤ) → Fin d × Bool)
    (hno : ∀ u w : Fin d → ℤ, (∀ i, |u i| ≤ (N : ℤ)) → (∀ i, |w i| ≤ (N : ℤ)) →
      (∀ i, |u i - w i| ≤ 1) → lam u ≠ negLabel (lam w)) :
    ∀ (σ : Simplex d N) (o : Option ℕ) (hv : IsValidDoor lam (σ, o)),
      stepDoor hN lam hno σ o hv ≠ (σ, o)
  | σ, none, hv => by
    intro heq
    have h2 := congrArg Prod.snd heq
    simp [stepDoor] at h2
  | σ, some j, hv => by
    intro heq
    dsimp only [stepDoor] at heq
    split_ifs at heq with hj0 hlt hjk hgt
    · have hv0 := congrArg (fun p => p.1.v0 (σ.π.head (List.ne_nil_of_length_pos hv.2.1))) heq
      dsimp only [stepShiftRight] at hv0
      rw [Function.update_self] at hv0
      have ha_mem := List.head_mem (List.ne_nil_of_length_pos hv.2.1)
      have ha_ne : σ.s (σ.π.head (List.ne_nil_of_length_pos hv.2.1)) ≠ none :=
        Option.isSome_iff_ne_none.mp ((σ.supp _).mp ha_mem)
      cases hs : σ.s (σ.π.head (List.ne_nil_of_length_pos hv.2.1)) with
      | none => exact ha_ne hs
      | some b => rw [hs] at hv0; cases b <;> simp [sgnInt] at hv0
    · have hs0 := congrArg (fun p => p.1.s (σ.π.head (List.ne_nil_of_length_pos hv.2.1))) heq
      dsimp only [stepNeg, negSign] at hs0
      have ha_mem := List.head_mem (List.ne_nil_of_length_pos hv.2.1)
      have ha_ne : σ.s (σ.π.head (List.ne_nil_of_length_pos hv.2.1)) ≠ none :=
        Option.isSome_iff_ne_none.mp ((σ.supp _).mp ha_mem)
      cases hs : σ.s (σ.π.head (List.ne_nil_of_length_pos hv.2.1)) with
      | none => exact ha_ne hs
      | some b => rw [hs] at hs0; cases b <;> simp at hs0
    · have hv0 := congrArg (fun p => p.1.v0 (σ.π.getLast (List.ne_nil_of_length_pos hv.2.1))) heq
      dsimp only [stepShiftLeft] at hv0
      rw [Function.update_self] at hv0
      have ha_mem := List.getLast_mem (List.ne_nil_of_length_pos hv.2.1)
      have ha_ne : σ.s (σ.π.getLast (List.ne_nil_of_length_pos hv.2.1)) ≠ none :=
        Option.isSome_iff_ne_none.mp ((σ.supp _).mp ha_mem)
      cases hs : σ.s (σ.π.getLast (List.ne_nil_of_length_pos hv.2.1)) with
      | none => exact ha_ne hs
      | some b => rw [hs] at hv0; cases b <;> simp [sgnInt] at hv0
    · have h2 := congrArg Prod.snd heq
      simp at h2
    · have hπ := congrArg (fun p => p.1.π) heq
      dsimp only [stepSwap] at hπ
      have hj_le : j ≤ σ.π.length := hv.1
      exact swapAdj_ne_self (j - 1) σ.π σ.nodup (by omega) hπ

private lemma stepDoor_involutive {d N : ℕ} (hN : 1 ≤ N)
    (lam : (Fin d → ℤ) → Fin d × Bool)
    (hanti : ∀ v : Fin d → ℤ, (∀ i, |v i| ≤ (N : ℤ)) → (∃ i, |v i| = (N : ℤ)) →
      lam (-v) = negLabel (lam v))
    (hno : ∀ u w : Fin d → ℤ, (∀ i, |u i| ≤ (N : ℤ)) → (∀ i, |w i| ≤ (N : ℤ)) →
      (∀ i, |u i - w i| ≤ 1) → lam u ≠ negLabel (lam w)) :
    ∀ (σ : Simplex d N) (o : Option ℕ) (hv : IsValidDoor lam (σ, o)),
      let res := stepDoor hN lam hno σ o hv
      stepDoor hN lam hno res.1 res.2 (stepDoor_valid hN lam hanti hno σ o hv) = (σ, o)
  | σ, none, hv => by
    set m := (extra_label_of_up lam σ hv).choose
    have hm : m ∈ σ.labels lam \ signLabels σ.s := (extra_label_of_up lam σ hv).choose_spec.1
    have hnone : σ.s m.1 = none := extra_coord_not_mem lam hno σ hv.1 hm
    set σ' := stepUp hN σ m hnone
    have hlen' : σ'.π.length = σ.π.length + 1 := by simp [σ', stepUp]
    have hne' : σ'.π ≠ [] := by simp [σ', stepUp]
    have hlast : σ'.π.getLast hne' = m.1 := by simp [σ', stepUp]
    have hv0m : σ'.v0 m.1 = 0 := σ.zero_off m.1 hnone
    have hnotgt : ¬ (0 < sgnInt (σ'.s (σ'.π.getLast hne')) * σ'.v0 (σ'.π.getLast hne')) := by
      rw [hlast, hv0m, mul_zero]; exact lt_irrefl 0
    change stepDoor hN lam hno σ' (some (σ.π.length + 1)) _ = (σ, none)
    dsimp only [stepDoor]
    rw [dif_neg (by omega : σ.π.length + 1 ≠ 0), dif_pos hlen'.symm, dif_neg hnotgt]
    refine Prod.ext ?_ rfl
    refine Simplex.ext' rfl ?_ ?_
    · funext i
      simp only [stepDown, σ', stepUp]
      rw [List.getLast_append_singleton]
      by_cases hi : i = m.1
      · subst hi; simp [hnone]
      · simp [Function.update_of_ne hi]
    · simp only [stepDown, σ', stepUp, dropLast_append_single]
  | σ, some j, hv => by
    by_cases hj0 : j = 0
    · subst hj0
      set a := σ.π.head (List.ne_nil_of_length_pos hv.2.1)
      by_cases hlt : sgnInt (σ.s a) * σ.v0 a < (N : ℤ) - 1
      · -- Subcase 3a -> Subcase 4a
        set σ' := stepShiftRight σ hv.2.1 hlt
        have hlen' : σ'.π.length = σ.π.length := (rotLeft_perm σ.π).length_eq
        have hlen_pos : 1 ≤ σ.π.length := hv.2.1
        have hne' : σ'.π ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast' : σ'.π.getLast hne' = a := by
          cases hπ : σ.π with
          | nil => simp [hπ] at hlen_pos
          | cons a' t => simp [σ', stepShiftRight, rotLeft, a, hπ]
        have ha_mem : a ∈ σ.π := List.head_mem (List.ne_nil_of_length_pos hlen_pos)
        have ha_ne : σ.s a ≠ none := Option.isSome_iff_ne_none.mp ((σ.supp a).mp ha_mem)
        have hbox := σ.in_box a ha_ne
        have hgt' : 0 < sgnInt (σ'.s (σ'.π.getLast hne')) * σ'.v0 (σ'.π.getLast hne') := by
          rw [hlast']
          change 0 < sgnInt (σ.s a) * Function.update σ.v0 a (σ.v0 a + sgnInt (σ.s a)) a
          rw [Function.update_self]
          cases hs : σ.s a with
          | none => exact (ha_ne hs).elim
          | some b =>
            have hb' : 0 ≤ sgnInt (some b) * σ.v0 a ∧ sgnInt (some b) * σ.v0 a ≤ (N : ℤ) - 1 := by
              rwa [hs] at hbox
            cases b <;> simp only [sgnInt] at hb' ⊢ <;> omega
        have hres : stepDoor hN lam hno σ (some 0) hv = (σ', some σ.π.length) := by
          dsimp only [stepDoor]
          rw [dif_pos rfl, dif_pos hlt]
        have hstep2 : ∀ hv', stepDoor hN lam hno σ' (some σ.π.length) hv' = (σ, some 0) := by
          intro hv'
          dsimp only [stepDoor]
          rw [dif_neg (by omega : σ.π.length ≠ 0), dif_pos hlen'.symm, dif_pos hgt']
          refine Prod.ext ?_ rfl
          refine Simplex.ext' ?_ rfl (rotRight_rotLeft σ.π)
          funext i
          change Function.update (Function.update σ.v0 a (σ.v0 a + sgnInt (σ.s a)))
            (σ'.π.getLast hne')
            ((Function.update σ.v0 a (σ.v0 a + sgnInt (σ.s a))) (σ'.π.getLast hne') -
              sgnInt (σ'.s (σ'.π.getLast hne'))) i = σ.v0 i
          rw [hlast']
          change Function.update (Function.update σ.v0 a (σ.v0 a + sgnInt (σ.s a))) a
            ((Function.update σ.v0 a (σ.v0 a + sgnInt (σ.s a))) a - sgnInt (σ.s a)) i = σ.v0 i
          by_cases hi : i = a
          · subst hi; simp
          · simp [Function.update_of_ne hi]
        dsimp only
        generalize_proofs hval
        revert hval
        rw [hres]
        intro hval
        exact hstep2 hval
      · -- Subcase 3b -> Subcase 3b
        set σ' := stepNeg σ
        have hne' : σ'.π ≠ [] := List.ne_nil_of_length_pos hv.2.1
        have hnotlt' : ¬ (sgnInt (σ'.s (σ'.π.head hne')) * σ'.v0 (σ'.π.head hne') < (N : ℤ) - 1) := by
          change ¬ (sgnInt (negSign σ.s a) * (-σ.v0 a) < (N : ℤ) - 1)
          rw [sgnInt_negSign, neg_mul_neg]
          exact hlt
        have hres : stepDoor hN lam hno σ (some 0) hv = (σ', some 0) := by
          dsimp only [stepDoor]
          rw [dif_pos rfl, dif_neg hlt]
        have hstep2 : ∀ hv', stepDoor hN lam hno σ' (some 0) hv' = (σ, some 0) := by
          intro hv'
          dsimp only [stepDoor]
          rw [dif_pos rfl, dif_neg hnotlt']
          exact Prod.ext (Simplex.ext' (neg_neg σ.v0) (negSign_involutive σ.s) rfl) rfl
        dsimp only
        generalize_proofs hval
        revert hval
        rw [hres]
        intro hval
        exact hstep2 hval
    · by_cases hjk : j = σ.π.length
      · subst hjk
        set a := σ.π.getLast (List.ne_nil_of_length_pos hv.2.1)
        have hlen_pos : 1 ≤ σ.π.length := hv.2.1
        by_cases hgt : 0 < sgnInt (σ.s a) * σ.v0 a
        · -- Subcase 4a -> Subcase 3a
          set σ' := stepShiftLeft σ hlen_pos hgt
          have hlen' : σ'.π.length = σ.π.length := (rotRight_perm σ.π).length_eq
          have hne' : σ'.π ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hhead' : σ'.π.head hne' = a := by
            have hne : σ.π ≠ [] := List.ne_nil_of_length_pos hlen_pos
            simp only [σ', stepShiftLeft, rotRight, dif_neg hne, List.head_cons, a]
          have ha_mem : a ∈ σ.π := List.getLast_mem (List.ne_nil_of_length_pos hlen_pos)
          have ha_ne : σ.s a ≠ none := Option.isSome_iff_ne_none.mp ((σ.supp a).mp ha_mem)
          have hbox := σ.in_box a ha_ne
          have hlt' : sgnInt (σ'.s (σ'.π.head hne')) * σ'.v0 (σ'.π.head hne') < (N : ℤ) - 1 := by
            rw [hhead']
            change sgnInt (σ.s a) * Function.update σ.v0 a (σ.v0 a - sgnInt (σ.s a)) a < (N : ℤ) - 1
            rw [Function.update_self]
            cases hs : σ.s a with
            | none => exact (ha_ne hs).elim
            | some b =>
              have hb' : 0 ≤ sgnInt (some b) * σ.v0 a ∧ sgnInt (some b) * σ.v0 a ≤ (N : ℤ) - 1 := by
                rwa [hs] at hbox
              have hgt' : 0 < sgnInt (some b) * σ.v0 a := by rwa [hs] at hgt
              cases b <;> simp only [sgnInt] at hb' hgt' ⊢ <;> omega
          have hres : stepDoor hN lam hno σ (some σ.π.length) hv = (σ', some 0) := by
            dsimp only [stepDoor]
            rw [dif_neg hj0, dif_pos rfl, dif_pos hgt]
          have hstep2 : ∀ hv', stepDoor hN lam hno σ' (some 0) hv' = (σ, some σ.π.length) := by
            intro hv'
            dsimp only [stepDoor]
            rw [dif_pos rfl, dif_pos hlt']
            apply Prod.ext
            · apply Simplex.ext'
              · funext i
                change Function.update (Function.update σ.v0 a (σ.v0 a - sgnInt (σ.s a)))
                  (σ'.π.head hne')
                  ((Function.update σ.v0 a (σ.v0 a - sgnInt (σ.s a))) (σ'.π.head hne') +
                    sgnInt (σ'.s (σ'.π.head hne'))) i = σ.v0 i
                rw [hhead']
                change Function.update (Function.update σ.v0 a (σ.v0 a - sgnInt (σ.s a))) a
                  ((Function.update σ.v0 a (σ.v0 a - sgnInt (σ.s a))) a + sgnInt (σ.s a)) i = σ.v0 i
                by_cases hi : i = a
                · subst hi; simp
                · simp [Function.update_of_ne hi]
              · rfl
              · exact rotLeft_rotRight σ.π
            · exact congrArg some hlen'
          dsimp only
          generalize_proofs hval
          revert hval
          rw [hres]
          intro hval
          exact hstep2 hval
        · -- Subcase 4b -> Case 1 (UP)
          have ha_mem : a ∈ σ.π := List.getLast_mem (List.ne_nil_of_length_pos hlen_pos)
          have ha_ne : σ.s a ≠ none := Option.isSome_iff_ne_none.mp ((σ.supp a).mp ha_mem)
          have hbox := σ.in_box a ha_ne
          have hzero : σ.v0 a = 0 := by
            have h0 : sgnInt (σ.s a) * σ.v0 a = 0 := by omega
            cases hs : σ.s a with
            | none => exact (ha_ne hs).elim
            | some b =>
              have h0' : sgnInt (some b) * σ.v0 a = 0 := by rwa [hs] at h0
              cases b <;> simp only [sgnInt] at h0' <;> omega
          set σ' := stepDown σ hlen_pos hzero
          have hlen' : σ'.π.length = σ.π.length - 1 := List.length_dropLast
          have hres : stepDoor hN lam hno σ (some σ.π.length) hv = (σ', none) := by
            dsimp only [stepDoor]
            rw [dif_neg hj0, dif_pos rfl, dif_neg hgt]
          have hstep2 : ∀ hv', stepDoor hN lam hno σ' none hv' = (σ, some σ.π.length) := by
            intro hv'
            cases hsa : σ.s a with
            | none => exact (ha_ne hsa).elim
            | some b =>
              have hlab' : σ'.labels lam = signLabels σ.s := by
                unfold Simplex.labels
                have h1 : σ'.π.length + 1 = σ.π.length := by omega
                rw [h1]
                have h2 : (Finset.range σ.π.length).image (fun r => lam (σ'.vert r)) =
                    σ.facetLabels lam σ.π.length := by
                  rw [facet_eq_image_range lam σ σ.π.length rfl]
                  refine Finset.image_congr fun r hr => ?_
                  have hr' : r ≤ σ.π.length - 1 := by have := Finset.mem_range.mp hr; omega
                  rw [stepDown_vert σ hlen_pos hzero hr']
                rw [h2, hv.2.2]
              have hm_mem : (a, b) ∈ σ'.labels lam \ signLabels σ'.s := by
                rw [hlab', Finset.mem_sdiff, mem_signLabels, mem_signLabels]
                refine ⟨hsa, ?_⟩
                change Function.update σ.s a none a ≠ some b
                simp
              have hm_eq : (extra_label_of_up lam σ' hv').choose = (a, b) :=
                ((extra_label_of_up lam σ' hv').choose_spec.2 (a, b) hm_mem).symm
              dsimp only [stepDoor]
              refine Prod.ext ?_ (congrArg some (by rw [hlen']; omega))
              refine Simplex.ext' rfl ?_ ?_
              · funext i
                change Function.update σ'.s (extra_label_of_up lam σ' hv').choose.1
                  (some (extra_label_of_up lam σ' hv').choose.2) i = σ.s i
                rw [hm_eq]
                change Function.update (Function.update σ.s a none) a (some b) i = σ.s i
                by_cases hi : i = a
                · subst hi; simp [hsa]
                · simp [Function.update_of_ne hi]
              · change σ'.π ++ [(extra_label_of_up lam σ' hv').choose.1] = σ.π
                rw [hm_eq]
                exact List.dropLast_append_getLast (List.ne_nil_of_length_pos hlen_pos)
          dsimp only
          generalize_proofs hval
          revert hval
          rw [hres]
          intro hval
          exact hstep2 hval
      · -- Case 2 -> Case 2 (swap)
        set σ' := stepSwap σ j
        have hlen' : σ'.π.length = σ.π.length := swapAdj_length (j - 1) σ.π
        have hres : stepDoor hN lam hno σ (some j) hv = (σ', some j) := by
          dsimp only [stepDoor]
          rw [dif_neg hj0, dif_neg hjk]
        have hstep2 : ∀ hv', stepDoor hN lam hno σ' (some j) hv' = (σ, some j) := by
          intro hv'
          dsimp only [stepDoor]
          rw [dif_neg hj0, dif_neg (by rw [hlen']; exact hjk)]
          exact Prod.ext (Simplex.ext' rfl rfl (swapAdj_involutive (j - 1) σ.π)) rfl
        dsimp only
        generalize_proofs hval
        revert hval
        rw [hres]
        intro hval
        exact hstep2 hval

/-- **Freund–Todd Combinatorial Tucker's Lemma on `{-N, ..., N}^d`**:
Any labeling `lam : (Fin d → ℤ) → Fin d × Bool` that is antipodal on the boundary
`∂{-N, ..., N}^d` has a complementary edge (two points at `L_∞` distance `≤ 1` inside
`{-N, ..., N}^d` receiving opposite labels). -/
private theorem tucker_hypercube {d N : ℕ} (hN : 1 ≤ N)
    (lam : (Fin d → ℤ) → Fin d × Bool)
    (hanti : ∀ v : Fin d → ℤ, (∀ i, |v i| ≤ (N : ℤ)) → (∃ i, |v i| = (N : ℤ)) →
      lam (-v) = negLabel (lam v)) :
    ∃ u w : Fin d → ℤ, (∀ i, |u i| ≤ (N : ℤ)) ∧ (∀ i, |w i| ≤ (N : ℤ)) ∧
      (∀ i, |u i - w i| ≤ 1) ∧ lam u = negLabel (lam w) := by
  classical
  by_contra hno
  push Not at hno
  let D := { p : Simplex d N × Option ℕ // IsValidDoor lam p }
  -- Step 1: D is finite
  have : Finite D := by
    let encD : D → Simplex d N × Option (Fin (d + 1)) := fun x =>
      (x.1.1, x.1.2.map (fun j => ⟨min j d, by omega⟩))
    refine Finite.of_injective encD ?_
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [encD] at h1 h2
    apply Subtype.ext
    apply Prod.ext h1
    cases hx : x.1.2 with
    | none =>
      cases hy : y.1.2 with
      | none => rfl
      | some j => simp [hx, hy] at h2
    | some j₁ =>
      cases hy : y.1.2 with
      | none => simp [hx, hy] at h2
      | some j₂ =>
        simp only [hx, hy, Option.map_some, Option.some.injEq, Fin.mk.injEq] at h2
        have hj₁ : j₁ ≤ d := by
          have hv := x.2; simp only [IsValidDoor, hx] at hv
          exact hv.1.trans x.1.1.length_le
        have hj₂ : j₂ ≤ d := by
          have hv := y.2; simp only [IsValidDoor, hy] at hv
          exact hv.1.trans y.1.1.length_le
        simp only [min_eq_left hj₁, min_eq_left hj₂] at h2
        exact congrArg some h2
  let : Fintype D := Fintype.ofFinite D
  -- Step 2: Fintype.card D is ODD
  have hodd : Odd (Fintype.card D) := by
    let : Fintype (Simplex d N) := Fintype.ofFinite (Simplex d N)
    have hsum : Fintype.card D =
        ∑ σ : Simplex d N, (Finset.univ.filter (fun x : D => x.1.1 = σ)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro σ₁ _ σ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact hne (hx₁.symm.trans hx₂)
    have hfiber : ∀ σ : Simplex d N,
        (Finset.univ.filter (fun x : D => x.1.1 = σ)).card =
        ((Finset.univ : Finset (Option (Fin (σ.π.length + 1)))).filter
          (fun o => IsValidDoor lam (σ, o.map Fin.val))).card := by
      intro σ
      let fwd : (x : D) → x ∈ Finset.univ.filter (fun x : D => x.1.1 = σ) →
          Option (Fin (σ.π.length + 1)) := fun x hx =>
        match h : x.1.2 with
        | none => none
        | some j => some ⟨j, by
            have hxσ : x.1.1 = σ := (Finset.mem_filter.mp hx).2
            have hv := x.2
            simp only [IsValidDoor, h, hxσ] at hv
            omega⟩
      refine Finset.card_bij fwd ?_ ?_ ?_
      · intro x hx
        have hxσ : x.1.1 = σ := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases x with ⟨⟨σ', o⟩, hv⟩
        dsimp only at hxσ
        subst hxσ
        cases o with
        | none => exact hv
        | some j => exact hv
      · intro x hx y hy heq
        have hxσ : x.1.1 = σ := (Finset.mem_filter.mp hx).2
        have hyσ : y.1.1 = σ := (Finset.mem_filter.mp hy).2
        rcases x with ⟨⟨σ₁, o₁⟩, hv₁⟩
        rcases y with ⟨⟨σ₂, o₂⟩, hv₂⟩
        dsimp only at hxσ hyσ
        subst hxσ; subst hyσ
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some j₂ => simp [fwd] at heq
        | some j₁ =>
          cases o₂ with
          | none => simp [fwd] at heq
          | some j₂ =>
            simp only [fwd, Option.some.injEq, Fin.mk.injEq] at heq
            subst heq; rfl
      · intro o ho
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
        refine ⟨⟨(σ, o.map Fin.val), ho⟩, by simp, ?_⟩
        cases o <;> simp [fwd]
    rw [hsum]
    have hsplit : ∑ σ : Simplex d N, (Finset.univ.filter (fun x : D => x.1.1 = σ)).card =
        (Finset.univ.filter (fun x : D => x.1.1 = originSimplex d N)).card +
        ∑ σ ∈ Finset.univ.erase (originSimplex d N),
          (Finset.univ.filter (fun x : D => x.1.1 = σ)).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (originSimplex d N))).symm
    rw [hsplit]
    have h1 : (Finset.univ.filter (fun x : D => x.1.1 = originSimplex d N)).card = 1 := by
      rw [hfiber]
      exact (card_valid_doors_simplex lam (originSimplex d N)).1 rfl
    have hev : Even (∑ σ ∈ Finset.univ.erase (originSimplex d N),
        (Finset.univ.filter (fun x : D => x.1.1 = σ)).card) := by
      refine Finset.even_sum _ fun σ hσ => ?_
      rw [hfiber]
      have hne : σ ≠ originSimplex d N := (Finset.mem_erase.mp hσ).1
      rcases (card_valid_doors_simplex lam σ).2 hne with h0 | h2
      · rw [h0]; exact ⟨0, rfl⟩
      · rw [h2]; exact even_two
    rw [h1, add_comm]
    exact hev.add_one
  -- Step 3: Fixed-point-free involution Φ : D → D gives Even (Fintype.card D)
  let Φ : D → D := fun x =>
    ⟨stepDoor hN lam hno x.1.1 x.1.2 x.2, stepDoor_valid hN lam hanti hno x.1.1 x.1.2 x.2⟩
  have hΦ_inv : Function.Involutive Φ := fun x =>
    Subtype.ext (stepDoor_involutive hN lam hanti hno x.1.1 x.1.2 x.2)
  have hΦ_ne : ∀ x : D, Φ x ≠ x := fun x h =>
    stepDoor_ne hN lam hno x.1.1 x.1.2 x.2 (congrArg Subtype.val h)
  have heven : Even (Fintype.card D) := even_card_of_involutive_ne Φ hΦ_inv hΦ_ne
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-! ## Borsuk–Ulam (No Continuous Injection `S^d → ℝ^d`) from Tucker's Lemma -/

private noncomputable def hemiRaw {d : ℕ} (u : Fin d → ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc u (max 0 (1 - ‖u‖)))

private lemma hemiRaw_ne_zero {d : ℕ} (u : Fin d → ℝ) : hemiRaw u ≠ 0 := by
  intro h0
  have hu : u = 0 := by
    funext i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v.ofLp i.castSucc) h0
    simpa [hemiRaw] using this
  have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v.ofLp (Fin.last d)) h0
  simp [hemiRaw, hu] at hlast

private lemma hemiRaw_neg_of_norm_one {d : ℕ} {u : Fin d → ℝ} (hu : ‖u‖ = 1) :
    hemiRaw (-u) = -(hemiRaw u) := by
  ext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp [hemiRaw, hu]
  · simp [hemiRaw]

private lemma hemiRaw_continuous {d : ℕ} : Continuous (@hemiRaw d) := by
  unfold hemiRaw
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_const.max (continuous_const.sub continuous_norm)
  · simp only [Fin.snoc_castSucc]
    exact continuous_apply l

private lemma no_continuous_injective_of_tucker {d : ℕ} (hd : 1 ≤ d)
    (htucker : ∀ (N : ℕ), 1 ≤ N → ∀ (lam : (Fin d → ℤ) → Fin d × Bool),
      (∀ v : Fin d → ℤ, (∀ i, |v i| ≤ (N : ℤ)) → (∃ i, |v i| = (N : ℤ)) →
        lam (-v) = negLabel (lam v)) →
      ∃ u w : Fin d → ℤ, (∀ i, |u i| ≤ (N : ℤ)) ∧ (∀ i, |w i| ≤ (N : ℤ)) ∧
        (∀ i, |u i - w i| ≤ 1) ∧ lam u = negLabel (lam w))
    (g : Sphere d → (Fin d → ℝ)) (hg_cont : Continuous g) (hg_inj : Function.Injective g) :
    False := by
  classical
  let negSph : Sphere d → Sphere d := fun x =>
    ⟨-x.1, by have h := x.2; simp only [Metric.mem_sphere, dist_zero_right, norm_neg] at h ⊢; exact h⟩
  have hnegSph_cont : Continuous negSph :=
    Continuous.subtype_mk continuous_subtype_val.neg _
  let oddMap : Sphere d → (Fin d → ℝ) := fun x => g x - g (negSph x)
  have hodd_cont : Continuous oddMap := hg_cont.sub (hg_cont.comp hnegSph_cont)
  have hodd_ne : ∀ x : Sphere d, oddMap x ≠ 0 := by
    intro x h0
    have hgx : g x = g (negSph x) := sub_eq_zero.mp h0
    have hxeq : x = negSph x := hg_inj hgx
    have hval : x.1 = -x.1 := congrArg Subtype.val hxeq
    have hx0 : x.1 = 0 := by
      have : (2 : ℝ) • x.1 = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hval
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have hx1 : ‖x.1‖ = 1 := by have h := x.2; simp only [Metric.mem_sphere, dist_zero_right] at h ⊢; exact h
    rw [hx0, norm_zero] at hx1
    norm_num at hx1
  let hemi : (Fin d → ℝ) → Sphere d := fun u =>
    ⟨(‖hemiRaw u‖)⁻¹ • hemiRaw u, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hemiRaw_ne_zero u))]⟩
  have hhemi_cont : Continuous hemi :=
    Continuous.subtype_mk
      ((hemiRaw_continuous.norm.inv₀ fun u => norm_ne_zero_iff.mpr (hemiRaw_ne_zero u)).smul
        hemiRaw_continuous) _
  let F : (Fin d → ℝ) → (Fin d → ℝ) := oddMap ∘ hemi
  have hF_cont : Continuous F := hodd_cont.comp hhemi_cont
  have hF_ne : ∀ u : Fin d → ℝ, F u ≠ 0 := fun u => hodd_ne (hemi u)
  have hF_odd : ∀ u : Fin d → ℝ, ‖u‖ = 1 → F (-u) = -F u := by
    intro u hu
    have hhn : hemi (-u) = negSph (hemi u) := by
      apply Subtype.ext
      change (‖hemiRaw (-u)‖)⁻¹ • hemiRaw (-u) = -((‖hemiRaw u‖)⁻¹ • hemiRaw u)
      rw [hemiRaw_neg_of_norm_one hu, norm_neg, smul_neg]
    have hnn : negSph (negSph (hemi u)) = hemi u := by
      apply Subtype.ext; simp [negSph]
    simp only [F, Function.comp_apply, hhn, oddMap, hnn, neg_sub]
  -- Compactness on K = closedBall 0 1
  let K : Set (Fin d → ℝ) := Metric.closedBall 0 1
  have hK_comp : IsCompact K := isCompact_closedBall 0 1
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨u₀, hu₀K, hu₀_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont.norm.continuousOn
  set δ : ℝ := ‖F u₀‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hF_ne u₀)
  have hδ_le : ∀ u ∈ K, δ ≤ ‖F u‖ := fun u hu => hu₀_min hu
  have huc : UniformContinuousOn F K := hK_comp.uniformContinuousOn_of_continuous hF_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε, hε_pos, hε⟩ := huc δ hδ_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε_pos
  let N : ℕ := n + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le n)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_eps : (1 : ℝ) / (N : ℝ) < ε := by simpa [N] using hn
  let gridPt : (Fin d → ℤ) → (Fin d → ℝ) := fun v i => (v i : ℝ) / (N : ℝ)
  have hgrid_mem : ∀ v : Fin d → ℤ, (∀ i, |v i| ≤ (N : ℤ)) → gridPt v ∈ K := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN_pos, div_le_one hN_pos]
    exact_mod_cast hv i
  have hgrid_norm_one : ∀ v : Fin d → ℤ, (∀ i, |v i| ≤ (N : ℤ)) → (∃ i, |v i| = (N : ℤ)) →
      ‖gridPt v‖ = 1 := by
    intro v hv ⟨i₀, hi₀⟩
    apply le_antisymm
    · simpa [K, Metric.mem_closedBall, dist_zero_right] using hgrid_mem v hv
    · have h1 : ‖gridPt v i₀‖ ≤ ‖gridPt v‖ := norm_le_pi_norm (gridPt v) i₀
      have h2 : ‖gridPt v i₀‖ = 1 := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hN_pos,
          show |(v i₀ : ℝ)| = (N : ℝ) by exact_mod_cast hi₀, div_self (ne_of_gt hN_pos)]
      linarith
  have hgrid_neg : ∀ v : Fin d → ℤ, gridPt (-v) = -(gridPt v) := by
    intro v; funext i; simp [gridPt, neg_div]
  have hgrid_dist : ∀ u w : Fin d → ℤ, (∀ i, |u i - w i| ≤ 1) →
      dist (gridPt u) (gridPt w) < ε := by
    intro u w hdiff
    calc dist (gridPt u) (gridPt w)
        = ‖gridPt u - gridPt w‖ := dist_eq_norm _ _
      _ ≤ 1 / (N : ℝ) := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i
          simp only [Pi.sub_apply, gridPt, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
          exact_mod_cast hdiff i
      _ < ε := hN_eps
  -- Define canonical argmax labeling lam : (Fin d → ℤ) → Fin d × Bool
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hargmax_ne : ∀ y : Fin d → ℝ,
      (Finset.univ.filter (fun i : Fin d => |y i| = ‖y‖)).Nonempty := by
    intro y
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne_fin (fun j : Fin d => ‖y j‖₊)
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    rw [Pi.norm_def, ← Finset.sup'_eq_sup hne_fin, hi]
    simp [Real.norm_eq_abs]
  let lam : (Fin d → ℤ) → Fin d × Bool := fun v =>
    let y := F (gridPt v)
    let i := (Finset.univ.filter (fun j : Fin d => |y j| = ‖y‖)).min' (hargmax_ne y)
    (i, decide (0 ≤ y i))
  have hanti : ∀ v : Fin d → ℤ, (∀ i, |v i| ≤ (N : ℤ)) → (∃ i, |v i| = (N : ℤ)) →
      lam (-v) = negLabel (lam v) := by
    intro v hv hbd
    have hnorm1 : ‖gridPt v‖ = 1 := hgrid_norm_one v hv hbd
    have hFy : F (gridPt (-v)) = -F (gridPt v) := by
      rw [hgrid_neg, hF_odd _ hnorm1]
    set y := F (gridPt v)
    have hset : Finset.univ.filter (fun j : Fin d => |(-y) j| = ‖-y‖) =
        Finset.univ.filter (fun j : Fin d => |y j| = ‖y‖) := by
      ext j; simp
    have hi_eq : (Finset.univ.filter (fun j : Fin d => |F (gridPt (-v)) j| = ‖F (gridPt (-v))‖)).min'
          (hargmax_ne (F (gridPt (-v)))) =
        (Finset.univ.filter (fun j : Fin d => |y j| = ‖y‖)).min' (hargmax_ne y) := by
      simp_rw [hFy]
      congr 1
    set i := (Finset.univ.filter (fun j : Fin d => |y j| = ‖y‖)).min' (hargmax_ne y)
    have hi_mem : |y i| = ‖y‖ := (Finset.mem_filter.mp (Finset.min'_mem _ (hargmax_ne y))).2
    have hyi_ne : y i ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hi_mem
      exact hF_ne (gridPt v) (norm_eq_zero.mp hi_mem.symm)
    simp only [lam, negLabel, Prod.mk.injEq]
    refine ⟨hi_eq, ?_⟩
    rw [hi_eq, hFy, Pi.neg_apply]
    by_cases hpos : 0 ≤ y i
    · have hgt : 0 < y i := lt_of_le_of_ne hpos (Ne.symm hyi_ne)
      rw [decide_eq_false (not_le.mpr (neg_lt_zero.mpr hgt)), decide_eq_true hpos]
      rfl
    · push Not at hpos
      rw [decide_eq_true (le_of_lt (neg_pos.mpr hpos)), decide_eq_false (not_le.mpr hpos)]
      rfl
  obtain ⟨u, w, huN, hwN, hdiff, hcomp⟩ := htucker N hN1 lam hanti
  have hdist_lt : dist (F (gridPt u)) (F (gridPt w)) < δ :=
    hε (gridPt u) (hgrid_mem u huN) (gridPt w) (hgrid_mem w hwN) (hgrid_dist u w hdiff)
  set yu := F (gridPt u)
  set yw := F (gridPt w)
  have hiu : (lam u).1 = (lam w).1 := by simpa [negLabel] using congrArg Prod.fst hcomp
  have hbu : (lam u).2 = !(lam w).2 := by simpa [negLabel] using congrArg Prod.snd hcomp
  set i := (lam u).1
  have hiu_abs : |yu i| = ‖yu‖ := (Finset.mem_filter.mp (Finset.min'_mem _ (hargmax_ne yu))).2
  have hiw_abs : |yw i| = ‖yw‖ := by
    rw [show i = (lam w).1 from hiu]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ (hargmax_ne yw))).2
  have hdu : δ ≤ |yu i| := by rw [hiu_abs]; exact hδ_le _ (hgrid_mem u huN)
  have hdw : δ ≤ |yw i| := by rw [hiw_abs]; exact hδ_le _ (hgrid_mem w hwN)
  have h2δ : 2 * δ ≤ |yu i - yw i| := by
    have hbu' : decide (0 ≤ yu i) = !decide (0 ≤ yw i) := by
      have h1 : (lam u).2 = decide (0 ≤ yu i) := rfl
      have h2 : (lam w).2 = decide (0 ≤ yw i) := by
        change decide (0 ≤ yw (lam w).1) = decide (0 ≤ yw i)
        rw [← hiu]
      rw [← h1, ← h2]
      exact hbu
    by_cases h1 : 0 ≤ yu i
    · simp only [h1, decide_true, Bool.true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hbu'
      rw [abs_of_nonneg h1] at hdu
      rw [abs_of_neg hbu'] at hdw
      rw [abs_of_nonneg (by linarith)]
      linarith
    · push Not at h1
      simp only [not_le.mpr h1, decide_false, Bool.false_eq, Bool.not_eq_false', decide_eq_true_eq] at hbu'
      rw [abs_of_neg h1] at hdu
      rw [abs_of_nonneg hbu'] at hdw
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hle_dist : |yu i - yw i| ≤ dist yu yw := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (yu - yw) i
  linarith

/-! ## Universal Projection Obstruction for `(d, d, d+1)` ReLU Networks -/

private lemma exists_injective_proj_on_relu_layer {d : ℕ}
    (W : Matrix (Fin (d + 1)) (Fin d) ℝ) (b : Fin (d + 1) → ℝ) :
    ∃ π : (Fin (d + 1) → ℝ) → (Fin d → ℝ),
      Continuous π ∧
      Set.InjOn π (Set.range (fun u : Fin d → ℝ => fun i : Fin (d + 1) =>
        max 0 ((∑ j : Fin d, W i j * u j) + b i))) := by
  classical
  -- Find nonzero α ∈ ker(Wᵀ)
  let T : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) := W.transpose.mulVecLin
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have hdom : Module.finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by simp
    have hrng : Module.finrank ℝ (LinearMap.range T) ≤ d := by
      calc Module.finrank ℝ (LinearMap.range T)
          ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
        _ = d := by simp
    omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨α, hα_ker, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hα_W : ∀ j : Fin d, ∑ i : Fin (d + 1), α i * W i j = 0 := by
    intro j
    have h0 := congrFun (LinearMap.mem_ker.mp hα_ker) j
    simpa [T, Matrix.vecMul, dotProduct] using h0
  -- Sign vector v_i = sgn(α_i)
  let v : Fin (d + 1) → ℝ := fun i => if 0 < α i then 1 else if α i < 0 then -1 else 0
  have hex_k : ∃ k : Fin (d + 1), α k ≠ 0 := by
    by_contra hall; push Not at hall; exact hα_ne (funext hall)
  obtain ⟨k, hk⟩ := hex_k
  have hvk_ne : v k ≠ 0 := by
    dsimp [v]
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [if_neg (not_lt.mpr (le_of_lt hlt)), if_pos hlt]; norm_num
    · rw [if_pos hgt]; norm_num
  -- Linear projection π with ker(π) = ℝ·v
  let π : (Fin (d + 1) → ℝ) → (Fin d → ℝ) := fun y j =>
    y (k.succAbove j) - (v (k.succAbove j) / v k) * y k
  refine ⟨π, ?_, ?_⟩
  · refine continuous_pi fun j => ?_
    exact (continuous_apply (k.succAbove j)).sub (continuous_const.mul (continuous_apply k))
  · rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩ hπeq
    set g : (Fin d → ℝ) → (Fin (d + 1) → ℝ) :=
      fun z i => max 0 ((∑ j : Fin d, W i j * z j) + b i)
    set L : (Fin d → ℝ) → (Fin (d + 1) → ℝ) :=
      fun z i => (∑ j : Fin d, W i j * z j) + b i
    set t : ℝ := (g u k - g w k) / v k
    have hdiff : ∀ i : Fin (d + 1), g u i - g w i = t * v i := by
      intro i
      by_cases hik : i = k
      · subst hik
        dsimp [t]
        exact (div_mul_cancel₀ _ hvk_ne).symm
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        have hj := congrFun hπeq j
        dsimp only [π] at hj
        dsimp only [t]
        field_simp [hvk_ne] at hj ⊢
        linarith
    have hL_pos_case : ∀ (z₁ z₂ : Fin d → ℝ) (s : ℝ), 0 < s →
        (∀ i, g z₁ i - g z₂ i = s * v i) → False := by
      intro z₁ z₂ s hs hdz
      have hterm : ∀ i : Fin (d + 1), |α i| * s ≤ α i * (L z₁ i - L z₂ i) := by
        intro i
        have hgi : g z₁ i - g z₂ i = s * v i := hdz i
        have hg1_ge : L z₁ i ≤ g z₁ i := le_max_right _ _
        have hg2_ge : L z₂ i ≤ g z₂ i := le_max_right _ _
        have hg1_nn : 0 ≤ g z₁ i := le_max_left _ _
        have hg2_nn : 0 ≤ g z₂ i := le_max_left _ _
        by_cases hpos : 0 < α i
        · have hvi : v i = 1 := if_pos hpos
          rw [hvi, mul_one] at hgi
          have hg1_pos : 0 < g z₁ i := by linarith
          have hL1_eq : L z₁ i = g z₁ i := by
            dsimp [g] at hg1_pos ⊢
            rcases max_choice 0 (L z₁ i) with h0 | h1 <;> linarith
          rw [abs_of_pos hpos]
          nlinarith
        · by_cases hneg : α i < 0
          · have hvi : v i = -1 := by dsimp [v]; rw [if_neg hpos, if_pos hneg]
            rw [hvi] at hgi
            have hg2_pos : 0 < g z₂ i := by linarith
            have hL2_eq : L z₂ i = g z₂ i := by
              dsimp [g] at hg2_pos ⊢
              rcases max_choice 0 (L z₂ i) with h0 | h1 <;> linarith
            rw [abs_of_neg hneg]
            nlinarith
          · have h0 : α i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
            simp [h0]
      have hsum_ge : (∑ i : Fin (d + 1), |α i|) * s ≤ ∑ i : Fin (d + 1), α i * (L z₁ i - L z₂ i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => hterm i
      have hsum_abs_pos : 0 < ∑ i : Fin (d + 1), |α i| := by
        calc (0 : ℝ) < |α k| := abs_pos.mpr hk
          _ ≤ ∑ i : Fin (d + 1), |α i| :=
            Finset.single_le_sum (fun i _ => abs_nonneg (α i)) (Finset.mem_univ k)
      have hsumL' : ∑ i : Fin (d + 1), α i * (L z₁ i - L z₂ i) = 0 := by
        have h1 : ∀ i, α i * (L z₁ i - L z₂ i) = ∑ j : Fin d, (α i * W i j) * (z₁ j - z₂ j) := by
          intro i
          dsimp [L]
          have : ((∑ j, W i j * z₁ j) + b i) - ((∑ j, W i j * z₂ j) + b i) =
              ∑ j, W i j * (z₁ j - z₂ j) := by
            rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [this, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul, hα_W j, zero_mul]
      nlinarith
    have ht0 : t = 0 := by
      rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
      · exfalso
        refine hL_pos_case w u (-t) (neg_pos.mpr ht_neg) fun i => ?_
        linarith [hdiff i]
      · exact ht_zero
      · exfalso
        exact hL_pos_case u w t ht_pos hdiff
    funext i
    have := hdiff i
    rw [ht0, zero_mul] at this
    exact sub_eq_zero.mp this

private lemma part2_result (d : ℕ) (hd : 1 ≤ d) :
    ∀ (net : ReLUNet d d (d + 1)) (X : Set (Fin d → ℝ)),
      ContractibleSpace X →
      IsEmpty ((net.eval '' X) ≃ₜ Sphere d) := by
  intro net X _
  refine ⟨fun e => ?_⟩
  obtain ⟨π, hπ_cont, hπ_inj⟩ := exists_injective_proj_on_relu_layer net.W₂ net.b₂
  let g : Sphere d → (Fin d → ℝ) := fun z => π (e.symm z).1
  have hg_cont : Continuous g := hπ_cont.comp (continuous_subtype_val.comp e.symm.continuous)
  have hg_inj : Function.Injective g := by
    intro z₁ z₂ heq
    have hmem1 : (e.symm z₁).1 ∈ Set.range (fun u : Fin d → ℝ => fun i : Fin (d + 1) =>
        max 0 ((∑ j : Fin d, net.W₂ i j * u j) + net.b₂ i)) := by
      rcases (e.symm z₁).2 with ⟨x, _, hx⟩
      exact ⟨net.hidden x, hx⟩
    have hmem2 : (e.symm z₂).1 ∈ Set.range (fun u : Fin d → ℝ => fun i : Fin (d + 1) =>
        max 0 ((∑ j : Fin d, net.W₂ i j * u j) + net.b₂ i)) := by
      rcases (e.symm z₂).2 with ⟨x, _, hx⟩
      exact ⟨net.hidden x, hx⟩
    have hval : (e.symm z₁).1 = (e.symm z₂).1 := hπ_inj hmem1 hmem2 heq
    exact e.symm.injective (Subtype.ext hval)
  exact no_continuous_injective_of_tucker hd
    (fun N hN lam hanti => tucker_hypercube hN lam hanti) g hg_cont hg_inj

end OMA.P_arxiv_2610_13931

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_13931.main := by
  intro d hd
  exact ⟨OMA.P_arxiv_2610_13931.part1_result d hd, OMA.P_arxiv_2610_13931.part2_result d hd⟩
