import OMAStatements.S_arxiv_2609_28128

open scoped BigOperators
open OMA.S_arxiv_2609_28128

private def wide : Hull := ⟨4, fun k => 4 * (k : ℚ)⟩
private def narrow : Hull := ⟨3, fun k => if k = 0 then 0 else 3 * (k : ℚ) + 1⟩

private theorem wide_valid : wide.Valid := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro k hk
    change k < 4 at hk
    interval_cases k <;> decide +kernel
  · intro k hk hk'
    change k < 4 at hk'
    interval_cases k <;> decide +kernel

private theorem narrow_valid : narrow.Valid := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro k hk
    change k < 3 at hk
    interval_cases k <;> decide +kernel
  · intro k hk hk'
    change k < 3 at hk'
    interval_cases k <;> decide +kernel

private theorem wideVertex {k : ℕ} (h : wide.Vertex k) : k = 4 := by
  have hlo := h.1
  have hhi : k ≤ 4 := h.2.1
  interval_cases k <;> first | rfl | exact False.elim ((by decide +kernel : ¬ wide.Vertex _) h)

private theorem narrowVertex {k : ℕ} (h : narrow.Vertex k) : k = 1 ∨ k = 3 := by
  have hlo := h.1
  have hhi : k ≤ 3 := h.2.1
  interval_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl |
    exact False.elim ((by decide +kernel : ¬ narrow.Vertex _) h)

private def witness : ExchangeWitness where
  largeValue := fun _ _ => 4
  smallValue := fun _ i => if i.val = 0 then 4 else 3
  short := fun _ _ => true
  declaredFit := fun _ A => A.card ≤ 1
  overlap := fun _ _ => ∅
  identify := fun _ _ i => False.elim (Finset.notMem_empty _ i.property)

private theorem witness_admissible : witness.admissible wide narrow := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' := wideVertex hn
    subst n
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp [witness],
      ?_, by simp [witness], ?_⟩
    · intro A B hAB hB
      exact (Finset.card_le_card hAB).trans hB
    · change ∀ A : Finset (Fin 4), A.card ≤ 1 → (∑ _i ∈ A, (4 : ℚ)) ≤ narrow.bound A.card
      decide +kernel
  · intro m hm
    rcases narrowVertex hm with rfl | rfl <;> decide +kernel
  · intro n m hn hm
    have hn' := wideVertex hn
    subst n
    refine ⟨by simp [witness], ?_, ?_, ?_, ?_⟩
    · intro a _ _
      exact False.elim (Finset.notMem_empty _ a.property)
    · intro i
      exact False.elim (Finset.notMem_empty _ i.property)
    · intro i hi
      simp [witness] at hi
    · intro A _ _ y _ _
      change (4 : ℚ) + narrow.height m ≤ wide.bound (m + 1)
      rcases narrowVertex hm with rfl | rfl <;> decide +kernel

private theorem exchange : EC wide narrow := by
  refine ⟨?_, witness, witness_admissible⟩
  intro k hk
  change k ≤ 3 at hk
  interval_cases k <;> decide +kernel

private theorem impossible : ¬ FWC wide narrow := by
  rintro ⟨N, d, r, size, value, _, _, _, nonneg, large, small⟩
  obtain ⟨X, hX, sizeX, valX⟩ := large.2 4 (by decide +kernel)
  obtain ⟨Z, hZ, sizeZ, valZ⟩ := small.2 3 (by decide +kernel)
  have maxValue (i : Fin N) (hi : i ∈ X) : value i ≤ 4 := by
    have fit : (∑ j ∈ ({i} : Finset (Fin N)), size j) ≤ d :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hi)
        (fun j _ _ => (nonneg j).1.le)).trans sizeX
    simpa [wide, Hull.bound] using large.1 {i} fit
  have eqValue (i : Fin N) (hi : i ∈ X) : value i = 4 := by
    have hrest : (∑ j ∈ X.erase i, value j) ≤ 12 := by
      calc
        (∑ j ∈ X.erase i, value j) ≤ ∑ _j ∈ X.erase i, (4 : ℚ) :=
          Finset.sum_le_sum (fun j hj => maxValue j (Finset.mem_of_mem_erase hj))
        _ = 12 := by simp [Finset.card_erase_of_mem hi, hX]; norm_num
    have he := Finset.sum_erase_add X value hi
    have hval : (∑ j ∈ X, value j) = 16 := by norm_num [wide] at valX ⊢; exact valX
    linarith [maxValue i hi]
  have pairValue (A : Finset (Fin N)) (hA : A ⊆ X) (hcard : A.card = 2) :
      (∑ i ∈ A, value i) = 8 := by
    calc
      (∑ i ∈ A, value i) = ∑ _i ∈ A, (4 : ℚ) :=
        Finset.sum_congr rfl (fun i hi => eqValue i (hA hi))
      _ = 8 := by norm_num [hcard]
  have pairNotFit (A : Finset (Fin N)) (hA : A ⊆ X) (hcard : A.card = 2) :
      r < (∑ i ∈ A, size i) := by
    by_contra! hfit
    have h := small.1 A hfit
    rw [hcard] at h
    have hr : narrow.bound 2 = 7 := by decide +kernel
    linarith [pairValue A hA hcard]
  have overlapSmall : (X ∩ Z).card < 2 := by
    by_contra! h
    obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq h
    have hAX : A ⊆ X := hA.trans Finset.inter_subset_left
    have hAZ : A ⊆ Z := hA.trans Finset.inter_subset_right
    have hle : (∑ i ∈ A, size i) ≤ (∑ i ∈ Z, size i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hAZ (fun i _ _ => (nonneg i).1.le)
    exact (not_lt_of_ge (hle.trans sizeZ)) (pairNotFit A hAX hcard)
  have available : 2 ≤ (X \ Z).card := by
    have hh := Finset.card_sdiff_add_card_inter X Z
    omega
  obtain ⟨Y, hY, hYcard⟩ := Finset.exists_subset_card_eq available
  have hYX : Y ⊆ X := hY.trans Finset.sdiff_subset
  have hYZ : Disjoint Y Z := by
    apply Finset.disjoint_left.mpr
    intro i hi hz
    exact (Finset.mem_sdiff.mp (hY hi)).2 hz
  have removedCard : (X \ Y).card = 2 := by
    rw [Finset.card_sdiff_of_subset hYX, hX, hYcard]
  have removedSize := pairNotFit (X \ Y) Finset.sdiff_subset removedCard
  have splitSize := Finset.sum_sdiff (f := size) hYX
  have newFit : (∑ i ∈ Y ∪ Z, size i) ≤ d := by
    rw [Finset.sum_union hYZ]
    linarith
  have newValue : (∑ i ∈ Y ∪ Z, value i) = 18 := by
    rw [Finset.sum_union hYZ, pairValue Y hYX hYcard]
    have z : (∑ i ∈ Z, value i) = 10 := by norm_num [narrow] at valZ ⊢; exact valZ
    linarith
  have hlarge := large.1 (Y ∪ Z) newFit
  have ceiling (k : ℕ) : wide.bound k ≤ 16 := by
    change 4 * ((min k 4 : ℕ) : ℚ) ≤ 16
    have h' : ((min k 4 : ℕ) : ℚ) ≤ 4 := by exact_mod_cast min_le_right k 4
    linarith
  linarith [hlarge.trans (ceiling (Y ∪ Z).card)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_28128.main) := by
  intro h
  exact impossible ((h wide narrow wide_valid narrow_valid).mp exchange)
