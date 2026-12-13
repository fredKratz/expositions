import OMAStatements.S_arxiv_1805_00575

namespace OMA.Fab
open OMA.S_arxiv_1805_00575

lemma all_sum {n : ℕ} (B : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * vertexTensor σ B = 0 := by
  unfold vertexTensor
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hdet : (Matrix.of fun i j : Fin (n + 1) => B i (x i) (x j)).det = 0 := by
    obtain ⟨i, j, hij, hx⟩ : ∃ i j, i ≠ j ∧ x i = x j := by
      by_contra hcon
      push_neg at hcon
      have hinj : Function.Injective x := fun i j h => by
        by_contra hne; exact hcon i j hne h
      have := Fintype.card_le_of_injective x hinj
      simp at this
    exact Matrix.det_zero_of_column_eq hij (fun k => by simp [hx])
  rw [← Matrix.det_transpose, Matrix.det_apply'] at hdet
  simpa using hdet

lemma fixed_zero {d n : ℕ} (σ : Equiv.Perm (Fin d)) (i0 : Fin d) (h : σ i0 = i0)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ) (htr : ∑ y, B i0 y y = 0) :
    vertexTensor σ B = 0 := by
  unfold vertexTensor
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨y0⟩⟩
  · have : IsEmpty (Fin d → Fin n) := ⟨fun x => he.false (x i0)⟩
    simp
  rw [← (Equiv.piSplitAt i0 (fun _ => Fin n)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  have hne : ∀ i, i ≠ i0 → σ i ≠ i0 := fun i hi hσ => hi (σ.injective (hσ.trans h.symm))
  have key : ∀ y : Fin n,
      ∏ i, B i (((Equiv.piSplitAt i0 (fun _ => Fin n)).symm (y, z)) i)
        (((Equiv.piSplitAt i0 (fun _ => Fin n)).symm (y, z)) (σ i)) =
      B i0 y y * ∏ i ∈ Finset.univ.erase i0,
        B i (((Equiv.piSplitAt i0 (fun _ => Fin n)).symm (y0, z)) i)
        (((Equiv.piSplitAt i0 (fun _ => Fin n)).symm (y0, z)) (σ i)) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    congr 1
    · rw [h]; simp [Equiv.piSplitAt]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ≠ i0 := Finset.ne_of_mem_erase hi
      simp [Equiv.piSplitAt, hi', hne i hi']
  simp_rw [key]
  rw [← Finset.sum_mul, htr, zero_mul]

lemma edge_tr {n : ℕ} (hn : 0 < n) (a b : Fin n) : ∑ y, edgeMatrix n a b y y = 0 := by
  unfold edgeMatrix
  rw [Finset.sum_sub_distrib]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  by_cases hab : a = b
  · subst hab
    simp
    field_simp
    norm_num
  · have : ∀ u : Fin n, ¬(u = a ∧ u = b) := fun u h => hab (h.1 ▸ h.2)
    simp [this, hab]

lemma tangle_sum {n : ℕ} (B : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ)
    (htr : ∀ i, ∑ y, B i y y = 0) :
    ∑ σ : Tangle (n + 1), ((Equiv.Perm.sign σ.val : ℤ) : ℝ) * vertexTensor σ.val B = 0 := by
  have h := all_sum B
  rw [← Finset.sum_subtype (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => ∀ i, σ i ≠ i))
    (by simp) (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * vertexTensor σ B)]
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
  split_ifs with hp
  · rfl
  · simp only [not_forall, not_not] at hp
    obtain ⟨i0, hi0⟩ := hp
    rw [fixed_zero σ i0 hi0 B (htr i0)]; simp

lemma exists_tangle (n : ℕ) (hn : 0 < n) : Nonempty (Tangle (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨⟨finRotate (m + 1 + 1), fun i => ?_⟩⟩
  rw [finRotate_succ_apply]
  intro h
  have h1 : (1 : Fin (m + 1 + 1)) = 0 := by simpa using h
  simp at h1

end OMA.Fab

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_00575.main := by
  intro n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine ⟨fun σ => ((Equiv.Perm.sign σ.val : ℤ) : ℝ) * (n : ℝ) ^ σ.val.cycleFactorsFinset.card, ?_, ?_⟩
  · intro hc
    obtain ⟨σ0⟩ := OMA.Fab.exists_tangle n hn
    have h := congrFun hc σ0
    simp only [Pi.zero_apply, mul_eq_zero] at h
    rcases h with h | h
    · rcases Int.units_eq_one_or (Equiv.Perm.sign σ0.val) with h1 | h1 <;> rw [h1] at h <;> simp at h
    · exact pow_ne_zero _ hn' h
  · intro τ
    have e : ∀ σ : OMA.S_arxiv_1805_00575.Tangle (n + 1),
        ((Equiv.Perm.sign σ.val : ℤ) : ℝ) * (n : ℝ) ^ σ.val.cycleFactorsFinset.card *
          OMA.S_arxiv_1805_00575.pairing n σ τ =
        ∑ a : Fin (n + 1) → Fin n, ∑ b : Fin (n + 1) → Fin n,
          (((Equiv.Perm.sign σ.val : ℤ) : ℝ) *
            OMA.S_arxiv_1805_00575.vertexTensor σ.val
              (fun i => OMA.S_arxiv_1805_00575.edgeMatrix n (a i) (b i))) *
          ((n : ℝ) ^ (n + 1) * OMA.S_arxiv_1805_00575.vertexScale n τ *
            OMA.S_arxiv_1805_00575.vertexTensor τ.val
              (fun i => OMA.S_arxiv_1805_00575.edgeMatrix n (a i) (b i))) := by
      intro σ
      have hp : (n : ℝ) ^ σ.val.cycleFactorsFinset.card ≠ 0 := pow_ne_zero _ hn'
      unfold OMA.S_arxiv_1805_00575.pairing OMA.S_arxiv_1805_00575.tensorPairing
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [OMA.S_arxiv_1805_00575.vertexScale]
      field_simp
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_mul, OMA.Fab.tangle_sum _ (fun i => OMA.Fab.edge_tr hn _ _), zero_mul]
