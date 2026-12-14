import OMAStatements.S_arxiv_2606_08547

-- Adapted from the Apache-2.0 open batch PR #192098 by xor2k.

open Set Order TopologicalSpace
open OMA.S_arxiv_2606_08547

universe u

namespace OMA.ArithmeticSpectrum

section IdealCompletion

variable {D : Type*} [DistribLattice D] [OrderBot D]

private def idealImp (I J : Ideal D) : Ideal D where
  carrier := {a | ∀ b ∈ I, a ⊓ b ∈ J}
  lower' := fun _ _ hab hb c hc => J.lower (inf_le_inf_right c hab) (hb c hc)
  nonempty' := ⟨⊥, fun b _ => by simpa only [bot_inf_eq] using J.bot_mem⟩
  directed' := by
    intro a ha b hb
    refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
    intro c hc
    rw [inf_sup_right]
    exact Ideal.sup_mem (ha c hc) (hb c hc)

private theorem gc_idealImp (I : Ideal D) :
    GaloisConnection (fun K : Ideal D => I ⊓ K) (idealImp I) := by
  intro K J
  constructor
  · intro h a ha b hb
    exact h (show a ⊓ b ∈ I ⊓ K from ⟨I.lower inf_le_right hb, K.lower inf_le_left ha⟩)
  · intro h a ha
    change a ∈ I ∧ a ∈ K at ha
    obtain ⟨haI, haK⟩ := ha
    have h' : ∀ b ∈ I, a ⊓ b ∈ J := h haK
    simpa only [inf_idem] using h' a haI

private noncomputable instance idealFrame : Order.Frame (Ideal D) :=
  Order.Frame.ofMinimalAxioms ⟨fun I _ => (gc_idealImp I).l_sSup.le⟩

private theorem mem_directed_sSup {S : Set (Ideal D)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) (a : D) :
    a ∈ sSup S ↔ ∃ I ∈ S, a ∈ I := by
  let J : Ideal D :=
    { carrier := {a | ∃ I ∈ S, a ∈ I}
      lower' := fun _ _ hab ⟨I, hI, hb⟩ => ⟨I, hI, I.lower hab hb⟩
      nonempty' := by
        obtain ⟨I, hI⟩ := hne
        exact ⟨⊥, I, hI, I.bot_mem⟩
      directed' := by
        rintro a ⟨I, hI, ha⟩ b ⟨K, hK, hb⟩
        obtain ⟨M, hM, hIM, hKM⟩ := hdir I hI K hK
        exact ⟨a ⊔ b, ⟨M, hM, Ideal.sup_mem (hIM ha) (hKM hb)⟩, le_sup_left, le_sup_right⟩ }
  have hSJ : sSup S = J :=
    le_antisymm (sSup_le fun I hI _ ha => ⟨I, hI, ha⟩)
      (fun _ ⟨I, hI, ha⟩ => (le_sSup hI : I ≤ sSup S) ha)
  rw [hSJ]
  rfl

private theorem compact_principal (a : D) : IsCompactElement (Ideal.principal a) := by
  rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le]
  intro S hne hdir h
  obtain ⟨I, hI, ha⟩ := (mem_directed_sSup hne hdir a).mp (Ideal.principal_le_iff.mp h)
  exact ⟨I, hI, Ideal.principal_le_iff.mpr ha⟩

private theorem sSup_principals (I : Ideal D) :
    sSup (range fun a : I => Ideal.principal a.val) = I := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨a, rfl⟩
    exact Ideal.principal_le_iff.mpr a.property
  · intro a ha
    exact (le_sSup ⟨⟨a, ha⟩, rfl⟩ : Ideal.principal a ≤
      sSup (range fun a : I => Ideal.principal a.val)) (Ideal.mem_principal_self)

private theorem exists_principal_of_compact {I : Ideal D} (hI : IsCompactElement I) :
    ∃ a : D, I = Ideal.principal a := by
  rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at hI
  have hdir : DirectedOn (· ≤ ·) (range fun a : I => Ideal.principal a.val) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    let c : I := ⟨a.val ⊔ b.val, Ideal.sup_mem a.property b.property⟩
    exact ⟨Ideal.principal c.val, ⟨c, rfl⟩, Ideal.principal_le_iff.mpr le_sup_left,
      Ideal.principal_le_iff.mpr le_sup_right⟩
  have hne : (range fun a : I => Ideal.principal a.val).Nonempty :=
    ⟨Ideal.principal ⊥, ⟨⟨⊥, I.bot_mem⟩, rfl⟩⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hI _ hne hdir (sSup_principals I).ge
  exact ⟨a.val, le_antisymm ha (Ideal.principal_le_iff.mpr a.property)⟩

private theorem principal_inf (a b : D) :
    Ideal.principal a ⊓ Ideal.principal b = Ideal.principal (a ⊓ b) := by
  apply SetLike.ext
  intro c
  exact (le_inf_iff : c ≤ a ⊓ b ↔ c ≤ a ∧ c ≤ b).symm

private theorem sSup_compacts (I : Ideal D) :
    sSup {k | IsCompactElement k ∧ k ≤ I} = I := by
  refine le_antisymm (sSup_le fun _ h => h.2) ?_
  refine (sSup_principals I).ge.trans (sSup_le ?_)
  rintro _ ⟨a, rfl⟩
  exact le_sSup ⟨compact_principal a.val, Ideal.principal_le_iff.mpr a.property⟩

end IdealCompletion

section ColumnLattice

variable {X : Type u}

/-- The trace is the set of points whose entire columns are present. -/
private def trace (A : Set (X × ℕ)) : Set X := {x | ∀ n : ℕ, (x, n) ∈ A}

private theorem trace_mono {A B : Set (X × ℕ)} (h : A ⊆ B) : trace A ⊆ trace B :=
  fun _ hx n => h (hx n)

private def HasTail (A : Set (X × ℕ)) (N : ℕ) : Prop :=
  ∀ x n, N ≤ n → (x, n) ∈ A → x ∈ trace A

private theorem trace_union {A B : Set (X × ℕ)} {N M : ℕ}
    (hA : HasTail A N) (hB : HasTail B M) :
    trace (A ∪ B) = trace A ∪ trace B := by
  ext x
  constructor
  · intro hx
    rcases hx (max N M) with ha | hb
    · exact Or.inl (hA x _ (le_max_left _ _) ha)
    · exact Or.inr (hB x _ (le_max_right _ _) hb)
  · rintro (ha | hb)
    · exact trace_mono subset_union_left ha
    · exact trace_mono subset_union_right hb

private theorem trace_inter (A B : Set (X × ℕ)) : trace (A ∩ B) = trace A ∩ trace B := by
  ext x
  exact ⟨fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩, fun h n => ⟨h.1 n, h.2 n⟩⟩

/-- Above a common finite height the columns agree with an open subset of the space. -/
private def Columns (X : Type u) [TopologicalSpace X] :=
  {A : Set (X × ℕ) // IsOpen (trace A) ∧ ∃ N : ℕ, HasTail A N}

variable [TopologicalSpace X]

private instance : LE (Columns X) := ⟨fun a b => a.val ⊆ b.val⟩
private instance : LT (Columns X) := ⟨fun a b => a.val < b.val⟩

private instance : Max (Columns X) where
  max A B := by
    refine ⟨A.val ∪ B.val, ?_⟩
    obtain ⟨N, hN⟩ := A.property.2
    obtain ⟨M, hM⟩ := B.property.2
    refine ⟨?_, max N M, ?_⟩
    · rw [trace_union hN hM]
      exact A.property.1.union B.property.1
    · intro x n hn h
      rw [trace_union hN hM]
      exact h.elim (fun ha => Or.inl (hN x n ((le_max_left N M).trans hn) ha))
        (fun hb => Or.inr (hM x n ((le_max_right N M).trans hn) hb))

private instance : Min (Columns X) where
  min A B := by
    refine ⟨A.val ∩ B.val, ?_⟩
    obtain ⟨N, hN⟩ := A.property.2
    obtain ⟨M, hM⟩ := B.property.2
    refine ⟨?_, max N M, ?_⟩
    · rw [trace_inter]
      exact A.property.1.inter B.property.1
    · intro x n hn h
      rw [trace_inter]
      exact ⟨hN x n ((le_max_left N M).trans hn) h.1, hM x n ((le_max_right N M).trans hn) h.2⟩

private instance : DistribLattice (Columns X) :=
  Function.Injective.distribLattice Subtype.val Subtype.val_injective
    Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

private def liftOpen (U : Set X) (hU : IsOpen U) : Columns X := by
  refine ⟨Prod.fst ⁻¹' U, ?_, 0, fun _ _ _ h _ => h⟩
  have h : trace (Prod.fst ⁻¹' U : Set (X × ℕ)) = U :=
    Set.ext fun _ => ⟨fun h => h 0, fun h _ => h⟩
  rw [h]
  exact hU

private instance : Bot (Columns X) := ⟨liftOpen ∅ isOpen_empty⟩
private instance : Top (Columns X) := ⟨liftOpen univ isOpen_univ⟩

private instance : BoundedOrder (Columns X) :=
  BoundedOrder.lift Subtype.val (fun _ _ h => h) rfl rfl

private def singleColumnPoint (p : X × ℕ) : Columns X := by
  have hn : ∀ x : X, (x, p.2 + 1) ∉ ({p} : Set (X × ℕ)) := by
    intro x h
    have he := congrArg Prod.snd (Set.mem_singleton_iff.mp h)
    omega
  refine ⟨{p}, ?_, p.2 + 1, ?_⟩
  · have he : trace ({p} : Set (X × ℕ)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x h => hn x (h (p.2 + 1))
    rw [he]
    exact isOpen_empty
  · intro x n hle hp
    have he := congrArg Prod.snd (Set.mem_singleton_iff.mp hp)
    omega

private theorem trace_liftOpen (U : Set X) (hU : IsOpen U) : trace (liftOpen U hU).val = U :=
  Set.ext fun _ => ⟨fun h => h 0, fun h _ => h⟩

private theorem trace_sup (A B : Columns X) : trace (A ⊔ B).val = trace A.val ∪ trace B.val := by
  obtain ⟨_, hA⟩ := A.property.2
  obtain ⟨_, hB⟩ := B.property.2
  exact trace_union hA hB

private theorem principal_regular (A : Columns X) :
    (Ideal.principal A)ᶜᶜ = Ideal.principal A := by
  refine le_antisymm ?_ le_compl_compl
  intro B hB p hp
  by_contra hpA
  let C := singleColumnPoint p
  have hCA : Disjoint (Ideal.principal C) (Ideal.principal A) := by
    rw [disjoint_iff_inf_le, principal_inf, ← Ideal.principal_bot, Ideal.principal_le_iff]
    change C.val ∩ A.val ⊆ (∅ : Set (X × ℕ))
    intro q hq
    have hqp : q = p := Set.mem_singleton_iff.mp hq.1
    exact (hpA (hqp ▸ hq.2)).elim
  have hC : Ideal.principal C ≤ (Ideal.principal A)ᶜ := le_compl_iff_disjoint_right.mpr hCA
  have hd : Disjoint (Ideal.principal A)ᶜᶜ (Ideal.principal C) :=
    disjoint_compl_left.mono_right hC
  have hCB : C ≤ B := Set.singleton_subset_iff.mpr hp
  have hbot : C ∈ (⊥ : Ideal (Columns X)) :=
    (disjoint_iff_inf_le.mp hd) (show C ∈ (Ideal.principal A)ᶜᶜ ⊓ Ideal.principal C from
      ⟨((Ideal.principal A)ᶜᶜ).lower hCB hB, Ideal.mem_principal_self⟩)
  exact (show C.val ⊆ (∅ : Set (X × ℕ)) from hbot) (Set.mem_singleton p)

private theorem dOperator_eq (I : Ideal (Columns X)) : dOperator I = I := by
  have hreg (k : Ideal (Columns X)) (hk : IsCompactElement k) : kᶜᶜ = k := by
    obtain ⟨A, rfl⟩ := exists_principal_of_compact hk
    exact principal_regular A
  have he : {b | ∃ k : Ideal (Columns X), IsCompactElement k ∧ k ≤ I ∧ b = kᶜᶜ} =
      {k | IsCompactElement k ∧ k ≤ I} := by
    ext b
    constructor
    · rintro ⟨k, hk, hki, rfl⟩
      rw [hreg k hk]
      exact ⟨hk, hki⟩
    · intro hb
      exact ⟨b, hb.1, hb.2, (hreg b hb.1).symm⟩
  rw [dOperator, he, sSup_compacts]

private def pointIdeal (x : X) : Ideal (Columns X) where
  carrier := {A | x ∉ trace A.val}
  lower' := fun _ _ hab hb ha => hb (trace_mono hab ha)
  nonempty' := ⟨⊥, by
    change x ∉ trace (liftOpen ∅ isOpen_empty).val
    rw [trace_liftOpen]
    exact notMem_empty x⟩
  directed' := by
    intro A hA B hB
    refine ⟨A ⊔ B, ?_, le_sup_left, le_sup_right⟩
    change x ∉ trace (A ⊔ B).val
    rw [trace_sup]
    exact fun h => h.elim hA hB

private theorem pointIdeal_ne_top (x : X) : pointIdeal x ≠ ⊤ := by
  apply Ideal.top_notMem_iff_ne_top.mp
  change ¬ x ∉ trace (liftOpen univ isOpen_univ).val
  rw [trace_liftOpen]
  exact fun h => h (mem_univ x)

private theorem exists_le_pointIdeal [CompactSpace X]
    (I : Ideal (Columns X)) (hI : I ≠ ⊤) : ∃ x : X, I ≤ pointIdeal x := by
  classical
  by_contra h
  have hc : (univ : Set X) ⊆ ⋃ A : I, trace A.val.val := by
    intro x _
    by_cases hx : ∃ A : I, x ∈ trace A.val.val
    · exact mem_iUnion.mpr hx
    · exact (h ⟨x, fun A hAI hxA => hx ⟨⟨A, hAI⟩, hxA⟩⟩).elim
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun A : I => trace A.val.val) (fun A => A.val.property.1) hc
  let B : Columns X := t.sup Subtype.val
  have hBI : B ∈ I := (Ideal.finsetSup_mem_iff I).mpr fun A _ => A.property
  have hB : B = ⊤ := by
    apply top_unique
    rintro ⟨x, n⟩ _
    obtain ⟨A, hAt, hxA⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact (show A.val ≤ B from Finset.le_sup hAt) (hxA n)
  exact hI (Ideal.top_mem_iff_eq_top.mp (hB ▸ hBI))

private theorem pointIdeal_maximal [T1Space X] (x : X) (J : Ideal (Columns X))
    (hJ : pointIdeal x < J) : J = ⊤ := by
  classical
  obtain ⟨A, hAJ, hAx⟩ := Set.not_subset.mp hJ.not_ge
  have hxA : x ∈ trace A.val := not_not.mp hAx
  let B := liftOpen ({x}ᶜ) isOpen_compl_singleton
  have hBx : B ∈ pointIdeal x := by
    change x ∉ trace B.val
    rw [trace_liftOpen]
    simp
  have hab : A ⊔ B = ⊤ := by
    apply top_unique
    rintro ⟨y, n⟩ _
    change (y, n) ∈ A.val ∪ B.val
    by_cases hy : y = x
    · exact Or.inl (hy ▸ hxA n)
    · exact Or.inr (show y ∈ ({x} : Set X)ᶜ by simpa)
  exact Ideal.top_mem_iff_eq_top.mp (hab ▸ Ideal.sup_mem hAJ (hJ.le hBx))

private def toSpectrum [T1Space X] (x : X) : MaxDSpectrum (Ideal (Columns X)) :=
  ⟨pointIdeal x, dOperator_eq _, pointIdeal_ne_top x, fun J _ => pointIdeal_maximal x J⟩

private theorem toSpectrum_bijective [T1Space X] [CompactSpace X] :
    Function.Bijective (toSpectrum : X → MaxDSpectrum (Ideal (Columns X))) := by
  classical
  constructor
  · intro x y he
    by_contra hxy
    let B := liftOpen ({x}ᶜ) isOpen_compl_singleton
    have hBx : B ∈ pointIdeal x := by
      change x ∉ trace B.val
      rw [trace_liftOpen]
      simp
    have he' : pointIdeal x = pointIdeal y := congrArg Subtype.val he
    have hBy : B ∈ pointIdeal y := he' ▸ hBx
    change y ∉ trace B.val at hBy
    rw [trace_liftOpen] at hBy
    exact hBy (fun hyx => hxy (Set.mem_singleton_iff.mp hyx).symm)
  · intro p
    obtain ⟨x, hx⟩ := exists_le_pointIdeal p.val p.property.2.1
    refine ⟨x, Subtype.ext (le_antisymm ?_ hx)⟩
    by_contra h
    exact pointIdeal_ne_top x (p.property.2.2 _ (dOperator_eq _) (lt_of_le_not_ge hx h))

private theorem toSpectrum_continuous [T1Space X] :
    Continuous (toSpectrum : X → MaxDSpectrum (Ideal (Columns X))) := by
  classical
  rw [continuous_generateFrom_iff]
  rintro _ ⟨I, rfl⟩
  have he : (toSpectrum : X → MaxDSpectrum (Ideal (Columns X))) ⁻¹'
      {p | ¬ I ≤ p.val} = ⋃ A : I, trace A.val.val := by
    ext x
    rw [mem_iUnion]
    change (¬ I ≤ pointIdeal x) ↔ _
    rw [← Ideal.coe_subset_coe, Set.not_subset]
    exact ⟨fun ⟨A, hAI, hx⟩ => ⟨⟨A, hAI⟩, not_not.mp hx⟩,
      fun ⟨A, hx⟩ => ⟨A.val, A.property, fun h => h hx⟩⟩
  rw [he]
  exact isOpen_iUnion fun A => A.val.property.1

private noncomputable def spectrumHomeomorph [T1Space X] [CompactSpace X] :
    X ≃ₜ MaxDSpectrum (Ideal (Columns X)) := by
  classical
  let e := Equiv.ofBijective toSpectrum (toSpectrum_bijective (X := X))
  refine ⟨e, toSpectrum_continuous, continuous_def.mpr ?_⟩
  intro U hU
  have he : e.symm ⁻¹' U = {p | ¬ Ideal.principal (liftOpen U hU) ≤ p.val} := by
    ext p
    obtain ⟨x, rfl⟩ := e.surjective p
    change e.symm (e x) ∈ U ↔ ¬ Ideal.principal (liftOpen U hU) ≤ pointIdeal x
    rw [Equiv.symm_apply_apply, Ideal.principal_le_iff]
    change x ∈ U ↔ ¬ x ∉ trace (liftOpen U hU).val
    rw [trace_liftOpen, not_not]
  change IsOpen (e.symm ⁻¹' U)
  rw [he]
  exact isOpen_generateFrom_of_mem ⟨Ideal.principal (liftOpen U hU), rfl⟩

end ColumnLattice

end OMA.ArithmeticSpectrum

open OMA.ArithmeticSpectrum in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_08547.main := by
  intro X _ _ _
  refine ⟨Ideal (Columns X), idealFrame, sSup_compacts, ?_, ⟨spectrumHomeomorph⟩⟩
  intro k l hk hl
  obtain ⟨a, rfl⟩ := exists_principal_of_compact hk
  obtain ⟨b, rfl⟩ := exists_principal_of_compact hl
  rw [principal_inf]
  exact compact_principal _
