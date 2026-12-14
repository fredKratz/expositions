import OMAStatements.S_arxiv_2609_01866

/-!
# A cyclic-action counterexample for the multiorbital polynomial

The two actions use the star with 242 leaves. The subgroup sum is from Melanie
Gerling, *The Multiorbital Bivariate Chromatic Polynomial*, arXiv:2609.01866v5, §3.8.
-/

open scoped BigOperators

namespace MultiorbitalC30

private def cycleLength (i : Fin 8) : ℕ := ![1, 2, 3, 5, 6, 10, 15, 30] i

def multiplicityA (i : Fin 8) : ℕ := ![17, 52, 0, 0, 6, 4, 3, 0] i

def multiplicityB (i : Fin 8) : ℕ := ![0, 68, 7, 5, 0, 0, 0, 2] i

private theorem cycleLength_dvd (i : Fin 8) : cycleLength i ∣ 30 :=
  (show ∀ i : Fin 8, cycleLength i ∣ 30 by decide) i

private instance (i : Fin 8) : NeZero (cycleLength i) :=
  ⟨(show ∀ i : Fin 8, cycleLength i ≠ 0 by decide) i⟩

/-- Points on the leaf cycles of a permutation action of `ZMod 30`. -/
def Leaves (multiplicity : Fin 8 → ℕ) :=
  Σ i : Fin 8, Fin (multiplicity i) × ZMod (cycleLength i)

instance (multiplicity : Fin 8 → ℕ) : Fintype (Leaves multiplicity) := by
  unfold Leaves
  infer_instance

private def reduce (i : Fin 8) : ZMod 30 →+* ZMod (cycleLength i) :=
  ZMod.castHom (cycleLength_dvd i) _

private def act (multiplicity : Fin 8 → ℕ) (g : ZMod 30) (x : Leaves multiplicity) :
    Leaves multiplicity := ⟨x.1, x.2.1, reduce x.1 g + x.2.2⟩

instance (multiplicity : Fin 8 → ℕ) : AddAction (ZMod 30) (Leaves multiplicity) where
  vadd := act multiplicity
  zero_vadd := by
    rintro ⟨i, j, x⟩
    change act multiplicity 0 ⟨i, j, x⟩ = ⟨i, j, x⟩
    simp [act]
    rfl
  add_vadd := by
    rintro g h ⟨i, j, x⟩
    change act multiplicity (g + h) ⟨i, j, x⟩ =
      act multiplicity g (act multiplicity h ⟨i, j, x⟩)
    simp [act, add_assoc]
    rfl

private theorem act_faithful (m : Fin 8 → ℕ)
    (hm : ∀ g : ZMod 30, (∀ i, 0 < m i → reduce i g = 0) → g = 0) :
    ∀ g : ZMod 30, (∀ x : Leaves m, g +ᵥ x = x) → g = 0 := by
  intro g hg
  apply hm g
  intro i hi
  have h := hg ⟨i, ⟨0, hi⟩, 0⟩
  change (⟨i, ⟨0, hi⟩, reduce i g + 0⟩ : Leaves m) = ⟨i, ⟨0, hi⟩, 0⟩ at h
  simpa using h

private theorem actionA_faithful :
    ∀ g : ZMod 30, (∀ x : Leaves multiplicityA, g +ᵥ x = x) → g = 0 := by
  apply act_faithful
  decide

private theorem actionB_faithful :
    ∀ g : ZMod 30, (∀ x : Leaves multiplicityB, g +ᵥ x = x) → g = 0 := by
  apply act_faithful
  decide

private theorem mem_zmultiples_iff_mul {n : ℕ} [NeZero n] {a b : ZMod n} :
    a ∈ AddSubgroup.zmultiples b ↔ ∃ c : ZMod n, c * b = a := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [zsmul_eq_mul]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c.val, by rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]⟩

private theorem mem_zmultiples_iff_gcd_dvd {n : ℕ} [NeZero n] {a b : ZMod n} :
    a ∈ AddSubgroup.zmultiples b ↔ Nat.gcd b.val n ∣ a.val := by
  let d := Nat.gcd b.val n
  have hd : d ∣ n := Nat.gcd_dvd_right _ _
  let f : ZMod n →+* ZMod d := ZMod.castHom hd _
  rw [mem_zmultiples_iff_mul]
  constructor
  · rintro ⟨c, rfl⟩
    have hb : f b = 0 := by
      rw [← ZMod.natCast_zmod_val b, map_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.gcd_dvd_left _ _
    have h : f (c * b) = 0 := by simp [hb]
    rw [← ZMod.natCast_zmod_val (c * b), map_natCast, ZMod.natCast_eq_zero_iff] at h
    exact h
  · rintro ⟨k, hk⟩
    refine ⟨(k : ZMod n) * b⁻¹, ?_⟩
    rw [mul_assoc, mul_comm b⁻¹ b, ZMod.mul_inv_eq_gcd, ← Nat.cast_mul, mul_comm k,
      ← hk, ZMod.natCast_zmod_val]

private theorem quot_card {n : ℕ} [NeZero n] (b : ZMod n) :
    Nat.card (ZMod n ⧸ AddSubgroup.zmultiples b) = Nat.gcd n b.val := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples b)
  have horder : addOrderOf b = n / n.gcd b.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val b]
    exact ZMod.addOrderOf_coe b.val (NeZero.ne n)
  rw [Nat.card_zmod, Nat.card_zmultiples, horder] at h
  have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left n b.val)
  have hpos : 0 < n / n.gcd b.val := by
    apply Nat.div_pos (Nat.gcd_le_left _ (Nat.pos_of_ne_zero (NeZero.ne n)))
    exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne n))
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← h, mul_comm, hmul]

private def orbitProjection {m : Fin 8 → ℕ} (g : ZMod 30) (x : Leaves m) :
    Σ i : Fin 8, Fin (m i) × (ZMod (cycleLength i) ⧸ AddSubgroup.zmultiples (reduce i g)) :=
  ⟨x.1, x.2.1, QuotientAddGroup.mk x.2.2⟩

private theorem orbit_projection_iff {m : Fin 8 → ℕ} {g : ZMod 30} (x y : Leaves m) :
    AddAction.orbitRel (AddSubgroup.zmultiples g) (Leaves m) x y ↔
      orbitProjection g x = orbitProjection g y := by
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  rcases x with ⟨i, j, x⟩
  rcases y with ⟨k, l, y⟩
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    change (⟨k, l, reduce k a + y⟩ : Leaves m) = ⟨i, j, x⟩ at h
    cases h
    have hq : (QuotientAddGroup.mk (reduce i a + y) :
        ZMod (cycleLength i) ⧸ AddSubgroup.zmultiples (reduce i g)) =
        QuotientAddGroup.mk y := by
      rw [QuotientAddGroup.eq_iff_sub_mem, add_sub_cancel_right]
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z, (map_zsmul (reduce i) z g).symm⟩
    exact congrArg (fun q => (⟨i, j, q⟩ : Σ i : Fin 8, Fin (m i) ×
      (ZMod (cycleLength i) ⧸ AddSubgroup.zmultiples (reduce i g)))) hq
  · intro h
    have hik : i = k := congrArg Sigma.fst h
    subst k
    change (⟨i, j, QuotientAddGroup.mk x⟩ :
      Σ i : Fin 8, Fin (m i) × (ZMod (cycleLength i) ⧸ AddSubgroup.zmultiples (reduce i g))) =
      ⟨i, l, QuotientAddGroup.mk y⟩ at h
    have hp := Sigma.mk.inj_iff.mp h |>.2
    have hh := Prod.mk.inj (eq_of_heq hp)
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq_iff_sub_mem.mp hh.2)
    refine ⟨⟨z • g, AddSubgroup.mem_zmultiples_iff.mpr ⟨z, rfl⟩⟩, ?_⟩
    change (⟨i, l, reduce i (z • g) + y⟩ : Leaves m) = ⟨i, j, x⟩
    rw [hh.1, map_zsmul, hz, sub_add_cancel]

private noncomputable def orbitEquiv (m : Fin 8 → ℕ) (g : ZMod 30) :
    AddAction.orbitRel.Quotient (AddSubgroup.zmultiples g) (Leaves m) ≃
      Σ i : Fin 8, Fin (m i) × (ZMod (cycleLength i) ⧸ AddSubgroup.zmultiples (reduce i g)) := by
  let f := Quotient.lift (orbitProjection (m := m) g)
    (fun x y h => (orbit_projection_iff x y).mp h)
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    exact Quotient.sound ((orbit_projection_iff a b).mpr h)
  · rintro ⟨i, j, z⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨Quotient.mk'' ⟨i, j, x⟩, rfl⟩

/-- Number of leaf orbits of an element, expressed by its quotient action. -/
noncomputable def leafOrbits (m : Fin 8 → ℕ) (g : ZMod 30) : ℕ :=
  Nat.card (AddAction.orbitRel.Quotient (AddSubgroup.zmultiples g) (Leaves m))

private def orbitCount (m : Fin 8 → ℕ) (g : ZMod 30) : ℕ :=
  ∑ i : Fin 8, m i * Nat.gcd (cycleLength i) (reduce i g).val

private theorem leafOrbits_eq (m : Fin 8 → ℕ) (g : ZMod 30) :
    leafOrbits m g = orbitCount m g := by
  unfold leafOrbits orbitCount
  rw [Nat.card_congr (orbitEquiv m g), Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin, quot_card]

private def cyclicSubgroup (i : Fin 8) : AddSubgroup (ZMod 30) :=
  AddSubgroup.zmultiples (cycleLength i : ZMod 30)

private theorem gcd_len (i : Fin 8) : Nat.gcd ((cycleLength i : ZMod 30).val) 30 =
    cycleLength i :=
  (show ∀ i : Fin 8, Nat.gcd ((cycleLength i : ZMod 30).val) 30 = cycleLength i by decide) i

private theorem cyclicSubgroup_mem (i : Fin 8) (g : ZMod 30) :
    g ∈ cyclicSubgroup i ↔ cycleLength i ∣ g.val := by
  rw [cyclicSubgroup, mem_zmultiples_iff_gcd_dvd, gcd_len]

private theorem cyclicSubgroup_card (i : Fin 8) : Nat.card (cyclicSubgroup i) =
    30 / cycleLength i := by
  rw [cyclicSubgroup, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by decide),
    Nat.gcd_eq_right (cycleLength_dvd i)]

private noncomputable def subgroups : Fin 8 ≃ AddSubgroup (ZMod 30) := by
  apply Equiv.ofBijective cyclicSubgroup
  constructor
  · intro i j hij
    have hcard := congrArg (fun H : AddSubgroup (ZMod 30) => Nat.card H) hij
    simp only [cyclicSubgroup_card] at hcard
    exact (show ∀ i j : Fin 8, 30 / cycleLength i = 30 / cycleLength j → i = j by decide) i j hcard
  · intro H
    have hCyclic : IsAddCyclic H := inferInstance
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).mp hCyclic
    obtain ⟨i, hi⟩ := (show ∀ g : ZMod 30,
        ∃ i : Fin 8, cycleLength i = Nat.gcd g.val 30 by decide) g
    refine ⟨i, ?_⟩
    rw [← hg]
    ext a
    rw [cyclicSubgroup_mem, mem_zmultiples_iff_gcd_dvd, hi]

private noncomputable instance : Fintype (AddSubgroup (ZMod 30)) :=
  Fintype.ofEquiv (Fin 8) subgroups

private def scaledWeight (g : ZMod 30) : ℕ :=
  ∑ i : Fin 8, if cycleLength i ∣ g.val then cycleLength i else 0

/-- The rational multiplier contributed by subgroups containing the element `g`. -/
noncomputable def subgroupWeight (g : ZMod 30) : ℚ := by
  classical
  exact ∑ H : AddSubgroup (ZMod 30), if g ∈ H then 1 / (Nat.card H : ℚ) else 0

private theorem subgroupWeight_eq (g : ZMod 30) : subgroupWeight g = (scaledWeight g : ℚ) / 30 := by
  classical
  unfold subgroupWeight scaledWeight
  rw [← Fintype.sum_equiv subgroups _ _ (fun _ => rfl), Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change (if g ∈ cyclicSubgroup i then 1 / (Nat.card (cyclicSubgroup i) : ℚ) else 0) = _
  rw [cyclicSubgroup_mem, cyclicSubgroup_card]
  split_ifs with h
  · have hmul : (↑(30 / cycleLength i) : ℚ) * (↑(cycleLength i) : ℚ) = 30 := by
      exact_mod_cast Nat.div_mul_cancel (cycleLength_dvd i)
    have hn : (↑(30 / cycleLength i) : ℚ) ≠ 0 := by
      intro hz
      simp [hz] at hmul
    apply (div_eq_div_iff hn (by norm_num)).2
    simpa [mul_comm] using hmul.symm
  · simp

private def histogram (m : Fin 8 → ℕ) (w : ZMod 30 → ℕ) (k : ℕ) : ℕ :=
  ∑ g : ZMod 30, if orbitCount m g = k then w g else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem histogram_equal : ∀ k : Fin 243,
    histogram multiplicityA scaledWeight k = histogram multiplicityB scaledWeight k := by decide

private theorem boundsA (g : ZMod 30) : orbitCount multiplicityA g < 243 :=
  (show ∀ g : ZMod 30, orbitCount multiplicityA g < 243 by decide) g

private theorem boundsB (g : ZMod 30) : orbitCount multiplicityB g < 243 :=
  (show ∀ g : ZMod 30, orbitCount multiplicityB g < 243 by decide) g

private theorem weighted_sum_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ g : ZMod 30, scaledWeight g • f (orbitCount multiplicityA g)) =
      ∑ g : ZMod 30, scaledWeight g • f (orbitCount multiplicityB g) := by
  have group_sum (m : Fin 8 → ℕ) (hm : ∀ g, orbitCount m g < 243) :
      (∑ g : ZMod 30, scaledWeight g • f (orbitCount m g)) =
        ∑ k ∈ Finset.range 243, histogram m scaledWeight k • f k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := orbitCount m)
      (fun g _ => Finset.mem_range.mpr (hm g))]
    apply Finset.sum_congr rfl
    intro k _
    unfold histogram
    rw [← Finset.sum_filter, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro g hg
    rw [(Finset.mem_filter.mp hg).2]
  rw [group_sum multiplicityA boundsA, group_sum multiplicityB boundsB]
  apply Finset.sum_congr rfl
  intro k hk
  rw [histogram_equal ⟨k, Finset.mem_range.mp hk⟩]

end MultiorbitalC30

namespace MultiorbitalC30

namespace StatementBridge

open OMA.S_arxiv_2609_01866

private theorem bot_fixedCount (m : Fin 8 → ℕ) (g : ZMod 30) (x y : ℕ) :
    fixedCount (⊥ : SimpleGraph (Leaves m)) g x y = x ^ leafOrbits m g := by
  let Q := AddAction.orbitRel.Quotient (AddSubgroup.zmultiples g) (Leaves m)
  let p : (Q → Fin x) → Prop := fun color =>
    ∀ u v : Leaves m, (⊥ : SimpleGraph (Leaves m)).Adj u v →
      (color (Quotient.mk'' u)).val < y → (color (Quotient.mk'' v)).val < y →
        color (Quotient.mk'' u) ≠ color (Quotient.mk'' v)
  let e : { c : Q → Fin x // p c } ≃ (Q → Fin x) :=
    ⟨Subtype.val, fun c => ⟨c, by simp [p]⟩, fun _ => rfl, fun _ => rfl⟩
  unfold fixedCount leafOrbits
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

private theorem weight_eq (g : ZMod 30) :
    OMA.S_arxiv_2609_01866.subgroupWeight g = MultiorbitalC30.subgroupWeight g := by
  classical
  unfold OMA.S_arxiv_2609_01866.subgroupWeight MultiorbitalC30.subgroupWeight
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext H
  simp

private theorem bot_multiorbital (m : Fin 8 → ℕ) (x y : ℕ) :
    OMA.S_arxiv_2609_01866.multiorbital (G := ZMod 30) (⊥ : SimpleGraph (Leaves m)) x y =
      (1 / 30 : ℚ) * ∑ g : ZMod 30, scaledWeight g • (x : ℚ) ^ orbitCount m g := by
  unfold OMA.S_arxiv_2609_01866.multiorbital
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [weight_eq, subgroupWeight_eq, bot_fixedCount, leafOrbits_eq, Nat.cast_pow, nsmul_eq_mul]
  ring

private theorem bot_orbital (m : Fin 8 → ℕ) (x y : ℕ) :
    OMA.S_arxiv_2609_01866.orbital (G := ZMod 30) (⊥ : SimpleGraph (Leaves m)) x y =
      (∑ g : ZMod 30, (x : ℚ) ^ orbitCount m g) / 30 := by
  unfold OMA.S_arxiv_2609_01866.orbital
  simp only [bot_fixedCount, leafOrbits_eq, Nat.cast_pow, ZMod.card, Nat.cast_ofNat]

private theorem bot_multiorbitals_equal (x y : ℕ) :
    OMA.S_arxiv_2609_01866.multiorbital (G := ZMod 30)
        (⊥ : SimpleGraph (Leaves multiplicityA)) x y =
      OMA.S_arxiv_2609_01866.multiorbital (G := ZMod 30)
        (⊥ : SimpleGraph (Leaves multiplicityB)) x y := by
  rw [bot_multiorbital, bot_multiorbital, weighted_sum_eq]

private theorem bot_orbitals_unequal :
    OMA.S_arxiv_2609_01866.orbital (G := ZMod 30) (⊥ : SimpleGraph (Leaves multiplicityA)) 2 0 ≠
      OMA.S_arxiv_2609_01866.orbital (G := ZMod 30) (⊥ : SimpleGraph (Leaves multiplicityB)) 2 0 := by
  rw [bot_orbital, bot_orbital]
  norm_cast
  intro h
  have hc := congrArg (fun q : ℚ => q * 30) h
  simp only [div_mul_cancel₀ _ (by norm_num : (30 : ℚ) ≠ 0)] at hc
  have hn : (∑ g : ZMod 30, (2 : ℕ) ^ orbitCount multiplicityA g) ≠
      ∑ g : ZMod 30, (2 : ℕ) ^ orbitCount multiplicityB g := by decide
  apply hn
  exact_mod_cast hc

theorem disproveStatement :
    ¬ (type_of% @OMA.S_arxiv_2609_01866.main) := by
  intro h
  apply bot_orbitals_unequal
  exact h (ZMod 30) (Leaves multiplicityA) (Leaves multiplicityB) ⊥ ⊥
    (by simp [PreservesAdj]) (by simp [PreservesAdj]) actionA_faithful actionB_faithful
    (fun x y _ => bot_multiorbitals_equal x y) 2 0 (by decide)

end StatementBridge

end MultiorbitalC30

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_01866.main) :=
  MultiorbitalC30.StatementBridge.disproveStatement
