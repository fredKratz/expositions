import OMAStatements.S_arxiv_2609_32786

open scoped BigOperators
open Finset Set OMA.S_arxiv_2609_32786

private theorem pair_with {m : ℕ} {z : Fin m} {e : Edge m} (hz : z ∈ e.val) :
    ∃ a : Fin m, a ≠ z ∧ e.val = {z, a} := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp e.property
  rw [he] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ⟨b, hab.symm, he⟩
  · exact ⟨a, hab, he.trans (Finset.pair_comm _ _)⟩

private def edgePair {m : ℕ} (a b : Fin m) (h : a ≠ b) : Edge m :=
  ⟨{a, b}, Finset.card_pair h⟩

private theorem zero_ne_last (n : ℕ) : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := by
  intro h
  have := congrArg Fin.val h
  simp at this

private theorem one_ne_last (n : ℕ) : (1 : Fin (n + 3)) ≠ Fin.last (n + 2) := by
  intro h
  have := congrArg Fin.val h
  simp at this

private def baseEdge (n : ℕ) : Edge (n + 3) := edgePair 0 1 (by simp)

private def throughZero {n : ℕ} (a : Fin (n + 3)) : Edge (n + 3) :=
  if h : a = 0 then baseEdge n else edgePair a 0 h

private theorem mem_throughZero {n : ℕ} (a : Fin (n + 3)) : a ∈ (throughZero a).val := by
  by_cases h : a = 0 <;> simp [throughZero, h, baseEdge, edgePair]

private theorem zero_mem_throughZero {n : ℕ} (a : Fin (n + 3)) :
    0 ∈ (throughZero a).val := by
  by_cases h : a = 0 <;> simp [throughZero, h, baseEdge, edgePair]

private theorem last_not_mem_throughZero {n : ℕ} {a : Fin (n + 3)}
    (h : a ≠ Fin.last (n + 2)) : Fin.last (n + 2) ∉ (throughZero a).val := by
  by_cases ha : a = 0 <;>
    simp [throughZero, ha, baseEdge, edgePair, h.symm, (zero_ne_last n).symm, (one_ne_last n).symm]

private noncomputable def replaceLast {n : ℕ} (e : Edge (n + 3)) : Edge (n + 3) :=
  if h : Fin.last (n + 2) ∈ e.val then throughZero (Classical.choose (pair_with h)) else e

private theorem replace_keeps {n : ℕ} {e : Edge (n + 3)} {a : Fin (n + 3)} (ha : a ∈ e.val)
    (hn : a ≠ Fin.last (n + 2)) : a ∈ (replaceLast e).val := by
  by_cases h : Fin.last (n + 2) ∈ e.val
  · have he := (Classical.choose_spec (pair_with h)).2
    rw [he] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton, hn, false_or] at ha
    rw [replaceLast, dif_pos h, ha]
    exact mem_throughZero _
  · rwa [replaceLast, dif_neg h]

private theorem push_stays_in_facet {n : ℕ} {e c : Edge (n + 3)}
    (hc : Fin.last (n + 2) ∉ c.val) (he : (e.val ∩ c.val).Nonempty) :
    ((replaceLast e).val ∩ c.val).Nonempty := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨hae, hac⟩ := Finset.mem_inter.mp ha
  exact ⟨a, Finset.mem_inter.mpr ⟨replace_keeps hae (fun h => hc (h ▸ hac)), hac⟩⟩

private theorem push_stays_in_cone {n : ℕ} {e c : Edge (n + 3)}
    {a : Fin (n + 3)} (hcenter : c.val = {Fin.last (n + 2), a})
    (he : (e.val ∩ c.val).Nonempty) : ((replaceLast e).val ∩ (throughZero a).val).Nonempty := by
  by_cases h : Fin.last (n + 2) ∈ e.val
  · rw [replaceLast, dif_pos h]
    exact ⟨0, Finset.mem_inter.mpr ⟨zero_mem_throughZero _, zero_mem_throughZero _⟩⟩
  · rw [replaceLast, dif_neg h]
    obtain ⟨b, hb⟩ := he
    obtain ⟨hbe, hbc⟩ := Finset.mem_inter.mp hb
    have ha : b = a := by
      rw [hcenter] at hbc
      simpa [Finset.mem_insert, Finset.mem_singleton, show b ≠ Fin.last (n + 2) from
        fun hbl => h (hbl ▸ hbe)] using hbc
    exact ⟨a, Finset.mem_inter.mpr ⟨ha ▸ hbe, mem_throughZero a⟩⟩

private noncomputable def transfer {m : ℕ} (r : Edge m → Edge m)
    (x : Edge m → ℝ) (f : Edge m) : ℝ :=
  ∑ e, if r e = f then x e else 0

private theorem transfer_nonneg {m : ℕ} (r : Edge m → Edge m) {x : Edge m → ℝ}
    (hx : ∀ e, 0 ≤ x e) (f : Edge m) : 0 ≤ transfer r x f := by
  classical
  exact Finset.sum_nonneg (fun e _ => by split <;> simp [hx])

private theorem transfer_sum {m : ℕ} (r : Edge m → Edge m) (x : Edge m → ℝ) :
    ∑ f, transfer r x f = ∑ e, x e := by
  classical
  simp [transfer, Finset.sum_comm (s := (univ : Finset (Edge m))) (t := univ)]

private theorem transfer_support {m : ℕ} {r : Edge m → Edge m} {x : Edge m → ℝ}
    {f : Edge m} (hf : transfer r x f ≠ 0) :
    ∃ e, x e ≠ 0 ∧ r e = f := by
  classical
  by_contra! hn
  apply hf
  unfold transfer
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : r e = f
  · by_cases hx : x e = 0
    · simp [hx]
    · exact (hn e hx h).elim
  · simp [h]

private theorem continuous_transfer {m : ℕ} (r : Edge m → Edge m) :
    Continuous (transfer r) := by
  classical
  apply continuous_pi
  intro f
  apply continuous_finsetSum
  intro e _
  by_cases h : r e = f
  · simpa [h] using (continuous_apply e : Continuous (fun x : Edge m → ℝ => x e))
  · simpa [h] using (continuous_const : Continuous (fun _ : Edge m → ℝ => (0 : ℝ)))

private theorem same_facet_homotopic {X : Type*} [TopologicalSpace X] {m : ℕ} {last : Fin m}
    (f g : C(X, ↥(K₂ last)))
    (hcover : ∀ x, ∃ c : Edge m, last ∉ c.val ∧ ∀ e,
      (f x).val e ≠ 0 ∨ (g x).val e ≠ 0 → (e.val ∩ c.val).Nonempty) :
    f.Homotopic g := by
  let interp (z : unitInterval × X) (e : Edge m) : ℝ :=
    (1 - (z.1 : ℝ)) * (f z.2).val e + (z.1 : ℝ) * (g z.2).val e
  have mem₂ (z : unitInterval × X) : interp z ∈ K₂ last := by
    have hf := (f z.2).property
    have hg := (g z.2).property
    change (_ ∧ _ ∧ _) at hf hg ⊢
    refine ⟨fun e => ?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one z.1)) (hf.1 e))
        (mul_nonneg (unitInterval.nonneg z.1) (hg.1 e))
    · simp only [interp, Finset.sum_add_distrib, ← Finset.mul_sum, hf.2.1, hg.2.1]
      ring
    · obtain ⟨c, hc, h⟩ := hcover z.2
      refine ⟨c, hc, fun e he => h e ?_⟩
      by_contra! hn
      apply he
      simp [interp, hn.1, hn.2]
  have hf : Continuous (fun x : X => (f x).val) :=
    continuous_subtype_val.comp f.continuous
  have hg : Continuous (fun x : X => (g x).val) :=
    continuous_subtype_val.comp g.continuous
  have hcontinuous : Continuous interp := by
    apply continuous_pi
    intro e
    change Continuous (fun z : unitInterval × X =>
      (1 - (z.1 : ℝ)) * (f z.2).val e + (z.1 : ℝ) * (g z.2).val e)
    have ht : Continuous (fun z : unitInterval × X => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hfe : Continuous (fun z : unitInterval × X => (f z.2).val e) :=
      (continuous_apply e).comp (hf.comp continuous_snd)
    have hge : Continuous (fun z : unitInterval × X => (g z.2).val e) :=
      (continuous_apply e).comp (hg.comp continuous_snd)
    exact ((continuous_const.sub ht).mul hfe).add (ht.mul hge)
  refine ⟨⟨⟨fun z => ⟨interp z, mem₂ z⟩, hcontinuous.subtype_mk mem₂⟩, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    funext e
    simp [interp]
  · intro x
    apply Subtype.ext
    funext e
    simp [interp]

private noncomputable def collapseMap (n : ℕ) :
    C(↥(K₁ (Fin.last (n + 2)) ∩ K₂ (Fin.last (n + 2))), ↥(K₂ (Fin.last (n + 2)))) := by
  let out (x : ↥(K₁ (Fin.last (n + 2)) ∩ K₂ (Fin.last (n + 2)))) :=
    transfer replaceLast x.val
  have h (x : ↥(K₁ (Fin.last (n + 2)) ∩ K₂ (Fin.last (n + 2)))) :
      out x ∈ K₂ (Fin.last (n + 2)) := by
    obtain ⟨hp, hsum, c, hc, hfac⟩ := x.property.2
    refine ⟨transfer_nonneg _ hp, (transfer_sum _ _).trans hsum, c, hc, ?_⟩
    intro f hf
    obtain ⟨e, he, rfl⟩ := transfer_support hf
    exact push_stays_in_facet hc (hfac e he)
  exact ⟨fun x => ⟨out x, h x⟩, (continuous_transfer _ |>.comp continuous_subtype_val).subtype_mk h⟩

private noncomputable def anchor (n : ℕ) : ↥(K₂ (Fin.last (n + 2))) := by
  classical
  refine ⟨fun e => if e = baseEdge n then 1 else 0, ?_⟩
  refine ⟨fun e => by by_cases h : e = baseEdge n <;> simp [h], by simp, baseEdge n, ?_, ?_⟩
  · exact last_not_mem_throughZero (a := 0) (zero_ne_last n)
  · intro e he
    by_cases h : e = baseEdge n
    · subst e
      exact ⟨0, Finset.mem_inter.mpr ⟨by simp [baseEdge, edgePair], by simp [baseEdge, edgePair]⟩⟩
    · simp [h] at he

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32786.main := by
  intro n
  classical
  refine ⟨anchor n, (same_facet_homotopic (inclusion _) (collapseMap n) ?_).trans
    (same_facet_homotopic (collapseMap n) (ContinuousMap.const _ (anchor n)) ?_)⟩
  · intro x
    obtain ⟨_, _, c, hc, hfac⟩ := x.property.2
    refine ⟨c, hc, ?_⟩
    rintro e (he | he)
    · exact hfac e he
    · change transfer replaceLast x.val e ≠ 0 at he
      obtain ⟨f, hf, h⟩ := transfer_support he
      rw [← h]
      exact push_stays_in_facet hc (hfac f hf)
  · intro x
    obtain ⟨_, _, c, hc, hfac⟩ := x.property.1
    obtain ⟨a, ha, hcenter⟩ := pair_with hc
    refine ⟨throughZero a, last_not_mem_throughZero ha, ?_⟩
    rintro e (he | he)
    · change transfer replaceLast x.val e ≠ 0 at he
      obtain ⟨f, hf, h⟩ := transfer_support he
      rw [← h]
      exact push_stays_in_cone hcenter (hfac f hf)
    · by_cases ht : e = baseEdge n
      · subst e
        exact ⟨0, Finset.mem_inter.mpr ⟨by simp [baseEdge, edgePair], zero_mem_throughZero a⟩⟩
      · change (if e = baseEdge n then (1 : ℝ) else 0) ≠ 0 at he
        simp [ht] at he
