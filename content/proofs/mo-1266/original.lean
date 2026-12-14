import OMAStatements.S_mo_1266

namespace OMA.MO1266

open OMA.S_mo_1266

def unary {C : Type} : Bool ⊕ C → ℕ
  | .inl _ => 1
  | .inr _ => 0

-- A unary tree reads as a stream. After a nullary label appears, it stays fixed.
abbrev Stream (C : Type) :=
  {s : ℕ → Bool ⊕ C // ∀ n c, s n = .inr c → ∀ m, n ≤ m → s m = .inr c}

theorem trees_count {C : Type} (t : Trees (@unary C)) (u : List ℕ) :
    t.val u = t.val (List.replicate (u.count 0) 0) := by
  suffices ∀ (n : ℕ) (u : List ℕ),
      t.val (List.replicate n 0 ++ u) = t.val (List.replicate (n + u.count 0) 0) by
    simpa using this 0 u
  intro n u
  induction u generalizing n with
  | nil => simp
  | cons j v ih =>
    by_cases h : j = 0
    · subst j
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
      simpa [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)
    · have hj : unary (t.val (List.replicate n 0)) ≤ j := by
        cases t.val (List.replicate n 0) with
        | inl b => simp only [unary]; omega
        | inr c => simp [unary]
      rw [t.property _ _ _ hj, ih]
      simp [h]

theorem stop_trees {C : Type} (t : Trees (@unary C)) (n : ℕ) (c : C)
    (h : t.val (List.replicate n 0) = .inr c) (m : ℕ) (hm : n ≤ m) :
    t.val (List.replicate m 0) = .inr c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [List.replicate_add]
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [List.replicate_succ, t.property]
    · exact ih (by omega)
    · simp [h, unary]

def toStream {C : Type} (t : Trees (@unary C)) : Stream C :=
  ⟨fun n => t.val (List.replicate n 0), stop_trees t⟩

def toTrees {C : Type} (s : Stream C) : Trees (@unary C) :=
  ⟨fun u => s.val (u.count 0), by
    intro u j v hj
    by_cases h : j = 0
    · subst j
      have hj' : unary (s.val (u.count 0)) ≤ 0 := hj
      cases hs : s.val (u.count 0) with
      | inl b => simp [hs, unary] at hj'
      | inr c =>
        change s.val ((u ++ 0 :: v).count 0) = s.val ((u ++ v).count 0)
        rw [s.property _ _ hs, s.property _ _ hs]
        all_goals simp [List.count_append]
    · simp [List.count_append, h]⟩

def unaryHomeomorph {C : Type} [TopologicalSpace C] :
    Trees (@unary C) ≃ₜ Stream C where
  toFun := toStream
  invFun := toTrees
  left_inv t := by
    apply Subtype.ext
    funext u
    exact (trees_count t u).symm
  right_inv s := by
    apply Subtype.ext
    funext n
    change s.val ((List.replicate n 0).count 0) = s.val n
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    exact (continuous_apply (List.replicate n 0) :
      Continuous (fun f : List ℕ → Bool ⊕ C => f (List.replicate n 0))).comp
        continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro u
    exact (continuous_apply (List.count 0 u) :
      Continuous (fun f : ℕ → Bool ⊕ C => f (List.count 0 u))).comp continuous_subtype_val

def bits {C : Type} (s : Stream C) (n : ℕ) : Bool :=
  match s.val n with
  | .inl b => b
  | .inr _ => false

def infiniteStream {C : Type} (f : ℕ → Bool) : Stream C :=
  ⟨fun n => .inl (f n), by simp⟩

def finiteStream {C : Type} (f : ℕ → Bool) (t : ℕ) (c : C) : Stream C :=
  ⟨fun n => if n < t then .inl (f n) else .inr c, by
    intro n d hd m hm
    by_cases hn : n < t
    · simp [hn] at hd
    · have hm' : ¬ m < t := by omega
      simpa [hn, hm'] using hd⟩

theorem bits_finite {C : Type} {f : ℕ → Bool} {t : ℕ} {c : C}
    (h : ∀ n, t ≤ n → f n = false) :
    bits (finiteStream f t c) = f := by
  funext n
  by_cases hn : n < t
  · simp [bits, finiteStream, hn]
  · simp [bits, finiteStream, hn, h n (by omega)]

def IsStop {C : Type} (s : Stream C) (n : ℕ) : Prop :=
  ∃ c, s.val n = .inr c

theorem atStop_iff {C : Type} (f : ℕ → Bool) (t n : ℕ) (c : C) :
    IsStop (finiteStream f t c) n ↔ t ≤ n := by
  by_cases h : n < t
  · simp [IsStop, finiteStream, h, Nat.not_le_of_gt h]
  · simp [IsStop, finiteStream, h, Nat.le_of_not_gt h]

theorem notStop_eq {C : Type} {s : Stream C} {n : ℕ} (h : ¬ IsStop s n) :
    s.val n = .inl (bits s n) := by
  cases hs : s.val n with
  | inl b => simp [bits, hs]
  | inr c => exact (h ⟨c, hs⟩).elim

theorem stream_cases {C : Type} (s : Stream C) :
    s = infiniteStream (bits s) ∨ ∃ t c, (∀ n, t ≤ n → bits s n = false) ∧
      s = finiteStream (bits s) t c := by
  classical
  by_cases h : ∃ n, IsStop s n
  · obtain ⟨c, hc⟩ := Nat.find_spec h
    have hh : ∀ n, Nat.find h ≤ n → s.val n = .inr c := s.property _ _ hc
    refine Or.inr ⟨Nat.find h, c, fun n hn => by simp [bits, hh n hn], ?_⟩
    apply Subtype.ext
    funext n
    by_cases hn : n < Nat.find h
    · change s.val n = if n < Nat.find h then .inl (bits s n) else .inr c
      rw [if_pos hn]
      exact notStop_eq (Nat.find_min h hn)
    · change s.val n = if n < Nat.find h then .inl (bits s n) else .inr c
      rw [if_neg hn]
      exact hh n (by omega)
  · refine Or.inl (Subtype.ext (funext fun n => ?_))
    exact notStop_eq (fun hn => h ⟨n, hn⟩)

theorem finite_eq {C : Type} {f g : ℕ → Bool} {t u : ℕ} {c d : C}
    (h : finiteStream f t c = finiteStream g u d) : t = u ∧ c = d := by
  have ht : IsStop (finiteStream f t c) t := (atStop_iff ..).2 le_rfl
  have hu : IsStop (finiteStream g u d) u := (atStop_iff ..).2 le_rfl
  rw [h, atStop_iff] at ht
  rw [← h, atStop_iff] at hu
  obtain rfl : t = u := by omega
  have hv := congrArg (fun (s : Stream C) => s.val t) h
  exact ⟨rfl, by simpa [finiteStream] using hv⟩

theorem infinite_ne_finite {C : Type} (f g : ℕ → Bool) (t : ℕ) (c : C) :
    infiniteStream f ≠ finiteStream g t c := by
  intro h
  have hv := congrArg (fun (s : Stream C) => s.val t) h
  simp [infiniteStream, finiteStream] at hv

-- The index just after the last true bit in the prefix, or zero if there is none.
def anchor (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if f n then n+1 else anchor f n

theorem anchor_le (f : ℕ → Bool) (n : ℕ) : anchor f n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold anchor; split <;> omega

theorem anchor_congr {f g : ℕ → Bool} {n : ℕ}
    (h : ∀ j, j < n → f j = g j) : anchor f n = anchor g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [anchor, anchor, h n (by omega), ih (fun j hj => h j (by omega))]

theorem anchor_stable (f : ℕ → Bool) {t u : ℕ} (htu : t ≤ u)
    (h : ∀ n, t ≤ n → n < u → f n = false) : anchor f u = anchor f t := by
  induction u with
  | zero =>
    obtain rfl : t = 0 := by omega
    rfl
  | succ u ih =>
    by_cases he : t = u+1
    · rw [he]
    · rw [anchor, h u (by omega) (by omega), if_neg (by decide)]
      exact ih (by omega) (fun n hn hn' => h n hn (by omega))

theorem bits_after_anchor (f : ℕ → Bool) (u : ℕ) :
    ∀ n, anchor f u ≤ n → n < u → f n = false := by
  induction u with
  | zero => intro n _ hn; omega
  | succ u ih =>
    intro n hn hn'
    cases hu : f u with
    | true => simp [anchor, hu] at hn; omega
    | false =>
      by_cases h : n = u
      · rwa [h]
      · exact ih n (by simpa [anchor, hu] using hn) (by omega)

def tag (c : Bool) : ℕ := if c then 1 else 0

-- Double the trailing run of false bits and encode the old stop label in its parity.
def stretched (f : ℕ → Bool) (t : ℕ) (c : Bool) : ℕ :=
  t + (t - anchor f t) + tag c

theorem le_stretched (f : ℕ → Bool) (t : ℕ) (c : Bool) : t ≤ stretched f t c := by
  unfold stretched
  omega

def stopTag (s : Stream Bool) (n : ℕ) : Bool :=
  match s.val n with
  | .inl _ => false
  | .inr c => c

noncomputable def expand (s : Stream Bool) : Stream Unit := by
  classical
  exact if h : ∃ n, IsStop s n then
    finiteStream (bits s) (stretched (bits s) (Nat.find h) (stopTag s (Nat.find h))) ()
    else infiniteStream (bits s)

theorem expand_infinite (f : ℕ → Bool) :
    expand (infiniteStream f) = infiniteStream f := by
  have h : ¬ ∃ n, IsStop (infiniteStream (C := Bool) f) n := by
    simp [infiniteStream, IsStop]
  unfold expand
  rw [dif_neg h]
  rfl

theorem expand_finite {f : ℕ → Bool} {t : ℕ} {c : Bool}
    (h : ∀ n, t ≤ n → f n = false) :
    expand (finiteStream f t c) = finiteStream f (stretched f t c) () := by
  classical
  have hex : ∃ n, IsStop (finiteStream f t c) n := ⟨t, (atStop_iff ..).2 le_rfl⟩
  have hn : Nat.find hex = t :=
    le_antisymm (Nat.find_min' hex ((atStop_iff ..).2 le_rfl))
      ((atStop_iff ..).1 (Nat.find_spec hex))
  unfold expand
  rw [dif_pos hex, hn, bits_finite h]
  simp [stopTag, finiteStream]

theorem expand_injective : Function.Injective expand := by
  intro s z h
  rcases stream_cases s with hs | ⟨t,c,hf,hs⟩ <;>
    rcases stream_cases z with hz | ⟨u,d,hg,hz⟩
  · rw [hs, hz, expand_infinite, expand_infinite] at h
    have he := congrArg (bits (C := Unit)) h
    change bits s = bits z at he
    exact hs.trans ((congrArg infiniteStream he).trans hz.symm)
  · rw [hs, hz, expand_infinite, expand_finite hg] at h
    exact (infinite_ne_finite _ _ _ _ h).elim
  · rw [hs, hz, expand_finite hf, expand_infinite] at h
    exact (infinite_ne_finite _ _ _ _ h.symm).elim
  · let f := bits s
    let g := bits z
    have hs' : s = finiteStream f t c := hs
    have hz' : z = finiteStream g u d := hz
    rw [hs', hz', expand_finite hf, expand_finite hg] at h
    have hh : f = g := by
      have h' := congrArg bits h
      rwa [bits_finite (fun n hn => hf n ((le_stretched f t c).trans hn)),
        bits_finite (fun n hn => hg n ((le_stretched g u d).trans hn))] at h'
    have he := (finite_eq h).1
    change stretched f t c = stretched g u d at he
    have ha : anchor f t = anchor g u := by
      rw [← hh]
      rcases le_total t u with htu | hut
      · exact (anchor_stable f htu (fun n hn _ => hf n hn)).symm
      · exact anchor_stable f hut (fun n hn _ => by rw [hh]; exact hg n hn)
    have ht := anchor_le f t
    have hu := anchor_le g u
    unfold stretched at he
    rw [ha] at he ht
    have htu : t = u ∧ c = d := by
      cases c <;> cases d <;> simp [tag] at he ⊢ <;> omega
    rw [hs', hz', hh, htu.1, htu.2]

theorem expand_surjective : Function.Surjective expand := by
  intro s
  rcases stream_cases s with hs | ⟨u,⟨⟩,hf,hs⟩
  · exact ⟨infiniteStream (bits s), (expand_infinite _).trans hs.symm⟩
  · let f := bits s
    let l := anchor f u
    let t := l + (u-l)/2
    let c : Bool := decide ((u-l)%2 = 1)
    have hl : l ≤ u := anchor_le f u
    have hlt : l ≤ t := by dsimp [t]; omega
    have htu : t ≤ u := by dsimp [t]; omega
    have hft : ∀ n, t ≤ n → f n = false := by
      intro n hn
      by_cases hnu : n < u
      · exact bits_after_anchor f u n (hlt.trans hn) hnu
      · exact hf n (by omega)
    have ha : anchor f t = l := (anchor_stable f htu (fun n hn _ => hft n hn)).symm
    have hc : tag c = (u-l)%2 := by
      unfold c tag
      by_cases h : (u-l)%2 = 1
      · simp [h]
      · simp [h]; omega
    have ht : stretched f t c = u := by
      unfold stretched
      rw [ha, hc]
      dsimp [t] at *
      omega
    exact ⟨finiteStream f t c, by rw [expand_finite hft, ht, ← hs]⟩
theorem expand_live (s : Stream Bool) (n : ℕ) (h : ¬ IsStop s n) :
    (expand s).val n = .inl (bits s n) := by
  rcases stream_cases s with hs | ⟨t,c,hf,hs⟩
  · conv_lhs => rw [hs, expand_infinite]
    rfl
  · have ht : n < t := by
      rw [hs, atStop_iff] at h
      omega
    have hn : n < stretched (bits s) t c :=
      ht.trans_le (le_stretched _ _ _)
    conv_lhs => rw [hs, expand_finite hf]
    simp [finiteStream, hn]

theorem expand_prefix {s z : Stream Bool} (n : ℕ)
    (h : ∀ j, j ≤ n → s.val j = z.val j) :
    (expand s).val n = (expand z).val n := by
  have hj (j : ℕ) (hj : j ≤ n) : IsStop s j ↔ IsStop z j := by
    unfold IsStop
    rw [h j hj]
  have hb (j : ℕ) (hj : j ≤ n) : bits s j = bits z j := by
    unfold bits
    rw [h j hj]
  by_cases hsStop : IsStop s n
  · have hzStop := (hj n le_rfl).mp hsStop
    rcases stream_cases s with hs | ⟨t,c,hf,hs⟩
    · rw [hs] at hsStop
      simp [IsStop, infiniteStream] at hsStop
    rcases stream_cases z with hz | ⟨u,d,hg,hz⟩
    · rw [hz] at hzStop
      simp [IsStop, infiniteStream] at hzStop
    have st (j : ℕ) : IsStop s j ↔ t ≤ j := by rw [hs, atStop_iff]
    have zt (j : ℕ) : IsStop z j ↔ u ≤ j := by rw [hz, atStop_iff]
    have ht := (st n).mp hsStop
    have hu := (zt n).mp hzStop
    have htu : t = u := le_antisymm
      ((st u).mp ((hj u hu).mpr ((zt u).mpr le_rfl)))
      ((zt t).mp ((hj t ht).mp ((st t).mpr le_rfl)))
    subst u
    have hcd : c = d := by
      have he := h t ht
      rw [hs, hz] at he
      simpa [finiteStream] using he
    subst d
    have ha : anchor (bits s) t = anchor (bits z) t :=
      anchor_congr (fun j hj => hb j (hj.le.trans ht))
    have he : stretched (bits s) t c = stretched (bits z) t c := by
      unfold stretched
      rw [ha]
    rw [congrArg expand hs, congrArg expand hz, expand_finite hf, expand_finite hg]
    change (if n < stretched (bits s) t c then Sum.inl (bits s n) else Sum.inr ()) =
      (if n < stretched (bits z) t c then Sum.inl (bits z n) else Sum.inr ())
    rw [he, hb n le_rfl]
  · rw [expand_live s n hsStop, expand_live z n (fun hz => hsStop ((hj n le_rfl).mpr hz)),
      hb n le_rfl]

open Filter Topology

theorem continuous_eval (j : ℕ) : Continuous (fun s : Stream Bool => s.val j) :=
  (continuous_apply j : Continuous (fun f : ℕ → Bool ⊕ Bool => f j)).comp continuous_subtype_val

theorem continuous_expand : Continuous expand := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have h : ∀ᶠ z : Stream Bool in 𝓝 s, ∀ j ∈ Finset.range (n+1), z.val j = s.val j :=
    (Filter.eventually_all_finset _).mpr fun j _ => by
      have hc : ContinuousAt (fun z : Stream Bool => z.val j) s := (continuous_eval j).continuousAt
      simpa only [ContinuousAt, nhds_discrete, Filter.tendsto_pure] using hc
  change Tendsto (fun z : Stream Bool => (expand z).val n) (𝓝 s) (𝓝 ((expand s).val n))
  rw [nhds_discrete (Bool ⊕ Unit), Filter.tendsto_pure]
  exact h.mono fun z hz => expand_prefix n fun j hj => hz j (Finset.mem_range.mpr (by omega))

theorem compact_stream : CompactSpace (Stream Bool) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  have h : {s : ℕ → Bool ⊕ Bool | ∀ n c, s n = .inr c → ∀ m, n ≤ m → s m = .inr c} =
      ⋂ n : ℕ, ⋂ c : Bool, ⋂ m : ℕ, ⋂ (_ : n ≤ m),
        {s : ℕ → Bool ⊕ Bool | s n = .inr c → s m = .inr c} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hs n c m hm hn => hs n c hn m hm, fun hs n c hn m hm => hs n c m hm hn⟩
  apply (congrArg IsClosed h).mpr
  refine isClosed_iInter fun n => isClosed_iInter fun c => isClosed_iInter fun m =>
    isClosed_iInter fun _ => ?_
  have he : Continuous (fun s : ℕ → Bool ⊕ Bool => s n) := continuous_apply n
  exact isClosed_imp
    ((isOpen_discrete ({Sum.inr c} : Set (Bool ⊕ Bool))).preimage he)
    (isClosed_eq (continuous_apply m) continuous_const)

noncomputable def expandHomeomorph : Stream Bool ≃ₜ Stream Unit := by
  letI := compact_stream
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective expand ⟨expand_injective, expand_surjective⟩) continuous_expand

theorem value_bool (x : ℂ) : value (@unary Bool) x = 2 * x + 2 := by
  simp [value, Fintype.sum_sum_type, unary]

theorem value_unit (x : ℂ) : value (@unary Unit) x = 2 * x + 1 := by
  simp [value, Fintype.sum_sum_type, unary]

end OMA.MO1266

open OMA.S_mo_1266 OMA.MO1266

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_1266.main) := by
  intro h
  have hp : ¬ ∃ k : ℕ, ∀ x : ℂ, value (@unary Bool) x = x + k := by
    rintro ⟨k,hk⟩
    have h0 := hk 0
    have h1 := hk 1
    rw [value_bool] at h0 h1
    have he : (1 : ℂ) = 0 := by linear_combination h1 - h0
    exact one_ne_zero he
  have hq : ¬ ∃ k : ℕ, ∀ x : ℂ, value (@unary Unit) x = x + k := by
    rintro ⟨k,hk⟩
    have h0 := hk 0
    have h1 := hk 1
    rw [value_unit] at h0 h1
    have he : (1 : ℂ) = 0 := by linear_combination h1 - h0
    exact one_ne_zero he
  have he : Nonempty (Trees (@unary Bool) ≃ₜ Trees (@unary Unit)) :=
    ⟨unaryHomeomorph.trans (expandHomeomorph.trans unaryHomeomorph.symm)⟩
  obtain ⟨x,hx,hy⟩ := h _ _ _ _ hp hq he
  rw [value_bool] at hx
  rw [value_unit] at hy
  exact one_ne_zero (show (1 : ℂ) = 0 by linear_combination hx - hy)
