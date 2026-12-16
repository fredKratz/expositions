import OMAStatements.S_oeis_a250065

/-!
Proof of the generating function and degree-13 binomial recurrence for A250065 (length-12 arrays
over 0..n with no window of seven consecutive entries in which the maximum of two entries equals
the minimum of the remaining five).

* Window condition. For seven entries `w`, `MaxPairEqMinRest w` holds iff no threshold `v` has
  exactly two entries `≤ v` (`window_iff`). Equivalently, `¬ MaxPairEqMinRest w` holds iff the
  count of entries `< v` never jumps from `≤ 1` to `≥ 3` when `v` increases by one (`not_cy_iff`).
* Threshold chains and binomial expansion. Grouping arrays by their strict threshold sets `Lt x v`
  expresses `a n` as `G n 4095`, the count of weakly increasing compatible chains of 12-bit masks
  (`a_eq_G`). Separating stuttering steps expresses `G n u` in terms of strict-chain counts `H k u`
  as `∑ k < 13, (n + 1).choose k * H k u` (`G_eq_sum_H`).
* Bad-state decomposition. Once every 7-entry window has at least two elements (`isBad u = false`),
  all subsequent strict-subset steps are unconstrained and counted by the Fubini triangle
  (`B_of_not_bad`). Decomposing strict chains at the first good state reduces `H m 4095` to a small
  DP over the 687 bad states (`r ≤ 6`), certified against packed 12-bit tables `tabH`.
* Recurrence and generating function. Because `a n` is a linear combination of `(n + 1).choose k`
  for `k ≤ 12`, its 13th forward difference vanishes identically, giving both the recurrence and
  the `(1 - X) ^ 13` generating function identity.
-/

namespace OMA.Helpers

open OMA.S_oeis_a250065 Finset

/-! ### The window condition -/

/-- Equivalent formulation of `MaxPairEqMinRest` using a 2-element subset `S` and threshold `v`. -/
def Cy (y : Fin 7 → ℕ) : Prop :=
  ∃ S ∈ (univ : Finset (Fin 7)).powersetCard 2, ∃ v, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧
    (∀ t ∉ S, v ≤ y t) ∧ (∃ t ∉ S, y t = v)

theorem maxPairEqMinRest_iff_cy (w : Fin 7 → ℕ) : MaxPairEqMinRest w ↔ Cy w := by
  constructor
  · rintro ⟨i, j, hij, hEq⟩
    refine ⟨{i, j}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair hij⟩,
      max (w i) (w j), ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact le_max_left _ _
      · rw [Finset.mem_singleton.1 ht']
        exact le_max_right _ _
    · rcases le_total (w i) (w j) with h | h
      · exact ⟨j, by simp, (max_eq_right h).symm⟩
      · exact ⟨i, by simp, (max_eq_left h).symm⟩
    · intro t ht
      have htc : t ∈ ({i, j}ᶜ : Finset (Fin 7)) := Finset.mem_compl.2 ht
      have hle := Finset.inf_le (f := fun k => (w k : WithTop ℕ)) htc
      rw [← hEq] at hle
      exact WithTop.coe_le_coe.1 hle
    · have hne : ({i, j}ᶜ : Finset (Fin 7)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
        norm_num
      obtain ⟨t, ht, hinf⟩ := Finset.exists_mem_eq_inf ({i, j}ᶜ : Finset (Fin 7)) hne
        (fun k => (w k : WithTop ℕ))
      rw [← hEq] at hinf
      exact ⟨t, Finset.mem_compl.1 ht, (WithTop.coe_eq_coe.1 hinf).symm⟩
  · rintro ⟨S, hS, v, h1, ⟨s, hs, hsv⟩, h3, ⟨t0, ht0, ht0v⟩⟩
    have hc : S.card = 2 := (Finset.mem_powersetCard.1 hS).2
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hc
    have hmax : max (w i) (w j) = v := by
      apply le_antisymm
      · exact max_le (h1 i (by simp)) (h1 j (by simp))
      · rcases Finset.mem_insert.1 hs with rfl | hs'
        · rw [← hsv]; exact le_max_left _ _
        · rw [Finset.mem_singleton.1 hs'] at hsv
          rw [← hsv]; exact le_max_right _ _
    refine ⟨i, j, hij, ?_⟩
    rw [hmax]
    apply le_antisymm
    · refine Finset.le_inf fun k hk => ?_
      exact WithTop.coe_le_coe.2 (h3 k (Finset.mem_compl.1 hk))
    · have ht0c : t0 ∈ ({i, j}ᶜ : Finset (Fin 7)) := Finset.mem_compl.2 ht0
      have hle := Finset.inf_le (f := fun k => (w k : WithTop ℕ)) ht0c
      rwa [ht0v] at hle

theorem cy_to (y : Fin 7 → ℕ) (h : Cy y) (w : ℕ) : (univ.filter (fun t => y t ≤ w)).card ≠ 2 := by
  obtain ⟨S, hS, v, h1, ⟨s, hs, hsv⟩, h3, ⟨t0, ht0, ht0v⟩⟩ := h
  have hc : S.card = 2 := (Finset.mem_powersetCard.1 hS).2
  by_cases hw : w < v
  · have hsub : univ.filter (fun t => y t ≤ w) ⊆ S.erase s := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have htS : t ∈ S := by
        by_contra hn
        have := h3 t hn
        omega
      refine Finset.mem_erase.2 ⟨?_, htS⟩
      rintro rfl
      omega
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hs, hc] at h1'
    omega
  · have hsub : insert t0 S ⊆ univ.filter (fun t => y t ≤ w) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · omega
      · have := h1 t ht'
        omega
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ht0, hc] at h1'
    omega

theorem cy_of (y : Fin 7 → ℕ) (h : ∀ w : ℕ, (univ.filter (fun t => y t ≤ w)).card ≠ 2) :
    Cy y := by
  set U := univ.filter (fun s => 2 ≤ (univ.filter (fun t => y t ≤ y s)).card) with hU
  have hUne : U.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image (univ : Finset (Fin 7)) y Finset.univ_nonempty
    refine ⟨m, ?_⟩
    rw [hU, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : univ.filter (fun t => y t ≤ y m) = univ := by
      apply Finset.filter_true_of_mem
      intro t _
      exact hm t (Finset.mem_univ t)
    rw [this]
    simp
  obtain ⟨s, hsU, hmin⟩ := Finset.exists_min_image U y hUne
  have hs2 : 2 ≤ (univ.filter (fun t => y t ≤ y s)).card := by
    rw [hU, Finset.mem_filter] at hsU
    exact hsU.2
  have hs3 : 3 ≤ (univ.filter (fun t => y t ≤ y s)).card := by
    have := h (y s)
    omega
  set L := univ.filter (fun t => y t < y s) with hL
  set E := univ.filter (fun t => y t = y s) with hE
  have hLc : L.card ≤ 1 := by
    by_cases hLne : L.Nonempty
    · obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image L y hLne
      have hyl : y l < y s := by
        rw [hL, Finset.mem_filter] at hl
        exact hl.2
      have hlU : l ∉ U := by
        intro hlU
        have := hmin l hlU
        omega
      have hcl : (univ.filter (fun t => y t ≤ y l)).card ≤ 1 := by
        rw [hU, Finset.mem_filter] at hlU
        have : ¬ 2 ≤ (univ.filter (fun t => y t ≤ y l)).card :=
          fun h2 => hlU ⟨Finset.mem_univ _, h2⟩
        omega
      have hsub : L ⊆ univ.filter (fun t => y t ≤ y l) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlmax t ht
      exact le_trans (Finset.card_le_card hsub) hcl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hLne]
      simp
  have hsplit : (univ.filter (fun t => y t ≤ y s)) ⊆ L ∪ E := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [Finset.mem_union, hL, hE, Finset.mem_filter, Finset.mem_filter]
    rcases Nat.lt_or_ge (y t) (y s) with h' | h'
    · exact Or.inl ⟨Finset.mem_univ _, h'⟩
    · exact Or.inr ⟨Finset.mem_univ _, by omega⟩
  have hcard := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le L E)
  have hsE : s ∈ E := by
    rw [hE, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  rcases Nat.lt_or_ge 0 L.card with hpos | hzero
  · obtain ⟨l, hLl⟩ := Finset.card_eq_one.1 (by omega : L.card = 1)
    have hlL : l ∈ L := by rw [hLl]; exact Finset.mem_singleton_self l
    have hyl : y l < y s := by
      rw [hL, Finset.mem_filter] at hlL
      exact hlL.2
    have hE1 : 1 ≤ (E.erase s).card := by
      rw [Finset.card_erase_of_mem hsE]
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (E.erase s).card)
    have hes : e ≠ s := (Finset.mem_erase.1 he).1
    have hye : y e = y s := by
      have := (Finset.mem_erase.1 he).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hls : l ≠ s := by
      rintro rfl
      omega
    refine ⟨{l, s}, ?_, y s, ?_, ⟨s, by simp, rfl⟩, ?_, ⟨e, ?_, hye⟩⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hls⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · omega
      · rw [Finset.mem_singleton.1 ht']
    · intro t ht
      by_contra hlt
      rw [not_le] at hlt
      have htL : t ∈ L := by
        rw [hL, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      rw [hLl, Finset.mem_singleton] at htL
      apply ht
      rw [htL]
      exact Finset.mem_insert_self l {s}
    · intro he'
      rcases Finset.mem_insert.1 he' with rfl | he''
      · omega
      · exact hes (Finset.mem_singleton.1 he'')
  · have hL0 : L.card = 0 := by omega
    have hE3 : 3 ≤ E.card := by omega
    have hE2 : 1 < (E.erase s).card := by
      rw [Finset.card_erase_of_mem hsE]
      omega
    obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.1 hE2
    have he1s : e1 ≠ s := (Finset.mem_erase.1 he1).1
    have he2s : e2 ≠ s := (Finset.mem_erase.1 he2).1
    have hye1 : y e1 = y s := by
      have := (Finset.mem_erase.1 he1).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hye2 : y e2 = y s := by
      have := (Finset.mem_erase.1 he2).2
      rw [hE, Finset.mem_filter] at this
      exact this.2
    have hLempty : L = ∅ := Finset.card_eq_zero.1 hL0
    refine ⟨{s, e1}, ?_, y s, ?_, ⟨s, by simp, rfl⟩, ?_, ⟨e2, ?_, hye2⟩⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair he1s.symm⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht'
      · exact le_rfl
      · rw [Finset.mem_singleton.1 ht', hye1]
    · intro t _
      by_contra hlt
      rw [not_le] at hlt
      have htL : t ∈ L := by
        rw [hL, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hlt⟩
      rw [hLempty] at htL
      exact Finset.notMem_empty t htL
    · intro he'
      rcases Finset.mem_insert.1 he' with h' | h'
      · exact he2s h'
      · exact he12 (Finset.mem_singleton.1 h').symm

theorem window_iff (y : Fin 7 → ℕ) :
    Cy y ↔ ∀ v : ℕ, (univ.filter (fun t => y t ≤ v)).card ≠ 2 :=
  ⟨cy_to y, cy_of y⟩

theorem not_cy_iff (y : Fin 7 → ℕ) :
    ¬ Cy y ↔ ∀ v : ℕ, ¬ ((univ.filter (fun t => y t < v)).card ≤ 1 ∧
      3 ≤ (univ.filter (fun t => y t < v + 1)).card) := by
  rw [window_iff, not_forall]
  simp only [ne_eq, not_not]
  constructor
  · rintro ⟨w, hw⟩ v ⟨h1, h3⟩
    rcases Nat.lt_or_ge w v with h | h
    · have hsub : univ.filter (fun t => y t ≤ w) ⊆ univ.filter (fun t => y t < v) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      have := Finset.card_le_card hsub
      omega
    · have hsub : univ.filter (fun t => y t < v + 1) ⊆ univ.filter (fun t => y t ≤ w) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        omega
      have := Finset.card_le_card hsub
      omega
  · intro h
    by_contra hne
    simp only [not_exists] at hne
    have key : ∀ v, (univ.filter (fun t => y t < v)).card ≤ 1 := by
      intro v
      induction v with
      | zero => simp
      | succ v ih =>
        have h1 := h v
        have h2 := hne v
        have e : univ.filter (fun t => y t < v + 1) = univ.filter (fun t => y t ≤ v) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [e] at h1 ⊢
        by_contra hc
        exact h1 ⟨ih, by omega⟩
    have hall : univ.filter (fun t => y t < univ.sup y + 1) = univ := by
      apply Finset.filter_true_of_mem
      intro t _
      have := Finset.le_sup (f := y) (Finset.mem_univ t)
      omega
    have := key (univ.sup y + 1)
    rw [hall] at this
    simp at this

/-! ### Strict threshold sets and weakly increasing chains -/

/-- Number of positions of window `i` lying in the set `f`. -/
def cntW (f : Fin 12 → Bool) (i : Fin 6) : ℕ :=
  (univ.filter (fun t : Fin 7 => f ⟨i.val + t.val, by have := i.isLt; have := t.isLt; omega⟩ = true)).card

/-- Two consecutive strict threshold sets are compatible if no window jumps from `≤ 1` to `≥ 3`. -/
def Comp (S T : Fin 12 → Bool) : Prop := ∀ i : Fin 6, ¬ (cntW S i ≤ 1 ∧ 3 ≤ cntW T i)

instance decComp (S T : Fin 12 → Bool) : Decidable (Comp S T) := by
  unfold Comp
  infer_instance

/-- The positions where `x` is strictly below `v`. -/
def Lt {n : ℕ} (x : Fin 12 → Fin (n + 1)) (v : ℕ) : Fin 12 → Bool :=
  fun p => decide ((x p : ℕ) < v)

theorem cntW_univ (i : Fin 6) : cntW (fun _ => true) i = 7 := by
  unfold cntW
  simp

theorem good_iff {n : ℕ} (x : Fin 12 → Fin (n + 1)) :
    (∀ s : Fin 6, ¬ MaxPairEqMinRest (window x s)) ↔ ∀ v ≤ n, Comp (Lt x v) (Lt x (v + 1)) := by
  have step1 : (∀ s : Fin 6, ¬ MaxPairEqMinRest (window x s)) ↔
      ∀ s : Fin 6, ¬ Cy (window x s) := by
    refine forall_congr' fun s => not_congr (maxPairEqMinRest_iff_cy _)
  have step2 : ∀ s : Fin 6, ∀ v : ℕ,
      (univ.filter (fun t : Fin 7 => window x s t < v)).card = cntW (Lt x v) s := by
    intro s v
    unfold cntW
    congr 1
    ext t
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, window, Lt, decide_eq_true_eq]
  have hfull : ∀ w, n < w → Lt x w = fun _ => true := by
    intro w hw
    funext p
    unfold Lt
    have := (x p).isLt
    simp only [decide_eq_true_iff]
    omega
  rw [step1]
  constructor
  · intro h v _ s
    have := (not_cy_iff _).1 (h s) v
    simp only [step2 s v, step2 s (v + 1)] at this
    exact this
  · intro h s
    rw [not_cy_iff]
    intro v
    simp only [step2 s v, step2 s (v + 1)]
    by_cases hv : v ≤ n
    · exact h v hv s
    · rw [hfull v (by omega), cntW_univ s]
      omega

/-- Arrays over `0..n` with compatible consecutive threshold sets and top set `Lt x n ⊆ T`. -/
noncomputable def M (n : ℕ) (T : Fin 12 → Bool) : ℕ := by
  classical
  exact ((univ : Finset (Fin 12 → Fin (n + 1))).filter
    (fun x => (∀ p, Lt x n p = true → T p = true) ∧ (∀ v < n, Comp (Lt x v) (Lt x (v + 1))) ∧
      Comp (Lt x n) T)).card

theorem Lt_zero {n : ℕ} (x : Fin 12 → Fin (n + 1)) : Lt x 0 = fun _ => false := by
  funext p
  unfold Lt
  simp

theorem M_zero (T : Fin 12 → Bool) : M 0 T = if Comp (fun _ => false) T then 1 else 0 := by
  classical
  unfold M
  split_ifs with h
  · rw [Finset.filter_true_of_mem]
    · simp
    · intro x _
      refine ⟨fun p hp => ?_, fun v hv => absurd hv (Nat.not_lt_zero _), ?_⟩
      · rw [Lt_zero] at hp
        exact absurd hp (by simp)
      · rw [Lt_zero]
        exact h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    apply h
    rw [← Lt_zero x]
    exact hx.2.2

/-- Restriction of an array over `0..n+1` to `0..n`. -/
def lower {n : ℕ} (x : Fin 12 → Fin (n + 2)) : Fin 12 → Fin (n + 1) :=
  fun p => ⟨min (x p : ℕ) n, by omega⟩

/-- Extension of an array over `0..n` by `n + 1` outside `S`. -/
def raise {n : ℕ} (S : Fin 12 → Bool) (x : Fin 12 → Fin (n + 1)) : Fin 12 → Fin (n + 2) :=
  fun p => if S p = true then ⟨x p, by omega⟩ else ⟨n + 1, by omega⟩

theorem Lt_lower {n : ℕ} (x : Fin 12 → Fin (n + 2)) (v : ℕ) (hv : v ≤ n) :
    Lt (lower x) v = Lt x v := by
  funext p
  show decide (min (x p : ℕ) n < v) = decide ((x p : ℕ) < v)
  rw [decide_eq_decide]
  constructor <;> intro h <;> omega

theorem raise_val {n : ℕ} (S : Fin 12 → Bool) (x : Fin 12 → Fin (n + 1)) (p : Fin 12) :
    ((raise S x p : Fin (n + 2)) : ℕ) = if S p = true then (x p : ℕ) else n + 1 := by
  unfold raise
  split_ifs <;> rfl

theorem M_succ (n : ℕ) (T : Fin 12 → Bool) :
    M (n + 1) T = ∑ S : Fin 12 → Bool,
      if Comp S T ∧ (∀ p, S p = true → T p = true) then M n S else 0 := by
  classical
  unfold M
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => Lt x (n + 1)) (t := univ)
    (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hS
  · apply Finset.card_bij' (fun x _ => lower x) (fun x _ => raise S x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨⟨_, h2, _⟩, h3⟩ := hx
      refine ⟨fun p hp => ?_, fun v hv => ?_, ?_⟩
      · rw [Lt_lower x n le_rfl] at hp
        rw [← h3]
        have hp' : (x p : ℕ) < n := of_decide_eq_true hp
        exact decide_eq_true (by omega)
      · rw [Lt_lower x v (by omega), Lt_lower x (v + 1) (by omega)]
        exact h2 v (by omega)
      · rw [Lt_lower x n le_rfl, ← h3]
        exact h2 n (by omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨h1, h2, h3⟩ := hx
      have hTS : Lt (raise S x) (n + 1) = S := by
        funext p
        show decide (((raise S x p : Fin (n + 2)) : ℕ) < n + 1) = S p
        rw [raise_val]
        by_cases hp : S p = true
        · rw [if_pos hp, hp]
          have := (x p).isLt
          exact decide_eq_true (by omega)
        · rw [if_neg hp]
          simp only [Bool.not_eq_true] at hp
          rw [hp]
          exact decide_eq_false (by omega)
      have hlow : ∀ v ≤ n, Lt (raise S x) v = Lt x v := by
        intro v hv
        funext p
        show decide (((raise S x p : Fin (n + 2)) : ℕ) < v) = decide ((x p : ℕ) < v)
        rw [raise_val]
        split_ifs with hp
        · rfl
        · have hxp : ¬ (x p : ℕ) < n := fun h => hp (h1 p (decide_eq_true h))
          rw [decide_eq_decide]
          omega
      refine ⟨⟨?_, fun v hv => ?_, ?_⟩, hTS⟩
      · rw [hTS]
        exact hS.2
      · rcases Nat.lt_or_ge v n with hv' | hv'
        · rw [hlow v (by omega), hlow (v + 1) (by omega)]
          exact h2 v hv'
        · obtain rfl : v = n := by omega
          rw [hlow v le_rfl, hTS]
          exact h3
      · rw [hTS]
        exact hS.1
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨_, h3⟩ := hx
      funext p
      apply Fin.ext
      rw [raise_val]
      have hiff : S p = true ↔ (x p : ℕ) < n + 1 := by
        rw [← h3]
        exact decide_eq_true_iff
      split_ifs with hp
      · show min (x p : ℕ) n = x p
        have := hiff.1 hp
        omega
      · have : ¬ (x p : ℕ) < n + 1 := fun h => hp (hiff.2 h)
        have := (x p).isLt
        omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h1, _⟩ := hx
      funext p
      apply Fin.ext
      show min ((raise S x p : Fin (n + 2)) : ℕ) n = x p
      rw [raise_val]
      split_ifs with hp
      · have := (x p).isLt
        omega
      · have hxp : ¬ (x p : ℕ) < n := fun h => hp (h1 p (decide_eq_true h))
        have := (x p).isLt
        omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    rintro ⟨⟨h1, _, h3⟩, h4⟩
    apply hS
    rw [← h4]
    exact ⟨h3, h1⟩

/-! ### 12-bit codes and the chain recursion `G` -/

/-- The indicator function of a 12-bit code `u`. -/
def row (u : Fin 4096) : Fin 12 → Bool := fun p => Nat.testBit u.val p.val

theorem row_injective : Function.Injective row := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · exact congrFun h ⟨i, hi⟩
  · have hpow : (4096 : ℕ) ≤ 2 ^ i := by
      calc (4096 : ℕ) = 2 ^ 12 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le a.isLt hpow),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le b.isLt hpow)]

theorem row_bijective : Function.Bijective row := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨row_injective, by simp⟩

theorem bit_val (u k : ℕ) : (if u.testBit k = true then 1 else 0) = (u >>> k) % 2 := by
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have h := Nat.mod_two_eq_zero_or_one (u >>> k)
  rcases h with h | h <;> simp [h]

/-- Number of set bits of `u` in the 7-bit window starting at `i`. -/
def wcnt (u i : ℕ) : ℕ :=
  (u >>> i) % 2 + (u >>> (i + 1)) % 2 + (u >>> (i + 2)) % 2 +
  (u >>> (i + 3)) % 2 + (u >>> (i + 4)) % 2 + (u >>> (i + 5)) % 2 + (u >>> (i + 6)) % 2

theorem cntW_row (u : Fin 4096) (i : Fin 6) : cntW (row u) i = wcnt u.val i.val := by
  unfold cntW wcnt row
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ, bit_val]
  ring_nf

/-- Number of set bits of `u` in bits `0..11`. -/
def popc (u : ℕ) : ℕ :=
  (u >>> 0) % 2 + (u >>> 1) % 2 + (u >>> 2) % 2 + (u >>> 3) % 2 +
  (u >>> 4) % 2 + (u >>> 5) % 2 + (u >>> 6) % 2 + (u >>> 7) % 2 +
  (u >>> 8) % 2 + (u >>> 9) % 2 + (u >>> 10) % 2 + (u >>> 11) % 2

/-- The subset of `Fin 12` encoded by `u`. -/
def bitSet (u : Fin 4096) : Finset (Fin 12) :=
  univ.filter (fun p : Fin 12 => row u p = true)

theorem popc_eq_card (u : Fin 4096) : popc u.val = (bitSet u).card := by
  unfold popc bitSet row
  rw [Finset.card_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ, bit_val]
  ring_nf

theorem popc_le_12 (u : Fin 4096) : popc u.val ≤ 12 := by
  rw [popc_eq_card]
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- `Comp` on 12-bit codes. -/
def compc (s t : ℕ) : Bool :=
  decide (¬ (wcnt s 0 ≤ 1 ∧ 3 ≤ wcnt t 0) ∧
    ¬ (wcnt s 1 ≤ 1 ∧ 3 ≤ wcnt t 1) ∧
    ¬ (wcnt s 2 ≤ 1 ∧ 3 ≤ wcnt t 2) ∧
    ¬ (wcnt s 3 ≤ 1 ∧ 3 ≤ wcnt t 3) ∧
    ¬ (wcnt s 4 ≤ 1 ∧ 3 ≤ wcnt t 4) ∧
    ¬ (wcnt s 5 ≤ 1 ∧ 3 ≤ wcnt t 5))

theorem compc_self (u : ℕ) : compc u u = true := by
  unfold compc
  rw [decide_eq_true_iff]
  omega

theorem compc_iff (s t : Fin 4096) : Comp (row s) (row t) ↔ compc s.val t.val = true := by
  unfold Comp compc
  simp [cntW_row, Fin.forall_fin_succ]
  omega

theorem sub_iff (w u : Fin 4096) : (∀ p, row w p = true → row u p = true) ↔
    (w.val &&& u.val == w.val) = true := by
  rw [beq_iff_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    by_cases hi : i < 12
    · have := h ⟨i, hi⟩
      unfold row at this
      cases hw : w.val.testBit i <;> simp_all
    · have hw : w.val.testBit i = false := by
        apply Nat.testBit_eq_false_of_lt
        have h1 : (4096 : ℕ) ≤ 2 ^ i := by
          calc (4096 : ℕ) = 2 ^ 12 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := w.isLt
        omega
      simp [hw]
  · intro h p hp
    unfold row at hp ⊢
    rw [← h, Nat.testBit_land] at hp
    simp only [Bool.and_eq_true] at hp
    exact hp.2

theorem bitSet_subset_iff (w u : Fin 4096) :
    bitSet w ⊆ bitSet u ↔ (w.val &&& u.val == w.val) = true := by
  rw [← sub_iff]
  simp [bitSet, Finset.subset_iff]

theorem bitSet_injective : Function.Injective bitSet := by
  intro a b h
  apply row_injective
  funext p
  have hp : p ∈ bitSet a ↔ p ∈ bitSet b := by rw [h]
  simp only [bitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  cases ha : row a p <;> cases hb : row b p <;> simp_all

/-- Subsets of the code `u`. -/
def subs (u : Fin 4096) : Finset (Fin 4096) :=
  univ.filter (fun w : Fin 4096 => (w.val &&& u.val == w.val) = true)

/-- Strict subsets of the code `u`. -/
def ssubs (u : Fin 4096) : Finset (Fin 4096) :=
  univ.filter (fun w : Fin 4096 => w ≠ u ∧ (w.val &&& u.val == w.val) = true)

/-- Strict supersets of the code `w`. -/
def ssupers (w : Fin 4096) : Finset (Fin 4096) :=
  univ.filter (fun u : Fin 4096 => w ≠ u ∧ (w.val &&& u.val == w.val) = true)

/-- The weakly increasing chain recursion on 12-bit codes. -/
def G : ℕ → Fin 4096 → ℕ
  | 0, u => if compc 0 u.val = true then 1 else 0
  | n + 1, u => ∑ w ∈ subs u, if compc w.val u.val = true then G n w else 0

theorem row_zero : row 0 = fun _ => false := by
  funext p
  simp [row]

theorem row_full : ∀ p, row 4095 p = true := by
  decide

theorem M_eq_G (n : ℕ) : ∀ u : Fin 4096, M n (row u) = G n u := by
  induction n with
  | zero =>
    intro u
    rw [M_zero, ← row_zero, G]
    exact if_congr (compc_iff 0 u) rfl rfl
  | succ n ih =>
    intro u
    rw [M_succ, ← row_bijective.sum_comp]
    simp only [G, subs]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih w]
    by_cases h1 : (w.val &&& u.val == w.val) = true
    · rw [if_pos h1]
      exact if_congr ((and_iff_left ((sub_iff w u).2 h1)).trans (compc_iff w u)) rfl rfl
    · rw [if_neg h1, if_neg (fun h => h1 ((sub_iff w u).1 h.2))]

theorem a_eq_G (n : ℕ) : a n = G n 4095 := by
  classical
  have h1 : (univ.filter fun x : Fin 12 → Fin (n + 1) =>
      ∀ s : Fin 6, ¬ MaxPairEqMinRest (window x s)) =
      univ.filter (fun x => (∀ p, Lt x n p = true → row 4095 p = true) ∧
        (∀ v < n, Comp (Lt x v) (Lt x (v + 1))) ∧ Comp (Lt x n) (row 4095)) := by
    apply Finset.filter_congr
    intro x _
    rw [good_iff]
    have hr : row 4095 = fun _ => true := funext row_full
    have hn : Lt x (n + 1) = row 4095 := by
      rw [hr]
      funext p
      unfold Lt
      have := (x p).isLt
      simp only [decide_eq_true_iff]
      omega
    constructor
    · intro h
      refine ⟨fun p _ => row_full p, fun v hv => h v (by omega), ?_⟩
      rw [← hn]
      exact h n le_rfl
    · rintro ⟨_, h2, h3⟩ v hv
      rcases Nat.lt_or_ge v n with h | h
      · exact h2 v h
      · obtain rfl : v = n := by omega
        rw [hn]
        exact h3
  unfold a
  rw [h1, ← M_eq_G]
  unfold M
  rfl

/-! ### Strict chains `H` and the binomial expansion of `G` -/

/-- Number of strictly increasing compatible chains from `0` to `u` of length `k`. -/
def H : ℕ → Fin 4096 → ℕ
  | 0, u => if u = 0 then 1 else 0
  | k + 1, u => ∑ w ∈ ssubs u, if compc w.val u.val = true then H k w else 0

theorem popc_lt_of_ssub {w u : Fin 4096} (h : w ∈ ssubs u) : popc w.val < popc u.val := by
  rw [popc_eq_card, popc_eq_card]
  simp only [ssubs, Finset.mem_filter, Finset.mem_univ, true_and] at h
  have hsub : bitSet w ⊆ bitSet u := (bitSet_subset_iff w u).2 h.2
  have hne : bitSet w ≠ bitSet u := fun heq => h.1 (bitSet_injective heq)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)

theorem H_eq_zero_of_lt {k : ℕ} : ∀ {u : Fin 4096}, popc u.val < k → H k u = 0 := by
  induction k with
  | zero => intro u h; omega
  | succ k ih =>
    intro u h
    simp only [H]
    apply Finset.sum_eq_zero
    intro w hw
    split_ifs
    · exact ih (by have := popc_lt_of_ssub hw; omega)
    · rfl

theorem H_13 (u : Fin 4096) : H 13 u = 0 :=
  H_eq_zero_of_lt (by have := popc_le_12 u; omega)

theorem G_succ_split (n : ℕ) (u : Fin 4096) :
    G (n + 1) u = G n u + ∑ w ∈ ssubs u, if compc w.val u.val = true then G n w else 0 := by
  have hsub : subs u = insert u (ssubs u) := by
    ext w
    simp only [subs, ssubs, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      by_cases hwu : w = u
      · exact Or.inl hwu
      · exact Or.inr ⟨hwu, hw⟩
    · rintro (rfl | ⟨_, hw⟩)
      · rw [beq_iff_eq, Nat.and_self]
      · exact hw
  have hnotmem : u ∉ ssubs u := by simp [ssubs]
  simp only [G, hsub, Finset.sum_insert hnotmem, compc_self, if_true]

theorem G_eq_sum_H (n : ℕ) : ∀ u : Fin 4096,
    G n u = ∑ k ∈ Finset.range 13, (n + 1).choose k * H k u := by
  induction n with
  | zero =>
    intro u
    have hsum : (∑ k ∈ Finset.range 13, (1 : ℕ).choose k * H k u) = H 0 u + H 1 u := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range 11, (1 : ℕ).choose (x + 1 + 1) * H (x + 1 + 1) u = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      rw [hrest, zero_add]
      simp [add_comm]
    rw [hsum]
    by_cases hu : u = 0
    · subst hu
      have hss : ssubs 0 = ∅ := by
        ext w
        simp only [ssubs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, beq_iff_eq]
        intro hne h0
        apply hne
        exact Fin.ext (by simpa using h0.symm)
      simp [G, H, hss, compc_self]
    · have h0mem : (0 : Fin 4096) ∈ ssubs u := by
        simp [ssubs, Ne.symm hu]
      have hH1 : H 1 u = if compc 0 u.val = true then 1 else 0 := by
        simp only [H]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro w _ hw0
          simp [hw0]
        · intro h; exact absurd h0mem h
      rw [G, H, if_neg hu, hH1, zero_add]
  | succ n ih =>
    intro u
    rw [G_succ_split]
    simp only [ih]
    have h2 : (∑ w ∈ ssubs u, if compc w.val u.val = true then
        ∑ k ∈ Finset.range 13, (n + 1).choose k * H k w else 0) =
        ∑ k ∈ Finset.range 13, (n + 1).choose k * H (k + 1) u := by
      have hite : ∀ w ∈ ssubs u, (if compc w.val u.val = true then
          ∑ k ∈ Finset.range 13, (n + 1).choose k * H k w else 0) =
          ∑ k ∈ Finset.range 13, (n + 1).choose k * (if compc w.val u.val = true then H k w else 0) := by
        intro w _
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      rfl
    rw [h2]
    rw [Finset.sum_range_succ' (fun k => (n + 1).choose k * H k u) 12]
    rw [Finset.sum_range_succ (fun k => (n + 1).choose k * H (k + 1) u) 12]
    rw [H_13 u, mul_zero, add_zero]
    rw [Finset.sum_range_succ' (fun k => (n + 1 + 1).choose k * H k u) 12]
    have hcomb : (∑ k ∈ Finset.range 12, (n + 1).choose (k + 1) * H (k + 1) u) +
        (∑ k ∈ Finset.range 12, (n + 1).choose k * H (k + 1) u) =
        ∑ k ∈ Finset.range 12, (n + 1 + 1).choose (k + 1) * H (k + 1) u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_mul, add_comm ((n + 1).choose (k + 1)), ← Nat.choose_succ_succ]
    simp only [Nat.choose_zero_right, one_mul]
    linarith

/-! ### Backward chains `B`, Fubini numbers, and bad-state decomposition -/

/-- Number of strictly increasing compatible chains from `w` to `4095` of length `k`. -/
def B : ℕ → Fin 4096 → ℕ
  | 0, w => if w = 4095 then 1 else 0
  | k + 1, w => ∑ u ∈ ssupers w, if compc w.val u.val = true then B k u else 0

theorem sum_H_mul_B (m : ℕ) : ∀ k, (∑ u : Fin 4096, H k u * B m u) = H (k + m) 4095 := by
  induction m with
  | zero =>
    intro k
    simp only [B, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      add_zero]
  | succ m ih =>
    intro k
    have hstep : (∑ w : Fin 4096, H k w * B (m + 1) w) =
        ∑ u : Fin 4096, H (k + 1) u * B m u := by
      simp only [B, ssupers, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [H, ssubs, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : w ≠ u ∧ (w.val &&& u.val == w.val) = true
      · by_cases h2 : compc w.val u.val = true <;> simp [h1, h2]
      · simp [h1]
    rw [hstep, ih (k + 1), show k + 1 + m = k + (m + 1) by omega]

theorem H_4095_eq_B_0 (m : ℕ) : H m 4095 = B m 0 := by
  have h := sum_H_mul_B m 0
  simp only [zero_add] at h
  rw [← h]
  simp only [H, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Number of ordered partitions of `m` elements into `k` nonempty blocks. -/
def fubini : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | m, k + 1 => ∑ j ∈ Finset.Icc 1 m, m.choose j * fubini (m - j) k

/-- A code `u` is bad if at least one 7-entry window has `≤ 1` element in `u`. -/
def isBad (u : ℕ) : Bool :=
  decide (wcnt u 0 ≤ 1 ∨ wcnt u 1 ≤ 1 ∨ wcnt u 2 ≤ 1 ∨ wcnt u 3 ≤ 1 ∨ wcnt u 4 ≤ 1 ∨ wcnt u 5 ≤ 1)

/-- A code `u` is a boundary-good state if every window has `≥ 2` elements and some window has `2`. -/
def isBdy (u : ℕ) : Bool :=
  decide (isBad u = false ∧
    (wcnt u 0 = 2 ∨ wcnt u 1 = 2 ∨ wcnt u 2 = 2 ∨ wcnt u 3 = 2 ∨ wcnt u 4 = 2 ∨ wcnt u 5 = 2))

theorem wcnt_mono {w u : Fin 4096} (h : (w.val &&& u.val == w.val) = true) (i : Fin 6) :
    wcnt w.val i.val ≤ wcnt u.val i.val := by
  rw [← cntW_row, ← cntW_row]
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact (sub_iff w u).2 h _ ht

theorem isBad_of_sub {w u : Fin 4096} (h : (w.val &&& u.val == w.val) = true) :
    isBad u.val = true → isBad w.val = true := by
  unfold isBad
  simp only [decide_eq_true_iff]
  have h0 : wcnt w.val 0 ≤ wcnt u.val 0 := wcnt_mono h 0
  have h1 : wcnt w.val 1 ≤ wcnt u.val 1 := wcnt_mono h 1
  have h2 : wcnt w.val 2 ≤ wcnt u.val 2 := wcnt_mono h 2
  have h3 : wcnt w.val 3 ≤ wcnt u.val 3 := wcnt_mono h 3
  have h4 : wcnt w.val 4 ≤ wcnt u.val 4 := wcnt_mono h 4
  have h5 : wcnt w.val 5 ≤ wcnt u.val 5 := wcnt_mono h 5
  omega

theorem not_isBad_of_sup {w u : Fin 4096} (h : (w.val &&& u.val == w.val) = true)
    (hw : isBad w.val = false) : isBad u.val = false := by
  cases hu : isBad u.val
  · rfl
  · exact absurd (isBad_of_sub h hu) (by simp [hw])

theorem compc_of_not_bad {w u : ℕ} (hw : isBad w = false) : compc w u = true := by
  unfold isBad at hw
  unfold compc
  simp only [decide_eq_false_iff_not] at hw
  rw [decide_eq_true_iff]
  omega

theorem isBdy_of_bad_compc {w u : ℕ} (hw : isBad w = true) (hu : isBad u = false)
    (hc : compc w u = true) : isBdy u = true := by
  unfold isBdy
  rw [decide_eq_true_iff]
  refine ⟨hu, ?_⟩
  unfold isBad at hw hu
  unfold compc at hc
  simp only [decide_eq_true_iff, decide_eq_false_iff_not] at hw hu hc
  omega

theorem popc_le_6_of_isBad {w : Fin 4096} (hw : isBad w.val = true) : popc w.val ≤ 6 := by
  have hwin : ∀ i : Fin 6, wcnt w.val i.val ≤ 1 → popc w.val ≤ 6 := by
    intro i hi
    rw [popc_eq_card]
    rw [← cntW_row] at hi
    set f : Fin 7 → Fin 12 := fun t => ⟨i.val + t.val, by have := i.isLt; have := t.isLt; omega⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      have := congrArg Fin.val hab
      dsimp [f] at this
      omega
    set W : Finset (Fin 12) := univ.image f
    have hWcard : W.card = 7 := by
      rw [Finset.card_image_of_injective _ hfinj]
      simp
    have hinter : bitSet w ∩ W = (univ.filter (fun t : Fin 7 => row w (f t) = true)).image f := by
      ext p
      simp only [Finset.mem_inter, bitSet, W, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hp1, t, rfl⟩
        exact ⟨t, hp1, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, t, rfl⟩
    have hicard : (bitSet w ∩ W).card = cntW (row w) i := by
      rw [hinter, Finset.card_image_of_injective _ hfinj]
      rfl
    have hunion : (bitSet w ∪ W).card ≤ 12 := le_trans (Finset.card_le_univ _) (by simp)
    have hcu := Finset.card_union_add_card_inter (bitSet w) W
    omega
  unfold isBad at hw
  simp only [decide_eq_true_iff] at hw
  rcases hw with h | h | h | h | h | h
  · exact hwin 0 h
  · exact hwin 1 h
  · exact hwin 2 h
  · exact hwin 3 h
  · exact hwin 4 h
  · exact hwin 5 h

/-- Inverse of `bitSet`: turns a `Finset (Fin 12)` into its 12-bit code. -/
noncomputable def ofBitSet (S : Finset (Fin 12)) : Fin 4096 :=
  (Function.surjInv row_bijective.2) (fun p => decide (p ∈ S))

theorem bitSet_ofBitSet (S : Finset (Fin 12)) : bitSet (ofBitSet S) = S := by
  ext p
  simp only [bitSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have h := congrFun (Function.surjInv_eq row_bijective.2 (fun q => decide (q ∈ S))) p
  change row (ofBitSet S) p = decide (p ∈ S) at h
  rw [h, decide_eq_true_iff]

theorem ofBitSet_bitSet (u : Fin 4096) : ofBitSet (bitSet u) = u :=
  bitSet_injective (bitSet_ofBitSet (bitSet u))

theorem popc_eq_12_iff (w : Fin 4096) : popc w.val = 12 ↔ w = 4095 := by
  constructor
  · intro h
    rw [popc_eq_card] at h
    have huniv : bitSet w = univ := Finset.eq_univ_of_card _ (by simpa using h)
    apply bitSet_injective
    rw [huniv]
    ext p
    simp [bitSet, row_full]
  · rintro rfl
    decide

theorem B_of_not_bad (k : ℕ) : ∀ w : Fin 4096, isBad w.val = false →
    B k w = fubini (12 - popc w.val) k := by
  induction k with
  | zero =>
    intro w _
    simp only [B]
    have hle := popc_le_12 w
    by_cases hw : w = 4095
    · rw [if_pos hw, (popc_eq_12_iff w).2 hw]; rfl
    · rw [if_neg hw]
      have hne : popc w.val ≠ 12 := fun h => hw ((popc_eq_12_iff w).1 h)
      obtain ⟨d, hd⟩ : ∃ d, 12 - popc w.val = d + 1 := ⟨11 - popc w.val, by omega⟩
      rw [hd]; rfl
  | succ k ih =>
    intro w hw
    simp only [B]
    have hcongr : (∑ u ∈ ssupers w, if compc w.val u.val = true then B k u else 0) =
        ∑ u ∈ ssupers w, fubini (12 - popc u.val) k := by
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [ssupers, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [compc_of_not_bad hw]
      simp only [if_true]
      exact ih u (not_isBad_of_sup hu.2 hw)
    rw [hcongr]
    set C : Finset (Fin 12) := (bitSet w)ᶜ
    have hCcard : C.card = 12 - popc w.val := by
      rw [popc_eq_card, Finset.card_compl, Fintype.card_fin]
    have hbij : (∑ u ∈ ssupers w, fubini (12 - popc u.val) k) =
        ∑ D ∈ C.powerset.erase ∅, fubini (C.card - D.card) k := by
      refine Finset.sum_bij (fun u _ => bitSet u \ bitSet w) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [ssupers, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hsub : bitSet w ⊆ bitSet u := (bitSet_subset_iff w u).2 hu.2
        have hne : bitSet w ≠ bitSet u := fun h => hu.1 (bitSet_injective h)
        rw [Finset.mem_erase, Finset.mem_powerset]
        refine ⟨?_, ?_⟩
        · intro hemp
          apply hne
          exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.1 hemp)
        · intro p hp
          exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hp).2
      · intro u1 hu1 u2 hu2 heq
        simp only [ssupers, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
        have h1 : bitSet w ⊆ bitSet u1 := (bitSet_subset_iff w u1).2 hu1.2
        have h2 : bitSet w ⊆ bitSet u2 := (bitSet_subset_iff w u2).2 hu2.2
        apply bitSet_injective
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro D hD
        rw [Finset.mem_erase, Finset.mem_powerset] at hD
        refine ⟨ofBitSet (bitSet w ∪ D), ?_, ?_⟩
        · simp only [ssupers, Finset.mem_filter, Finset.mem_univ, true_and]
          have hdisj : Disjoint (bitSet w) D := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact (Finset.mem_compl.1 (hD.2 hp2)) hp1
          refine ⟨?_, (bitSet_subset_iff _ _).1 (by rw [bitSet_ofBitSet]; exact Finset.subset_union_left)⟩
          intro heq
          have hset : bitSet w = bitSet w ∪ D := by
            have := congrArg bitSet heq
            rwa [bitSet_ofBitSet] at this
          apply hD.1
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have hpw : p ∈ bitSet w := by rw [hset]; exact Finset.mem_union_right _ hp
          exact Finset.disjoint_left.1 hdisj hpw hp
        · rw [bitSet_ofBitSet]
          have hdisj : Disjoint (bitSet w) D := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            exact (Finset.mem_compl.1 (hD.2 hp2)) hp1
          exact Finset.union_sdiff_cancel_left hdisj
      · intro u hu
        simp only [ssupers, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hsub : bitSet w ⊆ bitSet u := (bitSet_subset_iff w u).2 hu.2
        rw [hCcard, Finset.card_sdiff_of_subset hsub, popc_eq_card, popc_eq_card]
        have hle1 : (bitSet u).card ≤ 12 := le_trans (Finset.card_le_univ _) (by simp)
        have hle2 : (bitSet w).card ≤ (bitSet u).card := Finset.card_le_card hsub
        rw [show 12 - (bitSet u).card = 12 - (bitSet w).card - ((bitSet u).card - (bitSet w).card) by omega]
    rw [hbij, ← hCcard, fubini]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 C.card)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hfilt : (C.powerset.erase ∅).filter (fun D => D.card = j) = C.powersetCard j := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
          Finset.mem_powersetCard, Finset.mem_Icc] at hj ⊢
        constructor
        · rintro ⟨⟨_, hsub⟩, hcard⟩
          exact ⟨hsub, hcard⟩
        · rintro ⟨hsub, hcard⟩
          refine ⟨⟨?_, hsub⟩, hcard⟩
          rintro rfl
          simp at hcard
          omega
      rw [Finset.sum_congr rfl (fun D hD => by
        have hDj : D.card = j := (Finset.mem_filter.1 hD).2
        rw [hDj])]
      rw [Finset.sum_const, hfilt, Finset.card_powersetCard, smul_eq_mul]
    · intro D hD
      rw [Finset.mem_erase, Finset.mem_powerset] at hD
      rw [Finset.mem_Icc]
      exact ⟨Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hD.1), Finset.card_le_card hD.2⟩

/-- Sum of `H k w * B m w` over all bad states `w`. -/
def Sbad (k m : ℕ) : ℕ :=
  ∑ w ∈ univ.filter (fun w : Fin 4096 => isBad w.val = true), H k w * B m w

/-- Sum over boundary-good states `u` reached in one step from a bad state `w`. -/
def Tbad (k m : ℕ) : ℕ :=
  ∑ u ∈ univ.filter (fun u : Fin 4096 => isBdy u.val = true),
    (∑ w ∈ ssubs u, if isBad w.val = true ∧ compc w.val u.val = true then H k w else 0) *
      fubini (12 - popc u.val) m

theorem isBad_4095 : isBad 4095 = false := by decide

theorem isBad_0 : isBad 0 = true := by decide

theorem Sbad_zero (k : ℕ) : Sbad k 0 = 0 := by
  unfold Sbad
  apply Finset.sum_eq_zero
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  simp only [B]
  split_ifs with h
  · subst h
    have h4095 : (4095 : Fin 4096).val = 4095 := rfl
    rw [h4095, isBad_4095] at hw
    exact absurd hw (by simp)
  · simp

theorem Sbad_succ (k m : ℕ) : Sbad k (m + 1) = Sbad (k + 1) m + Tbad k m := by
  unfold Sbad Tbad
  have h1 : (∑ w ∈ univ.filter (fun w : Fin 4096 => isBad w.val = true), H k w * B (m + 1) w) =
      (∑ w ∈ univ.filter (fun w : Fin 4096 => isBad w.val = true),
        ∑ u ∈ univ.filter (fun u : Fin 4096 => isBad u.val = true),
          if w ≠ u ∧ (w.val &&& u.val == w.val) = true ∧ compc w.val u.val = true then
            H k w * B m u else 0) +
      (∑ w ∈ univ.filter (fun w : Fin 4096 => isBad w.val = true),
        ∑ u ∈ univ.filter (fun u : Fin 4096 => isBad u.val = false),
          if w ≠ u ∧ (w.val &&& u.val == w.val) = true ∧ compc w.val u.val = true then
            H k w * B m u else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [B, ssupers, Finset.sum_filter, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases hu : isBad u.val <;> by_cases h1 : w ≠ u ∧ (w.val &&& u.val == w.val) = true <;>
      by_cases h2 : compc w.val u.val = true <;> simp [h1, h2]
  rw [h1]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [H, ssubs, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hsub : (w.val &&& u.val == w.val) = true
    · have hw : isBad w.val = true := isBad_of_sub hsub hu
      by_cases hne : w ≠ u <;> by_cases hc : compc w.val u.val = true <;> simp [hsub, hw, hne, hc]
    · simp [hsub]
  · rw [Finset.sum_comm]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hub : isBad u.val = false
    · by_cases hbdy : isBdy u.val = true
      · rw [if_pos hub, if_pos hbdy]
        simp only [ssubs, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : isBad w.val = true
        · by_cases h1 : w ≠ u ∧ (w.val &&& u.val == w.val) = true
          · by_cases hc : compc w.val u.val = true
            · simp [hw, h1, hc, B_of_not_bad m u hub]
            · simp [hw, h1, hc]
          · rw [if_pos hw, if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, zero_mul]
        · simp [hw]
      · rw [if_pos hub, if_neg hbdy]
        apply Finset.sum_eq_zero
        intro w _
        split_ifs with hw hcond
        · exact absurd (isBdy_of_bad_compc hw hub hcond.2.2) hbdy
        · rfl
        · rfl
    · have hbdy : isBdy u.val = false := by
        unfold isBdy
        simp [hub]
      rw [if_neg hub, hbdy]
      simp

theorem Sbad_eq_sum_Tbad (m : ℕ) : ∀ k,
    Sbad k m = ∑ r ∈ Finset.range m, Tbad (k + r) (m - 1 - r) := by
  induction m with
  | zero => intro k; simp [Sbad_zero]
  | succ m ih =>
    intro k
    simp only [Nat.add_sub_cancel]
    rw [Sbad_succ, ih (k + 1), Finset.sum_range_succ' (fun r => Tbad (k + r) (m - r)) m]
    simp only [add_zero, Nat.sub_zero]
    have hsum : (∑ r ∈ Finset.range m, Tbad (k + 1 + r) (m - 1 - r)) =
        ∑ r ∈ Finset.range m, Tbad (k + (r + 1)) (m - (r + 1)) :=
      Finset.sum_congr rfl fun r _ => by
        rw [show k + 1 + r = k + (r + 1) by omega, show m - 1 - r = m - (r + 1) by omega]
    rw [hsum]

theorem H_4095_eq_sum_Tbad (m : ℕ) :
    H m 4095 = ∑ r ∈ Finset.range m, Tbad r (m - 1 - r) := by
  rw [H_4095_eq_B_0]
  have hS0 : Sbad 0 m = B m 0 := by
    unfold Sbad
    rw [Finset.sum_eq_single 0]
    · simp [H]
    · intro w _ hw0
      simp [H, hw0]
    · intro h
      have h0 : (0 : Fin 4096) ∈ univ.filter (fun w : Fin 4096 => isBad w.val = true) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, isBad_0⟩
      exact absurd h0 h
  rw [← hS0, Sbad_eq_sum_Tbad]
  simp

/-- Boundary-good transitions grouped by step `r` and target popcount `p`. -/
def Qsum (r p : ℕ) : ℕ :=
  ∑ u ∈ univ.filter (fun u : Fin 4096 => isBdy u.val = true ∧ popc u.val = p),
    ∑ w ∈ ssubs u, if isBad w.val = true ∧ compc w.val u.val = true then H r w else 0

theorem Tbad_eq_sum_Qsum (r j : ℕ) :
    Tbad r j = ∑ p ∈ Finset.range 13, Qsum r p * fubini (12 - p) j := by
  unfold Tbad Qsum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin 4096 => popc u.val) (t := Finset.range 13)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    have hfilt : (univ.filter (fun u : Fin 4096 => isBdy u.val = true)).filter
        (fun u => popc u.val = p) =
        univ.filter (fun u : Fin 4096 => isBdy u.val = true ∧ popc u.val = p) := by
      ext u; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hp : popc u.val = p := (Finset.mem_filter.1 hu).2.2
    rw [hp]
  · intro u _
    rw [Finset.mem_range]
    have := popc_le_12 u
    omega

theorem Qsum_eq_zero_of_ge_7 {r p : ℕ} (hr : 7 ≤ r) : Qsum r p = 0 := by
  unfold Qsum
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro w _
  split_ifs with h
  · exact H_eq_zero_of_lt (by have := popc_le_6_of_isBad h.1; omega)
  · rfl

/-! ### Fast submask enumeration and kernel certification of `H` and `Qsum` -/

/-- All submasks of `u` using only the lowest `b` bits. -/
def submasksAux : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | b + 1, u =>
    let rest := submasksAux b u
    if u.testBit b then rest ++ rest.map (· + 2 ^ b) else rest

/-- All submasks of a 12-bit code `u`. -/
def submasks (u : ℕ) : List ℕ := submasksAux 12 u

theorem testBit_add_two_pow_of_lt (v b i : ℕ) (hi : i < b) :
    (v + 2 ^ b).testBit i = v.testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ b = 2 ^ i * 2 ^ (b - i) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
  rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num))]
  have heven : 2 ^ (b - i) % 2 = 0 := by
    obtain ⟨d, hd⟩ : ∃ d, b - i = d + 1 := ⟨b - i - 1, by omega⟩
    rw [hd, Nat.pow_succ]
    omega
  rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
  rw [Nat.add_mod, heven, add_zero, Nat.mod_mod]

theorem mem_submasksAux_iff (b u : ℕ) : ∀ w, w ∈ submasksAux b u ↔
    w < 2 ^ b ∧ ∀ i < b, w.testBit i = true → u.testBit i = true := by
  induction b with
  | zero =>
    intro w
    simp [submasksAux]
  | succ b ih =>
    intro w
    simp only [submasksAux]
    split_ifs with hb
    · simp only [List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨hlt, hbits⟩ | ⟨v, ⟨hlt, hbits⟩, rfl⟩)
        · refine ⟨lt_trans hlt (by have := Nat.pow_pos (a := 2) (n := b) (by norm_num); rw [Nat.pow_succ]; omega),
            fun i hi hwi => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hi' | rfl
          · exact hbits i hi' hwi
          · rw [Nat.testBit_eq_false_of_lt hlt] at hwi
            exact absurd hwi (by simp)
        · refine ⟨by rw [Nat.pow_succ]; omega, fun i hi hwi => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hi' | rfl
          · rw [testBit_add_two_pow_of_lt v b i hi'] at hwi
            exact hbits i hi' hwi
          · exact hb
      · rintro ⟨hlt, hbits⟩
        by_cases hwb : w < 2 ^ b
        · exact Or.inl ⟨hwb, fun i hi => hbits i (Nat.lt_succ_of_lt hi)⟩
        · refine Or.inr ⟨w - 2 ^ b, ⟨⟨by rw [Nat.pow_succ] at hlt; omega, fun i hi hwi => ?_⟩,
            by omega⟩⟩
          have htest : (w - 2 ^ b + 2 ^ b).testBit i = (w - 2 ^ b).testBit i :=
            testBit_add_two_pow_of_lt (w - 2 ^ b) b i hi
          have heq : w - 2 ^ b + 2 ^ b = w := by omega
          rw [heq] at htest
          exact hbits i (Nat.lt_succ_of_lt hi) (htest.symm ▸ hwi)
    · simp only [ih]
      constructor
      · rintro ⟨hlt, hbits⟩
        refine ⟨lt_trans hlt (by rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := b) (by norm_num); omega),
          fun i hi hwi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hi' | rfl
        · exact hbits i hi' hwi
        · rw [Nat.testBit_eq_false_of_lt hlt] at hwi
          exact absurd hwi (by simp)
      · rintro ⟨hlt, hbits⟩
        have hwb : w.testBit b = false := by
          cases h : w.testBit b
          · rfl
          · exact absurd (hbits b (Nat.lt_succ_self b) h) hb
        have hwlt : w < 2 ^ b := by
          by_contra hge
          have hge' : 2 ^ b ≤ w := Nat.le_of_not_lt hge
          have hdiv : w / 2 ^ b = 1 := by
            rw [Nat.pow_succ] at hlt
            exact Nat.div_eq_of_lt_le (by simpa using hge') (by omega)
          have : w.testBit b = true := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
            rfl
          rw [this] at hwb
          exact absurd hwb (by simp)
        exact ⟨hwlt, fun i hi => hbits i (Nat.lt_succ_of_lt hi)⟩

theorem submasksAux_nodup (b u : ℕ) : (submasksAux b u).Nodup := by
  induction b with
  | zero => simp [submasksAux]
  | succ b ih =>
    simp only [submasksAux]
    split_ifs
    · rw [List.nodup_append]
      refine ⟨ih, ih.map (fun x y h => by omega), fun x hx y hy => ?_⟩
      simp only [List.mem_map] at hy
      obtain ⟨v, _, rfl⟩ := hy
      have hxlt := ((mem_submasksAux_iff b u x).1 hx).1
      omega
    · exact ih

theorem mem_submasks_iff (u : Fin 4096) (w : ℕ) :
    w ∈ submasks u.val ↔ ∃ _ : w < 4096, (w &&& u.val == w) = true := by
  rw [submasks, mem_submasksAux_iff]
  constructor
  · rintro ⟨hlt, hbits⟩
    have hlt' : w < 4096 := by simpa using hlt
    refine ⟨hlt', ?_⟩
    exact (sub_iff ⟨w, hlt'⟩ u).1 (fun p hp => hbits p.val p.isLt hp)
  · rintro ⟨hlt, hand⟩
    refine ⟨by simpa using hlt, fun i hi hwi => ?_⟩
    exact (sub_iff ⟨w, hlt⟩ u).2 hand ⟨i, hi⟩ hwi

theorem sum_ssubs_eq_list_sum (u : Fin 4096) (f : ℕ → ℕ) :
    (∑ w ∈ ssubs u, f w.val) = ((submasks u.val).map (fun w => if w ≠ u.val then f w else 0)).sum := by
  have hnodup : (submasks u.val).Nodup := submasksAux_nodup 12 u.val
  rw [← List.sum_toFinset _ hnodup]
  have hbij : (∑ w ∈ ssubs u, f w.val) =
      ∑ w ∈ (submasks u.val).toFinset.filter (· ≠ u.val), f w := by
    refine Finset.sum_bij (fun w _ => w.val) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [ssubs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [Finset.mem_filter, List.mem_toFinset, mem_submasks_iff]
      exact ⟨⟨w.isLt, hw.2⟩, fun h => hw.1 (Fin.ext h)⟩
    · intro w1 _ w2 _ heq
      exact Fin.ext heq
    · intro w hw
      rw [Finset.mem_filter, List.mem_toFinset, mem_submasks_iff] at hw
      obtain ⟨⟨hlt, hand⟩, hne⟩ := hw
      refine ⟨⟨w, hlt⟩, ?_, rfl⟩
      simp only [ssubs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hne (congrArg Fin.val h), hand⟩
    · intro _ _; rfl
  rw [hbij, Finset.sum_filter]

/-- Packed tables of `H r` on bad states (`r ≤ 6`), 12 bits per slot. -/
def tabH : ℕ → ℕ
  | 0 => 0x1
  | 1 => 0x17177f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007177f000000000000000000000000000000000000000000000000000000000003077f0000000000000000000000000001033f0000000000000117000001170117177f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077f000000000000000000000000000000000000000000000000000000000000037f0000000000000000000000000000013f0000000000000017000000170117177f000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000001f0000000000000007000000070017177f000000000000000000000000000000070000000000000003000000030007077f0000000000000001000000010003033f0000000000010117000101170117177e
  | 2 => 0x3000000000000000000000000000000030000000000000003000000030003066300000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000006300000000000000630000006300c6c6630000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000003000000030006c663000000000000000000000000000000000000000000000000000000000000566300000000000000000000000000005663000000000000566300009cc69cc6c663000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000003000000000000000300000003000306630000000000000000000000000000000000000000000000000000000000000063000000000000000000000000000000630000000000000063000000c69cc6c66300000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000300000000000000030000000655c6c66300000000000000000000000000000000000000000000000000000000555656630000000000000000000000005556566300000000cccecee6cccecee6cee6e6620000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000003000000010003066300000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000006300000000000000630000006300c6c6630000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000003000000030006c663000000000000000000000000000000000000000000000000000000000000566300000000000000000000000000005663000000000000cee6cccecee6cee6e6620000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000003000000030003066300000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000006300000000000000e66666cee6cee6e6620000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000006626666e666e6e662000000000000000000000000000000000000000000000000666666666666666200000000000000006666666666666662666666666666666266666662666262200000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000001000000030003066300000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000006300000000000000210000006300c6c6630000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000001000000030006c66300000000000000000000000000000000000000000000000000000000000056630000000000000000000000000000566300000000000056630000cee6cee6e662000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000003000000000000000100000003000306630000000000000000000000000000000000000000000000000000000000000063000000000000000000000000000000630000000000000063000000e6cee6e66200000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000300000000000000030000000666e6e662000000000000000000000000000000000000000000000000000000006666666200000000000000000000000066666662666666666666666266666662666262200000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000001000000010003066300000000000000000000000000000000000000000000000000000000000000630000000000000000000000000000006300000000000000630000006300e6e6620000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000030000000000000003000000030006e6620000000000000000000000000000000000000000000000000000000000006662000000000000000000000000000066623333333366666662666666626662622000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000300000000000000030000000300030662000000000000000000000000000000000000000000000000000000000000006200000000000000000000000000000062331133333333666233336662666262200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000023131313331333362313333623362622000000000000000000000000000000000333333333333333233333332333232203333333333333332333333323332322033333332333232203332322032202000
  | 3 => 0x5a000000000000000000000000000000000000000000000000000000000000005a0000000000000000000000000000005200000000000000580000005c0087872a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000872a000000000000000000000000000000000000000000000000000000000000872a0000000000000000000000000000872a0000000000008d2c0000cf3fcf3f3f120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000002a000000000000002c0000003fcf3f3f120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d3f3f12000000000000000000000000000000000000000000000000000000007d3f3f120000000000000000000000008745451400000000c663631bc663631b631b1b060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000002a000000000000002c0000002c003f3f1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f120000000000000000000000000000000000000000000000000000000000003f1200000000000000000000000000004514000000000000631bc663631b631b1b0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000014000000000000001b873e631b631b1b0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d3e3e1b3e1b1b060000000000000000000000000000000000000000000000007d3e3e1b3e1b1b060000000000000000cf63632463242406cf6363246324240663242406240606000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000002a000000000000001e0000002c003f3f1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f120000000000000000000000000000000000000000000000000000000000003f120000000000000000000000000000451400000000000045140000631b631b1b060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000001400000000000000140000001b631b1b060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e1b1b06000000000000000000000000000000000000000000000000000000003e1b1b0600000000000000000000000063242406cf63632463242406632424062406060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000014000000000000001400000014001b1b0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b060000000000000000000000000000000000000000000000000000000000001b06000000000000000000000000000024068d45451b63242406632424062406060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000006872d451b451b2406451b240624060600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000873f3f1b3f1b1b063f1b1b061b06060000000000000000000000000000000000873f3f1b3f1b1b063f1b1b061b060600873f3f1b3f1b1b063f1b1b061b0606003f1b1b061b0606001b060600060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000001e000000000000002a0000002c003f3f1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f120000000000000000000000000000000000000000000000000000000000003f1200000000000000000000000000002d0e00000000000045140000631b631b1b060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000e00000000000000140000001b631b1b060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e1b1b06000000000000000000000000000000000000000000000000000000003e1b1b060000000000000000000000003e1b1b06000000006324240663242406240606000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000e000000000000001400000014001b1b0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b060000000000000000000000000000000000000000000000000000000000001b0600000000000000000000000000001b0600000000000024066324240624060600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000060000000000000006451b24062406060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f1b1b061b0606000000000000000000000000000000000000000000000000003f1b1b061b060600873f3f1b3f1b1b063f1b1b061b0606003f1b1b061b0606001b060600060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000120000000000000000000000000000000e000000000000000e00000014001b1b0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b060000000000000000000000000000000000000000000000000000000000001b0600000000000000000000000000001b060000000000001b06000024062406060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000006000000000000000600000006240606000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b060600000000000000000000000000000000000000000000000000000000001b0606005c2c2c142c1414063f1b1b061b0606003f1b1b061b0606001b060600060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000600000000000000060000000600060600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000600582a1e0e2c1414062c1414061b0606002c1414061b0606001b06060006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000521e2a0e2a0e14062a0e1406140606002a0e140614060600140606000600000000000000000000000000000000000000000000000000000000000000000000005a2a2a122a1212062a121206120606002a1212061206060012060600060000005a2a2a122a1212062a121206120606002a1212061206060012060600060000002a12120612060600120606000600000012060600060000000600000000000000
  | 4 => 0x2100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000001fe00000000000000000000021800000000022e0002b82b80840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b80840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b80840000000000000000000000000000000000000000002c00860000000000000000002e808e00000039c0a839c0a80a801800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000008600000000000000000000008e0000000000a839c0a80a80180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002af0a80a80180000000000000000000000000000000000000000000000000000000000000000000000000000000000002af0a80a80180000000000000000000000000000000000002db0b00b00180000000000003960cc0cc0183960cc0cc0180cc01801800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000008600000000000000000000008e00000000008e0000a80a80180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180000000000000000000000000000000000000000000b00180000000000000000000cc0183960cc0cc0180cc0180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000180000000000000000000000182db0a80cc0180cc0180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002af0a80a80180a80180180000000000000000000000000000000000000000000000000000000000000000000000000002af0a80a80180a801801800000000000000000000000000039c0cc0cc0180cc01801800039c0cc0cc0180cc0180180000cc01801800001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000008600000000000000000000007a00000000008e0000a80a80180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180000000000000000000000000000000000000000000b00180000000000000000000b00180000000cc0180cc0180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000180000000000000000000000180000000000180cc0180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180180000000000000000000000000000000000000000cc01801800039c0cc0cc0180cc0180180000cc0180180000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000180000000000000000000000180000000000180000180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000180002e80b00b00180cc0180180000cc0180180000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00980b00180b00180180000b00180180000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b80a80a80180a80180180000a80180180000180000000000000000000000000000000000000000000000000000000002b80a80a80180a80180180000a80180180000180000000002b80a80a80180a80180180000a80180180000180000000000a801801800001800000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000000000000000000000000000000007400000000000000000000008600000000008e0000a80a80180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180000000000000000000000000000000000000000000980180000000000000000000b00180000000cc0180cc0180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000180000000000000000000000180000000000180cc0180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180180000000000000000000000000000000000000000a80180180000000000000000cc0180180000cc0180180000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000180000000000000000000000180000000000180000180180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000180000000000000000000000180000cc0180180000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00180180000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180180000180000000000000000000000000000000000000000000000000000000000000000000000000000000000a80180180000180000000002b80a80a80180a80180180000a80180180000180000000000a801801800001800000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000001800000000000000000000001800000000001800001801800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000001800000000000000000000001800000000001800001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000022e08e08e01808e0180180000a80180180000180000000000a801801800001800000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021808607a01808e01801800008e01801800001800000000008e0180180000180000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fe074086018086018018000086018018000018000000000086018018000018000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210084084018084018018000084018018000018000000000084018018000018000000000018000000000000000000000210084084018084018018000084018018000018000000000084018018000018000000000018000000000000000000000084018018000018000000000018000000000000000000000018000000000000000000000000000000000000000000000
  | 5 => 0x43800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043800000000000000000000000000000000000000000000043000000000000000000000044e00000000046e0004ec4ec0780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0780000000000000000000000000000000000000000004f607800000000000000000051e0780000005a00785a00780780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000780000000000000000000000780000000000785a00780780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0780780000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0780780000000000000000000000000000000000000005140780780000000000000005a00780780005a00780780000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000780000000000000000000000780000000000780000780780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000780000000000000000000000780005a00780780000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005140780780000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0780780000780000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0780780000780000000000000000000000000000000005a00780780000780000000005a00780780000780000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000780000000000000000000000780000000000780000780780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000780000000000000000000000780000000000780000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000780000000005a007807800007800000000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051e0780780000780000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f60780780000780000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0780780000780000000000780000000000000000000000000000000000000000000000000000000000000000000004ec0780780000780000000000780000000000000000000004ec0780780000780000000000780000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000780000000000000000000000780000000000780000780780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000780000000000000000000000780000000000780000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000780000000000000000000000780000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000780000000000000000000004ec07807800007800000000007800000000000000000000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046e07807800007800000000007800000000000000000000007800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044e078078000078000000000078000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000430078078000078000000000078000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000438078078000078000000000078000000000000000000000078000000000000000000000000000000000000000000000438078078000078000000000078000000000000000000000078000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x2d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000002d00000000000000000000002d00000000002d00002d02d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000002d00000000000000000000002d00000000002d00002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000002d00000000000000000000002d00000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000002d00000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

/-- Slot width of the packed table `tabH r`. -/
def wid : ℕ → ℕ
  | 0 => 12 | 1 => 1 | 2 => 4 | 3 => 8 | _ => 12

/-- Entry `w` of the packed table `tabH r`. -/
def tv (r w : ℕ) : ℕ := (tabH r >>> (wid r * w)) % 2 ^ wid r

theorem baseH (w : Fin 4096) : H 0 w = tv 0 w.val := by
  have htab0 : tabH 0 = 1 := rfl
  unfold H tv
  rw [htab0, show wid 0 = 12 from rfl]
  by_cases hw : w = 0
  · subst hw; decide
  · rw [if_neg hw]
    have hpos : 1 ≤ w.val := Nat.pos_of_ne_zero (fun h => hw (Fin.ext h))
    have hpow : 1 < 2 ^ (12 * w.val) := one_lt_pow₀ (by norm_num) (by omega)
    have hzero : 1 >>> (12 * w.val) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hpow
    rw [hzero, Nat.zero_mod]

/-- Fast check of one step of `H` on a single code `u` for all `r < 6`. -/
def checkHAt (u : ℕ) : Bool :=
  if isBad u then
    let sm := (submasks u).filter (fun w => w != u && compc w u)
    (List.range 6).all (fun r => (sm.map (fun w => tv r w)).sum == tv (r + 1) u)
  else true

theorem checkH_chunk (c : ℕ) (hc : ((List.range 512).all (fun j => checkHAt (c * 512 + j))) = true)
    (u : Fin 4096) (hu : u.val / 512 = c) (hbad : isBad u.val = true) (r : ℕ) (hr : r < 6) :
    ((submasks u.val).map (fun w => if w ≠ u.val then
      (if compc w u.val = true then tv r w else 0) else 0)).sum =
      tv (r + 1) u.val := by
  have hj : u.val % 512 ∈ List.range 512 := List.mem_range.2 (Nat.mod_lt _ (by norm_num))
  have hcheck := List.all_eq_true.1 hc (u.val % 512) hj
  have hueq : c * 512 + u.val % 512 = u.val := by omega
  rw [hueq] at hcheck
  unfold checkHAt at hcheck
  rw [if_pos hbad] at hcheck
  have hr' := List.all_eq_true.1 hcheck r (List.mem_range.2 hr)
  rw [beq_iff_eq] at hr'
  rw [← hr']
  clear hc hcheck hr' hu hj hueq
  induction (submasks u.val) with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h1 : w ≠ u.val
    · by_cases h2 : compc w u.val = true
      · have hcond : (w != u.val && compc w u.val) = true := by simp [h1, h2]
        rw [if_pos hcond, List.map_cons, List.sum_cons, if_pos h1, if_pos h2, ih]
      · have hcond : (w != u.val && compc w u.val) = false := by simp [h2]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, if_pos h1, if_neg h2, zero_add, ih]
    · have hcond : (w != u.val && compc w u.val) = false := by
        simp [not_ne_iff.1 h1]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, if_neg h1, zero_add, ih]

theorem checkH_0 : ((List.range 512).all (fun j => checkHAt (0 * 512 + j))) = true := by
  decide +kernel

theorem checkH_1 : ((List.range 512).all (fun j => checkHAt (1 * 512 + j))) = true := by
  decide +kernel

theorem checkH_2 : ((List.range 512).all (fun j => checkHAt (2 * 512 + j))) = true := by
  decide +kernel

theorem checkH_3 : ((List.range 512).all (fun j => checkHAt (3 * 512 + j))) = true := by
  decide +kernel

theorem checkH_4 : ((List.range 512).all (fun j => checkHAt (4 * 512 + j))) = true := by
  decide +kernel

theorem checkH_5 : ((List.range 512).all (fun j => checkHAt (5 * 512 + j))) = true := by
  decide +kernel

theorem checkH_6 : ((List.range 512).all (fun j => checkHAt (6 * 512 + j))) = true := by
  decide +kernel

theorem checkH_7 : ((List.range 512).all (fun j => checkHAt (7 * 512 + j))) = true := by
  decide +kernel

theorem stepH_all (r : ℕ) (hr : r < 6) (u : Fin 4096) (hu : isBad u.val = true) :
    ((submasks u.val).map (fun w => if w ≠ u.val then
      (if compc w u.val = true then tv r w else 0) else 0)).sum =
      tv (r + 1) u.val := by
  have hlt := u.isLt
  obtain ⟨c, hc⟩ : ∃ c, u.val / 512 = c := ⟨_, rfl⟩
  have hc2 : c < 8 := by omega
  interval_cases c
  · exact checkH_chunk 0 checkH_0 u hc hu r hr
  · exact checkH_chunk 1 checkH_1 u hc hu r hr
  · exact checkH_chunk 2 checkH_2 u hc hu r hr
  · exact checkH_chunk 3 checkH_3 u hc hu r hr
  · exact checkH_chunk 4 checkH_4 u hc hu r hr
  · exact checkH_chunk 5 checkH_5 u hc hu r hr
  · exact checkH_chunk 6 checkH_6 u hc hu r hr
  · exact checkH_chunk 7 checkH_7 u hc hu r hr

theorem H_eq_tb (r : ℕ) (hr : r ≤ 6) : ∀ u : Fin 4096, isBad u.val = true →
    H r u = tv r u.val := by
  induction r with
  | zero => intro u _; exact baseH u
  | succ r ih =>
    intro u hu
    simp only [H]
    have hcongr : (∑ w ∈ ssubs u, if compc w.val u.val = true then H r w else 0) =
        ∑ w ∈ ssubs u, if compc w.val u.val = true then tv r w.val else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [ssubs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [ih (by omega) w (isBad_of_sub hw.2 hu)]
    rw [hcongr]
    rw [sum_ssubs_eq_list_sum u (fun w => if compc w u.val = true then tv r w else 0)]
    exact stepH_all r (by omega) u hu

/-- Single-state contribution to `Qsum r p`, evaluated via `tabH`. -/
def qStep (r p u : ℕ) : ℕ :=
  if isBdy u = true ∧ popc u = p then
    ((submasks u).map (fun w => if w ≠ u then
      (if isBad w = true ∧ compc w u = true then tv r w else 0) else 0)).sum
  else 0

/-- Exact values of `Qsum r p` for `r < 7` and `p < 13`. -/
def qVal : ℕ → ℕ → ℕ
  | 0, 2 => 1 | 0, 3 => 10 | 0, 4 => 10
  | 1, 2 => 2 | 1, 3 => 140 | 1, 4 => 810 | 1, 5 => 1340 | 1, 6 => 991 | 1, 7 => 276
  | 2, 3 => 220 | 2, 4 => 3870 | 2, 5 => 14932 | 2, 6 => 22126 | 2, 7 => 11720
  | 3, 4 => 3960 | 3, 5 => 38840 | 3, 6 => 109290 | 3, 7 => 97876
  | 4, 5 => 27840 | 4, 6 => 185816 | 4, 7 => 295552
  | 5, 6 => 101040 | 5, 7 => 367296
  | 6, 7 => 159840
  | _, _ => 0

theorem sum_fin4096_eq_list (f : ℕ → ℕ) :
    (∑ u : Fin 4096, f u.val) = ((List.range 4096).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range f 4096]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem Qsum_eq_list (r p : ℕ) (hr : r ≤ 6) :
    Qsum r p = ((List.range 4096).map (qStep r p)).sum := by
  rw [← sum_fin4096_eq_list]
  unfold Qsum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold qStep
  split_ifs with hu
  · have hcongr : (∑ w ∈ ssubs u, if isBad w.val = true ∧ compc w.val u.val = true then H r w else 0) =
        ∑ w ∈ ssubs u, if isBad w.val = true ∧ compc w.val u.val = true then tv r w.val else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hw
      · exact H_eq_tb r hr w hw.1
      · rfl
    rw [hcongr]
    exact sum_ssubs_eq_list_sum u (fun w => if isBad w = true ∧ compc w u.val = true then tv r w else 0)
  · rfl

theorem bdy_popc_bounds : ((List.range 4096).all (fun u => !isBdy u || (2 ≤ popc u && popc u ≤ 7))) = true := by
  decide +kernel

theorem Qsum_eq_zero_of_out_of_range {r p : ℕ} (hp : p < 2 ∨ 7 < p) : Qsum r p = 0 := by
  unfold Qsum
  apply Finset.sum_eq_zero
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hmem := List.all_eq_true.1 bdy_popc_bounds u.val (List.mem_range.2 u.isLt)
  rw [hu.1] at hmem
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hmem
  omega

theorem Qsum_eq_zero_of_le {r p : ℕ} (hrp : p ≤ r) : Qsum r p = 0 := by
  unfold Qsum
  apply Finset.sum_eq_zero
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  apply Finset.sum_eq_zero
  intro w hw
  split_ifs
  · exact H_eq_zero_of_lt (by have := popc_lt_of_ssub hw; omega)
  · rfl

/-- Computes `(Qsum 0 p, ..., Qsum 6 p)` in a single pass over `List.range 4096` for fixed `p`. -/
def qTuple (p : ℕ) : List ℕ :=
  (List.range 4096).foldl (fun acc u =>
    if isBdy u && popc u == p then
      let sm := (submasks u).filter (fun w => w != u && isBad w && compc w u)
      [acc.getD 0 0 + (sm.map (fun w => tv 0 w)).sum,
       acc.getD 1 0 + (sm.map (fun w => tv 1 w)).sum,
       acc.getD 2 0 + (sm.map (fun w => tv 2 w)).sum,
       acc.getD 3 0 + (sm.map (fun w => tv 3 w)).sum,
       acc.getD 4 0 + (sm.map (fun w => tv 4 w)).sum,
       acc.getD 5 0 + (sm.map (fun w => tv 5 w)).sum,
       acc.getD 6 0 + (sm.map (fun w => tv 6 w)).sum]
    else acc) [0, 0, 0, 0, 0, 0, 0]

theorem qStep_eq_filter (r p u : ℕ) :
    qStep r p u = if isBdy u && popc u == p then
      (((submasks u).filter (fun w => w != u && isBad w && compc w u)).map (fun w => tv r w)).sum
    else 0 := by
  unfold qStep
  by_cases h : isBdy u = true ∧ popc u = p
  · have hb : (isBdy u && popc u == p) = true := by simp [h.1, h.2]
    rw [if_pos h, if_pos hb]
    induction (submasks u) with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h1 : w ≠ u
      · by_cases h2 : isBad w = true ∧ compc w u = true
        · have hc : (w != u && isBad w && compc w u) = true := by simp [h1, h2.1, h2.2]
          rw [if_pos hc, List.map_cons, List.sum_cons, if_pos h1, if_pos h2, ih]
        · have hc : (w != u && isBad w && compc w u) = false := by
            cases hb1 : isBad w <;> cases hb2 : compc w u <;> simp_all
          simp only [hc, Bool.false_eq_true, ↓reduceIte, if_pos h1, if_neg h2, zero_add, ih]
      · have hc : (w != u && isBad w && compc w u) = false := by simp [not_ne_iff.1 h1]
        simp only [hc, Bool.false_eq_true, ↓reduceIte, if_neg h1, zero_add, ih]
  · have hb : (isBdy u && popc u == p) = false := by
      cases h1 : isBdy u <;> simp_all
    rw [if_neg h, if_neg (by simp [hb])]

theorem foldl_qTuple_getD (p r : ℕ) (hr : r < 7) (L : List ℕ) (init : List ℕ) (hinit : init.length = 7) :
    (L.foldl (fun acc u =>
      if isBdy u && popc u == p then
        let sm := (submasks u).filter (fun w => w != u && isBad w && compc w u)
        [acc.getD 0 0 + (sm.map (fun w => tv 0 w)).sum,
         acc.getD 1 0 + (sm.map (fun w => tv 1 w)).sum,
         acc.getD 2 0 + (sm.map (fun w => tv 2 w)).sum,
         acc.getD 3 0 + (sm.map (fun w => tv 3 w)).sum,
         acc.getD 4 0 + (sm.map (fun w => tv 4 w)).sum,
         acc.getD 5 0 + (sm.map (fun w => tv 5 w)).sum,
         acc.getD 6 0 + (sm.map (fun w => tv 6 w)).sum]
      else acc) init).getD r 0 = init.getD r 0 + (L.map (qStep r p)).sum := by
  induction L generalizing init with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with hu
    · rw [ih _ rfl]
      have hget : [init.getD 0 0 + (((submasks u).filter (fun w => w != u && isBad w && compc w u)).map (fun w => tv 0 w)).sum,
          init.getD 1 0 + (((submasks u).filter (fun w => w != u && isBad w && compc w u)).map (fun w => tv 1 w)).sum,
          init.getD 2 0 + (((submasks u).filter (fun w => w != u && isBad w && compc w u)).map (fun w => tv 2 w)).sum,
          init.getD 3 0 + (((submasks u).filter (fun w => w != u && isBad w && compc w u)).map (fun w => tv 3 w)).sum,
          init.getD 4 0 + (((submasks u).filter (fun w => w != u && isBad w && compc w u)).map (fun w => tv 4 w)).sum,
          init.getD 5 0 + (((submasks u).filter (fun w => w != u && isBad w && compc w u)).map (fun w => tv 5 w)).sum,
          init.getD 6 0 + (((submasks u).filter (fun w => w != u && isBad w && compc w u)).map (fun w => tv 6 w)).sum].getD r 0 =
          init.getD r 0 + qStep r p u := by
        rw [qStep_eq_filter, if_pos hu]
        interval_cases r <;> rfl
      rw [hget, add_assoc]
    · rw [ih _ hinit, qStep_eq_filter, if_neg hu, zero_add]

theorem qTuple_getD (r p : ℕ) (hr : r < 7) :
    (qTuple p).getD r 0 = ((List.range 4096).map (qStep r p)).sum := by
  unfold qTuple
  rw [foldl_qTuple_getD p r hr _ _ rfl]
  have h0 : ([0, 0, 0, 0, 0, 0, 0] : List ℕ).getD r 0 = 0 := by
    interval_cases r <;> rfl
  rw [h0, zero_add]

theorem qTuple_2 : qTuple 2 = [1, 2, 0, 0, 0, 0, 0] := by decide +kernel
theorem qTuple_3 : qTuple 3 = [10, 140, 220, 0, 0, 0, 0] := by decide +kernel
theorem qTuple_4 : qTuple 4 = [10, 810, 3870, 3960, 0, 0, 0] := by decide +kernel
theorem qTuple_5 : qTuple 5 = [0, 1340, 14932, 38840, 27840, 0, 0] := by decide +kernel
theorem qTuple_6 : qTuple 6 = [0, 991, 22126, 109290, 185816, 101040, 0] := by decide +kernel
theorem qTuple_7 : qTuple 7 = [0, 276, 11720, 97876, 295552, 367296, 159840] := by decide +kernel

theorem Qsum_eq_qVal (r p : ℕ) (hp : p < 13) : Qsum r p = qVal r p := by
  by_cases hr : r < 7
  · by_cases hp2 : p < 2 ∨ 7 < p
    · rw [Qsum_eq_zero_of_out_of_range hp2]
      interval_cases r <;> interval_cases p <;> first | omega | rfl
    · rw [Qsum_eq_list r p (by omega), ← qTuple_getD r p hr]
      have hp1 : 2 ≤ p := by omega
      have hp2' : p ≤ 7 := by omega
      interval_cases p
      · rw [qTuple_2]; interval_cases r <;> rfl
      · rw [qTuple_3]; interval_cases r <;> rfl
      · rw [qTuple_4]; interval_cases r <;> rfl
      · rw [qTuple_5]; interval_cases r <;> rfl
      · rw [qTuple_6]; interval_cases r <;> rfl
      · rw [qTuple_7]; interval_cases r <;> rfl
  · rw [Qsum_eq_zero_of_ge_7 (by omega)]
    unfold qVal
    cases r with
    | zero => omega
    | succ r1 =>
      cases r1 with
      | zero => omega
      | succ r2 =>
        cases r2 with
        | zero => omega
        | succ r3 =>
          cases r3 with
          | zero => omega
          | succ r4 =>
            cases r4 with
            | zero => omega
            | succ r5 =>
              cases r5 with
              | zero => omega
              | succ r6 =>
                cases r6 with
                | zero => omega
                | succ _ => rfl

/-- Evaluates `H m 4095` from `qVal` and `fubini`. -/
def cEval (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.range m, ∑ p ∈ Finset.range 13, qVal r p * fubini (12 - p) (m - 1 - r)

theorem H_4095_eq_cEval (m : ℕ) : H m 4095 = cEval m := by
  rw [H_4095_eq_sum_Tbad]
  unfold cEval
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Tbad_eq_sum_Qsum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Qsum_eq_qVal r p (Finset.mem_range.1 hp)]

theorem cEval_vals :
    cEval 0 = 0 ∧ cEval 1 = 0 ∧ cEval 2 = 21 ∧ cEval 3 = 12221 ∧ cEval 4 = 866054 ∧
    cEval 5 = 18385850 ∧ cEval 6 = 171601980 ∧ cEval 7 = 843704728 ∧ cEval 8 = 2387538960 ∧
    cEval 9 = 4022539920 ∧ cEval 10 = 3981732960 ∧ cEval 11 = 2136090240 ∧ cEval 12 = 479001600 := by
  decide +kernel

theorem a_formula (n : ℕ) :
    a n = 21 * (n + 1).choose 2 + 12221 * (n + 1).choose 3 + 866054 * (n + 1).choose 4
      + 18385850 * (n + 1).choose 5 + 171601980 * (n + 1).choose 6 + 843704728 * (n + 1).choose 7
      + 2387538960 * (n + 1).choose 8 + 4022539920 * (n + 1).choose 9
      + 3981732960 * (n + 1).choose 10 + 2136090240 * (n + 1).choose 11
      + 479001600 * (n + 1).choose 12 := by
  rw [a_eq_G, G_eq_sum_H]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := cEval_vals
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    H_4095_eq_cEval, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  ring

theorem a_vals :
    a 1 = 21 ∧ a 2 = 12284 ∧ a 3 = 915064 ∧ a 4 = 22838540 ∧ a 5 = 295152625 ∧
    a 6 = 2461761504 ∧ a 7 = 15032948568 ∧ a 8 = 72725094312 ∧ a 9 = 293743941525 ∧
    a 10 = 1027603529940 ∧ a 11 = 3197464381472 ∧ a 12 = 9027047995732 ∧ a 13 = 23478340317185 := by
  simp only [a_formula]
  decide +kernel

/-! ### Forward differences, recurrence, and generating function -/

/-- The `d`-th forward difference of a sequence `f : ℕ → ℤ`. -/
def fwdDiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, m => f m
  | d + 1, f, m => fwdDiff d f (m + 1) - fwdDiff d f m

theorem fwdDiff_add (d : ℕ) (f g : ℕ → ℤ) :
    ∀ m, fwdDiff d (fun x => f x + g x) m = fwdDiff d f m + fwdDiff d g m := by
  induction d with
  | zero => intro _; rfl
  | succ d ih => intro m; simp only [fwdDiff, ih]; ring

theorem fwdDiff_const_mul (d : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    ∀ m, fwdDiff d (fun x => c * f x) m = c * fwdDiff d f m := by
  induction d with
  | zero => intro _; rfl
  | succ d ih => intro m; simp only [fwdDiff, ih]; ring

theorem fwdDiff_succ_right (d : ℕ) (f : ℕ → ℤ) :
    ∀ m, fwdDiff (d + 1) f m = fwdDiff d (fun x => f (x + 1) - f x) m := by
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro m
    rw [fwdDiff, ih (m + 1), ih m]
    rfl

theorem fwdDiff_choose (k : ℕ) : ∀ m, fwdDiff (k + 1) (fun x => ((x + 1).choose k : ℤ)) m = 0 := by
  induction k with
  | zero =>
    intro m
    simp [fwdDiff]
  | succ k ih =>
    intro m
    rw [fwdDiff_succ_right]
    have hstep : (fun x => (((x + 1 + 1).choose (k + 1) : ℤ) - ((x + 1).choose (k + 1) : ℤ))) =
        (fun x => ((x + 1).choose k : ℤ)) := by
      funext x
      have hc : (x + 1 + 1).choose (k + 1) = (x + 1).choose k + (x + 1).choose (k + 1) :=
        Nat.choose_succ_succ (x + 1) k
      omega
    rw [hstep]
    exact ih m

theorem fwdDiff_choose_of_gt {d k : ℕ} (h : k < d) :
    ∀ m, fwdDiff d (fun x => ((x + 1).choose k : ℤ)) m = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + (k + 1) := ⟨d - (k + 1), by omega⟩
  induction r with
  | zero => simpa using fwdDiff_choose k
  | succ r ih =>
    intro m
    rw [show r + 1 + (k + 1) = (r + (k + 1)) + 1 by omega]
    rw [fwdDiff, ih (by omega) (m + 1), ih (by omega) m, sub_self]

theorem fwdDiff_13_expand (f : ℕ → ℤ) (m : ℕ) :
    fwdDiff 13 f m =
      f (m + 13) - 13 * f (m + 12) + 78 * f (m + 11) - 286 * f (m + 10) + 715 * f (m + 9)
        - 1287 * f (m + 8) + 1716 * f (m + 7) - 1716 * f (m + 6) + 1287 * f (m + 5)
        - 715 * f (m + 4) + 286 * f (m + 3) - 78 * f (m + 2) + 13 * f (m + 1) - f m := by
  simp only [fwdDiff]
  ring

theorem fwdDiff_13_a (m : ℕ) : fwdDiff 13 (fun x => (a x : ℤ)) m = 0 := by
  have ha : (fun x => (a x : ℤ)) =
      fun x => 21 * ((x + 1).choose 2 : ℤ) + 12221 * ((x + 1).choose 3 : ℤ)
        + 866054 * ((x + 1).choose 4 : ℤ) + 18385850 * ((x + 1).choose 5 : ℤ)
        + 171601980 * ((x + 1).choose 6 : ℤ) + 843704728 * ((x + 1).choose 7 : ℤ)
        + 2387538960 * ((x + 1).choose 8 : ℤ) + 4022539920 * ((x + 1).choose 9 : ℤ)
        + 3981732960 * ((x + 1).choose 10 : ℤ) + 2136090240 * ((x + 1).choose 11 : ℤ)
        + 479001600 * ((x + 1).choose 12 : ℤ) := by
    funext x
    exact_mod_cast a_formula x
  rw [ha]
  simp only [fwdDiff_add, fwdDiff_const_mul,
    fwdDiff_choose_of_gt (d := 13) (k := 2) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 3) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 4) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 5) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 6) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 7) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 8) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 9) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 10) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 11) (by omega),
    fwdDiff_choose_of_gt (d := 13) (k := 12) (by omega)]
  norm_num

theorem recurrence (n : ℕ) (hn : 13 < n) :
    (a n : ℤ) = 13 * a (n - 1) - 78 * a (n - 2) + 286 * a (n - 3) - 715 * a (n - 4)
      + 1287 * a (n - 5) - 1716 * a (n - 6) + 1716 * a (n - 7) - 1287 * a (n - 8)
      + 715 * a (n - 9) - 286 * a (n - 10) + 78 * a (n - 11) - 13 * a (n - 12)
      + a (n - 13) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  have h := fwdDiff_13_a m
  rw [fwdDiff_13_expand] at h
  simp only [show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega,
    show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega,
    show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega,
    show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega,
    show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega,
    show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega,
    show m + 13 - 13 = m by omega]
  linarith

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 13 =
      X * (21 + 12011 * X + 757010 * X ^ 2 + 11894854 * X ^ 3 + 66128388 * X ^ 4
        + 153231228 * X ^ 5 + 158628614 * X ^ 6 + 73421530 * X ^ 7 + 14037031 * X ^ 8
        + 882297 * X ^ 9 + 8616 * X ^ 10) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := a_vals
  have key : PowerSeries.mk F * (1 - X) ^ 13 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 13 * (PowerSeries.mk F * X ^ 1)
        + C 78 * (PowerSeries.mk F * X ^ 2) - C 286 * (PowerSeries.mk F * X ^ 3)
        + C 715 * (PowerSeries.mk F * X ^ 4) - C 1287 * (PowerSeries.mk F * X ^ 5)
        + C 1716 * (PowerSeries.mk F * X ^ 6) - C 1716 * (PowerSeries.mk F * X ^ 7)
        + C 1287 * (PowerSeries.mk F * X ^ 8) - C 715 * (PowerSeries.mk F * X ^ 9)
        + C 286 * (PowerSeries.mk F * X ^ 10) - C 78 * (PowerSeries.mk F * X ^ 11)
        + C 13 * (PowerSeries.mk F * X ^ 12) - C 1 * (PowerSeries.mk F * X ^ 13) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X * (21 + 12011 * X + 757010 * X ^ 2 + 11894854 * X ^ 3 + 66128388 * X ^ 4
        + 153231228 * X ^ 5 + 158628614 * X ^ 6 + 73421530 * X ^ 7 + 14037031 * X ^ 8
        + 882297 * X ^ 9 + 8616 * X ^ 10) : ℚ⟦X⟧) =
      C 21 * X ^ 1 + C 12011 * X ^ 2 + C 757010 * X ^ 3 + C 11894854 * X ^ 4
        + C 66128388 * X ^ 5 + C 153231228 * X ^ 6 + C 158628614 * X ^ 7 + C 73421530 * X ^ 8
        + C 14037031 * X ^ 9 + C 882297 * X ^ 10 + C 8616 * X ^ 11 := by
    simp only [map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 14
  · interval_cases k <;> norm_num [hF, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 14 := ⟨k - 14, by omega⟩
    have hr := recurrence (j + 14) (by omega)
    have hrq : ((a (j + 14) : ℤ) : ℚ) =
        ((13 * a (j + 14 - 1) - 78 * a (j + 14 - 2) + 286 * a (j + 14 - 3)
          - 715 * a (j + 14 - 4) + 1287 * a (j + 14 - 5) - 1716 * a (j + 14 - 6)
          + 1716 * a (j + 14 - 7) - 1287 * a (j + 14 - 8) + 715 * a (j + 14 - 9)
          - 286 * a (j + 14 - 10) + 78 * a (j + 14 - 11) - 13 * a (j + 14 - 12)
          + a (j + 14 - 13) : ℤ) : ℚ) := by
      rw [hr]
    push_cast at hrq
    simp only [show 0 ≤ j + 14 by omega, show 1 ≤ j + 14 by omega, show 2 ≤ j + 14 by omega,
      show 3 ≤ j + 14 by omega, show 4 ≤ j + 14 by omega, show 5 ≤ j + 14 by omega,
      show 6 ≤ j + 14 by omega, show 7 ≤ j + 14 by omega, show 8 ≤ j + 14 by omega,
      show 9 ≤ j + 14 by omega, show 10 ≤ j + 14 by omega, show 11 ≤ j + 14 by omega,
      show 12 ≤ j + 14 by omega, show 13 ≤ j + 14 by omega,
      show j + 14 - 0 = j + 14 by omega, show j + 14 - 1 = j + 13 by omega,
      show j + 14 - 2 = j + 12 by omega, show j + 14 - 3 = j + 11 by omega,
      show j + 14 - 4 = j + 10 by omega, show j + 14 - 5 = j + 9 by omega,
      show j + 14 - 6 = j + 8 by omega, show j + 14 - 7 = j + 7 by omega,
      show j + 14 - 8 = j + 6 by omega, show j + 14 - 9 = j + 5 by omega,
      show j + 14 - 10 = j + 4 by omega, show j + 14 - 11 = j + 3 by omega,
      show j + 14 - 12 = j + 2 by omega, show j + 14 - 13 = j + 1 by omega,
      show ¬ (j + 14 = 0) by omega, show ¬ (j + 13 = 0) by omega,
      show ¬ (j + 12 = 0) by omega, show ¬ (j + 11 = 0) by omega,
      show ¬ (j + 10 = 0) by omega, show ¬ (j + 9 = 0) by omega,
      show ¬ (j + 8 = 0) by omega, show ¬ (j + 7 = 0) by omega,
      show ¬ (j + 6 = 0) by omega, show ¬ (j + 5 = 0) by omega,
      show ¬ (j + 4 = 0) by omega, show ¬ (j + 3 = 0) by omega,
      show ¬ (j + 2 = 0) by omega, show ¬ (j + 1 = 0) by omega,
      show ¬ (j + 14 = 1) by omega, show ¬ (j + 14 = 2) by omega,
      show ¬ (j + 14 = 3) by omega, show ¬ (j + 14 = 4) by omega,
      show ¬ (j + 14 = 5) by omega, show ¬ (j + 14 = 6) by omega,
      show ¬ (j + 14 = 7) by omega, show ¬ (j + 14 = 8) by omega,
      show ¬ (j + 14 = 9) by omega, show ¬ (j + 14 = 10) by omega,
      show ¬ (j + 14 = 11) by omega,
      if_true, if_false, hF] at hrq ⊢
    linarith

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250065.main :=
  ⟨OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
