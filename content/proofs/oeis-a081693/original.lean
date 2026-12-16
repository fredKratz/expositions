import OMAStatements.S_oeis_a081693

namespace OMA.S_oeis_a081693

noncomputable def P (b n : ℕ) := Nat.nth (fun i => w i = b) (n - 1) + 1

lemma sig_append : ∀ u v, sig (u ++ v) = sig u ++ sig v
  | [], _ => rfl
  | 0 :: u, v => by simp [sig, sig_append u v]
  | 1 :: u, v => by simp [sig, sig_append u v]
  | (x + 2) :: u, v => by simp [sig, sig_append u v]

lemma sg : ∀ l, (∀ x ∈ l, x ≤ 1) → (∀ x ∈ sig l, x ≤ 1) ∧ (sig l).IsChain (fun x y => x = 0 ∨ y = 0) ∧
    (sig l).head? ≠ some 1 ∧ (sig l).length + 2 * l.count 0 = 4 * l.length ∧
    (sig l).count 1 = l.count 0
  | [], _ => by simp [sig]
  | x :: l, h => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := sg l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    cases hs : sig l <;> rw [hs] at h1 h2 h3 h4 h5 <;> interval_cases x <;> simp [sig, hs] at h1 h2 h3 h4 h5 ⊢ <;> first | omega | exact ⟨h1, h2, by omega, h5⟩ | exact ⟨h1, ⟨by omega, h2⟩, by omega, h5⟩

lemma si : ∀ m, ∀ x ∈ sigIter m, x ≤ 1
  | 0 => by simp [sigIter]
  | m + 1 => (sg _ (si m)).1

lemma sl : ∀ m, m + 1 ≤ (sigIter m).length
  | 0 => le_rfl
  | m + 1 => by
    have := sl m
    have := (sg _ (si m)).2.2.2.1
    have := List.count_le_length (a := 0) (l := sigIter m)
    show _ ≤ (sig _).length
    omega

lemma sp : ∀ m, sigIter m <+: sigIter (m + 1)
  | 0 => ⟨[1], rfl⟩
  | m + 1 => by
    obtain ⟨r, hr⟩ := sp m
    exact ⟨sig r, by show sig (sigIter m) ++ sig r = sig (sigIter (m + 1)); rw [← hr, sig_append]⟩

lemma w_eq (m i : ℕ) (hi : i < (sigIter m).length) : w i = (sigIter m).getD i 0 := by
  have := sl (i + 1)
  have hp : ∀ a b, a ≤ b → sigIter a <+: sigIter b := fun a b h => by
    induction b, h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ b _ ih => exact ih.trans (sp b)
  unfold w
  rcases le_total m (i + 1) with h | h <;> obtain ⟨r, hr⟩ := hp _ _ h <;> rw [← hr]
  · rw [List.getD_append _ _ _ _ hi]
  · rw [List.getD_append _ _ _ _ (by omega)]

lemma w_le (i : ℕ) : w i ≤ 1 := by
  have := sl (i + 1)
  rw [w_eq (i + 1) i (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact si _ _ (List.getElem_mem _)

lemma w_no11 (i : ℕ) : w i = 0 ∨ w (i + 1) = 0 := by
  have h : (sigIter (i + 2)).IsChain (fun x y => x = 0 ∨ y = 0) := (sg _ (si (i + 1))).2.1
  have := sl (i + 2)
  rw [w_eq (i + 2) i (by omega), w_eq (i + 2) (i + 1) (by omega), List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega)]
  exact h.getElem i (by omega)

lemma ct (m N : ℕ) (hN : N ≤ (sigIter m).length) (b : ℕ) :
    Nat.count (fun i => w i = b) N = ((sigIter m).take N).count b := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega),
      List.count_append, w_eq m N (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp [List.count_singleton]

lemma image_one (j : ℕ) (hj : w j = 0) : w (4 * j - 2 * Nat.count (fun i => w i = 0) j + 1) = 1 ∧ Nat.count (fun i => w i = 1) (4 * j - 2 * Nat.count (fun i => w i = 0) j + 1) = Nat.count (fun i => w i = 0) j := by
  have hl := sl (j + 1)
  have hd : (sigIter (j + 1)).drop j = 0 :: (sigIter (j + 1)).drop (j + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    have := w_eq (j + 1) j (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), hj] at this
    rw [this]
  have hc : Nat.count (fun i => w i = 0) j = ((sigIter (j + 1)).take j).count 0 := ct _ _ (by omega) 0
  have hg := sg ((sigIter (j + 1)).take j) fun x hx => si (j + 1) x (List.mem_of_mem_take hx)
  have hlen : ((sigIter (j + 1)).take j).length = j := by simp; omega
  have hsig : sigIter (j + 2) = sig ((sigIter (j + 1)).take j) ++ (0 :: 1 :: sig ((sigIter (j + 1)).drop (j + 1))) := by
    show sig (sigIter (j + 1)) = _
    conv_lhs => rw [← List.take_append_drop j (sigIter (j + 1)), sig_append, hd]
    rfl
  have ht : 4 * j - 2 * Nat.count (fun i => w i = 0) j + 1 = (sig ((sigIter (j + 1)).take j)).length + 1 := by omega
  have := List.count_le_length (a := 0) (l := (sigIter (j + 1)).take j)
  have := (hg).2.2.2.1
  rw [ht]
  constructor
  · rw [w_eq (j + 2) _ (by rw [hsig]; simp), hsig, List.getD_append_right _ _ _ _ (by omega)]
    simp
  · rw [ct (j + 2) _ (by rw [hsig]; simp) 1, hsig, List.take_append, List.take_of_length_le (by omega),
      List.count_append, hg.2.2.2.2, hc]
    simp

lemma zinf : {i | w i = 0}.Infinite := Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
  have := w_no11 (B + 1)
  have := w_le (B + 1 + 1)
  have := w_le (B + 1)
  by_cases ha : w (B + 1) = 0
  · have := hB ha
    omega
  · have := hB (show w (B + 1 + 1) = 0 by omega)
    omega

lemma oinf : {i | w i = 1}.Infinite := Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
  obtain ⟨j, hj, hjB⟩ := zinf.exists_gt (B + 1)
  have := hB (image_one j hj).1
  have := Nat.count_le (p := fun i => w i = 0) (n := j)
  omega

lemma ones_eq (n : ℕ) (hn : 1 ≤ n) : P 1 n = 4 * P 0 n - 2 * n := by
  have hj : w (Nat.nth (fun i => w i = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite zinf _
  have hcj : Nat.count (fun i => w i = 0) (Nat.nth (fun i => w i = 0) (n - 1)) = n - 1 := Nat.count_nth_of_infinite zinf _
  obtain ⟨h1, h2⟩ := image_one _ hj
  have := Nat.nth_count (p := fun i => w i = 1) h1
  rw [h2, hcj] at this
  have := Nat.count_le (p := fun i => w i = 0) (n := Nat.nth (fun i => w i = 0) (n - 1))
  unfold P
  simp only [hcj] at *
  omega

lemma letter_iff (b : ℕ) (hinf : {i | w i = b}.Infinite) (i : ℕ) :
    w i = b ↔ ∃ n, 1 ≤ n ∧ P b n = i + 1 := by
  refine ⟨fun h => ⟨Nat.count (fun i => w i = b) i + 1, by omega, ?_⟩, fun ⟨n, hn, h⟩ => ?_⟩
  · simp [P, Nat.nth_count (p := fun i => w i = b) h]
  · unfold P at h
    have := Nat.nth_mem_of_infinite hinf (n - 1)
    rwa [show Nat.nth (fun i => w i = b) (n - 1) = i by omega] at this

lemma P_le_iff (b : ℕ) (hinf : {i | w i = b}.Infinite) (n N : ℕ) (hn : 1 ≤ n) :
    P b n ≤ N ↔ n ≤ Nat.count (fun i => w i = b) N := by
  have := Nat.lt_nth_iff_count_lt (p := fun i => w i = b) hinf (a := n - 1) (b := N)
  unfold P
  omega

lemma P_lt_iff (b : ℕ) (hinf : {i | w i = b}.Infinite) (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    P b k < P b n ↔ k < n := by
  have := (Nat.nth_strictMono hinf).lt_iff_lt (a := k - 1) (b := n - 1)
  unfold P
  omega

lemma zeros_gap (n : ℕ) (hn : 2 ≤ n) : P 0 (n - 1) < P 0 n ∧ P 0 n ≤ P 0 (n - 1) + 2 := by
  refine ⟨(P_lt_iff 0 zinf _ _ (by omega) (by omega)).2 (by omega), ?_⟩
  have hc1 := (P_le_iff 0 zinf (n - 1) (P 0 (n - 1)) (by omega)).1 le_rfl
  have hc2 : Nat.count (fun i => w i = 0) (P 0 (n - 1)) < n := by
    by_contra h
    have := (P_le_iff 0 zinf n (P 0 (n - 1)) (by omega)).2 (by omega)
    have := (P_lt_iff 0 zinf (n - 1) n (by omega) (by omega)).2 (by omega)
    omega
  generalize P 0 (n - 1) = z at *
  have := w_no11 z
  have := w_le z
  have := w_le (z + 1)
  apply (P_le_iff 0 zinf n _ (by omega)).2
  rw [show z + 2 = z + 1 + 1 from rfl, Nat.count_succ, Nat.count_succ]
  split_ifs <;> omega

lemma solution_eq (A B : ℕ → ℕ) (h : IsSolution A B) :
    ∀ n, 1 ≤ n → A n = P 0 n ∧ B n = P 1 n := by
  obtain ⟨hA, hB0, hB⟩ := h
  have hA0 : A 0 = 0 := by
    rw [hA 0]
    exact Nat.sInf_eq_zero.mpr (Or.inl (by simp))
  have hle : ∀ k, 1 ≤ k → k ≤ P 0 k := fun k _ => by
    have := Nat.le_nth (p := fun i => w i = 0) (fun hf => absurd hf zinf) (n := k - 1)
    unfold P
    omega
  have hzo : ∀ k, 1 ≤ k → P 0 k < P 1 k := fun k hk => by
    have := ones_eq k hk
    have := hle k hk
    omega
  have hne : ∀ k k', 1 ≤ k → 1 ≤ k' → P 1 k ≠ P 0 k' := fun k k' hk hk' he => by
    have h1 := (letter_iff 1 oinf (P 1 k - 1)).2 ⟨k, hk, by have := hzo k hk; omega⟩
    have h0 := (letter_iff 0 zinf (P 1 k - 1)).2 ⟨k', hk', by have := hle k' hk'; omega⟩
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hmem : P 0 n ∈ {m : ℕ | ∀ i < n, A i ≠ m ∧ B i ≠ m} := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        simp [hA0, hB0, P]
      · obtain ⟨e1, e2⟩ := ih i hi hpos
        rw [e1, e2]
        have := (P_lt_iff 0 zinf i n hpos hn).2 hi
        exact ⟨by omega, hne i n hpos hn⟩
    have hAn : A n = P 0 n := by
      rw [hA n]
      refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun m hm => ?_)
      have hm : ∀ i < n, A i ≠ m ∧ B i ≠ m := hm
      by_contra hlt
      rw [not_le] at hlt
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        exact (hm 0 (by omega)).1 hA0
      · have := w_le (m - 1)
        rcases Nat.eq_zero_or_pos (w (m - 1)) with hw0 | hw1
        · obtain ⟨k, hk, hkm⟩ := (letter_iff 0 zinf (m - 1)).1 hw0
          have hkn := (P_lt_iff 0 zinf k n hk hn).1 (by omega)
          have := (hm k hkn).1
          rw [(ih k hkn hk).1] at this
          omega
        · obtain ⟨k, hk, hkm⟩ := (letter_iff 1 oinf (m - 1)).1 (by omega)
          have := hzo n hn
          have hkn := (P_lt_iff 1 oinf k n hk hn).1 (by omega)
          have := (hm k hkn).2
          rw [(ih k hkn hk).2] at this
          omega
    refine ⟨hAn, ?_⟩
    rw [hB n hn, hAn]
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      have : P 0 1 = 1 := by
        obtain ⟨k, hk, h⟩ := (letter_iff 0 zinf 0).1 (by rw [w_eq 1 0 (by decide)]; rfl)
        have := hle k hk
        obtain rfl : k = 1 := by omega
        exact h
      have e := ones_eq 1 le_rfl
      rw [this] at e ⊢
      simp only [Nat.sub_self, hB0, hA0] at e ⊢
      omega
    · obtain ⟨e1, e2⟩ := ih (n - 1) (by omega) (by omega)
      rw [e1, e2, ones_eq (n - 1) (by omega), ones_eq n hn]
      have := zeros_gap n h2
      have := hle (n - 1) (by omega)
      rcases (show P 0 n = P 0 (n - 1) + 1 ∨ P 0 n = P 0 (n - 1) + 2 by omega) with hd | hd <;>
        rw [hd] <;> simp <;> omega

theorem conjecture : ∀ A B : ℕ → ℕ, IsSolution A B → ∀ n : ℕ, 1 ≤ n → B n = pos1 n :=
  fun A B h n hn => (solution_eq A B h n hn).2

end OMA.S_oeis_a081693

theorem OMA.solution : type_of% @OMA.S_oeis_a081693.main :=
  OMA.S_oeis_a081693.conjecture
