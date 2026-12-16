import OMAStatements.S_oeis_a121878

-- Credit: ＠zanperko (Žan Perko), shorter proof

open Finset

def F (x R d : ℕ) := (Ioc 0 R).filter (d ∣ x + ·)

def G (x K : ℕ) := (Ioc 0 (K ^ 2)).filter fun t => ¬Squarefree (x + t)

lemma M (x R d : ℕ) : (#(F x R d) : ℚ) ≤ R / d + 1 :=
  (Nat.mono_cast (card_le_card_of_injOn (t := Iic (R / d)) (· / d)
    (fun t e => mem_Iic.2 (Nat.div_le_div_right (mem_Ioc.1 (mem_filter.1 e).1).2))
    fun a p b q e => Nat.div_add_mod a d ▸ Nat.div_add_mod b d ▸ congrArg₂ (d * · + ·) e (Nat.ModEq.add_left_cancel' x ((Nat.mod_eq_zero_of_dvd (mem_filter.1 p).2).trans (Nat.mod_eq_zero_of_dvd (mem_filter.1 q).2).symm)))).trans (by simp [Nat.cast_div_le])

lemma B (x K : ℕ) (g : x ≤ K ^ 2) : (#(G x K) : ℚ) ≤ 35 / 72 * K ^ 2 + K + 2 := by
  have s (n : ℕ) : ∑ i ∈ range (n + 1), (#(F x (K ^ 2) ((2 * i + 3) ^ 2)) : ℚ) ≤ 17 / 72 * (K : ℚ) ^ 2 - K ^ 2 / (4 * (n + 2)) + n + 1 := by
    induction' n with n l
    · have := M x (K ^ 2) 9
      norm_num at *
      linarith
    have := M x (K ^ 2) ((2 * (n + 1) + 3) ^ 2)
    push_cast [sum_range_succ] at *
    linarith [(by field_simp; nlinarith : (K : ℚ) ^ 2 / (2 * (n + 1) + 3) ^ 2 ≤ K ^ 2 / (4 * (n + 2)) - K ^ 2 / (4 * (n + 1 + 2)))]
  have c : G x K ⊆ F x (K ^ 2) (2 ^ 2) ∪ (range (K + 1)).biUnion fun i => F x (K ^ 2) ((2 * i + 3) ^ 2) := by
    intro t h
    simp [F, G, Nat.squarefree_iff_prime_squarefree, ← sq] at h ⊢
    obtain ⟨u, p, q, w⟩ := h
    obtain rfl | o := q.eq_two_or_odd
    · exact .inl ⟨u, w⟩
    have := q.two_le
    obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 3 := ⟨(p - 3) / 2, by omega⟩
    have := Nat.le_of_dvd (by omega) w
    exact .inr ⟨j, by nlinarith [u.2], u, w⟩
  have := M x (K ^ 2) (2 ^ 2)
  have := Nat.mono_cast (α := ℚ) ((card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  push_cast at *
  linarith [s K, (by positivity : (0 : ℚ) ≤ K ^ 2 / (4 * (K + 2)))]

theorem OMA.solution : type_of% @OMA.S_oeis_a121878.main := by
  intro a ⟨o, h⟩ m p
  by_contra! g
  have e : (a <| · + 1).Injective := .of_lt_imp_ne fun i j l => (h (j + 1) (by omega)).1.2.1 (i + 1) (by omega) (by omega)
  generalize k : 200 * (m + 1) = K
  obtain ⟨n, u, v⟩ := Nat.findX (p := fun i => K ^ 2 < a (i + 1)) (by simpa using (Set.infinite_range_of_injective e).exists_gt (K ^ 2))
  obtain _ | n := n
  · rw [o] at u; nlinarith
  have c : Ioc 0 (K ^ 2) ⊆ G (a (n + 1)) K ∪ G m K ∪ image (a <| · + 1) {i ∈ range (n + 1) | Squarefree (a (i + 1) + m)} := by
    intro t w
    simp [G] at w ⊢
    by_contra! r
    have := (h (n + 1 + 1) (by omega)).2 ⟨w.1, fun i _ _ q => by
      obtain _ | j := i
      · omega
      exact r.2.2 j ⟨by omega, by rw [q, add_comm]; exact r.2.1 w⟩ q, r.1 w⟩
    omega
  have := Nat.mono_cast (α := ℚ) ((card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_image_le.trans (card_le_card_of_injOn (t := Iic m) (a <| · + 2) (fun i w => mem_Iic.2 ((h (i + 2) (by omega)).2 ⟨p, fun j w _ => g j w, (mem_filter.1 w).2⟩)) fun i _ j _ q => Nat.succ.inj (e q))))))
  have := B _ K (not_lt.1 (v n (by omega)))
  have := B m K (by nlinarith)
  subst k
  push_cast [Nat.card_Ioc, Nat.card_Iic, Nat.sub_zero] at *
  nlinarith [Nat.cast_nonneg (α := ℚ) m]
