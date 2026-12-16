import OMAStatements.S_oeis_a188474

/-!
# OEIS A188474: Row sums of the generalized Deutsch triangle equal A137398

Compact proof combining first-passage ballot numbers (adapted from Foundation-0/math0, Apache-2.0)
with a direct Segner-Catalan telescoping induction on the recurrence of A137398:
- Vandermonde + ballot formula identify `∑_{k=0}^n T(n, k) = g (2n + 2) 2`.
- Local Pascal recursions for `g` yield `b(n+2) + C(n+3) = 4 b(n+1) + 4 b(n)` where `b(n) = g(2n+2, 2)`.
- Segner's Catalan recurrence telescopes `∑_{k=1}^{n+1} C_k b(n+1-k) + C_{n+3} = 2 b(n+1) + 2 b(n)`,
  showing `b(n) = A137398(n + 2)` directly without enumerating lattice walks.
-/

namespace OMA.A188474
open Finset

private abbrev cat := OMA.S_oeis_a188474.catalan

private def FP : ℕ → ℕ → ℕ
  | 0, a => if a = 0 then 1 else 0
  | _ + 1, 0 => 0
  | L + 1, a + 1 => FP L (a + 2) + FP L a

private def g : ℕ → ℕ → ℕ
  | 0, a => FP 0 a
  | 1, a => FP 1 a
  | L + 2, a => FP (L + 2) a + 2 * g L (a + 2)

private lemma g_succ : ∀ L a, g (L + 1) (a + 1) = g L (a + 2) + g L a
  | 0, a => by simp [g, FP]
  | 1, a => by simp [g, FP]
  | L + 2, a => by rw [g, g_succ L (a + 2), g, g, FP]; ring

private lemma g_two_mul : ∀ (t a : ℕ),
    g (2 * t) a = ∑ i ∈ range (t + 1), 2 ^ i * FP (2 * t - 2 * i) (a + 2 * i)
  | 0, a => by simp [g]
  | t + 1, a => by
    rw [show 2 * (t + 1) = 2 * t + 2 by ring, g, g_two_mul t (a + 2),
      sum_range_succ' (fun i => 2 ^ i * FP (2 * t + 2 - 2 * i) (a + 2 * i)) (t + 1), mul_sum]
    simp only [pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero, Nat.add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show 2 * t + 2 - 2 * (i + 1) = 2 * t - 2 * i by omega,
      show a + 2 * (i + 1) = a + 2 + 2 * i by ring, pow_succ]
    ring

private lemma FP_eq_zero : ∀ (L a : ℕ), L < a → FP L a = 0
  | 0, a, h => by simp [FP]; omega
  | _ + 1, 0, h => by omega
  | L + 1, a + 1, h => by rw [FP, FP_eq_zero L (a + 2) (by omega), FP_eq_zero L a (by omega)]

private lemma FP_self : ∀ a, FP a a = 1
  | 0 => by simp [FP]
  | a + 1 => by rw [FP, FP_eq_zero a (a + 2) (by omega), FP_self a]

private lemma FP_mul : ∀ (d a : ℕ), FP (a + 2 * d) a * (a + 2 * d) = a * (a + 2 * d).choose d
  | 0, a => by simp [FP_self]
  | d + 1, 0 => by rw [show 0 + 2 * (d + 1) = (2 * d + 1) + 1 by ring, FP]; simp
  | d + 1, a + 1 => by
    have hX := FP_mul d (a + 2)
    have hY := FP_mul (d + 1) a
    have hv := Nat.choose_succ_right_eq (a + 2 * d + 2) d
    have hp := Nat.choose_succ_succ' (a + 2 * d + 2) d
    rw [show a + 1 + 2 * (d + 1) = (a + 2 * d + 2) + 1 by ring, FP,
      show a + 2 * d + 2 = a + 2 + 2 * d by ring]
    rw [show a + 2 * d + 2 = a + 2 + 2 * d by ring] at hv hp
    rw [show a + 2 * (d + 1) = a + 2 + 2 * d by ring] at hY
    rw [show a + 2 + 2 * d - d = a + d + 2 by omega] at hv
    rw [hp]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a + 2 + 2 * d by omega)
    zify at hX hY hv ⊢
    linear_combination ((a : ℤ) + 2 + 2 * d + 1) * hX + ((a : ℤ) + 2 + 2 * d + 1) * hY - 2 * hv

private lemma cat_eq_catalan (k : ℕ) : cat k = _root_.catalan k := by
  rw [cat, OMA.S_oeis_a188474.catalan, _root_.catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]

private lemma FP_two_eq_cat (k : ℕ) : FP (2 * k + 2) 2 = cat (k + 1) := by
  have h1 := FP_mul k 2
  rw [show 2 + 2 * k = 2 * k + 2 by ring] at h1
  have h2 := Nat.choose_succ_right_eq (2 * (k + 1)) k
  rw [show 2 * (k + 1) - k = k + 2 by omega, show 2 * (k + 1) = 2 * k + 2 by ring] at h2
  have hdiv : (k + 2) ∣ (2 * k + 2).choose (k + 1) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, ← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.succ_dvd_centralBinom (k + 1)
  have hcat : cat (k + 1) * (k + 2) = (2 * k + 2).choose (k + 1) := by
    rw [cat, OMA.S_oeis_a188474.catalan, show 2 * (k + 1) = 2 * k + 2 by ring, Nat.div_mul_cancel hdiv]
  have hmul : FP (2 * k + 2) 2 * (k + 1) = (2 * k + 2).choose k := by
    have : 2 * (FP (2 * k + 2) 2 * (k + 1)) = 2 * (2 * k + 2).choose k := by linarith
    omega
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (k + 1) * (k + 2) by positivity)
  calc FP (2 * k + 2) 2 * ((k + 1) * (k + 2))
      = (FP (2 * k + 2) 2 * (k + 1)) * (k + 2) := by ring
    _ = (2 * k + 2).choose k * (k + 2) := by rw [hmul]
    _ = (2 * k + 2).choose (k + 1) * (k + 1) := h2.symm
    _ = cat (k + 1) * ((k + 1) * (k + 2)) := by rw [← hcat]; ring

private def b (n : ℕ) : ℕ := g (2 * n + 2) 2

private lemma b_rec (n : ℕ) : b (n + 2) + cat (n + 3) = 4 * b (n + 1) + 4 * b n := by
  have h1 : g (2 * n + 6) 2 = FP (2 * n + 6) 2 + 2 * g (2 * n + 4) 4 := rfl
  have h2 : g (2 * n + 6) 2 = g (2 * n + 4) 4 + 2 * g (2 * n + 4) 2 + g (2 * n + 4) 0 := by
    rw [show 2 * n + 6 = (2 * n + 5) + 1 by ring, g_succ (2 * n + 5) 1,
      show 2 * n + 5 = (2 * n + 4) + 1 by ring, g_succ (2 * n + 4) 2, g_succ (2 * n + 4) 0]
    ring
  have h3 : g (2 * n + 4) 0 = 2 * g (2 * n + 2) 2 := by
    rw [show 2 * n + 4 = (2 * n + 2) + 2 by ring, g, FP]; ring
  have hfp : FP (2 * n + 6) 2 = cat (n + 3) := by
    simpa [show 2 * (n + 2) + 2 = 2 * n + 6 by ring] using FP_two_eq_cat (n + 2)
  change g (2 * n + 6) 2 + cat (n + 3) = 4 * g (2 * n + 4) 2 + 4 * g (2 * n + 2) 2
  omega

private lemma segner_peel (n : ℕ) :
    cat (n + 5) =
      (∑ k ∈ Icc 1 (n + 1), cat k * cat (n + 4 - k)) +
        2 * cat (n + 4) + cat (n + 3) + 2 * cat (n + 2) := by
  have h := _root_.catalan_succ' (n + 4)
  simp only [← cat_eq_catalan] at h
  rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cat i * cat j),
    sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ']
  have hc0 : cat 0 = 1 := by decide
  have hc1 : cat 1 = 1 := by decide
  have hc2 : cat 2 = 2 := by decide
  have hI : ∑ x ∈ range (n + 1), cat (x + 1) * cat (n + 4 - (x + 1)) =
      ∑ k ∈ Icc 1 (n + 1), cat k * cat (n + 4 - k) := by
    refine sum_bij (fun x _ => x + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx; rw [mem_range] at hx; rw [mem_Icc]; omega
    · intro _ _ _ _ heq; omega
    · intro k hk; rw [mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
  rw [hI, Nat.sub_zero, Nat.sub_self, show n + 4 - (n + 3) = 1 by omega,
    show n + 4 - (n + 2) = 2 by omega, hc0, hc1, hc2]
  ring

private lemma b_conv (n : ℕ) :
    (∑ k ∈ Icc 1 (n + 1), cat k * b (n + 1 - k)) + cat (n + 3) =
      2 * b (n + 1) + 2 * b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hsplit : ∑ k ∈ Icc 1 (n + 3), cat k * b (n + 3 - k) =
          (∑ k ∈ Icc 1 (n + 1), cat k * b (n + 3 - k)) +
            cat (n + 2) * b 1 + cat (n + 3) * b 0 := by
        rw [show Icc 1 (n + 3) = insert (n + 3) (insert (n + 2) (Icc 1 (n + 1))) by
              ext x; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp), sum_insert (by simp)]
        simp only [Nat.sub_self, show n + 3 - (n + 2) = 1 by omega]
        ring
      have hsplit1 : ∑ k ∈ Icc 1 (n + 2), cat k * b (n + 2 - k) =
          (∑ k ∈ Icc 1 (n + 1), cat k * b (n + 2 - k)) + cat (n + 2) * b 0 := by
        rw [show Icc 1 (n + 2) = insert (n + 2) (Icc 1 (n + 1)) by
              ext x; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp), Nat.sub_self]
        ring
      have hsum_rec :
          (∑ k ∈ Icc 1 (n + 1), cat k * b (n + 3 - k)) +
          (∑ k ∈ Icc 1 (n + 1), cat k * cat (n + 4 - k)) =
            4 * (∑ k ∈ Icc 1 (n + 1), cat k * b (n + 2 - k)) +
            4 * (∑ k ∈ Icc 1 (n + 1), cat k * b (n + 1 - k)) := by
        rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k hk => ?_
        rw [mem_Icc] at hk
        have hr := b_rec (n + 1 - k)
        rw [show n + 1 - k + 2 = n + 3 - k by omega,
            show n + 1 - k + 3 = n + 4 - k by omega,
            show n + 1 - k + 1 = n + 2 - k by omega] at hr
        calc cat k * b (n + 3 - k) + cat k * cat (n + 4 - k)
            = cat k * (b (n + 3 - k) + cat (n + 4 - k)) := by ring
          _ = cat k * (4 * b (n + 2 - k) + 4 * b (n + 1 - k)) := by rw [hr]
          _ = 4 * (cat k * b (n + 2 - k)) + 4 * (cat k * b (n + 1 - k)) := by ring
      have hb0 : b 0 = 1 := by decide
      have hb1 : b 1 = 2 := by decide
      rw [hb0, hb1, mul_one] at hsplit
      rw [hb0, mul_one] at hsplit1
      have hseg := segner_peel n
      have hbr1 := b_rec (n + 1)
      have hbr0 := b_rec n
      change (∑ k ∈ Icc 1 (n + 3), cat k * b (n + 3 - k)) + cat (n + 5) =
        2 * b (n + 3) + 2 * b (n + 2)
      change (∑ k ∈ Icc 1 (n + 2), cat k * b (n + 2 - k)) + cat (n + 4) =
        2 * b (n + 2) + 2 * b (n + 1) at ih1
      change b (n + 3) + cat (n + 4) = 4 * b (n + 2) + 4 * b (n + 1) at hbr1
      omega

private lemma b_eq_A137398 (n : ℕ) : b n = OMA.S_oeis_a188474.A137398 (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [b, g, FP, OMA.S_oeis_a188474.A137398]
    · simp [b, g, FP, OMA.S_oeis_a188474.A137398]
    · rw [show n + 2 + 2 = n + 4 by ring, OMA.S_oeis_a188474.A137398]
      have h1 : OMA.S_oeis_a188474.A137398 (n + 3) = b (n + 1) := (ih (n + 1) (by omega)).symm
      have h2 : OMA.S_oeis_a188474.A137398 (n + 2) = b n := (ih n (by omega)).symm
      have h3 : ∑ k ∈ Icc 1 (n + 1), cat k * OMA.S_oeis_a188474.A137398 (n + 3 - k) =
          ∑ k ∈ Icc 1 (n + 1), cat k * b (n + 1 - k) := by
        refine sum_congr rfl fun k hk => ?_
        rw [mem_Icc] at hk
        rw [show n + 3 - k = (n + 1 - k) + 2 by omega, ih (n + 1 - k) (by omega)]
      rw [h1, h2, h3]
      have hr := b_rec n
      have hc := b_conv n
      change b (n + 2) = _
      omega

private lemma vandermonde_aux (n N : ℕ) (hN : N < n + 2) :
    ∑ k ∈ range (n + 1), N.choose (n - k + 1) * N.choose (k + 1) = (2 * N).choose (n + 2) := by
  rw [two_mul, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => N.choose u * N.choose v),
    sum_range_succ (fun u => N.choose u * N.choose (n + 2 - u)) (n + 2),
    sum_range_succ' (fun u => N.choose u * N.choose (n + 2 - u)) (n + 1)]
  simp only [Nat.choose_eq_zero_of_lt hN, zero_mul, mul_zero, add_zero, Nat.sub_zero]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [mul_comm, show n + 1 + 1 - (k + 1) = n - k + 1 by omega]

private lemma rowSum_eq (n : ℕ) : ∑ k ∈ range (n + 1), OMA.S_oeis_a188474.T n k =
    ∑ j ∈ Icc 1 (n + 1), ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) * (2 : ℚ) ^ (j - 1) *
      ((2 * (n + 2 - j)).choose (n + 2) : ℚ) := by
  have h1 : ∀ k ∈ range (n + 1), OMA.S_oeis_a188474.T n k = ∑ j ∈ Icc 1 (n + 1),
      ((j : ℚ) / ((n + 2 - j : ℕ) : ℚ)) * ((n + 2 - j).choose (n - k + 1) : ℚ) *
        ((n + 2 - j).choose (k + 1) : ℚ) * (2 : ℚ) ^ (j - 1) := by
    intro k hk
    rw [mem_range] at hk
    unfold OMA.S_oeis_a188474.T
    apply sum_subset
    · intro j hj; simp only [mem_Icc] at hj ⊢; omega
    · intro j hj hj'
      simp only [mem_Icc] at hj hj'
      rw [Nat.choose_eq_zero_of_lt (show n + 2 - j < k + 1 by omega)]
      simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Icc] at hj
  rw [← vandermonde_aux n (n + 2 - j) (by omega), Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  push_cast; ring

private lemma term_eq (n i : ℕ) (hi : i < n + 1) :
    ((2 ^ i * FP (2 * (n + 1) - 2 * i) (2 + 2 * i) : ℕ) : ℚ) =
      (((i + 1 : ℕ) : ℚ) / ((n + 2 - (i + 1) : ℕ) : ℚ)) * (2 : ℚ) ^ i *
        ((2 * (n + 2 - (i + 1))).choose (n + 2) : ℚ) := by
  rcases Nat.lt_or_ge (n + 1 - i) (i + 1) with hlt | hge
  · rw [FP_eq_zero _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  · obtain ⟨d, hd⟩ : ∃ d, n + 1 - i = i + 1 + d := ⟨n + 1 - i - (i + 1), by omega⟩
    have hF := FP_mul d (2 + 2 * i)
    rw [show 2 + 2 * i + 2 * d = 2 * (n + 1) - 2 * i by omega] at hF
    have hc : (2 * (n + 2 - (i + 1))).choose (n + 2) = (2 * (n + 1) - 2 * i).choose d := by
      rw [show 2 * (n + 2 - (i + 1)) = 2 * (n + 1) - 2 * i by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    rw [hc, show n + 2 - (i + 1) = n + 1 - i by omega]
    have hF' : (FP (2 * (n + 1) - 2 * i) (2 + 2 * i) : ℚ) * (2 * ((n + 1 - i : ℕ) : ℚ)) =
        (2 + 2 * (i : ℚ)) * ((2 * (n + 1) - 2 * i).choose d : ℚ) := by
      have := congrArg (fun x : ℕ => (x : ℚ)) hF
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at this
      rw [← this, show 2 * (n + 1) - 2 * i = 2 * (n + 1 - i) by omega]
      push_cast; ring
    have hpos : ((n + 1 - i : ℕ) : ℚ) ≠ 0 := by
      have : 0 < n + 1 - i := by omega
      positivity
    field_simp
    push_cast
    linear_combination ((2 : ℚ) ^ i / 2) * hF'

private theorem main_proof :
    ∀ n : ℕ, ∑ k ∈ range (n + 1), OMA.S_oeis_a188474.T n k = (OMA.S_oeis_a188474.A137398 (n + 2) : ℚ) := by
  intro n
  have hb : OMA.S_oeis_a188474.A137398 (n + 2) =
      ∑ i ∈ range (n + 1), 2 ^ i * FP (2 * (n + 1) - 2 * i) (2 + 2 * i) := by
    rw [← b_eq_A137398 n, b, show 2 * n + 2 = 2 * (n + 1) by ring, g_two_mul,
      sum_range_succ, FP_eq_zero _ _ (by omega), mul_zero, add_zero]
  rw [hb, rowSum_eq, Nat.cast_sum]
  symm
  refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro j hj; rw [mem_Icc] at hj; exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [mem_range] at hi
    simpa [Nat.add_sub_cancel] using term_eq n i hi

end OMA.A188474

theorem OMA.solution : type_of% @OMA.S_oeis_a188474.main := OMA.A188474.main_proof
