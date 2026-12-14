import OMAStatements.S_oeis_a391907

-- Problem: oeis-a391907
-- Credit: @FahadSirafy

/-!
# Lévy's constant for the prime-ratio continued fraction

We bound the sixth centered moment of Euclidean word length over all
coprime pairs. This is the estimate suggested by I. D. Morris, arXiv:1502.07616,
(1) and (13), at constant digit cost one. We prove the estimate in this file.
The digit transition has a Lipschitz corrector, whose mean follows from
the invariant integral. A cubic polynomial in the squared corrected cost
then controls a finite recursion on denominator weights. Finally Hölder
restricts the estimate to prime pairs, and adjacent rows squeeze every index.
-/

open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391

noncomputable def L (m : ℕ) : ℕ := (coeffs m).length
noncomputable def H (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (j:ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ)
noncomputable def C : ℝ := Real.pi ^ 2 / (12 * Real.log 2)
noncomputable def S (m : ℕ) : ℝ := (m:ℝ)^2 * Real.log m

end Levy391

open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391

/- Each row consists of successive Euclidean expansions with a common denominator. -/
private noncomputable def rowPart (j i : ℕ) : List ℕ :=
  (List.range i).flatMap fun k => cfTail (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime j)

private lemma rowPart_succ (j i : ℕ) :
    rowPart j (i + 1) = rowPart j i ++ cfTail (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime j) := by
  unfold rowPart
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma coeffs_step (m : ℕ) :
    coeffs (m + 1) = coeffs m ++ rowPart m m := by
  unfold coeffs rowPart
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma coeffs_prefix {m n : ℕ} (h : m ≤ n) : List.IsPrefix (coeffs m) (coeffs n) := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
      rw [coeffs_step]
      exact ih.trans (List.prefix_append _ _)

private lemma length_row_pos (j : ℕ) : 0 < (rowPart (j + 1) (j + 1)).length := by
  rw [rowPart_succ, List.length_append, cfTail, dif_neg (Nat.prime_nth_prime j).ne_zero,
    List.length_cons]
  omega

theorem coeffs_length_aux (n : ℕ) : n < (coeffs (n + 2)).length := by
  induction n with
  | zero =>
      rw [show 0 + 2 = 1 + 1 by rfl, coeffs_step, List.length_append]
      have : 0 < (rowPart 1 1).length := length_row_pos 0
      omega
  | succ n ih =>
      rw [show n.succ + 2 = n + 2 + 1 by omega, coeffs_step, List.length_append]
      have : 0 < (rowPart (n + 2) (n + 2)).length := length_row_pos (n + 1)
      omega

private lemma tail_pos {a b t : ℕ} (hab : a < b) (ht : t ∈ cfTail a b) : 0 < t := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
      by_cases ha : a = 0
      · rw [cfTail, dif_pos ha] at ht
        simp at ht
      rw [cfTail, dif_neg ha, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Nat.div_pos hab.le (Nat.pos_of_ne_zero ha)
      · exact ih _ (Nat.mod_lt b (Nat.pos_of_ne_zero ha)) (Nat.mod_lt b (Nat.pos_of_ne_zero ha)) ht

private lemma c_pos (n : ℕ) : 0 < c n := by
  unfold c
  have hn := coeffs_length_aux n
  rw [List.getD_eq_getElem _ _ hn]
  have ht := List.getElem_mem hn
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
  obtain ⟨i, hi, hit⟩ := List.mem_flatMap.mp hj
  have hij : Nat.nth Nat.Prime i < Nat.nth Nat.Prime j :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (List.mem_range.mp hi)
  exact tail_pos hij hit

private noncomputable def prevQ : ℕ → ℕ
  | 0 => 0
  | n + 1 => q n

private lemma q_step (n : ℕ) : q (n + 1) = c n * q n + prevQ n := by
  cases n with
  | zero => simp [q, prevQ]
  | succ n => rfl

theorem qmono : Monotone q := by
  apply monotone_nat_of_le_succ
  intro n
  rw [q_step]
  calc
    q n = 1 * q n := (one_mul _).symm
    _ ≤ c n * q n := Nat.mul_le_mul_right _ (c_pos n)
    _ ≤ _ := Nat.le_add_right _ _

theorem qpos (i : ℕ) : 0 < q i := by
  have h := qmono (Nat.zero_le i)
  rw [q] at h
  exact h

private lemma prev_le (n : ℕ) : prevQ n ≤ q n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact qmono (Nat.le_succ n)

/- An occurrence of a finite word in the infinite stream of partial quotients. -/
private def OccursAt (n : ℕ) (w : List ℕ) : Prop :=
  ∀ i : ℕ, i < w.length → c (n + i) = w.getD i 0

private lemma occurs_append {n : ℕ} {u v : List ℕ} (h : OccursAt n (u ++ v)) :
    OccursAt n u ∧ OccursAt (n + u.length) v := by
  constructor
  · intro i hi
    rw [h i (by rw [List.length_append]; omega), List.getD_append _ _ _ _ hi]
  · intro i hi
    rw [Nat.add_assoc, h (u.length + i) (by rw [List.length_append]; omega),
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

private lemma occurs_coeffs (m : ℕ) : OccursAt 0 (coeffs m) := by
  intro i hi
  rw [Nat.zero_add, c]
  rcases le_total m (i + 2) with h | h
  · obtain ⟨w, hw⟩ := coeffs_prefix h
    rw [← hw, List.getD_append _ _ _ _ hi]
  · obtain ⟨w, hw⟩ := coeffs_prefix h
    rw [← hw, List.getD_append _ _ _ _ (coeffs_length_aux i)]

/- Appending the block for a/b sends the denominator Q to b Q + a Qprev. -/
private lemma block_q {a b n : ℕ} (hc : Nat.Coprime a b)
    (hw : OccursAt n (cfTail a b)) :
    q (n + (cfTail a b).length) = b * q n + a * prevQ n := by
  induction a using Nat.strong_induction_on generalizing b n with
  | h a ih =>
      by_cases ha : a = 0
      · subst a
        have hb : b = 1 := by simpa [Nat.Coprime] using hc
        rw [cfTail, dif_pos rfl]
        simp [hb]
      rw [cfTail, dif_neg ha] at hw ⊢
      have h₀ : c n = b / a := by simpa using hw 0 (by simp)
      have ht : OccursAt (n + 1) (cfTail (b % a) a) := by
        intro i hi
        rw [show n + 1 + i = n + (i + 1) by omega,
          hw _ (by rw [List.length_cons]; omega), List.getD_cons_succ]
      have hcop : Nat.Coprime (b % a) a := by
        unfold Nat.Coprime
        rw [← Nat.gcd_rec]
        exact hc
      have hmod := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      rw [List.length_cons, show n + ((cfTail (b % a) a).length + 1) =
          n + 1 + (cfTail (b % a) a).length by omega,
        ih _ hmod hcop ht, q_step n, h₀, prevQ]
      calc
        _ = (a * (b / a) + b % a) * q n + a * prevQ n := by ring
        _ = _ := by rw [Nat.div_add_mod]

private lemma block_log {a b n : ℕ} (hab : a < b) (hc : Nat.Coprime a b)
    (hw : OccursAt n (cfTail a b)) :
    Real.log (q n : ℝ) + Real.log (b : ℝ) ≤ Real.log (q (n + (cfTail a b).length) : ℝ) ∧
    Real.log (q (n + (cfTail a b).length) : ℝ) ≤
      Real.log (q n : ℝ) + Real.log (b : ℝ) + Real.log 2 := by
  have hb : 0 < (b : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hab
  have hn : 0 < (q n : ℝ) := by exact_mod_cast qpos n
  have hp : 0 < (q (n + (cfTail a b).length) : ℝ) := by exact_mod_cast qpos _
  rw [← Real.log_mul hn.ne' hb.ne', ← Real.log_mul (mul_pos hn hb).ne' (by norm_num : (2:ℝ) ≠ 0)]
  constructor
  · apply Real.log_le_log (mul_pos hn hb)
    exact_mod_cast (show q n * b ≤ q (n + (cfTail a b).length) by
      rw [block_q hc hw, Nat.mul_comm (q n)]
      exact Nat.le_add_right _ _)
  · apply Real.log_le_log hp
    exact_mod_cast (show q (n + (cfTail a b).length) ≤ q n * b * 2 by
      rw [block_q hc hw, Nat.mul_comm (q n), Nat.mul_two]
      exact Nat.add_le_add_left (Nat.mul_le_mul hab.le (prev_le n)) _)

private lemma row_log {j i n : ℕ} (hij : i ≤ j) (hw : OccursAt n (rowPart j i)) :
    Real.log (q n : ℝ) + (i : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ) ≤
      Real.log (q (n + (rowPart j i).length) : ℝ) ∧
    Real.log (q (n + (rowPart j i).length) : ℝ) ≤
      Real.log (q n : ℝ) + (i : ℝ) * Real.log (Nat.nth Nat.Prime j : ℝ) +
        (i : ℝ) * Real.log 2 := by
  induction i with
  | zero => simp [rowPart]
  | succ i ih =>
      rw [rowPart_succ] at hw ⊢
      obtain ⟨h₁, h₂⟩ := occurs_append hw
      have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime j :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i < j from hij)
      have hc := (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).mpr hlt.ne
      obtain ⟨hlo, hhi⟩ := block_log hlt hc h₂
      obtain ⟨ilo, ihi⟩ := ih (Nat.le_of_succ_le hij) h₁
      rw [List.length_append, ← Nat.add_assoc, Nat.cast_succ]
      constructor
      · linarith only [hlo, ilo]
      · linarith only [hhi, ihi]

theorem finiteBound (m : ℕ) :
    H m ≤ Real.log (q (L m) : ℝ) ∧
    Real.log (q (L m) : ℝ) ≤ H m + (m : ℝ) ^ 2 * Real.log 2 := by
  induction m with
  | zero => simp [L, coeffs, H, q]
  | succ m ih =>
      have h := occurs_coeffs (m + 1)
      rw [coeffs_step] at h
      have hrow : OccursAt (L m) (rowPart m m) := by
        simpa only [Nat.zero_add, L] using (occurs_append h).2
      obtain ⟨hlo, hhi⟩ := row_log le_rfl hrow
      have hL : L (m + 1) = L m + (rowPart m m).length := by
        simp only [L, coeffs_step, List.length_append]
      have hH : H (m + 1) = H m + (m : ℝ) * Real.log (Nat.nth Nat.Prime m : ℝ) := by
        exact Finset.sum_range_succ _ _
      rw [hL, hH, Nat.cast_succ]
      constructor
      · linarith only [ih.1, hlo]
      · have hrem := mul_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity)
          (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
        linarith only [ih.2, hhi, hrem]

end Levy391

open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391

noncomputable def P (m : ℕ) : ℝ := Nat.nth Nat.Prime m

theorem Ple (m : ℕ) : (m:ℝ) + 2 ≤ P m := by
  unfold P
  exact_mod_cast Nat.add_two_le_nth_prime m

theorem Pbound (m : ℕ) (hm : 1 ≤ m) : P m ≤ 8 * m * Real.log (P m) := by
  let p := Nat.nth Nat.Prime m
  have hp : 2 ≤ p := (Nat.prime_nth_prime m).two_le
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hs := (Chebyshev.psi_ge (p - 1)).trans
    (Chebyshev.psi_le_primeCounting_mul_log (p - 1))
  rw [Nat.primeCounting_sub_one, show p.primeCounting' = m from Nat.primeCounting'_nth_eq m,
    Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at hs
  have h := hs.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith : (0:ℝ) < p - (1:ℝ)) (by linarith : (p:ℝ) - 1 ≤ p))
    (Nat.cast_nonneg m))
  change (p:ℝ) ≤ 8 * m * Real.log p
  have h1 : Real.log (p:ℝ) ≤ (m:ℝ) * Real.log p :=
    le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm'
  have h2 : ((p:ℝ)-1) * (1/2) ≤ ((p:ℝ)-1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by linarith)
  linarith

theorem castTop391 : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

theorem logTop391 : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
  Real.tendsto_log_atTop.comp castTop391

theorem logPTop : Tendsto (fun m : ℕ => Real.log (P m)) atTop atTop := by
  apply Real.tendsto_log_atTop.comp (f := P)
  exact tendsto_atTop_mono (fun m => by linarith [Ple m]) castTop391

theorem logP_ratio :
    Tendsto (fun m : ℕ => Real.log (P m) / Real.log m) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => Real.log (Real.log (P m)) / Real.log (P m))
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logPTop
  have hu : Tendsto (fun m : ℕ => Real.log 8 / Real.log (P m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logPTop
  have hv : Tendsto (fun m : ℕ => Real.log m / Real.log (P m)) atTop (𝓝 1) := by
    have hlo := ((tendsto_const_nhds (x := (1:ℝ))).sub hu).sub ht
    simp only [sub_zero] at hlo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
      have hp : 1 < P m := by linarith [Ple m, Nat.cast_nonneg (α := ℝ) m]
      have hl := Real.log_pos hp
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hb := Real.log_le_log (by linarith : 0 < P m) (Pbound m hm)
      rw [Real.log_mul (by positivity) hl.ne', Real.log_mul (by norm_num) hm'.ne'] at hb
      rw [show (1:ℝ) - Real.log 8 / Real.log (P m) = (Real.log (P m) - Real.log 8) / Real.log (P m) by rw [sub_div, div_self hl.ne'], ← sub_div]
      exact (div_le_div_iff_of_pos_right hl).mpr (by linarith)
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
      have hp : 1 < P m := by linarith [Ple m, Nat.cast_nonneg (α := ℝ) m]
      exact (div_le_one (Real.log_pos hp)).mpr
        (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by linarith [Ple m]))
  simpa only [inv_div, inv_one] using hv.inv₀ one_ne_zero

end Levy391

open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391

theorem weight391 (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, (j:ℝ) = (m:ℝ) * (m - (1:ℝ)) / 2 := by
  have h := congrArg (fun x : ℕ => (x:ℝ)) (Finset.sum_range_id_mul_two m)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hm, Nat.cast_one, Nat.cast_ofNat] at h
  linarith

theorem hlow391 (m : ℕ) (hm : 1 ≤ m) :
    ((m:ℝ) * (m - (1:ℝ)) / 2) * Real.log m - (m:ℝ)^2 ≤ H m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [← weight391 m hm, Finset.sum_mul, sub_le_iff_le_add, H]
  have hs : (m:ℝ)^2 = ∑ _j ∈ Finset.range m, (m:ℝ) := by simp [pow_two]
  rw [hs, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  change (j:ℝ) * Real.log m ≤ j * Real.log (P j) + m
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hp : 0 < P j := by linarith [Ple j]
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hm' hp)
  rw [Real.log_div hm'.ne' hp.ne'] at hdiv
  have hz := mul_le_mul_of_nonneg_left hdiv hj
  have hz' : (j:ℝ) * ((m:ℝ) / P j) ≤ P j * ((m:ℝ) / P j) :=
    mul_le_mul_of_nonneg_right (by linarith [Ple j]) (by positivity)
  rw [mul_div_cancel₀ _ hp.ne'] at hz'
  linarith

theorem hhigh391 (m : ℕ) (hm : 1 ≤ m) :
    H m ≤ (m:ℝ) * (m - (1:ℝ)) / 2 * Real.log (P m) := by
  rw [← weight391 m hm, Finset.sum_mul, H]
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hlt := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime (Finset.mem_range.mp hj)
  apply Real.log_le_log (by exact_mod_cast (Nat.prime_nth_prime j).pos)
  unfold P
  exact_mod_cast hlt.le

theorem height_limit :
    Tendsto (fun m => H m / S m) atTop (𝓝 (1 / 2)) := by
  have ht : Tendsto (fun m : ℕ => (1 - (m:ℝ)⁻¹)/2) atTop (𝓝 (1/2)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      castTop391.inv_tendsto_atTop).div_const 2
  have hl := ht.sub logTop391.inv_tendsto_atTop
  have hu := ht.mul logP_ratio
  simp only [sub_zero, mul_one] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
    have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hm0 : 0 < (m:ℝ) := by linarith
    have hlog := Real.log_pos hm'
    rw [S, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (hlow391 m (by omega))
    rw [Pi.inv_apply]
    field_simp
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
    have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hm0 : 0 < (m:ℝ) := by linarith
    have hlog := Real.log_pos hm'
    rw [S, div_le_iff₀ (by positivity)]
    refine le_trans (hhigh391 m (by omega)) (le_of_eq ?_)
    field_simp

end Levy391

open OMA.S_oeis_a391907 Real Filter Topology

namespace Levy391

/-- The sample Ω(T) in Morris, arXiv:1502.07616, with numerator first. -/
def primitivePairs (T : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (T + 1)) ×ˢ (Finset.range (T + 1))).filter
    (fun z => 0 < z.1 ∧ z.1 < z.2 ∧ z.1.Coprime z.2)

/-- The upper bound from Morris, equation (13), at moment six and cost one.
The centering constant in equation (1) is the reciprocal of C. -/
def Morris : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℕ in atTop,
    (∑ z ∈ primitivePairs T,
      ((↑(cfTail z.1 z.2).length : ℝ) - (1 / C) * Real.log z.2) ^ 6)
      ≤ K * (T : ℝ) ^ 2 * Real.log T ^ 3

private def triangle (m : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range m).sigma (fun j => Finset.range j)

private noncomputable def primePair (z : Σ _ : ℕ, ℕ) : ℕ × ℕ :=
  (Nat.nth Nat.Prime z.2, Nat.nth Nat.Prime z.1)

private noncomputable def discrepancy (z : ℕ × ℕ) : ℝ :=
  (↑(cfTail z.1 z.2).length : ℝ) - (1 / C) * Real.log z.2

private lemma triangle_card (m : ℕ) : (triangle m).card ≤ m ^ 2 := by
  rw [triangle, Finset.card_sigma]
  simpa [sq] using
    (Finset.sum_le_card_nsmul (Finset.range m) (fun j => j) m
      (fun _ hj => (Finset.mem_range.mp hj).le))

private lemma primePair_injective : Function.Injective primePair := by
  have hi : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  rintro ⟨j, i⟩ ⟨l, k⟩ e
  have hj : j = l := hi (congrArg Prod.snd e)
  have hi' : i = k := hi (congrArg Prod.fst e)
  subst l k
  rfl

private lemma primePair_subset (m : ℕ) :
    (triangle m).image primePair ⊆ primitivePairs (Nat.nth Nat.Prime m) := by
  have hp : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  intro z hz
  obtain ⟨⟨j, i⟩, hij, rfl⟩ := Finset.mem_image.mp hz
  simp only [triangle, Finset.mem_sigma, Finset.mem_range] at hij
  have hj := hp hij.1
  have hi := hp hij.2
  simp only [primitivePairs, primePair, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨⟨(hi.trans hj).le, hj.le⟩, (Nat.prime_nth_prime i).pos, hi,
    (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).mpr hi.ne⟩

private lemma triangle_moment_le (m : ℕ) :
    (∑ z ∈ triangle m, (discrepancy (primePair z)) ^ 6) ≤
      ∑ z ∈ primitivePairs (Nat.nth Nat.Prime m), (discrepancy z) ^ 6 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun z => discrepancy z ^ 6) (primePair_subset m) (by
      intro z _ _
      positivity)
  rw [Finset.sum_image primePair_injective.injOn] at h
  exact h

private lemma length_as_sum (m : ℕ) :
    (L m : ℝ) = ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j,
      (↑(cfTail (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime j)).length : ℝ) := by
  simp only [L, coeffs, List.length_flatMap, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Nat.cast_sum]

private lemma discrepancy_sum (m : ℕ) :
    (∑ z ∈ triangle m, discrepancy (primePair z)) = (L m : ℝ) - (1 / C) * H m := by
  rw [triangle, Finset.sum_sigma, length_as_sum, H, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [primePair, discrepancy, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma sixth_sum_le {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 6 ≤ (s.card : ℝ) ^ 5 * ∑ i ∈ s, f i ^ 6 := by
  have he : Even (6 : ℕ) := by decide
  have hp := Real.rpow_sum_le_const_mul_sum_rpow s f (p := 6) (by norm_num)
  norm_num [he.pow_abs] at hp
  calc
    _ = |∑ i ∈ s, f i| ^ 6 := (he.pow_abs _).symm
    _ ≤ (∑ i ∈ s, |f i|) ^ 6 :=
      pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ _ := hp

/-- Restrict the sixth moment to the prime-pair triangle, then use Hölder. -/
theorem transfer (h : Morris) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop,
      ((L m : ℝ) - (1 / C) * H m) ^ 6 ≤ (m : ℝ) ^ 10 *
        (K * (Nat.nth Nat.Prime m : ℝ) ^ 2 * Real.log (Nat.nth Nat.Prime m : ℝ) ^ 3) := by
  obtain ⟨K, hK, hT⟩ := h
  refine ⟨K, hK, ?_⟩
  have hp : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  filter_upwards [hp.tendsto_atTop.eventually hT] with m hm
  rw [← discrepancy_sum]
  refine (sixth_sum_le (triangle m) (fun z => discrepancy (primePair z))).trans ?_
  have hcard : ((triangle m).card : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast triangle_card m
  have hpow := pow_le_pow_left₀ (by positivity) hcard 5
  rw [← pow_mul] at hpow
  exact mul_le_mul hpow ((triangle_moment_le m).trans hm)
    (Finset.sum_nonneg (fun z _ => by positivity)) (by positivity)

end Levy391

open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391

theorem Cpos : 0 < C := by
  unfold C
  exact div_pos (pow_pos Real.pi_pos _) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

theorem mean_zero391 (h : Morris) :
    Tendsto (fun m => ((L m : ℝ) - (1 / C) * H m) / S m) atTop (𝓝 0) := by
  obtain ⟨K, hK, hm⟩ := transfer h
  have ht : Tendsto (fun m : ℕ => (64 * K) * (Real.log (P m) / Real.log m)^5 /
      Real.log m) atTop (𝓝 0) :=
    (tendsto_const_nhds.mul (logP_ratio.pow 5)).div_atTop logTop391
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hm, eventually_ge_atTop (2:ℕ),
    ht.eventually (gt_mem_nhds (pow_pos hε 6))] with m h1 h2 h3
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm0 : 0 < (m:ℝ) := by linarith
  have hlog := Real.log_pos hm'
  have hp : 1 < P m := by linarith [Ple m]
  have hp0 : 0 < P m := by linarith
  have hpl := Real.log_pos hp
  rw [Real.dist_eq, sub_zero]
  apply lt_of_not_ge
  intro hb
  have ht' := pow_le_pow_left₀ hε.le hb 6
  rw [Even.pow_abs (by decide : Even 6)] at ht'
  apply (not_lt_of_ge ht')
  refine lt_of_le_of_lt ?_ h3
  rw [div_pow, S, div_le_iff₀ (by positivity)]
  apply h1.trans
  change (m:ℝ)^10 * (K * P m ^ 2 * Real.log (P m) ^ 3) ≤ _
  calc
    _ ≤ (m:ℝ)^10 * (K * (8 * m * Real.log (P m)) ^ 2 * Real.log (P m) ^ 3) := by
      gcongr
      exact Pbound m (by omega)
    _ = _ := by field_simp; ring

theorem finite_limit391 (hh : Tendsto (fun m => H m / S m) atTop (𝓝 (1/2))) :
    Tendsto (fun m => Real.log (q (L m) : ℝ) / S m) atTop (𝓝 (1/2)) := by
  have h0 : Tendsto (fun m : ℕ => Real.log 2 / Real.log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logTop391
  have hu := hh.add h0
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hu
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
    have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hlog := Real.log_pos hm'
    exact div_le_div_of_nonneg_right (finiteBound m).1 (by unfold S; positivity)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm
    have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hm0 : 0 < (m:ℝ) := by linarith
    have hlog := Real.log_pos hm'
    refine (div_le_div_of_nonneg_right (finiteBound m).2
      (show 0 ≤ S m by unfold S; positivity)).trans_eq ?_
    rw [add_div, S]
    field_simp

end Levy391

open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391

/- The scale varies slowly across a single row of the array. -/
theorem scale_step :
    Tendsto (fun m : ℕ => S (m + 1) / S m) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / m) atTop (𝓝 1) := by
    have h := (ht.const_div_atTop 1).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hm']
  have hg : Tendsto (fun m : ℕ => log ((m + 1 : ℕ) : ℝ) / log m) atTop (𝓝 1) := by
    have h := ((hr.log one_ne_zero).div_atTop (Real.tendsto_log_atTop.comp ht)).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with m hm
    have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
    have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hm')
    change 1 + log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) / log m = _
    rw [log_div (by positivity) hm0, sub_div, div_self (log_pos hm').ne']
    ring
  have h := (hr.pow 2).mul hg
  rw [one_pow, one_mul] at h
  refine h.congr (fun m => ?_)
  simp only [S, div_pow, div_mul_div_comm]

private theorem scale_unbounded : Tendsto S atTop atTop := by
  have ht : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  exact le_mul_of_one_le_left (log_nonneg hm') (one_le_pow₀ hm')

private theorem scale_shift {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun m => f m / S m) atTop (𝓝 a)) :
    Tendsto (fun m => f (m + 1) / S m) atTop (𝓝 a) := by
  have h' := (h.comp (tendsto_add_atTop_nat 1)).mul scale_step
  rw [mul_one] at h'
  refine h'.congr' ?_
  filter_upwards [(scale_unbounded.comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_gt_atTop 0)] with m hm
  change (f (m + 1) / S (m + 1)) * (S (m + 1) / S m) = _
  change 0 < S (m + 1) at hm
  rw [← mul_div_assoc, div_mul_cancel₀ _ hm.ne']

private theorem scale_quotient {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun m => f m / S m) atTop (𝓝 a))
    (hg : Tendsto (fun m => g m / S m) atTop (𝓝 b))
    (hb : 0 < b) :
    Tendsto (fun m => f m / g m) atTop (𝓝 (a / b)) := by
  refine (hf.div hg hb.ne').congr' ?_
  filter_upwards [scale_unbounded.eventually (eventually_gt_atTop 0)] with m hm
  exact div_div_div_cancel_right₀ hm.ne' _ _

/- Every large index lies between adjacent row ends. Only unboundedness of
   the lengths is needed, since one can use the first crossing. -/
private theorem between_rows
    (hL : Tendsto (fun m => (L m : ℝ)) atTop atTop) {P : ℕ → Prop}
    (h : ∀ᶠ m in atTop, ∀ n, L m ≤ n → n ≤ L (m + 1) → P n) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (L b)] with n hn
  have hex : ∃ i, b ≤ i ∧ n < L i := by
    obtain ⟨i, hi, hn'⟩ := ((eventually_ge_atTop b).and
      (hL.eventually (eventually_gt_atTop (n : ℝ)))).exists
    exact ⟨i, hi, by exact_mod_cast hn'⟩
  obtain ⟨hi, hn'⟩ := Nat.find_spec hex
  have hbi : b < Nat.find hex := by
    by_contra! hnbi
    rw [le_antisymm hnbi hi] at hn'
    omega
  have hi' := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
  refine hb (Nat.find hex - 1) (by omega) n ?_ ?_
  · exact le_of_not_gt (fun hgt => hi' ⟨by omega, hgt⟩)
  · rw [Nat.sub_add_cancel (by omega)]
    exact hn'.le

theorem interpolate (hq : Monotone q) (hp : ∀ i, 0 < q i) (hc : 0 < C)
    (hl : Tendsto (fun m => (L m : ℝ) / S m) atTop (𝓝 (1 / (2 * C))))
    (he : Tendsto (fun m => Real.log (q (L m) : ℝ) / S m) atTop (𝓝 (1 / 2))) :
    type_of% @OMA.S_oeis_a391907.main := by
  have hc' : 0 < 1 / (2 * C) := by positivity
  have hL : Tendsto (fun m => (L m : ℝ)) atTop atTop := by
    refine (hl.pos_mul_atTop hc' scale_unbounded).congr' ?_
    filter_upwards [scale_unbounded.eventually (eventually_gt_atTop 0)] with m hm
    exact div_mul_cancel₀ _ hm.ne'
  have hd : 1 / (2 : ℝ) / (1 / (2 * C)) = C := by field_simp
  have hlo := scale_quotient he (scale_shift hl) hc'
  have hhi := scale_quotient (scale_shift he) hl hc'
  rw [hd] at hlo hhi
  have hm : Monotone (fun n => log (q n : ℝ)) := by
    intro i j hij
    exact log_le_log (by exact_mod_cast hp i) (by exact_mod_cast hq hij)
  have hnneg (i : ℕ) : 0 ≤ log (q i : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ q i from hp i))
  have hlim : Tendsto (fun n : ℕ => log (q n : ℝ) / n) atTop (𝓝 C) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      apply between_rows hL
      filter_upwards [hlo.eventually_const_lt ha,
        hL.eventually (eventually_gt_atTop 0)] with m hm' hpos
      intro n hmn hnm
      have hp' : 0 < (n : ℝ) := lt_of_lt_of_le hpos (by exact_mod_cast hmn)
      exact hm'.trans_le (div_le_div₀ (hnneg n) (hm hmn) hp' (by exact_mod_cast hnm))
    · intro a ha
      apply between_rows hL
      filter_upwards [hhi.eventually_lt_const ha,
        hL.eventually (eventually_gt_atTop 0)] with m hm' hpos
      intro n hmn hnm
      exact lt_of_le_of_lt (div_le_div₀ (hnneg _) (hm hnm) hpos (by exact_mod_cast hmn)) hm'
  refine hlim.rexp.congr (fun n => ?_)
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp n), ← mul_div_assoc, mul_one]

end Levy391

open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391

/-- A391907 follows from the Euclidean-algorithm estimate in Morris (2015),
    equation (13) with constant cost one and moment six. -/
theorem of_sixth_moment (h : Morris) : type_of% @OMA.S_oeis_a391907.main := by
  apply interpolate qmono qpos Cpos _ (finite_limit391 height_limit)
  have ht := (mean_zero391 h).add (height_limit.const_mul (1 / C))
  rw [zero_add, show (1 / C) * (1 / 2) = 1 / (2 * C) by ring] at ht
  refine ht.congr (fun m => ?_)
  rw [sub_div, mul_div_assoc, sub_add_cancel]

end Levy391

section
open Real Filter Topology Set
namespace Levy391
noncomputable section
def F (k : ℕ) (x : ℝ) := 1 / ((k:ℝ) + 1 + x)
def p (k : ℕ) (x : ℝ) := (1+x)/(((k:ℝ)+1+x)*((k:ℝ)+1+x+1))
def step (h : ℝ → ℝ) (D x : ℝ) (k : ℕ) :=
  Real.log ((k:ℝ)+1+x) - D + h (F k x) - h x
def Centered (h : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, HasSum (fun k : ℕ => p k x * step h D x k) 0
def V (A : ℝ) (n : ℕ) (z : ℝ) : ℝ := (z^2 + A * (n:ℝ))^3

theorem pNonneg (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) : 0 ≤ p k x := by
  unfold p
  have := hx.1
  positivity

theorem fMem (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) : F k x ∈ Set.Icc (0:ℝ) 1 := by
  have hx0 := hx.1
  unfold F
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩

theorem pUpper (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) : p k x ≤ 2 / ((k:ℝ)+1)^2 := by
  have hx0 := hx.1
  unfold p
  rw [sq]
  apply div_le_div₀ (by norm_num) (by linarith [hx.2]) (by positivity)
  apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem pSum (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : HasSum (fun k : ℕ => p k x) 1 := by
  have hx0 := hx.1
  have h : Tendsto (fun k : ℕ => (k:ℝ)+1+x) atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun k : ℕ => (1+x)/((k:ℝ)+1+x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  apply (hasSum_iff_tendsto_nat_of_nonneg (pNonneg x hx) 1).2
  have hv := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hv
  apply hv.congr
  intro n
  induction n with
  | zero => simp [div_self (by positivity : (1:ℝ) + x ≠ 0)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ, p, show (n:ℝ)+1+1+x = (n:ℝ)+1+x+1 by ring]
    field_simp
    ring

end
end Levy391
end

section
open Real Filter Topology Set
namespace Levy391
noncomputable section

private def cLip (f : ℝ → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x - f y| ≤ L * |x-y|

private def cP (f : ℝ → ℝ) (x : ℝ) := ∑' k, p k x * f (F k x)
private def cG (x : ℝ) := ∑' k : ℕ, p k x * Real.log ((k:ℝ)+1+x)
private def cT (k : ℕ) (x : ℝ) := (1+x)/((k:ℝ)+1+x)

private theorem cTp (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    p k x = cT k x - cT (k+1) x := by
  have hx0 := hx.1
  unfold p cT
  push_cast
  field_simp
  ring

private theorem cT0 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : cT 0 x = 1 := by
  have hx0 := hx.1
  simp only [cT, Nat.cast_zero, zero_add]
  exact div_self (by positivity)

private theorem cLog (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.log a - Real.log b ≤ (a-b)/b := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have e := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rwa [Real.log_div ha'.ne' hb'.ne', ← div_self hb'.ne', ← sub_div] at e

private theorem cGbound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, p k x * Real.log ((k:ℝ)+1+x) +
      cT n x * Real.log ((n:ℝ)+1+x) ≤ 3 - 2 / ((n:ℝ)+1) := by
  have hx0 := hx.1
  have hx1 := hx.2
  induction n with
  | zero =>
    rw [cT0 x hx]
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add, one_mul, div_one]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)]
  | succ n ih =>
    rw [Finset.sum_range_succ, cTp n x hx]
    push_cast
    have ha : 1 ≤ (n:ℝ)+1+x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h := cLog ((n:ℝ)+1+1+x) ((n:ℝ)+1+x) (by linarith) ha
    rw [show (n:ℝ)+1+1+x-((n:ℝ)+1+x)=1 by ring] at h
    have hT : 0 ≤ cT (n+1) x := by unfold cT; positivity
    have h1 : cT (n+1) x * (Real.log ((n:ℝ)+1+1+x) - Real.log ((n:ℝ)+1+x)) ≤
        2 / ((n:ℝ)+1) - 2 / ((n:ℝ)+1+1) := by
      refine (mul_le_mul_of_nonneg_left h hT).trans ?_
      unfold cT
      push_cast
      calc
        _ ≤ 2 / ((n:ℝ)+1+1) * (1 / ((n:ℝ)+1)) := by
          apply mul_le_mul (div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith))
            (one_div_le_one_div_of_le (by positivity) (by linarith)) (by positivity) (by positivity)
        _ = _ := by field_simp; ring
    linarith

private theorem cGsum (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun k : ℕ => p k x * Real.log ((k:ℝ)+1+x)) (cG x) ∧ cG x ≤ 3 := by
  have hx0 := hx.1
  have hn (k : ℕ) : 0 ≤ p k x * Real.log ((k:ℝ)+1+x) :=
    mul_nonneg (pNonneg x hx k) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hb (n : ℕ) : ∑ k ∈ Finset.range n, p k x * Real.log ((k:ℝ)+1+x) ≤ 3 := by
    have hz : 0 ≤ cT n x := by unfold cT; positivity
    have hl := Real.log_nonneg (show 1 ≤ (n:ℝ)+1+x by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [cGbound x hx n, mul_nonneg hz hl, show 0 ≤ 2/((n:ℝ)+1) by positivity]
  have hs := summable_of_sum_range_le hn hb
  exact ⟨hs.hasSum, hs.tsum_le_of_sum_range_le hb⟩

private theorem cPdiff (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (k : ℕ) : |p k x - p k y| ≤ |x-y| * p k y := by
  have hx0 := hx.1
  have hy0 := hy.1
  have hy1 := hy.2
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hm : |(k:ℝ)*((k:ℝ)+1) - (1+x)*(1+y)| ≤
      ((k:ℝ)+1+x)*((k:ℝ)+1+x+1)*(1+y) := by
    have hm' : 0 ≤ ((k:ℝ)+1+x)*((k:ℝ)+1+x+1)*y := by positivity
    rw [abs_le]
    constructor
    · have ha : (1+x)*(1+y) ≤ ((k:ℝ)+1+x)*((k:ℝ)+1+x+1) := by gcongr <;> linarith
      nlinarith [mul_nonneg hk (by linarith : 0 ≤ (k:ℝ)+1)]
    · have ha : (k:ℝ)*((k:ℝ)+1) ≤ ((k:ℝ)+1+x)*((k:ℝ)+1+x+1) := by gcongr <;> linarith
      nlinarith [show 0 ≤ (1+x)*(1+y) by positivity]
  have e : p k x - p k y = (x-y) * ((k:ℝ)*((k:ℝ)+1)-(1+x)*(1+y)) /
      ((((k:ℝ)+1+x)*((k:ℝ)+1+x+1))*(((k:ℝ)+1+y)*((k:ℝ)+1+y+1))) := by
    unfold p
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity :
    0 < ((k:ℝ)+1+x)*((k:ℝ)+1+x+1)*(((k:ℝ)+1+y)*((k:ℝ)+1+y+1)))]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (abs_nonneg _)) (by positivity)).trans_eq ?_
  unfold p
  field_simp

private theorem cGlip : cLip cG 4 := by
  refine ⟨by norm_num, ?_⟩
  intro x hx y hy
  have hx0 := hx.1
  have hy0 := hy.1
  have ha := (cGsum x hx).1
  have hb := (cGsum y hy).1
  have hh := ((pSum x hx).add hb).mul_left |x-y|
  have hbound (k : ℕ) :
      |p k x * Real.log ((k:ℝ)+1+x) - p k y * Real.log ((k:ℝ)+1+y)| ≤
        |x-y| * (p k x + p k y * Real.log ((k:ℝ)+1+y)) := by
    have hk := Nat.cast_nonneg (α := ℝ) k
    have hlog : |Real.log ((k:ℝ)+1+x) - Real.log ((k:ℝ)+1+y)| ≤ |x-y| := by
      have aux (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
          Real.log ((k:ℝ)+1+u) - Real.log ((k:ℝ)+1+v) ≤ |u-v| := by
        apply (cLog _ _ (by linarith) (by linarith)).trans
        rw [add_sub_add_left_eq_sub]
        exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (div_le_self (abs_nonneg _) (by linarith))
      exact abs_sub_le_iff.mpr ⟨aux x y hx0 hy0, by rw [abs_sub_comm x]; exact aux y x hy0 hx0⟩
    rw [show p k x * Real.log ((k:ℝ)+1+x) - p k y * Real.log ((k:ℝ)+1+y) =
      p k x * (Real.log ((k:ℝ)+1+x) - Real.log ((k:ℝ)+1+y)) +
        (p k x-p k y)*Real.log ((k:ℝ)+1+y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pNonneg x hx k),
      abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ (k:ℝ)+1+y))]
    have h1 := mul_le_mul_of_nonneg_left hlog (pNonneg x hx k)
    have h2 := mul_le_mul_of_nonneg_right (cPdiff x y hx hy k)
      (Real.log_nonneg (by linarith : 1 ≤ (k:ℝ)+1+y))
    linarith
  have ht := ha.sub hb
  have hl : |cG x-cG y| ≤ |x-y| * (1+cG y) := by
    rw [← ht.tsum_eq, ← hh.tsum_eq]
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ht.summable.norm).trans ?_
    exact ht.summable.norm.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hbound k) hh.summable
  linarith [mul_le_mul_of_nonneg_left (cGsum y hy).2 (abs_nonneg (x-y))]

private theorem cLip.bounded {f : ℝ → ℝ} {L : ℝ} (hf : cLip f L) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) : |f x| ≤ L + |f 0| := by
  have h := hf.2 x hx 0 (by simp)
  rw [sub_zero, abs_of_nonneg hx.1] at h
  have h1 := abs_add_le (f x - f 0) (f 0)
  rw [sub_add_cancel] at h1
  linarith [mul_le_of_le_one_right hf.1 hx.2]

private theorem cPsum {f : ℝ → ℝ} {L : ℝ} (hf : cLip f L) (x : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) : HasSum (fun k => p k x * f (F k x)) (cP f x) := by
  refine Summable.hasSum (.of_norm_bounded ((pSum x hx).mul_right (L + |f 0|)).summable ?_)
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pNonneg x hx k)]
  exact mul_le_mul_of_nonneg_left (hf.bounded _ (fMem x hx k)) (pNonneg x hx k)

private theorem cFdist (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (k : ℕ) : |F k x - F k y| ≤ |x-y| / (((k:ℝ)+1)^2) := by
  have hx0 := hx.1
  have hy0 := hy.1
  have e : F k x - F k y = (y-x) / (((k:ℝ)+1+x)*((k:ℝ)+1+y)) := by
    unfold F
    field_simp
    ring
  rw [e, abs_div, abs_sub_comm y, abs_of_pos (by positivity :
    0 < ((k:ℝ)+1+x)*((k:ℝ)+1+y)), sq]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

private def cRem (n : ℕ) := 1 / (2 * ((n:ℝ)+1) * ((n:ℝ)+1+1))

private theorem cRem_sub (n : ℕ) : 1 / (((n:ℝ)+1+1)^3) ≤ cRem n - cRem (n+1) := by
  have h : 1 / (((n:ℝ)+1)*((n:ℝ)+1+1)*((n:ℝ)+1+1+1)) = cRem n - cRem (n+1) := by
    unfold cRem
    push_cast
    field_simp
    ring
  rw [← h]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem cTdiff (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (k : ℕ) :
    |cT k x - cT k y| ≤ |x-y| * k / (((k:ℝ)+1)^2) := by
  have hx0 := hx.1
  have hy0 := hy.1
  have e : cT k x - cT k y = (x-y)*k / (((k:ℝ)+1+x)*((k:ℝ)+1+y)) := by
    unfold cT
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
    abs_of_pos (by positivity : 0 < ((k:ℝ)+1+x)*((k:ℝ)+1+y)), sq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

private theorem cFstep (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |F (n+1) y - F n y| ≤ 1/(((n:ℝ)+1)*((n:ℝ)+1+1)) := by
  have hy0 := hy.1
  rw [abs_sub_comm]
  have e : F n y - F (n+1) y = 1 / (((n:ℝ)+1+y)*((n:ℝ)+1+1+y)) := by
    unfold F
    push_cast
    field_simp
    ring
  rw [e, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))

private theorem cShiftBound {f : ℝ → ℝ} {L : ℝ} (hf : cLip f L)
    (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |(cT (n+1) x-cT (n+1) y)*(f (F (n+1) y) - f (F n y))| ≤
    L * |x-y| * (cRem n - cRem (n+1)) := by
  rw [abs_mul]
  have h1 := cTdiff x y hx hy (n+1)
  push_cast at h1
  have h2 := (hf.2 _ (fMem y hy (n+1)) _ (fMem y hy n)).trans
    (mul_le_mul_of_nonneg_left (cFstep y hy n) hf.1)
  calc
    _ ≤ _ := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = L * |x-y| * (1/(((n:ℝ)+1+1)^3)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (cRem_sub n) (mul_nonneg hf.1 (abs_nonneg _))

private def cErr (f : ℝ → ℝ) (x y : ℝ) (n : ℕ) :=
  (∑ k ∈ Finset.range (n+1), (p k x * f (F k x) - p k y * f (F k y))) +
    (cT (n+1) x - cT (n+1) y)*f (F n y)

private theorem cErrZero {f : ℝ → ℝ} {L : ℝ} (hf : cLip f L)
    (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |cErr f x y 0| ≤ L * |x-y| * (p 0 x/4 + 5/8 - cRem 0) := by
  have hx0 := hx.1
  have e : cErr f x y 0 = p 0 x * (f (F 0 x) - f (F 0 y)) := by
    unfold cErr
    rw [Finset.sum_range_one, cTp 0 x hx, cTp 0 y hy, cT0 x hx, cT0 y hy]
    ring
  rw [e, abs_mul, abs_of_nonneg (pNonneg x hx 0)]
  have h1 : |F 0 x - F 0 y| ≤ |x-y| := by simpa using cFdist x y hx hy 0
  have h2 : p 0 x ≤ 1/2 := by
    unfold p
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : p 0 x ≤ p 0 x / 4 + 5/8 - cRem 0 := by
    norm_num [cRem]
    linarith
  rw [mul_comm (p 0 x) _]
  exact mul_le_mul ((hf.2 _ (fMem x hx 0) _ (fMem y hy 0)).trans
    (mul_le_mul_of_nonneg_left h1 hf.1)) h3 (pNonneg x hx 0) (mul_nonneg hf.1 (abs_nonneg _))

private theorem cErrStep (f : ℝ → ℝ) (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) :
    cErr f x y (n+1) = cErr f x y n +
      p (n+1) x * (f (F (n+1) x) - f (F (n+1) y)) +
      (cT (n+1) x - cT (n+1) y) * (f (F (n+1) y) - f (F n y)) := by
  unfold cErr
  rw [Finset.sum_range_succ _ (n+1), cTp (n+1) x hx, cTp (n+1) y hy]
  ring

private theorem cErrBound {f : ℝ → ℝ} {L : ℝ} (hf : cLip f L)
    (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |cErr f x y n| ≤ L * |x-y| * ((∑ k ∈ Finset.range (n+1), p k x)/4 + 5/8 - cRem n) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    exact cErrZero hf x y hx hy
  | succ n ih =>
    have h1 : |F (n+1) x - F (n+1) y| ≤ |x-y| / 4 := by
      apply (cFdist x y hx hy (n+1)).trans
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : |p (n+1) x * (f (F (n+1) x) - f (F (n+1) y))| ≤
        p (n+1) x * (L * (|x-y| / 4)) := by
      rw [abs_mul, abs_of_nonneg (pNonneg x hx _)]
      exact mul_le_mul_of_nonneg_left
        ((hf.2 _ (fMem x hx _) _ (fMem y hy _)).trans (mul_le_mul_of_nonneg_left h1 hf.1))
        (pNonneg x hx _)
    rw [cErrStep f x y hx hy n, Finset.sum_range_succ _ (n+1)]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ih h2))
      (cShiftBound hf x y hx hy n)).trans_eq ?_)
    ring

private theorem cTailZero (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n : ℕ => cT (n+1) x) atTop (𝓝 0) := by
  have hx0 := hx.1
  have h : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)+1+x) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    push_cast
    linarith
  exact tendsto_const_nhds.div_atTop h

private theorem cPLip {f : ℝ → ℝ} {L : ℝ} (hf : cLip f L) :
    cLip (cP f) ((7/8)*L) := by
  have hL := hf.1
  refine ⟨by positivity, ?_⟩
  intro x hx y hy
  have hd := (cTailZero x hx).sub (cTailZero y hy)
  rw [sub_zero] at hd
  have ht : Tendsto (fun n : ℕ => (cT (n+1) x - cT (n+1) y)*f (F n y)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have hd' := hd.abs.mul_const (L + |f 0|)
    rw [abs_zero, zero_mul] at hd'
    apply squeeze_zero (fun n => abs_nonneg _) _ hd'
    intro n
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bounded _ (fMem y hy n)) (abs_nonneg _)
  have hs := ((cPsum hf x hx).sub (cPsum hf y hy)).tendsto_sum_nat
  have he : Tendsto (cErr f x y) atTop (𝓝 (cP f x - cP f y)) := by
    have hh := (hs.comp (tendsto_add_atTop_nat 1)).add ht
    rw [add_zero] at hh
    exact hh
  apply le_of_tendsto he.abs
  filter_upwards with n
  have hp := (pSum x hx).summable.sum_le_tsum (Finset.range (n+1)) (fun i _ => pNonneg x hx i)
  rw [(pSum x hx).tsum_eq] at hp
  refine (cErrBound hf x y hx hy n).trans ?_
  rw [show (7/8)*L * |x-y| = L * |x-y| * (7/8) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ cRem n by unfold cRem; positivity])
    (mul_nonneg hf.1 (abs_nonneg _))

private def cIter : ℕ → ℝ → ℝ
  | 0 => cG
  | n+1 => cP (cIter n)

private def cR (n : ℕ) := (7/8:ℝ)^n * 4
private def cTerm (n : ℕ) (x : ℝ) := cIter n x - cIter n 0
private def cH (x : ℝ) := ∑' n, cTerm n x

private theorem cIterLip (n : ℕ) : cLip (cIter n) (cR n) := by
  induction n with
  | zero => simpa only [cIter, cR, pow_zero, one_mul] using cGlip
  | succ n ih =>
    rw [cIter, show cR (n+1) = (7/8)*cR n by unfold cR; rw [pow_succ]; ring]
    exact cPLip ih

private theorem cTermBound (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |cTerm n x| ≤ cR n := by
  have h := (cIterLip n).2 x hx 0 (by simp)
  rw [sub_zero, abs_of_nonneg hx.1] at h
  exact h.trans (mul_le_of_le_one_right (cIterLip n).1 hx.2)

private theorem cRSum : HasSum cR 32 := by
  have h := (hasSum_geometric_of_lt_one (r := (7/8:ℝ)) (by norm_num)
    (by norm_num)).mul_right 4
  norm_num at h
  exact h

private theorem cHSum (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => cTerm n x) (cH x) := by
  refine Summable.hasSum (.of_norm_bounded cRSum.summable ?_)
  intro n
  rw [Real.norm_eq_abs]
  exact cTermBound x hx n

private theorem cHlip : cLip cH 32 := by
  refine ⟨by norm_num, ?_⟩
  intro x hx y hy
  have h := (cHSum x hx).sub (cHSum y hy)
  have h' := cRSum.mul_right |x-y|
  rw [← h.tsum_eq, ← h'.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans ?_
  apply h.summable.norm.tsum_le_tsum _ h'.summable
  intro n
  rw [Real.norm_eq_abs, cTerm, cTerm, sub_sub_sub_cancel_right]
  exact (cIterLip n).2 x hx y hy

private theorem cHPsum (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => cIter (n+1) x - cIter n 0) (cP cH x) := by
  have ht : Summable (Function.uncurry (fun n k : ℕ => p k x * cTerm n (F k x))) := by
    refine .of_norm_bounded (summable_mul_of_summable_norm cRSum.summable.norm
      (pSum x hx).summable.norm) ?_
    rintro ⟨n,k⟩
    change ‖p k x * cTerm n (F k x)‖ ≤ cR n * p k x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pNonneg x hx k), mul_comm (cR n)]
    exact mul_le_mul_of_nonneg_left (cTermBound _ (fMem x hx k) n) (pNonneg x hx k)
  have hxP (n : ℕ) : HasSum (fun k => p k x * cTerm n (F k x))
      (cIter (n+1) x - cIter n 0) := by
    have h := (cPsum (cIterLip n) x hx).sub ((pSum x hx).mul_right (cIter n 0))
    simpa only [cTerm, mul_sub, one_mul, cIter] using h
  have hX : cP cH x = ∑' n, (cIter (n+1) x - cIter n 0) := by
    unfold cP cH
    simp_rw [← tsum_mul_left, ← fun n => (hxP n).tsum_eq]
    exact ht.tsum_comm
  rw [hX]
  apply Summable.hasSum
  have hs := ht.prod
  exact hs.congr (fun n => (hxP n).tsum_eq)

theorem corrector : ∃ (h : ℝ → ℝ) (D : ℝ), ContinuousOn h (Set.Icc 0 1) ∧ Centered h D := by
  refine ⟨cH, cG 0 + cP cH 0, ?_, ?_⟩
  · apply LipschitzOnWith.continuousOn (K := ⟨32, by norm_num⟩)
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    exact cHlip.2 x hx y hy
  · intro x hx
    have h1 := (cHPsum x hx).sub (cHPsum 0 (by simp))
    have e : HasSum (fun n => cTerm (n+1) x) (cP cH x - cP cH 0) := by
      simpa only [cTerm, sub_sub_sub_cancel_right] using h1
    have e' : cH x = cG x - cG 0 + (cP cH x - cP cH 0) := by
      rw [← (cHSum x hx).tsum_eq, (cHSum x hx).summable.tsum_eq_zero_add, e.tsum_eq]
      rfl
    have hh := (((cGsum x hx).1.sub ((pSum x hx).mul_right (cG 0 + cP cH 0))).add
      (cPsum cHlip x hx)).sub ((pSum x hx).mul_right (cH x))
    rw [show cG x - 1*(cG 0 + cP cH 0) + cP cH x - 1*cH x = 0 by linarith] at hh
    simpa only [step, mul_sub, mul_add] using hh

end
end Levy391
end

section
open Real Filter Topology Set MeasureTheory
namespace Levy391
noncomputable section

/-- Exchange the sum over a countable family of integrable branches with the integral.
We use this both for the geometric series and for the branches of the Gauss map. -/
private lemma bIntegrate {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hint : ∀ n : ℕ, IntervalIntegrable (f n) volume 0 1)
    (hnorm : Summable (fun n : ℕ => ∫ x in (0:ℝ)..1, ‖f n x‖))
    (hsum : ∀ x ∈ Ioc (0 : ℝ) 1, HasSum (fun n : ℕ => f n x) (g x)) :
    HasSum (fun n : ℕ => ∫ x in (0:ℝ)..1, f n x) (∫ x in (0:ℝ)..1, g x) := by
  have he : (∫ x in Ioc (0:ℝ) 1, ∑' n, f n x) = ∫ x in Ioc (0:ℝ) 1, g x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    exact fun x hx => (hsum x hx).tsum_eq
  simp only [intervalIntegral.integral_of_le zero_le_one] at hnorm ⊢
  rw [← he]
  exact hasSum_integral_of_summable_integral_norm (F := f)
    (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hint n)) hnorm

private lemma bLogMom (n : ℕ) :
    (∫ x in (0:ℝ)..1, -Real.log x * x ^ n) = 1 / ((n:ℝ) + 1)^2 := by
  have hi := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1)
    (f := fun x : ℝ => x^(n+1)) (f' := fun x : ℝ => ((n:ℝ)+1)*x^n)
    (g := fun t : ℝ => -Real.log t) (by fun_prop)
    (fun x _ => by simpa using hasDerivAt_pow (n+1) x)
    (fun x hx => by
      have : 0 < x := by simpa using hx.1
      positivity)
  rw [zero_pow (by omega : n+1 ≠ 0), one_pow, intervalIntegral.integral_neg,
    integral_log_from_zero, Real.log_one] at hi
  have he : ((n:ℝ) + 1)^2 * (∫ x in (0:ℝ)..1, -Real.log x * x ^ n) = 1 := by
    rw [← intervalIntegral.integral_const_mul]
    refine Eq.trans (intervalIntegral.integral_congr ?_) (hi.trans (by norm_num))
    intro x _
    simp only [Function.comp_apply, Real.log_pow, Nat.cast_add, Nat.cast_one]
    ring
  apply (eq_div_iff (by positivity : ((n:ℝ) + 1)^2 ≠ 0)).mpr
  rw [mul_comm]
  exact he

private def bKernel (x : ℝ) := -Real.log x / (1 - x)

private lemma bZetaInt :
    (∫ x in (0:ℝ)..1, bKernel x) = Real.pi^2 / 6 := by
  have hz : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 1)^2) (Real.pi^2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  let f (n : ℕ) (x : ℝ) := -Real.log x * x^n
  have hv : ∀ n, (∫ x in (0:ℝ)..1, ‖f n x‖) = 1 / ((n:ℝ) + 1)^2 := by
    intro n
    rw [← bLogMom]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    apply Real.norm_of_nonneg
    exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1 hx.2)) (pow_nonneg hx.1 _)
  have hi : ∀ n, IntervalIntegrable (f n) volume 0 1 := by
    intro n
    apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
    unfold f
    rw [bLogMom]
    positivity
  have hn : Summable (fun n => ∫ x in (0:ℝ)..1, ‖f n x‖) := by
    simp_rw [hv]
    exact hz.summable
  have hs : ∀ x ∈ Ioc (0:ℝ) 1, HasSum (fun n => f n x) (bKernel x) := by
    intro x hx
    rcases hx.2.eq_or_lt with he | he
    · subst x
      simp [f, bKernel]
    · simpa only [f, bKernel, div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one hx.1.le he).mul_left (-Real.log x)
  exact (bIntegrate hi hn hs).unique (hz.congr_fun bLogMom)

/-- The substitution t = x² extracts the even contribution from Euler's sum. -/
private lemma bLogDivInt :
    (∫ x in (0:ℝ)..1, -Real.log x / (1+x)) = Real.pi^2 / 12 := by
  have hi := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := 0) (b := 1)
    (f := fun x : ℝ => x^2) (f' := fun x : ℝ => 2*x) (g := bKernel) (by fun_prop)
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (fun x hx => by
      have : 0 < x := by simpa using hx.1
      positivity)
  rw [zero_pow (by decide : 2 ≠ 0), one_pow, bZetaInt] at hi
  have hb := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (bZetaInt.trans_ne (by positivity))
  have ha := intervalIntegral.intervalIntegrable_of_integral_ne_zero (hi.trans_ne (by positivity))
  calc
    _ = ∫ x in (0:ℝ)..1, bKernel x - (bKernel ∘ fun y : ℝ => y^2) x * (2*x) / 2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro x hx
      simp only [bKernel, Function.comp_apply, Real.log_pow, Nat.cast_ofNat]
      rcases hx.2.eq_or_lt with he | he
      · subst x
        norm_num
      · have h0 := hx.1
        have h1 : 0 < 1 - x^2 := by nlinarith
        have h2 : 0 < 1 - x := by linarith
        field_simp
        ring
    _ = _ := by
      rw [intervalIntegral.integral_sub hb (ha.div_const 2), bZetaInt,
        intervalIntegral.integral_div, hi]
      ring

private def bPoint (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
private def bDer (k : ℕ) (x : ℝ) := -1 / ((k:ℝ)+1+x)^2
private def bBranch (f : ℝ → ℝ) (k : ℕ) (x : ℝ) := -((f ∘ F k) x * bDer k x)

private lemma bPointMem (n : ℕ) : bPoint n ∈ uIcc (0:ℝ) 1 := by
  rw [uIcc_of_le zero_le_one]
  simpa only [F, add_zero, bPoint] using fMem 0 ⟨le_rfl, zero_le_one⟩ n

private lemma bCont (k : ℕ) : ContinuousOn (F k) (uIcc (0:ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
  intro x hx
  have := hx.1
  change (k:ℝ) + 1 + x ≠ 0
  positivity

private lemma bDeriv (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1)) :
    HasDerivAt (F k) (bDer k x) x := by
  have hx' : 0 < x := by simpa using hx.1
  have h := ((hasDerivAt_id' x).const_add ((k:ℝ)+1)).inv (by dsimp; positivity)
  unfold F
  simpa only [F, bDer, one_div, Pi.inv_def] using h

private lemma bDerNeg (k : ℕ) (x : ℝ) : bDer k x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

private lemma bBranchInt {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (k : ℕ) :
    IntervalIntegrable (bBranch f k) volume 0 1 := by
  have h := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (g := f) (bCont k) (bDeriv k) (fun x _ => bDerNeg k x)
  have hsub : IntervalIntegrable f volume (F k 0) (F k 1) := by
    apply hf.mono_set
    apply uIcc_subset_uIcc
    · rw [uIcc_of_le zero_le_one]
      exact fMem 0 ⟨le_rfl,zero_le_one⟩ k
    · rw [uIcc_of_le zero_le_one]
      exact fMem 1 ⟨zero_le_one,le_rfl⟩ k
  exact (h.mpr hsub).neg

private lemma bBranchEq (f : ℝ → ℝ) (k : ℕ) :
    (∫ x in (0:ℝ)..1, bBranch f k x) = - ∫ x in bPoint k..bPoint (k+1), f x := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := f) (bCont k) (bDeriv k) (fun x _ => bDerNeg k x)
  unfold bBranch
  rw [intervalIntegral.integral_neg, h]
  simp [F, bPoint]

/-- Splitting the interval at the reciprocal integers gives the integrated branch sum. -/
private lemma bTelescope {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, ∫ x in (0:ℝ)..1, bBranch f k x)
      atTop (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
  have ht : Tendsto bPoint atTop (𝓝[Set.uIcc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall bPointMem⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' hf
    (right_mem_uIcc : (1:ℝ) ∈ uIcc 0 1)
  have hlim : Tendsto (fun n : ℕ => - ∫ x in (1:ℝ)..bPoint n, f x)
      atTop (𝓝 (- ∫ x in (1:ℝ)..0, f x)) :=
    ((hc.continuousWithinAt left_mem_uIcc).tendsto.comp ht).neg
  rw [← intervalIntegral.integral_symm] at hlim
  apply hlim.congr
  intro n
  simp_rw [bBranchEq]
  rw [Finset.sum_neg_distrib,
    intervalIntegral.sum_integral_adjacent_intervals
      (a := bPoint) (f := f) (n := n) (fun k _ =>
        hf.mono_set (uIcc_subset_uIcc (bPointMem k) (bPointMem (k+1))))]
  simp [bPoint]

private lemma bInvariant {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hsum : ∀ x ∈ Ioc (0:ℝ) 1, HasSum (fun n : ℕ => bBranch f n x) (g x)) :
    (∫ x in (0:ℝ)..1, g x) = ∫ x in (0:ℝ)..1, f x := by
  have hn : Summable (fun k => ∫ x in (0:ℝ)..1, ‖bBranch f k x‖) := by
    have he : ∀ k x, ‖bBranch f k x‖ = bBranch (fun y => ‖f y‖) k x := by
      intro k x
      simp only [bBranch, Function.comp_apply, norm_neg, norm_mul,
        Real.norm_of_nonpos (bDerNeg k x), mul_neg]
    have ht := bTelescope hf.norm
    have h' := (hasSum_iff_tendsto_nat_of_nonneg
      (f := fun k => ∫ x in (0:ℝ)..1, ‖bBranch f k x‖)
      (fun k => intervalIntegral.integral_nonneg zero_le_one (fun x _ => norm_nonneg _))
      (∫ x in (0:ℝ)..1, ‖f x‖)).mpr
    apply HasSum.summable ∘ h'
    simp_rw [he]
    exact ht
  exact tendsto_nhds_unique (bIntegrate (bBranchInt hf) hn hsum).tendsto_sum_nat
    (bTelescope hf)

private lemma bBranchCentered (h : ℝ → ℝ) (D : ℝ) (hc : Centered h D)
    (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    HasSum (fun k : ℕ => bBranch (fun y => -Real.log y / (1+y) + h y / (1+y)) k x)
      (D * (1/(1+x)) + h x / (1+x)) := by
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hx0 := hx.1
  have hs := ((hc x hx').add ((pSum x hx').mul_right (D+h x))).mul_right (1/(1+x))
  rw [zero_add, one_mul, add_mul, ← mul_div_assoc, ← mul_div_assoc, mul_one, mul_one] at hs
  rw [← mul_div_assoc, mul_one]
  apply hs.congr_fun
  intro k
  simp only [bBranch, Function.comp_apply, bDer, step, p, F, one_div, Real.log_inv]
  generalize hy : ((k:ℝ) + 1 + x) = y
  have hy0 : 0 < y := by rw [← hy]; positivity
  field_simp
  ring

/-- Integrating the centered logarithm against the invariant density identifies its mean. -/
theorem identifyD (h : ℝ → ℝ) (D : ℝ) (hh : ContinuousOn h (Set.Icc 0 1))
    (hc : Centered h D) : D = C := by
  have hlog : IntervalIntegrable (fun x : ℝ => -Real.log x / (1+x)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (bLogDivInt.trans_ne (by positivity))
  have h0 : ∀ x ∈ Icc (0:ℝ) 1, 1 + x ≠ 0 := fun x hx => by
    have := hx.1
    positivity
  have hi : IntervalIntegrable (fun x : ℝ => h x / (1+x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hh.div (continuousOn_const.add continuousOn_id) h0
  have hu : (∫ x in (0:ℝ)..1, 1/(1+x)) = Real.log 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => 1/t) 1,
      integral_one_div_of_pos (by norm_num) (by norm_num)]
    norm_num
  have hv : IntervalIntegrable (fun x : ℝ => 1/(1+x)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero
      (hu.trans_ne (Real.log_pos (by norm_num : (1:ℝ)<2)).ne')
  have he := bInvariant (g := fun x => D * (1/(1+x)) + h x / (1+x))
    (hlog.add hi) (bBranchCentered h D hc)
  rw [intervalIntegral.integral_add (hv.const_mul D) hi, intervalIntegral.integral_add hlog hi,
    intervalIntegral.integral_const_mul, bLogDivInt,hu] at he
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold C
  apply (eq_div_iff (by positivity : 12 * Real.log 2 ≠ 0)).mpr
  linarith

end
end Levy391
end

section
open Real Filter Topology Set
namespace Levy391
noncomputable section

/- The linear part of the increment will be summed exactly using Centered.
All other terms are bounded by a single summable majorant. -/
private lemma power_poly (w z d : ℝ) (hw : z ^ 2 ≤ w) :
    (w + (2*z*d + d^2))^3 ≤
      w^3 + d * (6*w^2*z) + 63*(1 + d^6)*(1 + w^2) := by
  have hw0 := (sq_nonneg z).trans hw
  have hd2 : d^2 ≤ 1 + d^6 := by
    linarith only [mul_nonneg (sq_nonneg (d^2-1)) (show 0 ≤ d^2 + 1 by positivity),
      show 0 ≤ d^4 by positivity]
  have hd4 : d^4 ≤ 1 + d^6 := by
    linarith only [mul_nonneg (sq_nonneg (d^2-1)) (show 0 ≤ d^2 + 1 by positivity),
      sq_nonneg d]
  have hw1 : w ≤ 1 + w^2 := by linarith only [sq_nonneg (w-1), hw0]
  let t := 2*z*d + d^2
  have ht : t ≤ w + 2*d^2 := by
    dsimp [t]
    linarith only [sq_nonneg (z-d), hw]
  have ht2 : t^2 ≤ 8*w*d^2 + 2*d^4 := by
    dsimp [t]
    linarith only [sq_nonneg (2*z*d-d^2), mul_le_mul_of_nonneg_right hw (sq_nonneg d)]
  have hres : (3*w+t)*t^2 ≤ (4*w+2*d^2)*(8*w*d^2+2*d^4) :=
    mul_le_mul (by linarith only [ht]) ht2 (sq_nonneg _) (by positivity)
  have htmp : (w+t)^3 ≤
      w^3 + d*(6*w^2*z) + 35*d^2*w^2 + 24*d^4*w + 4*d^6 := by
    dsimp [t] at hres ⊢
    linarith only [hres]
  have h2 := mul_le_mul hd2 (show w^2 ≤ 1 + w^2 by linarith) (sq_nonneg _) (by positivity)
  have h4 := mul_le_mul hd4 hw1 hw0 (by positivity)
  have h6 : d^6 ≤ (1+d^6)*(1+w^2) :=
    (show d^6 ≤ 1+d^6 by linarith).trans (le_mul_of_one_le_right (by positivity)
      (by linarith only [sq_nonneg w]))
  exact htmp.trans (by linarith only [h2,h4,h6])

private lemma power_rise (w A : ℝ) (hw : 0 ≤ w) (hA : 1 ≤ A) :
    w^3 + A * (1 + w^2) ≤ (w+A)^3 := by
  have h0 : 0 ≤ A := by linarith
  linarith only [mul_nonneg hw (sq_nonneg A), mul_nonneg h0 (sq_nonneg w),
    mul_le_mul_of_nonneg_left (show 1 ≤ A^2 by nlinarith) h0]

private lemma power_log_bound (u x : ℝ) (hu : 1 ≤ u) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Real.log (u+x) ≤ 12 * u ^ ((1:ℝ)/12) := by
  have hu0 : 0 < u := by linarith
  have hx0 := hx.1
  have h := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos hu0 ((1:ℝ)/12))
  rw [Real.log_rpow hu0] at h
  have hb := Real.log_le_log (by positivity : 0 < u+x)
    (show u+x ≤ 2*u by linarith [hx.2])
  rw [Real.log_mul (by norm_num) hu0.ne'] at hb
  linarith only [h,hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma power_step_bound (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc 0 1)) :
    ∃ D : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ k : ℕ,
      |step h C x k| ≤ D * ((k:ℝ)+1)^((1:ℝ)/12) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  simp only [Real.norm_eq_abs] at hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  refine ⟨12 + (|C| + B + B), ?_⟩
  intro x hx k
  have hu : 1 ≤ (k:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog := Real.log_nonneg (show 1 ≤ (k:ℝ)+1+x by linarith [hx.1])
  have hb := power_log_bound ((k:ℝ)+1) x hu hx
  have hr := Real.one_le_rpow hu (by norm_num : 0 ≤ (1:ℝ)/12)
  have hbc : |C|+B+B ≤ (|C|+B+B) * ((k:ℝ)+1)^((1:ℝ)/12) :=
    le_mul_of_one_le_right (by positivity) hr
  have hx' := abs_le.mp (hB x hx)
  have hf := abs_le.mp (hB _ (fMem x hx k))
  unfold step
  rw [abs_le]
  constructor <;> linarith only [hb,hlog,hbc,hx'.1,hx'.2,hf.1,hf.2,
    le_abs_self C,neg_le_abs C]

/- Absorb the sixth power of a logarithm into the square root, leaving a
summable p-series with exponent 3/2, uniformly in the current state. -/
private lemma power_weight (u d D q : ℝ) (hu : 1 ≤ u) (hq : q ≤ 2 / u^2)
    (hd : |d| ≤ D * u ^ ((1:ℝ)/12)) :
    q * (63*(1+d^6)) ≤ (126 * (1 + D^6)) * u ^ ((-3:ℝ)/2) := by
  have hu0 : 0 < u := by linarith
  have hd6 := pow_le_pow_left₀ (abs_nonneg _) hd 6
  rw [Even.pow_abs (by decide : Even 6), mul_pow,
    ← Real.rpow_mul_natCast hu0.le, show (1:ℝ)/12 * (↑(6:ℕ) : ℝ) = 1/2 by norm_num] at hd6
  have hs := Real.one_le_rpow hu (by norm_num : 0 ≤ (1:ℝ)/2)
  have hr : 63*(1+d^6) ≤ 63*(1+D^6) * u ^ ((1:ℝ)/2) := by
    linarith only [hs,hd6]
  apply (mul_le_mul hq hr (by positivity) (by positivity)).trans_eq
  rw [show (-3:ℝ)/2 = 1/2 - ((2:ℕ):ℝ) by norm_num, Real.rpow_sub hu0, Real.rpow_natCast]
  ring

private lemma power_envelope (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc 0 1)) :
    ∃ g : ℕ → ℝ, Summable g ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ k : ℕ, p k x * (63 * (1 + step h C x k ^ 6)) ≤ g k := by
  obtain ⟨D,hD⟩ := power_step_bound h hh
  refine ⟨fun k => (126 * (1 + D^6)) * ((k:ℝ)+1)^((-3:ℝ)/2), ?_, ?_⟩
  · have hs : Summable (fun n : ℕ => (n:ℝ)^((-3:ℝ)/2)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have ht := (summable_nat_add_iff 1).mpr hs
    simp only [Nat.cast_add, Nat.cast_one] at ht
    exact ht.mul_left _
  · intro x hx k
    exact power_weight _ _ _ _ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (pUpper x hx k)
      (hD x hx k)

private lemma power_majorant (z w d q r : ℝ) (hw : z^2 ≤ w) (hq : 0 ≤ q)
    (hr : q * (63 * (1 + d^6)) ≤ r) :
    q * (w + (2*z*d + d^2))^3 ≤
      q * w^3 + q * d * (6*w^2*z) + r*(1+w^2) := by
  have hp := mul_le_mul_of_nonneg_left (power_poly w z d hw) hq
  have hs := mul_le_mul_of_nonneg_right hr (show 0 ≤ 1+w^2 by positivity)
  linarith only [hp,hs]

/-- The polynomial potential at a parent covers the weighted potentials of
any finite selection of its children. The same constant works at every
height and for every initial value. -/
theorem powerBound (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc 0 1)) (hc : Centered h C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (x : ℝ), x ∈ Set.Icc 0 1 → ∀ (n : ℕ) (z : ℝ) (s : Finset ℕ),
      (∑ k ∈ s, p k x * V A n (z + step h C x k)) ≤ V A (n+1) z := by
  obtain ⟨g,hg,hd⟩ := power_envelope h hh
  let A : ℝ := max 1 (∑' k, g k)
  have hA : 1 ≤ A := le_max_left _ _
  have hA' : 0 ≤ A := by linarith
  refine ⟨A, hA, ?_⟩
  intro x hx n z s
  let w := z^2 + A * (n:ℝ)
  let f : ℕ → ℝ := fun k =>
    p k x * w^3 + p k x * step h C x k * (6*w^2*z) + g k * (1+w^2)
  have hw : z^2 ≤ w := le_add_of_nonneg_right (by positivity)
  have hu (k : ℕ) : p k x * V A n (z + step h C x k) ≤ f k := by
    unfold V
    rw [show (z + step h C x k)^2 + A*(n:ℝ) =
        w + (2*z*step h C x k + step h C x k ^ 2) by unfold w; ring]
    exact power_majorant z w _ _ _ hw (pNonneg x hx k) (hd x hx k)
  have hf : HasSum f (w^3 + (∑' k, g k) * (1+w^2)) := by
    have hs := (((pSum x hx).mul_right (w^3)).add
      ((hc x hx).mul_right (6*w^2*z))).add (hg.hasSum.mul_right (1+w^2))
    simpa only [one_mul, zero_mul, add_zero] using hs
  have hf0 (k : ℕ) : 0 ≤ f k :=
    le_trans (mul_nonneg (pNonneg x hx k) (by unfold V; positivity)) (hu k)
  calc
    _ ≤ ∑ k ∈ s, f k := Finset.sum_le_sum fun k _ => hu k
    _ ≤ ∑' k, f k := hf.summable.sum_le_tsum s (fun k _ => hf0 k)
    _ = w^3 + (∑' k, g k) * (1+w^2) := hf.tsum_eq
    _ ≤ w^3 + A * (1+w^2) := add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) _
    _ ≤ (w+A)^3 := power_rise w A ((sq_nonneg _).trans hw) hA
    _ = V A (n+1) z := by unfold w V; rw [Nat.cast_succ]; ring

end
end Levy391
end

section
open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391
noncomputable section

/-- The new denominator after a positive digit, indexed from zero. -/
def nextQ (a b : ℝ) (k : ℕ) := ((k:ℝ)+1)*b + a
/-- Four times the denominator cutoff squared, times the cylinder probability. -/
def W (T a b : ℝ) := 4*T^2/(b*(b+a))
def Z (h : ℝ → ℝ) (r : ℕ) (a b : ℝ) := log b - C * r + h (a/b)
def penalty (a b : ℝ) (r : ℕ) (z : ℕ × ℕ) :=
  (log ((z.2:ℝ) * b + z.1 * a) - C * ((r:ℝ) + (cfTail z.1 z.2).length))^6

lemma ratioMem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    a / b ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hb).mpr hab⟩

lemma nextGe {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (k : ℕ) : b + a ≤ nextQ a b k := by
  unfold nextQ
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hb.le]

lemma Znext (h : ℝ → ℝ) (r : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (k : ℕ) :
    Z h (r+1) b (nextQ a b k) = Z h r a b + step h C (a/b) k := by
  have he : nextQ a b k = ((k:ℝ)+1+a/b)*b := by
    unfold nextQ
    field_simp
  unfold Z step F
  rw [he, log_mul (by positivity) hb.ne', Nat.cast_succ,
    show b / (((k:ℝ)+1+a/b)*b) = 1 / ((k:ℝ)+1+a/b) by field_simp]
  ring

lemma Wge {T a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (ht : b ≤ T) :
    2 ≤ W T a b := by
  unfold W
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hab hb.le, sq_le_sq' (by linarith : -T ≤ b) ht]

lemma Wnext {T a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (k : ℕ) :
    W T b (nextQ a b k) = W T a b * p k (a/b) := by
  have hn : 0 < nextQ a b k := by unfold nextQ; positivity
  have he : (k:ℝ)+1+a/b = nextQ a b k / b := by
    unfold nextQ
    field_simp
  unfold W p
  rw [he]
  field_simp

lemma pHalf (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : p k x ≤ 1/2 := by
  unfold p
  have hx' : 1+x ≤ (k:ℝ)+1+x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  rw [one_mul]
  apply mul_le_mul hx' (by linarith) (by norm_num) (by positivity)

lemma Wdecay {T a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (k : ℕ) :
    W T b (nextQ a b k) ≤ W T a b * (1/2) := by
  rw [Wnext ha hb]
  exact mul_le_mul_of_nonneg_left (pHalf _ (by positivity)) (by unfold W; positivity)

/-- This slack pays for the empty word when the remaining tree is summed. -/
lemma Wreserve {T a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (k : ℕ) :
    W T b (nextQ a b k) - 1 ≤ (W T a b - 2) * p k (a/b) := by
  rw [Wnext ha hb]
  linarith [pHalf k (show 0 ≤ a/b by positivity)]

def dig (z : ℕ × ℕ) : ℕ := z.2 / z.1 - 1
def rest (z : ℕ × ℕ) : ℕ × ℕ := (z.2 % z.1, z.1)

lemma splitEq {z : ℕ × ℕ} {k : ℕ} (hu : z.1 ≠ 0) (hlt : z.1 < z.2) (hd : dig z = k) :
    z.2 % z.1 + z.1 * (k+1) = z.2 := by
  have hd' := Nat.div_pos hlt.le (Nat.pos_of_ne_zero hu)
  unfold dig at hd
  rw [show k+1 = z.2 / z.1 by omega, Nat.mod_add_div]

lemma denEq {z : ℕ × ℕ} {k : ℕ} (hu : z.1 ≠ 0) (hlt : z.1 < z.2) (hd : dig z = k)
    (a b : ℝ) :
    ((rest z).2:ℝ) * nextQ a b k + (rest z).1 * b = (z.2:ℝ) * b + z.1 * a := by
  have he : ((z.2 % z.1:ℕ):ℝ) + z.1 * ((k:ℝ)+1) = z.2 := by
    exact_mod_cast splitEq hu hlt hd
  simp only [rest, nextQ]
  linear_combination b * he

lemma penaltyEq {z : ℕ × ℕ} {k : ℕ} (hu : z.1 ≠ 0) (hlt : z.1 < z.2) (hd : dig z = k)
    (a b : ℝ) (r : ℕ) :
    penalty a b r z = penalty b (nextQ a b k) (r+1) (rest z) := by
  unfold penalty
  rw [denEq hu hlt hd, cfTail, dif_neg hu, List.length_cons]
  simp only [rest, Nat.cast_add, Nat.cast_one]
  ring
end
end Levy391
end

section
open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391
noncomputable section

def Budget (s : Finset (ℕ × ℕ)) (T a b : ℝ) : Prop :=
  ∀ z ∈ s, z.1 < z.2 ∧ z.1.Coprime z.2 ∧ (z.2:ℝ)*b + z.1*a ≤ T

def ValidDigit (s : Finset (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∀ z ∈ s, z.1 ≠ 0 ∧ dig z = k

/-- Split the cost into a possible terminating input and nonempty digit fibers. -/
lemma endCost (T a b : ℝ) (r : ℕ) (s : Finset (ℕ × ℕ)) (hs : Budget s T a b) :
    (∑ z ∈ s with z.1 = 0, penalty a b r z) ≤ (log b - C * r)^6 := by
  have ht : s.filter (fun z => z.1 = 0) ⊆ ({(0,1)} : Finset (ℕ × ℕ)) := by
    rintro ⟨u,v⟩ hz
    obtain ⟨hz, hu⟩ := Finset.mem_filter.mp hz
    have he : u.Coprime v := (hs _ hz).2.1
    change u = 0 at hu
    subst u
    have hv := (Nat.coprime_zero_left _).mp he
    simp [hv]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ht
    (f := penalty a b r) (by intros; unfold penalty; positivity)).trans_eq ?_
  rw [Finset.sum_singleton]
  simp [penalty, cfTail]

lemma nodeShift {s : Finset (ℕ × ℕ)} {T a b : ℝ} {k : ℕ} (hs : Budget s T a b)
    (he : ValidDigit s k) (r : ℕ) :
    Budget (s.image rest) T b (nextQ a b k) ∧
    (∑ z ∈ s, penalty a b r z) =
      ∑ z ∈ s.image rest, penalty b (nextQ a b k) (r+1) z := by
  constructor
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hgt,hcop,ht⟩ := hs z hz
    obtain ⟨hz1,hd⟩ := he z hz
    refine ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hz1), ?_, (denEq hz1 hgt hd a b).trans_le ht⟩
    change Nat.gcd (z.2 % z.1) z.1 = 1
    rw [← Nat.gcd_rec]
    exact hcop
  · have hi : Set.InjOn rest ↑s := by
      intro z hz w hw heq
      have hfst : z.1 = w.1 := congrArg Prod.snd heq
      have hsnd : z.2 % z.1 = w.2 % w.1 := congrArg Prod.fst heq
      apply Prod.ext hfst
      calc
        z.2 = z.2 % z.1 + z.1 * (k+1) := (splitEq (he z hz).1 (hs z hz).1 (he z hz).2).symm
        _ = w.2 % w.1 + w.1 * (k+1) := by rw [hsnd,hfst]
        _ = w.2 := splitEq (he w hw).1 (hs w hw).1 (he w hw).2
    rw [Finset.sum_image hi]
    exact Finset.sum_congr rfl fun z hz => penaltyEq (he z hz).1 (hs z hz).1 (he z hz).2 a b r

lemma childValid {s : Finset (ℕ × ℕ)} {T a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hs : Budget s T a b) (hne : s.Nonempty) : b ≤ T := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨hgt,_,ht⟩ := hs z hz
  have hv : 1 ≤ (z.2:ℝ) := by exact_mod_cast (show 1 ≤ z.2 by omega)
  exact le_trans (le_mul_of_one_le_left hb.le hv) ((le_add_of_nonneg_right (by positivity)).trans ht)

lemma Vnonneg {A : ℝ} (hA : 1 ≤ A) (n : ℕ) (z : ℝ) : 0 ≤ V A n z := by
  have h0 : 0 ≤ A := by linarith
  unfold V
  positivity

lemma leafV (t u A B : ℝ) (hA : 1 ≤ A) (hu : |u| ≤ B) (n : ℕ) :
    t^6 ≤ (2+2*B^2)^3 * V A (n+1) (t+u) := by
  have hu2 : u^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have ht : t^2 ≤ 2*(t+u)^2 + 2*B^2 := by nlinarith [sq_nonneg (t+2*u)]
  have hv : 1 ≤ A * ((n+1:ℕ):ℝ) :=
    by
      have ho : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
      nlinarith
  unfold V
  rw [show t^6 = (t^2)^3 by ring, ← mul_pow]
  apply pow_le_pow_left₀ (sq_nonneg _) _ 3
  exact ht.trans (by
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg B), mul_nonneg (sq_nonneg B) (sq_nonneg (t+u))])

/-- A uniform bound pays for stopping at the current node. -/
lemma leafBound (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc 0 1)) (A : ℝ) (hA : 1 ≤ A) :
    ∃ J : ℝ, 0 < J ∧ ∀ (a b : ℝ), 0 ≤ a → 0 < b → a ≤ b → ∀ (r n : ℕ),
      (log b - C * r)^6 ≤ J * V A (n+1) (Z h r a b) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine ⟨(2+2*B^2)^3, by positivity, ?_⟩
  intro a b ha hb hab r n
  apply leafV _ _ _ _ hA
  simpa [Real.norm_eq_abs] using hB _ (ratioMem ha hb hab)

end
end Levy391
end

section
open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391
noncomputable section

/-- A logarithmic depth suffices to exhaust the denominator budget.
The extra unit in n+1 is included in the same estimate. -/
private lemma rootCeil391 (T : ℝ) (hT : 2 ≤ T) :
    ∃ n : ℕ, W T 0 1 ≤ (2:ℝ)^n ∧
      ((n+1:ℕ):ℝ) ≤ 6 * (Real.log T / Real.log 2) := by
  have hl2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hT
  have hlt : 0 < Real.log T := hl2.trans_le hlog
  have hT0 : 0 < T := by linarith
  let r := 4 * Real.log T / Real.log 2
  let n := ⌈r⌉₊
  refine ⟨n, ?_, ?_⟩
  · have hceil : 4 * Real.log T ≤ (n:ℝ) * Real.log 2 :=
      (div_le_iff₀ hl2).mp (Nat.le_ceil r)
    unfold W
    simp only [add_zero, mul_one, div_one]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    norm_num
    linarith only [h4, hlog, hceil]
  · have hceil : (n:ℝ) < r+1 := Nat.ceil_lt_add_one (by unfold r; positivity)
    have hratio : 1 ≤ Real.log T / Real.log 2 := (one_le_div hl2).mpr hlog
    rw [Nat.cast_succ]
    unfold r at hceil
    rw [mul_div_assoc] at hceil
    linarith only [hratio,hceil]

private lemma rootPenalty391 (T : ℕ) :
    (∑ z ∈ primitivePairs T, penalty 0 1 0 z) =
      C^6 * ∑ z ∈ primitivePairs T,
        ((↑(cfTail z.1 z.2).length : ℝ) - (1/C) * Real.log z.2)^6 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [penalty, mul_zero, mul_one, add_zero, Nat.cast_zero, zero_add, ← mul_pow]
  rw [show C * ((↑(cfTail z.1 z.2).length : ℝ) - 1 / C * Real.log z.2) =
    -(Real.log z.2 - C * (cfTail z.1 z.2).length) by
      have hC := Cpos
      field_simp
      ring]
  ring

/-- Bound the sixth moment of the Euclidean algorithm on all primitive
pairs by applying the finite tree estimate at its root. -/
theorem rootEst (h : ℝ → ℝ) (A J : ℝ) (hA : 1 ≤ A) (hJ : 0 < J)
    (tree : ∀ (T n : ℕ), 2 ≤ T → W T 0 1 ≤ (2:ℝ)^n →
      (∑ z ∈ primitivePairs T, penalty 0 1 0 z) ≤ J * (W T 0 1 - 1) * V A (n+1) (Z h 0 0 1)) :
    Morris := by
  have hA0 : 0 < A := by linarith
  have hl2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hC := Cpos
  let B := ((h 0)^2 + 6*A) / Real.log 2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨4 * J * B^3 / C^6, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with T hT
  have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hT'
  obtain ⟨n,hn,hN⟩ := rootCeil391 T hT'
  have hV : V A (n+1) (Z h 0 0 1) ≤ (B * Real.log T)^3 := by
    simp only [V, Z, Real.log_one, Nat.cast_zero, mul_zero, sub_zero, zero_add, zero_div]
    apply pow_le_pow_left₀ (by positivity)
    have hratio : 1 ≤ Real.log T / Real.log 2 := (one_le_div hl2).mpr hlog
    calc
      _ ≤ (h 0)^2 * (Real.log T / Real.log 2) + A * (6 * (Real.log T / Real.log 2)) :=
        add_le_add (le_mul_of_one_le_right (sq_nonneg _) hratio)
          (mul_le_mul_of_nonneg_left hN hA0.le)
      _ = _ := by unfold B; ring
  have hu := tree T n hT hn
  rw [rootPenalty391 T] at hu
  apply le_of_mul_le_mul_left _ (pow_pos hC 6)
  refine hu.trans ?_
  calc
    _ ≤ J * (4*(T:ℝ)^2) * (B * Real.log T)^3 := by
      have hw : W T 0 1 - 1 ≤ 4*(T:ℝ)^2 := by
        simp only [W, add_zero, mul_one, div_one]
        linarith
      apply mul_le_mul (mul_le_mul_of_nonneg_left hw hJ.le) hV _ (by positivity)
      unfold V
      positivity
    _ = _ := by field_simp

end
end Levy391
end

section
open OMA.S_oeis_a391907 Real Filter Topology
namespace Levy391
noncomputable section

/-- A finite family of coprime tails has a total cost bounded by one potential.
The depth parameter counts how many more times the weight can halve. -/
def TreeBound (T : ℝ) (h : ℝ → ℝ) (A J : ℝ) (n : ℕ) : Prop :=
  ∀ (a b : ℝ) (r : ℕ) (s : Finset (ℕ × ℕ)), 0 ≤ a → 0 < b → a ≤ b → b ≤ T →
    W T a b ≤ (2:ℝ)^n → Budget s T a b →
    (∑ z ∈ s, penalty a b r z) ≤ J * (W T a b - 1) * V A (n+1) (Z h r a b)

lemma fiberCost {T : ℝ} {h : ℝ → ℝ} {A J : ℝ} {n : ℕ} (hJ : 0 < J)
    (hA : 1 ≤ A) (ih : TreeBound T h A J n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (ht : b ≤ T)
    (hw : W T a b ≤ (2:ℝ)^(n+1)) (r : ℕ)
    (s : Finset (ℕ × ℕ)) (hs : Budget s T a b) (k : ℕ) (he : ValidDigit s k) :
    (∑ z ∈ s, penalty a b r z) ≤ J * (W T a b - 2) *
      (p k (a/b) * V A (n+1) (Z h r a b + step h C (a/b) k)) := by
  have hw0 := Wge ha hb hab ht
  have hv := Vnonneg hA (n+1) (Z h r a b + step h C (a/b) k)
  rcases s.eq_empty_or_nonempty with hzero | hne
  · rw [hzero, Finset.sum_empty]
    have hl : 0 ≤ W T a b - 2 := by linarith
    have hp := pNonneg _ (ratioMem ha hb hab) k
    positivity
  obtain ⟨hs',eq⟩ := nodeShift hs he r
  have hi : b ≤ nextQ a b k := by linarith [nextGe ha hb k]
  have hi' := hb.trans_le hi
  have hwt : W T b (nextQ a b k) ≤ (2:ℝ)^n := by
    rw [pow_succ] at hw
    linarith [Wdecay (T := T) ha hb k]
  have htn := childValid hb.le hi' hs' (hne.image rest)
  rw [eq]
  apply (ih b _ (r+1) _ hb.le hi' hi htn hwt hs').trans
  rw [Znext h r ha hb]
  calc
    _ ≤ J * ((W T a b - 2) * p k (a/b)) * V A (n+1) (Z h r a b + step h C (a/b) k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Wreserve ha hb k) hJ.le) hv
    _ = _ := by ring

lemma treeBoundAll {h : ℝ → ℝ} {A J : ℝ} (hJ : 0 < J) (hA : 1 ≤ A)
    (hleaf : ∀ (a b : ℝ), 0 ≤ a → 0 < b → a ≤ b → ∀ (r n : ℕ),
      (log b - C * r)^6 ≤ J * V A (n+1) (Z h r a b))
    (hstep : ∀ (x : ℝ), x ∈ Set.Icc 0 1 → ∀ (n : ℕ) (z : ℝ) (s : Finset ℕ),
      (∑ k ∈ s, p k x * V A n (z + step h C x k)) ≤ V A (n+1) z)
    (T : ℝ) (n : ℕ) : TreeBound T h A J n := by
  induction n with
  | zero =>
    intro a b r s ha hb hab ht hw _
    rw [pow_zero] at hw
    linarith [Wge ha hb hab ht]
  | succ n ih =>
    intro a b r s ha hb hab ht hw hs
    let t := s.filter (fun z => z.1 ≠ 0)
    let d := t.image dig
    let cost := penalty a b r
    have hmap : ∀ i ∈ t, dig i ∈ d := fun i hi => Finset.mem_image_of_mem dig hi
    have hf : (∑ z ∈ t, cost z) ≤ J * (W T a b - 2) * V A (n+1+1) (Z h r a b) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      have hw' : 0 ≤ W T a b - 2 := by linarith [Wge ha hb hab ht]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (hstep _ (ratioMem ha hb hab) (n+1) (Z h r a b) d)
        (show 0 ≤ J * (W T a b - 2) by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      refine fiberCost hJ hA ih ha hb hab ht hw r _ ?_ k ?_
      · exact fun z hz => hs z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      · exact fun z hz => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2,
          (Finset.mem_filter.mp hz).2⟩
    have he := (endCost T a b r s hs).trans (hleaf a b ha hb hab r (n+1))
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z => z.1 = 0)]
    refine (add_le_add he hf).trans_eq ?_
    ring

theorem morrisFromCentered (h : ℝ → ℝ) (hh : ContinuousOn h (Set.Icc 0 1))
    (hc : Centered h C) : Morris := by
  obtain ⟨A,hA,hstep⟩ := powerBound h hh hc
  obtain ⟨J,hJ,hleaf⟩ := leafBound h hh A hA
  apply rootEst h A J hA hJ
  intro T n hT hw
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  apply treeBoundAll hJ hA hleaf hstep T n 0 1 0 _ le_rfl zero_lt_one zero_le_one ht hw
  intro z hz
  simp only [primitivePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff] at hz
  exact ⟨hz.2.2.1,hz.2.2.2,by simpa using (Nat.cast_le (α := ℝ)).mpr hz.1.2⟩

end
end Levy391
end

theorem Levy391.provedMoment : Levy391.Morris := by
  obtain ⟨h, D, hh, hc⟩ := Levy391.corrector
  have he := Levy391.identifyD h D hh hc
  subst D
  exact Levy391.morrisFromCentered h hh hc

theorem OMA.solution : type_of% @OMA.S_oeis_a391907.main :=
  Levy391.of_sixth_moment Levy391.provedMoment
