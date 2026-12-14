import OMAStatements.S_arxiv_2401_10743

open Real Finset

-- Proof of Conjecture 8 of arXiv:2401.10743: eventual attainment of sharpBound n k R
-- at a finite R > 1 for every dimension n >= 2 and all sufficiently large k.
--
-- Strategy:
-- 1. Characterize sharpBound n k R <= v via counting Dirichlet and Neumann branch values <= v.
--    This immediately yields 1-Lipschitz dependence on branch values, continuity on (1, +inf),
--    and explicit upper bounds on (1, a] and [b, +inf) whenever sharpBound n k R0 exceeds the
--    R -> +inf limit L = J + (n - 2), reducing attainment to Extreme Value Theorem on [a, b].
-- 2. For m = n - 1 >= 1, choose c = 3 * m, q = exp (-2 * c), d = 2 * q + 4 * c * q ^ 2,
--    b = 2 * q - 2 * c * q ^ 2, alpha = 1 - d, beta = 1 + b. Elementary exponential bounds
--    give alpha * coth (c * alpha) > 1, beta * tanh (c * beta) > 1, and alpha ^ m + beta ^ m < 2.
-- 3. For large level J and R0 = exp (c / J), every Dirichlet branch with j >= alpha * J and
--    every Neumann branch with j >= beta * J strictly exceeds L = J + (n - 2).
-- 4. By the hockey-stick identity, the cumulative multiplicity M(n, N) satisfies
--    2 * (N - 1)^m <= M(n, N) * m! <= 2 * (N + m)^m, so alpha^m + beta^m < 2 implies
--    M(n, ceil (alpha * J)) + M(n, ceil (beta * J)) < 2 * M(n, J) <= k for all large J,
--    whence sharpBound n k R0 > J + (n - 2).

namespace OMA.Arxiv240110743

open OMA.S_arxiv_2401_10743 Real Finset

/-! ### Section 1: Multiplicity sums and order-statistic characterization -/

private def ms (n N : ℕ) : ℕ :=
  ∑ j ∈ range N, harmonicMultiplicity n j

private lemma harmonicMultiplicity_pos {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    1 ≤ harmonicMultiplicity n j := by
  unfold harmonicMultiplicity
  have hle : j ≤ n + j - 2 := by omega
  have hpos : 0 < (n + j - 2).choose j := Nat.choose_pos hle
  omega

private lemma le_multSum {n : ℕ} (hn : 2 ≤ n) (N : ℕ) : N ≤ ms n N := by
  unfold ms
  calc N = ∑ _j ∈ range N, 1 := by simp
    _ ≤ ∑ j ∈ range N, harmonicMultiplicity n j :=
      sum_le_sum fun j _ => harmonicMultiplicity_pos hn j

private lemma multSum_eq {n : ℕ} (hn : 2 ≤ n) :
    ∀ N : ℕ, 1 ≤ N →
      ms n N = (N + (n - 1) - 1).choose (n - 1) +
        if N = 1 then 0 else (N + (n - 1) - 2).choose (n - 1) := by
  intro N hN
  set m := n - 1 with hm_def
  have hm : 1 ≤ m := by omega
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [ms, sum_range_one, harmonicMultiplicity, ↓reduceIte, add_zero]
    have h2 : 1 + m - 1 = m := by omega
    rw [h2, Nat.choose_zero_right, Nat.choose_self]
  | succ N hN ih =>
    unfold ms at ih ⊢
    rw [sum_range_succ, ih]
    unfold harmonicMultiplicity
    have hN0 : N ≠ 0 := by omega
    have hN1 : N + 1 ≠ 1 := by omega
    simp only [hN0, hN1, ↓reduceIte]
    have hsym1 : (n + N - 2).choose N = (N + m - 1).choose (m - 1) := by
      have heq : n + N - 2 = N + m - 1 := by omega
      rw [heq, ← Nat.choose_symm (by omega : N ≤ N + m - 1)]
      congr 1; omega
    have hpas1 : (N + m - 1).choose m + (n + N - 2).choose N = (N + 1 + m - 1).choose m := by
      rw [hsym1]
      have h := Nat.choose_succ_succ (N + m - 1) (m - 1)
      have heq1 : (N + m - 1).succ = N + 1 + m - 1 := by omega
      have heq2 : (m - 1).succ = m := by omega
      rw [heq1, heq2] at h
      omega
    by_cases hNeq1 : N = 1
    · subst hNeq1
      simp only [↓reduceIte, add_zero]
      have hsym2 : (n + 1 - 3).choose (1 - 1) = (1 + 1 + m - 2).choose m := by
        have h0 : 1 - 1 = 0 := rfl
        have h2 : 1 + 1 + m - 2 = m := by omega
        rw [h0, h2, Nat.choose_zero_right, Nat.choose_self]
      omega
    · simp only [hNeq1, ↓reduceIte]
      have hsym2 : (n + N - 3).choose (N - 1) = (N + m - 2).choose (m - 1) := by
        have heq : n + N - 3 = N + m - 2 := by omega
        rw [heq, ← Nat.choose_symm (by omega : N - 1 ≤ N + m - 2)]
        congr 1; omega
      have hpas2 : (N + m - 2).choose m + (n + N - 3).choose (N - 1) = (N + 1 + m - 2).choose m := by
        rw [hsym2]
        have h := Nat.choose_succ_succ (N + m - 2) (m - 1)
        have heq1 : (N + m - 2).succ = N + 1 + m - 2 := by omega
        have heq2 : (m - 1).succ = m := by omega
        rw [heq1, heq2] at h
        omega
      omega

private lemma choose_mul_factorial_bounds (a m : ℕ) :
    (a + 1) ^ m ≤ (a + m).choose m * m.factorial ∧
    (a + m).choose m * m.factorial ≤ (a + m) ^ m := by
  have hdesc : (a + m).choose m * m.factorial = (a + m).descFactorial m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  rw [hdesc, Nat.descFactorial_eq_prod_range]
  constructor
  · calc (a + 1) ^ m = ∏ _i ∈ range m, (a + 1) := by simp
      _ ≤ ∏ i ∈ range m, (a + m - i) := by
        refine prod_le_prod' fun i hi => ?_
        rw [mem_range] at hi
        omega
  · calc ∏ i ∈ range m, (a + m - i)
        ≤ ∏ _i ∈ range m, (a + m) := by
          refine prod_le_prod' fun i _ => Nat.sub_le _ _
      _ = (a + m) ^ m := by simp

private lemma multSum_upper_bound {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    ((ms n N : ℝ) * ((n - 1).factorial : ℝ)) ≤ 2 * ((N + (n - 1) : ℕ) : ℝ) ^ (n - 1) := by
  set m := n - 1
  have hm : 1 ≤ m := by omega
  by_cases hN0 : N = 0
  · subst hN0
    simp only [ms, range_zero, sum_empty, Nat.cast_zero, zero_mul]
    positivity
  · have hN1 : 1 ≤ N := by omega
    have hnat : ms n N * m.factorial ≤ 2 * (N + m) ^ m := by
      rw [multSum_eq hn N hN1]
      change ((N + m - 1).choose m + if N = 1 then 0 else (N + m - 2).choose m) * m.factorial ≤ _
      have h1 : (N + m - 1).choose m * m.factorial ≤ (N + m) ^ m := by
        have heq : N + m - 1 = (N - 1) + m := by omega
        rw [heq]
        calc ((N - 1) + m).choose m * m.factorial
            ≤ ((N - 1) + m) ^ m := (choose_mul_factorial_bounds (N - 1) m).2
          _ ≤ (N + m) ^ m := Nat.pow_le_pow_left (by omega) m
      by_cases hNeq1 : N = 1
      · subst hNeq1
        simp only [↓reduceIte, add_zero] at h1 ⊢
        omega
      · simp only [hNeq1, ↓reduceIte, add_mul]
        have h2 : (N + m - 2).choose m * m.factorial ≤ (N + m) ^ m := by
          have heq : N + m - 2 = (N - 2) + m := by omega
          rw [heq]
          calc ((N - 2) + m).choose m * m.factorial
              ≤ ((N - 2) + m) ^ m := (choose_mul_factorial_bounds (N - 2) m).2
            _ ≤ (N + m) ^ m := Nat.pow_le_pow_left (by omega) m
        omega
    exact_mod_cast hnat

private lemma multSum_lower_bound {n : ℕ} (hn : 2 ≤ n) {N : ℕ} (hN : 2 ≤ N) :
    2 * ((N - 1 : ℕ) : ℝ) ^ (n - 1) ≤ ((ms n N : ℝ) * ((n - 1).factorial : ℝ)) := by
  set m := n - 1
  have hnat : 2 * (N - 1) ^ m ≤ ms n N * m.factorial := by
    rw [multSum_eq hn N (by omega)]
    change _ ≤ ((N + m - 1).choose m + if N = 1 then 0 else (N + m - 2).choose m) * m.factorial
    have hN1 : N ≠ 1 := by omega
    simp only [hN1, ↓reduceIte, add_mul]
    have h1 : (N - 1) ^ m ≤ (N + m - 1).choose m * m.factorial := by
      have heq : N + m - 1 = (N - 1) + m := by omega
      rw [heq]
      calc (N - 1) ^ m ≤ ((N - 1) + 1) ^ m := Nat.pow_le_pow_left (by omega) m
        _ ≤ ((N - 1) + m).choose m * m.factorial := (choose_mul_factorial_bounds (N - 1) m).1
    have h2 : (N - 1) ^ m ≤ (N + m - 2).choose m * m.factorial := by
      have heq : N + m - 2 = (N - 2) + m := by omega
      have heq2 : (N - 2) + 1 = N - 1 := by omega
      rw [heq, ← heq2]
      exact (choose_mul_factorial_bounds (N - 2) m).1
    omega
  exact_mod_cast hnat

/-! ### Order-statistic counting lemma -/

private lemma pairwise_getElem_le_iff {s : List ℝ} (hs : s.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < s.length) (v : ℝ) :
    s[k] ≤ v ↔ k + 1 ≤ s.countP (fun x => @decide (x ≤ v) (Classical.propDecidable _)) := by
  let p : ℝ → Bool := fun x => @decide (x ≤ v) (Classical.propDecidable _)
  change s[k] ≤ v ↔ k + 1 ≤ s.countP p
  have hp : ∀ x, p x = true ↔ x ≤ v := fun x => decide_eq_true_iff
  have hpair : ∀ i j (hi : i < s.length) (hj : j < s.length), i < j → s[i] ≤ s[j] := by
    intro i j hi hj hij
    exact (List.pairwise_iff_getElem.mp hs) i j hi hj hij
  constructor
  · intro hkv
    have hsplit : s = s.take (k + 1) ++ s.drop (k + 1) := (List.take_append_drop (k + 1) s).symm
    have hcount : s.countP p = (s.take (k + 1)).countP p + (s.drop (k + 1)).countP p := by
      conv_lhs => rw [hsplit]
      exact List.countP_append
    have htake_all : ∀ x ∈ s.take (k + 1), p x = true := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.getElem_take, hp]
      have hi_lt : i < k + 1 := by
        have := List.length_take_le (k + 1) s
        omega
      have hi_s : i < s.length := by omega
      by_cases hik : i = k
      · subst hik; exact hkv
      · exact le_trans (hpair i k hi_s hk (by omega)) hkv
    have htake_eq : (s.take (k + 1)).countP p = (s.take (k + 1)).length :=
      List.countP_eq_length.mpr htake_all
    have htake_len : (s.take (k + 1)).length = k + 1 := by
      rw [List.length_take]
      omega
    omega
  · intro hcnt
    by_contra hlt
    push Not at hlt
    have hsplit : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
    have hcount : s.countP p = (s.take k).countP p + (s.drop k).countP p := by
      conv_lhs => rw [hsplit]
      exact List.countP_append
    have hdrop_zero : (s.drop k).countP p = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.getElem_drop]
      have hki : k + i < s.length := by
        rw [List.length_drop] at hi
        omega
      intro htrue
      rw [hp] at htrue
      by_cases hi0 : i = 0
      · subst hi0; simp only [add_zero] at htrue; linarith
      · have := hpair k (k + i) hk hki (by omega)
        linarith
    have htake_le : (s.take k).countP p ≤ (s.take k).length := List.countP_le_length
    have htake_len : (s.take k).length = k := by
      rw [List.length_take]
      omega
    omega

private lemma mergeSort_getElem?_le_iff (l : List ℝ)
    (le : ℝ → ℝ → Bool) (hle : ∀ a b, le a b = true ↔ a ≤ b)
    {k : ℕ} (hk : k < l.length) (v : ℝ) :
    (l.mergeSort le)[k]?.getD 0 ≤ v ↔
      k + 1 ≤ l.countP (fun x => @decide (x ≤ v) (Classical.propDecidable _)) := by
  have hperm : (l.mergeSort le).Perm l := List.mergeSort_perm l le
  have hlen : (l.mergeSort le).length = l.length := hperm.length_eq
  have hk' : k < (l.mergeSort le).length := by omega
  have hget : (l.mergeSort le)[k]?.getD 0 = (l.mergeSort le)[k] := by
    rw [List.getElem?_eq_getElem hk', Option.getD_some]
  rw [hget]
  have hpair_le : (l.mergeSort le).Pairwise (fun a b => le a b = true) := by
    refine List.pairwise_mergeSort ?_ ?_ l
    · intro a b c hab hbc
      rw [hle] at hab hbc ⊢
      exact le_trans hab hbc
    · intro a b
      cases le_total a b with
      | inl h =>
        have h1 : le a b = true := (hle a b).mpr h
        simp [h1]
      | inr h =>
        have h1 : le b a = true := (hle b a).mpr h
        simp [h1]
  have hpair : (l.mergeSort le).Pairwise (· ≤ ·) :=
    hpair_le.imp fun h => (hle _ _).mp h
  rw [pairwise_getElem_le_iff hpair hk' v, hperm.countP_eq]

private noncomputable def bv (n k : ℕ) (R : ℝ) : List ℝ :=
  (List.range (k + 1)).flatMap fun j =>
    List.replicate (harmonicMultiplicity n j) (dirichletBranch n j R) ++
    List.replicate (harmonicMultiplicity n j) (neumannBranch n j R)

private lemma list_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, sum_range_succ, ih]

private lemma branchValues_length (n k : ℕ) (R : ℝ) :
    (bv n k R).length =
      ∑ j ∈ range (k + 1), (harmonicMultiplicity n j + harmonicMultiplicity n j) := by
  unfold bv
  rw [List.length_flatMap]
  have hfun : (fun j => (List.replicate (harmonicMultiplicity n j) (dirichletBranch n j R) ++
      List.replicate (harmonicMultiplicity n j) (neumannBranch n j R)).length) =
      (fun j => harmonicMultiplicity n j + harmonicMultiplicity n j) := by
    funext j
    simp [List.length_append, List.length_replicate]
  rw [hfun, list_sum_map_range]

private lemma lt_branchValues_length {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (R : ℝ) :
    k < (bv n k R).length := by
  rw [branchValues_length]
  have hge : 2 * (k + 1) ≤
      ∑ j ∈ range (k + 1), (harmonicMultiplicity n j + harmonicMultiplicity n j) := by
    calc 2 * (k + 1) = ∑ _j ∈ range (k + 1), 2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ range (k + 1), (harmonicMultiplicity n j + harmonicMultiplicity n j) := by
        refine sum_le_sum fun j _ => ?_
        have := harmonicMultiplicity_pos hn j
        omega
  omega

private lemma branchValues_countP (n k : ℕ) (R : ℝ) (p : ℝ → Bool) :
    (bv n k R).countP p =
      ∑ j ∈ range (k + 1),
        ((if p (dirichletBranch n j R) = true then harmonicMultiplicity n j else 0) +
         (if p (neumannBranch n j R) = true then harmonicMultiplicity n j else 0)) := by
  unfold bv
  rw [List.countP_flatMap]
  have hfun : (List.countP p ∘ fun j => List.replicate (harmonicMultiplicity n j) (dirichletBranch n j R) ++
      List.replicate (harmonicMultiplicity n j) (neumannBranch n j R)) =
      (fun j => (if p (dirichletBranch n j R) = true then harmonicMultiplicity n j else 0) +
        (if p (neumannBranch n j R) = true then harmonicMultiplicity n j else 0)) := by
    funext j
    simp only [Function.comp_apply, List.countP_append, List.countP_replicate]
  rw [hfun, list_sum_map_range]

private noncomputable def cl (n k : ℕ) (R v : ℝ) : ℕ :=
  ∑ j ∈ range (k + 1),
    ((if dirichletBranch n j R ≤ v then harmonicMultiplicity n j else 0) +
     (if neumannBranch n j R ≤ v then harmonicMultiplicity n j else 0))

private lemma sharpBound_le_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (R v : ℝ) :
    sharpBound n k R ≤ v ↔ k + 1 ≤ cl n k R v := by
  have hdef : sharpBound n k R =
      ((bv n k R).mergeSort
        (fun a b => @decide (a ≤ b) (Classical.propDecidable _)))[k]?.getD 0 := rfl
  rw [hdef]
  rw [mergeSort_getElem?_le_iff (bv n k R)
    (fun a b => @decide (a ≤ b) (Classical.propDecidable _))
    (fun a b => decide_eq_true_iff) (lt_branchValues_length hn k R) v]
  rw [branchValues_countP]
  unfold cl
  have hsum :
      (∑ j ∈ range (k + 1),
        ((if @decide (dirichletBranch n j R ≤ v) (Classical.propDecidable _) = true then
            harmonicMultiplicity n j else 0) +
         (if @decide (neumannBranch n j R ≤ v) (Classical.propDecidable _) = true then
            harmonicMultiplicity n j else 0))) =
      ∑ j ∈ range (k + 1),
        ((if dirichletBranch n j R ≤ v then harmonicMultiplicity n j else 0) +
         (if neumannBranch n j R ≤ v then harmonicMultiplicity n j else 0)) := by
    refine sum_congr rfl fun j _ => ?_
    simp only [decide_eq_true_eq]
  rw [hsum]

private lemma lt_sharpBound_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (R v : ℝ) :
    v < sharpBound n k R ↔ cl n k R v ≤ k := by
  rw [← not_le, sharpBound_le_iff hn]
  omega

private lemma sharpBound_abs_sub_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {R₁ R₂ ε : ℝ}
    (hclose : ∀ j ∈ range (k + 1),
      |dirichletBranch n j R₁ - dirichletBranch n j R₂| ≤ ε ∧
      |neumannBranch n j R₁ - neumannBranch n j R₂| ≤ ε) :
    |sharpBound n k R₁ - sharpBound n k R₂| ≤ ε := by
  have hdir : ∀ R₁ R₂,
      (∀ j ∈ range (k + 1),
        |dirichletBranch n j R₁ - dirichletBranch n j R₂| ≤ ε ∧
        |neumannBranch n j R₁ - neumannBranch n j R₂| ≤ ε) →
      sharpBound n k R₁ ≤ sharpBound n k R₂ + ε := by
    intro A B hAB
    rw [sharpBound_le_iff hn]
    have hB : k + 1 ≤ cl n k B (sharpBound n k B) :=
      (sharpBound_le_iff hn k B (sharpBound n k B)).mp le_rfl
    refine le_trans hB ?_
    unfold cl
    refine sum_le_sum fun j hj => ?_
    rcases hAB j hj with ⟨hD, hN⟩
    have hD' : dirichletBranch n j A - dirichletBranch n j B ≤ ε := (abs_le.mp hD).2
    have hN' : neumannBranch n j A - neumannBranch n j B ≤ ε := (abs_le.mp hN).2
    have h1 : (if dirichletBranch n j B ≤ sharpBound n k B then harmonicMultiplicity n j else 0) ≤
        (if dirichletBranch n j A ≤ sharpBound n k B + ε then harmonicMultiplicity n j else 0) := by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith)
      · exact Nat.zero_le _
      · exact le_rfl
    have h2 : (if neumannBranch n j B ≤ sharpBound n k B then harmonicMultiplicity n j else 0) ≤
        (if neumannBranch n j A ≤ sharpBound n k B + ε then harmonicMultiplicity n j else 0) := by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith)
      · exact Nat.zero_le _
      · exact le_rfl
    exact add_le_add h1 h2
  rw [abs_le]
  constructor
  · have hsym : ∀ j ∈ range (k + 1),
        |dirichletBranch n j R₂ - dirichletBranch n j R₁| ≤ ε ∧
        |neumannBranch n j R₂ - neumannBranch n j R₁| ≤ ε := by
      intro j hj
      rcases hclose j hj with ⟨hD, hN⟩
      rw [abs_sub_comm] at hD hN
      exact ⟨hD, hN⟩
    have := hdir R₂ R₁ hsym
    linarith
  · have := hdir R₁ R₂ hclose
    linarith

/-! ### Section 2: Continuity and endpoint bounds for sharpBound -/

private lemma dirichletBranch_continuousOn {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    ContinuousOn (dirichletBranch n j) (Set.Ioi 1) := by
  unfold dirichletBranch
  split_ifs with h
  · refine ContinuousOn.inv₀ ?_ ?_
    · exact continuousOn_log.mono fun R hR => ne_of_gt (lt_trans zero_lt_one hR)
    · intro R hR
      exact ne_of_gt (log_pos hR)
  · have he : 1 ≤ 2 * j + (n - 2) := by omega
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuousOn_const.mul (continuousOn_pow _)).add continuousOn_const
    · exact (continuousOn_pow _).sub continuousOn_const
    · intro R hR
      have hp : 1 < R ^ (2 * j + (n - 2)) := one_lt_pow₀ hR (by omega)
      linarith

private lemma neumannBranch_continuousOn (n j : ℕ) :
    ContinuousOn (neumannBranch n j) (Set.Ioi 1) := by
  unfold neumannBranch
  split_ifs with h
  · exact continuousOn_const
  · refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const.mul ((continuousOn_pow _).sub continuousOn_const)
    · exact (continuousOn_const.mul (continuousOn_pow _)).add continuousOn_const
    · intro R hR
      have hp : 0 < R ^ (2 * j + (n - 2)) := pow_pos (lt_trans zero_lt_one hR) _
      have hj : (0 : ℝ) < (j : ℝ) := by positivity
      have ha : (0 : ℝ) < ((j + (n - 2) : ℕ) : ℝ) := by positivity
      nlinarith

private lemma continuousOn_sharpBound {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ContinuousOn (sharpBound n k) (Set.Ioi 1) := by
  rw [Metric.continuousOn_iff]
  intro R hR ε hε
  have hD : ∀ j ∈ range (k + 1), ∃ δ > 0, ∀ R' ∈ Set.Ioi (1 : ℝ),
      dist R' R < δ → dist (dirichletBranch n j R') (dirichletBranch n j R) < ε / 2 := by
    intro j _
    exact Metric.continuousOn_iff.mp (dirichletBranch_continuousOn hn j) R hR (ε / 2) (by linarith)
  have hN : ∀ j ∈ range (k + 1), ∃ δ > 0, ∀ R' ∈ Set.Ioi (1 : ℝ),
      dist R' R < δ → dist (neumannBranch n j R') (neumannBranch n j R) < ε / 2 := by
    intro j _
    exact Metric.continuousOn_iff.mp (neumannBranch_continuousOn n j) R hR (ε / 2) (by linarith)
  have hall : ∀ j ∈ range (k + 1), ∃ δ > 0, ∀ R' ∈ Set.Ioi (1 : ℝ),
      dist R' R < δ →
      |dirichletBranch n j R' - dirichletBranch n j R| ≤ ε / 2 ∧
      |neumannBranch n j R' - neumannBranch n j R| ≤ ε / 2 := by
    intro j hj
    rcases hD j hj with ⟨δ₁, hδ₁, h1⟩
    rcases hN j hj with ⟨δ₂, hδ₂, h2⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun R' hR' hdist => ?_⟩
    constructor
    · exact le_of_lt (by simpa [dist_eq] using h1 R' hR' (lt_of_lt_of_le hdist (min_le_left _ _)))
    · exact le_of_lt (by simpa [dist_eq] using h2 R' hR' (lt_of_lt_of_le hdist (min_le_right _ _)))
  choose δf hδf_pos hδf using hall
  have hne : (range (k + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ k)⟩
  let δ := (range (k + 1)).inf' hne (fun j => if hj : j ∈ range (k + 1) then δf j hj else 1)
  have hδ_pos : 0 < δ := by
    rw [lt_inf'_iff]
    intro j hj
    simp only [hj, ↓reduceDIte]
    exact hδf_pos j hj
  refine ⟨δ, hδ_pos, fun R' hR' hdist => ?_⟩
  rw [dist_eq]
  have hclose : ∀ j ∈ range (k + 1),
      |dirichletBranch n j R' - dirichletBranch n j R| ≤ ε / 2 ∧
      |neumannBranch n j R' - neumannBranch n j R| ≤ ε / 2 := by
    intro j hj
    have hδle : δ ≤ δf j hj := by
      have h := inf'_le (f := fun j => if hj : j ∈ range (k + 1) then δf j hj else 1) hj
      rw [dif_pos hj] at h
      exact h
    exact hδf j hj R' hR' (lt_of_lt_of_le hdist hδle)
  have hle := sharpBound_abs_sub_le hn k hclose
  linarith

private lemma dirichletBranch_eq {n j : ℕ} (hn : 2 ≤ n) (hne : ¬ (n = 2 ∧ j = 0))
    {R : ℝ} (hR : 1 < R) :
    dirichletBranch n j R =
      ((j + (n - 2) : ℕ) : ℝ) + ((2 * j + (n - 2) : ℕ) : ℝ) / (R ^ (2 * j + (n - 2)) - 1) := by
  unfold dirichletBranch
  simp only [hne, ↓reduceIte]
  have he : 1 ≤ 2 * j + (n - 2) := by omega
  have hp : 1 < R ^ (2 * j + (n - 2)) := one_lt_pow₀ hR (by omega)
  have hden : R ^ (2 * j + (n - 2)) - 1 ≠ 0 := by linarith
  push_cast
  field_simp [hden]
  ring

private lemma dirichletBranch_gt {n : ℕ} (hn : 2 ≤ n) (j : ℕ) {R : ℝ} (hR : 1 < R) :
    ((j + (n - 2) : ℕ) : ℝ) < dirichletBranch n j R := by
  by_cases h : n = 2 ∧ j = 0
  · rcases h with ⟨rfl, rfl⟩
    unfold dirichletBranch
    simp only [and_self, ↓reduceIte, Nat.sub_self, add_zero, Nat.cast_zero]
    exact inv_pos.mpr (log_pos hR)
  · rw [dirichletBranch_eq hn h hR]
    have he : 1 ≤ 2 * j + (n - 2) := by omega
    have hp : 1 < R ^ (2 * j + (n - 2)) := one_lt_pow₀ hR (by omega)
    have hnum : (0 : ℝ) < ((2 * j + (n - 2) : ℕ) : ℝ) := by positivity
    have hdiv : 0 < ((2 * j + (n - 2) : ℕ) : ℝ) / (R ^ (2 * j + (n - 2)) - 1) :=
      div_pos hnum (by linarith)
    linarith

private lemma neumannBranch_le {n : ℕ} (hn : 2 ≤ n) (j : ℕ) {R : ℝ} (hR : 1 < R) :
    neumannBranch n j R ≤ ((j + (n - 2) : ℕ) : ℝ) := by
  unfold neumannBranch
  split_ifs with hj
  · positivity
  · have hp : 1 < R ^ (2 * j + (n - 2)) := one_lt_pow₀ hR (by omega)
    have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
    have hapos : (0 : ℝ) < ((j + (n - 2) : ℕ) : ℝ) := by positivity
    have hden : 0 < (j : ℝ) * R ^ (2 * j + (n - 2)) + ((j + (n - 2) : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hden]
    nlinarith

private lemma exists_le_near_one {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ a : ℝ, 1 < a ∧ ∀ R' : ℝ, 1 < R' → R' ≤ a → sharpBound n k R' ≤ v := by
  let M : ℝ := (k + n : ℕ)
  have hM : 0 < M := by positivity
  let e : ℕ := 2 * k + n
  have he : 1 ≤ e := by omega
  have htend : Filter.Tendsto (fun x : ℝ => M * (x ^ e - 1)) (nhds 1) (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => M * (x ^ e - 1)) (nhds 1) (nhds (M * ((1 : ℝ) ^ e - 1))) :=
      ((continuous_pow e).sub continuous_const).const_mul M |>.continuousAt.tendsto
    simpa using h1
  have hev := (Metric.tendsto_nhds_nhds.mp htend) v hv
  rcases hev with ⟨δ, hδ, hδ_prop⟩
  refine ⟨1 + δ / 2, by linarith, fun R' hR' hR'a => ?_⟩
  rw [sharpBound_le_iff hn]
  have hneu : ∀ j ∈ range (k + 1), neumannBranch n j R' ≤ v := by
    intro j hj
    rw [mem_range] at hj
    unfold neumannBranch
    split_ifs with hj0
    · exact le_of_lt hv
    · have hp1 : 1 < R' ^ (2 * j + (n - 2)) := one_lt_pow₀ hR' (by omega)
      have hpe : R' ^ (2 * j + (n - 2)) ≤ R' ^ e :=
        pow_le_pow_right₀ (le_of_lt hR') (by omega)
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have ha : ((j + (n - 2) : ℕ) : ℝ) ≤ M := by
        dsimp [M]
        exact_mod_cast (by omega : j + (n - 2) ≤ k + n)
      have hden_ge : (j : ℝ) ≤ (j : ℝ) * R' ^ (2 * j + (n - 2)) + ((j + (n - 2) : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) ≤ ((j + (n - 2) : ℕ) : ℝ) := by positivity
        nlinarith
      have hden_pos : 0 < (j : ℝ) * R' ^ (2 * j + (n - 2)) + ((j + (n - 2) : ℕ) : ℝ) := by linarith
      have hbound : (j : ℝ) * ((j + (n - 2) : ℕ) : ℝ) * (R' ^ (2 * j + (n - 2)) - 1) /
          ((j : ℝ) * R' ^ (2 * j + (n - 2)) + ((j + (n - 2) : ℕ) : ℝ)) ≤ M * (R' ^ e - 1) := by
        rw [div_le_iff₀ hden_pos]
        have hstep1 : ((j + (n - 2) : ℕ) : ℝ) * (R' ^ (2 * j + (n - 2)) - 1) ≤ M * (R' ^ e - 1) := by
          have hnn : 0 ≤ R' ^ (2 * j + (n - 2)) - 1 := by linarith
          nlinarith
        have hstep2 : 0 ≤ M * (R' ^ e - 1) := by
          have : 1 ≤ R' ^ e := one_le_pow₀ (le_of_lt hR')
          nlinarith
        nlinarith
      have hdist : dist R' 1 < δ := by
        rw [dist_eq, abs_of_pos (by linarith)]
        linarith
      have hlt := hδ_prop hdist
      rw [dist_eq, sub_zero] at hlt
      exact le_trans hbound (le_of_lt (lt_of_le_of_lt (le_abs_self _) hlt))
  calc k + 1 ≤ ms n (k + 1) := le_multSum hn (k + 1)
    _ = ∑ j ∈ range (k + 1), harmonicMultiplicity n j := rfl
    _ ≤ cl n k R' v := by
      unfold cl
      refine sum_le_sum fun j hj => ?_
      simp only [hneu j hj, ↓reduceIte]
      omega

private lemma exists_le_near_inf {n : ℕ} (hn : 2 ≤ n) {k J : ℕ}
    (hJk : J ≤ k) (hk_lt : k < 2 * ms n (J + 1))
    {v : ℝ} (hv : ((J + (n - 2) : ℕ) : ℝ) < v) :
    ∃ b : ℝ, 1 < b ∧ ∀ R' : ℝ, b ≤ R' → sharpBound n k R' ≤ v := by
  let ε : ℝ := v - ((J + (n - 2) : ℕ) : ℝ)
  have hε : 0 < ε := by linarith
  let b : ℝ := max (exp (1 / ε)) (1 + ((2 * J + n : ℕ) : ℝ) / ε) + 1
  have hb1 : 1 < b := by
    have h1 : 0 < exp (1 / ε) := exp_pos _
    have h2 : 1 ≤ 1 + ((2 * J + n : ℕ) : ℝ) / ε := by
      have : (0 : ℝ) ≤ ((2 * J + n : ℕ) : ℝ) / ε := by positivity
      linarith
    have : 1 ≤ max (exp (1 / ε)) (1 + ((2 * J + n : ℕ) : ℝ) / ε) := le_trans h2 (le_max_right _ _)
    linarith
  refine ⟨b, hb1, fun R' hR'b => ?_⟩
  have hR' : 1 < R' := lt_of_lt_of_le hb1 hR'b
  rw [sharpBound_le_iff hn]
  have hsub : range (J + 1) ⊆ range (k + 1) := range_mono (by omega)
  have hboth : ∀ j ∈ range (J + 1),
      dirichletBranch n j R' ≤ v ∧ neumannBranch n j R' ≤ v := by
    intro j hj
    rw [mem_range] at hj
    have hjJ : j ≤ J := by omega
    have hJcast : ((j + (n - 2) : ℕ) : ℝ) ≤ ((J + (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j + (n - 2) ≤ J + (n - 2))
    constructor
    · by_cases h20 : n = 2 ∧ j = 0
      · rcases h20 with ⟨rfl, rfl⟩
        unfold dirichletBranch
        simp only [and_self, ↓reduceIte]
        have hexp : exp (1 / ε) ≤ R' := by
          have : exp (1 / ε) ≤ max (exp (1 / ε)) (1 + ((2 * J + 2 : ℕ) : ℝ) / ε) := le_max_left _ _
          linarith
        have hlog : 1 / ε ≤ log R' := by
          have := log_le_log (exp_pos _) hexp
          rwa [log_exp] at this
        have hinv : (log R')⁻¹ ≤ ε := by
          have hlogpos : 0 < log R' := log_pos hR'
          rw [inv_le_comm₀ hlogpos hε]
          simpa [one_div] using hlog
        have hJnn : (0 : ℝ) ≤ ((J + (2 - 2) : ℕ) : ℝ) := by positivity
        linarith
      · rw [dirichletBranch_eq hn h20 hR']
        have he1 : 1 ≤ 2 * j + (n - 2) := by omega
        have hp_ge : R' ≤ R' ^ (2 * j + (n - 2)) := by
          calc R' = R' ^ 1 := (pow_one R').symm
            _ ≤ R' ^ (2 * j + (n - 2)) := pow_le_pow_right₀ (le_of_lt hR') he1
        have hnum_le : ((2 * j + (n - 2) : ℕ) : ℝ) ≤ ((2 * J + n : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * j + (n - 2) ≤ 2 * J + n)
        have hR'm1_ge : ((2 * J + n : ℕ) : ℝ) / ε ≤ R' - 1 := by
          have : 1 + ((2 * J + n : ℕ) : ℝ) / ε ≤
              max (exp (1 / ε)) (1 + ((2 * J + n : ℕ) : ℝ) / ε) := le_max_right _ _
          linarith
        have hden_pos : 0 < R' ^ (2 * j + (n - 2)) - 1 := by linarith
        have hdiv : ((2 * j + (n - 2) : ℕ) : ℝ) / (R' ^ (2 * j + (n - 2)) - 1) ≤ ε := by
          rw [div_le_iff₀ hden_pos]
          have h1 : ((2 * J + n : ℕ) : ℝ) ≤ ε * (R' - 1) := by
            have := (div_le_iff₀ hε).mp hR'm1_ge
            linarith
          nlinarith
        linarith
    · exact le_trans (neumannBranch_le hn j hR') (le_of_lt (lt_of_le_of_lt hJcast hv))
  calc k + 1 ≤ 2 * ms n (J + 1) := by omega
    _ = ∑ j ∈ range (J + 1), (harmonicMultiplicity n j + harmonicMultiplicity n j) := by
      unfold ms
      rw [sum_add_distrib, two_mul]
    _ = ∑ j ∈ range (J + 1),
          ((if dirichletBranch n j R' ≤ v then harmonicMultiplicity n j else 0) +
           (if neumannBranch n j R' ≤ v then harmonicMultiplicity n j else 0)) := by
      refine sum_congr rfl fun j hj => ?_
      rcases hboth j hj with ⟨hD, hN⟩
      simp [hD, hN]
    _ ≤ cl n k R' v := by
      unfold cl
      exact sum_le_sum_of_subset hsub

private lemma attainment_of_exceeds_limit {n : ℕ} (hn : 2 ≤ n) {k J : ℕ}
    (hJ1 : 1 ≤ J) (hJk : J ≤ k) (hk_lt : k < 2 * ms n (J + 1))
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hexceed : ((J + (n - 2) : ℕ) : ℝ) < sharpBound n k R₀) :
    ∃ R : ℝ, 1 < R ∧ ∀ R' : ℝ, 1 < R' → sharpBound n k R' ≤ sharpBound n k R := by
  set v₀ := sharpBound n k R₀
  have hv₀_pos : 0 < v₀ := by
    have : (0 : ℝ) < ((J + (n - 2) : ℕ) : ℝ) := by positivity
    linarith
  rcases exists_le_near_one hn k hv₀_pos with ⟨a₁, ha₁, ha₁_prop⟩
  rcases exists_le_near_inf hn hJk hk_lt hexceed with ⟨b₁, hb₁, hb₁_prop⟩
  let a : ℝ := min a₁ R₀
  let b : ℝ := max b₁ R₀
  have ha1 : 1 < a := lt_min ha₁ hR₀
  have haR₀ : a ≤ R₀ := min_le_right _ _
  have hR₀b : R₀ ≤ b := le_max_right _ _
  have hne : (Set.Icc a b).Nonempty := ⟨R₀, haR₀, hR₀b⟩
  have hsub : Set.Icc a b ⊆ Set.Ioi 1 := fun x hx => lt_of_lt_of_le ha1 hx.1
  have hcont : ContinuousOn (sharpBound n k) (Set.Icc a b) :=
    (continuousOn_sharpBound hn k).mono hsub
  rcases isCompact_Icc.exists_isMaxOn hne hcont with ⟨R, hR_mem, hR_max⟩
  refine ⟨R, hsub hR_mem, fun R' hR' => ?_⟩
  have hv₀_le : v₀ ≤ sharpBound n k R := hR_max ⟨haR₀, hR₀b⟩
  by_cases h1 : R' ≤ a
  · exact le_trans (ha₁_prop R' hR' (le_trans h1 (min_le_left _ _))) hv₀_le
  · by_cases h2 : R' ≤ b
    · exact hR_max ⟨le_of_not_ge h1, h2⟩
    · exact le_trans (hb₁_prop R' (le_trans (le_max_left _ _) (le_of_not_ge h2))) hv₀_le

/-! ### Section 3: Explicit (c, alpha, beta) construction for all m >= 1 -/

private lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 := by
  have hsum := sum_le_exp_of_nonneg hx 3
  norm_num [sum_range_succ, Nat.factorial] at hsum
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by nlinarith
  rw [exp_neg]
  calc (exp x)⁻¹ ≤ (1 + x + x ^ 2 / 2)⁻¹ := inv_anti₀ hpos hsum
    _ ≤ 1 - x + x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' hpos]
      nlinarith [sq_nonneg x]

private lemma one_sub_pow_le {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (m : ℕ) :
    (1 - d) ^ m ≤ 1 - (m : ℝ) * d + ((m : ℝ) * d) ^ 2 / 2 := by
  have hstrong : ∀ k : ℕ, (1 - d) ^ k ≤ 1 - (k : ℝ) * d + (k : ℝ) * ((k : ℝ) - 1) / 2 * d ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have hstep : (1 - d) ^ k * (1 - d) ≤
          (1 - (k : ℝ) * d + (k : ℝ) * ((k : ℝ) - 1) / 2 * d ^ 2) * (1 - d) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hterm : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * d ^ 3 := by
        cases k with
        | zero => simp
        | succ k' =>
          have h1 : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
          have h2 : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have h3 : ((k' + 1 : ℕ) : ℝ) - 1 = (k' : ℝ) := by push_cast; ring
          rw [h3]
          positivity
      push_cast
      nlinarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 := hstrong m
  nlinarith [sq_nonneg d]

private lemma one_add_pow_le {b : ℝ} (hb0 : 0 ≤ b) (m : ℕ) (hmb : (m : ℝ) * b ≤ 1 / 2) :
    (1 + b) ^ m ≤ 1 + (m : ℝ) * b + 2 * ((m : ℝ) * b) ^ 2 := by
  have h1 : (1 + b) ^ m ≤ exp ((m : ℝ) * b) := by
    calc (1 + b) ^ m ≤ (exp b) ^ m := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp b]) m
      _ = exp ((m : ℝ) * b) := (exp_nat_mul b m).symm
  have h2 : 1 - (m : ℝ) * b ≤ exp (-((m : ℝ) * b)) := by
    linarith [add_one_le_exp (-((m : ℝ) * b))]
  have hpos : 0 < 1 - (m : ℝ) * b := by linarith
  have h3 : exp ((m : ℝ) * b) ≤ (1 - (m : ℝ) * b)⁻¹ := by
    rw [← neg_neg ((m : ℝ) * b), exp_neg]
    have h4 : (exp (-((m : ℝ) * b)))⁻¹ ≤ (1 - (m : ℝ) * b)⁻¹ := inv_anti₀ hpos h2
    simpa [exp_neg] using h4
  have h5 : (1 - (m : ℝ) * b)⁻¹ ≤ 1 + (m : ℝ) * b + 2 * ((m : ℝ) * b) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    have hx0 : 0 ≤ (m : ℝ) * b := by positivity
    nlinarith [sq_nonneg ((m : ℝ) * b)]
  linarith

private lemma exists_scaling_params {m : ℕ} (hm : 1 ≤ m) :
    ∃ c α β : ℝ,
      0 < c ∧ 0 < α ∧ α < 1 ∧ 1 < β ∧
      1 < α * (exp (2 * c * α) + 1) / (exp (2 * c * α) - 1) ∧
      1 < β * (exp (2 * c * β) - 1) / (exp (2 * c * β) + 1) ∧
      α ^ m + β ^ m < 2 := by
  let c : ℝ := 3 * (m : ℝ)
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc3 : 3 ≤ c := by dsimp [c]; linarith
  have hc0 : 0 < c := by linarith
  let q : ℝ := exp (-(2 * c))
  have hq0 : 0 < q := exp_pos _
  -- Bound c * q <= 1 / 30 using degree-4 Taylor lower bound for exp (2 * c)
  have hcq : c * q ≤ 1 / 30 := by
    have h2c0 : 0 ≤ 2 * c := by linarith
    have hsum := sum_le_exp_of_nonneg h2c0 5
    norm_num [sum_range_succ, Nat.factorial] at hsum
    have h30c : 30 * c ≤ exp (2 * c) := by
      have hc2 : 9 ≤ c ^ 2 := by nlinarith
      have hc3' : 27 ≤ c ^ 3 := by nlinarith
      have hc4 : 27 * c ≤ c ^ 4 := by nlinarith
      nlinarith
    have hexp_pos : 0 < exp (2 * c) := exp_pos _
    dsimp [q]
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    linarith
  have hq_small : q ≤ 1 / 90 := by nlinarith
  let d : ℝ := 2 * q + 4 * c * q ^ 2
  let b : ℝ := 2 * q - 2 * c * q ^ 2
  let α : ℝ := 1 - d
  let β : ℝ := 1 + b
  have hd0 : 0 < d := by positivity
  have hd_ub : d ≤ 3 * q := by
    have : 4 * c * q ^ 2 = 4 * (c * q) * q := by ring
    nlinarith
  have hd1 : d < 1 := by linarith
  have hb0 : 0 < b := by
    have : 2 * c * q ^ 2 = 2 * (c * q) * q := by ring
    nlinarith
  have hb_ub : b ≤ 2 * q := by
    have : 0 ≤ 2 * c * q ^ 2 := by positivity
    linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hβ1 : 1 < β := by dsimp [β]; linarith
  refine ⟨c, α, β, hc0, hα0, hα1, hβ1, ?_, ?_, ?_⟩
  · -- Condition (A): 1 < alpha * (exp (2*c*alpha) + 1) / (exp (2*c*alpha) - 1)
    have h2cα : 0 < 2 * c * α := by positivity
    have hden : 0 < exp (2 * c * α) - 1 := by linarith [one_lt_exp_iff.mpr h2cα]
    rw [lt_div_iff₀ hden]
    -- Equivalent to d * (q + exp (-(2*c*d))) < 2 * q
    have hkey : d * (q + exp (-(2 * c * d))) < 2 * q := by
      have hexp_d : exp (-(2 * c * d)) ≤ 1 - 2 * c * d + (2 * c * d) ^ 2 :=
        exp_neg_le_quad (by positivity)
      have h1 : d * (q + exp (-(2 * c * d))) ≤ d * (q + 1 - 2 * c * d + (2 * c * d) ^ 2) := by
        nlinarith
      -- Since 2 * c * d >= 4 * c * q and 2 * c * d <= 6 * c * q
      have h2cd_lb : 4 * c * q ≤ 2 * c * d := by
        dsimp [d]; nlinarith [sq_nonneg q]
      have h2cd_ub : 2 * c * d ≤ 6 * c * q := by nlinarith
      have h2cd_sq : (2 * c * d) ^ 2 ≤ 36 * (c * q) ^ 2 := by
        have : 0 ≤ 2 * c * d := by positivity
        nlinarith
      have h2 : d * (q + 1 - 2 * c * d + (2 * c * d) ^ 2) ≤
          (2 * q + 4 * c * q ^ 2) * (1 + q - 4 * c * q + 36 * (c * q) ^ 2) := by
        dsimp [d]
        nlinarith
      have h3 : (2 * q + 4 * c * q ^ 2) * (1 + q - 4 * c * q + 36 * (c * q) ^ 2) - 2 * q =
          q ^ 2 * (-(4 * c - 2) + (56 * c + 4) * (c * q) + 144 * c * (c * q) ^ 2) := by ring
      have hbracket : -(4 * c - 2) + (56 * c + 4) * (c * q) + 144 * c * (c * q) ^ 2 < 0 := by
        have hcq0 : 0 ≤ c * q := by positivity
        have hcq2 : (c * q) ^ 2 ≤ (1 / 30) ^ 2 := by nlinarith
        nlinarith
      have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
      nlinarith
    have hsplit : exp (2 * c * α) = q⁻¹ * exp (-(2 * c * d)) := by
      dsimp [q, α]
      rw [exp_neg, inv_inv, ← exp_add]
      congr 1; ring
    rw [hsplit]
    have hmul : q * (1 * (q⁻¹ * exp (-(2 * c * d)) - 1)) <
        q * ((1 - d) * (q⁻¹ * exp (-(2 * c * d)) + 1)) := by
      have hqne : q ≠ 0 := ne_of_gt hq0
      have hlhs : q * (1 * (q⁻¹ * exp (-(2 * c * d)) - 1)) =
          exp (-(2 * c * d)) - q := by field_simp [hqne]
      have hrhs : q * ((1 - d) * (q⁻¹ * exp (-(2 * c * d)) + 1)) =
          (1 - d) * (exp (-(2 * c * d)) + q) := by field_simp [hqne]
      rw [hlhs, hrhs]
      linarith
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hq0)
  · -- Condition (B): 1 < beta * (exp (2*c*beta) - 1) / (exp (2*c*beta) + 1)
    have hden : 0 < exp (2 * c * β) + 1 := by positivity
    rw [lt_div_iff₀ hden]
    -- Equivalent to 2 * q < b * (exp (2*c*b) - q)
    have hkey : 2 * q < b * (exp (2 * c * b) - q) := by
      have hexp_b : 1 + 2 * c * b ≤ exp (2 * c * b) := by
        linarith [add_one_le_exp (2 * c * b)]
      have h1 : b * (1 + 2 * c * b - q) ≤ b * (exp (2 * c * b) - q) := by nlinarith
      have h2 : b * (1 + 2 * c * b - q) - 2 * q =
          2 * q ^ 2 * ((3 * c - 1) - 8 * c * (c * q) + c * q + 4 * c * (c * q) ^ 2) := by
        dsimp [b]; ring
      have hbracket : 0 < (3 * c - 1) - 8 * c * (c * q) + c * q + 4 * c * (c * q) ^ 2 := by
        have hcq0 : 0 ≤ c * q := by positivity
        have hcq2 : 0 ≤ (c * q) ^ 2 := sq_nonneg _
        nlinarith
      have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
      nlinarith
    have hsplit : exp (2 * c * β) = q⁻¹ * exp (2 * c * b) := by
      dsimp [q, β]
      rw [exp_neg, inv_inv, ← exp_add]
      congr 1; ring
    rw [hsplit]
    have hmul : q * (1 * (q⁻¹ * exp (2 * c * b) + 1)) <
        q * ((1 + b) * (q⁻¹ * exp (2 * c * b) - 1)) := by
      have hqne : q ≠ 0 := ne_of_gt hq0
      have hlhs : q * (1 * (q⁻¹ * exp (2 * c * b) + 1)) =
          exp (2 * c * b) + q := by field_simp [hqne]
      have hrhs : q * ((1 + b) * (q⁻¹ * exp (2 * c * b) - 1)) =
          (1 + b) * (exp (2 * c * b) - q) := by field_simp [hqne]
      rw [hlhs, hrhs]
      linarith
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hq0)
  · -- Condition (C): alpha ^ m + beta ^ m < 2
    have hmb : (m : ℝ) * b ≤ 1 / 2 := by
      have h1 : (m : ℝ) * b ≤ 2 * (m : ℝ) * q := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
        nlinarith [hb_ub]
      have h2 : 2 * (m : ℝ) * q = (2 / 3) * (c * q) := by dsimp [c]; ring
      linarith
    have hα_pow : α ^ m ≤ 1 - (m : ℝ) * d + ((m : ℝ) * d) ^ 2 / 2 :=
      one_sub_pow_le (le_of_lt hd0) (le_of_lt hd1) m
    have hβ_pow : β ^ m ≤ 1 + (m : ℝ) * b + 2 * ((m : ℝ) * b) ^ 2 :=
      one_add_pow_le (le_of_lt hb0) m hmb
    have hdb : d - b = 6 * c * q ^ 2 := by dsimp [d, b]; ring
    have hd2 : ((m : ℝ) * d) ^ 2 ≤ 9 * ((m : ℝ) * q) ^ 2 := by
      have h0 : 0 ≤ (m : ℝ) * d := by positivity
      have h1 : (m : ℝ) * d ≤ 3 * ((m : ℝ) * q) := by
        have := mul_le_mul_of_nonneg_left hd_ub (by positivity : (0 : ℝ) ≤ (m : ℝ))
        linarith
      have h2 : ((m : ℝ) * d) ^ 2 ≤ (3 * ((m : ℝ) * q)) ^ 2 := sq_le_sq' (by linarith) h1
      linarith
    have hb2 : ((m : ℝ) * b) ^ 2 ≤ 4 * ((m : ℝ) * q) ^ 2 := by
      have h0 : 0 ≤ (m : ℝ) * b := by positivity
      have h1 : (m : ℝ) * b ≤ 2 * ((m : ℝ) * q) := by
        have := mul_le_mul_of_nonneg_left hb_ub (by positivity : (0 : ℝ) ≤ (m : ℝ))
        linarith
      have h2 : ((m : ℝ) * b) ^ 2 ≤ (2 * ((m : ℝ) * q)) ^ 2 := sq_le_sq' (by linarith) h1
      linarith
    have hmq_pos : 0 < ((m : ℝ) * q) ^ 2 := by positivity
    have hmdb : (m : ℝ) * d - (m : ℝ) * b = 18 * ((m : ℝ) * q) ^ 2 := by
      calc (m : ℝ) * d - (m : ℝ) * b = (m : ℝ) * (d - b) := by ring
        _ = (m : ℝ) * (6 * c * q ^ 2) := by rw [hdb]
        _ = 18 * ((m : ℝ) * q) ^ 2 := by dsimp [c]; ring
    linarith [hα_pow, hβ_pow, hd2, hb2, hmdb, hmq_pos]

/-! ### Section 4: Asymptotic branch lower bounds at R0 = exp (c / J) -/

private lemma two_mul_le_exp_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    2 * x ≤ exp x - exp (-x) := by
  let g : ℝ → ℝ := fun t => exp t - exp (-t) - 2 * t
  have hderiv : ∀ t, HasDerivAt g (exp t + exp (-t) - 2) t := by
    intro t
    have h1 : HasDerivAt (fun s => exp s) (exp t) t := hasDerivAt_exp t
    have h2 : HasDerivAt (fun s => exp (-s)) (exp (-t) * (-1)) t :=
      HasDerivAt.comp t (hasDerivAt_exp (-t)) (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun s => 2 * s) (2 * 1) t :=
      (hasDerivAt_id t).const_mul 2
    have hcomb := (h1.sub h2).sub h3
    have heq : exp t - exp (-t) * (-1) - 2 * 1 = exp t + exp (-t) - 2 := by ring
    rwa [heq] at hcomb
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_exp.sub (continuous_exp.comp continuous_neg)).sub
        (continuous_const.mul continuous_id)).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      have hprod : exp t * exp (-t) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      have hexp_pos : 0 < exp t := exp_pos t
      have hsq : 0 ≤ (exp t - 1) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ exp t * (exp t + exp (-t) - 2) := by
        have : exp t * (exp t + exp (-t) - 2) = (exp t - 1) ^ 2 := by
          linear_combination hprod
        rw [this]; exact hsq
      exact nonneg_of_mul_nonneg_right hmul hexp_pos
  have h0 : g 0 ≤ g x := hmono (le_refl (0 : ℝ)) hx hx
  dsimp [g] at h0
  simp only [neg_zero, exp_zero, sub_self, mul_zero] at h0
  linarith

private lemma x_coth_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    x * (exp x + 1) / (exp x - 1) ≤ y * (exp y + 1) / (exp y - 1) := by
  let f : ℝ → ℝ := fun t => t * (exp t + 1) / (exp t - 1)
  have hden_ne : ∀ t ∈ Set.Ioi (0 : ℝ), exp t - 1 ≠ 0 := fun t ht => by
    linarith [one_lt_exp_iff.mpr ht]
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f ((exp (2 * t) - 2 * t * exp t - 1) / (exp t - 1) ^ 2) t := by
    intro t ht
    have hexp_add : HasDerivAt (fun s => exp s + 1) (exp t + 0) t :=
      (hasDerivAt_exp t).add (hasDerivAt_const t 1)
    have hnum : HasDerivAt (fun s => s * (exp s + 1))
        (1 * (exp t + 1) + t * (exp t + 0)) t :=
      (hasDerivAt_id t).mul hexp_add
    have hden : HasDerivAt (fun s => exp s - 1) (exp t - 0) t :=
      (hasDerivAt_exp t).sub (hasDerivAt_const t 1)
    have hquot := hnum.div hden (hden_ne t ht)
    have heq :
        ((1 * (exp t + 1) + t * (exp t + 0)) * (exp t - 1) -
          t * (exp t + 1) * (exp t - 0)) / (exp t - 1) ^ 2 =
        (exp (2 * t) - 2 * t * exp t - 1) / (exp t - 1) ^ 2 := by
      have h2t : exp (2 * t) = exp t * exp t := by
        rw [← exp_add]; congr 1; ring
      rw [h2t]; ring
    rwa [heq] at hquot
  have hmono : MonotoneOn f (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · refine ContinuousOn.div ?_ ?_ hden_ne
      · exact continuousOn_id.mul (continuous_exp.continuousOn.add continuousOn_const)
      · exact continuous_exp.continuousOn.sub continuousOn_const
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hderiv t ht).deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hsinh := two_mul_le_exp_sub_exp_neg (le_of_lt ht)
      have hexp_pos : 0 < exp t := exp_pos t
      have hmul : 0 ≤ exp t * (exp t - exp (-t) - 2 * t) := by
        exact mul_nonneg (le_of_lt hexp_pos) (by linarith)
      have hid : exp t * (exp t - exp (-t) - 2 * t) =
          exp (2 * t) - 2 * t * exp t - 1 := by
        have h2t : exp (2 * t) = exp t * exp t := by
          rw [← exp_add]; congr 1; ring
        have hprod : exp t * exp (-t) = 1 := by
          rw [← exp_add, add_neg_cancel, exp_zero]
        rw [h2t]; linear_combination -hprod
      linarith
  exact hmono hx (lt_of_lt_of_le hx hxy) hxy

private lemma shift_exp_bound {y δ : ℝ} (hy : 0 < y) (hδ : 0 ≤ δ) :
    exp (-δ) * (y / (exp y - 1)) ≤ (y + δ) / (exp (y + δ) - 1) := by
  have hy1 : y ≤ exp y - 1 := by linarith [add_one_le_exp y]
  have hδ1 : exp δ - 1 ≤ δ * exp δ := by
    have h := add_one_le_exp (-δ)
    have hmul : exp δ * (1 - δ) ≤ exp δ * exp (-δ) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (exp_pos δ))
    have hprod : exp δ * exp (-δ) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    linarith
  have hden1 : 0 < exp y - 1 := by linarith [one_lt_exp_iff.mpr hy]
  have hden2 : 0 < exp (y + δ) - 1 := by linarith [one_lt_exp_iff.mpr (by linarith : 0 < y + δ)]
  have hexp_δ : 0 < exp δ := exp_pos δ
  rw [exp_neg, inv_mul_eq_div, div_div, div_le_div_iff₀ (mul_pos hden1 hexp_δ) hden2]
  have hadd : exp (y + δ) = exp y * exp δ := exp_add y δ
  rw [hadd]
  have hcross : y * (exp δ - 1) ≤ δ * exp δ * (exp y - 1) := by
    have h0 : 0 ≤ exp δ - 1 := by linarith [one_le_exp hδ]
    nlinarith
  linarith

private lemma dirichlet_gt_level {n : ℕ} (hn : 2 ≤ n) {c α : ℝ}
    (hc : 0 < c) (hα0 : 0 < α)
    (hA : 1 < α * (exp (2 * c * α) + 1) / (exp (2 * c * α) - 1)) :
    ∃ J₁ : ℕ, 1 ≤ J₁ ∧ ∀ J : ℕ, J₁ ≤ J → ∀ j : ℕ, α * (J : ℝ) ≤ (j : ℝ) →
      ((J + (n - 2) : ℕ) : ℝ) < dirichletBranch n j (exp (c / (J : ℝ))) := by
  let LD : ℝ := α * (exp (2 * c * α) + 1) / (exp (2 * c * α) - 1)
  have hLD : 1 < LD := hA
  have hlogLD : 0 < log LD := log_pos hLD
  let J₁ : ℕ := max (max 1 (Nat.ceil (1 / α))) (Nat.floor (c * ((n - 2 : ℕ) : ℝ) / log LD) + 1)
  refine ⟨J₁, le_trans (le_max_left _ _) (le_max_left _ _), fun J hJ j hjα => ?_⟩
  have hJ1 : 1 ≤ J := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hJ
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have hR₀ : 1 < exp (c / (J : ℝ)) := one_lt_exp_iff.mpr (div_pos hc hJpos)
  by_cases hjJ : J ≤ j
  · have hcast : ((J + (n - 2) : ℕ) : ℝ) ≤ ((j + (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : J + (n - 2) ≤ j + (n - 2))
    exact lt_of_le_of_lt hcast (dirichletBranch_gt hn j hR₀)
  · have hceil_le : (1 / α : ℝ) ≤ (J : ℝ) := by
      have h1 : Nat.ceil (1 / α) ≤ J :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hJ
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by
      have : 1 ≤ α * (J : ℝ) := by
        have := (div_le_iff₀ hα0).mp hceil_le
        linarith
      linarith
    have hj0 : j ≠ 0 := by
      intro h0; subst h0; simp at hj_ge1; linarith
    have hne : ¬ (n = 2 ∧ j = 0) := fun h => hj0 h.2
    rw [dirichletBranch_eq hn hne hR₀]
    let u : ℝ := (j : ℝ) / (J : ℝ)
    have huα : α ≤ u := (le_div_iff₀ hJpos).mpr hjα
    have hu0 : 0 < u := lt_of_lt_of_le hα0 huα
    let y : ℝ := 2 * c * u
    let δ : ℝ := c * ((n - 2 : ℕ) : ℝ) / (J : ℝ)
    have hy0 : 0 < y := by positivity
    have hδ0 : 0 ≤ δ := by positivity
    have hpow : (exp (c / (J : ℝ))) ^ (2 * j + (n - 2)) = exp (y + δ) := by
      rw [← exp_nat_mul]
      congr 1
      dsimp [y, δ, u]
      push_cast
      field_simp [ne_of_gt hJpos]
    rw [hpow]
    have hnum_eq : ((2 * j + (n - 2) : ℕ) : ℝ) = ((J : ℝ) / c) * (y + δ) := by
      dsimp [y, δ, u]
      push_cast
      field_simp [ne_of_gt hJpos, ne_of_gt hc]
    have hshift : exp (-δ) * (y / (exp y - 1)) ≤ (y + δ) / (exp (y + δ) - 1) :=
      shift_exp_bound hy0 hδ0
    have hJdivc : 0 < (J : ℝ) / c := div_pos hJpos hc
    have hterm1 : (J : ℝ) * exp (-δ) * u ≤ (j : ℝ) := by
      have hexp_le1 : exp (-δ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hju : (J : ℝ) * u = (j : ℝ) := mul_div_cancel₀ _ (ne_of_gt hJpos)
      nlinarith
    have hterm2 : (J : ℝ) * exp (-δ) * ((1 / c) * (y / (exp y - 1))) ≤
        ((2 * j + (n - 2) : ℕ) : ℝ) / (exp (y + δ) - 1) := by
      calc (J : ℝ) * exp (-δ) * ((1 / c) * (y / (exp y - 1)))
          = ((J : ℝ) / c) * (exp (-δ) * (y / (exp y - 1))) := by ring
        _ ≤ ((J : ℝ) / c) * ((y + δ) / (exp (y + δ) - 1)) :=
          mul_le_mul_of_nonneg_left hshift (le_of_lt hJdivc)
        _ = ((2 * j + (n - 2) : ℕ) : ℝ) / (exp (y + δ) - 1) := by
          rw [hnum_eq, mul_div_assoc]
    have hcoth_id : u + (1 / c) * (y / (exp y - 1)) =
        u * (exp (2 * c * u) + 1) / (exp (2 * c * u) - 1) := by
      have hden_ne : exp (2 * c * u) - 1 ≠ 0 := by
        linarith [one_lt_exp_iff.mpr (by positivity : 0 < 2 * c * u)]
      have hpart : (1 / c) * (y / (exp y - 1)) = 2 * u / (exp (2 * c * u) - 1) := by
        dsimp [y]
        field_simp [ne_of_gt hc]
      rw [hpart]
      have h1 : (u + 2 * u / (exp (2 * c * u) - 1)) * (exp (2 * c * u) - 1) =
          u * (exp (2 * c * u) + 1) := by
        rw [add_mul, div_mul_cancel₀ _ hden_ne]
        ring
      exact (eq_div_iff hden_ne).mpr h1
    have hcoth_mono : LD ≤ u * (exp (2 * c * u) + 1) / (exp (2 * c * u) - 1) := by
      have h2c_pos : 0 < 2 * c := by positivity
      have hm := x_coth_mono (by positivity : 0 < 2 * c * α) (by nlinarith : 2 * c * α ≤ 2 * c * u)
      have hlhs : 2 * c * α * (exp (2 * c * α) + 1) / (exp (2 * c * α) - 1) =
          (2 * c) * LD := by dsimp [LD]; ring
      have hrhs : 2 * c * u * (exp (2 * c * u) + 1) / (exp (2 * c * u) - 1) =
          (2 * c) * (u * (exp (2 * c * u) + 1) / (exp (2 * c * u) - 1)) := by ring
      rw [hlhs, hrhs] at hm
      exact le_of_mul_le_mul_left hm h2c_pos
    have hδ_lt : δ < log LD := by
      have hJ_gt : c * ((n - 2 : ℕ) : ℝ) / log LD < (J : ℝ) := by
        have h1 : Nat.floor (c * ((n - 2 : ℕ) : ℝ) / log LD) + 1 ≤ J :=
          le_trans (le_max_right _ _) hJ
        have h2 : c * ((n - 2 : ℕ) : ℝ) / log LD <
            ((Nat.floor (c * ((n - 2 : ℕ) : ℝ) / log LD) + 1 : ℕ) : ℝ) := by
          push_cast
          exact Nat.lt_floor_add_one _
        exact lt_of_lt_of_le h2 (by exact_mod_cast h1)
      dsimp [δ]
      rw [div_lt_iff₀ hJpos]
      have := (div_lt_iff₀ hlogLD).mp hJ_gt
      linarith
    have hprod_gt : 1 < exp (-δ) * LD := by
      have hexp_lt : exp δ < LD := by
        calc exp δ < exp (log LD) := exp_lt_exp.mpr hδ_lt
          _ = LD := exp_log (by linarith)
      rw [exp_neg, inv_mul_eq_div, one_lt_div (exp_pos δ)]
      exact hexp_lt
    have hcomb : (J : ℝ) < (j : ℝ) + ((2 * j + (n - 2) : ℕ) : ℝ) / (exp (y + δ) - 1) := by
      have hA1 : (J : ℝ) * exp (-δ) * LD ≤
          (J : ℝ) * exp (-δ) * (u + (1 / c) * (y / (exp y - 1))) := by
        rw [hcoth_id]
        exact mul_le_mul_of_nonneg_left hcoth_mono (by positivity)
      have hA2 : (J : ℝ) < (J : ℝ) * (exp (-δ) * LD) := by
        nlinarith
      linarith
    push_cast at hcomb ⊢
    linarith

private lemma neumann_gt_level (n : ℕ) {c β : ℝ}
    (hc : 0 < c) (hβ1 : 1 < β)
    (hB : 1 < β * (exp (2 * c * β) - 1) / (exp (2 * c * β) + 1)) :
    ∃ J₂ : ℕ, 1 ≤ J₂ ∧ ∀ J : ℕ, J₂ ≤ J → ∀ j : ℕ, β * (J : ℝ) ≤ (j : ℝ) →
      ((J + (n - 2) : ℕ) : ℝ) < neumannBranch n j (exp (c / (J : ℝ))) := by
  let p₀ : ℝ := exp (2 * c * β)
  have hp₀ : 1 < p₀ := one_lt_exp_iff.mpr (by positivity)
  have hden0 : 0 < p₀ + 1 := by linarith
  have hB' : p₀ + 1 < β * (p₀ - 1) := by
    have := (lt_div_iff₀ hden0).mp hB
    linarith
  let gap : ℝ := β * (p₀ - 1) - (p₀ + 1)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let s : ℝ := ((n - 2 : ℕ) : ℝ)
  have hs0 : 0 ≤ s := by positivity
  let J₂ : ℕ := max 1 (Nat.floor ((3 * s + s ^ 2) / gap) + 1)
  refine ⟨J₂, le_max_left _ _, fun J hJ j hjβ => ?_⟩
  have hJ1 : 1 ≤ J := le_trans (le_max_left _ _) hJ
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have hJge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
  have hj_gt_J : (J : ℝ) < (j : ℝ) := by nlinarith
  have hj0 : j ≠ 0 := by
    intro h0; subst h0; simp at hj_gt_J; linarith
  have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
  unfold neumannBranch
  simp only [hj0, ↓reduceIte]
  let p : ℝ := (exp (c / (J : ℝ))) ^ (2 * j + (n - 2))
  have hp_ge : p₀ ≤ p := by
    dsimp [p, p₀]
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    have h2j : 2 * β * (J : ℝ) ≤ ((2 * j + (n - 2) : ℕ) : ℝ) := by
      push_cast; linarith
    have hdiv : 2 * c * β ≤ ((2 * j + (n - 2) : ℕ) : ℝ) * (c / (J : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hJpos]
      nlinarith
    exact hdiv
  have hp_pos : 0 < p := by linarith
  have hden : 0 < (j : ℝ) * p + ((j + (n - 2) : ℕ) : ℝ) := by positivity
  rw [lt_div_iff₀ hden]
  have hJ_gt : (3 * s + s ^ 2) / gap < (J : ℝ) := by
    have h1 : Nat.floor ((3 * s + s ^ 2) / gap) + 1 ≤ J :=
      le_trans (le_max_right _ _) hJ
    have h2 : (3 * s + s ^ 2) / gap < ((Nat.floor ((3 * s + s ^ 2) / gap) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    exact lt_of_lt_of_le h2 (by exact_mod_cast h1)
  have hJgap : 3 * s + s ^ 2 < (J : ℝ) * gap := by
    have := (div_lt_iff₀ hgap).mp hJ_gt
    linarith
  have hdiff_id :
      (j : ℝ) * ((j : ℝ) + s) * (p - 1) - ((J : ℝ) + s) * ((j : ℝ) * p + ((j : ℝ) + s)) =
      (j : ℝ) * ((j : ℝ) - (J : ℝ)) * (p - p₀) +
      (j : ℝ) * ((j : ℝ) * (p₀ - 1) - (J : ℝ) * (p₀ + 1) - 2 * s) - s * ((J : ℝ) + s) := by ring
  have hstep1 : 0 ≤ (j : ℝ) * ((j : ℝ) - (J : ℝ)) * (p - p₀) := by
    have : 0 ≤ (j : ℝ) - (J : ℝ) := by linarith
    have : 0 ≤ p - p₀ := by linarith
    positivity
  have hstep2 : (J : ℝ) * gap ≤ (j : ℝ) * (p₀ - 1) - (J : ℝ) * (p₀ + 1) := by
    dsimp [gap]
    have : 0 < p₀ - 1 := by linarith
    nlinarith
  have hstep3 : s * ((J : ℝ) + s) ≤ (j : ℝ) * (s + s ^ 2) := by
    have h1 : (J : ℝ) ≤ (j : ℝ) := le_of_lt hj_gt_J
    have h2 : (1 : ℝ) ≤ (j : ℝ) := by linarith
    nlinarith
  have hpos_diff :
      0 < (j : ℝ) * ((j : ℝ) + s) * (p - 1) - ((J : ℝ) + s) * ((j : ℝ) * p + ((j : ℝ) + s)) := by
    rw [hdiff_id]
    have hcomb : (j : ℝ) * ((J : ℝ) * gap - (3 * s + s ^ 2)) ≤
        (j : ℝ) * ((j : ℝ) * (p₀ - 1) - (J : ℝ) * (p₀ + 1) - 2 * s) - s * ((J : ℝ) + s) := by
      nlinarith
    have hgt0 : 0 < (j : ℝ) * ((J : ℝ) * gap - (3 * s + s ^ 2)) :=
      mul_pos hjpos (by linarith)
    linarith
  have hcast1 : ((J + (n - 2) : ℕ) : ℝ) = (J : ℝ) + s := by dsimp [s]; push_cast; rfl
  have hcast2 : ((j + (n - 2) : ℕ) : ℝ) = (j : ℝ) + s := by dsimp [s]; push_cast; rfl
  rw [hcast1, hcast2]
  linarith

/-! ### Section 5: Asymptotic multiplicity inequality and final theorem -/

private lemma exists_multSum_gap {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hα0 : 0 < α) (hβ0 : 0 < β) (hC : α ^ (n - 1) + β ^ (n - 1) < 2) :
    ∃ J₃ : ℕ, 2 ≤ J₃ ∧ ∀ J : ℕ, J₃ ≤ J →
      ms n (Nat.ceil (α * (J : ℝ))) + ms n (Nat.ceil (β * (J : ℝ))) <
        2 * ms n J := by
  set m := n - 1
  let f : ℕ → ℝ := fun J =>
    (α + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) ^ m +
    (β + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) ^ m -
    2 * (1 - (1 : ℝ) / (J : ℝ)) ^ m
  have hdiv1 : Filter.Tendsto (fun J : ℕ => ((m + 1 : ℕ) : ℝ) / (J : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hdiv2 : Filter.Tendsto (fun J : ℕ => (1 : ℝ) / (J : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have htend : Filter.Tendsto f Filter.atTop (nhds (α ^ m + β ^ m - 2)) := by
    have h1 : Filter.Tendsto (fun J : ℕ => (α + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) ^ m)
        Filter.atTop (nhds ((α + 0) ^ m)) :=
      (tendsto_const_nhds.add hdiv1).pow m
    have h2 : Filter.Tendsto (fun J : ℕ => (β + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) ^ m)
        Filter.atTop (nhds ((β + 0) ^ m)) :=
      (tendsto_const_nhds.add hdiv1).pow m
    have h3 : Filter.Tendsto (fun J : ℕ => 2 * (1 - (1 : ℝ) / (J : ℝ)) ^ m)
        Filter.atTop (nhds (2 * (1 - 0) ^ m)) :=
      ((tendsto_const_nhds.sub hdiv2).pow m).const_mul 2
    simpa [f] using (h1.add h2).sub h3
  have hev : ∀ᶠ J : ℕ in Filter.atTop, f J < 0 :=
    htend.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨J_ev, hJ_ev⟩
  refine ⟨max J_ev 2, le_max_right _ _, fun J hJ => ?_⟩
  have hJ2 : 2 ≤ J := le_trans (le_max_right _ _) hJ
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have hJne : (J : ℝ) ≠ 0 := ne_of_gt hJpos
  have hfneg : f J < 0 := hJ_ev J (le_trans (le_max_left _ _) hJ)
  set JD := Nat.ceil (α * (J : ℝ))
  set JN := Nat.ceil (β * (J : ℝ))
  have hJD_le : ((JD + m : ℕ) : ℝ) ≤ (α + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) * (J : ℝ) := by
    have hceil : (JD : ℝ) < α * (J : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hrhs : (α + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) * (J : ℝ) = α * (J : ℝ) + ((m + 1 : ℕ) : ℝ) := by
      field_simp [hJne]
    rw [hrhs]
    push_cast
    linarith
  have hJN_le : ((JN + m : ℕ) : ℝ) ≤ (β + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) * (J : ℝ) := by
    have hceil : (JN : ℝ) < β * (J : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hrhs : (β + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) * (J : ℝ) = β * (J : ℝ) + ((m + 1 : ℕ) : ℝ) := by
      field_simp [hJne]
    rw [hrhs]
    push_cast
    linarith
  have hJm1_eq : ((J - 1 : ℕ) : ℝ) = (1 - (1 : ℝ) / (J : ℝ)) * (J : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one]
    field_simp [hJne]
  have hpow_lt :
      ((JD + m : ℕ) : ℝ) ^ m + ((JN + m : ℕ) : ℝ) ^ m < 2 * ((J - 1 : ℕ) : ℝ) ^ m := by
    have h1 : ((JD + m : ℕ) : ℝ) ^ m ≤ ((α + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) * (J : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) hJD_le m
    have h2 : ((JN + m : ℕ) : ℝ) ^ m ≤ ((β + ((m + 1 : ℕ) : ℝ) / (J : ℝ)) * (J : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) hJN_le m
    rw [mul_pow] at h1 h2
    rw [hJm1_eq, mul_pow]
    have hJm_pos : 0 < (J : ℝ) ^ m := pow_pos hJpos m
    dsimp [f] at hfneg
    nlinarith
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hreal : ((ms n JD : ℝ) + (ms n JN : ℝ)) * (m.factorial : ℝ) <
      (2 * (ms n J : ℝ)) * (m.factorial : ℝ) := by
    have hupD := multSum_upper_bound hn JD
    have hupN := multSum_upper_bound hn JN
    have hloJ := multSum_lower_bound hn hJ2
    linarith
  have hreal' : (ms n JD : ℝ) + (ms n JN : ℝ) < 2 * (ms n J : ℝ) :=
    lt_of_mul_lt_mul_right hreal (le_of_lt hfact_pos)
  exact_mod_cast hreal'

private lemma count_lt_of_thresholds {n k : ℕ} {R₀ L : ℝ} {JD JN : ℕ}
    (hD : ∀ j : ℕ, JD ≤ j → L < dirichletBranch n j R₀)
    (hN : ∀ j : ℕ, JN ≤ j → L < neumannBranch n j R₀) :
    cl n k R₀ L ≤ ms n JD + ms n JN := by
  unfold cl
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · calc ∑ j ∈ range (k + 1),
            (if dirichletBranch n j R₀ ≤ L then harmonicMultiplicity n j else 0)
        ≤ ∑ j ∈ (range (k + 1)).filter (· < JD), harmonicMultiplicity n j := by
          rw [sum_filter]
          refine sum_le_sum fun j _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            have := hD j (not_lt.mp h2)
            linarith
          · exact Nat.zero_le _
          · exact le_rfl
      _ ≤ ∑ j ∈ range JD, harmonicMultiplicity n j := by
          refine sum_le_sum_of_subset fun j hj => ?_
          rw [mem_filter] at hj
          exact mem_range.mpr hj.2
  · calc ∑ j ∈ range (k + 1),
            (if neumannBranch n j R₀ ≤ L then harmonicMultiplicity n j else 0)
        ≤ ∑ j ∈ (range (k + 1)).filter (· < JN), harmonicMultiplicity n j := by
          rw [sum_filter]
          refine sum_le_sum fun j _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            have := hN j (not_lt.mp h2)
            linarith
          · exact Nat.zero_le _
          · exact le_rfl
      _ ≤ ∑ j ∈ range JN, harmonicMultiplicity n j := by
          refine sum_le_sum_of_subset fun j hj => ?_
          rw [mem_filter] at hj
          exact mem_range.mpr hj.2

private lemma exists_level {n : ℕ} (hn : 2 ≤ n) {J₀ k : ℕ} (hk : 2 * ms n J₀ ≤ k) :
    ∃ J : ℕ, J₀ ≤ J ∧ 2 * ms n J ≤ k ∧ k < 2 * ms n (J + 1) := by
  let S : Finset ℕ := (range (k + 1)).filter (fun j => 2 * ms n j ≤ k)
  have hJ₀_mem : J₀ ∈ S := by
    rw [mem_filter, mem_range]
    have := le_multSum hn J₀
    exact ⟨by omega, hk⟩
  have hSne : S.Nonempty := ⟨J₀, hJ₀_mem⟩
  let J := S.max' hSne
  have hJ_mem : J ∈ S := max'_mem S hSne
  have hJ_le : 2 * ms n J ≤ k := (mem_filter.mp hJ_mem).2
  have hJ₀_le : J₀ ≤ J := le_max' S J₀ hJ₀_mem
  have hk_lt : k < 2 * ms n (J + 1) := by
    by_contra hnot
    push Not at hnot
    have hmem : J + 1 ∈ S := by
      rw [mem_filter, mem_range]
      have := le_multSum hn (J + 1)
      exact ⟨by omega, hnot⟩
    have hle := le_max' S (J + 1) hmem
    omega
  exact ⟨J, hJ₀_le, hJ_le, hk_lt⟩

end OMA.Arxiv240110743

open OMA.S_arxiv_2401_10743 OMA.Arxiv240110743 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_10743.main := by
  intro n hn
  have hm : 1 ≤ n - 1 := by omega
  rcases exists_scaling_params hm with ⟨c, α, β, hc, hα0, hα1, hβ1, hA, hB, hC⟩
  rcases dirichlet_gt_level hn hc hα0 hA with ⟨J₁, hJ₁_pos, hJ₁⟩
  rcases neumann_gt_level n hc hβ1 hB with ⟨J₂, hJ₂_pos, hJ₂⟩
  rcases exists_multSum_gap hn hα0 (lt_trans zero_lt_one hβ1) hC with ⟨J₃, hJ₃_pos, hJ₃⟩
  let J₀ := max (max J₁ J₂) J₃
  refine ⟨2 * ms n J₀, fun k hk => ?_⟩
  rcases exists_level hn hk with ⟨J, hJ₀J, hJ_le, hk_lt⟩
  have hJ_ge1 : J₁ ≤ J := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hJ₀J
  have hJ_ge2 : J₂ ≤ J := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hJ₀J
  have hJ_ge3 : J₃ ≤ J := le_trans (le_max_right _ _) hJ₀J
  have hJ_pos : 1 ≤ J := le_trans hJ₁_pos hJ_ge1
  have hJk : J ≤ k := by
    have := le_multSum hn J
    omega
  let R₀ : ℝ := exp (c / (J : ℝ))
  have hR₀ : 1 < R₀ := one_lt_exp_iff.mpr (div_pos hc (by positivity))
  let L : ℝ := ((J + (n - 2) : ℕ) : ℝ)
  have hexceed : L < sharpBound n k R₀ := by
    rw [lt_sharpBound_iff hn]
    have hD : ∀ j : ℕ, Nat.ceil (α * (J : ℝ)) ≤ j → L < dirichletBranch n j R₀ := by
      intro j hj
      exact hJ₁ J hJ_ge1 j (le_trans (Nat.le_ceil _) (by exact_mod_cast hj))
    have hN : ∀ j : ℕ, Nat.ceil (β * (J : ℝ)) ≤ j → L < neumannBranch n j R₀ := by
      intro j hj
      exact hJ₂ J hJ_ge2 j (le_trans (Nat.le_ceil _) (by exact_mod_cast hj))
    have hcnt := count_lt_of_thresholds (k := k) hD hN
    have hgap := hJ₃ J hJ_ge3
    omega
  exact attainment_of_exceeds_limit hn hJ_pos hJk hk_lt hR₀ hexceed
