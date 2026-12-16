import OMAStatements.S_oeis_a163921
import Mathlib

namespace OMA.S_oeis_a163921

open PowerSeries BigOperators
open Finset hiding mk ext

private lemma t4 (C : ℕ → ℤ) :
    X * derivative ℚ (expLogSeries C) =
      expLogSeries C * mk fun n => if n = 0 then 0 else (C n : ℚ) := by
  apply ext; intro n
  cases n with
  | zero =>
      rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, map_mul,
          ← coeff_zero_eq_constantCoeff, coeff_mk]
      simp
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, expLogSeries,
          coeff_mk, coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (mk (expLogCoeffs C)) *
              coeff j (mk fun m => if m = 0 then 0 else (C m : ℚ)))]
      rw [expLogCoeffs]
      have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [div_mul_cancel₀ _ hpos]
      rw [sum_range_succ, coeff_mk, coeff_mk, Nat.sub_self]
      simp only [↓reduceIte, mul_zero, add_zero]
      -- Reverse the sum `i ↦ n - i`!
      rw [Fin.sum_univ_eq_sum_range (fun k => (C (k + 1) : ℚ) * expLogCoeffs C (n - k)) (n + 1)]
      rw [← sum_range_reflect (fun k => (C (k + 1) : ℚ) * expLogCoeffs C (n - k)) (n + 1)]
      refine sum_congr rfl fun i hi => ?_
      have hilt : i < n + 1 := mem_range.mp hi
      rw [coeff_mk, coeff_mk]
      have hne : n + 1 - i ≠ 0 := by omega
      have h1 : n + 1 - 1 - i + 1 = n + 1 - i := by omega
      have h2 : n - (n + 1 - 1 - i) = i := by omega
      simp only [hne, ↓reduceIte, h1, h2]
      ring

/-- Integer-coefficient power series `(1 - X^d)^(-m)` for `d ≥ 1` and `m : ℤ`. -/
private noncomputable def q3 (d : ℕ) (m : ℤ) : PowerSeries ℚ :=
  if 0 ≤ m then
    ((mk fun n => if d ∣ n then (1 : ℚ) else 0) ^ m.toNat)
  else
    ((1 - X ^ d) ^ (-m).toNat)

private lemma e0 {f g : PowerSeries ℚ}
    (hf : isIntegerSeries f) (hg : isIntegerSeries g) : isIntegerSeries (f * g) := by
  intro n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g)]
  choose zf hzf using hf
  choose zg hzg using hg
  refine ⟨∑ k ∈ range (n + 1), zf k * zg (n - k), ?_⟩
  rw [Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hzf k, hzg (n - k), Int.cast_mul]

private lemma e1 : isIntegerSeries (1 : PowerSeries ℚ) := by
  intro n
  rw [coeff_one]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private lemma w1 {f : PowerSeries ℚ} (hf : isIntegerSeries f) :
    ∀ k : ℕ, isIntegerSeries (f ^ k)
  | 0 => by simpa using e1
  | k + 1 => by rw [pow_succ]; exact e0 (w1 hf k) hf

private lemma r4 {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, isIntegerSeries (f i)) : isIntegerSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using e1
  | @insert a s has ih =>
      rw [prod_insert has]
      exact e0 (hf a (mem_insert_self a s))
        (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma e2 (d : ℕ) (m : ℤ) : isIntegerSeries (q3 d m) := by
  unfold q3
  split_ifs
  · apply w1
    intro n; rw [coeff_mk]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · apply w1
    intro n; rw [map_sub, coeff_one, coeff_X_pow]
    refine ⟨(if n = 0 then 1 else 0) - (if n = d then 1 else 0), ?_⟩
    push_cast; split_ifs <;> ring

private lemma t5 (d : ℕ) (hd : 1 ≤ d) :
    (1 - X ^ d) * (mk fun n => if d ∣ n then (1 : ℚ) else 0) = 1 := by
  apply ext; intro n
  rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_X_pow_mul', coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ d ≤ 0 := by omega
    simp [hnot]
  · simp only [hn0, ↓reduceIte]
    by_cases hle : d ≤ n
    · simp only [hle, ↓reduceIte, coeff_mk]
      have hiff : d ∣ n - d ↔ d ∣ n := by
        constructor
        · intro h; rw [← Nat.sub_add_cancel hle]; exact dvd_add h (dvd_refl d)
        · intro h; exact (Nat.dvd_sub_self_right.mpr (Or.inl h))
      by_cases hdiv : d ∣ n
      · simp [hdiv, hiff.mpr hdiv]
      · simp [hdiv, mt hiff.mp hdiv]
    · simp only [hle, ↓reduceIte, sub_zero]
      have hndiv : ¬ d ∣ n := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp [hndiv]

private lemma w4 (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    coeff 0 (q3 d m) = 1 := by
  unfold q3
  split_ifs
  · rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff,
        coeff_mk]
    simp
  · rw [coeff_zero_eq_constantCoeff, map_pow, map_sub, map_one, map_pow,
        constantCoeff_X, zero_pow (by omega), sub_zero, one_pow]

private lemma r2 (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    X * derivative ℚ (q3 d m) =
      q3 d m * mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (m : ℚ)) else 0 := by
  set G : PowerSeries ℚ := mk fun n => if d ∣ n then (1 : ℚ) else 0
  have hG : (1 - X ^ d) * G = 1 := t5 d hd
  have hG_tail : mk (fun n => if n ≠ 0 ∧ d ∣ n then (1 : ℚ) else 0) =
      X ^ d * G := by
    apply ext; intro n
    rw [coeff_mk, coeff_X_pow_mul']
    by_cases hle : d ≤ n
    · have hn0 : n ≠ 0 := by omega
      simp only [hle, hn0, ne_eq, not_false_eq_true, true_and, ↓reduceIte, G, coeff_mk]
      have hiff : d ∣ n - d ↔ d ∣ n := by
        constructor
        · intro h; rw [← Nat.sub_add_cancel hle]; exact dvd_add h (dvd_refl d)
        · intro h; exact Nat.dvd_sub_self_right.mpr (Or.inl h)
      by_cases hdiv : d ∣ n
      · simp [hdiv, hiff.mpr hdiv]
      · simp [hdiv, mt hiff.mp hdiv]
    · simp only [hle, ↓reduceIte]
      split_ifs with h
      · exfalso; exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) h.2)
      · rfl
  have hRHS_eq :
      mk (fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (m : ℚ)) else 0) =
      C ((d : ℚ) * (m : ℚ)) * (X ^ d * G) := by
    rw [← hG_tail]
    apply ext; intro n
    rw [coeff_mk, coeff_C_mul, coeff_mk]
    split_ifs <;> ring
  rw [hRHS_eq]
  have hd_one_sub : X * derivative ℚ (1 - X ^ d) =
      -C (d : ℚ) * X ^ d := by
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, mul_neg, Derivation.leibniz_pow,
        derivative_X, smul_eq_mul, mul_one, nsmul_eq_mul]
    have hX : X * ((d : PowerSeries ℚ) * X ^ (d - 1)) =
        C (d : ℚ) * X ^ d := by
      have hpow : (X : PowerSeries ℚ) * X ^ (d - 1) = X ^ d := by
        rw [← pow_succ']; congr 1; omega
      rw [show (d : PowerSeries ℚ) = C (d : ℚ) by rw [map_natCast]]
      linear_combination C (d : ℚ) * hpow
    rw [hX]; ring
  have hdG : X * derivative ℚ G =
      C (d : ℚ) * X ^ d * G * G := by
    have hdiff := congr_arg (fun f => X * derivative ℚ f) hG
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, mul_zero, mul_add] at hdiff
    simp only [smul_eq_mul] at hdiff
    have h1 : X * (G * derivative ℚ (1 - X ^ d)) =
        -C (d : ℚ) * X ^ d * G := by
      calc
        X * (G * derivative ℚ (1 - X ^ d))
          = G * (X * derivative ℚ (1 - X ^ d)) := by ring
        _ = G * (-C (d : ℚ) * X ^ d) := by rw [hd_one_sub]
        _ = -C (d : ℚ) * X ^ d * G := by ring
    have h2 : (1 - X ^ d) * (X * derivative ℚ G) =
        C (d : ℚ) * X ^ d * G := by
      linear_combination hdiff - h1
    calc
      X * derivative ℚ G
        = ((1 - X ^ d) * G) * (X * derivative ℚ G) := by
            rw [hG, one_mul]
      _ = G * ((1 - X ^ d) * (X * derivative ℚ G)) := by ring
      _ = G * (C (d : ℚ) * X ^ d * G) := by rw [h2]
      _ = C (d : ℚ) * X ^ d * G * G := by ring
  unfold q3
  split_ifs with hm
  · cases hk : m.toNat with
    | zero =>
        have hm0 : (m : ℚ) = 0 := by
          have h1 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
          rw [hk] at h1
          exact_mod_cast h1.symm
        simp [hm0]
    | succ k =>
        have hmk : ((k + 1 : ℕ) : ℚ) = (m : ℚ) := by
          have : ((k + 1 : ℕ) : ℤ) = m := by rw [← hk]; exact Int.toNat_of_nonneg hm
          exact_mod_cast this
        rw [Derivation.leibniz_pow, nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]
        change X * (((k + 1 : ℕ) : PowerSeries ℚ) * (G ^ k * derivative ℚ G)) = _
        calc
          X * (((k + 1 : ℕ) : PowerSeries ℚ) * (G ^ k * derivative ℚ G))
            = ((k + 1 : ℕ) : PowerSeries ℚ) * G ^ k * (X * derivative ℚ G) := by ring
          _ = ((k + 1 : ℕ) : PowerSeries ℚ) * G ^ k * (C (d : ℚ) * X ^ d * G * G) := by
                rw [hdG]
          _ = G ^ (k + 1) * (C ((d : ℚ) * (m : ℚ)) * (X ^ d * G)) := by
                rw [pow_succ, ← hmk, map_mul, show ((k + 1 : ℕ) : PowerSeries ℚ) =
                  C ((k + 1 : ℕ) : ℚ) by rw [map_natCast]]
                ring
  · cases hk : (-m).toNat with
    | zero =>
        have hm0 : (m : ℚ) = 0 := by
          have h1 : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
          rw [hk] at h1
          have hmz : m = 0 := by omega
          exact_mod_cast hmz
        simp [hm0]
    | succ k =>
        have hmk : ((k + 1 : ℕ) : ℚ) = -(m : ℚ) := by
          have : ((k + 1 : ℕ) : ℤ) = -m := by rw [← hk]; exact Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [Derivation.leibniz_pow, nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]
        calc
          X * (((k + 1 : ℕ) : PowerSeries ℚ) * ((1 - X ^ d) ^ k *
              derivative ℚ (1 - X ^ d)))
            = ((k + 1 : ℕ) : PowerSeries ℚ) * (1 - X ^ d) ^ k *
                (X * derivative ℚ (1 - X ^ d)) := by ring
          _ = ((k + 1 : ℕ) : PowerSeries ℚ) * (1 - X ^ d) ^ k *
                (-C (d : ℚ) * X ^ d) := by rw [hd_one_sub]
          _ = ((k + 1 : ℕ) : PowerSeries ℚ) * (1 - X ^ d) ^ k *
                (-C (d : ℚ) * X ^ d) * ((1 - X ^ d) * G) := by
                rw [hG, mul_one]
          _ = (1 - X ^ d) ^ (k + 1) *
                (C ((d : ℚ) * (m : ℚ)) * (X ^ d * G)) := by
                have hm_eq : C (m : ℚ) = -((k + 1 : ℕ) : PowerSeries ℚ) := by
                  have h1 : (m : ℚ) = -((k + 1 : ℕ) : ℚ) := by linarith
                  rw [h1, map_neg, map_natCast]
                rw [pow_succ, map_mul, hm_eq]
                ring

/-- Product rule for `X * (∏ f_i)' = (∏ f_i) * ∑ (X * f_i' / f_i)`. -/
private lemma r5 (N : ℕ) (M : ℕ → ℤ) :
    X * derivative ℚ (∏ d ∈ Icc 1 N, q3 d (M d)) =
      (∏ d ∈ Icc 1 N, q3 d (M d)) *
        ∑ d ∈ Icc 1 N,
          mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (M d : ℚ)) else 0 := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : N + 1 ∉ Icc 1 N := by simp
      rw [hIcc, prod_insert hnot, sum_insert hnot, Derivation.leibniz,
          smul_eq_mul, smul_eq_mul, mul_add]
      set P := ∏ d ∈ Icc 1 N, q3 d (M d)
      set F := q3 (N + 1) (M (N + 1))
      have hF := r2 (N + 1) (by omega) (M (N + 1))
      calc
        X * (F * derivative ℚ P) +
            X * (P * derivative ℚ F)
          = F * (X * derivative ℚ P) +
              P * (X * derivative ℚ F) := by ring
        _ = F * (P * ∑ d ∈ Icc 1 N,
                mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (M d : ℚ)) else 0) +
              P * (F * mk fun n =>
                if n ≠ 0 ∧ (N + 1) ∣ n then (((N + 1 : ℕ) : ℚ) * (M (N + 1) : ℚ)) else 0) := by
              rw [ih, hF]
        _ = F * P * (mk (fun n =>
                if n ≠ 0 ∧ (N + 1) ∣ n then (((N + 1 : ℕ) : ℚ) * (M (N + 1) : ℚ)) else 0) +
              ∑ d ∈ Icc 1 N,
                mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (M d : ℚ)) else 0) := by
              ring

/-- **Direction ⇒**: If `expLogSeries C` has integer coefficients, then there exists `M : ℕ → ℤ`
such that `C n = ∑_{d ∣ n} d * M d` for all `n ≥ 1`! -/
private lemma q9 (C : ℕ → ℤ)
    (hC : isIntegerSeries (expLogSeries C)) :
    ∃ M : ℕ → ℤ, ∀ n : ℕ, 1 ≤ n → C n = ∑ d ∈ Nat.divisors n, (d : ℤ) * M d := by
  -- Greedy construction: for each `N`, there exists `M : ℕ → ℤ` such that
  -- `∏_{d=1}^N q3 d (M d)` agrees with `expLogSeries C` on all `n ≤ N`!
  -- Actually define `M` by strong recursion using `Classical.choose` on the remainder series!
  -- Even simpler: prove by induction on `N` that there exists `M : ℕ → ℤ` with
  -- `∀ n, 1 ≤ n → n ≤ N → C n = ∑ d ∈ Nat.divisors n, (d : ℤ) * M d`!
  -- Wait: since `M n` is UNIQUELY determined by `C` (`n * M n = C n - ∑_{d ∣ n, d < n} d * M d`),
  -- we can just define `M` directly by strong recursion in `ℚ` and prove `M n ∈ ℤ`!
  have hM_exists : ∀ N : ℕ, ∃ M : ℕ → ℤ,
      ∀ n : ℕ, n ≤ N →
        coeff n (∏ d ∈ Icc 1 N, q3 d (M d)) =
          coeff n (expLogSeries C) := by
    intro N
    induction N with
    | zero =>
        refine ⟨fun _ => 0, fun n hn => ?_⟩
        have hn0 : n = 0 := by omega
        subst hn0
        simp [expLogSeries, expLogCoeffs]
    | succ N ih =>
        obtain ⟨M, hM⟩ := ih
        set P := ∏ d ∈ Icc 1 N, q3 d (M d)
        have hP_int : isIntegerSeries P :=
          r4 _ _ fun d _ => e2 d (M d)
        obtain ⟨zE, hzE⟩ := hC (N + 1)
        obtain ⟨zP, hzP⟩ := hP_int (N + 1)
        let m : ℤ := zE - zP
        let M' : ℕ → ℤ := Function.update M (N + 1) m
        refine ⟨M', fun n hn => ?_⟩
        have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnot : N + 1 ∉ Icc 1 N := by simp
        rw [hIcc, prod_insert hnot]
        have hprod_eq : ∏ d ∈ Icc 1 N, q3 d (M' d) = P := by
          refine prod_congr rfl fun d hd => ?_
          have hne : d ≠ N + 1 := by have := (mem_Icc.mp hd).2; omega
          simp [M', hne]
        rw [hprod_eq]
        have hM'N : M' (N + 1) = m := Function.update_self (N + 1) m M
        rw [hM'N]
        -- Compute `coeff k (q3 (N + 1) m)` for `k ≤ N + 1`:
        -- `1` at `k = 0`, `m` at `k = N + 1`, `0` for `0 < k < N + 1`!
        have hF_coeff : ∀ k ≤ N + 1,
            coeff k (q3 (N + 1) m) =
              if k = 0 then 1 else if k = N + 1 then (m : ℚ) else 0 := by
          intro k hk
          cases k with
          | zero =>
              simp [w4 (N + 1) (by omega) m]
          | succ k =>
              have hode := congr_arg (coeff (k + 1))
                (r2 (N + 1) (by omega) m)
              rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
                  Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun i j => coeff i (q3 (N + 1) m) *
                      coeff j (mk fun r =>
                        if r ≠ 0 ∧ (N + 1) ∣ r then (((N + 1 : ℕ) : ℚ) * (m : ℚ)) else 0))] at hode
              by_cases hkN : k + 1 = N + 1
              · rw [hkN] at hode ⊢
                rw [sum_range_succ'] at hode
                have htail :
                    ∑ j ∈ range (N + 1),
                      coeff (j + 1) (q3 (N + 1) m) *
                        coeff (N + 1 - (j + 1)) (mk fun r =>
                          if r ≠ 0 ∧ (N + 1) ∣ r then (((N + 1 : ℕ) : ℚ) * (m : ℚ)) else 0) = 0 := by
                  refine sum_eq_zero fun j hj => ?_
                  rw [coeff_mk]
                  have hlt : N + 1 - (j + 1) < N + 1 := by omega
                  have hnotd : ¬ (N + 1 - (j + 1) ≠ 0 ∧ (N + 1) ∣ (N + 1 - (j + 1))) := by
                    rintro ⟨hne, hd⟩
                    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd) (by omega)
                  rw [if_neg hnotd, mul_zero]
                rw [htail, zero_add, Nat.sub_zero, w4 (N + 1) (by omega) m,
                    one_mul, coeff_mk] at hode
                simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, dvd_refl, and_self,
                  ↓reduceIte] at hode ⊢
                have hkN_q : ((k : ℚ) + 1) = ((N + 1 : ℕ) : ℚ) := by exact_mod_cast hkN
                rw [hkN_q] at hode
                have hpos : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
                exact mul_left_cancel₀ hpos (by linarith)
              · have hzero :
                    ∑ j ∈ range (k + 2),
                      coeff j (q3 (N + 1) m) *
                        coeff (k + 1 - j) (mk fun r =>
                          if r ≠ 0 ∧ (N + 1) ∣ r then (((N + 1 : ℕ) : ℚ) * (m : ℚ)) else 0) = 0 := by
                  refine sum_eq_zero fun j hj => ?_
                  rw [coeff_mk]
                  have hnotd : ¬ (k + 1 - j ≠ 0 ∧ (N + 1) ∣ (k + 1 - j)) := by
                    rintro ⟨hne, hd⟩
                    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd) (by omega)
                  rw [if_neg hnotd, mul_zero]
                rw [hzero] at hode
                have hpos : ((k : ℚ) + 1) ≠ 0 := by positivity
                simp only [Nat.succ_ne_zero, hkN, ↓reduceIte]
                exact (mul_eq_zero.mp hode).resolve_right hpos
        rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (q3 (N + 1) m) * coeff j P)]
        by_cases hnN : n = N + 1
        · subst hnN
          rw [sum_range_succ', sum_range_succ]
          have hmid :
              ∑ k ∈ range N,
                coeff (k + 1) (q3 (N + 1) m) * coeff (N + 1 - (k + 1)) P = 0 := by
            refine sum_eq_zero fun k hk => ?_
            have hkl : k < N := mem_range.mp hk
            rw [hF_coeff (k + 1) (by omega), if_neg (Nat.succ_ne_zero k),
                if_neg (by omega : k + 1 ≠ N + 1), zero_mul]
          rw [hmid, zero_add, hF_coeff 0 (by omega), hF_coeff (N + 1) (le_refl _),
              Nat.sub_zero, Nat.sub_self]
          have hP0 : coeff 0 P = 1 := by
            rw [hM 0 (Nat.zero_le N), expLogSeries, coeff_mk, expLogCoeffs]
          simp only [↓reduceIte, Nat.succ_ne_zero, one_mul, hP0, mul_one]
          rw [hzP, hzE]
          simp only [m, Int.cast_sub]
          ring
        · rw [sum_range_succ']
          have htail :
              ∑ k ∈ range n,
                coeff (k + 1) (q3 (N + 1) m) * coeff (n - (k + 1)) P = 0 := by
            refine sum_eq_zero fun k hk => ?_
            have hkl : k < n := mem_range.mp hk
            rw [hF_coeff (k + 1) (by omega), if_neg (Nat.succ_ne_zero k),
                if_neg (by omega : k + 1 ≠ N + 1), zero_mul]
          rw [htail, zero_add, hF_coeff 0 (by omega), Nat.sub_zero]
          simp only [↓reduceIte, one_mul]
          exact hM n (by omega)
  -- Define `M_nat n` by extracting `M_N n` from `hM_exists n` (it is unique for `d ≤ N`)!
  -- Actually we can show that for any `N` and `M` from `hM_exists N`,
  -- `C n = ∑ d ∈ Nat.divisors n, (d : ℤ) * M d` for all `1 ≤ n ≤ N`!
  -- Even cleaner: prove `∀ N, ∃ M : ℕ → ℤ, ∀ n, 1 ≤ n → n ≤ N → C n = ∑ d ∈ Nat.divisors n, d * M d`,
  -- AND note `M d` is uniquely determined by `C` (Möbius inversion / strong recursion)!
  have hM_div : ∀ (N : ℕ) (M : ℕ → ℤ),
      (∀ n ≤ N, coeff n (∏ d ∈ Icc 1 N, q3 d (M d)) =
        coeff n (expLogSeries C)) →
      ∀ n : ℕ, 1 ≤ n → n ≤ N → C n = ∑ d ∈ Nat.divisors n, (d : ℤ) * M d := by
    intro N M hM n hn1 hnN
    induction n using Nat.strong_induction_on with
    | h n ih =>
      set P := ∏ d ∈ Icc 1 N, q3 d (M d)
      have hP_ode := congr_arg (coeff n) (r5 N M)
      have hE_ode := congr_arg (coeff n) (t4 C)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [coeff_succ_X_mul, coeff_derivative] at hP_ode hE_ode
      rw [hM (m + 1) hnN] at hP_ode
      have heq := hP_ode.symm.trans hE_ode
      rw [coeff_mul, coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i P *
              coeff j (∑ d ∈ Icc 1 N,
                mk fun r => if r ≠ 0 ∧ d ∣ r then ((d : ℚ) * (M d : ℚ)) else 0)),
          Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (expLogSeries C) *
              coeff j (mk fun r => if r = 0 then 0 else (C r : ℚ)))] at heq
      conv_lhs at heq => rw [sum_range_succ']
      conv_rhs at heq => rw [sum_range_succ']
      have htail :
          ∑ k ∈ range (m + 1),
            coeff (k + 1) P *
              coeff (m + 1 - (k + 1)) (∑ d ∈ Icc 1 N,
                mk fun r => if r ≠ 0 ∧ d ∣ r then ((d : ℚ) * (M d : ℚ)) else 0) =
          ∑ k ∈ range (m + 1),
            coeff (k + 1) (expLogSeries C) *
              coeff (m + 1 - (k + 1)) (mk fun r => if r = 0 then 0 else (C r : ℚ)) := by
        refine sum_congr rfl fun k hk => ?_
        have hkl : k < m + 1 := mem_range.mp hk
        rw [hM (k + 1) (by omega)]
        congr 1
        by_cases hkm : k = m
        · subst hkm; simp [map_sum]
        · have hpos : 1 ≤ m + 1 - (k + 1) := by omega
          have hne : m + 1 - (k + 1) ≠ 0 := by omega
          rw [map_sum, coeff_mk]
          simp only [hne, ne_eq, not_false_eq_true, true_and, ↓reduceIte, coeff_mk]
          rw [← sum_filter]
          have hfilt : (Icc 1 N).filter (fun d => d ∣ m + 1 - (k + 1)) =
              Nat.divisors (m + 1 - (k + 1)) := by
            ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
            constructor
            · intro ⟨_, hd⟩; exact ⟨hd, hne⟩
            · intro ⟨hd, _⟩
              exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos,
                le_trans (Nat.le_of_dvd hpos hd) (by omega)⟩, hd⟩
          rw [hfilt, ih (m + 1 - (k + 1)) (by omega) hpos (by omega), Int.cast_sum]
          refine sum_congr rfl fun d _ => by push_cast; ring
      rw [htail, Nat.sub_zero, hM 0 (Nat.zero_le N)] at heq
      have hE0 : coeff 0 (expLogSeries C) = 1 := by simp [expLogSeries, expLogCoeffs]
      rw [hE0, one_mul, one_mul] at heq
      have hterm :
          coeff (m + 1) (∑ d ∈ Icc 1 N,
            mk fun r => if r ≠ 0 ∧ d ∣ r then ((d : ℚ) * (M d : ℚ)) else 0) =
          coeff (m + 1) (mk fun r => if r = 0 then 0 else (C r : ℚ)) := by
        linarith
      rw [map_sum, coeff_mk] at hterm
      simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, true_and, ↓reduceIte,
        coeff_mk] at hterm
      rw [← sum_filter] at hterm
      have hfilt : (Icc 1 N).filter (fun d => d ∣ m + 1) = Nat.divisors (m + 1) := by
        ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · intro ⟨_, hd⟩; exact ⟨hd, Nat.succ_ne_zero m⟩
        · intro ⟨hd, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
            le_trans (Nat.le_of_dvd (by omega) hd) hnN⟩, hd⟩
      rw [hfilt] at hterm
      have hq : ((C (m + 1) : ℤ) : ℚ) = ((∑ d ∈ Nat.divisors (m + 1), (d : ℤ) * M d : ℤ) : ℚ) := by
        rw [Int.cast_sum, ← hterm]
        refine sum_congr rfl fun d _ => by push_cast; ring
      exact_mod_cast hq
  -- Global `M`: for each `d`, pick `M_d` from `hM_exists d` (and show `M_N d = M_d d` for all `d ≤ N`)!
  choose Mfam hMfam using hM_exists
  refine ⟨fun d => Mfam d d, fun n hn => ?_⟩
  have huniq : ∀ (N₁ N₂ : ℕ) (M₁ M₂ : ℕ → ℤ),
      (∀ k, 1 ≤ k → k ≤ N₁ → C k = ∑ d ∈ Nat.divisors k, (d : ℤ) * M₁ d) →
      (∀ k, 1 ≤ k → k ≤ N₂ → C k = ∑ d ∈ Nat.divisors k, (d : ℤ) * M₂ d) →
      ∀ d, 1 ≤ d → d ≤ N₁ → d ≤ N₂ → M₁ d = M₂ d := by
    intro N₁ N₂ M₁ M₂ h1 h2 d hd1 hdN₁ hdN₂
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have heq := (h1 d hd1 hdN₁).symm.trans (h2 d hd1 hdN₂)
      have hmem : d ∈ Nat.divisors d := Nat.mem_divisors.mpr ⟨dvd_refl d, by omega⟩
      rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem] at heq
      have hrest :
          ∑ x ∈ (Nat.divisors d).erase d, (x : ℤ) * M₁ x =
          ∑ x ∈ (Nat.divisors d).erase d, (x : ℤ) * M₂ x := by
        refine sum_congr rfl fun x hx => ?_
        have hne : x ≠ d := (mem_erase.mp hx).1
        have hxd : x ∣ d := (Nat.mem_divisors.mp (mem_erase.mp hx).2).1
        have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hxd (by omega)
        have hxlt : x < d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hxd) hne
        rw [ih x hxlt hx1 (by omega) (by omega)]
      rw [hrest] at heq
      have hmul : (d : ℤ) * M₁ d = (d : ℤ) * M₂ d := by linarith
      exact mul_left_cancel₀ (by omega : (d : ℤ) ≠ 0) hmul
  have hn_eq := hM_div n (Mfam n) (hMfam n) n hn (le_refl n)
  rw [hn_eq]
  refine sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
  congr 1
  exact huniq n d (Mfam n) (Mfam d)
    (hM_div n (Mfam n) (hMfam n)) (hM_div d (Mfam d) (hMfam d)) d hd1 hdle (le_refl d)

/-- Gauss congruence from Euler decomposition:
if `C n = ∑_{d ∣ n} d * M d`, then `p^r ∣ (C (p^r * m) - C (p^(r-1) * m))` for `p` prime, `r ≥ 1`, `p ∤ m`. -/
private lemma e4 (C M : ℕ → ℤ)
    (hCM : ∀ n : ℕ, 1 ≤ n → C n = ∑ d ∈ Nat.divisors n, (d : ℤ) * M d)
    {p r m : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    ((p ^ r : ℕ) : ℤ) ∣ (C (p ^ r * m) - C (p ^ (r - 1) * m)) := by
  have hpos1 : 1 ≤ p ^ r * m := Nat.mul_pos (pow_pos hp.pos r) hm
  have hpos2 : 1 ≤ p ^ (r - 1) * m := Nat.mul_pos (pow_pos hp.pos (r - 1)) hm
  rw [hCM _ hpos1, hCM _ hpos2]
  have hsub : Nat.divisors (p ^ (r - 1) * m) ⊆ Nat.divisors (p ^ r * m) := by
    intro d hd
    have hdiv := (Nat.mem_divisors.mp hd).1
    refine Nat.mem_divisors.mpr ⟨dvd_trans hdiv ?_, by omega⟩
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) m
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  refine dvd_sum fun d hd => ?_
  have hmem1 := (mem_sdiff.mp hd).1
  have hnot2 := (mem_sdiff.mp hd).2
  have hd_div : d ∣ p ^ r * m := (Nat.mem_divisors.mp hmem1).1
  have hd_ndiv : ¬ d ∣ p ^ (r - 1) * m := fun h => hnot2 (Nat.mem_divisors.mpr ⟨h, by omega⟩)
  have hpr_dvd : p ^ r ∣ d := by
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_div hpos1
    have hcop : Nat.Coprime (p ^ r) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left r
    -- Write `d = g * u` where `g = gcd(d, p^r)` divides `p^r` and `u` divides `m`!
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd_div
    have hpow := (Nat.dvd_prime_pow hp).mp ha
    obtain ⟨k, hk, rfl⟩ := hpow
    by_cases hkr : k = r
    · subst hkr; exact dvd_mul_right (p ^ k) b
    · exfalso; apply hd_ndiv
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) hb
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpr_dvd) (M d)

/-- Binomial lifting: for any `b : ℤ`, prime `p`, `r ≥ 1`, `p^r ∣ (b^(p^r) - b^(p^(r-1)))`. -/
private lemma r3 {p : ℕ} (hp : p.Prime) (b : ℤ) :
    ∀ r : ℕ, 1 ≤ r → ((p ^ r : ℕ) : ℤ) ∣ (b ^ (p ^ r) - b ^ (p ^ (r - 1)))
  | 0, h => by omega
  | 1, _ => by
      simp only [pow_one, Nat.sub_self, pow_zero]
      have : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [ZMod.pow_card]
  | r + 2, _ => by
      have ih := r3 hp b (r + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      obtain ⟨t, ht⟩ := ih
      set u : ℤ := b ^ (p ^ r)
      have hbu : b ^ (p ^ (r + 1)) = u + ((p ^ (r + 1) : ℕ) : ℤ) * t := by linarith
      have hpow1 : b ^ (p ^ (r + 2)) = (b ^ (p ^ (r + 1))) ^ p := by
        rw [← pow_mul, ← pow_succ]
      have hpow2 : b ^ (p ^ (r + 1)) = u ^ p := by
        simp only [u, ← pow_mul, ← pow_succ]
      have hr2 : r + 2 - 1 = r + 1 := by omega
      rw [hr2, hpow1]
      nth_rw 1 [hbu]
      rw [add_comm u, add_pow, sum_range_succ', Nat.sub_zero, ← hpow2]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul,
        add_sub_cancel_right]
      refine dvd_sum fun j hj => ?_
      have hjlt : j < p := mem_range.mp hj
      by_cases hjp : j + 1 = p
      · rw [hjp]
        have hdvd : ((p ^ (r + 2) : ℕ) : ℤ) ∣ (((p ^ (r + 1) : ℕ) : ℤ) * t) ^ p := by
          rw [mul_pow, ← Nat.cast_pow, ← pow_mul]
          refine dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p ?_)) _
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      · have hch : p ∣ Nat.choose p (j + 1) := hp.dvd_choose_self (by omega) (by omega)
        have hch_z : (p : ℤ) ∣ (Nat.choose p (j + 1) : ℤ) := Int.natCast_dvd_natCast.mpr hch
        have hpow_z : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (((p ^ (r + 1) : ℕ) : ℤ) * t) ^ (j + 1) := by
          conv_rhs => rw [pow_succ']
          exact dvd_mul_of_dvd_left (dvd_mul_right _ t) _
        have hprod : ((p ^ (r + 2) : ℕ) : ℤ) ∣
            (((p ^ (r + 1) : ℕ) : ℤ) * t) ^ (j + 1) * (Nat.choose p (j + 1) : ℤ) := by
          rw [pow_succ, Nat.cast_mul]
          exact mul_dvd_mul hpow_z hch_z
        have hre : (((p ^ (r + 1) : ℕ) : ℤ) * t) ^ (j + 1) * u ^ (p - (j + 1)) *
            (Nat.choose p (j + 1) : ℤ) =
            u ^ (p - (j + 1)) * ((((p ^ (r + 1) : ℕ) : ℤ) * t) ^ (j + 1) * (Nat.choose p (j + 1) : ℤ)) := by
          ring
        rw [hre]
        exact dvd_mul_of_dvd_right hprod _

/-! ### Part 1: `p`-integrality of rationals -/

private def q4 (p : ℕ) (q : ℚ) : Prop :=
  ∃ (num : ℤ) (den : ℕ), ¬ p ∣ den ∧ q = (num : ℚ) / (den : ℚ)

private lemma q6 {p : ℕ} (hp : p.Prime) (z : ℤ) : q4 p (z : ℚ) :=
  ⟨z, 1, hp.not_dvd_one, by simp⟩

private lemma w0 {p : ℕ} (hp : p.Prime) : q4 p 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

private lemma r0 {p : ℕ} {x : ℚ} (hx : q4 p x) : q4 p (-x) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  exact ⟨-a, b, hb, by push_cast; ring⟩

private lemma r9 {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : q4 p x) (hy : q4 p y) :
    q4 p (x + y) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by intro h; subst h; exact hb (dvd_zero p))
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by intro h; subst h; exact hd (dvd_zero p))
  refine ⟨a * d + c * b, b * d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
  push_cast; field_simp [hb0, hd0]

private lemma t0 {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : q4 p x) (hy : q4 p y) :
    q4 p (x - y) := by
  rw [sub_eq_add_neg]; exact r9 hp hx (r0 hy)

private lemma w3 {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : q4 p x) (hy : q4 p y) :
    q4 p (x * y) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  refine ⟨a * c, b * d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
  push_cast; ring

private lemma y1 {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : q4 p x) :
    ∀ k : ℕ, q4 p (x ^ k)
  | 0 => by simpa using q6 hp 1
  | k + 1 => by rw [pow_succ]; exact w3 hp (y1 hp hx k) hx

private lemma q7 {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, q4 p (f i)) : q4 p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w0 hp
  | @insert a s has ih =>
      rw [sum_insert has]
      exact r9 hp (hf a (mem_insert_self a s))
        (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma r6 {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : q4 p x)
    {u : ℕ} (hu : ¬ p ∣ u) : q4 p (x / (u : ℚ)) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  refine ⟨a, b * u, fun h => (hp.dvd_mul.mp h).elim hb hu, ?_⟩
  rw [div_div, Nat.cast_mul]

private lemma q8 {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q4 p q) :
    ¬ p ∣ q.den := by
  obtain ⟨a, b, hb, heq⟩ := hq
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
  have h1 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq] at heq
    have hqd0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hbq0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
    field_simp [hqd0, hbq0] at heq
    linarith
  have hz : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h1
  intro hpd
  have hpdz : (p : ℤ) ∣ (q.den : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  have hprod : (p : ℤ) ∣ q.num * (b : ℤ) := by rw [hz]; exact dvd_mul_of_dvd_right hpdz a
  have hpn : (p : ℤ) ∣ q.num := by
    have hcop : IsCoprime (p : ℤ) (b : ℤ) := (hp.coprime_iff_not_dvd.mpr hb).isCoprime
    exact hcop.dvd_of_dvd_mul_right hprod
  have hp_num : p ∣ q.num.natAbs := by
    obtain ⟨t, ht⟩ := hpn
    exact ⟨t.natAbs, by
      have := congr_arg Int.natAbs ht
      simpa [Int.natAbs_mul] using this⟩
  have hcop_q : Nat.Coprime q.num.natAbs q.den := q.reduced
  exact hp.not_dvd_one (hcop_q ▸ Nat.dvd_gcd hp_num hpd)

private lemma w8 {q : ℚ} (h : ∀ p : ℕ, p.Prime → q4 p q) :
    ∃ z : ℤ, q = (z : ℚ) := by
  have hden : q.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact q8 hp (h p hp) hpd
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden]
  simp

private lemma t6 {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : q4 p x) :
    q4 p ((p : ℚ) * x / (p : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rwa [mul_div_cancel_left₀ _ hp0]

/-! ### Part 2: `p`-adic valuation of factorials `v_p(k!) ≤ k - 1` -/

private lemma e3 {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, (Nat.factorial k).factorization p = k / p + (Nat.factorial (k / p)).factorization p := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k),
          Finsupp.add_apply, ih]
      by_cases hdiv : p ∣ k + 1
      · obtain ⟨q, hq⟩ := hdiv
        have hq_pos : 1 ≤ q := by
          by_contra h0; have : q = 0 := by omega
          rw [this, mul_zero] at hq; omega
        have hdiv1 : (k + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left _ hp.pos]
        have hdiv0 : k / p = q - 1 := by
          have hkeq : k = p * (q - 1) + (p - 1) := by
            cases q with
            | zero => omega
            | succ q' => rw [Nat.mul_succ] at hq; simp only [Nat.add_sub_cancel]; have := hp.two_le; omega
          rw [hkeq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.two_le; omega), add_zero]
        have hfac_q : Nat.factorial q = q * Nat.factorial (q - 1) := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.factorial_succ]
        rw [Nat.succ_eq_add_one, hdiv1, hdiv0, hq, Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
            hp.factorization_self, hfac_q, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
            Finsupp.add_apply]
        omega
      · have hdiv_eq : (k + 1) / p = k / p := by
          have hmod : (k + 1) % p ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
          have h1 := Nat.div_add_mod k p
          have h2 := Nat.div_add_mod (k + 1) p
          have hlt1 := Nat.mod_lt k hp.pos
          have hlt2 := Nat.mod_lt (k + 1) hp.pos
          have hp1 : 1 ≤ (k + 1) % p := Nat.pos_of_ne_zero hmod
          by_contra hne
          have hlt : k / p < (k + 1) / p := lt_of_le_of_ne (Nat.div_le_div_right (by omega)) (Ne.symm hne)
          have : p * (k / p + 1) ≤ p * ((k + 1) / p) := Nat.mul_le_mul_left p hlt
          nlinarith
        rw [hdiv_eq, Nat.factorization_eq_zero_of_not_dvd hdiv, zero_add]

private lemma e5 {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → (Nat.factorial k).factorization p ≤ k - 1 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [e3 hp]
    by_cases hlt : k < p
    · rw [Nat.div_eq_of_lt hlt]; simp
    · have hq_pos : 1 ≤ k / p := Nat.div_pos (by omega) hp.pos
      have hq_lt : k / p < k := Nat.div_lt_self (by omega) hp.one_lt
      have ih' := ih (k / p) hq_lt hq_pos
      have h2q : 2 * (k / p) ≤ k := by
        have := Nat.mul_div_le k p
        have := hp.two_le
        nlinarith
      omega

private lemma e9 {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    q4 p ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ)) := by
  set F := Nat.factorial k
  set v := F.factorization p
  set u := F / p ^ v
  have hF_pos : 0 < F := Nat.factorial_pos k
  have hpow_dvd : p ^ v ∣ F := Nat.ordProj_dvd F p
  have hFu : p ^ v * u = F := Nat.mul_div_cancel' hpow_dvd
  have hpu : ¬ p ∣ u := by
    intro h
    have hpow1 : p ^ (v + 1) ∣ F := by
      rw [← hFu, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ v) h
    have hle := (hp.pow_dvd_iff_le_factorization hF_pos.ne').mp hpow1
    omega
  have hv_le : v ≤ k - 1 := e5 hp k hk
  refine ⟨((p ^ (k - 1 - v) : ℕ) : ℤ), u, hpu, ?_⟩
  have hF_cast : (F : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hFu.symm
  have hpv0 : (p : ℚ) ^ v ≠ 0 := by
    have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    positivity
  have hu0 : (u : ℚ) ≠ 0 := by
    exact_mod_cast (show u ≠ 0 by intro h; rw [h, mul_zero] at hFu; omega)
  have hexp : (p : ℚ) ^ (k - 1) = (p : ℚ) ^ (k - 1 - v) * (p : ℚ) ^ v := by
    rw [← pow_add]; congr 1; omega
  rw [show (Nat.factorial k : ℚ) = (F : ℚ) from rfl, hF_cast, hexp]
  push_cast
  field_simp [hpv0, hu0]

/-! ### Part 3: Formal `q0` and `q2 p` (i.e. `F(X^p)`) -/

private noncomputable def expCoeffs (G : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      (∑ k : Fin (n + 1),
        ((k.val + 1 : ℕ) : ℚ) * coeff (k.val + 1) G * expCoeffs G (n - k.val)) /
        ((n + 1 : ℕ) : ℚ)
termination_by n => n
decreasing_by
  have := k.isLt
  omega

private noncomputable def q0 (G : PowerSeries ℚ) : PowerSeries ℚ :=
  mk (expCoeffs G)

private lemma q5 (G : PowerSeries ℚ) :
    coeff 0 (q0 G) = 1 := by
  rw [q0, coeff_mk, expCoeffs]

private lemma w6 (G : PowerSeries ℚ) :
    X * derivative ℚ (q0 G) =
      q0 G * (X * derivative ℚ G) := by
  apply ext; intro n
  cases n with
  | zero =>
      rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, map_mul,
          ← coeff_zero_eq_constantCoeff, coeff_zero_X_mul, mul_zero]
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, q0,
          coeff_mk, coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (mk (expCoeffs G)) *
              coeff j (X * derivative ℚ G))]
      rw [expCoeffs]
      have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [div_mul_cancel₀ _ hpos]
      rw [sum_range_succ, Nat.sub_self, coeff_zero_X_mul, mul_zero, add_zero]
      rw [Fin.sum_univ_eq_sum_range
        (fun k => ((k : ℚ) + 1) * coeff (k + 1) G * expCoeffs G (n - k)) (n + 1)]
      rw [← sum_range_reflect
        (fun k => ((k : ℚ) + 1) * coeff (k + 1) G * expCoeffs G (n - k)) (n + 1)]
      refine sum_congr rfl fun i hi => ?_
      have hilt : i < n + 1 := mem_range.mp hi
      rw [coeff_mk]
      have h1 : n + 1 - 1 - i + 1 = n + 1 - i := by omega
      have h2 : n - (n + 1 - 1 - i) = i := by omega
      have h3 : n + 1 - i = (n - i) + 1 := by omega
      rw [h1, h2, h3, coeff_succ_X_mul, coeff_derivative]
      have h4 : ((n + 1 - 1 - i : ℕ) : ℚ) + 1 = ((n - i : ℕ) : ℚ) + 1 := by
        rw [show n + 1 - 1 - i = n - i by omega]
      rw [h4]
      ring

private lemma e8 {G F : PowerSeries ℚ} {N : ℕ}
    (h0 : coeff 0 F = 1)
    (hode : ∀ n, 1 ≤ n → n ≤ N →
      coeff n (X * derivative ℚ F) =
      coeff n (F * (X * derivative ℚ G))) :
    ∀ n ≤ N, coeff n F = coeff n (q0 G) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h0, q5]
    | succ n =>
        have hF := hode (n + 1) (by omega) hn
        have hE := congr_arg (coeff (n + 1)) (w6 G)
        rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i F *
                coeff j (X * derivative ℚ G))] at hF
        rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (q0 G) *
                coeff j (X * derivative ℚ G))] at hE
        rw [sum_range_succ, Nat.sub_self, coeff_zero_X_mul, mul_zero, add_zero] at hF hE
        have hsum :
            ∑ k ∈ range (n + 1),
              coeff k F * coeff (n + 1 - k) (X * derivative ℚ G) =
            ∑ k ∈ range (n + 1),
              coeff k (q0 G) *
                coeff (n + 1 - k) (X * derivative ℚ G) := by
          refine sum_congr rfl fun k hk => ?_
          rw [ih k (mem_range.mp hk) (by have := mem_range.mp hk; omega)]
        rw [hsum, ← hE] at hF
        have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
        exact mul_right_cancel₀ hpos hF

private lemma w2 {G F : PowerSeries ℚ}
    (h0 : coeff 0 F = 1)
    (hode : X * derivative ℚ F =
      F * (X * derivative ℚ G)) :
    F = q0 G := by
  apply ext; intro n
  exact e8 h0 (fun m _ _ => congr_arg (coeff m) hode) n (le_refl n)

private lemma r8 (G₁ G₂ : PowerSeries ℚ) :
    q0 (G₁ + G₂) = q0 G₁ * q0 G₂ := by
  symm
  apply w2
  · rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff,
        q5, q5, mul_one]
  · rw [Derivation.leibniz, map_add, mul_add, mul_add]
    simp only [smul_eq_mul]
    have h1 := w6 G₁
    have h2 := w6 G₂
    calc
      X * (q0 G₁ * derivative ℚ (q0 G₂)) +
          X * (q0 G₂ * derivative ℚ (q0 G₁))
        = q0 G₁ * (X * derivative ℚ (q0 G₂)) +
            q0 G₂ * (X * derivative ℚ (q0 G₁)) := by ring
      _ = q0 G₁ * (q0 G₂ * (X * derivative ℚ G₂)) +
            q0 G₂ * (q0 G₁ * (X * derivative ℚ G₁)) := by
            rw [h1, h2]
      _ = q0 G₁ * q0 G₂ *
            (X * derivative ℚ G₁ +
             X * derivative ℚ G₂) := by ring

private lemma t8 : q0 0 = 1 := by
  symm
  apply w2
  · simp
  · simp

private lemma t7 (G : PowerSeries ℚ) (m : ℕ) :
    q0 (C (m : ℚ) * G) = (q0 G) ^ m := by
  induction m with
  | zero => simp [t8]
  | succ m ih =>
      rw [Nat.cast_succ, map_add, map_one, add_mul, one_mul, r8, ih, pow_succ]

/-- Formal substitution `F(X^p)`. -/
private noncomputable def q2 (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  mk fun n => if p ∣ n then coeff (n / p) F else 0

private lemma q1 (p : ℕ) (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (q2 p F) = if p ∣ n then coeff (n / p) F else 0 := by
  rw [q2, coeff_mk]

private lemma t2 {p : ℕ} (hp : 0 < p) (F G : PowerSeries ℚ) :
    q2 p (F * G) = q2 p F * q2 p G := by
  apply ext; intro n
  rw [q1]
  conv_rhs =>
    rw [coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (q2 p F) * coeff j (q2 p G))]
  by_cases hdiv : p ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hp]
    rw [coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i F * coeff j G)]
    have hsub : (range (m + 1)).image (fun k => p * k) ⊆ range (p * m + 1) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hkl : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      exact mem_range.mpr (by nlinarith)
    rw [← sum_subset hsub]
    · rw [sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp hab)]
      refine sum_congr rfl fun k hk => ?_
      have hkl : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hsub_eq : p * m - p * k = p * (m - k) := (Nat.mul_sub_left_distrib p m k).symm
      rw [q1, q1, hsub_eq]
      simp [dvd_mul_right, Nat.mul_div_cancel_left _ hp]
    · intro x hx hnot
      rw [q1]
      split_ifs with hpx
      · exfalso; apply hnot
        obtain ⟨k, rfl⟩ := hpx
        have hxl : p * k ≤ p * m := Nat.lt_succ_iff.mp (mem_range.mp hx)
        have hkl : k ≤ m := Nat.le_of_mul_le_mul_left hxl hp
        exact mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩
      · rw [zero_mul]
  · simp only [hdiv, ↓reduceIte]
    symm
    refine sum_eq_zero fun k hk => ?_
    have hkl : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [q1, q1]
    split_ifs with h1 h2
    · exfalso; apply hdiv
      rw [← Nat.add_sub_of_le hkl]
      exact dvd_add h1 h2
    · ring
    · ring
    · ring

private lemma t3 {p : ℕ} (hp : 0 < p) (F : PowerSeries ℚ) :
    ∀ k : ℕ, q2 p (F ^ k) = (q2 p F) ^ k := by
  intro k
  induction k with
  | zero =>
      apply ext; intro j
      rw [pow_zero, pow_zero, q1, coeff_one]
      by_cases hj : j = 0
      · subst hj; simp
      · rw [coeff_one, if_neg hj]
        by_cases hdiv : p ∣ j
        · rw [if_pos hdiv]
          obtain ⟨q, rfl⟩ := hdiv
          rw [Nat.mul_div_cancel_left _ hp, if_neg (fun h => hj (by rw [h, mul_zero]))]
        · rw [if_neg hdiv]
  | succ k ih => rw [pow_succ, pow_succ, t2 hp, ih]

private lemma w7 {p : ℕ} (hp : 0 < p) (F : PowerSeries ℚ) :
    X * derivative ℚ (q2 p F) =
      C (p : ℚ) * q2 p (X * derivative ℚ F) := by
  apply ext; intro n
  cases n with
  | zero =>
      rw [coeff_zero_X_mul, coeff_C_mul, q1]
      simp [coeff_zero_X_mul]
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, q1,
          coeff_C_mul, q1]
      by_cases hdiv : p ∣ n + 1
      · simp only [hdiv, ↓reduceIte]
        obtain ⟨m, hm⟩ := hdiv
        have hm_pos : 1 ≤ m := by
          by_contra h0; have : m = 0 := by omega
          rw [this, mul_zero] at hm; omega
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hdiv_eq : (n + 1) / p = m' + 1 := by rw [hm, Nat.mul_div_cancel_left _ hp]
        rw [hdiv_eq, coeff_succ_X_mul, coeff_derivative]
        have hcast : ((n : ℚ) + 1) = (p : ℚ) * ((m' : ℚ) + 1) := by exact_mod_cast hm
        rw [hcast]; ring
      · simp [hdiv]

private lemma t1 {p : ℕ} (hp : 0 < p) (G : PowerSeries ℚ) :
    q0 (q2 p G) = q2 p (q0 G) := by
  symm
  apply w2
  · rw [q1]; simp [q5]
  · rw [w7 hp, w7 hp, w6, t2 hp]
    ring

/-! ### Part 4: Dwork's Lemma -/

private lemma r1 {p N : ℕ} (hp : p.Prime) {F : PowerSeries ℚ}
    (hF0 : coeff 0 F = 0)
    (hFp : ∀ n ≤ N, q4 p (coeff n F)) :
    ∀ n, 1 ≤ n → n ≤ N → q4 p (coeff n (q0 (C (p : ℚ) * F)) / (p : ℚ)) := by
  have hFpow_pInt : ∀ (k n : ℕ), n ≤ N → q4 p (coeff n (F ^ k)) := by
    intro k
    induction k with
    | zero =>
        intro n _
        rw [pow_zero, coeff_one]
        split_ifs
        · exact q6 hp 1
        · exact w0 hp
    | succ k ih =>
        intro n hn
        rw [pow_succ, coeff_mul,
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (F ^ k) * coeff j F)]
        refine q7 hp _ _ fun j hj => ?_
        have hjl : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        exact w3 hp (ih j (by omega)) (hFp (n - j) (by omega))
  have hFpow_zero : ∀ (k n : ℕ), n < k → coeff n (F ^ k) = 0 := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
        intro n hn
        rw [pow_succ, coeff_mul,
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (F ^ k) * coeff j F)]
        refine sum_eq_zero fun j hj => ?_
        have hjl : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        by_cases hjn : j = n
        · subst hjn; rw [Nat.sub_self, hF0, mul_zero]
        · rw [ih j (by omega), zero_mul]
  let Etrunc : PowerSeries ℚ :=
    ∑ k ∈ range (N + 1),
      C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k
  have hE0 : coeff 0 Etrunc = 1 := by
    simp only [Etrunc, map_sum, coeff_C_mul]
    rw [sum_range_succ']
    have htail :
        ∑ k ∈ range N,
          ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) * coeff 0 (F ^ (k + 1)) = 0 := by
      refine sum_eq_zero fun k _ => ?_
      rw [hFpow_zero (k + 1) 0 (by omega), mul_zero]
    rw [htail, zero_add]
    simp
  have hE_ode : ∀ n, 1 ≤ n → n ≤ N →
      coeff n (X * derivative ℚ Etrunc) =
      coeff n (Etrunc * (X * derivative ℚ (C (p : ℚ) * F))) := by
    have hderiv_E :
        derivative ℚ Etrunc =
          C (p : ℚ) *
            (∑ k ∈ range N, C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k) *
            derivative ℚ F := by
      simp only [Etrunc, map_sum]
      rw [sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
        Derivation.map_one_eq_zero, add_zero, mul_sum, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul,
          mul_zero, add_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
      simp only [Nat.add_sub_cancel]
      have hc : C ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) *
          ((k + 1 : ℕ) : PowerSeries ℚ) =
          C (p : ℚ) * C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) := by
        rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = C ((k + 1 : ℕ) : ℚ) by rw [map_natCast],
            ← map_mul, ← map_mul]
        congr 1
        rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
        have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hpos]
      calc
        C ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) *
            (((k + 1 : ℕ) : PowerSeries ℚ) * (F ^ k * derivative ℚ F))
          = (C ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) *
              ((k + 1 : ℕ) : PowerSeries ℚ)) * (F ^ k * derivative ℚ F) := by ring
        _ = C (p : ℚ) * C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) *
              (F ^ k * derivative ℚ F) := by rw [hc]
        _ = C (p : ℚ) * (C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k) *
              derivative ℚ F := by ring
    have hE_split : Etrunc =
        (∑ k ∈ range N, C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k) +
        C ((p : ℚ) ^ N / (Nat.factorial N : ℚ)) * F ^ N :=
      sum_range_succ _ N
    have hderiv_C : derivative ℚ (C (p : ℚ) * F) =
        C (p : ℚ) * derivative ℚ F := by
      rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    intro n hn1 hnN
    rw [hderiv_E, hderiv_C]
    have hdiff :
        Etrunc * (X * (C (p : ℚ) * derivative ℚ F)) -
        X * (C (p : ℚ) *
          (∑ k ∈ range N, C ((p : ℚ) ^ k / (Nat.factorial k : ℚ)) * F ^ k) *
          derivative ℚ F) =
        C ((p : ℚ) ^ (N + 1) / (Nat.factorial N : ℚ)) *
          (F ^ N * (X * derivative ℚ F)) := by
      rw [hE_split]
      have hcp : C ((p : ℚ) ^ N / (Nat.factorial N : ℚ)) * C (p : ℚ) =
          C ((p : ℚ) ^ (N + 1) / (Nat.factorial N : ℚ)) := by
        rw [← map_mul]; congr 1; rw [pow_succ]; ring
      linear_combination (F ^ N * X * derivative ℚ F) * hcp
    have hzero : coeff n
        (C ((p : ℚ) ^ (N + 1) / (Nat.factorial N : ℚ)) *
          (F ^ N * (X * derivative ℚ F))) = 0 := by
      rw [coeff_C_mul, coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (F ^ N) * coeff j (X * derivative ℚ F))]
      have hsum0 :
          ∑ k ∈ range (n + 1),
            coeff k (F ^ N) * coeff (n - k) (X * derivative ℚ F) = 0 := by
        refine sum_eq_zero fun k hk => ?_
        have hkl : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        by_cases hkn : k = n
        · subst hkn; rw [Nat.sub_self, coeff_zero_X_mul, mul_zero]
        · rw [hFpow_zero N k (by omega), zero_mul]
      rw [hsum0, mul_zero]
    have hsub := congr_arg (coeff n) hdiff
    rw [map_sub, hzero] at hsub
    linarith
  have hE_eq := e8 hE0 hE_ode
  intro n hn1 hnN
  rw [← hE_eq n hnN]
  simp only [Etrunc, map_sum, coeff_C_mul]
  rw [sum_range_succ', add_div, sum_div]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    coeff_one, show n ≠ 0 by omega, ↓reduceIte, zero_div, add_zero]
  refine q7 hp _ _ fun k _ => ?_
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hrew : ((p : ℚ) ^ (k + 1) / (Nat.factorial (k + 1) : ℚ)) * coeff n (F ^ (k + 1)) / (p : ℚ) =
      ((p : ℚ) ^ k / (Nat.factorial (k + 1) : ℚ)) * coeff n (F ^ (k + 1)) := by
    rw [pow_succ]; field_simp [hp0]
  rw [hrew]
  exact w3 hp (by simpa using e9 hp (show 1 ≤ k + 1 by omega))
    (hFpow_pInt (k + 1) n hnN)

/-- Freshman's dream for `p`-integral power series: if `H` has `p`-integral coefficients `≤ n`,
then `([X^n] H^p - (if p ∣ n then ([X^(n/p)] H)^p else 0)) / p` is `p`-integral! -/
private lemma w5 {p n : ℕ} (hp : p.Prime) {H : PowerSeries ℚ}
    (hHp : ∀ j ≤ n, q4 p (coeff j H)) :
    q4 p ((coeff n (H ^ p) -
      if p ∣ n then (coeff (n / p) H) ^ p else 0) / (p : ℚ)) := by
  have hden_nd : ∀ j ∈ range (n + 1), ¬ p ∣ (coeff j H).den := fun j hj =>
    q8 hp (hHp j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  set D : ℕ := ∏ j ∈ range (n + 1), (coeff j H).den
  have hD_nd : ¬ p ∣ D := by
    intro h
    obtain ⟨j, hj, hjd⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp h
    exact hden_nd j hj hjd
  have hD0 : (D : ℚ) ≠ 0 := by
    exact_mod_cast (show D ≠ 0 by intro h; rw [h] at hD_nd; exact hD_nd (dvd_zero p))
  -- Build the integer polynomial `Pz ∈ ℤ[X]` agreeing with `D * H` through degree `n`!
  have hDH_int : ∀ j, ∃ z : ℤ, (if j ≤ n then (D : ℚ) * coeff j H else 0) = (z : ℚ) := by
    intro j
    by_cases hjn : j ≤ n
    · simp only [hjn, ↓reduceIte]
      have hmem : j ∈ range (n + 1) := mem_range.mpr (by omega)
      have hdiv : (coeff j H).den ∣ D := dvd_prod_of_mem _ hmem
      obtain ⟨c, hc⟩ := hdiv
      set x := coeff j H
      have hq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      have hqd0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
      refine ⟨x.num * (c : ℤ), ?_⟩
      calc (D : ℚ) * x
        _ = (x.den : ℚ) * (c : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
              rw [hc, Nat.cast_mul]; congr 1
        _ = ((x.num * (c : ℤ) : ℤ) : ℚ) := by
              push_cast; field_simp [hqd0]
    · exact ⟨0, by simp [hjn]⟩
  choose z hz using hDH_int
  let Pz : Polynomial ℤ := ∑ j ∈ range (n + 1), Polynomial.C (z j) * Polynomial.X ^ j
  have hPz_coeff : ∀ j ≤ n, (Pz.coeff j : ℚ) = (D : ℚ) * coeff j H := by
    intro j hj
    simp only [Pz, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [sum_eq_single j]
    · simp only [↓reduceIte, mul_one]; have := hz j; simpa [hj] using this.symm
    · intro b _ hne; simp [hne.symm]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have hPz_pow : ((Pz ^ p).coeff n : ℚ) = (D : ℚ) ^ p * coeff n (H ^ p) := by
    have hagree : ∀ (t r : ℕ), r ≤ n →
        coeff r ((Polynomial.toPowerSeries (Pz.map (Int.castRingHom ℚ))) ^ t) =
        coeff r ((C (D : ℚ) * H) ^ t) := by
      intro t
      induction t with
      | zero => intro r _; rfl
      | succ t iht =>
          intro r hr
          rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
              Nat.sum_antidiagonal_eq_sum_range_succ
                (fun a b => coeff a ((Polynomial.toPowerSeries (Pz.map (Int.castRingHom ℚ))) ^ t) *
                  coeff b (Polynomial.toPowerSeries (Pz.map (Int.castRingHom ℚ)))),
              Nat.sum_antidiagonal_eq_sum_range_succ
                (fun a b => coeff a ((C (D : ℚ) * H) ^ t) *
                  coeff b (C (D : ℚ) * H))]
          refine sum_congr rfl fun a ha => ?_
          have hal : a ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ha)
          rw [iht a (by omega), Polynomial.coeff_coe, Polynomial.coeff_map, Int.coe_castRingHom,
              coeff_C_mul]
          dsimp only
          rw [hPz_coeff (r - a) (by omega)]
    have h := hagree p n (le_refl n)
    rw [← Polynomial.coe_pow, ← Polynomial.map_pow, Polynomial.coeff_coe, Polynomial.coeff_map,
        Int.coe_castRingHom, mul_pow, ← map_pow, coeff_C_mul] at h
    exact h
  -- Reduce `Pz ^ p` modulo `p` in `(ZMod p)[X]` using `Finset.sum_pow_char`!
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (p : ℤ) ∣ ((Pz ^ p).coeff n - if p ∣ n then (z (n / p)) ^ p else 0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hpoly_mod : (Pz.map (Int.castRingHom (ZMod p))) ^ p =
        ∑ j ∈ range (n + 1), Polynomial.C ((z j : ZMod p) ^ p) * Polynomial.X ^ (p * j) := by
      have h1 : Pz.map (Int.castRingHom (ZMod p)) =
          ∑ j ∈ range (n + 1), Polynomial.C (z j : ZMod p) * Polynomial.X ^ j := by
        simp [Pz, Polynomial.map_sum]
      rw [h1, ← frobenius_def, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [frobenius_def, mul_pow, ← map_pow, ← pow_mul, mul_comm j p]
    have hc := congr_arg (fun Q : Polynomial (ZMod p) => Q.coeff n) hpoly_mod
    rw [← Polynomial.map_pow, Polynomial.coeff_map, Int.coe_castRingHom] at hc
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    rw [Int.cast_sub, hc]
    by_cases hdiv : p ∣ n
    · simp only [hdiv, ↓reduceIte, Int.cast_pow]
      obtain ⟨m, rfl⟩ := hdiv
      have hm_le : m ≤ p * m := Nat.le_mul_of_pos_left m hp.pos
      rw [sum_eq_single m]
      · simp [Nat.mul_div_cancel_left _ hp.pos]
      · intro b _ hne
        have : p * m ≠ p * b := fun h => hne (Nat.eq_of_mul_eq_mul_left hp.pos h).symm
        simp [this]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · simp only [hdiv, ↓reduceIte, Int.cast_zero, sub_zero]
      refine sum_eq_zero fun b _ => ?_
      have : n ≠ p * b := fun h => hdiv ⟨b, h⟩
      simp [this]
  obtain ⟨t, ht⟩ := hmod
  have hDp_nd : ¬ p ∣ D ^ p := fun h => hD_nd (hp.dvd_of_dvd_pow h)
  refine ⟨t, D ^ p, hDp_nd, ?_⟩
  have ht_q : ((Pz ^ p).coeff n : ℚ) - (if p ∣ n then ((z (n / p) : ℚ) ^ p) else 0) =
      (p : ℚ) * (t : ℚ) := by
    have : ((Pz ^ p).coeff n - if p ∣ n then (z (n / p)) ^ p else 0 : ℤ) = (p : ℤ) * t := ht
    have hq : (((Pz ^ p).coeff n - if p ∣ n then (z (n / p)) ^ p else 0 : ℤ) : ℚ) = (p : ℚ) * (t : ℚ) := by
      exact_mod_cast this
    rw [← hq]
    split_ifs <;> push_cast <;> ring
  rw [hPz_pow] at ht_q
  have hrhs : (if p ∣ n then (z (n / p) : ℚ) ^ p else 0) =
      (D : ℚ) ^ p * (if p ∣ n then (coeff (n / p) H) ^ p else 0) := by
    split_ifs
    · have hle : n / p ≤ n := Nat.div_le_self n p
      have hzn := hz (n / p)
      simp only [hle, ↓reduceIte] at hzn
      rw [← mul_pow, hzn]
    · ring
  rw [hrhs] at ht_q
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hDp0 : (D : ℚ) ^ p ≠ 0 := pow_ne_zero p hD0
  push_cast
  field_simp [hp0, hDp0]
  linarith

/-- Fermat's Little Theorem for `p`-integral rationals: `(x^p - x) / p` is `p`-integral! -/
private lemma t9 {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : q4 p x) :
    q4 p ((x ^ p - x) / (p : ℚ)) := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by intro h; subst h; exact hb (dvd_zero p))
  have : Fact p.Prime := ⟨hp⟩
  have hmod : (p : ℤ) ∣ (a ^ p - a * (b : ℤ) ^ (p - 1)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card]
    have hb_ne : (b : ZMod p) ≠ 0 := by
      intro h; exact hb ((ZMod.natCast_eq_zero_iff b p).mp h)
    rw [ZMod.pow_card_sub_one_eq_one hb_ne, mul_one, sub_self]
  obtain ⟨t, ht⟩ := hmod
  have hbp_nd : ¬ p ∣ b ^ p := fun h => hb (hp.dvd_of_dvd_pow h)
  refine ⟨t, b ^ p, hbp_nd, ?_⟩
  have ht_q : (a : ℚ) ^ p - (a : ℚ) * (b : ℚ) ^ (p - 1) = (p : ℚ) * (t : ℚ) := by exact_mod_cast ht
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hbp0 : (b : ℚ) ^ p ≠ 0 := pow_ne_zero p hb0
  have hbp_split : (b : ℚ) ^ p = (b : ℚ) * (b : ℚ) ^ (p - 1) := by
    rw [← pow_succ']; congr 1; have := hp.two_le; omega
  push_cast
  rw [div_pow]
  field_simp [hp0, hb0, hbp0]
  linear_combination (b : ℚ) * ht_q - (a : ℚ) * hbp_split

/-- **Dwork's Lemma (truncated)**: if `G(0) = 0` and `(G(X^p) - p * G(X)) / p` has `p`-integral
coefficients through degree `N`, then `q0 G` has `p`-integral coefficients through degree `N`! -/
private lemma y0 {p N : ℕ} (hp : p.Prime) {G : PowerSeries ℚ}
    (hG0 : coeff 0 G = 0)
    (hG : ∀ m, 1 ≤ m → m ≤ N →
      q4 p (coeff m (q2 p G - C (p : ℚ) * G) / (p : ℚ))) :
    ∀ n ≤ N, q4 p (coeff n (q0 G)) := by
  set H := q0 G
  let F : PowerSeries ℚ := mk fun m =>
    if m = 0 then 0 else coeff m (q2 p G - C (p : ℚ) * G) / (p : ℚ)
  have hF0 : coeff 0 F = 0 := by simp [F]
  have hFp : ∀ m ≤ N, q4 p (coeff m F) := by
    intro m hm
    rw [coeff_mk]
    split_ifs with h0
    · exact w0 hp
    · exact hG m (by omega) hm
  have hCF_eq : C (p : ℚ) * F = q2 p G - C (p : ℚ) * G := by
    apply ext; intro m
    rw [coeff_C_mul, coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, mul_zero, map_sub, q1, dvd_zero, Nat.zero_div,
        coeff_C_mul, hG0, sub_zero]
    · simp only [hm0, ↓reduceIte]
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hp0]
  set E := q0 (C (p : ℚ) * F)
  have hE0 : coeff 0 E = 1 := q5 _
  have hEp : ∀ m, 1 ≤ m → m ≤ N → q4 p (coeff m E / (p : ℚ)) :=
    r1 hp hF0 hFp
  have hH_rel : q2 p H = H ^ p * E := by
    rw [← t1 hp.pos G, ← t7 G p, ← r8]
    congr 1
    rw [hCF_eq]; ring
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
        rw [q5]; exact q6 hp 1
    | succ n' =>
        set n := n' + 1
        let Htrunc : PowerSeries ℚ := mk fun j => if j < n then coeff j H else 0
        have hHt_pInt : ∀ j, q4 p (coeff j Htrunc) := by
          intro j; rw [coeff_mk]
          split_ifs with hj
          · exact ih j hj (by omega)
          · exact w0 hp
        have hHt_pow_pInt : ∀ (k j : ℕ), q4 p (coeff j (Htrunc ^ k)) := by
          intro k
          induction k with
          | zero =>
              intro j; rw [pow_zero, coeff_one]
              split_ifs
              · exact q6 hp 1
              · exact w0 hp
          | succ k ihk =>
              intro j
              rw [pow_succ, coeff_mul,
                  Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun i r => coeff i (Htrunc ^ k) * coeff r Htrunc)]
              exact q7 hp _ _ fun i _ => w3 hp (ihk i) (hHt_pInt (j - i))
        have hHt0 : coeff 0 Htrunc = 1 := by
          rw [coeff_mk, if_pos (by omega : 0 < n), q5]
        let R : PowerSeries ℚ := H - Htrunc
        have hR_lt : ∀ j < n, coeff j R = 0 := by
          intro j hj
          rw [map_sub, coeff_mk, if_pos hj, sub_self]
        have hR_n : coeff n R = coeff n H := by
          rw [map_sub, coeff_mk, if_neg (by omega), sub_zero]
        have hR_pow_zero : ∀ (k j : ℕ), 2 ≤ k → j ≤ n → coeff j (R ^ k) = 0 := by
          intro k j hk hj
          obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
          rw [pow_add, sq, coeff_mul,
              Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i r => coeff i (R * R) * coeff r (R ^ k'))]
          refine sum_eq_zero fun i hi => ?_
          have hil : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have hRR : coeff i (R * R) = 0 := by
            rw [coeff_mul,
                Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a R * coeff b R)]
            refine sum_eq_zero fun a ha => ?_
            have hal : a ≤ i := Nat.lt_succ_iff.mp (mem_range.mp ha)
            by_cases han : a < n
            · rw [hR_lt a han, zero_mul]
            · rw [hR_lt (i - a) (by omega), mul_zero]
          rw [hRR, zero_mul]
        -- Expand `H ^ p = (R + Htrunc) ^ p` and read off coefficients `≤ n`!
        have hHp_eq : H ^ p = ∑ k ∈ range (p + 1),
            C ((Nat.choose p k : ℕ) : ℚ) * (R ^ k * Htrunc ^ (p - k)) := by
          have hHR : H = R + Htrunc := by simp [R]
          rw [hHR, add_pow]
          refine sum_congr rfl fun k _ => ?_
          rw [show ((Nat.choose p k : ℕ) : PowerSeries ℚ) = C ((Nat.choose p k : ℕ) : ℚ) by
            rw [map_natCast]]
          ring
        have hHp_lt : ∀ j < n, coeff j (H ^ p) = coeff j (Htrunc ^ p) := by
          intro j hj
          rw [hHp_eq, map_sum, sum_range_succ']
          have htail :
              ∑ k ∈ range p,
                coeff j (C ((Nat.choose p (k + 1) : ℕ) : ℚ) *
                  (R ^ (k + 1) * Htrunc ^ (p - (k + 1)))) = 0 := by
            refine sum_eq_zero fun k _ => ?_
            rw [coeff_C_mul, coeff_mul,
                Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a (R ^ (k + 1)) * coeff b (Htrunc ^ (p - (k + 1))))]
            have hsum0 :
                ∑ a ∈ range (j + 1),
                  coeff a (R ^ (k + 1)) * coeff (j - a) (Htrunc ^ (p - (k + 1))) = 0 := by
              refine sum_eq_zero fun a ha => ?_
              have hal : a ≤ j := Nat.lt_succ_iff.mp (mem_range.mp ha)
              have hRa : coeff a (R ^ (k + 1)) = 0 := by
                rw [pow_succ', coeff_mul,
                    Nat.sum_antidiagonal_eq_sum_range_succ
                      (fun u v => coeff u R * coeff v (R ^ k))]
                refine sum_eq_zero fun u hu => ?_
                have hul : u ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hu)
                rw [hR_lt u (by omega), zero_mul]
              rw [hRa, zero_mul]
            rw [hsum0, mul_zero]
          rw [htail, zero_add]
          simp
        have hHp_n : coeff n (H ^ p) =
            coeff n (Htrunc ^ p) + (p : ℚ) * coeff n H := by
          rw [hHp_eq, map_sum, sum_range_succ']
          obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
          rw [hp', sum_range_succ']
          have htail :
              ∑ k ∈ range p',
                coeff n (C ((Nat.choose (p' + 1) (k + 1 + 1) : ℕ) : ℚ) *
                  (R ^ (k + 1 + 1) * Htrunc ^ (p' + 1 - (k + 1 + 1)))) = 0 := by
            refine sum_eq_zero fun k _ => ?_
            rw [coeff_C_mul, coeff_mul,
                Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a (R ^ (k + 1 + 1)) *
                    coeff b (Htrunc ^ (p' + 1 - (k + 1 + 1))))]
            have hsum0 :
                ∑ a ∈ range (n + 1),
                  coeff a (R ^ (k + 1 + 1)) *
                    coeff (n - a) (Htrunc ^ (p' + 1 - (k + 1 + 1))) = 0 := by
              refine sum_eq_zero fun a ha => ?_
              have hal : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
              rw [hR_pow_zero (k + 1 + 1) a (by omega) hal, zero_mul]
            rw [hsum0, mul_zero]
          rw [htail, zero_add, ← hp']
          have hterm1 : coeff n (C ((Nat.choose p 1 : ℕ) : ℚ) *
              (R ^ 1 * Htrunc ^ (p - 1))) = (p : ℚ) * coeff n H := by
            rw [Nat.choose_one_right, pow_one, coeff_C_mul, coeff_mul,
                Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a R * coeff b (Htrunc ^ (p - 1))),
                sum_range_succ]
            have h0 : ∑ a ∈ range n, coeff a R * coeff (n - a) (Htrunc ^ (p - 1)) = 0 := by
              refine sum_eq_zero fun a ha => ?_
              rw [hR_lt a (mem_range.mp ha), zero_mul]
            rw [h0, zero_add, hR_n, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow,
                ← coeff_zero_eq_constantCoeff, hHt0, one_pow, mul_one]
          rw [hterm1]
          simp [add_comm]
        -- Extract `[X^n]` from `q2 p H = H ^ p * E`!
        have hrel_n := congr_arg (coeff n) hH_rel
        rw [q1, coeff_mul,
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (H ^ p) * coeff j E),
            sum_range_succ, Nat.sub_self, hE0, mul_one, hHp_n] at hrel_n
        have hsum_tail :
            ∑ k ∈ range n, coeff k (H ^ p) * coeff (n - k) E =
            ∑ k ∈ range n, coeff k (Htrunc ^ p) * coeff (n - k) E := by
          refine sum_congr rfl fun k hk => ?_
          rw [hHp_lt k (mem_range.mp hk)]
        rw [hsum_tail] at hrel_n
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hHn_eq : coeff n H =
            ((if p ∣ n then coeff (n / p) H else 0) - coeff n (Htrunc ^ p)) / (p : ℚ) -
            ∑ k ∈ range n, coeff k (Htrunc ^ p) * (coeff (n - k) E / (p : ℚ)) := by
          have hdiv_sum :
              ∑ k ∈ range n, coeff k (Htrunc ^ p) * (coeff (n - k) E / (p : ℚ)) =
              (∑ k ∈ range n, coeff k (Htrunc ^ p) * coeff (n - k) E) / (p : ℚ) := by
            rw [sum_div]
            refine sum_congr rfl fun k _ => by ring
          rw [hdiv_sum]
          field_simp [hp0]
          linarith
        rw [hHn_eq]
        refine t0 hp ?_ ?_
        · -- First term: combine `w5` and `t9`!
          have hfr := w5 (n := n) hp (fun j _ => hHt_pInt j)
          have hHt_div : (if p ∣ n then (coeff (n / p) Htrunc) ^ p else 0) =
              if p ∣ n then (coeff (n / p) H) ^ p else 0 := by
            split_ifs with hdiv
            · have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
              rw [coeff_mk, if_pos hlt]
            · rfl
          rw [hHt_div] at hfr
          by_cases hdiv : p ∣ n
          · simp only [hdiv, ↓reduceIte] at hfr ⊢
            have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
            have hfer := t9 hp (ih (n / p) hlt (by omega))
            have hrew : (coeff (n / p) H - coeff n (Htrunc ^ p)) / (p : ℚ) =
                -((coeff (n / p) H ^ p - coeff (n / p) H) / (p : ℚ)) -
                ((coeff n (Htrunc ^ p) - coeff (n / p) H ^ p) / (p : ℚ)) := by
              ring
            rw [hrew]
            exact t0 hp (r0 hfer) hfr
          · simp only [hdiv, ↓reduceIte, sub_zero] at hfr ⊢
            have hrew : (0 - coeff n (Htrunc ^ p)) / (p : ℚ) =
                -(coeff n (Htrunc ^ p) / (p : ℚ)) := by ring
            rw [hrew]
            exact r0 hfr
        · -- Second term: `∑_{k < n} coeff k (Htrunc ^ p) * (coeff (n - k) E / p)`
          refine q7 hp _ _ fun k hk => ?_
          have hkl : k < n := mem_range.mp hk
          exact w3 hp (hHt_pow_pInt p k) (hEp (n - k) (by omega) (by omega))

/-! ### Part 5: Binomial lifting in `PowerSeries ℤ` & Dwork criterion for `∑ f_n(X)^n X^n / n` -/

private lemma w9 {p : ℕ} (hp : p.Prime)
    {A B : PowerSeries ℚ}
    (hA : ∀ j, ∃ z : ℤ, coeff j A = (z : ℚ))
    (hB : ∀ j, ∃ z : ℤ, coeff j B = (z : ℚ))
    (hAB : ∀ j, q4 p ((coeff j A - coeff j B) / (p : ℚ))) :
    ∀ (v : ℕ) (j : ℕ), q4 p ((coeff j (A ^ (p ^ v)) - coeff j (B ^ (p ^ v))) /
      ((p ^ (v + 1) : ℕ) : ℚ)) := by
  -- Work via `D := A - B = C p * U` where `U` has integer coefficients!
  have hAB_int : ∀ j, ∃ t : ℤ, coeff j A - coeff j B = (p : ℚ) * (t : ℚ) := by
    intro j
    obtain ⟨za, hza⟩ := hA j
    obtain ⟨zb, hzb⟩ := hB j
    have hnd := q8 hp (hAB j)
    have hdiv : (p : ℤ) ∣ (za - zb) := by
      obtain ⟨num, den, hden, heq⟩ := hAB j
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hden0 : (den : ℚ) ≠ 0 := by
        exact_mod_cast (show den ≠ 0 by intro h; subst h; exact hden (dvd_zero p))
      rw [hza, hzb] at heq
      have h1 : ((za : ℚ) - (zb : ℚ)) * (den : ℚ) = (num : ℚ) * (p : ℚ) := by
        field_simp [hp0, hden0] at heq; linarith
      have hz : (za - zb) * (den : ℤ) = num * (p : ℤ) := by exact_mod_cast h1
      have hcop : IsCoprime (p : ℤ) (den : ℤ) := (hp.coprime_iff_not_dvd.mpr hden).isCoprime
      exact hcop.dvd_of_dvd_mul_right (by rw [hz]; exact dvd_mul_left (p : ℤ) num)
    obtain ⟨t, ht⟩ := hdiv
    refine ⟨t, ?_⟩
    rw [hza, hzb]; exact_mod_cast ht
  -- Lift `A = B + C (p : ℚ) * U` by induction on `v`!
  have hlift : ∀ v : ℕ, ∃ U : PowerSeries ℚ,
      (∀ j, ∃ z : ℤ, coeff j U = (z : ℚ)) ∧
      A ^ (p ^ v) = B ^ (p ^ v) + C ((p ^ (v + 1) : ℕ) : ℚ) * U := by
    intro v
    induction v with
    | zero =>
        choose t ht using hAB_int
        refine ⟨mk (fun j => (t j : ℚ)), fun j => ⟨t j, by simp⟩, ?_⟩
        apply ext; intro j
        rw [pow_zero, pow_one, pow_one, zero_add, pow_one, map_add, coeff_C_mul, coeff_mk]
        linarith [ht j]
    | succ v ih =>
        obtain ⟨U, hU_int, hU_eq⟩ := ih
        have hB_pow_int : ∀ (k j : ℕ), ∃ z : ℤ, coeff j (B ^ k) = (z : ℚ) := by
          intro k
          induction k with
          | zero =>
              intro j; rw [pow_zero, coeff_one]
              split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
          | succ k ihk =>
              intro j
              rw [pow_succ, coeff_mul,
                  Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun i r => coeff i (B ^ k) * coeff r B)]
              choose z1 hz1 using ihk
              choose z2 hz2 using hB
              refine ⟨∑ i ∈ range (j + 1), z1 i * z2 (j - i), ?_⟩
              rw [Int.cast_sum]
              refine sum_congr rfl fun i _ => by rw [hz1 i, hz2 (j - i), Int.cast_mul]
        have hU_pow_int : ∀ (k j : ℕ), ∃ z : ℤ, coeff j (U ^ k) = (z : ℚ) := by
          intro k
          induction k with
          | zero =>
              intro j; rw [pow_zero, coeff_one]
              split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
          | succ k ihk =>
              intro j
              rw [pow_succ, coeff_mul,
                  Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun i r => coeff i (U ^ k) * coeff r U)]
              choose z1 hz1 using ihk
              choose z2 hz2 using hU_int
              refine ⟨∑ i ∈ range (j + 1), z1 i * z2 (j - i), ?_⟩
              rw [Int.cast_sum]
              refine sum_congr rfl fun i _ => by rw [hz1 i, hz2 (j - i), Int.cast_mul]
        have hmul_int : ∀ {X Y : PowerSeries ℚ},
            (∀ j, ∃ z : ℤ, coeff j X = (z : ℚ)) →
            (∀ j, ∃ z : ℤ, coeff j Y = (z : ℚ)) →
            ∀ j, ∃ z : ℤ, coeff j (X * Y) = (z : ℚ) := by
          intro X Y hX hY j
          rw [coeff_mul,
              Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i r => coeff i X * coeff r Y)]
          choose zx hzx using hX
          choose zy hzy using hY
          refine ⟨∑ i ∈ range (j + 1), zx i * zy (j - i), ?_⟩
          rw [Int.cast_sum]
          refine sum_congr rfl fun i _ => by rw [hzx i, hzy (j - i), Int.cast_mul]
        -- Expand `A ^ (p^(v+1)) = (B^(p^v) + p^(v+1) * U)^p`!
        let c (k : ℕ) : ℕ :=
          if k + 1 = p then p ^ ((v + 1) * p - (v + 2))
          else (Nat.choose p (k + 1) / p) * p ^ ((v + 1) * k)
        let V : PowerSeries ℚ :=
          ∑ k ∈ range p,
            C ((c k : ℕ) : ℚ) * (U ^ (k + 1) * (B ^ (p ^ v)) ^ (p - (k + 1)))
        refine ⟨V, ?_, ?_⟩
        · intro j
          simp only [V, map_sum, coeff_C_mul]
          have hterm : ∀ k,
              ∃ z : ℤ, ((c k : ℕ) : ℚ) * coeff j (U ^ (k + 1) * (B ^ (p ^ v)) ^ (p - (k + 1))) = (z : ℚ) := by
            intro k
            have hB_int' : ∀ r, ∃ z : ℤ, coeff r ((B ^ (p ^ v)) ^ (p - (k + 1))) = (z : ℚ) := by
              rw [← pow_mul]; exact hB_pow_int _
            obtain ⟨z, hz⟩ := hmul_int (hU_pow_int (k + 1)) hB_int' j
            exact ⟨(c k : ℤ) * z, by rw [hz]; push_cast; ring⟩
          choose zf hzf using hterm
          refine ⟨∑ k ∈ range p, zf k, ?_⟩
          rw [Int.cast_sum]
          exact sum_congr rfl fun k _ => hzf k
        · rw [pow_succ, pow_mul, pow_mul, hU_eq, add_comm (B ^ (p ^ v)), add_pow, sum_range_succ']
          simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
          rw [add_comm _ ((B ^ (p ^ v)) ^ p)]
          congr 1
          simp only [V, mul_sum]
          refine sum_congr rfl fun k hk => ?_
          have hklt : k < p := mem_range.mp hk
          rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
          have hcoeff_eq :
              C (((p ^ (v + 1) : ℕ) : ℚ) ^ (k + 1)) *
                ((Nat.choose p (k + 1) : ℕ) : PowerSeries ℚ) =
              C (((p ^ (v + 2) : ℕ) : ℚ) * ((c k : ℕ) : ℚ)) := by
            rw [show ((Nat.choose p (k + 1) : ℕ) : PowerSeries ℚ) =
              C ((Nat.choose p (k + 1) : ℕ) : ℚ) by rw [map_natCast], ← map_mul]
            congr 1
            norm_cast
            simp only [c]
            by_cases hkp : k + 1 = p
            · simp only [hkp, ↓reduceIte, Nat.choose_self, mul_one]
              rw [← pow_mul, ← pow_add]
              congr 1
              have hp2 : 2 ≤ p := hp.two_le
              have hle : v + 2 ≤ (v + 1) * p := by nlinarith
              omega
            · simp only [hkp, ↓reduceIte]
              have hch : p ∣ Nat.choose p (k + 1) := hp.dvd_choose_self (by omega) (by omega)
              have hch_eq : p * (Nat.choose p (k + 1) / p) = Nat.choose p (k + 1) := Nat.mul_div_cancel' hch
              rw [← pow_mul]
              have hexp : (v + 1) * (k + 1) = (v + 1) + (v + 1) * k := by ring
              rw [hexp, pow_add, pow_succ (a := p) (v + 1)]
              calc
                p ^ (v + 1) * p ^ ((v + 1) * k) * Nat.choose p (k + 1)
                  = p ^ (v + 1) * p ^ ((v + 1) * k) * (p * (Nat.choose p (k + 1) / p)) := by rw [hch_eq]
                _ = p ^ (v + 1) * p * (Nat.choose p (k + 1) / p * p ^ ((v + 1) * k)) := by ring
          calc
            C (((p ^ (v + 1) : ℕ) : ℚ) ^ (k + 1)) * U ^ (k + 1) *
                (B ^ (p ^ v)) ^ (p - (k + 1)) * ((Nat.choose p (k + 1) : ℕ) : PowerSeries ℚ)
              = (C (((p ^ (v + 1) : ℕ) : ℚ) ^ (k + 1)) *
                  ((Nat.choose p (k + 1) : ℕ) : PowerSeries ℚ)) *
                  (U ^ (k + 1) * (B ^ (p ^ v)) ^ (p - (k + 1))) := by ring
            _ = C (((p ^ (v + 2) : ℕ) : ℚ) * ((c k : ℕ) : ℚ)) *
                  (U ^ (k + 1) * (B ^ (p ^ v)) ^ (p - (k + 1))) := by rw [hcoeff_eq]
  intro v j
  obtain ⟨U, hU_int, hU_eq⟩ := hlift v
  obtain ⟨z, hz⟩ := hU_int j
  have hdiff : coeff j (A ^ (p ^ v)) - coeff j (B ^ (p ^ v)) =
      ((p ^ (v + 1) : ℕ) : ℚ) * (z : ℚ) := by
    have := congr_arg (coeff j) hU_eq
    rw [map_add, coeff_C_mul, hz] at this
    linarith
  rw [hdiff]
  have hpv0 : ((p ^ (v + 1) : ℕ) : ℚ) ≠ 0 := by
    have : 0 < p ^ (v + 1) := pow_pos hp.pos _
    exact_mod_cast this.ne'
  rw [mul_div_cancel_left₀ _ hpv0]
  exact q6 hp z

/-- General Dwork integrality theorem for `G = ∑_{n=1}^N (f n)^n * X^n / n`:
if each `f n` has integer coefficients and `(f (p * n))^p ≡ f(n)(X^p) (mod p)` for all primes `p`
and `1 ≤ n ≤ N / p`, then `q0 G` has integer coefficients through degree `N`! -/
private lemma e7 (N : ℕ) (f : ℕ → PowerSeries ℚ)
    (hf_int : ∀ n j, ∃ z : ℤ, coeff j (f n) = (z : ℚ))
    (hf_cong : ∀ (p n j : ℕ), p.Prime → 1 ≤ n → n * p ≤ N →
      q4 p ((coeff j ((f (p * n)) ^ p) - coeff j (q2 p (f n))) / (p : ℚ))) :
    ∀ k ≤ N, ∃ z : ℤ,
      coeff k (q0 (∑ n ∈ Icc 1 N,
        C ((1 : ℚ) / (n : ℚ)) * ((f n) ^ n * X ^ n))) = (z : ℚ) := by
  set G : PowerSeries ℚ := ∑ n ∈ Icc 1 N,
    C ((1 : ℚ) / (n : ℚ)) * ((f n) ^ n * X ^ n)
  have hG0 : coeff 0 G = 0 := by
    simp only [G, map_sum, coeff_C_mul]
    refine sum_eq_zero fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    rw [mul_comm ((f n) ^ n), coeff_X_pow_mul']
    simp [show ¬ n ≤ 0 by omega]
  intro k hk
  apply w8
  intro p hp
  apply y0 hp hG0 _ k hk
  intro m hm1 hmN
  -- Compute `[X^m] (q2 p G - C p * G) / p`!
  have hsubst_G : q2 p G = ∑ n ∈ Icc 1 N,
      C ((1 : ℚ) / (n : ℚ)) * ((q2 p (f n)) ^ n * X ^ (p * n)) := by
    apply ext; intro r
    simp only [G, q1, map_sum, coeff_C_mul]
    by_cases hpr : p ∣ r
    · simp only [hpr, ↓reduceIte]
      obtain ⟨r', rfl⟩ := hpr
      rw [Nat.mul_div_cancel_left _ hp.pos]
      refine sum_congr rfl fun n _ => ?_
      congr 1
      rw [mul_comm ((f n) ^ n), coeff_X_pow_mul',
          mul_comm ((q2 p (f n)) ^ n), coeff_X_pow_mul',
          ← t3 hp.pos (f n) n, q1]
      by_cases hnr : n ≤ r'
      · have hpn : p * n ≤ p * r' := Nat.mul_le_mul_left p hnr
        have hsub : p * r' - p * n = p * (r' - n) := (Nat.mul_sub_left_distrib p r' n).symm
        simp only [hnr, hpn, ↓reduceIte, hsub, dvd_mul_right, Nat.mul_div_cancel_left _ hp.pos]
      · have hpn : ¬ p * n ≤ p * r' := fun h => hnr (Nat.le_of_mul_le_mul_left h hp.pos)
        simp [hnr, hpn]
    · simp only [hpr, ↓reduceIte]
      symm
      refine sum_eq_zero fun n _ => ?_
      rw [mul_comm ((q2 p (f n)) ^ n), coeff_X_pow_mul']
      split_ifs with hpn
      · rw [← t3 hp.pos (f n) n, q1]
        have hndiv : ¬ p ∣ r - p * n := fun h => hpr (by
          rw [← Nat.sub_add_cancel hpn]; exact dvd_add h (dvd_mul_right p n))
        simp [hndiv]
      · ring
  -- Split `Icc 1 N` in `C p * G` into multiples of `p` and non-multiples of `p`!
  have hG_split :
      coeff m (q2 p G - C (p : ℚ) * G) / (p : ℚ) =
      (∑ n ∈ (Icc 1 (N / p)),
        ((coeff m ((q2 p (f n)) ^ n * X ^ (p * n)) -
          coeff m (((f (p * n)) ^ p) ^ n * X ^ (p * n))) /
          ((p * n : ℕ) : ℚ))) -
      (∑ n ∈ (Icc 1 N).filter (fun n => ¬ p ∣ n),
        (coeff m ((f n) ^ n * X ^ n) / (n : ℚ))) := by
    rw [map_sub, hsubst_G, coeff_C_mul]
    simp only [G, map_sum, coeff_C_mul]
    -- Restrict the `q2 p G` sum to `Icc 1 (N / p)` since for `n > N / p`, `p * n > N ≥ m`!
    have hsubst_trim :
        ∑ n ∈ Icc 1 N, (1 / (n : ℚ)) * coeff m ((q2 p (f n)) ^ n * X ^ (p * n)) =
        ∑ n ∈ Icc 1 (N / p), (1 / (n : ℚ)) * coeff m ((q2 p (f n)) ^ n * X ^ (p * n)) := by
      symm
      refine sum_subset (by
        intro n hn; simp only [mem_Icc] at hn ⊢
        exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N p)⟩) ?_
      intro n hn hnot
      simp only [mem_Icc] at hn hnot
      have hgt : N < p * n := by
        have hlt : N / p < n := by omega
        have := Nat.lt_mul_of_div_lt hlt hp.pos
        linarith
      rw [mul_comm ((q2 p (f n)) ^ n), coeff_X_pow_mul', if_neg (by omega), mul_zero]
    -- Split `G` sum into `p ∣ n` and `¬ p ∣ n`!
    have hG_part :
        ∑ n ∈ Icc 1 N, (1 / (n : ℚ)) * coeff m ((f n) ^ n * X ^ n) =
        (∑ n ∈ Icc 1 (N / p),
          (1 / ((p * n : ℕ) : ℚ)) * coeff m (((f (p * n)) ^ p) ^ n * X ^ (p * n))) +
        (∑ n ∈ (Icc 1 N).filter (fun n => ¬ p ∣ n),
          (1 / (n : ℚ)) * coeff m ((f n) ^ n * X ^ n)) := by
      rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun n => p ∣ n)]
      congr 1
      symm
      refine sum_nbij (fun n => p * n) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn ⊢
        refine ⟨⟨by have := hp.pos; nlinarith, ?_⟩, dvd_mul_right p n⟩
        have := Nat.mul_le_mul_left p hn.2
        exact le_trans this (Nat.mul_div_le N p)
      · intro a _ b _ hab; exact Nat.eq_of_mul_eq_mul_left hp.pos hab
      · intro k hk
        obtain ⟨hkIcc, ⟨n, rfl⟩⟩ := mem_filter.mp hk
        obtain ⟨hk1, hkN⟩ := mem_Icc.mp hkIcc
        refine ⟨n, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra h0; have : n = 0 := by omega
          rw [this, mul_zero] at hk1; omega
        · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
      · intro n _; rw [← pow_mul]
    rw [hsubst_trim, hG_part]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [mul_add, sub_add_eq_sub_sub, sub_div, sub_div, mul_sum, mul_sum,
        sum_div, sum_div, sum_div, ← sum_sub_distrib]
    congr 1
    · refine sum_congr rfl fun n _ => ?_
      push_cast; field_simp [hp0]
    · refine sum_congr rfl fun n _ => ?_
      field_simp [hp0]
  rw [hG_split]
  refine t0 hp ?_ ?_
  · -- First sum: for each `n ∈ Icc 1 (N / p)`, apply `w9`!
    refine q7 hp _ _ fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnN : n * p ≤ N := by
      have := (mem_Icc.mp hn).2
      have := Nat.mul_le_mul_left p this
      linarith [Nat.mul_div_le N p]
    rw [mul_comm ((q2 p (f n)) ^ n), coeff_X_pow_mul',
        mul_comm (((f (p * n)) ^ p) ^ n), coeff_X_pow_mul']
    by_cases hle : p * n ≤ m
    · simp only [hle, ↓reduceIte]
      set v := n.factorization p
      set u := n / p ^ v
      have hpow_dvd : p ^ v ∣ n := Nat.ordProj_dvd n p
      have hnu : p ^ v * u = n := Nat.mul_div_cancel' hpow_dvd
      have hpu : ¬ p ∣ u := by
        intro h
        have hpow1 : p ^ (v + 1) ∣ n := by
          rw [← hnu, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ v) h
        have hle' := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow1
        omega
      have hA_int : ∀ j, ∃ z : ℤ, coeff j ((f (p * n)) ^ p) = (z : ℚ) := by
        have hpow_int : ∀ (t j : ℕ), ∃ z : ℤ, coeff j ((f (p * n)) ^ t) = (z : ℚ) := by
          intro t
          induction t with
          | zero => intro j; rw [pow_zero, coeff_one]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
          | succ t iht =>
              intro j
              rw [pow_succ, coeff_mul,
                  Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun a b => coeff a ((f (p * n)) ^ t) * coeff b (f (p * n)))]
              choose z1 hz1 using iht
              choose z2 hz2 using hf_int (p * n)
              exact ⟨∑ a ∈ range (j + 1), z1 a * z2 (j - a), by
                rw [Int.cast_sum]; refine sum_congr rfl fun a _ => by rw [hz1 a, hz2 (j - a), Int.cast_mul]⟩
        exact hpow_int p
      have hB_int : ∀ j, ∃ z : ℤ, coeff j (q2 p (f n)) = (z : ℚ) := by
        intro j; rw [q1]
        split_ifs
        · exact hf_int n (j / p)
        · exact ⟨0, by simp⟩
      have hlift := w9 hp hA_int hB_int
        (fun j => hf_cong p n j hp hn1 hnN) v
      -- Now raise to the `u`-th power: `A^(p^v * u) - B^(p^v * u) = (A^(p^v) - B^(p^v)) * ∑ ...`!
      set A' := ((f (p * n)) ^ p) ^ (p ^ v)
      set B' := (q2 p (f n)) ^ (p ^ v)
      have hA'B'_int : ∀ (t j : ℕ), ∃ z : ℤ, coeff j (A' ^ t) = (z : ℚ) := by
        intro t
        have : A' ^ t = (f (p * n)) ^ (p * p ^ v * t) := by simp only [A', ← pow_mul]
        rw [this]
        induction (p * p ^ v * t) with
        | zero => intro j; rw [pow_zero, coeff_one]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
        | succ s ihs =>
            intro j
            rw [pow_succ, coeff_mul,
                Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a ((f (p * n)) ^ s) * coeff b (f (p * n)))]
            choose z1 hz1 using ihs
            choose z2 hz2 using hf_int (p * n)
            exact ⟨∑ a ∈ range (j + 1), z1 a * z2 (j - a), by
              rw [Int.cast_sum]; refine sum_congr rfl fun a _ => by rw [hz1 a, hz2 (j - a), Int.cast_mul]⟩
      have hB'_int : ∀ (t j : ℕ), ∃ z : ℤ, coeff j (B' ^ t) = (z : ℚ) := by
        intro t
        have : B' ^ t = (q2 p (f n)) ^ (p ^ v * t) := by simp only [B', ← pow_mul]
        rw [this]
        induction (p ^ v * t) with
        | zero => intro j; rw [pow_zero, coeff_one]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
        | succ s ihs =>
            intro j
            rw [pow_succ, coeff_mul,
                Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a ((q2 p (f n)) ^ s) * coeff b (q2 p (f n)))]
            choose z1 hz1 using ihs
            choose z2 hz2 using hB_int
            exact ⟨∑ a ∈ range (j + 1), z1 a * z2 (j - a), by
              rw [Int.cast_sum]; refine sum_congr rfl fun a _ => by rw [hz1 a, hz2 (j - a), Int.cast_mul]⟩
      have hfactor : A' ^ u - B' ^ u = (A' - B') * ∑ i ∈ range u, A' ^ i * B' ^ (u - 1 - i) := by
        simpa [mul_comm] using (geom_sum₂_mul A' B' u).symm
      have hpn_eq : ((p * n : ℕ) : ℚ) = ((p ^ (v + 1) : ℕ) : ℚ) * (u : ℚ) := by
        have : p * n = p ^ (v + 1) * u := by rw [← hnu, pow_succ', mul_assoc]
        exact_mod_cast this
      have hrew : (coeff (m - p * n) ((q2 p (f n)) ^ n) -
          coeff (m - p * n) (((f (p * n)) ^ p) ^ n)) / ((p * n : ℕ) : ℚ) =
          -((coeff (m - p * n) (A' ^ u - B' ^ u)) / ((p ^ (v + 1) : ℕ) : ℚ)) / (u : ℚ) := by
        have h1 : ((f (p * n)) ^ p) ^ n = A' ^ u := by
          simp only [A', ← pow_mul, mul_assoc, hnu]
        have h2 : (q2 p (f n)) ^ n = B' ^ u := by
          simp only [B', ← pow_mul, hnu]
        rw [h1, h2, map_sub, hpn_eq]
        ring
      rw [hrew]
      refine r6 hp (r0 ?_) hpu
      rw [hfactor, coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => coeff a (A' - B') *
              coeff b (∑ i ∈ range u, A' ^ i * B' ^ (u - 1 - i))),
          sum_div]
      refine q7 hp _ _ fun a _ => ?_
      rw [mul_div_right_comm, map_sub]
      refine w3 hp (hlift a) ?_
      rw [map_sum]
      refine q7 hp _ _ fun i _ => ?_
      rw [coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ
            (fun x y => coeff x (A' ^ i) * coeff y (B' ^ (u - 1 - i)))]
      refine q7 hp _ _ fun x _ => ?_
      obtain ⟨z1, hz1⟩ := hA'B'_int i x
      obtain ⟨z2, hz2⟩ := hB'_int (u - 1 - i) (m - p * n - a - x)
      rw [hz1, hz2]
      exact w3 hp (q6 hp z1) (q6 hp z2)
    · simp [hle, w0 hp]
  · -- Second sum: `¬ p ∣ n`, and `(f n)^n` has integer coefficients!
    refine q7 hp _ _ fun n hn => ?_
    have hnp : ¬ p ∣ n := (mem_filter.mp hn).2
    refine r6 hp ?_ hnp
    rw [mul_comm, coeff_X_pow_mul']
    split_ifs
    · have hpow_int : ∀ (t j : ℕ), ∃ z : ℤ, coeff j ((f n) ^ t) = (z : ℚ) := by
        intro t
        induction t with
        | zero => intro j; rw [pow_zero, coeff_one]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
        | succ t iht =>
            intro j
            rw [pow_succ, coeff_mul,
                Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a ((f n) ^ t) * coeff b (f n))]
            choose z1 hz1 using iht
            choose z2 hz2 using hf_int n
            exact ⟨∑ a ∈ range (j + 1), z1 a * z2 (j - a), by
              rw [Int.cast_sum]; refine sum_congr rfl fun a _ => by rw [hz1 a, hz2 (j - a), Int.cast_mul]⟩
      obtain ⟨z, hz⟩ := hpow_int n (m - n)
      rw [hz]; exact q6 hp z
    · exact w0 hp



/-! ### Part 6: Application to OEIS A163921 -/

private lemma e6 (L : ℕ → ℤ) (f₁ f₂ : PowerSeries ℚ) (N₁ N₂ k : ℕ)
    (hk1 : k ≤ N₁) (hk2 : k ≤ N₂)
    (hf : ∀ j < k, coeff j f₁ = coeff j f₂) :
    coeff k (logSeriesTrunc L f₁ N₁) = coeff k (logSeriesTrunc L f₂ N₂) := by
  have htrim : ∀ (f : PowerSeries ℚ) (N : ℕ), k ≤ N →
      coeff k (logSeriesTrunc L f N) = coeff k (logSeriesTrunc L f k) := by
    intro f N hkN
    simp only [logSeriesTrunc, map_sum, coeff_C_mul]
    symm
    refine sum_subset (Icc_subset_Icc_right hkN) ?_
    intro n hn hnot
    simp only [mem_Icc] at hn hnot
    rw [mul_comm ((scaleX (L n : ℚ) f) ^ n), coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [htrim f₁ N₁ hk1, htrim f₂ N₂ hk2]
  simp only [logSeriesTrunc, map_sum, coeff_C_mul]
  refine sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  have hnk : n ≤ k := (mem_Icc.mp hn).2
  congr 1
  rw [mul_comm ((scaleX (L n : ℚ) f₁) ^ n), coeff_X_pow_mul',
      mul_comm ((scaleX (L n : ℚ) f₂) ^ n), coeff_X_pow_mul',
      if_pos hnk, if_pos hnk]
  have hpow_eq : ∀ (t r : ℕ), r < k →
      coeff r ((scaleX (L n : ℚ) f₁) ^ t) =
      coeff r ((scaleX (L n : ℚ) f₂) ^ t) := by
    intro t
    induction t with
    | zero => intro r _; rfl
    | succ t iht =>
        intro r hr
        rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => coeff a ((scaleX (L n : ℚ) f₁) ^ t) *
                coeff b (scaleX (L n : ℚ) f₁)),
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => coeff a ((scaleX (L n : ℚ) f₂) ^ t) *
                coeff b (scaleX (L n : ℚ) f₂))]
        refine sum_congr rfl fun a ha => ?_
        have hal : a ≤ r := Nat.lt_succ_iff.mp (mem_range.mp ha)
        rw [iht a (by omega), scaleX, scaleX, coeff_mk, coeff_mk, hf (r - a) (by omega)]
  exact hpow_eq n (k - n) (by omega)

private lemma r7 (L : ℕ → ℤ) (N : ℕ) :
    ∀ k ≤ N,
      gCoeffs L k = expCoeffs (logSeriesTrunc L (mk fun j => if j < N then gCoeffs L j else 0) N) k := by
  set GprevN : PowerSeries ℚ := mk fun j => if j < N then gCoeffs L j else 0
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [gCoeffs, expCoeffs]
    | succ k' =>
        rw [gCoeffs, expCoeffs]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        have hjlt : j.val < k' + 1 := j.isLt
        rw [ih (k' - j.val) (by omega) (by omega)]
        congr 1
        congr 1
        exact e6 L _ GprevN (k' + 1) N (j.val + 1) (by omega) (by omega)
          (fun r hr => by
            simp only [GprevN, coeff_mk]
            rw [if_pos (by omega), if_pos (by omega)])

theorem main_proof :
    ∀ L : ℕ → ℤ, isIntegerSeries (expLogSeries L) →
      ∀ n : ℕ, ∃ z : ℤ, gCoeffs L n = (z : ℚ) := by
  intro L hL
  obtain ⟨M, hM⟩ := q9 L hL
  have hL_cong : ∀ {p m : ℕ}, p.Prime → 1 ≤ m → ((p : ℕ) : ℤ) ∣ (L (p * m) - L m) := by
    intro p m hp hm
    set v := m.factorization p
    set u := m / p ^ v
    have hpow_dvd : p ^ v ∣ m := Nat.ordProj_dvd m p
    have hmu : p ^ v * u = m := Nat.mul_div_cancel' hpow_dvd
    have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hpow_dvd) (pow_pos hp.pos v)
    have hpu : ¬ p ∣ u := by
      intro h
      have hpow1 : p ^ (v + 1) ∣ m := by rw [← hmu, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ v) h
      have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mp hpow1
      dsimp only [v] at hle; omega
    have hgc := e4 L M hM hp (show 1 ≤ v + 1 by omega) hu1 hpu
    simp only [Nat.add_sub_cancel] at hgc
    rw [pow_succ', mul_assoc, hmu] at hgc
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right p (p ^ v))) hgc
  intro n
  induction n using Nat.strong_induction_on with
  | h N ih =>
    set Gprev : PowerSeries ℚ := mk fun j => if j < N then gCoeffs L j else 0
    have hGprev_int : ∀ j, ∃ z : ℤ, coeff j Gprev = (z : ℚ) := by
      intro j
      rw [coeff_mk]
      split_ifs with hj
      · exact ih j hj
      · exact ⟨0, by simp⟩
    let f : ℕ → PowerSeries ℚ := fun m => scaleX (L m : ℚ) Gprev
    have hf_int : ∀ m j, ∃ z : ℤ, coeff j (f m) = (z : ℚ) := by
      intro m j
      obtain ⟨z, hz⟩ := hGprev_int j
      simp only [f, scaleX, coeff_mk, hz]
      exact ⟨(L m) ^ j * z, by push_cast; ring⟩
    have hf_cong : ∀ (p m j : ℕ), p.Prime → 1 ≤ m → m * p ≤ N →
        q4 p ((coeff j ((f (p * m)) ^ p) - coeff j (q2 p (f m))) / (p : ℚ)) := by
      intro p m j hp hm _
      have hfr := w5 (p := p) (n := j) hp (fun r _ => by
        obtain ⟨z, hz⟩ := hf_int (p * m) r
        rw [hz]; exact q6 hp z)
      rw [q1]
      by_cases hdiv : p ∣ j
      · simp only [hdiv, ↓reduceIte] at hfr ⊢
        have hrew : (coeff j ((f (p * m)) ^ p) - coeff (j / p) (f m)) / (p : ℚ) =
            (coeff j ((f (p * m)) ^ p) - (coeff (j / p) (f (p * m))) ^ p) / (p : ℚ) +
            ((coeff (j / p) (f (p * m))) ^ p - coeff (j / p) (f m)) / (p : ℚ) := by
          ring
        rw [hrew]
        refine r9 hp hfr ?_
        obtain ⟨z, hz⟩ := hGprev_int (j / p)
        simp only [f, scaleX, coeff_mk, hz]
        have : Fact p.Prime := ⟨hp⟩
        have hLmod : (L (p * m) : ZMod p) = (L m : ZMod p) := by
          have hd := hL_cong hp hm
          have h0 : ((L (p * m) - L m : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
          rw [Int.cast_sub] at h0
          exact sub_eq_zero.mp h0
        have hmod : (p : ℤ) ∣ (((L (p * m)) ^ (j / p) * z) ^ p - (L m) ^ (j / p) * z) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [mul_pow, ZMod.pow_card, ZMod.pow_card, hLmod, sub_self]
        obtain ⟨t, ht⟩ := hmod
        have ht_q : ((L (p * m) : ℚ) ^ (j / p) * (z : ℚ)) ^ p - (L m : ℚ) ^ (j / p) * (z : ℚ) =
            (p : ℚ) * (t : ℚ) := by exact_mod_cast ht
        rw [ht_q]
        exact t6 hp (q6 hp t)
      · simp only [hdiv, ↓reduceIte, sub_zero] at hfr ⊢
        exact hfr
    have hint := e7 N f hf_int hf_cong N (le_refl N)
    rw [r7 L N N (le_refl N)]
    simpa [q0, logSeriesTrunc, f] using hint

end OMA.S_oeis_a163921

theorem OMA.solution : type_of% @OMA.S_oeis_a163921.main :=
  OMA.S_oeis_a163921.main_proof
