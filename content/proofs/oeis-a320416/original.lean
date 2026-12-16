import OMAStatements.S_oeis_a320416
import Mathlib

namespace OMA.S_oeis_a320416

open PowerSeries Finset BigOperators

private def expLogCoeffs (C : ℕ → ℤ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      (∑ j : Fin (n + 1), (C (j.val + 1) : ℚ) * expLogCoeffs C (n - j.val)) / ((n + 1 : ℕ) : ℚ)
termination_by n => n
decreasing_by
  have := j.isLt
  omega

private noncomputable def expLogSeries (C : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk (expLogCoeffs C)

private def isIntegerSeries (f : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, coeff n f = (z : ℚ)

private lemma expLogSeries_ode (C : ℕ → ℤ) :
    X * derivative ℚ (expLogSeries C) =
      expLogSeries C * PowerSeries.mk fun n => if n = 0 then 0 else (C n : ℚ) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, map_mul,
          ← coeff_zero_eq_constantCoeff, coeff_mk]
      simp
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, expLogSeries,
          coeff_mk, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (PowerSeries.mk (expLogCoeffs C)) *
              coeff j (PowerSeries.mk fun m => if m = 0 then 0 else (C m : ℚ)))]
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
private noncomputable def eulerFactor (d : ℕ) (m : ℤ) : PowerSeries ℚ :=
  if 0 ≤ m then
    ((PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0) ^ m.toNat)
  else
    ((1 - X ^ d) ^ (-m).toNat)

private lemma isIntegerSeries_mul {f g : PowerSeries ℚ}
    (hf : isIntegerSeries f) (hg : isIntegerSeries g) : isIntegerSeries (f * g) := by
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g)]
  choose zf hzf using hf
  choose zg hzg using hg
  refine ⟨∑ k ∈ range (n + 1), zf k * zg (n - k), ?_⟩
  rw [Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hzf k, hzg (n - k), Int.cast_mul]

private lemma isIntegerSeries_one : isIntegerSeries (1 : PowerSeries ℚ) := by
  intro n
  rw [coeff_one]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private lemma isIntegerSeries_pow {f : PowerSeries ℚ} (hf : isIntegerSeries f) :
    ∀ k : ℕ, isIntegerSeries (f ^ k)
  | 0 => by simpa using isIntegerSeries_one
  | k + 1 => by rw [pow_succ]; exact isIntegerSeries_mul (isIntegerSeries_pow hf k) hf

private lemma isIntegerSeries_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, isIntegerSeries (f i)) : isIntegerSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegerSeries_one
  | @insert a s has ih =>
      rw [prod_insert has]
      exact isIntegerSeries_mul (hf a (mem_insert_self a s))
        (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma isIntegerSeries_eulerFactor (d : ℕ) (m : ℤ) : isIntegerSeries (eulerFactor d m) := by
  unfold eulerFactor
  split_ifs
  · apply isIntegerSeries_pow
    intro n; rw [coeff_mk]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · apply isIntegerSeries_pow
    intro n; rw [map_sub, coeff_one, coeff_X_pow]
    refine ⟨(if n = 0 then 1 else 0) - (if n = d then 1 else 0), ?_⟩
    push_cast; split_ifs <;> ring

private lemma geom_mul_one_sub (d : ℕ) (hd : 1 ≤ d) :
    (1 - X ^ d) * (PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0) = 1 := by
  apply PowerSeries.ext; intro n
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

private lemma coeff_zero_eulerFactor (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    coeff 0 (eulerFactor d m) = 1 := by
  unfold eulerFactor
  split_ifs
  · rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff,
        coeff_mk]
    simp
  · rw [coeff_zero_eq_constantCoeff, map_pow, map_sub, map_one, map_pow,
        constantCoeff_X, zero_pow (by omega), sub_zero, one_pow]

private lemma eulerFactor_ode (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    X * derivative ℚ (eulerFactor d m) =
      eulerFactor d m * PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (m : ℚ)) else 0 := by
  set G : PowerSeries ℚ := PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0
  have hG : (1 - X ^ d) * G = 1 := geom_mul_one_sub d hd
  have hG_tail : PowerSeries.mk (fun n => if n ≠ 0 ∧ d ∣ n then (1 : ℚ) else 0) =
      X ^ d * G := by
    apply PowerSeries.ext; intro n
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
      PowerSeries.mk (fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (m : ℚ)) else 0) =
      PowerSeries.C ((d : ℚ) * (m : ℚ)) * (X ^ d * G) := by
    rw [← hG_tail]
    apply PowerSeries.ext; intro n
    rw [coeff_mk, coeff_C_mul, coeff_mk]
    split_ifs <;> ring
  rw [hRHS_eq]
  have hd_one_sub : X * derivative ℚ (1 - X ^ d) =
      -PowerSeries.C (d : ℚ) * X ^ d := by
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, mul_neg, Derivation.leibniz_pow,
        derivative_X, smul_eq_mul, mul_one, nsmul_eq_mul]
    have hX : X * ((d : PowerSeries ℚ) * X ^ (d - 1)) =
        PowerSeries.C (d : ℚ) * X ^ d := by
      have hpow : (X : PowerSeries ℚ) * X ^ (d - 1) = X ^ d := by
        rw [← pow_succ']; congr 1; omega
      rw [show (d : PowerSeries ℚ) = PowerSeries.C (d : ℚ) by rw [map_natCast]]
      linear_combination PowerSeries.C (d : ℚ) * hpow
    rw [hX]; ring
  have hdG : X * derivative ℚ G =
      PowerSeries.C (d : ℚ) * X ^ d * G * G := by
    have hdiff := congr_arg (fun f => X * derivative ℚ f) hG
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, mul_zero, mul_add] at hdiff
    simp only [smul_eq_mul] at hdiff
    have h1 : X * (G * derivative ℚ (1 - X ^ d)) =
        -PowerSeries.C (d : ℚ) * X ^ d * G := by
      calc
        X * (G * derivative ℚ (1 - X ^ d))
          = G * (X * derivative ℚ (1 - X ^ d)) := by ring
        _ = G * (-PowerSeries.C (d : ℚ) * X ^ d) := by rw [hd_one_sub]
        _ = -PowerSeries.C (d : ℚ) * X ^ d * G := by ring
    have h2 : (1 - X ^ d) * (X * derivative ℚ G) =
        PowerSeries.C (d : ℚ) * X ^ d * G := by
      linear_combination hdiff - h1
    calc
      X * derivative ℚ G
        = ((1 - X ^ d) * G) * (X * derivative ℚ G) := by
            rw [hG, one_mul]
      _ = G * ((1 - X ^ d) * (X * derivative ℚ G)) := by ring
      _ = G * (PowerSeries.C (d : ℚ) * X ^ d * G) := by rw [h2]
      _ = PowerSeries.C (d : ℚ) * X ^ d * G * G := by ring
  unfold eulerFactor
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
          _ = ((k + 1 : ℕ) : PowerSeries ℚ) * G ^ k * (PowerSeries.C (d : ℚ) * X ^ d * G * G) := by
                rw [hdG]
          _ = G ^ (k + 1) * (PowerSeries.C ((d : ℚ) * (m : ℚ)) * (X ^ d * G)) := by
                rw [pow_succ, ← hmk, map_mul, show ((k + 1 : ℕ) : PowerSeries ℚ) =
                  PowerSeries.C ((k + 1 : ℕ) : ℚ) by rw [map_natCast]]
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
                (-PowerSeries.C (d : ℚ) * X ^ d) := by rw [hd_one_sub]
          _ = ((k + 1 : ℕ) : PowerSeries ℚ) * (1 - X ^ d) ^ k *
                (-PowerSeries.C (d : ℚ) * X ^ d) * ((1 - X ^ d) * G) := by
                rw [hG, mul_one]
          _ = (1 - X ^ d) ^ (k + 1) *
                (PowerSeries.C ((d : ℚ) * (m : ℚ)) * (X ^ d * G)) := by
                have hm_eq : PowerSeries.C (m : ℚ) = -((k + 1 : ℕ) : PowerSeries ℚ) := by
                  have h1 : (m : ℚ) = -((k + 1 : ℕ) : ℚ) := by linarith
                  rw [h1, map_neg, map_natCast]
                rw [pow_succ, map_mul, hm_eq]
                ring

/-- Product rule for `X * (∏ f_i)' = (∏ f_i) * ∑ (X * f_i' / f_i)`. -/
private lemma prod_eulerFactor_ode (N : ℕ) (M : ℕ → ℤ) :
    X * derivative ℚ (∏ d ∈ Icc 1 N, eulerFactor d (M d)) =
      (∏ d ∈ Icc 1 N, eulerFactor d (M d)) *
        ∑ d ∈ Icc 1 N,
          PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (M d : ℚ)) else 0 := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : N + 1 ∉ Icc 1 N := by simp
      rw [hIcc, prod_insert hnot, sum_insert hnot, Derivation.leibniz,
          smul_eq_mul, smul_eq_mul, mul_add]
      set P := ∏ d ∈ Icc 1 N, eulerFactor d (M d)
      set F := eulerFactor (N + 1) (M (N + 1))
      have hF := eulerFactor_ode (N + 1) (by omega) (M (N + 1))
      calc
        X * (F * derivative ℚ P) +
            X * (P * derivative ℚ F)
          = F * (X * derivative ℚ P) +
              P * (X * derivative ℚ F) := by ring
        _ = F * (P * ∑ d ∈ Icc 1 N,
                PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (M d : ℚ)) else 0) +
              P * (F * PowerSeries.mk fun n =>
                if n ≠ 0 ∧ (N + 1) ∣ n then (((N + 1 : ℕ) : ℚ) * (M (N + 1) : ℚ)) else 0) := by
              rw [ih, hF]
        _ = F * P * (PowerSeries.mk (fun n =>
                if n ≠ 0 ∧ (N + 1) ∣ n then (((N + 1 : ℕ) : ℚ) * (M (N + 1) : ℚ)) else 0) +
              ∑ d ∈ Icc 1 N,
                PowerSeries.mk fun n => if n ≠ 0 ∧ d ∣ n then ((d : ℚ) * (M d : ℚ)) else 0) := by
              ring

/-- **Direction ⇐**: If `C(n) = ∑_{d ∣ n} d * M(d)` for some `M : ℕ → ℤ`,
then `expLogSeries C` has integer coefficients! -/
private lemma isIntegerSeries_of_euler_decomp (C M : ℕ → ℤ)
    (hCM : ∀ n : ℕ, 1 ≤ n → C n = ∑ d ∈ Nat.divisors n, (d : ℤ) * M d) :
    isIntegerSeries (expLogSeries C) := by
  intro N
  set P : PowerSeries ℚ := ∏ d ∈ Icc 1 N, eulerFactor d (M d)
  have hP_int : isIntegerSeries P :=
    isIntegerSeries_prod _ _ fun d _ => isIntegerSeries_eulerFactor d (M d)
  -- Show `coeff n P = coeff n (expLogSeries C)` for all `n ≤ N`!
  have hagree : ∀ n ≤ N, coeff n P = coeff n (expLogSeries C) := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
          have hP0 : coeff 0 P = 1 := by
            rw [coeff_zero_eq_constantCoeff, map_prod]
            refine prod_eq_one fun d hd => ?_
            rw [← coeff_zero_eq_constantCoeff]
            exact coeff_zero_eulerFactor d (mem_Icc.mp hd).1 (M d)
          rw [hP0, expLogSeries, coeff_mk, expLogCoeffs]
      | succ n =>
          have hP_ode := congr_arg (coeff (n + 1)) (prod_eulerFactor_ode N M)
          have hE_ode := congr_arg (coeff (n + 1)) (expLogSeries_ode C)
          rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => coeff i P *
                  coeff j (∑ d ∈ Icc 1 N,
                    PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then ((d : ℚ) * (M d : ℚ)) else 0))] at hP_ode
          rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => coeff i (expLogSeries C) *
                  coeff j (PowerSeries.mk fun m => if m = 0 then 0 else (C m : ℚ)))] at hE_ode
          have hsum_eq :
              ∑ k ∈ range (n + 2),
                coeff k P *
                  coeff (n + 1 - k) (∑ d ∈ Icc 1 N,
                    PowerSeries.mk fun m => if m ≠ 0 ∧ d ∣ m then ((d : ℚ) * (M d : ℚ)) else 0) =
              ∑ k ∈ range (n + 2),
                coeff k (expLogSeries C) *
                  coeff (n + 1 - k) (PowerSeries.mk fun m => if m = 0 then 0 else (C m : ℚ)) := by
            refine sum_congr rfl fun k hk => ?_
            have hkl : k ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
            by_cases hkeq : k = n + 1
            · subst hkeq; simp [map_sum]
            · rw [ih k (by omega) (by omega)]
              congr 1
              rw [map_sum, coeff_mk]
              have hm_pos : 1 ≤ n + 1 - k := by omega
              have hm_ne : n + 1 - k ≠ 0 := by omega
              simp only [hm_ne, ne_eq, not_false_eq_true, true_and, ↓reduceIte, coeff_mk]
              rw [← sum_filter]
              have hfilt : (Icc 1 N).filter (fun d => d ∣ n + 1 - k) = Nat.divisors (n + 1 - k) := by
                ext d
                simp only [mem_filter, mem_Icc, Nat.mem_divisors]
                constructor
                · intro ⟨_, hd⟩; exact ⟨hd, hm_ne⟩
                · intro ⟨hd, _⟩
                  exact ⟨⟨Nat.pos_of_dvd_of_pos hd hm_pos,
                    le_trans (Nat.le_of_dvd hm_pos hd) (by omega)⟩, hd⟩
              rw [hfilt, hCM (n + 1 - k) hm_pos, Int.cast_sum]
              refine sum_congr rfl fun d _ => by push_cast; ring
          rw [hsum_eq, ← hE_ode] at hP_ode
          have hpos : ((n : ℚ) + 1) ≠ 0 := by positivity
          exact mul_right_cancel₀ hpos hP_ode
  obtain ⟨z, hz⟩ := hP_int N
  exact ⟨z, (hagree N (le_refl N)).symm.trans hz⟩



/-- Divisibility of the Möbius convolution by `d` from Gauss congruences:
if `C` satisfies Gauss congruences at all prime powers, then
`d ∣ ∑_{k ∣ d} μ(d / k) * C(k)` for every `d ≥ 1`! -/
private lemma dvd_moebius_sum_of_gauss_cong (C : ℕ → ℤ)
    (hC : ∀ {p r m : ℕ}, p.Prime → 1 ≤ r → 1 ≤ m → ¬ p ∣ m →
      ((p ^ r : ℕ) : ℤ) ∣ (C (p ^ r * m) - C (p ^ (r - 1) * m)))
    (d : ℕ) (hd : 1 ≤ d) :
    (d : ℤ) ∣ ∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k := by
  -- Suffices to show `p^r ∣ sum` for every prime power `p^r ‖ d`, by strong induction on `d`!
  -- Better: use `Nat.Coprime` decomposition `d = p^r * u` with `p ∤ u`!
  have hprime_pow : ∀ {p r u : ℕ}, p.Prime → 1 ≤ r → 1 ≤ u → ¬ p ∣ u →
      ((p ^ r : ℕ) : ℤ) ∣
        ∑ k ∈ Nat.divisors (p ^ r * u), (ArithmeticFunction.moebius (p ^ r * u / k) : ℤ) * C k := by
    intro p r u hp hr hu hpu
    -- Reindex by `t = d / k` (`∑_{t ∣ d} μ(t) * C(d / t)`)!
    have hreidx :
        ∑ k ∈ Nat.divisors (p ^ r * u), (ArithmeticFunction.moebius (p ^ r * u / k) : ℤ) * C k =
        ∑ t ∈ Nat.divisors (p ^ r * u), (ArithmeticFunction.moebius t : ℤ) * C (p ^ r * u / t) := by
      refine sum_nbij (fun k => p ^ r * u / k) ?_ ?_ ?_ ?_
      · intro k hk
        have hkd := (Nat.mem_divisors.mp hk).1
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hkd, Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega)⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Nat.mem_divisors.mp hk₁).1
        have h2 := (Nat.mem_divisors.mp hk₂).1
        have hpos : 0 < p ^ r * u := Nat.mul_pos (pow_pos hp.pos r) hu
        have h1' : k₁ * (p ^ r * u / k₁) = p ^ r * u := Nat.mul_div_cancel' h1
        have h2' : k₂ * (p ^ r * u / k₂) = p ^ r * u := Nat.mul_div_cancel' h2
        have hdiv_pos : 0 < p ^ r * u / k₁ := Nat.div_pos (Nat.le_of_dvd hpos h1) (Nat.pos_of_dvd_of_pos h1 hpos)
        dsimp at heq
        rw [← heq] at h2'
        exact Nat.eq_of_mul_eq_mul_right hdiv_pos (h1'.trans h2'.symm)
      · intro t ht
        have htd := (Nat.mem_divisors.mp ht).1
        have hpos : 0 < p ^ r * u := Nat.mul_pos (pow_pos hp.pos r) hu
        refine ⟨p ^ r * u / t, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd htd,
          Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega)⟩, ?_⟩
        exact Nat.div_div_self htd (by omega)
      · intro k hk
        have hkd := (Nat.mem_divisors.mp hk).1
        have hpos : 0 < p ^ r * u := Nat.mul_pos (pow_pos hp.pos r) hu
        rw [Nat.div_div_self hkd (by omega)]
    rw [hreidx]
    -- Reindex `t ∈ divisors (p^r * u)` as `(i, s) ∈ range (r + 1) ×ˢ divisors u` via `(i, s) ↦ p^i * s`!
    have hsplit :
        ∑ t ∈ Nat.divisors (p ^ r * u), (ArithmeticFunction.moebius t : ℤ) * C (p ^ r * u / t) =
        ∑ x ∈ range (r + 1) ×ˢ Nat.divisors u,
          (ArithmeticFunction.moebius (p ^ x.1 * x.2) : ℤ) * C (p ^ r * u / (p ^ x.1 * x.2)) := by
      symm
      refine sum_nbij (fun x => p ^ x.1 * x.2) ?_ ?_ ?_ ?_
      · intro x hx
        have h1 : x.1 ≤ r := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hx).1)
        have h2 : x.2 ∣ u := (Nat.mem_divisors.mp (mem_product.mp hx).2).1
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.pow_dvd_pow p h1) h2,
          Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by omega)⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp at heq
        have hs1 : x₁.2 ∣ u := (Nat.mem_divisors.mp (mem_product.mp hx₁).2).1
        have hs2 : x₂.2 ∣ u := (Nat.mem_divisors.mp (mem_product.mp hx₂).2).1
        have hnp1 : ¬ p ∣ x₁.2 := fun h => hpu (dvd_trans h hs1)
        have hnp2 : ¬ p ∣ x₂.2 := fun h => hpu (dvd_trans h hs2)
        have hi : x₁.1 = x₂.1 := by
          have h1 : (p ^ x₁.1 * x₁.2).factorization p = x₁.1 := by
            rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_dvd_of_pos hs1 hu).ne',
                Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd hnp1, add_zero]
          have h2 : (p ^ x₂.1 * x₂.2).factorization p = x₂.1 := by
            rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_dvd_of_pos hs2 hu).ne',
                Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd hnp2, add_zero]
          rw [← h1, heq, h2]
        have hs : x₁.2 = x₂.2 := by
          rw [hi] at heq
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos x₂.1) heq
        exact Prod.ext hi hs
      · intro t ht
        have htd : t ∣ p ^ r * u := (Nat.mem_divisors.mp ht).1
        obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp htd
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
        exact ⟨(i, b), mem_product.mpr ⟨mem_range.mpr (by omega),
          Nat.mem_divisors.mpr ⟨hb, by omega⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hsplit, sum_product_right]
    refine dvd_sum fun s hs => ?_
    have hsu : s ∣ u := (Nat.mem_divisors.mp hs).1
    have hps : ¬ p ∣ s := fun h => hpu (dvd_trans h hsu)
    have hcop_ps : Nat.Coprime p s := hp.coprime_iff_not_dvd.mpr hps
    have hus_pos : 1 ≤ u / s := Nat.div_pos (Nat.le_of_dvd hu hsu) (Nat.pos_of_dvd_of_pos hsu hu)
    have hpus : ¬ p ∣ u / s := fun h => hpu (dvd_trans h (Nat.div_dvd_of_dvd hsu))
    -- Split `range (r + 1)` into `i = 0`, `i = 1`, and `i ≥ 2` (where `moebius (p^i * s) = 0`)!
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [sum_range_succ', sum_range_succ']
    dsimp only
    simp only [Nat.succ_eq_add_one]
    have hzero :
        ∑ i ∈ range r',
          (ArithmeticFunction.moebius (p ^ (i + 1 + 1) * s) : ℤ) *
            C (p ^ (r' + 1) * u / (p ^ (i + 1 + 1) * s)) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have hnsq : ¬ Squarefree (p ^ (i + 1 + 1) * s) := by
        intro hsq
        have hp2 : p * p ∣ p ^ (i + 1 + 1) * s := by
          have : p * p ∣ p ^ (i + 1 + 1) := by
            rw [← sq]; exact Nat.pow_dvd_pow p (by omega)
          exact dvd_mul_of_dvd_left this s
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
    rw [hzero, zero_add]
    have h0 : p ^ (r' + 1) * u / (p ^ 0 * s) = p ^ (r' + 1) * (u / s) := by
      rw [pow_zero, one_mul, Nat.mul_div_assoc _ hsu]
    have h1 : p ^ (r' + 1) * u / (p ^ 1 * s) = p ^ r' * (u / s) := by
      rw [pow_one, pow_succ', mul_assoc, Nat.mul_div_mul_left _ _ hp.pos, Nat.mul_div_assoc _ hsu]
    have hmu1 : (ArithmeticFunction.moebius (p ^ 1 * s) : ℤ) = -(ArithmeticFunction.moebius s : ℤ) := by
      rw [pow_one, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ps,
          ArithmeticFunction.moebius_apply_prime hp]
      ring
    rw [zero_add, h0, h1, hmu1, pow_zero, one_mul]
    have hcomb : -(ArithmeticFunction.moebius s : ℤ) * C (p ^ r' * (u / s)) +
        (ArithmeticFunction.moebius s : ℤ) * C (p ^ (r' + 1) * (u / s)) =
        (ArithmeticFunction.moebius s : ℤ) *
          (C (p ^ (r' + 1) * (u / s)) - C (p ^ r' * (u / s))) := by ring
    rw [hcomb]
    have hstep : ((p ^ (r' + 1) : ℕ) : ℤ) ∣
        (C (p ^ (r' + 1) * (u / s)) - C (p ^ r' * (u / s))) := by
      simpa [Nat.add_sub_cancel] using hC hp (show 1 ≤ r' + 1 by omega) hus_pos hpus
    exact dvd_mul_of_dvd_right hstep _
  -- Combine all prime-power divisibilities via `Nat.prod_factorization_pow_eq_self`!
  have hd_ne : d ≠ 0 := by omega
  have hprod_eq : (∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℤ)) = (d : ℤ) := by
    rw [← Nat.cast_prod, ← Nat.support_factorization d]
    exact_mod_cast Nat.prod_factorization_pow_eq_self hd_ne
  rw [← hprod_eq]
  refine prod_dvd_of_coprime ?_ ?_
  · intro p hp q hq hpq
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    exact (((Nat.coprime_primes hp' hq').mpr hpq).pow _ _).isCoprime
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hr : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hpow_dvd : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
    set r := d.factorization p
    set u := d / p ^ r
    have hdu : p ^ r * u = d := Nat.mul_div_cancel' hpow_dvd
    have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) hpow_dvd) (pow_pos hp'.pos r)
    have hpu : ¬ p ∣ u := by
      intro h
      have hpow1 : p ^ (r + 1) ∣ d := by
        rw [← hdu, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ r) h
      have hle := (hp'.pow_dvd_iff_le_factorization hd_ne).mp hpow1
      omega
    rw [← hdu]
    exact hprime_pow hp' hr hu_pos hpu

/-- **Direction ⇐ (Gauss congruence version)**:
if `C` satisfies Gauss congruences at all prime powers, then `expLogSeries C` has integer coefficients! -/
private lemma isIntegerSeries_of_gauss_cong (C : ℕ → ℤ)
    (hC : ∀ {p r m : ℕ}, p.Prime → 1 ≤ r → 1 ≤ m → ¬ p ∣ m →
      ((p ^ r : ℕ) : ℤ) ∣ (C (p ^ r * m) - C (p ^ (r - 1) * m))) :
    isIntegerSeries (expLogSeries C) := by
  let M : ℕ → ℤ := fun d =>
    if d = 0 then 0 else (∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k) / (d : ℤ)
  apply isIntegerSeries_of_euler_decomp C M
  intro n hn
  have hd_mul : ∀ d ∈ Nat.divisors n,
      (d : ℤ) * M d = ∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k := by
    intro d hd
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    simp only [M, show d ≠ 0 by omega, ↓reduceIte]
    exact Int.mul_ediv_cancel' (dvd_moebius_sum_of_gauss_cong C hC d hd1)
  rw [sum_congr rfl hd_mul]
  -- Apply Möbius inversion: `∑_{d ∣ n} ∑_{k ∣ d} μ(d / k) * C(k) = C(n)`!
  -- Rewrite as `∑_{k ∣ n} C(k) * (∑_{t ∣ n / k} μ(t))` and use `∑_{t ∣ m} μ(t) = [m = 1]`!
  have hswap :
      ∑ d ∈ Nat.divisors n, ∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k =
      ∑ k ∈ Nat.divisors n, C k * ∑ t ∈ Nat.divisors (n / k), (ArithmeticFunction.moebius t : ℤ) := by
    have h1 :
        ∑ d ∈ Nat.divisors n, ∑ k ∈ Nat.divisors d, (ArithmeticFunction.moebius (d / k) : ℤ) * C k =
        ∑ p ∈ (Nat.divisors n).sigma Nat.divisors, (ArithmeticFunction.moebius (p.1 / p.2) : ℤ) * C p.2 :=
      sum_sigma' (Nat.divisors n) Nat.divisors
        (fun d k => (ArithmeticFunction.moebius (d / k) : ℤ) * C k)
    have h2 :
        ∑ k ∈ Nat.divisors n, C k * ∑ t ∈ Nat.divisors (n / k), (ArithmeticFunction.moebius t : ℤ) =
        ∑ p ∈ (Nat.divisors n).sigma (fun k => Nat.divisors (n / k)),
          C p.1 * (ArithmeticFunction.moebius p.2 : ℤ) := by
      rw [← sum_sigma' (Nat.divisors n) (fun k => Nat.divisors (n / k))
        (fun k t => C k * (ArithmeticFunction.moebius t : ℤ))]
      refine sum_congr rfl fun k _ => mul_sum _ _ _
    rw [h1, h2]
    refine sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      have hd := (Nat.mem_divisors.mp (mem_sigma.mp hp).1).1
      have hk := (Nat.mem_divisors.mp (mem_sigma.mp hp).2).1
      have hkn : p.2 ∣ n := dvd_trans hk hd
      have hpos : 0 < p.2 := Nat.pos_of_dvd_of_pos hkn (by omega)
      have hdiv_pos : 0 < n / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hkn) hpos
      refine mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hkn, by omega⟩,
        Nat.mem_divisors.mpr ⟨?_, Nat.ne_of_gt hdiv_pos⟩⟩
      obtain ⟨c, hc⟩ := hd
      obtain ⟨e, he⟩ := hk
      refine ⟨c, ?_⟩
      rw [hc, he, mul_assoc, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hk1 := (Nat.mem_divisors.mp (mem_sigma.mp hp₁).2).1
      have hk2 := (Nat.mem_divisors.mp (mem_sigma.mp hp₂).2).1
      have h2eq : p₁.2 = p₂.2 := congr_arg Sigma.fst heq
      have hdiv : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by
        simpa [h2eq] using (Sigma.mk.inj_iff.mp heq).2
      have h1eq : p₁.1 = p₂.1 := by
        rw [← Nat.mul_div_cancel' hk1, ← Nat.mul_div_cancel' hk2, hdiv, h2eq]
      exact Sigma.ext h1eq (heq_of_eq h2eq)
    · intro q hq
      have hkn := (Nat.mem_divisors.mp (mem_sigma.mp hq).1).1
      have htn := (Nat.mem_divisors.mp (mem_sigma.mp hq).2).1
      have hpos : 0 < q.1 := Nat.pos_of_dvd_of_pos hkn (by omega)
      refine ⟨⟨q.1 * q.2, q.1⟩, mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, by
          have htpos : 0 < q.2 := Nat.pos_of_dvd_of_pos htn (Nat.div_pos (Nat.le_of_dvd (by omega) hkn) hpos)
          positivity⟩⟩, ?_⟩
      · have := Nat.mul_dvd_mul_left q.1 htn
        rwa [Nat.mul_div_cancel' hkn] at this
      · ext
        · rfl
        · exact heq_of_eq (Nat.mul_div_cancel_left q.2 hpos)
    · intro p _; ring
  rw [hswap, sum_eq_single n]
  · rw [Nat.div_self (by omega)]; simp
  · intro k hk hne
    have hkn := (Nat.mem_divisors.mp hk).1
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkn (by omega)
    have hdiv_gt : n / k ≠ 1 := by
      intro h1
      have := Nat.mul_div_cancel' hkn
      rw [h1, mul_one] at this
      exact hne this
    have hmu0 : ∑ t ∈ Nat.divisors (n / k), (ArithmeticFunction.moebius t : ℤ) = 0 := by
      have h := congr_arg (fun f : ArithmeticFunction ℤ => f (n / k))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, if_neg hdiv_gt] at h
      rw [← h, Nat.sum_divisorsAntidiagonal
        (fun x y => ArithmeticFunction.moebius x * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) y)]
      refine sum_congr rfl fun t ht => ?_
      have hdiv_pos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkn) hk_pos
      have ht_dvd := (Nat.mem_divisors.mp ht).1
      have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht_dvd hdiv_pos
      have hq_pos : 0 < n / k / t := Nat.div_pos (Nat.le_of_dvd hdiv_pos ht_dvd) ht_pos
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hq_pos.ne']
    rw [hmu0, mul_zero]
  · intro h; exfalso; exact h (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)


/-! ### Part 2: Multiplicativity, Integrality, and Gauss Congruence for `σ_2(n) * σ_3(n) / σ_1(n)` -/

private lemma sigmaK_eq_arith (k n : ℕ) : sigmaK k n = ArithmeticFunction.sigma k n := by
  simp [sigmaK, ArithmeticFunction.sigma_apply]

private lemma sigmaK_mul_coprime (k : ℕ) {a b : ℕ} (h : Nat.Coprime a b) :
    sigmaK k (a * b) = sigmaK k a * sigmaK k b := by
  rw [sigmaK_eq_arith, sigmaK_eq_arith, sigmaK_eq_arith]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigmaK_prime_pow (k p r : ℕ) (hp : p.Prime) :
    sigmaK k (p ^ r) = ∑ i ∈ range (r + 1), p ^ (k * i) := by
  rw [sigmaK, Nat.divisors_prime_pow hp, sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk, ← pow_mul, mul_comm]

private lemma sigmaK_pos (k n : ℕ) (hn : 1 ≤ n) : 0 < sigmaK k n := by
  rw [sigmaK]
  have h1 : 1 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hle : 1 ^ k ≤ ∑ d ∈ Nat.divisors n, d ^ k :=
    single_le_sum (fun d _ => Nat.zero_le (d ^ k)) h1
  simp only [one_pow] at hle
  omega

private lemma sigmaK_one_mul_sub (p r : ℕ) (hp : p.Prime) :
    (p - 1) * sigmaK 1 (p ^ r) = p ^ (r + 1) - 1 := by
  rw [sigmaK_prime_pow 1 p r hp]
  have h1 : ∀ i, p ^ (1 * i) = p ^ i := fun i => by rw [one_mul]
  simp_rw [h1]
  have hgp := geom_sum_mul (p : ℤ) (r + 1)
  have hle1 : 1 ≤ p := hp.one_le
  have hle2 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow _ _ hp.pos
  zify [hle1, hle2]
  linear_combination hgp

private lemma sigmaK_two_mul_sub (p r : ℕ) (hp : p.Prime) :
    (p ^ 2 - 1) * sigmaK 2 (p ^ r) = p ^ (2 * (r + 1)) - 1 := by
  rw [sigmaK_prime_pow 2 p r hp, pow_mul]
  have h1 : ∀ i, p ^ (2 * i) = (p ^ 2) ^ i := fun i => by rw [pow_mul]
  simp_rw [h1]
  have hgp := geom_sum_mul ((p : ℤ) ^ 2) (r + 1)
  have hle1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hle2 : 1 ≤ (p ^ 2) ^ (r + 1) := Nat.one_le_pow _ _ (pow_pos hp.pos 2)
  zify [hle1, hle2]
  linear_combination hgp

private lemma sigmaK_prime_pow_rel (p r : ℕ) (hp : p.Prime) :
    (p + 1) * sigmaK 2 (p ^ r) = (p ^ (r + 1) + 1) * sigmaK 1 (p ^ r) := by
  have h1 := sigmaK_one_mul_sub p r hp
  have h2 := sigmaK_two_mul_sub p r hp
  have hle1 : 1 ≤ p := hp.one_le
  have hle2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  have hle3 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow _ _ hp.pos
  have hle4 : 1 ≤ p ^ (2 * (r + 1)) := Nat.one_le_pow _ _ hp.pos
  have hz1 : ((p : ℤ) - 1) * (sigmaK 1 (p ^ r) : ℤ) = (p : ℤ) ^ (r + 1) - 1 := by
    zify [hle1, hle3] at h1; exact h1
  have hz2 : ((p : ℤ) ^ 2 - 1) * (sigmaK 2 (p ^ r) : ℤ) = (p : ℤ) ^ (2 * (r + 1)) - 1 := by
    zify [hle2, hle4] at h2; exact h2
  have hmul : ((p : ℤ) - 1) * (((p : ℤ) + 1) * (sigmaK 2 (p ^ r) : ℤ)) =
      ((p : ℤ) - 1) * (((p : ℤ) ^ (r + 1) + 1) * (sigmaK 1 (p ^ r) : ℤ)) := by
    have hpow : (p : ℤ) ^ (2 * (r + 1)) = ((p : ℤ) ^ (r + 1)) ^ 2 := by rw [mul_comm, pow_mul]
    rw [hpow] at hz2
    linear_combination hz2 - ((p : ℤ) ^ (r + 1) + 1) * hz1
  have hpne : (p : ℤ) - 1 ≠ 0 := by have := hp.two_le; omega
  have hres := mul_left_cancel₀ hpne hmul
  exact_mod_cast hres

private lemma sigmaK_prime_pow_dvd (p r : ℕ) (hp : p.Prime) :
    sigmaK 1 (p ^ r) ∣ sigmaK 2 (p ^ r) * sigmaK 3 (p ^ r) := by
  have hrel := sigmaK_prime_pow_rel p r hp
  -- Case split on parity of `r`!
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- `r = 2 * k`: `(p + 1) ∣ (p^(2*k + 1) + 1)`, so `σ_1(p^r) ∣ σ_2(p^r)`!
    have hd : (p + 1) ∣ (p ^ (r + 1) + 1) := by
      have hodd : Odd (r + 1) := ⟨k, by omega⟩
      have h := Odd.nat_add_dvd_pow_add_pow p 1 hodd
      simpa using h
    obtain ⟨q, hq⟩ := hd
    have hmul : (p + 1) * sigmaK 2 (p ^ r) = (p + 1) * (q * sigmaK 1 (p ^ r)) := by
      rw [hrel, hq, mul_assoc]
    have h2 : sigmaK 2 (p ^ r) = q * sigmaK 1 (p ^ r) :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < p + 1) hmul
    exact dvd_mul_of_dvd_left ⟨q, by linarith⟩ _
  · -- `r = 2 * k + 1`: `(p + 1) ∣ σ_3(p^r)` (pairing `i = 2*j` and `i = 2*j + 1`)!
    have hd : (p + 1) ∣ sigmaK 3 (p ^ r) := by
      rw [sigmaK_prime_pow 3 p r hp, hk]
      have hpair : ∀ k : ℕ, ∑ i ∈ range (2 * k + 1 + 1), p ^ (3 * i) =
          ∑ j ∈ range (k + 1), p ^ (6 * j) * (1 + p ^ 3) := by
        intro k
        induction k with
        | zero => simp [sum_range_succ]
        | succ k ih =>
            rw [show 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 2 by omega,
                sum_range_succ, sum_range_succ, ih]
            conv_rhs => rw [sum_range_succ]
            have h1 : p ^ (3 * (2 * k + 2)) = p ^ (6 * (k + 1)) := by congr 1; omega
            have h2 : p ^ (3 * (2 * k + 3)) = p ^ (6 * (k + 1)) * p ^ 3 := by
              rw [← pow_add]; congr 1; omega
            rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega, h1, h2]
            ring
      rw [hpair k]
      refine dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
      have h3 : (p + 1) ∣ (1 + p ^ 3) := by
        have h := Odd.nat_add_dvd_pow_add_pow 1 p ⟨1, rfl⟩
        rw [one_pow, add_comm 1 p] at h
        exact h
      exact h3
    obtain ⟨q, hq⟩ := hd
    refine ⟨(p ^ (r + 1) + 1) * q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p + 1)
    calc (p + 1) * (sigmaK 2 (p ^ r) * sigmaK 3 (p ^ r))
      _ = ((p + 1) * sigmaK 2 (p ^ r)) * sigmaK 3 (p ^ r) := by ring
      _ = ((p ^ (r + 1) + 1) * sigmaK 1 (p ^ r)) * ((p + 1) * q) := by rw [hrel, hq]
      _ = (p + 1) * (sigmaK 1 (p ^ r) * ((p ^ (r + 1) + 1) * q)) := by ring

private lemma sigmaK_one_dvd_prod (n : ℕ) (hn : 1 ≤ n) :
    sigmaK 1 n ∣ sigmaK 2 n * sigmaK 3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [sigmaK]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      set r := n.factorization p
      set m := n / p ^ r
      have hpow_dvd : p ^ r ∣ n := Nat.ordProj_dvd n p
      have hnm : p ^ r * m = n := Nat.mul_div_cancel' hpow_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpow_dvd) (pow_pos hp.pos r)
      have hcop : Nat.Coprime (p ^ r) m := by
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left r
        intro h
        have hpow1 : p ^ (r + 1) ∣ n := by rw [← hnm, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ r) h
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow1
        dsimp only [r] at hle; omega
      have hmlt : m < n := by
        have hr1 : 1 ≤ r := by
          have : p ∣ n := Nat.minFac_dvd n
          exact (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using this)
        have hpr2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      rw [← hnm, sigmaK_mul_coprime 1 hcop, sigmaK_mul_coprime 2 hcop, sigmaK_mul_coprime 3 hcop]
      rw [show sigmaK 2 (p ^ r) * sigmaK 2 m * (sigmaK 3 (p ^ r) * sigmaK 3 m) =
          (sigmaK 2 (p ^ r) * sigmaK 3 (p ^ r)) * (sigmaK 2 m * sigmaK 3 m) by ring]
      exact mul_dvd_mul (sigmaK_prime_pow_dvd p r hp) (ih m hmlt hm1)

private def fInt (n : ℕ) : ℕ :=
  if n = 0 then 0 else (sigmaK 2 n * sigmaK 3 n) / sigmaK 1 n

private lemma fInt_mul_sigma1 (n : ℕ) (hn : 1 ≤ n) :
    fInt n * sigmaK 1 n = sigmaK 2 n * sigmaK 3 n := by
  simp only [fInt, show n ≠ 0 by omega, ↓reduceIte]
  exact Nat.div_mul_cancel (sigmaK_one_dvd_prod n hn)

private lemma fInt_mul_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : Nat.Coprime a b) :
    fInt (a * b) = fInt a * fInt b := by
  have hs_pos : 0 < sigmaK 1 a * sigmaK 1 b :=
    Nat.mul_pos (sigmaK_pos 1 a ha) (sigmaK_pos 1 b hb)
  apply Nat.eq_of_mul_eq_mul_right hs_pos
  calc fInt (a * b) * (sigmaK 1 a * sigmaK 1 b)
    _ = fInt (a * b) * sigmaK 1 (a * b) := by rw [sigmaK_mul_coprime 1 h]
    _ = sigmaK 2 (a * b) * sigmaK 3 (a * b) := fInt_mul_sigma1 (a * b) (by nlinarith)
    _ = (sigmaK 2 a * sigmaK 3 a) * (sigmaK 2 b * sigmaK 3 b) := by
          rw [sigmaK_mul_coprime 2 h, sigmaK_mul_coprime 3 h]; ring
    _ = (fInt a * sigmaK 1 a) * (fInt b * sigmaK 1 b) := by
          rw [fInt_mul_sigma1 a ha, fInt_mul_sigma1 b hb]
    _ = fInt a * fInt b * (sigmaK 1 a * sigmaK 1 b) := by ring

private lemma fInt_prime_pow_gauss {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    ((p ^ r : ℕ) : ℤ) ∣ ((fInt (p ^ r) : ℤ) - (fInt (p ^ (r - 1)) : ℤ)) := by
  -- Multiply by `(p + 1)` (which is coprime to `p^r`):
  -- `(p + 1) * fInt (p^k) = (p^(k+1) + 1) * sigmaK 3 (p^k)`!
  have hmul_eq : ∀ k : ℕ, (p + 1) * fInt (p ^ k) = (p ^ (k + 1) + 1) * sigmaK 3 (p ^ k) := by
    intro k
    have hs_pos : 0 < sigmaK 1 (p ^ k) := sigmaK_pos 1 (p ^ k) (Nat.one_le_pow k p hp.pos)
    apply Nat.eq_of_mul_eq_mul_right hs_pos
    calc (p + 1) * fInt (p ^ k) * sigmaK 1 (p ^ k)
      _ = (p + 1) * (fInt (p ^ k) * sigmaK 1 (p ^ k)) := by ring
      _ = (p + 1) * (sigmaK 2 (p ^ k) * sigmaK 3 (p ^ k)) := by
            rw [fInt_mul_sigma1 (p ^ k) (Nat.one_le_pow k p hp.pos)]
      _ = ((p + 1) * sigmaK 2 (p ^ k)) * sigmaK 3 (p ^ k) := by ring
      _ = ((p ^ (k + 1) + 1) * sigmaK 1 (p ^ k)) * sigmaK 3 (p ^ k) := by
            rw [sigmaK_prime_pow_rel p k hp]
      _ = (p ^ (k + 1) + 1) * sigmaK 3 (p ^ k) * sigmaK 1 (p ^ k) := by ring
  have hsig3_step : sigmaK 3 (p ^ r) = sigmaK 3 (p ^ (r - 1)) + p ^ (3 * r) := by
    rw [sigmaK_prime_pow 3 p r hp, sigmaK_prime_pow 3 p (r - 1) hp,
        show r - 1 + 1 = r by omega, sum_range_succ]
  have h1 := hmul_eq r
  have h2 := hmul_eq (r - 1)
  have hdiff : ((p + 1 : ℕ) : ℤ) * ((fInt (p ^ r) : ℤ) - (fInt (p ^ (r - 1)) : ℤ)) =
      ((p ^ r : ℕ) : ℤ) * (((p : ℤ) - 1) * (sigmaK 3 (p ^ (r - 1)) : ℤ) +
        ((p : ℤ) ^ (r + 1) + 1) * (p : ℤ) ^ (2 * r)) := by
    have hz1 : ((p + 1 : ℕ) : ℤ) * (fInt (p ^ r) : ℤ) =
        ((p : ℤ) ^ (r + 1) + 1) * (sigmaK 3 (p ^ r) : ℤ) := by exact_mod_cast h1
    have hz2 : ((p + 1 : ℕ) : ℤ) * (fInt (p ^ (r - 1)) : ℤ) =
        ((p : ℤ) ^ r + 1) * (sigmaK 3 (p ^ (r - 1)) : ℤ) := by
      rw [show r - 1 + 1 = r by omega] at h2; exact_mod_cast h2
    have hzs : (sigmaK 3 (p ^ r) : ℤ) = (sigmaK 3 (p ^ (r - 1)) : ℤ) + (p : ℤ) ^ (3 * r) := by
      exact_mod_cast hsig3_step
    have hp1 : (p : ℤ) ^ (r + 1) = (p : ℤ) ^ r * (p : ℤ) := pow_succ (p : ℤ) r
    have hp3 : (p : ℤ) ^ (3 * r) = (p : ℤ) ^ r * (p : ℤ) ^ (2 * r) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_sub, hz1, hz2, hzs, hp3]
    push_cast
    linear_combination (sigmaK 3 (p ^ (r - 1)) : ℤ) * hp1
  have hcop : IsCoprime ((p ^ r : ℕ) : ℤ) ((p + 1 : ℕ) : ℤ) := by
    have hnp : ¬ p ∣ (p + 1) := by
      intro h
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h
      exact hp.not_dvd_one h1
    exact ((hp.coprime_iff_not_dvd.mpr hnp).pow_left r).isCoprime
  exact hcop.dvd_of_dvd_mul_left ⟨_, hdiff⟩

private lemma a320416_eq_expLogCoeffs :
    ∀ n : ℕ, a320416 n = expLogCoeffs (fun k => (fInt k : ℤ)) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [a320416, expLogCoeffs]
    | succ n =>
        rw [a320416, expLogCoeffs]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        have hlt : n - j.val < n + 1 := by omega
        rw [ih (n - j.val) hlt]
        congr 1
        simp only [L320416, Nat.succ_ne_zero, ↓reduceIte]
        have hs0 : ((sigmaK 1 (j.val + 1) : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (sigmaK_pos 1 (j.val + 1) (by omega)).ne'
        have hmul : ((fInt (j.val + 1) : ℕ) : ℚ) * ((sigmaK 1 (j.val + 1) : ℕ) : ℚ) =
            ((sigmaK 2 (j.val + 1) * sigmaK 3 (j.val + 1) : ℕ) : ℚ) := by
          exact_mod_cast fInt_mul_sigma1 (j.val + 1) (by omega)
        rw [div_eq_iff hs0]
        simpa [mul_comm] using hmul.symm

theorem main_proof :
    ∀ n : ℕ, ∃ z : ℤ, a320416 n = (z : ℚ) := by
  have hint : isIntegerSeries (expLogSeries fun k => (fInt k : ℤ)) := by
    apply isIntegerSeries_of_gauss_cong (fun k => (fInt k : ℤ))
    intro p r m hp hr hm hpm
    have hcop1 : Nat.Coprime (p ^ r) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left r
    have hcop2 : Nat.Coprime (p ^ (r - 1)) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left (r - 1)
    rw [fInt_mul_coprime (Nat.one_le_pow r p hp.pos) hm hcop1,
        fInt_mul_coprime (Nat.one_le_pow (r - 1) p hp.pos) hm hcop2,
        Nat.cast_mul, Nat.cast_mul, ← sub_mul]
    exact dvd_mul_of_dvd_left (fInt_prime_pow_gauss hp hr) _
  intro n
  rw [a320416_eq_expLogCoeffs n]
  simpa [expLogSeries] using hint n

end OMA.S_oeis_a320416

theorem OMA.solution : type_of% @OMA.S_oeis_a320416.main :=
  OMA.S_oeis_a320416.main_proof
