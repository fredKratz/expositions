import OMAStatements.S_oeis_a352275
import Mathlib

/-!
# Proof of Peter Bala's supercongruences for OEIS A352275

For n >= 1, we rewrite a(n) = Sum_{k=0}^{2n} n/(n+2k) * C(n+2k, k) as
[u^{2n}] ((1 - u^2)/(1 + u + u^2)) * (1 + u)^{5n} = Sum_{j=0}^{2n} e_j * C(5n, 2n - j),
where e_0 = 1 and e_j = 2 (if 3 | j) or -1 (if 3 nmid j) for j >= 1.

For a prime p >= 5, N0 = n * p^{r-1}, N = N0 * p:
Write (1 + u)^p = (1 + u^p) + p * g(u). Since p is odd and not divisible by 3,
(1 + u + u^2) | g(u) in Z[u], so P_m(u) = ((1 - u^2)/(1 + u + u^2)) * g(u)^m is a
polynomial in Z[u] with zero constant term, deg(P_m) < m * p, and anti-palindromic
symmetry P_m.coeff (m * p - i) = - P_m.coeff i.
Expanding (1 + u)^{5N} = (1 + u^p + p * g(u))^{5 N0}:
- m = 0 gives a(N0) (since e_{j*p} = e_j),
- m = 1 and m = 2 vanish identically by degree and anti-palindrome,
- m >= 3 pairs t and m - t into W(m, t) divisible by N0^3 / m!, yielding divisibility by p^{3r}.
-/

namespace OMA.A352275Proof

open OMA.S_oeis_a352275
open Finset

/-! ## Part 0: PowerSeries coefficient helpers -/

private lemma coeff_zero_mul_ps {R : Type*} [Semiring R] (f g : PowerSeries R) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, 0)]
  · intro q hq hne
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    exfalso; apply hne; ext <;> simp <;> omega
  · intro hnot
    exfalso; apply hnot; rw [HasAntidiagonal.mem_antidiagonal]; rfl

private lemma coeff_X_pow_mul_ps {R : Type*} [Semiring R] (s k : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff (s + k) (PowerSeries.X ^ s * f) = PowerSeries.coeff k f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (s, k)]
  · simp [PowerSeries.coeff_X_pow]
  · intro q hq hne
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    have hq1 : q.1 ≠ s := fun h => hne (by ext <;> simp <;> omega)
    simp [PowerSeries.coeff_X_pow, hq1]
  · intro hnot
    exfalso; apply hnot; rw [HasAntidiagonal.mem_antidiagonal]

private lemma coeff_X_pow_mul_eq_zero {R : Type*} [Semiring R] (m s : ℕ) (hms : m < s)
    (f : PowerSeries R) :
    PowerSeries.coeff m (PowerSeries.X ^ s * f) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine sum_eq_zero ?_
  intro p hp
  obtain ⟨a, b⟩ := p
  have hab : a + b = m := HasAntidiagonal.mem_antidiagonal.mp hp
  have has : a < s := by omega
  simp [PowerSeries.coeff_X_pow, has.ne]

/-! ## Part 1: Finite-difference lemma and algebraic rewriting of a(n) -/

private def T (n k : ℕ) : ℚ :=
  (n : ℚ) / ((n : ℚ) + 2 * (k : ℚ)) * (((n + 2 * k).choose k : ℕ) : ℚ)

private lemma sum_neg_one_pow_choose_mul_pow_eq_zero :
    ∀ m d : ℕ, d < m →
      ∑ k ∈ range (m + 1), (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * (k : ℚ) ^ d = 0 := by
  intro m
  induction m with
  | zero =>
      intro d hd
      omega
  | succ m ih =>
      intro d hd
      cases d with
      | zero =>
          have hpow :
              ∑ k ∈ range (m + 2), (-1 : ℚ) ^ (m + 1 - k) * (((m + 1).choose k : ℕ) : ℚ) =
                ((1 : ℚ) + (-1 : ℚ)) ^ (m + 1) := by
            rw [add_pow]
            refine sum_congr rfl ?_
            intro k _
            simp only [one_pow, one_mul]
          simpa [pow_zero, mul_one, add_neg_cancel, zero_pow (Nat.succ_ne_zero m)] using hpow
      | succ d =>
          have hsplit :
              ∑ k ∈ range (m + 2),
                  (-1 : ℚ) ^ (m + 1 - k) * (((m + 1).choose k : ℕ) : ℚ) * (k : ℚ) ^ (d + 1) =
                ∑ k ∈ range (m + 1),
                  (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) *
                    (((k : ℚ) + 1) ^ (d + 1) - (k : ℚ) ^ (d + 1)) := by
            rw [sum_range_succ']
            simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), mul_zero, add_zero]
            have hrhs :
                ∑ k ∈ range (m + 1),
                    (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) *
                      (((k : ℚ) + 1) ^ (d + 1) - (k : ℚ) ^ (d + 1)) =
                  (∑ k ∈ range (m + 1),
                      (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * ((k : ℚ) + 1) ^ (d + 1)) -
                    ∑ k ∈ range (m + 1),
                      (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * (k : ℚ) ^ (d + 1) := by
              rw [← sum_sub_distrib]
              refine sum_congr rfl ?_
              intro k _
              ring
            rw [hrhs]
            have h1 :
                ∑ k ∈ range (m + 1),
                    (-1 : ℚ) ^ (m + 1 - (k + 1)) * (((m + 1).choose (k + 1) : ℕ) : ℚ) *
                      ((k + 1 : ℕ) : ℚ) ^ (d + 1) =
                  (∑ k ∈ range (m + 1),
                      (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * ((k : ℚ) + 1) ^ (d + 1)) +
                    ∑ k ∈ range (m + 1),
                      (-1 : ℚ) ^ (m - k) * ((m.choose (k + 1) : ℕ) : ℚ) *
                        ((k : ℚ) + 1) ^ (d + 1) := by
              rw [← sum_add_distrib]
              refine sum_congr rfl ?_
              intro k _
              have hc : ((m + 1).choose (k + 1) : ℚ) = (m.choose k : ℚ) + (m.choose (k + 1) : ℚ) := by
                exact_mod_cast (by rw [Nat.choose_succ_succ, add_comm])
              have hexp : m + 1 - (k + 1) = m - k := by omega
              rw [hexp, hc]
              push_cast
              ring
            rw [h1]
            have hshift :
                ∑ k ∈ range (m + 1),
                    (-1 : ℚ) ^ (m - k) * ((m.choose (k + 1) : ℕ) : ℚ) *
                      ((k : ℚ) + 1) ^ (d + 1) =
                  - ∑ k ∈ range (m + 1),
                      (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * (k : ℚ) ^ (d + 1) := by
              rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),
                Nat.cast_zero, mul_zero, zero_mul, add_zero]
              rw [sum_range_succ' (f := fun k => (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * (k : ℚ) ^ (d + 1))]
              simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), mul_zero, add_zero]
              rw [← sum_neg_distrib]
              refine sum_congr rfl ?_
              intro k hk
              have hk' : k < m := mem_range.mp hk
              have hexp : m - k = (m - (k + 1)) + 1 := by omega
              rw [hexp, pow_succ]
              push_cast
              ring
            rw [hshift, sub_eq_add_neg]
          rw [hsplit]
          have hdiff :
              ∀ k : ℕ, ((k : ℚ) + 1) ^ (d + 1) - (k : ℚ) ^ (d + 1) =
                ∑ i ∈ range (d + 1), (((d + 1).choose i : ℕ) : ℚ) * (k : ℚ) ^ i := by
            intro k
            rw [add_pow, sum_range_succ]
            simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right]
            refine sum_congr rfl ?_
            intro i _
            simp only [mul_comm]
          simp_rw [hdiff, mul_sum]
          rw [sum_comm]
          refine sum_eq_zero ?_
          intro i hi
          have hi' : i < m := by
            have := mem_range.mp hi
            omega
          have hpull :
              ∑ k ∈ range (m + 1),
                  (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) *
                    ((((d + 1).choose i : ℕ) : ℚ) * (k : ℚ) ^ i) =
                (((d + 1).choose i : ℕ) : ℚ) *
                  ∑ k ∈ range (m + 1),
                    (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * (k : ℚ) ^ i := by
            rw [mul_sum]
            refine sum_congr rfl ?_
            intro k _
            ring
          rw [hpull, ih i hi', mul_zero]

private lemma prod_linear_is_poly (a d : ℕ) :
    ∃ c : ℕ → ℚ, ∀ k : ℕ,
      ∏ i ∈ range d, ((a : ℚ) + 2 * (k : ℚ) - (i : ℚ)) =
        ∑ j ∈ range (d + 1), c j * (k : ℚ) ^ j := by
  induction d with
  | zero =>
      refine ⟨fun _ => 1, fun k => by simp⟩
  | succ d ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨fun j =>
        (if j = 0 then 0 else 2 * c (j - 1)) +
          (if j ≤ d then ((a : ℚ) - (d : ℚ)) * c j else 0), fun k => ?_⟩
      rw [prod_range_succ, hc k]
      have h1 :
          (∑ j ∈ range (d + 1), c j * (k : ℚ) ^ j) * ((a : ℚ) + 2 * (k : ℚ) - (d : ℚ)) =
            (∑ j ∈ range (d + 1), (2 * c j) * (k : ℚ) ^ (j + 1)) +
              ∑ j ∈ range (d + 1), (((a : ℚ) - (d : ℚ)) * c j) * (k : ℚ) ^ j := by
        rw [← sum_add_distrib, sum_mul]
        refine sum_congr rfl ?_
        intro j _
        rw [pow_succ]
        ring
      rw [h1]
      have hshift :
          ∑ j ∈ range (d + 1), (2 * c j) * (k : ℚ) ^ (j + 1) =
            ∑ j ∈ range (d + 2), (if j = 0 then 0 else 2 * c (j - 1)) * (k : ℚ) ^ j := by
        rw [sum_range_succ' (f := fun j => (if j = 0 then 0 else 2 * c (j - 1)) * (k : ℚ) ^ j)]
        simp
      have hpad :
          ∑ j ∈ range (d + 1), (((a : ℚ) - (d : ℚ)) * c j) * (k : ℚ) ^ j =
            ∑ j ∈ range (d + 2), (if j ≤ d then ((a : ℚ) - (d : ℚ)) * c j else 0) * (k : ℚ) ^ j := by
        rw [sum_range_succ (f := fun j => (if j ≤ d then ((a : ℚ) - (d : ℚ)) * c j else 0) * (k : ℚ) ^ j)]
        simp only [Nat.not_succ_le_self, ↓reduceIte, zero_mul, add_zero]
        refine sum_congr rfl ?_
        intro j hj
        have hj' : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simp [hj']
      rw [hshift, hpad, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro j _
      ring

private lemma T_mul_choose_eq (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : k ≤ m) :
    T n k * (((n + k).choose (m - k) : ℕ) : ℚ) =
      (n : ℚ) / (m : ℚ) * ((m.choose k : ℕ) : ℚ) *
        (∏ i ∈ range (m - 1), (((n - 1 : ℕ) : ℚ) + 2 * (k : ℚ) - (i : ℚ))) /
          ((m - 1).factorial : ℚ) := by
  unfold T
  by_cases hlen : m ≤ n + 2 * k
  · have hmk : m - k ≤ n + k := by omega
    have hn2k_pos : (0 : ℚ) < (n : ℚ) + 2 * (k : ℚ) := by positivity
    have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
    have hfac_m1 : ((m - 1).factorial : ℚ) ≠ 0 := by positivity
    have hprod_eq :
        ∏ i ∈ range (m - 1), (((n - 1 : ℕ) : ℚ) + 2 * (k : ℚ) - (i : ℚ)) =
          (((n + 2 * k - 1).choose (m - 1) : ℕ) : ℚ) * ((m - 1).factorial : ℚ) := by
      have hdesc :
          ∏ i ∈ range (m - 1), (((n - 1 : ℕ) : ℚ) + 2 * (k : ℚ) - (i : ℚ)) =
            (((n + 2 * k - 1).descFactorial (m - 1) : ℕ) : ℚ) := by
        have hle : m - 1 ≤ n + 2 * k - 1 := by omega
        have hcast :
            ∀ d : ℕ, d ≤ n + 2 * k - 1 →
              ∏ i ∈ range d, (((n - 1 : ℕ) : ℚ) + 2 * (k : ℚ) - (i : ℚ)) =
                (((n + 2 * k - 1).descFactorial d : ℕ) : ℚ) := by
          intro d hd
          induction d with
          | zero => simp
          | succ d ihd =>
              rw [prod_range_succ, Nat.descFactorial_succ, ihd (Nat.le_of_succ_le hd)]
              have hid : d ≤ n + 2 * k - 1 := Nat.le_of_succ_le hd
              have hsub : ((n + 2 * k - 1 - d : ℕ) : ℚ) =
                  ((n - 1 : ℕ) : ℚ) + 2 * (k : ℚ) - (d : ℚ) := by
                have h2 : d ≤ (n - 1) + 2 * k := by omega
                have h3 : (n - 1 : ℕ) + 2 * k - d = n + 2 * k - 1 - d := by omega
                rw [← h3]
                push_cast [h2]
                ring
              push_cast
              rw [hsub]
              ring
        exact hcast (m - 1) hle
      rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      ring
    rw [hprod_eq]
    have hmul_div :
        (n : ℚ) / (m : ℚ) * ((m.choose k : ℕ) : ℚ) *
            ((((n + 2 * k - 1).choose (m - 1) : ℕ) : ℚ) * ((m - 1).factorial : ℚ)) /
              ((m - 1).factorial : ℚ) =
          (n : ℚ) / (m : ℚ) * ((m.choose k : ℕ) : ℚ) *
            (((n + 2 * k - 1).choose (m - 1) : ℕ) : ℚ) := by
      field_simp
    rw [hmul_div]
    have hcomb :
        ((n + 2 * k).choose k : ℕ) * ((n + k).choose (m - k) : ℕ) * m =
          (n + 2 * k) * (m.choose k) * ((n + 2 * k - 1).choose (m - 1)) := by
      have hA : (n + 2 * k).choose k * (k.factorial * (n + k).factorial) = (n + 2 * k).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 2 * k)
        have hsub : n + 2 * k - k = n + k := by omega
        rw [hsub, mul_assoc] at h
        exact h
      have hB : (n + k).choose (m - k) * ((m - k).factorial * (n + 2 * k - m).factorial) =
          (n + k).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial hmk
        have hsub : n + k - (m - k) = n + 2 * k - m := by omega
        rw [hsub, mul_assoc] at h
        exact h
      have hC : m.choose k * (k.factorial * (m - k).factorial) = m.factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial hk
        rw [mul_assoc] at h
        exact h
      have hD : (n + 2 * k - 1).choose (m - 1) * ((m - 1).factorial * (n + 2 * k - m).factorial) =
          (n + 2 * k - 1).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m - 1 ≤ n + 2 * k - 1)
        have hsub : n + 2 * k - 1 - (m - 1) = n + 2 * k - m := by omega
        rw [hsub, mul_assoc] at h
        exact h
      have hm_fac : m * (m - 1).factorial = m.factorial :=
        Nat.mul_factorial_pred (by omega : m ≠ 0)
      have hn_fac : (n + 2 * k) * (n + 2 * k - 1).factorial = (n + 2 * k).factorial :=
        Nat.mul_factorial_pred (by omega : n + 2 * k ≠ 0)
      have hbig1 :
          ((n + 2 * k).choose k * (n + k).choose (m - k) * m) *
              (k.factorial * (m - k).factorial * (n + k).factorial *
                (n + 2 * k - m).factorial * (m - 1).factorial) =
            (n + 2 * k).factorial * (n + k).factorial * m.factorial := by
        calc
          ((n + 2 * k).choose k * (n + k).choose (m - k) * m) *
              (k.factorial * (m - k).factorial * (n + k).factorial *
                (n + 2 * k - m).factorial * (m - 1).factorial)
              = ((n + 2 * k).choose k * (k.factorial * (n + k).factorial)) *
                  ((n + k).choose (m - k) * ((m - k).factorial * (n + 2 * k - m).factorial)) *
                  (m * (m - 1).factorial) := by ring
          _ = (n + 2 * k).factorial * (n + k).factorial * m.factorial := by rw [hA, hB, hm_fac]
      have hbig2 :
          ((n + 2 * k) * m.choose k * (n + 2 * k - 1).choose (m - 1)) *
              (k.factorial * (m - k).factorial * (n + k).factorial *
                (n + 2 * k - m).factorial * (m - 1).factorial) =
            (n + 2 * k).factorial * (n + k).factorial * m.factorial := by
        calc
          ((n + 2 * k) * m.choose k * (n + 2 * k - 1).choose (m - 1)) *
              (k.factorial * (m - k).factorial * (n + k).factorial *
                (n + 2 * k - m).factorial * (m - 1).factorial)
              = (m.choose k * (k.factorial * (m - k).factorial)) *
                  ((n + 2 * k) *
                    ((n + 2 * k - 1).choose (m - 1) * ((m - 1).factorial * (n + 2 * k - m).factorial))) *
                  (n + k).factorial := by ring
          _ = m.factorial * ((n + 2 * k) * (n + 2 * k - 1).factorial) * (n + k).factorial := by
                rw [hC, hD]
          _ = (n + 2 * k).factorial * (n + k).factorial * m.factorial := by
                rw [hn_fac]; ring
      have hpos :
          0 < k.factorial * (m - k).factorial * (n + k).factorial *
            (n + 2 * k - m).factorial * (m - 1).factorial := by positivity
      exact Nat.eq_of_mul_eq_mul_right hpos (hbig1.trans hbig2.symm)
    have hcombQ :
        (((n + 2 * k).choose k : ℕ) : ℚ) * (((n + k).choose (m - k) : ℕ) : ℚ) * (m : ℚ) =
          ((n : ℚ) + 2 * (k : ℚ)) * ((m.choose k : ℕ) : ℚ) *
            (((n + 2 * k - 1).choose (m - 1) : ℕ) : ℚ) := by
      exact_mod_cast hcomb
    rw [mul_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff hn2k_pos.ne' hm_pos.ne']
    linear_combination (n : ℚ) * hcombQ
  · have hgt : n + k < m - k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    have hzero : ∏ i ∈ range (m - 1), (((n - 1 : ℕ) : ℚ) + 2 * (k : ℚ) - (i : ℚ)) = 0 := by
      refine prod_eq_zero (mem_range.mpr (show n + 2 * k - 1 < m - 1 by omega)) ?_
      have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        exact_mod_cast (by omega : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1)
      have h2 : ((n + 2 * k - 1 : ℕ) : ℚ) = (n : ℚ) + 2 * (k : ℚ) - 1 := by
        exact_mod_cast (by omega : ((n + 2 * k - 1 : ℕ) : ℤ) = (n : ℤ) + 2 * (k : ℤ) - 1)
      rw [hn1, h2]
      ring
    rw [hzero]
    ring

private lemma ballot_finite_diff (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ k ∈ range (m + 1), (-1 : ℚ) ^ (m - k) * T n k * (((n + k).choose (m - k) : ℕ) : ℚ) = 0 := by
  obtain ⟨c, hc⟩ := prod_linear_is_poly (n - 1) (m - 1)
  have hterm :
      ∑ k ∈ range (m + 1), (-1 : ℚ) ^ (m - k) * T n k * (((n + k).choose (m - k) : ℕ) : ℚ) =
        ((n : ℚ) / ((m : ℚ) * ((m - 1).factorial : ℚ))) *
          ∑ k ∈ range (m + 1),
            (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * (∑ j ∈ range m, c j * (k : ℚ) ^ j) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_assoc, T_mul_choose_eq n m k hn hm hk', hc k]
    have hm1 : (m - 1) + 1 = m := by omega
    rw [hm1]
    ring
  rw [hterm]
  have hsum_zero :
      ∑ k ∈ range (m + 1),
          (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * (∑ j ∈ range m, c j * (k : ℚ) ^ j) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero ?_
    intro j hj
    have hpull :
        ∑ k ∈ range (m + 1),
            (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * (c j * (k : ℚ) ^ j) =
          c j * ∑ k ∈ range (m + 1), (-1 : ℚ) ^ (m - k) * ((m.choose k : ℕ) : ℚ) * (k : ℚ) ^ j := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro k _
      ring
    rw [hpull, sum_neg_one_pow_choose_mul_pow_eq_zero m j (mem_range.mp hj), mul_zero]
  rw [hsum_zero, mul_zero]

private noncomputable def invOneAdd : PowerSeries ℚ :=
  PowerSeries.mk (fun k => (-1 : ℚ) ^ k)

private lemma one_add_X_mul_invOneAdd :
    (1 + PowerSeries.X) * invOneAdd = 1 := by
  ext k
  cases k with
  | zero =>
      rw [coeff_zero_mul_ps]
      simp [invOneAdd]
  | succ k =>
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
      have hX : PowerSeries.X * invOneAdd = PowerSeries.X ^ 1 * invOneAdd := by simp
      rw [hX, show k + 1 = 1 + k by omega, coeff_X_pow_mul_ps]
      simp only [invOneAdd, PowerSeries.coeff_mk]
      rw [pow_add, pow_one]
      ring

private lemma ballot_binom_conv (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    ∑ k ∈ range (m + 1), T n k * (((4 * n - 2 * k).choose (m - k) : ℕ) : ℚ) =
      (((5 * n).choose m : ℕ) : ℚ) := by
  let Y : PowerSeries ℚ := PowerSeries.X * invOneAdd
  have h1subY : 1 - Y = invOneAdd := by
    have h : (1 + PowerSeries.X) * (1 - Y) = (1 + PowerSeries.X) * invOneAdd := by
      calc
        (1 + PowerSeries.X) * (1 - Y)
            = (1 + PowerSeries.X) - PowerSeries.X * ((1 + PowerSeries.X) * invOneAdd) := by
              dsimp [Y]; ring
        _ = (1 + PowerSeries.X) - PowerSeries.X * 1 := by rw [one_add_X_mul_invOneAdd]
        _ = 1 := by ring
        _ = (1 + PowerSeries.X) * invOneAdd := one_add_X_mul_invOneAdd.symm
    have h0 : (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
      intro hzero
      have := congrArg (PowerSeries.coeff 0) hzero
      simp at this
    exact mul_left_cancel₀ h0 h
  let B : PowerSeries ℚ :=
    ∑ k ∈ range (2 * n + 1),
      PowerSeries.C (T n k) * PowerSeries.X ^ k * (1 + PowerSeries.X) ^ (4 * n - 2 * k)
  have hB_eq : B = (1 + PowerSeries.X) ^ (5 * n) *
      ∑ k ∈ range (2 * n + 1), PowerSeries.C (T n k) * Y ^ k * (1 - Y) ^ (n + k) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro k hk
    have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [h1subY]
    have h5n : 5 * n = (n + 2 * k) + (4 * n - 2 * k) := by omega
    calc
      PowerSeries.C (T n k) * PowerSeries.X ^ k * (1 + PowerSeries.X) ^ (4 * n - 2 * k)
          = PowerSeries.C (T n k) * PowerSeries.X ^ k *
              ((1 + PowerSeries.X) * invOneAdd) ^ (n + 2 * k) * (1 + PowerSeries.X) ^ (4 * n - 2 * k) := by
            rw [one_add_X_mul_invOneAdd, one_pow, mul_one]
      _ = (1 + PowerSeries.X) ^ ((n + 2 * k) + (4 * n - 2 * k)) *
            (PowerSeries.C (T n k) * (PowerSeries.X ^ k * invOneAdd ^ k) * invOneAdd ^ (n + k)) := by
            rw [mul_pow, pow_add]
            have hpow : invOneAdd ^ (n + 2 * k) = invOneAdd ^ k * invOneAdd ^ (n + k) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            ring
      _ = (1 + PowerSeries.X) ^ (5 * n) * (PowerSeries.C (T n k) * Y ^ k * invOneAdd ^ (n + k)) := by
            rw [← h5n, mul_pow]
  have hY_expand :
      ∑ k ∈ range (2 * n + 1), PowerSeries.C (T n k) * Y ^ k * (1 - Y) ^ (n + k) =
        ∑ k ∈ range (2 * n + 1), ∑ j ∈ range (3 * n + 1),
          PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ (k + j) := by
    refine sum_congr rfl ?_
    intro k hk
    have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsub : 1 - Y = (-Y) + 1 := by ring
    rw [hsub, add_pow]
    have hle : n + k + 1 ≤ 3 * n + 1 := by omega
    have hpad :
        ∑ j ∈ range (n + k + 1), (-Y) ^ j * 1 ^ (n + k - j) * (((n + k).choose j : ℕ) : PowerSeries ℚ) =
          ∑ j ∈ range (3 * n + 1),
            PowerSeries.C ((-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ j := by
      rw [← sum_subset (range_mono hle)]
      · refine sum_congr rfl ?_
        intro j _
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
        have hcast : (((n + k).choose j : ℕ) : PowerSeries ℚ) =
            PowerSeries.C (((n + k).choose j : ℕ) : ℚ) := rfl
        have hneg : (-1 : PowerSeries ℚ) ^ j = PowerSeries.C ((-1 : ℚ) ^ j) := by simp
        rw [hcast, hneg, map_mul]
        ring
      · intro j hj hj_not
        have hgt : n + k < j := by rw [mem_range] at hj hj_not; omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, map_zero, zero_mul]
    rw [hpad, mul_sum]
    refine sum_congr rfl ?_
    intro j _
    rw [map_mul, map_mul, pow_add]
    simp only [map_mul]
    ring
  have hB_coeff : PowerSeries.coeff m B = (((5 * n).choose m : ℕ) : ℚ) := by
    rw [hB_eq, hY_expand, mul_sum]
    simp_rw [mul_sum]
    have hsplit :
        ∑ k ∈ range (2 * n + 1), ∑ j ∈ range (3 * n + 1),
            (1 + PowerSeries.X) ^ (5 * n) *
              (PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ (k + j)) =
          (∑ k ∈ range (2 * n + 1), ∑ j ∈ range (3 * n + 1),
              if k + j ≤ 2 * n then
                (1 + PowerSeries.X) ^ (5 * n) *
                  (PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ (k + j))
              else 0) +
          ∑ k ∈ range (2 * n + 1), ∑ j ∈ range (3 * n + 1),
              if 2 * n < k + j then
                (1 + PowerSeries.X) ^ (5 * n) *
                  (PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ (k + j))
              else 0 := by
      simp_rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro k _
      refine sum_congr rfl ?_
      intro j _
      by_cases hkj : k + j ≤ 2 * n
      · simp [hkj, not_lt.mpr hkj]
      · have hgt : 2 * n < k + j := by omega
        simp [hkj, hgt]
    rw [hsplit, map_add]
    have htail :
        PowerSeries.coeff m
            (∑ k ∈ range (2 * n + 1), ∑ j ∈ range (3 * n + 1),
              if 2 * n < k + j then
                (1 + PowerSeries.X) ^ (5 * n) *
                  (PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ (k + j))
              else 0) = 0 := by
      rw [map_sum]
      refine sum_eq_zero ?_
      intro k _
      rw [map_sum]
      refine sum_eq_zero ?_
      intro j _
      split_ifs with hgt
      · have hms : m < k + j := by omega
        have heq :
            (1 + PowerSeries.X) ^ (5 * n) *
                (PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ (k + j)) =
              PowerSeries.X ^ (k + j) *
                ((1 + PowerSeries.X) ^ (5 * n) *
                  PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) *
                  invOneAdd ^ (k + j)) := by
          dsimp [Y]
          rw [mul_pow]
          ring
        rw [heq, coeff_X_pow_mul_eq_zero m (k + j) hms]
      · simp
    rw [htail, add_zero]
    have hhead :
        (∑ k ∈ range (2 * n + 1), ∑ j ∈ range (3 * n + 1),
            if k + j ≤ 2 * n then
              (1 + PowerSeries.X) ^ (5 * n) *
                (PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ (k + j))
            else 0) =
          (1 + PowerSeries.X) ^ (5 * n) := by
      have hreidx :
          (∑ k ∈ range (2 * n + 1), ∑ j ∈ range (3 * n + 1),
              if k + j ≤ 2 * n then
                (1 + PowerSeries.X) ^ (5 * n) *
                  (PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ (k + j))
              else 0) =
            ∑ s ∈ range (2 * n + 1),
              (1 + PowerSeries.X) ^ (5 * n) * Y ^ s *
                PowerSeries.C (∑ k ∈ range (s + 1),
                  (-1 : ℚ) ^ (s - k) * T n k * (((n + k).choose (s - k) : ℕ) : ℚ)) := by
        have hdiag :
            ∀ f : ℕ → ℕ → PowerSeries ℚ,
              (∑ k ∈ range (2 * n + 1), ∑ j ∈ range (3 * n + 1),
                if k + j ≤ 2 * n then f k j else 0) =
              ∑ s ∈ range (2 * n + 1), ∑ k ∈ range (s + 1), f k (s - k) := by
          intro f
          have hL :
              (∑ k ∈ range (2 * n + 1), ∑ j ∈ range (3 * n + 1),
                  if k + j ≤ 2 * n then f k j else 0) =
                ∑ x ∈ (range (2 * n + 1) ×ˢ range (3 * n + 1)).filter (fun x => x.1 + x.2 ≤ 2 * n),
                  f x.1 x.2 := by
            rw [← sum_product', sum_filter]
          have hR :
              (∑ s ∈ range (2 * n + 1), ∑ k ∈ range (s + 1), f k (s - k)) =
                ∑ y ∈ (range (2 * n + 1) ×ˢ range (2 * n + 1)).filter (fun y => y.2 ≤ y.1),
                  f y.2 (y.1 - y.2) := by
            symm
            rw [sum_filter, Finset.sum_product]
            refine sum_congr rfl ?_
            intro s hs
            rw [mem_range] at hs
            have hfilt_s :
                (∑ k ∈ range (2 * n + 1), if k ≤ s then f k (s - k) else 0) =
                  ∑ k ∈ (range (2 * n + 1)).filter (fun k => k ≤ s), f k (s - k) := by
              rw [sum_filter]
            rw [hfilt_s]
            have hset : (range (2 * n + 1)).filter (fun k => k ≤ s) = range (s + 1) := by
              ext k; simp only [mem_filter, mem_range]; omega
            rw [hset]
          rw [hL, hR]
          refine sum_nbij' (fun p => (p.1 + p.2, p.1)) (fun q => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            rw [mem_filter, mem_product, mem_range, mem_range] at hp
            rw [mem_filter, mem_product, mem_range, mem_range]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · intro q hq
            rw [mem_filter, mem_product, mem_range, mem_range] at hq
            rw [mem_filter, mem_product, mem_range, mem_range]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · intro p hp
            rw [mem_filter] at hp
            ext
            · dsimp
            · dsimp; omega
          · intro q hq
            rw [mem_filter] at hq
            ext
            · dsimp; omega
            · dsimp
          · intro p _
            simp
        rw [hdiag (fun k j => (1 + PowerSeries.X) ^ (5 * n) *
          (PowerSeries.C (T n k * (-1 : ℚ) ^ j * (((n + k).choose j : ℕ) : ℚ)) * Y ^ (k + j)))]
        refine sum_congr rfl ?_
        intro s _
        rw [map_sum, mul_sum]
        refine sum_congr rfl ?_
        intro k hk
        have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have : k + (s - k) = s := by omega
        rw [this]
        ring
      rw [hreidx, sum_range_succ']
      have h0 :
          (1 + PowerSeries.X) ^ (5 * n) * Y ^ 0 *
              PowerSeries.C (∑ k ∈ range (0 + 1),
                (-1 : ℚ) ^ (0 - k) * T n k * (((n + k).choose (0 - k) : ℕ) : ℚ)) =
            (1 + PowerSeries.X) ^ (5 * n) := by
        have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        simp [T, hn0]
      have hpos :
          ∑ s ∈ range (2 * n),
              (1 + PowerSeries.X) ^ (5 * n) * Y ^ (s + 1) *
                PowerSeries.C (∑ k ∈ range (s + 1 + 1),
                  (-1 : ℚ) ^ (s + 1 - k) * T n k * (((n + k).choose (s + 1 - k) : ℕ) : ℚ)) = 0 := by
        refine sum_eq_zero ?_
        intro s _
        rw [ballot_finite_diff n (s + 1) hn (Nat.succ_pos s), map_zero, mul_zero]
      rw [hpos, zero_add, h0]
    rw [hhead]
    have h1 : (1 + PowerSeries.X : PowerSeries ℚ) = PowerSeries.X + 1 := add_comm _ _
    rw [h1, add_pow, map_sum]
    rw [sum_eq_single m]
    · rw [one_pow, mul_one]
      have hC : (((5 * n).choose m : ℕ) : PowerSeries ℚ) =
          PowerSeries.C (((5 * n).choose m : ℕ) : ℚ) := rfl
      rw [hC, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
    · intro k _ hkm
      rw [one_pow, mul_one]
      have hC : (((5 * n).choose k : ℕ) : PowerSeries ℚ) =
          PowerSeries.C (((5 * n).choose k : ℕ) : ℚ) := rfl
      rw [hC, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [hkm.symm]
    · intro hm_not
      exfalso; apply hm_not; exact mem_range.mpr (by omega)
  have hB_lhs :
      PowerSeries.coeff m B =
        ∑ k ∈ range (m + 1), T n k * (((4 * n - 2 * k).choose (m - k) : ℕ) : ℚ) := by
    dsimp [B]
    rw [map_sum]
    have hsub : m + 1 ≤ 2 * n + 1 := by omega
    rw [← sum_subset (range_mono hsub)]
    · refine sum_congr rfl ?_
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      have hpow_coeff :
          PowerSeries.coeff m (PowerSeries.X ^ k * (1 + PowerSeries.X : PowerSeries ℚ) ^ (4 * n - 2 * k)) =
            (((4 * n - 2 * k).choose (m - k) : ℕ) : ℚ) := by
        rw [show m = k + (m - k) by omega, coeff_X_pow_mul_ps]
        have h1 : (1 + PowerSeries.X : PowerSeries ℚ) = PowerSeries.X + 1 := add_comm _ _
        rw [h1, add_pow, map_sum]
        by_cases hmk_le : m - k ≤ 4 * n - 2 * k
        · rw [sum_eq_single (m - k)]
          · rw [one_pow, mul_one]
            have hC : (((4 * n - 2 * k).choose (m - k) : ℕ) : PowerSeries ℚ) =
                PowerSeries.C (((4 * n - 2 * k).choose (m - k) : ℕ) : ℚ) := rfl
            rw [hC, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
            simp
          · intro j _ hj
            rw [one_pow, mul_one]
            have hC : (((4 * n - 2 * k).choose j : ℕ) : PowerSeries ℚ) =
                PowerSeries.C (((4 * n - 2 * k).choose j : ℕ) : ℚ) := rfl
            rw [hC, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
            simp [hj.symm]
          · intro hnot
            exfalso; apply hnot; exact mem_range.mpr (by omega)
        · have hgt : 4 * n - 2 * k < m - k := by omega
          have hsub_eq : k + (m - k) - k = m - k := by omega
          rw [hsub_eq, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
          refine sum_eq_zero ?_
          intro j hj
          have hne : m - k ≠ j := by rw [mem_range] at hj; omega
          rw [one_pow, mul_one]
          have hC : (((4 * n - 2 * k).choose j : ℕ) : PowerSeries ℚ) =
              PowerSeries.C (((4 * n - 2 * k).choose j : ℕ) : ℚ) := rfl
          rw [hC, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          simp [hne]
      rw [hpow_coeff]
    · intro k hk hk_not
      have hgt : m < k := by rw [mem_range] at hk hk_not; omega
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq_zero m k hgt, mul_zero]
  rw [← hB_lhs, hB_coeff]

/-! ## Part 2: The period-3 coefficient sequence eN and the identity I(r) = 1 -/

private def eN (j : ℕ) : ℤ :=
  if j = 0 then 1 else if j % 3 = 0 then 2 else -1

private def eP (x : ℤ) : ℤ :=
  if x % 3 = 0 then 2 else -1

private lemma eP_neg (x : ℤ) : eP (-x) = eP x := by
  unfold eP
  have : (-x) % 3 = 0 ↔ x % 3 = 0 := by omega
  simp [this]

private lemma eP_step (y : ℤ) : eP y + 2 * eP (y - 1) + eP (y - 2) = eP (y - 1) := by
  unfold eP
  omega

private lemma eN_eq_eP (j : ℕ) : eN j = eP (j : ℤ) - if j = 0 then 1 else 0 := by
  unfold eN eP
  cases j with
  | zero => simp
  | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one,
        sub_zero]
      split_ifs <;> omega

private lemma eN_mul_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (x : ℕ) :
    eN (x * p) = eN x := by
  unfold eN
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp3 : ¬ 3 ∣ p := by
    intro hdvd
    have := (Nat.dvd_prime hp).mp hdvd
    omega
  cases x with
  | zero => simp
  | succ x =>
      have hxp : (x + 1) * p ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero x) hp0
      have hmod : ((x + 1) * p) % 3 = 0 ↔ (x + 1) % 3 = 0 := by
        rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
        exact (Nat.Prime.dvd_mul Nat.prime_three).trans (by simp [hp3])
      simp [hxp, hmod]

private lemma sum_choose_succ_step (N : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range (N + 2), f j * (((N + 1).choose j : ℕ) : ℤ) =
      ∑ j ∈ range (N + 1), (f j + f (j + 1)) * ((N.choose j : ℕ) : ℤ) := by
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hrhs :
      ∑ j ∈ range (N + 1), (f j + f (j + 1)) * ((N.choose j : ℕ) : ℤ) =
        (∑ j ∈ range (N + 1), f j * ((N.choose j : ℕ) : ℤ)) +
          ∑ j ∈ range (N + 1), f (j + 1) * ((N.choose j : ℕ) : ℤ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    ring
  rw [hrhs]
  have h1 :
      ∑ j ∈ range (N + 1), f (j + 1) * (((N + 1).choose (j + 1) : ℕ) : ℤ) =
        (∑ j ∈ range (N + 1), f (j + 1) * ((N.choose j : ℕ) : ℤ)) +
          ∑ j ∈ range (N + 1), f (j + 1) * ((N.choose (j + 1) : ℕ) : ℤ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    have hc : (((N + 1).choose (j + 1) : ℕ) : ℤ) = (N.choose j : ℤ) + (N.choose (j + 1) : ℤ) := by
      exact_mod_cast (by rw [Nat.choose_succ_succ, add_comm])
    rw [hc]
    ring
  rw [h1]
  have hshift :
      ∑ j ∈ range (N + 1), f (j + 1) * ((N.choose (j + 1) : ℕ) : ℤ) + f 0 =
        ∑ j ∈ range (N + 1), f j * ((N.choose j : ℕ) : ℤ) := by
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N),
      Nat.cast_zero, mul_zero, add_zero]
    rw [sum_range_succ' (f := fun j => f j * ((N.choose j : ℕ) : ℤ))]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
  linarith

private lemma M_sum_eq (r : ℕ) (x : ℤ) :
    ∑ j ∈ range (2 * r + 1), eP (x - (j : ℤ)) * (((2 * r).choose j : ℕ) : ℤ) = eP (x - (r : ℤ)) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
      have h2r : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [h2r]
      rw [sum_choose_succ_step (2 * r + 1) (fun j => eP (x - (j : ℤ)))]
      rw [sum_choose_succ_step (2 * r) (fun j => eP (x - (j : ℤ)) + eP (x - ((j + 1 : ℕ) : ℤ)))]
      have hsimp :
          ∑ j ∈ range (2 * r + 1),
              (eP (x - (j : ℤ)) + eP (x - ((j + 1 : ℕ) : ℤ)) +
                (eP (x - ((j + 1 : ℕ) : ℤ)) + eP (x - ((j + 2 : ℕ) : ℤ)))) *
                (((2 * r).choose j : ℕ) : ℤ) =
            (∑ j ∈ range (2 * r + 1), eP (x - (j : ℤ)) * (((2 * r).choose j : ℕ) : ℤ)) +
              2 * (∑ j ∈ range (2 * r + 1), eP ((x - 1) - (j : ℤ)) * (((2 * r).choose j : ℕ) : ℤ)) +
              ∑ j ∈ range (2 * r + 1), eP ((x - 2) - (j : ℤ)) * (((2 * r).choose j : ℕ) : ℤ) := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl ?_
        intro j _
        have hj1 : x - ((j + 1 : ℕ) : ℤ) = (x - 1) - (j : ℤ) := by push_cast; ring
        have hj2 : x - ((j + 2 : ℕ) : ℤ) = (x - 2) - (j : ℤ) := by push_cast; ring
        rw [hj1, hj2]
        ring
      rw [hsimp, ih x, ih (x - 1), ih (x - 2)]
      have hy1 : x - 1 - (r : ℤ) = (x - (r : ℤ)) - 1 := by ring
      have hy2 : x - 2 - (r : ℤ) = (x - (r : ℤ)) - 2 := by ring
      have hy3 : x - ((r + 1 : ℕ) : ℤ) = (x - (r : ℤ)) - 1 := by push_cast; ring
      rw [hy1, hy2, hy3, eP_step]

private lemma I_sum_eq_one (r : ℕ) :
    ∑ j ∈ range (r + 1), eN j * (((2 * r).choose (r - j) : ℕ) : ℤ) = 1 := by
  have hrev :
      ∑ j ∈ range (r + 1), eN j * (((2 * r).choose (r - j) : ℕ) : ℤ) =
        ∑ j ∈ range (r + 1), eN (r - j) * (((2 * r).choose j : ℕ) : ℤ) := by
    rw [← sum_range_reflect (fun j => eN (r - j) * (((2 * r).choose j : ℕ) : ℤ)) (r + 1)]
    refine sum_congr rfl ?_
    intro j hj
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h1 : r + 1 - 1 - j = r - j := by omega
    have h2 : r - (r - j) = j := by omega
    rw [h1, h2]
  rw [hrev]
  have hhalf :
      2 * (∑ j ∈ range (r + 1), eN (r - j) * (((2 * r).choose j : ℕ) : ℤ)) =
        ∑ j ∈ range (2 * r + 1), eP ((r : ℤ) - (j : ℤ)) * (((2 * r).choose j : ℕ) : ℤ) := by
    have htail_eq :
        ∑ j ∈ range r, eP ((r : ℤ) - ((r + 1 + j : ℕ) : ℤ)) * (((2 * r).choose (r + 1 + j) : ℕ) : ℤ) =
          ∑ j ∈ range r, eP ((r : ℤ) - (j : ℤ)) * (((2 * r).choose j : ℕ) : ℤ) := by
      rw [← sum_range_reflect
        (fun j => eP ((r : ℤ) - ((r + 1 + j : ℕ) : ℤ)) * (((2 * r).choose (r + 1 + j) : ℕ) : ℤ)) r]
      refine sum_congr rfl ?_
      intro j hj
      have hj' : j < r := mem_range.mp hj
      have hj2r : j ≤ 2 * r := by omega
      have hidx : r + 1 + (r - 1 - j) = 2 * r - j := by omega
      rw [hidx, Nat.choose_symm hj2r]
      have harg : (r : ℤ) - ((2 * r - j : ℕ) : ℤ) = - ((r : ℤ) - (j : ℤ)) := by
        push_cast [hj2r]
        ring
      rw [harg, eP_neg]
    have hsplitM :
        ∑ j ∈ range (2 * r + 1), eP ((r : ℤ) - (j : ℤ)) * (((2 * r).choose j : ℕ) : ℤ) =
          2 * (∑ j ∈ range r, eP ((r : ℤ) - (j : ℤ)) * (((2 * r).choose j : ℕ) : ℤ)) +
            eP 0 * (((2 * r).choose r : ℕ) : ℤ) := by
      have h2r : 2 * r + 1 = (r + 1) + r := by omega
      rw [h2r, sum_range_add, sum_range_succ, sub_self, htail_eq]
      ring
    rw [hsplitM, sum_range_succ, Nat.sub_self]
    have hlhs_head :
        ∑ j ∈ range r, eN (r - j) * (((2 * r).choose j : ℕ) : ℤ) =
          ∑ j ∈ range r, eP ((r : ℤ) - (j : ℤ)) * (((2 * r).choose j : ℕ) : ℤ) := by
      refine sum_congr rfl ?_
      intro j hj
      have hj' : j < r := mem_range.mp hj
      have hne : r - j ≠ 0 := by omega
      rw [eN_eq_eP, if_neg hne, sub_zero]
      have hcast : ((r - j : ℕ) : ℤ) = (r : ℤ) - (j : ℤ) := by omega
      rw [hcast]
    rw [hlhs_head]
    have heN0 : eN 0 = 1 := rfl
    have heP0 : eP 0 = 2 := rfl
    rw [heN0, heP0]
    ring
  rw [M_sum_eq r (r : ℤ), sub_self] at hhalf
  have heP0 : eP 0 = 2 := rfl
  rw [heP0] at hhalf
  omega

private def aZ (n : ℕ) : ℤ :=
  ∑ j ∈ range (2 * n + 1), eN j * (((5 * n).choose (2 * n - j) : ℕ) : ℤ)

private lemma a_eq_aZ (n : ℕ) (hn : 1 ≤ n) :
    a n = (aZ n : ℚ) := by
  unfold a
  rw [if_neg (by omega)]
  have hT : ∀ k : ℕ, (n : ℚ) / (n + 2 * k) * ((n + 2 * k).choose k : ℚ) = T n k := fun _ => rfl
  simp_rw [hT]
  have h1 :
      ∑ k ∈ range (2 * n + 1), T n k =
        ∑ k ∈ range (2 * n + 1),
          T n k * ∑ j ∈ range (2 * n - k + 1),
            (eN j : ℚ) * (((4 * n - 2 * k).choose (2 * n - k - j) : ℕ) : ℚ) := by
    refine sum_congr rfl ?_
    intro k hk
    have hk' : k ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h4n : 4 * n - 2 * k = 2 * (2 * n - k) := by omega
    rw [h4n]
    have hI :
        ∑ j ∈ range (2 * n - k + 1),
            (eN j : ℚ) * (((2 * (2 * n - k)).choose (2 * n - k - j) : ℕ) : ℚ) = 1 := by
      exact_mod_cast I_sum_eq_one (2 * n - k)
    rw [hI, mul_one]
  rw [h1]
  have h2 :
      (∑ k ∈ range (2 * n + 1),
          T n k * ∑ j ∈ range (2 * n - k + 1),
            (eN j : ℚ) * (((4 * n - 2 * k).choose (2 * n - k - j) : ℕ) : ℚ)) =
        ∑ j ∈ range (2 * n + 1),
          (eN j : ℚ) * ∑ k ∈ range (2 * n - j + 1),
            T n k * (((4 * n - 2 * k).choose (2 * n - j - k) : ℕ) : ℚ) := by
    simp_rw [mul_sum]
    have hs1 :
        (∑ k ∈ range (2 * n + 1), ∑ j ∈ range (2 * n - k + 1),
            T n k * ((eN j : ℚ) * (((4 * n - 2 * k).choose (2 * n - k - j) : ℕ) : ℚ))) =
          ∑ x ∈ (range (2 * n + 1)).sigma (fun k => range (2 * n - k + 1)),
            T n x.1 * ((eN x.2 : ℚ) * (((4 * n - 2 * x.1).choose (2 * n - x.1 - x.2) : ℕ) : ℚ)) := by
      rw [sum_sigma' (s := range (2 * n + 1)) (t := fun k => range (2 * n - k + 1))
        (f := fun k j => T n k * ((eN j : ℚ) * (((4 * n - 2 * k).choose (2 * n - k - j) : ℕ) : ℚ)))]
    have hs2 :
        (∑ j ∈ range (2 * n + 1), ∑ k ∈ range (2 * n - j + 1),
            (eN j : ℚ) * (T n k * (((4 * n - 2 * k).choose (2 * n - j - k) : ℕ) : ℚ))) =
          ∑ y ∈ (range (2 * n + 1)).sigma (fun j => range (2 * n - j + 1)),
            (eN y.1 : ℚ) * (T n y.2 * (((4 * n - 2 * y.2).choose (2 * n - y.1 - y.2) : ℕ) : ℚ)) := by
      rw [sum_sigma' (s := range (2 * n + 1)) (t := fun j => range (2 * n - j + 1))
        (f := fun j k => (eN j : ℚ) * (T n k * (((4 * n - 2 * k).choose (2 * n - j - k) : ℕ) : ℚ)))]
    rw [hs1, hs2]
    refine sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun y => ⟨y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_sigma, mem_range, mem_range] at hx ⊢
      dsimp; exact ⟨by omega, by omega⟩
    · intro y hy
      rw [mem_sigma, mem_range, mem_range] at hy ⊢
      dsimp; exact ⟨by omega, by omega⟩
    · intro x _; rfl
    · intro y _; rfl
    · intro x _
      dsimp
      have : 2 * n - x.1 - x.2 = 2 * n - x.2 - x.1 := by omega
      rw [this]
      ring
  rw [h2]
  unfold aZ
  push_cast
  refine sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [ballot_binom_conv n (2 * n - j) hn (by omega)]

/-! ## Part 3: Polynomial g, divisibility by (1 + X + X^2), and anti-palindrome -/

private noncomputable def E_ps : PowerSeries ℤ :=
  PowerSeries.mk eN

private lemma one_add_X_add_X2_mul_E_ps :
    (1 + PowerSeries.X + PowerSeries.X ^ 2 : PowerSeries ℤ) * E_ps = 1 - PowerSeries.X ^ 2 := by
  ext k
  rcases k with _ | _ | _ | k
  · rw [coeff_zero_mul_ps]
    simp [E_ps, eN]
  · rw [add_mul, add_mul, one_mul, map_add, map_add, map_sub, PowerSeries.coeff_one]
    have hX1 : PowerSeries.X * E_ps = PowerSeries.X ^ 1 * E_ps := by simp
    have hc1 : PowerSeries.coeff (1 + 0) (PowerSeries.X ^ 1 * E_ps) = PowerSeries.coeff 0 E_ps :=
      coeff_X_pow_mul_ps 1 0 E_ps
    rw [hX1, show (1 : ℕ) = 1 + 0 from rfl, hc1, coeff_X_pow_mul_eq_zero 1 2 (by omega)]
    simp [E_ps, eN, PowerSeries.coeff_X_pow]
  · rw [add_mul, add_mul, one_mul, map_add, map_add, map_sub, PowerSeries.coeff_one]
    have hX1 : PowerSeries.X * E_ps = PowerSeries.X ^ 1 * E_ps := by simp
    have hc1 : PowerSeries.coeff (1 + 1) (PowerSeries.X ^ 1 * E_ps) = PowerSeries.coeff 1 E_ps :=
      coeff_X_pow_mul_ps 1 1 E_ps
    have hc2 : PowerSeries.coeff (2 + 0) (PowerSeries.X ^ 2 * E_ps) = PowerSeries.coeff 0 E_ps :=
      coeff_X_pow_mul_ps 2 0 E_ps
    rw [hX1, show (2 : ℕ) = 1 + 1 from rfl, hc1, show (1 + 1 : ℕ) = 2 + 0 from rfl, hc2]
    simp [E_ps, eN, PowerSeries.coeff_X_pow]
  · rw [add_mul, add_mul, one_mul, map_add, map_add, map_sub, PowerSeries.coeff_one]
    have hX1 : PowerSeries.X * E_ps = PowerSeries.X ^ 1 * E_ps := by simp
    have hc1 : PowerSeries.coeff (1 + (k + 2)) (PowerSeries.X ^ 1 * E_ps) = PowerSeries.coeff (k + 2) E_ps :=
      coeff_X_pow_mul_ps 1 (k + 2) E_ps
    have hc2 : PowerSeries.coeff (2 + (k + 1)) (PowerSeries.X ^ 2 * E_ps) = PowerSeries.coeff (k + 1) E_ps :=
      coeff_X_pow_mul_ps 2 (k + 1) E_ps
    rw [hX1, show k + 3 = 1 + (k + 2) by omega, hc1, show 1 + (k + 2) = 2 + (k + 1) by omega, hc2]
    have hc3 : PowerSeries.coeff (2 + (k + 1)) (PowerSeries.X ^ 2 : PowerSeries ℤ) = 0 := by
      rw [PowerSeries.coeff_X_pow, if_neg (by omega)]
    have hc4 : (if (2 + (k + 1) : ℕ) = 0 then (1 : ℤ) else 0) = 0 := if_neg (by omega)
    rw [hc3, hc4, sub_zero]
    simp only [E_ps, PowerSeries.coeff_mk]
    unfold eN
    omega

private lemma aZ_eq_coeff_E_ps (m : ℕ) :
    aZ m = PowerSeries.coeff (2 * m) (E_ps * (1 + PowerSeries.X : PowerSeries ℤ) ^ (5 * m)) := by
  rw [PowerSeries.coeff_mul]
  have h1 : (1 + PowerSeries.X : PowerSeries ℤ) = PowerSeries.X + 1 := add_comm _ _
  rw [h1]
  have hcoeff : ∀ b : ℕ,
      PowerSeries.coeff b ((PowerSeries.X + 1 : PowerSeries ℤ) ^ (5 * m)) =
        if b ≤ 5 * m then ((5 * m).choose b : ℤ) else 0 := by
    intro b
    rw [add_pow, map_sum]
    split_ifs with hb
    · rw [sum_eq_single b]
      · rw [one_pow, mul_one]
        have hC : (((5 * m).choose b : ℕ) : PowerSeries ℤ) =
            PowerSeries.C (((5 * m).choose b : ℕ) : ℤ) := rfl
        rw [hC, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp
      · intro k _ hkb
        rw [one_pow, mul_one]
        have hC : (((5 * m).choose k : ℕ) : PowerSeries ℤ) =
            PowerSeries.C (((5 * m).choose k : ℕ) : ℤ) := rfl
        rw [hC, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        simp [hkb.symm]
      · intro hnot
        exfalso; apply hnot; exact mem_range.mpr (by omega)
    · refine sum_eq_zero ?_
      intro k hk
      have hkb : b ≠ k := by rw [mem_range] at hk; omega
      rw [one_pow, mul_one]
      have hC : (((5 * m).choose k : ℕ) : PowerSeries ℤ) =
          PowerSeries.C (((5 * m).choose k : ℕ) : ℤ) := rfl
      rw [hC, mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [hkb]
  unfold aZ
  symm
  refine sum_nbij' (fun p => p.1) (fun j => (j, 2 * m - j)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [mem_range]
    omega
  · intro j hj
    rw [mem_range] at hj
    rw [HasAntidiagonal.mem_antidiagonal]
    omega
  · intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    ext <;> dsimp
    omega
  · intro _ _
    rfl
  · intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp only [E_ps, PowerSeries.coeff_mk]
    rw [hcoeff p.2]
    have hle : p.2 ≤ 5 * m := by omega
    rw [if_pos hle]
    have : 2 * m - p.1 = p.2 := by omega
    rw [this]

private def gCoeff (p i : ℕ) : ℤ :=
  ((p.choose i / p : ℕ) : ℤ)

private noncomputable def polyG (p : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Ico 1 p, Polynomial.C (gCoeff p i) * Polynomial.X ^ i

private lemma p_mul_polyG {p : ℕ} (hp : p.Prime) :
    (p : Polynomial ℤ) * polyG p = (1 + Polynomial.X) ^ p - (1 + Polynomial.X ^ p) := by
  have hpos : 0 < p := hp.pos
  have h1 : (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X + 1 := add_comm _ _
  rw [h1, add_pow, sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one]
  have hrange :
      ∑ i ∈ range p, Polynomial.X ^ i * ((p.choose i : ℕ) : Polynomial ℤ) =
        1 + ∑ i ∈ Ico 1 p, Polynomial.X ^ i * ((p.choose i : ℕ) : Polynomial ℤ) := by
    rw [sum_range_eq_add_Ico _ hpos]
    simp
  rw [hrange]
  have hsub :
      1 + (∑ i ∈ Ico 1 p, Polynomial.X ^ i * ((p.choose i : ℕ) : Polynomial ℤ)) +
          Polynomial.X ^ p - (1 + Polynomial.X ^ p) =
        ∑ i ∈ Ico 1 p, Polynomial.X ^ i * ((p.choose i : ℕ) : Polynomial ℤ) := by
    ring
  rw [hsub]
  dsimp [polyG]
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_Ico] at hi
  have hdvd : p ∣ p.choose i := hp.dvd_choose_self (by omega) hi.2
  have hmul : p * (p.choose i / p) = p.choose i := Nat.mul_div_cancel' hdvd
  have hmulZ : (p : Polynomial ℤ) * Polynomial.C (gCoeff p i) =
      ((p.choose i : ℕ) : Polynomial ℤ) := by
    have hpC : (p : Polynomial ℤ) = Polynomial.C (p : ℤ) := by simp
    have hchC : ((p.choose i : ℕ) : Polynomial ℤ) = Polynomial.C ((p.choose i : ℕ) : ℤ) := by simp
    rw [hpC, hchC, ← map_mul]
    congr 1
    unfold gCoeff
    exact_mod_cast hmul
  rw [← mul_assoc, hmulZ, mul_comm]

private lemma polyG_coeff_zero (p : ℕ) : (polyG p).coeff 0 = 0 := by
  dsimp [polyG]
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero ?_
  intro i hi
  rw [mem_Ico] at hi
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

private lemma polyG_natDegree_lt {p : ℕ} (_hp : 1 ≤ p) : (polyG p).natDegree < p := by
  dsimp [polyG]
  refine (Polynomial.natDegree_sum_le_of_forall_le (Ico 1 p) _ (n := p - 1) ?_).trans_lt (by omega)
  intro i hi
  rw [mem_Ico] at hi
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma polyG_coeff_symm {p : ℕ} (_hp : 1 ≤ p) (i : ℕ) (hi : i ≤ p) :
    (polyG p).coeff (p - i) = (polyG p).coeff i := by
  dsimp [polyG]
  simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hsingle : ∀ k : ℕ,
      (∑ x ∈ Ico 1 p, gCoeff p x * if k = x then 1 else 0) =
        if 1 ≤ k ∧ k < p then gCoeff p k else 0 := by
    intro k
    by_cases hk : k ∈ Ico 1 p
    · rw [sum_eq_single k]
      · simp [mem_Ico.mp hk]
      · intro x _ hxk
        simp [Ne.symm hxk]
      · intro hnot; exact absurd hk hnot
    · rw [sum_eq_zero]
      · rw [mem_Ico] at hk; simp [hk]
      · intro x hx
        have hne : k ≠ x := fun h => hk (h ▸ hx)
        simp [hne]
  rw [hsingle (p - i), hsingle i]
  by_cases hi0 : i = 0
  · subst i; simp
  · by_cases hip : i = p
    · subst i; simp
    · have h1 : 1 ≤ i ∧ i < p := by omega
      have h2 : 1 ≤ p - i ∧ p - i < p := by omega
      rw [if_pos h2, if_pos h1]
      unfold gCoeff
      rw [Nat.choose_symm hi]

private noncomputable def polyPhi : Polynomial ℤ :=
  1 + Polynomial.X + Polynomial.X ^ 2

private lemma polyPhi_natDegree : polyPhi.natDegree = 2 := by
  have h : polyPhi = Polynomial.X ^ 2 + (Polynomial.X + 1) := by dsimp [polyPhi]; ring
  rw [h]
  compute_degree!

private lemma polyPhi_monic : polyPhi.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyPhi_natDegree]
  dsimp [polyPhi]
  simp [Polynomial.coeff_one, Polynomial.coeff_X]

private lemma polyPhi_dvd_polyG {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    polyPhi ∣ polyG p := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h3not : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.dvd_prime hp).mp hd
    omega
  have hdvd_p : polyPhi ∣ (p : Polynomial ℤ) * polyG p := by
    rw [p_mul_polyG hp]
    have h1 : polyPhi ∣ (1 + Polynomial.X : Polynomial ℤ) ^ p - (-Polynomial.X ^ 2 : Polynomial ℤ) ^ p := by
      refine dvd_trans ?_ (sub_dvd_pow_sub_pow (1 + Polynomial.X : Polynomial ℤ) (-Polynomial.X ^ 2 : Polynomial ℤ) p)
      have : (1 + Polynomial.X : Polynomial ℤ) - (-Polynomial.X ^ 2 : Polynomial ℤ) = polyPhi := by
        dsimp [polyPhi]; ring
      rw [this]
    have hneg : (-Polynomial.X ^ 2 : Polynomial ℤ) ^ p = - Polynomial.X ^ (2 * p) := by
      rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow (Nat.odd_iff.mpr hodd), ← pow_mul]
      ring
    rw [hneg] at h1
    have hrew : (1 + Polynomial.X : Polynomial ℤ) ^ p - (1 + Polynomial.X ^ p : Polynomial ℤ) =
        ((1 + Polynomial.X : Polynomial ℤ) ^ p - (-Polynomial.X ^ (2 * p) : Polynomial ℤ)) -
          (1 + Polynomial.X ^ p + Polynomial.X ^ (2 * p) : Polynomial ℤ) := by
      ring
    rw [hrew]
    refine dvd_sub h1 ?_
    have hX3 : polyPhi ∣ Polynomial.X ^ 3 - 1 := by
      refine ⟨Polynomial.X - 1, ?_⟩
      dsimp [polyPhi]
      ring
    have hX3pow : ∀ q : ℕ, polyPhi ∣ Polynomial.X ^ (3 * q) - 1 := by
      intro q
      rw [pow_mul]
      simpa using dvd_trans hX3 (sub_dvd_pow_sub_pow (Polynomial.X ^ 3) 1 q)
    have hmod3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod3 with hr | hr
    · have hpq : p = 3 * (p / 3) + 1 := by omega
      have h2pq : 2 * p = 3 * (2 * (p / 3)) + 2 := by omega
      have hp_pow : (Polynomial.X : Polynomial ℤ) ^ p = Polynomial.X * Polynomial.X ^ (3 * (p / 3)) := by
        conv_lhs => rw [hpq]
        rw [pow_add]; ring
      have h2p_pow : (Polynomial.X : Polynomial ℤ) ^ (2 * p) =
          Polynomial.X ^ 2 * Polynomial.X ^ (3 * (2 * (p / 3))) := by
        conv_lhs => rw [h2pq]
        rw [pow_add]; ring
      have hsplit : 1 + Polynomial.X ^ p + Polynomial.X ^ (2 * p) =
          Polynomial.X * (Polynomial.X ^ (3 * (p / 3)) - 1) +
            Polynomial.X ^ 2 * (Polynomial.X ^ (3 * (2 * (p / 3))) - 1) + polyPhi := by
        rw [hp_pow, h2p_pow]
        dsimp [polyPhi]
        ring
      rw [hsplit]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hX3pow (p / 3)) _)
        (dvd_mul_of_dvd_right (hX3pow (2 * (p / 3))) _)) dvd_rfl
    · have hpq : p = 3 * (p / 3) + 2 := by omega
      have h2pq : 2 * p = 3 * (2 * (p / 3) + 1) + 1 := by omega
      have hp_pow : (Polynomial.X : Polynomial ℤ) ^ p = Polynomial.X ^ 2 * Polynomial.X ^ (3 * (p / 3)) := by
        conv_lhs => rw [hpq]
        rw [pow_add]; ring
      have h2p_pow : (Polynomial.X : Polynomial ℤ) ^ (2 * p) =
          Polynomial.X * Polynomial.X ^ (3 * (2 * (p / 3) + 1)) := by
        conv_lhs => rw [h2pq]
        rw [pow_add]; ring
      have hsplit : 1 + Polynomial.X ^ p + Polynomial.X ^ (2 * p) =
          Polynomial.X ^ 2 * (Polynomial.X ^ (3 * (p / 3)) - 1) +
            Polynomial.X * (Polynomial.X ^ (3 * (2 * (p / 3) + 1)) - 1) + polyPhi := by
        rw [hp_pow, h2p_pow]
        dsimp [polyPhi]
        ring
      rw [hsplit]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (hX3pow (p / 3)) _)
        (dvd_mul_of_dvd_right (hX3pow (2 * (p / 3) + 1)) _)) dvd_rfl
  set r := polyG p %ₘ polyPhi
  set q := polyG p /ₘ polyPhi
  have hdiv : r + polyPhi * q = polyG p := Polynomial.modByMonic_add_div (polyG p) polyPhi
  have hpr_dvd : polyPhi ∣ (p : Polynomial ℤ) * r := by
    have : (p : Polynomial ℤ) * r = (p : Polynomial ℤ) * polyG p - polyPhi * ((p : Polynomial ℤ) * q) := by
      rw [← hdiv]; ring
    rw [this]
    exact dvd_sub hdvd_p (dvd_mul_right _ _)
  have hpr_zero : (p : Polynomial ℤ) * r = 0 := by
    by_contra hne
    have hdeg_r : r.natDegree < polyPhi.natDegree :=
      Polynomial.natDegree_modByMonic_lt (polyG p) polyPhi_monic (by
        intro h1
        have := congrArg Polynomial.natDegree h1
        rw [polyPhi_natDegree] at this
        simp at this)
    have hdeg_pr : ((p : Polynomial ℤ) * r).natDegree ≤ r.natDegree := by
      have : (p : Polynomial ℤ) = Polynomial.C (p : ℤ) := by simp
      rw [this]
      exact Polynomial.natDegree_C_mul_le _ _
    have hdvd_deg := Polynomial.natDegree_le_of_dvd hpr_dvd hne
    omega
  have hpZ : (p : Polynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
    omega
  have hr_zero : r = 0 := (mul_eq_zero.mp hpr_zero).resolve_left hpZ
  rw [hr_zero, zero_add] at hdiv
  exact ⟨q, hdiv.symm⟩

private noncomputable def polyH (p : ℕ) : Polynomial ℤ :=
  polyG p /ₘ polyPhi

private lemma polyPhi_mul_polyH {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    polyPhi * polyH p = polyG p := by
  have hdvd := polyPhi_dvd_polyG hp hp5
  have hrem : polyG p %ₘ polyPhi = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd polyPhi_monic).mpr hdvd
  have h := Polynomial.modByMonic_add_div (polyG p) polyPhi
  rw [hrem, zero_add] at h
  exact h

private noncomputable def polyP (p m : ℕ) : Polynomial ℤ :=
  (1 - Polynomial.X ^ 2) * polyH p * polyG p ^ (m - 1)

private lemma polyP_eq_E_ps_mul_polyG {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 1 ≤ m) :
    (polyP p m : PowerSeries ℤ) = E_ps * (polyG p : PowerSeries ℤ) ^ m := by
  have hPhi_ne : (polyPhi : PowerSeries ℤ) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    simp [polyPhi] at this
  refine mul_left_cancel₀ hPhi_ne ?_
  have hPhi_ps : (polyPhi : PowerSeries ℤ) = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    dsimp [polyPhi]; simp
  have hHG : (polyPhi : PowerSeries ℤ) * (polyH p : PowerSeries ℤ) = (polyG p : PowerSeries ℤ) := by
    exact_mod_cast polyPhi_mul_polyH hp hp5
  have hm1 : m = 1 + (m - 1) := by omega
  calc
    (polyPhi : PowerSeries ℤ) * (polyP p m : PowerSeries ℤ)
        = (1 - PowerSeries.X ^ 2) * ((polyPhi : PowerSeries ℤ) * (polyH p : PowerSeries ℤ)) *
            (polyG p : PowerSeries ℤ) ^ (m - 1) := by
          dsimp [polyP]; push_cast; ring
    _ = (1 - PowerSeries.X ^ 2) * (polyG p : PowerSeries ℤ) ^ m := by
          rw [hHG]
          conv_rhs => rw [hm1, pow_add, pow_one]
          ring
    _ = (polyPhi : PowerSeries ℤ) * (E_ps * (polyG p : PowerSeries ℤ) ^ m) := by
          rw [hPhi_ps, ← mul_assoc, one_add_X_add_X2_mul_E_ps]

private lemma polyP_coeff_zero {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (polyP p m).coeff 0 = 0 := by
  have hH0 : (polyH p).coeff 0 = 0 := by
    have h0 := congrArg (fun q : Polynomial ℤ => q.coeff 0) (polyPhi_mul_polyH hp hp5)
    rw [polyG_coeff_zero] at h0
    have hc : (polyPhi * polyH p).coeff 0 = (polyH p).coeff 0 := by
      rw [Polynomial.mul_coeff_zero]
      have : polyPhi.coeff 0 = 1 := by dsimp [polyPhi]; simp
      rw [this, one_mul]
    rw [← hc, h0]
  dsimp [polyP]
  rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, hH0]
  ring

private lemma polyP_natDegree_lt {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 1 ≤ m) :
    (polyP p m).natDegree < m * p := by
  have hG_lt : (polyG p).natDegree ≤ p - 1 := by
    have := polyG_natDegree_lt (by omega : 1 ≤ p)
    omega
  have hH_le : (polyH p).natDegree ≤ p - 3 := by
    by_cases hH0 : polyH p = 0
    · simp [hH0]
    · have hPhi0 : polyPhi ≠ 0 := polyPhi_monic.ne_zero
      have hdeg := Polynomial.natDegree_mul' (by
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hPhi0)
          (Polynomial.leadingCoeff_ne_zero.mpr hH0))
      rw [polyPhi_mul_polyH hp hp5, polyPhi_natDegree] at hdeg
      omega
  have h1X2 : (1 - Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by compute_degree!
  have hP1 : ((1 - Polynomial.X ^ 2) * polyH p).natDegree ≤ p - 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    omega
  have hGm : (polyG p ^ (m - 1)).natDegree ≤ (m - 1) * (p - 1) := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    exact Nat.mul_le_mul_left (m - 1) hG_lt
  have hPm : (polyP p m).natDegree ≤ (p - 1) + (m - 1) * (p - 1) := by
    dsimp [polyP]
    exact (Polynomial.natDegree_mul_le).trans (add_le_add hP1 hGm)
  have hbound : (p - 1) + (m - 1) * (p - 1) = m * (p - 1) := by
    have : 1 + (m - 1) = m := by omega
    calc
      (p - 1) + (m - 1) * (p - 1) = (1 + (m - 1)) * (p - 1) := by ring
      _ = m * (p - 1) := by rw [this]
  have hlt : m * (p - 1) < m * p := Nat.mul_lt_mul_of_pos_left (by omega : p - 1 < p) hm
  omega

private noncomputable def reflectPoly (d : ℕ) (Q : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ range (d + 1), Polynomial.C (Q.coeff (d - i)) * Polynomial.X ^ i

private lemma reflectPoly_coeff (d : ℕ) (Q : Polynomial ℤ) (i : ℕ) (hi : i ≤ d) :
    (reflectPoly d Q).coeff i = Q.coeff (d - i) := by
  dsimp [reflectPoly]
  rw [Polynomial.finsetSum_coeff]
  rw [sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Polynomial.coeff_X_pow, Ne.symm hji]
  · intro hnot
    exfalso; exact hnot (mem_range.mpr (by omega))

private lemma reflectPoly_coeff_eq_zero_of_lt (d : ℕ) (Q : Polynomial ℤ) (i : ℕ) (hi : d < i) :
    (reflectPoly d Q).coeff i = 0 := by
  dsimp [reflectPoly]
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero ?_
  intro j hj
  rw [mem_range] at hj
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (show i ≠ j by omega), mul_zero]

private lemma reflectPoly_mul (d1 d2 : ℕ) (Q1 Q2 : Polynomial ℤ)
    (h1 : Q1.natDegree ≤ d1) (h2 : Q2.natDegree ≤ d2) :
    reflectPoly (d1 + d2) (Q1 * Q2) = reflectPoly d1 Q1 * reflectPoly d2 Q2 := by
  ext i
  by_cases hi : i ≤ d1 + d2
  · rw [reflectPoly_coeff (d1 + d2) (Q1 * Q2) i hi, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have hsplit1 :
        ∑ x ∈ antidiagonal (d1 + d2 - i), Q1.coeff x.1 * Q2.coeff x.2 =
          ∑ x ∈ (antidiagonal (d1 + d2 - i)).filter (fun x => x.1 ≤ d1 ∧ x.2 ≤ d2),
            Q1.coeff x.1 * Q2.coeff x.2 := by
      symm
      refine sum_filter_of_ne ?_
      intro x hx hne
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      refine ⟨?_, ?_⟩
      · by_contra hx1
        apply hne
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (by omega)), zero_mul]
      · by_contra hx2
        apply hne
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 (by omega)), mul_zero]
    have hsplit2 :
        ∑ y ∈ antidiagonal i, (reflectPoly d1 Q1).coeff y.1 * (reflectPoly d2 Q2).coeff y.2 =
          ∑ y ∈ (antidiagonal i).filter (fun y => y.1 ≤ d1 ∧ y.2 ≤ d2),
            Q1.coeff (d1 - y.1) * Q2.coeff (d2 - y.2) := by
      have hf :
          ∑ y ∈ antidiagonal i, (reflectPoly d1 Q1).coeff y.1 * (reflectPoly d2 Q2).coeff y.2 =
            ∑ y ∈ (antidiagonal i).filter (fun y => y.1 ≤ d1 ∧ y.2 ≤ d2),
              (reflectPoly d1 Q1).coeff y.1 * (reflectPoly d2 Q2).coeff y.2 := by
        symm
        refine sum_filter_of_ne ?_
        intro y _ hne
        refine ⟨?_, ?_⟩
        · by_contra hy1
          apply hne
          rw [reflectPoly_coeff_eq_zero_of_lt d1 Q1 y.1 (by omega), zero_mul]
        · by_contra hy2
          apply hne
          rw [reflectPoly_coeff_eq_zero_of_lt d2 Q2 y.2 (by omega), mul_zero]
      rw [hf]
      refine sum_congr rfl ?_
      intro y hy
      rw [mem_filter] at hy
      rw [reflectPoly_coeff d1 Q1 y.1 hy.2.1, reflectPoly_coeff d2 Q2 y.2 hy.2.2]
    rw [hsplit1, hsplit2]
    refine sum_nbij' (fun x => (d1 - x.1, d2 - x.2)) (fun y => (d1 - y.1, d2 - y.2)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, ⟨by omega, by omega⟩⟩
    · intro y hy
      rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hy ⊢
      exact ⟨by omega, ⟨by omega, by omega⟩⟩
    · intro x hx
      rw [mem_filter] at hx
      ext <;> simp <;> omega
    · intro y hy
      rw [mem_filter] at hy
      ext <;> simp <;> omega
    · intro x hx
      rw [mem_filter] at hx
      dsimp
      rw [show d1 - (d1 - x.1) = x.1 by omega, show d2 - (d2 - x.2) = x.2 by omega]
  · have hgt : d1 + d2 < i := by omega
    rw [reflectPoly_coeff_eq_zero_of_lt (d1 + d2) (Q1 * Q2) i hgt]
    symm
    rw [Polynomial.coeff_mul]
    refine sum_eq_zero ?_
    intro y hy
    rw [HasAntidiagonal.mem_antidiagonal] at hy
    by_cases hy1 : d1 < y.1
    · rw [reflectPoly_coeff_eq_zero_of_lt d1 Q1 y.1 hy1, zero_mul]
    · have hy2 : d2 < y.2 := by omega
      rw [reflectPoly_coeff_eq_zero_of_lt d2 Q2 y.2 hy2, mul_zero]

private lemma reflectPoly_pow (d k : ℕ) (Q : Polynomial ℤ) (hQ : Q.natDegree ≤ d) :
    reflectPoly (k * d) (Q ^ k) = reflectPoly d Q ^ k := by
  induction k with
  | zero =>
      simp only [Nat.zero_mul, pow_zero]
      ext i
      cases i with
      | zero => simp [reflectPoly, Polynomial.coeff_one]
      | succ i =>
          rw [reflectPoly_coeff_eq_zero_of_lt 0 1 (i + 1) (Nat.succ_pos i)]
          rw [Polynomial.coeff_one, if_neg (Nat.succ_ne_zero i)]
  | succ k ih =>
      have hk : (k + 1) * d = k * d + d := by ring
      rw [hk, pow_succ, pow_succ, reflectPoly_mul (k * d) d (Q ^ k) Q
        ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left k hQ)) hQ, ih]

private lemma reflectPoly_polyG {p : ℕ} (hp : 1 ≤ p) :
    reflectPoly p (polyG p) = polyG p := by
  have hdeg : (polyG p).natDegree ≤ p := (polyG_natDegree_lt hp).le
  ext i
  by_cases hi : i ≤ p
  · rw [reflectPoly_coeff p (polyG p) i hi, polyG_coeff_symm hp i hi]
  · rw [reflectPoly_coeff_eq_zero_of_lt p (polyG p) i (by omega)]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))]

private lemma reflectPoly_polyP {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 1 ≤ m) :
    reflectPoly (m * p) (polyP p m) = - polyP p m := by
  have hdegG : (polyG p).natDegree ≤ p := (polyG_natDegree_lt (by omega)).le
  have hdegP1 : (polyP p 1).natDegree ≤ p := by
    simpa using (polyP_natDegree_lt hp hp5 le_rfl).le
  have hP1 : reflectPoly p (polyP p 1) = - polyP p 1 := by
    have hPhi_ne : polyPhi ≠ 0 := polyPhi_monic.ne_zero
    refine mul_left_cancel₀ hPhi_ne ?_
    have hdegPhi : polyPhi.natDegree ≤ 2 := polyPhi_natDegree.le
    have hdeg1X2 : (1 - Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by compute_degree!
    have hreflPhi : reflectPoly 2 polyPhi = polyPhi := by
      ext i
      rcases i with _ | _ | _ | i
      · rw [reflectPoly_coeff 2 polyPhi 0 (by omega)]; dsimp [polyPhi]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
      · rw [reflectPoly_coeff 2 polyPhi 1 (by omega)]
      · rw [reflectPoly_coeff 2 polyPhi 2 (by omega)]; dsimp [polyPhi]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
      · rw [reflectPoly_coeff_eq_zero_of_lt 2 polyPhi (i + 3) (by omega)]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegPhi (by omega))]
    have hrefl1X2 : reflectPoly 2 (1 - Polynomial.X ^ 2) = -(1 - Polynomial.X ^ 2) := by
      ext i
      rcases i with _ | _ | _ | i
      · rw [reflectPoly_coeff 2 _ 0 (by omega)]; simp [Polynomial.coeff_one]
      · rw [reflectPoly_coeff 2 _ 1 (by omega)]; simp [Polynomial.coeff_one]
      · rw [reflectPoly_coeff 2 _ 2 (by omega)]; simp [Polynomial.coeff_one]
      · rw [reflectPoly_coeff_eq_zero_of_lt 2 (1 - Polynomial.X ^ 2) (i + 3) (by omega)]
        simp only [Polynomial.coeff_neg]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg1X2 (by omega)), neg_zero]
    have hrel : polyPhi * polyP p 1 = (1 - Polynomial.X ^ 2) * polyG p := by
      dsimp [polyP]
      simp only [pow_zero, mul_one]
      calc
        polyPhi * ((1 - Polynomial.X ^ 2) * polyH p) = (1 - Polynomial.X ^ 2) * (polyPhi * polyH p) := by ring
        _ = (1 - Polynomial.X ^ 2) * polyG p := by rw [polyPhi_mul_polyH hp hp5]
    calc
      polyPhi * reflectPoly p (polyP p 1)
          = reflectPoly 2 polyPhi * reflectPoly p (polyP p 1) := by rw [hreflPhi]
      _ = reflectPoly (2 + p) (polyPhi * polyP p 1) := (reflectPoly_mul 2 p polyPhi (polyP p 1) hdegPhi hdegP1).symm
      _ = reflectPoly (2 + p) ((1 - Polynomial.X ^ 2) * polyG p) := by rw [hrel]
      _ = reflectPoly 2 (1 - Polynomial.X ^ 2) * reflectPoly p (polyG p) :=
            reflectPoly_mul 2 p (1 - Polynomial.X ^ 2) (polyG p) hdeg1X2 hdegG
      _ = -(1 - Polynomial.X ^ 2) * polyG p := by rw [hrefl1X2, reflectPoly_polyG (by omega)]
      _ = -((1 - Polynomial.X ^ 2) * polyG p) := by ring
      _ = -(polyPhi * polyP p 1) := by rw [hrel]
      _ = polyPhi * (- polyP p 1) := by ring
  have hPm_eq : polyP p m = polyP p 1 * polyG p ^ (m - 1) := by
    dsimp [polyP]
    simp only [pow_zero, mul_one]
  have hm_eq : m * p = p + (m - 1) * p := by
    have : 1 + (m - 1) = m := by omega
    calc
      m * p = (1 + (m - 1)) * p := by rw [this]
      _ = p + (m - 1) * p := by ring
  rw [hm_eq, hPm_eq, reflectPoly_mul p ((m - 1) * p) (polyP p 1) (polyG p ^ (m - 1)) hdegP1
    ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (m - 1) hdegG)),
    reflectPoly_pow p (m - 1) (polyG p) hdegG, reflectPoly_polyG (by omega), hP1]
  ring

private lemma polyP_coeff_symm {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 1 ≤ m)
    (t : ℕ) (ht : t ≤ m) :
    (polyP p m).coeff (p * (m - t)) = - (polyP p m).coeff (p * t) := by
  have hle : p * t ≤ m * p := by
    calc
      p * t = t * p := mul_comm p t
      _ ≤ m * p := Nat.mul_le_mul_right p ht
  have hsub : m * p - p * t = p * (m - t) := by
    calc
      m * p - p * t = p * m - p * t := by ring
      _ = p * (m - t) := (Nat.mul_sub_left_distrib p m t).symm
  have hc := congrArg (fun q : Polynomial ℤ => q.coeff (p * t)) (reflectPoly_polyP hp hp5 hm)
  rw [reflectPoly_coeff (m * p) (polyP p m) (p * t) hle, hsub, Polynomial.coeff_neg] at hc
  exact hc

/-! ## Part 4: p-adic valuation of m! and divisibility of paired binomial differences -/

private lemma factorial_vp_bound (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∀ m : ℕ, 1 ≤ m → ∃ v u : ℕ, m.factorial = p ^ v * u ∧ ¬ p ∣ u ∧ 4 * v + 1 ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm
      have hsplit :
          m.factorial =
            (∏ k ∈ (Icc 1 m).filter (fun k => p ∣ k), k) *
              (∏ k ∈ (Icc 1 m).filter (fun k => ¬ p ∣ k), k) := by
        rw [← Finset.prod_Ico_id_eq_factorial m]
        have hIcc : Ico 1 (m + 1) = Icc 1 m := rfl
        rw [hIcc]
        exact (Finset.prod_filter_mul_prod_filter_not (Icc 1 m) (fun k => p ∣ k) id).symm
      have hdiv_prod :
          ∏ k ∈ (Icc 1 m).filter (fun k => p ∣ k), k = p ^ (m / p) * (m / p).factorial := by
        rw [← Finset.prod_Ico_id_eq_factorial (m / p)]
        have hIcc : Ico 1 (m / p + 1) = Icc 1 (m / p) := rfl
        rw [hIcc]
        have hbij :
            ∏ k ∈ (Icc 1 m).filter (fun k => p ∣ k), k =
              ∏ j ∈ Icc 1 (m / p), (p * j) := by
          refine prod_nbij' (fun k => k / p) (fun j => p * j) ?_ ?_ ?_ ?_ ?_
          · intro k hk
            rw [mem_filter, mem_Icc] at hk
            rw [mem_Icc]
            have hkpos : p ≤ k := Nat.le_of_dvd hk.1.1 hk.2
            exact ⟨Nat.div_pos hkpos hp.pos, Nat.div_le_div_right hk.1.2⟩
          · intro j hj
            rw [mem_Icc] at hj
            rw [mem_filter, mem_Icc]
            refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
            · exact hp.pos.trans_le (Nat.le_mul_of_pos_right p hj.1)
            · calc
                p * j ≤ p * (m / p) := Nat.mul_le_mul_left p hj.2
                _ ≤ m := Nat.mul_div_le m p
          · intro k hk
            rw [mem_filter] at hk
            exact Nat.mul_div_cancel' hk.2
          · intro j _
            exact Nat.mul_div_cancel_left j hp.pos
          · intro k hk
            rw [mem_filter] at hk
            exact (Nat.mul_div_cancel' hk.2).symm
        rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
        rw [Nat.add_sub_cancel (m / p) 1]
      have hcoprime : ¬ p ∣ (∏ k ∈ (Icc 1 m).filter (fun k => ¬ p ∣ k), k) := by
        rw [hp.prime.dvd_finsetProd_iff]
        rintro ⟨k, hk, hdk⟩
        rw [mem_filter] at hk
        exact hk.2 hdk
      by_cases hmp : m / p = 0
      · rw [hsplit, hdiv_prod, hmp, pow_zero, Nat.factorial_zero, mul_one, one_mul]
        exact ⟨0, _, by simp, hcoprime, by omega⟩
      · have hmp_pos : 1 ≤ m / p := Nat.pos_of_ne_zero hmp
        have hmp_lt : m / p < m := Nat.div_lt_self hm (by omega)
        obtain ⟨v', u', hfac', hu', hv'⟩ := ih (m / p) hmp_lt hmp_pos
        refine ⟨m / p + v', u' * ∏ k ∈ (Icc 1 m).filter (fun k => ¬ p ∣ k), k, ?_, ?_, ?_⟩
        · rw [hsplit, hdiv_prod, hfac', pow_add]
          ring
        · intro hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact hu' h1
          · exact hcoprime h2
        · have hle_m : p * (m / p) ≤ m := Nat.mul_div_le m p
          nlinarith

private def cbinom (A : ℕ) (b : ℤ) : ℤ :=
  if 0 ≤ b then (A.choose b.toNat : ℤ) else 0

private def descFact (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => descFact x k * (x - (k : ℤ))

private lemma descFact_succ_start (x : ℤ) (k : ℕ) :
    descFact x (k + 1) = x * descFact (x - 1) k := by
  induction k with
  | zero => simp [descFact]
  | succ k ih =>
      rw [descFact, ih, descFact]
      push_cast
      ring

private lemma descFact_eq_zero_of_lt (n k : ℕ) (hnk : n < k) :
    descFact (n : ℤ) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
      rw [descFact]
      by_cases hk : n < k
      · rw [ih hk, zero_mul]
      · have hnk' : n = k := by omega
        subst hnk'
        simp

private lemma descFact_nat_eq (n k : ℕ) (hk : k ≤ n) :
    descFact (n : ℤ) k * ((n - k).factorial : ℤ) = (n.factorial : ℤ) := by
  induction k with
  | zero => simp [descFact]
  | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      rw [descFact]
      have hfac : (n - k : ℕ) * (n - (k + 1)).factorial = (n - k).factorial := by
        have : n - (k + 1) = (n - k) - 1 := by omega
        rw [this]
        exact Nat.mul_factorial_pred (by omega)
      have hcast : ((n : ℤ) - (k : ℤ)) = ((n - k : ℕ) : ℤ) := by omega
      calc
        descFact (n : ℤ) k * ((n : ℤ) - (k : ℤ)) * ((n - (k + 1)).factorial : ℤ)
            = descFact (n : ℤ) k * (((n - k : ℕ) : ℤ) * ((n - (k + 1)).factorial : ℤ)) := by
              rw [hcast]; ring
        _ = descFact (n : ℤ) k * ((n - k).factorial : ℤ) := by exact_mod_cast (by rw [hfac])
        _ = (n.factorial : ℤ) := ih hk'

private lemma choose_mul_cbinom_mul_factorial (N0 m t : ℕ) (hm : m ≤ 5 * N0) (ht : t ≤ m) :
    ((5 * N0).choose m : ℤ) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) * (m.factorial : ℤ) =
      ((5 * N0).choose (2 * N0) : ℤ) * descFact (2 * N0 : ℤ) t * descFact (3 * N0 : ℤ) (m - t) := by
  by_cases ht2 : 2 * N0 < t
  · have hneg : ¬ 0 ≤ (2 * N0 : ℤ) - (t : ℤ) := by omega
    unfold cbinom
    rw [if_neg hneg, mul_zero, zero_mul]
    have hz : descFact (2 * N0 : ℤ) t = 0 := by
      simpa using descFact_eq_zero_of_lt (2 * N0) t ht2
    rw [hz]
    ring
  · by_cases hmt3 : 3 * N0 < m - t
    · have hgt : 5 * N0 - m < 2 * N0 - t := by omega
      have hpos : 0 ≤ (2 * N0 : ℤ) - (t : ℤ) := by omega
      have htoNat : ((2 * N0 : ℤ) - (t : ℤ)).toNat = 2 * N0 - t := by omega
      unfold cbinom
      rw [if_pos hpos, htoNat, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul]
      have hz : descFact (3 * N0 : ℤ) (m - t) = 0 := by
        simpa using descFact_eq_zero_of_lt (3 * N0) (m - t) hmt3
      rw [hz, mul_zero]
    · have h1 : t ≤ 2 * N0 := by omega
      have h2 : m - t ≤ 3 * N0 := by omega
      have hpos : 0 ≤ (2 * N0 : ℤ) - (t : ℤ) := by omega
      have htoNat : ((2 * N0 : ℤ) - (t : ℤ)).toNat = 2 * N0 - t := by omega
      unfold cbinom
      rw [if_pos hpos, htoNat]
      have hle_sub : 2 * N0 - t ≤ 5 * N0 - m := by omega
      have hA : (5 * N0).choose m * (m.factorial * (5 * N0 - m).factorial) = (5 * N0).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial hm
        rw [mul_assoc] at h
        exact h
      have hB : (5 * N0 - m).choose (2 * N0 - t) * ((2 * N0 - t).factorial * (3 * N0 - (m - t)).factorial) =
          (5 * N0 - m).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial hle_sub
        have hsub : 5 * N0 - m - (2 * N0 - t) = 3 * N0 - (m - t) := by omega
        rw [hsub, mul_assoc] at h
        exact h
      have hC : (5 * N0).choose (2 * N0) * ((2 * N0).factorial * (3 * N0).factorial) = (5 * N0).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * N0 ≤ 5 * N0)
        have hsub : 5 * N0 - 2 * N0 = 3 * N0 := by omega
        rw [hsub, mul_assoc] at h
        exact h
      have hAZ : ((5 * N0).choose m : ℤ) * (m.factorial : ℤ) * ((5 * N0 - m).factorial : ℤ) =
          ((5 * N0).factorial : ℤ) := by
        have h : ((5 * N0).choose m * m.factorial * (5 * N0 - m).factorial : ℕ) = (5 * N0).factorial := by
          rw [mul_assoc]; exact hA
        exact_mod_cast h
      have hBZ : ((5 * N0 - m).choose (2 * N0 - t) : ℤ) * ((2 * N0 - t).factorial : ℤ) *
          ((3 * N0 - (m - t)).factorial : ℤ) = ((5 * N0 - m).factorial : ℤ) := by
        have h : ((5 * N0 - m).choose (2 * N0 - t) * (2 * N0 - t).factorial *
            (3 * N0 - (m - t)).factorial : ℕ) = (5 * N0 - m).factorial := by
          rw [mul_assoc]; exact hB
        exact_mod_cast h
      have hCZ : ((5 * N0).choose (2 * N0) : ℤ) * ((2 * N0).factorial : ℤ) * ((3 * N0).factorial : ℤ) =
          ((5 * N0).factorial : ℤ) := by
        have h : ((5 * N0).choose (2 * N0) * (2 * N0).factorial * (3 * N0).factorial : ℕ) =
            (5 * N0).factorial := by
          rw [mul_assoc]; exact hC
        exact_mod_cast h
      have hD1 : descFact (2 * N0 : ℤ) t * ((2 * N0 - t).factorial : ℤ) = ((2 * N0).factorial : ℤ) := by
        simpa using descFact_nat_eq (2 * N0) t h1
      have hD2 : descFact (3 * N0 : ℤ) (m - t) * ((3 * N0 - (m - t)).factorial : ℤ) =
          ((3 * N0).factorial : ℤ) := by
        simpa using descFact_nat_eq (3 * N0) (m - t) h2
      have hpos_den : (0 : ℤ) < ((2 * N0 - t).factorial : ℤ) * ((3 * N0 - (m - t)).factorial : ℤ) *
          ((5 * N0 - m).factorial : ℤ) := by positivity
      refine Int.eq_of_mul_eq_mul_right hpos_den.ne' ?_
      calc
        ((5 * N0).choose m : ℤ) * ((5 * N0 - m).choose (2 * N0 - t) : ℤ) * (m.factorial : ℤ) *
            (((2 * N0 - t).factorial : ℤ) * ((3 * N0 - (m - t)).factorial : ℤ) * ((5 * N0 - m).factorial : ℤ))
            = (((5 * N0).choose m : ℤ) * (m.factorial : ℤ) * ((5 * N0 - m).factorial : ℤ)) *
                (((5 * N0 - m).choose (2 * N0 - t) : ℤ) * ((2 * N0 - t).factorial : ℤ) *
                  ((3 * N0 - (m - t)).factorial : ℤ)) := by ring
        _ = ((5 * N0).factorial : ℤ) * ((5 * N0 - m).factorial : ℤ) := by rw [hAZ, hBZ]
        _ = ((5 * N0).choose (2 * N0) : ℤ) * ((2 * N0).factorial : ℤ) * ((3 * N0).factorial : ℤ) *
              ((5 * N0 - m).factorial : ℤ) := by rw [← hCZ]
        _ = ((5 * N0).choose (2 * N0) : ℤ) *
              (descFact (2 * N0 : ℤ) t * ((2 * N0 - t).factorial : ℤ)) *
              (descFact (3 * N0 : ℤ) (m - t) * ((3 * N0 - (m - t)).factorial : ℤ)) *
              ((5 * N0 - m).factorial : ℤ) := by rw [hD1, hD2]
        _ = ((5 * N0).choose (2 * N0) : ℤ) * descFact (2 * N0 : ℤ) t * descFact (3 * N0 : ℤ) (m - t) *
              (((2 * N0 - t).factorial : ℤ) * ((3 * N0 - (m - t)).factorial : ℤ) * ((5 * N0 - m).factorial : ℤ)) := by
              ring

private lemma descFact_sub_mod_N0 (N0 c k : ℕ) :
    ((N0 : ℤ) ∣ descFact ((c * N0 : ℤ) - 1) k - descFact (-1) k) := by
  induction k with
  | zero => simp [descFact]
  | succ k ih =>
      rw [descFact, descFact]
      have hfac :
          descFact ((c * N0 : ℤ) - 1) k * (((c * N0 : ℤ) - 1) - (k : ℤ)) -
              descFact (-1) k * (-1 - (k : ℤ)) =
            (descFact ((c * N0 : ℤ) - 1) k - descFact (-1) k) * (-1 - (k : ℤ)) +
              descFact ((c * N0 : ℤ) - 1) k * (c * (N0 : ℤ)) := by
        ring
      rw [hfac]
      exact dvd_add (dvd_mul_of_dvd_left ih _) ⟨descFact ((c * N0 : ℤ) - 1) k * c, by ring⟩

private lemma N0_cube_dvd_descFact_diff (N0 m t : ℕ) (ht1 : 1 ≤ t) (htm : t < m) :
    (N0 : ℤ) ^ 3 ∣
      descFact (2 * N0 : ℤ) t * descFact (3 * N0 : ℤ) (m - t) -
        descFact (2 * N0 : ℤ) (m - t) * descFact (3 * N0 : ℤ) t := by
  have ht_s : t = (t - 1) + 1 := by omega
  have hmt_s : m - t = (m - t - 1) + 1 := by omega
  have hB1 : descFact (2 * N0 : ℤ) t = (2 * N0 : ℤ) * descFact ((2 * N0 : ℤ) - 1) (t - 1) := by
    conv_lhs => rw [ht_s, descFact_succ_start]
  have hB2 : descFact (2 * N0 : ℤ) (m - t) = (2 * N0 : ℤ) * descFact ((2 * N0 : ℤ) - 1) (m - t - 1) := by
    conv_lhs => rw [hmt_s, descFact_succ_start]
  have hC1 : descFact (3 * N0 : ℤ) t = (3 * N0 : ℤ) * descFact ((3 * N0 : ℤ) - 1) (t - 1) := by
    conv_lhs => rw [ht_s, descFact_succ_start]
  have hC2 : descFact (3 * N0 : ℤ) (m - t) = (3 * N0 : ℤ) * descFact ((3 * N0 : ℤ) - 1) (m - t - 1) := by
    conv_lhs => rw [hmt_s, descFact_succ_start]
  rw [hB1, hB2, hC1, hC2]
  have hfactor :
      (2 * N0 : ℤ) * descFact ((2 * N0 : ℤ) - 1) (t - 1) *
          ((3 * N0 : ℤ) * descFact ((3 * N0 : ℤ) - 1) (m - t - 1)) -
        (2 * N0 : ℤ) * descFact ((2 * N0 : ℤ) - 1) (m - t - 1) *
          ((3 * N0 : ℤ) * descFact ((3 * N0 : ℤ) - 1) (t - 1)) =
      6 * (N0 : ℤ) ^ 2 *
        ((descFact ((2 * N0 : ℤ) - 1) (t - 1) * descFact ((3 * N0 : ℤ) - 1) (m - t - 1) -
            descFact (-1) (t - 1) * descFact (-1) (m - t - 1)) -
          (descFact ((2 * N0 : ℤ) - 1) (m - t - 1) * descFact ((3 * N0 : ℤ) - 1) (t - 1) -
            descFact (-1) (m - t - 1) * descFact (-1) (t - 1))) := by
    ring
  rw [hfactor]
  have hdvd_pair : ∀ a b : ℕ,
      (N0 : ℤ) ∣
        descFact ((2 * N0 : ℤ) - 1) a * descFact ((3 * N0 : ℤ) - 1) b -
          descFact (-1) a * descFact (-1) b := by
    intro a b
    have hrew :
        descFact ((2 * N0 : ℤ) - 1) a * descFact ((3 * N0 : ℤ) - 1) b -
            descFact (-1) a * descFact (-1) b =
          (descFact ((2 * N0 : ℤ) - 1) a - descFact (-1) a) * descFact ((3 * N0 : ℤ) - 1) b +
            descFact (-1) a * (descFact ((3 * N0 : ℤ) - 1) b - descFact (-1) b) := by
      ring
    rw [hrew]
    have h2 : (N0 : ℤ) ∣ descFact ((2 * N0 : ℤ) - 1) a - descFact (-1) a := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using descFact_sub_mod_N0 N0 2 a
    have h3 : (N0 : ℤ) ∣ descFact ((3 * N0 : ℤ) - 1) b - descFact (-1) b := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using descFact_sub_mod_N0 N0 3 b
    exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right h3 _)
  have hN0_dvd :
      (N0 : ℤ) ∣
        (descFact ((2 * N0 : ℤ) - 1) (t - 1) * descFact ((3 * N0 : ℤ) - 1) (m - t - 1) -
            descFact (-1) (t - 1) * descFact (-1) (m - t - 1)) -
          (descFact ((2 * N0 : ℤ) - 1) (m - t - 1) * descFact ((3 * N0 : ℤ) - 1) (t - 1) -
            descFact (-1) (m - t - 1) * descFact (-1) (t - 1)) :=
    dvd_sub (hdvd_pair (t - 1) (m - t - 1)) (hdvd_pair (m - t - 1) (t - 1))
  obtain ⟨w, hw⟩ := hN0_dvd
  rw [hw]
  refine ⟨6 * w, by ring⟩

private lemma p_pow_dvd_term_diff {p r N0 m t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hN0 : p ^ (r - 1) ∣ N0) (hm3 : 3 ≤ m) (hm5 : m ≤ 5 * N0)
    (ht1 : 1 ≤ t) (htm : t < m) :
    (p : ℤ) ^ (3 * r) ∣
      (p : ℤ) ^ m * ((5 * N0).choose m : ℤ) *
        (cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) -
          cbinom (5 * N0 - m) ((2 * N0 : ℤ) - ((m - t : ℕ) : ℤ))) := by
  set W : ℤ :=
    ((5 * N0).choose m : ℤ) *
      (cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) -
        cbinom (5 * N0 - m) ((2 * N0 : ℤ) - ((m - t : ℕ) : ℤ)))
  have hWfac :
      W * (m.factorial : ℤ) =
        ((5 * N0).choose (2 * N0) : ℤ) *
          (descFact (2 * N0 : ℤ) t * descFact (3 * N0 : ℤ) (m - t) -
            descFact (2 * N0 : ℤ) (m - t) * descFact (3 * N0 : ℤ) t) := by
    dsimp [W]
    have h1 := choose_mul_cbinom_mul_factorial N0 m t hm5 htm.le
    have h2 := choose_mul_cbinom_mul_factorial N0 m (m - t) hm5 (Nat.sub_le m t)
    have hmmt : m - (m - t) = t := by omega
    rw [hmmt] at h2
    calc
      ((5 * N0).choose m : ℤ) *
          (cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) -
            cbinom (5 * N0 - m) ((2 * N0 : ℤ) - ((m - t : ℕ) : ℤ))) *
          (m.factorial : ℤ)
          = ((5 * N0).choose m : ℤ) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) * (m.factorial : ℤ) -
              ((5 * N0).choose m : ℤ) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - ((m - t : ℕ) : ℤ)) * (m.factorial : ℤ) := by
            ring
      _ = ((5 * N0).choose (2 * N0) : ℤ) * descFact (2 * N0 : ℤ) t * descFact (3 * N0 : ℤ) (m - t) -
            ((5 * N0).choose (2 * N0) : ℤ) * descFact (2 * N0 : ℤ) (m - t) * descFact (3 * N0 : ℤ) t := by
            rw [h1, h2]
      _ = ((5 * N0).choose (2 * N0) : ℤ) *
            (descFact (2 * N0 : ℤ) t * descFact (3 * N0 : ℤ) (m - t) -
              descFact (2 * N0 : ℤ) (m - t) * descFact (3 * N0 : ℤ) t) := by ring
  have hN0Z : (p : ℤ) ^ (r - 1) ∣ (N0 : ℤ) := by exact_mod_cast hN0
  have hp3r1 : (p : ℤ) ^ (3 * (r - 1)) ∣ (N0 : ℤ) ^ 3 := by
    have : ((p : ℤ) ^ (r - 1)) ^ 3 = (p : ℤ) ^ (3 * (r - 1)) := by rw [← pow_mul]; ring
    rw [← this]
    exact pow_dvd_pow_of_dvd hN0Z 3
  have hdvd_Wfac : (p : ℤ) ^ (3 * (r - 1)) ∣ W * (m.factorial : ℤ) := by
    rw [hWfac]
    exact dvd_mul_of_dvd_right (hp3r1.trans (N0_cube_dvd_descFact_diff N0 m t ht1 htm)) _
  obtain ⟨v, u, hfac_eq, hu_ndvd, hv_bound⟩ := factorial_vp_bound p hp hp5 m (by omega)
  have hvm : v + 3 ≤ m := by
    by_cases hm3eq : m = 3
    · subst hm3eq
      have hv0 : v = 0 := by omega
      omega
    · omega
  have hcop : IsCoprime ((p : ℤ) ^ (3 * (r - 1))) (u : ℤ) := by
    refine IsCoprime.pow_left ?_
    have : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hu_ndvd
    exact this.isCoprime
  have hdvd_pvW : (p : ℤ) ^ (3 * (r - 1)) ∣ (p : ℤ) ^ v * W := by
    have hmul : W * (m.factorial : ℤ) = ((p : ℤ) ^ v * W) * (u : ℤ) := by
      have : (m.factorial : ℤ) = (p : ℤ) ^ v * (u : ℤ) := by exact_mod_cast hfac_eq
      rw [this]
      ring
    rw [hmul] at hdvd_Wfac
    exact hcop.dvd_of_dvd_mul_right hdvd_Wfac
  have hmul_pm : (p : ℤ) ^ (3 * (r - 1) + m) ∣ (p : ℤ) ^ v * ((p : ℤ) ^ m * W) := by
    have h1 := mul_dvd_mul_left ((p : ℤ) ^ m) hdvd_pvW
    rw [← pow_add, add_comm m (3 * (r - 1))] at h1
    have h2 : (p : ℤ) ^ m * ((p : ℤ) ^ v * W) = (p : ℤ) ^ v * ((p : ℤ) ^ m * W) := by ring
    rwa [h2] at h1
  have hexp : 3 * r + v ≤ 3 * (r - 1) + m := by omega
  have hdiv2 : (p : ℤ) ^ (3 * r + v) ∣ (p : ℤ) ^ v * ((p : ℤ) ^ m * W) :=
    (pow_dvd_pow (p : ℤ) hexp).trans hmul_pm
  rw [pow_add, mul_comm ((p : ℤ) ^ (3 * r)) ((p : ℤ) ^ v)] at hdiv2
  have hpv_ne : (p : ℤ) ^ v ≠ 0 := pow_ne_zero v (by exact_mod_cast hp.ne_zero)
  have hres : (p : ℤ) ^ (3 * r) ∣ (p : ℤ) ^ m * W := (mul_dvd_mul_iff_left hpv_ne).mp hdiv2
  simpa [W, mul_assoc] using hres

/-! ## Part 5: Main supercongruence theorem -/

private lemma aZ_supercongruence {p n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hn : 1 ≤ n) (hr : 1 ≤ r) :
    (p : ℤ) ^ (3 * r) ∣ aZ (n * p ^ r) - aZ (n * p ^ (r - 1)) := by
  set N0 : ℕ := n * p ^ (r - 1)
  have hN : n * p ^ r = N0 * p := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    dsimp [N0]
    ring
  rw [hN]
  rw [aZ_eq_coeff_E_ps (N0 * p)]
  have hpow1p : (1 + PowerSeries.X : PowerSeries ℤ) ^ (5 * (N0 * p)) =
      ((p : PowerSeries ℤ) * (polyG p : PowerSeries ℤ) + (1 + PowerSeries.X ^ p : PowerSeries ℤ)) ^ (5 * N0) := by
    have hp_poly : (1 + PowerSeries.X : PowerSeries ℤ) ^ p =
        (p : PowerSeries ℤ) * (polyG p : PowerSeries ℤ) + (1 + PowerSeries.X ^ p : PowerSeries ℤ) := by
      have hZ := p_mul_polyG hp
      have h1 : (1 + Polynomial.X : Polynomial ℤ) ^ p =
          (p : Polynomial ℤ) * polyG p + (1 + Polynomial.X ^ p) := by
        rw [hZ]; ring
      have hps := congrArg (Polynomial.toPowerSeries : Polynomial ℤ → PowerSeries ℤ) h1
      have hnat : ∀ k : ℕ, ((k : Polynomial ℤ) : PowerSeries ℤ) = (k : PowerSeries ℤ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => simp [Nat.cast_succ, ih]
      have hL : (((1 + Polynomial.X : Polynomial ℤ) ^ p : Polynomial ℤ) : PowerSeries ℤ) =
          (1 + PowerSeries.X : PowerSeries ℤ) ^ p := by
        rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
      have hR : (((p : Polynomial ℤ) * polyG p + (1 + Polynomial.X ^ p) : Polynomial ℤ) : PowerSeries ℤ) =
          (p : PowerSeries ℤ) * (polyG p : PowerSeries ℤ) + (1 + PowerSeries.X ^ p : PowerSeries ℤ) := by
        rw [Polynomial.coe_add, Polynomial.coe_mul, hnat p, Polynomial.coe_add,
          Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
      rw [← hL, ← hR]
      exact hps
    have hmul : 5 * (N0 * p) = p * (5 * N0) := by ring
    rw [hmul, pow_mul, hp_poly]
  rw [hpow1p, add_pow, mul_sum, map_sum]
  have hsplit :
      (∑ m ∈ range (5 * N0 + 1),
          PowerSeries.coeff (2 * (N0 * p))
            (E_ps * (((p : PowerSeries ℤ) * (polyG p : PowerSeries ℤ)) ^ m *
              (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m) *
              ((5 * N0).choose m : PowerSeries ℤ)))) =
        PowerSeries.coeff (2 * (N0 * p))
            (E_ps * (((p : PowerSeries ℤ) * (polyG p : PowerSeries ℤ)) ^ 0 *
              (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0) *
              ((5 * N0).choose 0 : PowerSeries ℤ))) +
          ∑ m ∈ Ico 1 (5 * N0 + 1),
            PowerSeries.coeff (2 * (N0 * p))
              (E_ps * (((p : PowerSeries ℤ) * (polyG p : PowerSeries ℤ)) ^ m *
                (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m) *
                ((5 * N0).choose m : PowerSeries ℤ))) := by
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    simp
  rw [hsplit]
  have hm0 :
      PowerSeries.coeff (2 * (N0 * p))
          (E_ps * (((p : PowerSeries ℤ) * (polyG p : PowerSeries ℤ)) ^ 0 *
            (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0) *
            ((5 * N0).choose 0 : PowerSeries ℤ))) = aZ N0 := by
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one]
    have hpowXp : (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0) =
        ∑ k ∈ range (5 * N0 + 1), PowerSeries.C (((5 * N0).choose k : ℕ) : ℤ) * PowerSeries.X ^ (p * k) := by
      have h1 : (1 + PowerSeries.X ^ p : PowerSeries ℤ) = PowerSeries.X ^ p + 1 := add_comm _ _
      rw [h1, add_pow]
      refine sum_congr rfl ?_
      intro k _
      rw [one_pow, mul_one, ← pow_mul]
      have hc : (((5 * N0).choose k : ℕ) : PowerSeries ℤ) =
          PowerSeries.C (((5 * N0).choose k : ℕ) : ℤ) := rfl
      rw [hc, mul_comm]
    rw [hpowXp, mul_sum, map_sum]
    have hle : 2 * N0 + 1 ≤ 5 * N0 + 1 := by omega
    rw [← sum_subset (range_mono hle)]
    · unfold aZ
      refine sum_nbij' (fun k => 2 * N0 - k) (fun j => 2 * N0 - j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk ⊢; omega
      · intro j hj; rw [mem_range] at hj ⊢; omega
      · intro k hk; rw [mem_range] at hk; omega
      · intro j hj; rw [mem_range] at hj; omega
      · intro k hk
        rw [mem_range] at hk
        have hrew : E_ps * (PowerSeries.C (((5 * N0).choose k : ℕ) : ℤ) * PowerSeries.X ^ (p * k)) =
            PowerSeries.C (((5 * N0).choose k : ℕ) : ℤ) * (PowerSeries.X ^ (p * k) * E_ps) := by ring
        rw [hrew, PowerSeries.coeff_C_mul]
        have hXmul :
            PowerSeries.coeff (2 * (N0 * p)) (PowerSeries.X ^ (p * k) * E_ps) =
              eN ((2 * N0 - k) * p) := by
          have hexp : 2 * (N0 * p) = p * k + (2 * N0 - k) * p := by
            calc
              2 * (N0 * p) = 2 * N0 * p := by ring
              _ = (k + (2 * N0 - k)) * p := by congr 1; omega
              _ = p * k + (2 * N0 - k) * p := by ring
          rw [hexp, coeff_X_pow_mul_ps]
          simp [E_ps]
        rw [hXmul, eN_mul_prime hp hp5 (2 * N0 - k)]
        have hsub : 2 * N0 - (2 * N0 - k) = k := by omega
        rw [hsub, mul_comm]
    · intro k hk hk_not
      have hgt : 2 * N0 < k := by rw [mem_range] at hk hk_not; omega
      have hgtp : 2 * (N0 * p) < p * k := by
        have hp_pos : 0 < p := hp.pos
        nlinarith
      have hrew : E_ps * (PowerSeries.C (((5 * N0).choose k : ℕ) : ℤ) * PowerSeries.X ^ (p * k)) =
          PowerSeries.X ^ (p * k) * (PowerSeries.C (((5 * N0).choose k : ℕ) : ℤ) * E_ps) := by ring
      rw [hrew, coeff_X_pow_mul_eq_zero _ _ hgtp]
  rw [hm0, add_sub_cancel_left]
  refine Finset.dvd_sum ?_
  intro m hm
  rw [mem_Ico] at hm
  have hm1 : 1 ≤ m := hm.1
  have hm5 : m ≤ 5 * N0 := by omega
  have hterm_rewrite :
      PowerSeries.coeff (2 * (N0 * p))
          (E_ps * (((p : PowerSeries ℤ) * (polyG p : PowerSeries ℤ)) ^ m *
            (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m) *
            ((5 * N0).choose m : PowerSeries ℤ))) =
        (p : ℤ) ^ m * ((5 * N0).choose m : ℤ) *
          PowerSeries.coeff (2 * (N0 * p))
            ((polyP p m : PowerSeries ℤ) * (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m)) := by
    have hps :
        E_ps * (((p : PowerSeries ℤ) * (polyG p : PowerSeries ℤ)) ^ m *
            (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m) *
            ((5 * N0).choose m : PowerSeries ℤ)) =
          PowerSeries.C ((p : ℤ) ^ m * ((5 * N0).choose m : ℤ)) *
            ((polyP p m : PowerSeries ℤ) * (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m)) := by
      rw [polyP_eq_E_ps_mul_polyG hp hp5 hm1, mul_pow]
      have hpC : (p : PowerSeries ℤ) ^ m = PowerSeries.C ((p : ℤ) ^ m) := by simp
      have hCC : ((5 * N0).choose m : PowerSeries ℤ) =
          PowerSeries.C (((5 * N0).choose m : ℕ) : ℤ) := rfl
      rw [map_mul, ← hpC, hCC]
      ring
    rw [hps, PowerSeries.coeff_C_mul]
  rw [hterm_rewrite]
  by_cases hm2 : m ≤ 2
  · have hzero :
        PowerSeries.coeff (2 * (N0 * p))
          ((polyP p m : PowerSeries ℤ) * (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m)) = 0 := by
      have hpowXp : (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m) =
          ∑ k ∈ range (5 * N0 - m + 1),
            PowerSeries.C (((5 * N0 - m).choose k : ℕ) : ℤ) * PowerSeries.X ^ (p * k) := by
        have h1 : (1 + PowerSeries.X ^ p : PowerSeries ℤ) = PowerSeries.X ^ p + 1 := add_comm _ _
        rw [h1, add_pow]
        refine sum_congr rfl ?_
        intro k _
        rw [one_pow, mul_one, ← pow_mul]
        have hc : (((5 * N0 - m).choose k : ℕ) : PowerSeries ℤ) =
            PowerSeries.C (((5 * N0 - m).choose k : ℕ) : ℤ) := rfl
        rw [hc, mul_comm]
      rw [hpowXp, mul_sum, map_sum]
      refine sum_eq_zero ?_
      intro k _
      have hrew : (polyP p m : PowerSeries ℤ) *
            (PowerSeries.C (((5 * N0 - m).choose k : ℕ) : ℤ) * PowerSeries.X ^ (p * k)) =
          PowerSeries.C (((5 * N0 - m).choose k : ℕ) : ℤ) *
            (PowerSeries.X ^ (p * k) * (polyP p m : PowerSeries ℤ)) := by ring
      rw [hrew, PowerSeries.coeff_C_mul]
      by_cases hle : p * k ≤ 2 * (N0 * p)
      · have hk_le : k ≤ 2 * N0 := by
          have : k * p ≤ 2 * N0 * p := by linarith
          exact Nat.le_of_mul_le_mul_right this hp.pos
        have hexp : 2 * (N0 * p) = p * k + p * (2 * N0 - k) := by
          calc
            2 * (N0 * p) = p * (2 * N0) := by ring
            _ = p * (k + (2 * N0 - k)) := by congr 1; omega
            _ = p * k + p * (2 * N0 - k) := by ring
        rw [hexp, coeff_X_pow_mul_ps]
        simp only [Polynomial.coeff_coe]
        have hP_zero : ∀ t : ℕ, (polyP p m).coeff (p * t) = 0 := by
          intro t
          rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
          · cases t with
            | zero => simp [polyP_coeff_zero hp hp5]
            | succ t =>
                exact Polynomial.coeff_eq_zero_of_natDegree_lt
                  ((polyP_natDegree_lt hp hp5 le_rfl).trans_le (by nlinarith))
          · rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | ht2
            · simp [polyP_coeff_zero hp hp5]
            · have hsym := polyP_coeff_symm hp hp5 (by omega : 1 ≤ 2) 1 (by omega)
              have h21 : 2 - 1 = 1 := rfl
              rw [h21, mul_one] at hsym
              rw [mul_one]
              omega
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt
                ((polyP_natDegree_lt hp hp5 (by omega : 1 ≤ 2)).trans_le (by nlinarith))
        rw [hP_zero, mul_zero]
      · exact mul_eq_zero_of_right _ (coeff_X_pow_mul_eq_zero _ _ (by omega) _)
    rw [hzero, mul_zero]
    exact dvd_zero _
  · have hm3 : 3 ≤ m := by omega
    have hcoeff_sum :
        PowerSeries.coeff (2 * (N0 * p))
            ((polyP p m : PowerSeries ℤ) * (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m)) =
          ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) := by
      have hpowXp : (1 + PowerSeries.X ^ p : PowerSeries ℤ) ^ (5 * N0 - m) =
          ∑ k ∈ range (5 * N0 - m + 1),
            PowerSeries.C (((5 * N0 - m).choose k : ℕ) : ℤ) * PowerSeries.X ^ (p * k) := by
        have h1 : (1 + PowerSeries.X ^ p : PowerSeries ℤ) = PowerSeries.X ^ p + 1 := add_comm _ _
        rw [h1, add_pow]
        refine sum_congr rfl ?_
        intro k _
        rw [one_pow, mul_one, ← pow_mul]
        have hc : (((5 * N0 - m).choose k : ℕ) : PowerSeries ℤ) =
            PowerSeries.C (((5 * N0 - m).choose k : ℕ) : ℤ) := rfl
        rw [hc, mul_comm]
      rw [hpowXp, mul_sum, map_sum]
      have hrew : ∀ k : ℕ,
          PowerSeries.coeff (2 * (N0 * p)) ((polyP p m : PowerSeries ℤ) *
            (PowerSeries.C (((5 * N0 - m).choose k : ℕ) : ℤ) * PowerSeries.X ^ (p * k))) =
            if k ≤ 2 * N0 ∧ 2 * N0 - k < m then
              (polyP p m).coeff (p * (2 * N0 - k)) * (((5 * N0 - m).choose k : ℕ) : ℤ)
            else 0 := by
        intro k
        have h1 : (polyP p m : PowerSeries ℤ) *
              (PowerSeries.C (((5 * N0 - m).choose k : ℕ) : ℤ) * PowerSeries.X ^ (p * k)) =
            PowerSeries.C (((5 * N0 - m).choose k : ℕ) : ℤ) *
              (PowerSeries.X ^ (p * k) * (polyP p m : PowerSeries ℤ)) := by ring
        rw [h1, PowerSeries.coeff_C_mul]
        split_ifs with hk
        · have hexp : 2 * (N0 * p) = p * k + p * (2 * N0 - k) := by
            calc
              2 * (N0 * p) = p * (2 * N0) := by ring
              _ = p * (k + (2 * N0 - k)) := by congr 1; omega
              _ = p * k + p * (2 * N0 - k) := by ring
          rw [hexp, coeff_X_pow_mul_ps]
          simp [Polynomial.coeff_coe, mul_comm]
        · by_cases hk2 : k ≤ 2 * N0
          · have hge : m ≤ 2 * N0 - k := by omega
            have hexp : 2 * (N0 * p) = p * k + p * (2 * N0 - k) := by
              calc
                2 * (N0 * p) = p * (2 * N0) := by ring
                _ = p * (k + (2 * N0 - k)) := by congr 1; omega
                _ = p * k + p * (2 * N0 - k) := by ring
            rw [hexp, coeff_X_pow_mul_ps]
            simp only [Polynomial.coeff_coe]
            have hdeg : (polyP p m).natDegree < p * (2 * N0 - k) :=
              (polyP_natDegree_lt hp hp5 hm1).trans_le
                ((Nat.mul_le_mul_right p hge).trans_eq (mul_comm _ _))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
          · have hgt : 2 * (N0 * p) < p * k := by
              have : 2 * N0 < k := by omega
              nlinarith
            rw [coeff_X_pow_mul_eq_zero _ _ hgt, mul_zero]
      simp_rw [hrew]
      have hbij :
          (∑ k ∈ range (5 * N0 - m + 1),
              if k ≤ 2 * N0 ∧ 2 * N0 - k < m then
                (polyP p m).coeff (p * (2 * N0 - k)) * (((5 * N0 - m).choose k : ℕ) : ℤ)
              else 0) =
            ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) := by
        have hfilt :
            (∑ k ∈ range (5 * N0 - m + 1),
                if k ≤ 2 * N0 ∧ 2 * N0 - k < m then
                  (polyP p m).coeff (p * (2 * N0 - k)) * (((5 * N0 - m).choose k : ℕ) : ℤ)
                else 0) =
              ∑ k ∈ (range (5 * N0 - m + 1)).filter (fun k => k ≤ 2 * N0 ∧ 2 * N0 - k < m ∧ 1 ≤ 2 * N0 - k),
                (polyP p m).coeff (p * (2 * N0 - k)) * (((5 * N0 - m).choose k : ℕ) : ℤ) := by
          rw [sum_filter]
          refine sum_congr rfl ?_
          intro k _
          by_cases hA : k ≤ 2 * N0 ∧ 2 * N0 - k < m <;> by_cases hB : 1 ≤ 2 * N0 - k <;> simp [hA, hB]
          left
          rw [show 2 * N0 - k = 0 by omega, mul_zero, polyP_coeff_zero hp hp5]
        rw [hfilt]
        have hIco_filt :
            (∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ))) =
              ∑ t ∈ (Ico 1 m).filter (fun t => t ≤ 2 * N0 ∧ 2 * N0 - t ≤ 5 * N0 - m),
                (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) := by
          symm
          refine sum_filter_of_ne ?_
          intro t _ hne
          refine ⟨?_, ?_⟩
          · by_contra ht2
            apply hne
            unfold cbinom
            rw [if_neg (by omega), mul_zero]
          · by_contra hgt
            apply hne
            have hle : t ≤ 2 * N0 := by
              by_contra ht2
              apply hne
              unfold cbinom
              rw [if_neg (by omega), mul_zero]
            unfold cbinom
            rw [if_pos (by omega), show ((2 * N0 : ℤ) - (t : ℤ)).toNat = 2 * N0 - t by omega,
              Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
        rw [hIco_filt]
        refine sum_nbij' (fun k => 2 * N0 - k) (fun t => 2 * N0 - t) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          rw [mem_filter] at hk ⊢
          rw [mem_range] at hk
          rw [mem_Ico]
          exact ⟨⟨hk.2.2.2, hk.2.2.1⟩, ⟨by omega, by omega⟩⟩
        · intro t ht
          rw [mem_filter] at ht ⊢
          rw [mem_Ico] at ht
          rw [mem_range]
          exact ⟨by omega, ⟨by omega, by omega, by omega⟩⟩
        · intro k hk; rw [mem_filter] at hk; omega
        · intro t ht; rw [mem_filter] at ht; omega
        · intro k hk
          rw [mem_filter] at hk
          unfold cbinom
          have hpos : 0 ≤ (2 * N0 : ℤ) - ((2 * N0 - k : ℕ) : ℤ) := by omega
          have htoNat : ((2 * N0 : ℤ) - ((2 * N0 - k : ℕ) : ℤ)).toNat = k := by omega
          rw [if_pos hpos, htoNat]
      exact hbij
    rw [hcoeff_sum]
    have hodd_p : IsCoprime ((p : ℤ) ^ (3 * r)) (2 : ℤ) := by
      refine IsCoprime.pow_left ?_
      have hcop : Nat.Coprime p 2 := by
        rw [hp.coprime_iff_not_dvd]
        intro h2
        have := (Nat.dvd_prime Nat.prime_two).mp h2
        omega
      exact hcop.isCoprime
    refine hodd_p.dvd_of_dvd_mul_left ?_
    have hdouble :
        2 * ((p : ℤ) ^ m * ((5 * N0).choose m : ℤ) *
            ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ))) =
          ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) *
            ((p : ℤ) ^ m * ((5 * N0).choose m : ℤ) *
              (cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) -
                cbinom (5 * N0 - m) ((2 * N0 : ℤ) - ((m - t : ℕ) : ℤ)))) := by
      have hrefl :
          ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) =
            ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * (m - t)) *
              cbinom (5 * N0 - m) ((2 * N0 : ℤ) - ((m - t : ℕ) : ℤ)) := by
        refine sum_nbij' (fun t => m - t) (fun t => m - t) ?_ ?_ ?_ ?_ ?_
        · intro t ht; rw [mem_Ico] at ht ⊢; omega
        · intro t ht; rw [mem_Ico] at ht ⊢; omega
        · intro t ht; rw [mem_Ico] at ht; omega
        · intro t ht; rw [mem_Ico] at ht; omega
        · intro t ht
          rw [mem_Ico] at ht
          have ht' : m - (m - t) = t := by omega
          rw [ht']
      calc
        2 * ((p : ℤ) ^ m * ((5 * N0).choose m : ℤ) *
            ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)))
            = (p : ℤ) ^ m * ((5 * N0).choose m : ℤ) *
                ((∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) *
                    cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ))) +
                  ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * (m - t)) *
                    cbinom (5 * N0 - m) ((2 * N0 : ℤ) - ((m - t : ℕ) : ℤ))) := by
              have h2s :
                  2 * ((p : ℤ) ^ m * ((5 * N0).choose m : ℤ) *
                      ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ))) =
                    (p : ℤ) ^ m * ((5 * N0).choose m : ℤ) *
                      ((∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ))) +
                        ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) * cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ))) := by
                ring
              rw [h2s]
              conv_lhs =>
                rhs
                rhs
                rw [hrefl]
        _ = ∑ t ∈ Ico 1 m, (polyP p m).coeff (p * t) *
              ((p : ℤ) ^ m * ((5 * N0).choose m : ℤ) *
                (cbinom (5 * N0 - m) ((2 * N0 : ℤ) - (t : ℤ)) -
                  cbinom (5 * N0 - m) ((2 * N0 : ℤ) - ((m - t : ℕ) : ℤ)))) := by
              rw [← sum_add_distrib, mul_sum]
              refine sum_congr rfl ?_
              intro t ht
              rw [mem_Ico] at ht
              rw [polyP_coeff_symm hp hp5 hm1 t ht.2.le]
              ring
    rw [hdouble]
    refine Finset.dvd_sum ?_
    intro t ht
    rw [mem_Ico] at ht
    have hN0_dvd : p ^ (r - 1) ∣ N0 := dvd_mul_left (p ^ (r - 1)) n
    exact dvd_mul_of_dvd_right (p_pow_dvd_term_diff hp hp5 hr hN0_dvd hm3 hm5 ht.1 ht.2) _

end OMA.A352275Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a352275.main := by
  intro p hp hp5 n r hn hr
  have hN : 1 ≤ n * p ^ r := Nat.mul_pos hn (pow_pos hp.pos r)
  have hN0 : 1 ≤ n * p ^ (r - 1) := Nat.mul_pos hn (pow_pos hp.pos (r - 1))
  rw [OMA.A352275Proof.a_eq_aZ (n * p ^ r) hN, OMA.A352275Proof.a_eq_aZ (n * p ^ (r - 1)) hN0]
  obtain ⟨z, hz⟩ := OMA.A352275Proof.aZ_supercongruence hp hp5 hn hr
  refine ⟨z, ?_⟩
  exact_mod_cast hz
