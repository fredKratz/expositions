import OMAStatements.S_oeis_a093964
import Mathlib

namespace OMA.S_oeis_a093964

open PowerSeries BigOperators

/-- Rising factorial `(a)_n = a * (a + 1) * ... * (a + n - 1)`. -/
private def poch (a : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => poch a n * ((a + n : ℕ) : ℚ)

private lemma poch_zero_succ (n : ℕ) : poch 0 (n + 1) = 0 := by
  induction n with
  | zero => simp [poch]
  | succ n ih => rw [poch, ih, zero_mul]

private lemma poch_one (n : ℕ) : poch 1 n = ((Nat.factorial n : ℕ) : ℚ) := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
      rw [poch, ih, Nat.factorial_succ]
      push_cast; ring

/-- Key identity: `(b)_n - (b - 1)_n = n * (b)_{n-1}` for `b ≥ 1`, `n ≥ 1`. -/
private lemma poch_sub (b n : ℕ) (hb : 1 ≤ b) :
    poch b (n + 1) - poch (b - 1) (n + 1) = ((n + 1 : ℕ) : ℚ) * poch b n := by
  induction n with
  | zero =>
      simp only [poch, one_mul, Nat.add_zero]
      have : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
        have : b = (b - 1) + 1 := by omega
        have hq : (b : ℚ) = ((b - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast this
        linarith
      rw [this]; ring
  | succ n ih =>
      have hA : poch b (n + 2) = poch b (n + 1) * ((b + (n + 1) : ℕ) : ℚ) := rfl
      have hB : poch (b - 1) (n + 2) = poch (b - 1) (n + 1) * ((b - 1 + (n + 1) : ℕ) : ℚ) := rfl
      rw [hA, hB]
      have h1 : poch (b - 1) (n + 1) = poch b (n + 1) - ((n + 1 : ℕ) : ℚ) * poch b n := by linarith
      rw [h1]
      have hb1 : ((b - 1 + (n + 1) : ℕ) : ℚ) = ((b + n : ℕ) : ℚ) := by
        have : b - 1 + (n + 1) = b + n := by omega
        exact_mod_cast this
      have hC : poch b (n + 1) = poch b n * ((b + n : ℕ) : ℚ) := rfl
      rw [hb1, hC]
      push_cast; ring

/-- `poch a (n + 1) = a * poch (a + 1) n`. -/
private lemma poch_shift (a n : ℕ) :
    poch a (n + 1) = (a : ℚ) * poch (a + 1) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
      rw [poch, ih, poch]
      have h : a + (n + 1) = a + 1 + n := by omega
      rw [h]; ring

/-- Hypergeometric series `H a b = ∑_{n ≥ 0} (a)_n * (b)_n / n! * y^n`. -/
private noncomputable def H (a b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => poch a n * poch b n / ((Nat.factorial n : ℕ) : ℚ)

private lemma H_symm (a b : ℕ) : H a b = H b a := by
  apply PowerSeries.ext; intro n
  simp only [H, PowerSeries.coeff_mk]; ring

/-- Contiguous relation: `H a b - H a (b - 1) = a * X * H (a + 1) b` for `b ≥ 1`. -/
private lemma H_contiguous (a b : ℕ) (hb : 1 ≤ b) :
    H a b - H a (b - 1) = PowerSeries.C (a : ℚ) * PowerSeries.X * H (a + 1) b := by
  apply PowerSeries.ext; intro n
  rw [map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
      simp [H, poch]
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, H, H, H, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rw [← sub_div, ← mul_sub, poch_sub b n hb, poch_shift a n]
      have hfn : ((Nat.factorial (n + 1) : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * ((Nat.factorial n : ℕ) : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hfn0 : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [hfn]; field_simp [hn1, hfn0]

/-- Three-term recurrence for `F k := H k k`:
`F k = (1 - (2*k + 1)*X) * F (k + 1) - (k + 1)^2 * X^2 * F (k + 2)`. -/
private lemma H_diag_rec (k : ℕ) :
    H k k = (1 - PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) * PowerSeries.X) * H (k + 1) (k + 1) -
      PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * H (k + 2) (k + 2) := by
  have h1 := H_contiguous (k + 1) (k + 1) (by omega)
  have h2 := H_contiguous (k + 1) (k + 2) (by omega)
  have h3 := H_contiguous k (k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h1 h2 h3
  rw [H_symm (k + 1) k] at h1
  have h2' : H (k + 2) (k + 1) - H (k + 1) (k + 1) =
      PowerSeries.C ((k + 1 : ℕ) : ℚ) * PowerSeries.X * H (k + 2) (k + 2) := by
    rw [H_symm (k + 2) (k + 1)]; exact h2
  have hC : PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) =
      PowerSeries.C ((k + 1 : ℕ) : ℚ) + PowerSeries.C (k : ℚ) := by
    rw [← map_add]; congr 1; push_cast; ring
  have hC2 : PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) =
      PowerSeries.C ((k + 1 : ℕ) : ℚ) * PowerSeries.C ((k + 1 : ℕ) : ℚ) := by
    rw [sq, map_mul]
  rw [hC, hC2]
  linear_combination -h1 - h3 - PowerSeries.C ((k + 1 : ℕ) : ℚ) * PowerSeries.X * h2'

/-- Define `G k := ∑_{n ≥ 0} (∑_{j=0}^n C(n, j) * (k)_j * (k)_j / j! * ...)` —
explicitly, `G k` is the power series obtained by substituting `y = X / (1 - X)` into `H k k`
and multiplying by `(1 - X)^(-k)`!
Concretely: `[X^n] G k = ∑_{j=0}^n ((k)_j * (k)_j / j!) * C(n + k - 1, n - j)` for `k ≥ 1`, and `G 0 = 1`.
Even cleaner: define `G k` directly via `y = X / (1 - X)` using `PowerSeries.subst`! -/
private noncomputable def invOneSubX : PowerSeries ℚ :=
  PowerSeries.mk fun _ => (1 : ℚ)

private lemma oneSubX_mul_inv : (1 - PowerSeries.X : PowerSeries ℚ) * invOneSubX = 1 := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero => simp [invOneSubX]
  | succ n => simp [invOneSubX, PowerSeries.coeff_succ_X_mul]

private noncomputable def ySeries : PowerSeries ℚ :=
  PowerSeries.X * invOneSubX

private lemma ySeries_const : PowerSeries.constantCoeff ySeries = 0 := by
  simp [ySeries]

private lemma ySeries_eq : (1 - PowerSeries.X) * ySeries = PowerSeries.X := by
  calc (1 - PowerSeries.X) * (PowerSeries.X * invOneSubX)
    _ = PowerSeries.X * ((1 - PowerSeries.X) * invOneSubX) := by ring
    _ = PowerSeries.X := by rw [oneSubX_mul_inv, mul_one]

private lemma ySeries_hasSubst : PowerSeries.HasSubst ySeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero ySeries_const

private noncomputable def substY : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
  PowerSeries.substAlgHom ySeries_hasSubst

private lemma substY_X : substY PowerSeries.X = ySeries := by
  rw [substY, PowerSeries.coe_substAlgHom, PowerSeries.subst_X ySeries_hasSubst]

private lemma substY_C (r : ℚ) : substY (PowerSeries.C r) = PowerSeries.C r :=
  substY.commutes r

/-- `G k = invOneSubX ^ k * substY (H k k)`. -/
private noncomputable def G (k : ℕ) : PowerSeries ℚ :=
  invOneSubX ^ k * substY (H k k)

private lemma G_coeff0 (k : ℕ) : PowerSeries.coeff 0 (G k) = 1 := by
  rw [G, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow]
  have h1 : PowerSeries.constantCoeff invOneSubX = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [invOneSubX]
  have h2 : PowerSeries.constantCoeff (substY (H k k)) = 1 := by
    have hH : H k k = 1 + PowerSeries.X * PowerSeries.mk (fun n => poch k (n + 1) * poch k (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℚ)) := by
      apply PowerSeries.ext; intro n
      cases n with
      | zero => simp [H, poch]
      | succ n => simp [H, PowerSeries.coeff_succ_X_mul]
    rw [hH, map_add, map_one, map_mul, substY_X, map_add, map_one, map_mul, ySeries_const, zero_mul, add_zero]
  rw [h1, h2, one_pow, one_mul]

private lemma G_zero : G 0 = 1 := by
  have hH0 : H 0 0 = 1 := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero => simp [H, poch]
    | succ n => simp [H, poch_zero_succ]
  rw [G, pow_zero, one_mul, hH0, map_one]

/-- Three-term recurrence for `G`:
`G k = (1 - 2*(k + 1)*X) * G (k + 1) - (k + 1)^2 * X^2 * G (k + 2)`. -/
private lemma G_rec (k : ℕ) :
    G k = (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) * G (k + 1) -
      PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * G (k + 2) := by
  have h := congrArg (fun P => invOneSubX ^ k * substY P) (H_diag_rec k)
  simp only [map_sub, map_mul, map_one, map_pow, substY_X, substY_C] at h
  -- Rewrite in terms of `G k`, `G (k + 1)`, `G (k + 2)` using `ySeries = X * invOneSubX`!
  have hy1 : (1 - PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) * ySeries) * (1 - PowerSeries.X) =
      1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X := by
    have hC : PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) =
        PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) + 1 := by
      rw [← map_one PowerSeries.C, ← map_add]; congr 1; push_cast; ring
    rw [hC, sub_mul, one_mul, mul_assoc, mul_comm ySeries, ySeries_eq]
    ring
  have h1 : invOneSubX ^ k * ((1 - PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) * ySeries) * substY (H (k + 1) (k + 1))) =
      (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) * G (k + 1) := by
    rw [G, pow_succ]
    calc invOneSubX ^ k * ((1 - PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) * ySeries) * substY (H (k + 1) (k + 1)))
      _ = ((1 - PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) * ySeries) * ((1 - PowerSeries.X) * invOneSubX)) *
            (invOneSubX ^ k * substY (H (k + 1) (k + 1))) := by rw [oneSubX_mul_inv, mul_one]; ring
      _ = ((1 - PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) * ySeries) * (1 - PowerSeries.X)) *
            (invOneSubX ^ k * invOneSubX * substY (H (k + 1) (k + 1))) := by ring
      _ = (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) *
            (invOneSubX ^ k * invOneSubX * substY (H (k + 1) (k + 1))) := by rw [hy1]
  have h2 : invOneSubX ^ k * (PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * ySeries ^ 2 * substY (H (k + 2) (k + 2))) =
      PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * G (k + 2) := by
    rw [G, ySeries, mul_pow, pow_succ, pow_succ]; ring
  rw [mul_sub, h1, ← map_pow, h2] at h
  exact h

/-- Coefficient of `X^m` in `invOneSubX ^ (r + 1)` equals `C(m + r, r)`. -/
private lemma coeff_invOneSubX_pow (r m : ℕ) :
    PowerSeries.coeff m (invOneSubX ^ (r + 1)) = ((Nat.choose (m + r) r : ℕ) : ℚ) := by
  induction r generalizing m with
  | zero =>
      simp [invOneSubX]
  | succ r ihr =>
      -- Use `(1 - X) * invOneSubX ^ (r + 2) = invOneSubX ^ (r + 1)`!
      induction m with
      | zero =>
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
          have h0 : PowerSeries.constantCoeff invOneSubX = 1 := by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [invOneSubX]
          rw [h0, one_pow]; simp
      | succ m ihm =>
          have hrel : (1 - PowerSeries.X) * invOneSubX ^ (r + 2) = invOneSubX ^ (r + 1) := by
            calc (1 - PowerSeries.X) * invOneSubX ^ (r + 2)
              _ = ((1 - PowerSeries.X) * invOneSubX) * invOneSubX ^ (r + 1) := by rw [pow_succ]; ring
              _ = invOneSubX ^ (r + 1) := by rw [oneSubX_mul_inv, one_mul]
          have hc := congrArg (PowerSeries.coeff (m + 1)) hrel
          rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, ihr (m + 1), ihm] at hc
          have hch : Nat.choose (m + 1 + (r + 1)) (r + 1) =
              Nat.choose (m + 1 + r) r + Nat.choose (m + (r + 1)) (r + 1) := by
            rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by omega,
                show m + (r + 1) = m + 1 + r by omega, Nat.choose_succ_succ]
          have hchq : ((Nat.choose (m + 1 + (r + 1)) (r + 1) : ℕ) : ℚ) =
              ((Nat.choose (m + 1 + r) r : ℕ) : ℚ) + ((Nat.choose (m + (r + 1)) (r + 1) : ℕ) : ℚ) := by
            exact_mod_cast hch
          linarith

/-- Explicit coefficients of `G 1`: `[X^n] G 1 = ∑_{j=0}^n j! * C(n, j)`! -/
private lemma G_one_coeff (n : ℕ) :
    PowerSeries.coeff n (G 1) = ∑ j ∈ Finset.range (n + 1), ((Nat.factorial j : ℕ) : ℚ) * ((Nat.choose n j : ℕ) : ℚ) := by
  rw [G, pow_one]
  -- Split `H 1 1 = (∑ j ∈ range (n + 1), C (j!) * X^j) + X^(n + 1) * R`!
  let R : PowerSeries ℚ := PowerSeries.mk fun m => ((Nat.factorial (m + n + 1) : ℕ) : ℚ)
  have hH1 : H 1 1 = (∑ j ∈ Finset.range (n + 1), PowerSeries.C ((Nat.factorial j : ℕ) : ℚ) * PowerSeries.X ^ j) +
      PowerSeries.X ^ (n + 1) * R := by
    apply PowerSeries.ext; intro m
    rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [H, PowerSeries.coeff_mk, poch_one]
    have hfn : ((Nat.factorial m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [mul_div_cancel_right₀ _ hfn]
    by_cases hm : m ≤ n
    · rw [if_neg (by omega), add_zero, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
    · rw [if_pos (by omega), Finset.sum_ite_eq, if_neg (by simp; omega), zero_add]
      simp only [R, PowerSeries.coeff_mk, show m - (n + 1) + n + 1 = m by omega]
  have hH1' : substY (H 1 1) =
      substY (∑ j ∈ Finset.range (n + 1), PowerSeries.C ((Nat.factorial j : ℕ) : ℚ) * PowerSeries.X ^ j) +
      ySeries ^ (n + 1) * substY R := by
    rw [hH1, map_add, map_mul, map_pow, substY_X]
  rw [hH1', mul_add, map_add]
  have htail : PowerSeries.coeff n (invOneSubX * (ySeries ^ (n + 1) * substY R)) = 0 := by
    have hrew : invOneSubX * (ySeries ^ (n + 1) * substY R) =
        PowerSeries.X ^ (n + 1) * (invOneSubX ^ (n + 2) * substY R) := by
      rw [ySeries, mul_pow, pow_succ]; ring
    rw [hrew, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [htail, add_zero]
  have hsum_subst : substY (∑ j ∈ Finset.range (n + 1), PowerSeries.C ((Nat.factorial j : ℕ) : ℚ) * PowerSeries.X ^ j) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.C ((Nat.factorial j : ℕ) : ℚ) * ySeries ^ j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, substY_C, map_pow, substY_X]
  rw [hsum_subst, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hrew : invOneSubX * (PowerSeries.C ((Nat.factorial j : ℕ) : ℚ) * ySeries ^ j) =
      PowerSeries.C ((Nat.factorial j : ℕ) : ℚ) * (PowerSeries.X ^ j * invOneSubX ^ (j + 1)) := by
    rw [ySeries, mul_pow, pow_succ]; ring
  rw [hrew, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos hjn,
      coeff_invOneSubX_pow j (n - j), show n - j + j = n by omega]

/-- Explicit relation `(1 - 2*X) * G 1 = 1 + X * A(x)` where `A(x) = ∑ a093964(n) X^n`! -/
private lemma one_sub_twoX_mul_G_one :
    (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X) * G 1 =
      1 + PowerSeries.X * PowerSeries.mk (fun n => (a093964 n : ℚ)) := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero =>
      rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_one, if_pos rfl, mul_assoc,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, G_coeff0,
          PowerSeries.coeff_zero_X_mul, add_zero]
  | succ n =>
      rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n),
          zero_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, G_one_coeff (n + 1), G_one_coeff n]
      -- Show `∑_{j=0}^{n+1} j! * C(n+1, j) - 2 * ∑_{j=0}^n j! * C(n, j) = ∑_{k=1}^n k * k! * C(n, k)`!
      rw [Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rw [Finset.sum_range_succ' (fun j => ((Nat.factorial j : ℕ) : ℚ) * ((Nat.choose n j : ℕ) : ℚ))]
      simp only [Nat.factorial_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hIcc : (a093964 n : ℚ) = ∑ k ∈ Finset.range n,
          ((k + 1 : ℕ) : ℚ) * ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.choose n (k + 1) : ℕ) : ℚ) := by
        rw [a093964, Nat.cast_sum]
        refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
        · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro k hk; simp only [Finset.mem_Icc] at hk
          rw [show k - 1 + 1 = k by omega]; push_cast; rfl
      rw [hIcc]
      -- Use Pascal's rule `C(n+1, k+1) = C(n, k) + C(n, k+1)` and `(k+1)! = (k+1)*k!`!
      have hsplit : ∑ k ∈ Finset.range (n + 1),
            ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.choose (n + 1) (k + 1) : ℕ) : ℚ) =
          (∑ k ∈ Finset.range (n + 1), ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.choose n k : ℕ) : ℚ)) +
          (∑ k ∈ Finset.range (n + 1), ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.choose n (k + 1) : ℕ) : ℚ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [hsplit]
      -- Peel `k = 0` from the first sum and `k = n` (`C(n, n+1) = 0`) from the second!
      rw [Finset.sum_range_succ' (fun k => ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.choose n k : ℕ) : ℚ)),
          Finset.sum_range_succ (fun k => ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.choose n (k + 1) : ℕ) : ℚ))]
      simp only [Nat.choose_zero_right, Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one,
        Nat.choose_succ_self, Nat.cast_zero, mul_zero, add_zero]
      -- Combine the three sums over `Finset.range n`!
      have hcomb : (∑ k ∈ Finset.range n, ((Nat.factorial (k + 1 + 1) : ℕ) : ℚ) * ((Nat.choose n (k + 1) : ℕ) : ℚ)) +
          (∑ k ∈ Finset.range n, ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.choose n (k + 1) : ℕ) : ℚ)) -
          2 * (∑ k ∈ Finset.range n, ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.choose n (k + 1) : ℕ) : ℚ)) =
          ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℚ) * ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.choose n (k + 1) : ℕ) : ℚ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ (k + 1)]; push_cast; ring
      linarith

/-- Uniqueness: any two families `T₁, T₂` satisfying the continued-fraction recurrence and `T(k)(0) = 1`
are equal (`∀ k, T₁ k = T₂ k`). -/
private lemma T_unique (T₁ T₂ : ℕ → PowerSeries ℚ)
    (h0₁ : ∀ k, PowerSeries.coeff 0 (T₁ k) = 1)
    (h0₂ : ∀ k, PowerSeries.coeff 0 (T₂ k) = 1)
    (hrec₁ : ∀ k,
      (PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * T₁ (k + 1) -
        (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) *
        (1 - PowerSeries.C (2 * ((k + 2 : ℕ) : ℚ)) * PowerSeries.X)) * (T₁ k - 1) =
      -(PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * T₁ (k + 1)))
    (hrec₂ : ∀ k,
      (PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * T₂ (k + 1) -
        (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) *
        (1 - PowerSeries.C (2 * ((k + 2 : ℕ) : ℚ)) * PowerSeries.X)) * (T₂ k - 1) =
      -(PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * T₂ (k + 1))) :
    ∀ n k, PowerSeries.coeff n (T₁ k) = PowerSeries.coeff n (T₂ k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h N ih =>
    intro k
    by_cases hN0 : N = 0
    · subst hN0; rw [h0₁ k, h0₂ k]
    -- Compare `[X^N]` of `hrec₁ k` and `hrec₂ k`!
    -- Notice `P_k := (1 - 2(k+1)X)(1 - 2(k+2)X)` has constant term `1`, so `-P_k * (T k - 1)` has
    -- `[X^N]` equal to `-coeff N (T k)` plus terms using ONLY `coeff j (T k)` for `j < N`,
    -- and `X^2 * T (k + 1)` only uses `coeff j (T (k + 1))` for `j ≤ N - 2 < N`!
    have h1 := congrArg (PowerSeries.coeff N) (hrec₁ k)
    have h2 := congrArg (PowerSeries.coeff N) (hrec₂ k)
    -- Let `D₁ = X^2 * c * T₁(k+1) - P`, `D₂ = X^2 * c * T₂(k+1) - P`.
    -- `D₁` and `D₂` agree on all coefficients `j ≤ N` (since `X^2 * T(k+1)` uses `j - 2 < N`!)
    set c : PowerSeries ℚ := PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2)
    set P : PowerSeries ℚ :=
      (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) *
      (1 - PowerSeries.C (2 * ((k + 2 : ℕ) : ℚ)) * PowerSeries.X)
    have hP0 : PowerSeries.coeff 0 P = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; simp [P]
    have hX2_eq : ∀ j ≤ N, PowerSeries.coeff j (c * PowerSeries.X ^ 2 * T₁ (k + 1)) =
        PowerSeries.coeff j (c * PowerSeries.X ^ 2 * T₂ (k + 1)) := by
      intro j hj
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
          mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs with h2j
      · rw [ih (j - 2) (by omega) (k + 1)]
      · rfl
    have hD_eq : ∀ j ≤ N, PowerSeries.coeff j (c * PowerSeries.X ^ 2 * T₁ (k + 1) - P) =
        PowerSeries.coeff j (c * PowerSeries.X ^ 2 * T₂ (k + 1) - P) := by
      intro j hj; rw [map_sub, map_sub, hX2_eq j hj]
    have hD0 : PowerSeries.coeff 0 (c * PowerSeries.X ^ 2 * T₁ (k + 1) - P) = -1 := by
      rw [map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega),
          mul_zero, hP0]; ring
    have hRHS : PowerSeries.coeff N (-(c * PowerSeries.X ^ 2 * T₁ (k + 1))) =
        PowerSeries.coeff N (-(c * PowerSeries.X ^ 2 * T₂ (k + 1))) := by
      rw [map_neg, map_neg, hX2_eq N (le_refl N)]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (c * PowerSeries.X ^ 2 * T₁ (k + 1) - P) * PowerSeries.coeff b (T₁ k - 1)),
        Finset.sum_range_succ'] at h1
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (c * PowerSeries.X ^ 2 * T₂ (k + 1) - P) * PowerSeries.coeff b (T₂ k - 1)),
        Finset.sum_range_succ'] at h2
    have hsum : ∑ j ∈ Finset.range N,
          PowerSeries.coeff (j + 1) (c * PowerSeries.X ^ 2 * T₁ (k + 1) - P) * PowerSeries.coeff (N - (j + 1)) (T₁ k - 1) =
        ∑ j ∈ Finset.range N,
          PowerSeries.coeff (j + 1) (c * PowerSeries.X ^ 2 * T₂ (k + 1) - P) * PowerSeries.coeff (N - (j + 1)) (T₂ k - 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      rw [hD_eq (j + 1) (by omega)]
      congr 1
      rw [map_sub, map_sub, ih (N - (j + 1)) (by omega) k]
    rw [hsum, Nat.sub_zero, hD0] at h1
    rw [Nat.sub_zero, ← hD_eq 0 (Nat.zero_le N), hD0] at h2
    rw [map_sub, PowerSeries.coeff_one, if_neg hN0, sub_zero] at h1 h2
    linarith

theorem main_proof :
    ∀ T : ℕ → PowerSeries ℚ,
      (∀ k, PowerSeries.coeff 0 (T k) = 1) →
      (∀ k,
        (PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * T (k + 1) -
          (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) *
          (1 - PowerSeries.C (2 * ((k + 2 : ℕ) : ℚ)) * PowerSeries.X)) * (T k - 1) =
        -(PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * T (k + 1))) →
      T 0 = 1 + PowerSeries.X * PowerSeries.mk (fun n => (a093964 n : ℚ)) := by
  intro T hT0 hTrec
  -- Construct `T* k := (1 - 2*(k+1)*X) * G (k + 1) * invG k` where `G k * invG k = 1`!
  have hGunit : ∀ k, IsUnit (G k) := fun k => by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff, G_coeff0]
    exact isUnit_one
  choose uG huG using hGunit
  let invG : ℕ → PowerSeries ℚ := fun k => ((uG k)⁻¹ : (PowerSeries ℚ)ˣ)
  have hGGinv : ∀ k, G k * invG k = 1 := fun k => by
    change G k * ((uG k)⁻¹ : (PowerSeries ℚ)ˣ) = 1
    rw [← huG k]; exact Units.mul_inv (uG k)
  let Tstar : ℕ → PowerSeries ℚ := fun k =>
    (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) * G (k + 1) * invG k
  have hTstar0 : ∀ k, PowerSeries.coeff 0 (Tstar k) = 1 := fun k => by
    have hinv0 : PowerSeries.coeff 0 (invG k) = 1 := by
      have h0 := congrArg (PowerSeries.coeff 0) (hGGinv k)
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          G_coeff0, one_mul, PowerSeries.coeff_one, if_pos rfl] at h0
      exact h0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [Tstar, map_mul, map_sub, map_one, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, G_coeff0, hinv0]
  have hTstar_rec : ∀ k,
      (PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * Tstar (k + 1) -
        (1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X) *
        (1 - PowerSeries.C (2 * ((k + 2 : ℕ) : ℚ)) * PowerSeries.X)) * (Tstar k - 1) =
      -(PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2 * Tstar (k + 1)) := by
    intro k
    -- From `G_rec k`: `(1 - 2*(k+1)*X) * G (k + 1) - G k = (k+1)^2 * X^2 * G (k + 2)`!
    -- Multiply by `invG k`: `Tstar k - 1 = (k+1)^2 * X^2 * G (k + 2) * invG k`!
    set P1 : PowerSeries ℚ := 1 - PowerSeries.C (2 * ((k + 1 : ℕ) : ℚ)) * PowerSeries.X
    set P2 : PowerSeries ℚ := 1 - PowerSeries.C (2 * ((k + 2 : ℕ) : ℚ)) * PowerSeries.X
    set c : PowerSeries ℚ := PowerSeries.C (((k + 1 : ℕ) : ℚ) ^ 2) * PowerSeries.X ^ 2
    have hrel : P1 * G (k + 1) - G k = c * G (k + 2) := by
      have := G_rec k; linear_combination -this
    have hTsub : Tstar k - 1 = c * G (k + 2) * invG k := by
      have h := congrArg (· * invG k) hrel
      rw [sub_mul, hGGinv k] at h
      exact h
    have hTk1 : Tstar (k + 1) = P2 * G (k + 2) * invG (k + 1) := rfl
    have hprod : Tstar (k + 1) * Tstar k = P1 * P2 * G (k + 2) * invG k := by
      rw [hTk1]
      change P2 * G (k + 2) * invG (k + 1) * (P1 * G (k + 1) * invG k) = P1 * P2 * G (k + 2) * invG k
      calc P2 * G (k + 2) * invG (k + 1) * (P1 * G (k + 1) * invG k)
        _ = P1 * P2 * G (k + 2) * (G (k + 1) * invG (k + 1)) * invG k := by ring
        _ = P1 * P2 * G (k + 2) * invG k := by rw [hGGinv (k + 1), mul_one]
    -- Now check: `(c * Tstar (k + 1) - P1 * P2) * (Tstar k - 1) = - c * Tstar (k + 1)`
    -- Expand LHS: `c * Tstar (k+1) * Tstar k - c * Tstar (k+1) - P1 * P2 * (Tstar k - 1)`
    -- Substitute `Tstar (k+1) * Tstar k = P1 * P2 * G (k+2) * invG k` and `Tstar k - 1 = c * G (k+2) * invG k`!
    -- The first and third terms CANCEL IDENTICALLY!
    calc (c * Tstar (k + 1) - P1 * P2) * (Tstar k - 1)
      _ = c * (Tstar (k + 1) * Tstar k) - P1 * P2 * (Tstar k - 1) - c * Tstar (k + 1) := by ring
      _ = c * (P1 * P2 * G (k + 2) * invG k) - P1 * P2 * (c * G (k + 2) * invG k) - c * Tstar (k + 1) := by
          rw [hprod, hTsub]
      _ = -(c * Tstar (k + 1)) := by ring
  have hTeq : T 0 = Tstar 0 := PowerSeries.ext fun n => T_unique T Tstar hT0 hTstar0 hTrec hTstar_rec n 0
  rw [hTeq]
  have hinv0 : invG 0 = 1 := by
    have := hGGinv 0; rw [G_zero, one_mul] at this; exact this
  have hTstar0_eq : Tstar 0 = (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X) * G 1 := by
    simp [Tstar, hinv0]
  rw [hTstar0_eq, one_sub_twoX_mul_G_one]

end OMA.S_oeis_a093964

theorem OMA.solution : type_of% @OMA.S_oeis_a093964.main :=
  OMA.S_oeis_a093964.main_proof
