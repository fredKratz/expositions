import OMAStatements.S_arxiv_2607_15741
import Mathlib

/-!
# Three shifted powers over the integers

A direct proof draft for Section 5.3, Problem 1 of Campagna, Dill and Wilms.
The integral Taylor construction is from Robert Wilms's unpublished manuscript.
For fixed interpolation size m, the two image counts below give a leading
coefficient of 12 log(2)/m for the logarithmic order of the quotient.
-/

/-!
Taylor-image reduction for Problem 1. The finiteness lemmas beginning at
`no_common_root` and ending at `finite_ringAt` are reproduced from pmaster's
Left to Solve PR 153541, licensed under Apache-2.0. The namespace and the
surrounding reduction differ from the original contribution.
-/

namespace ThreeShiftedPowers.Reduction

open OMA.S_arxiv_2607_15741 Polynomial

/-- The first d Taylor coefficients at the class of X have bounded index. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ, 0 < n →
    (d : ℝ) * Real.log (Nat.card (RingAt n) : ℝ) ≤
      Real.log (Nat.card (Set.range (fun p : ℤ[X] => fun i : Fin d =>
        (Polynomial.taylor (Ideal.Quotient.mk (powerRelations n) X)
          (p.map (Int.castRingHom (RingAt n)))).coeff i.val)) : ℝ) +
        E * (n : ℝ) * Real.log (2 * (n : ℝ))

/-- A fixed interpolation grid bounds the order of the Taylor image. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    Real.log (Nat.card (Set.range (fun p : ℤ[X] => fun i : Fin (m ^ 3) =>
        (Polynomial.taylor (Ideal.Quotient.mk (powerRelations n) X)
          (p.map (Int.castRingHom (RingAt n)))).coeff i.val)) : ℝ) ≤
      (12 * Real.log 2) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 +
        C * (n : ℝ) * Real.log (2 * (n : ℝ))

/-! ### No common complex root -/

/-- No complex number `z` has `z`, `z + 1` and `z - 1` all `N`-th roots of unity. -/
theorem no_common_root {N : ℕ} (hN : 0 < N) (z : ℂ) (h1 : z ^ N = 1) (h2 : (z + 1) ^ N = 1)
    (h3 : (z - 1) ^ N = 1) : False := by
  have hN' : N ≠ 0 := hN.ne'
  have n1 := Complex.norm_eq_one_of_pow_eq_one h1 hN'
  have n2 := Complex.norm_eq_one_of_pow_eq_one h2 hN'
  have n3 := Complex.norm_eq_one_of_pow_eq_one h3 hN'
  have s1 : Complex.normSq z = 1 := by rw [← Complex.sq_norm, n1]; norm_num
  have s2 : Complex.normSq (z + 1) = 1 := by rw [← Complex.sq_norm, n2]; norm_num
  have s3 : Complex.normSq (z - 1) = 1 := by rw [← Complex.sq_norm, n3]; norm_num
  rw [Complex.normSq_apply] at s1 s2 s3
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at s2 s3
  have h : (2 : ℝ) = 0 := by linear_combination s2 + s3 - 2 * s1
  norm_num at h

/-- A set of rational polynomials that contains a nonzero polynomial and has no common complex
root spans the unit ideal. -/
theorem span_eq_top_of_no_common_root (s : Set ℚ[X]) (f₀ : ℚ[X]) (hf₀ : f₀ ∈ s) (hne : f₀ ≠ 0)
    (h : ∀ z : ℂ, (∀ f ∈ s, aeval z f = 0) → False) : Ideal.span s = ⊤ := by
  by_contra htop
  obtain ⟨g, hg⟩ : ∃ g : ℚ[X], Ideal.span s = Ideal.span {g} :=
    (IsPrincipalIdealRing.principal (Ideal.span s)).principal
  have hdvd : ∀ f ∈ s, g ∣ f := fun f hf => by
    have hmem : f ∈ Ideal.span ({g} : Set ℚ[X]) := by
      rw [← hg]
      exact Ideal.subset_span hf
    exact Ideal.mem_span_singleton.mp hmem
  have hunit : ¬ IsUnit g := fun hu => htop (hg.trans (Ideal.span_singleton_eq_top.mpr hu))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hne (zero_dvd_iff.mp (hdvd f₀ hf₀))
  have hdeg : (g.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
    rw [degree_map]
    exact fun h0 => hunit (isUnit_iff_degree_eq_zero.mpr h0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hz' : aeval z g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hz
  refine h z fun f hf => ?_
  obtain ⟨q, rfl⟩ := hdvd f hf
  rw [map_mul, hz', zero_mul]

/-- The three power relations span the unit ideal of `ℚ[X]`. -/
theorem span_rat_eq_top {N : ℕ} (hN : 0 < N) :
    Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set ℚ[X]) = ⊤ := by
  have hne : (X ^ N - 1 : ℚ[X]) ≠ 0 := by
    have h := X_pow_sub_C_ne_zero hN (1 : ℚ)
    rwa [map_one] at h
  refine span_eq_top_of_no_common_root _ (X ^ N - 1) (Set.mem_insert _ _) hne fun z hz => ?_
  have e1 := hz (X ^ N - 1) (Set.mem_insert _ _)
  have e2 := hz ((X + 1) ^ N - 1) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have e3 := hz ((X - 1) ^ N - 1)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  simp only [map_sub, map_pow, map_add, aeval_X, map_one] at e1 e2 e3
  exact no_common_root hN z (sub_eq_zero.mp e1) (sub_eq_zero.mp e2) (sub_eq_zero.mp e3)

/-! ### A nonzero integer in the ideal -/

/-- Every rational polynomial has a nonzero integer multiple with integer coefficients. -/
theorem exists_int_multiple (r : ℚ[X]) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ r' : ℤ[X], r'.map (Int.castRingHom ℚ) = (m : ℚ[X]) * r := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) r
  refine ⟨b, nonZeroDivisors.ne_zero hb,
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) r, ?_⟩
  rw [← zsmul_eq_mul]
  exact h

theorem mem_one (N : ℕ) : (X ^ N - 1 : ℤ[X]) ∈ powerRelations N :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem mem_two (N : ℕ) : ((X + 1) ^ N - 1 : ℤ[X]) ∈ powerRelations N :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem mem_three (N : ℕ) : ((X - 1) ^ N - 1 : ℤ[X]) ∈ powerRelations N :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- For `N > 0` the ideal `powerRelations N` contains a nonzero integer. -/
theorem exists_int_mem {N : ℕ} (hN : 0 < N) :
    ∃ M : ℤ, M ≠ 0 ∧ (M : ℤ[X]) ∈ powerRelations N := by
  have h1 : (1 : ℚ[X]) ∈
      Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set ℚ[X]) := by
    rw [span_rat_eq_top hN]
    exact Submodule.mem_top
  obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp h1
  simp only [smul_eq_mul] at habc
  obtain ⟨ma, hma, a', ha'⟩ := exists_int_multiple a
  obtain ⟨mb, hmb, b', hb'⟩ := exists_int_multiple b
  obtain ⟨mc, hmc, c', hc'⟩ := exists_int_multiple c
  refine ⟨ma * mb * mc, mul_ne_zero (mul_ne_zero hma hmb) hmc, ?_⟩
  have hx : ((ma * mb * mc : ℤ) : ℤ[X]) =
      ((mb * mc : ℤ) : ℤ[X]) * a' * (X ^ N - 1) + ((ma * mc : ℤ) : ℤ[X]) * b' * ((X + 1) ^ N - 1)
        + ((ma * mb : ℤ) : ℤ[X]) * c' * ((X - 1) ^ N - 1) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_intCast, ha', hb', hc']
    push_cast
    linear_combination (-((ma : ℚ[X]) * mb * mc)) * habc
  rw [hx]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_one N))
    (Ideal.mul_mem_left _ _ (mem_two N))) (Ideal.mul_mem_left _ _ (mem_three N))

/-! ### Finiteness -/

/-- `A_N` is a finitely generated abelian group, because `X ^ N - 1` is monic. -/
theorem moduleFinite_ringAt {N : ℕ} (hN : 0 < N) : Module.Finite ℤ (RingAt N) := by
  have hmonic : (X ^ N - 1 : ℤ[X]).Monic := by
    have h := monic_X_pow_sub_C (1 : ℤ) hN.ne'
    rwa [map_one] at h
  have hle : Ideal.span ({X ^ N - 1} : Set ℤ[X]) ≤ powerRelations N :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hfin := hmonic.finite_quotient
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℤ hle).toLinearMap (fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ y, rfl⟩)

/-- `A_N` is finite for every `N > 0`. -/
theorem finite_ringAt {N : ℕ} (hN : 0 < N) : Finite (RingAt N) := by
  have hfin := moduleFinite_ringAt hN
  obtain ⟨M, hM0, hM⟩ := exists_int_mem hN
  refine Module.finite_of_fg_torsion (RingAt N) fun x => ?_
  have hx : (M : ℤ) • x = 0 := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h2 : (Ideal.Quotient.mk (powerRelations N)) ((M : ℤ[X]) * y) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hM)
    rw [map_mul, map_intCast] at h2
    rw [zsmul_eq_mul]
    exact h2
  exact ⟨⟨M, mem_nonZeroDivisors_of_ne_zero hM0⟩, hx⟩

private theorem log_two_mul_bound (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    Real.log (2 * x) ≤ a * x + Real.log (2 / a) := by
  have heq : 2 * x = (2 / a) * (a * x) := by
    field_simp [ha.ne'] <;> ring
  rw [heq, Real.log_mul (div_pos (by norm_num : (0 : ℝ) < 2) ha).ne'
    (mul_pos ha hx).ne']
  linarith only [Real.log_le_sub_one_of_pos (mul_pos ha hx)]

/-- Pass from fixed interpolation orders to arbitrary positive epsilon. -/
private theorem from_fixed_order_estimate (aN : ℕ → ℝ)
    (hfixed : ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      aN n ≤
        (12 * Real.log 2 / (m : ℝ)) * (n : ℝ) ^ 2 +
          C * (n : ℝ) * Real.log (2 * (n : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ n : ℕ, 0 < n → aN n ≤ ε * (n : ℝ) ^ 2 + c := by
  intro ε hε
  obtain ⟨m, hm⟩ :=
    exists_nat_gt (max (2 : ℝ) (2 * (12 * Real.log 2) / ε))
  have hm2r : (2 : ℝ) ≤ (m : ℝ) := le_trans (le_max_left _ _) hm.le
  have hm2 : 2 ≤ m := by exact_mod_cast hm2r
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith only [hm2r]
  have hscale : 12 * Real.log 2 / (m : ℝ) ≤ ε / 2 := by
    have hdiv : 2 * (12 * Real.log 2) / ε ≤ (m : ℝ) :=
      le_trans (le_max_right _ _) hm.le
    apply (div_le_iff₀ hmpos).2
    nlinarith only [(div_le_iff₀ hε).1 hdiv]
  obtain ⟨C, hC, hbound⟩ := hfixed m hm2
  let a : ℝ := ε / (4 * (C + 1))
  have hC1 : 0 < C + 1 := by linarith only [hC]
  have ha : 0 < a := div_pos hε (mul_pos (by norm_num) hC1)
  have hCa : C * a ≤ ε / 4 := by
    have heq : (C + 1) * a = ε / 4 := by
      dsimp [a]
      field_simp [hC1.ne'] <;> ring
    nlinarith only [heq, ha.le]
  let b : ℝ := C * Real.log (2 / a)
  refine ⟨b ^ 2 / ε, ?_⟩
  intro n hn
  let x : ℝ := n
  have hx : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast hn
  have hlinear : b * x ≤ ε / 4 * x ^ 2 + b ^ 2 / ε := by
    have h : b * x - ε / 4 * x ^ 2 ≤ b ^ 2 / ε := by
      apply (le_div_iff₀ hε).2
      nlinarith only [sq_nonneg (ε / 2 * x - b)]
    linarith only [h]
  have hlog := mul_le_mul_of_nonneg_left (log_two_mul_bound x a hx ha)
    (mul_nonneg hC hx.le)
  calc
    aN n
        ≤ (12 * Real.log 2 / (m : ℝ)) * x ^ 2 +
            C * x * Real.log (2 * x) := hbound n hn
    _ ≤ ε / 2 * x ^ 2 + (C * a) * x ^ 2 + b * x := by
      dsimp only [b]
      nlinarith only [mul_le_mul_of_nonneg_right hscale (sq_nonneg x), hlog]
    _ ≤ ε * (n : ℝ) ^ 2 + b ^ 2 / ε := by
      change ε / 2 * x ^ 2 + (C * a) * x ^ 2 + b * x ≤ ε * x ^ 2 + b ^ 2 / ε
      nlinarith only [mul_le_mul_of_nonneg_right hCa (sq_nonneg x), hlinear]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_15741.main := by
  intro hlower hupper
  let aN : ℕ → ℝ := fun n => Real.log (Nat.card (RingAt n) : ℝ)
  have hfixed : ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      aN n ≤ (12 * Real.log 2 / (m : ℝ)) * (n : ℝ) ^ 2 +
        C * (n : ℝ) * Real.log (2 * (n : ℝ)) := by
    intro m hm
    obtain ⟨E, hE, hL⟩ := hlower (m ^ 3)
    obtain ⟨C, hC, hU⟩ := hupper m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hdpos : 0 < (m : ℝ) ^ 3 := pow_pos hmpos _
    refine ⟨(C + E) / (m : ℝ) ^ 3, div_nonneg (add_nonneg hC hE) hdpos.le, ?_⟩
    intro n hn
    have h := (hL n hn).trans (add_le_add_left (hU n hn) _)
    rw [Nat.cast_pow] at h
    apply (mul_le_mul_iff_of_pos_left hdpos).mp
    calc
      (m : ℝ) ^ 3 * aN n ≤ (12 * Real.log 2) * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 +
          C * (n : ℝ) * Real.log (2 * (n : ℝ)) +
          E * (n : ℝ) * Real.log (2 * (n : ℝ)) := h
      _ = _ := by field_simp [hmpos.ne'] <;> ring
  intro ε hε
  obtain ⟨c, hc⟩ := from_fixed_order_estimate aN hfixed ε hε
  exact ⟨c, fun n hn => ⟨finite_ringAt hn, hc n hn⟩⟩

end ThreeShiftedPowers.Reduction

/-!
# A lower bound for the integral Taylor image

Write S_d for the first d Taylor coefficients occurring in an integer
polynomial at the class t of X. Adjoining one coefficient costs at most
(n^d)^n in index. The correction polynomial X^(n+1) - X has derivative n at t.
-/

open Polynomial OMA.S_arxiv_2607_15741
open scoped BigOperators

namespace ThreeShiftedPowers.Jets

noncomputable section

private def t (n : ℕ) : RingAt n := Ideal.Quotient.mk (powerRelations n) X

private def expand (n : ℕ) : ℤ[X] →+* (RingAt n)[X] :=
  (Polynomial.taylorAlgHom (t n)).toRingHom.comp
    (Polynomial.mapRingHom (Int.castRingHom (RingAt n)))

private def jet (n d : ℕ) (p : ℤ[X]) (i : Fin d) : RingAt n :=
  (expand n p).coeff i.val

private abbrev Jet (n d : ℕ) := ↥(Set.range (jet n d))

private def represented (n d : ℕ) (p : ℤ[X]) : Jet n d :=
  ⟨jet n d p, ⟨p, rfl⟩⟩

private def dropLast (n d : ℕ) (w : Jet n (d + 1)) : Jet n d :=
  ⟨fun i => w.val i.castSucc, by
    obtain ⟨p, hp⟩ := w.property
    exact ⟨p, funext fun i => congrFun hp i.castSucc⟩⟩

private theorem mk_C_int (n : ℕ) (a : ℤ) :
    Ideal.Quotient.mk (powerRelations n) (C a) = (a : RingAt n) := by
  have h : (C a : ℤ[X]) = (a : ℤ[X]) := by
    simpa using (map_intCast (C : ℤ →+* ℤ[X]) a)
  rw [h, map_intCast]

private theorem expand_zero (n : ℕ) (p : ℤ[X]) :
    (expand n p).coeff 0 = Ideal.Quotient.mk (powerRelations n) p := by
  change (Polynomial.taylor (t n) (p.map _)).coeff 0 = _
  rw [Polynomial.taylor_coeff_zero, Polynomial.eval_map]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq]
  | monomial i a =>
      rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, mk_C_int] <;> rfl

private theorem t_pow (n : ℕ) : (t n) ^ n = 1 := by
  have h : Ideal.Quotient.mk (powerRelations n) (X ^ n - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (ThreeShiftedPowers.Reduction.mem_one n)
  rw [map_sub, map_pow, map_one] at h
  exact sub_eq_zero.mp h

private def correction (n : ℕ) : ℤ[X] := X ^ (n + 1) - X

private theorem correction_factor (n : ℕ) :
    ∃ q : (RingAt n)[X], expand n (correction n) = X * q ∧ q.coeff 0 = n := by
  have hz : (expand n (correction n)).coeff 0 = 0 := by
    rw [expand_zero, correction, map_sub, map_pow]
    change (t n) ^ (n + 1) - t n = 0
    rw [pow_succ, t_pow, one_mul, sub_self]
  have ho : (expand n (correction n)).coeff 1 = n := by
    change (Polynomial.taylor (t n) ((correction n).map _)).coeff 1 = _
    rw [Polynomial.taylor_coeff_one]
    simp [correction, Polynomial.derivative_X_pow_succ, t_pow]
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hz
  refine ⟨q, hq, ?_⟩
  calc
    q.coeff 0 = (X * q).coeff (0 + 1) := (Polynomial.coeff_X_mul q 0).symm
    _ = (expand n (correction n)).coeff 1 := by rw [hq]
    _ = n := ho

/-- Every element of n^d A occurs as the last coefficient of a correction
with all earlier coefficients zero. -/
private theorem correct_last (n d : ℕ) (a : RingAt n) :
    ∃ p : ℤ[X], (∀ i : ℕ, i < d → (expand n p).coeff i = 0) ∧
      (expand n p).coeff d = (n : RingAt n) ^ d * a := by
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, hq, hconst⟩ := correction_factor n
  refine ⟨correction n ^ d * v, ?_, ?_⟩
  · intro i hi
    rw [map_mul, map_pow, hq, mul_pow (X : (RingAt n)[X]) q d, mul_assoc, Polynomial.coeff_X_pow_mul',
      if_neg (Nat.not_le_of_lt hi)]
  · rw [map_mul, map_pow, hq, mul_pow (X : (RingAt n)[X]) q d, mul_assoc, Polynomial.coeff_X_pow_mul',
      if_pos (le_refl d), Nat.sub_self]
    change Polynomial.constantCoeff (q ^ d * expand n v) = _
    rw [map_mul, map_pow]
    change q.coeff 0 ^ d * (expand n v).coeff 0 = _
    rw [hconst, expand_zero, hv]

private def value (n : ℕ) (c : Fin n → ℤ) : RingAt n :=
  ∑ i, (c i : RingAt n) * t n ^ i.val

/-- Reduction modulo the monic polynomial X^n - 1 gives n integer generators. -/
private theorem value_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (value n) := by
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  let F : ℤ[X] := X ^ n - 1
  have hm : F.Monic := by simpa [F] using (monic_X_pow_sub_C (1 : ℤ) hn.ne')
  have hd : F.degree = (n : WithBot ℕ) := by
    simpa [F] using (Polynomial.degree_X_pow_sub_C hn (1 : ℤ))
  have hF : Ideal.Quotient.mk (powerRelations n) F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (ThreeShiftedPowers.Reduction.mem_one n)
  refine ⟨fun i => (p %ₘ F).coeff i.val, ?_⟩
  calc
    value n (fun i => (p %ₘ F).coeff i.val) =
        Ideal.Quotient.mk (powerRelations n)
          (∑ i : Fin n, monomial i.val ((p %ₘ F).coeff i.val)) := by
            simp only [value, map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
              mk_C_int, t]
    _ = Ideal.Quotient.mk (powerRelations n) (p %ₘ F) := by
          rw [Polynomial.sum_modByMonic_coeff hm hd.le]
    _ = Ideal.Quotient.mk (powerRelations n) p := by
          rw [Polynomial.modByMonic_eq_sub_mul_div, map_sub, map_mul, hF, zero_mul, sub_zero]

private def residue (n k : ℕ) (r : Fin n → Fin k) : RingAt n :=
  value n (fun i => ((r i).val : ℤ))

private theorem split_residue {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (x : RingAt n) :
    ∃ r : Fin n → Fin k, ∃ y : RingAt n, x = residue n k r + (k : RingAt n) * y := by
  obtain ⟨c, rfl⟩ := value_surjective hn x
  have hki : (0 : ℤ) < k := by exact_mod_cast hk
  have h₀ (i : Fin n) : 0 ≤ c i % (k : ℤ) := Int.emod_nonneg _ hki.ne'
  have h₁ (i : Fin n) : c i % (k : ℤ) < k := Int.emod_lt_of_pos _ hki
  let r : Fin n → Fin k := fun i => ⟨(c i % (k : ℤ)).toNat, by
    have := h₀ i
    have := h₁ i
    omega⟩
  let b : Fin n → ℤ := fun i => c i / (k : ℤ)
  have hi (i : Fin n) : c i = ((r i).val : ℤ) + (k : ℤ) * b i := by
    have hcast : ((r i).val : ℤ) = c i % (k : ℤ) := Int.toNat_of_nonneg (h₀ i)
    rw [hcast]
    exact (Int.emod_add_mul_ediv (c i) (k : ℤ)).symm
  refine ⟨r, value n b, ?_⟩
  simp only [residue, value, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (c i : RingAt n) =
      ((r i).val : RingAt n) + (k : RingAt n) * (b i : RingAt n) := by
    calc
      (c i : RingAt n) = (((((r i).val : ℤ) + (k : ℤ) * b i) : ℤ) : RingAt n) :=
        congrArg (fun z : ℤ => (z : RingAt n)) (hi i)
      _ = _ := by push_cast <;> rfl
  rw [hc]
  push_cast
  ring

private theorem card_step {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Nat.card (Jet n d) * Nat.card (RingAt n) ≤
      Nat.card (Jet n (d + 1)) * (n ^ d) ^ n := by
  classical
  letI : Finite (RingAt n) := ThreeShiftedPowers.Reduction.finite_ringAt hn
  let φ : Jet n (d + 1) × (Fin n → Fin (n ^ d)) → Jet n d × RingAt n :=
    fun w => (dropLast n d w.1, w.1.val (Fin.last d) + residue n (n ^ d) w.2)
  have hφ : Function.Surjective φ := by
    rintro ⟨v, a⟩
    obtain ⟨p, hp⟩ := v.property
    obtain ⟨r, y, hy⟩ := split_residue hn (pow_pos hn d) (a - (expand n p).coeff d)
    obtain ⟨q, hlow, hlast⟩ := correct_last n d y
    refine ⟨(represented n (d + 1) (p + q), r), Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      funext i
      change (expand n (p + q)).coeff i.val = v.val i
      rw [map_add, Polynomial.coeff_add, hlow i.val i.isLt, add_zero]
      exact congrFun hp i
    · change (expand n (p + q)).coeff d + residue n (n ^ d) r = a
      rw [map_add, Polynomial.coeff_add, hlast]
      rw [Nat.cast_pow] at hy
      linear_combination -hy
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using
    (Nat.card_le_card_of_surjective φ hφ)

private theorem jet_card_pos {n : ℕ} (hn : 0 < n) (d : ℕ) : 0 < Nat.card (Jet n d) := by
  letI : Finite (RingAt n) := ThreeShiftedPowers.Reduction.finite_ringAt hn
  letI : Nonempty (Jet n d) := ⟨represented n d 0⟩
  exact Nat.card_pos

private theorem log_step {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Real.log (Nat.card (Jet n d) : ℝ) + Real.log (Nat.card (RingAt n) : ℝ) ≤
      Real.log (Nat.card (Jet n (d + 1)) : ℝ) +
        (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
  letI : Finite (RingAt n) := ThreeShiftedPowers.Reduction.finite_ringAt hn
  have hA : (0 : ℝ) < (Nat.card (RingAt n) : ℝ) := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (RingAt n))
  have hS (i : ℕ) : (0 : ℝ) < (Nat.card (Jet n i) : ℝ) := by exact_mod_cast jet_card_pos hn i
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc : (Nat.card (Jet n d) : ℝ) * (Nat.card (RingAt n) : ℝ) ≤
      (Nat.card (Jet n (d + 1)) : ℝ) * ((n : ℝ) ^ d) ^ n := by
    exact_mod_cast card_step hn d
  have h := Real.log_le_log (mul_pos (hS d) hA) hc
  rw [Real.log_mul (hS d).ne' hA.ne',
    Real.log_mul (hS (d + 1)).ne' (pow_pos (pow_pos hn' d) n).ne',
    Real.log_pow, Real.log_pow] at h
  nlinarith only [h]

/-- The accumulated index loss is at most n^(n * d*(d-1)/2). -/
private theorem lower_estimate (n : ℕ) (hn : 0 < n) (d : ℕ) :
    (d : ℝ) * Real.log (Nat.card (RingAt n) : ℝ) ≤ Real.log (Nat.card (Jet n d) : ℝ) +
      ((d : ℝ) * ((d : ℝ) - 1) / 2) * (n : ℝ) * Real.log (n : ℝ) := by
  induction d with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ Nat.card (Jet n 0) from jet_card_pos hn 0)
  | succ d ih =>
      rw [Nat.cast_succ]
      nlinarith only [ih, log_step hn d]

theorem lower_bound : ThreeShiftedPowers.Reduction.H1 := by
  intro d
  change ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ, 0 < n →
    (d : ℝ) * Real.log (Nat.card (RingAt n) : ℝ) ≤ Real.log (Nat.card (Jet n d) : ℝ) +
      E * (n : ℝ) * Real.log (2 * (n : ℝ))
  have hE : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    cases d with
    | zero => norm_num
    | succ k =>
        rw [Nat.cast_succ, add_sub_cancel_right]
        positivity
  refine ⟨_, hE, ?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_log hn' (show (n : ℝ) ≤ 2 * n by linarith)
  exact (lower_estimate n hn d).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hlog (mul_nonneg hE hn'.le)) _)

end

end ThreeShiftedPowers.Jets

/-!
# Identify the finite-coefficient image with a ring image

This identifies the cardinal in the reduction with the size of the image
inside A[s]/(s^d), including the order-zero case. Powers of each of the
three defining relations then give explicit monic or shifted annihilators.
-/

open Polynomial OMA.S_arxiv_2607_15741

namespace ThreeShiftedPowers.TaylorRange

noncomputable section

variable {A : Type*} [CommRing A]

def expand (t : A) : ℤ[X] →+* A[X] :=
  (Polynomial.taylorAlgHom t).toRingHom.comp (Polynomial.mapRingHom (Int.castRingHom A))

def truncated (t : A) (d : ℕ) : ℤ[X] →+* AdjoinRoot ((X : A[X]) ^ d) :=
  (AdjoinRoot.mk ((X : A[X]) ^ d)).comp (expand t)

def coefficients (t : A) (d : ℕ) (p : ℤ[X]) (i : Fin d) : A := (expand t p).coeff i.val

theorem same_truncation (t : A) (d : ℕ) (p q : ℤ[X]) :
    truncated t d p = truncated t d q ↔ coefficients t d p = coefficients t d q := by
  change AdjoinRoot.mk _ (expand t p) = AdjoinRoot.mk _ (expand t q) ↔ _
  rw [AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h
    funext i
    change (expand t p).coeff i.val = (expand t q).coeff i.val
    exact sub_eq_zero.mp (by simpa only [Polynomial.coeff_sub] using h i.val i.isLt)
  · intro h k hk
    rw [Polynomial.coeff_sub]
    exact sub_eq_zero.mpr (congrFun h ⟨k, hk⟩)

private def rangeEquiv {P B C : Type*} (f : P → B) (g : P → C)
    (h : ∀ p q, f p = f q ↔ g p = g q) : Set.range f ≃ Set.range g := by
  classical
  let rep (x : Set.range f) := Classical.choose x.property
  have hrep (x : Set.range f) : f (rep x) = x.val := Classical.choose_spec x.property
  let F (x : Set.range f) : Set.range g := ⟨g (rep x), rep x, rfl⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y he
    have he' : g (rep x) = g (rep y) := congrArg Subtype.val he
    exact Subtype.ext ((hrep x).symm.trans (((h _ _).mpr he').trans (hrep y)))
  · rintro ⟨z, p, rfl⟩
    let x : Set.range f := ⟨f p, p, rfl⟩
    exact ⟨x, Subtype.ext ((h _ _).mp (hrep x))⟩

theorem card_range (t : A) (d : ℕ) :
    Nat.card (Set.range (truncated t d)) = Nat.card (Set.range (coefficients t d)) :=
  Nat.card_congr (rangeEquiv _ _ (same_truncation t d))

theorem pow_mem_ker (t : A) (d : ℕ) (p : ℤ[X])
    (hp : p.eval₂ (Int.castRingHom A) t = 0) : p ^ d ∈ RingHom.ker (truncated t d) := by
  have hz : (expand t p).coeff 0 = 0 := by
    change (Polynomial.taylor t (p.map _)).coeff 0 = 0
    rw [Polynomial.taylor_coeff_zero, Polynomial.eval_map, hp]
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hz
  change AdjoinRoot.mk _ (expand t (p ^ d)) = 0
  rw [AdjoinRoot.mk_eq_zero, map_pow, hq, mul_pow]
  exact dvd_mul_right _ _

def rootClass (n : ℕ) : RingAt n := Ideal.Quotient.mk (powerRelations n) X

theorem rootClass_eval (n : ℕ) (p : ℤ[X]) :
    p.eval₂ (Int.castRingHom (RingAt n)) (rootClass n) = Ideal.Quotient.mk (powerRelations n) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial i a =>
      have h : (C a : ℤ[X]) = (a : ℤ[X]) := by
        simpa using (map_intCast (C : ℤ →+* ℤ[X]) a)
      rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, h, map_intCast] <;> rfl

theorem relation_power_mem_ker (n d : ℕ) {p : ℤ[X]} (hp : p ∈ powerRelations n) :
    p ^ d ∈ RingHom.ker (truncated (rootClass n) d) := by
  apply pow_mem_ker
  rw [rootClass_eval]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

end

end ThreeShiftedPowers.TaylorRange

/-!
# The exponent determinant for the reciprocal Taylor columns

The outer variable Y is the exponent parameter. Falling factorials interpolate
the actual coefficients of powers of an integral Taylor polynomial. Their
highest coefficients form a Vandermonde matrix. The last theorem applies
this calculation to the three finite geometric series in the construction.
-/

open Polynomial
open scoped BigOperators

namespace ThreeShiftedPowers.JetDeterminant

noncomputable section

variable {R : Type*} [CommRing R]

/-- k! times the k-th coefficient of (1 + zW)^Y as a polynomial in Y. -/
def entry (W : R[X]) (k : ℕ) : R[X] :=
  ∑ l ∈ Finset.range (k + 1),
    C (((k.factorial / l.factorial : ℕ) : R) * (W ^ l).coeff (k - l)) *
      descPochhammer R l

theorem entry_top [IsDomain R] (W : R[X]) (k : ℕ) :
    (entry W k).natDegree ≤ k ∧ (entry W k).coeff k = W.coeff 0 ^ k := by
  let c (l : ℕ) : R := ((k.factorial / l.factorial : ℕ) : R) * (W ^ l).coeff (k - l)
  have hb (l : ℕ) : (C (c l) * descPochhammer R l).natDegree ≤ l := by
    simpa only [descPochhammer_natDegree] using
      (Polynomial.natDegree_C_mul_le (c l) (descPochhammer R l))
  change (∑ l ∈ Finset.range (k + 1), C (c l) * descPochhammer R l).natDegree ≤ k ∧
    (∑ l ∈ Finset.range (k + 1), C (c l) * descPochhammer R l).coeff k = _
  constructor
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun l hl => (hb l).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · have hmon : (descPochhammer R k).coeff k = 1 := by
        have h := (monic_descPochhammer R k).coeff_natDegree
        simpa only [descPochhammer_natDegree] using h
      rw [Polynomial.coeff_C_mul, hmon, mul_one]
      dsimp [c]
      rw [Nat.div_self (Nat.factorial_pos k), Nat.cast_one, one_mul, Nat.sub_self]
      exact (Polynomial.constantCoeff (R := R)).map_pow W k
    · intro l hl hne
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hb l).trans_lt (by have := Finset.mem_range.mp hl; omega))
    · simp

private theorem coeff_one_plus_power (W : R[X]) {n k : ℕ} (hkn : k ≤ n) :
    ((X * W + 1) ^ n).coeff k =
      ∑ l ∈ Finset.range (k + 1), (W ^ l).coeff (k - l) * (n.choose l : R) := by
  classical
  rw [add_pow, Polynomial.finsetSum_coeff]
  simp only [one_pow, mul_one, Polynomial.coeff_mul_natCast, mul_pow, Polynomial.coeff_X_pow_mul']
  let term (l : ℕ) := (if l ≤ k then (W ^ l).coeff (k - l) else 0) * (n.choose l : R)
  change (∑ l ∈ Finset.range (n + 1), term l) = _
  calc
    (∑ l ∈ Finset.range (n + 1), term l) = ∑ l ∈ Finset.range (k + 1), term l := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn))
      intro l _ hl
      have h : ¬ l ≤ k := by simpa [Finset.mem_range] using hl
      simp [term, h]
    _ = _ := Finset.sum_congr rfl fun l hl => by
      simp [term, Nat.le_of_lt_succ (Finset.mem_range.mp hl)]

theorem entry_eval (W : R[X]) {n k : ℕ} (hkn : k ≤ n) :
    (entry W k).eval (n : R) = (k.factorial : R) * ((X * W + 1) ^ n).coeff k := by
  rw [entry, Polynomial.eval_finsetSum, coeff_one_plus_power W hkn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hlk : l ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hf : k.factorial / l.factorial * l.factorial = k.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hlk)
  have hc : ((k.factorial / l.factorial : ℕ) : R) * (l.factorial : R) = (k.factorial : R) := by
    simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t : R)) hf
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  linear_combination ((W ^ l).coeff (k - l) * (n.choose l : R)) * hc

private theorem product_top {ι : Type*} (s : Finset ι) (f : ι → R[X]) (w : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ w i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, w i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, w i) = ∏ i ∈ s, (f i).coeff (w i) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      intro hf
      have h₁ := hf a (Finset.mem_insert_self _ _)
      obtain ⟨h₂, he⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      constructor
      · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₁ h₂)
      · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h₁ h₂, he]

/-- The coefficient in the sum of column degree bounds is a determinant
even if individual entries have smaller degree or vanish. -/
theorem coeff_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R[X]) (w : ι → ℕ) (h : ∀ i j, (M i j).natDegree ≤ w j) :
    M.det.coeff (∑ j, w j) = (Matrix.of fun i j => (M i j).coeff (w j)).det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Polynomial.coeff_smul]
  have he := (product_top Finset.univ (fun j => M (σ j) j) w (fun j _ => h (σ j) j)).2
  rw [he] <;> rfl

abbrev Grid (m : ℕ) := Fin m × Fin m × Fin m

def gridEquiv (m : ℕ) : Fin (m ^ 3) ≃ Grid m :=
  Fintype.equivOfCardEq (by
    simp only [Grid, Fintype.card_fin, Fintype.card_prod]
    ring)

/-- Weighted power sums for the three polynomials U/(T-c). -/
def powerSum {m : ℕ} (a : Grid m) (k : ℕ) : ℤ[X] :=
  (a.1.val : ℤ[X]) * (X ^ 2 - 1) ^ k +
    (a.2.1.val : ℤ[X]) * (X * (X + 1)) ^ k +
    (a.2.2.val : ℤ[X]) * (X * (X - 1)) ^ k

theorem slope_injective (m : ℕ) : Function.Injective (fun a : Grid m => powerSum a 1) := by
  intro a b hab
  have h₀ := congrArg (Polynomial.eval (0 : ℤ)) hab
  have h₁ := congrArg (Polynomial.eval (1 : ℤ)) hab
  have h₂ := congrArg (Polynomial.eval (-1 : ℤ)) hab
  norm_num [powerSum] at h₀ h₁ h₂
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Prod.ext
    · apply Fin.ext
      omega
    · apply Fin.ext
      omega

/-- A nonzero polynomial in the exponent has only finitely many natural roots. -/
private theorem eventually_eval_ne_zero (D : (ℤ[X])[X]) (hd : D ≠ 0) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → D.eval (n : ℤ[X]) ≠ 0 := by
  classical
  have hi : Function.Injective (fun n : ℕ => (n : ℤ[X])) := Nat.cast_injective
  let bad : Finset ℕ := D.roots.toFinset.preimage (fun n : ℕ => (n : ℤ[X])) hi.injOn
  refine ⟨bad.sup id + 1, ?_⟩
  intro n hn hz
  have hroot : (n : ℤ[X]) ∈ D.roots := (Polynomial.mem_roots hd).mpr hz
  have hb : n ∈ bad := Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr hroot)
  have hmax : n ≤ bad.sup id := Finset.le_sup (f := id) hb
  omega

/-- Distinct linear coefficients imply eventual nonsingularity of the matrix
of the first d coefficients of the actual n-th powers. -/
theorem power_det_ne_zero {d : ℕ} (b : Fin d → (ℤ[X])[X])
    (hzero : ∀ i, (b i).coeff 0 = 1)
    (hinj : Function.Injective (fun i => (b i).coeff 1)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (Matrix.of fun (i j : Fin d) => ((b i) ^ n).coeff j.val).det ≠ 0 := by
  classical
  let W (i : Fin d) := (b i).divX
  have hb (i : Fin d) : X * W i + 1 = b i := by
    simpa [W, hzero] using (Polynomial.X_mul_divX_add (b i))
  have hs (i : Fin d) : (W i).coeff 0 = (b i).coeff 1 := by simp [W, Polynomial.coeff_divX]
  let M : Matrix (Fin d) (Fin d) (ℤ[X])[X] := Matrix.of fun i j => entry (W i) j.val
  let w : Fin d → ℕ := fun i => i.val
  have hg (i j : Fin d) : (M i j).natDegree ≤ w j := (entry_top _ _).1
  have hM : (Matrix.of fun i j => (M i j).coeff (w j)) =
      Matrix.vandermonde (fun i => (b i).coeff 1) := by
    apply Matrix.ext
    intro i j
    exact (entry_top (W i) j.val).2.trans (by rw [hs] <;> rfl)
  have hd : M.det ≠ 0 := by
    have he := coeff_det M w hg
    rw [hM] at he
    intro hz
    rw [hz, Polynomial.coeff_zero] at he
    exact (Matrix.det_vandermonde_ne_zero_iff.mpr hinj) he.symm
  obtain ⟨a, ha⟩ := eventually_eval_ne_zero M.det hd
  refine ⟨max d a, ?_⟩
  intro n hn hbad
  apply ha n ((le_max_right d a).trans hn)
  let A : Matrix (Fin d) (Fin d) ℤ[X] := Matrix.of fun i j => ((b i) ^ n).coeff j.val
  let f := Polynomial.evalRingHom (n : ℤ[X])
  let v (j : Fin d) : ℤ[X] := j.val.factorial
  have hmap : f.mapMatrix M = Matrix.of fun i j => v j * A i j := by
    apply Matrix.ext
    intro i j
    change (entry (W i) j.val).eval (n : ℤ[X]) = (j.val.factorial : ℤ[X]) * ((b i) ^ n).coeff j.val
    rw [entry_eval (W i) (j.isLt.le.trans ((le_max_left d a).trans hn)), hb]
  change f M.det = 0
  rw [f.map_det, hmap, Matrix.det_mul_row]
  change (∏ i, v i) * A.det = 0
  rw [show A.det = 0 from hbad, mul_zero]

/-- The finite geometric inverse through z^(d+1). -/
def geomBase (q : R) (d : ℕ) : R[X] :=
  let u : R[X] := C q * X
  1 + u * (1 + u * ∑ j ∈ Finset.range d, u ^ j)

theorem geom_inverse (q : R) (d : ℕ) :
    (1 - C q * X) * geomBase q d = 1 - (C q * X) ^ (d + 2) := by
  let u : R[X] := C q * X
  change (1 - u) * (1 + u * (1 + u * ∑ j ∈ Finset.range d, u ^ j)) = 1 - u ^ (d + 2)
  rw [pow_add, pow_two]
  linear_combination -(u ^ 2) * (geom_sum_mul u d)

/-- In the target truncated ring take x=t+s-c, a=t-c, and q*x=U.
The rescaling U*z=s turns the geometric reciprocal into the required
shifted power after taking the n-th power. -/
theorem geom_eval_power {S : Type*} [CommRing S] (f : R →+* S) (q : R)
    (z U s x a : S) (n d : ℕ) (hz : z ^ d = 0) (hU : f q * x = U)
    (hscale : U * z = s) (hshift : x - s = a) (ha : a ^ n = 1) :
    ((geomBase q d).eval₂ f z) ^ n = x ^ n := by
  let e := Polynomial.eval₂RingHom f z
  let y := e (geomBase q d)
  have hnil : (f q * z) ^ (d + 2) = 0 := by
    rw [mul_pow, pow_add z, hz, zero_mul, mul_zero]
  have hgeom : (1 - f q * z) * y = 1 := by
    have h := congrArg (fun p : R[X] => e p) (geom_inverse q d)
    simpa [e, y, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow, hnil] using h
  have hxa : (1 - f q * z) * x = a := by
    calc
      (1 - f q * z) * x = x - (f q * x) * z := by ring
      _ = a := by rw [hU, hscale, hshift]
  have hya : y * a = x := by
    rw [← hxa]
    calc
      y * ((1 - f q * z) * x) = ((1 - f q * z) * y) * x := by ring
      _ = x := by rw [hgeom, one_mul]
  change y ^ n = x ^ n
  simpa only [mul_pow, ha, mul_one] using congrArg (fun v : S => v ^ n) hya

theorem rescale_nilpotent {S : Type*} [CommRing S] {U : S} (hU : IsUnit U)
    (s : S) (d : ℕ) (hs : s ^ d = 0) : ∃ z : S, U * z = s ∧ z ^ d = 0 := by
  obtain ⟨u, rfl⟩ := hU
  refine ⟨(↑u⁻¹ : S) * s, ?_, ?_⟩
  · simp [← mul_assoc]
  · rw [mul_pow, hs, mul_zero]

theorem geom_zero (q : R) (d : ℕ) : (geomBase q d).coeff 0 = 1 := by
  simp [geomBase, Polynomial.mul_coeff_zero]

private theorem geom_one (q : R) (d : ℕ) : (geomBase q d).coeff 1 = q := by
  simp [geomBase, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one, Polynomial.coeff_one]

private theorem power_start (f : R[X]) (h : f.coeff 0 = 1) (k : ℕ) :
    (f ^ k).coeff 0 = 1 ∧ (f ^ k).coeff 1 = (k : R) * f.coeff 1 := by
  induction k with
  | zero => simp [Polynomial.coeff_one]
  | succ k ih =>
      rw [pow_succ, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one, ih.1, ih.2, h,
        Nat.cast_succ]
      constructor <;> ring

def gridBase {m : ℕ} (d : ℕ) (a : Grid m) : (ℤ[X])[X] :=
  (geomBase (X ^ 2 - 1 : ℤ[X]) d) ^ a.1.val *
    (geomBase (X * (X + 1) : ℤ[X]) d) ^ a.2.1.val *
    (geomBase (X * (X - 1) : ℤ[X]) d) ^ a.2.2.val

theorem grid_start {m : ℕ} (d : ℕ) (a : Grid m) :
    (gridBase d a).coeff 0 = 1 ∧ (gridBase d a).coeff 1 = powerSum a 1 := by
  have hf (q : ℤ[X]) (j : ℕ) := power_start (geomBase q d) (geom_zero q d) j
  simp only [gridBase, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_one,
    fun q j => (hf q j).1, fun q j => (hf q j).2, geom_one, powerSum,
    pow_one, one_mul, mul_one, true_and] <;> ring

/-- In the coefficient matrix of the three reciprocal columns, rows are
indexed by grid points and columns by Taylor order (the transpose convention). -/
theorem eventually_grid_det_ne_zero (m : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (Matrix.of fun (i j : Fin (m ^ 3)) =>
        ((gridBase (m ^ 3) (gridEquiv m i)) ^ n).coeff j.val).det ≠ 0 := by
  apply power_det_ne_zero
  · exact fun i => (grid_start _ _).1
  · intro i j h
    change (gridBase (m ^ 3) (gridEquiv m i)).coeff 1 =
      (gridBase (m ^ 3) (gridEquiv m j)).coeff 1 at h
    rw [(grid_start (m ^ 3) (gridEquiv m i)).2, (grid_start (m ^ 3) (gridEquiv m j)).2] at h
    exact (gridEquiv m).injective (slope_injective m h)

end

end ThreeShiftedPowers.JetDeterminant

/-!
# Interpolation with an adjugate over a commutative ring

The columns of M give the coefficients of the interpolation functions in a
basis of the truncated polynomial ring. The weights z evaluate that basis.
These identities also apply when the specialized determinant is a zero divisor.
-/

open scoped BigOperators Matrix

namespace ThreeShiftedPowers.Interpolation

section Matrix

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

def evaluate (f : R →+* S) (z : ι → S) (v : ι → R) : S :=
  ∑ i, f (v i) * z i

theorem evaluate_smul (f : R →+* S) (z : ι → S) (a : R) (v : ι → R) :
    evaluate f z (a • v) = f a * evaluate f z v := by
  simp [evaluate, Finset.mul_sum, mul_assoc]

theorem evaluate_mulVec (f : R →+* S) (z : ι → S) (M : Matrix ι ι R) (v : ι → R) :
    evaluate f z (M *ᵥ v) = ∑ j, f (v j) * evaluate f z (fun i => M i j) := by
  unfold evaluate
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- In coordinates, det(M) times every vector is a combination of the columns. -/
theorem mulVec_adjugate (M : Matrix ι ι R) (v : ι → R) :
    M *ᵥ (M.adjugate *ᵥ v) = M.det • v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Scalar lifts of the evaluated columns produce a scalar lift of every
evaluated vector after multiplication by the determinant. -/
theorem adjugate_lift (f : R →+* S) (z : ι → S) (M : Matrix ι ι R)
    (u : ι → R) (hu : ∀ j, evaluate f z (fun i => M i j) = f (u j)) (v : ι → R) :
    f (∑ j, (M.adjugate *ᵥ v) j * u j) = f M.det * evaluate f z v := by
  calc
    f (∑ j, (M.adjugate *ᵥ v) j * u j)
        = ∑ j, f ((M.adjugate *ᵥ v) j) * evaluate f z (fun i => M i j) := by
            simp only [map_sum, map_mul, hu]
    _ = evaluate f z (M *ᵥ (M.adjugate *ᵥ v)) := (evaluate_mulVec ..).symm
    _ = f M.det * evaluate f z v := by rw [mulVec_adjugate, evaluate_smul]

/-- If the coordinates parametrize the whole target, the determinant sends
the whole target into the scalar image. -/
theorem det_mul_mem_range (f : R →+* S) (z : ι → S) (M : Matrix ι ι R)
    (hcol : ∀ j, evaluate f z (fun i => M i j) ∈ Set.range f)
    (hcover : Function.Surjective (evaluate f z)) (x : S) :
    f M.det * x ∈ Set.range f := by
  classical
  choose u hu using hcol
  obtain ⟨v, rfl⟩ := hcover x
  exact ⟨_, adjugate_lift f z M u (fun j => (hu j).symm) v⟩

end Matrix

section Nilpotent

variable {ι R J : Type*} [Fintype ι] [CommRing R] [CommRing J] [Algebra R J]

/-- Clear the determinant in the relations obtained by multiplying each
interpolation column by the same element. -/
theorem clear_relations (L : J →ₗ[R] R) (G : ι → J) (δ : R) (v : J) (I : Ideal R)
    (hspan : ∀ w : J, ∃ a : ι → R, δ • w = ∑ i, a i • G i)
    (hrel : ∀ i, L (v * G i) ∈ I) (w : J) :
    δ * L (v * w) ∈ I := by
  obtain ⟨a, ha⟩ := hspan w
  have h : δ * L (v * w) = ∑ i, a i * L (v * G i) := by
    calc
      δ * L (v * w) = L (δ • (v * w)) := (L.map_smul δ (v * w)).symm
      _ = L (v * (δ • w)) := by rw [mul_smul_comm]
      _ = ∑ i, a i * L (v * G i) := by
        rw [ha, Finset.mul_sum]
        simp only [mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [h]
  exact I.sum_mem fun i _ => I.mul_mem_left (a i) (hrel i)

/-- If the interpolation unit differs from one by a nilpotent, the relations
contain a squared-determinant multiple of the corresponding power equation. -/
theorem det_sq_power_relation (L : J →ₗ[R] R) (G : ι → J) (u δ : R) (g : J)
    (d : ℕ) (I : Ideal R) (hone : L 1 = δ)
    (hspan : ∀ w : J, ∃ a : ι → R, δ • w = ∑ i, a i • G i)
    (hrel : ∀ i, L ((algebraMap R J u - g) * G i) ∈ I) (hnil : (g - 1) ^ d = 0) :
    δ ^ 2 * (u - 1) ^ d ∈ I := by
  let e := algebraMap R J
  have hdiv := sub_dvd_pow_sub_pow (e (u - 1)) (g - 1) d
  have hdiff : e (u - 1) - (g - 1) = e u - g := by
    rw [map_sub, map_one]
    ring
  rw [hdiff, hnil, sub_zero, ← map_pow] at hdiv
  obtain ⟨w, hw⟩ := hdiv
  have h := clear_relations L G δ (e u - g) I hspan hrel w
  rw [← hw] at h
  have he (r : R) : L (e r) = r * δ := by
    have hunit : r • (1 : J) = e r := by simp [e, Algebra.smul_def]
    rw [← hunit, map_smul, hone, smul_eq_mul]
  rw [he] at h
  convert h using 1 <;> ring

end Nilpotent

section Coordinates

variable {ι R J : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing J] [Algebra R J]

/-- Convert the cofactor row into the R-linear functional on the truncated ring. -/
noncomputable def functional (E : J ≃ₗ[R] (ι → R)) (M : Matrix ι ι R) (u : ι → R) :
    J →ₗ[R] R where
  toFun w := ∑ j, (M.adjugate *ᵥ E w) j * u j
  map_add' x y := by simp [Matrix.mulVec_add, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Matrix.mulVec_smul, Finset.mul_sum, mul_assoc]

theorem functional_column (E : J ≃ₗ[R] (ι → R)) (M : Matrix ι ι R) (u : ι → R) (j : ι) :
    functional E M u (E.symm (M.col j)) = M.det * u j := by
  change (∑ i, (M.adjugate *ᵥ E (E.symm (M.col j))) i * u i) = _
  rw [E.apply_symm_apply, ← Matrix.mulVec_single_one M j, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem det_smul_span (E : J ≃ₗ[R] (ι → R)) (M : Matrix ι ι R) (w : J) :
    ∃ a : ι → R, M.det • w = ∑ j, a j • E.symm (M.col j) := by
  let a := M.adjugate *ᵥ E w
  refine ⟨a, E.injective ?_⟩
  simp only [map_smul, map_sum, LinearEquiv.apply_symm_apply]
  calc
    M.det • E w = M *ᵥ a := (mulVec_adjugate M (E w)).symm
    _ = ∑ j, a j • M.col j := by
      ext i
      simp [Matrix.mulVec_apply_eq_sum, Finset.sum_apply, Matrix.col, mul_comm]

/-- For a column multiplier a-g, the actual cofactor relations kill a
squared-determinant multiple of (a-1)^d. -/
theorem column_relations_contain_power (E : J ≃ₗ[R] (ι → R)) (M : Matrix ι ι R)
    (u : ι → R) (j₀ : ι) (h₀ : E 1 = M.col j₀) (hu : u j₀ = 1)
    (a : R) (g : J) (d : ℕ) (hnil : (g - 1) ^ d = 0) :
    M.det ^ 2 * (a - 1) ^ d ∈ Ideal.span (Set.range (fun j =>
      functional E M u ((algebraMap R J a - g) * E.symm (M.col j)))) := by
  have hone : functional E M u 1 = M.det := by
    have h : E.symm (M.col j₀) = 1 := by rw [← h₀, E.symm_apply_apply]
    simpa [h, hu] using functional_column E M u j₀
  refine det_sq_power_relation (functional E M u) (fun j => E.symm (M.col j))
    a M.det g d _ hone (det_smul_span E M) ?_ hnil
  intro j
  exact Ideal.subset_span ⟨j, rfl⟩

/-- After evaluating coordinates and columns, every zero input gives an
integral relation in the kernel of the scalar map. -/
theorem functional_mem_ker {S : Type*} [CommRing S] (f : R →+* S) (z : ι → S)
    (E : J ≃ₗ[R] (ι → R)) (M : Matrix ι ι R) (u : ι → R)
    (hu : ∀ j, evaluate f z (fun i => M i j) = f (u j)) (w : J)
    (hw : evaluate f z (E w) = 0) : functional E M u w ∈ RingHom.ker f := by
  change f (∑ j, (M.adjugate *ᵥ E w) j * u j) = 0
  rw [adjugate_lift f z M u hu, hw, mul_zero]

end Coordinates

end ThreeShiftedPowers.Interpolation

/-!
# Rounding a rational combination of integral relation columns

The mesh of each coefficient is chosen separately. This permits many columns
of polynomial height and a fixed number of columns of exponential height.
No independence or primitivity of the relation columns is required.
-/

open scoped BigOperators

namespace ThreeShiftedPowers.Rounding

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem splitCoefficient (u : ℚ) (k : ℕ) (hk : 0 < k) :
    ∃ z : ℤ, ∃ a : Fin k, 0 ≤ (k : ℚ) * (u - z) - a.val ∧
      (k : ℚ) * (u - z) - a.val < 1 := by
  let t : ℤ := ⌊(k : ℚ) * u⌋
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have h₀ := Int.emod_nonneg t hkz.ne'
  have h₁ := Int.emod_lt_of_pos t hkz
  let a : Fin k := ⟨(t % (k : ℤ)).toNat, by omega⟩
  have ha : (a.val : ℤ) = t % (k : ℤ) := Int.toNat_of_nonneg h₀
  have ht : (a.val : ℤ) + (k : ℤ) * (t / (k : ℤ)) = t := by
    rw [ha, Int.emod_add_mul_ediv]
  have htq : (a.val : ℚ) + (k : ℚ) * ((t / (k : ℤ) : ℤ) : ℚ) = (t : ℚ) := by
    exact_mod_cast ht
  refine ⟨t / (k : ℤ), a, ?_, ?_⟩
  · nlinarith only [htq, Int.floor_le ((k : ℚ) * u)]
  · nlinarith only [htq, Int.lt_floor_add_one ((k : ℚ) * u)]

abbrev Code (D B : ℕ) (K : ι → ℕ) :=
  ((j : ι) → Fin (K j)) × (Fin D → Fin (2 * Fintype.card ι * B + 3))

private def center {D : ℕ} (K : ι → ℕ) (v : ι → Fin D → ℤ)
    (a : (j : ι) → Fin (K j)) (i : Fin D) : ℚ :=
  ∑ j, ((a j).val : ℚ) / (K j : ℚ) * (v j i : ℚ)

def decode {D B : ℕ} (K : ι → ℕ) (v : ι → Fin D → ℤ) (code : Code D B K)
    (i : Fin D) : ℤ :=
  ⌊center K v code.1 i⌋ + ((code.2 i).val : ℤ) - (Fintype.card ι * B + 1 : ℕ)

theorem card_code (D B : ℕ) (K : ι → ℕ) :
    Nat.card (Code D B K) =
      (∏ j, K j) * (2 * Fintype.card ι * B + 3) ^ D := by
  rw [Nat.card_prod, Nat.card_pi, Nat.card_fun]
  simp only [Nat.card_fin]

theorem cover {D B : ℕ} (K : ι → ℕ) (hK : ∀ j, 0 < K j)
    (v : ι → Fin D → ℤ) (hv : ∀ j i, (v j i).natAbs ≤ K j * B)
    (x : Fin D → ℤ) (c : ι → ℚ) (hx : ∀ i, (x i : ℚ) = ∑ j, c j * (v j i : ℚ)) :
    ∃ z : ι → ℤ, ∃ code : Code D B K,
      ∀ i, x i = (∑ j, z j * v j i) + decode K v code i := by
  classical
  choose z a hlo hhi using fun j => splitCoefficient (c j) (K j) (hK j)
  let r (j : ι) : ℚ := c j - (z j : ℚ) - (a j).val / (K j : ℚ)
  have hr (j : ι) : 0 ≤ r j ∧ r j ≤ 1 / (K j : ℚ) := by
    have hpos : (0 : ℚ) < K j := by exact_mod_cast hK j
    have hprod : r j * (K j : ℚ) = (K j : ℚ) * (c j - z j) - (a j).val := by
      dsimp [r]
      field_simp [hpos.ne'] <;> ring
    constructor
    · by_contra! hneg
      have hh := mul_neg_of_neg_of_pos hneg hpos
      rw [hprod] at hh
      exact (not_lt_of_ge (hlo j)) hh
    · apply (le_div_iff₀ hpos).2
      rw [hprod]
      exact (hhi j).le
  have hterm (j : ι) (i : Fin D) : |r j * (v j i : ℚ)| ≤ (B : ℚ) := by
    have hk : (0 : ℚ) < K j := by exact_mod_cast hK j
    have hi : |(v j i : ℚ)| ≤ (K j : ℚ) * (B : ℚ) := by
      have hZ : ((v j i).natAbs : ℤ) ≤ ((K j * B : ℕ) : ℤ) := by exact_mod_cast hv j i
      rw [Int.natCast_natAbs,Nat.cast_mul] at hZ
      exact_mod_cast hZ
    rw [abs_mul, abs_of_nonneg (hr j).1]
    calc
      r j * |(v j i : ℚ)| ≤ (1 / (K j : ℚ)) * ((K j : ℚ) * (B : ℚ)) :=
        mul_le_mul (hr j).2 hi (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hk.ne']
  let L : ℕ := Fintype.card ι * B
  let w (i : Fin D) : ℤ := x i - ∑ j, z j * v j i
  have hdiff (i : Fin D) :
      (w i : ℚ) - center K v a i = ∑ j, r j * (v j i : ℚ) := by
    dsimp [w, center, r]
    push_cast
    rw [hx i]
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hbox (i : Fin D) :
      -(L : ℤ) ≤ w i - ⌊center K v a i⌋ ∧ w i - ⌊center K v a i⌋ ≤ (L : ℤ) + 1 := by
    have hu := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (abs_le.mp (hterm j i)).2)
    have hl := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (abs_le.mp (hterm j i)).1)
    have hsumu : (∑ j, r j * (v j i : ℚ)) ≤ (L : ℚ) := by simpa [L] using hu
    have hsuml : -(L : ℚ) ≤ ∑ j, r j * (v j i : ℚ) := by simpa [L] using hl
    rw [← hdiff i] at hsumu hsuml
    constructor
    · exact_mod_cast (show -(L : ℚ) ≤ (w i : ℚ) - (⌊center K v a i⌋ : ℚ) by
        linarith only [hsuml, Int.floor_le (center K v a i)])
    · exact_mod_cast (show (w i : ℚ) - (⌊center K v a i⌋ : ℚ) ≤ (L : ℚ) + 1 by
        linarith only [hsumu, Int.lt_floor_add_one (center K v a i)])
  let h (i : Fin D) : ℤ := w i - ⌊center K v a i⌋ + (L : ℤ) + 1
  have hbounds (i : Fin D) : 0 ≤ h i ∧ h i < (2 * Fintype.card ι * B + 3 : ℕ) := by
    have hb := hbox i
    have hh : 2 * Fintype.card ι * B + 3 = 2 * L + 3 := by dsimp [L]; ring
    rw [hh]
    dsimp only [h]
    push_cast
    omega
  let b (i : Fin D) : Fin (2 * Fintype.card ι * B + 3) :=
    ⟨(h i).toNat, by have := hbounds i; omega⟩
  refine ⟨z, (a, b), ?_⟩
  intro i
  have hb : ((b i).val : ℤ) = h i := Int.toNat_of_nonneg (hbounds i).1
  change x i = (∑ j, z j * v j i) + (⌊center K v a i⌋ + ((b i).val : ℤ) - _)
  rw [hb]
  dsimp only [h, w, L]
  push_cast
  ring

end

end ThreeShiftedPowers.Rounding

/-!
# Degree-bounded representatives of rational polynomial relations

Reducing every multiplier modulo a distinguished H gives a family of
shifts with two different heights. The integer rounding code can be used
even when the shifts span only a proper rational subspace.
-/

open Polynomial
open scoped BigOperators

namespace ThreeShiftedPowers.Shifts

noncomputable section

variable {ι : Type*} [Fintype ι]

def asQ (p : ℤ[X]) : ℚ[X] := p.map (Int.castRingHom ℚ)

def pack {R : Type*} [Semiring R] {D : ℕ} (v : Fin D → R) : R[X] :=
  ∑ i, monomial i.val (v i)

theorem pack_coeff {R : Type*} [Semiring R] (p : R[X]) {D : ℕ} (hp : p.degree < D) :
    pack (fun i : Fin D => p.coeff i.val) = p :=
  (Polynomial.sum_fin (fun n a => monomial n a) (by simp) hp).trans (Polynomial.sum_monomial_eq p)

theorem pack_coeff_of_natDegree {R : Type*} [Semiring R] (p : R[X]) {D : ℕ}
    (hp : p.natDegree < D) : pack (fun i : Fin D => p.coeff i.val) = p :=
  pack_coeff p (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hp))

private theorem division {P : ι → ℚ[X]} {H x : ℚ[X]} (hH : H ≠ 0) {e : ℕ}
    (hP : ∀ i, (P i).natDegree ≤ e) (hx : x.natDegree ≤ e + H.natDegree)
    (hI : x ∈ Ideal.span (Set.range P)) :
    ∃ b : ℚ[X], ∃ r : ι → ℚ[X], b.natDegree ≤ e ∧
      (∀ j, (r j).degree < H.natDegree) ∧ x = b * H + ∑ j, r j * P j := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hI
  let r (j : ι) := a j % H
  let b := ∑ j, (a j / H) * P j
  have hr (j : ι) : (r j).degree < H.natDegree := by
    rw [← Polynomial.degree_eq_natDegree hH]
    exact Polynomial.degree_mod_lt _ hH
  have heq : x = b * H + ∑ j, r j * P j := by
    rw [← ha]
    dsimp only [b, r]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := EuclideanDomain.div_add_mod (a j) H
    linear_combination -(P j) * h
  have hr' (j : ι) : (r j).natDegree ≤ H.natDegree := by
    by_cases hz : r j = 0
    · simp [hz]
    · exact ((Polynomial.natDegree_lt_iff_degree_lt hz).mpr (hr j)).le
  have hs : (∑ j, r j * P j).natDegree ≤ e + H.natDegree := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact Polynomial.natDegree_mul_le.trans (by have := hr' j; have := hP j; omega)
  have hb : b.natDegree ≤ e := by
    by_cases hz : b = 0
    · simp [hz]
    have hm : b * H = x - ∑ j, r j * P j := by rw [heq]; abel
    have hdeg : (b * H).natDegree ≤ e + H.natDegree := by
      rw [hm]
      exact Polynomial.natDegree_sub_le _ _ |>.trans (max_le hx hs)
    rw [Polynomial.natDegree_mul hz hH] at hdeg
    omega
  exact ⟨b, r, hb, hr, heq⟩

abbrev Idx (ι : Type*) (e r : ℕ) := Fin (e + 1) ⊕ (ι × Fin r)

def column {R : Type*} [CommRing R] (H : R[X]) (P : ι → R[X]) (e r : ℕ) :
    Idx ι e r → R[X]
  | .inl j => X ^ j.val * H
  | .inr jk => X ^ jk.2.val * P jk.1

private theorem shifted_expand (q A : ℚ[X]) {d : ℕ} (hq : q.degree < d) :
    (∑ i : Fin d, C (q.coeff i.val) * (X ^ i.val * A)) = q * A := by
  calc
    _ = (∑ i : Fin d, monomial i.val (q.coeff i.val)) * A := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
    _ = q * A := congrArg (fun p => p * A) (pack_coeff q hq)

theorem rational_shifts (H : ℤ[X]) (P : ι → ℤ[X]) (e : ℕ) (x : ℤ[X]) (hH : H ≠ 0)
    (hP : ∀ i, (P i).natDegree ≤ e) (hx : x.natDegree ≤ e + H.natDegree)
    (hI : asQ x ∈ Ideal.span (Set.range (fun j => asQ (P j)))) :
    ∃ c : Idx ι e H.natDegree → ℚ,
      asQ x = ∑ j, C (c j) * asQ (column H P e H.natDegree j) := by
  have hdeg (f : ℤ[X]) : (asQ f).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective) f
  have hq : asQ H ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hH
  obtain ⟨b, r, hb, hr, h⟩ := division hq (fun j => (hdeg _).le.trans (hP j))
    (by simpa only [hdeg] using hx) hI
  refine ⟨Sum.elim (fun j => b.coeff j.val) (fun jk => (r jk.1).coeff jk.2.val), ?_⟩
  rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [column, Sum.elim_inl, Sum.elim_inr, asQ, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X]
  apply congrArg₂ (· + ·)
  · symm
    exact shifted_expand b _ (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hb))
  · apply Finset.sum_congr rfl
    intro j _
    symm
    exact shifted_expand _ _ (by simpa only [hdeg] using hr j)

theorem column_deg (H : ℤ[X]) (P : ι → ℤ[X]) (e : ℕ) (hP : ∀ i, (P i).natDegree ≤ e)
    (j : Idx ι e H.natDegree) : (column H P e H.natDegree j).natDegree ≤ e + H.natDegree := by
  cases j with
  | inl i =>
      apply Polynomial.natDegree_mul_le.trans
      simp only [Polynomial.natDegree_X_pow]
      have := i.isLt
      omega
  | inr jk =>
      apply Polynomial.natDegree_mul_le.trans
      simp only [Polynomial.natDegree_X_pow]
      have := jk.2.isLt
      have := hP jk.1
      omega

abbrev Width (H : ℤ[X]) (e : ℕ) := e + H.natDegree + 1

def table (H : ℤ[X]) (P : ι → ℤ[X]) (e : ℕ) (j : Idx ι e H.natDegree)
    (i : Fin (Width H e)) : ℤ := (column H P e H.natDegree j).coeff i.val

def representative (H : ℤ[X]) (P : ι → ℤ[X]) (e B : ℕ) (K : Idx ι e H.natDegree → ℕ)
    (c : Rounding.Code (Width H e) B K) : ℤ[X] :=
  pack (Rounding.decode K (table H P e) c)

theorem cover (H : ℤ[X]) (P : ι → ℤ[X]) (e B : ℕ) (K : Idx ι e H.natDegree → ℕ)
    (hH : H ≠ 0) (hP : ∀ j, (P j).natDegree ≤ e) (hK : ∀ j, 0 < K j)
    (ht : ∀ j i, (table H P e j i).natAbs ≤ K j * B)
    (x : ℤ[X]) (hx : x.natDegree ≤ e + H.natDegree)
    (hI : asQ x ∈ Ideal.span (Set.range (fun j => asQ (P j)))) :
    ∃ u : Idx ι e H.natDegree → ℤ, ∃ c : Rounding.Code (Width H e) B K,
      x = (∑ j, C (u j) * column H P e H.natDegree j) + representative H P e B K c := by
  classical
  obtain ⟨a, ha⟩ := rational_shifts H P e x hH hP hx hI
  have h (i : Fin (Width H e)) :
      (x.coeff i.val : ℚ) = ∑ j, a j * (table H P e j i : ℚ) := by
    have eq := congrArg (fun f : ℚ[X] => f.coeff i.val) ha
    simpa [asQ, table, Polynomial.finsetSum_coeff, Polynomial.coeff_map] using eq
  obtain ⟨u, c, hc⟩ := Rounding.cover K hK (table H P e) ht
    (fun i : Fin (Width H e) => x.coeff i.val) a h
  refine ⟨u, c, ?_⟩
  let v := ∑ j, C (u j) * column H P e H.natDegree j
  have hv : v.natDegree ≤ e + H.natDegree := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    exact fun j _ => (Polynomial.natDegree_C_mul_le _ _).trans (column_deg H P e hP j)
  have hd : (x - v).natDegree < Width H e :=
    Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans (max_le hx hv))
  have he : x - v = representative H P e B K c := by
    rw [← pack_coeff_of_natDegree (x - v) hd]
    apply congrArg pack
    funext i
    change (x - v).coeff i.val = _
    simp only [v, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    have := hc i
    dsimp only [table] at this
    omega
  change x = v + _
  rw [← he]
  abel

/-- In the image ring, all the other columns vanish. The contribution from
the distinguished column is a multiple of H. -/
theorem cover_image {S : Type*} [CommRing S] (f : ℤ[X] →+* S)
    (H : ℤ[X]) (P : ι → ℤ[X]) (e B : ℕ) (K : Idx ι e H.natDegree → ℕ)
    (hH : H ≠ 0) (hP : ∀ j, (P j).natDegree ≤ e) (hK : ∀ j, 0 < K j)
    (ht : ∀ j i, (table H P e j i).natAbs ≤ K j * B) (hann : ∀ j, f (P j) = 0)
    (x : ℤ[X]) (hx : x.natDegree ≤ e + H.natDegree)
    (hI : asQ x ∈ Ideal.span (Set.range (fun j => asQ (P j)))) :
    ∃ a : ℤ[X], ∃ c : Rounding.Code (Width H e) B K,
      f x = f (H * a) + f (representative H P e B K c) := by
  classical
  obtain ⟨u, c, he⟩ := cover H P e B K hH hP hK ht x hx hI
  let a := ∑ j : Fin (e + 1), C (u (.inl j)) * X ^ j.val
  refine ⟨a, c, ?_⟩
  rw [he, map_add, Fintype.sum_sum_type, map_add]
  have hr : f (∑ j : ι × Fin H.natDegree, C (u (.inr j)) *
        column H P e H.natDegree (.inr j)) = 0 := by
    simp [map_sum, column, hann]
  rw [hr, add_zero]
  have hl : (∑ j : Fin (e + 1), C (u (.inl j)) * column H P e H.natDegree (.inl j)) =
      H * a := by
    simp only [a, column, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hl]

/-- The first code counts the image of a multiple of delta, the second code
counts coset representatives. This statement takes polynomial data only. -/
theorem two_covers {S : Type*} [CommRing S] {κ : Type*} [Fintype κ]
    (f : ℤ[X] →+* S) (H D : ℤ[X]) (P : ι → ℤ[X]) (F : κ → ℤ[X])
    (e b L L' : ℕ) (K : Idx ι e H.natDegree → ℕ) (K' : Idx κ b D.natDegree → ℕ)
    (hH : H ≠ 0) (hD : D ≠ 0) (dP : ∀ j, (P j).natDegree ≤ e)
    (dF : ∀ j, (F j).natDegree ≤ b) (hK : ∀ j, 0 < K j) (hK' : ∀ j, 0 < K' j)
    (tP : ∀ j i, (table H P e j i).natAbs ≤ K j * L)
    (tF : ∀ j i, (table D F b j i).natAbs ≤ K' j * L')
    (fH : f H = 0) (fP : ∀ j, f (P j) = 0) (fF : ∀ j, f (F j) = 0)
    (hunit : Ideal.span (Set.range (fun j => asQ (F j))) = ⊤)
    (hrep : ∀ p : ℤ[X], ∃ q : ℤ[X], q.natDegree ≤ b + D.natDegree ∧ f p = f q)
    (hcomp : ∀ a : ℤ[X], ∃ y : ℤ[X], y.natDegree ≤ e + H.natDegree ∧
      asQ y ∈ Ideal.span (Set.range (fun j => asQ (P j))) ∧ f (D * a) = f y) :
    Nat.card (Set.range f) ≤
      Nat.card (Rounding.Code (Width H e) L K) * Nat.card (Rounding.Code (Width D b) L' K') := by
  classical
  let decodePair : Rounding.Code (Width H e) L K × Rounding.Code (Width D b) L' K' →
        Set.range f := fun c =>
    ⟨f (representative H P e L K c.1 + representative D F b L' K' c.2), _, rfl⟩
  have hsurj : Function.Surjective decodePair := by
    rintro ⟨_, p, rfl⟩
    obtain ⟨q, hq, hp⟩ := hrep p
    obtain ⟨a, cy, hcy⟩ := cover_image f D F b L' K' hD dF hK' tF fF q hq (by rw [hunit]; trivial)
    obtain ⟨y, hy, hI, ha⟩ := hcomp a
    obtain ⟨w, cx, hcx⟩ := cover_image f H P e L K hH dP hK tP fP y hy hI
    refine ⟨(cx, cy), Subtype.ext ?_⟩
    change f (_ + _) = f p
    rw [map_add, hp, hcy, ha, hcx, map_mul, fH, zero_mul, zero_add]
  simpa only [Nat.card_prod] using Nat.card_le_card_of_surjective decodePair hsurj

end

end ThreeShiftedPowers.Shifts

/-!
# Degree and length of the interpolation equations

The two numerical slopes in Bound a b are a bound on degree and a base-two
exponential bound on the sum of absolute coefficients. Fixed powers of n+2
are recorded by the existential constant.
-/

open Polynomial
open scoped BigOperators

namespace ThreeShiftedPowers.Height

noncomputable section

def coeffSum (p : ℤ[X]) : ℕ := ∑ i ∈ p.support, (p.coeff i).natAbs

theorem coeff_le_sum (p : ℤ[X]) (i : ℕ) : (p.coeff i).natAbs ≤ coeffSum p := by
  by_cases h : i ∈ p.support
  · exact Finset.single_le_sum (fun j _ => Nat.zero_le (p.coeff j).natAbs) h
  · simp [Polynomial.notMem_support_iff.mp h]

private theorem sum_on (p : ℤ[X]) (s : Finset ℕ) (h : p.support ⊆ s) :
    coeffSum p = ∑ i ∈ s, (p.coeff i).natAbs := by
  exact Finset.sum_subset h fun i _ hi => by simp [Polynomial.notMem_support_iff.mp hi]

@[simp] theorem coeffSum_zero : coeffSum 0 = 0 := by simp [coeffSum]

@[simp] theorem coeffSum_monomial (j : ℕ) (a : ℤ) : coeffSum (monomial j a) = a.natAbs := by
  by_cases h : a = 0
  · simp [h]
  · simp [coeffSum, Polynomial.support_monomial j h, Polynomial.coeff_monomial]

@[simp] theorem coeffSum_one : coeffSum 1 = 1 := by
  simpa only [Polynomial.monomial_zero_left, map_one, Int.natAbs_one] using coeffSum_monomial 0 1

@[simp] theorem coeffSum_X : coeffSum X = 1 := by
  simpa [Polynomial.X] using coeffSum_monomial 1 1

theorem coeffSum_add (p q : ℤ[X]) : coeffSum (p + q) ≤ coeffSum p + coeffSum q := by
  let s := p.support ∪ q.support
  rw [sum_on p s Finset.subset_union_left, sum_on q s Finset.subset_union_right,
    sum_on (p+q) s (Polynomial.support_add (p := p) (q := q)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact Int.natAbs_add_le _ _

@[simp] theorem coeffSum_neg (p : ℤ[X]) : coeffSum (-p) = coeffSum p := by simp [coeffSum]

theorem coeffSum_sum {ι : Type*} (s : Finset ι) (p : ι → ℤ[X]) :
    coeffSum (∑ i ∈ s, p i) ≤ ∑ i ∈ s, coeffSum (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (coeffSum_add _ _).trans (Nat.add_le_add_left ih _)

theorem coeffSum_mul (p q : ℤ[X]) : coeffSum (p*q) ≤ coeffSum p * coeffSum q := by
  classical
  have expand (f : ℤ[X]) : f = ∑ i ∈ f.support, monomial i (f.coeff i) := f.sum_monomial_eq.symm
  calc
    coeffSum (p*q) = coeffSum (∑ i ∈ p.support, ∑ j ∈ q.support,
        monomial (i+j) (p.coeff i * q.coeff j)) := by
      congr 1
      calc
        p*q = (∑ i ∈ p.support, monomial i (p.coeff i)) *
              (∑ j ∈ q.support, monomial j (q.coeff j)) := congrArg₂ (· * ·) (expand p) (expand q)
        _ = _ := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
      apply (coeffSum_sum _ _).trans
      apply Finset.sum_le_sum
      intro i _
      simpa only [coeffSum_monomial, Int.natAbs_mul] using
        (coeffSum_sum q.support (fun j => monomial (i+j) (p.coeff i * q.coeff j)))
    _ = _ := by
      rw [coeffSum, coeffSum, Finset.sum_mul]
      simp only [Finset.mul_sum]

theorem coeffSum_pow (p : ℤ[X]) (k : ℕ) : coeffSum (p ^ k) ≤ coeffSum p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ]; exact (coeffSum_mul _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeffSum_nat_mul (k : ℕ) (p : ℤ[X]) : coeffSum ((k : ℤ[X]) * p) = k * coeffSum p := by
  by_cases hk : k = 0
  · simp [hk]
  · have hs : ((k : ℤ[X]) * p).support = p.support := by
      ext i
      simp [Polynomial.mem_support_iff, Polynomial.coeff_natCast_mul, hk]
    simp [coeffSum, hs, Polynomial.coeff_natCast_mul, Int.natAbs_mul, Finset.mul_sum]

def Bound (a b : ℕ) (p : ℕ → ℤ[X]) : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, k ≤ n → (p n).natDegree ≤ a*n+k ∧
      coeffSum (p n) ≤ (n+2)^k * 2^(b*n)

abbrev Slow := Bound 0 0

private theorem budget_mono {k l b c n : ℕ} (h : k ≤ l) (h' : b ≤ c) :
    (n+2)^k * 2^(b*n) ≤ (n+2)^l * 2^(c*n) :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n h'))

theorem Bound.mono {a b a' b' : ℕ} {p : ℕ → ℤ[X]} (hp : Bound a b p)
    (ha : a ≤ a') (hb : b ≤ b') : Bound a' b' p := by
  obtain ⟨k, hk⟩ := hp
  exact ⟨k, fun n hn => ⟨(hk n hn).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _),
    (hk n hn).2.trans (budget_mono le_rfl hb)⟩⟩

theorem constant (p : ℤ[X]) : Slow (fun _ => p) := by
  let k := p.natDegree + coeffSum p + 1
  refine ⟨k, fun n hn => ?_⟩
  have h₁ : 1 ≤ k := by dsimp [k]; omega
  have h : n+2 ≤ (n+2)^k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n+2) h₁
  simp only [zero_mul, zero_add, pow_zero, mul_one]
  exact ⟨by dsimp [k]; omega, le_trans (by dsimp [k] at hn; omega) h⟩

theorem parameter : Slow (fun n => (n : ℤ[X])) := by
  refine ⟨1, fun n _ => ?_⟩
  have h : coeffSum (n : ℤ[X]) = n := by simpa using coeffSum_nat_mul n 1
  simp [h]

theorem Bound.neg {a b} {p : ℕ → ℤ[X]} (h : Bound a b p) : Bound a b (fun n => -p n) := by
  simpa [Bound] using h

theorem Bound.add {a b} {p q : ℕ → ℤ[X]} (hp : Bound a b p) (hq : Bound a b q) :
    Bound a b (fun n => p n + q n) := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨l, hl⟩ := hq
  let s := max k l
  refine ⟨s+1, fun n hn => ?_⟩
  have h₁ := hk n (by dsimp [s] at hn; omega)
  have h₂ := hl n (by dsimp [s] at hn; omega)
  have hp' := h₁.2.trans (budget_mono (Nat.le_max_left k l) (le_refl b))
  have hq' := h₂.2.trans (budget_mono (Nat.le_max_right k l) (le_refl b))
  refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le (by dsimp [s]; omega) (by dsimp [s]; omega)), ?_⟩
  apply (coeffSum_add _ _).trans
  apply (Nat.add_le_add hp' hq').trans
  change (n+2)^s * 2^(b*n) + (n+2)^s * 2^(b*n) ≤ _
  rw [pow_succ]
  nlinarith only [Nat.zero_le (n * ((n+2)^s * 2^(b*n)))]

theorem Bound.mul {a b c d} {p q : ℕ → ℤ[X]} (hp : Bound a b p) (hq : Bound c d q) :
    Bound (a+c) (b+d) (fun n => p n * q n) := by
  obtain ⟨k, hk⟩ := hp
  obtain ⟨l, hl⟩ := hq
  refine ⟨k+l, fun n hn => ?_⟩
  have h₁ := hk n (by omega)
  have h₂ := hl n (by omega)
  refine ⟨Polynomial.natDegree_mul_le.trans ?_, (coeffSum_mul _ _).trans ((Nat.mul_le_mul h₁.2 h₂.2).trans_eq ?_)⟩
  · nlinarith only [h₁.1, h₂.1]
  · rw [Nat.add_mul, pow_add, pow_add]
    ring

theorem Bound.pow {a b} {p : ℕ → ℤ[X]} (h : Bound a b p) (k : ℕ) :
    Bound (a*k) (b*k) (fun n => p n ^ k) := by
  induction k with
  | zero => simpa using constant 1
  | succ k ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

theorem sum {ι : Type*} (s : Finset ι) {a b : ℕ} (p : ι → ℕ → ℤ[X])
    (h : ∀ i ∈ s, Bound a b (p i)) : Bound a b (fun n => ∑ i ∈ s, p i n) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simpa using (constant 0).mono (Nat.zero_le a) (Nat.zero_le b)
  | @insert i s hi ih =>
      intro h
      simpa only [Finset.sum_insert hi] using (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem product {ι : Type*} (s : Finset ι) (p : ι → ℕ → ℤ[X])
    (h : ∀ i ∈ s, Slow (p i)) : Slow (fun n => ∏ i ∈ s, p i n) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simpa using constant 1
  | @insert i s hi ih =>
      intro h
      simpa only [Finset.prod_insert hi, Nat.zero_add] using
        (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem uniform {ι : Type*} [Fintype ι] {a b : ℕ} (p : ι → ℕ → ℤ[X])
    (h : ∀ i, Bound a b (p i)) :
    ∃ k : ℕ, ∀ n, k ≤ n → ∀ i, (p i n).natDegree ≤ a*n+k ∧
      coeffSum (p i n) ≤ (n+2)^k * 2^(b*n) := by
  classical
  choose k hk using h
  let K := Finset.univ.sup k
  have hle (i : ι) : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
  exact ⟨K, fun n hn i => ⟨(hk i n ((hle i).trans hn)).1.trans (Nat.add_le_add_left (hle i) _),
    (hk i n ((hle i).trans hn)).2.trans (budget_mono (hle i) le_rfl)⟩⟩

theorem eval_parameter (P : (ℤ[X])[X]) : Slow (fun n => P.eval (n : ℤ[X])) := by
  have h := sum P.support (a := 0) (b := 0)
    (fun j n => P.coeff j * (n : ℤ[X])^j) (fun j _ => by
      simpa using (constant (P.coeff j)).mul (parameter.pow j))
  simpa only [Polynomial.eval_eq_sum, Polynomial.sum] using h

theorem fixed_jet (b : (ℤ[X])[X]) (hb : b.coeff 0 = 1) (j : ℕ) :
    Slow (fun n => (b ^ n).coeff j) := by
  let W := b.divX
  have hf : X * W + 1 = b := by simpa [W, hb] using Polynomial.X_mul_divX_add b
  let p := JetDeterminant.entry W j
  obtain ⟨k, hk⟩ := eval_parameter p
  refine ⟨k+j, fun n hn => ?_⟩
  have h := hk n (by omega)
  have he : p.eval (n : ℤ[X]) = (j.factorial : ℤ[X]) * (b ^ n).coeff j := by
    dsimp only [p]
    rw [JetDeterminant.entry_eval W (by omega : j ≤ n), hf]
  have hpos := Nat.factorial_pos j
  have hd : (p.eval (n : ℤ[X])).natDegree = ((b ^ n).coeff j).natDegree := by
    by_cases hz : (b ^ n).coeff j = 0
    · simp [he, hz]
    · rw [he, Polynomial.natDegree_mul (by exact_mod_cast hpos.ne') hz]
      simp
  dsimp only at h
  rw [he, coeffSum_nat_mul] at h
  have hs : coeffSum ((b ^ n).coeff j) ≤ j.factorial * coeffSum ((b ^ n).coeff j) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (coeffSum ((b^n).coeff j))
      (show 1 ≤ j.factorial from hpos)
  refine ⟨?_, hs.trans (h.2.trans (budget_mono (by omega : k ≤ k+j) le_rfl))⟩
  have h' := (hk n (by omega)).1
  dsimp only at h'
  rw [hd] at h'
  dsimp only
  omega

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ → Matrix ι ι ℤ[X])
    (h : ∀ i j, Slow (fun n => M n i j)) : Slow (fun n => (M n).det) := by
  classical
  simp only [Matrix.det_apply']
  apply sum
  intro σ _
  simpa using (constant (((Equiv.Perm.sign σ : ℤ) : ℤ[X]))).mul
    (product Finset.univ (fun j n => M n (σ j) j) (fun j _ => h _ _))

theorem adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ → Matrix ι ι ℤ[X])
    (h : ∀ i j, Slow (fun n => M n i j)) (i j : ι) :
    Slow (fun n => (M n).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply det
  intro k l
  by_cases he : k = j
  · subst k
    simpa using constant ((Pi.single i 1 : ι → ℤ[X]) l)
  · simpa [Matrix.updateRow_ne he] using h k l

theorem shifted_pow (p : ℤ[X]) (a b : ℕ) (hd : p.natDegree ≤ a)
    (hs : coeffSum p ≤ 2^b) : Bound a b (fun n => p^n) := by
  refine ⟨0, fun n _ => ⟨?_, ?_⟩⟩
  · simp only [Nat.add_zero]
    exact Polynomial.natDegree_pow_le.trans (by nlinarith only [Nat.mul_le_mul_left n hd])
  · simp only [pow_zero, one_mul]
    exact (coeffSum_pow p n).trans ((Nat.pow_le_pow_left hs n).trans_eq (pow_mul _ _ _).symm)

end

end ThreeShiftedPowers.Height

open Polynomial
open scoped BigOperators

namespace ThreeShiftedPowers.Trunc

noncomputable section

abbrev Tr (R : Type*) [CommRing R] (d : ℕ) := AdjoinRoot ((X : R[X]) ^ d)
abbrev mk {R : Type*} [CommRing R] (d : ℕ) := AdjoinRoot.mk ((X : R[X]) ^ d)
abbrev root (R : Type*) [CommRing R] (d : ℕ) := AdjoinRoot.root ((X : R[X]) ^ d)

variable {R : Type*} [CommRing R]

theorem root_pow (d : ℕ) : (root R d)^d = 0 := by
  change (mk d X)^d = 0
  rw [← map_pow]
  exact AdjoinRoot.mk_self

theorem mk_eq (d : ℕ) (p q : R[X]) :
    mk d p = mk d q ↔ ∀ i : Fin d, p.coeff i.val = q.coeff i.val := by
  rw [AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h i
    exact sub_eq_zero.mp (by simpa only [Polynomial.coeff_sub] using h i.val i.isLt)
  · intro h k hk
    simpa only [Polynomial.coeff_sub] using sub_eq_zero.mpr (h ⟨k,hk⟩)

def low (d : ℕ) (x : Tr R d) (i : Fin d) : R :=
  (Classical.choose (AdjoinRoot.mk_surjective x)).coeff i.val

@[simp] theorem low_mk (d : ℕ) (p : R[X]) (i : Fin d) :
    low d (mk d p) i = p.coeff i.val :=
  (mk_eq d _ _).mp (Classical.choose_spec (AdjoinRoot.mk_surjective (mk d p))) i

theorem low_ext {d : ℕ} {a b : Tr R d} (h : ∀ i, low d a i = low d b i) : a = b := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
  exact (mk_eq d _ _).mpr (by simpa using h)

@[simp] theorem coeff_pack {d : ℕ} (a : Fin d → R) (i : Fin d) :
    (Shifts.pack a).coeff i.val = a i := by
  classical
  simp [Shifts.pack, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_eq_val]

def coord (R : Type*) [CommRing R] (d : ℕ) : Tr R d ≃ₗ[R] (Fin d → R) where
  toFun := low d
  invFun v := mk d (Shifts.pack v)
  left_inv x := low_ext (fun i => by simp)
  right_inv v := funext (fun i => by simp)
  map_add' x y := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
    funext i
    change low d (mk d p + mk d q) i = low d (mk d p) i + low d (mk d q) i
    rw [← map_add, low_mk, low_mk, low_mk, Polynomial.coeff_add]
  map_smul' a x := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    funext i
    change low d (a • mk d p) i = a • low d (mk d p) i
    rw [Algebra.smul_def, smul_eq_mul]
    change low d (mk d (C a) * mk d p) i = _
    rw [← map_mul, low_mk, low_mk, Polynomial.coeff_C_mul]

@[simp] theorem coord_mk (d : ℕ) (p : R[X]) (i : Fin d) :
    coord R d (mk d p) i = p.coeff i.val := low_mk d p i

theorem expansion (d : ℕ) (w : Tr R d) :
    w = mk d (Shifts.pack (coord R d w)) := ((coord R d).symm_apply_apply w).symm

def lift {S : Type*} [CommRing S] (f : R →+* S) (z : S) {d : ℕ} (hz : z^d = 0) :
    Tr R d →+* S := AdjoinRoot.lift f z (by simpa using hz)

theorem lift_eq {S : Type*} [CommRing S] (f : R →+* S) (z : S) {d : ℕ} (hz : z^d = 0)
    (w : Tr R d) : lift f z hz w =
        Interpolation.evaluate f (fun i : Fin d => z^i.val) (coord R d w) := by
  conv_lhs => rw [expansion d w]
  simp [lift, Shifts.pack, Interpolation.evaluate, Polynomial.eval₂_finsetSum]

theorem lift_scalar {S : Type*} [CommRing S] (f : R →+* S) (z : S) {d : ℕ} (hz : z^d = 0)
    (v : R) : lift f z hz (algebraMap R (Tr R d) v) = f v := by
  simp [lift]

theorem nil_of_const_one {d : ℕ} (p : R[X]) (hp : p.coeff 0 = 1) :
    (mk d p - 1)^d = 0 := by
  obtain ⟨a, ha⟩ := Polynomial.X_dvd_iff.mpr (show (p-1).coeff 0 = 0 by simp [hp])
  rw [← map_one (mk d), ← map_sub, ← map_pow, ha, mul_pow, AdjoinRoot.mk_eq_zero]
  exact dvd_mul_right _ _

end

end ThreeShiftedPowers.Trunc

open Polynomial OMA.S_arxiv_2607_15741
open scoped BigOperators

namespace ThreeShiftedPowers.Grid

noncomputable section

open JetDeterminant Trunc
abbrev R := ℤ[X]
abbrev dim (m : ℕ) := m^3
abbrev Id (m : ℕ) := Fin (dim m)
abbrev J (m : ℕ) := Tr R (dim m)
abbrev S (n m : ℕ) := Tr (RingAt n) (dim m)

def center : Fin 3 → ℤ := ![0, 1, -1]
def lin (i : Fin 3) : R := X - (center i : R)
def U : R := X * (X-1) * (X+1)
def q : Fin 3 → R := ![X^2-1, X*(X+1), X*(X-1)]
def u (n : ℕ) (i : Fin 3) := lin i ^ n
def rel (n : ℕ) (i : Fin 3) := u n i - 1
def gbase (m : ℕ) (i : Fin 3) := geomBase (q i) (dim m)
def base (m : ℕ) (j : Id m) := gridBase (dim m) (gridEquiv m j)
def G (m n : ℕ) (j : Id m) : J m := mk (dim m) ((base m j)^n)
def g (m n : ℕ) (i : Fin 3) : J m := mk (dim m) ((gbase m i)^n)
def M (m n : ℕ) : Matrix (Id m) (Id m) R :=
  Matrix.of fun k j => ((base m j)^n).coeff k.val

def ugr (m n : ℕ) (j : Id m) : R :=
  let a := gridEquiv m j
  (u n 0)^a.1.val * (u n 1)^a.2.1.val * (u n 2)^a.2.2.val

def δ (m n : ℕ) := (M m n).det
def L (m n : ℕ) : J m →ₗ[R] R := Interpolation.functional (coord R (dim m)) (M m n) (ugr m n)
def P (m n : ℕ) (j : Fin 3 × Id m) : R :=
  L m n ((algebraMap R (J m) (u n j.1) - g m n j.1) * G m n j.2)
abbrev QI (m n : ℕ) := Ideal.span (Set.range (fun j => Shifts.asQ (P m n j)))
abbrev f (m n : ℕ) := TaylorRange.truncated (TaylorRange.rootClass n) (dim m)
abbrev τ (m n : ℕ) : S n m := algebraMap (RingAt n) (S n m) (TaylorRange.rootClass n)
abbrev s (m n : ℕ) : S n m := root (RingAt n) (dim m)

theorem rel_mem (n : ℕ) (i : Fin 3) : rel n i ∈ powerRelations n := by
  fin_cases i
  · simpa [rel,u,lin,center] using ThreeShiftedPowers.Reduction.mem_one n
  · simpa [rel,u,lin,center] using ThreeShiftedPowers.Reduction.mem_three n
  · simpa [rel,u,lin,center] using ThreeShiftedPowers.Reduction.mem_two n

theorem rel_power_top {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Ideal.span (Set.range (fun i => Shifts.asQ ((rel n i)^d))) = ⊤ := by
  classical
  have he : Set.range (fun i => Shifts.asQ (rel n i)) =
      ({X^n-1, (X+1)^n-1, (X-1)^n-1} : Set ℚ[X]) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [Shifts.asQ, rel,u,lin,center]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl|rfl|rfl)
      · exact ⟨0, by simp [Shifts.asQ, rel,u,lin,center]⟩
      · exact ⟨2, by simp [Shifts.asQ, rel,u,lin,center]⟩
      · exact ⟨1, by simp [Shifts.asQ, rel,u,lin,center]⟩
  by_contra h
  obtain ⟨I,hmax,hle⟩ := Ideal.exists_le_maximal _ h
  have hs : Ideal.span (Set.range (fun i => Shifts.asQ (rel n i))) ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply hmax.isPrime.mem_of_pow_mem d
    simpa [Shifts.asQ] using hle (Ideal.subset_span (Set.mem_range_self i))
  rw [he, ThreeShiftedPowers.Reduction.span_rat_eq_top hn] at hs
  exact hmax.ne_top (top_unique hs)

theorem eq_col (m n : ℕ) (j : Id m) : coord R (dim m) (G m n j) = (M m n).col j := by
  funext k
  exact coord_mk _ _ _

theorem L_column (m n : ℕ) (j : Id m) : L m n (G m n j) = δ m n * ugr m n j := by
  have h := Interpolation.functional_column (coord R (dim m)) (M m n) (ugr m n) j
  rwa [← eq_col, LinearEquiv.symm_apply_apply] at h

theorem det_eventual (m : ℕ) : ∃ k, ∀ n : ℕ, k ≤ n → δ m n ≠ 0 := by
  obtain ⟨k,hk⟩ := eventually_grid_det_ne_zero m
  refine ⟨k, fun n hn => ?_⟩
  let A := Matrix.of fun i j : Id m => ((base m i)^n).coeff j.val
  change A.transpose.det ≠ 0
  rw [Matrix.det_transpose]
  exact hk n hn

theorem delta_square_mem {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) : Shifts.asQ (δ m n ^ 2) ∈ QI m n := by
  let o : Fin m := ⟨0,by omega⟩
  let j₀ := (gridEquiv m).symm (o,o,o)
  have hc : G m n j₀ = 1 := by simp [G,base,j₀,o,gridBase]
  have hu : ugr m n j₀ = 1 := by simp [ugr,j₀,o]
  have hcol : coord R (dim m) 1 = (M m n).col j₀ := by rw [← hc]; exact eq_col _ _ _
  let φ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have each (i : Fin 3) : Shifts.asQ (δ m n ^ 2) * Shifts.asQ ((rel n i)^(dim m)) ∈ QI m n := by
    have hg : (g m n i - 1)^(dim m) = 0 := by
      apply nil_of_const_one
      change Polynomial.constantCoeff (gbase m i ^ n) = 1
      rw [map_pow]
      change (geomBase (q i) (dim m)).coeff 0 ^ n = 1
      simp [geom_zero]
    have h := Interpolation.column_relations_contain_power (coord R (dim m)) (M m n)
      (ugr m n) j₀ hcol hu (u n i) (g m n i) (dim m) hg
    have hle : Ideal.span (Set.range (fun j : Id m => L m n
        ((algebraMap R (J m) (u n i) - g m n i) *
        (coord R (dim m)).symm ((M m n).col j)))) ≤ (QI m n).comap φ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      dsimp only
      rw [← eq_col m n j, LinearEquiv.symm_apply_apply]
      exact Ideal.subset_span (Set.mem_range_self (i,j))
    have hx := hle h
    change φ ((δ m n)^2 * (rel n i) ^ dim m) ∈ QI m n at hx
    change φ (δ m n ^ 2) * φ ((rel n i) ^ dim m) ∈ QI m n
    rwa [map_mul] at hx
  obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : ℚ[X]) ∈ Ideal.span (Set.range (fun i => Shifts.asQ ((rel n i)^(dim m)))) by
      rw [rel_power_top hn]; trivial)
  suffices heq : Shifts.asQ (δ m n ^ 2) =
      ∑ i, b i * (Shifts.asQ (δ m n ^ 2) * Shifts.asQ ((rel n i)^(dim m))) by
    rw [heq]
    exact (QI m n).sum_mem fun i _ => (QI m n).mul_mem_left _ (each i)
  calc
    Shifts.asQ (δ m n ^ 2) = Shifts.asQ (δ m n ^ 2) * 1 := (mul_one _).symm
    _ = ∑ i, b i * (Shifts.asQ (δ m n ^ 2) * Shifts.asQ ((rel n i)^(dim m))) := by
      rw [← hb, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem fX (m n : ℕ) : f m n X = τ m n + s m n := by
  change mk (dim m) (Polynomial.taylor _ (X.map _)) = _
  rw [Polynomial.map_X, Polynomial.taylor_X, map_add]
  exact add_comm _ _

theorem q_lin (i : Fin 3) : q i * lin i = U := by
  fin_cases i <;> simp [lin,q,center,U] <;> ring

theorem root_shift (n : ℕ) (i : Fin 3) : (TaylorRange.rootClass n - (center i : RingAt n))^n = 1 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (rel_mem n i)
  simpa only [TaylorRange.rootClass,rel,u,lin,map_sub,map_pow,map_one,map_intCast,sub_eq_zero] using h

/-- All columns, and the change of variables, use this same value of z. -/
theorem specialization {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∃ z : S n m, ∃ hz : z^(dim m) = 0, f m n U * z = s m n ∧
        ∀ i, lift (f m n) z hz (g m n i) = f m n (u n i) := by
  let F := f m n
  let a (i : Fin 3) : S n m := τ m n - (center i : S n m)
  have ha (i : Fin 3) : (a i)^n = 1 := by
    have h := congrArg (algebraMap (RingAt n) (S n m)) (root_shift n i)
    simpa only [a, τ, map_pow, map_sub, map_intCast, map_one] using h
  have hx (i : Fin 3) : F (lin i) = a i + s m n := by
    change f m n (X - (center i : R)) = (τ m n - (center i : S n m)) + s m n
    rw [map_sub,map_intCast,fX]
    ring
  have hs := root_pow (R := RingAt n) (dim m)
  have hun (i : Fin 3) : IsUnit (F (lin i)) := by
    rw [hx]
    have hau : IsUnit (a i) := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact isUnit_iff_exists_inv.mpr ⟨(a i)^k, by simpa [hk,pow_succ,mul_comm] using ha i⟩
    exact (show IsNilpotent (s m n) from ⟨_,hs⟩).isUnit_add_left_of_commute hau (Commute.all _ _)
  have eU : U = lin 0 * lin 1 * lin 2 := by simp [U,lin,center]
  have hU : IsUnit (F U) := by rw [eU,map_mul,map_mul]; exact ((hun 0).mul (hun 1)).mul (hun 2)
  obtain ⟨z,hscale,hz⟩ := rescale_nilpotent hU (s m n) (dim m) hs
  refine ⟨z,hz,hscale,fun i => ?_⟩
  change ((gbase m i)^n).eval₂ F z = F (lin i ^ n)
  rw [Polynomial.eval₂_pow, map_pow]
  exact geom_eval_power F (q i) z (F U) (s m n) (F (lin i)) (a i) n (dim m) hz
    (by rw [← map_mul,q_lin]) hscale (by rw [hx]; abel) (ha i)

theorem G_factors (m n : ℕ) (j : Id m) :
    G m n j = (g m n 0)^(gridEquiv m j).1.val * (g m n 1)^(gridEquiv m j).2.1.val *
        (g m n 2)^(gridEquiv m j).2.2.val := by
  let a := gridEquiv m j
  let v := gbase m
  change mk (dim m) (((v 0)^a.1.val * (v 1)^a.2.1.val * (v 2)^a.2.2.val)^n) =
    (mk (dim m) ((v 0)^n))^a.1.val * (mk (dim m) ((v 1)^n))^a.2.1.val *
    (mk (dim m) ((v 2)^n))^a.2.2.val
  simp only [mul_pow,map_mul,map_pow, ← pow_mul, Nat.mul_comm n]

theorem L_eval (m n : ℕ) (z : S n m) (hz : z^(dim m) = 0)
    (hg : ∀ i, lift (f m n) z hz (g m n i) = f m n (u n i)) (w : J m) :
    f m n (L m n w) = f m n (δ m n) * lift (f m n) z hz w := by
  have hcol (j : Id m) : Interpolation.evaluate (f m n) (fun i : Id m => z^i.val)
       (fun i => M m n i j) = f m n (ugr m n j) := by
    change Interpolation.evaluate _ _ ((M m n).col j) = _
    rw [← eq_col, ← lift_eq (f m n) z hz, G_factors]
    simp only [ugr,map_mul,map_pow,hg]
  rw [lift_eq]
  exact Interpolation.adjugate_lift (f m n) _ (M m n) (ugr m n) hcol _

theorem P_zero {n : ℕ} (hn : 0 < n) (m : ℕ) (j : Fin 3 × Id m) : f m n (P m n j) = 0 := by
  obtain ⟨z,hz,_,hg⟩ := specialization hn m
  rw [P,L_eval m n z hz hg, map_mul,map_sub,lift_scalar,hg,sub_self,zero_mul,mul_zero]

end

end ThreeShiftedPowers.Grid

open Polynomial
open scoped BigOperators

namespace ThreeShiftedPowers.Grid

noncomputable section

open Height JetDeterminant Trunc

theorem u_size (i : Fin 3) : Bound 1 (if i=0 then 0 else 1) (fun n => u n i) := by
  apply shifted_pow
  · apply (Polynomial.natDegree_sub_le _ _).trans
    simp [lin]
  · have hminus : coeffSum (X-1) ≤ 2 := by
      simpa [sub_eq_add_neg] using coeffSum_add X (-1)
    have hplus : coeffSum (X+1) ≤ 2 := by simpa using coeffSum_add X 1
    fin_cases i <;> simp [lin,center,hminus,hplus]

theorem ugr_size (m : ℕ) (j : Id m) :
    Bound (3*(m-1)) (2*(m-1)) (fun n => ugr m n j) := by
  let a := gridEquiv m j
  have h₀ : Bound 1 0 (fun n => u n 0) := by simpa using u_size 0
  have h₁ : Bound 1 1 (fun n => u n 1) := by simpa using u_size 1
  have h₂ : Bound 1 1 (fun n => u n 2) := by simpa using u_size 2
  have hx := ((h₀.pow a.1.val).mul (h₁.pow a.2.1.val)).mul (h₂.pow a.2.2.val)
  have := a.1.isLt
  have := a.2.1.isLt
  have := a.2.2.isLt
  apply hx.mono <;> omega

theorem entry_size (m : ℕ) (i j : Id m) : Slow (fun n => M m n i j) :=
  fixed_jet _ (grid_start _ _).1 i.val

theorem det_size (m : ℕ) : Slow (δ m) := Height.det _ (entry_size m)

theorem cofactor_size (m : ℕ) (i j : Id m) :
    Slow (fun n => (M m n).adjugate i j) := Height.adjugate _ (entry_size m) i j

theorem cube_size (m : ℕ) : Slow (fun n => δ m n ^ 3) := by
  simpa using (det_size m).pow 3

theorem L_formula (m n : ℕ) (w : J m) :
    L m n w = ∑ j : Id m, (∑ k : Id m, (M m n).adjugate j k *
      coord R (dim m) w k) * ugr m n j := rfl

theorem L_slow_input (m : ℕ) (w : ℕ → J m)
    (hw : ∀ i, Slow (fun n => coord R (dim m) (w n) i)) :
    Bound (3*(m-1)) (2*(m-1)) (fun n => L m n (w n)) := by
  simp only [L_formula]
  apply Height.sum
  intro j _
  have inner : Slow (fun n => ∑ k : Id m, (M m n).adjugate j k *
      coord R (dim m) (w n) k) :=
    Height.sum _ _ (fun k _ => (cofactor_size m j k).mul (hw k))
  simpa only [zero_add] using inner.mul (ugr_size m j)

theorem P_formula (m n : ℕ) (i : Fin 3) (j : Id m) :
    P m n (i,j) = u n i * (δ m n * ugr m n j) -
      L m n (mk (dim m) ((gbase m i * base m j)^n)) := by
  change L m n ((algebraMap R (J m) (u n i) - g m n i) * G m n j) = _
  rw [sub_mul, map_sub, ← Algebra.smul_def]
  rw [map_smul, L_column]
  simp only [smul_eq_mul, g,G, mul_pow, map_mul]

theorem P_size (m : ℕ) (j : Fin 3 × Id m) :
    Bound (3*m) (2*m) (fun n => P m n j) := by
  rcases j with ⟨i,j⟩
  have h₁ := (u_size i).mul ((det_size m).mul (ugr_size m j))
  have h₂ := L_slow_input m (fun n => mk (dim m) ((gbase m i * base m j)^n))
    (fun k => by
      simp only [coord_mk]
      apply fixed_jet
      change ((geomBase (q i) (dim m))*(gridBase (dim m) (gridEquiv m j))).coeff 0 = 1
      rw [Polynomial.mul_coeff_zero,geom_zero,(grid_start _ _).1,one_mul])
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (gridEquiv m j).1.isLt
  have hu : (if i=0 then 0 else 1) ≤ 1 := by split <;> decide
  have h := (h₁.mono (show 1+(0+3*(m-1)) ≤ 3*m by omega)
    (show (if i=0 then 0 else 1)+(0+2*(m-1)) ≤ 2*m by omega)).add
    ((h₂.mono (by omega : 3*(m-1) ≤ 3*m) (by omega : 2*(m-1) ≤ 2*m)).neg)
  simpa only [P_formula,sub_eq_add_neg] using h

/-- This bound uses only degrees of the input coordinates. Their coefficient
lengths can be arbitrarily large. -/
theorem compressed_degree (m : ℕ) : ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ w : J m, ∀ a : ℕ,
    (∀ i, (coord R (dim m) w i).natDegree ≤ a) →
    (δ m n ^ 2 * L m n w).natDegree ≤ 3*(m-1)*n + K + a := by
  obtain ⟨kd,hd⟩ := (det_size m).pow 2
  obtain ⟨kc,hc⟩ := Height.uniform
    (fun ij : Id m × Id m => fun n => (M m n).adjugate ij.1 ij.2)
    (fun ij => cofactor_size m ij.1 ij.2)
  obtain ⟨ku,hu⟩ := Height.uniform (fun j n => ugr m n j) (ugr_size m)
  refine ⟨kd+kc+ku,fun n hn w a hw => ?_⟩
  have hd' : (δ m n^2).natDegree ≤ kd := by simpa using (hd n (by omega)).1
  have hin (j : Id m) : (∑ k : Id m, (M m n).adjugate j k * coord R (dim m) w k).natDegree ≤ kc+a := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    apply Polynomial.natDegree_mul_le.trans
    exact Nat.add_le_add (by simpa only [zero_mul, zero_add] using (hc n (by omega) (j,k)).1) (hw k)
  have hL : (L m n w).natDegree ≤ kc+a+(3*(m-1)*n+ku) := by
    rw [L_formula]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hin j) (hu n (by omega) j).1)
  exact Polynomial.natDegree_mul_le.trans (by omega)

theorem rel_degree (n d : ℕ) (i : Fin 3) : ((rel n i)^d).natDegree ≤ d*n := by
  apply Polynomial.natDegree_pow_le_of_le
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · apply Polynomial.natDegree_pow_le.trans
    have h : (lin i).natDegree ≤ 1 := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      simp
    simpa using Nat.mul_le_mul_left n h
  · simp

theorem rel_length (n d : ℕ) (i : Fin 3) : coeffSum ((rel n i)^d) ≤ 2^(d*(n+1)) := by
  have h : coeffSum (lin i) ≤ 2 := by
    have hminus : coeffSum (X-1) ≤ 2 := by simpa [sub_eq_add_neg] using coeffSum_add X (-1)
    have hplus : coeffSum (X+1) ≤ 2 := by simpa using coeffSum_add X 1
    fin_cases i <;> simp [lin,center,hminus,hplus]
  have hu := (coeffSum_pow (lin i) n).trans (Nat.pow_le_pow_left h n)
  have hrel : coeffSum (rel n i) ≤ 2^(n+1) := by
    apply (show coeffSum (rel n i) ≤ coeffSum ((lin i)^n) + 1 by
      simpa [rel,u,sub_eq_add_neg] using coeffSum_add ((lin i)^n) (-1)).trans
    rw [pow_succ]
    have : 1 ≤ (2 : ℕ)^n := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) n)
    omega
  apply (coeffSum_pow _ _).trans ((Nat.pow_le_pow_left hrel d).trans_eq ?_)
  rw [← pow_mul, Nat.mul_comm d]

end

end ThreeShiftedPowers.Grid

open Polynomial OMA.S_arxiv_2607_15741
open scoped BigOperators

namespace ThreeShiftedPowers.Grid

noncomputable section

open Trunc

/-- All coefficients in the outer variable have inner degree at most a. -/
private def Dg (a : ℕ) (p : R[X]) : Prop := ∀ j, (p.coeff j).natDegree ≤ a

private theorem Dg.mul {a b : ℕ} {p q : R[X]} (hp : Dg a p) (hq : Dg b q) :
    Dg (a+b) (p*q) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro kl _
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _))

private theorem Dg.pow {a : ℕ} {p : R[X]} (hp : Dg a p) (k : ℕ) : Dg (a*k) (p^k) := by
  induction k with
  | zero =>
      intro j
      simp only [pow_zero,Nat.mul_zero,Polynomial.coeff_one]
      split <;> simp
  | succ k ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul hp

private theorem Dg.sum {ι : Type*} (T : Finset ι) (v : ι → R[X]) (a : ℕ)
    (h : ∀ i ∈ T, Dg a (v i)) : Dg a (∑ i ∈ T, v i) := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi j

private def η : R[X] := C U * X
private def ξ : R[X] := C (X : R) - η

private theorem inner_degrees : Dg 3 ξ ∧ Dg 3 η := by
  have hU : U.natDegree ≤ 3 := by
    have hm : (X-1 : R).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hp : (X+1 : R).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by simp)
    apply Polynomial.natDegree_mul_le.trans
    have ha : ((X : R)*(X-1)).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by simp only [Polynomial.natDegree_X]; omega)
    omega
  have heta : Dg 3 η := by
    intro j
    rw [η,Polynomial.coeff_C_mul_X]
    split <;> simp_all
  refine ⟨?_,heta⟩
  intro j
  rw [ξ,Polynomial.coeff_sub]
  apply (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (heta j))
  rw [Polynomial.coeff_C]
  split <;> simp

private def wpoly {m n : ℕ} (a : Id m → Fin n → ℤ) : R[X] :=
  ∑ j : Id m, ∑ i : Fin n, C (a j i : R) * ξ ^ i.val * η ^ j.val

private theorem wpoly_degree {m n : ℕ} (a : Id m → Fin n → ℤ) : Dg (3*n+3*dim m) (wpoly a) := by
  apply Dg.sum
  intro j _
  apply Dg.sum
  intro i _
  have hC : Dg 0 (C (a j i : R)) := by
    intro k
    rw [Polynomial.coeff_C]
    split <;> simp
  have h := (hC.mul (inner_degrees.1.pow i.val)).mul (inner_degrees.2.pow j.val)
  intro k
  exact (h k).trans (by have := i.isLt; have := j.isLt; omega)

private theorem t_powers {n : ℕ} (hn : 0 < n) (x : RingAt n) :
    ∃ a : Fin n → ℤ, ∑ i, (a i : RingAt n) * (TaylorRange.rootClass n)^i.val = x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  let F : R := X^n-1
  have hmon : F.Monic := by simpa [F] using monic_X_pow_sub_C (1 : ℤ) hn.ne'
  have hdeg : F.degree = (n : WithBot ℕ) := by simpa [F] using Polynomial.degree_X_pow_sub_C hn (1 : ℤ)
  let π := Ideal.Quotient.mk (powerRelations n)
  have hc (z : ℤ) : π (C z) = (z : RingAt n) := by
    have e : (C z : R) = z := by simpa using (map_intCast (C : ℤ →+* R) z)
    rw [e,map_intCast]
  have hF : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (ThreeShiftedPowers.Reduction.mem_one n)
  refine ⟨fun i => (p %ₘ F).coeff i.val, ?_⟩
  calc
    _ = π (∑ i : Fin n, monomial i.val ((p %ₘ F).coeff i.val)) := by
      simp only [map_sum, ← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc] <;> rfl
    _ = π p := by
      rw [Polynomial.sum_modByMonic_coeff hmon hdeg.le, Polynomial.modByMonic_eq_sub_mul_div,
        map_sub,map_mul,hF,zero_mul,sub_zero]

private theorem basis_expansion {n : ℕ} (hn : 0 < n) (m : ℕ) (x : S n m) :
    ∃ a : Id m → Fin n → ℤ,
      x = ∑ j : Id m, ∑ i : Fin n, (a j i : S n m) * (τ m n)^i.val * (s m n)^j.val := by
  choose a ha using fun j : Id m => t_powers hn (coord (RingAt n) (dim m) x j)
  refine ⟨a,?_⟩
  conv_lhs => rw [Trunc.expansion (dim m) x]
  simp only [Shifts.pack, map_sum, ← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
  apply Finset.sum_congr rfl
  intro j _
  change algebraMap (RingAt n) (S n m) (coord (RingAt n) (dim m) x j) * (s m n)^j.val = _
  rw [← ha j, map_sum, Finset.sum_mul]
  simp only [map_mul,map_intCast,map_pow,τ]

theorem compressed_reps {m : ℕ} (hm : 2 ≤ m) : ∃ K : ℕ, ∀ n : ℕ, K ≤ n → 0 < n →
    ∀ p : R, ∃ y : R, y.natDegree ≤ 3*m*n+K ∧ Shifts.asQ y ∈ QI m n ∧
        f m n (δ m n ^ 3 * p) = f m n y := by
  obtain ⟨k,hk⟩ := compressed_degree m
  refine ⟨k+3*dim m,fun n hn hn' p => ?_⟩
  obtain ⟨z,hz,hscale,hg⟩ := specialization hn' m
  obtain ⟨a,ha⟩ := basis_expansion hn' m (f m n p)
  let w : J m := mk (dim m) (wpoly a)
  have hw : lift (f m n) z hz w = f m n p := by
    let E := Polynomial.eval₂RingHom (f m n) z
    have hη : E η = s m n := by simpa [E,η,Polynomial.eval₂_mul] using hscale
    have hξ : E ξ = τ m n := by
      change E (C X - η) = _
      rw [map_sub,hη]
      change (C X).eval₂ (f m n) z - s m n = _
      rw [Polynomial.eval₂_C, fX]
      abel
    change E (wpoly a) = _
    rw [ha]
    simp only [wpoly,map_sum,map_mul,map_pow,hξ,hη]
    have hc (v : ℤ) : E (C (v : R)) = (v : S n m) := by
      change (C (v : R)).eval₂ (f m n) z = _
      rw [Polynomial.eval₂_C, map_intCast]
    simp only [hc]
  refine ⟨δ m n ^ 2 * L m n w,?_,?_,?_⟩
  · have h := hk n (by omega) w (3*n+3*dim m) (fun i => by
      change (coord R (dim m) (mk (dim m) (wpoly a)) i).natDegree ≤ _
      rw [coord_mk]
      exact wpoly_degree a i.val)
    have hm' : m-1+1=m := by omega
    nlinarith only [h, congrArg (fun x : ℕ => 3*x*n) hm']
  · change (Polynomial.mapRingHom (Int.castRingHom ℚ)) (_ * _) ∈ _
    rw [map_mul]
    exact (QI m n).mul_mem_right _ (delta_square_mem hm hn')
  · rw [map_mul,map_pow,map_mul,map_pow,L_eval m n z hz hg, hw]
    ring

theorem short_rep {n : ℕ} (hn : 0 < n) (m : ℕ) (p : R) :
    ∃ a : R, a.natDegree ≤ dim m*n ∧ f m n p = f m n a := by
  let F := (rel n 0)^(dim m)
  have hmon : F.Monic := by
    apply Polynomial.Monic.pow
    simpa [rel,u,lin,center] using monic_X_pow_sub_C (1 : ℤ) hn.ne'
  have hF : f m n F = 0 := TaylorRange.relation_power_mem_ker _ _ (rel_mem n 0)
  refine ⟨p %ₘ F, (Polynomial.natDegree_modByMonic_le _ hmon).trans (rel_degree _ _ _),?_⟩
  rw [Polynomial.modByMonic_eq_sub_mul_div,map_sub,map_mul,hF,zero_mul,sub_zero]

end

end ThreeShiftedPowers.Grid

open scoped BigOperators

namespace ThreeShiftedPowers.Count

/-- Absorb the cost of rounding in the two finite coefficient spaces.
D is the number of main coordinates, E the number of error coordinates, and
v counts the error columns of exponential height. -/
theorem meshes (m n d k c r t D E v : ℕ)
    (hn : 2*c+3 ≤ n+2) (hr : r ≤ c*(n+1)) (ht : t ≤ c*(n+1))
    (hD : D ≤ 6*m*n+c) (hDE : D+E ≤ c*(n+1)) (hv : v ≤ c) :
    (2*r*((n+2)^k * 2^(2*m*n))+3)^D *
      ((2^(d*(n+1)))^v * (2*t*(n+2)^k+3)^E) ≤
    (n+2)^(((k+2)*c+2*m*c+d*c)*(n+1)) * 2^(12*m^2*n^2) := by
  let baseN := n+2
  let W := 2^(2*m*n)
  have hc (z : ℕ) (hz : z ≤ c*(n+1)) : 2*z+3 ≤ baseN^2 := by
    calc
      2*z+3 ≤ (2*c+3)*(n+2) := by nlinarith only [hz,Nat.zero_le n,Nat.zero_le c]
      _ ≤ baseN^2 := by simpa [baseN,pow_two] using Nat.mul_le_mul_right (n+2) hn
  have he (z V : ℕ) (hz : z ≤ c*(n+1)) (hV : 1 ≤ V) :
      2*z*(baseN^k*V)+3 ≤ baseN^(k+2)*V := by
    have hX : 0 < baseN := Nat.succ_pos _
    have hpos : 1 ≤ baseN^k*V := Nat.mul_pos (pow_pos hX k) hV
    calc
      2*z*(baseN^k*V)+3 ≤ (2*z+3)*(baseN^k*V) := by nlinarith only [hpos]
      _ ≤ baseN^2*(baseN^k*V) := Nat.mul_le_mul_right _ (hc _ hz)
      _ = _ := by rw [pow_add]; ring
  have hW : 1 ≤ W := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) _)
  have h₁ := Nat.pow_le_pow_left (he r W hr hW) D
  have h₂ : (2*t*baseN^k+3)^E ≤ (baseN^(k+2))^E := by
    simpa only [mul_one] using Nat.pow_le_pow_left (he t 1 ht (by decide)) E
  let A := (k+2)*c
  let B := 2*m*c+d*c
  have xa : (k+2)*(D+E) ≤ A*(n+1) := by
    simpa [A,Nat.mul_assoc] using Nat.mul_le_mul_left (k+2) hDE
  have xb : (2*m*n)*D+(d*(n+1))*v ≤ B*(n+1)+12*m^2*n^2 := by
    have h₃ := Nat.mul_le_mul_left (2*m*n) hD
    have h₄ := Nat.mul_le_mul_left (d*(n+1)) hv
    dsimp [B]
    nlinarith only [h₃,h₄,Nat.zero_le (2*m*c)]
  calc
    _ ≤ (baseN^(k+2)*W)^D * ((2^(d*(n+1)))^v*(baseN^(k+2))^E) :=
      Nat.mul_le_mul h₁ (Nat.mul_le_mul_left _ h₂)
    _ = baseN^((k+2)*(D+E)) * 2^((2*m*n)*D+(d*(n+1))*v) := by
      simp only [W,Nat.mul_add,pow_add,pow_mul,mul_pow]
      ring
    _ ≤ baseN^(A*(n+1)) * 2^(B*(n+1)+12*m^2*n^2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by dsimp [baseN]; omega) xa)
        (Nat.pow_le_pow_right (by decide) xb)
    _ ≤ baseN^((A+B)*(n+1)) * 2^(12*m^2*n^2) := by
      rw [pow_add 2, Nat.add_mul A B (n+1), pow_add baseN, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by dsimp [baseN]; omega : 2 ≤ baseN) _))
    _ = _ := by simp only [baseN,A,B,Nat.add_assoc]

/-- Absorb finitely many exceptional exponents, retaining the leading
coefficient of the quadratic term. -/
theorem logs (V : ℕ → ℕ) (m : ℕ)
    (h : ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      V n ≤ (n+2)^(K*(n+1)) * 2^(12*m^2*n^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      Real.log (V n : ℝ) ≤ (12*Real.log 2)*(m : ℝ)^2*(n : ℝ)^2 +
        C*(n : ℝ)*Real.log (2*(n : ℝ)) := by
  classical
  obtain ⟨K,N,H⟩ := h
  let Y (n : ℕ) := (n : ℝ)*Real.log (2*(n : ℝ))
  have posY (n : ℕ) (hn : 0 < n) : 0 < Y n := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact mul_pos (by positivity) (Real.log_pos (by linarith))
  let C₀ := ∑ i ∈ Finset.range N, |Real.log (V i : ℝ) / Y i|
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨4*(K : ℝ)+C₀,by positivity,fun n hn => ?_⟩
  have hY := posY n hn
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := Real.log_pos (by linarith : 1 < 2*(n : ℝ))
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  change Real.log (V n : ℝ) ≤ (12*Real.log 2)*(m : ℝ)^2*(n : ℝ)^2 +
    (4*(K : ℝ)+C₀)*(n : ℝ)*Real.log (2*(n : ℝ))
  rw [mul_assoc (4*(K : ℝ)+C₀)]
  change _ ≤ _ + (4*(K : ℝ)+C₀)*Y n
  by_cases hnN : N ≤ n
  · by_cases hv : V n = 0
    · simp only [hv,Nat.cast_zero,Real.log_zero]
      positivity
    have hr : (V n : ℝ) ≤ ((n : ℝ)+2)^(K*(n+1)) * (2:ℝ)^(12*m^2*n^2) := by
      exact_mod_cast H n hnN
    have hg := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hv) hr
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hg
    push_cast at hg
    have hlog' : Real.log ((n : ℝ)+2) ≤ 2*Real.log (2*(n : ℝ)) := by
      calc
        _ ≤ Real.log ((2 * (n : ℝ))^2) :=
          Real.log_le_log (by positivity) (by nlinarith only [hp,sq_nonneg ((n : ℝ)-1)])
        _ = _ := by rw [Real.log_pow]; norm_num
    have hk : (K : ℝ)*((n : ℝ)+1)*Real.log ((n : ℝ)+2) ≤ 4*(K : ℝ)*Y n := by
      have h₁ := mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ (K : ℝ)*((n : ℝ)+1))
      have h₂ := mul_le_mul_of_nonneg_right hp
        (by positivity : 0 ≤ (K : ℝ)*Real.log (2*(n : ℝ)))
      dsimp [Y]
      nlinarith only [h₁,h₂]
    nlinarith only [hg,hk,mul_nonneg hC₀ hY.le]
  · have hsmall : |Real.log (V n : ℝ) / Y n| ≤ C₀ :=
      Finset.single_le_sum (fun i _ => abs_nonneg (Real.log (V i : ℝ) / Y i))
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hnN))
    have := (div_le_iff₀ hY).mp ((le_abs_self _).trans hsmall)
    have hmain : 0 ≤ (12*Real.log 2)*(m : ℝ)^2*(n : ℝ)^2 := by positivity
    nlinarith only [this,hmain,mul_nonneg (Nat.cast_nonneg K) hY.le]

end ThreeShiftedPowers.Count

open Polynomial OMA.S_arxiv_2607_15741
open scoped BigOperators

namespace ThreeShiftedPowers.Grid

noncomputable section

open Height Shifts

private theorem coeff_shift (p : R) (a i : ℕ) :
    ((X^a*p).coeff i).natAbs ≤ coeffSum p := by
  rw [Polynomial.coeff_X_pow_mul']
  split
  · exact coeff_le_sum _ _
  · simp

private theorem index_estimate {m : ℕ} (hm : 2 ≤ m) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.card (Set.range (f m n)) ≤ (n+2)^(K*(n+1))*2^(12*m^2*n^2) := by
  classical
  obtain ⟨kd,hd⟩ := det_eventual m
  obtain ⟨kp,hp⟩ := Height.uniform (fun j n => P m n j) (P_size m)
  obtain ⟨kg,hg⟩ := cube_size m
  obtain ⟨kw,hw⟩ := compressed_reps hm
  let k := kd+kp+kg+kw+1
  let d := dim m
  let c₁ := (1+3*d)*(3*m+k+1)
  let c₂ := d+1+3*k
  let c := c₁+c₂+6*m+d+3*k+3
  refine ⟨(k+2)*c+2*m*c+d*c, 2*c+k+3, fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  have hk : k ≤ n := by omega
  have hd' := hd n (by dsimp [k] at hk; omega)
  let V := (δ m n)^3
  let e := 3*m*n+k
  let b := d*n
  let small := (n+2)^k
  let big := 2^(d*(n+1))
  let mainL := small*2^(2*m*n)
  have s₁ : 1 ≤ small := Nat.succ_le_of_lt (pow_pos (by omega : 0 < n+2) k)
  have jnon : ∃ j, P m n j ≠ 0 := by
    by_contra! hz
    have h := delta_square_mem hm hn'
    have hzero : QI m n = ⊥ := by simp [QI,hz,asQ]
    rw [hzero,Ideal.mem_bot] at h
    exact (Polynomial.map_ne_zero_iff Int.cast_injective).mpr (pow_ne_zero 2 hd') h
  obtain ⟨j,hj⟩ := jnon
  let H := P m n j
  let h := H.natDegree
  let g := V.natDegree
  have hs (j : Fin 3 × Id m) : (P m n j).natDegree ≤ e ∧ coeffSum (P m n j) ≤ mainL := by
    have hj' := hp n (by dsimp [k] at hk; omega) j
    have : kp ≤ k := by dsimp [k]; omega
    exact ⟨hj'.1.trans (by dsimp [e]; omega),
      hj'.2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) this))⟩
  have hV : V.natDegree ≤ k ∧ coeffSum V ≤ small := by
    have hg' := hg n (by dsimp [k] at hk; omega)
    simp only [zero_mul,zero_add,pow_zero,mul_one] at hg'
    have hkg : kg ≤ k := by dsimp [k]; omega
    exact ⟨hg'.1.trans hkg, hg'.2.trans (Nat.pow_le_pow_right (by omega) hkg)⟩
  have hhe : h ≤ e := (hs j).1
  have hgk : g ≤ k := hV.1
  let K₁ (_ : Idx (Fin 3 × Id m) e h) : ℕ := 1
  let K₂ : Idx (Fin 3) b g → ℕ := Sum.elim (fun _ => 1) (fun _ => big)
  let F (i : Fin 3) := (rel n i)^d
  have tab₁ (l : Idx (Fin 3 × Id m) e h) (i : Fin (Width H e)) :
      (table H (P m n) e l i).natAbs ≤ K₁ l*mainL := by
    rw [show K₁ l=1 from rfl,one_mul]
    cases l with
    | inl a => exact (coeff_shift H _ _).trans (hs j).2
    | inr a => exact (coeff_shift (P m n a.1) _ _).trans (hs a.1).2
  have tab₂ (l : Idx (Fin 3) b g) (i : Fin (Width V b)) :
      (table V F b l i).natAbs ≤ K₂ l*small := by
    cases l with
    | inl a =>
      change ((X^a.val * V).coeff i.val).natAbs ≤ 1 * small
      rw [one_mul]
      exact (coeff_shift V _ _).trans hV.2
    | inr a =>
      apply (coeff_shift (F a.1) _ _).trans
      apply (rel_length n d a.1).trans
      simpa only [K₂,Sum.elim_inr,mul_one] using Nat.mul_le_mul_left big s₁
  have hcount := two_covers (f m n) H V (P m n) F e b mainL small K₁ K₂
    hj (pow_ne_zero _ hd') (fun j => (hs j).1) (fun i => rel_degree n d i)
    (fun _ => by decide) (fun l => by cases l <;> dsimp [K₂,big] <;> positivity) tab₁ tab₂
    (P_zero hn' m j) (P_zero hn' m)
    (fun i => TaylorRange.relation_power_mem_ker _ _ (rel_mem n i))
    (rel_power_top hn' d) (fun p => by
      obtain ⟨a,ha,he⟩ := short_rep hn' m p
      exact ⟨a,ha.trans (Nat.le_add_right _ _),he⟩) (fun p => by
      obtain ⟨y,hy,hI,he⟩ := hw n (by dsimp [k] at hk; omega) hn' p
      exact ⟨y,hy.trans (by dsimp [e,k]; omega),hI,he⟩)
  let r := e+1+(3*d)*h
  let t := b+1+3*g
  let D := e+h+1
  let E := b+g+1
  have hcodes : Nat.card (Set.range (f m n)) ≤
      (2*r*mainL+3)^D * (big^(3*g) * (2*t*small+3)^E) := by
    simpa [Rounding.card_code,K₁,K₂,Idx,Width,r,t,D,E,d,h,g,Id,dim,
      Fintype.prod_sum_type,Fintype.card_prod] using hcount
  have hcc₁ : c₁ ≤ c := by dsimp [c]; omega
  have hcc₂ : c₂ ≤ c := by dsimp [c]; omega
  have hr : r ≤ c*(n+1) := by
    have he : e+1 ≤ (3*m+k+1)*(n+1) := by dsimp [e]; nlinarith only [Nat.zero_le (k*n),Nat.zero_le m,Nat.zero_le n]
    calc
      r ≤ (1+3*d)*(e+1) := by dsimp [r]; nlinarith only [Nat.mul_le_mul_left (3*d) hhe,Nat.zero_le d]
      _ ≤ c₁*(n+1) := by simpa [c₁,Nat.mul_assoc] using Nat.mul_le_mul_left (1+3*d) he
      _ ≤ c*(n+1) := Nat.mul_le_mul_right _ hcc₁
  have ht : t ≤ c*(n+1) := by
    apply le_trans _ (Nat.mul_le_mul_right (n+1) hcc₂)
    dsimp [t,c₂,b]
    nlinarith only [hgk,Nat.zero_le (k*n),Nat.zero_le d,Nat.zero_le n]
  have hcD : D ≤ 6*m*n+c := by
    have hc : 2*k+1 ≤ c := by dsimp [c]; omega
    change e+h+1 ≤ 6*m*n+c
    change h ≤ 3*m*n+k at hhe
    dsimp [e]
    nlinarith only [hhe,hc]
  have hDE : D+E ≤ c*(n+1) := by
    have hlin : D+E ≤ (6*m+d)*n+(3*k+2) := by
      change 3*m*n+k+h+1+(d*n+g+1) ≤ _
      change h ≤ 3*m*n+k at hhe
      nlinarith only [hhe,hgk]
    have h₃ : 6*m+d ≤ c := by dsimp [c]; omega
    have h₄ : 3*k+2 ≤ c := by dsimp [c]; omega
    rw [Nat.mul_add,Nat.mul_one]
    exact hlin.trans (Nat.add_le_add (Nat.mul_le_mul_right n h₃) h₄)
  exact hcodes.trans (Count.meshes m n d k c r t D E (3*g) (by omega) hr ht hcD hDE
    (by dsimp [c]; omega))

theorem upper_bound : ThreeShiftedPowers.Reduction.H2 := by
  intro m hm
  obtain ⟨C,hC,h⟩ := Count.logs (fun n => Nat.card (Set.range (f m n))) m (index_estimate hm)
  refine ⟨C,hC,fun n hn => ?_⟩
  change Real.log (Nat.card (Set.range (TaylorRange.coefficients (TaylorRange.rootClass n) (dim m))) : ℝ) ≤ _
  rw [← TaylorRange.card_range]
  exact h n hn

end

end ThreeShiftedPowers.Grid

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_15741.main := by
  exact ThreeShiftedPowers.Reduction.main ThreeShiftedPowers.Jets.lower_bound
    ThreeShiftedPowers.Grid.upper_bound
