import OMAStatements.S_oeis_a319371
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
Proof outline. For k at least 4 the hub step (a column operation and a Laplace expansion) and the
rim step (the shift matrix S of the cycle, with (zI - S)(zI - S^T) = z(xI - C) at x = z + 1/z and
det(zI - S) = z^m - 1) give the characteristic polynomial in closed form through the Chebyshev type
polynomials U. The substitution x to ix turns U into polynomials with nonnegative coefficients, whose
supports decide every zero coefficient. The orders 1, 2, 3 are computed directly. The terms are then
1 and the numbers above 1 not congruent to 1 mod 4, and the three claims follow by counting.
-/

namespace A319371Proof

open Polynomial OMA.S_oeis_a319371
open scoped Matrix

/-! Chebyshev and Fibonacci type polynomials -/

noncomputable def U : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | (j + 2) => X * U (j + 1) - U j

noncomputable def V : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | (j + 2) => X * V (j + 1) + V j

theorem U_zero : U 0 = 1 := rfl
theorem U_one : U 1 = X := rfl
theorem U_two (j : ℕ) : U (j + 2) = X * U (j + 1) - U j := rfl
theorem V_zero : V 0 = 1 := rfl
theorem V_one : V 1 = X := rfl
theorem V_two (j : ℕ) : V (j + 2) = X * V (j + 1) + V j := rfl

theorem cassini : ∀ j, U (j + 1) ^ 2 + U j ^ 2 - X * U (j + 1) * U j = 1
  | 0 => by rw [U_one, U_zero]; ring
  | (j + 1) => by
    show U (j + 2) ^ 2 + U (j + 1) ^ 2 - X * U (j + 2) * U (j + 1) = 1
    rw [U_two]
    linear_combination cassini j

/-! The twist x to i x -/

noncomputable def tw : ℤ[X] →+* ℂ[X] :=
  (Polynomial.compRingHom (C Complex.I * X)).comp (Polynomial.mapRingHom (Int.castRingHom ℂ))

theorem tw_apply (p : ℤ[X]) : tw p = (p.map (Int.castRingHom ℂ)).comp (C Complex.I * X) := rfl

theorem tw_X : tw X = C Complex.I * X := by rw [tw_apply, Polynomial.map_X, X_comp]

theorem cI_sq : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
  rw [← C_pow, Complex.I_sq, C_neg, C_1]

theorem coeff_tw (p : ℤ[X]) (d : ℕ) : (tw p).coeff d = Complex.I ^ d * (p.coeff d : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, Int.cast_add, mul_add]
  | monomial k b =>
    rw [tw_apply, Polynomial.map_monomial, monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : d = k
    · subst h
      rw [if_pos rfl, if_pos rfl]
      simp only [eq_intCast]
      ring
    · rw [if_neg h, if_neg (Ne.symm h), Int.cast_zero, mul_zero]

theorem tw_U : ∀ j, tw (U j) = C Complex.I ^ j * (V j).map (Int.castRingHom ℂ)
  | 0 => by rw [U_zero, V_zero, map_one, Polynomial.map_one, pow_zero, one_mul]
  | 1 => by rw [U_one, V_one, tw_X, Polynomial.map_X, pow_one]
  | (j + 2) => by
    rw [U_two, V_two, map_sub, map_mul, tw_X, tw_U (j + 1), tw_U j, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X]
    linear_combination (-(C Complex.I ^ j) * (V j).map (Int.castRingHom ℂ)) * cI_sq

theorem gauss_zero (u v : ℤ) : (u : ℂ) + Complex.I * (v : ℂ) = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at h1 h2
    constructor
    · have : (u : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have : (v : ℝ) = 0 := by linarith
      exact_mod_cast this
  · rintro ⟨rfl, rfl⟩
    simp

theorem split_zero {p Q1 Q2 : ℤ[X]}
    (h : tw p = Q1.map (Int.castRingHom ℂ) + C Complex.I * Q2.map (Int.castRingHom ℂ)) (d : ℕ) :
    p.coeff d = 0 ↔ (Q1.coeff d = 0 ∧ Q2.coeff d = 0) := by
  have hc : Complex.I ^ d * (p.coeff d : ℂ) = (Q1.coeff d : ℂ) + Complex.I * (Q2.coeff d : ℂ) := by
    have := congrArg (fun q => q.coeff d) h
    simp only [coeff_tw, coeff_add, coeff_C_mul, coeff_map, eq_intCast] at this
    exact this
  rw [← gauss_zero, ← hc]
  constructor
  · intro hp
    rw [hp, Int.cast_zero, mul_zero]
  · intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (pow_ne_zero _ Complex.I_ne_zero)
    · exact_mod_cast h1

/-! Supports of products of polynomials with nonnegative coefficients -/

/-- Nonnegative coefficients, positive exactly at the degrees lo, lo+2, ..., hi. -/
def Good (p : ℤ[X]) (lo hi : ℕ) : Prop :=
  ∀ d, 0 ≤ p.coeff d ∧ (0 < p.coeff d ↔ (lo ≤ d ∧ d ≤ hi ∧ d % 2 = hi % 2))

theorem Good.zero_iff {p : ℤ[X]} {lo hi : ℕ} (h : Good p lo hi) (d : ℕ) :
    p.coeff d = 0 ↔ ¬ (lo ≤ d ∧ d ≤ hi ∧ d % 2 = hi % 2) := by
  rw [← (h d).2]
  constructor
  · intro h0
    rw [h0]
    exact lt_irrefl 0
  · intro hn
    exact le_antisymm (not_lt.mp hn) (h d).1

theorem Good.mul {p q : ℤ[X]} {lo1 hi1 lo2 hi2 : ℕ} (hp : Good p lo1 hi1) (hq : Good q lo2 hi2)
    (h1 : lo1 ≤ hi1) (h1' : lo1 % 2 = hi1 % 2) (h2 : lo2 ≤ hi2) (h2' : lo2 % 2 = hi2 % 2) :
    Good (p * q) (lo1 + lo2) (hi1 + hi2) := by
  intro d
  rw [coeff_mul]
  have hnn : ∀ x ∈ Finset.antidiagonal d, 0 ≤ p.coeff x.1 * q.coeff x.2 :=
    fun x _ => mul_nonneg (hp x.1).1 (hq x.2).1
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_pos_iff_of_nonneg hnn]
  constructor
  · rintro ⟨x, hx, hpos⟩
    rw [Finset.mem_antidiagonal] at hx
    have ha : 0 < p.coeff x.1 := lt_of_le_of_ne (hp x.1).1 (fun h => by
      rw [← h, zero_mul] at hpos
      exact lt_irrefl 0 hpos)
    have hb : 0 < q.coeff x.2 := lt_of_le_of_ne (hq x.2).1 (fun h => by
      rw [← h, mul_zero] at hpos
      exact lt_irrefl 0 hpos)
    have ha' := ((hp x.1).2).1 ha
    have hb' := ((hq x.2).2).1 hb
    omega
  · rintro ⟨hlo, hhi, hpar⟩
    rcases le_or_gt hi1 (d - lo2) with hc | hc
    · refine ⟨(hi1, d - hi1), Finset.mem_antidiagonal.mpr (by dsimp only; omega), ?_⟩
      dsimp only
      exact mul_pos ((hp _).2.2 (by omega)) ((hq _).2.2 (by omega))
    · refine ⟨(d - lo2, lo2), Finset.mem_antidiagonal.mpr (by dsimp only; omega), ?_⟩
      dsimp only
      exact mul_pos ((hp _).2.2 (by omega)) ((hq _).2.2 (by omega))

theorem good_V : ∀ j, Good (V j) (j % 2) j
  | 0 => by
    intro d
    rw [V_zero, coeff_one]
    split_ifs with h <;> omega
  | 1 => by
    intro d
    rw [V_one, coeff_X]
    split_ifs with h <;> omega
  | (j + 2) => by
    intro d
    have h1 := good_V (j + 1)
    have h0 := good_V j
    rw [V_two, coeff_add]
    rcases d with _ | e
    · rw [coeff_X_mul_zero, zero_add]
      have := h0 0
      omega
    · rw [coeff_X_mul]
      have := h1 e
      have := h0 (e + 1)
      omega

noncomputable def Tp (m : ℕ) : ℤ[X] := X ^ 3 + C ((m : ℤ) + 4) * X

theorem good_T (m : ℕ) : Good (Tp m) 1 3 := by
  intro d
  rw [Tp, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  split_ifs <;> omega

theorem coeff_T_two (m : ℕ) (W : ℤ[X]) : (Tp m * W).coeff 2 = ((m : ℤ) + 4) * W.coeff 1 := by
  rw [Tp, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul W 1,
    if_neg (show ¬ (3 ≤ 2) by norm_num), zero_add]

/-! The rim: shift matrix of the cycle on n + 3 vertices -/

def nxt (n : ℕ) (i : Fin (n + 3)) : Fin (n + 3) :=
  ⟨if i.val = n + 2 then 0 else i.val + 1, by have := i.isLt; split_ifs <;> omega⟩

def prv (n : ℕ) (i : Fin (n + 3)) : Fin (n + 3) :=
  ⟨if i.val = 0 then n + 2 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩

theorem nxt_val (n : ℕ) (i : Fin (n + 3)) :
    (nxt n i).val = if i.val = n + 2 then 0 else i.val + 1 := rfl

theorem prv_val (n : ℕ) (i : Fin (n + 3)) :
    (prv n i).val = if i.val = 0 then n + 2 else i.val - 1 := rfl

theorem nxt_inj (n : ℕ) {i j : Fin (n + 3)} (h : nxt n i = nxt n j) : i = j := by
  have h' := congrArg Fin.val h
  rw [nxt_val, nxt_val] at h'
  have := i.isLt
  have := j.isLt
  apply Fin.ext
  split_ifs at h' <;> omega

theorem eq_nxt_iff (n : ℕ) (i l : Fin (n + 3)) : i = nxt n l ↔ l = prv n i := by
  rw [Fin.ext_iff, Fin.ext_iff, nxt_val, prv_val]
  have := i.isLt
  have := l.isLt
  split_ifs <;> omega

theorem eq_nxt_val (n : ℕ) (i j : Fin (n + 3)) :
    j = nxt n i ↔ ((i.val + 1 = j.val ∧ i.val ≠ n + 2) ∨ (i.val = n + 2 ∧ j.val = 0)) := by
  rw [Fin.ext_iff, nxt_val]
  have := i.isLt
  have := j.isLt
  split_ifs <;> omega

noncomputable def Sh (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ :=
  Matrix.of fun i j => if j = nxt n i then 1 else 0

theorem Sh_apply (n : ℕ) (i j : Fin (n + 3)) : Sh n i j = if j = nxt n i then 1 else 0 := rfl

theorem Sh_row (n : ℕ) (i : Fin (n + 3)) : ∑ j, Sh n i j = 1 := by
  simp [Sh_apply]

theorem Sh_col (n : ℕ) (j : Fin (n + 3)) : ∑ i, Sh n i j = 1 := by
  simp [Sh_apply, eq_nxt_iff]

theorem Sh_mul_transpose (n : ℕ) : Sh n * (Sh n)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Sh_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  by_cases h : i = j
  · subst h
    simp
  · have h2 : ¬ nxt n i = nxt n j := fun e => h (nxt_inj n e)
    simp [h, h2]

theorem adj_succ_succ (n : ℕ) (i j : Fin (n + 3)) :
    (wheel (n + 4)).Adj i.succ j.succ ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 2) ∨
        (j.val = 0 ∧ i.val = n + 2)) := by
  simp only [wheel, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff, Fin.val_succ]
  have := i.isLt
  have := j.isLt
  omega

theorem AC_succ_succ (n : ℕ) (i j : Fin (n + 3)) :
    (wheel (n + 4)).adjMatrix ℂ i.succ j.succ = Sh n i j + Sh n j i := by
  simp only [SimpleGraph.adjMatrix_apply, Sh_apply, adj_succ_succ, eq_nxt_val]
  have := i.isLt
  have := j.isLt
  split_ifs <;> first | omega | norm_num

/-! Determinants -/

theorem hub_det (n : ℕ) (x : ℂ) :
    (x • (1 : Matrix (Fin (n + 4)) (Fin (n + 4)) ℂ) - (wheel (n + 4)).adjMatrix ℂ).det * (x - 2) =
      (x ^ 2 - 2 * x - ((n : ℂ) + 3)) *
        (x • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - (Sh n + (Sh n)ᵀ)).det := by
  set A := (wheel (n + 4)).adjMatrix ℂ with hA
  set M := x • (1 : Matrix (Fin (n + 4)) (Fin (n + 4)) ℂ) - A with hMdef
  have hMe : ∀ i j, M i j = (if i = j then x else 0) - A i j := by
    intro i j
    rw [hMdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  have hA00 : A 0 0 = 0 := by
    rw [hA]
    simp
  have hA0s : ∀ l : Fin (n + 3), A 0 l.succ = 1 := by
    intro l
    have hadj : (wheel (n + 4)).Adj 0 l.succ := by
      simp only [wheel, SimpleGraph.fromRel_adj]
      refine ⟨(Fin.succ_ne_zero l).symm, Or.inl (Or.inl ?_)⟩
      simp
    rw [hA, SimpleGraph.adjMatrix_apply, if_pos hadj]
  have hAs0 : ∀ l : Fin (n + 3), A l.succ 0 = 1 := by
    intro l
    have hadj : (wheel (n + 4)).Adj l.succ 0 := by
      simp only [wheel, SimpleGraph.fromRel_adj]
      refine ⟨Fin.succ_ne_zero l, Or.inr (Or.inl ?_)⟩
      simp
    rw [hA, SimpleGraph.adjMatrix_apply, if_pos hadj]
  have hAss : ∀ a b : Fin (n + 3), A a.succ b.succ = Sh n a b + Sh n b a := AC_succ_succ n
  set E : Matrix (Fin (n + 4)) (Fin (n + 4)) ℂ := Matrix.of fun i j =>
    if j = 0 then (if i = 0 then x - 2 else 1) else (if i = j then 1 else 0) with hEdef
  have hEe : ∀ i j, E i j = if j = 0 then (if i = 0 then x - 2 else 1) else (if i = j then 1 else 0) :=
    fun i j => rfl
  have hElow : E.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    have hj : j ≠ 0 := by
      intro h
      subst h
      exact absurd (Fin.lt_def.mp hij') (by simp)
    rw [hEe, if_neg hj, if_neg (ne_of_lt hij')]
  have hE : E.det = x - 2 := by
    rw [Matrix.det_of_isLowerTriangular E hElow, Fin.prod_univ_succ]
    simp [hEe, Fin.succ_ne_zero]
  have hcol0 : ∀ i, (M * E) i 0 = M i 0 * (x - 2) + ∑ l : Fin (n + 3), M i l.succ := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have e0 : E 0 0 = x - 2 := by
      rw [hEe]
      simp
    have e1 : ∀ l : Fin (n + 3), E l.succ 0 = 1 := by
      intro l
      rw [hEe]
      simp [Fin.succ_ne_zero]
    simp only [e0, e1, mul_one]
  have hcolS : ∀ i (b : Fin (n + 3)), (M * E) i b.succ = M i b.succ := by
    intro i b
    rw [Matrix.mul_apply]
    simp [hEe, Fin.succ_ne_zero]
  have hsum_rim : ∀ a : Fin (n + 3), ∑ b : Fin (n + 3), M a.succ b.succ = x - 2 := by
    intro a
    simp only [hMe, Fin.succ_inj, hAss]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Sh_row, Sh_col,
      if_pos (Finset.mem_univ a)]
    ring
  have hE0 : ∀ a : Fin (n + 3), (M * E) a.succ 0 = 0 := by
    intro a
    rw [hcol0, hsum_rim, hMe, hAs0, if_neg (Fin.succ_ne_zero a)]
    ring
  have h00 : (M * E) 0 0 = x ^ 2 - 2 * x - ((n : ℂ) + 3) := by
    rw [hcol0, hMe, hA00, if_pos rfl]
    have hm1 : ∀ l : Fin (n + 3), M 0 l.succ = -1 := by
      intro l
      rw [hMe, hA0s, if_neg (Fin.succ_ne_zero l).symm]
      ring
    simp only [hm1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hsub : (M * E).submatrix Fin.succ Fin.succ =
      x • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - (Sh n + (Sh n)ᵀ) := by
    ext a b
    rw [Matrix.submatrix_apply, hcolS, hMe, hAss, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    by_cases h : a = b
    · subst h
      simp
    · rw [if_neg (fun e => h (Fin.succ_injective _ e)), if_neg h]
      ring
  have hdet : (M * E).det = (x ^ 2 - 2 * x - ((n : ℂ) + 3)) *
      (x • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - (Sh n + (Sh n)ᵀ)).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hE0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fin.succAbove_zero, hsub, h00]
    simp
  have hmul := Matrix.det_mul M E
  rw [hE] at hmul
  rw [← hmul, hdet]

theorem det_shift (n : ℕ) (z : ℂ) :
    (z • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - Sh n).det = z ^ (n + 3) - 1 := by
  set A := z • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - Sh n with hAdef
  have hAe : ∀ i j, A i j = (if i = j then z else 0) - (if j = nxt n i then 1 else 0) := by
    intro i j
    rw [hAdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Sh_apply]
  have hupT : (A.submatrix Fin.succ Fin.succ).IsUpperTriangular := by
    intro a b hab
    have hab' : b < a := hab
    have hlt := Fin.lt_def.mp hab'
    have h1 : ¬ a.succ = b.succ := by
      intro h
      have h' := congrArg Fin.val h
      rw [Fin.val_succ, Fin.val_succ] at h'
      omega
    have h2 : ¬ b.succ = nxt n a.succ := by
      intro h
      have h' := congrArg Fin.val h
      rw [nxt_val, Fin.val_succ, Fin.val_succ] at h'
      have := a.isLt
      split_ifs at h' <;> omega
    rw [Matrix.submatrix_apply, hAe, if_neg h1, if_neg h2]
    ring
  have hup : (A.submatrix Fin.succ Fin.succ).det = z ^ (n + 2) := by
    rw [Matrix.det_of_isUpperTriangular hupT]
    have hd : ∀ a : Fin (n + 2), A a.succ a.succ = z := by
      intro a
      have h2 : ¬ a.succ = nxt n a.succ := by
        intro h
        have h' := congrArg Fin.val h
        rw [nxt_val, Fin.val_succ] at h'
        split_ifs at h' <;> omega
      rw [hAe, if_pos rfl, if_neg h2]
      ring
    simp only [Matrix.submatrix_apply, hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlowT : (A.submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    have hlt := Fin.lt_def.mp hab'
    have h1 : ¬ a.castSucc = b.succ := by
      intro h
      have h' := congrArg Fin.val h
      rw [Fin.val_castSucc, Fin.val_succ] at h'
      omega
    have h2 : ¬ b.succ = nxt n a.castSucc := by
      intro h
      have h' := congrArg Fin.val h
      rw [nxt_val, Fin.val_succ, Fin.val_castSucc] at h'
      have := a.isLt
      split_ifs at h' <;> omega
    rw [Matrix.submatrix_apply, hAe, if_neg h1, if_neg h2]
    ring
  have hlow : (A.submatrix Fin.castSucc Fin.succ).det = (-1) ^ (n + 2) := by
    rw [Matrix.det_of_isLowerTriangular _ hlowT]
    have hd : ∀ a : Fin (n + 2), A a.castSucc a.succ = -1 := by
      intro a
      have h1 : ¬ a.castSucc = a.succ := by
        intro h
        have h' := congrArg Fin.val h
        rw [Fin.val_castSucc, Fin.val_succ] at h'
        omega
      have h2 : a.succ = nxt n a.castSucc := by
        apply Fin.ext
        rw [nxt_val, Fin.val_succ, Fin.val_castSucc]
        have := a.isLt
        split_ifs <;> omega
      rw [hAe, if_neg h1, if_pos h2]
      ring
    simp only [Matrix.submatrix_apply, hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hA00 : A 0 0 = z := by
    have h2 : ¬ (0 : Fin (n + 3)) = nxt n 0 := by
      intro h
      have h' := congrArg Fin.val h
      rw [nxt_val, Fin.val_zero] at h'
      split_ifs at h' <;> omega
    rw [hAe, if_pos rfl, if_neg h2]
    ring
  have hAl0 : A (Fin.last (n + 1)).succ 0 = -1 := by
    have h2 : (0 : Fin (n + 3)) = nxt n (Fin.last (n + 1)).succ := by
      apply Fin.ext
      rw [nxt_val, Fin.val_succ, Fin.val_last, Fin.val_zero]
      simp
    rw [hAe, if_neg (Fin.succ_ne_zero _), if_pos h2]
    ring
  have hsa : (Fin.last (n + 1)).succ.succAbove = Fin.castSucc := by
    rw [Fin.succ_last, Fin.succAbove_last]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_single (Fin.last (n + 1))]
  · rw [Fin.succAbove_zero, hup, hsa, hlow, hA00, hAl0, Fin.val_zero, Fin.val_succ, Fin.val_last,
      pow_zero, one_mul]
    have hs : ((-1 : ℂ) ^ (n + 2)) * (-1) ^ (n + 2) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-1 : ℂ) * hs
  · intro b _ hb
    have hb' : b.val ≠ n + 1 := fun e => hb (Fin.ext (by rw [e, Fin.val_last]))
    have h2 : ¬ (0 : Fin (n + 3)) = nxt n b.succ := by
      intro h
      have h' := congrArg Fin.val h
      rw [nxt_val, Fin.val_succ, Fin.val_zero] at h'
      have := b.isLt
      split_ifs at h' <;> omega
    rw [hAe, if_neg (Fin.succ_ne_zero b), if_neg h2]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem cyc_det (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    z ^ (n + 3) * ((z + z⁻¹) • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - (Sh n + (Sh n)ᵀ)).det =
      (z ^ (n + 3) - 1) ^ 2 := by
  have key : (z • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - Sh n) * (z • 1 - (Sh n)ᵀ) =
      z • ((z + z⁻¹) • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - (Sh n + (Sh n)ᵀ)) := by
    rw [sub_mul, mul_sub, mul_sub, Sh_mul_transpose]
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, smul_sub, smul_add,
      add_smul, mul_add, mul_inv_cancel₀ hz, one_smul]
    abel
  have ht : z • (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ) - (Sh n)ᵀ = (z • 1 - Sh n)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  have := congrArg Matrix.det key
  rw [Matrix.det_mul, ht, Matrix.det_transpose, det_shift, Matrix.det_smul, Fintype.card_fin] at this
  rw [← this]
  ring

theorem charpoly_point (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    ((charPoly (n + 4)).map (Int.castRingHom ℂ)).eval (z + z⁻¹) * (z + z⁻¹ - 2) * z ^ (n + 3) =
      ((z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - ((n : ℂ) + 3)) * (z ^ (n + 3) - 1) ^ 2 := by
  have h1 : (charPoly (n + 4)).map (Int.castRingHom ℂ) = ((wheel (n + 4)).adjMatrix ℂ).charpoly := by
    rw [charPoly, ← Matrix.charpoly_map]
    congr 1
    ext i j
    simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  have hs : Matrix.scalar (Fin (n + 4)) (z + z⁻¹) =
      (z + z⁻¹) • (1 : Matrix (Fin (n + 4)) (Fin (n + 4)) ℂ) := by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [h1, Matrix.eval_charpoly, hs, hub_det, ← cyc_det n z hz]
  ring

/-! From points to polynomials -/

theorem U_eval (z : ℂ) (hz : z ≠ 0) :
    ∀ j, ((U j).map (Int.castRingHom ℂ)).eval (z + z⁻¹) * (z - z⁻¹) = z ^ (j + 1) - z⁻¹ ^ (j + 1)
  | 0 => by
    rw [U_zero, Polynomial.map_one, eval_one]
    ring
  | 1 => by
    rw [U_one, Polynomial.map_X, eval_X]
    ring
  | (j + 2) => by
    have h1 := U_eval z hz (j + 1)
    have h0 := U_eval z hz j
    have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    rw [U_two, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, eval_sub, eval_mul, eval_X]
    linear_combination (z + z⁻¹) * h1 - h0 + (z ^ (j + 1) - z⁻¹ ^ (j + 1)) * hzw

theorem pts_inj : Function.Injective (fun t : ℕ => ((t : ℂ) + 2) + ((t : ℂ) + 2)⁻¹) := by
  intro s t hst0
  have hst : ((s : ℂ) + 2) + ((s : ℂ) + 2)⁻¹ = ((t : ℂ) + 2) + ((t : ℂ) + 2)⁻¹ := hst0
  have ha : ((s : ℂ) + 2) ≠ 0 := by exact_mod_cast (show s + 2 ≠ 0 by omega)
  have hb : ((t : ℂ) + 2) ≠ 0 := by exact_mod_cast (show t + 2 ≠ 0 by omega)
  have ha' : ((s : ℂ) + 2) * ((s : ℂ) + 2)⁻¹ = 1 := mul_inv_cancel₀ ha
  have hb' : ((t : ℂ) + 2) * ((t : ℂ) + 2)⁻¹ = 1 := mul_inv_cancel₀ hb
  have key : (((s : ℂ) + 2) - ((t : ℂ) + 2)) * (((s : ℂ) + 2) * ((t : ℂ) + 2) - 1) = 0 := by
    linear_combination (((s : ℂ) + 2) * ((t : ℂ) + 2)) * hst - ((t : ℂ) + 2) * ha' +
      ((s : ℂ) + 2) * hb'
  rcases mul_eq_zero.mp key with h | h
  · have : (s : ℂ) = t := by linear_combination h
    exact_mod_cast this
  · exfalso
    have h2 : ((s : ℂ) + 2) * ((t : ℂ) + 2) = 1 := by linear_combination h
    have h3 : (s + 2) * (t + 2) = 1 := by exact_mod_cast h2
    have := Nat.eq_one_of_mul_eq_one_right h3
    omega

theorem poly_eq (p q : ℤ[X])
    (h : ∀ t : ℕ, (p.map (Int.castRingHom ℂ)).eval (((t : ℂ) + 2) + ((t : ℂ) + 2)⁻¹) =
      (q.map (Int.castRingHom ℂ)).eval (((t : ℂ) + 2) + ((t : ℂ) + 2)⁻¹)) : p = q := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) (RingHom.injective_int _)
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective pts_inj)
  rintro _ ⟨t, rfl⟩
  exact h t

theorem pt_facts (t : ℕ) :
    ((t : ℂ) + 2) ≠ 0 ∧ ((t : ℂ) + 2) + ((t : ℂ) + 2)⁻¹ - 2 ≠ 0 ∧
      ((t : ℂ) + 2) - ((t : ℂ) + 2)⁻¹ ≠ 0 := by
  have hz : ((t : ℂ) + 2) ≠ 0 := by exact_mod_cast (show t + 2 ≠ 0 by omega)
  have hzw : ((t : ℂ) + 2) * ((t : ℂ) + 2)⁻¹ = 1 := mul_inv_cancel₀ hz
  refine ⟨hz, ?_, ?_⟩
  · intro h
    have h2 : (((t : ℂ) + 2) - 1) ^ 2 = 0 := by linear_combination ((t : ℂ) + 2) * h - hzw
    have h3 : ((t : ℂ) + 2) - 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
    have h4 : ((t + 1 : ℕ) : ℂ) = 0 := by
      push_cast
      linear_combination h3
    have : t + 1 = 0 := by exact_mod_cast h4
    omega
  · intro h
    have h2 : ((t : ℂ) + 2) * ((t : ℂ) + 2) = 1 := by linear_combination ((t : ℂ) + 2) * h + hzw
    have h3 : (t + 2) * (t + 2) = 1 := by exact_mod_cast h2
    have := Nat.eq_one_of_mul_eq_one_right h3
    omega

/-! Closed forms -/

noncomputable def Hm (m : ℕ) : ℤ[X] := X ^ 3 - ((m : ℤ[X]) + 4) * X - 2 * (m : ℤ[X])

noncomputable def Lq (m : ℕ) : ℤ[X] := X ^ 2 - 2 * X - (m : ℤ[X])

theorem even_alg (j : ℕ) (z u M : ℂ) (hz : z ≠ 0)
    (hU : u * (z - z⁻¹) = z ^ (j + 1 + 1) - z⁻¹ ^ (j + 1 + 1)) :
    ((z + z⁻¹) ^ 3 - (M + 4) * (z + z⁻¹) - 2 * M) * u ^ 2 * ((z + z⁻¹ - 2) * z ^ (2 * j + 4)) =
      ((z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - M) * (z ^ (2 * j + 4) - 1) ^ 2 := by
  have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hpq : z ^ (j + 1 + 1) * z⁻¹ ^ (j + 1 + 1) = 1 := by rw [← mul_pow, hzw, one_pow]
  linear_combination ((z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - M) *
    (4 * u ^ 2 * (z ^ (j + 1 + 1)) ^ 2 * hzw +
      (z ^ (j + 1 + 1)) ^ 2 * (u * (z - z⁻¹) + (z ^ (j + 1 + 1) - z⁻¹ ^ (j + 1 + 1))) * hU -
      (2 * (z ^ (j + 1 + 1)) ^ 2 - z ^ (j + 1 + 1) * z⁻¹ ^ (j + 1 + 1) - 1) * hpq)

theorem odd_alg (j : ℕ) (z u1 u0 M : ℂ) (hz : z ≠ 0) (hz2 : z - z⁻¹ ≠ 0)
    (h1 : u1 * (z - z⁻¹) = z ^ (j + 1 + 1) - z⁻¹ ^ (j + 1 + 1))
    (h0 : u0 * (z - z⁻¹) = z ^ (j + 1) - z⁻¹ ^ (j + 1)) :
    ((z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - M) * (u1 + u0) ^ 2 * ((z + z⁻¹ - 2) * z ^ (2 * j + 3)) =
      ((z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - M) * (z ^ (2 * j + 3) - 1) ^ 2 := by
  have key : (u1 + u0) ^ 2 * ((z + z⁻¹ - 2) * z ^ (2 * j + 3)) = (z ^ (2 * j + 3) - 1) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hz2)
    calc (z - z⁻¹) ^ 2 * ((u1 + u0) ^ 2 * ((z + z⁻¹ - 2) * z ^ (2 * j + 3)))
        = (u1 * (z - z⁻¹) + u0 * (z - z⁻¹)) ^ 2 * ((z + z⁻¹ - 2) * z ^ (2 * j + 3)) := by ring
      _ = ((z ^ (j + 1 + 1) - z⁻¹ ^ (j + 1 + 1)) + (z ^ (j + 1) - z⁻¹ ^ (j + 1))) ^ 2 *
            ((z + z⁻¹ - 2) * z ^ (2 * j + 3)) := by rw [h1, h0]
      _ = (z - z⁻¹) ^ 2 * (z ^ (2 * j + 3) - 1) ^ 2 := by
        have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
        have hpq : z ^ (j + 1) * z⁻¹ ^ (j + 1) = 1 := by rw [← mul_pow, hzw, one_pow]
        rw [show z ^ (j + 1 + 1) = z * z ^ (j + 1) by ring,
          show z⁻¹ ^ (j + 1 + 1) = z⁻¹ * z⁻¹ ^ (j + 1) by ring,
          show z ^ (2 * j + 3) = (z ^ (j + 1)) ^ 2 * z by ring]
        generalize z ^ (j + 1) = p at hpq ⊢
        generalize z⁻¹ ^ (j + 1) = q at hpq ⊢
        generalize z⁻¹ = w at hzw ⊢
        linear_combination
          (q * ((z * p - w * q) + (p - q) + (z + 1) * (p - w * q)) * ((z + w - 2) * (p ^ 2 * z)) +
              ((z + 1) * (p - w * q)) ^ 2 * p ^ 2 * z * (2 - z) +
              (z ^ 2 - 1) ^ 2 * (p ^ 2 - w * p * q) ^ 2 -
              ((z ^ 2 - 1) * (p ^ 2 - w) + w * (z ^ 2 - 1) - z ^ 2 * (p ^ 2 - w) - z * (z * w - 1)) *
                ((z - w) * (p ^ 2 * z - 1) + (z ^ 2 - 1) * (p ^ 2 - w))) * hzw -
            ((z ^ 2 - 1) ^ 2 * w * ((p ^ 2 - w * p * q) + (p ^ 2 - w))) * hpq
  calc ((z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - M) * (u1 + u0) ^ 2 * ((z + z⁻¹ - 2) * z ^ (2 * j + 3))
      = ((z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - M) *
          ((u1 + u0) ^ 2 * ((z + z⁻¹ - 2) * z ^ (2 * j + 3))) := by ring
    _ = _ := by rw [key]

theorem charPoly_even (j : ℕ) : charPoly (2 * j + 1 + 4) = Hm (2 * j + 4) * U (j + 1) ^ 2 := by
  apply poly_eq
  intro t
  obtain ⟨hz, hx2, -⟩ := pt_facts t
  set z : ℂ := (t : ℂ) + 2 with hzdef
  have hχ := charpoly_point (2 * j + 1) z hz
  have hU := U_eval z hz (j + 1)
  have hF : ((Hm (2 * j + 4) * U (j + 1) ^ 2).map (Int.castRingHom ℂ)).eval (z + z⁻¹) =
      ((z + z⁻¹) ^ 3 - (((2 * j + 4 : ℕ) : ℂ) + 4) * (z + z⁻¹) - 2 * ((2 * j + 4 : ℕ) : ℂ)) *
        (((U (j + 1)).map (Int.castRingHom ℂ)).eval (z + z⁻¹)) ^ 2 := by
    simp [Hm]
  have halg := even_alg j z (((U (j + 1)).map (Int.castRingHom ℂ)).eval (z + z⁻¹))
    ((2 * j + 4 : ℕ) : ℂ) hz hU
  have hne : (z + z⁻¹ - 2) * z ^ (2 * j + 4) ≠ 0 := mul_ne_zero hx2 (pow_ne_zero _ hz)
  apply mul_right_cancel₀ hne
  rw [hF, halg, ← mul_assoc, show 2 * j + 4 = 2 * j + 1 + 3 by ring, hχ]
  push_cast <;> ring

theorem charPoly_odd0 (j : ℕ) : charPoly (2 * j + 4) = Lq (2 * j + 3) * (U (j + 1) + U j) ^ 2 := by
  apply poly_eq
  intro t
  obtain ⟨hz, hx2, hz2⟩ := pt_facts t
  set z : ℂ := (t : ℂ) + 2 with hzdef
  have hχ := charpoly_point (2 * j) z hz
  have h1 := U_eval z hz (j + 1)
  have h0 := U_eval z hz j
  have hF : ((Lq (2 * j + 3) * (U (j + 1) + U j) ^ 2).map (Int.castRingHom ℂ)).eval (z + z⁻¹) =
      ((z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - ((2 * j + 3 : ℕ) : ℂ)) *
        (((U (j + 1)).map (Int.castRingHom ℂ)).eval (z + z⁻¹) +
          ((U j).map (Int.castRingHom ℂ)).eval (z + z⁻¹)) ^ 2 := by
    simp [Lq]
  have halg := odd_alg j z _ _ ((2 * j + 3 : ℕ) : ℂ) hz hz2 h1 h0
  have hne : (z + z⁻¹ - 2) * z ^ (2 * j + 3) ≠ 0 := mul_ne_zero hx2 (pow_ne_zero _ hz)
  apply mul_right_cancel₀ hne
  rw [hF, halg, ← mul_assoc, hχ]
  push_cast <;> ring

noncomputable def Go (j : ℕ) : ℤ[X] := Lq (2 * j + 3) + Hm (2 * j + 3) * (U (j + 1) * U j)

theorem charPoly_odd (j : ℕ) : charPoly (2 * j + 4) = Go j := by
  rw [charPoly_odd0, Go, Lq, Hm]
  linear_combination (X ^ 2 - 2 * X - ((2 * j + 3 : ℕ) : ℤ[X])) * cassini j

/-! The twisted closed forms -/

noncomputable def Q1e (j : ℕ) : ℤ[X] := C (2 * ((2 * j + 4 : ℕ) : ℤ) * (-1) ^ j) * V (j + 1) ^ 2

noncomputable def Q2e (j : ℕ) : ℤ[X] := C ((-1) ^ j) * (Tp (2 * j + 4) * V (j + 1) ^ 2)

noncomputable def Q1o (j : ℕ) : ℤ[X] :=
  -(X ^ 2) - C ((2 * j + 3 : ℕ) : ℤ) + C ((-1) ^ j) * (Tp (2 * j + 3) * (V (j + 1) * V j))

noncomputable def Q2o (j : ℕ) : ℤ[X] :=
  -(C 2 * X) - C (2 * ((2 * j + 3 : ℕ) : ℤ) * (-1) ^ j) * (V (j + 1) * V j)

theorem tw_even (j : ℕ) :
    tw (Hm (2 * j + 4) * U (j + 1) ^ 2) =
      (Q1e j).map (Int.castRingHom ℂ) + C Complex.I * (Q2e j).map (Int.castRingHom ℂ) := by
  have hc : (C Complex.I ^ (j + 1) : ℂ[X]) ^ 2 = (-1) ^ (j + 1) := by
    rw [← pow_mul, mul_comm, pow_mul, cI_sq]
  simp only [Hm, Q1e, Q2e, Tp, map_mul, map_pow, map_sub, map_add, map_neg, map_one, map_ofNat,
    map_natCast, tw_X, tw_U, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
    Polynomial.map_natCast, Polynomial.map_ofNat]
  linear_combination
    (((C Complex.I * X) ^ 3 - (((2 * j + 4 : ℕ) : ℂ[X]) + 4) * (C Complex.I * X) -
        2 * ((2 * j + 4 : ℕ) : ℂ[X])) * ((V (j + 1)).map (Int.castRingHom ℂ)) ^ 2) * hc +
      (-(-1) ^ j * C Complex.I * X ^ 3 * ((V (j + 1)).map (Int.castRingHom ℂ)) ^ 2) * cI_sq

theorem tw_odd (j : ℕ) :
    tw (Go j) = (Q1o j).map (Int.castRingHom ℂ) + C Complex.I * (Q2o j).map (Int.castRingHom ℂ) := by
  have hcp : (C Complex.I ^ (j + 1) * C Complex.I ^ j : ℂ[X]) = C Complex.I * (-1) ^ j := by
    rw [← pow_add, show j + 1 + j = 2 * j + 1 by ring, pow_succ, pow_mul, cI_sq, mul_comm]
  simp only [Go, Lq, Hm, Q1o, Q2o, Tp, map_mul, map_pow, map_sub, map_add, map_neg, map_one,
    map_ofNat, map_natCast, tw_X, tw_U, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
    Polynomial.map_natCast, Polynomial.map_ofNat]
  linear_combination
    (X ^ 2 + (-1) ^ j * ((V (j + 1)).map (Int.castRingHom ℂ) * (V j).map (Int.castRingHom ℂ)) *
        ((C Complex.I ^ 2 - 1) * X ^ 3 - (((2 * j + 3 : ℕ) : ℂ[X]) + 4) * X)) * cI_sq +
      (((C Complex.I * X) ^ 3 - (((2 * j + 3 : ℕ) : ℂ[X]) + 4) * (C Complex.I * X) -
          2 * ((2 * j + 3 : ℕ) : ℂ[X])) *
        ((V (j + 1)).map (Int.castRingHom ℂ) * (V j).map (Int.castRingHom ℂ))) * hcp

/-! Zero coefficients for k at least 4 -/

theorem even_zero (j d : ℕ) :
    (charPoly (2 * j + 1 + 4)).coeff d = 0 ↔
      ((V (j + 1) ^ 2).coeff d = 0 ∧ (Tp (2 * j + 4) * V (j + 1) ^ 2).coeff d = 0) := by
  rw [charPoly_even, split_zero (tw_even j), Q1e, Q2e, coeff_C_mul, coeff_C_mul]
  have hs : ((-1 : ℤ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm : (2 * ((2 * j + 4 : ℕ) : ℤ) * (-1) ^ j) ≠ 0 := mul_ne_zero (by positivity) hs
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.mp h1).resolve_left hm, (mul_eq_zero.mp h2).resolve_left hs⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩

theorem even_facts (j d : ℕ) :
    (charPoly (2 * j + 1 + 4)).coeff d = 0 ↔
      (¬ ((j + 1) % 2 + (j + 1) % 2 ≤ d ∧ d ≤ j + 1 + (j + 1) ∧ d % 2 = (j + 1 + (j + 1)) % 2) ∧
       ¬ (1 + ((j + 1) % 2 + (j + 1) % 2) ≤ d ∧ d ≤ 3 + (j + 1 + (j + 1)) ∧
          d % 2 = (3 + (j + 1 + (j + 1))) % 2)) := by
  have hV := good_V (j + 1)
  have hV2 : Good (V (j + 1) ^ 2) ((j + 1) % 2 + (j + 1) % 2) (j + 1 + (j + 1)) := by
    rw [sq]
    exact hV.mul hV (by omega) (by omega) (by omega) (by omega)
  have hTV := (good_T (2 * j + 4)).mul hV2 (by omega) (by omega) (by omega) (by omega)
  rw [even_zero, hV2.zero_iff, hTV.zero_iff]

theorem odd_facts (j d : ℕ) (hd : d ≤ 2 * j + 4) :
    (charPoly (2 * j + 4)).coeff d = 0 ↔ d = 2 * j + 3 := by
  have hP := (good_V (j + 1)).mul (good_V j) (by omega) (by omega) (by omega) (by omega)
  have hTP := (good_T (2 * j + 3)).mul hP (by omega) (by omega) (by omega) (by omega)
  have hP1 : 0 < (V (j + 1) * V j).coeff 1 := ((hP 1).2).2 (by omega)
  have hTP2 := coeff_T_two (2 * j + 3) (V (j + 1) * V j)
  have hTP0 : (Tp (2 * j + 3) * (V (j + 1) * V j)).coeff 0 = 0 := (hTP.zero_iff 0).2 (by omega)
  have hm3 : (3 : ℤ) ≤ ((2 * j + 3 : ℕ) : ℤ) := by push_cast; omega
  have hmP : (3 : ℤ) ≤ ((2 * j + 3 : ℕ) : ℤ) * (V (j + 1) * V j).coeff 1 := by nlinarith
  have hs0 : ((-1 : ℤ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hm0 : (2 * ((2 * j + 3 : ℕ) : ℤ) * (-1) ^ j) ≠ 0 := mul_ne_zero (by positivity) hs0
  have e1 : (Q1o j).coeff d = -(if d = 2 then 1 else 0) - (if d = 0 then ((2 * j + 3 : ℕ) : ℤ) else 0) +
      (-1) ^ j * (Tp (2 * j + 3) * (V (j + 1) * V j)).coeff d := by
    rw [Q1o, coeff_add, coeff_sub, coeff_neg, coeff_X_pow, coeff_C, coeff_C_mul]
  have e2 : (Q2o j).coeff d = -(2 * (if 1 = d then 1 else 0)) -
      2 * ((2 * j + 3 : ℕ) : ℤ) * (-1) ^ j * (V (j + 1) * V j).coeff d := by
    rw [Q2o, coeff_sub, coeff_neg, coeff_C_mul, coeff_C_mul, coeff_X]
  rw [charPoly_odd, split_zero (tw_odd j), e1, e2]
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | rfl | h3
  · refine iff_of_false (fun h => ?_) (by omega)
    have h' := h.1
    rw [if_neg (show (0 : ℕ) ≠ 2 by norm_num), if_pos rfl, hTP0, mul_zero] at h'
    omega
  · refine iff_of_false (fun h => ?_) (by omega)
    have h' := h.2
    rw [if_pos rfl] at h'
    rcases neg_one_pow_eq_or ℤ j with hs | hs <;> rw [hs] at h' <;> linarith
  · refine iff_of_false (fun h => ?_) (by omega)
    have h' := h.1
    rw [if_pos rfl, if_neg (show (2 : ℕ) ≠ 0 by norm_num), hTP2] at h'
    rcases neg_one_pow_eq_or ℤ j with hs | hs <;> rw [hs] at h' <;> nlinarith
  · rw [if_neg (show d ≠ 2 by omega), if_neg (show d ≠ 0 by omega), if_neg (show ¬ (1 = d) by omega)]
    have zTP := hTP.zero_iff d
    have zP := hP.zero_iff d
    constructor
    · rintro ⟨h1, h2⟩
      have a1 : (Tp (2 * j + 3) * (V (j + 1) * V j)).coeff d = 0 := by
        have : (-1) ^ j * (Tp (2 * j + 3) * (V (j + 1) * V j)).coeff d = 0 := by
          linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left hs0
      have a2 : (V (j + 1) * V j).coeff d = 0 := by
        have : 2 * ((2 * j + 3 : ℕ) : ℤ) * (-1) ^ j * (V (j + 1) * V j).coeff d = 0 := by
          linear_combination -h2
        exact (mul_eq_zero.mp this).resolve_left hm0
      have := zTP.1 a1
      have := zP.1 a2
      omega
    · intro hd3
      have a1 : (Tp (2 * j + 3) * (V (j + 1) * V j)).coeff d = 0 := zTP.2 (by omega)
      have a2 : (V (j + 1) * V j).coeff d = 0 := zP.2 (by omega)
      rw [a1, a2]
      exact ⟨by ring, by ring⟩

/-! Small orders and the classification -/

theorem isTerm_of (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ d, d ≤ k → ((charPoly k).coeff d = 0 ↔ d = k - 1)) : IsTerm k := by
  unfold IsTerm zeroCount
  rw [Finset.card_eq_one]
  refine ⟨k - 1, ?_⟩
  ext d
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, h0⟩
    exact (h d (by omega)).1 h0
  · rintro rfl
    exact ⟨by omega, (h (k - 1) (by omega)).2 rfl⟩

theorem not_isTerm_of (k : ℕ) (hk : 2 ≤ k) (h0 : (charPoly k).coeff 0 = 0)
    (h1 : (charPoly k).coeff (k - 1) = 0) : ¬ IsTerm k := by
  unfold IsTerm zeroCount
  intro hc
  have hsub : ({0, k - 1} : Finset ℕ) ⊆
      (Finset.range (k + 1)).filter fun d => (charPoly k).coeff d = 0 := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hd with rfl | rfl
    · exact ⟨by omega, h0⟩
    · exact ⟨by omega, h1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair_eq_two_iff.mpr (by omega), hc] at this
  omega

theorem not_term_zero : ¬ IsTerm 0 := by
  unfold IsTerm zeroCount charPoly
  rw [Matrix.charpoly_isEmpty, Finset.range_one, Finset.filter_singleton]
  simp

theorem term_one : IsTerm 1 := by
  have h : (wheel 1).adjMatrix ℤ = 0 := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply, Subsingleton.elim i j]
  have hc : charPoly 1 = X := by
    rw [charPoly, h, Matrix.charpoly_zero, Fintype.card_fin, pow_one]
  apply isTerm_of 1 le_rfl
  intro d hd
  rw [hc, coeff_X]
  split_ifs <;> omega

theorem term_two : IsTerm 2 := by
  have h : (wheel 2).adjMatrix ℤ = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hc : charPoly 2 = X ^ 2 - C 1 := by
    rw [charPoly, h, Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix_apply] <;> ring
  apply isTerm_of 2 (by norm_num)
  intro d hd
  rw [hc, coeff_sub, coeff_X_pow, coeff_C]
  split_ifs <;> omega

theorem term_three : IsTerm 3 := by
  have h : (wheel 3).adjMatrix ℤ = !![0, 1, 1; 1, 0, 1; 1, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hc : charPoly 3 = X ^ 3 - C 3 * X - C 2 := by
    rw [charPoly, h, Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix_apply] <;> ring
  apply isTerm_of 3 (by norm_num)
  intro d hd
  rw [hc, coeff_sub, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  split_ifs <;> omega

abbrev rr (k : ℕ) : Prop := k = 1 ∨ (k ≠ 0 ∧ k % 4 ≠ 1)

theorem term_iff (k : ℕ) : IsTerm k ↔ rr k := by
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · exact iff_of_false not_term_zero (by decide)
    · exact iff_of_true term_one (by decide)
    · exact iff_of_true term_two (by decide)
    · exact iff_of_true term_three (by decide)
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · refine iff_of_true ?_ (by unfold rr; omega)
      apply isTerm_of _ (by omega)
      intro d hd
      rw [odd_facts j d (by omega)]
      omega
    · rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
      · refine iff_of_false ?_ (by unfold rr; omega)
        apply not_isTerm_of _ (by omega)
        · exact (even_facts (2 * t) 0).2 (by omega)
        · exact (even_facts (2 * t) _).2 (by omega)
      · refine iff_of_true ?_ (by unfold rr; omega)
        apply isTerm_of _ (by omega)
        intro d hd
        rw [even_facts]
        omega

/-! The enumeration -/

theorem a_eq_nth (n : ℕ) : a n = Nat.nth rr (n - 1) := by
  have h : IsTerm = rr := funext fun k => propext (term_iff k)
  unfold a
  rw [h]

theorem count_rr (n : ℕ) : Nat.count rr n = if n ≤ 1 then 0 else n - (n + 2) / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, ih]
    simp only [rr]
    split_ifs <;> omega

theorem nth_rr (j : ℕ) : Nat.nth rr j = if j = 0 then 1 else (4 * j + 2) / 3 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hp : rr 1 := Or.inl rfl
    have h := Nat.nth_count (p := rr) hp
    rw [count_rr] at h
    simpa using h
  · have hp : rr ((4 * j + 2) / 3) := by
      right
      omega
    have h := Nat.nth_count (p := rr) hp
    rw [count_rr, if_neg (show ¬ ((4 * j + 2) / 3 ≤ 1) by omega),
      show (4 * j + 2) / 3 - ((4 * j + 2) / 3 + 2) / 4 = j by omega] at h
    rw [if_neg (show j ≠ 0 by omega), h]

theorem count_q (n : ℕ) : Nat.count (fun j => j % 4 ≠ 1) n = n - (n + 2) / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, ih]
    split_ifs with h <;> omega

theorem nth_q (j : ℕ) : Nat.nth (fun j => j % 4 ≠ 1) j = (4 * j + 2) / 3 := by
  have hp : (fun j => j % 4 ≠ 1) ((4 * j + 2) / 3) := by
    show (4 * j + 2) / 3 % 4 ≠ 1
    omega
  have h := Nat.nth_count (p := fun j => j % 4 ≠ 1) hp
  rw [count_q, show (4 * j + 2) / 3 - ((4 * j + 2) / 3 + 2) / 4 = j by omega] at h
  exact h

theorem a_val (n : ℕ) (hn : 2 ≤ n) : a n = (4 * n - 2) / 3 := by
  rw [a_eq_nth, nth_rr, if_neg (show n - 1 ≠ 0 by omega)]
  omega

theorem a_one : a 1 = 1 := by
  rw [a_eq_nth, nth_rr]
  simp

theorem A_val (n : ℕ) (hn : 1 ≤ n) : A004772 n = (4 * n - 2) / 3 := by
  unfold A004772
  rw [nth_q]
  omega

theorem a_two : a 2 = 2 := by
  have := a_val 2 (by norm_num)
  simpa using this

theorem a_three : a 3 = 3 := by
  have := a_val 3 (by norm_num)
  simpa using this

theorem a_four : a 4 = 4 := by
  have := a_val 4 (by norm_num)
  simpa using this

theorem a_five : a 5 = 6 := by
  have := a_val 5 (by norm_num)
  simpa using this

theorem gf_mul :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
    PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) := by
  set F := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hF
  have h1 : F * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      F - F * PowerSeries.X ^ 1 - F * PowerSeries.X ^ 3 + F * PowerSeries.X ^ 4 := by ring
  have h2 : (PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) :
      PowerSeries ℚ) =
      PowerSeries.X ^ 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 5 := by ring
  rw [h1, h2]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, hF,
    PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> simp [a_one, a_two, a_three, a_four, a_five] <;> norm_num
  · have e0 := a_val n (by omega)
    have e1 := a_val (n - 1) (by omega)
    have e3 := a_val (n - 3) (by omega)
    have e4 := a_val (n - 4) (by omega)
    rw [if_neg (show ¬ (n = 0) by omega), if_pos (show 1 ≤ n by omega),
      if_neg (show ¬ (n - 1 = 0) by omega), if_pos (show 3 ≤ n by omega),
      if_neg (show ¬ (n - 3 = 0) by omega), if_pos (show 4 ≤ n by omega),
      if_neg (show ¬ (n - 4 = 0) by omega), if_neg (show ¬ (n = 1) by omega),
      if_neg (show ¬ (n = 2) by omega), if_neg (show ¬ (n = 3) by omega),
      if_neg (show ¬ (n = 5) by omega)]
    rw [e0, e1, e3, e4]
    have k1 : (4 * n - 2) / 3 = (4 * (n - 3) - 2) / 3 + 4 := by omega
    have k2 : (4 * (n - 1) - 2) / 3 = (4 * (n - 4) - 2) / 3 + 4 := by omega
    have key : (4 * n - 2) / 3 + (4 * (n - 4) - 2) / 3 =
        (4 * (n - 1) - 2) / 3 + (4 * (n - 3) - 2) / 3 := by omega
    have key' : (((4 * n - 2) / 3 : ℕ) : ℚ) + (((4 * (n - 4) - 2) / 3 : ℕ) : ℚ) =
        (((4 * (n - 1) - 2) / 3 : ℕ) : ℚ) + (((4 * (n - 3) - 2) / 3 : ℕ) : ℚ) := by
      exact_mod_cast key
    linarith

theorem final_claim :
    (∀ n : ℕ, 1 < n → a n = A004772 n) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2))⁻¹ ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4)) := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · rw [a_val n hn, A_val n (by omega)]
  · have hD : PowerSeries.constantCoeff
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2) : PowerSeries ℚ) ≠ 0 := by
      simp
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hD]
    exact gf_mul
  · rw [a_val n (by omega), a_val (n - 1) (by omega), a_val (n - 3) (by omega),
      a_val (n - 4) (by omega)]
    have k1 : (4 * n - 2) / 3 = (4 * (n - 3) - 2) / 3 + 4 := by omega
    have k2 : (4 * (n - 1) - 2) / 3 = (4 * (n - 4) - 2) / 3 + 4 := by omega
    omega

end A319371Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a319371.main := by
  exact A319371Proof.final_claim
