import OMAStatements.S_mo_220631
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Legendre minimizer and Borel's triangle

Source: https://mathoverflow.net/questions/220631/a-strange-polynomial-equality
Related derivation: https://mathoverflow.net/questions/220440/non-negative-polynomials-on-0-1-with-small-integral
Credit: @CubeJerry
Canonical Lean statement: @MMexicann

Ilya Bogdanov asked for the Borel coefficients of the normalized Legendre
combination, following Robert Israel's computations and Douglas Zare's
observation. Dan Romik suggested reducing the coefficients to a
hypergeometric summation identity. We give an elementary coefficient proof.

We expand the canonical Rodrigues formula directly. Two binomial identities
show that the normalized Borel polynomial F satisfies
F_(n+2) = F_n + (2n+5) P_(n+2), with F_0=P_0 and F_1=3P_1.
Induction on the even and odd indices gives the exact canonical parity sum.
All identities are proved over the rational numbers; no numerical tests or
external symbolic computations are assumed. No external proof code is used.
-/

open scoped BigOperators
open Polynomial Finset
open OMA.S_mo_220631

namespace MO220631Proof

def L (n i : ℕ) : ℚ :=
  (-1) ^ i * (n.choose i : ℚ) * ((2 * (n - i)).descFactorial n : ℚ) /
    ((2 : ℚ) ^ n * (n.factorial : ℚ))

set_option maxRecDepth 4000 in
lemma power_expansion (n : ℕ) :
    ((X : ℚ[X]) ^ 2 - 1) ^ n =
      ∑ i ∈ range (n + 1), C ((-1 : ℚ) ^ i * (n.choose i : ℚ)) *
        X ^ (2 * (n - i)) := by
  rw [sub_eq_add_neg, add_comm, add_pow]
  apply sum_congr rfl
  intro i hi
  simp only [← pow_mul]
  simp only [C_mul, map_pow, map_neg, map_one, map_natCast]
  ring

lemma legendre_expansion_full (n : ℕ) :
    legendre n =
      ∑ i ∈ range (n + 1), C (L n i) * X ^ (n - 2 * i) := by
  rw [legendre, power_expansion, iterate_derivative_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa only [mem_range, Nat.lt_add_one_iff] using hi
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul]
  have he : 2 * (n - i) - n = n - 2 * i := by omega
  rw [he]
  simp only [← mul_assoc, ← C_mul]
  congr 1
  unfold L
  ring

lemma L_eq_zero_of_half_lt {n i : ℕ} (hi : n / 2 < i) : L n i = 0 := by
  by_cases hin : i ≤ n
  · have h : 2 * (n - i) < n := by omega
    simp [L, Nat.descFactorial_of_lt h]
  · simp [L, Nat.choose_eq_zero_of_lt (by omega : n < i)]

lemma L_eq_choose (n i : ℕ) :
    L n i = (-1 : ℚ) ^ i * (n.choose i : ℚ) *
      ((2 * (n - i)).choose n : ℚ) / (2 : ℚ) ^ n := by
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [L, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

lemma legendre_expansion (n : ℕ) :
    legendre n =
      ∑ i ∈ range (n / 2 + 1), C (L n i) * X ^ (n - 2 * i) := by
  rw [legendre_expansion_full]
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_range] at hi ⊢
    omega
  · intro i hi hin
    have h : n / 2 < i := by simpa only [mem_range, not_lt, Nat.add_one_le_iff] using hin
    simp [L_eq_zero_of_half_lt h]


lemma choose_two_step (a n : ℕ) :
    ((n:ℚ)+1)*((n:ℚ)+2)*((a+2).choose (n+2):ℚ) =
      ((a:ℚ)+1)*((a:ℚ)+2)*(a.choose n:ℚ) := by
  have h1 : ((a:ℚ)+1)*(a.choose n:ℚ) = ((a+1).choose (n+1):ℚ)*((n:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a n
  have h2 : ((a:ℚ)+2)*((a+1).choose (n+1):ℚ) = ((a+2).choose (n+2):ℚ)*((n:ℚ)+2) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (a+1) (n+1)
  linear_combination -((a:ℚ)+2)*h1 - ((n:ℚ)+1)*h2

lemma borel_scaled (n i : ℕ) (hi : 2*i≤n) :
    (((n:ℚ)+1)*((n:ℚ)+2)/2)*borel (n-i) i =
      ((2*(n-i)+1:ℕ):ℚ)*(n.choose i:ℚ)*((2*(n-i)).choose n:ℚ) := by
  have hin : i≤n := by omega
  have hni : n-i+i=n := by omega
  have hsub : n-i-i = n-2*i := by omega
  have hle : n-2*i≤2*(n-i)+2 := by omega
  have hcomp : 2*(n-i)+2-(n-2*i)=n+2 := by omega
  have hsymm : (2*(n-i)+2).choose (n-i-i) = (2*(n-i)+2).choose (n+2) := by
    rw [hsub, ← hcomp]
    exact (Nat.choose_symm hle).symm
  have hstep := choose_two_step (2*(n-i)) n
  have hd : ((n-i:ℕ):ℚ)+1 ≠ 0 := by positivity
  unfold borel
  rw [hni,hsymm]
  push_cast at hstep ⊢
  field_simp
  nlinarith [hstep]


noncomputable def weightedSum (n : ℕ) : ℚ[X] :=
  ∑ i ∈ range (n / 2 + 1), C ((2 * (n - 2 * i) + 1 : ℕ) : ℚ) * legendre (n - 2 * i)

noncomputable def targetPoly (n : ℕ) : ℚ[X] :=
  ∑ i ∈ range (n / 2 + 1),
    C ((-1 : ℚ) ^ i * borel (n - i) i / (2 : ℚ) ^ n) * X ^ (n - 2 * i)

def normalizer (n : ℕ) : ℚ := (n + 1) * (n + 2) / 2

lemma weightedSum_zero : weightedSum 0 = legendre 0 := by
  simp [weightedSum]

lemma weightedSum_one : weightedSum 1 = C 3 * legendre 1 := by
  norm_num [weightedSum]
  left
  have he : (2 : ℚ) + 1 = 3 := by norm_num
  simpa only [C_1, he] using (map_add (C : ℚ →+* ℚ[X]) (2 : ℚ) 1).symm

lemma weightedSum_add_two (n : ℕ) :
    weightedSum (n + 2) = weightedSum n + C ((2 * n + 5 : ℕ) : ℚ) * legendre (n + 2) := by
  unfold weightedSum
  have hn : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
  rw [hn, sum_range_succ']
  congr 1
  · apply sum_congr rfl
    intro i hi
    have he : n + 2 - 2 * (i + 1) = n - 2 * i := by omega
    simp only [he]

lemma parity_telescope (F : ℕ → ℚ[X])
    (h0 : F 0 = legendre 0)
    (h1 : F 1 = C 3 * legendre 1)
    (hs : ∀ n, F (n + 2) = F n + C ((2 * n + 5 : ℕ) : ℚ) * legendre (n + 2)) :
    ∀ n, weightedSum n = F n := by
  apply Nat.twoStepInduction
  · exact weightedSum_zero.trans h0.symm
  · exact weightedSum_one.trans h1.symm
  · intro n hn _
    rw [weightedSum_add_two, hn, hs]

lemma solution_of_normalized_sum
    (h : ∀ n, weightedSum n = C (normalizer n) * targetPoly n) :
    type_of% @OMA.S_mo_220631.main := by
  intro n
  change C (2 / ((n + 1 : ℚ) * (n + 2 : ℚ))) * weightedSum n = targetPoly n
  rw [h, ← mul_assoc, ← C_mul]
  have h1 : (n + 1 : ℚ) ≠ 0 := by positivity
  have h2 : (n + 2 : ℚ) ≠ 0 := by positivity
  have he : 2 / ((n + 1 : ℚ) * (n + 2 : ℚ)) * normalizer n = 1 := by
    unfold normalizer
    field_simp
  rw [he, C_1, one_mul]


noncomputable def F (n : ℕ) : ℚ[X] :=
  ∑ i ∈ range (n / 2 + 1),
    C (((2 * (n - i) + 1 : ℕ) : ℚ) * L n i) * X ^ (n - 2 * i)

lemma F_zero : F 0 = legendre 0 := by
  rw [legendre_expansion]
  simp [F, L]

lemma F_one : F 1 = C 3 * legendre 1 := by
  rw [legendre_expansion]
  norm_num [F, L]
  have he : (2 : ℚ) + 1 = 3 := by norm_num
  simpa only [C_1, he] using (map_add (C : ℚ →+* ℚ[X]) (2 : ℚ) 1).symm

lemma F_shift_term
    (hshift : ∀ n j : ℕ, 2 * j ≤ n →
      ((2 * (n - j) + 1 : ℕ) : ℚ) * L n j = -2 * ((j : ℚ) + 1) * L (n + 2) (j + 1))
    (n j : ℕ) (hj : 2 * j ≤ n) :
    C (((2 * (n + 2 - (j + 1)) + 1 : ℕ) : ℚ) * L (n + 2) (j + 1)) *
        X ^ (n + 2 - 2 * (j + 1)) =
      C (((2 * (n - j) + 1 : ℕ) : ℚ) * L n j) * X ^ (n - 2 * j) +
        C ((2 * n + 5 : ℕ) : ℚ) *
          (C (L (n + 2) (j + 1)) * X ^ (n + 2 - 2 * (j + 1))) := by
  have he : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
  have hw : ((2 * (n + 2 - (j + 1)) + 1 : ℕ) : ℚ) + 2 * ((j : ℚ) + 1) =
      ((2 * n + 5 : ℕ) : ℚ) := by
    exact_mod_cast (show 2 * (n + 2 - (j + 1)) + 1 + 2 * (j + 1) = 2 * n + 5 by omega)
  have hs := hshift n j hj
  have hc : ((2 * (n + 2 - (j + 1)) + 1 : ℕ) : ℚ) * L (n + 2) (j + 1) =
      ((2 * (n - j) + 1 : ℕ) : ℚ) * L n j +
        ((2 * n + 5 : ℕ) : ℚ) * L (n + 2) (j + 1) := by
    linear_combination L (n + 2) (j + 1) * hw - hs
  rw [he, hc]
  simp only [C_add, C_mul]
  ring

lemma F_add_two_of_shift
    (hshift : ∀ n j : ℕ, 2 * j ≤ n →
      ((2 * (n - j) + 1 : ℕ) : ℚ) * L n j = -2 * ((j : ℚ) + 1) * L (n + 2) (j + 1))
    (n : ℕ) :
    F (n + 2) = F n + C ((2 * n + 5 : ℕ) : ℚ) * legendre (n + 2) := by
  rw [legendre_expansion]
  unfold F
  have hn : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
  rw [hn, sum_range_succ']
  conv_rhs =>
    arg 2
    rw [sum_range_succ', mul_add, mul_sum]
  have hs :
      (∑ j ∈ range (n / 2 + 1),
        C (((2 * (n + 2 - (j + 1)) + 1 : ℕ) : ℚ) * L (n + 2) (j + 1)) *
          X ^ (n + 2 - 2 * (j + 1))) =
      (∑ j ∈ range (n / 2 + 1),
        C (((2 * (n - j) + 1 : ℕ) : ℚ) * L n j) * X ^ (n - 2 * j)) +
      ∑ j ∈ range (n / 2 + 1),
        C ((2 * n + 5 : ℕ) : ℚ) *
          (C (L (n + 2) (j + 1)) * X ^ (n + 2 - 2 * (j + 1))) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    exact F_shift_term hshift n j (by simp only [mem_range] at hj; omega)
  rw [hs]
  have hzero :
      C (((2 * (n + 2 - 0) + 1 : ℕ) : ℚ) * L (n + 2) 0) * X ^ (n + 2 - 2 * 0) =
        C ((2 * n + 5 : ℕ) : ℚ) * (C (L (n + 2) 0) * X ^ (n + 2 - 2 * 0)) := by
    have he : 2 * (n + 2 - 0) + 1 = 2 * n + 5 := by omega
    rw [he, C_mul, mul_assoc]
  rw [hzero]
  ac_rfl


lemma choose_shift_product (n j : ℕ) (hj : j≤n) :
    ((j:ℚ)+1)*((n+2).choose (j+1):ℚ)*((2*(n-j)+2).choose (n+2):ℚ) =
      2*(((2*(n-j):ℕ):ℚ)+1)*(n.choose j:ℚ)*((2*(n-j)).choose n:ℚ) := by
  have hs : ((n-j:ℕ):ℚ)+1 ≠ 0 := by positivity
  have hsub : n+1-j = n-j+1 := by omega
  have h1 : ((n:ℚ)+2)*((n+1).choose j:ℚ) = ((n+2).choose (j+1):ℚ)*((j:ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n+1) j
  have h2 : (n.choose j:ℚ)*((n:ℚ)+1) = ((n+1).choose j:ℚ)*(((n-j:ℕ):ℚ)+1) := by
    have h := Nat.choose_mul_succ_eq n j
    rw [hsub] at h
    exact_mod_cast h
  have hB : ((j:ℚ)+1)*((n+2).choose (j+1):ℚ)*(((n-j:ℕ):ℚ)+1) =
      ((n:ℚ)+1)*((n:ℚ)+2)*(n.choose j:ℚ) := by
    linear_combination -(((n-j:ℕ):ℚ)+1)*h1 - ((n:ℚ)+2)*h2
  have hE := choose_two_step (2*(n-j)) n
  have hA : ((2*(n-j):ℕ):ℚ)+2 = 2*(((n-j:ℕ):ℚ)+1) := by push_cast; ring
  rw [hA] at hE
  apply mul_right_cancel₀ hs
  linear_combination (((2*(n-j)+2).choose (n+2):ℚ))*hB + (n.choose j:ℚ)*hE

lemma L_shift (n j : ℕ) (hj : 2*j≤n) :
    ((2*(n-j)+1:ℕ):ℚ)*L n j = -2*((j:ℚ)+1)*L (n+2) (j+1) := by
  have hcoef := choose_shift_product n j (by omega)
  have heq : 2*((n+2)-(j+1)) = 2*(n-j)+2 := by omega
  rw [L_eq_choose,L_eq_choose,heq]
  rw [pow_succ, pow_add]
  norm_num
  push_cast at hcoef ⊢
  field_simp
  linear_combination -2*hcoef

lemma F_normalized (n : ℕ) : F n = C (normalizer n) * targetPoly n := by
  unfold F targetPoly
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : 2 * i ≤ n := by
    simp only [mem_range] at hi
    omega
  have hb := borel_scaled n i hi'
  have hc : ((2 * (n - i) + 1 : ℕ) : ℚ) * L n i =
      normalizer n * ((-1 : ℚ) ^ i * borel (n - i) i / (2 : ℚ) ^ n) := by
    rw [L_eq_choose]
    unfold normalizer
    calc
      _ = ((-1 : ℚ) ^ i / (2 : ℚ) ^ n) *
          (((2 * (n - i) + 1 : ℕ) : ℚ) * (n.choose i : ℚ) *
            ((2 * (n - i)).choose n : ℚ)) := by ring
      _ = ((-1 : ℚ) ^ i / (2 : ℚ) ^ n) *
          ((((n : ℚ) + 1) * ((n : ℚ) + 2) / 2) * borel (n - i) i) := by rw [hb]
      _ = _ := by ring
  rw [← mul_assoc, ← C_mul]
  exact congrArg (fun q : ℚ => C q * X ^ (n - 2 * i)) hc

end MO220631Proof

theorem OMA.solution : type_of% @OMA.S_mo_220631.main :=
  MO220631Proof.solution_of_normalized_sum fun n => (MO220631Proof.parity_telescope _ MO220631Proof.F_zero
    MO220631Proof.F_one (MO220631Proof.F_add_two_of_shift MO220631Proof.L_shift) n).trans
      (MO220631Proof.F_normalized n)
