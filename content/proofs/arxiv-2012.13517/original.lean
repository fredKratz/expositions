import OMAStatements.S_arxiv_2012_13517

/-!
The quotient by two variables and the square of a third has a symmetric
minimal Koszul resolution. Its Hilbert numerator after cancellation is 1 + X,
so e₂ is zero, while the adjusted shifts (2, 2, 4) give a negative bound.
-/

open scoped BigOperators
open Finset MvPolynomial
open OMA.S_arxiv_2012_13517

namespace HilbertBoundCounterexample

private abbrev R := RingOf 6 ℚ
private noncomputable def x : R := X 0
private noncomputable def y : R := X 1
private noncomputable def z : R := X 2 ^ 2

private noncomputable def kill : R →+* R :=
  eval₂Hom C (fun i : Fin 6 => if i = 0 then 0 else X i)

private theorem kill_x : kill x = 0 := by simp [kill, x]
private theorem kill_y : kill y = y := by norm_num [kill, y]
private theorem kill_z : kill z = z := by simp [kill, z, show (2 : Fin 6) ≠ 0 by decide]

private theorem x_dvd_sub_kill (p : R) : x ∣ p - kill p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [kill]
  | add p q hp hq =>
    rw [map_add, show p + q - (kill p + kill q) = (p - kill p) + (q - kill q) by ring]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, show p * X i - kill p * kill (X i) =
       (p - kill p) * X i + kill p * (X i - kill (X i)) by ring]
    apply dvd_add (dvd_mul_of_dvd_left hp _)
    apply dvd_mul_of_dvd_right
    by_cases hi : i = 0
    · subst i; simp [kill, x]
    · simp [kill, hi]

private theorem x_ne : x ≠ 0 := X_ne_zero _
private theorem y_ne : y ≠ 0 := X_ne_zero _
private theorem x_not_dvd_z : ¬ x ∣ z := by
  intro h
  have h' : (X (0 : Fin 6) : R) ∣ X (2 : Fin 6) :=
    (X_prime (i := (0 : Fin 6))).dvd_of_dvd_pow h
  simp at h'

private theorem y_not_dvd_z : ¬ y ∣ z := by
  intro h
  have h' : (X (1 : Fin 6) : R) ∣ X (2 : Fin 6) :=
    (X_prime (i := (1 : Fin 6))).dvd_of_dvd_pow h
  simp at h'

private theorem first_exact (a b c : R) (h : x*a + y*b + z*c = 0) :
    ∃ u v w : R, -y*u-z*v = a ∧ x*u-z*w = b ∧ x*v+y*w = c := by
  have hk := congrArg kill h
  simp only [map_add, map_mul, map_zero, kill_x, kill_y, kill_z, zero_mul, zero_add] at hk
  have hdvd : y ∣ z * kill c := by
    refine ⟨-kill b, ?_⟩
    linear_combination hk
  obtain ⟨w, hw⟩ := ((X_prime (i := (1 : Fin 6))).dvd_mul.mp hdvd).resolve_left y_not_dvd_z
  change kill c = y * w at hw
  have hkb : kill b = -z*w := by
    rw [hw] at hk
    apply mul_left_cancel₀ y_ne
    linear_combination hk
  obtain ⟨u, hu⟩ := x_dvd_sub_kill b
  obtain ⟨v, hv⟩ := x_dvd_sub_kill c
  rw [hkb] at hu
  rw [hw] at hv
  refine ⟨u,v,w,?_,?_,?_⟩
  · apply mul_left_cancel₀ x_ne
    linear_combination -h + y*hu + z*hv
  · linear_combination -hu
  · linear_combination -hv

private theorem second_exact (u v w : R) (h₁ : x*u-z*w=0) (h₂ : x*v+y*w=0) :
    ∃ q : R, z*q=u ∧ -y*q=v ∧ x*q=w := by
  have hd : x ∣ z*w := ⟨u, by linear_combination -h₁⟩
  obtain ⟨q,hq⟩ := ((X_prime (i := (0 : Fin 6))).dvd_mul.mp hd).resolve_left x_not_dvd_z
  change w = x * q at hq
  refine ⟨q,?_,?_,hq.symm⟩
  · apply mul_left_cancel₀ x_ne
    linear_combination -h₁ - z*hq
  · apply mul_left_cancel₀ x_ne
    linear_combination -h₂ + y*hq

private abbrev ranks : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 1
  | _ + 4 => 0

private def shifts : (i : ℕ) → Fin (ranks i) → ℕ
  | 0 => fun _ => 0
  | 1 => ![1,1,2]
  | 2 => ![2,3,3]
  | 3 => fun _ => 4
  | _ + 4 => Fin.elim0

private noncomputable def diffs : (i : ℕ) → Matrix (Fin (ranks i)) (Fin (ranks (i+1))) R
  | 0 => fun _ => ![x,y,z]
  | 1 => ![![-y,-z,0], ![x,0,-z], ![0,x,y]]
  | 2 => fun i _ => ![z,-y,x] i
  | _ + 3 => fun _ j => Fin.elim0 j

private theorem exact_diffs : ∀ i (b : Fin (ranks (i+1)) → R),
    (diffs i).mulVec b = 0 ↔ ∃ a, (diffs (i+1)).mulVec a = b := by
  intro i b
  rcases i with _ | _ | _ | i
  · constructor
    · intro h
      have hh := congrFun h 0
      simp [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hh
      obtain ⟨u,v,w,ha,hb,hc⟩ := first_exact _ _ _ hh
      refine ⟨![u,v,w], ?_⟩
      funext j
      fin_cases j
      · simpa [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using ha
      · simpa [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using hb
      · simpa [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using hc
    · rintro ⟨a,rfl⟩
      funext j
      fin_cases j
      simp [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  · constructor
    · intro h
      have h₁ := congrFun h 1
      have h₂ := congrFun h 2
      simp [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_three, neg_mul] at h₁ h₂
      obtain ⟨q,hq₁,hq₂,hq₃⟩ := second_exact (b 0) (b 1) (b 2) (by linear_combination h₁) h₂
      refine ⟨![q], ?_⟩
      funext j
      fin_cases j
      · simpa [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hq₁
      · simpa [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hq₂
      · simpa [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hq₃
    · rintro ⟨a,rfl⟩
      funext j
      fin_cases j <;> simp [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · constructor
    · intro h
      have hz := congrFun h 2
      have hh : x * b 0 = 0 := by simpa [diffs, ranks, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hz
      have hb : b 0 = 0 := (mul_eq_zero.mp hh).resolve_left x_ne
      refine ⟨Fin.elim0, ?_⟩
      funext j
      fin_cases j
      simpa [diffs, ranks, Matrix.mulVec, dotProduct] using hb.symm
    · rintro ⟨a,rfl⟩
      funext j
      simp [diffs, ranks, Matrix.mulVec, dotProduct]
  · constructor
    · intro _
      exact ⟨Fin.elim0, funext fun j => Fin.elim0 j⟩
    · intro _
      funext j
      change (∑ k, diffs (i + 1 + 1 + 1) j k * b k) = 0
      apply Finset.sum_eq_zero
      intro k _
      exact Fin.elim0 k

private theorem diffs_minimal : ∀ i a b, diffs i a b = 0 ∨
    shifts i a < shifts (i+1) b ∧ (diffs i a b).IsHomogeneous (shifts (i+1) b - shifts i a) := by
  intro i a b
  have hx : x.IsHomogeneous 1 := isHomogeneous_X _ _
  have hy : y.IsHomogeneous 1 := isHomogeneous_X _ _
  have hz : z.IsHomogeneous 2 := MvPolynomial.isHomogeneous_X_pow (R := ℚ) (2 : Fin 6) 2
  rcases i with _ | _ | _ | i
  · fin_cases a
    fin_cases b <;> norm_num [diffs, shifts, ranks, hx, hy, hz]
  · fin_cases a <;> fin_cases b <;> norm_num [diffs, shifts, ranks, hx, hy, hz, hy.neg, hz.neg]
  · fin_cases a <;> fin_cases b <;> norm_num [diffs, shifts, ranks, hx, hy, hz, hy.neg]
  · exact Fin.elim0 b

private noncomputable def resolution : Resolution 6 3 ℚ where
  rank := ranks
  shift := shifts
  diff := diffs
  rank_zero := by
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    rw [Nat.add_comm]
  generated_zero := fun _ => rfl
  homogeneous_minimal := diffs_minimal
  exact_pos := exact_diffs

private theorem symmetry : selfDual resolution 4 := by
  intro i hi
  rcases i with _ | _ | _ | _ | i
  · exact ⟨Equiv.refl _, fun _ => rfl⟩
  · let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
    refine ⟨e, ?_⟩
    intro a
    fin_cases a <;> decide
  · let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
    refine ⟨e, ?_⟩
    intro a
    fin_cases a <;> decide
  · exact ⟨Equiv.refl _, fun _ => rfl⟩
  · omega

theorem refute : ¬ (type_of% @OMA.S_arxiv_2012_13517.main) := by
  intro h
  let Q : Polynomial ℤ := 1 + Polynomial.X
  let T : Polynomial ℤ := Polynomial.X
  have h0 : (∑ a : Fin (ranks 0), T ^ shifts 0 a) = 1 := by
    change (∑ _a : Fin 1, T ^ (0 : ℕ)) = 1
    rw [Fin.sum_univ_one, pow_zero]
  have h1 : (∑ a : Fin (ranks 1), T ^ shifts 1 a) = T + T + T^2 := by
    change (∑ a : Fin 3, T ^ (![1,1,2] : Fin 3 → ℕ) a) = _
    simp [Fin.sum_univ_three]
  have h2 : (∑ a : Fin (ranks 2), T ^ shifts 2 a) = T^2 + T^3 + T^3 := by
    change (∑ a : Fin 3, T ^ (![2,3,3] : Fin 3 → ℕ) a) = _
    simp [Fin.sum_univ_three]
  have h3 : (∑ a : Fin (ranks 3), T ^ shifts 3 a) = T^4 := by
    change (∑ _a : Fin 1, T ^ (4 : ℕ)) = _
    rw [Fin.sum_univ_one]
  have hnum : resolutionNumerator resolution = (1 - Polynomial.X)^3 * Q := by
    change (∑ i ∈ range 4, (-1 : Polynomial ℤ) ^ i *
      ∑ a : Fin (ranks i), T ^ shifts i a) = (1 - T)^3 * (1 + T)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [h0, h1, h2, h3]
    simp only [Finset.sum_range_zero]
    ring
  have hq : Q.eval 1 ≠ 0 := by norm_num [Q]
  have hb := h 6 3 (by decide) ℚ resolution 4 Q (by decide) (by decide)
    symmetry hnum hq 2 (by decide)
  have hcoeff : hilbertCoeff Q 2 = 0 := by norm_num [hilbertCoeff, Q, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  rw [hcoeff, mul_zero] at hb
  have hn : ¬ 0 ≤ (resolution.rank 0 : ℤ) *
      (∏ i : Fin 3, (adjusted resolution 4 i : ℤ)) *
        coefficientFactor (adjusted resolution 4) 2 := by decide
  exact hn hb

end HilbertBoundCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_13517.main) := HilbertBoundCounterexample.refute
