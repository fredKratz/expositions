import OMAStatements.S_oeis_a006351

open Function Finset
open scoped BigOperators

/-- The binomial product rule for a derivation, by Pascal's identity. -/
theorem OMA.iterated_derivation_mul {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (D : Derivation R A A) {n : ℕ} (p q : A) :
    (⇑D)^[n] (p * q) =
      ∑ k ∈ range n.succ, n.choose k • ((⇑D)^[n - k] p * (⇑D)^[k] q) := by
  have leibniz (a b : A) : D (a * b) = D a * b + a * D b := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (⇑D)^[n + 1] (p * q) =
          D (∑ k ∈ range n.succ, n.choose k • ((⇑D)^[n - k] p * (⇑D)^[k] q)) := by
        rw [Function.iterate_succ_apply', ih]
      _ = (∑ k ∈ range n.succ,
            n.choose k • ((⇑D)^[n - k + 1] p * (⇑D)^[k] q)) +
          ∑ k ∈ range n.succ,
            n.choose k • ((⇑D)^[n - k] p * (⇑D)^[k + 1] q) := by
        simp only [map_sum, map_nsmul, leibniz, Function.iterate_succ_apply', smul_add,
          sum_add_distrib]
      _ = (∑ k ∈ range n.succ,
              n.choose k.succ • ((⇑D)^[n - k] p * (⇑D)^[k + 1] q)) +
            1 • ((⇑D)^[n + 1] p * (⇑D)^[0] q) +
          ∑ k ∈ range n.succ,
            n.choose k • ((⇑D)^[n - k] p * (⇑D)^[k + 1] q) := by
        congr 1
        refine (sum_range_succ' _ _).trans (congr_arg₂ (· + ·) ?_ ?_)
        · rw [sum_range_succ, Nat.choose_succ_self, zero_smul, add_zero]
          refine sum_congr rfl fun k hk => ?_
          rw [mem_range] at hk
          congr
          omega
        · rw [Nat.choose_zero_right, tsub_zero]
      _ = ((∑ k ∈ range n.succ, n.choose k • ((⇑D)^[n - k] p * (⇑D)^[k + 1] q)) +
             ∑ k ∈ range n.succ, n.choose k.succ • ((⇑D)^[n - k] p * (⇑D)^[k + 1] q)) +
            1 • ((⇑D)^[n + 1] p * (⇑D)^[0] q) := by
        rw [add_comm, add_assoc]
      _ = (∑ k ∈ range n.succ,
            (n + 1).choose (k + 1) • ((⇑D)^[n + 1 - (k + 1)] p * (⇑D)^[k + 1] q)) +
          1 • ((⇑D)^[n + 1] p * (⇑D)^[0] q) := by
        simp_rw [Nat.choose_succ_succ, Nat.succ_sub_succ, add_smul, sum_add_distrib]
      _ = ∑ k ∈ range n.succ.succ,
            n.succ.choose k • ((⇑D)^[n.succ - k] p * (⇑D)^[k] q) := by
        rw [sum_range_succ' _ n.succ, Nat.choose_zero_right, tsub_zero]

namespace A006351Recurrence

open PowerSeries
abbrev PS := PowerSeries ℚ

theorem constant_iterate (D : Derivation ℚ PS PS)
    (heq : (1 - X) * D X = 1 + X) (n : ℕ) :
    constantCoeff ((⇑D)^[n] X) = (OMA.S_oeis_a006351.a n : ℚ) := by
  let c (n : ℕ) : ℚ := constantCoeff ((⇑D)^[n] X)
  change c n = _
  have c0 : c 0 = 0 := constantCoeff_X
  have c1 : c 1 = 1 := by
    have h := congrArg (constantCoeff (R := ℚ)) heq
    simpa [c] using h
  have hadd (p q : PS) (m : ℕ) :
      (⇑D)^[m] (p + q) = (⇑D)^[m] p + (⇑D)^[m] q := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have hone (m : ℕ) : (⇑D)^[m+1] (1 : PS) = 0 := by
    induction m with
    | zero => simp
    | succ m ih => simp only [Function.iterate_succ_apply' (f := ⇑D) (n := m + 1), ih, map_zero]
  have recurrence (m : ℕ) :
      c (m + 2) = c (m + 1) +
        ∑ k ∈ range (m + 1), (m + 1).choose (k + 1) * c (m + 1 - k) * c (k + 1) := by
    have hs : D X = 1 + X + D X * X := by
      linear_combination heq
    have h := congrArg (fun f : PS => constantCoeff ((⇑D)^[m+1] f)) hs
    change constantCoeff ((⇑D)^[m+1] (D X)) =
      constantCoeff ((⇑D)^[m+1] (1 + X + D X * X)) at h
    rw [← Function.iterate_succ_apply, hadd, hadd, hone, zero_add,
      OMA.iterated_derivation_mul D] at h
    simp only [map_add, map_sum, map_nsmul, map_mul, Function.iterate_succ_apply,
      Nat.succ_eq_add_one] at h
    have h' : c (m + 2) = c (m + 1) +
        ∑ k ∈ range (m + 2), (m + 1).choose k • (c ((m + 1 - k) + 1) * c k) := h
    rw [sum_range_succ', c0, mul_zero, smul_zero, add_zero] at h'
    rw [h']
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [nsmul_eq_mul, show m + 1 - (k + 1) + 1 = m + 1 - k by
      have := mem_range.mp hk
      omega, mul_assoc]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simpa [OMA.S_oeis_a006351.a] using c0
    · simpa [OMA.S_oeis_a006351.a] using c1
    · rw [recurrence, OMA.S_oeis_a006351.a, Nat.cast_add, Nat.cast_sum, ih (n + 1) (by omega)]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      push_cast
      congr 1
      funext k
      rw [ih _ (by omega), ih _ (by have := k.isLt; omega)]
      ring

end A006351Recurrence


open scoped BigOperators
open OMA.S_oeis_a006351

lemma b_sum (n k : ℕ) :
    (A379460 (n+1) k : ℚ) = ∑ j ∈ Finset.range (k+1),
      (j+1 : ℚ) * ((A379460 n j : ℚ) + A379460 n (j+1)) := by
  induction k with
  | zero => simp [A379460]
  | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [A379460, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      push_cast
      ring

lemma array_eq (n k : ℕ) :
    A379459 n k = ((k+1).factorial : ℚ) *
      ((A379460 n k : ℚ) + A379460 n (k+1)) := by
  induction n generalizing k with
  | zero => simp [A379459, A379460]; ring
  | succ n ih =>
      rw [A379459, ih]
      simp_rw [ih]
      have hsum : (∑ j ∈ Finset.range (k+1),
          (((j+1).factorial : ℚ) *
           ((A379460 n j : ℚ) + A379460 n (j+1))) / (j.factorial : ℚ)) =
          (A379460 (n+1) k : ℚ) := by
        rw [b_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        field_simp
        push_cast
        ring
      rw [hsum]
      rw [Nat.factorial_succ, Nat.cast_mul]
      simp only [A379460, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      push_cast
      ring


open scoped BigOperators
open Function
open OMA.S_oeis_a006351

noncomputable def phi : PowerSeries ℚ :=
  (1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹

noncomputable def delta : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) :=
  phi • PowerSeries.derivative ℚ

lemma unit_one_sub_x : IsUnit (1 - (PowerSeries.X : PowerSeries ℚ)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

lemma delta_X : delta PowerSeries.X = phi := by
  simp [delta]

lemma delta_equation : (1 - (PowerSeries.X : PowerSeries ℚ)) * delta PowerSeries.X =
    1 + PowerSeries.X := by
  rw [delta_X, phi]
  have h : (1 - (PowerSeries.X : PowerSeries ℚ)) * (1 - PowerSeries.X)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  calc
    (1 - (PowerSeries.X : PowerSeries ℚ)) * ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹) =
      (1 + PowerSeries.X) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) := by ring
    _ = 1 + PowerSeries.X := by rw [h, mul_one]

lemma constant_delta_x : PowerSeries.constantCoeff (delta PowerSeries.X) = 1 := by
  simp [delta_X, phi, PowerSeries.constantCoeff_inv]

noncomputable def G (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => A379460 n k

lemma G_recurrence (n : ℕ) :
    (1 - PowerSeries.X) * G (n+1) =
      G n + (1 + PowerSeries.X) * PowerSeries.derivative ℚ (G n) := by
  ext k
  cases k with
  | zero =>
      simp only [sub_mul, add_mul, one_mul, map_sub, map_add,
        PowerSeries.coeff_zero_X_mul, sub_zero, add_zero, PowerSeries.coeff_derivative,
        G, PowerSeries.coeff_mk, A379460, Nat.cast_add]
      simp
  | succ k =>
      simp only [sub_mul, add_mul, one_mul, map_sub, map_add,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        G, PowerSeries.coeff_mk]
      simp only [A379460, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      push_cast
      ring

lemma G_zero_mul : (1 - PowerSeries.X) * G 0 = 1 := by
  ext k
  cases k with
  | zero => simp [G, sub_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, A379460]
  | succ k =>
      simp [G, sub_mul, PowerSeries.coeff_succ_X_mul, A379460, PowerSeries.coeff_one]

lemma G_zero : G 0 = (1 - (PowerSeries.X : PowerSeries ℚ))⁻¹ := by
  apply unit_one_sub_x.mul_left_cancel
  rw [G_zero_mul, PowerSeries.mul_inv_cancel]
  simp

lemma delta_iter_G (n : ℕ) :
    (⇑delta)^[n+1] PowerSeries.X = (1 + PowerSeries.X) * G n := by
  induction n with
  | zero => simp [delta_X, phi, G_zero]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      apply unit_one_sub_x.mul_left_cancel
      have h := G_recurrence n
      have hderiv : PowerSeries.derivative ℚ ((1 + PowerSeries.X) * G n) =
          G n + (1 + PowerSeries.X) * PowerSeries.derivative ℚ (G n) := by
        rw [Derivation.leibniz]
        simp [smul_eq_mul, PowerSeries.derivative_one, add_comm]
      simp only [delta, Derivation.smul_apply, smul_eq_mul, hderiv]
      rw [phi]
      have hi : (1 - (PowerSeries.X : PowerSeries ℚ)) * (1 - PowerSeries.X)⁻¹ = 1 := by
        apply PowerSeries.mul_inv_cancel
        simp
      calc
        (1 - PowerSeries.X) * (((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹) *
            ((G n) + (1 + PowerSeries.X) * PowerSeries.derivative ℚ (G n))) =
            (1 + PowerSeries.X) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) *
            ((G n) + (1 + PowerSeries.X) * PowerSeries.derivative ℚ (G n)) := by ring
        _ = (1 + PowerSeries.X) * (G n + (1 + PowerSeries.X) * PowerSeries.derivative ℚ (G n)) := by rw [hi, mul_one]
        _ = (1 - PowerSeries.X) * ((1 + PowerSeries.X) * G (n+1)) := by rw [← h]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a006351.main := by
  intro n hn
  rcases n with _ | _ | m
  · omega
  · omega
  · have hb : (A379460 (m + 1) 0 : ℚ) = (a (m + 2) : ℚ) := by
      have hi := congrArg (PowerSeries.constantCoeff (R := ℚ)) (delta_iter_G (m+1))
      have hr := A006351Recurrence.constant_iterate delta delta_equation (m+2)
      simpa [G] using hi.symm.trans hr
    constructor
    · have h := array_eq m 0
      have h' : A379459 m 0 = (A379460 (m+1) 0 : ℚ) := by
        simpa [A379460, Nat.cast_add] using h
      simpa using h'.trans hb
    · exact_mod_cast hb
