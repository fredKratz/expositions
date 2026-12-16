import OMAStatements.S_oeis_a026154

/-!
OEIS A026154 (Clark Kimberling): a(n) = T(n,n-3), where T is the array in A026148.
Conjecture: (n+9)*a(n) +(-7*n-47)*a(n-1) +(13*n+51)*a(n-2) +(5*n+37)*a(n-3) +2*(-13*n-6)*a(n-4) +2*(n-13)*a(n-5) +12*(n-4)*a(n-6)=0.

Proof (kernel method). With u(m, d) = T(m+2, m+4-d), the row polynomials E_m(y) = sum_d u(m, d) y^d
satisfy y E_(m+1) = (1 + y + y^2) E_m - u(m, 0) (`row_poly`); at the kernel root y = X M, M the
Motzkin series, they telescope to F_0 = M E_0 (`kernel`), so X^4 F_0 = P_0 + Q_0 M (`hF0`). The
right edge F_0 = 1 + X (F_0 + F_1) and the recursion along the diagonals (`vert`) give X^(d+4) F_d =
P_d + Q_d M (`hF`). The target T(n, n - k) is the diagonal d = k + 2 at n = m + 2 (`G`, `hG`);
Mathar's recurrence is the differential equation L G = B in θ = X d/dX, an identity linear in M once
θ M is replaced by its value from the Motzkin equation (`θM`, `ode`); the coefficient of X^n is the
recurrence (`recur`).
-/

namespace OMA.S_oeis_a026154

open Finset PowerSeries


/-! ### The operator θ = X d/dX on rational power series -/

/-- θ multiplies the n-th coefficient by n. -/
noncomputable def θ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

lemma coeff_θ (F : ℚ⟦X⟧) (n : ℕ) : coeff n (θ F) = n * coeff n F := coeff_mk _ _

lemma θ_add (F G : ℚ⟦X⟧) : θ (F + G) = θ F + θ G := by
  ext n
  simp [coeff_θ, mul_add]

lemma θ_sub (F G : ℚ⟦X⟧) : θ (F - G) = θ F - θ G := by
  ext n
  simp [coeff_θ, mul_sub]

lemma θ_mul (F G : ℚ⟦X⟧) : θ (F * G) = θ F * G + F * θ G := by
  ext n
  simp only [coeff_θ, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

lemma θ_C (c : ℚ) : θ (C c) = 0 := by
  ext n
  rw [coeff_θ, coeff_C]
  split_ifs with h <;> simp [h]

lemma θ_one : θ 1 = 0 := by
  rw [← map_one C, θ_C]

lemma θ_ofNat (c : ℕ) [c.AtLeastTwo] : θ (no_index (OfNat.ofNat c : ℚ⟦X⟧)) = 0 := by
  rw [← map_ofNat C c, θ_C]

lemma θ_X : θ X = X := by
  ext n
  rw [coeff_θ, coeff_X]
  split_ifs with h <;> simp [h]

lemma θ_X_pow (k : ℕ) : θ (X ^ k) = (k : ℚ⟦X⟧) * X ^ k := by
  ext n
  rw [coeff_θ, coeff_X_pow, ← map_natCast C, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]

/-! ### The Motzkin series -/

/-- The Motzkin numbers: m(n+1) = m(n) + sum_(k<n) m(k) m(n-1-k). -/
def mz : ℕ → ℚ
  | 0 => 1
  | n + 1 => mz n + ∑ k : Fin n, mz k * mz (n - 1 - k)

/-- The Motzkin series M = 1 + X M + X^2 M^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk mz

lemma M_quad : M = 1 + X * M + X ^ 2 * M ^ 2 := by
  ext n
  rcases n with _ | _ | m
  · simp [M, mz]
  · simp [M, mz, coeff_X_pow_mul', coeff_one]
  · have h1 : coeff (m + 1 + 1) (X * M) = mz (m + 1) := by
      rw [coeff_succ_X_mul]
      simp [M]
    have h2 : coeff (m + 1 + 1) (X ^ 2 * M ^ 2) = ∑ p ∈ antidiagonal m, mz p.1 * mz p.2 := by
      rw [coeff_X_pow_mul', if_pos (by omega), show m + 1 + 1 - 2 = m by omega, pow_two, coeff_mul]
      simp [M]
    rw [map_add, map_add, h1, h2, coeff_one, if_neg (by omega), zero_add]
    simp only [M, coeff_mk]
    rw [mz, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
    simp

lemma M_const : constantCoeff M = 1 := by
  simp [M, ← coeff_zero_eq_constantCoeff_apply, mz]

/-- θ M from the quadratic: (1 - 2X - 3X^2) θ M = (3X^2 + 3X - 2) M + 2. -/
lemma θM : (1 - 2 * X - 3 * X ^ 2) * θ M = (3 * X ^ 2 + 3 * X - 2) * M + 2 := by
  have hq := M_quad
  have h := congrArg θ hq
  rw [θ_add, θ_add, θ_one, θ_mul, θ_mul, θ_X, θ_X_pow, pow_two M, θ_mul] at h
  push_cast at h
  linear_combination (1 - X - 2 * X ^ 2 * M) * h + (2 + 4 * X ^ 2 * M + 4 * X ^ 2 * θ M) * hq

lemma M_ne_zero : M ≠ 0 := by
  intro h
  have := M_const
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- The coefficients of A * B up to K only see those of B up to K. -/
lemma coeff_mul_low (A B : ℚ⟦X⟧) (K : ℕ) (h : ∀ j ≤ K, coeff j B = 0) : coeff K (A * B) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero (fun p hp => ?_)
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [h p.2 (by omega), mul_zero]

lemma coeff_X_pow_mul_low (W : ℚ⟦X⟧) (K : ℕ) : coeff K (X ^ (K + 1) * W) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

/-- Telescoping X M E(m+2) = M E(m+1) - c(m). -/
lemma telescope (E c : ℕ → ℚ⟦X⟧) (h : ∀ m, X * M * E (m + 2) = M * E (m + 1) - c m) (N : ℕ) :
    X * M * E 1 = ∑ m ∈ range N, X ^ (m + 1) * c m + X ^ (N + 1) * (M * E (N + 1)) := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, pow_one]
    ring
  | succ N ih =>
    rw [ih, sum_range_succ]
    linear_combination (-X ^ (N + 1)) * h N

lemma θ_neg (F : ℚ⟦X⟧) : θ (-F) = -θ F := by
  ext n
  simp [coeff_θ]

lemma ne_zero_of_constantCoeff {G : ℚ⟦X⟧} (h : constantCoeff G ≠ 0) : G ≠ 0 := by
  intro hG
  rw [hG, map_zero] at h
  exact h rfl

/-- The polynomial sum_i cs_i X^i. -/
noncomputable def pl (cs : List ℚ) : ℚ⟦X⟧ := ∑ i ∈ range cs.length, C (cs.getD i 0) * X ^ i

lemma coeff_pl_mul (cs : List ℚ) (G : ℚ⟦X⟧) (n : ℕ) (h : cs.length ≤ n + 1) :
    coeff n (pl cs * G) = ∑ i ∈ range cs.length, cs.getD i 0 * coeff (n - i) G := by
  unfold pl
  rw [sum_mul, map_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]

lemma coeff_pl_big (cs : List ℚ) (n : ℕ) (h : cs.length ≤ n) : coeff n (pl cs) = 0 := by
  unfold pl
  rw [map_sum]
  refine sum_eq_zero (fun i hi => ?_)
  rw [mem_range] at hi
  rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

/-! ### The array A026148 -/

lemma T_big (m k : ℕ) (h : m + 4 < k) : T (m + 2) k = 0 := by
  cases m with
  | zero => simp only [T]; rw [if_neg (by omega), if_neg (by omega)]
  | succ m => rw [T, if_pos (by omega)]

lemma T_zero (m : ℕ) : T (m + 2) 0 = 1 := by
  cases m with
  | zero => rfl
  | succ m => rw [T, if_neg (by omega), if_pos rfl]

lemma T_one (m : ℕ) : T (m + 2) 1 = m + 1 := by
  cases m with
  | zero => rfl
  | succ m => rw [T, if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma T_edge (m : ℕ) : T (m + 3) (m + 5) = T (m + 2) (m + 3) + T (m + 2) (m + 4) := by
  rw [T, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

lemma T_rec (m k : ℕ) (h1 : 2 ≤ k) (h2 : k ≤ m + 4) :
    T (m + 3) k = T (m + 2) (k - 2) + T (m + 2) (k - 1) + T (m + 2) k := by
  rw [T, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- u(m, d) = T(m + 2, m + 4 - d): the d-th diagonal from the right edge of row m + 2 (0 for
d > m + 4). -/
def u (m d : ℕ) : ℕ := if d ≤ m + 4 then T (m + 2) (m + 4 - d) else 0

lemma u_big (m d : ℕ) (h : m + 4 < d) : u m d = 0 := by
  rw [u, if_neg (by omega)]

lemma u_eqT (m d : ℕ) (h : d ≤ m + 4) : u m d = T (m + 2) (m + 4 - d) := by
  rw [u, if_pos h]

/-- The right edge: u(m+1, 0) = u(m, 0) + u(m, 1). -/
lemma u_edge (m : ℕ) : u (m + 1) 0 = u m 0 + u m 1 := by
  rw [u_eqT (m + 1) 0 (by omega), u_eqT m 0 (by omega), u_eqT m 1 (by omega),
    show m + 1 + 4 - 0 = m + 5 by omega, show m + 1 + 2 = m + 3 by omega, T_edge,
    show m + 4 - 0 = m + 4 by omega, show m + 4 - 1 = m + 3 by omega, add_comm]

lemma u_rec (m d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ m + 3) :
    u (m + 1) d = u m (d - 1) + u m d + u m (d + 1) := by
  rw [u_eqT (m + 1) d (by omega), show m + 1 + 2 = m + 3 by omega,
    T_rec m _ (by omega) (by omega), u_eqT m (d - 1) (by omega), u_eqT m d (by omega),
    u_eqT m (d + 1) (by omega), show m + 1 + 4 - d - 2 = m + 4 - (d + 1) by omega,
    show m + 1 + 4 - d - 1 = m + 4 - d by omega, show m + 1 + 4 - d = m + 4 - (d - 1) by omega]
  ring

/-- The row polynomial sum_d u(m, d) y^d of row m + 2. -/
noncomputable def rowP (m : ℕ) : Polynomial ℚ :=
  ∑ d ∈ range (m + 5), Polynomial.C (u m d : ℚ) * Polynomial.X ^ d

lemma coeff_rowP (m e : ℕ) : (rowP m).coeff e = (u m e : ℚ) := by
  unfold rowP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    rw [u_big m e (by omega)]
    simp

/-- The row recursion as a polynomial identity: only the right edge needs a correction. -/
lemma row_poly (m : ℕ) :
    Polynomial.X ^ 1 * rowP (m + 1) + Polynomial.C (u m 0 : ℚ) =
      rowP m + Polynomial.X ^ 1 * rowP m + Polynomial.X ^ 2 * rowP m := by
  ext e
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow_mul', coeff_rowP]
  rcases (show e = 0 ∨ e = 1 ∨ (2 ≤ e ∧ e ≤ m + 4) ∨ e = m + 5 ∨ e = m + 6 ∨ m + 6 < e by omega)
    with h | h | h | h | h | h
  · subst h
    simp
  · subst h
    simp only [if_pos (show 1 ≤ 1 by omega), if_neg (show ¬ (1 : ℕ) = 0 by omega),
      if_neg (show ¬ 2 ≤ 1 by omega)]
    rw [show 1 - 1 = 0 by rfl, u_edge m]
    push_cast
    ring
  · simp only [if_pos (show 1 ≤ e by omega), if_neg (show ¬ e = 0 by omega),
      if_pos (show 2 ≤ e by omega)]
    rw [u_rec m (e - 1) (by omega) (by omega), show e - 1 - 1 = e - 2 by omega,
      show e - 1 + 1 = e by omega]
    push_cast
    ring
  · subst h
    simp only [if_pos (show 1 ≤ m + 5 by omega), if_neg (show ¬ m + 5 = 0 by omega),
      if_pos (show 2 ≤ m + 5 by omega)]
    rw [u_eqT (m + 1) _ (by omega), show m + 1 + 4 - (m + 5 - 1) = 1 by omega,
      show m + 1 + 2 = (m + 1) + 2 by rfl, T_one (m + 1), u_big m (m + 5) (by omega),
      u_eqT m (m + 5 - 1) (by omega), show m + 4 - (m + 5 - 1) = 0 by omega, T_zero,
      u_eqT m (m + 5 - 2) (by omega), show m + 4 - (m + 5 - 2) = 1 by omega, T_one]
    push_cast
    ring
  · subst h
    simp only [if_pos (show 1 ≤ m + 6 by omega), if_neg (show ¬ m + 6 = 0 by omega),
      if_pos (show 2 ≤ m + 6 by omega)]
    rw [u_eqT (m + 1) _ (by omega), show m + 1 + 4 - (m + 6 - 1) = 0 by omega,
      show m + 1 + 2 = (m + 1) + 2 by rfl, T_zero (m + 1), u_big m (m + 6) (by omega),
      u_big m (m + 6 - 1) (by omega), u_eqT m (m + 6 - 2) (by omega),
      show m + 4 - (m + 6 - 2) = 0 by omega, T_zero]
    norm_num
  · simp only [if_pos (show 1 ≤ e by omega), if_neg (show ¬ e = 0 by omega),
      if_pos (show 2 ≤ e by omega)]
    rw [u_big (m + 1) _ (by omega), u_big m e (by omega), u_big m (e - 1) (by omega),
      u_big m (e - 2) (by omega)]
    norm_num

/-- The row polynomial at the kernel root X M. -/
noncomputable def E (m : ℕ) : ℚ⟦X⟧ := Polynomial.aeval (X * M) (rowP m)

lemma XM_eq : X * M = X * (1 + X * M + (X * M) ^ 2) := by
  linear_combination X * M_quad

/-- The row recursion at the kernel root. -/
lemma row_ps (m : ℕ) : X * M * E (m + 1) = M * E m - (u m 0 : ℚ⟦X⟧) := by
  have h := congrArg (Polynomial.aeval (X * M)) (row_poly m)
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_natCast] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  unfold E
  linear_combination X * h - Polynomial.aeval (X * M) (rowP m) * XM_eq

/-- The diagonal series F_d = sum_m u(m, d) X^m (row m + 2 at X^m). -/
noncomputable def F (d : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (u m d : ℚ)

lemma E_zero : E 0 = 1 + X * M + 2 * (X * M) ^ 2 + (X * M) ^ 3 + (X * M) ^ 4 := by
  have h0 : u 0 0 = 1 := by decide
  have h1 : u 0 1 = 1 := by decide
  have h2 : u 0 2 = 2 := by decide
  have h3 : u 0 3 = 1 := by decide
  have h4 : u 0 4 = 1 := by decide
  unfold E rowP
  simp only [show 0 + 5 = 5 by rfl, sum_range_succ, range_zero, sum_empty, zero_add, h0, h1, h2, h3,
    h4]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Nat.cast_one,
    Nat.cast_ofNat, map_one, map_ofNat, pow_zero, one_mul, pow_one]

lemma low0 (N j : ℕ) (hj : j ≤ N) :
    coeff j (∑ m ∈ range N, X ^ (m + 1) * ((u m 0 : ℕ) : ℚ⟦X⟧)) = coeff j (X * F 0) := by
  rw [map_sum]
  rcases j with _ | j
  · rw [sum_eq_zero (fun m _ => by rw [coeff_X_pow_mul', if_neg (by omega)])]
    simp
  · rw [coeff_succ_X_mul, sum_eq_single j]
    · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, ← map_natCast C, coeff_zero_C]
      simp [F]
    · intro m _ hm
      rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [← map_natCast C, coeff_C, if_neg (by omega)]
      · rfl
    · intro h
      rw [mem_range] at h
      omega

/-- The kernel identity: the edge terms of the rows, summed, give F_0 = M E_0. -/
lemma kernel : F 0 = M * (1 + X * M + 2 * (X * M) ^ 2 + (X * M) ^ 3 + (X * M) ^ 4) := by
  rw [← E_zero]
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  ext K
  have ht := telescope (fun j => E (j - 1)) (fun m => (u m 0 : ℚ⟦X⟧))
    (fun m => by simpa using row_ps m) K
  simp only [show (1 : ℕ) - 1 = 0 by rfl, show K + 1 - 1 = K by omega] at ht
  have hd : X * F 0 - X * (M * E 0) =
      (X * F 0 - ∑ m ∈ range K, X ^ (m + 1) * ((u m 0 : ℕ) : ℚ⟦X⟧)) - X ^ (K + 1) * (M * E K) := by
    linear_combination -ht
  have h0 : coeff K (X * F 0 - X * (M * E 0)) = 0 := by
    rw [hd, map_sub, coeff_X_pow_mul_low, sub_zero, map_sub, low0 K K le_rfl, sub_self]
  rwa [map_sub, sub_eq_zero] at h0

/-- The right edge along the diagonals: F_0 = 1 + X (F_0 + F_1). -/
lemma vert0 : F 0 = 1 + X * (F 0 + F 1) := by
  ext n
  rcases n with _ | m
  · have : u 0 0 = 1 := by decide
    simp [F, this]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, coeff_one, u_edge m]
    simp

/-! ### The diagonals -/

/-- The edge diagonal from the kernel identity: X^4 F_0 = P_0 + Q_0 M. -/
lemma hF0 : (X ^ 4) * F 0 = (-1 + 2 * X - X ^ 2) + (1 - 3 * X + 2 * X ^ 2) * M := by
  linear_combination X ^ 4 * kernel + ((-1 + 2 * X - X ^ 2) + (-X ^ 2 + X ^ 3 - X ^ 4) * M + (-X ^ 4) * M ^ 2 + (-X ^ 6) * M ^ 3) * M_quad

lemma hF1 : (X ^ 5) * F 1 = (-1 + 3 * X - 3 * X ^ 2 + X ^ 3 - X ^ 4) + (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * M := by
  linear_combination (-X ^ 4) * vert0 + (1 - X) * hF0

lemma vert1 : F 1 = 1 + X * (F 0 + F 1 + F 2) := by
  have f0 : u 0 1 = 1 := by decide
  ext n
  rcases n with _ | m
  · simp [F, f0]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, map_mul]
    rw [u_rec m 1 (by omega) (by omega)]
    simp

lemma hF2 : (X ^ 6) * F 2 = (-1 + 4 * X - 5 * X ^ 2 + 2 * X ^ 3 - X ^ 4) + (1 - 5 * X + 8 * X ^ 2 - 4 * X ^ 3) * M := by
  linear_combination (-X ^ 5) * vert1 + (1 - X) * hF1 + (-X ^ 2) * hF0

lemma vert2 : F 2 = 2 + X * (F 1 + F 2 + F 3) := by
  have f0 : u 0 2 = 2 := by decide
  rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm]
  ext n
  rcases n with _ | m
  · simp [F, f0]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, map_mul]
    rw [u_rec m 2 (by omega) (by omega)]
    simp

lemma hF3 : (X ^ 7) * F 3 = (-1 + 5 * X - 8 * X ^ 2 + 4 * X ^ 3 - X ^ 6) + (1 - 6 * X + 12 * X ^ 2 - 8 * X ^ 3 - X ^ 4 + 2 * X ^ 5) * M := by
  linear_combination (-X ^ 6) * vert2 + (1 - X) * hF2 + (-X ^ 2) * hF1

lemma vert3 : F 3 = 1 + X * (F 2 + F 3 + F 4) := by
  have f0 : u 0 3 = 1 := by decide
  ext n
  rcases n with _ | m
  · simp [F, f0]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, map_mul]
    rw [u_rec m 3 (by omega) (by omega)]
    simp

lemma hF4 : (X ^ 8) * F 4 = (-1 + 6 * X - 12 * X ^ 2 + 8 * X ^ 3 + X ^ 4 - 2 * X ^ 5) + (1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) * M := by
  linear_combination (-X ^ 7) * vert3 + (1 - X) * hF3 + (-X ^ 2) * hF2

lemma vert4 : F 4 = 1 + X * (F 3 + F 4 + F 5) := by
  have f0 : u 0 3 = 1 := by decide
  have f1 : u 0 4 = 1 := by decide
  have f2 : u 0 5 = 0 := by decide
  have f3 : u 1 4 = 2 := by decide
  ext n
  rcases n with _ | m
  · simp [F, f0, f1, f2, f3]
  · simp only [map_add, coeff_succ_X_mul, F, coeff_mk, map_sub, coeff_one, map_mul]
    rcases (show m < 1 ∨ 1 ≤ m by omega) with hm | hm
    · interval_cases m <;> norm_num [f0, f1, f2, f3]
    · rw [u_rec m 4 (by omega) (by omega)]
      simp [show m ≠ 0 by omega]

lemma hF5 : (X ^ 9) * F 5 = (-1 + 7 * X - 17 * X ^ 2 + 15 * X ^ 3 + X ^ 4 - 7 * X ^ 5 + 2 * X ^ 6) + (1 - 8 * X + 23 * X ^ 2 - 26 * X ^ 3 + 2 * X ^ 4 + 16 * X ^ 5 - 8 * X ^ 6) * M := by
  linear_combination (-X ^ 8) * vert4 + (1 - X) * hF4 + (-X ^ 2) * hF3

/-- The target diagonal at index n = m + 2. -/
noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk fun n => if 2 ≤ n then (u (n - 2) 5 : ℚ) else 0

lemma G_eq : G = X ^ 2 * F 5 := by
  ext n
  rw [coeff_X_pow_mul']
  simp only [G, F, coeff_mk]

lemma hG : (X ^ 7) * G = (-1 + 7 * X - 17 * X ^ 2 + 15 * X ^ 3 + X ^ 4 - 7 * X ^ 5 + 2 * X ^ 6) + (1 - 8 * X + 23 * X ^ 2 - 26 * X ^ 3 + 2 * X ^ 4 + 16 * X ^ 5 - 8 * X ^ 6) * M := by
  linear_combination (X ^ 7) * G_eq + hF5

/-! ### The differential equation and the recurrence -/

lemma θR : θ (X ^ 7) = (7 * X ^ 7) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θP : θ (-1 + 7 * X - 17 * X ^ 2 + 15 * X ^ 3 + X ^ 4 - 7 * X ^ 5 + 2 * X ^ 6) = (7 * X - 34 * X ^ 2 + 45 * X ^ 3 + 4 * X ^ 4 - 35 * X ^ 5 + 12 * X ^ 6) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θQ : θ (1 - 8 * X + 23 * X ^ 2 - 26 * X ^ 3 + 2 * X ^ 4 + 16 * X ^ 5 - 8 * X ^ 6) = (-8 * X + 46 * X ^ 2 - 78 * X ^ 3 + 8 * X ^ 4 + 80 * X ^ 5 - 48 * X ^ 6) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

/-- The recurrence as a differential equation: L G = B. -/
lemma ode : pl [1, -7, 13, 5, -26, 2, 12] * θ (G) + pl [9, -54, 77, 52, -116, -16, 24] * G = pl [0, 0, 0, 12, -36, 24] := by
  have e1 : (X ^ 7) * G = (-1 + 7 * X - 17 * X ^ 2 + 15 * X ^ 3 + X ^ 4 - 7 * X ^ 5 + 2 * X ^ 6) + (1 - 8 * X + 23 * X ^ 2 - 26 * X ^ 3 + 2 * X ^ 4 + 16 * X ^ 5 - 8 * X ^ 6) * M := hG
  have e2 : (7 * X ^ 7) * G + (X ^ 7) * θ (G) =
      (7 * X - 34 * X ^ 2 + 45 * X ^ 3 + 4 * X ^ 4 - 35 * X ^ 5 + 12 * X ^ 6) + (-8 * X + 46 * X ^ 2 - 78 * X ^ 3 + 8 * X ^ 4 + 80 * X ^ 5 - 48 * X ^ 6) * M + (1 - 8 * X + 23 * X ^ 2 - 26 * X ^ 3 + 2 * X ^ 4 + 16 * X ^ 5 - 8 * X ^ 6) * θ M := by
    have h := congrArg θ e1
    rw [θ_mul (X ^ 7) (G), θ_add (-1 + 7 * X - 17 * X ^ 2 + 15 * X ^ 3 + X ^ 4 - 7 * X ^ 5 + 2 * X ^ 6) ((1 - 8 * X + 23 * X ^ 2 - 26 * X ^ 3 + 2 * X ^ 4 + 16 * X ^ 5 - 8 * X ^ 6) * M), θ_mul (1 - 8 * X + 23 * X ^ 2 - 26 * X ^ 3 + 2 * X ^ 4 + 16 * X ^ 5 - 8 * X ^ 6) M, θR, θP, θQ] at h
    linear_combination h
  have e4 := θM
  have hK : ((X ^ 14 * (1 - 2 * X - 3 * X ^ 2)) : ℚ⟦X⟧) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_zero_of_constantCoeff (by simp))
  have h : (X ^ 14 * (1 - 2 * X - 3 * X ^ 2)) * ((1 - 7 * X + 13 * X ^ 2 + 5 * X ^ 3 - 26 * X ^ 4 + 2 * X ^ 5 + 12 * X ^ 6) * θ (G) + (9 - 54 * X + 77 * X ^ 2 + 52 * X ^ 3 - 116 * X ^ 4 - 16 * X ^ 5 + 24 * X ^ 6) * G) = (X ^ 14 * (1 - 2 * X - 3 * X ^ 2)) * (12 * X ^ 3 - 36 * X ^ 4 + 24 * X ^ 5) := by
    linear_combination (2 * X ^ 7 - 9 * X ^ 8 - 10 * X ^ 9 + 60 * X ^ 10 + 74 * X ^ 11 - 213 * X ^ 12 - 198 * X ^ 13 + 210 * X ^ 14 + 180 * X ^ 15) * e1 + (X ^ 7 - 9 * X ^ 8 + 24 * X ^ 9 - 75 * X ^ 11 + 39 * X ^ 12 + 86 * X ^ 13 - 30 * X ^ 14 - 36 * X ^ 15) * e2 + (X ^ 7 - 15 * X ^ 8 + 92 * X ^ 9 - 286 * X ^ 10 + 417 * X ^ 11 - 11 * X ^ 12 - 826 * X ^ 13 + 900 * X ^ 14 + 148 * X ^ 15 - 764 * X ^ 16 + 264 * X ^ 17 + 176 * X ^ 18 - 96 * X ^ 19) * e4
  have ha1 : pl [1, -7, 13, 5, -26, 2, 12] = (1 - 7 * X + 13 * X ^ 2 + 5 * X ^ 3 - 26 * X ^ 4 + 2 * X ^ 5 + 12 * X ^ 6) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have ha0 : pl [9, -54, 77, 52, -116, -16, 24] = (9 - 54 * X + 77 * X ^ 2 + 52 * X ^ 3 - 116 * X ^ 4 - 16 * X ^ 5 + 24 * X ^ 6) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have hB : pl [0, 0, 0, 12, -36, 24] = (12 * X ^ 3 - 36 * X ^ 4 + 24 * X ^ 5) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  rw [ha1, ha0, hB]
  exact mul_left_cancel₀ hK h

lemma u_a (m : ℕ) (h2 : 2 ≤ m) (hk : 3 ≤ m) : u (m - 2) 5 = a m := by
  rw [u, if_pos (by omega), a, show m - 2 + 2 = m by omega, show m - 2 + 4 - 5 = m - 3 by omega]

/-- Mathar's recurrence. -/
theorem recur : ∀ n : ℕ, 9 ≤ n →
    ((n : ℤ) + 9) * (a n : ℤ) + (-7 * (n : ℤ) - 47) * (a (n - 1) : ℤ) + (13 * (n : ℤ) + 51) * (a (n - 2) : ℤ) + (5 * (n : ℤ) + 37) * (a (n - 3) : ℤ) + 2 * (-13 * (n : ℤ) - 6) * (a (n - 4) : ℤ) + 2 * ((n : ℤ) - 13) * (a (n - 5) : ℤ) + 12 * ((n : ℤ) - 4) * (a (n - 6) : ℤ) = 0 := by
  intro n hn
  have h := congrArg (coeff n) ode
  rw [map_add, coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_big _ _ (by norm_num; omega)] at h
  simp only [coeff_θ, G, coeff_mk, sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero,
    List.getD_cons_succ, List.length_cons, List.length_nil, Nat.sub_zero] at h
  rw [if_pos (show 2 ≤ n by omega), if_pos (show 2 ≤ n - 1 by omega), if_pos (show 2 ≤ n - 2 by omega), if_pos (show 2 ≤ n - 3 by omega), if_pos (show 2 ≤ n - 4 by omega), if_pos (show 2 ≤ n - 5 by omega), if_pos (show 2 ≤ n - 6 by omega)] at h
  have c1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have c6 : ((n - 6 : ℕ) : ℚ) = (n : ℚ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have u0 : (u (n - 2) 5 : ℚ) = (a (n) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u1 : (u (n - 1 - 2) 5 : ℚ) = (a (n - 1) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u2 : (u (n - 2 - 2) 5 : ℚ) = (a (n - 2) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u3 : (u (n - 3 - 2) 5 : ℚ) = (a (n - 3) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u4 : (u (n - 4 - 2) 5 : ℚ) = (a (n - 4) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u5 : (u (n - 5 - 2) 5 : ℚ) = (a (n - 5) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u6 : (u (n - 6 - 2) 5 : ℚ) = (a (n - 6) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  rw [u0, u1, u2, u3, u4, u5, u6, c1, c2, c3, c4, c5, c6] at h
  have goal : ((n : ℚ) + 9) * (a n : ℚ) + (-7 * (n : ℚ) - 47) * (a (n - 1) : ℚ) + (13 * (n : ℚ) + 51) * (a (n - 2) : ℚ) + (5 * (n : ℚ) + 37) * (a (n - 3) : ℚ) + 2 * (-13 * (n : ℚ) - 6) * (a (n - 4) : ℚ) + 2 * ((n : ℚ) - 13) * (a (n - 5) : ℚ) + 12 * ((n : ℚ) - 4) * (a (n - 6) : ℚ) = 0 := by
    linear_combination h
  exact_mod_cast goal

/-- Controls: the entry's listed terms, a(3) to a(29). -/
theorem conjecture : ∀ n : ℕ, 9 ≤ n →
      ((n : ℤ) + 9) * (a n : ℤ) + (-7 * (n : ℤ) - 47) * (a (n - 1) : ℤ) + (13 * (n : ℤ) + 51) * (a (n - 2) : ℤ) + (5 * (n : ℤ) + 37) * (a (n - 3) : ℤ) + 2 * (-13 * (n : ℤ) - 6) * (a (n - 4) : ℤ) + 2 * ((n : ℤ) - 13) * (a (n - 5) : ℤ) + 12 * ((n : ℤ) - 4) * (a (n - 6) : ℤ) = 0 :=
  recur

end OMA.S_oeis_a026154

theorem OMA.solution : type_of% @OMA.S_oeis_a026154.main :=
  OMA.S_oeis_a026154.conjecture
