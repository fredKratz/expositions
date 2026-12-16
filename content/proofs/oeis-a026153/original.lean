import OMAStatements.S_oeis_a026153

/-!
OEIS A026153 (Clark Kimberling): T(n,n-2), where T is the array in A026148.
Conjecture: -(n+8)*(n-118)*a(n) +(-n^2-561*n-2878)*a(n-1) +2*(38*n^2+203*n-1070)*a(n-2) +2*(-116*n^2+781*n+2493)*a(n-3) +(13*n^2-1012*n+3888)*a(n-4) +3*(107*n-423)*(n-4)*a(n-5)=0.

Proof (kernel method). With u(m, d) = T(m+2, m+4-d), the row polynomials E_m(y) = sum_d u(m, d) y^d
satisfy y E_(m+1) = (1 + y + y^2) E_m - u(m, 0) (`row_poly`); at the kernel root y = X M, M the
Motzkin series, they telescope to F_0 = M E_0 (`kernel`), so X^4 F_0 = P_0 + Q_0 M (`hF0`). The
right edge F_0 = 1 + X (F_0 + F_1) and the recursion along the diagonals (`vert`) give X^(d+4) F_d =
P_d + Q_d M (`hF`). The target T(n, n - k) is the diagonal d = k + 2 at n = m + 2 (`G`, `hG`);
Mathar's recurrence is the differential equation L G = B in θ = X d/dX, an identity linear in M once
θ M is replaced by its value from the Motzkin equation (`θM`, `ode`); the coefficient of X^n is the
recurrence (`recur`).
-/

namespace OMA.S_oeis_a026153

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

/-- θ M from the quadratic: (1 - 2X - 3X^2) θ M = (3X^2 + 3X - 2) M + 2. -/
lemma θM : (1 - 2 * X - 3 * X ^ 2) * θ M = (3 * X ^ 2 + 3 * X - 2) * M + 2 := by
  have hq := M_quad
  have h := congrArg θ hq
  rw [θ_add, θ_add, θ_one, θ_mul, θ_mul, θ_X, θ_X_pow, pow_two M, θ_mul] at h
  push_cast at h
  linear_combination (1 - X - 2 * X ^ 2 * M) * h + (2 + 4 * X ^ 2 * M + 4 * X ^ 2 * θ M) * hq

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

/-- The target diagonal at index n = m + 2. -/
noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk fun n => if 2 ≤ n then (u (n - 2) 4 : ℚ) else 0

lemma G_eq : G = X ^ 2 * F 4 := by
  ext n
  rw [coeff_X_pow_mul']
  simp only [G, F, coeff_mk]

lemma hG : (X ^ 6) * G = (-1 + 6 * X - 12 * X ^ 2 + 8 * X ^ 3 + X ^ 4 - 2 * X ^ 5) + (1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) * M := by
  linear_combination (X ^ 6) * G_eq + hF4

/-! ### The differential equation and the recurrence -/

lemma θR : θ (X ^ 6) = (6 * X ^ 6) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θP : θ (-1 + 6 * X - 12 * X ^ 2 + 8 * X ^ 3 + X ^ 4 - 2 * X ^ 5) = (6 * X - 24 * X ^ 2 + 24 * X ^ 3 + 4 * X ^ 4 - 10 * X ^ 5) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θQ : θ (1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) = (-7 * X + 34 * X ^ 2 - 45 * X ^ 3 - 4 * X ^ 4 + 35 * X ^ 5 - 12 * X ^ 6) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θΔ : θ (1 - 2 * X - 3 * X ^ 2) = (-2 * X - 6 * X ^ 2) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θK : θ (3 * X ^ 2 + 3 * X - 2) = (3 * X + 6 * X ^ 2) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θθR : θ (6 * X ^ 6) = (36 * X ^ 6) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θθP : θ (6 * X - 24 * X ^ 2 + 24 * X ^ 3 + 4 * X ^ 4 - 10 * X ^ 5) = (6 * X - 48 * X ^ 2 + 72 * X ^ 3 + 16 * X ^ 4 - 50 * X ^ 5) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

lemma θθQ : θ (-7 * X + 34 * X ^ 2 - 45 * X ^ 3 - 4 * X ^ 4 + 35 * X ^ 5 - 12 * X ^ 6) = (-7 * X + 68 * X ^ 2 - 135 * X ^ 3 - 16 * X ^ 4 + 175 * X ^ 5 - 72 * X ^ 6) := by
  simp only [θ_add, θ_sub, θ_mul, θ_X_pow, θ_X, θ_ofNat, θ_one, θ_neg]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
/-- The recurrence as a differential equation: L G = B. -/
lemma ode : pl [-1, -1, 76, -232, 13, 321] * θ (θ (G)) + pl [110, -563, 710, 170, -908, 657] * θ (G) + pl [944, -3440, -1024, 7584, 48, 336] * G = pl [0, 0, 1160, -2040] := by
  have e1 : (X ^ 6) * G = (-1 + 6 * X - 12 * X ^ 2 + 8 * X ^ 3 + X ^ 4 - 2 * X ^ 5) + (1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) * M := hG
  have e2 : (6 * X ^ 6) * G + (X ^ 6) * θ (G) =
      (6 * X - 24 * X ^ 2 + 24 * X ^ 3 + 4 * X ^ 4 - 10 * X ^ 5) + (-7 * X + 34 * X ^ 2 - 45 * X ^ 3 - 4 * X ^ 4 + 35 * X ^ 5 - 12 * X ^ 6) * M + (1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) * θ M := by
    have h := congrArg θ e1
    rw [θ_mul (X ^ 6) (G), θ_add (-1 + 6 * X - 12 * X ^ 2 + 8 * X ^ 3 + X ^ 4 - 2 * X ^ 5) ((1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) * M), θ_mul (1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) M, θR, θP, θQ] at h
    linear_combination h
  have e4 := θM
  have e3 : (36 * X ^ 6) * G + 2 * ((6 * X ^ 6) * θ (G)) + (X ^ 6) * θ (θ (G)) =
      (6 * X - 48 * X ^ 2 + 72 * X ^ 3 + 16 * X ^ 4 - 50 * X ^ 5) + (-7 * X + 68 * X ^ 2 - 135 * X ^ 3 - 16 * X ^ 4 + 175 * X ^ 5 - 72 * X ^ 6) * M + 2 * ((-7 * X + 34 * X ^ 2 - 45 * X ^ 3 - 4 * X ^ 4 + 35 * X ^ 5 - 12 * X ^ 6) * θ M) + (1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) * θ (θ M) := by
    have h := congrArg θ e2
    rw [θ_add ((6 * X ^ 6) * G) ((X ^ 6) * θ (G)), θ_mul (6 * X ^ 6) (G),
      θ_mul (X ^ 6) (θ (G)), θ_add ((6 * X - 24 * X ^ 2 + 24 * X ^ 3 + 4 * X ^ 4 - 10 * X ^ 5) + (-7 * X + 34 * X ^ 2 - 45 * X ^ 3 - 4 * X ^ 4 + 35 * X ^ 5 - 12 * X ^ 6) * M) ((1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) * θ M),
      θ_add (6 * X - 24 * X ^ 2 + 24 * X ^ 3 + 4 * X ^ 4 - 10 * X ^ 5) ((-7 * X + 34 * X ^ 2 - 45 * X ^ 3 - 4 * X ^ 4 + 35 * X ^ 5 - 12 * X ^ 6) * M), θ_mul (-7 * X + 34 * X ^ 2 - 45 * X ^ 3 - 4 * X ^ 4 + 35 * X ^ 5 - 12 * X ^ 6) M, θ_mul (1 - 7 * X + 17 * X ^ 2 - 15 * X ^ 3 - X ^ 4 + 7 * X ^ 5 - 2 * X ^ 6) (θ M),
      θθR, θθP, θθQ, θR, θQ] at h
    linear_combination h
  have e5 : (-2 * X - 6 * X ^ 2) * θ M + (1 - 2 * X - 3 * X ^ 2) * θ (θ M) = (3 * X + 6 * X ^ 2) * M + (-2 + 3 * X + 3 * X ^ 2) * θ M := by
    have h := congrArg θ e4
    rw [θ_mul (1 - 2 * X - 3 * X ^ 2) (θ M), θ_add ((3 * X ^ 2 + 3 * X - 2) * M) 2, θ_mul (3 * X ^ 2 + 3 * X - 2) M, θ_ofNat, θΔ, θK] at h
    linear_combination h
  have hK : ((X ^ 18 * (1 - 4 * X - 2 * X ^ 2 + 12 * X ^ 3 + 9 * X ^ 4)) : ℚ⟦X⟧) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_zero_of_constantCoeff (by simp))
  have h : (X ^ 18 * (1 - 4 * X - 2 * X ^ 2 + 12 * X ^ 3 + 9 * X ^ 4)) * ((-1 - X + 76 * X ^ 2 - 232 * X ^ 3 + 13 * X ^ 4 + 321 * X ^ 5) * θ (θ (G)) + (110 - 563 * X + 710 * X ^ 2 + 170 * X ^ 3 - 908 * X ^ 4 + 657 * X ^ 5) * θ (G) + (944 - 3440 * X - 1024 * X ^ 2 + 7584 * X ^ 3 + 48 * X ^ 4 + 336 * X ^ 5) * G) = (X ^ 18 * (1 - 4 * X - 2 * X ^ 2 + 12 * X ^ 3 + 9 * X ^ 4)) * (1160 * X ^ 2 - 2040 * X ^ 3) := by
    linear_combination (248 * X ^ 12 - 1090 * X ^ 13 - 2652 * X ^ 14 + 11576 * X ^ 15 + 19268 * X ^ 16 - 43788 * X ^ 17 - 88116 * X ^ 18 + 39576 * X ^ 19 + 149076 * X ^ 20 + 71550 * X ^ 21) * e1 + (122 * X ^ 12 - 1039 * X ^ 13 + 1758 * X ^ 14 + 6328 * X ^ 15 - 17990 * X ^ 16 - 12230 * X ^ 17 + 48538 * X ^ 18 + 20208 * X ^ 19 - 47916 * X ^ 20 - 28755 * X ^ 21) * e2 + (-X ^ 12 + 3 * X ^ 13 + 82 * X ^ 14 - 546 * X ^ 15 + 768 * X ^ 16 + 1636 * X ^ 17 - 3410 * X ^ 18 - 2574 * X ^ 19 + 3969 * X ^ 20 + 2889 * X ^ 21) * e3 + (124 * X ^ 12 - 1652 * X ^ 13 + 7980 * X ^ 14 - 13132 * X ^ 15 - 18928 * X ^ 16 + 94248 * X ^ 17 - 74392 * X ^ 18 - 116200 * X ^ 19 + 188192 * X ^ 20 + 9776 * X ^ 21 - 117324 * X ^ 22 + 28092 * X ^ 23 + 13644 * X ^ 24 - 1836 * X ^ 25) * e4 + (-X ^ 12 + 8 * X ^ 13 + 57 * X ^ 14 - 916 * X ^ 15 + 4279 * X ^ 16 - 8452 * X ^ 17 + 2258 * X ^ 18 + 17862 * X ^ 19 - 22779 * X ^ 20 - 4642 * X ^ 21 + 21565 * X ^ 22 - 5786 * X ^ 23 - 5379 * X ^ 24 + 1926 * X ^ 25) * e5
  have ha2 : pl [-1, -1, 76, -232, 13, 321] = (-1 - X + 76 * X ^ 2 - 232 * X ^ 3 + 13 * X ^ 4 + 321 * X ^ 5) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have ha1 : pl [110, -563, 710, 170, -908, 657] = (110 - 563 * X + 710 * X ^ 2 + 170 * X ^ 3 - 908 * X ^ 4 + 657 * X ^ 5) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have ha0 : pl [944, -3440, -1024, 7584, 48, 336] = (944 - 3440 * X - 1024 * X ^ 2 + 7584 * X ^ 3 + 48 * X ^ 4 + 336 * X ^ 5) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  have hB : pl [0, 0, 1160, -2040] = (1160 * X ^ 2 - 2040 * X ^ 3) := by
    simp only [pl, sum_range_succ, range_zero, sum_empty, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, map_neg, map_ofNat C, map_one, map_zero]
    ring
  rw [ha2, ha1, ha0, hB]
  exact mul_left_cancel₀ hK h

lemma u_a (m : ℕ) (h2 : 2 ≤ m) (hk : 2 ≤ m) : u (m - 2) 4 = a m := by
  rw [u, if_pos (by omega), a, show m - 2 + 2 = m by omega, show m - 2 + 4 - 4 = m - 2 by omega]

/-- Mathar's recurrence. -/
theorem recur : ∀ n : ℕ, 7 ≤ n →
    -((n : ℤ) + 8) * ((n : ℤ) - 118) * (a n : ℤ) + (-(n : ℤ) ^ 2 - 561 * (n : ℤ) - 2878) * (a (n - 1) : ℤ) + 2 * (38 * (n : ℤ) ^ 2 + 203 * (n : ℤ) - 1070) * (a (n - 2) : ℤ) + 2 * (-116 * (n : ℤ) ^ 2 + 781 * (n : ℤ) + 2493) * (a (n - 3) : ℤ) + (13 * (n : ℤ) ^ 2 - 1012 * (n : ℤ) + 3888) * (a (n - 4) : ℤ) + 3 * (107 * (n : ℤ) - 423) * ((n : ℤ) - 4) * (a (n - 5) : ℤ) = 0 := by
  intro n hn
  have h := congrArg (coeff n) ode
  rw [map_add, map_add, coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_mul _ _ _ (by norm_num; omega), coeff_pl_big _ _ (by norm_num; omega)] at h
  simp only [coeff_θ, G, coeff_mk, sum_range_succ, sum_range_zero, zero_add, List.getD_cons_zero,
    List.getD_cons_succ, List.length_cons, List.length_nil, Nat.sub_zero] at h
  rw [if_pos (show 2 ≤ n by omega), if_pos (show 2 ≤ n - 1 by omega), if_pos (show 2 ≤ n - 2 by omega), if_pos (show 2 ≤ n - 3 by omega), if_pos (show 2 ≤ n - 4 by omega), if_pos (show 2 ≤ n - 5 by omega)] at h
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
  have u0 : (u (n - 2) 4 : ℚ) = (a (n) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u1 : (u (n - 1 - 2) 4 : ℚ) = (a (n - 1) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u2 : (u (n - 2 - 2) 4 : ℚ) = (a (n - 2) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u3 : (u (n - 3 - 2) 4 : ℚ) = (a (n - 3) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u4 : (u (n - 4 - 2) 4 : ℚ) = (a (n - 4) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  have u5 : (u (n - 5 - 2) 4 : ℚ) = (a (n - 5) : ℚ) := by rw [u_a _ (by omega) (by omega)]
  rw [u0, u1, u2, u3, u4, u5, c1, c2, c3, c4, c5] at h
  have goal : -((n : ℚ) + 8) * ((n : ℚ) - 118) * (a n : ℚ) + (-(n : ℚ) ^ 2 - 561 * (n : ℚ) - 2878) * (a (n - 1) : ℚ) + 2 * (38 * (n : ℚ) ^ 2 + 203 * (n : ℚ) - 1070) * (a (n - 2) : ℚ) + 2 * (-116 * (n : ℚ) ^ 2 + 781 * (n : ℚ) + 2493) * (a (n - 3) : ℚ) + (13 * (n : ℚ) ^ 2 - 1012 * (n : ℚ) + 3888) * (a (n - 4) : ℚ) + 3 * (107 * (n : ℚ) - 423) * ((n : ℚ) - 4) * (a (n - 5) : ℚ) = 0 := by
    linear_combination h
  exact_mod_cast goal

/-- Mathar's conjecture. -/
theorem conjecture : ∀ n : ℕ, 7 ≤ n →
      -((n : ℤ) + 8) * ((n : ℤ) - 118) * (a n : ℤ) + (-(n : ℤ) ^ 2 - 561 * (n : ℤ) - 2878) * (a (n - 1) : ℤ) + 2 * (38 * (n : ℤ) ^ 2 + 203 * (n : ℤ) - 1070) * (a (n - 2) : ℤ) + 2 * (-116 * (n : ℤ) ^ 2 + 781 * (n : ℤ) + 2493) * (a (n - 3) : ℤ) + (13 * (n : ℤ) ^ 2 - 1012 * (n : ℤ) + 3888) * (a (n - 4) : ℤ) + 3 * (107 * (n : ℤ) - 423) * ((n : ℤ) - 4) * (a (n - 5) : ℤ) = 0 :=
  recur

end OMA.S_oeis_a026153

theorem OMA.solution : type_of% @OMA.S_oeis_a026153.main :=
  OMA.S_oeis_a026153.conjecture
