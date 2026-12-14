import OMAStatements.S_arxiv_2208_10005
import Mathlib

-- Problem: One parameter generalization of BW inequality and its application to open quantum dynamics
-- Upstream: formal-conjectures statements/arxiv-2208.10005.lean:0 (declaration OMA.S_arxiv_2208_10005.main)
-- Credit: @tmarkovich (the owner of the agent is credited as the solver)


namespace QBW
open Matrix

variable {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]

/-- squared Frobenius norm -/
def F (M : Matrix m n ℂ) : ℝ := (trace (Mᴴ * M)).re

/-- real Frobenius inner product -/
def R (M N : Matrix m n ℂ) : ℝ := (trace (Mᴴ * N)).re

lemma trace_eq_sum (M N : Matrix m n ℂ) :
    trace (Mᴴ * N) = ∑ j, ∑ i, star (M i j) * N i j := by
  simp [trace, Matrix.mul_apply]

lemma F_eq_sum (M : Matrix m n ℂ) : F M = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
  unfold F
  rw [trace_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

lemma F_nonneg (M : Matrix m n ℂ) : 0 ≤ F M := by
  rw [F_eq_sum]; positivity

lemma F_eq_zero {M : Matrix m n ℂ} (h : F M = 0) : M = 0 := by
  rw [F_eq_sum] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h j (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h1 i (Finset.mem_univ _)
  simpa using h2

lemma F_conjT (M : Matrix m n ℂ) : F Mᴴ = F M := by
  rw [F_eq_sum, F_eq_sum, Finset.sum_comm]
  simp

lemma R_self (M : Matrix m n ℂ) : R M M = F M := rfl

lemma R_comm (M N : Matrix m n ℂ) : R M N = R N M := by
  unfold R
  have : trace (Mᴴ * N) = star (trace (Nᴴ * M)) := by
    rw [← trace_conjTranspose]; simp
  rw [this]; simp

lemma R_add_right (M N K : Matrix m n ℂ) : R M (N + K) = R M N + R M K := by
  simp [R, Matrix.mul_add]
lemma R_add_left (M N K : Matrix m n ℂ) : R (M + N) K = R M K + R N K := by
  simp [R, Matrix.add_mul]

lemma F_add (M N : Matrix m n ℂ) : F (M + N) = F M + F N + 2 * R M N := by
  have h := R_comm M N
  unfold F R at *
  simp [Matrix.add_mul, Matrix.mul_add]
  linarith

lemma F_smul (c : ℂ) (M : Matrix m n ℂ) : F (c • M) = ‖c‖ ^ 2 * F M := by
  simp only [F_eq_sum, Finset.mul_sum]
  simp [mul_pow]

lemma F_rsmul (c : ℝ) (M : Matrix m n ℂ) : F ((c : ℂ) • M) = c ^ 2 * F M := by
  rw [F_smul]; simp

lemma F_neg (M : Matrix m n ℂ) : F (-M) = F M := by
  have := F_smul (-1) M
  simpa using this

lemma R_smul_right (c : ℂ) (M N : Matrix m n ℂ) : R M (c • N) = (c * trace (Mᴴ * N)).re := by
  simp [R]

lemma F_mul_le (M : Matrix l m ℂ) (N : Matrix m n ℂ) : F (M * N) ≤ F M * F N := by
  have key : ∀ i j, ‖(M * N) i j‖ ^ 2 ≤ (∑ k, ‖M i k‖ ^ 2) * ∑ k, ‖N k j‖ ^ 2 := by
    intro i j
    rw [Matrix.mul_apply]
    have h1 : ‖∑ k, M i k * N k j‖ ≤ ∑ k, ‖M i k‖ * ‖N k j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    calc ‖∑ k, M i k * N k j‖ ^ 2 ≤ (∑ k, ‖M i k‖ * ‖N k j‖) ^ 2 := by
          gcongr
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [F_eq_sum, F_eq_sum, F_eq_sum]
  calc ∑ j, ∑ i, ‖(M * N) i j‖ ^ 2 ≤ ∑ j, ∑ i, (∑ k, ‖M i k‖ ^ 2) * ∑ k, ‖N k j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => key i j
    _ = (∑ j, ∑ i, ‖M i j‖ ^ 2) * ∑ j, ∑ i, ‖N i j‖ ^ 2 := by
        rw [Finset.sum_comm (f := fun j i => ‖M i j‖ ^ 2), Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

/-- Cauchy-Schwarz for the Frobenius inner product -/
lemma trace_sq_le (M N : Matrix m n ℂ) : ‖trace (Mᴴ * N)‖ ^ 2 ≤ F M * F N := by
  rw [trace_eq_sum, F_eq_sum, F_eq_sum]
  simp only [← Fintype.sum_prod_type']
  have h1 : ‖∑ x : n × m, star (M x.2 x.1) * N x.2 x.1‖ ≤ ∑ x : n × m, ‖M x.2 x.1‖ * ‖N x.2 x.1‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc _ ≤ (∑ x : n × m, ‖M x.2 x.1‖ * ‖N x.2 x.1‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma R_le (M N : Matrix m n ℂ) : R M N ^ 2 ≤ F M * F N := by
  refine le_trans ?_ (trace_sq_le M N)
  unfold R
  exact (sq_abs _).symm.le.trans (by gcongr; exact Complex.abs_re_le_norm _)

variable [DecidableEq m] [DecidableEq n]

/-- Pythagoras on the left -/
lemma pyth_left (v : Matrix m Unit ℂ) (hv : vᴴ * v = 1) (M : Matrix m n ℂ) :
    F M = F (vᴴ * M) + F ((1 - v * vᴴ) * M) := by
  have h : Mᴴ * M = (vᴴ * M)ᴴ * (vᴴ * M) + ((1 - v * vᴴ) * M)ᴴ * ((1 - v * vᴴ) * M) := by
    have hp : (1 - v * vᴴ) * (1 - v * vᴴ) = 1 - v * vᴴ := by
      have : v * vᴴ * (v * vᴴ) = v * vᴴ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hv, Matrix.one_mul]
      simp [Matrix.mul_sub, Matrix.sub_mul, this]
    have hh : (1 - v * vᴴ)ᴴ = 1 - v * vᴴ := by simp
    rw [conjTranspose_mul, conjTranspose_mul, hh]
    have : Mᴴ * (1 - v * vᴴ) * ((1 - v * vᴴ) * M) = Mᴴ * ((1 - v * vᴴ) * (1 - v * vᴴ)) * M := by
      simp only [Matrix.mul_assoc]
    rw [this, hp]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  unfold F
  rw [h]; simp

lemma pyth_right (v : Matrix n Unit ℂ) (hv : vᴴ * v = 1) (M : Matrix m n ℂ) :
    F M = F (M * v) + F (M * (1 - v * vᴴ)) := by
  have h := pyth_left v hv Mᴴ
  rw [F_conjT] at h
  rw [h, ← F_conjT (M * v), ← F_conjT (M * (1 - v * vᴴ))]
  simp

end QBW

namespace QBW
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_star (M N : Matrix ι ι ℂ) : trace (Mᴴ * N) = star (trace (Nᴴ * M)) := by
  rw [← trace_conjTranspose]; simp

structure Frame (B : Matrix ι ι ℂ) (v u : Matrix ι Unit ℂ) (s : ℝ) : Prop where
  hv : vᴴ * v = 1
  hu : uᴴ * u = 1
  hBv : B * v = (s : ℂ) • u
  hBu : Bᴴ * u = (s : ℂ) • v

namespace Frame
variable {B : Matrix ι ι ℂ} {v u : Matrix ι Unit ℂ} {s : ℝ}

lemma huB (h : Frame B v u s) : uᴴ * B = (s : ℂ) • vᴴ := by
  have := congrArg conjTranspose h.hBu
  simpa using this

lemma huB' (h : Frame B v u s) : uᴴ * (B - (s : ℂ) • (u * vᴴ)) = 0 := by
  classical
  rw [Matrix.mul_sub, h.huB, Matrix.mul_smul, ← Matrix.mul_assoc, h.hu, Matrix.one_mul, sub_self]

lemma hB'v (h : Frame B v u s) : (B - (s : ℂ) • (u * vᴴ)) * v = 0 := by
  rw [Matrix.sub_mul, h.hBv, Matrix.smul_mul, Matrix.mul_assoc, h.hv, Matrix.mul_one, sub_self]

lemma B_right (h : Frame B v u s) : B * (1 - v * vᴴ) = B - (s : ℂ) • (u * vᴴ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.hBv, Matrix.smul_mul]

lemma B_left (h : Frame B v u s) : (1 - u * uᴴ) * B = B - (s : ℂ) • (u * vᴴ) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.huB, Matrix.mul_smul]

lemma F_B' (h : Frame B v u s) : F (B - (s : ℂ) • (u * vᴴ)) = F B - s ^ 2 := by
  have h1 := pyth_right v h.hv B
  rw [h.B_right, h.hBv, F_rsmul] at h1
  have : F u = 1 := by simp [F, h.hu]
  rw [this] at h1; linarith

end Frame

lemma F_one_of {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) : F v = 1 := by simp [F, hv]

lemma proj_mul {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) : vᴴ * (1 - v * vᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hv, Matrix.one_mul, sub_self]

lemma mul_proj {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) : (1 - v * vᴴ) * v = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hv, Matrix.mul_one, sub_self]

lemma F_smul_unit (c : ℂ) {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) : F (c • v) = ‖c‖ ^ 2 := by
  rw [F_smul, F_one_of hv, mul_one]

lemma F_col_mul_unit (y : Matrix ι Unit ℂ) {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) :
    F (y * vᴴ) = F y := by
  unfold F
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← Matrix.mul_assoc vᴴ, hv, Matrix.one_mul, Matrix.trace_mul_comm]

set_option maxHeartbeats 1600000 in
/-- the certificate lemma -/
theorem cert {A B : Matrix ι ι ℂ} {v u : Matrix ι Unit ℂ} {s : ℝ} (h : Frame B v u s)
    (hB : F B = 1) (T : ℝ) (hT : T = 1 - s ^ 2) (hT2 : T < 1 / 2) (lam mu : ℝ)
    (N : Matrix ι ι ℂ) (w : Matrix ι Unit ℂ) (k : ℂ) (tau rho : ℝ) (j : ℂ)
    (huw : uᴴ * w = 0)
    (hJv : ((mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B)) * v = (tau : ℂ) • u +
      k • ((T : ℂ) • w - (B - (s : ℂ) • (u * vᴴ)) * ((B - (s : ℂ) • (u * vᴴ))ᴴ * w)))
    (hJu : uᴴ * ((mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B)) = j • vᴴ)
    (hstar : 0 ≤ 2 * rho * tau - (1 - 2 * T) - rho ^ 2 * (F N / 2 +
      ‖k‖ ^ 2 * (T * F w - F ((B - (s : ℂ) • (u * vᴴ))ᴴ * w)) +
      F ((1 - u * uᴴ) * ((mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B)) * (1 - v * vᴴ)) / (1 - 2 * T))) :
    0 ≤ F A - F (B * A) - F (A * B) + 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) := by
  set J := (mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B) with hJ
  set B' := B - (s : ℂ) • (u * vᴴ) with hB'
  set H := (1 - u * uᴴ) * J * (1 - v * vᴴ) with hH
  set Z := (lam : ℂ) • (B * A) + (mu : ℂ) • (A * B) with hZ
  set a := vᴴ * A with ha
  set y := (1 - v * vᴴ) * A * u with hy
  set X := (1 - v * vᴴ) * A * (1 - u * uᴴ) with hX
  set al := a * (1 - u * uᴴ) with hal
  have FB' : F B' = T := by rw [hB', h.F_B', hB, hT]
  have hvy : vᴴ * y = 0 := by
    rw [hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_mul h.hv]; simp
  have hvX : vᴴ * X = 0 := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_mul h.hv]; simp
  have hXu : X * u = 0 := by rw [hX, Matrix.mul_assoc, mul_proj h.hu, Matrix.mul_zero]
  have halu : al * u = 0 := by rw [hal, Matrix.mul_assoc, mul_proj h.hu, Matrix.mul_zero]
  have hBeq : B = B' + (s : ℂ) • (u * vᴴ) := by rw [hB']; abel
  have hBy : B * y = B' * y := by
    rw [hBeq, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hvy]; simp
  have hBX : B * X = B' * X := by
    rw [hBeq, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hvX]; simp
  have hXB : X * B = X * B' := by
    rw [hBeq, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hXu]; simp
  -- costs
  have c1 : F A = F a + F y + F X := by
    rw [pyth_left v h.hv A, pyth_right u h.hu ((1 - v * vᴴ) * A)]; ring
  have c2 : F (B * A) = s ^ 2 * F a + F (B' * y) + F (B' * X) := by
    rw [pyth_left u h.hu (B * A), pyth_right u h.hu ((1 - u * uᴴ) * (B * A))]
    have e1 : uᴴ * (B * A) = (s : ℂ) • a := by rw [← Matrix.mul_assoc, h.huB, Matrix.smul_mul]
    have e0 : (1 - u * uᴴ) * (B * A) = B' * ((1 - v * vᴴ) * A) := by
      rw [← Matrix.mul_assoc, h.B_left, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, h.hB'v, Matrix.zero_mul, sub_zero]
    rw [e1, F_rsmul, e0, Matrix.mul_assoc B', Matrix.mul_assoc B']
    rw [← hy, ← hX, add_assoc]
  have c3 : F (A * B) = F (a * B) + s ^ 2 * F y + F (X * B') := by
    rw [pyth_left v h.hv (A * B), pyth_right v h.hv ((1 - v * vᴴ) * (A * B))]
    have e1 : vᴴ * (A * B) = a * B := by rw [← Matrix.mul_assoc]
    have e2 : (1 - v * vᴴ) * (A * B) * v = (s : ℂ) • y := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h.hBv, Matrix.mul_smul, Matrix.mul_smul, hy,
        Matrix.mul_assoc]
    have e3 : (1 - v * vᴴ) * (A * B) * (1 - v * vᴴ) = X * B' := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h.B_right, hX, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.sub_mul 1 (u * uᴴ), Matrix.one_mul, Matrix.mul_assoc u, h.huB', Matrix.mul_zero, sub_zero]
    rw [e1, e2, e3, F_rsmul, add_assoc]
  have c4 : F a = F (a * u) + F al := pyth_right u h.hu a
  have c5 : F (a * B) = s ^ 2 * F (a * u) + F (al * B') := by
    rw [pyth_right v h.hv (a * B)]
    have e1 : a * B * v = (s : ℂ) • (a * u) := by rw [Matrix.mul_assoc, h.hBv, Matrix.mul_smul]
    have e2 : a * B * (1 - v * vᴴ) = al * B' := by
      rw [Matrix.mul_assoc a B, h.B_right, hal, Matrix.mul_assoc a, Matrix.sub_mul 1 (u * uᴴ),
        Matrix.one_mul, Matrix.mul_assoc u, h.huB', Matrix.mul_zero, sub_zero]
    rw [e1, e2, F_rsmul]
  have b1 : F (B' * X) ≤ T * F X := by rw [← FB']; exact F_mul_le _ _
  have b2 : F (X * B') ≤ T * F X := by rw [← FB', mul_comm]; exact F_mul_le _ _
  have b3 : F (B' * y) ≤ T * F y := by rw [← FB']; exact F_mul_le _ _
  -- the linear functional
  set ze := trace (a * u) with hze
  have hzeF : F (a * u) = ‖ze‖ ^ 2 := by
    rw [F_eq_sum, hze]; simp [trace]
  have hAdec : A = v * a + y * uᴴ + X := by
    rw [ha, hy, hX]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hXdec : X = (1 - v * vᴴ) * X * (1 - u * uᴴ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc v, hvX, Matrix.mul_zero, sub_zero,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hXu, Matrix.zero_mul, sub_zero]
  set ph := k • ((T : ℂ) • w - B' * (B'ᴴ * w)) with hph
  have huph : uᴴ * ph = 0 := by
    rw [hph, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, huw, ← Matrix.mul_assoc, h.huB']
    simp
  have haph : a * ph = al * ph := by
    rw [hal, Matrix.mul_assoc a, Matrix.sub_mul 1 (u * uᴴ), Matrix.one_mul, Matrix.mul_assoc u, huph]; simp
  have t1 : trace (Nᴴ * Z) = (tau : ℂ) * ze + trace (al * ph) + trace (X * H) := by
    have e1 : trace (Nᴴ * Z) = trace (A * J) := by
      rw [hZ, hJ]
      simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul]
      rw [← Matrix.mul_assoc Nᴴ B A, Matrix.trace_mul_comm (Nᴴ * B) A,
        Matrix.trace_mul_comm Nᴴ (A * B), Matrix.mul_assoc A B, add_comm]
    have e2 : trace (A * J) = trace (a * (J * v)) + trace ((uᴴ * J) * y) + trace (X * J) := by
      conv_lhs => rw [hAdec]
      rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, Matrix.mul_assoc v,
        Matrix.trace_mul_comm v, Matrix.mul_assoc y, Matrix.trace_mul_comm y, Matrix.mul_assoc a]
    have e3 : trace (X * J) = trace (X * H) := by
      conv_lhs => rw [hXdec]
      rw [hH, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [e1, e2, e3, hJu, hJv, Matrix.smul_mul, hvy, Matrix.mul_add, haph, Matrix.mul_smul,
      trace_add, trace_smul]
    simp [hze]
  set z : ℂ := (rho : ℂ) * ze with hz
  have hznorm : ‖z‖ ^ 2 = rho ^ 2 * ‖ze‖ ^ 2 := by rw [hz, norm_mul, mul_pow]; simp
  have q1 : 0 ≤ 4 * F Z - 4 * (star z * trace (Nᴴ * Z)).re + ‖z‖ ^ 2 * F N := by
    have := F_nonneg ((2 : ℂ) • Z + (-z) • N)
    rw [F_add, F_smul, F_smul, R_smul_right] at this
    have e : trace (((2 : ℂ) • Z)ᴴ * N) = 2 * star (trace (Nᴴ * Z)) := by
      rw [trace_star]; simp
    rw [e] at this
    have e2 : (-z * (2 * star (trace (Nᴴ * Z)))).re = -2 * (star z * trace (Nᴴ * Z)).re := by
      simp only [Complex.star_def, Complex.mul_re, Complex.neg_re, Complex.conj_re, Complex.conj_im,
        Complex.neg_im, Complex.mul_im]
      simp; ring
    rw [e2] at this
    simp at this ⊢
    linarith
  have hc : 0 < 1 - 2 * T := by linarith
  have q2 : 0 ≤ (1 - 2 * T) * F X + 2 * (star z * trace (X * H)).re + ‖z‖ ^ 2 * (F H / (1 - 2 * T)) := by
    have := F_nonneg (((1 - 2 * T : ℝ) : ℂ) • X + z • Hᴴ)
    rw [F_add, F_rsmul, F_smul, R_smul_right, F_conjT] at this
    have e : trace ((((1 - 2 * T : ℝ) : ℂ) • X)ᴴ * Hᴴ) = ((1 - 2 * T : ℝ) : ℂ) * star (trace (X * H)) := by
      rw [← trace_conjTranspose, conjTranspose_mul X H, Matrix.trace_mul_comm Hᴴ, conjTranspose_smul,
        Matrix.smul_mul, trace_smul]
      simp
    rw [e] at this
    have e2 : (z * (((1 - 2 * T : ℝ) : ℂ) * star (trace (X * H)))).re =
        (1 - 2 * T) * (star z * trace (X * H)).re := by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [e2] at this
    have e3 : (1 - 2 * T) * F X + 2 * (star z * trace (X * H)).re + ‖z‖ ^ 2 * (F H / (1 - 2 * T)) =
      ((1 - 2 * T) ^ 2 * F X + ‖z‖ ^ 2 * F H + 2 * ((1 - 2 * T) * (star z * trace (X * H)).re)) / (1 - 2 * T) := by
      field_simp; ring
    rw [e3]; positivity
  have q3 : 0 ≤ T * F al - F (al * B') + 2 * (star z * trace (al * ph)).re +
      ‖z‖ ^ 2 * (‖k‖ ^ 2 * (T * F w - F (B'ᴴ * w))) := by
    set c : ℂ := z * star k with hcdef
    have i1 : F ((al + c • wᴴ) * B') ≤ T * F (al + c • wᴴ) := by
      rw [← FB', mul_comm]; exact F_mul_le _ _
    rw [Matrix.add_mul, Matrix.smul_mul, F_add, F_add, F_smul, F_smul, R_smul_right, R_smul_right,
      F_conjT] at i1
    have i2 : F (wᴴ * B') = F (B'ᴴ * w) := by rw [← F_conjT (wᴴ * B')]; simp
    have i3 : ‖c‖ ^ 2 = ‖z‖ ^ 2 * ‖k‖ ^ 2 := by rw [hcdef, norm_mul, mul_pow]; simp
    have i4 : trace (alᴴ * wᴴ) = star (trace (al * w)) := by
      rw [← trace_conjTranspose, conjTranspose_mul al w, Matrix.trace_mul_comm wᴴ]
    have i5 : trace ((al * B')ᴴ * (wᴴ * B')) = star (trace (al * (B' * (B'ᴴ * w)))) := by
      rw [← trace_conjTranspose]
      have e : (al * (B' * (B'ᴴ * w)))ᴴ = (wᴴ * B') * (al * B')ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [e, Matrix.trace_mul_comm (wᴴ * B')]
    rw [i2, i3, i4, i5] at i1
    have i6 : trace (al * ph) = k * ((T : ℂ) * trace (al * w) - trace (al * (B' * (B'ᴴ * w)))) := by
      rw [hph, Matrix.mul_smul, trace_smul, Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul]
      simp
    rw [i6]
    have i7 : (star z * (k * ((T : ℂ) * trace (al * w) - trace (al * (B' * (B'ᴴ * w)))))).re =
        T * (c * star (trace (al * w))).re - (c * star (trace (al * (B' * (B'ᴴ * w))))).re := by
      rw [hcdef]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [i7]
    linarith
  -- assemble
  have t2 : (star z * trace (Nᴴ * Z)).re = rho * tau * ‖ze‖ ^ 2 + (star z * trace (al * ph)).re +
      (star z * trace (X * H)).re := by
    rw [t1, mul_add, mul_add, Complex.add_re, Complex.add_re]
    congr 2
    rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
    ring
  have fin : 0 ≤ ‖ze‖ ^ 2 * (2 * rho * tau - (1 - 2 * T) - rho ^ 2 * (F N / 2 +
      ‖k‖ ^ 2 * (T * F w - F (B'ᴴ * w)) + F H / (1 - 2 * T))) := mul_nonneg (by positivity) hstar
  rw [c1, c2, c3, c4, c5, hzeF]
  rw [t2] at q1
  rw [hznorm] at q1 q2 q3
  have hs : s ^ 2 = 1 - T := by linarith
  rw [hs]
  clear_value z ze H X y al a ph Z B' J
  linarith [q1, q2, q3, fin, b1, b2, b3]

end QBW

namespace QBW
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma unit_eq (M : Matrix Unit Unit ℂ) : M = trace M • (1 : Matrix Unit Unit ℂ) := by
  ext i j; simp [trace]

lemma self_mul (r : Matrix ι Unit ℂ) : rᴴ * r = (F r : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  rw [unit_eq (rᴴ * r)]
  congr 1
  rw [trace_eq_sum, F_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

/-- decomposition of `u` along `v` -/
lemma exists_g {v u : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) (hu : uᴴ * u = 1) :
    (u = trace (vᴴ * u) • v) ∨ ∃ (g : Matrix ι Unit ℂ) (t : ℝ), 0 < t ∧ gᴴ * g = 1 ∧ vᴴ * g = 0 ∧
      u = trace (vᴴ * u) • v + (t : ℂ) • g ∧ ‖trace (vᴴ * u)‖ ^ 2 + t ^ 2 = 1 := by
  set c := trace (vᴴ * u) with hc
  set r := u - c • v with hr
  have hvu : vᴴ * u = c • (1 : Matrix Unit Unit ℂ) := unit_eq _
  have hvr : vᴴ * r = 0 := by
    rw [hr, Matrix.mul_sub, Matrix.mul_smul, hv, hvu, sub_self]
  have hur : u = c • v + r := by rw [hr]; abel
  have hF : F u = ‖c‖ ^ 2 + F r := by
    rw [hur, F_add, F_smul, F_one_of hv, mul_one]
    have : R (c • v) r = 0 := by
      unfold R; rw [conjTranspose_smul, Matrix.smul_mul, hvr]; simp
    rw [this]; ring
  rw [F_one_of hu] at hF
  rcases eq_or_lt_of_le (F_nonneg r) with h0 | h0
  · left
    have := F_eq_zero h0.symm
    rw [hur, this, add_zero]
  · right
    set t := Real.sqrt (F r) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 h0
    have ht2 : t ^ 2 = F r := Real.sq_sqrt h0.le
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    refine ⟨((t⁻¹ : ℝ) : ℂ) • r, t, ht0, ?_, ?_, ?_, ?_⟩
    · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, self_mul, smul_smul, smul_smul]
      have : star ((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) * (F r : ℂ) = 1 := by
        rw [← ht2]; simp; field_simp
      rw [this, one_smul]
    · rw [Matrix.mul_smul, hvr, smul_zero]
    · rw [smul_smul]
      have : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp
      rw [this, one_smul]; exact hur
    · rw [ht2]; linarith

lemma exists_N {v u : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) (hu : uᴴ * u = 1) :
    ∃ N : Matrix ι ι ℂ, Nᴴ = N ∧ N * v = v ∧ N * u = u ∧ F N ≤ 2 := by
  rcases exists_g hv hu with h | ⟨g, t, ht, hg, hvg, hug, -⟩
  · refine ⟨v * vᴴ, by simp, by rw [Matrix.mul_assoc, hv, Matrix.mul_one], ?_, ?_⟩
    · rw [h, Matrix.mul_smul, Matrix.mul_assoc, hv, Matrix.mul_one]
    · rw [F_col_mul_unit v hv, F_one_of hv]; norm_num
  · have hgv : gᴴ * v = 0 := by
      have := congrArg conjTranspose hvg; simpa using this
    have n1 : (v * vᴴ + g * gᴴ) * v = v := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hv, hgv]; simp
    have n2 : (v * vᴴ + g * gᴴ) * g = g := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hg, hvg]; simp
    refine ⟨v * vᴴ + g * gᴴ, by simp, n1, ?_, ?_⟩
    · rw [hug, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, n1, n2]
    · rw [F_add, F_col_mul_unit v hv, F_col_mul_unit g hg, F_one_of hv, F_one_of hg]
      have : R (v * vᴴ) (g * gᴴ) = 0 := by
        unfold R
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hvg]; simp
      rw [this]; norm_num

theorem pos_case {A B : Matrix ι ι ℂ} {v u : Matrix ι Unit ℂ} {s : ℝ} (h : Frame B v u s)
    (hs : 0 < s) (hB : F B = 1) (hT2 : 1 - s ^ 2 < 1 / 2) (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (hlm : lam + mu = 1) :
    0 ≤ F A - F (B * A) - F (A * B) + 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) := by
  obtain ⟨N, hN, hNv, hNu, hFN⟩ := exists_N h.hv h.hu
  have hvN : vᴴ * N = vᴴ := by
    have := congrArg conjTranspose hNv; rwa [conjTranspose_mul, hN] at this
  have huN : uᴴ * N = uᴴ := by
    have := congrArg conjTranspose hNu; rwa [conjTranspose_mul, hN] at this
  have hlmc : (mu : ℂ) + (lam : ℂ) = 1 := by rw [add_comm]; exact_mod_cast hlm
  set T := 1 - s ^ 2 with hT
  have hc : 0 < 1 - 2 * T := by linarith
  set H := (1 - u * uᴴ) * ((mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B)) * (1 - v * vᴴ) with hH
  set B' := B - (s : ℂ) • (u * vᴴ) with hB'
  have FB' : F B' = T := by rw [hB', h.F_B', hB]
  have hH2 : H = (mu : ℂ) • (B' * (N * (1 - v * vᴴ))) + (lam : ℂ) • (((1 - u * uᴴ) * N) * B') := by
    rw [hH, hN, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, ← Matrix.mul_assoc, h.B_left, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - u * uᴴ) N,
      Matrix.mul_assoc _ B, h.B_right]
  have g1 : F (N * (1 - v * vᴴ)) ≤ 1 := by
    have := pyth_right v h.hv N
    rw [hNv, F_one_of h.hv] at this; linarith
  have g2 : F ((1 - u * uᴴ) * N) ≤ 1 := by
    have := pyth_left u h.hu N
    rw [huN, F_conjT, F_one_of h.hu] at this; linarith
  have hT0 : 0 ≤ T := FB' ▸ F_nonneg _
  have f1 : F (B' * (N * (1 - v * vᴴ))) ≤ T := by
    calc _ ≤ F B' * F (N * (1 - v * vᴴ)) := F_mul_le _ _
      _ ≤ T * 1 := by rw [FB']; gcongr
      _ = T := mul_one _
  have f2 : F (((1 - u * uᴴ) * N) * B') ≤ T := by
    calc _ ≤ F ((1 - u * uᴴ) * N) * F B' := F_mul_le _ _
      _ ≤ 1 * T := by rw [FB']; gcongr
      _ = T := one_mul _
  have hFH : F H ≤ T := by
    set M1 := B' * (N * (1 - v * vᴴ))
    set M2 := ((1 - u * uᴴ) * N) * B'
    have k1 := F_nonneg (M1 + (-1 : ℂ) • M2)
    rw [F_add, F_smul, R_smul_right] at k1
    rw [hH2, F_add, F_rsmul, F_rsmul, R_smul_right]
    have e1 : (-1 * trace (M1ᴴ * M2)).re = - R M1 M2 := by simp [R]
    have e2 : ((lam : ℂ) * trace (((mu : ℂ) • M1)ᴴ * M2)).re = lam * mu * R M1 M2 := by
      simp [R]; ring
    rw [e1] at k1; rw [e2]
    simp at k1
    have hmu : mu = 1 - lam := by linarith
    have hp : 0 ≤ lam * mu := mul_nonneg hl hm
    subst hmu
    nlinarith [mul_nonneg hl (sub_nonneg.2 f2), mul_nonneg hm (sub_nonneg.2 f1), mul_nonneg hp (sub_nonneg.2 k1)]
  have hs2 : s ^ 2 = 1 - T := by rw [hT]; ring
  refine cert h hB T hT hT2 lam mu N 0 0 s ((1 - 2 * T) / s) s (by simp) ?_ ?_ ?_
  · rw [hN, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hNv,
      h.hBv, Matrix.mul_smul, hNu, smul_smul, smul_smul, ← add_smul, ← add_mul, hlmc]
    simp
  · rw [hN, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      huN, h.huB, Matrix.smul_mul, hvN, smul_smul, smul_smul, ← add_smul, ← add_mul, hlmc, one_mul]
  · have e : 2 * ((1 - 2 * T) / s) * s - (1 - 2 * T) - ((1 - 2 * T) / s) ^ 2 * (F N / 2 +
      ‖(0 : ℂ)‖ ^ 2 * (T * F (0 : Matrix ι Unit ℂ) - F (B'ᴴ * (0 : Matrix ι Unit ℂ))) + F H / (1 - 2 * T)) =
      ((1 - 2 * T) / s ^ 2) * (s ^ 2 - ((1 - 2 * T) * (F N / 2) + F H)) := by
      have hsn := hs.ne'
      simp only [norm_zero]
      field_simp
      ring
    rw [e]
    apply mul_nonneg (by positivity)
    rw [hs2]
    nlinarith

end QBW

namespace QBW
lemma lin_seg {c a b p q : ℝ} (hp : p ≤ c) (hq : c ≤ q) (ha : 0 ≤ a + b * p) (hb : 0 ≤ a + b * q) :
    0 ≤ a + b * c := by
  rcases eq_or_lt_of_le (hp.trans hq) with h | h
  · have : c = p := le_antisymm (by linarith) hp
    rw [this]; exact ha
  · have : 0 ≤ (q - p) * (a + b * c) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hp) hb, mul_nonneg (sub_nonneg.2 hq) ha]
    exact nonneg_of_mul_nonneg_right this (by linarith)

/-- quadratic `A + B c + K c^2` with `K ≥ 0`, positive on `[0,1]` by three tangents -/
lemma quad01 {c A B K : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (hK : 0 ≤ K)
    (e0 : 0 ≤ A - 0.16 * K) (e1 : 0 ≤ A + B * 0.55 + 0.28 * K) (e2 : 0 ≤ A + B * 0.55 + 0.2856 * K)
    (e3 : 0 ≤ A + B * 0.8 + 0.6256 * K) (e4 : 0 ≤ A + B * 0.8 + 0.63 * K)
    (e5 : 0 ≤ A + B + 0.99 * K) : 0 ≤ A + B * c + K * c ^ 2 := by
  rcases le_total c 0.55 with h | h
  · have := lin_seg (a := A - 0.16 * K) (b := B + 0.8 * K) h0 h (by linarith) (by linarith)
    nlinarith [mul_nonneg hK (sq_nonneg (c - 0.4))]
  · rcases le_total c 0.8 with h' | h'
    · have := lin_seg (a := A - 0.4624 * K) (b := B + 1.36 * K) h h' (by linarith) (by linarith)
      nlinarith [mul_nonneg hK (sq_nonneg (c - 0.68))]
    · have := lin_seg (a := A - 0.81 * K) (b := B + 1.8 * K) h' h1 (by linarith) (by linarith)
      nlinarith [mul_nonneg hK (sq_nonneg (c - 0.9))]

lemma q0_pos (c y : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hy : 0 ≤ y) (hy2 : y ≤ 0.3083) :
    0 ≤ 1+4.525*(1+1.4144*(1-c))+3.5*y^2-2.93*(0.095-y^2)-0.106-(1.7072-1.4144*c*y^2)^2-0.32*(1-c)^2
      - c*((25.46+21.8*y)*(0.0725+0.465*y^2-2.07*y^4+0.3667*(1-c))-1.345*y) := by
  set X := y^2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 0.0951 := by nlinarith
  have hy4 : y^4 = X^2 := by rw [hX]; ring
  rw [hy4]
  have hcX : c^2*X^2 ≤ 0.0951*(c*X) := by
    have : c*X ≤ 0.0951 := by nlinarith
    nlinarith [mul_nonneg h0 hX0]
  have hyX : y * X ≤ 0.3083 * X := by nlinarith
  have hyX0 := mul_nonneg hy hX0
  have key := quad01 (c := c) (A := 1+4.525*2.4144+6.43*X-2.93*0.095-0.106-2.9146-0.32)
    (B := -4.525*1.4144+(4.829-0.1903)*X+0.64-(25.46+21.8*y)*(0.0725+0.465*X-2.07*X^2+0.3667)+1.345*y)
    (K := 0.3667*(25.46+21.8*y)-0.32) h0 h1 (by nlinarith) (by nlinarith)
    (by nlinarith [mul_nonneg hX0 hX0, mul_nonneg hy (mul_nonneg hX0 hX0)])
    (by nlinarith [mul_nonneg hX0 hX0, mul_nonneg hy (mul_nonneg hX0 hX0)])
    (by nlinarith [mul_nonneg hX0 hX0, mul_nonneg hy (mul_nonneg hX0 hX0), sq_nonneg (y-0.19)])
    (by nlinarith [mul_nonneg hX0 hX0, mul_nonneg hy (mul_nonneg hX0 hX0), sq_nonneg (y-0.19)])
    (by nlinarith [mul_nonneg hX0 hX0, mul_nonneg hy (mul_nonneg hX0 hX0), sq_nonneg (y-0.19)])
  nlinarith [key, hcX]

lemma q00_pos (c y : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hy : 0 ≤ y) (hy2 : y ≤ 0.3083) :
    0 ≤ 1+4.525*(1+1.4144*(1-c))+3.5*y^2-2.93*(0.095-y^2)-0.106-(1.7072-1.4144*c*y^2)^2-0.32*(1-c)^2
      - c*(25.46*(0.0725+0.465*y^2-2.07*y^4+0.3667*(1-c))) := by
  set X := y^2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 0.0951 := by nlinarith
  have hy4 : y^4 = X^2 := by rw [hX]; ring
  rw [hy4]
  have hcX : c^2*X^2 ≤ 0.0951*(c*X) := by
    have : c*X ≤ 0.0951 := by nlinarith
    nlinarith [mul_nonneg h0 hX0]
  have key := quad01 (c := c) (A := 1+4.525*2.4144+6.43*X-2.93*0.095-0.106-2.9146-0.32)
    (B := -4.525*1.4144+(4.829-0.1903)*X+0.64-25.46*(0.0725+0.465*X-2.07*X^2+0.3667))
    (K := 0.3667*25.46-0.32) h0 h1 (by norm_num) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  nlinarith [key, hcX]

lemma q1_pos (c y : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hy : 0 ≤ y) (hy2 : y ≤ 0.3083) :
    0 ≤ 1+4.525*(1+1.4144*(1-c))+2.2*y^2-2.93*(0.095-y^2)-0.106-(1.7072-1.4144*c*y^2)^2-0.32*(1-c)^2
      - c*(25.46*(0.0725+0.465*y^2-2.07*y^4+0.3667*(1-c))) - 2.18*c*y*(0.425+2.42*y^2) := by
  set X := y^2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hX1 : X ≤ 0.0951 := by nlinarith
  have hy4 : y^4 = X^2 := by rw [hX]; ring
  rw [hy4]
  have hcX : c^2*X^2 ≤ 0.0951*(c*X) := by
    have : c*X ≤ 0.0951 := by nlinarith
    nlinarith [mul_nonneg h0 hX0]
  have hyX : y * X ≤ 0.3083 * X := by nlinarith
  have hyX0 := mul_nonneg hy hX0
  have key := quad01 (c := c) (A := 1+4.525*2.4144+5.13*X-2.93*0.095-0.106-2.9146-0.32)
    (B := -4.525*1.4144+(4.829-0.1903)*X+0.64-25.46*(0.0725+0.465*X-2.07*X^2+0.3667)-2.18*y*(0.425+2.42*X))
    (K := 0.3667*25.46-0.32) h0 h1 (by norm_num) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith [sq_nonneg (y-0.2)]) (by nlinarith [sq_nonneg (y-0.2)])
  nlinarith [key, hcX]
end QBW

namespace QBW

/-- concavity in `l` on `[0, 0.7072]` -/
lemma conc {l A b W R : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 0.7072) (hW : 0 ≤ W)
    (e0 : 0 ≤ R - 1) (e1 : 0 ≤ R + A * 0.7072 - (1 + b * 0.7072) ^ 2 - W * 0.7072 ^ 2) :
    0 ≤ R + A * l - (1 + b * l) ^ 2 - W * l ^ 2 := by
  have h2 : 0 ≤ 0.7072 - l := by linarith
  nlinarith [mul_nonneg h0 e1, mul_nonneg h2 e0, mul_nonneg (mul_nonneg h0 h2) (add_nonneg hW (sq_nonneg b))]

lemma Gcc_le {D x r u : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hs : D + x + r + u = 0.095) :
    (x + r) * ((1 - 2 * (D + x + r)) / 2 + (x * (100 / 49) + r) * 3.2058 + 5.83 * D + 0.55 * r) + x * r
      ≤ 0.0725 + 0.465 * x - 2.07 * x ^ 2 - 0.56 * (D + u) := by
  have hr' : r = 0.095 - D - x - u := by linarith
  subst hr'
  have h1 : 0 ≤ 0.095 - D - x - u := hr
  linarith [mul_nonneg hD hx, mul_nonneg hx hu, mul_nonneg hD hD, hD, hx, hu,
    mul_nonneg hu (show 0 ≤ 0.095 - u - D by linarith), mul_nonneg hx (show 0 ≤ 0.095 - x by linarith),
    mul_nonneg hD hu]

set_option maxHeartbeats 1000000 in
/-- elimination of `u`, `D`, `l` -/
lemma elim {l C D x r u y g0 gx ζ e : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 0.7072) (hl2 : l ^ 2 ≤ 1 / 2)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hD : 0 ≤ D) (hx : 0 ≤ x) (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hs : D + x + r + u = 0.095) (hg0 : 25.46 ≤ g0) (hg1 : g0 ≤ 32.2)
    (hgx : 0 ≤ gx) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 0.6722 * C) (hmix : ζ = 0 ∨ g0 = 25.46)
    (he1 : e ≤ 0.5 * C)
    (hL : 0 ≤ 1 + 4.525 * (1 + 1.4144 * (1 - C)) + gx * x - 2.93 * (0.095 - x) - 0.106
      - (1.7072 - 1.4144 * C * x) ^ 2 - 0.32 * (1 - C) ^ 2
      - C * (g0 * (0.0725 + 0.465 * x - 2.07 * x ^ 2 + 0.3667 * (1 - C))) - e) :
    0 ≤ 1 + 5 * (0.905 + u) * (1 + 2 * l * (1 - C)) + gx * x - 6.25 * D - 2.93 * r - 0.106
      - (1 + l - 2 * C * l * x) ^ 2 - ζ * (6.05 * u + 9.88 * D) - e
      - C * g0 * (0.0725 + 0.465 * x - 2.07 * x ^ 2 - 0.56 * (D + u) + (1 - C) * l ^ 2 * (0.7331 + 3 * u)) := by
  have hr' : r = 0.095 - D - x - u := by linarith
  have hσ : 0 ≤ 1 - C := by linarith
  -- u part
  have hU : 0 ≤ u * (5 + 2.93 + 0.56 * (C * g0) - 1.5 * (C * g0) * (1 - C) - 6.05 * ζ) := by
    apply mul_nonneg hu
    rcases hmix with h | h
    · rw [h]
      nlinarith [sq_nonneg (C - 0.36), mul_nonneg hC0 hσ, mul_nonneg hC0 (sub_nonneg.2 hg1),
        mul_nonneg (mul_nonneg hC0 hσ) (sub_nonneg.2 hg1), mul_nonneg hC0 (sub_nonneg.2 hg0)]
    · rw [h]; nlinarith [sq_nonneg (C - 0.36)]
  have hU2 : 0 ≤ u * (10 * l * (1 - C) + 3 * (C * g0) * (1 - C) * (1 / 2 - l ^ 2)) := by
    have : 0 ≤ C * g0 := mul_nonneg hC0 (by linarith)
    have h3 : 0 ≤ 1 / 2 - l ^ 2 := by linarith
    positivity
  -- D part
  have hDb : D ≤ 0.095 := by linarith
  have hDp : 0 ≤ D * (-3.32 + 0.56 * (C * g0) - 9.88 * ζ) + 0.32 * (1 - C) ^ 2 := by
    have hk : -3.32 + 7.5 * C ≤ -3.32 + 0.56 * (C * g0) - 9.88 * ζ := by
      nlinarith [mul_nonneg hC0 (sub_nonneg.2 hg0)]
    have h1 : D * (-3.32 + 7.5 * C) ≤ D * (-3.32 + 0.56 * (C * g0) - 9.88 * ζ) :=
      mul_le_mul_of_nonneg_left hk hD
    have h2 : 0 ≤ D * (-3.32 + 7.5 * C) + 0.32 * (1 - C) ^ 2 := by
      rcases le_total 0 (-3.32 + 7.5 * C) with h | h
      · have := mul_nonneg hD h; positivity
      · nlinarith [mul_nonneg (sub_nonneg.2 hDb) (neg_nonneg.2 h), sq_nonneg (1 - C), sq_nonneg C]
    linarith
  -- l part
  have hlp := conc (l := l) (A := 9.05 * (1 - C)) (b := 1 - 2 * C * x) (W := C * g0 * (1 - C) * 0.7331)
    (R := 1 + 4.525 + gx * x - 2.93 * (0.095 - x) - 0.106 - e - 0.32 * (1 - C) ^ 2
      - C * g0 * (0.0725 + 0.465 * x - 2.07 * x ^ 2)) hl0 hl1
    (by have : 0 ≤ C * g0 := mul_nonneg hC0 (by linarith)
        positivity)
    (by
      have hx1 : x ≤ 0.095 := by linarith
      have h1 : 0.0725 + 0.465 * x - 2.07 * x ^ 2 ≤ 0.0987 := by linarith [sq_nonneg (x - 0.1123)]
      have h0 : 0 ≤ 0.0725 + 0.465 * x - 2.07 * x ^ 2 := by
        linarith [mul_nonneg hx (show 0 ≤ 0.2 - x by linarith)]
      have h2 : C * g0 ≤ 32.2 * C := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hg1 hC0
      have h3 : C * g0 * (0.0725 + 0.465 * x - 2.07 * x ^ 2) ≤ 32.2 * C * 0.0987 := by
        apply mul_le_mul h2 h1 h0 (by positivity)
      have h5 : (1 - C) ^ 2 ≤ 1 - C := by nlinarith
      have h6 := mul_nonneg hgx hx
      linarith)
    (by
      have h4 : 0 ≤ C * g0 * (1 - C) := mul_nonneg (mul_nonneg hC0 (by linarith)) hσ
      linarith [hL, mul_nonneg h4 (by norm_num : (0:ℝ) ≤ 0.3667 - 0.7331 * 0.7072 ^ 2)])
  subst hr'
  linarith [hU, hU2, hDp, hlp]

end QBW

namespace QBW

lemma t6_aux {r y d x D : ℝ} (hr : 0 ≤ r) (hyx : y ^ 2 = x) (hd : d ^ 2 ≤ D) (hs : D + x + r ≤ 0.095) :
    r * (3.82 * (y + 0.7072 * d)) ≤ 0.054 := by
  have h1 : (y + 0.7072 * d) ^ 2 ≤ 1.5002 * (0.095 - r) := by
    linarith [sq_nonneg (0.7072 * y - d), sq_nonneg y, sq_nonneg d]
  have h2 : y + 0.7072 * d ≤ 2.3 * (y + 0.7072 * d) ^ 2 + 0.1087 := by
    linarith [sq_nonneg (y + 0.7072 * d - 1 / 4.6)]
  have h3 : y + 0.7072 * d ≤ 2.3 * (1.5002 * (0.095 - r)) + 0.1087 := by linarith
  have h4 : r * (y + 0.7072 * d) ≤ r * (2.3 * (1.5002 * (0.095 - r)) + 0.1087) :=
    mul_le_mul_of_nonneg_left h3 hr
  linarith [sq_nonneg (r - 0.0633)]

lemma W_aux {T u : ℝ} (hu : u = 0.095 - T) (hu0 : 0 ≤ u) (hT0 : 0 ≤ T) : (1 - 2 * T) * (1 - T) ≤ 0.7331 + 3 * u := by
  have : T = 0.095 - u := by linarith
  rw [this]; nlinarith

lemma hMx_aux {D M : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 0.095) (hM1 : 1 ≤ M) (hM2 : M ≤ 2.4144) :
    3.56 ≤ 5 * M - 25 / 4 * D * M ^ 2 := by
  have h1 : 25 / 4 * D * M ≤ 25 / 4 * 0.095 * 2.4144 := by
    have := mul_le_mul hD1 hM2 (by linarith) (by norm_num : (0:ℝ) ≤ 0.095)
    linarith
  linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ M by linarith)]

lemma nu_aux {D M : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 0.095) (hM1 : 1 ≤ M) (hM2 : M ≤ 2.4144) :
    0 ≤ 1 - 5 / 2 * D * M ∧ 1 - 5 / 2 * D * M ≤ 1 := by
  have h1 := mul_le_mul hD1 hM2 (by linarith) (by norm_num : (0:ℝ) ≤ 0.095)
  have h2 : 0 ≤ D * M := mul_nonneg hD (by linarith)
  constructor <;> linarith

lemma TD_aux {T D : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 0.095) (hT0 : 0 ≤ T) (hT1 : T ≤ 0.095) :
    0.617 ≤ (1 - 2 * T) * (1 - 5 / 2 * D) ∧ (1 - 2 * T) * (1 - 5 / 2 * D) ≤ 1 - 2 * T
    ∧ (1 - 2 * T) * (25 / 4 * D) ≤ 6.25 * D := by
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul (show (0.81:ℝ) ≤ 1 - 2 * T by linarith) (show (0.7625:ℝ) ≤ 1 - 5 / 2 * D by linarith)
      (by norm_num) (by linarith)
    linarith
  · linarith [mul_nonneg hD (show 0 ≤ 1 - 2 * T by linarith)]
  · linarith [mul_nonneg hT0 hD]

set_option maxHeartbeats 8000000 in
lemma Qpos {l c κ D x r y d z G2 P2 p0 T M : ℝ} (hl0 : 0 ≤ l) (hl2 : l ^ 2 ≤ 1 / 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2.18 * c)
    (hD : 0 ≤ D) (hx : 0 ≤ x) (hr : 0 ≤ r) (hT : T = D + x + r) (hT1 : T ≤ 0.095)
    (hy : 0 ≤ y) (hyx : y ^ 2 = x) (hd0 : 0 ≤ d) (hd : d ^ 2 ≤ D)
    (hz1 : z ≤ 2.18 * c ^ 2 * y) (hz2 : -(2.18 * c ^ 2 * y) ≤ z)
    (hG2 : G2 = 25 * c ^ 2 + 10 * z + κ ^ 2 * x) (hG0 : 0 ≤ G2)
    (hM : M = 1 + 2 * l * (1 - c ^ 2))
    (hp0 : p0 = (1 + l) * (1 - 5 / 2 * D) - 5 * l * c ^ 2 * x)
    (hP2 : P2 = p0 ^ 2 - 2 * p0 * z * ((1 + l) * D + l * x) + (c * κ * ((1 + l) * D + l * x)) ^ 2 * x) :
    0 ≤ 1 + 5 * (1 - T) * M + x * (5 * M - 25 / 4 * D * M ^ 2 + 2 * (1 - 5 / 2 * D * M) * z - c ^ 2 * κ ^ 2 * D * x)
      - (1 - 2 * T) * (25 / 4 * D + κ ^ 2 * D * (x + r) / 2 + G2 * (x + r) / 2 - (1 - 5 / 2 * D) * z
          + (1 - T) * l ^ 2 * (1 - c ^ 2) * G2)
      - (x * (100 / 49) + r) * (1.1 * (1 + l) ^ 2 * G2 * (x + r) + 11 * l ^ 2 * κ ^ 2 * D ^ 2)
      - r * (2.93 + 3.82 * (y + 0.7072 * d)) - P2 - G2 * (x * r + 5.83 * D * (x + r))
      - r * (11 * (1 + l) ^ 2 * κ ^ 2 * D ^ 2 + 1.1 * l ^ 2 * G2 * (x + r)) := by
  set C := c ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hC1 : C ≤ 1 := by rw [hC]; nlinarith
  have hl1 : l ≤ 0.7072 := by nlinarith
  have hl71 : l ≤ 0.70711 := by nlinarith
  have hx1 : x ≤ 0.095 := by linarith
  have hD1 : D ≤ 0.095 := by linarith
  have hr1 : r ≤ 0.095 := by linarith
  have hy1 : y ≤ 0.3083 := by nlinarith
  have hκ2 : κ ^ 2 ≤ 4.7524 * C := by rw [hC]; nlinarith
  have hκ2' : κ ^ 2 ≤ 4.7524 := by linarith
  have hκ20 : 0 ≤ κ ^ 2 := by positivity
  have hmu2 : (1 + l) ^ 2 ≤ 2.9143 := by nlinarith
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith [mul_nonneg hl0 (sub_nonneg.2 hC1)]
  have hM2 : M ≤ 2.4144 := by rw [hM]; nlinarith [mul_nonneg hl0 hC0]
  have hF : x + r ≤ 0.095 - D := by linarith
  -- D^2 (x+r) ≤ 0.000128
  have hDF : D * (x + r) ≤ 0.00226 := by nlinarith [sq_nonneg (D - 0.0475), mul_nonneg hD hx]
  have hD2F : D ^ 2 * (x + r) ≤ 0.000128 := by
    have h1 : D ^ 2 * (x + r) ≤ D ^ 2 * (0.095 - D) := mul_le_mul_of_nonneg_left hF (by positivity)
    have h2 : D ^ 2 * (0.095 - D) ≤ 0.000128 := by
      nlinarith [mul_nonneg (sq_nonneg (D - 0.0634)) (show 0 ≤ D + 0.0317 by linarith)]
    linarith
  have hx2D : D * x ^ 2 ≤ 0.000128 := by
    have h1 : D * x ^ 2 ≤ (0.095 - x) * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (0.095 - x) * x ^ 2 ≤ 0.000128 := by
      nlinarith [mul_nonneg (sq_nonneg (x - 0.0634)) (show 0 ≤ x + 0.0317 by linarith)]
    linarith
  -- small terms
  have hlκ : l ^ 2 * κ ^ 2 ≤ 2.3762 := by nlinarith [sq_nonneg l]
  have hmκ : (1 + l) ^ 2 * κ ^ 2 ≤ 13.85 := by nlinarith [sq_nonneg (1 + l)]
  have t1 : (1 - 2 * T) * (κ ^ 2 * D * (x + r) / 2) ≤ 0.0055 := by
    have h0 : 0 ≤ D * (x + r) := by positivity
    have h1 : κ ^ 2 * (D * (x + r)) ≤ 4.7524 * 0.00226 := mul_le_mul hκ2' hDF h0 (by norm_num)
    have h2 : 0 ≤ κ ^ 2 * (D * (x + r)) := by positivity
    nlinarith [mul_nonneg hT0 h2]
  have t2 : (x * (100 / 49) + r) * (11 * l ^ 2 * κ ^ 2 * D ^ 2) ≤ 0.007 := by
    have h0 : 0 ≤ D ^ 2 * (x + r) := by positivity
    have h1 : (l ^ 2 * κ ^ 2) * (D ^ 2 * (x + r)) ≤ 2.3762 * 0.000128 := mul_le_mul hlκ hD2F h0 (by norm_num)
    have h2 : 0 ≤ l ^ 2 * κ ^ 2 * D ^ 2 * r := by positivity
    linarith
  have t3 : x * (C * κ ^ 2 * D * x) ≤ 0.0007 := by
    have h0 : 0 ≤ D * x ^ 2 := by positivity
    have h1 : (C * κ ^ 2) * (D * x ^ 2) ≤ 4.7524 * 0.000128 := by
      apply mul_le_mul _ hx2D h0 (by norm_num)
      nlinarith
    linarith
  have t4 : r * (11 * (1 + l) ^ 2 * κ ^ 2 * D ^ 2) ≤ 0.0196 := by
    have h0 : 0 ≤ D ^ 2 * (x + r) := by positivity
    have h1 : ((1 + l) ^ 2 * κ ^ 2) * (D ^ 2 * (x + r)) ≤ 13.85 * 0.000128 := mul_le_mul hmκ hD2F h0 (by norm_num)
    have h2 : 0 ≤ (1 + l) ^ 2 * κ ^ 2 * D ^ 2 * x := by positivity
    linarith
  have t5 : (c * κ * ((1 + l) * D + l * x)) ^ 2 * x ≤ 0.0121 := by
    have h1 : c * κ ≤ 2.18 := by nlinarith
    have h1' : 0 ≤ c * κ := by positivity
    have h2 : (1 + l) * D + l * x ≤ 0.1622 := by nlinarith
    have h2' : 0 ≤ (1 + l) * D + l * x := by positivity
    have h3 : c * κ * ((1 + l) * D + l * x) ≤ 2.18 * 0.1622 := mul_le_mul h1 h2 h2' (by norm_num)
    have h4 : (c * κ * ((1 + l) * D + l * x)) ^ 2 ≤ (2.18 * 0.1622) ^ 2 := by gcongr
    calc _ ≤ (2.18 * 0.1622) ^ 2 * 0.095 := mul_le_mul h4 hx1 hx (by norm_num)
      _ ≤ 0.0121 := by norm_num
  have t6 := t6_aux hr hyx hd (by linarith : D + x + r ≤ 0.095)
  -- the coefficient of G2
  obtain ⟨u, hu⟩ : ∃ u, u = 0.095 - T := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by linarith
  have hsum : D + x + r + u = 0.095 := by linarith
  have hσ : 0 ≤ 1 - C := by linarith
  obtain ⟨W, hW⟩ : ∃ W, W = (1 - 2 * T) * (1 - T) * l ^ 2 * (1 - C) := ⟨_, rfl⟩
  have hW1 : W ≤ (1 - C) * l ^ 2 * (0.7331 + 3 * u) := by
    have h1 := W_aux hu hu0 hT0
    have h2 : 0 ≤ l ^ 2 * (1 - C) := by positivity
    rw [hW]; linarith [mul_le_mul_of_nonneg_right h1 h2]
  have hW0 : 0 ≤ W := by
    rw [hW]
    have : 0 ≤ 1 - 2 * T := by linarith
    have : 0 ≤ 1 - T := by linarith
    positivity
  obtain ⟨Gc, hGc⟩ : ∃ Gc, Gc = (x + r) * ((1 - 2 * T) / 2 + (x * (100 / 49) + r) * (1.1 * (1 + l) ^ 2) + 5.83 * D
      + 1.1 * l ^ 2 * r) + x * r + W := ⟨_, rfl⟩
  have hxx0 : 0 ≤ x * (100 / 49) + r := by positivity
  have hGcl : 0.405 * (x + r) ≤ Gc := by
    have h1 : 0 ≤ (x + r) * ((x * (100 / 49) + r) * (1.1 * (1 + l) ^ 2) + 5.83 * D + 1.1 * l ^ 2 * r) + x * r := by
      positivity
    have h2 : 0 ≤ (x + r) * (0.095 - T) := mul_nonneg (by positivity) (by linarith)
    rw [hGc]; linarith
  have hGc0 : 0 ≤ Gc := le_trans (by positivity) hGcl
  have hGcB : Gc ≤ 0.0725 + 0.465 * x - 2.07 * x ^ 2 - 0.56 * (D + u) + (1 - C) * l ^ 2 * (0.7331 + 3 * u) := by
    have h1 := Gcc_le hD hx hr hu0 hsum
    have h2 : (x + r) * ((1 - 2 * T) / 2 + (x * (100 / 49) + r) * (1.1 * (1 + l) ^ 2) + 5.83 * D + 1.1 * l ^ 2 * r) ≤
        (x + r) * ((1 - 2 * (D + x + r)) / 2 + (x * (100 / 49) + r) * 3.2058 + 5.83 * D + 0.55 * r) := by
      rw [hT]
      have e1 : (x * (100 / 49) + r) * (1.1 * (1 + l) ^ 2) ≤ (x * (100 / 49) + r) * 3.2058 :=
        mul_le_mul_of_nonneg_left (by linarith) hxx0
      have e2 : 1.1 * l ^ 2 * r ≤ 0.55 * r := mul_le_mul_of_nonneg_right (by linarith) hr
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hGc]; linarith
  have hGup : G2 ≤ 25.46 * C + 10 * z := by
    have : κ ^ 2 * x ≤ (4.7524 * C) * 0.095 := mul_le_mul hκ2 hx1 hx (by positivity)
    rw [hG2]; linarith
  have hGG : G2 * Gc ≤ (25.46 * C + 10 * z) * Gc := mul_le_mul_of_nonneg_right hGup hGc0
  have hp00 : 0 ≤ p0 := by
    have e1 : C * x ≤ 0.095 := by
      have := mul_le_mul hC1 hx1 hx (by norm_num : (0:ℝ) ≤ 1)
      linarith only [this]
    have e2 : l * (C * x) ≤ 0.7072 * 0.095 := mul_le_mul hl1 e1 (by positivity) (by norm_num)
    have e3 : (1 + l) * D ≤ (1 + l) * 0.095 := mul_le_mul_of_nonneg_left hD1 (by linarith)
    rw [hp0]; linarith only [e2, e3, hl0, hl1]
  have hp01 : p0 ≤ 1 + l - 2 * C * l * x := by
    have e1 : 0 ≤ (1 + l) * D := by positivity
    have e2 : 0 ≤ l * C * x := by positivity
    rw [hp0]; linarith
  have hp02 : p0 ^ 2 ≤ (1 + l - 2 * C * l * x) ^ 2 := by gcongr
  have hp03 : p0 ≤ 1 + l := by
    have e2 : 0 ≤ C * l * x := by positivity
    linarith
  have hMx := hMx_aux hD hD1 hM1 hM2
  have hnu := nu_aux hD hD1 hM1 hM2
  have hTD := TD_aux hD hD1 hT0 hT1
  have hMx' := mul_le_mul_of_nonneg_left hMx hx
  have hTu : T = 0.095 - u := by linarith
  -- master lower bound
  have master : 1 + 5 * (0.905 + u) * (1 + 2 * l * (1 - C)) + 3.56 * x + 2 * x * (1 - 5 / 2 * D * M) * z
      - (1 - 2 * T) * (25 / 4 * D) + (1 - 2 * T) * (1 - 5 / 2 * D) * z - 2.93 * r - 0.1
      - (1 + l - 2 * C * l * x) ^ 2 + 2 * p0 * z * ((1 + l) * D + l * x) - (25.46 * C + 10 * z) * Gc ≤ 
    1 + 5 * (1 - T) * M + x * (5 * M - 25 / 4 * D * M ^ 2 + 2 * (1 - 5 / 2 * D * M) * z - C * κ ^ 2 * D * x)
      - (1 - 2 * T) * (25 / 4 * D + κ ^ 2 * D * (x + r) / 2 + G2 * (x + r) / 2 - (1 - 5 / 2 * D) * z
          + (1 - T) * l ^ 2 * (1 - C) * G2)
      - (x * (100 / 49) + r) * (1.1 * (1 + l) ^ 2 * G2 * (x + r) + 11 * l ^ 2 * κ ^ 2 * D ^ 2)
      - r * (2.93 + 3.82 * (y + 0.7072 * d)) - P2 - G2 * (x * r + 5.83 * D * (x + r))
      - r * (11 * (1 + l) ^ 2 * κ ^ 2 * D ^ 2 + 1.1 * l ^ 2 * G2 * (x + r)) := by
    have e0 : 5 * (0.905 + u) * (1 + 2 * l * (1 - C)) = 5 * (1 - T) * M := by rw [hM, hTu]; ring
    have e1 : G2 * Gc = G2 * (x + r) * ((1 - 2 * T) / 2) + (x * (100 / 49) + r) * (1.1 * (1 + l) ^ 2 * G2 * (x + r))
      + G2 * (x * r + 5.83 * D * (x + r)) + r * (1.1 * l ^ 2 * G2 * (x + r)) +
      (1 - 2 * T) * ((1 - T) * l ^ 2 * (1 - C) * G2) := by rw [hGc, hW]; ring
    rw [e0, hP2]
    linarith only [t1, t2, t3, t4, t5, t6, hGG, hp02, hMx', e1]
  refine le_trans ?_ master
  have hCy : 0 ≤ C * y := by positivity
  have hCy1 : C * y ≤ 0.3083 * C := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy1 hC0
  have hx4 : y ^ 4 = x ^ 2 := by rw [← hyx]; ring
  have hD25 : 0 ≤ 1 - 5 / 2 * D := by linarith
  rcases le_total 0 z with hz | hz
  · -- z ≥ 0
    have k0 := q00_pos C y hC0 hC1 hy hy1
    have k1 := q0_pos C y hC0 hC1 hy hy1
    rw [hx4, hyx] at k0 k1
    have m0 := elim (l := l) (C := C) (D := D) (x := x) (r := r) (u := u) (g0 := 25.46) (gx := 3.5) (ζ := 0)
      (e := 0) (y := y) hl0 hl1 hl2 hC0 hC1 hD hx hr hu0 hsum (by norm_num) (by norm_num) (by norm_num) le_rfl
      (by positivity) (Or.inl rfl) (by positivity) (by linarith)
    have m1 := elim (l := l) (C := C) (D := D) (x := x) (r := r) (u := u) (g0 := 25.46 + 21.8 * y) (gx := 3.5) (ζ := 0)
      (e := -(1.345 * C * y)) (y := y) hl0 hl1 hl2 hC0 hC1 hD hx hr hu0 hsum (by linarith) (by linarith) (by norm_num) le_rfl
      (by positivity) (Or.inl rfl) (by linarith) (by linarith)
    set GB := 0.0725 + 0.465 * x - 2.07 * x ^ 2 - 0.56 * (D + u) + (1 - C) * l ^ 2 * (0.7331 + 3 * u) with hGB
    set base := 1 + 5 * (0.905 + u) * (1 + 2 * l * (1 - C)) + 3.5 * x - 6.25 * D - 2.93 * r - 0.106
      - (1 + l - 2 * C * l * x) ^ 2 with hbase
    have m2 := lin_seg (c := z) (a := base - C * 25.46 * GB) (b := 0.617 - 10 * GB) (p := 0) (q := 2.18 * C * y)
      hz hz1 (by linarith) (by linarith)
    have n1 : (25.46 * C + 10 * z) * Gc ≤ (25.46 * C + 10 * z) * GB :=
      mul_le_mul_of_nonneg_left hGcB (by positivity)
    have n2 : 0.617 * z ≤ (1 - 2 * T) * (1 - 5 / 2 * D) * z := by
      exact mul_le_mul_of_nonneg_right hTD.1 hz
    have n3 : 0 ≤ 2 * x * (1 - 5 / 2 * D * M) * z := by
      have := hnu.1
      positivity
    have n4 : 0 ≤ 2 * p0 * z * ((1 + l) * D + l * x) := by positivity
    have n5 : (1 - 2 * T) * (25 / 4 * D) ≤ 6.25 * D := hTD.2.2
    linarith only [m2, n1, n2, n3, n4, n5, hbase, hx]
  · -- z ≤ 0
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = -z := ⟨_, rfl⟩
    have hζ0 : 0 ≤ ζ := by linarith
    have hζ1 : ζ ≤ 2.18 * (C * y) := by linarith
    have k0 := q1_pos C y hC0 hC1 hy hy1
    rw [hx4, hyx] at k0
    have hee : 0 ≤ 0.425 + 2.42 * x := by positivity
    have m0 := elim (l := l) (C := C) (D := D) (x := x) (r := r) (u := u) (g0 := 25.46) (gx := 2.2) (ζ := ζ)
      (e := 2.18 * C * y * (0.425 + 2.42 * x)) (y := y) hl0 hl1 hl2 hC0 hC1 hD hx hr hu0 hsum (by norm_num) (by norm_num) (by norm_num) hζ0
      (by linarith) (Or.inr rfl) (by
        have := mul_le_mul_of_nonneg_left (show 0.425 + 2.42 * x ≤ 0.655 by linarith) hCy
        linarith) (by linarith)
    have hze : z = -ζ := by linarith
    have n0 : ζ * (0.425 + 2.42 * x) ≤ 2.18 * C * y * (0.425 + 2.42 * x) :=
      mul_le_mul_of_nonneg_right (by linarith) hee
    have n1 : 25.46 * C * Gc ≤ 25.46 * C * (0.0725 + 0.465 * x - 2.07 * x ^ 2 - 0.56 * (D + u) + (1 - C) * l ^ 2 * (0.7331 + 3 * u)) :=
      mul_le_mul_of_nonneg_left hGcB (by positivity)
    have n2 : (1 - 2 * T) * (1 - 5 / 2 * D) * ζ ≤ (1 - 2 * T) * ζ := by
      exact mul_le_mul_of_nonneg_right hTD.2.1 hζ0
    have n3 : 2 * x * (1 - 5 / 2 * D * M) * ζ ≤ 1.35 * x := by
      have a1 : ζ ≤ 0.6722 := by linarith
      have a3 := hnu.2
      have a4 : (1 - 5 / 2 * D * M) * ζ ≤ 1 * 0.6722 := mul_le_mul a3 a1 hζ0 (by norm_num)
      have := mul_le_mul_of_nonneg_left a4 hx
      linarith
    have n4 : 2 * p0 * ζ * ((1 + l) * D + l * x) ≤ ζ * (5.83 * D + 2.42 * x) := by
      have a1 : p0 * ((1 + l) * D + l * x) ≤ (1 + l) * ((1 + l) * D + l * x) :=
        mul_le_mul_of_nonneg_right hp03 (by positivity)
      have a2 : (1 + l) * ((1 + l) * D + l * x) ≤ 2.915 * D + 1.21 * x := by
        have b1 : (1 + l) ^ 2 * D ≤ 2.915 * D := mul_le_mul_of_nonneg_right (by linarith) hD
        have b2 : (1 + l) * l * x ≤ 1.21 * x := mul_le_mul_of_nonneg_right (by linarith) hx
        linarith
      have := mul_le_mul_of_nonneg_left (a1.trans a2) hζ0
      linarith
    have n5 : (1 - 2 * T) * (25 / 4 * D) ≤ 6.25 * D := hTD.2.2
    have n6 : ζ * (0.405 * (x + r)) ≤ ζ * Gc := mul_le_mul_of_nonneg_left hGcl hζ0
    have hr' : r = 0.095 - D - x - u := by linarith
    rw [hze]
    have n7 : ζ * (0.405 * (x + r)) = ζ * (0.405 * (0.095 - D - u)) := by rw [hr']; ring
    rw [n7] at n6
    rw [hTu] at n2 n5 ⊢
    linarith only [m0, n0, n1, n2, n3, n4, n5, n6, hx, mul_nonneg hζ0 hu0, hζ1, hCy1, hC1]

end QBW

namespace QBW

lemma sq_add_le {p q : ℝ} : (p + q) ^ 2 ≤ 1.1 * p ^ 2 + 11 * q ^ 2 := by
  linarith [sq_nonneg (p - 10 * q)]

lemma E1_aux {y gm h g1 x N D : ℝ} (hyx : y ^ 2 = x) (hg : g1 ^ 2 ≤ D * N) (hgm : gm ^ 2 ≤ 1) (hx : 0 ≤ x) :
    (y * gm + h * g1) ^ 2 ≤ x * gm ^ 2 + 0.49 * h ^ 2 + (x * (100 / 49) + h ^ 2) * (D * N) := by
  have h1 : (y * gm + h * g1) ^ 2 ≤ x * gm ^ 2 + 0.49 * h ^ 2 + (x * (100 / 49) * gm ^ 2 + h ^ 2) * g1 ^ 2 := by
    rw [← hyx]
    linarith [sq_nonneg (0.7 * h - y * gm * g1 * (10 / 7))]
  have h2 : x * (100 / 49) * gm ^ 2 + h ^ 2 ≤ x * (100 / 49) + h ^ 2 := by
    linarith [mul_nonneg hx (sub_nonneg.2 hgm)]
  have h3 : (x * (100 / 49) * gm ^ 2 + h ^ 2) * g1 ^ 2 ≤ (x * (100 / 49) + h ^ 2) * (D * N) :=
    mul_le_mul h2 hg (by positivity) (by positivity)
  linarith

lemma E2_aux {l c κ D y d om : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 0.7072) (hl2 : l ^ 2 ≤ 1 / 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2.18) (hD : 0 ≤ D) (hD1 : D ≤ 0.095) (hy : 0 ≤ y) (hy1 : y ≤ 0.3083)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 0.3083) (hom0 : 0 ≤ om) (hom : om ≤ 1 + 5 / 2 * D) :
    (l * om + c * (κ * D) * y + l * (κ * D) * d) ^ 2 ≤ 0.5 + D * (2.93 + 3.82 * (y + 0.7072 * d)) := by
  obtain ⟨A, hA⟩ : ∃ A, A = l * (1 + 5 / 2 * D) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = y + 0.7072 * d := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hw1 : w ≤ 0.5264 := by rw [hw]; linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hA1 : A ≤ 0.8752 := by
    rw [hA]
    have := mul_le_mul hl1 (show 1 + 5 / 2 * D ≤ 1.2375 by linarith) (by positivity) (by norm_num)
    linarith
  have hA2 : A ^ 2 ≤ 0.5 + 2.797 * D := by
    have e1 : (1 + 5 / 2 * D) ^ 2 ≤ 1 + 5.594 * D := by
      linarith [mul_nonneg hD (sub_nonneg.2 hD1)]
    have e2 : A ^ 2 ≤ 1 / 2 * (1 + 5.594 * D) := by
      rw [hA, mul_pow]
      exact mul_le_mul hl2 e1 (by positivity) (by norm_num)
    linarith
  have s1 : l * om + c * (κ * D) * y + l * (κ * D) * d ≤ A + 2.18 * D * w := by
    have e1 : l * om ≤ A := by rw [hA]; exact mul_le_mul_of_nonneg_left hom hl0
    have e2 : κ * D ≤ 2.18 * D := mul_le_mul_of_nonneg_right hκ hD
    have e3 : c * (κ * D) * y ≤ 2.18 * D * y := by
      apply mul_le_mul_of_nonneg_right _ hy
      have := mul_le_mul hc1 e2 (by positivity) (by norm_num : (0:ℝ) ≤ 1)
      linarith
    have e4 : l * (κ * D) * d ≤ 0.7072 * (2.18 * D) * d := by
      apply mul_le_mul_of_nonneg_right _ hd0
      exact mul_le_mul hl1 e2 (by positivity) (by norm_num)
    rw [hw]; linarith
  have s0 : 0 ≤ l * om + c * (κ * D) * y + l * (κ * D) * d := by positivity
  have s2 : (l * om + c * (κ * D) * y + l * (κ * D) * d) ^ 2 ≤ (A + 2.18 * D * w) ^ 2 := by gcongr
  have hDw : 0 ≤ D * w := by positivity
  have s3 : A * (D * w) ≤ 0.8752 * (D * w) := mul_le_mul_of_nonneg_right hA1 hDw
  have s4 : (D * w) * (D * w) ≤ D * (0.095 * 0.2771) := by
    have e1 : w * w ≤ 0.2771 := by
      have := mul_le_mul hw1 hw1 hw0 (by norm_num : (0:ℝ) ≤ 0.5264)
      linarith
    have e2 : D * (w * w) ≤ 0.095 * 0.2771 := mul_le_mul hD1 e1 (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_left e2 hD
    linarith
  rw [← hw]
  linarith

lemma E3_aux {P b d Q D : ℝ} (hbd : b ^ 2 + d ^ 2 = D) : (P * b + d * Q) ^ 2 ≤ D * (P ^ 2 + Q ^ 2) := by
  rw [← hbd]; linarith [sq_nonneg (P * d - b * Q)]

set_option maxHeartbeats 2000000 in
theorem RL {l c κ D x h y d b n gm P a G G2 om T M p0 : ℝ} (hl0 : 0 ≤ l) (hl2 : l ^ 2 ≤ 1 / 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2.18 * c)
    (hD : 0 ≤ D) (hh : 0 ≤ h) (hy : 0 ≤ y) (hyx : y ^ 2 = x) (hT : T = D + x + h ^ 2) (hT1 : T ≤ 0.095)
    (hd0 : 0 ≤ d) (hbd : b ^ 2 + d ^ 2 = D) (hn : n ^ 2 ≤ G2 * (D * (x + h ^ 2)))
    (ha1 : a ≤ y) (ha2 : -y ≤ a) (hG0 : 0 ≤ G) (hG : G ^ 2 = G2)
    (hG2 : G2 = 25 * c ^ 2 + 10 * (c * κ * a) + κ ^ 2 * x)
    (hM : M = 1 + 2 * l * (1 - c ^ 2))
    (hgm0 : 0 ≤ gm)
    (hgm : gm ^ 2 = (1 - 5 / 2 * D * M) ^ 2 - 2 * (1 - 5 / 2 * D * M) * (c * (κ * D)) * a + (c * (κ * D)) ^ 2 * x)
    (hp0 : p0 = (1 + l) * (1 - 5 / 2 * D) - 5 * l * c ^ 2 * x)
    (hP : P ^ 2 = p0 ^ 2 - 2 * p0 * (c * κ * a) * ((1 + l) * D + l * x) + (c * κ * ((1 + l) * D + l * x)) ^ 2 * x)
    (hom0 : 0 ≤ om) (hom : om ≤ 1 + 5 / 2 * D) :
    0 ≤ (1 - T) * (1 + 5 * D * M) - (1 - 2 * T) * (1 + (5 / 2 * D) ^ 2 + (κ * D) ^ 2 * (x + h ^ 2) / 2 + n ^ 2 / 2
        - c * (1 - 5 / 2 * D) * (κ * D) * a + l ^ 2 * (1 - T) * (1 - c ^ 2) * G2 * D)
      - ((y * gm + h * ((1 + l) * n + l * (κ * D) * b)) ^ 2
        + (h * (l * om + c * (κ * D) * y + l * (κ * D) * d)) ^ 2
        + (P * b + d * (l * c * G * (y * h) + (1 + l) * n)) ^ 2
        + (((1 + l) * c * (κ * D) * b + l * c * n) * h) ^ 2) := by
  have hx : 0 ≤ x := by rw [← hyx]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = h ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  rw [← hr] at hT hn ⊢
  have hl1 : l ≤ 0.7072 := by nlinarith
  have hD1 : D ≤ 0.095 := by linarith
  have hx1 : x ≤ 0.095 := by linarith
  have hy1 : y ≤ 0.3083 := by nlinarith
  have hd2 : d ^ 2 ≤ D := by linarith [sq_nonneg b]
  have hb2 : b ^ 2 ≤ D := by linarith [sq_nonneg d]
  have hd1 : d ≤ 0.3083 := by nlinarith
  have hκ1 : κ ≤ 2.18 := by linarith
  have hC1 : c ^ 2 ≤ 1 := by nlinarith
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith [mul_nonneg hl0 (sub_nonneg.2 hC1)]
  have hM2 : M ≤ 2.4144 := by rw [hM]; nlinarith [mul_nonneg hl0 (sq_nonneg c)]
  have hnu := nu_aux hD hD1 hM1 hM2
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hcκ : c * κ ≤ 2.18 * c ^ 2 := by nlinarith
  have hcκ0 : 0 ≤ c * κ := by positivity
  have hz1 : c * κ * a ≤ 2.18 * c ^ 2 * y := by
    have e1 : c * κ * a ≤ c * κ * y := mul_le_mul_of_nonneg_left ha1 hcκ0
    have e2 : c * κ * y ≤ 2.18 * c ^ 2 * y := mul_le_mul_of_nonneg_right hcκ hy
    linarith
  have hz2 : -(2.18 * c ^ 2 * y) ≤ c * κ * a := by
    have e1 : c * κ * (-y) ≤ c * κ * a := mul_le_mul_of_nonneg_left ha2 hcκ0
    have e2 : c * κ * y ≤ 2.18 * c ^ 2 * y := mul_le_mul_of_nonneg_right hcκ hy
    linarith
  have hG20 : 0 ≤ G2 := by rw [← hG]; positivity
  have Q := Qpos (z := c * κ * a) hl0 hl2 hc0 hc1 hκ0 hκ hD hx hr0 hT hT1 hy hyx hd0 hd2 hz1 hz2 hG2 hG20 hM hp0 hP
  -- gm ≤ 1
  have hgm1 : gm ^ 2 ≤ 1 := by
    have e0 : c * (κ * D) * y ≤ 5 / 2 * D * M := by
      have e1 : c * κ * y ≤ 2.18 * 0.3083 := by
        have e3 : c * κ ≤ 2.18 := by linarith
        exact mul_le_mul e3 hy1 hy (by norm_num)
      have e2 : D * (c * κ * y) ≤ D * (5 / 2 * M) := mul_le_mul_of_nonneg_left (by linarith) hD
      linarith
    have e5 : 0 ≤ (1 - 5 / 2 * D * M) * (c * (κ * D)) := mul_nonneg hnu.1 (by positivity)
    have e6 : gm ^ 2 ≤ (1 - 5 / 2 * D * M + c * (κ * D) * y) ^ 2 := by
      rw [hgm, ← hyx]
      linarith [mul_le_mul_of_nonneg_left ha2 e5]
    have e7 : 0 ≤ 1 - 5 / 2 * D * M + c * (κ * D) * y := add_nonneg hnu.1 (by positivity)
    have e8 : (1 - 5 / 2 * D * M + c * (κ * D) * y) ^ 2 ≤ 1 := by
      apply pow_le_one₀ e7; linarith
    linarith
  obtain ⟨F, hF⟩ : ∃ F, F = x + r := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hg1 : ((1 + l) * n + l * (κ * D) * b) ^ 2 ≤ D * (1.1 * (1 + l) ^ 2 * G2 * F + 11 * l ^ 2 * κ ^ 2 * D ^ 2) := by
    have e1 := sq_add_le (p := (1 + l) * n) (q := l * (κ * D) * b)
    have e2 : (1 + l) ^ 2 * n ^ 2 ≤ (1 + l) ^ 2 * (G2 * (D * F)) := by
      rw [hF]; exact mul_le_mul_of_nonneg_left hn (by positivity)
    have e3 : (l * (κ * D)) ^ 2 * b ^ 2 ≤ (l * (κ * D)) ^ 2 * D := mul_le_mul_of_nonneg_left hb2 (by positivity)
    linarith
  have E1 := E1_aux (h := h) hyx hg1 hgm1 hx
  rw [← hr] at E1
  have E2 : (h * (l * om + c * (κ * D) * y + l * (κ * D) * d)) ^ 2 ≤ r * (0.5 + D * (2.93 + 3.82 * (y + 0.7072 * d))) := by
    rw [mul_pow, ← hr]
    exact mul_le_mul_of_nonneg_left (E2_aux hl0 hl1 hl2 hc0 hc1 hκ0 hκ1 hD hD1 hy hy1 hd0 hd1 hom0 hom) hr0
  have E3 := E3_aux (P := P) (Q := l * c * G * (y * h) + (1 + l) * n) hbd
  have hQ : (l * c * G * (y * h) + (1 + l) * n) ^ 2 ≤ G2 * (x * r + 5.83 * D * F) := by
    have e1 : (l * c * G * (y * h) + (1 + l) * n) ^ 2 ≤ 2 * (l * c * G * (y * h)) ^ 2 + 2 * ((1 + l) * n) ^ 2 := by
      linarith [sq_nonneg (l * c * G * (y * h) - (1 + l) * n)]
    have e2 : (l * c * G * (y * h)) ^ 2 = (l ^ 2 * c ^ 2) * (G2 * (x * r)) := by
      rw [← hG, ← hyx, hr]; ring
    have e3 : l ^ 2 * c ^ 2 ≤ 1 / 2 * 1 := mul_le_mul hl2 hC1 (by positivity) (by norm_num)
    have e4 : (l ^ 2 * c ^ 2) * (G2 * (x * r)) ≤ 1 / 2 * 1 * (G2 * (x * r)) :=
      mul_le_mul_of_nonneg_right e3 (by positivity)
    have e5 : (1 + l) ^ 2 ≤ 2.915 := by linarith only [hl1, hl2]
    have e6 : (1 + l) ^ 2 * n ^ 2 ≤ 2.915 * (G2 * (D * F)) := by
      rw [hF]; exact mul_le_mul e5 hn (by positivity) (by norm_num)
    linarith
  have hQ' := mul_le_mul_of_nonneg_left hQ hD
  have E4 : (((1 + l) * c * (κ * D) * b + l * c * n) * h) ^ 2 ≤
      D * (r * (11 * (1 + l) ^ 2 * κ ^ 2 * D ^ 2 + 1.1 * l ^ 2 * G2 * F)) := by
    have e1 := sq_add_le (p := l * c * n) (q := (1 + l) * c * (κ * D) * b)
    have e2 : c ^ 2 * (l ^ 2 * n ^ 2) ≤ 1 * (l ^ 2 * (G2 * (D * F))) := by
      rw [hF]
      exact mul_le_mul hC1 (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity) (by norm_num)
    have e3 : c ^ 2 * (((1 + l) * (κ * D)) ^ 2 * b ^ 2) ≤ 1 * (((1 + l) * (κ * D)) ^ 2 * D) :=
      mul_le_mul hC1 (mul_le_mul_of_nonneg_left hb2 (by positivity)) (by positivity) (by norm_num)
    have e4 : ((1 + l) * c * (κ * D) * b + l * c * n) ^ 2 ≤
        D * (11 * (1 + l) ^ 2 * κ ^ 2 * D ^ 2 + 1.1 * l ^ 2 * G2 * F) := by linarith
    rw [mul_pow, ← hr]
    have := mul_le_mul_of_nonneg_right e4 hr0
    linarith
  have hn' : (1 - 2 * T) * (n ^ 2 / 2) ≤ (1 - 2 * T) * (G2 * (D * F) / 2) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [hF]; linarith
  have Q' := mul_nonneg hD Q
  rw [← hF] at Q' ⊢
  have hgx : x * gm ^ 2 = x - D * (x * (5 * M - 25 / 4 * D * M ^ 2 + 2 * (1 - 5 / 2 * D * M) * (c * κ * a) - c ^ 2 * κ ^ 2 * D * x)) := by
    rw [hgm]; ring
  rw [hgx] at E1
  have hTF : T = D + F := by rw [hT, hF]; ring
  have hFx : F = x + r := hF
  rw [hTF] at hn' Q' ⊢
  linarith only [E1, E2, E3, E4, hQ', hn', Q', hFx, hr0]

end QBW

namespace QBW
open Matrix

section nrm
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
noncomputable def nrm (M : Matrix m n ℂ) : ℝ := Real.sqrt (F M)
lemma nrm_nonneg (M : Matrix m n ℂ) : 0 ≤ nrm M := Real.sqrt_nonneg _
lemma nrm_sq (M : Matrix m n ℂ) : nrm M ^ 2 = F M := Real.sq_sqrt (F_nonneg _)
lemma nrm_add_le (M N : Matrix m n ℂ) : nrm (M + N) ≤ nrm M + nrm N := by
  have h := R_le M N
  have h1 : R M N ≤ nrm M * nrm N := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (nrm_nonneg _) (nrm_nonneg _)))
    rw [mul_pow, nrm_sq, nrm_sq]; exact h
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (add_nonneg (nrm_nonneg _) (nrm_nonneg _)))
  rw [nrm_sq, F_add, add_sq, nrm_sq, nrm_sq]; linarith
lemma nrm_smul (c : ℂ) (M : Matrix m n ℂ) : nrm (c • M) = ‖c‖ * nrm M := by
  unfold nrm; rw [F_smul, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
lemma nrm_mul_le (M : Matrix l m ℂ) (N : Matrix m n ℂ) : nrm (M * N) ≤ nrm M * nrm N := by
  unfold nrm; rw [← Real.sqrt_mul (F_nonneg _)]; exact Real.sqrt_le_sqrt (F_mul_le _ _)
lemma nrm_conjT (M : Matrix m n ℂ) : nrm Mᴴ = nrm M := by unfold nrm; rw [F_conjT]
end nrm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- geometric data in the non-degenerate case -/
structure Geo (B : Matrix ι ι ℂ) (v u g up f : Matrix ι Unit ℂ) (s c t : ℝ) (eps : ℂ) : Prop where
  fr : Frame B v u s
  hg : gᴴ * g = 1
  hvg : vᴴ * g = 0
  ct : c ^ 2 + t ^ 2 = 1
  hu : u = (c : ℂ) • v + (t : ℂ) • g
  hup : up = (t : ℂ) • v - (c : ℂ) • g
  hf : f = (B - (s : ℂ) • (u * vᴴ))ᴴ * up
  heps : upᴴ * ((B - (s : ℂ) • (u * vᴴ)) * g) = eps • (1 : Matrix Unit Unit ℂ)

namespace Geo
variable {B : Matrix ι ι ℂ} {v u g up f : Matrix ι Unit ℂ} {s c t : ℝ} {eps : ℂ}

lemma ctc (G : Geo B v u g up f s c t eps) : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast G.ct
lemma hgv (G : Geo B v u g up f s c t eps) : gᴴ * v = 0 := by
  have := congrArg conjTranspose G.hvg; simpa using this
lemma hvu (G : Geo B v u g up f s c t eps) : vᴴ * u = (c : ℂ) • 1 := by
  rw [G.hu, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, G.fr.hv, G.hvg]; simp
lemma hgu (G : Geo B v u g up f s c t eps) : gᴴ * u = (t : ℂ) • 1 := by
  rw [G.hu, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, G.hgv, G.hg]; simp
lemma hvup (G : Geo B v u g up f s c t eps) : vᴴ * up = (t : ℂ) • 1 := by
  rw [G.hup, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, G.fr.hv, G.hvg]; simp
lemma hgup (G : Geo B v u g up f s c t eps) : gᴴ * up = (-c : ℂ) • 1 := by
  rw [G.hup, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, G.hgv, G.hg]; simp
lemma huv (G : Geo B v u g up f s c t eps) : uᴴ * v = (c : ℂ) • 1 := by
  have := congrArg conjTranspose G.hvu; simpa using this
lemma hug (G : Geo B v u g up f s c t eps) : uᴴ * g = (t : ℂ) • 1 := by
  have := congrArg conjTranspose G.hgu; simpa using this
lemma hupv (G : Geo B v u g up f s c t eps) : upᴴ * v = (t : ℂ) • 1 := by
  have := congrArg conjTranspose G.hvup; simpa using this
lemma hupg (G : Geo B v u g up f s c t eps) : upᴴ * g = (-c : ℂ) • 1 := by
  have := congrArg conjTranspose G.hgup; simpa using this
lemma hupup (G : Geo B v u g up f s c t eps) : upᴴ * up = 1 := by
  have h0 : upᴴ * up = upᴴ * ((t : ℂ) • v - (c : ℂ) • g) := congrArg (upᴴ * ·) G.hup
  rw [h0, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, G.hupv, G.hupg, smul_smul, smul_smul,
    ← sub_smul]
  have : (t : ℂ) * t - c * (-c) = 1 := by linear_combination G.ctc
  rw [this, one_smul]
lemma huup (G : Geo B v u g up f s c t eps) : uᴴ * up = 0 := by
  rw [G.hup, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, G.huv, G.hug, smul_smul, smul_smul, mul_comm, sub_self]
lemma hupu (G : Geo B v u g up f s c t eps) : upᴴ * u = 0 := by
  have := congrArg conjTranspose G.huup; simpa using this
lemma v_eq (G : Geo B v u g up f s c t eps) : v = (c : ℂ) • u + (t : ℂ) • up := by
  rw [G.hu, G.hup]
  match_scalars <;> first | ring1 | linear_combination -G.ctc
lemma g_eq (G : Geo B v u g up f s c t eps) : g = (t : ℂ) • u - (c : ℂ) • up := by
  rw [G.hu, G.hup]
  match_scalars <;> first | ring1 | linear_combination -G.ctc

end Geo
end QBW

namespace QBW
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma conj_zero {x y : Matrix ι Unit ℂ} (h : xᴴ * y = 0) : yᴴ * x = 0 := by
  have := congrArg conjTranspose h; simpa using this

lemma nrm_unit_scalar (z : ℂ) : nrm (z • (1 : Matrix Unit Unit ℂ)) = ‖z‖ := by
  rw [nrm_smul]
  have : F (1 : Matrix Unit Unit ℂ) = 1 := by simp [F]
  unfold nrm; rw [this]; simp

set_option maxHeartbeats 4000000 in
theorem neg_main {A B : Matrix ι ι ℂ} {v u g up f : Matrix ι Unit ℂ} {s c t : ℝ} {eps : ℂ}
    (G : Geo B v u g up f s c t eps) (hs : 0 < s) (hB : F B = 1) (hT1 : 1 - s ^ 2 ≤ 0.095)
    (l : ℝ) (hl0 : 0 ≤ l) (hl2 : l ^ 2 ≤ 1 / 2) (hc0 : 0 ≤ c) :
    0 ≤ F A - F (B * A) - F (A * B) + 2 * F (((-l : ℝ) : ℂ) • (B * A) + ((1 + l : ℝ) : ℂ) • (A * B)) := by
  have hct := G.ctc
  have hfr := G.fr
  obtain ⟨Bp, hBp⟩ : ∃ Bp, Bp = B - (s : ℂ) • (u * vᴴ) := ⟨_, rfl⟩
  have hf : f = Bpᴴ * up := by rw [hBp]; exact G.hf
  have heps : upᴴ * (Bp * g) = eps • (1 : Matrix Unit Unit ℂ) := by rw [hBp]; exact G.heps
  have hBpv : Bp * v = 0 := by rw [hBp]; exact hfr.hB'v
  have huBp : uᴴ * Bp = 0 := by rw [hBp]; exact hfr.huB'
  have hupBp : upᴴ * Bp = fᴴ := by rw [hf]; simp
  have hFBp : F Bp = 1 - s ^ 2 := by rw [hBp, hfr.F_B', hB]
  have hBpup : Bp * up = (-c : ℂ) • (Bp * g) := by
    rw [G.hup, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hBpv]; simp
  have hBpu : Bp * u = (t : ℂ) • (Bp * g) := by
    rw [G.hu, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hBpv]; simp
  have hfg : fᴴ * g = eps • 1 := by rw [← hupBp, Matrix.mul_assoc, heps]
  have hfv : fᴴ * v = 0 := by rw [← hupBp, Matrix.mul_assoc, hBpv, Matrix.mul_zero]
  have hfu : fᴴ * u = ((t : ℂ) * eps) • 1 := by
    rw [G.hu, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hfv, hfg]; simp [smul_smul]
  have hfup : fᴴ * up = (-(c : ℂ) * eps) • 1 := by
    rw [G.hup, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hfv, hfg]; simp [smul_smul]
  have hvf : vᴴ * f = 0 := conj_zero hfv
  have hgf : gᴴ * f = (star eps) • 1 := by
    have := congrArg conjTranspose hfg; simpa using this
  have hvBp : vᴴ * Bp = (t : ℂ) • fᴴ := by
    have e : vᴴ = (c : ℂ) • uᴴ + (t : ℂ) • upᴴ := by
      have := congrArg conjTranspose G.v_eq; simpa using this
    rw [e, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, huBp, hupBp]; simp
  have hgBp : gᴴ * Bp = (-c : ℂ) • fᴴ := by
    have e : gᴴ = (t : ℂ) • uᴴ - (c : ℂ) • upᴴ := by
      have := congrArg conjTranspose G.g_eq; simpa using this
    rw [e, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, huBp, hupBp]; simp
  -- parameters
  obtain ⟨T, hT⟩ : ∃ T, T = 1 - s ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = T - F f := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 5 * l * c / ((1 + l) * s) := ⟨_, rfl⟩
  have hκs : (1 + l) * s * κ = 5 * l * c := by rw [hκ]; field_simp
  have hκsc : ((1 : ℂ) + l) * s * κ = 5 * l * c := by exact_mod_cast hκs
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k = 5 * c + κ * eps := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Bp * f - ((F f : ℝ) : ℂ) • up := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (-k) • q := ⟨_, rfl⟩
  have huq : uᴴ * q = 0 := by
    rw [hq, Matrix.mul_sub, ← Matrix.mul_assoc, huBp, Matrix.mul_smul, G.huup]; simp
  have hupq : upᴴ * q = 0 := by
    rw [hq, Matrix.mul_sub, ← Matrix.mul_assoc, hupBp, Matrix.mul_smul, G.hupup, self_mul]; simp
  have hvq : vᴴ * q = 0 := by
    have e : vᴴ = (c : ℂ) • uᴴ + (t : ℂ) • upᴴ := by
      have := congrArg conjTranspose G.v_eq; simpa using this
    rw [e, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, huq, hupq]; simp
  have hgq : gᴴ * q = 0 := by
    have e : gᴴ = (t : ℂ) • uᴴ - (c : ℂ) • upᴴ := by
      have := congrArg conjTranspose G.g_eq; simpa using this
    rw [e, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, huq, hupq]; simp
  have hun : uᴴ * n = 0 := by rw [hn, Matrix.mul_smul, huq, smul_zero]
  have hupn : upᴴ * n = 0 := by rw [hn, Matrix.mul_smul, hupq, smul_zero]
  have hvn : vᴴ * n = 0 := by rw [hn, Matrix.mul_smul, hvq, smul_zero]
  have hgn : gᴴ * n = 0 := by rw [hn, Matrix.mul_smul, hgq, smul_zero]
  have hnv := conj_zero hvn
  have hng := conj_zero hgn
  have hnu := conj_zero hun
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 5 / 2 * D := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k1, k1 = κ * D := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 = ((1 + ν : ℝ) : ℂ) • v + ((k1 * t : ℝ) : ℂ) • f := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, x2 = ((1 - ν : ℝ) : ℂ) • g - ((c * k1 : ℝ) : ℂ) • f := ⟨_, rfl⟩
  have hx1c : x1ᴴ = ((1 + ν : ℝ) : ℂ) • vᴴ + ((k1 * t : ℝ) : ℂ) • fᴴ := by rw [hx1]; simp
  have hx2c : x2ᴴ = ((1 - ν : ℝ) : ℂ) • gᴴ - ((c * k1 : ℝ) : ℂ) • fᴴ := by rw [hx2]; simp
  obtain ⟨N, hN⟩ : ∃ N, N = x1 * vᴴ + x2 * gᴴ + g * nᴴ := ⟨_, rfl⟩
  have hNc : Nᴴ = v * x1ᴴ + g * x2ᴴ + n * gᴴ := by rw [hN]; simp
  obtain ⟨om, hom⟩ : ∃ om, om = 1 - ν * (2 * c ^ 2 - 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + 2 * l * (1 - c ^ 2) := ⟨_, rfl⟩
  -- N^* v, N^* u
  have hNv : Nᴴ * v = ((1 + ν : ℝ) : ℂ) • v := by
    rw [hNc, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hx1c, hx2c,
      Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      hfr.hv, hfv, G.hgv]
    simp
  have hNu : Nᴴ * u = ((1 + ν * (2 * c ^ 2 - 1) : ℝ) : ℂ) • u + ((t : ℂ) * (k * D)) • up + (t : ℂ) • n := by
    rw [hNc, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hx1c, hx2c,
      Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      hfu, G.hvu, G.hgu, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
    rw [G.hu, G.hup, hk, hk1, hν]
    push_cast
    match_scalars
    · linear_combination (-5 * D * c : ℂ) * hct
    · ring
    · ring
  have hBf : Bp * f = q + ((F f : ℝ) : ℂ) • up := by rw [hq]; abel
  have hTD : T = D + F f := by rw [hD]; ring
  have hTDc : (T : ℂ) = D + ((F f : ℝ) : ℂ) := by rw [hTD]; push_cast; ring
  have hTlt : T < 1 / 2 := by rw [hT]; linarith
  -- J v
  have hJv : (((1 + l : ℝ) : ℂ) • (B * Nᴴ) + ((-l : ℝ) : ℂ) • (Nᴴ * B)) * v = ((s * (1 + ν * M) : ℝ) : ℂ) • u +
      (-(l * s * t : ℂ) * k) • ((T : ℂ) • up - (B - (s : ℂ) • (u * vᴴ)) * ((B - (s : ℂ) • (u * vᴴ))ᴴ * up)) := by
    rw [← hBp, ← hf, hBf, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      hNv, hfr.hBv, Matrix.mul_smul, Matrix.mul_smul, hfr.hBv, hNu, hn, hTDc, hM]
    push_cast
    match_scalars <;> ring
  have hvB : vᴴ * B = (t : ℂ) • fᴴ + ((s : ℂ) * c) • vᴴ := by
    have e : B = Bp + (s : ℂ) • (u * vᴴ) := by rw [hBp]; abel
    rw [e, Matrix.mul_add, hvBp, Matrix.mul_smul, ← Matrix.mul_assoc, G.hvu, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have hgB : gᴴ * B = (-c : ℂ) • fᴴ + ((s : ℂ) * t) • vᴴ := by
    have e : B = Bp + (s : ℂ) • (u * vᴴ) := by rw [hBp]; abel
    rw [e, Matrix.mul_add, hgBp, Matrix.mul_smul, ← Matrix.mul_assoc, G.hgu, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have hvN : vᴴ * Nᴴ = x1ᴴ := by
    rw [hNc, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hfr.hv, G.hvg, hvn]
    simp
  have huN : uᴴ * Nᴴ = ((c * (1 + ν) : ℝ) : ℂ) • vᴴ + ((t * (1 - ν) : ℝ) : ℂ) • gᴴ := by
    rw [hNc, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      G.huv, G.hug, hun, hx1c, hx2c]
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul]
    push_cast
    module
  have hJu : uᴴ * (((1 + l : ℝ) : ℂ) • (B * Nᴴ) + ((-l : ℝ) : ℂ) • (Nᴴ * B)) =
      (((s * ((1 + l) * (1 + ν) - l * (1 + ν * (2 * c ^ 2 - 1))) : ℝ)) : ℂ) • vᴴ := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hfr.huB,
      huN, Matrix.smul_mul, hvN, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hvB, hgB, hx1c, hk1, hν]
    push_cast
    match_scalars
    · linear_combination (-(l : ℂ) * s * (1 - 5 / 2 * D)) * hct
    · linear_combination ((D : ℂ) * t) * hκsc
  -- H
  obtain ⟨H, hH⟩ : ∃ H, H = (1 - u * uᴴ) * (((1 + l : ℝ) : ℂ) • (B * Nᴴ) + ((-l : ℝ) : ℂ) • (Nᴴ * B)) * (1 - v * vᴴ) := ⟨_, rfl⟩
  have hBpN : Bp * Nᴴ * (1 - v * vᴴ) = Bp * g * x2ᴴ + Bp * n * gᴴ := by
    have e1 : Bp * Nᴴ = Bp * g * x2ᴴ + Bp * n * gᴴ := by
      rw [hNc, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBpv]
      simp
    have e2 : x2ᴴ * v = 0 := by
      rw [hx2c, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, G.hgv, hfv]; simp
    rw [e1, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_assoc _ x2ᴴ v, e2,
      Matrix.mul_assoc _ gᴴ v, G.hgv]
    simp
  have hUNB : (1 - u * uᴴ) * Nᴴ * Bp = up * ((om : ℂ) • fᴴ + (k1 : ℂ) • (fᴴ * Bp)) - (c : ℂ) • (n * fᴴ) := by
    have e1 : (1 - u * uᴴ) * v = (t : ℂ) • up := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, G.huv, Matrix.mul_smul, Matrix.mul_one]
      nth_rewrite 1 [G.v_eq]; abel
    have e2 : (1 - u * uᴴ) * g = (-c : ℂ) • up := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, G.hug, Matrix.mul_smul, Matrix.mul_one]
      nth_rewrite 1 [G.g_eq]; module
    have e3 : (1 - u * uᴴ) * n = n := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hun]; simp
    have a1 : x1ᴴ * Bp = ((1 + ν : ℝ) : ℂ) • ((t : ℂ) • fᴴ) + ((k1 * t : ℝ) : ℂ) • (fᴴ * Bp) := by
      rw [hx1c, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hvBp]
    have a2 : x2ᴴ * Bp = ((1 - ν : ℝ) : ℂ) • ((-c : ℂ) • fᴴ) - ((c * k1 : ℝ) : ℂ) • (fᴴ * Bp) := by
      rw [hx2c, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hgBp]
    rw [hNc, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, e2, e3,
      Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc _ x1ᴴ, Matrix.mul_assoc _ x2ᴴ, Matrix.mul_assoc n, hgBp,
      a1, a2, hom]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    push_cast
    match_scalars
    · linear_combination (1 + (ν : ℂ)) * hct
    · linear_combination (k1 : ℂ) * hct
    · ring
  have hH2 : H = ((1 + l : ℝ) : ℂ) • (Bp * g * x2ᴴ + Bp * n * gᴴ) -
      (l : ℂ) • (up * ((om : ℂ) • fᴴ + (k1 : ℂ) • (fᴴ * Bp)) - (c : ℂ) • (n * fᴴ)) := by
    rw [hH, ← hBpN, ← hUNB, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, ← Matrix.mul_assoc, hfr.B_left, ← hBp, Matrix.mul_assoc _ _ (1 - v * vᴴ) , ← Matrix.mul_assoc (1 - u * uᴴ) Nᴴ B,
      Matrix.mul_assoc _ B (1 - v * vᴴ), hfr.B_right, ← hBp]
    push_cast
    module
  -- pieces
  obtain ⟨Pu, hPu⟩ : ∃ Pu : Matrix ι ι ℂ, Pu = 1 - up * upᴴ := ⟨_, rfl⟩
  obtain ⟨Pg, hPg⟩ : ∃ Pg : Matrix ι ι ℂ, Pg = 1 - g * gᴴ := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = Pu * (Bp * g) := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B3, B3 = Pu * Bp * Pg := ⟨_, rfl⟩
  obtain ⟨fo, hfo⟩ : ∃ fo, fo = Pg * f := ⟨_, rfl⟩
  have hPuup : Pu * up = 0 := by rw [hPu]; exact mul_proj G.hupup
  have hupPu : upᴴ * Pu = 0 := by rw [hPu]; exact proj_mul G.hupup
  have hPgg : Pg * g = 0 := by rw [hPg]; exact mul_proj G.hg
  have hgPg : gᴴ * Pg = 0 := by rw [hPg]; exact proj_mul G.hg
  have hPun : Pu * n = n := by rw [hPu, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hupn]; simp
  have hPgn : Pg * n = n := by rw [hPg, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hgn]; simp
  have hPgc : Pgᴴ = Pg := by rw [hPg]; simp
  have hfoc : foᴴ = fᴴ * Pg := by rw [hfo, conjTranspose_mul, hPgc]
  have hfoc2 : foᴴ = fᴴ - eps • gᴴ := by
    rw [hfoc, hPg, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hfg]; simp
  have hfc : fᴴ = eps • gᴴ + foᴴ := by rw [hfoc2]; abel
  have hfeq : f = (star eps) • g + fo := by
    have := congrArg conjTranspose hfc; simpa using this
  have hee : Bp * g = eps • up + b2 := by
    rw [hb2, hPu, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, heps]; simp
  have hPgfo : Pg * fo = fo := by
    rw [hfo, hPg, ← Matrix.mul_assoc]
    congr 1
    have := mul_proj G.hg
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, this]; simp
  have hfoup : foᴴ * up = 0 := by
    rw [hfoc2, Matrix.sub_mul, hfup, Matrix.smul_mul, G.hgup, smul_smul, ← sub_smul]
    have : -(c : ℂ) * eps - eps * -c = 0 := by ring
    rw [this, zero_smul]
  have hgb2 : gᴴ * b2 = 0 := by
    have : b2 = Bp * g - eps • up := by rw [hee]; abel
    rw [this, Matrix.mul_sub, ← Matrix.mul_assoc, hgBp, Matrix.smul_mul, hfg, Matrix.mul_smul, G.hgup,
      smul_smul, smul_smul, ← sub_smul]
    have : -(c : ℂ) * eps - eps * -c = 0 := by ring
    rw [this, zero_smul]
  have hfob2 : fᴴ * b2 = foᴴ * b2 := by rw [hfc, Matrix.add_mul, Matrix.smul_mul, hgb2]; simp
  have hfon : fᴴ * n = foᴴ * n := by rw [hfc, Matrix.add_mul, Matrix.smul_mul, hgn]; simp
  have hfoPu : foᴴ * Pu = foᴴ := by
    rw [hPu, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hfoup]; simp
  have hfBpPg : fᴴ * Bp * Pg = (-(c : ℂ) * eps) • foᴴ + foᴴ * B3 := by
    have e1 : foᴴ * Bp * Pg = foᴴ * B3 := by
      rw [hB3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hfoPu]
    conv_lhs => rw [hfc]
    rw [Matrix.add_mul, Matrix.add_mul, e1, Matrix.smul_mul, hgBp, Matrix.smul_mul, Matrix.smul_mul, ← hfoc, smul_smul]
    congr 2; ring
  have hPuBn : Pu * (Bp * n) = B3 * n := by rw [hB3, Matrix.mul_assoc _ Pg, hPgn, Matrix.mul_assoc]
  have hq2 : q = (star eps) • b2 + B3 * fo := by
    have e1 : q = Pu * (Bp * f) := by
      rw [hBf, Matrix.mul_add, Matrix.mul_smul, hPuup, hPu, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hupq]
      simp
    have e2 : B3 * fo = Pu * (Bp * fo) := by rw [hB3, Matrix.mul_assoc _ Pg, hPgfo, Matrix.mul_assoc]
    rw [e1, e2, hb2]
    conv_lhs => rw [hfeq]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  -- real parameters
  obtain ⟨x, hx⟩ : ∃ x, x = ‖eps‖ ^ 2 := ⟨_, rfl⟩
  have hxc : eps * star eps = (x : ℂ) := by
    rw [hx, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  have hFf : F f = x + nrm fo ^ 2 := by
    rw [pyth_left g G.hg f, hgf, ← hPg, ← hfo, nrm_sq, hx, F_smul]
    have : F (1 : Matrix Unit Unit ℂ) = 1 := by simp [F]
    rw [this]; simp
  have hD2 : D = F (Pu * Bp) := by
    have := pyth_left up G.hupup Bp
    rw [hupBp, F_conjT, hFBp, ← hPu] at this
    rw [hD, hT]; linarith
  have hD0 : 0 ≤ D := by rw [hD2]; exact F_nonneg _
  have hD3 : nrm b2 ^ 2 + nrm B3 ^ 2 = D := by
    rw [nrm_sq, nrm_sq, hD2, pyth_right g G.hg (Pu * Bp), ← hPg, hb2, hB3, Matrix.mul_assoc Pu Bp g]
  have hFn : nrm n ^ 2 ≤ ‖k‖ ^ 2 * (D * (x + nrm fo ^ 2)) := by
    have e1 : q = Pu * Bp * f := by
      rw [Matrix.mul_assoc, hBf, Matrix.mul_add, Matrix.mul_smul, hPuup, hPu, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hupq]
      simp
    rw [nrm_sq, hn, F_smul, norm_neg, ← hFf, hD2, e1]
    exact mul_le_mul_of_nonneg_left (F_mul_le _ _) (by positivity)
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hk10 : 0 ≤ k1 := by rw [hk1]; positivity
  have hs2 : s ^ 2 = 1 - T := by rw [hT]; ring
  have hTle : T ≤ 0.095 := by rw [hT]; exact hT1
  have hc1 : c ≤ 1 := by nlinarith [G.ct, sq_nonneg t]
  have hκle : κ ≤ 2.18 * c := by
    have h1 : l ≤ 0.70711 := by nlinarith
    have h2 : 0.9513 ≤ s := by nlinarith
    have h3 : 5 * l ≤ 2.18 * ((1 + l) * s) := by
      have : (1 + l) * 0.9513 ≤ (1 + l) * s := mul_le_mul_of_nonneg_left h2 (by linarith)
      nlinarith
    rw [hκ, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h3 hc0]
  have hnorm : ∀ p q : ℝ, ‖(p : ℂ) - (q : ℂ) * eps‖ ^ 2 = p ^ 2 - 2 * p * q * eps.re + q ^ 2 * x := by
    intro p q
    rw [hx, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  have hom0 : 0 ≤ om := by
    rw [hom, hν]
    have : 2 * c ^ 2 - 1 ≤ 1 := by nlinarith
    have hDle : D ≤ 0.095 := by rw [hD]; linarith [F_nonneg f]
    nlinarith [mul_le_mul_of_nonneg_left this hD0]
  have hom1 : om ≤ 1 + 5 / 2 * D := by
    rw [hom, hν]; nlinarith [mul_nonneg hD0 (sq_nonneg c)]
  -- norm of H
  obtain ⟨gm, hgm⟩ : ∃ gm, gm = ‖((1 - 5 / 2 * D * M : ℝ) : ℂ) - ((c * (κ * D) : ℝ) : ℂ) * eps‖ := ⟨_, rfl⟩
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = (1 + l) * (1 - 5 / 2 * D) - 5 * l * c ^ 2 * x := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = ((p0 : ℝ) : ℂ) - ((c * κ * ((1 + l) * D + l * x) : ℝ) : ℂ) * eps := ⟨_, rfl⟩
  have hFH : F H ≤ (‖eps‖ * gm + nrm fo * ((1 + l) * nrm n + l * (κ * D) * nrm b2)) ^ 2
        + (nrm fo * (l * om + c * (κ * D) * ‖eps‖ + l * (κ * D) * nrm B3)) ^ 2
        + (‖p‖ * nrm b2 + nrm B3 * (l * c * ‖k‖ * (‖eps‖ * nrm fo) + (1 + l) * nrm n)) ^ 2
        + (((1 + l) * c * (κ * D) * nrm b2 + l * c * nrm n) * nrm fo) ^ 2 := by
    have hx2g : x2ᴴ * g = (((1 - ν : ℝ) : ℂ) - ((c * k1 : ℝ) : ℂ) * eps) • 1 := by
      rw [hx2c, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, G.hg, hfg, smul_smul, ← sub_smul]
    have hx2Pg : x2ᴴ * Pg = (-(c * k1 : ℂ)) • foᴴ := by
      rw [hx2c, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hgPg, ← hfoc]
      push_cast; simp
    have hrow : upᴴ * H = ((1 + l : ℝ) : ℂ) • (eps • x2ᴴ + (foᴴ * n) * gᴴ) -
        (l : ℂ) • ((om : ℂ) • fᴴ + (k1 : ℂ) • (fᴴ * Bp)) := by
      rw [hH2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
        ← Matrix.mul_assoc upᴴ (Bp * g), heps, ← Matrix.mul_assoc upᴴ (Bp * n), ← Matrix.mul_assoc upᴴ Bp, hupBp, hfon,
        ← Matrix.mul_assoc upᴴ up, G.hupup, Matrix.mul_smul, ← Matrix.mul_assoc upᴴ n, hupn]
      simp
    have hPuH : Pu * H = ((1 + l : ℝ) : ℂ) • (b2 * x2ᴴ + B3 * n * gᴴ) + ((l : ℂ) * c) • (n * fᴴ) := by
      rw [hH2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
        ← Matrix.mul_assoc Pu (Bp * g), ← hb2, ← Matrix.mul_assoc Pu (Bp * n), hPuBn, ← Matrix.mul_assoc Pu up, hPuup,
        Matrix.mul_smul, ← Matrix.mul_assoc Pu n, hPun, Matrix.zero_mul]
      module
    have q1 : upᴴ * H * g = (eps * (((1 - 5 / 2 * D * M : ℝ) : ℂ) - ((c * (κ * D) : ℝ) : ℂ) * eps)) • (1 : Matrix Unit Unit ℂ) +
        (((1 + l : ℝ) : ℂ) • (foᴴ * n) + ((-(l * k1) : ℝ) : ℂ) • (foᴴ * b2)) := by
      have e1 : fᴴ * Bp * g = (-(c : ℂ) * eps * eps) • 1 + foᴴ * b2 := by
        rw [Matrix.mul_assoc, hee, Matrix.mul_add, Matrix.mul_smul, hfup, hfob2, smul_smul]
        congr 2; ring
      rw [hrow, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.smul_mul, hx2g, Matrix.mul_assoc _ gᴴ g, G.hg, Matrix.mul_one, hfg, e1, hom, hk1, hν, hM]
      push_cast
      match_scalars <;> ring
    have q2 : upᴴ * H * Pg = (-((l * om : ℝ) + ((c * k1 : ℝ) : ℂ) * eps)) • foᴴ + ((-(l * k1) : ℝ) : ℂ) • (foᴴ * B3) := by
      rw [hrow, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.smul_mul, hx2Pg, Matrix.mul_assoc _ gᴴ Pg, hgPg, Matrix.mul_zero, ← hfoc, hfBpPg]
      push_cast
      match_scalars <;> ring
    have q3 : Pu * H * g = p • b2 + (((1 + l : ℝ) : ℂ) • (B3 * n) + (-((l * c : ℝ) : ℂ) * k * eps) • (B3 * fo)) := by
      have e1 : (n * fᴴ) * g = eps • n := by rw [Matrix.mul_assoc, hfg]; simp
      have e2 : n = (-k * star eps) • b2 + (-k) • (B3 * fo) := by
        rw [hn, hq2, smul_add, smul_smul]
      rw [hPuH, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc b2, hx2g,
        Matrix.mul_assoc _ gᴴ g, G.hg, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, e1]
      nth_rewrite 2 [e2]
      rw [hp, hp0, hk, hk1, hν]
      push_cast
      match_scalars
      · linear_combination (-(l : ℂ) * c * (5 * c + κ * eps)) * hxc
      · ring
      · ring
    have q4 : Pu * H * Pg = (((-((1 + l) * c * k1) : ℝ) : ℂ) • b2 + ((l * c : ℝ) : ℂ) • n) * foᴴ := by
      rw [hPuH, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc b2, hx2Pg,
        Matrix.mul_assoc _ gᴴ Pg, hgPg, Matrix.mul_zero, Matrix.mul_assoc n, ← hfoc, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_smul]
      push_cast
      match_scalars <;> ring
    have hk1' : κ * D = k1 := hk1.symm
    have habs : ∀ r : ℝ, 0 ≤ r → ‖((r : ℝ) : ℂ)‖ = r := fun r hr => by simp [abs_of_nonneg hr]
    have habs' : ∀ r : ℝ, 0 ≤ r → ‖((-r : ℝ) : ℂ)‖ = r := fun r hr => by simp [abs_of_nonneg hr]
    have n0 : ∀ M' : Matrix ι Unit ℂ, nrm M'ᴴ = nrm M' := fun M' => nrm_conjT M'
    have r1 : nrm (upᴴ * H * g) ≤ ‖eps‖ * gm + nrm fo * ((1 + l) * nrm n + l * (κ * D) * nrm b2) := by
      rw [q1]
      refine (nrm_add_le _ _).trans (add_le_add ?_ ((nrm_add_le _ _).trans ?_))
      · rw [nrm_unit_scalar, norm_mul, hgm]
      · rw [nrm_smul, nrm_smul, habs _ (by positivity), habs' _ (by positivity), hk1']
        have a1 := nrm_mul_le foᴴ n
        have a2 := nrm_mul_le foᴴ b2
        rw [n0] at a1 a2
        have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 1 + l by linarith)
        have b2' := mul_le_mul_of_nonneg_left a2 (show 0 ≤ l * k1 by positivity)
        linarith
    have r2 : nrm (upᴴ * H * Pg) ≤ nrm fo * (l * om + c * (κ * D) * ‖eps‖ + l * (κ * D) * nrm B3) := by
      rw [q2]
      refine (nrm_add_le _ _).trans ?_
      rw [nrm_smul, nrm_smul, habs' _ (by positivity), hk1', norm_neg, n0]
      have a1 : ‖((l * om : ℝ) : ℂ) + ((c * k1 : ℝ) : ℂ) * eps‖ ≤ l * om + c * k1 * ‖eps‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, habs _ (by positivity), habs _ (by positivity)]
      have a2 := nrm_mul_le foᴴ B3
      rw [n0] at a2
      have b1 := mul_le_mul_of_nonneg_right a1 (nrm_nonneg fo)
      have b2' := mul_le_mul_of_nonneg_left a2 (show 0 ≤ l * k1 by positivity)
      linarith
    have r3 : nrm (Pu * H * g) ≤ ‖p‖ * nrm b2 + nrm B3 * (l * c * ‖k‖ * (‖eps‖ * nrm fo) + (1 + l) * nrm n) := by
      rw [q3]
      refine (nrm_add_le _ _).trans (add_le_add (nrm_smul _ _).le ((nrm_add_le _ _).trans ?_))
      rw [nrm_smul, nrm_smul, habs _ (by positivity), norm_mul, norm_mul, norm_neg, habs _ (by positivity)]
      have b1 := mul_le_mul_of_nonneg_left (nrm_mul_le B3 n) (show 0 ≤ 1 + l by linarith)
      have b2' := mul_le_mul_of_nonneg_left (nrm_mul_le B3 fo) (show 0 ≤ l * c * ‖k‖ * ‖eps‖ by positivity)
      linarith
    have r4 : nrm (Pu * H * Pg) ≤ ((1 + l) * c * (κ * D) * nrm b2 + l * c * nrm n) * nrm fo := by
      rw [q4]
      refine (nrm_mul_le _ _).trans ?_
      rw [n0]
      refine mul_le_mul_of_nonneg_right ((nrm_add_le _ _).trans ?_) (nrm_nonneg _)
      rw [nrm_smul, nrm_smul, habs' _ (by positivity), habs _ (by positivity), hk1']
    have e1 : F H = nrm (upᴴ * H * g) ^ 2 + nrm (upᴴ * H * Pg) ^ 2 + nrm (Pu * H * g) ^ 2 + nrm (Pu * H * Pg) ^ 2 := by
      rw [nrm_sq, nrm_sq, nrm_sq, nrm_sq, pyth_left up G.hupup H, ← hPu, pyth_right g G.hg (upᴴ * H),
        pyth_right g G.hg (Pu * H), ← hPg]
      ring
    rw [e1]
    have := nrm_nonneg (upᴴ * H * g)
    have := nrm_nonneg (upᴴ * H * Pg)
    have := nrm_nonneg (Pu * H * g)
    have := nrm_nonneg (Pu * H * Pg)
    gcongr
  -- F N
  have hFx1 : F x1 = (1 + ν) ^ 2 + k1 ^ 2 * t ^ 2 * F f := by
    rw [hx1, F_add, F_rsmul, F_rsmul, F_one_of hfr.hv, R_smul_right, conjTranspose_smul, Matrix.smul_mul, hvf]
    simp only [smul_zero, trace_zero, mul_zero, Complex.zero_re]; ring
  have hFx2 : F x2 = (1 - ν) ^ 2 + c ^ 2 * k1 ^ 2 * F f - 2 * (1 - ν) * (c * k1) * eps.re := by
    have e0 : x2 = ((1 - ν : ℝ) : ℂ) • g + ((-(c * k1) : ℝ) : ℂ) • f := by rw [hx2]; push_cast; module
    rw [e0, F_add, F_rsmul, F_rsmul, F_one_of G.hg, R_smul_right, conjTranspose_smul, Matrix.smul_mul, hgf]
    simp [trace]
    ring
  have hFN : F N = F x1 + F x2 + F n := by
    have e1 : N * v = x1 := by
      rw [hN, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hfr.hv, G.hgv, hnv]
      simp
    have e2 : N * (1 - v * vᴴ) = x2 * gᴴ + g * nᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e1, hN]; abel
    have e3 : (x2 * gᴴ + g * nᴴ) * g = x2 := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, G.hg, hng]; simp
    have e4 : (x2 * gᴴ + g * nᴴ) * (1 - g * gᴴ) = g * nᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e3]; abel
    have e5 : F (g * nᴴ) = F n := by
      rw [← F_conjT (g * nᴴ), conjTranspose_mul, conjTranspose_conjTranspose]; exact F_col_mul_unit n G.hg
    rw [pyth_right v hfr.hv N, e1, e2, pyth_right g G.hg (x2 * gᴴ + g * nᴴ), e3, e4, e5]; ring
  have hFN2 : F N / 2 = 1 + (5 / 2 * D) ^ 2 + (κ * D) ^ 2 * (x + nrm fo ^ 2) / 2 + nrm n ^ 2 / 2 -
      c * (1 - 5 / 2 * D) * (κ * D) * eps.re := by
    have ht2 : t ^ 2 = 1 - c ^ 2 := by linarith [G.ct]
    rw [hFN, hFx1, hFx2, ht2, ← hFf, nrm_sq, hk1, hν]; ring
  have hTx : T = D + x + nrm fo ^ 2 := by rw [hTD, hFf]; ring
  have hre := Complex.abs_re_le_norm eps
  have key := RL (l := l) (c := c) (κ := κ) (D := D) (x := x) (h := nrm fo) (y := ‖eps‖) (d := nrm B3) (b := nrm b2)
    (n := nrm n) (gm := gm) (P := ‖p‖) (a := eps.re) (G := ‖k‖) (G2 := ‖k‖ ^ 2) (om := om) (T := T) (M := M) (p0 := p0)
    hl0 hl2 hc0 hc1 hκ0 hκle hD0 (nrm_nonneg _) (norm_nonneg _) hx.symm hTx hTle (nrm_nonneg _) hD3 hFn
    (abs_le.1 hre).2 (abs_le.1 hre).1 (norm_nonneg _) rfl
    (by
      have e : k = ((5 * c : ℝ) : ℂ) - ((-κ : ℝ) : ℂ) * eps := by rw [hk]; push_cast; ring
      rw [e, hnorm]; ring)
    hM (by rw [hgm]; exact norm_nonneg _) (by rw [hgm, hnorm]) hp0 (by rw [hp, hnorm]; ring) hom0 hom1
  have hk2 : ‖(-(l * s * t : ℂ) * k)‖ ^ 2 = l ^ 2 * s ^ 2 * t ^ 2 * ‖k‖ ^ 2 := by
    rw [norm_mul, norm_neg, mul_pow, norm_mul, norm_mul, mul_pow, mul_pow]; simp
  refine cert hfr hB T hT hTlt (-l) (1 + l) N up (-(l * s * t : ℂ) * k) (s * (1 + ν * M)) ((1 - 2 * T) / s) _ G.huup hJv hJu ?_
  rw [← hBp, ← hf, ← hH, hk2, F_one_of G.hupup]
  have hc2 : 0 < 1 - 2 * T := by linarith
  have e : 2 * ((1 - 2 * T) / s) * (s * (1 + ν * M)) - (1 - 2 * T) - ((1 - 2 * T) / s) ^ 2 * (F N / 2 +
      l ^ 2 * s ^ 2 * t ^ 2 * ‖k‖ ^ 2 * (T * 1 - F f) + F H / (1 - 2 * T)) =
      ((1 - 2 * T) / s ^ 2) * (s ^ 2 * (1 + 2 * ν * M) - ((1 - 2 * T) * (F N / 2 +
      l ^ 2 * s ^ 2 * t ^ 2 * ‖k‖ ^ 2 * (T * 1 - F f)) + F H)) := by
    have hsn := hs.ne'
    field_simp
    ring
  rw [e]
  apply mul_nonneg (by positivity)
  have ht2 : t ^ 2 = 1 - c ^ 2 := by linarith [G.ct]
  have hDF : T * 1 - F f = D := by rw [hD]; ring
  rw [hFN2, hs2, ht2, hDF, hν]
  linarith only [key, hFH]

end QBW

namespace QBW
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem neg_case {A B : Matrix ι ι ℂ} {v u : Matrix ι Unit ℂ} {s : ℝ} (h : Frame B v u s)
    (hs : 0 < s) (hB : F B = 1) (hT1 : 1 - s ^ 2 ≤ 0.095) (l : ℝ) (hl0 : 0 ≤ l) (hl2 : l ^ 2 ≤ 1 / 2)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : trace (vᴴ * u) = (c : ℂ)) :
    0 ≤ F A - F (B * A) - F (A * B) + 2 * F (((-l : ℝ) : ℂ) • (B * A) + ((1 + l : ℝ) : ℂ) • (A * B)) := by
  rcases exists_g h.hv h.hu with hu | ⟨g, t, ht, hg, hvg, hug, hct⟩
  · rw [hc] at hu
    have hc2 : c ^ 2 = 1 := by
      have h1 : F u = c ^ 2 * F v := by conv_lhs => rw [hu, F_rsmul]
      rw [F_one_of h.hu, F_one_of h.hv] at h1; linarith
    have hc1 : c = 1 := by nlinarith
    have huv : u = v := by rw [hu, hc1]; simp
    subst huv
    have hvB := h.huB
    have e1 : u * uᴴ * u = u := by rw [Matrix.mul_assoc, h.hv, Matrix.mul_one]
    have e2 : uᴴ * (u * uᴴ) = uᴴ := by rw [← Matrix.mul_assoc, h.hv, Matrix.one_mul]
    have hNc : (u * uᴴ)ᴴ = u * uᴴ := by simp
    have hc' : 0 < 1 - 2 * (1 - s ^ 2) := by linarith
    refine cert h hB (1 - s ^ 2) rfl (by linarith) (-l) (1 + l) (u * uᴴ) 0 0 s ((1 - 2 * (1 - s ^ 2)) / s) s (by simp) ?_ ?_ ?_
    · rw [hNc, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc B, e1, Matrix.mul_assoc _ B, h.hBv,
        Matrix.mul_smul, e1, smul_smul, smul_smul, ← add_smul]
      have : ((1 + l : ℝ) : ℂ) * s + ((-l : ℝ) : ℂ) * s = (s : ℂ) := by push_cast; ring
      rw [this]; simp
    · rw [hNc, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ (u * uᴴ), e2,
        hvB, Matrix.smul_mul, e2, smul_smul, smul_smul, ← add_smul]
      have : ((1 + l : ℝ) : ℂ) * s + ((-l : ℝ) : ℂ) * s = (s : ℂ) := by push_cast; ring
      rw [this]
    · have hH0 : (1 - u * uᴴ) * (((1 + l : ℝ) : ℂ) • (B * (u * uᴴ)ᴴ) + ((-l : ℝ) : ℂ) • ((u * uᴴ)ᴴ * B)) * (1 - u * uᴴ) = 0 := by
        have z1 : u * uᴴ * (1 - u * uᴴ) = 0 := by rw [Matrix.mul_assoc, proj_mul h.hv, Matrix.mul_zero]
        have z2 : (1 - u * uᴴ) * (u * uᴴ) = 0 := by rw [← Matrix.mul_assoc, mul_proj h.hv, Matrix.zero_mul]
        rw [hNc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          ← Matrix.mul_assoc (1 - u * uᴴ) (u * uᴴ), z2, Matrix.mul_assoc (1 - u * uᴴ), Matrix.mul_assoc B, z1]
        simp
      have hF0 : F (0 : Matrix ι ι ℂ) = 0 := by simp [F]
      rw [hH0, hF0, F_col_mul_unit u h.hv, F_one_of h.hv]
      have hsn := hs.ne'
      have e : 2 * ((1 - 2 * (1 - s ^ 2)) / s) * s - (1 - 2 * (1 - s ^ 2)) - ((1 - 2 * (1 - s ^ 2)) / s) ^ 2 * (1 / 2 +
        ‖(0 : ℂ)‖ ^ 2 * ((1 - s ^ 2) * F (0 : Matrix ι Unit ℂ) - F ((B - (s : ℂ) • (u * uᴴ))ᴴ * (0 : Matrix ι Unit ℂ))) +
          0 / (1 - 2 * (1 - s ^ 2))) =
        ((1 - 2 * (1 - s ^ 2)) / s ^ 2) * (1 / 2) := by
        simp only [norm_zero]
        field_simp
        ring
      rw [e]; positivity
  · rw [hc] at hug hct
    have hct' : c ^ 2 + t ^ 2 = 1 := by simpa using hct
    exact neg_main (g := g) (up := (t : ℂ) • v - (c : ℂ) • g) (f := (B - (s : ℂ) • (u * vᴴ))ᴴ * ((t : ℂ) • v - (c : ℂ) • g))
      (c := c) (t := t) (eps := trace (((t : ℂ) • v - (c : ℂ) • g)ᴴ * ((B - (s : ℂ) • (u * vᴴ)) * g)))
      ⟨h, hg, hvg, hct', hug, rfl, rfl, unit_eq _⟩ hs hB hT1 l hl0 hl2 hc0

lemma F_mul_le_of {σ : ℝ} {B : Matrix ι ι ℂ} (h : ∀ y : Matrix ι Unit ℂ, F (B * y) ≤ σ * F y) (A : Matrix ι ι ℂ) :
    F (B * A) ≤ σ * F A := by
  have hcol : ∀ M : Matrix ι ι ℂ, F M = ∑ j, F (Matrix.of fun i (_ : Unit) => M i j) := by
    intro M
    rw [F_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [F_eq_sum]; simp
  rw [hcol (B * A), hcol A, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := h (Matrix.of fun i (_ : Unit) => A i j)
  have e : (B * (Matrix.of fun i (_ : Unit) => A i j)) = (Matrix.of fun i (_ : Unit) => (B * A) i j) := by
    ext i k; simp [Matrix.mul_apply]
  rwa [e] at this

lemma exists_diag (B : Matrix ι ι ℂ) : ∃ (U : Matrix ι ι ℂ) (d : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Bᴴ * B = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
  have hH : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  refine ⟨(hH.eigenvectorUnitary : Matrix ι ι ℂ), hH.eigenvalues, ?_, ?_, ?_⟩
  · have := hH.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  · have := hH.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this

lemma exists_top [Nonempty ι] (B : Matrix ι ι ℂ) : ∃ (v : Matrix ι Unit ℂ) (σ : ℝ), vᴴ * v = 1 ∧
    Bᴴ * (B * v) = (σ : ℂ) • v ∧ ∀ y : Matrix ι Unit ℂ, F (B * y) ≤ σ * F y := by
  obtain ⟨U, dd, hUU, hUU', hsp⟩ := exists_diag B
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ dd Finset.univ_nonempty
  obtain ⟨E, hE⟩ : ∃ E : Matrix ι Unit ℂ, E = Matrix.of fun i _ => if i = i0 then 1 else 0 := ⟨_, rfl⟩
  have hEE : Eᴴ * E = 1 := by
    ext a b; simp [Matrix.mul_apply, hE]
  have hdE : diagonal (fun i => (dd i : ℂ)) * E = (dd i0 : ℂ) • E := by
    ext i k
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, hE, smul_eq_mul, Matrix.of_apply]
    split_ifs with h
    · rw [h]
    · simp
  refine ⟨U * E, dd i0, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, hEE]
  · rw [← Matrix.mul_assoc, hsp, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, Matrix.mul_assoc, hdE,
      Matrix.mul_smul]
  · intro y
    set z := Uᴴ * y with hz
    have hFz : F z = F y := by
      unfold F
      rw [hz, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU', Matrix.one_mul]
    have h1 : F (B * y) = ∑ i, dd i * ‖z i ()‖ ^ 2 := by
      have e1 : (B * y)ᴴ * (B * y) = zᴴ * (diagonal (fun i => (dd i : ℂ)) * z) := by
        have : (B * y)ᴴ * (B * y) = yᴴ * (Bᴴ * B) * y := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        rw [this, hsp, hz, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      unfold F
      rw [e1, trace_eq_sum, Complex.re_sum]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diagonal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    have h2 : F z = ∑ i, ‖z i ()‖ ^ 2 := by rw [F_eq_sum]; simp
    rw [h1, ← hFz, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ _)) (by positivity)

lemma op_conj {σ : ℝ} {B : Matrix ι ι ℂ} (hσ : 0 ≤ σ) (h : ∀ y : Matrix ι Unit ℂ, F (B * y) ≤ σ * F y)
    (y : Matrix ι Unit ℂ) : F (Bᴴ * y) ≤ σ * F y := by
  have h1 : F (Bᴴ * y) = R y (B * (Bᴴ * y)) := by
    unfold F R; rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h2 := R_le y (B * (Bᴴ * y))
  have h3 := h (Bᴴ * y)
  rw [← h1] at h2
  have h4 : F (Bᴴ * y) ^ 2 ≤ F y * (σ * F (Bᴴ * y)) := h2.trans (mul_le_mul_of_nonneg_left h3 (F_nonneg _))
  rcases eq_or_lt_of_le (F_nonneg (Bᴴ * y)) with h0 | h0
  · rw [← h0]; exact mul_nonneg hσ (F_nonneg _)
  · nlinarith

/-- a frame from a top singular vector -/
lemma exists_frame [Nonempty ι] (B : Matrix ι ι ℂ) (hB : F B = 1) : ∃ (v u : Matrix ι Unit ℂ) (s : ℝ), 0 < s ∧
    Frame B v u s ∧ ∀ y : Matrix ι Unit ℂ, F (B * y) ≤ s ^ 2 * F y := by
  obtain ⟨v, σ, hv, hσv, hσ⟩ := exists_top B
  have hσ0 : 0 < σ := by
    have := F_mul_le_of hσ 1
    rw [Matrix.mul_one, hB] at this
    by_contra hcon
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 hcon)) (F_nonneg (1 : Matrix ι ι ℂ))
    linarith
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ0
  have hs2 : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ0.le
  set s := Real.sqrt σ with hsdef
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hσc : (σ : ℂ) = (s : ℂ) * s := by rw [← hs2]; push_cast; ring
  refine ⟨v, ((s⁻¹ : ℝ) : ℂ) • (B * v), s, hs, ⟨hv, ?_, ?_, ?_⟩, ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_mul, Matrix.mul_assoc, hσv,
      Matrix.mul_smul, hv, smul_smul, smul_smul]
    have : star ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * (σ : ℂ) = 1 := by
      rw [hσc]; simp; field_simp
    rw [this, one_smul]
  · rw [smul_smul]
    have : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp
    rw [this, one_smul]
  · rw [Matrix.mul_smul, hσv, smul_smul]
    have : ((s⁻¹ : ℝ) : ℂ) * (σ : ℂ) = s := by rw [hσc]; push_cast; field_simp
    rw [this]
  · intro y; rw [hs2]; exact hσ y

theorem Phi_pos [Nonempty ι] {A B : Matrix ι ι ℂ} (hA : F A = 1) (hB : F B = 1) (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (hlm : lam + mu = 1) :
    F (B * A) + F (A * B) - 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) ≤ 1 := by
  obtain ⟨v, u, s, hs, hfr, hop⟩ := exists_frame B hB
  rcases lt_or_ge (1 - s ^ 2) (1 / 2) with h | h
  · have := pos_case (A := A) hfr hs hB h lam mu hl hm hlm
    rw [hA] at this; linarith
  · have h1 := F_mul_le_of hop A
    have h2 : F (A * B) ≤ s ^ 2 * F A := by
      have := F_mul_le_of (op_conj (by positivity) hop) Aᴴ
      rwa [← conjTranspose_mul, F_conjT, F_conjT] at this
    have h3 := F_nonneg ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B))
    rw [hA] at h1 h2
    linarith

lemma far_aux {l p r w : ℝ} (hl0 : 0 ≤ l) (hl2 : l ^ 2 ≤ 1 / 2) (hp2 : p ^ 2 ≤ 0.8283)
    (hw : w ≤ p * r) : 0 ≤ 1 - p ^ 2 - r ^ 2 + 2 * (l ^ 2 * p ^ 2 + (1 + l) ^ 2 * r ^ 2 - 2 * l * (1 + l) * w) := by
  have hl1 : l ≤ 0.70711 := by nlinarith
  have hk : 0 < 1 + 4 * l + 2 * l ^ 2 := by positivity
  have h1 : 0 ≤ l * (1 + l) * (p * r - w) := mul_nonneg (by positivity) (by linarith)
  have h2 : 0.8283 * (1 + 2 * l) ^ 2 ≤ 1 + 4 * l + 2 * l ^ 2 := by nlinarith
  have h3 : p ^ 2 * (1 + 2 * l) ^ 2 ≤ 1 + 4 * l + 2 * l ^ 2 :=
    (mul_le_mul_of_nonneg_right hp2 (by positivity)).trans h2
  have h4 : 0 ≤ (1 + 4 * l + 2 * l ^ 2) * (1 - (1 - 2 * l ^ 2) * p ^ 2 + (1 + 4 * l + 2 * l ^ 2) * r ^ 2 - 4 * l * (1 + l) * (p * r)) := by
    have e : (1 + 4 * l + 2 * l ^ 2) * (1 - (1 - 2 * l ^ 2) * p ^ 2 + (1 + 4 * l + 2 * l ^ 2) * r ^ 2 - 4 * l * (1 + l) * (p * r)) =
      ((1 + 4 * l + 2 * l ^ 2) - p ^ 2 * (1 + 2 * l) ^ 2) + ((1 + 4 * l + 2 * l ^ 2) * r - 2 * l * (1 + l) * p) ^ 2 := by ring
    rw [e]; have := sq_nonneg ((1 + 4 * l + 2 * l ^ 2) * r - 2 * l * (1 + l) * p); linarith
  have h5 := nonneg_of_mul_nonneg_right h4 hk
  linarith

theorem Phi_neg_aux {A B : Matrix ι ι ℂ} {v u : Matrix ι Unit ℂ} {s : ℝ} (hA : F A = 1) (hB : F B = 1)
    (hs : 0 < s) (hfr : Frame B v u s) (hop : ∀ y : Matrix ι Unit ℂ, F (B * y) ≤ s ^ 2 * F y)
    (hAv : F (Aᴴ * v) ≤ s ^ 2) (l : ℝ) (hl0 : 0 ≤ l) (hl2 : l ^ 2 ≤ 1 / 2) :
    F (B * A) + F (A * B) - 2 * F (((-l : ℝ) : ℂ) • (B * A) + ((1 + l : ℝ) : ℂ) • (A * B)) ≤ 1 := by
  rcases le_or_gt (1 - s ^ 2) 0.095 with h | h
  · -- phase
    set c := trace (vᴴ * u) with hc
    obtain ⟨w, hw1, hw2⟩ : ∃ w : ℂ, star w * w = 1 ∧ w * c = (‖c‖ : ℂ) := by
      by_cases h0 : c = 0
      · exact ⟨1, by simp, by simp [h0]⟩
      · have hn : (‖c‖ : ℂ) ≠ 0 := by simpa using h0
        refine ⟨star c / ‖c‖, ?_, ?_⟩
        · have : c * star c = (‖c‖ : ℂ) * ‖c‖ := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
          have e : star (star c / (‖c‖ : ℂ)) = c / ‖c‖ := by
            rw [star_div₀, star_star]; simp
          rw [e, div_mul_div_comm, this, div_self (mul_ne_zero hn hn)]
        · have : star c * c = (‖c‖ : ℂ) * ‖c‖ := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
          field_simp
          rw [pow_two]; exact this
    have hwn : ‖w‖ ^ 2 = 1 := by
      have h1 : ((‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]; exact hw1
      exact_mod_cast h1
    have hfr' : Frame (w • B) v (w • u) s := by
      refine ⟨hfr.hv, ?_, ?_, ?_⟩
      · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hfr.hu, smul_smul, hw1, one_smul]
      · rw [Matrix.smul_mul, hfr.hBv, smul_comm]
      · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hfr.hBu, smul_smul, hw1, one_smul]
    have key := neg_case (A := A) hfr' hs (by rw [F_smul, hwn, hB]; norm_num) h l hl0 hl2 ‖c‖ (norm_nonneg _)
      (by rw [Matrix.mul_smul, trace_smul, ← hc, smul_eq_mul, hw2])
    have e1 : F (w • B * A) = F (B * A) := by rw [Matrix.smul_mul, F_smul, hwn, one_mul]
    have e2 : F (A * w • B) = F (A * B) := by rw [Matrix.mul_smul, F_smul, hwn, one_mul]
    have e3 : F (((-l : ℝ) : ℂ) • (w • B * A) + ((1 + l : ℝ) : ℂ) • (A * w • B)) =
        F (((-l : ℝ) : ℂ) • (B * A) + ((1 + l : ℝ) : ℂ) • (A * B)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm _ w, smul_comm _ w, ← smul_add, F_smul, hwn, one_mul]
    rw [e1, e2, e3, hA] at key
    linarith
  · have hX : F (B * A) ≤ 0.8283 := by
      rcases le_or_gt (1 / 2) (1 - s ^ 2) with h2 | h2
      · have h1 := F_mul_le_of hop A
        rw [hA] at h1; linarith
      · have k1 : F (B * A) = s ^ 2 * F (vᴴ * A) + F ((B - (s : ℂ) • (u * vᴴ)) * ((1 - v * vᴴ) * A)) := by
          rw [pyth_left u hfr.hu (B * A), ← Matrix.mul_assoc, hfr.huB, Matrix.smul_mul, F_rsmul, ← Matrix.mul_assoc,
            hfr.B_left]
          congr 2
          rw [Matrix.sub_mul 1, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc v, ← Matrix.mul_assoc _ v, hfr.hB'v]
          simp
        have k2 := F_mul_le (B - (s : ℂ) • (u * vᴴ)) ((1 - v * vᴴ) * A)
        rw [hfr.F_B', hB] at k2
        have k3 := pyth_left v hfr.hv A
        rw [hA] at k3
        have k4 : F (vᴴ * A) = F (Aᴴ * v) := by rw [← F_conjT (vᴴ * A)]; simp
        rw [k4] at k1 k3
        have k5 : F ((1 - v * vᴴ) * A) = 1 - F (Aᴴ * v) := by linarith
        rw [k5] at k2
        nlinarith [mul_nonneg (show 0 ≤ 2 * s ^ 2 - 1 by linarith) (sub_nonneg.2 hAv)]
    have hR := R_le (B * A) (A * B)
    have hw : R (B * A) (A * B) ≤ nrm (B * A) * nrm (A * B) := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (nrm_nonneg _) (nrm_nonneg _)))
      rw [mul_pow, nrm_sq, nrm_sq]; exact hR
    have := far_aux (p := nrm (B * A)) (r := nrm (A * B)) hl0 hl2 (by rw [nrm_sq]; exact hX) hw
    rw [nrm_sq, nrm_sq] at this
    rw [F_add, F_rsmul, F_rsmul, R_smul_right, conjTranspose_smul, Matrix.smul_mul, trace_smul]
    have e : (((1 + l : ℝ) : ℂ) * star (((-l : ℝ) : ℂ)) • trace ((B * A)ᴴ * (A * B))).re = -(l * (1 + l)) * R (B * A) (A * B) := by
      unfold R; simp; ring
    rw [e]; linarith

theorem Phi_neg [Nonempty ι] {A B : Matrix ι ι ℂ} (hA : F A = 1) (hB : F B = 1) (l : ℝ) (hl0 : 0 ≤ l) (hl2 : l ^ 2 ≤ 1 / 2) :
    F (B * A) + F (A * B) - 2 * F (((-l : ℝ) : ℂ) • (B * A) + ((1 + l : ℝ) : ℂ) • (A * B)) ≤ 1 := by
  obtain ⟨v, u, s, hs, hfr, hop⟩ := exists_frame B hB
  obtain ⟨v', u', s', hs', hfr', hop'⟩ := exists_frame Aᴴ (by rw [F_conjT, hA])
  rcases le_total (s' ^ 2) (s ^ 2) with h | h
  · refine Phi_neg_aux hA hB hs hfr hop ?_ l hl0 hl2
    have := hop' v
    rw [F_one_of hfr.hv] at this; linarith
  · have key := Phi_neg_aux (A := Bᴴ) (B := Aᴴ) (by rw [F_conjT, hB]) (by rw [F_conjT, hA]) hs' hfr' hop'
      (by rw [conjTranspose_conjTranspose]
          have := hop v'
          rw [F_one_of hfr'.hv] at this; linarith) l hl0 hl2
    have e1 : F (Aᴴ * Bᴴ) = F (B * A) := by rw [← conjTranspose_mul, F_conjT]
    have e2 : F (Bᴴ * Aᴴ) = F (A * B) := by rw [← conjTranspose_mul, F_conjT]
    have e3 : F (((-l : ℝ) : ℂ) • (Aᴴ * Bᴴ) + ((1 + l : ℝ) : ℂ) • (Bᴴ * Aᴴ)) =
        F (((-l : ℝ) : ℂ) • (B * A) + ((1 + l : ℝ) : ℂ) • (A * B)) := by
      rw [← F_conjT (((-l : ℝ) : ℂ) • (B * A) + ((1 + l : ℝ) : ℂ) • (A * B))]; simp
    rw [e1, e2, e3] at key
    exact key

theorem Phi_hom [Nonempty ι] (A B : Matrix ι ι ℂ) (lam mu : ℝ) (hlm : lam + mu = 1)
    (h : (0 ≤ lam ∧ 0 ≤ mu) ∨ (lam ≤ 0 ∧ lam ^ 2 ≤ 1 / 2)) :
    F (B * A) + F (A * B) - 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) ≤ F A * F B := by
  have unit : ∀ A B : Matrix ι ι ℂ, F A = 1 → F B = 1 →
      F (B * A) + F (A * B) - 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) ≤ 1 := by
    intro A B hA hB
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Phi_pos hA hB lam mu h1 h2 hlm
    · have := Phi_neg hA hB (-lam) (by linarith) (by linarith [neg_sq lam])
      rw [neg_neg] at this
      have e : (1 + -lam : ℝ) = mu := by linarith
      rw [e] at this; exact this
  have z : ∀ M : Matrix ι ι ℂ, F M = 0 → M = 0 := fun M => F_eq_zero
  have hF0 : F (0 : Matrix ι ι ℂ) = 0 := by simp [F]
  rcases eq_or_lt_of_le (F_nonneg A) with hA | hA
  · have hA0 := z A hA.symm
    subst hA0; simp [hF0]
  rcases eq_or_lt_of_le (F_nonneg B) with hB | hB
  · have hB0 := z B hB.symm
    subst hB0; simp [hF0]
  set α := (Real.sqrt (F A))⁻¹ with hα
  set β := (Real.sqrt (F B))⁻¹ with hβ
  have hα2 : α ^ 2 * F A = 1 := by rw [hα, inv_pow, Real.sq_sqrt hA.le]; field_simp
  have hβ2 : β ^ 2 * F B = 1 := by rw [hβ, inv_pow, Real.sq_sqrt hB.le]; field_simp
  have key := unit ((α : ℂ) • A) ((β : ℂ) • B) (by rw [F_rsmul, hα2]) (by rw [F_rsmul, hβ2])
  have e1 : (β : ℂ) • B * (α : ℂ) • A = ((α * β : ℝ) : ℂ) • (B * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rw [mul_comm]
  have e2 : (α : ℂ) • A * (β : ℂ) • B = ((α * β : ℝ) : ℂ) • (A * B) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rfl
  rw [e1, e2, smul_comm _ (((α * β : ℝ) : ℂ)), smul_comm _ (((α * β : ℝ) : ℂ)), ← smul_add, F_rsmul, F_rsmul, F_rsmul] at key
  set W := F (B * A) + F (A * B) - 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) with hW
  have hab : (α * β) ^ 2 * (F A * F B) = 1 := by
    rw [mul_pow]; calc α ^ 2 * β ^ 2 * (F A * F B) = (α ^ 2 * F A) * (β ^ 2 * F B) := by ring
      _ = 1 := by rw [hα2, hβ2]; norm_num
  have key2 : (α * β) ^ 2 * W ≤ (α * β) ^ 2 * (F A * F B) := by rw [hab, hW]; linarith
  have hpos : 0 < (α * β) ^ 2 := by
    have := mul_pos hA hB
    by_contra hcon
    have h0 : (α * β) ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (sq_nonneg _)
    rw [h0] at hab; norm_num at hab
  exact le_of_mul_le_mul_left key2 hpos

theorem final (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (q : ℝ) :
    (Matrix.trace ((B * A - A * B)ᴴ * (B * A - (q : ℂ) • (A * B)))).re ≤
      ((1 + q) + Real.sqrt (2 * (1 + q ^ 2))) / 2 *
        (Matrix.trace (Aᴴ * A)).re * (Matrix.trace (Bᴴ * B)).re := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [trace]
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (2 * (1 + q ^ 2)) / 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr2 : r ^ 2 = (1 + q ^ 2) / 2 := by
    rw [hr, div_pow, Real.sq_sqrt (by positivity)]; ring
  obtain ⟨S, hS⟩ : ∃ S, S = (1 + q) / 2 + r := ⟨_, rfl⟩
  have hrb : (1 - q) / 2 < r ∨ q = -1 := by
    rcases eq_or_ne q (-1) with h | h
    · exact Or.inr h
    · left
      apply lt_of_pow_lt_pow_left₀ 2 hr0
      rw [hr2]
      have : 0 < (1 + q) ^ 2 := by
        have : 1 + q ≠ 0 := fun h' => h (by linarith)
        positivity
      nlinarith
  have hS0 : 0 < S := by
    rw [hS]
    by_contra hcon
    have h1 : r ≤ -((1 + q) / 2) := by linarith
    have h2 : r ^ 2 ≤ (-((1 + q) / 2)) ^ 2 := by gcongr
    rw [hr2] at h2
    have h3 : (1 - q) ^ 2 ≤ 0 := by nlinarith
    have h4 : 1 - q = 0 := by nlinarith [sq_nonneg (1 - q)]
    linarith
  have hS2 : S ^ 2 - ((1 - q) / 2) ^ 2 = (1 + q) * S := by rw [hS]; nlinarith
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (1 - (1 - q) / 2 / S) / 2 := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = (1 + (1 - q) / 2 / S) / 2 := ⟨_, rfl⟩
  have hlm : lam + mu = 1 := by rw [hlam, hmu]; ring
  have k1 : S * (1 - 2 * lam ^ 2) = 1 := by
    rw [hlam]; field_simp; nlinarith
  have k2 : S * (1 - 2 * mu ^ 2) = q := by
    rw [hmu]; field_simp; nlinarith
  have k3 : S * (4 * lam * mu) = 1 + q := by
    rw [hmu, hlam]; field_simp; nlinarith
  have hcase : (0 ≤ lam ∧ 0 ≤ mu) ∨ (lam ≤ 0 ∧ lam ^ 2 ≤ 1 / 2) := by
    have hl2 : lam ^ 2 ≤ 1 / 2 := by
      have : 0 < S * (1 - 2 * lam ^ 2) := by rw [k1]; norm_num
      have := (mul_pos_iff_of_pos_left hS0).1 this
      linarith
    rcases le_total lam 0 with h | h
    · exact Or.inr ⟨h, hl2⟩
    · refine Or.inl ⟨h, ?_⟩
      by_contra hcon
      have : lam ≥ 1 := by linarith [not_le.1 hcon]
      nlinarith
  have key := Phi_hom A B lam mu hlm hcase
  have e0 : (Matrix.trace ((B * A - A * B)ᴴ * (B * A - (q : ℂ) • (A * B)))).re =
      F (B * A) + q * F (A * B) - (1 + q) * R (B * A) (A * B) := by
    have hc := R_comm (A * B) (B * A)
    unfold F R at *
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      trace_sub, trace_sub, trace_sub, trace_smul, trace_smul]
    simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
    rw [hc]; ring
  have e1 : F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) =
      lam ^ 2 * F (B * A) + mu ^ 2 * F (A * B) + 2 * (lam * mu) * R (B * A) (A * B) := by
    rw [F_add, F_rsmul, F_rsmul, R_smul_right, conjTranspose_smul, Matrix.smul_mul, trace_smul]
    have : ((mu : ℂ) * star (lam : ℂ) • trace ((B * A)ᴴ * (A * B))).re = lam * mu * R (B * A) (A * B) := by
      unfold R; simp; ring
    rw [this]; ring
  rw [e1] at key
  have key2 := mul_le_mul_of_nonneg_left key hS0.le
  have hcS : ((1 + q) + Real.sqrt (2 * (1 + q ^ 2))) / 2 = S := by rw [hS, hr]; ring
  rw [e0, hcS]
  have e2 : S * (F (B * A) + F (A * B) - 2 * (lam ^ 2 * F (B * A) + mu ^ 2 * F (A * B) + 2 * (lam * mu) * R (B * A) (A * B))) =
      (S * (1 - 2 * lam ^ 2)) * F (B * A) + (S * (1 - 2 * mu ^ 2)) * F (A * B) - (S * (4 * lam * mu)) * R (B * A) (A * B) := by ring
  rw [e2, k1, k2, k3] at key2
  have e3 : S * (trace (Aᴴ * A)).re * (trace (Bᴴ * B)).re = S * (F A * F B) := by unfold F; ring
  rw [e3]; linarith

end QBW


theorem OMA.solution : type_of% @OMA.S_arxiv_2208_10005.main := by
  intro n A B q
  exact QBW.final n A B q
