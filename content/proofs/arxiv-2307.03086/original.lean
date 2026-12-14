import OMAStatements.S_arxiv_2307_03086
import Mathlib

/-!
# arxiv-2307.03086 (Z.-W. Sun's conjecture)

`∑ C(2k,k)³/4096^k (9 (42k+5) ∑_{j<k} 1/(2j+1)^4 + 25/(2k+1)^3) = 5π³/6`.

Outline.
* `V s = ∑ B s n * p s n` is a one-parameter deformation of Ramanujan's series
  `∑ C(2k,k)³ (42k+5)/4096^k = 16/π`; it comes from the Wilf–Zeilberger seed `Dixon6F5`, which
  K. C. Au (arXiv:2602.08721, Example VII) relates to this identity, specialised to parameters
  `x, y` with `x² + y² = 0` (so that only `s`, a fourth power of the parameter, survives).
* The telescoping certificate gives a recurrence under shifting the free parameter; the limit of
  the shifts leaves one telescoping sum, and `V s * (π/16)` is the limit of an explicit product
  (`V_prod`), squeezed between `(1+4sσ)(1+sσ)` and `exp((5s+16s²)σ)` with `σ = π⁴/6`.
* Differentiating term by term at `s = 0` (one-sided, dominated convergence) gives the claim.
  No hypergeometric transformation or asymptotic lemma is imported.

The site note by @intellicoins1 on Au's three seeds was the starting lead.
-/

noncomputable section
open Filter Topology Nat

namespace SunO

/-- rising factorial -/
def P (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => P x n * (x + n)

lemma P_succ (x : ℝ) (n : ℕ) : P x (n + 1) = P x n * (x + n) := rfl
lemma P_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < P x n := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P]; positivity
lemma P_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (n : ℕ) : 0 ≤ P x n ∧ P x n ≤ P y n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P, P]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    exact ⟨mul_nonneg ih.1 (by linarith), mul_le_mul ih.2 (by linarith) (by linarith) (ih.1.trans ih.2)⟩
lemma P_succ' (x : ℝ) (n : ℕ) : P x (n + 1) = x * P (x + 1) n := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P, ih, P]; push_cast; ring
lemma P_shift {x : ℝ} (hx : x ≠ 0) (n : ℕ) : P (x + 1) n = P x n * (x + n) / x := by
  rw [eq_div_iff hx, mul_comm, ← P_succ', P_succ]
lemma P_one (n : ℕ) : P 1 n = n ! := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P, ih, Nat.factorial_succ]; push_cast; ring

/-- `∏_{j < m} ((c + j)^4 + 4 s)` -/
def E (s c : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => E s c m * ((c + m) ^ 4 + 4 * s)
/-- `∏_{j < m} ((c + j)^4 - s)` -/
def D (s c : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => D s c m * ((c + m) ^ 4 - s)

lemma E_succ (s c : ℝ) (m : ℕ) : E s c (m + 1) = E s c m * ((c + m) ^ 4 + 4 * s) := rfl
lemma D_succ (s c : ℝ) (m : ℕ) : D s c (m + 1) = D s c m * ((c + m) ^ 4 - s) := rfl
lemma E_succ' (s c : ℝ) (n : ℕ) : E s c (n + 1) = (c ^ 4 + 4 * s) * E s (c + 1) n := by
  induction n with
  | zero => simp [E]
  | succ n ih => rw [E, ih, E]; push_cast; ring
lemma D_succ' (s c : ℝ) (n : ℕ) : D s c (n + 1) = (c ^ 4 - s) * D s (c + 1) n := by
  induction n with
  | zero => simp [D]
  | succ n ih => rw [D, ih, D]; push_cast; ring

def S (s : ℝ) (m : ℕ) (z : ℝ) : ℝ := E s (1 / 2) m * E s (2 * z - 1 / 2) m /
  (64 ^ m * m ! * P (1 + 2 * z) m * P (1 / 2 + z) m * P (1 + z) m * D s (1 / 2 + z) m)
def Q (s m z : ℝ) : ℝ := 42 * m ^ 4 + 168 * m ^ 3 * z - 44 * m ^ 3 + 240 * m ^ 2 * z ^ 2 - 120 * m ^ 2 * z + 13 * m ^ 2 + 144 * m * z ^ 3
  - 104 * m * z ^ 2 + 22 * m * z - m + 8 * s + 32 * z ^ 4 - 32 * z ^ 3 + 12 * z ^ 2 - 2 * z + 1 / 8
def u (s : ℝ) (m : ℕ) (z : ℝ) : ℝ := S s m z * ((2 * z + m) * Q s m z)
def r (s z : ℝ) : ℝ := 256 * (z + 1) ^ 2 * (z + 1 / 2) ^ 2 * ((1 / 2 + z) ^ 4 - s) / (((2 * z - 1 / 2) ^ 4 + 4 * s) * ((2 * z + 1 / 2) ^ 4 + 4 * s))
def h (s : ℝ) (m : ℕ) (z : ℝ) : ℝ := r s z * S s m z * ((2 * z + m) * Q s m z - 4 * z * ((2 * z - 1 / 2 + m) ^ 4 + 4 * s))

lemma fac_pos {s : ℝ} (h1 : s ≤ 1 / 64) {c : ℝ} (hc : 1 / 2 ≤ c) : 0 < c ^ 4 - s := by
  have : (1 / 2 : ℝ) ^ 4 ≤ c ^ 4 := by gcongr
  norm_num at this; linarith
lemma E_pos {s : ℝ} (h0 : 0 < s) (c : ℝ) (m : ℕ) : 0 < E s c m := by
  induction m with
  | zero => simp [E]
  | succ m ih => rw [E]; positivity
lemma D_pos {s : ℝ} (h1 : s ≤ 1 / 64) {c : ℝ} (hc : 1 / 2 ≤ c) (m : ℕ) : 0 < D s c m := by
  induction m with
  | zero => simp [D]
  | succ m ih =>
    rw [D]; exact mul_pos ih (fac_pos h1 (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith))

lemma S_x {s z : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 64) (hz : 0 ≤ z) (m : ℕ) : S s m (z + 1) = S s m z *
    (4 * (1 / 2 + z) ^ 2 * (1 + z) ^ 2 * ((1 / 2 + z) ^ 4 - s) / (((2 * z - 1 / 2) ^ 4 + 4 * s) * ((2 * z + 1 / 2) ^ 4 + 4 * s)) *
    ((((2 * z - 1 / 2 + m) ^ 4 + 4 * s) * ((2 * z + 1 / 2 + m) ^ 4 + 4 * s)) /
    ((1 + 2 * z + m) * (2 + 2 * z + m) * (1 / 2 + z + m) * (1 + z + m) * ((1 / 2 + z + m) ^ 4 - s)))) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have e1 : E s (2 * (z + 1) - 1 / 2) m = E s (2 * z - 1 / 2) m * ((2 * z - 1 / 2 + m) ^ 4 + 4 * s) * ((2 * z + 1 / 2 + m) ^ 4 + 4 * s) /
      (((2 * z - 1 / 2) ^ 4 + 4 * s) * ((2 * z + 1 / 2) ^ 4 + 4 * s)) := by
    rw [eq_div_iff (by positivity)]
    have a := E_succ' s (2 * z - 1 / 2) (m + 1)
    have b := E_succ' s (2 * z - 1 / 2 + 1) m
    rw [E_succ, E_succ] at a
    push_cast at a
    rw [show 2 * z - 1 / 2 + 1 = 2 * z + 1 / 2 by ring] at a b
    rw [show 2 * z - 1 / 2 + ((m : ℝ) + 1) = 2 * z + 1 / 2 + m by ring] at a
    rw [show 2 * z + 1 / 2 + 1 = 2 * (z + 1) - 1 / 2 by ring] at b
    rw [a, b]; ring
  have e2 : D s (1 / 2 + (z + 1)) m = D s (1 / 2 + z) m * ((1 / 2 + z + m) ^ 4 - s) / ((1 / 2 + z) ^ 4 - s) := by
    rw [eq_div_iff (fac_pos h1 (by linarith)).ne', ← D_succ, D_succ', show 1 / 2 + (z + 1) = 1 / 2 + z + 1 by ring]; ring
  have k1 : 1 + 2 * z ≠ 0 := by positivity
  have k2 : 1 + 2 * z + 1 ≠ 0 := by positivity
  have k3 : 1 / 2 + z ≠ 0 := by positivity
  have k4 : 1 + z ≠ 0 := by positivity
  rw [S, S, e1, e2, show 1 + 2 * (z + 1) = 1 + 2 * z + 1 + 1 by ring, show 1 / 2 + (z + 1) = 1 / 2 + z + 1 by ring, show 1 + (z + 1) = 1 + z + 1 by ring,
    P_shift k2, P_shift k1, P_shift k3, P_shift k4]
  have q1 := (P_pos (show 0 < 1 + 2 * z by positivity) m).ne'
  have q2 := (P_pos (show 0 < 1 / 2 + z by positivity) m).ne'
  have q3 := (P_pos (show 0 < 1 + z by positivity) m).ne'
  have q4 := (D_pos h1 (show 1 / 2 ≤ 1 / 2 + z by linarith) m).ne'
  have q5 := (fac_pos h1 (show 1 / 2 ≤ 1 / 2 + z by linarith)).ne'
  have q6 := (fac_pos h1 (show 1 / 2 ≤ 1 / 2 + z + m by linarith)).ne'
  have q7 : (2 * z - 1 / 2) ^ 4 + 4 * s ≠ 0 := by positivity
  have q8 : (2 * z + 1 / 2) ^ 4 + 4 * s ≠ 0 := by positivity
  have j1 : 1 + 2 * z + m ≠ 0 := by positivity
  have j2 : 2 + 2 * z + m ≠ 0 := by positivity
  have j3 : 1 / 2 + z + m ≠ 0 := by positivity
  have j4 : 1 + z + m ≠ 0 := by positivity
  rw [show 1 + 2 * z + 1 + (m : ℝ) = 2 + 2 * z + m by ring, show 1 + 2 * z + 1 = 2 * (1 + z) by ring, show 1 + 2 * z = 2 * (1 / 2 + z) by ring] at *
  generalize (1 / 2 + z) ^ 4 - s = a1 at *
  generalize (1 / 2 + z + m) ^ 4 - s = a2 at *
  generalize (2 * z - 1 / 2) ^ 4 + 4 * s = a3 at *
  generalize (2 * z + 1 / 2) ^ 4 + 4 * s = a4 at *
  generalize (2 * z - 1 / 2 + m) ^ 4 + 4 * s = a5 at *
  generalize (2 * z + 1 / 2 + m) ^ 4 + 4 * s = a6 at *
  generalize P (2 * (1 / 2 + z)) m = y1 at *
  generalize P (1 / 2 + z) m = y2 at *
  generalize P (1 + z) m = y3 at *
  generalize D s (1 / 2 + z) m = y4 at *
  generalize E s (2 * z - 1 / 2) m = y5 at *
  generalize 2 + 2 * z + (m : ℝ) = b2 at *
  generalize 2 * (1 / 2 + z) + (m : ℝ) = b1 at *
  generalize 1 / 2 + z + (m : ℝ) = b3 at *
  generalize 1 + z + (m : ℝ) = b4 at *
  generalize 1 / 2 + z = c1 at *
  generalize 1 + z = c2 at *
  field_simp
  ring

lemma S_n {s z : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 64) (hz : 0 ≤ z) (m : ℕ) : S s (m + 1) z = S s m z *
    (((1 / 2 + m) ^ 4 + 4 * s) * ((2 * z - 1 / 2 + m) ^ 4 + 4 * s) / (64 * (m + 1) * (1 + 2 * z + m) * (1 / 2 + z + m) * (1 + z + m) * ((1 / 2 + z + m) ^ 4 - s))) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have q1 := (P_pos (show 0 < 1 + 2 * z by positivity) m).ne'
  have q2 := (P_pos (show 0 < 1 / 2 + z by positivity) m).ne'
  have q3 := (P_pos (show 0 < 1 + z by positivity) m).ne'
  have q4 := (D_pos h1 (show 1 / 2 ≤ 1 / 2 + z by linarith) m).ne'
  have q6 := (fac_pos h1 (show 1 / 2 ≤ 1 / 2 + z + m by linarith)).ne'
  have j1 : 1 + 2 * z + m ≠ 0 := by positivity
  have j3 : 1 / 2 + z + m ≠ 0 := by positivity
  have j4 : 1 + z + m ≠ 0 := by positivity
  rw [S, S, E_succ, E_succ, D_succ, P_succ, P_succ, P_succ, Nat.factorial_succ, pow_succ]
  push_cast
  generalize (1 / 2 + z + m) ^ 4 - s = a2 at *
  generalize 1 + 2 * z + (m : ℝ) = b1 at *
  generalize 1 / 2 + z + (m : ℝ) = b3 at *
  generalize 1 + z + (m : ℝ) = b4 at *
  field_simp
  ring

lemma cert {s z : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 64) (hz : 0 ≤ z) (m : ℕ) : u s m (z + 1) - r s z * u s m z = h s (m + 1) z - h s m z := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have q6 := (fac_pos h1 (show 1 / 2 ≤ 1 / 2 + z + m by linarith)).ne'
  have j1 : 1 + 2 * z + m ≠ 0 := by positivity
  have j2 : 2 + 2 * z + m ≠ 0 := by positivity
  have j3 : 1 / 2 + z + m ≠ 0 := by positivity
  have j4 : 1 + z + m ≠ 0 := by positivity
  have j5 : (m : ℝ) + 1 ≠ 0 := by positivity
  have poly : (m + 1) * ((2 * z + 1 / 2 + m) ^ 4 + 4 * s) * Q s m (z + 1) -
      ((1 / 2 + m) ^ 4 + 4 * s) * ((2 * z + (m + 1)) * Q s (m + 1) z - 4 * z * ((2 * z - 1 / 2 + (m + 1)) ^ 4 + 4 * s)) =
      256 * z * (m + 1) * (1 + 2 * z + m) * (1 / 2 + z + m) * (1 + z + m) * ((1 / 2 + z + m) ^ 4 - s) := by
    rw [Q, Q]; ring
  rw [u, u, h, h, S_x h0 h1 hz, S_n h0 h1 hz]
  have hr : 4 * (1 / 2 + z) ^ 2 * (1 + z) ^ 2 * ((1 / 2 + z) ^ 4 - s) / (((2 * z - 1 / 2) ^ 4 + 4 * s) * ((2 * z + 1 / 2) ^ 4 + 4 * s)) = r s z / 64 := by
    rw [r]; ring
  rw [hr]
  push_cast
  rw [show 2 * (z + 1) + (m : ℝ) = 2 + 2 * z + m by ring]
  generalize Q s m (z + 1) = q1 at *
  generalize (2 * z + ((m : ℝ) + 1)) * Q s (m + 1) z - 4 * z * ((2 * z - 1 / 2 + (m + 1)) ^ 4 + 4 * s) = q2 at *
  generalize S s m z = T
  generalize r s z = ρ
  generalize (2 * z + (m : ℝ)) * Q s m z = q3
  generalize (2 * z - 1 / 2 + m) ^ 4 + 4 * s = a5 at *
  generalize (2 * z + 1 / 2 + m) ^ 4 + 4 * s = a6 at *
  generalize (1 / 2 + (m : ℝ)) ^ 4 + 4 * s = a7 at *
  generalize (1 / 2 + z + m) ^ 4 - s = a2 at *
  generalize 1 + 2 * z + (m : ℝ) = b1 at *
  generalize 2 + 2 * z + (m : ℝ) = b2 at *
  generalize 1 / 2 + z + (m : ℝ) = b3 at *
  generalize 1 + z + (m : ℝ) = b4 at *
  field_simp
  linear_combination ρ * T * a5 * poly

/-! ### Bounds -/
lemma x_bd {c : ℝ} (hc : 1 / 2 ≤ c) (m : ℕ) : 8 * (1 / 1024) * (((m : ℝ) + 1) * (m + 2)) ≤ (c + m) ^ 4 := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have a : (m + 1 / 2 : ℝ) ≤ c + m := by linarith
  calc 8 * (1 / 1024) * (((m : ℝ) + 1) * (m + 2)) ≤ (m + 1 / 2 : ℝ) ^ 4 := by
        have : (m + 1 / 2 : ℝ) ^ 4 - 8 * (1 / 1024) * (((m : ℝ) + 1) * (m + 2)) =
          m ^ 4 + 2 * m ^ 3 + (3 / 2 - 1 / 128) * m ^ 2 + (1 / 2 - 3 / 128) * m + (1 / 16 - 2 / 128) := by ring
        have : 0 ≤ (m : ℝ) ^ 4 + 2 * m ^ 3 + (3 / 2 - 1 / 128) * m ^ 2 + (1 / 2 - 3 / 128) * m + (1 / 16 - 2 / 128) := by
          have : (0 : ℝ) ≤ 3 / 2 - 1 / 128 := by norm_num
          have : (0 : ℝ) ≤ 1 / 2 - 3 / 128 := by norm_num
          have : (0 : ℝ) ≤ 1 / 16 - 2 / 128 := by norm_num
          positivity
        linarith
    _ ≤ _ := by gcongr

lemma ED_bd {s c : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 1024) (hc : 1 / 2 ≤ c) (m : ℕ) : E s c m ≤ 2 * P c m ^ 4 ∧ 1 / 2 * P c m ^ 4 ≤ D s c m := by
  have key : E s c m ≤ (2 - 1 / ((m : ℝ) + 1)) * P c m ^ 4 ∧ (1 / 2 + 1 / 2 * (1 / ((m : ℝ) + 1))) * P c m ^ 4 ≤ D s c m := by
    induction m with
    | zero => simp [E, D, P]; norm_num
    | succ m ih =>
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have x := x_bd hc m
      have hP := P_pos (show 0 < c by linarith) m
      have e1 : 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) = 1 / ((m + 1) * (m + 2)) := by field_simp; ring
      have e2 : 8 * s ≤ (c + m) ^ 4 * (1 / ((m + 1) * (m + 2))) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg hm hm]
      have e3 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have e4 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      rw [E, D, P]
      push_cast
      generalize 1 / ((m : ℝ) + 1) = y at *
      generalize 1 / ((m : ℝ) + 1 + 1) = y' at *
      generalize 1 / (((m : ℝ) + 1) * (m + 2)) = y2 at *
      generalize (c + m) = w at *
      have hw : 0 ≤ w ^ 4 := by positivity
      have ws : s ≤ w ^ 4 := by nlinarith
      constructor
      · calc _ ≤ (2 - y) * P c m ^ 4 * (w ^ 4 + 4 * s) := mul_le_mul_of_nonneg_right ih.1 (by positivity)
          _ = P c m ^ 4 * ((2 - y) * (w ^ 4 + 4 * s)) := by ring
          _ ≤ P c m ^ 4 * ((2 - y') * w ^ 4) := by
            gcongr ?_ * ?_
            nlinarith
          _ = _ := by ring
      · calc _ = P c m ^ 4 * ((1 / 2 + 1 / 2 * y') * w ^ 4) := by ring
          _ ≤ P c m ^ 4 * ((1 / 2 + 1 / 2 * y) * (w ^ 4 - s)) := by
            gcongr ?_ * ?_
            nlinarith
          _ = (1 / 2 + 1 / 2 * y) * P c m ^ 4 * (w ^ 4 - s) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ih.2 (by linarith)
  have hP := P_pos (show 0 < c by linarith) m
  have e4 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  exact ⟨key.1.trans (by gcongr; linarith), le_trans (by gcongr; linarith) key.2⟩

lemma E_mono {s c c' : ℝ} (h0 : 0 < s) (hc : |c| ≤ c') (m : ℕ) : E s c m ≤ E s c' m := by
  induction m with
  | zero => simp [E]
  | succ m ih =>
    rw [E, E]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    refine mul_le_mul ih ?_ (by positivity) (E_pos h0 _ _).le
    have : |c + m| ≤ c' + m := (abs_add_le _ _).trans (by rw [abs_of_nonneg hm]; linarith)
    have := pow_le_pow_left₀ (abs_nonneg _) this 4
    rw [Even.pow_abs (by decide)] at this
    linarith

lemma P_two {z : ℝ} (hz : 0 ≤ z) (m : ℕ) : P (2 * z + 1 / 2) m ≤ 2 ^ m * P (1 / 2 + z) m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have := P_pos (show 0 < 1 / 2 + z by positivity) m
    rw [P, P, pow_succ]
    calc _ ≤ 2 ^ m * P (1 / 2 + z) m * (2 * (1 / 2 + z + m)) := mul_le_mul ih (by linarith) (by positivity) (by positivity)
      _ = _ := by ring

lemma S_bd {s z : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) (hz : 0 ≤ z) (m : ℕ) :
    0 < S s m z ∧ S s m z ≤ 8 * (1 / 8) ^ m * (P (1 / 2) m / P (1 + z) m) := by
  have a1 := P_pos (show (0 : ℝ) < 1 / 2 by norm_num) m
  have a2 := P_pos (show 0 < 1 + 2 * z by positivity) m
  have a3 := P_pos (show 0 < 1 / 2 + z by positivity) m
  have a4 := P_pos (show 0 < 1 + z by positivity) m
  have a5 := P_pos (show 0 < 2 * z + 1 / 2 by positivity) m
  have b1 := E_pos h0 (1 / 2) m
  have b2 := E_pos h0 (2 * z - 1 / 2) m
  have b3 := D_pos (show s ≤ 1 / 64 by linarith) (show 1 / 2 ≤ 1 / 2 + z by linarith) m
  have c1 := (ED_bd h0.le h1 (le_refl (1 / 2)) m).1
  have c2 := (ED_bd h0.le h1 (show 1 / 2 ≤ 2 * z + 1 / 2 by linarith) m).1
  have c3 := (ED_bd h0.le h1 (show 1 / 2 ≤ 1 / 2 + z by linarith) m).2
  have c4 : E s (2 * z - 1 / 2) m ≤ E s (2 * z + 1 / 2) m := E_mono h0 (by rw [abs_le]; constructor <;> linarith) m
  have d1 := (P_le (show 0 ≤ 2 * z + 1 / 2 by positivity) (show 2 * z + 1 / 2 ≤ 1 + 2 * z by linarith) m).2
  have d2 := P_two hz m
  have d3 := (P_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show 1 / 2 ≤ 1 / 2 + z by linarith) m).2
  have d4 := (P_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num) m).2
  rw [P_one] at d4
  have hf : (0 : ℝ) < m ! := by positivity
  refine ⟨by rw [S]; positivity, ?_⟩
  calc S s m z ≤ (2 * P (1 / 2) m ^ 4) * (2 * (P (1 + 2 * z) m * (2 ^ m * P (1 / 2 + z) m) ^ 3)) /
        (64 ^ m * m ! * P (1 + 2 * z) m * P (1 / 2 + z) m * P (1 + z) m * (1 / 2 * P (1 / 2 + z) m ^ 4)) := by
        rw [S]
        have e : E s (2 * z - 1 / 2) m ≤ 2 * (P (1 + 2 * z) m * (2 ^ m * P (1 / 2 + z) m) ^ 3) := by
          refine c4.trans (c2.trans ?_)
          calc 2 * P (2 * z + 1 / 2) m ^ 4 = 2 * (P (2 * z + 1 / 2) m * P (2 * z + 1 / 2) m ^ 3) := by ring
            _ ≤ _ := by gcongr
        gcongr
    _ = 8 * ((2 ^ m) ^ 3 / 64 ^ m) * (P (1 / 2) m * (P (1 / 2) m / m !) * (P (1 / 2) m / P (1 / 2 + z) m) ^ 2 / P (1 + z) m) := by
        field_simp; norm_num
    _ = 8 * (1 / 8) ^ m * (P (1 / 2) m * (P (1 / 2) m / m !) * (P (1 / 2) m / P (1 / 2 + z) m) ^ 2 / P (1 + z) m) := by
        congr 2
        rw [← pow_mul, mul_comm m 3, pow_mul, ← div_pow]; norm_num
    _ ≤ 8 * (1 / 8) ^ m * (P (1 / 2) m * 1 * 1 ^ 2 / P (1 + z) m) := by
        gcongr
        · rw [div_le_one hf]; exact d4
        · rw [div_le_one a3]; exact d3
    _ = _ := by ring

lemma ratio1 {z : ℝ} (hz : 0 ≤ z) (m : ℕ) : P (1 / 2) m / P (1 + z) m ≤ 1 := by
  rw [div_le_one (P_pos (by positivity) m)]
  exact (P_le (by norm_num) (by linarith) m).2

lemma ratio2 {z : ℝ} (hz : 0 ≤ z) (m : ℕ) (hm : 1 ≤ m) : P (1 / 2) m / P (1 + z) m ≤ 1 / (z + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [P_succ', P_succ', show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
  have a := P_pos (show (0 : ℝ) < 3 / 2 by norm_num) k
  have b := P_pos (show 0 < 1 + z + 1 by positivity) k
  have c := (P_le (show (0 : ℝ) ≤ 3 / 2 by norm_num) (show 3 / 2 ≤ 1 + z + 1 by linarith) k).2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma Q_bd {s z m : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) (hz : 0 ≤ z) (hm : 0 ≤ m) : |(2 * z + m) * Q s m z| ≤ 2000 * ((z + 1) * (m + 1)) ^ 5 := by
  have q : |Q s m z| ≤ 1000 * ((z + 1) * (m + 1)) ^ 4 := by
    have e : 0 ≤ 1000 * ((z + 1) * (m + 1)) ^ 4 - (42 * m ^ 4 + 168 * m ^ 3 * z + 44 * m ^ 3 + 240 * m ^ 2 * z ^ 2 + 120 * m ^ 2 * z + 13 * m ^ 2 + 144 * m * z ^ 3
      + 104 * m * z ^ 2 + 22 * m * z + m + 8 + 32 * z ^ 4 + 32 * z ^ 3 + 12 * z ^ 2 + 2 * z + 1 / 8) := by ring_nf; positivity
    have p1 : 0 ≤ 44 * m ^ 3 + 120 * m ^ 2 * z + 104 * m * z ^ 2 + m + 32 * z ^ 3 + 2 * z := by positivity
    have p2 : 0 ≤ 42 * m ^ 4 + 168 * m ^ 3 * z + 240 * m ^ 2 * z ^ 2 + 13 * m ^ 2 + 144 * m * z ^ 3 + 22 * m * z + 32 * z ^ 4 + 12 * z ^ 2 := by positivity
    rw [Q, abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * z + m)]
  calc _ ≤ (2 * ((z + 1) * (m + 1))) * (1000 * ((z + 1) * (m + 1)) ^ 4) := by
        gcongr; nlinarith
    _ = _ := by ring

lemma geo8 (c : ℝ) : Summable (fun n : ℕ => c * (((n : ℝ) + 1) ^ 5 * (1 / 8) ^ n)) := by
  apply Summable.mul_left
  have h := summable_pow_mul_geometric_of_norm_lt_one 5 (r := (1 / 8 : ℝ)) (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)
  have h2 := ((summable_nat_add_iff 1).2 h).mul_left 8
  refine h2.congr fun n => ?_
  push_cast
  rw [pow_succ (1 / 8 : ℝ)]; ring

lemma u_bd {s z : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) (hz : 0 ≤ z) (m : ℕ) :
    ‖u s m z‖ ≤ (z + 1) ^ 5 * (16000 * (((m : ℝ) + 1) ^ 5 * (1 / 8) ^ m)) * (P (1 / 2) m / P (1 + z) m) := by
  have a := S_bd h0 h1 hz m
  have b := Q_bd h0 h1 hz (m := m) m.cast_nonneg
  rw [u, norm_mul, Real.norm_of_nonneg a.1.le, Real.norm_eq_abs]
  calc _ ≤ 8 * (1 / 8) ^ m * (P (1 / 2) m / P (1 + z) m) * (2000 * ((z + 1) * (m + 1)) ^ 5) := mul_le_mul a.2 b (abs_nonneg _) (a.1.le.trans a.2)
    _ = _ := by ring

lemma u_bd' {s z : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) (hz : 0 ≤ z) (m : ℕ) :
    ‖u s m z / (z + 1) ^ 5‖ ≤ 16000 * (((m : ℝ) + 1) ^ 5 * (1 / 8) ^ m) := by
  have hp : 0 < (z + 1) ^ 5 := by positivity
  rw [norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  calc _ ≤ _ := u_bd h0 h1 hz m
    _ ≤ (z + 1) ^ 5 * (16000 * (((m : ℝ) + 1) ^ 5 * (1 / 8) ^ m)) * 1 := by gcongr; exact ratio1 hz m
    _ = _ := by ring

lemma u_summable {s z : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) (hz : 0 ≤ z) : Summable (fun m => u s m z) := by
  have hp : (z + 1) ^ 5 ≠ 0 := by positivity
  refine ((Summable.of_norm_bounded (geo8 16000) (u_bd' h0 h1 hz)).mul_right ((z + 1) ^ 5)).congr fun m => ?_
  field_simp

def U (s z : ℝ) : ℝ := ∑' m, u s m z

lemma U_succ {s z : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) (hz : 0 ≤ z) : U s (z + 1) = r s z * U s z := by
  have h1' : s ≤ 1 / 64 := by linarith
  have a := (u_summable (z := z + 1) h0 h1 (by linarith)).hasSum.sub ((u_summable h0 h1 hz).hasSum.mul_left (r s z))
  simp_rw [cert h0 h1' hz] at a
  have b := a.tendsto_sum_nat
  simp_rw [Finset.sum_range_sub (fun m => h s m z)] at b
  have hr : 0 ≤ r s z := by
    rw [r]; have := fac_pos h1' (show 1 / 2 ≤ 1 / 2 + z by linarith); positivity
  have hl : Tendsto (fun m => h s m z) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ => (r s z * (z + 1) ^ 5 * 8 * 2200) * (((m : ℝ) + 1) ^ 5 * (1 / 8) ^ m)) (fun m => ?_) (geo8 _).tendsto_atTop_zero
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have c := S_bd h0 h1 hz m
    have c' : S s m z ≤ 8 * (1 / 8) ^ m := c.2.trans (mul_le_of_le_one_right (by positivity) (ratio1 hz m))
    have q := Q_bd h0 h1 hz hm
    have e : |2 * z - 1 / 2 + m| ≤ 2 * ((z + 1) * (m + 1)) := by rw [abs_le]; constructor <;> nlinarith [mul_nonneg hz hm]
    have e4 := pow_le_pow_left₀ (abs_nonneg _) e 4
    rw [Even.pow_abs (by decide)] at e4
    have one : 1 ≤ ((z + 1) * (m + 1)) ^ 4 := one_le_pow₀ (by nlinarith [mul_nonneg hz hm])
    have t : |4 * z * ((2 * z - 1 / 2 + m) ^ 4 + 4 * s)| ≤ 200 * ((z + 1) * (m + 1)) ^ 5 := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ 4 * ((z + 1) * (m + 1)) * ((2 * ((z + 1) * (m + 1))) ^ 4 + 1 * ((z + 1) * (m + 1)) ^ 4) := by
            refine mul_le_mul (by nlinarith [mul_nonneg hz hm]) (_root_.add_le_add e4 (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := by nlinarith [pow_pos (show 0 < (z + 1) * (m + 1) by positivity) 5]
    rw [h, norm_mul, norm_mul, Real.norm_of_nonneg hr, Real.norm_of_nonneg c.1.le, Real.norm_eq_abs]
    calc _ ≤ r s z * (8 * (1 / 8) ^ m) * (2000 * ((z + 1) * (m + 1)) ^ 5 + 200 * ((z + 1) * (m + 1)) ^ 5) := by
          gcongr; exact (abs_sub _ _).trans (by linarith)
      _ = _ := by ring
  have := tendsto_nhds_unique b (hl.sub_const _)
  have e0 : h s 0 z = 0 := by rw [h, Q]; push_cast; ring
  rw [e0, sub_zero] at this
  rw [U, U]; linarith

lemma U_lim {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) : Tendsto (fun N : ℕ => U s N / ((N : ℝ) + 1) ^ 5) atTop (𝓝 64) := by
  have e : (fun N : ℕ => U s N / ((N : ℝ) + 1) ^ 5) = fun N : ℕ => ∑' m, u s m N / ((N : ℝ) + 1) ^ 5 := by ext x; rw [U, tsum_div_const]
  have sm : (64 : ℝ) = ∑' m : ℕ, if m = 0 then (64 : ℝ) else 0 := by rw [tsum_ite_eq]
  have l1 := fun c : ℝ => show Tendsto (fun N : ℕ => c * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  rw [e, sm]
  refine tendsto_tsum_of_dominated_convergence (geo8 16000) (fun m => ?_) (Eventually.of_forall fun N m => u_bd' h0 h1 N.cast_nonneg m)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) (l1 2000)
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have v : u s 0 N = 2 * N * (8 * s + 32 * N ^ 4 - 32 * N ^ 3 + 12 * N ^ 2 - 2 * N + 1 / 8) := by
      rw [u, S, Q]; simp [E, D, P]
    have hp : 0 < ((N : ℝ) + 1) ^ 5 := by positivity
    rw [v, div_sub' hp.ne', norm_div, Real.norm_of_nonneg hp.le, Real.norm_eq_abs, mul_one_div, div_le_div_iff₀ hp (by positivity)]
    have : |2 * (N : ℝ) * (8 * s + 32 * N ^ 4 - 32 * N ^ 3 + 12 * N ^ 2 - 2 * N + 1 / 8) - (N + 1) ^ 5 * 64| ≤ 2000 * ((N : ℝ) + 1) ^ 4 := by
      have sN : 0 ≤ s * N := by positivity
      have sN' : s * N ≤ N := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hN hN, mul_nonneg (mul_nonneg hN hN) hN, mul_nonneg (mul_nonneg hN hN) (mul_nonneg hN hN)]
    calc _ ≤ 2000 * ((N : ℝ) + 1) ^ 4 * (N + 1) := by gcongr
      _ = _ := by ring
  · rw [if_neg hm.ne']
    refine squeeze_zero_norm (fun N => ?_) (l1 (16000 * (((m : ℝ) + 1) ^ 5 * (1 / 8) ^ m)))
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have hp : 0 < ((N : ℝ) + 1) ^ 5 := by positivity
    rw [norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    calc _ ≤ _ := u_bd h0 h1 hN m
      _ ≤ ((N : ℝ) + 1) ^ 5 * (16000 * (((m : ℝ) + 1) ^ 5 * (1 / 8) ^ m)) * (1 / (N + 1)) := mul_le_mul_of_nonneg_left (ratio2 hN m hm) (by positivity)
      _ = _ := by ring

/-! ### Back to the stated series -/
def B (s : ℝ) (n : ℕ) : ℝ := E s (1 / 2) n ^ 2 / (64 ^ n * (n ! : ℝ) ^ 3 * P (1 / 2) n * D s (1 / 2) n)
def a0 (n : ℕ) : ℝ := 672 * n ^ 5 + 1424 * n ^ 4 + 1168 * n ^ 3 + 456 * n ^ 2 + 82 * n + 5
def b0 (n : ℕ) : ℝ := 128 * n + 320
def p (s : ℝ) (n : ℕ) : ℝ := (a0 n + b0 n * s) / (16 * ((1 / 2 + (n : ℝ)) ^ 4 - s))

lemma half_le (n : ℕ) : (1 / 2 : ℝ) ≤ 1 / 2 + n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith

lemma B_succ {s : ℝ} (h1 : s ≤ 1 / 64) (n : ℕ) : B s (n + 1) = B s n * (((1 / 2 + n) ^ 4 + 4 * s) ^ 2 /
    (64 * (n + 1) ^ 3 * (1 / 2 + n) * ((1 / 2 + n) ^ 4 - s))) := by
  have q1 := (P_pos (show (0 : ℝ) < 1 / 2 by norm_num) n).ne'
  have q4 := (D_pos h1 (le_refl (1 / 2)) n).ne'
  have q6 := (fac_pos h1 (half_le n)).ne'
  have q7 : (1 / 2 + (n : ℝ)) ≠ 0 := by positivity
  rw [B, B, E_succ, D_succ, P_succ, Nat.factorial_succ, pow_succ]
  push_cast
  generalize (1 / 2 + (n : ℝ)) ^ 4 - s = d at *
  generalize (1 / 2 + (n : ℝ)) ^ 4 + 4 * s = e at *
  generalize (1 / 2 + (n : ℝ)) = w at *
  field_simp
  ring

lemma tele {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 64) (n : ℕ) : u s (n + 1) 0 = (1 / 16 + 4 * s) * (B s n * p s n / 16 +
    2 * (((n : ℝ) + 1) * B s (n + 1) - n * B s n)) := by
  have hS : S s (n + 1) 0 = (1 / 16 + 4 * s) * B s n * (((1 / 2 + n) ^ 4 + 4 * s) / (64 * (n + 1) ^ 3 * (1 / 2 + n) * ((1 / 2 + n) ^ 4 - s))) := by
    have q1 := (P_pos (show (0 : ℝ) < 1 / 2 by norm_num) n).ne'
    have q4 := (D_pos h1 (le_refl (1 / 2)) n).ne'
    have q6 := (fac_pos h1 (half_le n)).ne'
    have q7 : (1 / 2 + (n : ℝ)) ≠ 0 := by positivity
    rw [S, B, E_succ' s (2 * 0 - 1 / 2), E_succ, show (2 * 0 - 1 / 2 + 1 : ℝ) = 1 / 2 by norm_num, show ((2 * 0 - 1 / 2 : ℝ)) ^ 4 = 1 / 16 by norm_num]
    simp only [mul_zero, add_zero]
    rw [P_one, D_succ, P_succ, Nat.factorial_succ, pow_succ]
    push_cast
    generalize (1 / 2 + (n : ℝ)) ^ 4 - s = d at *
    generalize (1 / 2 + (n : ℝ)) ^ 4 + 4 * s = e at *
    generalize (1 / 2 + (n : ℝ)) = w at *
    field_simp
    ring
  have q6 := (fac_pos h1 (half_le n)).ne'
  have q7 : (1 + 2 * (n : ℝ)) ≠ 0 := by positivity
  have k : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [u, hS, B_succ h1, p, a0, b0, Q]
  push_cast
  generalize B s n = T
  obtain ⟨d, hd⟩ : ∃ d, d = (1 / 2 + (n : ℝ)) ^ 4 - s := ⟨_, rfl⟩
  rw [← hd] at q6 ⊢
  have hs : s = (1 / 2 + (n : ℝ)) ^ 4 - d := by rw [hd]; ring
  rw [hs, show (1 / 2 + (n : ℝ)) = (1 + 2 * n) / 2 by ring]
  clear hs hd hS
  field_simp
  ring

lemma B_bd {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 1024) (n : ℕ) : 0 ≤ B s n ∧ B s n ≤ 8 * (1 / 8) ^ n := by
  have a1 := P_pos (show (0 : ℝ) < 1 / 2 by norm_num) n
  have c := ED_bd h0 h1 (le_refl (1 / 2)) n
  have d4 := (P_le (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num) n).2
  rw [P_one] at d4
  have hf : (0 : ℝ) < n ! := by positivity
  have e0 : 0 ≤ E s (1 / 2) n := by
    clear c d4 a1 hf
    induction n with
    | zero => simp [E]
    | succ n ih => rw [E]; positivity
  have hD := D_pos (show s ≤ 1 / 64 by linarith) (le_refl (1 / 2)) n
  refine ⟨by rw [B]; positivity, ?_⟩
  calc B s n ≤ (2 * P (1 / 2) n ^ 4) ^ 2 / (64 ^ n * (n ! : ℝ) ^ 3 * P (1 / 2) n * (1 / 2 * P (1 / 2) n ^ 4)) := by
        rw [B]; have := c.1; have := c.2; gcongr
    _ = 8 * (1 / 64) ^ n * (P (1 / 2) n / n !) ^ 3 := by rw [one_div_pow]; field_simp; norm_num
    _ ≤ 8 * (1 / 64) ^ n * 1 ^ 3 := by gcongr; rw [div_le_one hf]; exact d4
    _ ≤ _ := by rw [one_pow, mul_one]; gcongr; norm_num

lemma x4 (n : ℕ) : ((n : ℝ) + 1) ^ 4 / 16 ≤ (1 / 2 + (n : ℝ)) ^ 4 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  calc ((n : ℝ) + 1) ^ 4 / 16 = (((n : ℝ) + 1) / 2) ^ 4 := by ring
    _ ≤ _ := by gcongr; linarith

lemma xs {s : ℝ} (h1 : s ≤ 1 / 1024) (n : ℕ) : (1 / 2 + (n : ℝ)) ^ 4 / 2 ≤ (1 / 2 + (n : ℝ)) ^ 4 - s := by
  have : (1 / 2 : ℝ) ^ 4 ≤ (1 / 2 + (n : ℝ)) ^ 4 := by gcongr; exact half_le n
  norm_num at this ⊢; linarith

lemma p_bd {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 1024) (n : ℕ) : 0 ≤ p s n ∧ p s n ≤ 9000 * ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have y := x4 n
  have y' := xs h1 n
  have hp : 0 < (1 / 2 + (n : ℝ)) ^ 4 - s := lt_of_lt_of_le (by positivity) y'
  have num : a0 n + b0 n * s ≤ 4400 * ((n : ℝ) + 1) ^ 5 := by
    have : b0 n * s ≤ b0 n * 1 := by rw [b0]; gcongr; linarith
    have e : 0 ≤ 4400 * ((n : ℝ) + 1) ^ 5 - (a0 n + b0 n * 1) := by rw [a0, b0]; ring_nf; positivity
    linarith
  refine ⟨by rw [p, a0, b0]; positivity, ?_⟩
  rw [p, div_le_iff₀ (by positivity)]
  calc _ ≤ 4400 * ((n : ℝ) + 1) ^ 5 := num
    _ ≤ 9000 * ((n : ℝ) + 1) * (16 * (((n : ℝ) + 1) ^ 4 / 16 / 2)) := by nlinarith [pow_pos (show (0 : ℝ) < n + 1 by positivity) 5]
    _ ≤ _ := by gcongr; linarith

lemma v_bd {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 1024) (n : ℕ) : ‖B s n * p s n‖ ≤ 72000 * (((n : ℝ) + 1) ^ 5 * (1 / 8) ^ n) := by
  have a := B_bd h0 h1 n
  have b := p_bd h0 h1 n
  rw [norm_mul, Real.norm_of_nonneg a.1, Real.norm_of_nonneg b.1]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 5 := le_self_pow₀ (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) (by norm_num)
  calc _ ≤ 8 * (1 / 8) ^ n * (9000 * ((n : ℝ) + 1)) := mul_le_mul a.2 b.2 b.1 (by positivity)
    _ ≤ 8 * (1 / 8) ^ n * (9000 * ((n : ℝ) + 1) ^ 5) := by gcongr
    _ = _ := by ring

def V (s : ℝ) : ℝ := ∑' n, B s n * p s n
lemma V_sum {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 1024) : HasSum (fun n => B s n * p s n) (V s) :=
  (Summable.of_norm_bounded (geo8 72000) (v_bd h0 h1)).hasSum

lemma V_eq {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) : V s * (1 / 16 + 4 * s) = 16 * U s 0 := by
  have h1' : s ≤ 1 / 64 := by linarith
  have hu := u_summable h0 h1 (le_refl (0 : ℝ))
  have e0 : u s 0 0 = 0 := by rw [u]; simp
  have a : HasSum (fun n => u s (n + 1) 0) (U s 0) := by
    rw [U, hu.tsum_eq_zero_add, e0, zero_add]
    exact ((summable_nat_add_iff 1).2 hu).hasSum
  have t := a.tendsto_sum_nat
  have v := (V_sum h0.le h1).tendsto_sum_nat
  have z : Tendsto (fun n : ℕ => (n : ℝ) * B s n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => 8 * (((n : ℝ) + 1) ^ 5 * (1 / 8) ^ n)) (fun n => ?_) (geo8 8).tendsto_atTop_zero
    have b := B_bd h0.le h1 n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg hn b.1)]
    have : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith : 1 ≤ (n : ℝ) + 1) (by norm_num : 5 ≠ 0))
    calc _ ≤ ((n : ℝ) + 1) ^ 5 * (8 * (1 / 8) ^ n) := mul_le_mul this b.2 b.1 (by positivity)
      _ = _ := by ring
  have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, u s (n + 1) 0 = (1 / 16 + 4 * s) * ((∑ n ∈ Finset.range N, B s n * p s n) / 16 + 2 * ((N : ℝ) * B s N)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, tele h0 h1']; push_cast; ring
  simp_rw [e] at t
  have := tendsto_nhds_unique t (((v.div_const 16).add (z.const_mul 2)).const_mul (1 / 16 + 4 * s))
  linarith

/-! ### The product -/
def sg (M : ℕ) : ℝ := ∑ i ∈ Finset.range M, 1 / (1 / 2 + (i : ℝ)) ^ 4

lemma sg_nonneg (M : ℕ) : 0 ≤ sg M := Finset.sum_nonneg fun i _ => by positivity

lemma E_two {s : ℝ} (h0 : 0 < s) {M : ℕ} : (1 + 4 * s * sg M) * P (1 / 2) M ^ 4 ≤ E s (1 / 2) M ∧ E s (1 / 2) M ≤ Real.exp (4 * s * sg M) * P (1 / 2) M ^ 4 := by
  induction M with
  | zero => simp [E, P, sg]
  | succ M ih =>
    have hx : (0 : ℝ) < (1 / 2 + (M : ℝ)) ^ 4 := by positivity
    have e : sg (M + 1) = sg M + 1 / (1 / 2 + (M : ℝ)) ^ 4 := by rw [sg, Finset.sum_range_succ, ← sg]
    have a := sg_nonneg M
    have hP := P_pos (show (0 : ℝ) < 1 / 2 by norm_num) M
    have f : (1 / 2 + (M : ℝ)) ^ 4 + 4 * s = (1 + 4 * s * (1 / (1 / 2 + (M : ℝ)) ^ 4)) * (1 / 2 + (M : ℝ)) ^ 4 := by field_simp
    rw [E, P, e, f, mul_pow]
    generalize hy : 1 / (1 / 2 + (M : ℝ)) ^ 4 = y
    have y0 : 0 ≤ y := by rw [← hy]; positivity
    constructor
    · calc _ ≤ (1 + 4 * s * sg M) * (1 + 4 * s * y) * (P (1 / 2) M ^ 4 * (1 / 2 + (M : ℝ)) ^ 4) := by
            gcongr; nlinarith [mul_nonneg (mul_nonneg h0.le a) (mul_nonneg h0.le y0)]
        _ = (1 + 4 * s * sg M) * P (1 / 2) M ^ 4 * ((1 + 4 * s * y) * (1 / 2 + (M : ℝ)) ^ 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih.1 (by positivity)
    · calc _ ≤ Real.exp (4 * s * sg M) * P (1 / 2) M ^ 4 * (Real.exp (4 * s * y) * (1 / 2 + (M : ℝ)) ^ 4) := by
            refine mul_le_mul ih.2 ?_ (by positivity) (by positivity)
            gcongr; linarith [Real.add_one_le_exp (4 * s * y)]
        _ = _ := by rw [mul_add (4 * s), Real.exp_add]; ring

lemma D_two {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) {M : ℕ} : (1 + s * sg M) * D s (1 / 2) M ≤ P (1 / 2) M ^ 4 ∧
    P (1 / 2) M ^ 4 ≤ Real.exp ((s + 16 * s ^ 2) * sg M) * D s (1 / 2) M := by
  induction M with
  | zero => simp [D, P, sg]
  | succ M ih =>
    have hx : (0 : ℝ) < (1 / 2 + (M : ℝ)) ^ 4 := by positivity
    have e : sg (M + 1) = sg M + 1 / (1 / 2 + (M : ℝ)) ^ 4 := by rw [sg, Finset.sum_range_succ, ← sg]
    have a := sg_nonneg M
    have hD := D_pos (show s ≤ 1 / 64 by linarith) (le_refl (1 / 2)) M
    have hP := P_pos (show (0 : ℝ) < 1 / 2 by norm_num) M
    have y16 : 1 / (1 / 2 + (M : ℝ)) ^ 4 ≤ 16 := by
      rw [div_le_iff₀ hx]
      have : (1 / 2 : ℝ) ^ 4 ≤ (1 / 2 + (M : ℝ)) ^ 4 := by gcongr; exact half_le M
      norm_num at this ⊢; linarith
    have f : (1 / 2 + (M : ℝ)) ^ 4 - s = (1 - s * (1 / (1 / 2 + (M : ℝ)) ^ 4)) * (1 / 2 + (M : ℝ)) ^ 4 := by field_simp
    rw [D, P, e, f, mul_pow]
    generalize hy : 1 / (1 / 2 + (M : ℝ)) ^ 4 = y at *
    have y0 : 0 ≤ y := by rw [← hy]; positivity
    have t0 : 0 ≤ s * y := by positivity
    have t1 : s * y ≤ 1 / 64 := by nlinarith
    constructor
    · calc _ = D s (1 / 2) M * (1 / 2 + (M : ℝ)) ^ 4 * ((1 + s * (sg M + y)) * (1 - s * y)) := by ring
        _ ≤ D s (1 / 2) M * (1 / 2 + (M : ℝ)) ^ 4 * (1 + s * sg M) := by
            gcongr; nlinarith [mul_nonneg h0.le a]
        _ = (1 + s * sg M) * D s (1 / 2) M * (1 / 2 + (M : ℝ)) ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih.1 hx.le
    · have k : 1 ≤ Real.exp ((s + 16 * s ^ 2) * y) * (1 - s * y) := by
        have g : s * y + (s * y) ^ 2 ≤ (s + 16 * s ^ 2) * y := by nlinarith [mul_nonneg (sq_nonneg s) y0]
        have g2 := Real.add_one_le_exp ((s + 16 * s ^ 2) * y)
        calc (1 : ℝ) ≤ (s * y + (s * y) ^ 2 + 1) * (1 - s * y) + (s * y) ^ 3 := by ring_nf; rfl
          _ ≤ (Real.exp ((s + 16 * s ^ 2) * y)) * (1 - s * y) := by
            have g3 : s * y + (s * y) ^ 2 + (s * y) ^ 2 * 2 * (s * y) + 1 ≤ Real.exp ((s + 16 * s ^ 2) * y) := by
              have q := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (s + 16 * s ^ 2) * y by positivity)
              have w : s * y ≤ (s + 16 * s ^ 2) * y := by nlinarith [mul_nonneg (sq_nonneg s) y0]
              have w2 : (s * y) ^ 2 ≤ ((s + 16 * s ^ 2) * y) ^ 2 := by gcongr
              nlinarith [sq_nonneg (s * y)]
            nlinarith [mul_nonneg (sq_nonneg (s * y)) t0]
      calc _ ≤ Real.exp ((s + 16 * s ^ 2) * sg M) * D s (1 / 2) M * (1 / 2 + (M : ℝ)) ^ 4 * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right ih.2 hx.le
        _ ≤ Real.exp ((s + 16 * s ^ 2) * sg M) * D s (1 / 2) M * (1 / 2 + (M : ℝ)) ^ 4 * (Real.exp ((s + 16 * s ^ 2) * y) * (1 - s * y)) := by
            gcongr
        _ = _ := by rw [mul_add (s + 16 * s ^ 2), Real.exp_add]; ring

lemma sg_lim : Tendsto sg atTop (𝓝 (Real.pi ^ 4 / 6)) := by
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 4 with hf
  have hs : HasSum f (Real.pi ^ 4 / 90) := hasSum_zeta_four
  have h1 : ∀ k : ℕ, f (2 * k) = 1 / 16 * f k := by
    intro k; simp only [f]; push_cast; rw [mul_pow]; norm_num; ring
  have h3 : Summable fun k : ℕ => f (2 * k) := by simp_rw [h1]; exact hs.summable.mul_left _
  have h4 : Summable fun k : ℕ => f (2 * k + 1) := hs.summable.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b h => by simpa using h)
  have h5 := tsum_even_add_odd h3 h4
  simp_rw [h1] at h5
  rw [tsum_mul_left, hs.tsum_eq] at h5
  have e : ∀ i : ℕ, 1 / (1 / 2 + (i : ℝ)) ^ 4 = 16 * f (2 * i + 1) := by
    intro i; simp only [f]; push_cast
    rw [show (1 / 2 + (i : ℝ)) = (2 * i + 1) / 2 by ring]
    have : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    field_simp; norm_num
  have h6 : HasSum (fun i : ℕ => 1 / (1 / 2 + (i : ℝ)) ^ 4) (Real.pi ^ 4 / 6) := by
    simp_rw [e]
    have := h4.hasSum.mul_left 16
    convert! this using 1
    linarith
  exact h6.tendsto_sum_nat

/-! ### Wallis -/
lemma P_prod (x : ℝ) (n : ℕ) : P x n = ∏ j ∈ Finset.range n, (x + j) := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P, ih, Finset.prod_range_succ]

def q (n : ℕ) : ℝ := P (1 / 2) n ^ 2 * n / (n ! : ℝ) ^ 2

lemma q_lim : Tendsto q atTop (𝓝 (1 / Real.pi)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have g := Real.GammaSeq_tendsto_Gamma (1 / 2)
  rw [Real.Gamma_one_half_eq] at g
  have l := ((tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).mul ((g.pow 2).inv₀ (by positivity)))
  rw [Real.sq_sqrt Real.pi_pos.le, one_mul, ← one_div] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := P_pos (show (0 : ℝ) < 1 / 2 by norm_num) (n + 1)
  have e : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  rw [q, Real.GammaSeq, ← P_prod, Nat.factorial_succ, div_pow, mul_pow, e]
  push_cast
  field_simp

lemma P_half (m : ℕ) : ((2 * m)! : ℝ) = 4 ^ m * m ! * P (1 / 2) m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, ih, Nat.factorial_succ, P]
    push_cast; ring

def Wa (N : ℕ) : ℝ := ((N : ℝ) + 1 + 1) ^ 5 * P (1 / 2) (2 * N + 1) ^ 4 / (256 ^ (N + 1) * ((N + 1)! : ℝ) ^ 2 * P (1 / 2) (N + 1) ^ 6)

lemma Wa_lim : Tendsto Wa atTop (𝓝 (1 / (64 * Real.pi))) := by
  have t1 : Tendsto (fun N : ℕ => 2 * (N + 1)) atTop atTop := tendsto_atTop_mono (fun N => by simp only [id]; omega) tendsto_id
  have l1 := (q_lim.comp t1).pow 2
  have l2 := q_lim.comp (tendsto_add_atTop_nat 1)
  have l3 : Tendsto (fun N : ℕ => ((N : ℝ) + 1 + 1) ^ 5 / (4 * ((N : ℝ) + 1) * (2 * N + 3 / 2) ^ 4)) atTop (𝓝 (1 / 64)) := by
    have i := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have n1 : Tendsto (fun N : ℕ => (1 + 2 * (1 / (N : ℝ))) ^ 5 / (4 * (1 + 1 / (N : ℝ)) * (2 + 3 / 2 * (1 / (N : ℝ))) ^ 4)) atTop
        (𝓝 ((1 + 2 * 0) ^ 5 / (4 * (1 + 0) * (2 + 3 / 2 * 0) ^ 4))) :=
      (((i.const_mul 2).const_add 1).pow 5).div ((((i.const_add 1).const_mul 4)).mul (((i.const_mul (3 / 2)).const_add 2).pow 4)) (by norm_num)
    have e : ((1 + 2 * 0) ^ 5 / (4 * (1 + 0) * (2 + 3 / 2 * 0) ^ 4) : ℝ) = 1 / 64 := by norm_num
    rw [e] at n1
    refine n1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    field_simp
    ring
  have l := (l3.mul l1).div l2 (by have := Real.pi_pos; positivity)
  have e : (1 / 64 * (1 / Real.pi) ^ 2 / (1 / Real.pi) : ℝ) = 1 / (64 * Real.pi) := by have := Real.pi_pos; field_simp
  rw [e] at l
  refine l.congr fun N => ?_
  have hP := P_pos (show (0 : ℝ) < 1 / 2 by norm_num) (N + 1)
  have hP2 := P_pos (show (0 : ℝ) < 1 / 2 by norm_num) (2 * N + 1)
  have h2 := P_half (N + 1)
  simp only [Function.comp, Pi.div_apply, Wa, q]
  rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring] at *
  rw [h2, P_succ (1 / 2) (2 * N + 1), show (256 : ℝ) ^ (N + 1) = (4 ^ (N + 1)) ^ 4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  push_cast
  rw [show (1 / 2 + (2 * (N : ℝ) + 1)) = 2 * N + 3 / 2 by ring, show (2 * (N : ℝ) + 1 + 1) = 2 * (N + 1) by ring]
  have k : (2 * (N : ℝ) + 3 / 2) ≠ 0 := by positivity
  generalize 2 * (N : ℝ) + 3 / 2 = w at *
  generalize (4 : ℝ) ^ (N + 1) = y
  field_simp
  ring

/-- `V s` as a limit of products. -/
lemma V_prod {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) : Tendsto (fun N : ℕ => E s (1 / 2) (2 * N + 1) / P (1 / 2) (2 * N + 1) ^ 4 *
    (P (1 / 2) (N + 1) ^ 4 / D s (1 / 2) (N + 1))) atTop (𝓝 (V s * (Real.pi / 16))) := by
  have h1' : s ≤ 1 / 64 := by linarith
  have key : ∀ N : ℕ, U s N * E s (2 * 0 - 1 / 2) (2 * N) = 256 ^ N * (N ! : ℝ) ^ 2 * P (1 / 2) N ^ 2 * D s (1 / 2) N * U s 0 := by
    intro N
    induction N with
    | zero => simp [E, D, P]
    | succ N ih =>
      have hN : (0 : ℝ) ≤ N := N.cast_nonneg
      have us := U_succ h0 h1 hN
      rw [show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring, us, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, E_succ, E_succ, D_succ, P_succ, Nat.factorial_succ, r]
      push_cast
      rw [show (2 * 0 - 1 / 2 + 2 * (N : ℝ)) = 2 * N - 1 / 2 by ring, show (2 * 0 - 1 / 2 + (2 * (N : ℝ) + 1)) = 2 * N + 1 / 2 by ring]
      have a3 : (2 * (N : ℝ) - 1 / 2) ^ 4 + 4 * s ≠ 0 := by positivity
      have a4 : (2 * (N : ℝ) + 1 / 2) ^ 4 + 4 * s ≠ 0 := by positivity
      generalize (2 * (N : ℝ) - 1 / 2) ^ 4 + 4 * s = e3 at *
      generalize (2 * (N : ℝ) + 1 / 2) ^ 4 + 4 * s = e4 at *
      have e : 256 * ((N : ℝ) + 1) ^ 2 * (N + 1 / 2) ^ 2 * ((1 / 2 + (N : ℝ)) ^ 4 - s) / (e3 * e4) * U s N * (E s (2 * 0 - 1 / 2) (2 * N) * e3 * e4) =
          256 * ((N : ℝ) + 1) ^ 2 * (N + 1 / 2) ^ 2 * ((1 / 2 + (N : ℝ)) ^ 4 - s) * (U s N * E s (2 * 0 - 1 / 2) (2 * N)) := by field_simp
      rw [e, ih]; ring
  have hp := Real.pi_pos
  have R := (((U_lim h0 h1).comp (tendsto_add_atTop_nat 1)).mul Wa_lim).const_mul 16
  have e16 : (16 * (64 * (1 / (64 * Real.pi))) : ℝ) = 16 / Real.pi := by field_simp
  rw [e16] at R
  have L := (tendsto_const_nhds (x := V s)).div R (by positivity)
  have e2 : V s / (16 / Real.pi) = V s * (Real.pi / 16) := by field_simp
  rw [e2] at L
  have ne := ((U_lim h0 h1).comp (tendsto_add_atTop_nat 1)).eventually_ne (show (64 : ℝ) ≠ 0 by norm_num)
  refine L.congr' ?_
  filter_upwards [ne] with N hN
  have k := key (N + 1)
  have v := V_eq h0 h1
  have hP := (P_pos (show (0 : ℝ) < 1 / 2 by norm_num) (N + 1)).ne'
  have hP2 := (P_pos (show (0 : ℝ) < 1 / 2 by norm_num) (2 * N + 1)).ne'
  have hD := (D_pos h1' (le_refl (1 / 2)) (N + 1)).ne'
  rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, E_succ', show (2 * 0 - 1 / 2 + 1 : ℝ) = 1 / 2 by norm_num, show ((2 * 0 - 1 / 2 : ℝ)) ^ 4 = 1 / 16 by norm_num] at k
  simp only [Function.comp, Pi.div_apply] at hN ⊢
  have hU := (div_ne_zero_iff.1 hN).1
  have hN5 := (div_ne_zero_iff.1 hN).2
  have R0 : (1 / 16 + 4 * s) ≠ 0 := by positivity
  have k2 : V s * (256 ^ (N + 1) * ((N + 1)! : ℝ) ^ 2 * P (1 / 2) (N + 1) ^ 2 * D s (1 / 2) (N + 1)) = 16 * (U s ((N + 1 : ℕ) : ℝ) * E s (1 / 2) (2 * N + 1)) := by
    apply mul_right_cancel₀ R0
    linear_combination (256 ^ (N + 1) * ((N + 1)! : ℝ) ^ 2 * P (1 / 2) (N + 1) ^ 2 * D s (1 / 2) (N + 1)) * v - 16 * k
  rw [Wa]
  have c : (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 1 + 1 := by push_cast; ring
  rw [c] at hN5 ⊢
  have f : ((N + 1)! : ℝ) ≠ 0 := by positivity
  generalize U s ((N + 1 : ℕ) : ℝ) = u1 at *
  generalize E s (1 / 2) (2 * N + 1) = e1 at *
  generalize D s (1 / 2) (N + 1) = d1 at *
  generalize P (1 / 2) (N + 1) = p1 at *
  generalize P (1 / 2) (2 * N + 1) = p2 at *
  generalize ((N + 1)! : ℝ) = f1 at *
  have hN6 : ((N : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp
  linear_combination k2

lemma V_two {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 1024) :
    (1 + 4 * s * (Real.pi ^ 4 / 6)) * (1 + s * (Real.pi ^ 4 / 6)) ≤ V s * (Real.pi / 16) ∧
      V s * (Real.pi / 16) ≤ Real.exp (4 * s * (Real.pi ^ 4 / 6)) * Real.exp ((s + 16 * s ^ 2) * (Real.pi ^ 4 / 6)) := by
  have l := V_prod h0 h1
  have t1 : Tendsto (fun N : ℕ => sg (2 * N + 1)) atTop (𝓝 (Real.pi ^ 4 / 6)) := sg_lim.comp (tendsto_atTop_mono (fun N => by simp only [id]; omega) tendsto_id)
  have t2 : Tendsto (fun N : ℕ => sg (N + 1)) atTop (𝓝 (Real.pi ^ 4 / 6)) := sg_lim.comp (tendsto_add_atTop_nat 1)
  have pos := fun M : ℕ => P_pos (show (0 : ℝ) < 1 / 2 by norm_num) M
  have dpos := fun M : ℕ => D_pos (show s ≤ 1 / 64 by linarith) (le_refl (1 / 2)) M
  constructor
  · refine le_of_tendsto_of_tendsto' ((((t1.const_mul (4 * s)).const_add 1)).mul ((t2.const_mul s).const_add 1)) l fun N => ?_
    have a := (E_two h0 (M := 2 * N + 1)).1
    have b := (D_two h0 h1 (M := N + 1)).1
    have p1 := pos (2 * N + 1)
    have p2 := pos (N + 1)
    have d := dpos (N + 1)
    have s1 := sg_nonneg (2 * N + 1)
    have s2 := sg_nonneg (N + 1)
    refine mul_le_mul ?_ ?_ (by positivity) (div_nonneg (E_pos h0 _ _).le (by positivity))
    · rw [le_div_iff₀ (by positivity)]; exact a
    · rw [le_div_iff₀ d]; exact b
  · refine le_of_tendsto_of_tendsto' l ((Real.continuous_exp.tendsto _).comp (t1.const_mul (4 * s)) |>.mul
      ((Real.continuous_exp.tendsto _).comp (t2.const_mul (s + 16 * s ^ 2)))) fun N => ?_
    have a := (E_two h0 (M := 2 * N + 1)).2
    have b := (D_two h0 h1 (M := N + 1)).2
    have p1 := pos (2 * N + 1)
    have p2 := pos (N + 1)
    have d := dpos (N + 1)
    simp only [Function.comp]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [div_le_iff₀ (by positivity)]; exact a
    · rw [div_le_iff₀ d]; exact b

lemma V_zero_lim : Tendsto V (𝓝[>] 0) (𝓝 (16 / Real.pi)) := by
  have hp := Real.pi_pos
  have c1 : Tendsto (fun s : ℝ => (1 + 4 * s * (Real.pi ^ 4 / 6)) * (1 + s * (Real.pi ^ 4 / 6))) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun s : ℝ => (1 + 4 * s * (Real.pi ^ 4 / 6)) * (1 + s * (Real.pi ^ 4 / 6))) 0 := by fun_prop
    have := this.tendsto
    simp only [mul_zero, zero_mul, add_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun s : ℝ => Real.exp (4 * s * (Real.pi ^ 4 / 6)) * Real.exp ((s + 16 * s ^ 2) * (Real.pi ^ 4 / 6))) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun s : ℝ => Real.exp (4 * s * (Real.pi ^ 4 / 6)) * Real.exp ((s + 16 * s ^ 2) * (Real.pi ^ 4 / 6))) 0 := by fun_prop
    have := this.tendsto
    simp at this
    exact this.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 / 1024 := by filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 1024 by norm_num)] with s hs using hs
  have l : Tendsto (fun s => V s * (Real.pi / 16)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' c1 c2 (ev.mono fun s hs => (V_two hs.1 hs.2).1) (ev.mono fun s hs => (V_two hs.1 hs.2).2)
  have := l.mul_const (16 / Real.pi)
  rw [one_mul] at this
  refine this.congr fun s => ?_
  field_simp

lemma V_slope : Tendsto (fun s => s⁻¹ * (V s - 16 / Real.pi)) (𝓝[>] 0) (𝓝 (40 * Real.pi ^ 3 / 3)) := by
  have hp := Real.pi_pos
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 / 1024 := by filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 1024 by norm_num)] with s hs using hs
  have c1 : Tendsto (fun s : ℝ => s⁻¹ * ((1 + 4 * s * (Real.pi ^ 4 / 6)) * (1 + s * (Real.pi ^ 4 / 6)) - 1)) (𝓝[>] 0) (𝓝 (5 * (Real.pi ^ 4 / 6))) := by
    have : ContinuousAt (fun s : ℝ => 5 * (Real.pi ^ 4 / 6) + 4 * s * (Real.pi ^ 4 / 6) ^ 2) 0 := by fun_prop
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [mul_zero, zero_mul, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : s ≠ 0 := (Set.mem_Ioi.1 hs).ne'
    field_simp
    ring
  have c2 : Tendsto (fun s : ℝ => s⁻¹ * (Real.exp (4 * s * (Real.pi ^ 4 / 6)) * Real.exp ((s + 16 * s ^ 2) * (Real.pi ^ 4 / 6)) - 1)) (𝓝[>] 0) (𝓝 (5 * (Real.pi ^ 4 / 6))) := by
    have d : HasDerivAt (fun s : ℝ => Real.exp (4 * s * (Real.pi ^ 4 / 6) + (s + 16 * s ^ 2) * (Real.pi ^ 4 / 6))) (5 * (Real.pi ^ 4 / 6)) 0 := by
      have i : HasDerivAt (fun s : ℝ => 4 * s * (Real.pi ^ 4 / 6) + (s + 16 * s ^ 2) * (Real.pi ^ 4 / 6)) (5 * (Real.pi ^ 4 / 6)) 0 := by
        have a := (((hasDerivAt_id (0 : ℝ)).const_mul 4).mul_const (Real.pi ^ 4 / 6)).add
          (((hasDerivAt_id (0 : ℝ)).add (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 16)).mul_const (Real.pi ^ 4 / 6))
        convert! a using 1
        simp; ring
      have := i.exp
      simpa using this
    have := d.tendsto_slope_zero_right
    simp only [zero_add, smul_eq_mul, mul_zero, zero_mul] at this
    refine this.congr fun s => ?_
    rw [Real.exp_add]; norm_num
  have l : Tendsto (fun s => s⁻¹ * (V s * (Real.pi / 16) - 1)) (𝓝[>] 0) (𝓝 (5 * (Real.pi ^ 4 / 6))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' c1 c2
      (ev.mono fun s hs => mul_le_mul_of_nonneg_left (by linarith [(V_two hs.1 hs.2).1]) (inv_nonneg.2 hs.1.le))
      (ev.mono fun s hs => mul_le_mul_of_nonneg_left (by linarith [(V_two hs.1 hs.2).2]) (inv_nonneg.2 hs.1.le))
  have := l.mul_const (16 / Real.pi)
  have e : 5 * (Real.pi ^ 4 / 6) * (16 / Real.pi) = 40 * Real.pi ^ 3 / 3 := by field_simp; ring
  rw [e] at this
  refine this.congr fun s => ?_
  field_simp

/-! ### Termwise derivative -/
def LE (s : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 4 / ((1 / 2 + (j : ℝ)) ^ 4 + 4 * s)
def LD (s : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, 1 / ((1 / 2 + (j : ℝ)) ^ 4 - s)
def p' (s : ℝ) (n : ℕ) : ℝ := (b0 n * (1 / 2 + (n : ℝ)) ^ 4 + a0 n) / (16 * ((1 / 2 + (n : ℝ)) ^ 4 - s) ^ 2)
def v' (n : ℕ) (s : ℝ) : ℝ := B s n * (2 * LE s n + LD s n) * p s n + B s n * p' s n

lemma E_deriv (n : ℕ) (s : ℝ) (h0 : 0 ≤ s) : HasDerivAt (fun s => E s (1 / 2) n) (E s (1 / 2) n * LE s n) s := by
  induction n with
  | zero => simpa [E, LE] using hasDerivAt_const s (1 : ℝ)
  | succ n ih =>
    have l : HasDerivAt (fun s : ℝ => (1 / 2 + (n : ℝ)) ^ 4 + 4 * s) 4 s := by simpa using ((hasDerivAt_id s).const_mul 4).const_add ((1 / 2 + (n : ℝ)) ^ 4)
    simp only [E]
    convert! ih.mul l using 1
    have : (1 / 2 + (n : ℝ)) ^ 4 + 4 * s ≠ 0 := by positivity
    rw [LE, Finset.sum_range_succ, ← LE]
    generalize (1 / 2 + (n : ℝ)) ^ 4 + 4 * s = w at *
    field_simp

lemma D_deriv (n : ℕ) (s : ℝ) (h1 : s ≤ 1 / 64) : HasDerivAt (fun s => D s (1 / 2) n) (-(D s (1 / 2) n * LD s n)) s := by
  induction n with
  | zero => simpa [D, LD] using hasDerivAt_const s (1 : ℝ)
  | succ n ih =>
    have l : HasDerivAt (fun s : ℝ => (1 / 2 + (n : ℝ)) ^ 4 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub ((1 / 2 + (n : ℝ)) ^ 4)
    simp only [D]
    convert! ih.mul l using 1
    have : (1 / 2 + (n : ℝ)) ^ 4 - s ≠ 0 := (fac_pos h1 (half_le n)).ne'
    rw [LD, Finset.sum_range_succ, ← LD]
    generalize (1 / 2 + (n : ℝ)) ^ 4 - s = w at *
    field_simp
    ring

lemma v_deriv (n : ℕ) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 1024) : HasDerivAt (fun s => B s n * p s n) (v' n s) s := by
  have h1' : s ≤ 1 / 64 := by linarith
  have q1 := (P_pos (show (0 : ℝ) < 1 / 2 by norm_num) n).ne'
  have qD := (D_pos h1' (le_refl (1 / 2)) n).ne'
  have qx := (fac_pos h1' (half_le n)).ne'
  have dB : HasDerivAt (fun s => B s n) (B s n * (2 * LE s n + LD s n)) s := by
    have d := (((E_deriv n s h0).pow 2).div (D_deriv n s h1') qD).const_mul (1 / (64 ^ n * (n ! : ℝ) ^ 3 * P (1 / 2) n))
    have e : (fun s => B s n) = fun s => 1 / (64 ^ n * (n ! : ℝ) ^ 3 * P (1 / 2) n) * (E s (1 / 2) n ^ 2 / D s (1 / 2) n) := by
      ext s; rw [B]; simp only [div_eq_mul_inv, mul_inv]; ring
    have e' := congrFun e s
    rw [e', e]
    convert! d using 1
    simp only [Pi.pow_apply]
    generalize D s (1 / 2) n = y at *
    field_simp
    ring
  have dp : HasDerivAt (fun s => p s n) (p' s n) s := by
    have n1 : HasDerivAt (fun s : ℝ => a0 n + b0 n * s) (b0 n) s := by simpa using ((hasDerivAt_id s).const_mul (b0 n)).const_add (a0 n)
    have n2 : HasDerivAt (fun s : ℝ => 16 * ((1 / 2 + (n : ℝ)) ^ 4 - s)) (-16) s := by
      simpa using ((hasDerivAt_id s).const_sub ((1 / 2 + (n : ℝ)) ^ 4)).const_mul 16
    have d := n1.div n2 (mul_ne_zero (by norm_num) qx)
    convert! d using 1
    rw [p']
    obtain ⟨y, hy⟩ : ∃ y, y = (1 / 2 + (n : ℝ)) ^ 4 - s := ⟨_, rfl⟩
    have hx : (1 / 2 + (n : ℝ)) ^ 4 = y + s := by rw [hy]; ring
    rw [← hy] at qx
    rw [hx, show y + s - s = y by ring]
    field_simp
    ring
  exact dB.mul dp

lemma v'_bd (n : ℕ) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 1024) : ‖v' n s‖ ≤ 20000000 * (((n : ℝ) + 1) ^ 5 * (1 / 8) ^ n) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have a := B_bd h0 h1 n
  have b := p_bd h0 h1 n
  have lo : ∀ j : ℕ, (1 / 16 : ℝ) ≤ (1 / 2 + (j : ℝ)) ^ 4 := by
    intro j
    have : (1 / 2 : ℝ) ^ 4 ≤ (1 / 2 + (j : ℝ)) ^ 4 := by gcongr; exact half_le j
    norm_num at this ⊢; linarith
  have le0 : 0 ≤ LE s n := Finset.sum_nonneg fun j _ => by positivity
  have le1 : LE s n ≤ n * 64 := by
    calc _ ≤ ∑ j ∈ Finset.range n, (64 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := lo j
          rw [div_le_iff₀ (by linarith)]; linarith
      _ = _ := by simp
  have ld0 : 0 ≤ LD s n := Finset.sum_nonneg fun j _ => by have := lo j; exact div_nonneg zero_le_one (by linarith)
  have ld1 : LD s n ≤ n * 32 := by
    calc _ ≤ ∑ j ∈ Finset.range n, (32 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := lo j
          rw [div_le_iff₀ (by linarith)]; linarith
      _ = _ := by simp
  have y' := xs h1 n
  have hx := lo n
  have xx := x4 n
  have p0 : 0 ≤ p' s n := by rw [p', a0, b0]; positivity
  have p1 : p' s n ≤ 1000000 := by
    have den : 4 * ((1 / 2 + (n : ℝ)) ^ 4) ^ 2 ≤ 16 * ((1 / 2 + (n : ℝ)) ^ 4 - s) ^ 2 := by nlinarith
    have dpos : 0 < 4 * ((1 / 2 + (n : ℝ)) ^ 4) ^ 2 := by positivity
    rw [p']
    refine (div_le_div_of_nonneg_left (by rw [a0, b0]; positivity) dpos den).trans ?_
    rw [div_le_iff₀ dpos]
    have m1 : a0 n ≤ 4000 * ((n : ℝ) + 1) ^ 5 := by
      have : 0 ≤ 4000 * ((n : ℝ) + 1) ^ 5 - a0 n := by rw [a0]; ring_nf; positivity
      linarith
    have m2 : b0 n ≤ 448 * ((n : ℝ) + 1) ^ 4 := by
      have : 0 ≤ 448 * ((n : ℝ) + 1) ^ 4 - b0 n := by rw [b0]; ring_nf; positivity
      linarith
    generalize (1 / 2 + (n : ℝ)) ^ 4 = X at *
    have n1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have pw : ((n : ℝ) + 1) ^ 5 ≤ ((n : ℝ) + 1) ^ 8 := pow_le_pow_right₀ n1 (by norm_num)
    have X2 : ((n : ℝ) + 1) ^ 8 / 256 ≤ X ^ 2 := by
      calc ((n : ℝ) + 1) ^ 8 / 256 = (((n : ℝ) + 1) ^ 4 / 16) ^ 2 := by ring
        _ ≤ X ^ 2 := by gcongr
    have t : b0 n * X ≤ 7168 * X ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 m2) (by linarith : (0 : ℝ) ≤ X), mul_nonneg (sub_nonneg.2 xx) (by linarith : (0 : ℝ) ≤ X)]
    nlinarith
  rw [v', Real.norm_eq_abs, abs_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg a.1 (by linarith)) b.1) (mul_nonneg a.1 p0))]
  calc _ ≤ 8 * (1 / 8) ^ n * (160 * (n + 1)) * (9000 * ((n : ℝ) + 1)) + 8 * (1 / 8) ^ n * 1000000 := by
        refine _root_.add_le_add (mul_le_mul (mul_le_mul a.2 (by linarith) (by linarith) (by positivity)) b.2 b.1 (by positivity)) (mul_le_mul a.2 p1 p0 (by positivity))
    _ = (1 / 8) ^ n * (11520000 * ((n : ℝ) + 1) ^ 2 + 8000000) := by ring
    _ ≤ (1 / 8) ^ n * (20000000 * ((n : ℝ) + 1) ^ 5) := by
        gcongr
        have : 0 ≤ 20000000 * ((n : ℝ) + 1) ^ 5 - (11520000 * ((n : ℝ) + 1) ^ 2 + 8000000) := by ring_nf; positivity
        linarith
    _ = _ := by ring

lemma V_zero : V 0 = 16 / Real.pi := by
  refine tendsto_nhds_unique ?_ V_zero_lim
  refine tendsto_tsum_of_dominated_convergence (geo8 72000) (fun n => ?_) ?_
  · exact ((v_deriv n 0 le_rfl (by norm_num)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 1024 by norm_num)] with s hs n using v_bd hs.1.le hs.2 n

lemma main_sum : HasSum (fun n => v' n 0) (40 * Real.pi ^ 3 / 3) := by
  have hd : (0 : ℝ) < 1 / 1024 := by norm_num
  have hs : Summable (fun n => v' n 0) := .of_norm_bounded (geo8 20000000) (fun n => v'_bd n 0 le_rfl (by norm_num))
  have l : Tendsto (fun s => ∑' n, s⁻¹ * (B s n * p s n - B 0 n * p 0 n)) (𝓝[>] 0) (𝓝 (∑' n, v' n 0)) := by
    refine tendsto_tsum_of_dominated_convergence (geo8 20000000) (fun n => ?_) ?_
    · have := (v_deriv n 0 le_rfl (by norm_num)).tendsto_slope_zero_right
      simpa using this
    · filter_upwards [Ioc_mem_nhdsGT hd] with s hs n
      have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => B s n * p s n) (f' := v' n) (s := Set.Icc 0 (1 / 1024)) (x := 0) (y := s)
        (fun y hy => (v_deriv n y hy.1 hy.2).hasDerivWithinAt) (fun y hy => v'_bd n y hy.1 hy.2) (convex_Icc 0 _) ⟨le_rfl, hd.le⟩ ⟨hs.1.le, hs.2⟩
      rw [norm_mul, norm_inv, Real.norm_of_nonneg hs.1.le, inv_mul_le_iff₀ hs.1]
      rw [sub_zero, Real.norm_of_nonneg hs.1.le] at m
      linarith
  have e : ∑' n, v' n 0 = 40 * Real.pi ^ 3 / 3 := by
    refine tendsto_nhds_unique (l.congr' ?_) V_slope
    filter_upwards [Ioc_mem_nhdsGT hd] with s hs
    rw [tsum_mul_left, ← V_zero]
    congr 1
    exact ((V_sum hs.1.le hs.2).sub (V_sum le_rfl (by norm_num))).tsum_eq
  rw [← e]; exact hs.hasSum

open OMA.S_arxiv_2307_03086

lemma term_eq (n : ℕ) : term n = 1 / 16 * v' n 0 := by
  have hP := (P_pos (show (0 : ℝ) < 1 / 2 by norm_num) n).ne'
  have E0 : E 0 (1 / 2) n = P (1 / 2) n ^ 4 := by
    induction n with
    | zero => simp [E, P]
    | succ n ih => rw [E, P, ih (P_pos (by norm_num) n).ne']; ring
  have D0 : D 0 (1 / 2) n = P (1 / 2) n ^ 4 := by
    clear E0
    induction n with
    | zero => simp [D, P]
    | succ n ih => rw [D, P, ih (P_pos (by norm_num) n).ne']; ring
  have f0 : (n ! : ℝ) ≠ 0 := by positivity
  have ch : ((2 * n).choose n : ℝ) = 4 ^ n * P (1 / 2) n / n ! := by
    have h3 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h3
    have h4 : ((2 * n).choose n : ℝ) * n ! * n ! = (2 * n)! := by exact_mod_cast h3
    rw [P_half] at h4
    rw [eq_div_iff f0]
    apply mul_right_cancel₀ f0
    linarith
  have B0 : B 0 n = ((2 * n).choose n : ℝ) ^ 3 / 4096 ^ n := by
    have h1 : (4096 : ℝ) ^ n = 64 ^ n * 64 ^ n := by rw [← mul_pow]; norm_num
    have h2 : ((4 : ℝ) ^ n) ^ 3 = 64 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [B, E0, D0, ch, h1, div_pow, mul_pow, h2]
    generalize P (1 / 2) n = y at *
    field_simp
  have k : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have p00 : p 0 n = 42 * n + 5 := by
    rw [p, a0, sub_zero, mul_zero, add_zero, show (1 / 2 + (n : ℝ)) = (2 * n + 1) / 2 by ring]
    field_simp; ring
  have p0' : p' 0 n = 400 / (2 * n + 1) ^ 3 := by
    rw [p', a0, b0, sub_zero, show (1 / 2 + (n : ℝ)) = (2 * n + 1) / 2 by ring]
    field_simp; ring
  have hL : 2 * LE 0 n + LD 0 n = 144 * ∑ j ∈ Finset.range n, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 4 := by
    rw [LE, LD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_zero, add_zero, sub_zero, show (1 / 2 + (j : ℝ)) = (2 * j + 1) / 2 by ring]
    field_simp; norm_num
  rw [v', hL, p00, p0', B0, term]
  ring

theorem sol : type_of% @OMA.S_arxiv_2307_03086.main := by
  have h := main_sum.mul_left (1 / 16)
  have e : 1 / 16 * (40 * Real.pi ^ 3 / 3) = 5 / 6 * Real.pi ^ 3 := by ring
  rw [e] at h
  convert! h using 1
  ext n; exact term_eq n
end SunO

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03086.main := SunO.sol
