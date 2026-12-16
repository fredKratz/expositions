import OMAStatements.S_oeis_a379399
import Mathlib

-- The upper bound below is ported from the merged R1.H2 proof, commit f69f78171ef4fba2ff9ce77d77ee6b0e30f954ea.


-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMAmo302465R1H1Legendre

/-- `k` is a sum of three natural squares. -/
def S3 (k : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → S3 m) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → S3 k := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩



lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : S3 m := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : S3 m := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb



/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → S3 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMAmo302465R1H1Legendre



namespace A379399Bits

/-- The multiset contains positive cube values with roots at most a. -/
def Bounded (a j n : ℕ) (M : Multiset ℕ) : Prop :=
  M.sum = n ∧ M.card ≤ j ∧ ∀ x ∈ M, ∃ b : ℕ, 0 < b ∧ b ≤ a ∧ x = b^3

def Color (r : ℕ) (M : Multiset ℕ) : Prop :=
  ∃ b : ℕ, b % 5 = r ∧ b^3 ∈ M ∧ ∀ x ∈ M, x ≤ b^3

def Five (j n : ℕ) : Prop :=
  ∃ f : Fin 5 → Multiset ℕ, Function.Injective f ∧
    ∀ i, (f i).sum = n ∧ (f i).card ≤ j ∧ ∀ x ∈ f i, ∃ b : ℕ, 0 < b ∧ x = b^3

private theorem grow {a j n : ℕ} {M : Multiset ℕ} (h : Bounded a j n M) :
    Bounded (a+1) j n M := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro x hx
  obtain ⟨b,hb,hba,rfl⟩ := h.2.2 x hx
  exact ⟨b,hb,by omega,rfl⟩

private theorem adjoin {a j n : ℕ} (ha : 0 < a) {M : Multiset ℕ} (h : Bounded a j n M) :
    Bounded a (j+1) (n+a^3) (a^3 ::ₘ M) ∧ Color (a%5) (a^3 ::ₘ M) := by
  constructor
  · refine ⟨by simp [h.1,add_comm], by simpa using h.2.1, ?_⟩
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ⟨a,ha,le_rfl,rfl⟩
    · exact h.2.2 x hx
  · refine ⟨a,rfl,by simp,?_⟩
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · rfl
    · obtain ⟨b,_,hb,rfl⟩ := h.2.2 x hx
      exact Nat.pow_le_pow_left hb _

abbrev Word := ℕ × ℕ

def cell (a r prev : ℕ) (old : Word) : Word :=
  let v := prev <<< (a^3)
  (old.1 ||| v, if a%5=r then old.2 ||| v else old.2)

def update (a r prev : ℕ) : List Word → List Word
  | [] => []
  | old::rest =>
    let z := cell a r prev old
    z :: update a r z.1 rest

def table (r j : ℕ) : ℕ → List Word
  | 0 => List.replicate j (1,0)
  | a+1 => update (a+1) r 1 (table r j a)

def cellOK (a r j : ℕ) (t : Word) : Prop :=
  (∀ n, t.1.testBit n → ∃ M, Bounded a j n M) ∧
  (∀ n, t.2.testBit n → ∃ M, Bounded a j n M ∧ Color r M)

def rowOK (a r j : ℕ) : List Word → Prop
  | [] => True
  | t::rest => cellOK a r j t ∧ rowOK a r (j+1) rest

private theorem emptyOK (a r j : ℕ) : cellOK a r j (1,0) := by
  constructor
  · intro n h
    obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact ⟨0,by simp [Bounded]⟩
  · simp

private theorem cell_sound {a r j prev : ℕ} {old : Word}
    (ho : cellOK a r (j+1) old)
    (hp : ∀ n, prev.testBit n → ∃ M, Bounded (a+1) j n M) :
    cellOK (a+1) r (j+1) (cell (a+1) r prev old) := by
  have addbit (n : ℕ) (h : (prev <<< ((a+1)^3)).testBit n) :
      ∃ M, Bounded (a+1) (j+1) n M ∧ Color ((a+1)%5) M := by
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨M,hM⟩ := hp _ h.2
    have ha := adjoin (by omega : 0 < a + 1) hM
    rw [Nat.sub_add_cancel h.1] at ha
    exact ⟨_,ha⟩
  constructor
  · intro n hn
    change (old.1 ||| (prev <<< ((a+1)^3))).testBit n = true at hn
    rw [Nat.testBit_or, Bool.or_eq_true] at hn
    rcases hn with h | h
    · obtain ⟨M,hM⟩ := ho.1 n h
      exact ⟨M,grow hM⟩
    · obtain ⟨M,hM,_⟩ := addbit n h
      exact ⟨M,hM⟩
  · intro n hn
    by_cases h : (a+1)%5=r
    · simp only [cell, h, if_true, Nat.testBit_or, Bool.or_eq_true] at hn
      rcases hn with hn | hn
      · obtain ⟨M,hM,hC⟩ := ho.2 n hn
        exact ⟨M,grow hM,hC⟩
      · simpa [h] using addbit n hn
    · simp only [cell, h, if_false] at hn
      obtain ⟨M,hM,hC⟩ := ho.2 n hn
      exact ⟨M,grow hM,hC⟩

private theorem update_sound {a r : ℕ} (old : List Word) (j prev : ℕ)
    (ho : rowOK a r (j+1) old) (hp : ∀ n, prev.testBit n → ∃ M, Bounded (a+1) j n M) :
    rowOK (a+1) r (j+1) (update (a+1) r prev old) := by
  induction old generalizing j prev with
  | nil => trivial
  | cons t rest ih =>
    have hc := cell_sound ho.1 hp
    exact ⟨hc,ih (j+1) _ ho.2 hc.1⟩

theorem table_sound (r j a : ℕ) : rowOK a r 1 (table r j a) := by
  induction a with
  | zero =>
    suffices ∀ j k, rowOK 0 r k (List.replicate j (1,0)) from this j 1
    intro l
    induction l with
    | zero => intro; trivial
    | succ l ih =>
      intro k
      rw [List.replicate_succ]
      exact ⟨emptyOK _ _ _,ih _⟩
  | succ a ih =>
    exact update_sound _ 0 1 ih (emptyOK (a+1) r 0).1

def readLast (r j a : ℕ) : ℕ := ((table r (j+1) a)[j]?.getD (0,0)).2

private theorem read_sound {a r i j : ℕ} {s : List Word} (hs : rowOK a r j s) :
    ∀ n, ((s[i]?.getD (0,0)).2).testBit n → ∃ M, Bounded a (j+i) n M ∧ Color r M := by
  induction s generalizing i j with
  | nil => simp
  | cons t rest ih =>
    cases i with
    | zero => simpa using hs.1.2
    | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (ih (i:=i) (j:=j+1) hs.2)

def interval (w L K : ℕ) : Bool :=
  ((w >>> L) % (2^(K-L+1))) == 2^(K-L+1)-1

theorem interval_sound {w L K n : ℕ} (h : interval w L K = true)
    (hl : L ≤ n) (hk : n ≤ K) : w.testBit n := by
  have he := congrArg (fun x : ℕ => x.testBit (n-L)) (beq_iff_eq.mp h)
  have hi : n-L < K-L+1 := by omega
  simpa [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hi, Nat.add_sub_of_le hl] using he

theorem certificate {j a n : ℕ} (h : ∀ i : Fin 5, (readLast i j a).testBit n) : Five (j+1) n := by
  have hh (i : Fin 5) : ∃ M, Bounded a (j+1) n M ∧ Color i M := by
    simpa [readLast,add_comm] using
      (read_sound (i:=j) (table_sound i (j+1) a) n (h i))
  choose M hM hC using hh
  refine ⟨M, ?_, fun i => ⟨(hM i).1,(hM i).2.1,?_⟩⟩
  · intro i k he
    obtain ⟨b,hb,hbi,hbm⟩ := hC i
    obtain ⟨c,hc,hci,hcm⟩ := hC k
    have hbc := hcm _ (he ▸ hbi)
    have hcb := hbm _ (he.symm ▸ hci)
    have eq : b=c := by
      rcases lt_trichotomy b c with h | h | h
      · exact False.elim ((not_lt_of_ge hcb) (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)))
      · exact h
      · exact False.elim ((not_lt_of_ge hbc) (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)))
    exact Fin.ext (by simp [← hb,← hc,eq])
  · intro x hx
    obtain ⟨b,hb,_,hbx⟩ := (hM i).2.2 x hx
    exact ⟨b,hb,hbx⟩

end A379399Bits


namespace A379399CubeShift

/-- Overlap of the consecutive translates by cube powers, preserving distinct
representations by adding the same cube to every representation in one fibre. -/
theorem extend {P : ℕ → ℕ → Prop} (shift : ∀ j n a, P j n → P (j+1) (n+a^3))
    {j L K : ℕ} (hLK : L ≤ K) (base : ∀ n, L ≤ n → n ≤ K → P j n)
    (A : ℕ) (gap : L + 3*A^2 + 3*A ≤ K) :
    ∀ n, L ≤ n → n ≤ K + A^3 → P (j+1) n := by
  induction A with
  | zero =>
    intro n hn hn'
    simpa using shift j n 0 (base n hn (by simpa using hn'))
  | succ a ih =>
    intro n hn hn'
    have ga : L + 3*a^2 + 3*a ≤ K := by nlinarith [gap]
    by_cases h : n ≤ K + a^3
    · exact ih ga n hn h
    · have overlap : L + (a+1)^3 ≤ K + a^3 + 1 := by nlinarith [ga]
      have hstart : L + (a+1)^3 ≤ n := by omega
      have hlo : L ≤ n - (a+1)^3 := by omega
      have hhi : n - (a+1)^3 ≤ K := by omega
      have hadd : n - (a+1)^3 + (a+1)^3 = n := by omega
      rw [← hadd]
      exact shift j _ _ (base _ hlo hhi)

end A379399CubeShift


namespace A379399Bits

set_option maxRecDepth 10000 in
private theorem finite6 : ∀ i : Fin 5, interval (readLast i 5 77) 180518 440000 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem finite9 : ∀ i : Fin 5, interval (readLast i 8 56) 1709 180518 = true := by
  decide +kernel

theorem medium_range {n : ℕ} (hl : 1709 ≤ n) (hk : n ≤ 180518) : Five 9 n :=
  certificate fun i => interval_sound (finite9 i) hl hk

theorem six_range {n : ℕ} (hl : 180518 ≤ n) (hk : n ≤ 440000) : Five 6 n :=
  certificate fun i => interval_sound (finite6 i) hl hk

theorem cube_bridge (shift : ∀ j n a, Five j n → Five (j+1) (n+a^3))
    {n : ℕ} (hl : 1709 ≤ n) (hk : n ≤ 2^49) : Five 9 n := by
  by_cases hsmall : n ≤ 180518
  · exact medium_range hl hsmall
  · have h7 := A379399CubeShift.extend shift (by decide : 180518 ≤ 440000)
          (fun _ => six_range) 293 (by decide)
    have h8 := A379399CubeShift.extend shift (by decide : 180518 ≤ 440000 + 293^3)
          h7 2910 (by decide)
    have h9 := A379399CubeShift.extend shift (by decide : 180518 ≤ 440000 + 293^3 + 2910^3)
          h8 90677 (by decide)
    exact h9 n (by omega) (hk.trans (by decide))

end A379399Bits

namespace A379399Bits
theorem five_shift (j n a : ℕ) (h : Five j n) : Five (j+1) (n+a^3) := by
  obtain ⟨f,hf,hs⟩ := h
  by_cases ha : a=0
  · subst a
    exact ⟨f,hf,fun i => ⟨(hs i).1, by have := (hs i).2.1; omega, (hs i).2.2⟩⟩
  · refine ⟨fun i => a^3 ::ₘ f i,fun i k he => hf (by simpa using he),?_⟩
    intro i
    refine ⟨by simp [(hs i).1,add_comm],by simpa using (hs i).2.1,?_⟩
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ⟨a,by omega,rfl⟩
    · exact (hs i).2.2 _ hx

end A379399Bits


namespace A379399Bits

abbrev Triple := ℕ × ℕ × ℕ

def sevenBits (a : ℕ) : ℕ := ((table 0 6 a)[5]?.getD (0,0)).1

private theorem sevenBits_sound {a m : ℕ} (h : (sevenBits a).testBit m) :
    ∃ M, Bounded a 6 m M := by
  have aux {j i : ℕ} {s : List Word} (hs : rowOK a 0 j s) :
      ((s[i]?.getD (0,0)).1).testBit m → ∃ M, Bounded a (j+i) m M := by
    induction s generalizing j i with
    | nil => simp
    | cons z rest ih =>
      cases i with
      | zero => simpa using hs.1.1 m
      | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (ih (i:=i) (j:=j+1) hs.2)
  exact aux (i:=5) (table_sound 0 6 a) h

def tagColor (u : ℕ) (t : Triple) : ℕ :=
  (u >>> (3*(t.1+12*t.2.1+144*t.2.2))) % 8

def topThree (M : Multiset ℕ) : List ℕ := (M.sort (· ≥ ·)).take 3

def tripleList (t : Triple) : List ℕ := [t.2.2^3,t.2.1^3,t.1^3]

private theorem tripleList_inj : Function.Injective tripleList := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ he
  simp only [tripleList, List.cons.injEq, and_true] at he
  obtain ⟨h1,h2,h3⟩ := he
  have h4 := Nat.pow_left_injective (by decide : 3 ≠ 0)
  exact Prod.ext (h4 h3) (Prod.ext (h4 h2) (h4 h1))

private theorem topAdd {a b c m : ℕ} (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    {M : Multiset ℕ} (h : Bounded a 6 m M) :
    let N := c^3 ::ₘ b^3 ::ₘ a^3 ::ₘ M
    Bounded c 9 (m+(a^3+b^3+c^3)) N ∧ topThree N = tripleList (a,b,c) := by
  let L := a^3 ::ₘ M
  let K := b^3 ::ₘ L
  have hm : ∀ x∈M, x≤a^3 := by
    intro x hx
    obtain ⟨q,_,hq,rfl⟩ := h.2.2 x hx
    exact Nat.pow_le_pow_left hq _
  have hl : ∀ x∈L, x≤b^3 := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact Nat.pow_le_pow_left hab _
    · exact (hm x hx).trans (Nat.pow_le_pow_left hab _)
  have hk : ∀ x∈K, x≤c^3 := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact Nat.pow_le_pow_left hbc _
    · exact (hl x hx).trans (Nat.pow_le_pow_left hbc _)
  constructor
  · refine ⟨by simp [h.1]; omega,by simp only [Multiset.card_cons]; have := h.2.1; omega,?_⟩
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact ⟨c,by omega,le_rfl,rfl⟩
    · exact ⟨b,by omega,hbc,rfl⟩
    · exact ⟨a,ha,hab.trans hbc,rfl⟩
    · obtain ⟨q,hq,hqa,rfl⟩ := h.2.2 x hx
      exact ⟨q,hq,hqa.trans (hab.trans hbc),rfl⟩
  · unfold topThree tripleList
    rw [Multiset.sort_cons (r:=(· ≥ ·)) (c^3) K hk,
      Multiset.sort_cons (r:=(· ≥ ·)) (b^3) L hl,
      Multiset.sort_cons (r:=(· ≥ ·)) (a^3) M hm]
    rfl

def weightWord (t : Triple) : ℕ := sevenBits t.1 <<< (t.1^3+t.2.1^3+t.2.2^3)

def okTriple (t : Triple) : Bool := 0<t.1 && t.1≤t.2.1 && t.2.1≤t.2.2

def masks (u r : ℕ) : List Triple → ℕ
  | [] => 0
  | t::ts => (if okTriple t && tagColor u t == r then weightWord t else 0) ||| masks u r ts

private theorem masks_sound {u r n : ℕ} (ts : List Triple) (h : (masks u r ts).testBit n) :
    ∃ t M, Bounded t.2.2 9 n M ∧ topThree M = tripleList t ∧ tagColor u t = r := by
  induction ts with
  | nil => simp [masks] at h
  | cons t ts ih =>
    rw [masks,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      next hh =>
        rcases t with ⟨a,b,c⟩
        simp only [okTriple,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
        simp only [weightWord,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨M,hM⟩ := sevenBits_sound h.2
        have htop := topAdd hh.1.1.1 hh.1.1.2 hh.1.2 hM
        rw [Nat.sub_add_cancel h.1] at htop
        exact ⟨_,_,htop.1,htop.2,hh.2⟩
      next => simp at h
    · exact ih h

def setMask (ts : List Triple) (u : ℕ) : ℕ :=
  masks u 0 ts &&& masks u 1 ts &&& masks u 2 ts &&& masks u 3 ts &&& masks u 4 ts

private theorem setMask_sound {ts : List Triple} {u n : ℕ} (h : (setMask ts u).testBit n) :
    Five 9 n := by
  simp only [setMask,Nat.testBit_and,Bool.and_eq_true] at h
  have exist (i : Fin 5) := @masks_sound u i.val n ts
  have hh (i : Fin 5) : (masks u i ts).testBit n := by
    fin_cases i
    · exact h.1.1.1.1
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  choose t M hb ht hc using fun i => exist i (hh i)
  refine ⟨M,?_,fun i => ⟨(hb i).1,(hb i).2.1,?_⟩⟩
  · intro i j e
    have he := tripleList_inj ((ht i).symm.trans ((congrArg topThree e).trans (ht j)))
    exact Fin.ext ((hc i).symm.trans ((congrArg (tagColor u) he).trans (hc j)))
  · intro x hx
    obtain ⟨q,hq,_,rfl⟩ := (hb i).2.2 x hx
    exact ⟨q,hq,rfl⟩

def unionMasks (ts : List Triple) : List ℕ → ℕ
  | [] => 0
  | u::us => setMask ts u ||| unionMasks ts us

theorem unionMasks_sound {ts : List Triple} {us : List ℕ} {n : ℕ}
    (h : (unionMasks ts us).testBit n) : Five 9 n := by
  induction us with
  | nil => simp [unionMasks] at h
  | cons u us ih =>
    rw [unionMasks,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim setMask_sound ih

end A379399Bits


namespace A379399Bits

private def triples : List Triple := [
  (1,1,8),
  (1,1,9),
  (1,1,10),
  (1,1,11),
  (1,2,8),
  (1,2,9),
  (1,2,10),
  (1,2,11),
  (1,3,8),
  (1,3,9),
  (1,3,10),
  (1,3,11),
  (1,4,8),
  (1,4,9),
  (1,4,10),
  (1,4,11),
  (1,5,7),
  (1,5,8),
  (1,5,9),
  (1,5,10),
  (1,5,11),
  (1,6,7),
  (1,6,8),
  (1,6,9),
  (1,6,10),
  (1,6,11),
  (1,7,7),
  (1,7,8),
  (1,7,9),
  (1,7,10),
  (1,7,11),
  (1,8,8),
  (1,8,9),
  (1,8,10),
  (1,9,9),
  (2,2,8),
  (2,2,9),
  (2,2,10),
  (2,2,11),
  (2,3,8),
  (2,3,9),
  (2,3,10),
  (2,3,11),
  (2,4,7),
  (2,4,8),
  (2,4,9),
  (2,4,10),
  (2,4,11),
  (2,5,7),
  (2,5,8),
  (2,5,9),
  (2,5,10),
  (2,5,11),
  (2,6,6),
  (2,6,7),
  (2,6,8),
  (2,6,9),
  (2,6,10),
  (2,6,11),
  (2,7,7),
  (2,7,8),
  (2,7,9),
  (2,7,10),
  (2,7,11),
  (2,8,8),
  (2,8,9),
  (2,8,10),
  (2,9,9),
  (3,3,7),
  (3,3,8),
  (3,3,9),
  (3,3,10),
  (3,3,11),
  (3,4,6),
  (3,4,7),
  (3,4,8),
  (3,4,9),
  (3,4,10),
  (3,4,11),
  (3,5,6),
  (3,5,7),
  (3,5,8),
  (3,5,9),
  (3,5,10),
  (3,5,11),
  (3,6,6),
  (3,6,7),
  (3,6,8),
  (3,6,9),
  (3,6,10),
  (3,6,11),
  (3,7,7),
  (3,7,8),
  (3,7,9),
  (3,7,10),
  (3,7,11),
  (3,8,8),
  (3,8,9),
  (3,8,10),
  (3,9,9),
  (4,4,4),
  (4,4,5),
  (4,4,6),
  (4,4,7),
  (4,4,8),
  (4,4,9),
  (4,4,10),
  (4,4,11),
  (4,5,5),
  (4,5,6),
  (4,5,7),
  (4,5,8),
  (4,5,9),
  (4,5,10),
  (4,5,11),
  (4,6,6),
  (4,6,7),
  (4,6,8),
  (4,6,9),
  (4,6,10),
  (4,6,11),
  (4,7,7),
  (4,7,8),
  (4,7,9),
  (4,7,10),
  (4,8,8),
  (4,8,9),
  (4,8,10),
  (4,9,9),
  (5,5,5),
  (5,5,6),
  (5,5,7),
  (5,5,8),
  (5,5,9),
  (5,5,10),
  (5,5,11),
  (5,6,6),
  (5,6,7),
  (5,6,8),
  (5,6,9),
  (5,6,10),
  (5,6,11),
  (5,7,7),
  (5,7,8),
  (5,7,9),
  (5,7,10),
  (5,8,8),
  (5,8,9),
  (5,8,10),
  (5,9,9),
  (6,6,6),
  (6,6,7),
  (6,6,8),
  (6,6,9),
  (6,6,10),
  (6,7,7),
  (6,7,8),
  (6,7,9),
  (6,7,10),
  (6,8,8),
  (6,8,9),
  (6,9,9),
  (7,7,7),
  (7,7,8),
  (7,7,9),
  (7,7,10),
  (7,8,8),
  (7,8,9),
  (8,8,8)
]

private def palettes : List ℕ := [
  0x1200000084e00000101180000044c00000000180000000480000000100000000000000000000000000000000000000000225200003139200001124c00000101000000034000000008d80000000180000000180000000000000000000000000000001008080002d41100006898000000618200000224900000031100000006a000000010800000000800000000000000000000000000000000000000249c2880004cb4600000094400000224000000008600000007080000001200000000200000000000000000000000000000000000000000000000001102600001126180000232600000044000000008000000000000000000000000000000000000000000000000000000000000000000000000000000cc0c0000011800000003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x49800000a6980000204980000012d00000007100000000100000000000000000000000000000000000000000000000000006500008d16180000529180000012100000032800000008c00000000e00000000100000000000000000000000000000001242d00006986980002c866000000389000001b0980000012500000009000000000d000000000000000000000000000000000000000000000000125c8500006924e00000992180000008a000000266000000091000000009000000000000000000000000000000000000000000000000000000000085b6400000822c00000204180000038000000002000000000000000000000000000000000000000000000000000000000000000000000000000000904c000001c800000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0xa000000a8e00000186480000024980000000500000000c800000001800000000000000000000000000000000000000000b2500002008100000d23180000090d80000030580000007100000000d80000000080000000000000000000000000000000016d00005032a00005188900000924180000029180000034580000001080000000600000000000000000000000000000000000000000000000015038600000146600000948100000044100000014a000000008000000004000000000800000000000000000000000000000000000000000000000086029000004a6800000088c00000048400000006000000000000000000000000000000000000000000000000000000000000000000000000000000c048000001c600000003800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x44800000851800000c4980000040480000006c000000005800000001000000000000000000000000000000000000000000904800092381000011a50800000c6000000024900000004400000001200000000080000000000000000000000000000001234c80008da84800065b3100000442200000032a00000004800000000c80000000900000000080000000000000000000000000000000000000034c20180000c048000009a4080000180200000001080000004580000000000000000080000000000000000000000000000000000000000000000000cb2880000e46c000002490000000188000000040000000000000000000000000000000000000000000000000000000000000000000000000000001a400000004200000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x8c00000008a00000040c80000034500000002580000000900000000000000000000000000000000000000000000000000114d00004c104800005c4500000100580000032100000008180000001200000000000000000000000000000000000000000586500006c30600007146200000942180000018400000026400000005080000000e000000001000000000000000000000000000000000000000349411800030301000004071000000b9180000016d000000009000000009000000000800000000000000000000000000000000000000000000000044b89800004030800000b45800000360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b60000000c400000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]

set_option maxRecDepth 3000 in
private theorem palettes_valid : interval (unionMasks triples palettes) 456 1708 = true := by
  decide +kernel

theorem small_range {n : ℕ} (hl : 456 ≤ n) (hk : n ≤ 1708) : Five 9 n :=
  unionMasks_sound (interval_sound palettes_valid hl hk)

end A379399Bits


namespace CubeTail379399

theorem scale {n : ℕ} (hn : 2^49 ≤ n) :
    ∃ d i j : ℕ, d = 2^i * 5^j ∧ 32 ≤ d ∧ 16*d^9 ≤ n ∧ n < 160*d^9 := by
  let P := fun k : ℕ => 16*(32*2^k)^9 ≤ n
  let k := Nat.findGreatest P n
  have h0 : P 0 := by dsimp [P]; norm_num at hn ⊢; omega
  have hk : P k := Nat.findGreatest_spec (P := P) (Nat.zero_le n) h0
  have hpow : k < 2^k := Nat.lt_two_pow_self
  have hkN : k < n := by
    have h := Nat.le_self_pow (by decide : (9:ℕ) ≠ 0) (32*2^k)
    dsimp [P] at hk
    omega
  have hnext : ¬ P (k+1) := by
    intro h
    have := Nat.le_findGreatest (show k+1 ≤ n by omega) h
    change k+1 ≤ k at this
    omega
  dsimp [P] at hk hnext
  rw [pow_succ] at hnext
  let b := 2^k
  have hb : 1 ≤ b := by exact Nat.one_le_pow _ _ (by decide)
  change 16*(32*b)^9 ≤ n at hk
  change ¬ 16*(32*(b*2))^9 ≤ n at hnext
  by_cases h50 : 16*(50*b)^9 ≤ n
  · refine ⟨50*b, k+1, 2, ?_, by omega, h50, ?_⟩
    · dsimp [b]; rw [pow_succ]; ring
    · ring_nf at hnext ⊢; omega
  by_cases h40 : 16*(40*b)^9 ≤ n
  · refine ⟨40*b, k+3, 1, ?_, by omega, h40, ?_⟩
    · dsimp [b]; rw [pow_add]; ring
    · ring_nf at h50 ⊢; omega
  · refine ⟨32*b, k+5, 0, ?_, by omega, hk, ?_⟩
    · dsimp [b]; rw [pow_add]; ring
    · ring_nf at h40 ⊢; omega

theorem cubeGap {u w d : ℕ} (hd : 32 ≤ d) (huw : u ≤ w)
    (hdelta : w ≤ u+24) (hw : w ≤ 6*d^2) : w^3 ≤ u^3 + 6*d^6 := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le huw
  have e24 : e ≤ 24 := by omega
  have hident : w^3 = u^3 + e*(w^2+w*u+u^2) := by rw [he]; ring
  have h1 : u^2 ≤ (6*d^2)^2 := by gcongr; omega
  have h2 : w*u ≤ (6*d^2)^2 := by rw [pow_two]; gcongr <;> omega
  have h3 : w^2 ≤ (6*d^2)^2 := by gcongr
  have hh : w^2+w*u+u^2 ≤ 3*(6*d^2)^2 := by omega
  have bound : 432 ≤ d^2 := calc
    432 ≤ 32^2 := by decide
    _ ≤ d^2 := by gcongr
  calc
    w^3 = u^3 + e*(w^2+w*u+u^2) := hident
    _ ≤ u^3 + 24*(3*(6*d^2)^2) := by gcongr
    _ = u^3 + 6*432*d^4 := by ring
    _ ≤ u^3 + 6*d^2*d^4 := by gcongr
    _ = u^3 + 6*d^6 := by ring

theorem window {d T : ℕ} (hd : 32 ≤ d) (hlo : 7*d^6 ≤ T)
    (hhi : T < 160*d^6) (hodd : T % 2 = 1) :
    ∃ U Q : ℕ, T = 6*d^6 + U^3 + 6*Q ∧ Q ≤ d^6 ∧ Q % 4 = 1 := by
  let S := T-6*d^6
  let V := Nat.findGreatest (fun v => v^3 ≤ S) S
  have hD : 32^6 ≤ d^6 := by gcongr
  have hS : d^6 ≤ S := by dsimp [S]; omega
  have hV24 : 24 ≤ V := Nat.le_findGreatest (show 24 ≤ S by omega) (show 24^3 ≤ S by omega)
  have hV : V^3 ≤ S := Nat.findGreatest_spec (P := fun v => v^3 ≤ S) (Nat.zero_le S) (by simp)
  have hVS : V < S := by
    have hl : 2 ≤ V := by omega
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hl
    rw [hi] at hV ⊢
    ring_nf at hV
    omega
  have hVnext : S < (V+1)^3 := by
    by_contra! hc
    have := Nat.le_findGreatest (P := fun v => v^3 ≤ S) (show V+1 ≤ S by omega) hc
    change V+1 ≤ V at this
    omega
  have hVlim : V+1 ≤ 6*d^2 := by
    by_contra! hc
    have hbad : (6*d^2)^3 ≤ V^3 := by gcongr; omega
    have heq : (6*d^2)^3 = 216*d^6 := by ring
    dsimp [S] at hV
    omega
  let r := (S-6)%24
  have hr : r < 24 := Nat.mod_lt _ (by decide)
  let U := 24*((V-r)/24)+r
  have hu : U ≤ V := by dsimp [U]; omega
  have hg : V+1 ≤ U+24 := by dsimp [U]; omega
  have hgap := cubeGap hd (u := U) (w := V+1) (by omega) hg hVlim
  have hucube : U^3 ≤ S := (Nat.pow_le_pow_left hu 3).trans hV
  have hUodd : U % 2 = 1 := by dsimp [U,r,S]; omega
  have hUmod : U^3 % 24 = U % 24 := by
    rw [Nat.pow_mod]
    have hm : U%24<24 := Nat.mod_lt _ (by decide)
    have ho : U%24%2=1 := by omega
    generalize U%24 = c at *
    revert ho
    interval_cases c <;> decide
  have hur : U %24 = (S-6)%24 := by dsimp [U,r]; omega
  let Q := (S-U^3)/6
  refine ⟨U, Q, ?_, ?_, ?_⟩ <;> dsimp [Q] <;> dsimp [S] at * <;> omega

end CubeTail379399


namespace CubeMod379399

theorem cubeRoot_mod {M b : ℕ} (hM : 0 < M) (hu : b.Coprime M)
    (hc : M.totient.Coprime 3) : ∃ x : ℕ, x < M ∧ x ^ 3 ≡ b [MOD M] := by
  have : NeZero M := ⟨hM.ne'⟩
  have hgrp : (Nat.card (ZMod M)ˣ).Coprime 3 := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using hc
  obtain ⟨v, hv⟩ := hgrp.pow_left_bijective.surjective (ZMod.unitOfCoprime b hu)
  refine ⟨(v : ZMod M).val, ZMod.val_lt _, (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_pow, ZMod.natCast_zmod_val]
  simpa using congrArg Units.val hv

private theorem totient_pow_coprime_three {p : ℕ} (hp : Nat.Prime p)
    (hc : p.Coprime 3) (hs : (p - 1).Coprime 3) (e : ℕ) : (p ^ e).totient.Coprime 3 := by
  cases e with
  | zero => simp
  | succ e =>
    rw [Nat.totient_prime_pow_succ hp e, Nat.coprime_mul_iff_left]
    exact ⟨hc.pow_left _, hs⟩

theorem cubeRoot_two_five (e f b : ℕ) (hu : b.Coprime 10) :
    ∃ x : ℕ, x < 2 ^ e * 5 ^ f ∧ x ^ 3 ≡ b [MOD 2 ^ e * 5 ^ f] := by
  have h : b.Coprime 2 ∧ b.Coprime 5 := Nat.coprime_mul_iff_right.mp hu
  apply cubeRoot_mod (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨h.1.pow_right _, h.2.pow_right _⟩)
  have hc : Nat.Coprime (2 ^ e) (5 ^ f) := ((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _
  rw [Nat.totient_mul hc, Nat.coprime_mul_iff_left]
  exact ⟨totient_pow_coprime_three Nat.prime_two (by decide) (by decide) _,
    totient_pow_coprime_three (show Nat.Prime 5 by decide) (by decide) (by decide) _⟩

theorem odd_quotient {a x C : ℕ} (hx : x ^ 3 + a ≤ C) (hc : x ^ 3 ≡ C - a [MOD 2 * a]) :
    ∃ t : ℕ, Odd t ∧ C = x ^ 3 + a * t := by
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hc
  refine ⟨2 * j + 1, ⟨j, rfl⟩, ?_⟩
  have h : C - a - x ^ 3 + x ^ 3 + a = C := by omega
  rw [hj] at h
  nlinarith

theorem odd_cube_mod24 {u : ℕ} (hu : Odd u) : u ^ 3 ≡ u [MOD 24] := by
  have h : ∀ i : Fin 24, Odd i.val → i.val ^ 3 % 24 = i.val := by decide +kernel
  obtain ⟨j, hj⟩ := hu
  have ho : Odd (u % 24) := Nat.odd_iff.mpr (by omega)
  exact (Nat.pow_mod ..).trans (h ⟨u % 24, Nat.mod_lt _ (by decide)⟩ ho)

theorem cubeRoot_scale {d i j b : ℕ} (hd : d = 2 ^ i * 5 ^ j) (hb : b.Coprime 10) :
    ∃ x : ℕ, x < 2 * d ^ 3 ∧ x ^ 3 ≡ b [MOD 2 * d ^ 3] := by
  have h : 2 * d ^ 3 = 2 ^ (i * 3 + 1) * 5 ^ (j * 3) := by
    rw [hd, mul_pow, pow_succ (2 : ℕ) (i * 3), pow_mul, pow_mul]
    ring
  rw [h]
  exact cubeRoot_two_five _ _ _ hb

theorem filler_residue (C : ℕ) : ∃ r : ℕ, 0 < r ∧ r ≤ 4 ∧
    ∀ j : ℕ, (10 * j + r) ^ 3 ≤ C → (C - (10 * j + r) ^ 3).Coprime 10 := by
  have ht : ∀ c : Fin 10, ∃ r : Fin 5, ∃ z : Fin 10, 0 < r.val ∧ z.val.Coprime 10 ∧
      (z.val + r.val ^ 3) % 10 = c.val := by decide +kernel
  obtain ⟨r, z, hr, hz, hval⟩ := ht ⟨C % 10, Nat.mod_lt _ (by decide)⟩
  refine ⟨r.val, hr, by have := r.isLt; omega, ?_⟩
  intro j hle
  have hw : (10 * j + r.val) ^ 3 ≡ r.val ^ 3 [MOD 10] := by
    apply Nat.ModEq.pow
    change (10 * j + r.val) % 10 = r.val % 10
    omega
  have hz' : C - (10 * j + r.val) ^ 3 ≡ z.val [MOD 10] := by
    have hv : (z.val + r.val ^ 3) % 10 = C % 10 := hval
    change (10 * j + r.val) ^ 3 % 10 = r.val ^ 3 % 10 at hw
    change (C - (10 * j + r.val) ^ 3) % 10 = z.val % 10
    omega
  exact hz'.gcd_eq.trans hz

theorem seed_rows {n d i k : ℕ} (hd : d = 2 ^ i * 5 ^ k) (hsize : 32 ≤ d)
    (hlo : 16 * d ^ 9 ≤ n) (hhi : n < 160 * d ^ 9) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 4 ∧ ∀ j : ℕ, j < 37 → ∃ x T : ℕ,
      n = (10 * j + r) ^ 3 + x ^ 3 + d ^ 3 * T ∧ 7 * d ^ 6 ≤ T ∧
      T < 160 * d ^ 6 ∧ Odd T := by
  obtain ⟨r, hr0, hr4, hr⟩ := filler_residue (n - d ^ 3)
  refine ⟨r, hr0, hr4, ?_⟩
  intro j hj
  let w := 10 * j + r
  have hdpos : 0 < d ^ 3 := by positivity
  have h32768 : 32 ^ 3 ≤ d ^ 3 := by gcongr
  have hw : w ≤ d ^ 3 := by dsimp [w]; omega
  have hw3 : w ^ 3 ≤ d ^ 9 := calc
    w ^ 3 ≤ (d ^ 3) ^ 3 := Nat.pow_le_pow_left hw 3
    _ = d ^ 9 := by ring
  have hD : d ^ 3 ≤ d ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
  have hunit : (n - w ^ 3 - d ^ 3).Coprime 10 := by
    rw [Nat.sub_sub, Nat.add_comm, ← Nat.sub_sub]
    exact hr j (by change w ^ 3 ≤ n - d ^ 3; omega)
  obtain ⟨x, hx, hroot⟩ := cubeRoot_scale hd hunit
  have hx3 : x ^ 3 ≤ 8 * d ^ 9 := calc
    x ^ 3 ≤ (2 * d ^ 3) ^ 3 := Nat.pow_le_pow_left hx.le 3
    _ = 8 * d ^ 9 := by ring
  obtain ⟨T, hodd, heq⟩ := odd_quotient (by omega) hroot
  have hn : n = w ^ 3 + x ^ 3 + d ^ 3 * T := by omega
  refine ⟨x, T, hn, ?_, ?_, hodd⟩
  · apply Nat.le_of_mul_le_mul_left _ hdpos
    have he : d ^ 3 * (7 * d ^ 6) = 7 * d ^ 9 := by ring
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := d ^ 3)
    have he : d ^ 3 * (160 * d ^ 6) = 160 * d ^ 9 := by ring
    omega

end CubeMod379399


namespace CubeParts379399

def admissible {n : ℕ} (p : n.Partition) :=
  p.parts.card ≤ 9 ∧ ∀ y ∈ p.parts, ∃ k : ℕ, y = k^3

theorem marker_bound {n : ℕ} (mark : Fin 37 → ℕ) (inj : Function.Injective mark)
    (H : ∀ i, ∃ p : n.Partition, admissible p ∧ mark i ∈ p.parts) :
    5 ≤ {p : n.Partition | admissible p}.ncard := by
  classical
  let C := (Set.toFinite {p : n.Partition | admissible p}).toFinset
  let B := C.biUnion (fun p => p.parts.toFinset)
  have hb : B.card ≤ 9*C.card := calc
    B.card ≤ ∑ p ∈ C, p.parts.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ C, 9 := Finset.sum_le_sum fun p hp =>
      (Multiset.toFinset_card_le _).trans (((Set.toFinite {p : n.Partition | admissible p}).mem_toFinset.mp hp).1)
    _ = 9*C.card := by simp [Nat.mul_comm]
  let marks := Finset.univ.image mark
  have hmb : marks ⊆ B := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, hp, hi⟩ := H i
    exact Finset.mem_biUnion.mpr ⟨p, (Set.toFinite {p : n.Partition | admissible p}).mem_toFinset.mpr hp, Multiset.mem_toFinset.mpr hi⟩
  have h37 : marks.card = 37 := by
    rw [Finset.card_image_of_injective _ inj]
    simp
  have him := Finset.card_le_card hmb
  have hc : C.card = {p : n.Partition | admissible p}.ncard :=
    (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  omega

theorem pairedSum (a b : ℕ) (h : b ≤ a) :
    (a-b)^3+(a+b)^3 = 2*a^3+6*a*b^2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

theorem makeParts {n d w x U Q y z t : ℕ}
    (hw : 0 < w) (hy : y^2+z^2+t^2=Q) (hQ : Q≤d^6)
    (hn : n=w^3+x^3+d^3*(6*d^6+U^3+6*Q)) :
    ∃ p : n.Partition, admissible p ∧ w^3∈p.parts := by
  let a := d^3
  have hb : ∀ b : ℕ, b^2 ≤ Q → b ≤ a := by
    intro b h
    have ha : a^2 = d^6 := by dsimp [a]; ring
    by_contra! hn
    have h' : a^2 < b^2 := Nat.pow_lt_pow_left hn (by decide)
    omega
  have h1 := pairedSum a y (hb y (by omega))
  have h2 := pairedSum a z (hb z (by omega))
  have h3 := pairedSum a t (hb t (by omega))
  let roots := [w,x,d*U,a-y,a+y,a-z,a+z,a-t,a+t]
  let cubes : Multiset ℕ := (roots.map (·^3) : List ℕ)
  have hs : cubes.sum = n := by
    dsimp [cubes,roots]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [hn,←hy]
    dsimp [a] at *
    linarith only [h1,h2,h3]
  let p := Nat.Partition.ofSums n cubes hs
  refine ⟨p, ⟨?_,?_⟩,?_⟩
  · change (cubes.filter (· ≠ 0)).card ≤ 9
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [cubes,roots])
  · intro v hv
    change v ∈ cubes.filter (· ≠ 0) at hv
    have hv' : v ∈ cubes := (Multiset.mem_filter.mp hv).1
    change v ∈ (roots.map (·^3) : List ℕ) at hv'
    obtain ⟨k,_,hk⟩ := List.mem_map.mp hv'
    exact ⟨k,hk.symm⟩
  · change w^3 ∈ cubes.filter (· ≠ 0)
    exact Multiset.mem_filter.mpr ⟨by simp [cubes,roots], by positivity⟩

theorem fiveParts {n : ℕ} (f : Fin 5 → Multiset ℕ) (inj : Function.Injective f)
    (h : ∀ i, (f i).sum = n ∧ (f i).card ≤ 9 ∧ ∀ x ∈ f i, ∃ b : ℕ, 0 < b ∧ x=b^3) :
    5 ≤ {p : n.Partition | admissible p}.ncard := by
  let P (i : Fin 5) : n.Partition := {
    parts := f i
    parts_pos := by
      intro t ht
      obtain ⟨b,hb,rfl⟩ := (h i).2.2 t ht
      positivity
    parts_sum := (h i).1 }
  have hi : Function.Injective P := fun _ _ eq => inj (congrArg Nat.Partition.parts eq)
  have ha : Set.range P ⊆ {p : n.Partition | admissible p} := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(h i).2.1, fun x hx => by
      obtain ⟨b,_,eq⟩ := (h i).2.2 x hx
      exact ⟨b,eq⟩⟩
  have := Set.ncard_le_ncard ha
  simpa [Set.ncard_range_of_injective hi] using this

end CubeParts379399


namespace CubeJoin379399

theorem all_large (three : ∀ Q : ℕ, (∀ a b : ℕ, Q ≠ 4^a*(8*b+7)) →
    ∃ y z t : ℕ, y^2+z^2+t^2=Q) {n : ℕ} (hn : 2^49 ≤ n) :
    5 ≤ {p : n.Partition | CubeParts379399.admissible p}.ncard := by
  obtain ⟨d,i,k,hd,hsize,hlo,hhi⟩ := CubeTail379399.scale hn
  obtain ⟨r,hr,_,hrows⟩ := CubeMod379399.seed_rows hd hsize hlo hhi
  apply CubeParts379399.marker_bound (mark := fun j => (10*j.val+r)^3)
  · intro j k h
    have he := Nat.pow_left_injective (by decide : 3 ≠ 0) h
    apply Fin.ext
    omega
  · intro j
    obtain ⟨x,T,he,hT,hT',hodd⟩ := hrows j.val j.isLt
    obtain ⟨U,Q,hU,hQ,hres⟩ := CubeTail379399.window hsize hT hT' (Nat.odd_iff.mp hodd)
    obtain ⟨y,z,t,hs⟩ := three Q (by
      intro a b eq
      cases a with
      | zero => simp at eq; omega
      | succ a =>
        rw [pow_succ] at eq
        have hd : 4 ∣ Q := ⟨4^a*(8*b+7),by rw [eq]; ring⟩
        omega)
    rw [hU] at he
    exact CubeParts379399.makeParts (by omega) hs hQ he

end CubeJoin379399

private theorem upperBound : ∀ n ∈ {n : ℕ | OMA.S_oeis_a379399.ways n = 4}, n ≤ 455 := by
  intro n he
  change OMA.S_oeis_a379399.ways n = 4 at he
  by_contra! big
  have larger : 5 ≤ {p : n.Partition | CubeParts379399.admissible p}.ncard := by
    by_cases h : 2^49 ≤ n
    · exact CubeJoin379399.all_large OMAmo302465R1H1Legendre.legendre_three_squares h
    · have small : A379399Bits.Five 9 n := by
        by_cases hm : 1709 ≤ n
        · exact A379399Bits.cube_bridge A379399Bits.five_shift hm (by omega)
        · exact A379399Bits.small_range (by omega) (by omega)
      obtain ⟨f,hi,hf⟩ := small
      exact CubeParts379399.fiveParts f hi hf
  change 5 ≤ OMA.S_oeis_a379399.ways n at larger
  omega

namespace FourCubePartitions

open OMA.S_oeis_a379399

private def cubes : Finset ℕ := {1, 8, 27, 64, 125, 216, 343}

private theorem allowed {p : Nat.Partition 455} (hp : ∀ x ∈ p.parts, ∃ k : ℕ, x = k ^ 3)
    {x : ℕ} (hx : x ∈ p.parts) : x ∈ cubes := by
  obtain ⟨k,rfl⟩ := hp x hx
  have hb := p.le_of_mem_parts hx
  have hp' := p.parts_pos hx
  have h : k < 8 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    norm_num at this
    omega
  interval_cases k <;> first | decide | simp_all

private def pack (a b c d e f g : ℕ) : Multiset ℕ :=
  Multiset.replicate a 1 + Multiset.replicate b 8 + Multiset.replicate c 27 +
  Multiset.replicate d 64 + Multiset.replicate e 125 + Multiset.replicate f 216 +
  Multiset.replicate g 343

private def four : Finset (Multiset ℕ) :=
  {pack 0 2 0 1 3 0 0, pack 0 6 0 1 0 0 1, pack 4 0 4 0 0 0 1, pack 2 1 0 5 1 0 0}

private theorem decompose (s : Multiset ℕ) (hs : ∀ x ∈ s, x ∈ cubes) :
    s = pack (s.count 1) (s.count 8) (s.count 27) (s.count 64) (s.count 125)
      (s.count 216) (s.count 343) := by
  apply Multiset.ext.2
  intro x
  by_cases hx : x ∈ cubes
  · simp [cubes] at hx
    rcases hx with h|h|h|h|h|h|h <;> subst x <;> simp [pack, Multiset.count_replicate]
  · have hz := Multiset.count_eq_zero_of_notMem (fun h => hx (hs x h))
    simp [cubes] at hx
    simp_all [pack, Multiset.count_replicate, eq_comm]


private theorem counts (a b c d e f g : ℕ)
    (hc : a+b+c+d+e+f+g ≤ 9)
    (hs : a+8*b+27*c+64*d+125*e+216*f+343*g = 455) :
    (a=0 ∧ b=2 ∧ c=0 ∧ d=1 ∧ e=3 ∧ f=0 ∧ g=0) ∨
    (a=0 ∧ b=6 ∧ c=0 ∧ d=1 ∧ e=0 ∧ f=0 ∧ g=1) ∨
    (a=4 ∧ b=0 ∧ c=4 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=1) ∨
    (a=2 ∧ b=1 ∧ c=0 ∧ d=5 ∧ e=1 ∧ f=0 ∧ g=0) := by
  have hg : g ≤ 1 := by omega
  have hf : f ≤ 2 := by omega
  have he : e ≤ 3 := by omega
  have hd : d ≤ 7 := by omega
  interval_cases g <;> interval_cases f <;> interval_cases e <;> try omega
  all_goals interval_cases d <;> try omega
  all_goals have h : c ≤ 9 := by omega
  all_goals interval_cases c <;> omega



private theorem classify (p : Nat.Partition 455) (hcard : p.parts.card ≤ 9)
    (hp : ∀ x ∈ p.parts, ∃ k : ℕ, x = k ^ 3) : p.parts ∈ four := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ : ∃ a b c d e f g : ℕ, p.parts = pack a b c d e f g :=
    ⟨_,_,_,_,_,_,_,decompose p.parts (fun _ hx => allowed hp hx)⟩
  have hsum := p.parts_sum
  rw [h] at hsum hcard ⊢
  simp [pack] at hsum hcard
  rcases counts a b c d e f g (by omega) (by omega) with h|h|h|h <;>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h <;> decide

private theorem of_cube {x : ℕ} (h : x ∈ cubes) : 0 < x ∧ ∃ k : ℕ, x = k ^ 3 := by
  simp [cubes] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;>
    first | decide | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ |
      exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩ | exact ⟨7,rfl⟩

theorem endpoint : ways 455 = 4 := by
  let good : Set (Nat.Partition 455) := {p | p.parts.card ≤ 9 ∧ ∀ x ∈ p.parts, ∃ k : ℕ, x = k ^ 3}
  have image_eq : Nat.Partition.parts '' good = (four : Set (Multiset ℕ)) := by
    ext s
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact classify p hp.1 hp.2
    · intro hs
      have cert : ∀ t ∈ four, t.sum = 455 ∧ t.card ≤ 9 ∧ ∀ x ∈ t, x ∈ cubes := by decide
      obtain ⟨hsum,hcard,hx⟩ := cert s hs
      let p : Nat.Partition 455 := ⟨s, fun h => (of_cube (hx _ h)).1, hsum⟩
      exact ⟨p, ⟨hcard,fun x h => (of_cube (hx x h)).2⟩,rfl⟩
  change good.ncard = 4
  rw [← Set.ncard_image_of_injective good (f := Nat.Partition.parts) (fun _ _ h => Nat.Partition.ext h), image_eq, Set.ncard_coe_finset]
  decide

end FourCubePartitions

theorem OMA.solution : type_of% @OMA.S_oeis_a379399.main := by
  exact ⟨(Set.finite_le_nat 455).subset upperBound, FourCubePartitions.endpoint, upperBound⟩
