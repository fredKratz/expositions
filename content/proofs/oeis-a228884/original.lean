import OMAStatements.S_oeis_a228884
import Mathlib

/-!
# Proof of OEIS A228884

For `n ≥ 1`, the `n × n` matrix `M_{i,j} = gcd(i - j, n)` is circulant and diagonalized over `ℂ`
by the DFT matrix `F_{i,k} = ζ^(i*k)` (`ζ = exp(2πi/n)`). Its `k`-th eigenvalue is
`λ_k = ∑_{r < n} gcd(r, n) ζ^(r*k) = ∑_{e ∣ gcd(k, n)} e * φ(n / e) = Λ n (gcd k n) ∈ ℕ_{>0}`,
so `a n = ∏_{k < n} Λ n (gcd k n)`.

1. Since every `Λ n (gcd k n) ≥ φ(n) ≥ 1`, we have `a n > 0`. For `n ≥ 2`, the `k = 0` factor is
   `Λ n n = ∑_{d ∣ n} φ(d) * (n / d)` and the `φ(n)` factors with `Coprime k n` each equal
   `Λ n 1 = φ(n)`, giving `b n ∣ a n`.
2. `Λ n g` is multiplicative in `(n, g)` with prime-power values
   `Λ (q^a) (q^b) = (b + 1) * q^(a-1) * (q - 1)` for `b < a`, and
   `Λ (q^a) (q^a) = q^(a-1) * ((a + 1) * q - a)`.
   For every composite `n`, every prime divisor of every factor `Λ (q^a) (q^b)` is strictly less
   than `n`.
-/

open OMA.S_oeis_a228884 Finset Matrix

namespace OMA.Proof_oeis_a228884

noncomputable section
open Classical

/-! ### Part 1: Primitive n-th root of unity and DFT diagonalization -/

private def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

private lemma zeta_pow_n {n : ℕ} (hn : 1 ≤ n) : zeta n ^ n = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have heq : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [heq]
  exact Complex.exp_two_pi_mul_I

private lemma zeta_pow_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    zeta n ^ k = 1 ↔ n ∣ k := by
  constructor
  · intro h
    unfold zeta at h
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
    rcases h with ⟨m, hm⟩
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : ((k : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((k : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I)
          = (k : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have h2 : (k : ℂ) / (n : ℂ) = (m : ℂ) := mul_right_cancel₀ h2piI h1
    have h3 : (k : ℂ) = (m : ℂ) * (n : ℂ) := (div_eq_iff hnC).mp h2
    have h4 : (k : ℤ) = m * (n : ℤ) := by exact_mod_cast h3
    have hm_nn : 0 ≤ m := by nlinarith
    refine ⟨m.toNat, ?_⟩
    have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nn
    have h5 : (k : ℤ) = (n : ℤ) * (m.toNat : ℤ) := by rw [hm_eq, mul_comm]; exact h4
    exact_mod_cast h5
  · rintro ⟨t, rfl⟩
    rw [pow_mul, zeta_pow_n hn, one_pow]

private lemma zeta_pow_mod {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    zeta n ^ (a % n) = zeta n ^ a := by
  have hdiv : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, zeta_pow_n hn, one_pow, one_mul]

private lemma zeta_star_eq_inv {n : ℕ} : star (zeta n) = (zeta n)⁻¹ := by
  unfold zeta
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

private lemma geom_sum_root_of_unity {m : ℕ} {w : ℂ} (hw : w ^ m = 1) :
    ∑ t ∈ range m, w ^ t = if w = 1 then (m : ℂ) else 0 := by
  by_cases h1 : w = 1
  · subst h1; simp
  · rw [if_neg h1, geom_sum_eq h1, hw, sub_self, zero_div]

/-- The integer eigenvalue formula `Λ n g = ∑ e ∈ g.divisors, e * φ(n / e)`. -/
private def Λ (n g : ℕ) : ℕ :=
  ∑ e ∈ g.divisors, e * Nat.totient (n / e)

private lemma eigenvalue_eq_Lambda {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ r : Fin n, ((Nat.gcd r.val n : ℕ) : ℂ) * zeta n ^ (r.val * k) =
      ((Λ n (Nat.gcd k n) : ℕ) : ℂ) := by
  have hgcd_sum : ∀ r : Fin n,
      ((Nat.gcd r.val n : ℕ) : ℂ) =
        ∑ d ∈ n.divisors, if d ∣ r.val then (Nat.totient d : ℂ) else 0 := by
    intro r
    have hnat : Nat.gcd r.val n = ∑ d ∈ n.divisors, if d ∣ r.val then Nat.totient d else 0 := by
      rw [← Nat.sum_totient (Nat.gcd r.val n)]
      rw [← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, by omega⟩, h1⟩
      · rintro ⟨⟨h2, _⟩, h1⟩; exact ⟨⟨h1, h2⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_right r.val (by omega))⟩
    rw [hnat]
    push_cast
    refine sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  calc
    ∑ r : Fin n, ((Nat.gcd r.val n : ℕ) : ℂ) * zeta n ^ (r.val * k)
        = ∑ r : Fin n, (∑ d ∈ n.divisors, if d ∣ r.val then (Nat.totient d : ℂ) else 0) *
            zeta n ^ (r.val * k) := by
          refine sum_congr rfl fun r _ => by rw [hgcd_sum r]
    _ = ∑ r : Fin n, ∑ d ∈ n.divisors,
          if d ∣ r.val then (Nat.totient d : ℂ) * zeta n ^ (r.val * k) else 0 := by
          refine sum_congr rfl fun r _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun d _ => by split_ifs <;> ring
    _ = ∑ d ∈ n.divisors, ∑ r : Fin n,
          if d ∣ r.val then (Nat.totient d : ℂ) * zeta n ^ (r.val * k) else 0 :=
          sum_comm
    _ = ∑ d ∈ n.divisors,
          if (n / d) ∣ k then (Nat.totient d : ℂ) * ((n / d : ℕ) : ℂ) else 0 := by
          refine sum_congr rfl fun d hd => ?_
          have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' hdn
          rw [← sum_filter, ← mul_sum]
          have hbij :
              (∑ r ∈ univ.filter (fun r : Fin n => d ∣ r.val), zeta n ^ (r.val * k)) =
                ∑ t ∈ range (n / d), (zeta n ^ (d * k)) ^ t := by
            refine sum_nbij (fun r : Fin n => r.val / d) ?_ ?_ ?_ ?_
            · intro r hr
              simp only [mem_filter, mem_univ, true_and, mem_range] at hr ⊢
              exact (Nat.div_lt_iff_lt_mul hdpos).mpr (by rw [mul_comm, hmul_eq]; exact r.isLt)
            · intro r1 hr1 r2 hr2 heq
              dsimp only at heq
              simp only [mem_coe, mem_filter, mem_univ, true_and] at hr1 hr2
              apply Fin.ext
              rw [← Nat.mul_div_cancel' hr1, ← Nat.mul_div_cancel' hr2, heq]
            · intro t ht
              simp only [mem_coe, mem_range] at ht
              have hlt : d * t < n := by
                rw [← hmul_eq]; exact Nat.mul_lt_mul_of_pos_left ht hdpos
              refine ⟨⟨d * t, hlt⟩, ?_, ?_⟩
              · simp only [mem_coe, mem_filter, mem_univ, true_and]
                exact dvd_mul_right d t
              · exact Nat.mul_div_cancel_left t hdpos
            · intro r hr
              simp only [mem_filter, mem_univ, true_and] at hr
              rw [← pow_mul]
              congr 1
              calc r.val * k = d * (r.val / d) * k := by rw [Nat.mul_div_cancel' hr]
                _ = d * k * (r.val / d) := by ring
          rw [hbij]
          have hpow : (zeta n ^ (d * k)) ^ (n / d) = 1 := by
            rw [← pow_mul, show d * k * (n / d) = n * k by
              calc d * k * (n / d) = (d * (n / d)) * k := by ring
                _ = n * k := by rw [hmul_eq]]
            rw [pow_mul, zeta_pow_n hn, one_pow]
          rw [geom_sum_root_of_unity hpow]
          have hiff : zeta n ^ (d * k) = 1 ↔ (n / d) ∣ k := by
            rw [zeta_pow_eq_one_iff hn (d * k)]
            constructor
            · rintro ⟨c, hc⟩
              refine ⟨c, ?_⟩
              apply Nat.eq_of_mul_eq_mul_left hdpos
              calc d * k = n * c := hc
                _ = d * (n / d) * c := by rw [hmul_eq]
                _ = d * ((n / d) * c) := by ring
            · rintro ⟨c, rfl⟩
              refine ⟨c, ?_⟩
              calc d * ((n / d) * c) = (d * (n / d)) * c := by ring
                _ = n * c := by rw [hmul_eq]
          by_cases hdiv : (n / d) ∣ k
          · rw [if_pos (hiff.mpr hdiv), if_pos hdiv]
          · rw [if_neg (fun h => hdiv (hiff.mp h)), if_neg hdiv, mul_zero]
    _ = ((Λ n (Nat.gcd k n) : ℕ) : ℂ) := by
          unfold Λ
          rw [← sum_filter]
          push_cast
          refine sum_nbij (fun d => n / d) ?_ ?_ ?_ ?_
          · intro d hd
            simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff] at hd ⊢
            exact ⟨⟨hd.2, Nat.div_dvd_of_dvd hd.1.1⟩,
              Nat.ne_of_gt (Nat.gcd_pos_of_pos_right k (by omega))⟩
          · intro d1 hd1 d2 hd2 heq
            dsimp only at heq
            simp only [mem_coe, mem_filter, Nat.mem_divisors] at hd1 hd2
            have h1 := Nat.mul_div_cancel' hd1.1.1
            have h2 := Nat.mul_div_cancel' hd2.1.1
            have hpos : 0 < n / d1 := Nat.div_pos (Nat.le_of_dvd (by omega) hd1.1.1)
              (Nat.pos_of_dvd_of_pos hd1.1.1 (by omega))
            rw [heq] at h1
            exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
          · intro e he
            simp only [mem_coe, Nat.mem_divisors, Nat.dvd_gcd_iff] at he
            refine ⟨n / e, ?_, Nat.div_div_self he.1.2 (by omega)⟩
            simp only [mem_coe, mem_filter, Nat.mem_divisors]
            refine ⟨⟨Nat.div_dvd_of_dvd he.1.2, by omega⟩, ?_⟩
            rw [Nat.div_div_self he.1.2 (by omega)]; exact he.1.1
          · intro d hd
            simp only [mem_filter, Nat.mem_divisors] at hd
            rw [Nat.div_div_self hd.1.1 (by omega)]
            ring

private lemma a_eq_prod_Lambda {n : ℕ} (hn : 1 ≤ n) :
    a n = ∏ k : Fin n, ((Λ n (Nat.gcd k.val n) : ℕ) : ℤ) := by
  have hC : ((a n : ℤ) : ℂ) = ∏ k : Fin n, ((Λ n (Nat.gcd k.val n) : ℕ) : ℂ) := by
    let M : Matrix (Fin n) (Fin n) ℂ :=
      of fun i j : Fin n => ((Int.gcd ((i.val : ℤ) - (j.val : ℤ)) n : ℕ) : ℂ)
    let F : Matrix (Fin n) (Fin n) ℂ :=
      of fun i k : Fin n => zeta n ^ (i.val * k.val)
    let D : Matrix (Fin n) (Fin n) ℂ :=
      diagonal fun k : Fin n => ((Λ n (Nat.gcd k.val n) : ℕ) : ℂ)
    have hMa : ((a n : ℤ) : ℂ) = M.det := by
      unfold a
      change (Int.castRingHom ℂ) (det _) = M.det
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eq_intCast, M]
      rw [show ((i : ℕ) : ℤ) + 1 - (((j : ℕ) : ℤ) + 1) = (i.val : ℤ) - (j.val : ℤ) by ring]; push_cast; rfl
    -- Step 1: F * Fᴴ = n • 1 so det F ≠ 0
    have hFF : F * F.conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp only [mul_apply, conjTranspose_apply, F, of_apply,
        Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hterm :
          ∑ k : Fin n, zeta n ^ (i.val * k.val) * star (zeta n ^ (j.val * k.val)) =
            ∑ t ∈ range n, (zeta n ^ i.val * (zeta n ^ j.val)⁻¹) ^ t := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun k _ => ?_
        rw [star_pow, zeta_star_eq_inv, mul_pow, ← pow_mul, ← inv_pow, ← pow_mul]
      rw [hterm]
      have hpow : (zeta n ^ i.val * (zeta n ^ j.val)⁻¹) ^ n = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm i.val n, pow_mul, zeta_pow_n hn, one_pow,
          inv_pow, ← pow_mul, mul_comm j.val n, pow_mul, zeta_pow_n hn, one_pow, inv_one, mul_one]
      rw [geom_sum_root_of_unity hpow]
      have hiff : zeta n ^ i.val * (zeta n ^ j.val)⁻¹ = 1 ↔ i = j := by
        constructor
        · intro h
          have hne : zeta n ^ j.val ≠ 0 := by
            intro hz
            have h1 := zeta_pow_n hn
            have : (zeta n ^ j.val) ^ n = 0 := by rw [hz]; exact zero_pow (by omega)
            rw [← pow_mul, mul_comm, pow_mul, h1, one_pow] at this
            exact one_ne_zero this
          have heq : zeta n ^ i.val = zeta n ^ j.val := by
            calc zeta n ^ i.val = (zeta n ^ i.val * (zeta n ^ j.val)⁻¹) * zeta n ^ j.val := by
                  field_simp
              _ = zeta n ^ j.val := by rw [h, one_mul]
          rcases lt_trichotomy i.val j.val with hlt | heqv | hgt
          · exfalso
            have hsub : zeta n ^ (j.val - i.val) = 1 := by
              have hsplit : zeta n ^ j.val = zeta n ^ i.val * zeta n ^ (j.val - i.val) := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
              have hne_i : zeta n ^ i.val ≠ 0 := by
                intro hz; rw [hz] at heq; exact hne heq.symm
              apply mul_left_cancel₀ hne_i
              rw [← hsplit, heq, mul_one]
            have hdvd := (zeta_pow_eq_one_iff hn (j.val - i.val)).mp hsub
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
          · exact Fin.ext heqv
          · exfalso
            have hsub : zeta n ^ (i.val - j.val) = 1 := by
              have hsplit : zeta n ^ i.val = zeta n ^ j.val * zeta n ^ (i.val - j.val) := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
              apply mul_left_cancel₀ hne
              rw [← hsplit, ← heq, mul_one]
            have hdvd := (zeta_pow_eq_one_iff hn (i.val - j.val)).mp hsub
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
        · rintro rfl
          have hne : zeta n ^ i.val ≠ 0 := by
            intro hz
            have h1 := zeta_pow_n hn
            have : (zeta n ^ i.val) ^ n = 0 := by rw [hz]; exact zero_pow (by omega)
            rw [← pow_mul, mul_comm, pow_mul, h1, one_pow] at this
            exact one_ne_zero this
          exact mul_inv_cancel₀ hne
      by_cases hij : i = j
      · rw [if_pos (hiff.mpr hij), if_pos hij]
      · rw [if_neg (fun h => hij (hiff.mp h)), if_neg hij]
    have hdetF_ne : F.det ≠ 0 := by
      intro h0
      have hdet := congrArg det hFF
      rw [det_mul, h0, zero_mul, det_smul, Fintype.card_fin, det_one,
        mul_one] at hdet
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      exact pow_ne_zero n hnC hdet.symm
    -- Step 2: M * F = F * D
    have hMF : M * F = F * D := by
      ext i k
      dsimp only [D]
      rw [mul_diagonal]
      simp only [mul_apply, M, F, of_apply]
      rw [← eigenvalue_eq_Lambda hn k.val, mul_sum]
      refine sum_nbij (fun j : Fin n => (⟨(j.val + n - i.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n))
        ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro j1 _ j2 _ heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        apply Fin.ext
        have h1 : (j1.val + n - i.val) % n = if i.val ≤ j1.val then j1.val - i.val else j1.val + n - i.val := by
          split_ifs with h
          · rw [show j1.val + n - i.val = (j1.val - i.val) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        have h2 : (j2.val + n - i.val) % n = if i.val ≤ j2.val then j2.val - i.val else j2.val + n - i.val := by
          split_ifs with h
          · rw [show j2.val + n - i.val = (j2.val - i.val) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at hv
        split_ifs at hv <;> omega
      · intro r _
        refine ⟨⟨(i.val + r.val) % n, Nat.mod_lt _ (by omega)⟩, mem_univ _, ?_⟩
        apply Fin.ext; dsimp
        by_cases h : i.val + r.val < n
        · rw [Nat.mod_eq_of_lt h, show i.val + r.val + n - i.val = r.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        · have hmod : (i.val + r.val) % n = i.val + r.val - n := by
            have h1 : i.val + r.val = (i.val + r.val - n) + n := by omega
            conv_lhs => rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show i.val + r.val - n + n - i.val = r.val by omega, Nat.mod_eq_of_lt r.isLt]
      · intro j _
        set r := (j.val + n - i.val) % n
        have hr_eq : r = if i.val ≤ j.val then j.val - i.val else j.val + n - i.val := by
          dsimp only [r]
          split_ifs with h
          · rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        have hr_mod : (i.val + r) % n = j.val := by
          rw [hr_eq]
          split_ifs with h
          · rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
          · rw [show i.val + (j.val + n - i.val) = j.val + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt j.isLt]
        have hgcd_eq : Int.gcd ((i.val : ℤ) - (j.val : ℤ)) n = Nat.gcd r n := by
          dsimp only [r]
          have hsub : ((j.val : ℤ) - (i.val : ℤ)) + (n : ℤ) = ((j.val + n - i.val : ℕ) : ℤ) := by
            omega
          have h1 : Int.gcd ((i.val : ℤ) - (j.val : ℤ)) n = Int.gcd ((j.val : ℤ) - (i.val : ℤ)) n := by
            rw [Int.gcd, Int.gcd, show (i.val : ℤ) - (j.val : ℤ) = -((j.val : ℤ) - (i.val : ℤ)) by ring, Int.natAbs_neg]
          rw [h1]
          have h2 : Int.gcd ((j.val : ℤ) - (i.val : ℤ)) n = Int.gcd (((j.val + n - i.val : ℕ) : ℤ)) n := by
            rw [← hsub]
            simp
          rw [h2, Int.gcd_natCast_natCast, Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        have hzeta_eq : zeta n ^ (j.val * k.val) = zeta n ^ (i.val * k.val) * zeta n ^ (r * k.val) := by
          rw [← pow_add, ← add_mul, ← zeta_pow_mod hn ((i.val + r) * k.val),
            Nat.mul_mod, hr_mod, Nat.mod_eq_of_lt k.isLt, zeta_pow_mod hn]
        rw [hgcd_eq, hzeta_eq]
        ring
    have hdet := congrArg det hMF
    rw [det_mul, det_mul, det_diagonal] at hdet
    rw [hMa]
    exact mul_right_cancel₀ hdetF_ne (by rw [hdet, mul_comm])
  exact_mod_cast hC

/-! ### Part 2: Multiplicativity and prime-power evaluation of `Λ` -/

private lemma Lambda_pos {n g : ℕ} (hn : 1 ≤ n) (hg : 1 ≤ g) : 0 < Λ n g := by
  unfold Λ
  have h1mem : 1 ∈ g.divisors := Nat.mem_divisors.mpr ⟨one_dvd g, by omega⟩
  have hle := single_le_sum (f := fun e => e * Nat.totient (n / e))
    (fun _ _ => Nat.zero_le _) h1mem
  simp only [one_mul, Nat.div_one] at hle
  have hphi : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  omega

private lemma Lambda_one (n : ℕ) : Λ n 1 = Nat.totient n := by
  simp [Λ]

private lemma Lambda_self {n : ℕ} (hn : 1 ≤ n) :
    Λ n n = ∑ d ∈ n.divisors, Nat.totient d * (n / d) := by
  unfold Λ
  refine sum_nbij (fun e => n / e) ?_ ?_ ?_ ?_
  · intro e he
    have hen := (Nat.mem_divisors.mp he).1
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hen, by omega⟩
  · intro e1 he1 e2 he2 heq
    dsimp only at heq
    simp only [mem_coe, Nat.mem_divisors] at he1 he2
    have h1 := Nat.mul_div_cancel' he1.1
    have h2 := Nat.mul_div_cancel' he2.1
    have hpos : 0 < n / e1 := Nat.div_pos (Nat.le_of_dvd (by omega) he1.1)
      (Nat.pos_of_dvd_of_pos he1.1 (by omega))
    rw [heq] at h1
    exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
  · intro d hd
    simp only [mem_coe, Nat.mem_divisors] at hd
    refine ⟨n / d, ?_, Nat.div_div_self hd.1 (by omega)⟩
    simp only [mem_coe, Nat.mem_divisors]
    exact ⟨Nat.div_dvd_of_dvd hd.1, by omega⟩
  · intro e he
    have hen := (Nat.mem_divisors.mp he).1
    rw [Nat.div_div_self hen (by omega), mul_comm]

private lemma Lambda_mul {n1 n2 g1 g2 : ℕ} (hcop : Nat.Coprime n1 n2)
    (hg1 : g1 ∣ n1) (hg2 : g2 ∣ n2) :
    Λ (n1 * n2) (g1 * g2) = Λ n1 g1 * Λ n2 g2 := by
  unfold Λ
  have hgcop : Nat.Coprime g1 g2 := hcop.coprime_dvd_left hg1 |>.coprime_dvd_right hg2
  rw [sum_mul_sum]
  rw [← sum_product']
  refine (sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    simp only [mem_coe, mem_product, Nat.mem_divisors] at hp1 hp2
    have hc1 : Nat.Coprime p1.1 p2.2 := (hgcop.coprime_dvd_left hp1.1.1).coprime_dvd_right hp2.2.1
    have hc2 : Nat.Coprime p2.1 p1.2 := (hgcop.coprime_dvd_left hp2.1.1).coprime_dvd_right hp1.2.1
    have hd1 : p1.1 ∣ p2.1 := hc1.dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
    have hd2 : p2.1 ∣ p1.1 := hc2.dvd_of_dvd_mul_right ⟨p2.2, heq⟩
    have hfst : p1.1 = p2.1 := Nat.dvd_antisymm hd1 hd2
    have hp1pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hp1.1.1 (Nat.pos_of_ne_zero hp1.1.2)
    have hsnd : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hp1pos (by rwa [← hfst] at heq)
    exact Prod.ext hfst hsnd
  · intro e he
    simp only [mem_coe, Nat.mem_divisors] at he
    refine ⟨(Nat.gcd e g1, Nat.gcd e g2), ?_, ?_⟩
    · simp only [mem_coe, mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right e g1, left_ne_zero_of_mul he.2⟩,
        ⟨Nat.gcd_dvd_right e g2, right_ne_zero_of_mul he.2⟩⟩
    · have h1 : Nat.gcd e (g1 * g2) = e := Nat.gcd_eq_left he.1
      dsimp only
      rw [← hgcop.gcd_mul e, h1]
  · intro p hp
    simp only [mem_product, Nat.mem_divisors] at hp
    have hd1 : p.1 ∣ n1 := hp.1.1.trans hg1
    have hd2 : p.2 ∣ n2 := hp.2.1.trans hg2
    have hdiv : (n1 * n2) / (p.1 * p.2) = (n1 / p.1) * (n2 / p.2) :=
      Nat.mul_div_mul_comm hd1 hd2
    have hcop_div : Nat.Coprime (n1 / p.1) (n2 / p.2) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
    rw [hdiv, Nat.totient_mul hcop_div]
    ring

private lemma Lambda_prime_pow {q a b : ℕ} (hq : q.Prime) (ha : 1 ≤ a) (hba : b ≤ a) :
    Λ (q ^ a) (q ^ b) =
      if b < a then (b + 1) * q ^ (a - 1) * (q - 1)
      else q ^ (a - 1) * ((a + 1) * q - a) := by
  unfold Λ
  rw [Nat.divisors_prime_pow hq, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm_lt : ∀ j : ℕ, j < a → q ^ j * Nat.totient (q ^ a / q ^ j) = q ^ (a - 1) * (q - 1) := by
    intro j hj
    have hdiv : q ^ a / q ^ j = q ^ (a - j) := by
      have : q ^ a = q ^ j * q ^ (a - j) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
      rw [this, Nat.mul_div_cancel_left _ (pow_pos hq.pos j)]
    rw [hdiv, Nat.totient_prime_pow hq (by omega)]
    rw [← mul_assoc, ← pow_add, show j + (a - j - 1) = a - 1 by omega]
  by_cases hlt : b < a
  · rw [if_pos hlt]
    have hsum :
        ∑ j ∈ range (b + 1), q ^ j * Nat.totient (q ^ a / q ^ j) =
          ∑ _j ∈ range (b + 1), q ^ (a - 1) * (q - 1) :=
      sum_congr rfl fun j hj => hterm_lt j (by have := mem_range.mp hj; omega)
    rw [hsum, sum_const, card_range, smul_eq_mul, mul_assoc]
  · rw [if_neg hlt]
    have hba_eq : b = a := by omega
    subst hba_eq
    rw [sum_range_succ, Nat.div_self (pow_pos hq.pos b), Nat.totient_one, mul_one]
    have hsum :
        ∑ j ∈ range b, q ^ j * Nat.totient (q ^ b / q ^ j) =
          ∑ _j ∈ range b, q ^ (b - 1) * (q - 1) :=
      sum_congr rfl fun j hj => hterm_lt j (mem_range.mp hj)
    rw [hsum, sum_const, card_range, smul_eq_mul]
    have hqb : q ^ b = q ^ (b - 1) * q := by
      have : b = (b - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hqb]
    have hq1 : 1 ≤ q := hq.one_le
    zify [hq1, show b ≤ (b + 1) * q by nlinarith]
    ring

private lemma prime_pow_bound_strict {q a : ℕ} (hq : q.Prime) (ha : 2 ≤ a)
    (hne4 : ¬ (q = 2 ∧ a = 2)) : (a + 1) * q - a < q ^ a := by
  have hq2 : 2 ≤ q := hq.two_le
  by_cases hq_eq : q = 2
  · subst hq_eq
    have ha3 : 3 ≤ a := by omega
    clear hne4 ha
    induction a, ha3 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ]
      omega
  · have hq3 : 3 ≤ q := by omega
    clear hne4
    induction a, ha using Nat.le_induction with
    | base =>
      have hle : 2 ≤ (2 + 1) * q := by omega
      zify [hle]
      nlinarith
    | succ k hk ih =>
      rw [pow_succ]
      have h1 : 3 * q ^ k ≤ q ^ k * q := by nlinarith
      have h2 : q ≤ q ^ k := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k))
      have hle1 : k + 1 ≤ (k + 1 + 1) * q := by nlinarith
      have hle2 : k ≤ (k + 1) * q := by nlinarith
      zify [hle1, hle2] at ih ⊢
      nlinarith

private lemma prime_pow_bound_double {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) :
    (a + 1) * q - a < 2 * q ^ a := by
  have hq2 : 2 ≤ q := hq.two_le
  induction a, ha using Nat.le_induction with
  | base => rw [pow_one]; omega
  | succ k hk ih =>
    rw [pow_succ]
    have h1 : q ≤ q ^ k := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hk)
    have hle1 : k + 1 ≤ (k + 1 + 1) * q := by nlinarith
    have hle2 : k ≤ (k + 1) * q := by nlinarith
    zify [hle1, hle2] at ih ⊢
    nlinarith

private lemma prime_dvd_Lambda_lt {n g p : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hg : g ∣ n) (hp : p.Prime) (hpdvd : p ∣ Λ n g) : p < n := by
  have hmain : ∀ N : ℕ, 1 ≤ N → N ∣ n → ∀ G : ℕ, G ∣ N → p ∣ Λ N G → p < n := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hN hNn G hGN hpG
      rcases eq_or_lt_of_le hN with rfl | hN1
      · have hG1 : G = 1 := Nat.dvd_one.mp hGN
        subst hG1
        simp [Λ] at hpG
        exact absurd hpG hp.ne_one
      · let q := N.minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hqN : q ∣ N := Nat.minFac_dvd N
        let a := N.factorization q
        have ha : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hq (by omega) hqN
        have hqa_dvd : q ^ a ∣ N := Nat.ordProj_dvd N q
        set m := N / q ^ a
        have hN_eq : q ^ a * m = N := Nat.mul_div_cancel' hqa_dvd
        have hm_pos : 1 ≤ m := by
          have : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hqa_dvd) (pow_pos hq.pos a)
          omega
        have hcop : Nat.Coprime (q ^ a) m := by
          refine Nat.Coprime.pow_left a ?_
          rw [hq.coprime_iff_not_dvd]
          intro hqm
          have hqa1 : q ^ (a + 1) ∣ N := by
            rcases hqm with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            rw [← hN_eq, ht, pow_succ]; ring
          have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hqa1
          dsimp [a] at hle; omega
        set G1 := Nat.gcd G (q ^ a)
        set G2 := Nat.gcd G m
        have hG1 : G1 ∣ q ^ a := Nat.gcd_dvd_right G (q ^ a)
        have hG2 : G2 ∣ m := Nat.gcd_dvd_right G m
        have hG_eq : G1 * G2 = G := by
          have h1 : Nat.gcd G (q ^ a * m) = G := Nat.gcd_eq_left (hN_eq.symm ▸ hGN)
          rw [← hcop.gcd_mul G, h1]
        have hL_mul : Λ N G = Λ (q ^ a) G1 * Λ m G2 := by
          rw [← hN_eq, ← hG_eq]
          exact Lambda_mul hcop hG1 hG2
        rw [hL_mul] at hpG
        rcases hp.dvd_mul.mp hpG with hp1 | hp2
        · obtain ⟨b, hba, hG1_eq⟩ := (Nat.dvd_prime_pow hq).mp hG1
          rw [hG1_eq, Lambda_prime_pow hq ha hba] at hp1
          have hqa_dvd_n : q ^ a ∣ n := hqa_dvd.trans hNn
          have hqa_le_n : q ^ a ≤ n := Nat.le_of_dvd (by omega) hqa_dvd_n
          have hq_le_qa : q ≤ q ^ a := le_trans (by simp) (Nat.pow_le_pow_right hq.pos ha)
          rcases eq_or_lt_of_le hqa_le_n with hqa_eq | hqa_lt
          · -- q ^ a = n, so since n is composite, a ≥ 2!
            have ha2 : 2 ≤ a := by
              by_contra hlt2
              have ha1 : a = 1 := by omega
              rw [ha1, pow_one] at hqa_eq
              exact hcomp (hqa_eq ▸ hq)
            split_ifs at hp1 with hlt
            · rcases hp.dvd_mul.mp hp1 with hp1a | hpm1
              · rcases hp.dvd_mul.mp hp1a with hpb | hpq
                · have hle := Nat.le_of_dvd (by omega) hpb
                  have hqa_gt : a < q ^ a := Nat.lt_pow_self hq.one_lt
                  omega
                · have hpq_eq := (hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)
                  have hq_lt : q < q ^ a := by
                    calc q = q ^ 1 := (pow_one q).symm
                      _ < q ^ a := Nat.pow_lt_pow_right hq.one_lt (by omega)
                  omega
              · have hle := Nat.le_of_dvd (by have := hq.two_le; omega) hpm1
                omega
            · rcases hp.dvd_mul.mp hp1 with hpq | hpaq
              · have hpq_eq := (hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)
                have hq_lt : q < q ^ a := by
                  calc q = q ^ 1 := (pow_one q).symm
                    _ < q ^ a := Nat.pow_lt_pow_right hq.one_lt (by omega)
                omega
              · by_cases h4 : q = 2 ∧ a = 2
                · rcases h4 with ⟨hq2, ha2'⟩
                  rw [hq2, ha2'] at hpaq hqa_eq
                  norm_num at hpaq hqa_eq
                  have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hpaq)
                  have hp_le := Nat.le_of_dvd (by norm_num) hp2
                  omega
                · have hpos_rhs : 0 < (a + 1) * q - a := Nat.sub_pos_of_lt (by have := hq.two_le; nlinarith)
                  have hle := Nat.le_of_dvd hpos_rhs hpaq
                  have hbd := prime_pow_bound_strict hq ha2 h4
                  omega
          · -- q ^ a is a proper divisor of n, so 2 * q ^ a ≤ n!
            rcases hqa_dvd_n with ⟨c, hc⟩
            have hc2 : 2 ≤ c := by
              by_contra hlt2
              rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
              · simp at hc; omega
              · simp at hc; omega
            have h2le : 2 * q ^ a ≤ n := by rw [hc]; nlinarith
            split_ifs at hp1 with hlt
            · rcases hp.dvd_mul.mp hp1 with hp1a | hpm1
              · rcases hp.dvd_mul.mp hp1a with hpb | hpq
                · have hle := Nat.le_of_dvd (by omega) hpb
                  have hqa_gt : a < q ^ a := Nat.lt_pow_self hq.one_lt
                  omega
                · have hpq_eq := (hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)
                  omega
              · have hle := Nat.le_of_dvd (by have := hq.two_le; omega) hpm1
                omega
            · rcases hp.dvd_mul.mp hp1 with hpq | hpaq
              · have hpq_eq := (hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)
                omega
              · have hpos_rhs : 0 < (a + 1) * q - a := Nat.sub_pos_of_lt (by have := hq.two_le; nlinarith)
                have hle := Nat.le_of_dvd hpos_rhs hpaq
                have hbd := prime_pow_bound_double hq ha
                omega
        · have hm_lt : m < N := by
            rw [← hN_eq]
            have hqa2 : 2 ≤ q ^ a := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
            nlinarith
          have hm_dvd_n : m ∣ n := dvd_trans ⟨q ^ a, by rw [mul_comm, hN_eq]⟩ hNn
          exact ih m hm_lt hm_pos hm_dvd_n G2 hG2 hp2
  exact hmain n (by omega) (dvd_refl n) g hg hpdvd

end

end OMA.Proof_oeis_a228884

open OMA.Proof_oeis_a228884

theorem OMA.solution : type_of% @OMA.S_oeis_a228884.main := by
  constructor
  · intro n hn
    rw [a_eq_prod_Lambda hn]
    constructor
    · refine prod_pos fun k _ => ?_
      have hpos : 0 < Λ n (Nat.gcd k.val n) :=
        Lambda_pos hn (Nat.gcd_pos_of_pos_right k.val (by omega))
      exact_mod_cast hpos
    · rcases eq_or_lt_of_le hn with rfl | hn2
      · simp [b, Λ]
      · -- For n ≥ 2, k = 0 and {k | Coprime k n} are disjoint subsets of univ!
        have hnat_dvd : b n ∣ ∏ k : Fin n, Λ n (Nat.gcd k.val n) := by
          let S_cop : Finset (Fin n) := univ.filter fun k : Fin n => Nat.Coprime k.val n
          let v0 : Fin n := ⟨0, by omega⟩
          have hv0_not : v0 ∉ S_cop := by
            simp only [S_cop, mem_filter, mem_univ, true_and, v0, Nat.coprime_zero_left]
            omega
          have hsub : insert v0 S_cop ⊆ univ := subset_univ _
          have hprod_dvd :
              (∏ k ∈ insert v0 S_cop, Λ n (Nat.gcd k.val n)) ∣
                ∏ k : Fin n, Λ n (Nat.gcd k.val n) :=
            prod_dvd_prod_of_subset _ _ _ hsub
          refine dvd_trans ?_ hprod_dvd
          rw [prod_insert hv0_not]
          have h0 : Λ n (Nat.gcd v0.val n) =
              ∑ d ∈ n.divisors, Nat.totient d * (n / d) := by
            simp only [v0, Nat.gcd_zero_left]
            exact Lambda_self hn
          have hcop_prod :
              ∏ k ∈ S_cop, Λ n (Nat.gcd k.val n) =
                Nat.totient n ^ Nat.totient n := by
            have hconst :
                ∏ k ∈ S_cop, Λ n (Nat.gcd k.val n) =
                  ∏ _k ∈ S_cop, Nat.totient n := by
              refine prod_congr rfl fun k hk => ?_
              have hkc : Nat.Coprime k.val n := (mem_filter.mp hk).2
              rw [hkc.gcd_eq_one, Lambda_one]
            rw [hconst, prod_const]
            congr 1
            have hcard : S_cop.card = Nat.totient n := by
              rw [Nat.totient_eq_card_coprime]
              refine card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk
                simp only [S_cop, mem_filter, mem_univ, true_and,
                  mem_range] at hk ⊢
                exact ⟨k.isLt, hk.symm⟩
              · intro k1 _ k2 _ heq; exact Fin.ext heq
              · intro j hj
                simp only [mem_filter, mem_range] at hj
                exact ⟨⟨j, hj.1⟩, mem_filter.mpr ⟨mem_univ _, hj.2.symm⟩, rfl⟩
            exact hcard
          rw [h0, hcop_prod]
          unfold b
          rw [mul_comm]
        have hcast : (∏ k : Fin n, ((Λ n (Nat.gcd k.val n) : ℕ) : ℤ)) =
            ((∏ k : Fin n, Λ n (Nat.gcd k.val n) : ℕ) : ℤ) := by
          push_cast; rfl
        rw [hcast]
        exact Int.natCast_dvd_natCast.mpr hnat_dvd
  · intro n hn hcomp p hp hpdvd
    rw [a_eq_prod_Lambda (by omega)] at hpdvd
    have hcast : (∏ k : Fin n, ((Λ n (Nat.gcd k.val n) : ℕ) : ℤ)) =
        ((∏ k : Fin n, Λ n (Nat.gcd k.val n) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, Int.natCast_dvd_natCast] at hpdvd
    obtain ⟨k, _, hpk⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpdvd
    exact prime_dvd_Lambda_lt hn hcomp (Nat.gcd_dvd_right k.val n) hp hpk
