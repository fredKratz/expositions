import OMAStatements.S_oeis_a306260
/- References:
Zhi-Wei Sun, OEIS A306260, Conjecture 1 (2019). https://oeis.org/A306260
Legendre–Gauss three-square theorem. N. C. Ankeny, Sums of three squares (1957), Proc. AMS 8, 316–319. https://www.ams.org/journals/proc/1957-008-02/
Kenta Kitamura, ConwayFifteen Lean development (2026), via proofs/oeis-a275675.R1.H1.lean. https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen/blob/4fafb6bb0d8fb1129b11e348b7ede02330da8b5c/Submission/ConwayFifteen.lean
Fixed linear constraint inspired by proofs/oeis-a306439.lean. https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a306439.lean
Bitmask certificate adapted from proofs/oeis-a275824.lean. https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a275824.lean
-/

/- Complete the square and choose the sum of the four square roots close to its
maximum. The inverse Hadamard transform then gives four positive roots from
a three-square representation of the remaining norm. The modular rotations
supply the required residues, and different root sums distinguish the witnesses.

For the remaining norm, choose its residue modulo 3 and scale it to have the
specified residues modulo 5, 7, and 64. The residue tables use sorted signed
residues modulo 32 and the two residue vectors modulo 5 and 7. Each transition
preserves the norm and maps into an earlier verified table. An initial rotation
with denominator 3 is available when the state is outside the last table. -/

/- The three-square development below is licensed under Apache-2.0. https://www.apache.org/licenses/LICENSE-2.0 -/

/-!
Legendre–Gauss three squares, sufficiency. Adapted to A275675 from the
merged Erdos940 proof in open-math-agents pull request 12921. The squarefree reduction, auxiliary primes, and Minkowski argument are from Kenta Kitamura, KitaKen1/lean-eval-conway-schneeberger-fifteen, Submission/ConwayFifteen.lean at commit 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c. Copyright 2026 Kenta Kitamura. Used under the Apache License, Version 2.0. The source project includes benchmark scaffolding copyright 2026 Lean FRO, LLC under the same license. This extraction uses only the proof and adds the natural-number and zero cases.
-/
open Matrix
namespace ThreeSquares

def IsSum3Sq (n : ℤ) : Prop := ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n

theorem IsSum3Sq.mul_sq {n : ℤ} (k : ℤ) (h : IsSum3Sq n) :
    IsSum3Sq (k ^ 2 * n) := by
  obtain ⟨x, y, z, hxyz⟩ := h
  exact ⟨k * x, k * y, k * z, by linear_combination (k ^ 2) * hxyz⟩

private lemma odd_sq_mod8 {k : ℕ} (hk : ¬ 2 ∣ k) : k ^ 2 % 8 = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, j * (j + 1) = 2 * t := (Nat.even_mul_succ_self j).exists_two_nsmul _
  have : k ^ 2 = 8 * t + 1 := by subst hj; ring_nf; nlinarith [ht]
  omega

theorem isSum3Sq_of_core
    (core : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) →
      IsSum3Sq (m : ℤ)) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      IsSum3Sq (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro hn hform
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm : IsSum3Sq (m : ℤ) :=
        IH m (by omega) (by omega)
          (fun a b hab => hform (a + 1) b (by rw [hab]; ring))
      obtain ⟨x, y, z, hxyz⟩ := hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; linear_combination (4 : ℤ) * hxyz⟩
    · by_cases h8 : n % 8 = 7
      · exact absurd (by omega : n = 4 ^ 0 * (8 * (n / 8) + 7))
          (hform 0 (n / 8))
      · -- strip the square part
        obtain ⟨m, k, hmk, hsf⟩ := Nat.sq_mul_squarefree n
        have hk2 : ¬ 2 ∣ k := by
          intro ⟨j, hj⟩
          exact h4 ⟨j ^ 2 * m, by subst hj; rw [← hmk]; ring⟩
        have hkodd : k ^ 2 % 8 = 1 := odd_sq_mod8 hk2
        have hmmod : m % 8 = n % 8 := by
          have h1 : n % 8 = k ^ 2 % 8 * (m % 8) % 8 := by
            rw [← Nat.mul_mod, hmk]
          rw [hkodd, one_mul] at h1
          omega
        have hcore : IsSum3Sq (m : ℤ) := by
          refine core m hsf ?_
          have hmod4 : ¬ n % 4 = 0 := fun hc => h4 (Nat.dvd_of_mod_eq_zero hc)
          omega
        have := hcore.mul_sq (k : ℤ)
        rwa [show ((k : ℤ)) ^ 2 * (m : ℤ) = ((n : ℕ) : ℤ) by
          rw [← hmk]; push_cast; ring] at this
end ThreeSquares
namespace Dirichlet

open Finset Function

end Dirichlet

namespace Ankeny

def formR (m c b t x y z : ℤ) : ℤ := t * (c * x + b * y) + m * z

def formPsi (c b h' x y : ℤ) : ℤ := c * x ^ 2 + 2 * b * x * y + h' * y ^ 2

def formQ (m c b h' t x y z : ℤ) : ℤ :=
  formR m c b t x y z ^ 2 + formPsi c b h' x y

theorem c_mul_formPsi {m c b h' : ℤ} (hch : c * h' = b ^ 2 + m) (x y : ℤ) :
    c * formPsi c b h' x y = (c * x + b * y) ^ 2 + m * y ^ 2 := by
  unfold formPsi
  linear_combination y ^ 2 * hch

theorem formPsi_nonneg {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (x y : ℤ) : 0 ≤ formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  nlinarith [sq_nonneg (c * x + b * y), sq_nonneg y]

theorem formPsi_pos {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h' | h'
      · exact h'
      · exact absurd rfl h'
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    have h2 : 0 < (c * x) ^ 2 := by
      rcases lt_or_gt_of_ne hcx with h' | h' <;> nlinarith
    nlinarith [h]
  · have hy2 : 0 < y ^ 2 := by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h, sq_nonneg (c * x + b * y), mul_pos hm hy2]

theorem formQ_pos {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ m c b h' t x y z := by
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ m c b h' t 0 0 z = (m * z) ^ 2 := by
      unfold formQ formR formPsi
      ring
    rw [hQ]
    have hmz : m * z ≠ 0 := mul_ne_zero hm.ne' hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc hm hch hxy'
    have h2 := sq_nonneg (formR m c b t x y z)
    unfold formQ
    linarith

theorem m_dvd_formQ {m c b h' t : ℤ} (hch : c * h' = b ^ 2 + m)
    (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m) (x y z : ℤ) :
    m ∣ formQ m c b h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : m ∣ c * formQ m c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + 2 * c * t * (c * x + b * y) * z
      + c * m * z ^ 2 + y ^ 2, ?_⟩
    unfold formQ formR formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

theorem eq_of_dvd_of_lt_two_mul {m v : ℤ} (hm : 0 < m) (hv : m ∣ v)
    (h0 : 0 < v) (h2 : v < 2 * m) : v = m := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 2 := by nlinarith
  have hk : k = 1 := by omega
  rw [hk, mul_one]

theorem formQ_eq_m {m c b h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (hmt : m ∣ c * t ^ 2 + 1) (hcm : IsCoprime c m)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ m c b h' t x y z < 2 * m) :
    formQ m c b h' t x y z = m :=
  eq_of_dvd_of_lt_two_mul hm (m_dvd_formQ hch hmt hcm x y z)
    (formQ_pos hc hm hch hne) hlt

theorem even_padicValNat_of_not_isSquare {p m : ℕ} [hp : Fact p.Prime]
    (hns : ¬ IsSquare (-(m : ZMod p))) :
    ∀ N a b : ℕ, N = a ^ 2 + m * b ^ 2 → N ≠ 0 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN : p ∣ N
    · have hpb : p ∣ b := by
        by_contra hpb
        apply hns
        have hb0 : (b : ZMod p) ≠ 0 := fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have hzero : ((a : ZMod p)) ^ 2 + (m : ZMod p) * ((b : ZMod p)) ^ 2 = 0 := by
          have h1 : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          push_cast at h1
          exact h1
        refine ⟨(a : ZMod p) * ((b : ZMod p))⁻¹, ?_⟩
        field_simp
        linear_combination -hzero
      have hpa : p ∣ a := by
        have hmb : p ∣ m * b ^ 2 := Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2 : p ∣ a ^ 2 := by
          have hsub := Nat.dvd_sub hpN hmb
          have heq : N - m * b ^ 2 = a ^ 2 := by omega
          rwa [heq] at hsub
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      have hNfac : N = p ^ 2 * (a' ^ 2 + m * b' ^ 2) := by rw [hN]; ring
      have hN'0 : a' ^ 2 + m * b' ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hNfac
        exact hN0 hNfac
      have hplt : 2 ≤ p := hp.out.two_le
      have hlt : a' ^ 2 + m * b' ^ 2 < N := by
        have h1 : 0 < a' ^ 2 + m * b' ^ 2 := Nat.pos_of_ne_zero hN'0
        have hp4 : 4 ≤ p ^ 2 := by nlinarith
        nlinarith [hNfac, h1, hp4]
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.out.pos.ne'
      have hval : padicValNat p N
          = 2 + padicValNat p (a' ^ 2 + m * b' ^ 2) := by
        rw [hNfac, padicValNat.mul hp2 hN'0, padicValNat.prime_pow]
      rw [hval]
      exact Even.add ⟨1, rfl⟩ (IH _ hlt a' b' rfl hN'0)
    · rw [padicValNat.eq_zero_of_not_dvd hpN]
      exact Even.zero

theorem core_of_minkowski_point
    {m : ℕ} (hm : 0 < m) (hsf : Squarefree m)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {δ c b h' t : ℤ} (hδ : δ = 1 ∨ δ = 2) (hcδ : c = δ * q)
    (hch : c * h' = b ^ 2 + (m : ℤ))
    (hmt : (m : ℤ) ∣ c * t ^ 2 + 1)
    (hcm : IsCoprime c (m : ℤ))
    (hC1 : ∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ (m : ℤ) c b h' t x y z < 2 * m) :
    ThreeSquares.IsSum3Sq (m : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hQm := formQ_eq_m hc hmZ hch hmt hcm hne hlt
  have hcpsi := c_mul_formPsi hch x y
  have hv0 : 0 ≤ formPsi c b h' x y := formPsi_nonneg hc hmZ hch x y
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR (m : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + v = (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    haveI : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcδ]
      intro hdvd
      rcases hppZ.dvd_mul.mp hdvd with hdδ | hdq
      · rcases hδ with h1 | h1 <;> rw [h1] at hdδ
        · exact hppZ.not_unit (isUnit_of_dvd_one hdδ)
        · have h2' : p ∣ 2 := by exact_mod_cast hdδ
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h2')
      · have hq' : p ∣ q := by exact_mod_cast hdq
        exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hpcZ : ((c : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      exact hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp h0)
    by_cases hpm : p ∣ m
    · -- impossible branch
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = (m : ℤ) - v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub hpmZ hpvZ
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - (m : ℤ) * y ^ 2 := by
          rw [hvd, hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c) (Dvd.dvd.mul_right hpmZ (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : (c - y ^ 2) * ((m₁ : ℕ) : ℤ)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + b * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(c - y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · exact h
        · exact absurd (Int.natCast_dvd_natCast.mp h) hpm₁
      have hsqc : IsSquare ((c : ℤ) : ZMod p) := by
        have h0 : ((c - y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0
        exact ⟨((y : ℤ) : ZMod p), by linear_combination h0⟩
      have hsqnc : IsSquare ((-c : ℤ) : ZMod p) := hC1 p hpp ⟨m₁, hm₁⟩ hp2
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqnc.mul hsqc.inv
        have he : ((-c : ℤ) : ZMod p) * ((c : ℤ) : ZMod p)⁻¹ = -1 := by
          push_cast
          field_simp
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    · -- descent branch
      have hmp0 : ((m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp h0)
      have hnsm : ¬ IsSquare (-((m : ℕ)) : ZMod p) := by
        intro hsq
        have hsqm : IsSquare ((m : ℕ) : ZMod p) := by
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          rw [hveq] at hcast  -- placeholder; fixed below if needed
          exact ⟨((R₁ : ℤ) : ZMod p), by linear_combination -hcast⟩
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((m : ℕ)) : ZMod p) * ((m : ℕ) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      -- ℕ-side equation `c·v = A² + m·y²`
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + m * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

theorem exists_prime_delta (m₀ : ℕ) (hm₀ : 0 < m₀) (hodd : ¬ 2 ∣ m₀)
    (δ : ℕ) (hδ : δ = 1 ∨ δ = 2) (r : ℕ) (hr : r = 1 ∨ r = 5) (N₀ : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N₀ < q ∧ q % 8 = r ∧ (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
  haveI : NeZero m₀ := ⟨hm₀.ne'⟩
  haveI : NeZero (8 * m₀) := ⟨by positivity⟩
  have h8m : Nat.Coprime 8 m₀ := by
    have h2 : Nat.Coprime 2 m₀ := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h8 := h2.pow_left 3
    norm_num at h8
    exact h8
  have hδu : IsUnit ((δ : ℕ) : ZMod m₀) := by
    rcases hδ with h1 | h1 <;> subst h1
    · simp
    · rw [Nat.cast_ofNat]
      refine (ZMod.isUnit_iff_coprime 2 m₀).mpr ?_
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hru : IsUnit ((r : ℕ) : ZMod 8) := by
    rcases hr with h1 | h1 <;> subst h1
    · simp
    · exact ⟨⟨5, 5, by decide, by decide⟩, by rfl⟩
  set w : ZMod m₀ := -(((δ : ℕ) : ZMod m₀))⁻¹ with hw
  have hwu : IsUnit w := by
    rw [hw]
    have hmul : (-((((δ : ℕ) : ZMod m₀)))⁻¹) * (-(((δ : ℕ) : ZMod m₀))) = 1 := by
      rw [neg_mul_neg, mul_comm]
      exact ZMod.mul_inv_of_unit _ hδu
    exact ⟨⟨_, _, hmul, by rwa [mul_comm] at hmul⟩, rfl⟩
  set e2 := ZMod.chineseRemainder h8m with he2
  set α : ZMod (8 * m₀) := e2.symm (((r : ℕ) : ZMod 8), w) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hru, hwu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα N₀
  have hsplit : ((q : ZMod 8), (q : ZMod m₀)) = (((r : ℕ) : ZMod 8), w) := by
    have h1 : e2 ((q : ℕ) : ZMod (8 * m₀)) = (((r : ℕ) : ZMod 8), w) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq8 : q % 8 = r := by
    have h1 : (q : ZMod 8) = ((r : ℕ) : ZMod 8) := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : q % 8 = r % 8 := (ZMod.natCast_eq_natCast_iff' q r 8).mp h1
    rcases hr with h3 | h3 <;> omega
  have hqm₀ : (m₀ : ℤ) ∣ (δ : ℤ) * q + 1 := by
    have h1 : (q : ZMod m₀) = w := (Prod.mk.injEq _ _ _ _).mp hsplit |>.2
    have h2 : (((δ : ℤ) * q + 1 : ℤ) : ZMod m₀) = 0 := by
      push_cast
      rw [h1, hw]
      have := ZMod.mul_inv_of_unit _ hδu
      ring_nf
      ring_nf at this
      linear_combination -this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₀).mp h2
  exact ⟨q, hqp, hqgt, hq8, hqm₀⟩

open scoped NumberTheorySymbols in

theorem jacobi_chain_odd {m : ℕ} (hm2 : m % 2 = 1)
    {δ q : ℕ} (hq4 : q % 4 = 1) (hqodd : q % 2 = 1)
    (hδcase : (δ = 1 ∧ m % 4 = 1) ∨ (δ = 2 ∧ m % 8 = 3))
    (hres : (m : ℤ) ∣ (δ : ℤ) * q + 1) :
    J((-(m : ℤ)) | q) = 1 := by
  have hoddm : Odd m := Nat.odd_iff.mpr hm2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-(m : ℤ)) | q) = J((-1 : ℤ) | q) * J(((m : ℕ) : ℤ) | q) := by
    rw [← jacobiSym.mul_left]
    congr 1
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have hδm : Int.gcd ((δ : ℕ) : ℤ) m = 1 := by
    rcases hδcase with ⟨h6, _⟩ | ⟨h6, _⟩ <;> subst h6
    · simp
    · have hcop : Nat.Coprime 2 m :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hcop
  have h4 : J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m) = J((-1 : ℤ) | m) := by
    rw [← jacobiSym.mul_left]
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((δ : ℕ) : ℤ) * ((q : ℕ) : ℤ)) - (-1) = (δ : ℤ) * q + 1 by ring]
        exact hres))
    exact hmodeq
  have hsq := jacobiSym.sq_one hδm
  have h5 : J(((q : ℕ) : ℤ) | m)
      = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by
    calc J(((q : ℕ) : ℤ) | m)
        = J(((δ : ℕ) : ℤ) | m) ^ 2 * J(((q : ℕ) : ℤ) | m) := by rw [hsq, one_mul]
      _ = J(((δ : ℕ) : ℤ) | m)
          * (J(((δ : ℕ) : ℤ) | m) * J(((q : ℕ) : ℤ) | m)) := by ring
      _ = J(((δ : ℕ) : ℤ) | m) * J((-1 : ℤ) | m) := by rw [h4]
  rcases hδcase with ⟨h6, hm4⟩ | ⟨h6, hm8⟩ <;> subst h6
  · have e1 : J(((1 : ℕ) : ℤ) | m) = 1 := by
      norm_num [jacobiSym.one_left]
    have e2 : J((-1 : ℤ) | m) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num
  · have hm4 : m % 4 = 3 := by omega
    have e1 : J(((2 : ℕ) : ℤ) | m) = -1 := by
      rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by norm_num,
        jacobiSym.at_two hoddm, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hm2, hm8]
    have e2 : J((-1 : ℤ) | m) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm2, hm4]
    rw [h1, h2, h3, h5, e1, e2]
    norm_num

open scoped NumberTheorySymbols in

theorem jacobi_chain_even {m₀ : ℕ} (hm₀2 : m₀ % 2 = 1)
    {q : ℕ} (hqodd : q % 2 = 1) (hq4 : q % 4 = 1)
    (hcase : (m₀ % 4 = 1 ∧ q % 8 = 1) ∨ (m₀ % 4 = 3 ∧ q % 8 = 5))
    (hres : (m₀ : ℤ) ∣ (q : ℤ) + 1) :
    J((-((2 * m₀ : ℕ) : ℤ)) | q) = 1 := by
  have hoddm : Odd m₀ := Nat.odd_iff.mpr hm₀2
  have hoddq : Odd q := Nat.odd_iff.mpr hqodd
  have h1 : J((-((2 * m₀ : ℕ) : ℤ)) | q)
      = J((-1 : ℤ) | q) * (J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q)) := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mul_left]
    congr 1
    push_cast
    ring
  have h2 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hqodd, hq4]
  have h3 : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
    (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm).symm
  have h4 : J(((q : ℕ) : ℤ) | m₀) = J((-1 : ℤ) | m₀) := by
    refine jacobiSym.mod_left' ?_
    have hmodeq : (((q : ℕ) : ℤ)) ≡ (-1 : ℤ) [ZMOD (m₀ : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show (((q : ℕ) : ℤ)) - (-1) = (q : ℤ) + 1 by ring]
        exact hres))
    exact hmodeq
  rcases hcase with ⟨hm4, hq8⟩ | ⟨hm4, hq8⟩
  · have e1 : J((2 : ℤ) | q) = 1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = 1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num
  · have e1 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hqodd, hq8]
    have e2 : J((-1 : ℤ) | m₀) = -1 := by
      rw [jacobiSym.at_neg_one hoddm, ZMod.χ₄_nat_eq_if_mod_four]
      simp [hm₀2, hm4]
    rw [h1, h2, h3, h4, e1, e2]
    norm_num

theorem exists_b_h' {m q : ℕ} [Fact q.Prime] (hqodd : q % 2 = 1)
    {δ : ℕ} (hδ : δ = 1 ∨ δ = 2) (hmδ : δ = 2 → m % 2 = 1)
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b h' : ℤ, ((δ : ℤ) * q) * h' = b ^ 2 + (m : ℤ) := by
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + m := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  rcases hδ with h1 | h1 <;> subst h1
  · obtain ⟨h', hh'⟩ := hb₀
    refine ⟨(r.val : ℤ), h', ?_⟩
    push_cast
    linarith [hh']
  · have hm2 := hmδ rfl
    set b : ℤ := if 2 ∣ (r.val : ℤ) then (r.val : ℤ) + q else (r.val : ℤ) with hb
    have hqb : (q : ℤ) ∣ b ^ 2 + m := by
      rw [hb]
      split_ifs with h
      · have hexp : ((r.val : ℤ) + q) ^ 2 + m
            = ((r.val : ℤ) ^ 2 + m) + (q : ℤ) * (2 * r.val + q) := by ring
        rw [hexp]
        exact dvd_add hb₀ (Dvd.intro _ rfl)
      · exact hb₀
    have hbodd : ¬ (2 : ℤ) ∣ b := by
      rw [hb]
      split_ifs with h
      · intro h2
        omega
      · exact h
    have h2b : (2 : ℤ) ∣ b ^ 2 + m := by
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨(b - 1) / 2, by omega⟩
      obtain ⟨j, hj⟩ : ∃ j, (m : ℤ) = 2 * j + 1 := ⟨((m : ℤ) - 1) / 2, by omega⟩
      exact ⟨2 * k ^ 2 + 2 * k + j + 1, by rw [hk, hj]; ring⟩
    have hcop : IsCoprime (2 : ℤ) (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hc : Nat.Coprime 2 q :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa [Int.gcd] using hc
    obtain ⟨h', hh'⟩ := hcop.mul_dvd h2b hqb
    refine ⟨b, h', ?_⟩
    push_cast
    linarith [hh']

theorem exists_ankeny_data {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ (q : ℕ) (δ c b h' t : ℤ),
      q.Prime ∧ q % 4 = 1 ∧ (δ = 1 ∨ δ = 2) ∧ c = δ * q ∧
      c * h' = b ^ 2 + (m : ℤ) ∧ ((m : ℤ) ∣ c * t ^ 2 + 1) ∧
      IsCoprime c (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → p ≠ 2 → IsSquare ((-c : ℤ) : ZMod p)) := by
  by_cases hpar : m % 2 = 1
  · -- odd case
    set δN : ℕ := if m % 8 = 3 then 2 else 1 with hδN
    have hδN12 : δN = 1 ∨ δN = 2 := by rw [hδN]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta m hm (by omega) δN hδN12 1 (Or.inl rfl) m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by omega
    have hqodd : q % 2 = 1 := by omega
    have hδcase : (δN = 1 ∧ m % 4 = 1) ∨ (δN = 2 ∧ m % 8 = 3) := by
      rw [hδN]
      split_ifs with h
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hJ := jacobi_chain_odd hpar hq4 hqodd hδcase hres
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJ
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ := exists_b_h' hqodd hδN12 (fun _ => hpar) hsq
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hres
      have hd2 : (Nat.gcd q m : ℤ) ∣ (δN : ℤ) * q :=
        Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)) _
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hδm : Nat.Coprime δN m := by
      rcases hδN12 with h1 | h1 <;> rw [h1]
      · exact Nat.coprime_one_left m
      · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcm : IsCoprime ((δN : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hcast : ((δN : ℤ) * q) = (((δN * q : ℕ)) : ℤ) := by push_cast; ring
      rw [hcast, Int.gcd_natCast_natCast]
      exact Nat.Coprime.mul_left hδm hqm
    refine ⟨q, (δN : ℤ), (δN : ℤ) * q, b, h', 1, hqp, hq4, ?_, rfl, hch, ?_, hcm, ?_⟩
    · rcases hδN12 with h1 | h1
      · exact Or.inl (by rw [h1]; norm_num)
      · exact Or.inr (by rw [h1]; norm_num)
    · rw [one_pow, mul_one]
      exact hres
    · intro p hpp hpm hp2
      have hpd : ((p : ℕ) : ℤ) ∣ (δN : ℤ) * q + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm) hres
      have h0 : (((δN : ℤ) * q + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0
  · -- even case
    have hm₀odd : (m / 2) % 2 = 1 := by omega
    have hm₀pos : 0 < m / 2 := by omega
    have hm2 : m = 2 * (m / 2) := by omega
    set r : ℕ := if m % 8 = 2 then 1 else 5 with hrdef
    have hr15 : r = 1 ∨ r = 5 := by rw [hrdef]; split_ifs <;> simp
    obtain ⟨q, hqp, hqgt, hq8, hres⟩ :=
      exists_prime_delta (m / 2) hm₀pos (by omega) 1 (Or.inl rfl) r hr15 m
    haveI : Fact q.Prime := ⟨hqp⟩
    have hq4 : q % 4 = 1 := by rcases hr15 with h | h <;> omega
    have hqodd : q % 2 = 1 := by rcases hr15 with h | h <;> omega
    have hres' : ((m / 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by
      have hres2 := hres
      rw [Nat.cast_one, one_mul] at hres2
      exact hres2
    have hcase : ((m / 2) % 4 = 1 ∧ q % 8 = 1) ∨ ((m / 2) % 4 = 3 ∧ q % 8 = 5) := by
      rw [hrdef] at hq8
      split_ifs at hq8 with h
      · exact Or.inl ⟨by omega, hq8⟩
      · exact Or.inr ⟨by omega, hq8⟩
    have hJ := jacobi_chain_even hm₀odd hqodd hq4 hcase hres'
    have hJm : jacobiSym (-(m : ℤ)) q = 1 := by
      have hmcast : ((m : ℕ) : ℤ) = ((2 * (m / 2) : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm2
      rw [hmcast]
      exact hJ
    have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
      have hs := ZMod.isSquare_of_jacobiSym_eq_one hJm
      push_cast at hs
      exact hs
    obtain ⟨b, h', hch⟩ :=
      exists_b_h' hqodd (Or.inl rfl) (fun h => absurd h (by norm_num)) hsq
    have hmdvd : (m : ℤ) ∣ (q : ℤ) + 1 := by
      have h2d : (2 : ℤ) ∣ (q : ℤ) + 1 := by omega
      have hcop2 : IsCoprime (2 : ℤ) ((m / 2 : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one,
          show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      have hmul := hcop2.mul_dvd h2d hres'
      have hmcast : ((m : ℕ) : ℤ) = 2 * ((m / 2 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [hmcast]
      exact hmul
    have hqm : Nat.Coprime q m := by
      have hd1 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q m)) hmdvd
      have hd2 : (Nat.gcd q m : ℤ) ∣ (q : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q m)
      have hd3 : (Nat.gcd q m : ℤ) ∣ 1 := by
        have hsub := dvd_sub hd1 hd2
        simpa using hsub
      have hd4 : (Nat.gcd q m : ℤ) = 1 :=
        Int.eq_one_of_dvd_one (by positivity) hd3
      exact_mod_cast hd4
    have hcm : IsCoprime ((1 : ℤ) * q) ((m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, one_mul, Int.gcd_natCast_natCast]
      exact hqm
    refine ⟨q, 1, (1 : ℤ) * q, b, h', 1, hqp, hq4, Or.inl rfl, rfl, ?_, ?_, hcm, ?_⟩
    · have hch2 := hch
      rw [Nat.cast_one] at hch2
      exact hch2
    · rw [one_pow, mul_one, one_mul]
      exact hmdvd
    · intro p hpp hpm hp2
      have hpm₀ : p ∣ m / 2 := by
        rcases (Nat.Prime.dvd_mul hpp).mp (hm2 ▸ hpm) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h) hp2
        · exact h
      have hpd : ((p : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hpm₀) hres'
      have h0 : (((q : ℤ) + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
      refine ⟨1, ?_⟩
      push_cast at h0 ⊢
      linear_combination -h0

def MinkowskiPoint : Prop :=
  ∀ m c b h' t : ℤ, 0 < m → 0 < c → c * h' = b ^ 2 + m →
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ formQ m c b h' t x y z < 2 * m

theorem isSum3Sq_of_minkowskiPoint (W3 : MinkowskiPoint) :
    ∀ n : ℕ, 0 < n → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ThreeSquares.IsSum3Sq (n : ℤ) := by
  refine ThreeSquares.isSum3Sq_of_core ?_
  intro m hsf hmod
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨q, δ, c, b, h', t, hqp, hq4, hδ, hcδ, hch, hmt, hcm, hC1⟩ :=
    exists_ankeny_data hm hmod
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  have hc : 0 < c := by
    rcases hδ with h1 | h1 <;> rw [hcδ, h1] <;> linarith
  obtain ⟨x, y, z, hne, hlt⟩ :=
    W3 ((m : ℕ) : ℤ) c b h' t (by exact_mod_cast hm) hc hch
  exact core_of_minkowski_point hm hsf hqp hq4 hδ hcδ hch hmt hcm hC1 hne hlt
end Ankeny

open Matrix
namespace Ankeny


private lemma gamma_five_half : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi :=
  Real.sqrt_pos.mpr Real.pi_pos

private lemma volume_const_gt {m : ℝ} (hm : 0 < m) :
    8 * (m * Real.sqrt m)
      < Real.sqrt (2 * m) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ := sqrt_pi_pos
  have h2m : Real.sqrt (2 * m) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) m
  have hmm : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs21 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 2 * Real.sqrt m) ^ 3
      = 2 * Real.sqrt 2 * (m * Real.sqrt m) := by
    linear_combination (Real.sqrt 2 * Real.sqrt m ^ 3) * h22
      + (2 * Real.sqrt 2 * Real.sqrt m) * hmm
  rw [gamma_five_half, h2m, hgam, hcube,
    show 2 * Real.sqrt 2 * (m * Real.sqrt m) * (4 / 3 * Real.pi)
      = 2 * Real.sqrt 2 * (4 / 3 * Real.pi) * (m * Real.sqrt m) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hm hsm)
  nlinarith [hπ3, hs21, hs2]

private noncomputable def matM (m c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, m;
     Real.sqrt c, b / Real.sqrt c, 0;
     0, Real.sqrt (m / c), 0]

private lemma matM_entries (m c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM m c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + m * w 2
    ∧ (matM m c b t).mulVec w 1
        = Real.sqrt c * w 0 + b / Real.sqrt c * w 1
    ∧ (matM m c b t).mulVec w 2 = Real.sqrt (m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM_det {m c b t : ℝ} (hc : 0 < c) :
    (matM m c b t).det = m * Real.sqrt m := by
  have h1 : Real.sqrt c * Real.sqrt (m / c) = Real.sqrt m := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  rw [matM, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination m * h1

private lemma matM_normsq {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) (w : Fin 3 → ℝ) :
    ((matM m c b t).mulVec w 0) ^ 2 + ((matM m c b t).mulVec w 1) ^ 2
      + ((matM m c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM_entries m c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set u : ℝ := Real.sqrt (m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hu : u * u * c = m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ m hc.ne'
  have hbs : b / sc = b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-b) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + b * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch

open MeasureTheory in

private theorem exists_int_point {m c b h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 2 * m := by
  classical
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have h2m : (0 : ℝ) < 2 * m := by linarith
  have hrpos : (0 : ℝ) < Real.sqrt (2 * m) := Real.sqrt_pos.mpr h2m
  have hdet : LinearMap.det (Matrix.toLin' (matM m c b t)) = m * Real.sqrt m := by
    rw [LinearMap.det_toLin']
    exact matM_det hc
  have hdetpos : (0 : ℝ) < m * Real.sqrt m := mul_pos hm hsqm
  have hdetne : LinearMap.det (Matrix.toLin' (matM m c b t)) ≠ 0 := by
    rw [hdet]
    exact hdetpos.ne'
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt (2 * m)) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' (matM m c b t)) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 2 * m} with hSdef
  have hSconv : Convex ℝ S :=
    Convex.linear_preimage hs₀conv (Matrix.toLin' (matM m c b t))
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_setOf_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal ((m * Real.sqrt m)⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * m))) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hdet,
      hs₀vol, abs_of_pos (inv_pos.mpr hdetpos)]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt (2 * m)))
      = ENNReal.ofReal (Real.sqrt (2 * m) ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hkey := volume_const_gt hm
    rw [lt_inv_mul_iff₀ hdetpos]
    linarith
  haveI : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (n j : ℝ) := by
    intro j
    rw [← hn]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_setOf_eq] at hxS'
    rw [matM_normsq hm hc hch] at hxS'
    rw [hxfun 0, hxfun 1, hxfun 2] at hxS'
    exact hxS'

theorem minkowskiPoint_holds : MinkowskiPoint := by
  intro m c b h' t hm hc hch
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_int_point (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ m c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < (((2 : ℤ) * m : ℤ) : ℝ) := by
    unfold formQ formR formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

theorem sum_three_squares (n : ℕ) (hn : 0 < n)
    (hform : ∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) :=
  isSum3Sq_of_minkowskiPoint minkowskiPoint_holds n hn hform
end Ankeny
namespace A306260
theorem three_squares (D : ℤ) (hD : 0 < D) (h8 : D % 8 = 3) :
    ∃ a b c : ℤ, a^2+b^2+c^2 = D := by
  have hn : 0 < D.toNat := by omega
  have ht : (D.toNat : ℤ) = D := by omega
  have hm : D.toNat % 8 = 3 := by omega
  obtain ⟨x,y,z,hxyz⟩ := Ankeny.sum_three_squares D.toNat hn (by
    intro a b h
    cases a with
    | zero => simp at h; omega
    | succ a =>
        rw [pow_succ] at h
        have he : 2 ∣ D.toNat := ⟨2 * (4^a * (8*b+7)), by rw [h]; ring⟩
        omega)
  exact ⟨x,y,z,hxyz.trans ht⟩

end A306260

namespace A306260.Norm

structure V where
  x : ℤ
  y : ℤ
  z : ℤ
deriving Inhabited, DecidableEq

def V.dot (v w : V) : ℤ := v.x*w.x + v.y*w.y + v.z*w.z
def V.norm (v : V) : ℤ := v.dot v
def V.res (v : V) (p : ℤ) : V := ⟨v.x%p,v.y%p,v.z%p⟩
def V.div (v : V) (p : ℤ) : V := ⟨v.x/p,v.y/p,v.z/p⟩
def V.scale (v : V) (k : ℤ) : V := ⟨k*v.x,k*v.y,k*v.z⟩
def V.add (v w : V) : V := ⟨v.x+w.x,v.y+w.y,v.z+w.z⟩
def V.dvd (d : ℤ) (v : V) : Prop := d ∣ v.x ∧ d ∣ v.y ∧ d ∣ v.z

theorem V.fields {v w : V} (hx : v.x=w.x) (hy : v.y=w.y) (hz : v.z=w.z) : v=w := by
  cases v
  cases w
  congr

theorem V.norm_res (v : V) (p : ℤ) : (v.res p).norm %p = v.norm%p := by
  unfold V.norm V.dot V.res
  dsimp only
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

theorem V.add_res {v v' w w' : V} {p : ℤ}
    (hv : v.res p = v'.res p) (hw : w.res p = w'.res p) :
    (v.add w).res p = (v'.add w').res p := by
  apply V.fields
  · exact Int.ModEq.add (congrArg V.x hv) (congrArg V.x hw)
  · exact Int.ModEq.add (congrArg V.y hv) (congrArg V.y hw)
  · exact Int.ModEq.add (congrArg V.z hv) (congrArg V.z hw)

theorem V.scale_res {v v' : V} {p k k' : ℤ}
    (hv : v.res p = v'.res p) (hk : k ≡ k' [ZMOD p]) :
    (v.scale k).res p = (v'.scale k').res p := by
  apply V.fields
  · exact hk.mul (congrArg V.x hv : v.x ≡ v'.x [ZMOD p])
  · exact hk.mul (congrArg V.y hv : v.y ≡ v'.y [ZMOD p])
  · exact hk.mul (congrArg V.z hv : v.z ≡ v'.z [ZMOD p])

theorem V.res_res (v : V) (p : ℤ) : (v.res p).res p = v.res p := by
  apply V.fields <;> exact Int.emod_emod _ _

structure M where
  c₁ : V
  c₂ : V
  c₃ : V
deriving Inhabited

def M.mulVec (m : M) (v : V) : V :=
  ((m.c₁.scale v.x).add (m.c₂.scale v.y)).add (m.c₃.scale v.z)

def M.similarity (m : M) (p : ℤ) : Prop :=
  m.c₁.norm = p*p ∧ m.c₂.norm = p*p ∧ m.c₃.norm = p*p ∧
    m.c₁.dot m.c₂ = 0 ∧ m.c₁.dot m.c₃ = 0 ∧ m.c₂.dot m.c₃ = 0

instance (m : M) (p : ℤ) : Decidable (m.similarity p) := by unfold M.similarity; infer_instance

def M.rankOne (m : M) (p : ℤ) (u k : V) : Prop :=
  m.c₁.res p = (u.scale k.x).res p ∧
    m.c₂.res p = (u.scale k.y).res p ∧
    m.c₃.res p = (u.scale k.z).res p

instance (m : M) (p : ℤ) (u k : V) : Decidable (m.rankOne p u k) := by
  unfold M.rankOne
  infer_instance

theorem M.norm_mulVec (m : M) (v : V) (p : ℤ) (hm : m.similarity p) :
    (m.mulVec v).norm = p^2 * v.norm := by
  obtain ⟨h₁,h₂,h₃,h₁₂,h₁₃,h₂₃⟩ := hm
  calc
    _ = m.c₁.norm*v.x^2 + m.c₂.norm*v.y^2 + m.c₃.norm*v.z^2 +
        2*m.c₁.dot m.c₂*v.x*v.y + 2*m.c₁.dot m.c₃*v.x*v.z +
        2*m.c₂.dot m.c₃*v.y*v.z := by
          simp only [M.mulVec, V.add, V.scale, V.norm, V.dot]
          ring
    _ = _ := by rw [h₁,h₂,h₃,h₁₂,h₁₃,h₂₃]; unfold V.norm V.dot; ring

theorem M.mulVec_res {m : M} {v w : V} {p : ℤ} (h : v.res p=w.res p) :
    (m.mulVec v).res p = (m.mulVec w).res p :=
  V.add_res (V.add_res (V.scale_res rfl (congrArg V.x h))
    (V.scale_res rfl (congrArg V.y h))) (V.scale_res rfl (congrArg V.z h))

theorem M.mulVec_dvd (m : M) {v : V} {d : ℤ} (h : v.dvd d) : (m.mulVec v).dvd d := by
  obtain ⟨hx,hy,hz⟩ := h
  refine ⟨?_,?_,?_⟩ <;>
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))
      (dvd_mul_of_dvd_left hz _)

theorem V.dvd_of_res_zero (v : V) (p : ℤ) (h : v.res p = ⟨0,0,0⟩) :
    v.dvd p := ⟨Int.dvd_iff_emod_eq_zero.mpr (congrArg V.x h),
      Int.dvd_iff_emod_eq_zero.mpr (congrArg V.y h), Int.dvd_iff_emod_eq_zero.mpr (congrArg V.z h)⟩

theorem V.div_scale {v : V} {p : ℤ} (h : v.dvd p) :
    (v.div p).scale p = v := by
  obtain ⟨hx,hy,hz⟩ := h
  apply V.fields <;> simpa only [V.scale, V.div, mul_comm] using Int.ediv_mul_cancel (by assumption)

theorem V.div_norm {v : V} {p : ℤ} (h : v.dvd p) :
    p^2 * (v.div p).norm = v.norm := by
  have he := congrArg V.norm (V.div_scale h)
  convert he using 1
  simp only [V.norm, V.dot, V.scale, V.div]
  ring

theorem quotient_dvd {v : V} {p d : ℤ} (hp : v.dvd p) (hd : v.dvd d)
    (hc : IsCoprime d p) : (v.div p).dvd d := by
  have hx := V.div_scale hp
  have h : ((v.div p).scale p).dvd d := by rw [hx]; exact hd
  exact ⟨hc.dvd_of_dvd_mul_left h.1,
    hc.dvd_of_dvd_mul_left h.2.1, hc.dvd_of_dvd_mul_left h.2.2⟩

theorem inverse_quotient_res {p q inv v : ℤ} (hp : p ∣ v) (hi : p*inv ≡ 1 [ZMOD q]) :
    v/p ≡ inv*v [ZMOD q] := by
  symm
  calc
    inv*v = (p*inv)*(v/p) := by
      have h := Int.ediv_mul_cancel hp
      calc inv*v = inv*((v/p)*p) := congrArg (inv*·) h.symm
           _ = _ := by ring
    _ ≡ 1*(v/p) [ZMOD q] := hi.mul_right _
    _ = v/p := one_mul _

theorem M.div_other {m : M} {v b : V} {p q inv : ℤ}
    (h : v.res q=b.res q) (hd : (m.mulVec v).dvd p) (hi : p*inv ≡ 1 [ZMOD q]) :
    ((m.mulVec v).div p).res q = ((m.mulVec b).scale inv).res q := by
  have hh : ((m.mulVec v).div p).res q = ((m.mulVec v).scale inv).res q := by
    exact V.fields (inverse_quotient_res hd.1 hi) (inverse_quotient_res hd.2.1 hi)
      (inverse_quotient_res hd.2.2 hi)
  rw [hh]
  exact V.scale_res (M.mulVec_res h) rfl

theorem M.rank_apply {m : M} {v u k : V} {p : ℤ} (h : m.rankOne p u k) :
    (m.mulVec v).res p = (u.scale (k.dot v)).res p := by
  calc
    _ = ((((u.scale k.x).scale v.x).add ((u.scale k.y).scale v.y)).add
        ((u.scale k.z).scale v.z)).res p :=
      V.add_res (V.add_res (V.scale_res h.1 rfl)
        (V.scale_res h.2.1 rfl)) (V.scale_res h.2.2 rfl)
    _ = _ := by
      congr 1
      apply V.fields <;> simp only [V.scale, V.add, V.dot] <;> ring

theorem M.split (m : M) (v : V) (p : ℤ) :
    m.mulVec v = (m.mulVec (v.res p)).add ((m.mulVec (v.div p)).scale p) := by
  have hx := Int.emod_add_mul_ediv v.x p
  have hy := Int.emod_add_mul_ediv v.y p
  have hz := Int.emod_add_mul_ediv v.z p
  apply V.fields <;> simp only [M.mulVec, V.res, V.div, V.add, V.scale]
  · linear_combination -m.c₁.x*hx-m.c₂.x*hy-m.c₃.x*hz
  · linear_combination -m.c₁.y*hx-m.c₂.y*hy-m.c₃.y*hz
  · linear_combination -m.c₁.z*hx-m.c₂.z*hy-m.c₃.z*hz

theorem V.div_add_scale (a b : V) {p : ℤ} (hp : p ≠ 0) :
    (a.add (b.scale p)).div p = (a.div p).add b := by
  apply V.fields <;> exact Int.add_mul_ediv_left _ _ hp

theorem M.div_self {m : M} {v b u k : V} {p : ℤ} (hb : v.res p=b)
    (hp : p ≠ 0) (hr : m.rankOne p u k) :
    ∃ t : ℤ, t = k.dot (v.div p)%p ∧
      ((m.mulVec v).div p).res p =
        (((m.mulVec b).div p).add (u.scale t)).res p := by
  refine ⟨_,rfl,?_⟩
  rw [m.split v p, hb, V.div_add_scale _ _ hp]
  exact V.add_res rfl ((M.rank_apply hr).trans (V.scale_res rfl (Int.emod_emod _ _).symm))

def shapes : Array V := #[⟨1,1,7⟩, ⟨1,3,13⟩, ⟨1,5,5⟩, ⟨1,9,15⟩, ⟨1,11,11⟩, ⟨3,3,15⟩, ⟨3,5,9⟩, ⟨3,7,11⟩, ⟨5,7,13⟩, ⟨5,11,15⟩, ⟨7,7,9⟩, ⟨7,15,15⟩, ⟨9,9,9⟩, ⟨9,11,13⟩, ⟨13,13,15⟩]

structure Recipe where
  target : ℕ
  mat : M
  line : V
  factors : V
deriving Inhabited

def recipes3 : Array (List Recipe) := #[
  [⟨2, ⟨⟨(-2),(-1),2⟩, ⟨(-2),2,(-1)⟩, ⟨1,2,2⟩⟩, ⟨(-2),(-1),2⟩, ⟨1,1,1⟩⟩, ⟨8, ⟨⟨(-2),1,(-2)⟩, ⟨(-1),2,2⟩, ⟨(-2),(-2),1⟩⟩, ⟨(-2),1,(-2)⟩, ⟨1,2,1⟩⟩, ⟨8, ⟨⟨(-1),2,2⟩, ⟨(-2),1,(-2)⟩, ⟨(-2),(-2),1⟩⟩, ⟨(-1),2,2⟩, ⟨1,2,2⟩⟩, ⟨11, ⟨⟨(-2),1,(-2)⟩, ⟨(-2),(-2),1⟩, ⟨(-1),2,2⟩⟩, ⟨(-2),1,(-2)⟩, ⟨1,1,2⟩⟩],
  [⟨7, ⟨⟨2,(-2),1⟩, ⟨(-2),(-1),2⟩, ⟨1,2,2⟩⟩, ⟨2,(-2),1⟩, ⟨1,2,2⟩⟩, ⟨9, ⟨⟨2,(-2),1⟩, ⟨(-2),(-1),2⟩, ⟨(-1),(-2),(-2)⟩⟩, ⟨2,(-2),1⟩, ⟨1,2,1⟩⟩, ⟨10, ⟨⟨1,2,(-2)⟩, ⟨(-2),2,1⟩, ⟨2,1,2⟩⟩, ⟨1,2,(-2)⟩, ⟨1,1,2⟩⟩, ⟨13, ⟨⟨2,1,(-2)⟩, ⟨2,(-2),1⟩, ⟨(-1),(-2),(-2)⟩⟩, ⟨2,1,(-2)⟩, ⟨1,1,1⟩⟩],
  [⟨0, ⟨⟨(-2),(-2),1⟩, ⟨(-1),2,2⟩, ⟨2,(-1),2⟩⟩, ⟨(-2),(-2),1⟩, ⟨1,2,2⟩⟩, ⟨9, ⟨⟨(-2),1,(-2)⟩, ⟨(-2),(-2),1⟩, ⟨(-1),2,2⟩⟩, ⟨(-2),1,(-2)⟩, ⟨1,1,2⟩⟩, ⟨9, ⟨⟨(-2),1,(-2)⟩, ⟨(-1),2,2⟩, ⟨(-2),(-2),1⟩⟩, ⟨(-2),1,(-2)⟩, ⟨1,2,1⟩⟩, ⟨14, ⟨⟨2,2,1⟩, ⟨(-1),2,(-2)⟩, ⟨2,(-1),(-2)⟩⟩, ⟨2,2,1⟩, ⟨1,1,1⟩⟩],
  [⟨3, ⟨⟨2,2,1⟩, ⟨2,(-1),(-2)⟩, ⟨1,(-2),2⟩⟩, ⟨2,2,1⟩, ⟨1,1,2⟩⟩, ⟨6, ⟨⟨(-2),(-1),(-2)⟩, ⟨1,2,(-2)⟩, ⟨(-2),2,1⟩⟩, ⟨(-2),(-1),(-2)⟩, ⟨1,1,1⟩⟩, ⟨7, ⟨⟨2,1,2⟩, ⟨1,2,(-2)⟩, ⟨2,(-2),(-1)⟩⟩, ⟨2,1,2⟩, ⟨1,2,1⟩⟩, ⟨9, ⟨⟨(-1),(-2),2⟩, ⟨(-2),2,1⟩, ⟨(-2),(-1),(-2)⟩⟩, ⟨(-1),(-2),2⟩, ⟨1,2,2⟩⟩],
  [⟨4, ⟨⟨2,1,2⟩, ⟨1,2,(-2)⟩, ⟨2,(-2),(-1)⟩⟩, ⟨2,1,2⟩, ⟨1,2,1⟩⟩, ⟨4, ⟨⟨2,1,2⟩, ⟨2,(-2),(-1)⟩, ⟨1,2,(-2)⟩⟩, ⟨2,1,2⟩, ⟨1,1,2⟩⟩, ⟨5, ⟨⟨(-2),(-2),1⟩, ⟨(-1),2,2⟩, ⟨2,(-1),2⟩⟩, ⟨(-2),(-2),1⟩, ⟨1,2,2⟩⟩, ⟨11, ⟨⟨1,2,2⟩, ⟨(-2),(-1),2⟩, ⟨(-2),2,(-1)⟩⟩, ⟨1,2,2⟩, ⟨1,1,1⟩⟩],
  [⟨4, ⟨⟨(-2),(-1),2⟩, ⟨(-2),2,(-1)⟩, ⟨1,2,2⟩⟩, ⟨(-2),(-1),2⟩, ⟨1,1,1⟩⟩, ⟨8, ⟨⟨(-2),(-1),2⟩, ⟨2,(-2),1⟩, ⟨1,2,2⟩⟩, ⟨(-2),(-1),2⟩, ⟨1,2,1⟩⟩, ⟨8, ⟨⟨2,(-2),1⟩, ⟨(-2),(-1),2⟩, ⟨1,2,2⟩⟩, ⟨2,(-2),1⟩, ⟨1,2,2⟩⟩, ⟨12, ⟨⟨1,(-2),2⟩, ⟨(-2),1,2⟩, ⟨2,2,1⟩⟩, ⟨1,(-2),2⟩, ⟨1,1,2⟩⟩],
  [],
  [],
  [],
  [⟨1, ⟨⟨2,(-2),(-1)⟩, ⟨(-2),(-1),(-2)⟩, ⟨1,2,(-2)⟩⟩, ⟨2,(-2),(-1)⟩, ⟨1,2,2⟩⟩, ⟨2, ⟨⟨(-2),(-1),(-2)⟩, ⟨1,2,(-2)⟩, ⟨(-2),2,1⟩⟩, ⟨(-2),(-1),(-2)⟩, ⟨1,1,1⟩⟩, ⟨3, ⟨⟨(-1),(-2),(-2)⟩, ⟨(-2),2,(-1)⟩, ⟨2,1,(-2)⟩⟩, ⟨(-1),(-2),(-2)⟩, ⟨1,2,1⟩⟩, ⟨9, ⟨⟨2,2,1⟩, ⟨2,(-1),(-2)⟩, ⟨1,(-2),2⟩⟩, ⟨2,2,1⟩, ⟨1,1,2⟩⟩],
  [⟨1, ⟨⟨1,(-2),2⟩, ⟨2,2,1⟩, ⟨(-2),1,2⟩⟩, ⟨1,(-2),2⟩, ⟨1,2,1⟩⟩, ⟨1, ⟨⟨2,2,1⟩, ⟨1,(-2),2⟩, ⟨(-2),1,2⟩⟩, ⟨2,2,1⟩, ⟨1,2,2⟩⟩, ⟨10, ⟨⟨(-1),2,(-2)⟩, ⟨2,(-1),(-2)⟩, ⟨(-2),(-2),(-1)⟩⟩, ⟨(-1),2,(-2)⟩, ⟨1,1,2⟩⟩, ⟨14, ⟨⟨1,(-2),(-2)⟩, ⟨(-2),1,(-2)⟩, ⟨(-2),(-2),1⟩⟩, ⟨1,(-2),(-2)⟩, ⟨1,1,1⟩⟩],
  [⟨0, ⟨⟨(-2),(-2),(-1)⟩, ⟨1,(-2),2⟩, ⟨(-2),1,2⟩⟩, ⟨(-2),(-2),(-1)⟩, ⟨1,1,1⟩⟩, ⟨4, ⟨⟨1,(-2),(-2)⟩, ⟨2,(-1),2⟩, ⟨2,2,(-1)⟩⟩, ⟨1,(-2),(-2)⟩, ⟨1,2,2⟩⟩, ⟨13, ⟨⟨2,2,1⟩, ⟨1,(-2),2⟩, ⟨2,(-1),(-2)⟩⟩, ⟨2,2,1⟩, ⟨1,2,1⟩⟩, ⟨13, ⟨⟨2,2,1⟩, ⟨2,(-1),(-2)⟩, ⟨1,(-2),2⟩⟩, ⟨2,2,1⟩, ⟨1,1,2⟩⟩],
  [⟨5, ⟨⟨1,(-2),2⟩, ⟨(-2),1,2⟩, ⟨2,2,1⟩⟩, ⟨1,(-2),2⟩, ⟨1,1,2⟩⟩, ⟨5, ⟨⟨1,(-2),2⟩, ⟨2,2,1⟩, ⟨(-2),1,2⟩⟩, ⟨1,(-2),2⟩, ⟨1,2,1⟩⟩, ⟨5, ⟨⟨2,2,1⟩, ⟨1,(-2),2⟩, ⟨(-2),1,2⟩⟩, ⟨2,2,1⟩, ⟨1,2,2⟩⟩, ⟨12, ⟨⟨(-1),2,2⟩, ⟨2,(-1),2⟩, ⟨2,2,(-1)⟩⟩, ⟨(-1),2,2⟩, ⟨1,1,1⟩⟩],
  [],
  [⟨2, ⟨⟨2,(-1),2⟩, ⟨2,2,(-1)⟩, ⟨1,(-2),(-2)⟩⟩, ⟨2,(-1),2⟩, ⟨1,1,2⟩⟩, ⟨6, ⟨⟨1,(-2),(-2)⟩, ⟨2,2,(-1)⟩, ⟨(-2),1,(-2)⟩⟩, ⟨1,(-2),(-2)⟩, ⟨1,2,1⟩⟩, ⟨6, ⟨⟨2,2,(-1)⟩, ⟨1,(-2),(-2)⟩, ⟨(-2),1,(-2)⟩⟩, ⟨2,2,(-1)⟩, ⟨1,2,2⟩⟩, ⟨10, ⟨⟨1,(-2),(-2)⟩, ⟨(-2),1,(-2)⟩, ⟨(-2),(-2),1⟩⟩, ⟨1,(-2),(-2)⟩, ⟨1,1,1⟩⟩],
]

def recipes5 : Array (List Recipe) := #[
  [⟨1, ⟨⟨0,4,(-3)⟩, ⟨5,0,0⟩, ⟨0,(-3),(-4)⟩⟩, ⟨0,4,(-3)⟩, ⟨1,0,3⟩⟩, ⟨1, ⟨⟨5,0,0⟩, ⟨0,4,(-3)⟩, ⟨0,(-3),(-4)⟩⟩, ⟨0,4,(-3)⟩, ⟨0,1,3⟩⟩, ⟨2, ⟨⟨0,(-3),4⟩, ⟨5,0,0⟩, ⟨0,4,3⟩⟩, ⟨0,(-3),4⟩, ⟨1,0,2⟩⟩, ⟨2, ⟨⟨5,0,0⟩, ⟨0,(-3),4⟩, ⟨0,4,3⟩⟩, ⟨0,(-3),4⟩, ⟨0,1,2⟩⟩, ⟨8, ⟨⟨(-4),0,(-3)⟩, ⟨(-3),0,4⟩, ⟨0,5,0⟩⟩, ⟨(-4),0,(-3)⟩, ⟨1,2,0⟩⟩, ⟨8, ⟨⟨(-3),0,4⟩, ⟨(-4),0,(-3)⟩, ⟨0,5,0⟩⟩, ⟨(-3),0,4⟩, ⟨1,3,0⟩⟩],
  [⟨0, ⟨⟨5,0,0⟩, ⟨0,4,(-3)⟩, ⟨0,(-3),(-4)⟩⟩, ⟨0,4,(-3)⟩, ⟨0,1,3⟩⟩, ⟨1, ⟨⟨(-4),3,0⟩, ⟨3,4,0⟩, ⟨0,0,5⟩⟩, ⟨(-4),3,0⟩, ⟨1,3,0⟩⟩, ⟨3, ⟨⟨5,0,0⟩, ⟨0,(-4),(-3)⟩, ⟨0,(-3),4⟩⟩, ⟨0,(-4),(-3)⟩, ⟨0,1,2⟩⟩, ⟨5, ⟨⟨3,0,4⟩, ⟨0,5,0⟩, ⟨(-4),0,3⟩⟩, ⟨3,0,4⟩, ⟨1,0,2⟩⟩, ⟨7, ⟨⟨0,(-4),3⟩, ⟨5,0,0⟩, ⟨0,3,4⟩⟩, ⟨0,(-4),3⟩, ⟨1,0,3⟩⟩, ⟨13, ⟨⟨4,3,0⟩, ⟨3,(-4),0⟩, ⟨0,0,5⟩⟩, ⟨4,3,0⟩, ⟨1,2,0⟩⟩],
  [⟨0, ⟨⟨5,0,0⟩, ⟨0,(-3),4⟩, ⟨0,4,3⟩⟩, ⟨0,(-3),4⟩, ⟨0,1,2⟩⟩, ⟨0, ⟨⟨5,0,0⟩, ⟨0,4,3⟩, ⟨0,(-3),4⟩⟩, ⟨0,4,3⟩, ⟨0,1,3⟩⟩, ⟨6, ⟨⟨3,0,(-4)⟩, ⟨(-4),0,(-3)⟩, ⟨0,5,0⟩⟩, ⟨3,0,(-4)⟩, ⟨1,2,0⟩⟩, ⟨6, ⟨⟨3,0,(-4)⟩, ⟨0,5,0⟩, ⟨(-4),0,(-3)⟩⟩, ⟨3,0,(-4)⟩, ⟨1,0,2⟩⟩, ⟨9, ⟨⟨0,3,(-4)⟩, ⟨0,4,3⟩, ⟨5,0,0⟩⟩, ⟨0,3,(-4)⟩, ⟨1,3,0⟩⟩, ⟨9, ⟨⟨0,3,(-4)⟩, ⟨5,0,0⟩, ⟨0,4,3⟩⟩, ⟨0,3,(-4)⟩, ⟨1,0,3⟩⟩],
  [⟨1, ⟨⟨5,0,0⟩, ⟨0,(-4),(-3)⟩, ⟨0,(-3),4⟩⟩, ⟨0,(-4),(-3)⟩, ⟨0,1,2⟩⟩, ⟨4, ⟨⟨5,0,0⟩, ⟨0,3,4⟩, ⟨0,4,(-3)⟩⟩, ⟨0,3,4⟩, ⟨0,1,3⟩⟩, ⟨6, ⟨⟨(-4),(-3),0⟩, ⟨0,0,5⟩, ⟨(-3),4,0⟩⟩, ⟨(-4),(-3),0⟩, ⟨1,0,2⟩⟩, ⟨9, ⟨⟨(-3),(-4),0⟩, ⟨(-4),3,0⟩, ⟨0,0,5⟩⟩, ⟨(-3),(-4),0⟩, ⟨1,3,0⟩⟩, ⟨13, ⟨⟨0,4,(-3)⟩, ⟨5,0,0⟩, ⟨0,(-3),(-4)⟩⟩, ⟨0,4,(-3)⟩, ⟨1,0,3⟩⟩, ⟨14, ⟨⟨(-3),(-4),0⟩, ⟨4,(-3),0⟩, ⟨0,0,5⟩⟩, ⟨(-3),(-4),0⟩, ⟨1,2,0⟩⟩],
  [⟨3, ⟨⟨5,0,0⟩, ⟨0,3,4⟩, ⟨0,4,(-3)⟩⟩, ⟨0,3,4⟩, ⟨0,1,3⟩⟩, ⟨3, ⟨⟨5,0,0⟩, ⟨0,4,(-3)⟩, ⟨0,3,4⟩⟩, ⟨0,4,(-3)⟩, ⟨0,1,2⟩⟩, ⟨4, ⟨⟨4,3,0⟩, ⟨0,0,5⟩, ⟨3,(-4),0⟩⟩, ⟨4,3,0⟩, ⟨1,0,2⟩⟩, ⟨4, ⟨⟨4,3,0⟩, ⟨3,(-4),0⟩, ⟨0,0,5⟩⟩, ⟨4,3,0⟩, ⟨1,2,0⟩⟩, ⟨7, ⟨⟨3,4,0⟩, ⟨0,0,5⟩, ⟨4,(-3),0⟩⟩, ⟨3,4,0⟩, ⟨1,0,3⟩⟩, ⟨7, ⟨⟨3,4,0⟩, ⟨4,(-3),0⟩, ⟨0,0,5⟩⟩, ⟨3,4,0⟩, ⟨1,3,0⟩⟩],
  [⟨1, ⟨⟨0,5,0⟩, ⟨3,0,(-4)⟩, ⟨4,0,3⟩⟩, ⟨3,0,(-4)⟩, ⟨0,1,3⟩⟩, ⟨1, ⟨⟨3,0,(-4)⟩, ⟨0,5,0⟩, ⟨4,0,3⟩⟩, ⟨3,0,(-4)⟩, ⟨1,0,3⟩⟩, ⟨6, ⟨⟨0,4,3⟩, ⟨5,0,0⟩, ⟨0,3,(-4)⟩⟩, ⟨0,4,3⟩, ⟨1,0,2⟩⟩, ⟨6, ⟨⟨5,0,0⟩, ⟨0,4,3⟩, ⟨0,3,(-4)⟩⟩, ⟨0,4,3⟩, ⟨0,1,2⟩⟩, ⟨11, ⟨⟨(-3),(-4),0⟩, ⟨4,(-3),0⟩, ⟨0,0,5⟩⟩, ⟨(-3),(-4),0⟩, ⟨1,2,0⟩⟩, ⟨11, ⟨⟨4,(-3),0⟩, ⟨(-3),(-4),0⟩, ⟨0,0,5⟩⟩, ⟨4,(-3),0⟩, ⟨1,3,0⟩⟩],
  [],
  [],
  [],
  [⟨2, ⟨⟨0,5,0⟩, ⟨3,0,4⟩, ⟨(-4),0,3⟩⟩, ⟨3,0,4⟩, ⟨0,1,2⟩⟩, ⟨3, ⟨⟨(-3),(-4),0⟩, ⟨(-4),3,0⟩, ⟨0,0,5⟩⟩, ⟨(-3),(-4),0⟩, ⟨1,3,0⟩⟩, ⟨8, ⟨⟨5,0,0⟩, ⟨0,(-3),(-4)⟩, ⟨0,(-4),3⟩⟩, ⟨0,(-3),(-4)⟩, ⟨0,1,3⟩⟩, ⟨9, ⟨⟨(-4),0,3⟩, ⟨0,5,0⟩, ⟨3,0,4⟩⟩, ⟨(-4),0,3⟩, ⟨1,0,3⟩⟩, ⟨11, ⟨⟨3,(-4),0⟩, ⟨(-4),(-3),0⟩, ⟨0,0,5⟩⟩, ⟨3,(-4),0⟩, ⟨1,2,0⟩⟩, ⟨13, ⟨⟨(-3),0,4⟩, ⟨0,5,0⟩, ⟨4,0,3⟩⟩, ⟨(-3),0,4⟩, ⟨1,0,2⟩⟩],
  [⟨6, ⟨⟨(-4),3,0⟩, ⟨(-3),(-4),0⟩, ⟨0,0,5⟩⟩, ⟨(-4),3,0⟩, ⟨1,2,0⟩⟩, ⟨6, ⟨⟨(-3),(-4),0⟩, ⟨(-4),3,0⟩, ⟨0,0,5⟩⟩, ⟨(-3),(-4),0⟩, ⟨1,3,0⟩⟩, ⟨7, ⟨⟨(-3),0,4⟩, ⟨0,5,0⟩, ⟨4,0,3⟩⟩, ⟨(-3),0,4⟩, ⟨1,0,2⟩⟩, ⟨7, ⟨⟨0,5,0⟩, ⟨(-3),0,4⟩, ⟨4,0,3⟩⟩, ⟨(-3),0,4⟩, ⟨0,1,2⟩⟩, ⟨8, ⟨⟨0,5,0⟩, ⟨3,0,4⟩, ⟨4,0,(-3)⟩⟩, ⟨3,0,4⟩, ⟨0,1,3⟩⟩, ⟨8, ⟨⟨3,0,4⟩, ⟨0,5,0⟩, ⟨4,0,(-3)⟩⟩, ⟨3,0,4⟩, ⟨1,0,3⟩⟩],
  [⟨5, ⟨⟨(-3),4,0⟩, ⟨(-4),(-3),0⟩, ⟨0,0,5⟩⟩, ⟨(-3),4,0⟩, ⟨1,3,0⟩⟩, ⟨5, ⟨⟨(-3),4,0⟩, ⟨0,0,5⟩, ⟨(-4),(-3),0⟩⟩, ⟨(-3),4,0⟩, ⟨1,0,3⟩⟩, ⟨7, ⟨⟨0,5,0⟩, ⟨(-3),0,(-4)⟩, ⟨4,0,(-3)⟩⟩, ⟨(-3),0,(-4)⟩, ⟨0,1,2⟩⟩, ⟨7, ⟨⟨0,5,0⟩, ⟨4,0,(-3)⟩, ⟨(-3),0,(-4)⟩⟩, ⟨4,0,(-3)⟩, ⟨0,1,3⟩⟩, ⟨9, ⟨⟨3,(-4),0⟩, ⟨(-4),(-3),0⟩, ⟨0,0,5⟩⟩, ⟨3,(-4),0⟩, ⟨1,2,0⟩⟩, ⟨9, ⟨⟨3,(-4),0⟩, ⟨0,0,5⟩, ⟨(-4),(-3),0⟩⟩, ⟨3,(-4),0⟩, ⟨1,0,2⟩⟩],
  [⟨13, ⟨⟨0,(-4),(-3)⟩, ⟨0,3,(-4)⟩, ⟨5,0,0⟩⟩, ⟨0,(-4),(-3)⟩, ⟨1,3,0⟩⟩, ⟨13, ⟨⟨0,3,(-4)⟩, ⟨0,(-4),(-3)⟩, ⟨5,0,0⟩⟩, ⟨0,3,(-4)⟩, ⟨1,2,0⟩⟩, ⟨13, ⟨⟨0,(-4),(-3)⟩, ⟨5,0,0⟩, ⟨0,3,(-4)⟩⟩, ⟨0,(-4),(-3)⟩, ⟨1,0,3⟩⟩, ⟨13, ⟨⟨0,3,(-4)⟩, ⟨5,0,0⟩, ⟨0,(-4),(-3)⟩⟩, ⟨0,3,(-4)⟩, ⟨1,0,2⟩⟩, ⟨13, ⟨⟨5,0,0⟩, ⟨0,(-4),(-3)⟩, ⟨0,3,(-4)⟩⟩, ⟨0,(-4),(-3)⟩, ⟨0,1,3⟩⟩, ⟨13, ⟨⟨5,0,0⟩, ⟨0,3,(-4)⟩, ⟨0,(-4),(-3)⟩⟩, ⟨0,3,(-4)⟩, ⟨0,1,2⟩⟩],
  [],
  [⟨3, ⟨⟨(-4),(-3),0⟩, ⟨(-3),4,0⟩, ⟨0,0,5⟩⟩, ⟨(-4),(-3),0⟩, ⟨1,2,0⟩⟩, ⟨3, ⟨⟨(-3),4,0⟩, ⟨(-4),(-3),0⟩, ⟨0,0,5⟩⟩, ⟨(-3),4,0⟩, ⟨1,3,0⟩⟩, ⟨8, ⟨⟨(-4),3,0⟩, ⟨0,0,5⟩, ⟨3,4,0⟩⟩, ⟨(-4),3,0⟩, ⟨1,0,3⟩⟩, ⟨8, ⟨⟨0,0,5⟩, ⟨(-4),3,0⟩, ⟨3,4,0⟩⟩, ⟨(-4),3,0⟩, ⟨0,1,3⟩⟩, ⟨14, ⟨⟨0,4,3⟩, ⟨5,0,0⟩, ⟨0,3,(-4)⟩⟩, ⟨0,4,3⟩, ⟨1,0,2⟩⟩, ⟨14, ⟨⟨5,0,0⟩, ⟨0,4,3⟩, ⟨0,3,(-4)⟩⟩, ⟨0,4,3⟩, ⟨0,1,2⟩⟩],
]

def recipes7 : Array (List Recipe) := #[
  [⟨1, ⟨⟨(-6),2,3⟩, ⟨2,(-3),6⟩, ⟨(-3),(-6),(-2)⟩⟩, ⟨(-6),2,3⟩, ⟨1,2,4⟩⟩, ⟨1, ⟨⟨2,(-3),6⟩, ⟨(-6),2,3⟩, ⟨(-3),(-6),(-2)⟩⟩, ⟨2,(-3),6⟩, ⟨1,4,2⟩⟩, ⟨7, ⟨⟨(-3),(-2),(-6)⟩, ⟨6,(-3),(-2)⟩, ⟨(-2),(-6),3⟩⟩, ⟨(-3),(-2),(-6)⟩, ⟨1,5,3⟩⟩, ⟨7, ⟨⟨6,(-3),(-2)⟩, ⟨(-3),(-2),(-6)⟩, ⟨(-2),(-6),3⟩⟩, ⟨6,(-3),(-2)⟩, ⟨1,3,2⟩⟩, ⟨8, ⟨⟨(-6),(-3),2⟩, ⟨(-2),6,3⟩, ⟨(-3),2,(-6)⟩⟩, ⟨(-6),(-3),2⟩, ⟨1,5,4⟩⟩, ⟨8, ⟨⟨(-2),6,3⟩, ⟨(-6),(-3),2⟩, ⟨(-3),2,(-6)⟩⟩, ⟨(-2),6,3⟩, ⟨1,3,5⟩⟩, ⟨11, ⟨⟨(-6),(-3),2⟩, ⟨2,(-6),(-3)⟩, ⟨3,(-2),6⟩⟩, ⟨(-6),(-3),2⟩, ⟨1,2,3⟩⟩, ⟨11, ⟨⟨2,(-3),(-6)⟩, ⟨(-6),2,(-3)⟩, ⟨3,6,(-2)⟩⟩, ⟨2,(-3),(-6)⟩, ⟨1,4,5⟩⟩],
  [⟨0, ⟨⟨2,(-6),(-3)⟩, ⟨(-3),2,(-6)⟩, ⟨6,3,(-2)⟩⟩, ⟨2,(-6),(-3)⟩, ⟨1,2,3⟩⟩, ⟨1, ⟨⟨(-2),(-3),(-6)⟩, ⟨(-3),6,(-2)⟩, ⟨(-6),(-2),3⟩⟩, ⟨(-2),(-3),(-6)⟩, ⟨1,5,3⟩⟩, ⟨1, ⟨⟨6,(-2),3⟩, ⟨(-2),3,6⟩, ⟨3,6,(-2)⟩⟩, ⟨6,(-2),3⟩, ⟨1,2,4⟩⟩, ⟨5, ⟨⟨(-3),6,2⟩, ⟨2,3,(-6)⟩, ⟨(-6),(-2),(-3)⟩⟩, ⟨(-3),6,2⟩, ⟨1,4,2⟩⟩, ⟨9, ⟨⟨(-2),(-6),(-3)⟩, ⟨(-3),(-2),6⟩, ⟨6,(-3),2⟩⟩, ⟨(-2),(-6),(-3)⟩, ⟨1,5,4⟩⟩, ⟨9, ⟨⟨6,2,(-3)⟩, ⟨(-3),6,(-2)⟩, ⟨(-2),(-3),(-6)⟩⟩, ⟨6,2,(-3)⟩, ⟨1,3,2⟩⟩, ⟨11, ⟨⟨(-3),6,(-2)⟩, ⟨2,3,6⟩, ⟨6,2,(-3)⟩⟩, ⟨(-3),6,(-2)⟩, ⟨1,4,5⟩⟩, ⟨14, ⟨⟨3,2,(-6)⟩, ⟨2,6,3⟩, ⟨(-6),3,(-2)⟩⟩, ⟨3,2,(-6)⟩, ⟨1,3,5⟩⟩],
  [⟨5, ⟨⟨(-6),2,(-3)⟩, ⟨(-3),(-6),2⟩, ⟨2,(-3),(-6)⟩⟩, ⟨(-6),2,(-3)⟩, ⟨1,4,2⟩⟩, ⟨5, ⟨⟨2,(-6),(-3)⟩, ⟨(-3),2,(-6)⟩, ⟨(-6),(-3),2⟩⟩, ⟨2,(-6),(-3)⟩, ⟨1,2,4⟩⟩, ⟨7, ⟨⟨(-3),2,6⟩, ⟨(-6),(-3),(-2)⟩, ⟨(-2),6,(-3)⟩⟩, ⟨(-3),2,6⟩, ⟨1,2,3⟩⟩, ⟨7, ⟨⟨(-3),2,6⟩, ⟨(-2),6,(-3)⟩, ⟨(-6),(-3),(-2)⟩⟩, ⟨(-3),2,6⟩, ⟨1,3,2⟩⟩, ⟨10, ⟨⟨(-3),(-2),(-6)⟩, ⟨(-2),(-6),3⟩, ⟨6,(-3),(-2)⟩⟩, ⟨(-3),(-2),(-6)⟩, ⟨1,3,5⟩⟩, ⟨10, ⟨⟨(-3),(-2),(-6)⟩, ⟨6,(-3),(-2)⟩, ⟨(-2),(-6),3⟩⟩, ⟨(-3),(-2),(-6)⟩, ⟨1,5,3⟩⟩, ⟨13, ⟨⟨6,(-2),3⟩, ⟨2,(-3),(-6)⟩, ⟨3,6,(-2)⟩⟩, ⟨6,(-2),3⟩, ⟨1,5,4⟩⟩, ⟨13, ⟨⟨6,(-2),3⟩, ⟨3,6,(-2)⟩, ⟨2,(-3),(-6)⟩⟩, ⟨6,(-2),3⟩, ⟨1,4,5⟩⟩],
  [⟨3, ⟨⟨(-2),6,(-3)⟩, ⟨6,3,2⟩, ⟨(-3),2,6⟩⟩, ⟨(-2),6,(-3)⟩, ⟨1,4,5⟩⟩, ⟨3, ⟨⟨6,(-2),(-3)⟩, ⟨(-2),3,(-6)⟩, ⟨(-3),(-6),(-2)⟩⟩, ⟨6,(-2),(-3)⟩, ⟨1,2,3⟩⟩, ⟨5, ⟨⟨(-3),(-6),(-2)⟩, ⟨6,(-2),(-3)⟩, ⟨(-2),3,(-6)⟩⟩, ⟨(-3),(-6),(-2)⟩, ⟨1,5,3⟩⟩, ⟨6, ⟨⟨(-3),6,2⟩, ⟨2,3,(-6)⟩, ⟨(-6),(-2),(-3)⟩⟩, ⟨(-3),6,2⟩, ⟨1,4,2⟩⟩, ⟨7, ⟨⟨(-2),(-3),6⟩, ⟨(-6),(-2),(-3)⟩, ⟨3,(-6),(-2)⟩⟩, ⟨(-2),(-3),6⟩, ⟨1,3,2⟩⟩, ⟨8, ⟨⟨2,(-3),(-6)⟩, ⟨3,6,(-2)⟩, ⟨(-6),2,(-3)⟩⟩, ⟨2,(-3),(-6)⟩, ⟨1,5,4⟩⟩, ⟨13, ⟨⟨(-6),2,3⟩, ⟨2,(-3),6⟩, ⟨(-3),(-6),(-2)⟩⟩, ⟨(-6),2,3⟩, ⟨1,2,4⟩⟩, ⟨14, ⟨⟨3,(-2),6⟩, ⟨2,(-6),(-3)⟩, ⟨(-6),(-3),2⟩⟩, ⟨3,(-2),6⟩, ⟨1,3,5⟩⟩],
  [⟨6, ⟨⟨(-3),(-6),(-2)⟩, ⟨2,(-3),6⟩, ⟨6,(-2),(-3)⟩⟩, ⟨(-3),(-6),(-2)⟩, ⟨1,4,5⟩⟩, ⟨6, ⟨⟨(-3),(-6),(-2)⟩, ⟨6,(-2),(-3)⟩, ⟨2,(-3),6⟩⟩, ⟨(-3),(-6),(-2)⟩, ⟨1,5,4⟩⟩, ⟨8, ⟨⟨2,(-6),3⟩, ⟨(-3),2,6⟩, ⟨6,3,2⟩⟩, ⟨2,(-6),3⟩, ⟨1,2,3⟩⟩, ⟨8, ⟨⟨2,(-6),3⟩, ⟨6,3,2⟩, ⟨(-3),2,6⟩⟩, ⟨2,(-6),3⟩, ⟨1,3,2⟩⟩, ⟨10, ⟨⟨(-3),6,2⟩, ⟨(-6),(-2),(-3)⟩, ⟨2,3,(-6)⟩⟩, ⟨(-3),6,2⟩, ⟨1,2,4⟩⟩, ⟨10, ⟨⟨(-3),6,2⟩, ⟨2,3,(-6)⟩, ⟨(-6),(-2),(-3)⟩⟩, ⟨(-3),6,2⟩, ⟨1,4,2⟩⟩, ⟨14, ⟨⟨(-2),6,(-3)⟩, ⟨(-3),2,6⟩, ⟨(-6),(-3),(-2)⟩⟩, ⟨(-2),6,(-3)⟩, ⟨1,5,3⟩⟩, ⟨14, ⟨⟨6,(-2),(-3)⟩, ⟨(-3),(-6),(-2)⟩, ⟨2,(-3),6⟩⟩, ⟨6,(-2),(-3)⟩, ⟨1,3,5⟩⟩],
  [⟨1, ⟨⟨(-3),2,(-6)⟩, ⟨6,3,(-2)⟩, ⟨2,(-6),(-3)⟩⟩, ⟨(-3),2,(-6)⟩, ⟨1,5,4⟩⟩, ⟨1, ⟨⟨6,3,(-2)⟩, ⟨(-3),2,(-6)⟩, ⟨2,(-6),(-3)⟩⟩, ⟨6,3,(-2)⟩, ⟨1,3,5⟩⟩, ⟨2, ⟨⟨(-6),(-3),2⟩, ⟨2,(-6),(-3)⟩, ⟨(-3),2,(-6)⟩⟩, ⟨(-6),(-3),2⟩, ⟨1,2,4⟩⟩, ⟨2, ⟨⟨2,(-3),(-6)⟩, ⟨(-6),2,(-3)⟩, ⟨(-3),(-6),2⟩⟩, ⟨2,(-3),(-6)⟩, ⟨1,4,2⟩⟩, ⟨3, ⟨⟨(-6),(-2),3⟩, ⟨(-3),6,(-2)⟩, ⟨(-2),(-3),(-6)⟩⟩, ⟨(-6),(-2),3⟩, ⟨1,4,5⟩⟩, ⟨3, ⟨⟨(-3),6,(-2)⟩, ⟨(-6),(-2),3⟩, ⟨(-2),(-3),(-6)⟩⟩, ⟨(-3),6,(-2)⟩, ⟨1,2,3⟩⟩, ⟨5, ⟨⟨(-6),(-2),3⟩, ⟨3,(-6),2⟩, ⟨2,3,6⟩⟩, ⟨(-6),(-2),3⟩, ⟨1,3,2⟩⟩, ⟨5, ⟨⟨3,(-6),2⟩, ⟨(-6),(-2),3⟩, ⟨2,3,6⟩⟩, ⟨3,(-6),2⟩, ⟨1,5,3⟩⟩],
  [],
  [],
  [],
  [⟨1, ⟨⟨(-2),(-3),6⟩, ⟨(-6),(-2),(-3)⟩, ⟨(-3),6,2⟩⟩, ⟨(-2),(-3),6⟩, ⟨1,3,5⟩⟩, ⟨1, ⟨⟨6,(-3),(-2)⟩, ⟨2,6,(-3)⟩, ⟨(-3),(-2),(-6)⟩⟩, ⟨6,(-3),(-2)⟩, ⟨1,5,3⟩⟩, ⟨6, ⟨⟨2,(-6),3⟩, ⟨(-6),(-3),(-2)⟩, ⟨3,(-2),(-6)⟩⟩, ⟨2,(-6),3⟩, ⟨1,4,5⟩⟩, ⟨7, ⟨⟨6,(-2),(-3)⟩, ⟨(-2),3,(-6)⟩, ⟨3,6,2⟩⟩, ⟨6,(-2),(-3)⟩, ⟨1,2,4⟩⟩, ⟨8, ⟨⟨2,(-3),6⟩, ⟨(-3),(-6),(-2)⟩, ⟨6,(-2),(-3)⟩⟩, ⟨2,(-3),6⟩, ⟨1,2,3⟩⟩, ⟨10, ⟨⟨(-3),2,(-6)⟩, ⟨6,3,(-2)⟩, ⟨2,(-6),(-3)⟩⟩, ⟨(-3),2,(-6)⟩, ⟨1,5,4⟩⟩, ⟨12, ⟨⟨3,6,2⟩, ⟨2,(-3),6⟩, ⟨6,(-2),(-3)⟩⟩, ⟨3,6,2⟩, ⟨1,3,2⟩⟩, ⟨13, ⟨⟨(-6),(-3),2⟩, ⟨(-3),2,(-6)⟩, ⟨2,(-6),(-3)⟩⟩, ⟨(-6),(-3),2⟩, ⟨1,4,2⟩⟩],
  [⟨2, ⟨⟨(-3),6,(-2)⟩, ⟨(-2),(-3),(-6)⟩, ⟨(-6),(-2),3⟩⟩, ⟨(-3),6,(-2)⟩, ⟨1,3,2⟩⟩, ⟨2, ⟨⟨(-2),(-3),(-6)⟩, ⟨(-3),6,(-2)⟩, ⟨(-6),(-2),3⟩⟩, ⟨(-2),(-3),(-6)⟩, ⟨1,5,3⟩⟩, ⟨4, ⟨⟨(-3),2,(-6)⟩, ⟨6,3,(-2)⟩, ⟨2,(-6),(-3)⟩⟩, ⟨(-3),2,(-6)⟩, ⟨1,5,4⟩⟩, ⟨4, ⟨⟨6,3,(-2)⟩, ⟨(-3),2,(-6)⟩, ⟨2,(-6),(-3)⟩⟩, ⟨6,3,(-2)⟩, ⟨1,3,5⟩⟩, ⟨9, ⟨⟨(-3),6,2⟩, ⟨2,3,(-6)⟩, ⟨(-6),(-2),(-3)⟩⟩, ⟨(-3),6,2⟩, ⟨1,4,2⟩⟩, ⟨9, ⟨⟨2,3,(-6)⟩, ⟨(-3),6,2⟩, ⟨(-6),(-2),(-3)⟩⟩, ⟨2,3,(-6)⟩, ⟨1,2,4⟩⟩, ⟨10, ⟨⟨3,6,2⟩, ⟨(-2),3,(-6)⟩, ⟨(-6),2,3⟩⟩, ⟨3,6,2⟩, ⟨1,4,5⟩⟩, ⟨10, ⟨⟨3,(-2),(-6)⟩, ⟨6,3,2⟩, ⟨2,(-6),3⟩⟩, ⟨3,(-2),(-6)⟩, ⟨1,2,3⟩⟩],
  [⟨0, ⟨⟨(-6),2,3⟩, ⟨(-3),(-6),(-2)⟩, ⟨2,(-3),6⟩⟩, ⟨(-6),2,3⟩, ⟨1,4,2⟩⟩, ⟨0, ⟨⟨2,(-6),3⟩, ⟨(-3),2,6⟩, ⟨(-6),(-3),(-2)⟩⟩, ⟨2,(-6),3⟩, ⟨1,2,4⟩⟩, ⟨1, ⟨⟨(-3),2,6⟩, ⟨(-2),6,(-3)⟩, ⟨6,3,2⟩⟩, ⟨(-3),2,6⟩, ⟨1,3,5⟩⟩, ⟨1, ⟨⟨(-3),2,6⟩, ⟨6,3,2⟩, ⟨(-2),6,(-3)⟩⟩, ⟨(-3),2,6⟩, ⟨1,5,3⟩⟩, ⟨6, ⟨⟨6,(-3),(-2)⟩, ⟨2,6,(-3)⟩, ⟨3,2,6⟩⟩, ⟨6,(-3),(-2)⟩, ⟨1,5,4⟩⟩, ⟨6, ⟨⟨6,(-3),(-2)⟩, ⟨3,2,6⟩, ⟨2,6,(-3)⟩⟩, ⟨6,(-3),(-2)⟩, ⟨1,4,5⟩⟩, ⟨13, ⟨⟨6,3,2⟩, ⟨(-3),2,6⟩, ⟨(-2),6,(-3)⟩⟩, ⟨6,3,2⟩, ⟨1,3,2⟩⟩, ⟨13, ⟨⟨6,3,2⟩, ⟨(-2),6,(-3)⟩, ⟨(-3),2,6⟩⟩, ⟨6,3,2⟩, ⟨1,2,3⟩⟩],
  [⟨9, ⟨⟨2,6,(-3)⟩, ⟨3,2,6⟩, ⟨6,(-3),(-2)⟩⟩, ⟨2,6,(-3)⟩, ⟨1,5,3⟩⟩, ⟨9, ⟨⟨2,6,(-3)⟩, ⟨6,(-3),(-2)⟩, ⟨3,2,6⟩⟩, ⟨2,6,(-3)⟩, ⟨1,3,5⟩⟩, ⟨9, ⟨⟨3,2,6⟩, ⟨2,6,(-3)⟩, ⟨6,(-3),(-2)⟩⟩, ⟨3,2,6⟩, ⟨1,3,2⟩⟩, ⟨9, ⟨⟨3,2,6⟩, ⟨6,(-3),(-2)⟩, ⟨2,6,(-3)⟩⟩, ⟨3,2,6⟩, ⟨1,2,3⟩⟩, ⟨9, ⟨⟨6,(-3),(-2)⟩, ⟨2,6,(-3)⟩, ⟨3,2,6⟩⟩, ⟨6,(-3),(-2)⟩, ⟨1,5,4⟩⟩, ⟨9, ⟨⟨6,(-3),(-2)⟩, ⟨3,2,6⟩, ⟨2,6,(-3)⟩⟩, ⟨6,(-3),(-2)⟩, ⟨1,4,5⟩⟩, ⟨12, ⟨⟨3,6,(-2)⟩, ⟨(-2),3,6⟩, ⟨6,(-2),3⟩⟩, ⟨3,6,(-2)⟩, ⟨1,4,2⟩⟩, ⟨12, ⟨⟨3,(-2),6⟩, ⟨6,3,(-2)⟩, ⟨(-2),6,3⟩⟩, ⟨3,(-2),6⟩, ⟨1,2,4⟩⟩],
  [],
  [⟨1, ⟨⟨2,6,3⟩, ⟨3,2,(-6)⟩, ⟨(-6),3,(-2)⟩⟩, ⟨2,6,3⟩, ⟨1,5,4⟩⟩, ⟨1, ⟨⟨3,2,(-6)⟩, ⟨2,6,3⟩, ⟨(-6),3,(-2)⟩⟩, ⟨3,2,(-6)⟩, ⟨1,3,5⟩⟩, ⟨3, ⟨⟨(-2),(-6),(-3)⟩, ⟨3,2,(-6)⟩, ⟨6,(-3),2⟩⟩, ⟨(-2),(-6),(-3)⟩, ⟨1,2,4⟩⟩, ⟨3, ⟨⟨3,2,(-6)⟩, ⟨(-2),(-6),(-3)⟩, ⟨6,(-3),2⟩⟩, ⟨3,2,(-6)⟩, ⟨1,4,2⟩⟩, ⟨4, ⟨⟨(-2),(-3),(-6)⟩, ⟨6,2,(-3)⟩, ⟨(-3),6,(-2)⟩⟩, ⟨(-2),(-3),(-6)⟩, ⟨1,4,5⟩⟩, ⟨4, ⟨⟨6,(-3),2⟩, ⟨(-2),(-6),(-3)⟩, ⟨(-3),(-2),6⟩⟩, ⟨6,(-3),2⟩, ⟨1,2,3⟩⟩, ⟨14, ⟨⟨2,6,(-3)⟩, ⟨3,2,6⟩, ⟨6,(-3),(-2)⟩⟩, ⟨2,6,(-3)⟩, ⟨1,5,3⟩⟩, ⟨14, ⟨⟨3,2,6⟩, ⟨2,6,(-3)⟩, ⟨6,(-3),(-2)⟩⟩, ⟨3,2,6⟩, ⟨1,3,2⟩⟩],
]

def bad1 : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0],
  #[0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0],
  #[0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0],
  #[],
  #[],
  #[],
  #[0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0, 0, 0, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0, 0, 0, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0x8084000180000000000000000000800200000000000000000180002100020000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0],
]

def bad2 : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8004200080080000000100000000000000000080000000100100002000020000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x8004200080080000000100000000000000000080000000100100002000020000020000000000000, 0, 0, 0x40000400000400000800800000000000100000080000000000010010000000000000400210000000000000, 0, 0, 0x40000400000400000800800000000000100000080000000000010010000000000000400210000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000400000400000800800000000000100000080000000000010010000000000000400210000000000000, 0, 0, 0x40000400000400000800800000000000100000080000000000010010000000000000400210000000000000, 0, 0, 0x8004200080080000000100000000000000000080000000100100002000020000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x8004200080080000000100000000000000000080000000100100002000020000020000000000000, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0],
  #[],
  #[],
  #[],
  #[0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0x400400000, 0, 0, 0x400400000, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0x42000408084600184890c00000520000900c20290000480610030912180002100020404230600428400c00, 0],
]

def bad3 : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4200000080000000000000000000000000000000000100000002000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x8004200080080000000100000000000000000080000000100100002000020000020000000000000, 0, 0, 0x40000400000000000000800000000000000000000000000000010000000000000000400200000000000000, 0, 0, 0x40000400000400000800800000000000100000080000000000010010000000000000400210000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400004200004080c00000420000800020010000400600030102000002000000404220400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400004200004080c00000420000800020010000400600030102000002000000404220400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000400000400000800800000000000100000080000000000010010000000000000400210000000000000, 0, 0, 0x40000400000000000000800000000000000000000000000000010000000000000000400200000000000000, 0, 0, 0x8004200080080000000100000000000000000080000000100100002000020000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x4200000080000000000000000000000000000000000100000002000000000020000000000000, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2000008084200184080000000100000100820280000080200000102180002100020004020200028000800, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0x80000000000000000100000000000000000080000000000000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000000000000000000020000000000200000002000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000000000000000000020000000000200000002000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000000000000100000000000000000080000000000000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0x2000008084200184080000000100000100820280000080200000102180002100020004020200028000800, 0, 0],
  #[],
  #[],
  #[],
  #[0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0x400400000, 0, 0, 0x400400000, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000008084400180810000000020000800c00210000400010000810180002100020000210400400400400, 0, 0, 0, 0, 0, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0x4000000000000000020000000000000000400000000000000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800000000000000000400000000000010000010000000100000000000000000000000, 0, 0, 0, 0, 0, 0, 0x80000000800000000000000000400000000000010000010000000100000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000020000000020000000400200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000020000000000000000400000000000000002000000000000000400400000, 0, 0x80000000800400000100000000400000000080010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0x40000008084400180810000000020000800c00210000400010000810180002100020000210400400400400, 0],
]

def bad4 : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4200000080000000000000000000000000000000000100000002000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x8004200080000000000100000000000000000080000000000100002000020000020000000000000, 0, 0, 0x40000400000000000000800000000000000000000000000000010000000000000000400200000000000000, 0, 0, 0x40000400000400000800000000000000100000080000000000000010000000000000400210000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000400004200000000000000420000800020010000400600000000000002000000400220400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000400004200000000000000420000800020010000400600000000000002000000400220400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000400000400000800000000000000100000080000000000000010000000000000400210000000000000, 0, 0, 0x40000400000000000000800000000000000000000000000000010000000000000000400200000000000000, 0, 0, 0x8004200080000000000100000000000000000080000000000100002000020000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x4200000080000000000000000000000000000000000100000002000000000020000000000000, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8084200180000000000000000000820200000000200000000180002100020000020200028000800, 0, 0, 0x4000000000800000020000000020000000400200010000000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0x80000000000000000100000000000000000080000000000000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000000000000400000000000010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000000000000000000020000000000200000002000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000000000000000000020000000000200000002000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000000000000400000000000010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000000000000100000000000000000080000000000000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0x4000000000800000020000000020000000400200010000000002000000000000000400400000, 0, 0, 0x8084200180000000000000000000820200000000200000000180002100020000020200028000800, 0, 0],
  #[],
  #[],
  #[],
  #[0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0x400400000, 0, 0, 0x400400000, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8084400180000000000000000000c00200000000010000000180002100020000010400400400400, 0, 0, 0, 0, 0, 0, 0x80000000000400000100000000400000000080010020000000000100000000000000028000000, 0, 0x4000000000000000020000000000000000400000000000000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000000000000020000000000200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800000000000000000400000000000010000010000000100000000000000000000000, 0, 0, 0, 0, 0, 0, 0x80000000800000000000000000400000000000010000010000000100000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000000000000020000000000200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000020000000000000000400000000000000002000000000000000400400000, 0, 0x80000000000400000100000000400000000080010020000000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0x8084400180000000000000000000c00200000000010000000180002100020000010400400400400, 0],
]

def bad5 : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000400000000000000000000000000000000000000, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0, 0, 0, 0, 0, 0, 0x400000000000000000000000000000000000000000000000000000000000000400000000000000000, 0x400000000000000000000400000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x42000400000000000000c00000400000000000000000000400030000000000000000404200000000000000, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4200000080000000000000000000000000000000000100000002000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x8004200080000000000100000000000000000080000000000100002000020000020000000000000, 0, 0, 0x40000400000000000000800000000000000000000000000000010000000000000000400200000000000000, 0, 0, 0x40000400000400000800000000000000100000080000000000000010000000000000400210000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000400004200000000000000420000000020000000400600000000000002000000400220400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000400004200000000000000420000000020000000400600000000000002000000400220400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000400000400000800000000000000100000080000000000000010000000000000400210000000000000, 0, 0, 0x40000400000000000000800000000000000000000000000000010000000000000000400200000000000000, 0, 0, 0x8004200080000000000100000000000000000080000000000100002000020000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x4200000080000000000000000000000000000000000100000002000000000020000000000000, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000000000000000000000000000000000000000000000000000000000000000000200000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20000000000200000000000000000000000000000000000000, 0, 0x2000000004200004080000000000000000020000000000200000102000002000000004020000000000000, 0, 0, 0x200000000000000000000000000000000000000000000000000000000000020000000000000, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8084200080000000000000000000820200000000200000000100002100020000020200028000800, 0, 0, 0x4000000000800000020000000020000000400200010000000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0x80000000000000000100000000000000000080000000000000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000000000000400000000000010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000000000000000000020000000000200000002000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000000000000000000020000000000200000002000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800400000000000000400000000000010020010000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000000000000100000000000000000080000000000000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0, 0x4000000000800000020000000020000000400200010000000002000000000000000400400000, 0, 0, 0x8084200080000000000000000000820200000000200000000100002100020000020200028000800, 0, 0],
  #[],
  #[],
  #[],
  #[0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0x4000000000000000000000000000000000000000000000000002000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[0, 0x400400000, 0, 0, 0x400400000, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0x400000000400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x400000000400, 0, 0, 0x40000000004000000000000000020000800000010000400000000000000002000000000200400400400400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[],
  #[],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x8084400100000000000000000000c00200000000010000000080002100020000010400400400400, 0, 0, 0, 0, 0, 0, 0x80000000000400000100000000400000000080010020000000000100000000000000028000000, 0, 0x4000000000000000020000000000000000400000000000000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000000000000020000000000200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80000000800000000000000000400000000000010000010000000100000000000000000000000, 0, 0, 0, 0, 0, 0, 0x80000000800000000000000000400000000000010000010000000100000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000004000800000000000000020000000000200010002000002000000000000000400400000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x4000000000000000020000000000000000400000000000000002000000000000000400400000, 0, 0x80000000000400000100000000400000000080010020000000000100000000000000028000000, 0, 0, 0, 0, 0, 0, 0x8084400100000000000000000000c00200000000010000000080002100020000010400400400400, 0],
]

def codes3 : List ℕ := [0, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26]

def codes5 : List ℕ := [1, 4, 5, 20, 25, 32, 33, 36, 39, 41, 44, 47, 48, 56, 59, 71, 74, 81, 84, 96, 99, 100, 107, 108, 111, 114, 116, 119, 122, 123]

def codes7 : List ℕ := [10, 11, 22, 27, 29, 34, 45, 46, 52, 53, 57, 62, 70, 77, 92, 97, 115, 116, 121, 124, 128, 131, 136, 137, 148, 153, 154, 163, 166, 184, 187, 189, 197, 202, 203, 212, 215, 233, 236, 238, 262, 263, 268, 271, 275, 278, 283, 284, 297, 298, 302, 307, 315, 322, 337, 342]


def getV (i : ℕ) : V := shapes[i]?.getD default

def getRecipes (p i : ℕ) : List Recipe :=
  (if p = 3 then recipes3 else if p = 5 then recipes5 else recipes7)[i]?.getD []

def shapeGood (i : ℕ) : Bool := i == 6 || i == 7 || i == 8 || i == 13

def encode (p : ℕ) (v : V) : ℕ := (v.x.toNat*p+v.y.toNat)*p+v.z.toNat

def decode (p k : ℕ) : V := ⟨k/p/p,k/p%p,k%p⟩

def badSlot (table : Array (Array ℕ)) (i b c : ℕ) : Bool :=
  (((table[i]?.getD #[])[b]?.getD 0).testBit c)

def bad (k i b c : ℕ) : Bool :=
  match k with
  | 0 => !shapeGood i
  | 1 => badSlot bad1 i b c
  | 2 => badSlot bad2 i b c
  | 3 => badSlot bad3 i b c
  | 4 => badSlot bad4 i b c
  | _ => badSlot bad5 i b c

def divisible (r : Recipe) (p : ℤ) (v : V) : Bool :=
  decide ((r.mat.mulVec v).res p = ⟨0,0,0⟩)

def rotatedOther (r : Recipe) (p : ℕ) (inv : ℤ) (v : V) : ℕ :=
  encode p (((r.mat.mulVec v).scale inv).res p)

def rotatedSelf (r : Recipe) (p : ℕ) (v : V) (t : ℕ) : ℕ :=
  encode p ((((r.mat.mulVec v).div p).add (r.line.scale t)).res p)

def goodRecipe (p : ℤ) (inv : ℤ) (i : ℕ) (r : Recipe) : Bool :=
  decide (r.target < 15 ∧ r.mat.similarity p ∧ r.mat.rankOne p r.line r.factors ∧
    ((r.mat.mulVec (getV i)).scale inv).res 32 = getV r.target)

def safe5 (k b c : ℕ) (r : Recipe) : Bool :=
  let v := decode 5 b
  let c' := rotatedOther r 7 3 (decode 7 c)
  divisible r 5 v && (List.range 5).all (fun t => !bad k r.target (rotatedSelf r 5 v t) c')

def safe7 (k b c : ℕ) (r : Recipe) : Bool :=
  let v := decode 7 c
  let b' := rotatedOther r 5 3 (decode 5 b)
  divisible r 7 v && (List.range 7).all (fun t => !bad k r.target b' (rotatedSelf r 7 v t))

def safe3 (a b c : ℕ) (r : Recipe) : Bool :=
  divisible r 3 (decode 3 a) &&
    !bad 5 r.target (rotatedOther r 5 2 (decode 5 b)) (rotatedOther r 7 5 (decode 7 c))

def transition (k i b c : ℕ) : Bool :=
  (getRecipes 5 i).any (safe5 k b c) || (getRecipes 7 i).any (safe7 k b c)

def checkRow (k i : ℕ) : Bool :=
  codes5.all fun b => codes7.all fun c =>
    !bad k i b c || bad (k+1) i b c || transition k i b c

def checkRoot (i : ℕ) : Bool :=
  codes5.all fun b => codes7.all fun c =>
    !bad 5 i b c || codes3.all fun a => (getRecipes 3 i).any (safe3 a b c)


def Target (v : V) : Prop :=
  (3+v.x+v.y+v.z)%32=4 ∧ (3+v.x-v.y-v.z)%32=28 ∧
    (3-v.x+v.y-v.z)%32=24 ∧ (3-v.x-v.y+v.z)%32=20

instance (v : V) : Decidable (Target v) := by unfold Target; infer_instance

def finalSigns (i : ℕ) : M :=
  match i with
  | 6 => ⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩
  | 7 => ⟨⟨-1,0,0⟩,⟨0,0,-1⟩,⟨0,1,0⟩⟩
  | 8 => ⟨⟨0,-1,0⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩
  | _ => ⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩

theorem final_valid (i : ℕ) (hi : i < 15) :
    shapeGood i = true → (finalSigns i).similarity 1 ∧ Target ((finalSigns i).mulVec (getV i)) := by
  interval_cases i <;> decide

theorem Target.of_res {v w : V} (h : v.res 32 = w.res 32) (hw : Target w) :
    Target v := by
  have hx := congrArg V.x h
  have hy := congrArg V.y h
  have hz := congrArg V.z h
  simp only [V.res] at hx hy hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw
  refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem getV_res (i : ℕ) (hi : i < 15) : (getV i).res 32 = getV i := by
  interval_cases i <;> rfl

theorem decode_encode3 (v : V) : decode 3 (encode 3 (v.res 3)) = v.res 3 := by
  apply V.fields <;> simp only [decode,encode,V.res] <;> omega

theorem decode_encode5 (v : V) : decode 5 (encode 5 (v.res 5)) = v.res 5 := by
  apply V.fields <;> simp only [decode,encode,V.res] <;> omega

theorem decode_encode7 (v : V) : decode 7 (encode 7 (v.res 7)) = v.res 7 := by
  apply V.fields <;> simp only [decode,encode,V.res] <;> omega

theorem codes3_valid : ∀ a : Fin 27, (decode 3 a.val).norm%3=0 ∨ (decode 3 a.val).norm%3=2 →
    a.val ∈ codes3 := by unfold V.norm V.dot; decide

theorem codes5_valid : ∀ b : Fin 125, (decode 5 b.val).norm%5=1 → b.val ∈ codes5 := by
  unfold V.norm V.dot
  decide

set_option maxRecDepth 4000 in
theorem codes7_valid : ∀ c : Fin 343, (decode 7 c.val).norm%7=3 → c.val ∈ codes7 := by
  unfold V.norm V.dot
  decide

theorem code3_mem (v : V) (hv : v.norm%3=0 ∨ v.norm%3=2) :
    encode 3 (v.res 3) ∈ codes3 := by
  have hb : encode 3 (v.res 3) < 27 := by simp only [encode,V.res]; omega
  apply codes3_valid ⟨_,hb⟩
  rw [decode_encode3, V.norm_res]
  exact hv

theorem code5_mem (v : V) (hv : v.norm%5=1) : encode 5 (v.res 5) ∈ codes5 := by
  have hb : encode 5 (v.res 5) < 125 := by simp only [encode,V.res]; omega
  apply codes5_valid ⟨_,hb⟩
  rw [decode_encode5,V.norm_res,hv]

theorem code7_mem (v : V) (hv : v.norm%7=3) : encode 7 (v.res 7) ∈ codes7 := by
  have hb : encode 7 (v.res 7) < 343 := by simp only [encode,V.res]; omega
  apply codes7_valid ⟨_,hb⟩
  rw [decode_encode7,V.norm_res,hv]

theorem codes8_odd : ∀ x y z : Fin 8, (x.val^2+y.val^2+z.val^2)%8=3 →
    x.val%2=1 ∧ y.val%2=1 ∧ z.val%2=1 := by decide

theorem norm_odd (v : V) (hv : v.norm % 64 = 51) :
    v.x%2=1 ∧ v.y%2=1 ∧ v.z%2=1 := by
  have h8 : v.norm%8=3 := by omega
  have he := V.norm_res v 8
  rw [h8] at he
  have hx : 0 ≤ v.x%8 := Int.emod_nonneg _ (by decide)
  have hy : 0 ≤ v.y%8 := Int.emod_nonneg _ (by decide)
  have hz : 0 ≤ v.z%8 := Int.emod_nonneg _ (by decide)
  obtain ⟨h₁,h₂,h₃⟩ := codes8_odd
    ⟨(v.x%8).toNat,by omega⟩ ⟨(v.y%8).toNat,by omega⟩ ⟨(v.z%8).toNat,by omega⟩ (by
      simp only [V.norm,V.dot,V.res] at he
      zify [hx,hy,hz]
      simpa only [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz,pow_two] using he)
  exact ⟨by dsimp at h₁; omega, by dsimp at h₂; omega, by dsimp at h₃; omega⟩

set_option maxRecDepth 6000 in
theorem shapes_complete :
    ∀ x y z : Fin 8,
    x ≤ y → y ≤ z →
    ((2*x.val+1)^2+(2*y.val+1)^2+(2*z.val+1)^2)%64=51 →
    ∃ i : Fin 15, getV i.val=⟨2*(x.val:ℤ)+1,2*(y.val:ℤ)+1,2*(z.val:ℤ)+1⟩ := by decide

theorem square_res32 (x : ℤ) : (x%32)^2 ≡ x^2 [ZMOD 64] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨16*(x/32)^2 + (x%32)*(x/32), ?_⟩
  have hx : x = x%32+32*(x/32) := by omega
  calc
    _ = (x%32+32*(x/32))^2-(x%32)^2 := by congr 2
    _ = _ := by ring

def signedDown (x : ℤ) : ℤ := if x%32 < 16 then x else -x

theorem signedDown_norm (x : ℤ) : (signedDown x)^2 = x^2 := by
  unfold signedDown
  split <;> ring

theorem signedDown_dvd {d x : ℤ} (h : d ∣ x) : d ∣ signedDown x := by
  unfold signedDown
  split
  · exact h
  · exact dvd_neg.mpr h

theorem signedDown_range {x : ℤ} (h : x%2=1) :
    0 ≤ signedDown x%32 ∧ signedDown x%32 < 16 ∧ signedDown x%32%2=1 := by
  unfold signedDown
  split <;> omega

theorem sort3 (x y z : ℤ) :
    ∃ a b c : ℤ, a%32 ≤ b%32 ∧ b%32 ≤ c%32 ∧
      a^2+b^2+c^2=x^2+y^2+z^2 ∧
      (∀ t : ℤ, (t = a ∨ t = b ∨ t = c) → t = x ∨ t = y ∨ t = z) := by
  rcases le_total (x%32) (y%32) with hxy | hyx
  · rcases le_total (y%32) (z%32) with hyz | hzy
    · exact ⟨x,y,z,hxy,hyz,rfl,fun t h => h⟩
    · rcases le_total (x%32) (z%32) with hxz | hzx
      · exact ⟨x,z,y,hxz,hzy,by ring,by tauto⟩
      · exact ⟨z,x,y,hzx,hxy,by ring,by tauto⟩
  · rcases le_total (x%32) (z%32) with hxz | hzx
    · exact ⟨y,x,z,hyx,hxz,by ring,by tauto⟩
    · rcases le_total (y%32) (z%32) with hyz | hzy
      · exact ⟨y,z,x,hyz,hzx,by ring,by tauto⟩
      · exact ⟨z,y,x,hzy,hyx,by ring,by tauto⟩

theorem canonical (v : V) (d : ℤ) (hn : v.norm %64=51) (hd : v.dvd d) :
    ∃ w : V, ∃ i : ℕ, i<15 ∧ w.res 32=getV i ∧ w.norm=v.norm ∧ w.dvd d := by
  obtain ⟨hx,hy,hz⟩ := norm_odd v hn
  obtain ⟨a,b,c,hab,hbc,hs,hm⟩ := sort3 (signedDown v.x) (signedDown v.y) (signedDown v.z)
  have prop (t : ℤ) (ht : t=a ∨ t=b ∨ t=c) :
      (0 ≤ t%32 ∧ t%32 < 16 ∧ t%32%2=1) ∧ d ∣ t := by
    rcases hm t ht with e | e | e
    · rw [e]; exact ⟨signedDown_range hx,signedDown_dvd hd.1⟩
    · rw [e]; exact ⟨signedDown_range hy,signedDown_dvd hd.2.1⟩
    · rw [e]; exact ⟨signedDown_range hz,signedDown_dvd hd.2.2⟩
  have ha := prop a (Or.inl rfl)
  have hb := prop b (Or.inr (Or.inl rfl))
  have hc := prop c (Or.inr (Or.inr rfl))
  simp only [signedDown_norm] at hs
  have ha' : a%32 = 2*((a%32/2).toNat:ℤ)+1 := by omega
  have hb' : b%32 = 2*((b%32/2).toNat:ℤ)+1 := by omega
  have hc' : c%32 = 2*((c%32/2).toNat:ℤ)+1 := by omega
  have hs64 : ((a%32)^2+(b%32)^2+(c%32)^2)%64 = 51 := by
    have h := ((square_res32 a).add (square_res32 b)).add (square_res32 c)
    change _ % 64 = _ at h
    rw [h,hs]
    simpa only [V.norm,V.dot,pow_two] using hn
  obtain ⟨i,hi⟩ := shapes_complete ⟨(a%32/2).toNat,by omega⟩
    ⟨(b%32/2).toNat,by omega⟩ ⟨(c%32/2).toNat,by omega⟩ (by simp only [Fin.le_def]; omega)
    (by simp only [Fin.le_def]; omega) (by
      have he := hs64
      rw [ha',hb',hc'] at he
      exact_mod_cast he)
  refine ⟨⟨a,b,c⟩,i.val,i.isLt,?_,?_,ha.2,hb.2,hc.2⟩
  · rw [hi]
    exact V.fields ha' hb' hc'
  · simpa only [V.norm,V.dot,pow_two] using hs

set_option maxRecDepth 10000 in
theorem verify_row0_0 : checkRow 0 0 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_1 : checkRow 0 1 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_2 : checkRow 0 2 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_3 : checkRow 0 3 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_4 : checkRow 0 4 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_5 : checkRow 0 5 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_6 : checkRow 0 6 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_7 : checkRow 0 7 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_8 : checkRow 0 8 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_9 : checkRow 0 9 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_10 : checkRow 0 10 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_11 : checkRow 0 11 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_12 : checkRow 0 12 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_13 : checkRow 0 13 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row0_14 : checkRow 0 14 = true := by rfl

theorem verify_row0 (i : ℕ) (hi : i < 15) : checkRow 0 i=true := by
  interval_cases i
  · exact verify_row0_0
  · exact verify_row0_1
  · exact verify_row0_2
  · exact verify_row0_3
  · exact verify_row0_4
  · exact verify_row0_5
  · exact verify_row0_6
  · exact verify_row0_7
  · exact verify_row0_8
  · exact verify_row0_9
  · exact verify_row0_10
  · exact verify_row0_11
  · exact verify_row0_12
  · exact verify_row0_13
  · exact verify_row0_14


set_option maxRecDepth 10000 in
theorem verify_row1_0 : checkRow 1 0 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_1 : checkRow 1 1 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_2 : checkRow 1 2 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_3 : checkRow 1 3 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_4 : checkRow 1 4 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_5 : checkRow 1 5 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_6 : checkRow 1 6 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_7 : checkRow 1 7 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_8 : checkRow 1 8 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_9 : checkRow 1 9 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_10 : checkRow 1 10 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_11 : checkRow 1 11 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_12 : checkRow 1 12 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_13 : checkRow 1 13 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row1_14 : checkRow 1 14 = true := by rfl

theorem verify_row1 (i : ℕ) (hi : i < 15) : checkRow 1 i=true := by
  interval_cases i
  · exact verify_row1_0
  · exact verify_row1_1
  · exact verify_row1_2
  · exact verify_row1_3
  · exact verify_row1_4
  · exact verify_row1_5
  · exact verify_row1_6
  · exact verify_row1_7
  · exact verify_row1_8
  · exact verify_row1_9
  · exact verify_row1_10
  · exact verify_row1_11
  · exact verify_row1_12
  · exact verify_row1_13
  · exact verify_row1_14


set_option maxRecDepth 10000 in
theorem verify_row2_0 : checkRow 2 0 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_1 : checkRow 2 1 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_2 : checkRow 2 2 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_3 : checkRow 2 3 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_4 : checkRow 2 4 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_5 : checkRow 2 5 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_6 : checkRow 2 6 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_7 : checkRow 2 7 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_8 : checkRow 2 8 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_9 : checkRow 2 9 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_10 : checkRow 2 10 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_11 : checkRow 2 11 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_12 : checkRow 2 12 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_13 : checkRow 2 13 = true := by rfl

set_option maxRecDepth 10000 in
theorem verify_row2_14 : checkRow 2 14 = true := by rfl

theorem verify_row2 (i : ℕ) (hi : i < 15) : checkRow 2 i=true := by
  interval_cases i
  · exact verify_row2_0
  · exact verify_row2_1
  · exact verify_row2_2
  · exact verify_row2_3
  · exact verify_row2_4
  · exact verify_row2_5
  · exact verify_row2_6
  · exact verify_row2_7
  · exact verify_row2_8
  · exact verify_row2_9
  · exact verify_row2_10
  · exact verify_row2_11
  · exact verify_row2_12
  · exact verify_row2_13
  · exact verify_row2_14


set_option maxRecDepth 10000 in
theorem verify_row3 (i : ℕ) (hi : i < 15) : checkRow 3 i=true := by
  interval_cases i <;> rfl

set_option maxRecDepth 10000 in
theorem verify_row4 (i : ℕ) (hi : i < 15) : checkRow 4 i=true := by
  interval_cases i <;> rfl

set_option maxRecDepth 10000 in
theorem verify_roots (i : ℕ) (hi : i < 15) : checkRoot i=true := by
  interval_cases i <;> rfl

theorem verify_rows (k i : ℕ) (hk : k < 5) (hi : i < 15) : checkRow k i=true := by
  interval_cases k
  · exact verify_row0 i hi
  · exact verify_row1 i hi
  · exact verify_row2 i hi
  · exact verify_row3 i hi
  · exact verify_row4 i hi

theorem verify_recipes3 (i : ℕ) (hi : i<15) : ((getRecipes 3 i).all (goodRecipe 3 11 i))=true := by
  interval_cases i <;> rfl

theorem verify_recipes5 (i : ℕ) (hi : i<15) : ((getRecipes 5 i).all (goodRecipe 5 13 i))=true := by
  interval_cases i <;> rfl

theorem verify_recipes7 (i : ℕ) (hi : i<15) : ((getRecipes 7 i).all (goodRecipe 7 23 i))=true := by
  interval_cases i <;> rfl

theorem marked_divisible {r : Recipe} {v b : V} {p : ℤ}
    (hb : v.res p=b) (h : divisible r p b=true) : (r.mat.mulVec v).dvd p := by
  have hb' : v.res p=b.res p := by rw [← hb,V.res_res]
  have he : (r.mat.mulVec b).res p = ⟨0,0,0⟩ := of_decide_eq_true h
  exact V.dvd_of_res_zero _ _ ((M.mulVec_res hb').trans he)

theorem move {p i : ℕ} {inv d : ℤ} {v : V} {r : Recipe}
    (hinv : (p:ℤ)*inv ≡ 1 [ZMOD 32]) (hp : (p:ℤ) ≠ 0)
    (hcop : IsCoprime d (p:ℤ)) (hdiv : (r.mat.mulVec v).dvd (p:ℤ))
    (hphase : v.res 32=getV i) (hi : i<15)
    (hr : goodRecipe p inv i r=true) (hd : v.dvd d) :
    r.target<15 ∧ ((r.mat.mulVec v).div (p:ℤ)).res 32=getV r.target ∧
      ((r.mat.mulVec v).div (p:ℤ)).norm=v.norm ∧
      ((r.mat.mulVec v).div (p:ℤ)).dvd d := by
  have h : r.target<15 ∧ r.mat.similarity p ∧ r.mat.rankOne p r.line r.factors ∧
      ((r.mat.mulVec (getV i)).scale inv).res 32=getV r.target := of_decide_eq_true hr
  refine ⟨h.1, ?_, ?_, quotient_dvd hdiv (r.mat.mulVec_dvd hd) hcop⟩
  · have he : v.res 32=(getV i).res 32 := hphase.trans (getV_res i hi).symm
    exact (M.div_other he hdiv hinv).trans h.2.2.2
  · have e := V.div_norm hdiv
    rw [r.mat.norm_mulVec v p h.2.1] at e
    exact mul_left_cancel₀ (pow_ne_zero _ hp) e

theorem other_code_eq {p q : ℕ} {inv : ℤ} {v : V} {r : Recipe}
    (hdiv : (r.mat.mulVec v).dvd (p:ℤ)) (hinv : (p:ℤ)*inv ≡ 1 [ZMOD (q:ℤ)])
    (hb : decode q (encode q (v.res q)) = v.res q) :
    encode q (((r.mat.mulVec v).div (p:ℤ)).res q) =
      rotatedOther r q inv (decode q (encode q (v.res q))) := by
  have he : v.res q=(decode q (encode q (v.res q))).res q := by rw [hb,V.res_res]
  exact congrArg (encode q) (M.div_other he hdiv hinv)

theorem own_code_eq {p i : ℕ} {inv : ℤ} {v : V} {r : Recipe}
    (hp : (0:ℤ) < p)
    (hr : goodRecipe p inv i r=true)
    (hb : decode p (encode p (v.res p)) = v.res p) :
    ∃ t < p, encode p (((r.mat.mulVec v).div (p:ℤ)).res p) =
      rotatedSelf r p (decode p (encode p (v.res p))) t := by
  have h : r.target<15 ∧ r.mat.similarity p ∧ r.mat.rankOne p r.line r.factors ∧
      ((r.mat.mulVec (getV i)).scale inv).res 32=getV r.target := of_decide_eq_true hr
  obtain ⟨t,ht,he⟩ := M.div_self hb.symm hp.ne' h.2.2.1
  have ht0 : 0 ≤ t := ht ▸ Int.emod_nonneg _ hp.ne'
  have ht1 : t < p := ht ▸ Int.emod_lt_of_pos _ hp
  refine ⟨t.toNat,by omega,?_⟩
  unfold rotatedSelf
  rw [Int.toNat_of_nonneg ht0,he]

theorem finish {v : V} {i : ℕ} {d : ℤ} (hi : i<15) (hg : shapeGood i=true)
    (hphase : v.res 32=getV i) (hd : v.dvd d) :
    ∃ w : V, w.norm=v.norm ∧ w.dvd d ∧ Target w := by
  obtain ⟨hm,ht⟩ := final_valid i hi hg
  have he : v.res 32=(getV i).res 32 := hphase.trans (getV_res i hi).symm
  refine ⟨(finalSigns i).mulVec v, ?_, (finalSigns i).mulVec_dvd hd,
    Target.of_res (M.mulVec_res he) ht⟩
  simpa using (finalSigns i).norm_mulVec v 1 hm

theorem step5 {k i : ℕ} {v : V} {d : ℤ} {r : Recipe} (hi : i<15)
    (hc : IsCoprime d 5) (hphase : v.res 32=getV i) (hd : v.dvd d)
    (hr : r ∈ getRecipes 5 i) (hs : safe5 k (encode 5 (v.res 5)) (encode 7 (v.res 7)) r=true) :
    ∃ w : V, r.target<15 ∧ w.res 32=getV r.target ∧ w.norm=v.norm ∧ w.dvd d ∧
      bad k r.target (encode 5 (w.res 5)) (encode 7 (w.res 7))=false := by
  have hr' := List.all_eq_true.mp (verify_recipes5 i hi) r hr
  simp only [safe5,Bool.and_eq_true] at hs
  obtain ⟨hdiv,htail⟩ := hs
  have hvd := marked_divisible (decode_encode5 v).symm hdiv
  obtain ⟨hi',hp',hn',hd'⟩ := move (by decide : (5:ℤ)*13 ≡ 1 [ZMOD 32])
    (by decide) hc hvd hphase hi hr' hd
  have he₇ := other_code_eq hvd (by decide : (5:ℤ)*3 ≡ 1 [ZMOD 7]) (decode_encode7 v)
  obtain ⟨t,ht,he₅⟩ := own_code_eq (by decide : (0:ℤ)<5) hr' (decode_encode5 v)
  have ht' := List.all_eq_true.mp htail t (List.mem_range.mpr ht)
  refine ⟨_,hi',hp',hn',hd',?_⟩
  simp only [Nat.cast_ofNat] at he₅ he₇ ⊢
  rw [he₅,he₇]
  simpa using ht'

theorem step7 {k i : ℕ} {v : V} {d : ℤ} {r : Recipe} (hi : i<15)
    (hc : IsCoprime d 7) (hphase : v.res 32=getV i) (hd : v.dvd d)
    (hr : r ∈ getRecipes 7 i) (hs : safe7 k (encode 5 (v.res 5)) (encode 7 (v.res 7)) r=true) :
    ∃ w : V, r.target<15 ∧ w.res 32=getV r.target ∧ w.norm=v.norm ∧ w.dvd d ∧
      bad k r.target (encode 5 (w.res 5)) (encode 7 (w.res 7))=false := by
  have hr' := List.all_eq_true.mp (verify_recipes7 i hi) r hr
  simp only [safe7,Bool.and_eq_true] at hs
  obtain ⟨hdiv,htail⟩ := hs
  have hvd := marked_divisible (decode_encode7 v).symm hdiv
  obtain ⟨hi',hp',hn',hd'⟩ := move (by decide : (7:ℤ)*23 ≡ 1 [ZMOD 32])
    (by decide) hc hvd hphase hi hr' hd
  have he₅ := other_code_eq hvd (by decide : (7:ℤ)*3 ≡ 1 [ZMOD 5]) (decode_encode5 v)
  obtain ⟨t,ht,he₇⟩ := own_code_eq (by decide : (0:ℤ)<7) hr' (decode_encode7 v)
  have ht' := List.all_eq_true.mp htail t (List.mem_range.mpr ht)
  refine ⟨_,hi',hp',hn',hd',?_⟩
  simp only [Nat.cast_ofNat] at he₅ he₇ ⊢
  rw [he₅,he₇]
  simpa using ht'

theorem step3 {i : ℕ} {v : V} {d : ℤ} {r : Recipe} (hi : i<15)
    (hc : IsCoprime d 3) (hphase : v.res 32=getV i) (hd : v.dvd d)
    (hr : r ∈ getRecipes 3 i)
    (hs : safe3 (encode 3 (v.res 3)) (encode 5 (v.res 5)) (encode 7 (v.res 7)) r=true) :
    ∃ w : V, r.target<15 ∧ w.res 32=getV r.target ∧ w.norm=v.norm ∧ w.dvd d ∧
      bad 5 r.target (encode 5 (w.res 5)) (encode 7 (w.res 7))=false := by
  have hr' := List.all_eq_true.mp (verify_recipes3 i hi) r hr
  simp only [safe3,Bool.and_eq_true] at hs
  obtain ⟨hdiv,htail⟩ := hs
  have hvd := marked_divisible (decode_encode3 v).symm hdiv
  obtain ⟨hi',hp',hn',hd'⟩ := move (by decide : (3:ℤ)*11 ≡ 1 [ZMOD 32])
    (by decide) hc hvd hphase hi hr' hd
  have he₅ := other_code_eq hvd (by decide : (3:ℤ)*2 ≡ 1 [ZMOD 5]) (decode_encode5 v)
  have he₇ := other_code_eq hvd (by decide : (3:ℤ)*5 ≡ 1 [ZMOD 7]) (decode_encode7 v)
  refine ⟨_,hi',hp',hn',hd',?_⟩
  simp only [Nat.cast_ofNat] at he₅ he₇ ⊢
  rw [he₅,he₇]
  simpa using htail

theorem stages (d : ℤ) (hc₅ : IsCoprime d 5) (hc₇ : IsCoprime d 7) (k : ℕ) (hk : k≤5)
    (v : V) (i : ℕ) (hi : i<15) (hphase : v.res 32=getV i) (hd : v.dvd d)
    (h₅ : v.norm%5=1) (h₇ : v.norm%7=3)
    (hbad : bad k i (encode 5 (v.res 5)) (encode 7 (v.res 7))=false) :
    ∃ w : V, w.norm=v.norm ∧ w.dvd d ∧ Target w := by
  induction k generalizing v i with
  | zero =>
    apply finish hi _ hphase hd
    cases h : shapeGood i <;> simp [bad,h] at hbad ⊢
  | succ k ih =>
    cases hprev : bad k i (encode 5 (v.res 5)) (encode 7 (v.res 7))
    · exact ih (by omega) v i hi hphase hd h₅ h₇ hprev
    · have hrow := List.all_eq_true.mp (verify_rows k i (by omega) hi) _ (code5_mem v h₅)
      have hrow' := List.all_eq_true.mp hrow _ (code7_mem v h₇)
      simp only [hprev,hbad,Bool.not_true,Bool.false_or] at hrow'
      simp only [transition,Bool.or_eq_true] at hrow'
      rcases hrow' with h | h
      · obtain ⟨r,hr,hs⟩ := List.any_eq_true.mp h
        obtain ⟨w,hi',hp',hn',hd',hb'⟩ := step5 hi hc₅ hphase hd hr hs
        obtain ⟨u,hu,hu',hut⟩ :=
          ih (by omega) w r.target hi' hp' hd' (by rw [hn']; exact h₅) (by rw [hn']; exact h₇) hb'
        exact ⟨u,hu.trans hn',hu',hut⟩
      · obtain ⟨r,hr,hs⟩ := List.any_eq_true.mp h
        obtain ⟨w,hi',hp',hn',hd',hb'⟩ := step7 hi hc₇ hphase hd hr hs
        obtain ⟨u,hu,hu',hut⟩ :=
          ih (by omega) w r.target hi' hp' hd' (by rw [hn']; exact h₅) (by rw [hn']; exact h₇) hb'
        exact ⟨u,hu.trans hn',hu',hut⟩

theorem normalize (v : V) (d : ℤ) (hd : v.dvd d)
    (hc₃ : IsCoprime d 3) (hc₅ : IsCoprime d 5) (hc₇ : IsCoprime d 7)
    (hn : v.norm%64=51) (h₃ : v.norm%3=0 ∨ v.norm%3=2)
    (h₅ : v.norm%5=1) (h₇ : v.norm%7=3) :
    ∃ w : V, w.norm=v.norm ∧ w.dvd d ∧ Target w := by
  obtain ⟨v',i,hi,hphase,he,hd'⟩ := canonical v d hn hd
  rw [← he] at h₃ h₅ h₇
  have hs (u : V) (j : ℕ) (hj : j<15) (hp : u.res 32=getV j)
      (hn' : u.norm=v'.norm) (hd'' : u.dvd d)
      (hb : bad 5 j (encode 5 (u.res 5)) (encode 7 (u.res 7))=false) :
      ∃ w : V, w.norm=v.norm ∧ w.dvd d ∧ Target w := by
    obtain ⟨w,hw,hw',hwt⟩ := stages d hc₅ hc₇ 5 (by decide) u j hj hp hd''
      (by rw [hn']; exact h₅) (by rw [hn']; exact h₇) hb
    exact ⟨w,hw.trans (hn'.trans he),hw',hwt⟩
  cases hbad : bad 5 i (encode 5 (v'.res 5)) (encode 7 (v'.res 7))
  · exact hs _ _ hi hphase rfl hd' hbad
  · have hr := List.all_eq_true.mp (verify_roots i hi) _ (code5_mem v' h₅)
    have hr' := List.all_eq_true.mp hr _ (code7_mem v' h₇)
    simp only [hbad,Bool.not_true,Bool.false_or] at hr'
    obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr' _ (code3_mem v' h₃))
    obtain ⟨w,hi',hp',hn',hd',hb'⟩ := step3 hi hc₃ hphase hd' hr hr'
    exact hs w r.target hi' hp' hn' hd' hb'

end A306260.Norm

namespace A306260
open OMA.S_oeis_a306260

def shifted (w x y z : ℕ) : ℤ :=
  (8 * (w : ℤ) + 1)^2 + (8 * (x : ℤ) - 1)^2 +
    (8 * (y : ℤ) - 2)^2 + (8 * (z : ℤ) - 3)^2

lemma cast_term (i b : ℕ) (hb : b ≤ 4) :
    ((i * (4*i-b) : ℕ) : ℤ) = (i : ℤ) * (4 * (i : ℤ) - b) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have h : b ≤ 4 * i := by omega
    push_cast [Nat.cast_sub h]
    ring

lemma p_iff_shifted (n w x y z : ℕ) : P n w x y z ↔
    shifted w x y z = 16 * (n : ℤ) + 15 := by
  unfold P shifted
  have h :
      ((w * (4*w+1) + x * (4*x-1) + y * (4*y-2) + z * (4*z-3) : ℕ) : ℤ)
      = (w : ℤ) * (4 * (w : ℤ) + 1) + (x : ℤ) * (4 * (x : ℤ) - 1) +
          (y : ℤ) * (4 * (y : ℤ) - 2) + (z : ℤ) * (4 * (z : ℤ) - 3) := by
    simp only [Nat.cast_add, cast_term _ 1 (by decide), cast_term _ 2 (by decide),
      cast_term _ 3 (by decide), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  constructor
  · intro hp
    rw [hp] at h
    linarith only [h]
  · intro hp
    have hc :
        ((w * (4*w+1) + x * (4*x-1) + y * (4*y-2) + z * (4*z-3) : ℕ) : ℤ) =
          (n : ℤ) := by linarith only [h, hp]
    exact_mod_cast hc

lemma positive_slice (m x y z : ℤ) (hm : 0 < m)
    (hclose : 3*(x^2+y^2+z^2) < m^2) :
    0 < m+x+y+z := by
  have hs : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]
  have habs := abs_lt_of_sq_lt_sq' (hs.trans_lt hclose) hm.le
  linarith only [habs.1]

lemma of_balanced_slice (n : ℕ) (m x y z : ℤ) (hm : 0 < m)
    (hclose : 3*(x^2+y^2+z^2) < m^2)
    (hnorm : m^2+x^2+y^2+z^2 = 4*(16 * (n : ℤ) + 15))
    (h1 : (m+x+y+z) % 32 = 4)
    (h2 : (m+x-y-z) % 32 = 28)
    (h3 : (m-x+y-z) % 32 = 24)
    (h4 : (m-x-y+z) % 32 = 20) :
    ∃ a b c d : ℕ, P n a b c d ∧ 8*((a : ℤ)+b+c+d)-5=m := by
  have ha := positive_slice m x y z hm hclose
  have hb := positive_slice m x (-y) (-z) hm (by simpa using hclose)
  have hc := positive_slice m (-x) y (-z) hm (by simpa using hclose)
  have hd := positive_slice m (-x) (-y) z hm (by simpa using hclose)
  have ha' : ∃ a : ℕ, m+x+y+z = 32 * (a : ℤ) + 4 :=
    ⟨((m+x+y+z)/32).toNat, by omega⟩
  have hb' : ∃ b : ℕ, m+x-y-z = 32 * (b : ℤ) - 4 :=
    ⟨((m+x-y-z)/32+1).toNat, by omega⟩
  have hc' : ∃ c : ℕ, m-x+y-z = 32 * (c : ℤ) - 8 :=
    ⟨((m-x+y-z)/32+1).toNat, by omega⟩
  have hd' : ∃ d : ℕ, m-x-y+z = 32 * (d : ℤ) - 12 :=
    ⟨((m-x-y+z)/32+1).toNat, by omega⟩
  obtain ⟨a, ha'⟩ := ha'
  obtain ⟨b, hb'⟩ := hb'
  obtain ⟨c, hc'⟩ := hc'
  obtain ⟨d, hd'⟩ := hd'
  refine ⟨a,b,c,d,(p_iff_shifted _ _ _ _ _).mpr ?_,by omega⟩
  have ha4 : m+x+y+z = 4 * (8 * (a : ℤ)+1) := by omega
  have hb4 : m+x-y-z = 4 * (8 * (b : ℤ)-1) := by omega
  have hc4 : m-x+y-z = 4 * (8 * (c : ℤ)-2) := by omega
  have hd4 : m-x-y+z = 4 * (8 * (d : ℤ)-3) := by omega
  have hsum : (m+x+y+z)^2 + (m+x-y-z)^2 + (m-x+y-z)^2 + (m-x-y+z)^2 =
      4*(m^2+x^2+y^2+z^2) := by ring
  rw [ha4,hb4,hc4,hd4,hnorm] at hsum
  unfold shifted
  nlinarith only [hsum]

end A306260

namespace A306260
theorem choose3 (N : ℤ) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 3 ∧
      ((4*N-r^2)%3=0 ∨ (4*N-r^2)%3=2) := by
  have hN : N ≡ N%3 [ZMOD 3] := (Int.emod_emod _ _).symm
  have htrans (r : ℤ) : (4*N-r^2)%3=(4*(N%3)-r^2)%3 :=
    (hN.mul_left 4).sub rfl
  have hr : 0 ≤ N%3 := Int.emod_nonneg _ (by decide)
  have hs : N%3 < 3 := Int.emod_lt_of_pos _ (by decide)
  interval_cases h : N%3
  · refine ⟨0,by decide,by decide,Or.inl ?_⟩
    rw [htrans]; decide
  · refine ⟨1,by decide,by decide,Or.inl ?_⟩
    rw [htrans]; decide
  · refine ⟨0,by decide,by decide,Or.inr ?_⟩
    rw [htrans]; decide

theorem choose5 (N : ℤ) :
    ∃ r k : ℤ, 0 ≤ r ∧ r < 5 ∧ 0 < k ∧ k < 5 ∧
      (k^2*(4*N-r^2))%5=1 := by
  have hN : N ≡ N%5 [ZMOD 5] := (Int.emod_emod _ _).symm
  have htrans (r k : ℤ) : (k^2*(4*N-r^2))%5=(k^2*(4*(N%5)-r^2))%5 :=
    ((hN.mul_left 4).sub rfl).mul_left (k^2)
  have hr : 0 ≤ N%5 := Int.emod_nonneg _ (by decide)
  have hs : N%5 < 5 := Int.emod_lt_of_pos _ (by decide)
  interval_cases h : N%5
  · refine ⟨2,1,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨0,2,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨2,2,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨1,1,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨0,1,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide

theorem choose7 (N : ℤ) :
    ∃ r k : ℤ, 0 < r ∧ r < 7 ∧ 0 < k ∧ k < 7 ∧
      (k^2*(4*N-r^2))%7=3 := by
  have hN : N ≡ N%7 [ZMOD 7] := (Int.emod_emod _ _).symm
  have htrans (r k : ℤ) : (k^2*(4*N-r^2))%7=(k^2*(4*(N%7)-r^2))%7 :=
    ((hN.mul_left 4).sub rfl).mul_left (k^2)
  have hr : 0 ≤ N%7 := Int.emod_nonneg _ (by decide)
  have hs : N%7 < 7 := Int.emod_lt_of_pos _ (by decide)
  interval_cases h : N%7
  · refine ⟨2,1,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨1,1,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨3,2,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨3,1,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨2,3,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨1,3,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide
  · refine ⟨2,2,by decide,by decide,by decide,by decide,?_⟩
    rw [htrans]; decide

def suitable (N L k₅ k₇ : ℤ) : Prop :=
  0 < L ∧ L%8=3 ∧ 0 < 4*N-L^2 ∧ 3*(4*N-L^2) < L^2 ∧
    ((4*N-L^2)%3=0 ∨ (4*N-L^2)%3=2) ∧
    (k₅^2*(4*N-L^2))%5=1 ∧ (k₇^2*(4*N-L^2))%7=3

theorem suitable_values (n : ℕ) (hn : 1048576 ≤ n) :
    ∃ L₁ L₂ k₅ k₇ : ℤ, L₁ ≠ L₂ ∧
      0 < k₅ ∧ k₅ < 5 ∧ 0 < k₇ ∧ k₇ < 7 ∧
      suitable (16*(n:ℤ)+15) L₁ k₅ k₇ ∧ suitable (16*(n:ℤ)+15) L₂ k₅ k₇ := by
  let N : ℤ := 16*(n:ℤ)+15
  let s : ℤ := (Nat.sqrt (64*n+59) : ℕ)
  have hlo : s^2 < 4*N := by
    have h := Nat.sqrt_le' (64*n+59)
    have h' : s^2 ≤ 64*(n:ℤ)+59 := by dsimp [s]; exact_mod_cast h
    omega
  have hhi : 4*N ≤ (s+1)^2 := by
    have h := Nat.lt_succ_sqrt' (64*n+59)
    have h' : 64*(n:ℤ)+59 < (s+1)^2 := by dsimp [s]; exact_mod_cast h
    omega
  have hs : 8192 ≤ s := by
    by_contra! h
    have hs0 : 0 ≤ s := by positivity
    have h' : (s+1)^2 ≤ (8192:ℤ)^2 := by
      exact pow_le_pow_left₀ (by omega) (by omega) 2
    norm_num at h'
    omega
  obtain ⟨r₃,h₃,h₃',hr₃⟩ := choose3 N
  obtain ⟨r₅,k₅,h₅,h₅',hk₅,hk₅',hr₅⟩ := choose5 N
  obtain ⟨r₇,k₇,h₇,h₇',hk₇,hk₇',hr₇⟩ := choose7 N
  let L (r : ℤ) : ℤ := s-(s-(315+280*r₃+336*r₅+120*r))%840
  have h₇same : (k₇^2*(4*N-(-r₇)^2))%7=3 := by simpa using hr₇
  have hsuit (r : ℤ) (hr : (k₇^2*(4*N-r^2))%7=3) :
      suitable N (L r) k₅ k₇ := by
    have hL : 0 < L r := by dsimp [L]; omega
    have hLs : L r ≤ s := by dsimp [L]; omega
    have hLbig : 7353 ≤ L r := by dsimp [L]; omega
    have hLsmall : s+1 ≤ L r+840 := by dsimp [L]; omega
    have hsq₁ : (L r)^2 ≤ s^2 := pow_le_pow_left₀ hL.le hLs 2
    have hsq₂ : (s+1)^2 ≤ (L r+840)^2 := pow_le_pow_left₀ (by omega) hLsmall 2
    have hsq₃ : 3*(L r+840)^2 < 4*(L r)^2 := by
      nlinarith only [hLbig, sq_nonneg (L r-7353)]
    have e₃ : L r ≡ r₃ [ZMOD 3] := by change L r%3=r₃%3; dsimp [L]; omega
    have e₅ : L r ≡ r₅ [ZMOD 5] := by change L r%5=r₅%5; dsimp [L]; omega
    have e₇ : L r ≡ r [ZMOD 7] := by change L r%7=r%7; dsimp [L]; omega
    refine ⟨hL,by dsimp [L]; omega,by omega,by omega,?_,?_,?_⟩
    · have e : (4*N-(L r)^2)%3=(4*N-r₃^2)%3 := Int.ModEq.sub rfl (e₃.pow 2)
      rw [e]; exact hr₃
    · have e : (k₅^2*(4*N-(L r)^2))%5=(k₅^2*(4*N-r₅^2))%5 :=
        (Int.ModEq.sub rfl (e₅.pow 2)).mul_left _
      exact e.trans hr₅
    · have e : (k₇^2*(4*N-(L r)^2))%7=(k₇^2*(4*N-r^2))%7 :=
        (Int.ModEq.sub rfl (e₇.pow 2)).mul_left _
      exact e.trans hr
  refine ⟨L r₇,L (-r₇),k₅,k₇,?_,hk₅,hk₅',hk₇,hk₇',hsuit _ hr₇,hsuit _ h₇same⟩
  intro he
  have he' := congrArg (· % 7) he
  dsimp [L] at he'
  omega

end A306260

namespace A306260
open OMA.S_oeis_a306260 _root_.A306260.Norm

theorem scale_norm (v : V) (k : ℤ) : (v.scale k).norm=k^2*v.norm := by
  unfold V.norm V.dot V.scale
  ring

theorem square_congr_64 {x y : ℤ} (h : x ≡ y [ZMOD 32]) :
    x^2 ≡ y^2 [ZMOD 64] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h
  have hx : x = y-32*t := by omega
  exact Int.modEq_iff_dvd.mpr ⟨t*(y-16*t),by rw [hx]; ring⟩

theorem undo_scale {L d t r : ℤ} (hd : d%8=1) (hL : d*L ≡ 3 [ZMOD 32])
    (hr : 4 ∣ r) (h : 3+d*t ≡ r [ZMOD 32]) : L+t ≡ r [ZMOD 32] := by
  let k := (d-1)/8
  have hdk : d = 1+8*k := by dsimp [k]; omega
  have hid : (2-d)*d ≡ 1 [ZMOD 32] :=
    Int.modEq_iff_dvd.mpr ⟨2*k^2,by rw [hdk]; ring⟩
  obtain ⟨r',rfl⟩ := hr
  have hir : (2-d)*(4*r') ≡ 4*r' [ZMOD 32] :=
    Int.modEq_iff_dvd.mpr ⟨k*r',by rw [hdk]; ring⟩
  have h₀ : d*(L+t) ≡ 3+d*t [ZMOD 32] := by
    rw [mul_add]
    exact hL.add rfl
  have h₁ := ((h₀.trans h).mul_left (2-d)).trans hir
  rw [← mul_assoc] at h₁
  have h₂ := hid.mul_right (L+t)
  rw [one_mul] at h₂
  exact h₂.symm.trans h₁

theorem scaling_factor (n : ℕ) (L k₅ k₇ : ℤ) (hL : 0<L) (h₈ : L%8=3)
    (h₅₀ : 0<k₅) (h₅₁ : k₅<5) (h₇₀ : 0<k₇) (h₇₁ : k₇<7) :
    ∃ d : ℤ, 0<d ∧ d%8=1 ∧ d*L ≡ 3 [ZMOD 32] ∧
      d ≡ 1 [ZMOD 3] ∧ d ≡ k₅ [ZMOD 5] ∧ d ≡ k₇ [ZMOD 7] ∧
      IsCoprime d 3 ∧ IsCoprime d 5 ∧ IsCoprime d 7 ∧
      d^2*(4*(16*(n:ℤ)+15)-L^2) ≡ 51 [ZMOD 64] := by
  let d := 2625*(L-2)+1120+2016*k₅+960*k₇
  have hd₀ : 0 < d := by dsimp [d]; omega
  have hd₈ : d%8=1 := by dsimp [d]; omega
  have ed₃ : d%3=1 := by dsimp [d]; omega
  have ed₅ : d%5=k₅ := by dsimp [d]; omega
  have ed₇ : d%7=k₇ := by dsimp [d]; omega
  have hd₃ : d ≡ 1 [ZMOD 3] := ed₃
  have hd₅ : d ≡ k₅ [ZMOD 5] := by change d%5=k₅%5; omega
  have hd₇ : d ≡ k₇ [ZMOD 7] := by change d%7=k₇%7; omega
  have hcop₃ : IsCoprime d 3 := by
    rw [Int.isCoprime_iff_gcd_eq_one,← Int.gcd_emod,ed₃]; decide
  have hcop₅ : IsCoprime d 5 := by
    rw [Int.isCoprime_iff_gcd_eq_one,← Int.gcd_emod,ed₅]
    interval_cases k₅ <;> decide
  have hcop₇ : IsCoprime d 7 := by
    rw [Int.isCoprime_iff_gcd_eq_one,← Int.gcd_emod,ed₇]
    interval_cases k₇ <;> decide
  have hdl : d ≡ L-2 [ZMOD 32] := by change d%32=(L-2)%32; dsimp [d]; omega
  have hL' : (L-2)*L ≡ 3 [ZMOD 32] := by
    let k := (L-3)/8
    have hL' : L=3+8*k := by dsimp [k]; omega
    exact Int.modEq_iff_dvd.mpr ⟨-k-2*k^2,by rw [hL']; ring⟩
  have hdL : d*L ≡ 3 [ZMOD 32] := (hdl.mul_right L).trans hL'
  have hN : d^2*(4*(16*(n:ℤ)+15)) ≡ 60 [ZMOD 64] := by
    let k := (d-1)/8
    have hdk : d=1+8*k := by dsimp [k]; omega
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((n:ℤ)+(k+4*k^2)*(16*(n:ℤ)+15)), ?_⟩
    change 60-d^2*(4*(16*(n:ℤ)+15))=_
    rw [hdk]
    ring
  have hD : d^2*(4*(16*(n:ℤ)+15)-L^2) ≡ 51 [ZMOD 64] := by
    have e : d^2*(4*(16*(n:ℤ)+15)-L^2) =
        d^2*(4*(16*(n:ℤ)+15))-(d*L)^2 := by ring
    rw [e]
    exact hN.sub (square_congr_64 hdL)
  exact ⟨d,hd₀,hd₈,hdL,hd₃,hd₅,hd₇,hcop₃,hcop₅,hcop₇,hD⟩

theorem one_large
    (n : ℕ) (L k₅ k₇ : ℤ) (h₅₀ : 0<k₅) (h₅₁ : k₅<5) (h₇₀ : 0<k₇) (h₇₁ : k₇<7)
    (h : suitable (16*(n:ℤ)+15) L k₅ k₇) :
    ∃ a b c e : ℕ, P n a b c e ∧ 8*((a:ℤ)+b+c+e)-5=L := by
  let N : ℤ := 16*(n:ℤ)+15
  let D : ℤ := 4*N-L^2
  obtain ⟨hL,h₈,hD,hclose,h₃,h₅,h₇⟩ := h
  obtain ⟨d,hd₀,hd₈,hdL,hd₃,hd₅,hd₇,hc₃,hc₅,hc₇,hn₆₄⟩ :=
    scaling_factor n L k₅ k₇ hL h₈ h₅₀ h₅₁ h₇₀ h₇₁
  have hD₈ : D%8=3 := by
    have he : 4*N ≡ 60 [ZMOD 8] := by change (4*N)%8=60%8; dsimp [N]; omega
    exact he.sub ((show L ≡ 3 [ZMOD 8] from h₈).pow 2)
  obtain ⟨x,y,z,hxyz⟩ := three_squares D hD hD₈
  let v : V := ⟨x,y,z⟩
  have hv : v.norm=D := by simpa only [v,V.norm,V.dot,pow_two] using hxyz
  have hnorm : (v.scale d).norm=d^2*D := by rw [scale_norm,hv]
  have h₃' : (v.scale d).norm%3=0 ∨ (v.scale d).norm%3=2 := by
    have hh : d^2*D ≡ D [ZMOD 3] := by simpa using (hd₃.pow 2).mul_right D
    change (d^2*D)%3=D%3 at hh
    rw [hnorm,hh]
    exact h₃
  have h₅' : (v.scale d).norm%5=1 := by
    rw [hnorm]
    have e : (d^2*D)%5=(k₅^2*D)%5 := (hd₅.pow 2).mul_right D
    exact e.trans h₅
  have h₇' : (v.scale d).norm%7=3 := by
    rw [hnorm]
    have e : (d^2*D)%7=(k₇^2*D)%7 := (hd₇.pow 2).mul_right D
    exact e.trans h₇
  have hdvd : (v.scale d).dvd d := ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩
  obtain ⟨w,hw,hwd,htarget⟩ := normalize (v.scale d) d hdvd hc₃ hc₅ hc₇
    (by rw [hnorm]; exact hn₆₄) h₃' h₅' h₇'
  let u := w.div d
  have hws : u.scale d=w := V.div_scale hwd
  have hun : u.norm=D := by
    have hdq : d^2*u.norm=d^2*D := by rw [← scale_norm,hws,hw,hnorm]
    exact mul_left_cancel₀ (pow_ne_zero _ hd₀.ne') hdq
  have hdq : w.x=d*u.x ∧ w.y=d*u.y ∧ w.z=d*u.z :=
    ⟨(congrArg V.x hws).symm,(congrArg V.y hws).symm,(congrArg V.z hws).symm⟩
  obtain ⟨g₁,g₂,g₃,g₄⟩ := htarget
  obtain ⟨hx,hy,hz⟩ := hdq
  rw [hx,hy,hz] at g₁ g₂ g₃ g₄
  have h₁ : 3+d*(u.x+u.y+u.z) ≡ 4 [ZMOD 32] := by
    rw [mul_add,mul_add,← add_assoc,← add_assoc]
    exact g₁
  have h₂ : 3+d*(u.x-u.y-u.z) ≡ 28 [ZMOD 32] := by
    rw [mul_sub,mul_sub,← add_sub_assoc,← add_sub_assoc]
    exact g₂
  have h₃'' : 3+d*(-u.x+u.y-u.z) ≡ 24 [ZMOD 32] := by
    rw [mul_sub,mul_add,mul_neg,← add_sub_assoc,← add_assoc,← sub_eq_add_neg]
    exact g₃
  have h₄ : 3+d*(-u.x-u.y+u.z) ≡ 20 [ZMOD 32] := by
    rw [mul_add,mul_sub,mul_neg,← add_assoc,← add_sub_assoc,← sub_eq_add_neg]
    exact g₄
  have e₁ := undo_scale hd₈ hdL (by decide : (4:ℤ)∣4) h₁
  have e₂ := undo_scale hd₈ hdL (by decide : (4:ℤ)∣28) h₂
  have e₃ := undo_scale hd₈ hdL (by decide : (4:ℤ)∣24) h₃''
  have e₄ := undo_scale hd₈ hdL (by decide : (4:ℤ)∣20) h₄
  have hsum : u.x^2+u.y^2+u.z^2=D := by simpa only [V.norm,V.dot,pow_two] using hun
  apply of_balanced_slice n L u.x u.y u.z hL
  · rw [hsum]; exact hclose
  · have e : L^2+u.x^2+u.y^2+u.z^2=L^2+D := by linarith only [hsum]
    rw [e]; dsimp [D,N]; ring
  · rw [show L+u.x+u.y+u.z=L+(u.x+u.y+u.z) by ring]
    exact e₁
  · rw [show L+u.x-u.y-u.z=L+(u.x-u.y-u.z) by ring]
    exact e₂
  · rw [show L-u.x+u.y-u.z=L+(-u.x+u.y-u.z) by ring]
    exact e₃
  · rw [show L-u.x-u.y+u.z=L+(-u.x-u.y+u.z) by ring]
    exact e₄

end A306260

namespace A306260
open Finset OMA.S_oeis_a306260

instance (n w x y z : ℕ) : Decidable (P n w x y z) := by
  unfold P
  infer_instance

lemma term_ge {v k : ℕ} (hk : k ≤ 3) : v ≤ v * (4 * v - k) := by
  rcases Nat.eq_zero_or_pos v with rfl | h
  · simp
  · exact Nat.le_mul_of_pos_right v (by omega)

abbrev RT := ℕ × ℕ × ℕ × ℕ
def represents (n : ℕ) (t : RT) := P n t.1 t.2.1 t.2.2.1 t.2.2.2

instance (n : ℕ) (t : RT) : Decidable (represents n t) := by
  unfold represents
  infer_instance

def exceptions : Finset ℕ := {0,1,2,4,7,9,11,14,23,25,28,37}

theorem finite_reps (n : ℕ) : {t : RT | represents n t}.Finite := by
  refine (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).finite_toSet.subset ?_
  rintro ⟨w,x,y,z⟩ h
  change w*(4*w+1)+x*(4*x-1)+y*(4*y-2)+z*(4*z-3)=n at h
  have hw : w ≤ w*(4*w+1) := Nat.le_mul_of_pos_right w (by omega)
  have hx := term_ge (v := x) (k := 1) (by decide)
  have hy := term_ge (v := y) (k := 2) (by decide)
  have hz := term_ge (v := z) (k := 3) (by decide)
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
  omega

theorem count_one (n : ℕ) (s : RT) (hs : represents n s) : 0 < a n :=
  (Set.ncard_pos (finite_reps n)).mpr ⟨s,hs⟩

theorem count_two (n : ℕ) (s t : RT) (hs : represents n s) (ht : represents n t)
    (hne : s ≠ t) : 2 ≤ a n := by
  change 2 ≤ Set.ncard {u : RT | represents n u}
  rw [← Set.ncard_pair hne]
  refine Set.ncard_le_ncard ?_ (finite_reps n)
  intro u hu
  rcases hu with rfl | rfl
  · exact hs
  · exact ht

def bitmask (base : ℕ) (shift : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => bitmask base shift k ||| (base <<< shift k)

def xyzMask : ℕ :=
  bitmask (bitmask (bitmask 1 (fun z => z*(4*z-3)) 513)
    (fun y => y*(4*y-2)) 513) (fun x => x*(4*x-1)) 513

def fullMask (f : ℕ → ℕ) : ℕ := bitmask xyzMask (fun j => f j*(4*f j+1)) 257

def lowBits (k : ℕ) : ℕ := (1 <<< k)-1

theorem lowBits_eq (k : ℕ) : lowBits k = 2^k-1 := by simp [lowBits, Nat.shiftLeft_eq]

set_option maxRecDepth 10000 in
theorem parity_certificate :
    (((fullMask (2*·) &&& fullMask (fun j => 2*j+1)) >>> 115) &&& lowBits 1048461) =
      lowBits 1048461 := by rfl

theorem bitmask_sound (base : ℕ) (shift : ℕ → ℕ) (k n : ℕ)
    (h : (bitmask base shift k).testBit n = true) :
    ∃ i < k, shift i ≤ n ∧ base.testBit (n-shift i) = true := by
  induction k with
  | zero => simp [bitmask] at h
  | succ k ih =>
    simp only [bitmask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h,hn⟩
    · obtain ⟨i,hi,hs,ht⟩ := ih h
      exact ⟨i,by omega,hs,ht⟩
    · exact ⟨k,by omega,h,hn⟩

theorem parity_witness (n : ℕ) (f : ℕ → ℕ)
    (h : (fullMask f).testBit n = true) :
    ∃ j x y z : ℕ, represents n (f j,x,y,z) := by
  obtain ⟨j,-,hj,h⟩ := bitmask_sound _ _ _ _ h
  unfold xyzMask at h
  obtain ⟨x,-,hx,h⟩ := bitmask_sound _ _ _ _ h
  obtain ⟨y,-,hy,h⟩ := bitmask_sound _ _ _ _ h
  obtain ⟨z,-,hz,h⟩ := bitmask_sound _ _ _ _ h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  refine ⟨j,x,y,z,?_⟩
  unfold represents P
  dsimp only
  omega

theorem bounded_middle (n : ℕ) (hn : 115 ≤ n) (hb : n < 1048576) : 2 ≤ a n := by
  have h := congrArg (fun x : ℕ => x.testBit (n-115)) parity_certificate
  have hlt : n-115 < 1048461 := by omega
  have hh : 115 + (n-115) = n := by omega
  simp only [lowBits_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hlt, decide_true, Bool.and_true, hh, Bool.and_eq_true] at h
  obtain ⟨i,w,x,y,hi⟩ := parity_witness _ _ h.1
  obtain ⟨j,W,X,Y,hj⟩ := parity_witness _ _ h.2
  apply count_two n _ _ hi hj
  intro heq
  have he := congrArg (fun t : RT => t.1) heq
  change 2*i=2*j+1 at he
  omega

def smallWitnesses : Array ℕ := #[
  0x0, 0x1000, 0x100, 0x101100, 0x1010, 0x10110, 0x10011110, 0x101,
  0x111101, 0x1011, 0x1112000, 0x1111, 0x2002100, 0x20101200, 0x20, 0x2102110,
  0x1201210, 0x21011120, 0x20111201, 0x10020021, 0x2112111, 0x1211211, 0x11212200, 0x112,
  0x11122020, 0x2210, 0x2202120, 0x12203000, 0x2002, 0x20213100, 0x30100300, 0x21211300,
  0x30013110, 0x300310, 0x10301310, 0x3010130, 0x11302220, 0x3111, 0x310311, 0x13113200,
  0x1312300, 0x22213020, 0x20223210, 0x31202310, 0x32010320, 0x21301320, 0x30211230, 0x31023211,
  0x31212311, 0x13020321, 0x21311321, 0x3121231, 0x13124000, 0x1323220, 0x23204100, 0x22304010,
  0x11230400, 0x14003300, 0x23023221, 0x41010410, 0x14103310, 0x4011040, 0x1403130, 0x11400330,
  0x13304200, 0x14113311, 0x40202400, 0x31314210, 0x3314120, 0x42012410, 0x20400420, 0x14203320,
  0x21403230, 0x12402330, 0x4022411, 0x20410421, 0x14213321, 0x21413231, 0x23314220, 0x23031042,
  0x31322420, 0x11420332, 0x22404300, 0x42213400, 0x40222402, 0x43105000, 0x41223410, 0x41305100,
  0x34015010, 0x31400430, 0x51100500, 0x13401500, 0x41315101, 0x50110510, 0x4311510, 0x5010050,
  0x10504320, 0x34205200, 0x5111150, 0x24305020, 0x52102500, 0x43215120, 0x34215201, 0x11512510,
  0x50210520, 0x20501520, 0x50125121, 0x2502150, 0x12504400, 0x15020521, 0x20511521, 0x52204410,
  0x21514040, 0x12514401, 0x41402520
 ]

def decode (w : ℕ) : RT := (w%16,w/16%16,w/256%16,w/4096%16)

set_option maxRecDepth 4000 in
theorem small_certificate : ∀ n : Fin 115,
    let record := smallWitnesses[n.val]?.getD 0
    let s := decode record
    let t := decode (record/65536)
    represents n.val s ∧ (n.val ∈ exceptions ∨ (represents n.val t ∧ s ≠ t)) := by decide

theorem bounded (n : ℕ) (hn : n < 1048576) :
    0 < a n ∧ (a n = 1 → n ∈ exceptions) := by
  by_cases h : n < 115
  · obtain ⟨hs, h' | ⟨ht,hne⟩⟩ := small_certificate ⟨n,h⟩
    · exact ⟨count_one n _ hs, fun _ => h'⟩
    · have ht' := count_two n _ _ hs ht hne
      exact ⟨by omega, fun h => by omega⟩
  · have ht := bounded_middle n (by omega) hn
    exact ⟨by omega, fun h => by omega⟩

end A306260

theorem OMA.solution : type_of% @OMA.S_oeis_a306260.main := by
  intro n
  change 0 < OMA.S_oeis_a306260.a n ∧
    (OMA.S_oeis_a306260.a n=1 → n ∈ A306260.exceptions)
  by_cases hn : n < 1048576
  · exact A306260.bounded n hn
  · obtain ⟨L₁,L₂,k₅,k₇,hne,h₅,h₅',h₇,h₇',hs₁,hs₂⟩ :=
      A306260.suitable_values n (by omega)
    obtain ⟨a,b,c,d,hr₁,he₁⟩ := A306260.one_large n L₁ k₅ k₇ h₅ h₅' h₇ h₇' hs₁
    obtain ⟨A,B,C,D,hr₂,he₂⟩ := A306260.one_large n L₂ k₅ k₇ h₅ h₅' h₇ h₇' hs₂
    have hdistinct : (a,b,c,d) ≠ (A,B,C,D) := by
      intro he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl,rfl⟩ := he
      exact hne (he₁.symm.trans he₂)
    have hcount := A306260.count_two n (a,b,c,d) (A,B,C,D) hr₁ hr₂ hdistinct
    exact ⟨by omega,fun h => by omega⟩
