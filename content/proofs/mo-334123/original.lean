import OMAStatements.S_mo_334123

-- Problem: MathOverflow 334123, strong uniqueness of Euler's totient function.
-- Source: https://mathoverflow.net/questions/334123
-- Credit: @antanairesis
-- Mathematical development with ChatGPT; Lean implementation with Codex.
-- The finite-state character argument adapts an idea from J.-C. Schlage-Puchta,
-- Completely multiplicative automatic functions, Integers 11 (2011).
-- Uses Mathlib's homothetic-copy theorem (van der Waerden) and commutative algebra.

/-!
# MO-334123

Convolution, finite generation and specialization for the eventual
multiplicativity of the positive-totative sum.
-/

namespace MO334123

open scoped ArithmeticFunction
open Finset

def prefixSum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Icc 1 n, f k

def totativeSum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ (Icc 1 n).filter (fun k => Nat.Coprime k n), f k

def CompletelyMultiplicative {R : Type*} [MulOneClass R] (f : ℕ → R) : Prop :=
  f 1 = 1 ∧ ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n

def EventuallyMultiplicativeTotativeSum {R : Type*} [MulOneClass R] [AddCommMonoid R]
    (f : ℕ → R) : Prop :=
  ∃ G : ℕ → R, G 1 = 1 ∧
    (∀ m n, 0 < m → 0 < n → Nat.Coprime m n → G (m * n) = G m * G n) ∧
    ∃ N, ∀ n ≥ N, totativeSum f n = G n

def Rigid {R : Type*} [Zero R] [One R] (f : ℕ → R) : Prop :=
  (∀ n : ℕ, 0 < n → f n = if n = 1 then 1 else 0) ∨
    (∀ n : ℕ, 0 < n → f n = 1)

private def arith {R : Type*} [Zero R] (f : ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else f n, rfl⟩

@[simp] private theorem arith_pos {R : Type*} [Zero R] (f : ℕ → R) {n : ℕ}
    (hn : 0 < n) : arith f n = f n := if_neg hn.ne'

private theorem arith_multiplicative {R : Type*} [MonoidWithZero R] {f : ℕ → R}
    (h₁ : f 1 = 1)
    (hm : ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m * f n) :
    (arith f).IsMultiplicative := by
  refine ⟨by simpa using h₁, ?_⟩
  intro m n hc
  by_cases hm₀ : 0 < m
  · by_cases hn₀ : 0 < n
    · simpa only [arith_pos _ hm₀, arith_pos _ hn₀, arith_pos _ (Nat.mul_pos hm₀ hn₀)]
        using hm m n hm₀ hn₀ hc
    · simp [Nat.eq_zero_of_not_pos hn₀]
  · simp [Nat.eq_zero_of_not_pos hm₀]

theorem prefix_eq_convolution {R : Type*} [CommSemiring R] {f : ℕ → R}
    (hf : CompletelyMultiplicative f) {n : ℕ} (hn : 0 < n) :
    prefixSum f n = (arith f * arith (totativeSum f)) n := by
  classical
  rw [prefixSum, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => arith f a * arith (totativeSum f) b)]
  rw [← sum_fiberwise_of_maps_to (g := fun k => k.gcd n) (t := n.divisors)
    (fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k n, hn.ne'⟩) f]
  apply sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hq : d * (n / d) = n := Nat.mul_div_cancel' hdn
  have hq₀ : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd₀
  rw [arith_pos _ hd₀, arith_pos _ hq₀, totativeSum, mul_sum]
  symm
  refine sum_bij' (fun k _ => d * k) (fun k _ => k / d) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    refine ⟨⟨Nat.mul_pos hd₀ hk.1.1, ?_⟩, ?_⟩
    · simpa only [hq] using Nat.mul_le_mul_left d hk.1.2
    · conv_lhs => rw [← hq, Nat.gcd_mul_left, hk.2, mul_one]
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    have hdk : d ∣ k := hk.2 ▸ Nat.gcd_dvd_left k n
    exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hdk) hd₀,
      Nat.div_le_div_right hk.1.2⟩, hk.2 ▸ Nat.coprime_div_gcd_div_gcd
        (Nat.gcd_pos_of_pos_right k hn)⟩
  · intro k _
    simp [Nat.mul_div_cancel_left _ hd₀]
  · intro k hk
    exact Nat.mul_div_cancel' ((mem_filter.mp hk).2 ▸ Nat.gcd_dvd_left k n)
  · intro k hk
    exact (hf.2 d k hd₀ (mem_Icc.mp (mem_filter.mp hk).1).1).symm

section Generation

variable {R : Type*} [CommRing R]

def smoothPart (f G : ℕ → R) : ArithmeticFunction R := arith f * arith G

def error (f G : ℕ → R) (n : ℕ) : R := totativeSum f n - G n

def correction (f G : ℕ → R) (n : ℕ) : R :=
  ∑ ab ∈ n.divisorsAntidiagonal, f ab.1 * error f G ab.2

theorem smoothPart_multiplicative {f G : ℕ → R} (hf : CompletelyMultiplicative f)
    (hG₁ : G 1 = 1)
    (hG : ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → G (m * n) = G m * G n) :
    (smoothPart f G).IsMultiplicative :=
  (arith_multiplicative hf.1 (fun m n hm hn _ => hf.2 m n hm hn)).mul
    (arith_multiplicative hG₁ hG)

theorem prefix_eq_smoothPart_add_correction {f G : ℕ → R}
    (hf : CompletelyMultiplicative f) {n : ℕ} (hn : 0 < n) :
    prefixSum f n = smoothPart f G n + correction f G n := by
  rw [prefix_eq_convolution hf hn, smoothPart, correction, ArithmeticFunction.mul_apply,
    ArithmeticFunction.mul_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro ab hab
  obtain ⟨a, b⟩ := ab
  have hab' := (Nat.mem_divisorsAntidiagonal.mp hab).1
  have hp : 0 < a * b := hab' ▸ hn
  simp only [arith_pos _ (Nat.pos_of_mul_pos_left hp), arith_pos _ (Nat.pos_of_mul_pos_right hp),
    error, ← mul_add, add_sub_cancel]

private theorem composite_f {f : ℕ → R} (hf : CompletelyMultiplicative f)
    (A : Subring R) {n m : ℕ} (hn : 30 < n) (hm : 1 < m) (hmn : m ≤ n + 3)
    (hc : ¬ m.Prime) (ih : ∀ k < n, 0 < k → f k ∈ A) : f m ∈ A := by
  obtain ⟨a, ⟨b, rfl⟩, ha, hab⟩ := Nat.exists_dvd_of_not_prime hm hc
  have ha' : 1 < a := by
    cases a <;> simp_all; omega
  have hb' : 1 < b := by
    by_contra h
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp_all
  have hal : a < n := by
    have := Nat.mul_le_mul_left a (show 2 ≤ b by omega)
    omega
  have hbl : b < n := by
    have := Nat.mul_le_mul_right b (show 2 ≤ a by omega)
    omega
  rw [hf.2 a b (by omega) (by omega)]
  exact A.mul_mem (ih a hal (by omega)) (ih b hbl (by omega))

private theorem even_anchor {m : ℕ} (hm : 0 < m) (he : 2 ∣ m)
    (hp : ¬ ∃ k : ℕ, m = 2 ^ k) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a.Coprime b ∧ a * b = m := by
  obtain ⟨k, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hk : k ≠ 0 := by
    rintro rfl
    simp at he
    obtain ⟨c, hc⟩ := hb
    omega
  have hb' : 1 < b := by
    have : b ≠ 1 := fun h => hp ⟨k, by simp [h]⟩
    obtain ⟨c, hc⟩ := hb
    omega
  refine ⟨2 ^ k, b, one_lt_pow₀ (by decide) hk, hb', ?_, rfl⟩
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨c, hc⟩ := hb; omega)).pow_left k

private theorem prime_anchor {p : ℕ} (hp : p.Prime) (hpl : 30 < p) :
    ∃ m a b : ℕ, p < m ∧ m ≤ p + 3 ∧ 1 < a ∧ 1 < b ∧ a.Coprime b ∧ a * b = m ∧
      ∀ k, p < k → k ≤ m → ¬ k.Prime := by
  have he : 2 ∣ p + 1 := by obtain ⟨c, hc⟩ := hp.odd_of_ne_two (by omega); omega
  have composite : ∀ {q d : ℕ}, 1 < d → d < q → d ∣ q → ¬ q.Prime :=
    fun hd hdq hdvd h => (h.eq_one_or_self_of_dvd _ hdvd).elim (by omega) (by omega)
  by_cases h : ∃ k : ℕ, p + 1 = 2 ^ k
  · obtain ⟨k, hk⟩ := h
    have hk₀ : k ≠ 0 := by rintro rfl; simp at hk; omega
    have hn₃ : ¬ 3 ∣ p + 1 := by
      rw [hk]
      exact fun hd => (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
    have h₃ : 3 ∣ p + 2 := by
      have hnp : ¬ 3 ∣ p := fun hd => composite (by decide : 1 < 3) (by omega) hd hp
      simp only [Nat.dvd_iff_mod_eq_zero] at hnp hn₃ ⊢
      rw [Nat.add_mod p 1 3] at hn₃
      rw [Nat.add_mod p 2 3]
      have hr := Nat.mod_lt p (by decide : 0 < 3)
      interval_cases hrem : p % 3 <;> simp_all
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
    rw [pow_succ] at hk
    have ht : t ≠ 0 := by rintro rfl; simp at hk; omega
    have he' : 2 ∣ 2 ^ t := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
      exact ⟨2 ^ j, by rw [pow_succ, mul_comm]⟩
    have hab : 2 * (2 ^ t + 1) = p + 3 := by omega
    have hb : 1 < 2 ^ t + 1 := by have := pow_pos (by decide : 0 < (2 : ℕ)) t; omega
    refine ⟨p + 3, 2, 2 ^ t + 1, by omega, le_rfl, by decide, hb,
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega), hab, ?_⟩
    intro q hq hqm
    rcases (show q = p + 1 ∨ q = p + 2 ∨ q = p + 3 by omega) with rfl | rfl | rfl
    · exact composite (by decide : 1 < 2) (by omega) he
    · exact composite (by decide : 1 < 3) (by omega) h₃
    · exact composite (by decide : 1 < 2) (by omega) (hab ▸ dvd_mul_right _ _)
  · obtain ⟨a, b, ha, hb, hc, hab⟩ := even_anchor (by omega) he h
    refine ⟨p + 1, a, b, by omega, by omega, ha, hb, hc, hab, ?_⟩
    intro q hq hqm
    have : q = p + 1 := by omega
    exact this ▸ composite (by decide : 1 < 2) (by omega) he

theorem values_mem_subring {f G : ℕ → R} (A : Subring R) (hf : CompletelyMultiplicative f)
    (hG₁ : G 1 = 1)
    (hG : ∀ m n, 0 < m → 0 < n → Nat.Coprime m n → G (m * n) = G m * G n)
    (hinit : ∀ n, 0 < n → n ≤ 30 → f n ∈ A ∧ smoothPart f G n ∈ A)
    (hE : ∀ n, 0 < n → error f G n ∈ A) :
    ∀ n, 0 < n → f n ∈ A ∧ smoothPart f G n ∈ A ∧ totativeSum f n ∈ A ∧ G n ∈ A := by
  have hH := smoothPart_multiplicative hf hG₁ hG
  have hE₁ : error f G 1 = 0 := by simp [error, totativeSum, hf.1, hG₁]
  have all : ∀ n, 0 < n → f n ∈ A ∧ smoothPart f G n ∈ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hsmall : n ≤ 30
      · exact hinit n hn hsmall
      have hlarge : 30 < n := by omega
      have hcomp : ∀ m, 1 < m → m ≤ n + 3 → ¬ m.Prime → f m ∈ A :=
        fun m hm hmn hc => composite_f hf A hlarge hm hmn hc (fun k hk hkp => (ih k hk hkp).1)
      have hcorr : ∀ m, 0 < m → m ≤ n + 3 → correction f G m ∈ A := by
        intro m hm hmn
        apply A.sum_mem
        rintro ⟨a, b⟩ hab
        have heq : a * b = m := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have hp : 0 < a * b := heq ▸ hm
        have ha := Nat.pos_of_mul_pos_right hp
        have hb := Nat.pos_of_mul_pos_left hp
        by_cases hb₁ : b = 1
        · simp [hb₁, hE₁]
        · have hab' := Nat.mul_le_mul_left a (show 2 ≤ b by omega)
          exact A.mul_mem (ih a (by omega) ha).1 (hE b hb)
      have hprev : prefixSum f (n - 1) ∈ A := by
        apply A.sum_mem
        intro k hk
        have := mem_Icc.mp hk
        exact (ih k (by omega) (by omega)).1
      have hnF : prefixSum f n = prefixSum f (n - 1) + f n := by
        have hs := sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1) f
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hs
      have hfn : f n ∈ A := by
        by_cases hp : n.Prime
        · obtain ⟨m, a, b, hnm, hmn, ha, hb, hc, hab, ht⟩ := prime_anchor hp hlarge
          have ha' := Nat.mul_le_mul_left a (show 2 ≤ b by omega)
          have hb' := Nat.mul_le_mul_right b (show 2 ≤ a by omega)
          have hFm : prefixSum f m ∈ A := by
            rw [prefix_eq_smoothPart_add_correction hf (by omega : 0 < m), ← hab,
              hH.map_mul_of_coprime hc, hab]
            exact A.add_mem (A.mul_mem (ih a (by omega) (by omega)).2
              (ih b (by omega) (by omega)).2) (hcorr m (by omega) hmn)
          have htail : (∑ k ∈ Icc (n + 1) m, f k) ∈ A := by
            apply A.sum_mem
            intro k hk
            have := mem_Icc.mp hk
            exact hcomp k (by omega) (by omega) (ht k (by omega) (by omega))
          have hsplit : Icc 1 m = Icc 1 n ∪ Icc (n + 1) m := by
            ext k
            simp only [mem_Icc, mem_union]
            omega
          have hdisj : Disjoint (Icc 1 n) (Icc (n + 1) m) := by
            refine disjoint_left.mpr fun k hl hr => ?_
            have := (mem_Icc.mp hl).2
            have := (mem_Icc.mp hr).1
            omega
          have hFm' : prefixSum f m = prefixSum f (n - 1) + f n + ∑ k ∈ Icc (n + 1) m, f k := by
            unfold prefixSum at hnF ⊢
            rw [hsplit, sum_union hdisj, hnF]
          convert A.sub_mem (A.sub_mem hFm htail) hprev using 1
          rw [hFm']
          abel
        · exact hcomp n (by omega) (by omega) hp
      refine ⟨hfn, ?_⟩
      have hFn : prefixSum f n ∈ A := hnF ▸ A.add_mem hprev hfn
      have hdec := prefix_eq_smoothPart_add_correction (G := G) hf hn
      convert A.sub_mem hFn (hcorr n hn (by omega)) using 1
      rw [hdec, add_sub_cancel_right]
  intro n hn
  have hP : totativeSum f n ∈ A := by
    apply A.sum_mem
    intro k hk
    exact (all k (mem_Icc.mp (mem_filter.mp hk).1).1).1
  refine ⟨(all n hn).1, (all n hn).2, hP, ?_⟩
  convert A.sub_mem hP (hE n hn) using 1
  simp [error]

end Generation

section Specialization

private theorem int_isJacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    apply le_antisymm _ bot_le
    intro x hx
    by_contra hxb
    have hx₀ : x ≠ 0 := by simpa using hxb
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    let _ : Fact p.Prime := ⟨hprime⟩
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have hx' := Ideal.mem_sInf.mp hx ⟨bot_le, hmax⟩
    have hd : (p : ℤ) ∣ x := Ideal.mem_span_singleton.mp hx'
    have hd' : p ∣ x.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hx₀) hd'
    omega
  · let _ := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finite_field_of_finiteType (K : Type*) [Field K]
    [Algebra.FiniteType ℤ K] : Finite K := by
  let _ := int_isJacobson
  let _ := finite_of_finite_type_of_isJacobsonRing ℤ K
  let I := (⊥ : Ideal K).comap (algebraMap ℤ K)
  have hI : I.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (⊥ : Ideal K)
  have hI₀ : I ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hI Int.not_isField
  have : NeZero (ringChar K) := ⟨by
    intro h
    have : CharP K 0 := ⟨by simpa only [h] using ringChar.spec K⟩
    have : CharZero K := CharP.charP_to_charZero K
    apply hI₀
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : (x : K) = 0 := by simpa [I] using hx
    simpa using hx'⟩
  let _ := ZMod.algebra K (ringChar K)
  let _ := Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

theorem exists_finite_specialization {K : Type u} [Field K] {f : ℕ → K}
    (hf : CompletelyMultiplicative f) (he : EventuallyMultiplicativeTotativeSum f)
    (a b : ℕ) (hu : f a * (f b - 1) ≠ 0) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (g : ℕ → k),
      CompletelyMultiplicative g ∧ EventuallyMultiplicativeTotativeSum g ∧
        g a * (g b - 1) ≠ 0 := by
  obtain ⟨G, hG₁, hG, N, hN⟩ := he
  let v := (f a * (f b - 1))⁻¹
  let S : Set K :=
    insert v ((Set.range fun i : Fin 31 => f i) ∪
      (Set.range fun i : Fin 31 => smoothPart f G i) ∪
      (Set.range fun i : Fin (N + 1) => error f G i))
  let A := Algebra.adjoin ℤ S
  have hgen : ∀ x ∈ S, x ∈ A := fun _ hx => Algebra.subset_adjoin hx
  have hinit : ∀ n, 0 < n → n ≤ 30 → f n ∈ A.toSubring ∧ smoothPart f G n ∈ A.toSubring := by
    intro n _ hn
    exact ⟨hgen _ (Or.inr (Or.inl (Or.inl ⟨⟨n, by omega⟩, rfl⟩))),
      hgen _ (Or.inr (Or.inl (Or.inr ⟨⟨n, by omega⟩, rfl⟩)))⟩
  have hErr : ∀ n, error f G n ∈ A.toSubring := by
    intro n
    by_cases hn : n < N
    · exact hgen _ (Or.inr (Or.inr ⟨⟨n, by omega⟩, rfl⟩))
    · simp [error, hN n (by omega)]
  have hvals := values_mem_subring A.toSubring hf hG₁ hG hinit (fun n _ => hErr n)
  let fA (n : ℕ) : A :=
    ⟨f n, by
      cases n with
      | zero => exact hgen _ (Or.inr (Or.inl (Or.inl ⟨0, rfl⟩)))
      | succ n => exact (hvals _ (by omega)).1⟩
  let GA (n : ℕ) : A :=
    ⟨G n, by
      cases n with
      | zero =>
        have h := A.toSubring.neg_mem (hErr 0)
        simpa [error, totativeSum] using h
      | succ n => exact (hvals _ (by omega)).2.2.2⟩
  let vA : A := ⟨v, hgen v (Or.inl rfl)⟩
  let _ : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _) |>.insert v)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let _ := hM
  let _ := Ideal.Quotient.field M
  let qAlg : Algebra ℤ (A ⧸ M) := Ideal.Quotient.algebra ℤ
  have hft : @Algebra.FiniteType ℤ (A ⧸ M) _ _ qAlg :=
    Algebra.FiniteType.quotient ℤ M
  have hcanonical : qAlg = Ring.toIntAlgebra (A ⧸ M) := Subsingleton.elim _ _
  have hft' : @Algebra.FiniteType ℤ (A ⧸ M) _ _ (Ring.toIntAlgebra (A ⧸ M)) :=
    hcanonical ▸ hft
  let _ := @finite_field_of_finiteType (A ⧸ M) _ hft'
  let q := Ideal.Quotient.mk M
  have hGsum : ∀ n ≥ N, totativeSum fA n = GA n := by
    intro n hn
    apply Subtype.ext
    change A.val (totativeSum fA n) = G n
    rw [totativeSum, map_sum]
    exact hN n hn
  refine ⟨A ⧸ M, inferInstance, inferInstance, fun n => q (fA n), ⟨?_, ?_⟩,
    ⟨fun n => q (GA n), ?_, ?_, N, ?_⟩, ?_⟩
  · rw [← q.map_one]
    exact congrArg q (show fA 1 = 1 from Subtype.ext hf.1)
  · intro m n hm hn
    rw [← map_mul]
    exact congrArg q (Subtype.ext (hf.2 m n hm hn))
  · rw [← q.map_one]
    exact congrArg q (show GA 1 = 1 from Subtype.ext hG₁)
  · intro m n hm hn hc
    rw [← map_mul]
    exact congrArg q (Subtype.ext (hG m n hm hn hc))
  · intro n hn
    simpa only [totativeSum, map_sum] using congrArg q (hGsum n hn)
  · have huv : (fA a * (fA b - 1)) * vA = 1 := Subtype.ext (mul_inv_cancel₀ hu)
    have hq := congrArg q huv
    simp only [map_mul, map_sub, map_one] at hq
    intro hz
    simp [hz] at hq

/-- Finite-field rigidity implies rigidity over every field in the same universe. -/
theorem reduce_to_finite_fields
    (hfinite : ∀ (k : Type u) [Field k] [Finite k] (g : ℕ → k),
      CompletelyMultiplicative g → EventuallyMultiplicativeTotativeSum g → Rigid g)
    {K : Type u} [Field K] {f : ℕ → K}
    (hf : CompletelyMultiplicative f) (he : EventuallyMultiplicativeTotativeSum f) : Rigid f := by
  by_cases hzero : ∀ n, 1 < n → f n = 0
  · left
    intro n hn
    by_cases h : n = 1
    · simpa [h] using hf.1
    · simpa [h] using hzero n (by omega)
  by_cases hone : ∀ n, 0 < n → f n = 1
  · exact Or.inr hone
  push Not at hzero hone
  obtain ⟨a, ha, hfa⟩ := hzero
  obtain ⟨b, hb, hfb⟩ := hone
  obtain ⟨k, hk, hfin, g, hg, hge, hne⟩ :=
    exists_finite_specialization hf he a b (mul_ne_zero hfa (sub_ne_zero.mpr hfb))
  let _ := hk
  let _ := hfin
  rcases hfinite k g hg hge with hg₀ | hg₁
  · exact False.elim (hne (by simp [hg₀ a (by omega), show a ≠ 1 by omega]))
  · exact False.elim (hne (by simp [hg₁ b hb]))

end Specialization

section ZeroPrime

variable {K : Type*} [Field K] {f G : ℕ → K}

private theorem f_mul_pow (hf : CompletelyMultiplicative f) {a : ℕ} (ha : 0 < a)
    (j : ℕ) : f (a ^ j) = f a ^ j := by
  induction j with
  | zero => simpa using hf.1
  | succ j ih => rw [pow_succ, hf.2 _ _ (pow_pos ha _) ha, ih, pow_succ]

private theorem f_at_mul_div (hf : CompletelyMultiplicative f) {d n : ℕ}
    (hd : d ∣ n) (hn : 0 < n) : f n = f d * f (n / d) := by
  have hd₀ := Nat.pos_of_dvd_of_pos hd hn
  have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hd₀
  simpa only [Nat.mul_div_cancel' hd] using hf.2 d (n / d) hd₀ hq

private theorem f_ne_zero_iff (hf : CompletelyMultiplicative f) {n : ℕ} (hn : 0 < n) :
    f n ≠ 0 ↔ ∀ p, p.Prime → p ∣ n → f p ≠ 0 := by
  constructor
  · intro h p _ hp he
    exact h (by rw [f_at_mul_div hf hp hn, he, zero_mul])
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      by_cases h₁ : n = 1
      · simp [h₁, hf.1]
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h₁
      have hq : n / p ∣ n := ⟨p, (Nat.div_mul_cancel hd).symm⟩
      rw [f_at_mul_div hf hd hn]
      exact mul_ne_zero (h p hp hd)
        (ih _ (Nat.div_lt_self hn hp.one_lt)
          (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos) (fun q hq₁ hq₂ => h q hq₁ (hq₂.trans hq)))

private theorem prefixSum_succ (f : ℕ → K) (n : ℕ) :
    prefixSum f (n + 1) = prefixSum f n + f (n + 1) :=
  sum_Icc_succ_top (by omega) f

private theorem coprime_one_add_of_dvd {a m : ℕ} (h : m ∣ a) : (a + 1).Coprime m := by
  simpa using (Nat.add_coprime_iff_right h).2 (Nat.coprime_one_left m)

private theorem coprime_sub_one_of_dvd {a m : ℕ} (ha : 0 < a) (h : m ∣ a) :
    (a - 1).Coprime m := by
  by_contra hnc
  obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpa : p ∣ a := hp₂.trans h
  have := Nat.dvd_sub hpa hp₁
  rw [show a - (a - 1) = 1 by omega, Nat.dvd_one] at this
  exact hp.ne_one this

private theorem finite_supported_primes (hf : CompletelyMultiplicative f)
    (he : EventuallyMultiplicativeTotativeSum f)
    (hfin : {p : ℕ | p.Prime ∧ f p ≠ 0}.Finite) :
    ∀ n, 1 < n → f n = 0 := by
  classical
  intro n hn
  by_contra hfn
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hpS : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr
    ⟨hp, (f_ne_zero_iff hf (by omega)).mp hfn p hp hpn⟩
  let Q := ∏ q ∈ hfin.toFinset, q
  have hQ₀ : 0 < Q := prod_pos fun q hq => (hfin.mem_toFinset.mp hq).1.pos
  have hQ₁ : 1 < Q :=
    hp.one_lt.trans_le (Nat.le_of_dvd hQ₀ (dvd_prod_of_mem id hpS))
  have hQ : f Q ≠ 0 := by
    have hprod : ∀ s : Finset ℕ, (∀ k ∈ s, 0 < k ∧ f k ≠ 0) → f (∏ k ∈ s, k) ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hf.1]
      | insert a s ha ih =>
        intro h
        rw [prod_insert ha, hf.2 _ _ (h a (mem_insert_self _ _)).1
          (prod_pos fun k hk => (h k (mem_insert_of_mem hk)).1)]
        exact mul_ne_zero (h a (mem_insert_self _ _)).2
          (ih fun k hk => h k (mem_insert_of_mem hk))
    exact hprod _ fun k hk => ⟨(hfin.mem_toFinset.mp hk).1.pos, (hfin.mem_toFinset.mp hk).2⟩
  have hdiv : ∀ p, p.Prime → f p ≠ 0 → p ∣ Q :=
    fun p hp hfp => dvd_prod_of_mem id (hfin.mem_toFinset.mpr ⟨hp, hfp⟩)
  have hv : ∀ k, 1 < k → k.Coprime Q → f k = 0 := by
    intro k hk hc
    by_contra hz
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, hpk, hdiv p hp ((f_ne_zero_iff hf (by omega)).mp hz p hp hpk)⟩) hc
  have hP : ∀ m, 0 < m → Q ∣ m → totativeSum f m = 1 := by
    intro m hm hqm
    rw [totativeSum, sum_eq_single 1]
    · exact hf.1
    · intro k hk hk₁
      obtain ⟨hk₀, hc⟩ := mem_filter.mp hk
      exact hv k (by have := (mem_Icc.mp hk₀).1; omega) (hc.coprime_dvd_right hqm)
    · intro hh
      exact (hh (by simp [show 1 ≤ m by omega])).elim
  have hF : ∀ s, s.Coprime Q → prefixSum f s = totativeSum f s := by
    intro s hs
    rw [totativeSum, sum_filter, prefixSum]
    apply sum_congr rfl
    intro k hk
    split_ifs with hc
    · rfl
    · by_contra hz
      obtain ⟨p, hp, hpk, hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hk₀ := (mem_Icc.mp hk).1
      have hfp := (f_ne_zero_iff hf hk₀).mp hz p hp hpk
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hps, hdiv p hp hfp⟩) hs
  obtain ⟨G, _, hG, N, hN⟩ := he
  let x := Q ^ (N + 2)
  have hx : N + 2 < x := Nat.lt_pow_self hQ₁
  have hxQ : Q ∣ x := ⟨Q ^ (N + 1), by dsimp [x]; rw [pow_succ, mul_comm]⟩
  have hxG : G x = 1 := (hN x (by omega)).symm.trans (hP x (by omega) hxQ)
  have htail : ∀ s, N ≤ s → 0 < s → s.Coprime Q → prefixSum f s = 1 := by
    intro s hs hs₀ hc
    have ht := hP (x * s) (Nat.mul_pos (by omega) hs₀) (hxQ.trans (dvd_mul_right x s))
    have hxsl : N ≤ x * s := le_trans (by omega : N ≤ x) (Nat.le_mul_of_pos_right x hs₀)
    rw [hN _ hxsl, hG _ _ (by omega) hs₀ (hc.pow_right _).symm, hxG, one_mul] at ht
    rw [hF s hc, hN s hs, ht]
  have hl := htail (x - 1) (by omega) (by omega) (coprime_sub_one_of_dvd (by omega) hxQ)
  have hrc := coprime_one_add_of_dvd hxQ
  have hr := htail (x + 1) (by omega) (by omega) hrc
  have hs := prefixSum_succ f (x - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x), hl] at hs
  rw [prefixSum_succ, hs, hv _ (by omega) hrc, add_zero] at hr
  have hz : f x = 0 := add_left_cancel (show 1 + f x = 1 + 0 by simpa using hr)
  change f (Q ^ (N + 2)) = 0 at hz
  rw [f_mul_pow hf hQ₀] at hz
  exact pow_ne_zero _ hQ hz

private theorem error_one (hf : CompletelyMultiplicative f) (hG : G 1 = 1) :
    error f G 1 = 0 := by
  simp [error, totativeSum, hf.1, hG]

private theorem correction_eq_sum {N n : ℕ}
    (hN : ∀ d ≥ N, totativeSum f d = G d) (hn : 0 < n) :
    correction f G n = ∑ d ∈ (Icc 1 N).filter (· ∣ n), f (n / d) * error f G d := by
  rw [correction, ← Nat.map_div_left_divisors, sum_map]
  symm
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn.ne'⟩
  · intro d hd h
    have hdn := (Nat.mem_divisors.mp hd).1
    have hd₀ := Nat.pos_of_dvd_of_pos hdn hn
    have hdN : N ≤ d := by
      by_contra! hlt
      exact h (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₀, hlt.le⟩, hdn⟩)
    simp [error, hN d hdN]

private theorem correction_mul_of_coprime {N M a u : ℕ}
    (hf : CompletelyMultiplicative f) (hN : ∀ d ≥ N, totativeSum f d = G d)
    (hM : ∀ d ∈ Icc 1 N, d ∣ M) (hu : u.Coprime M) (ha : 0 < a) (hu₀ : 0 < u) :
    correction f G (a * u) = correction f G a * f u := by
  rw [correction_eq_sum hN (Nat.mul_pos ha hu₀), correction_eq_sum hN ha, sum_mul]
  have hset : (Icc 1 N).filter (· ∣ a * u) = (Icc 1 N).filter (· ∣ a) := by
    ext d
    simp only [mem_filter]
    exact and_congr_right fun hd => ⟨
      (hu.coprime_dvd_right (hM d hd)).symm.dvd_of_dvd_mul_right,
      fun h => h.trans (dvd_mul_right a u)⟩
  rw [hset]
  apply sum_congr rfl
  intro d hd
  have hda := (mem_filter.mp hd).2
  have hd₀ := (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [Nat.mul_comm a u, Nat.mul_div_assoc u hda,
    hf.2 _ _ hu₀ (Nat.div_pos (Nat.le_of_dvd ha hda) hd₀)]
  ring

private theorem prefixSum_rough {N M u : ℕ}
    (hf : CompletelyMultiplicative f) (hG₁ : G 1 = 1)
    (hN : ∀ d ≥ N, totativeSum f d = G d) (hM : ∀ d ∈ Icc 1 N, d ∣ M)
    (hu : u.Coprime M) (hu₀ : 0 < u) : prefixSum f u = smoothPart f G u := by
  have hc := correction_mul_of_coprime hf hN hM hu (by decide : 0 < 1) hu₀
  simp [correction, error_one hf hG₁] at hc
  change correction f G u = 0 at hc
  rw [prefix_eq_smoothPart_add_correction (G := G) hf hu₀, hc, add_zero]

private theorem dyadic_scale {N J B t n : ℕ}
    (hf : CompletelyMultiplicative f) (hH : (smoothPart f G).IsMultiplicative)
    (hN : ∀ d ≥ N, totativeSum f d = G d) (hB : ∀ d ∈ Icc 1 N, d ∣ 2 ^ J * B)
    (hn : Odd n) (hn₀ : 0 < n) (hd : B ∣ n) :
    prefixSum f (2 ^ (J + t) * n) =
      smoothPart f G (2 ^ (J + t)) * smoothPart f G n +
        f 2 ^ t * correction f G (2 ^ J * n) := by
  have hcop : (2 : ℕ).Coprime n :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨a, ha⟩ := hn; omega)
  have hpos : 0 < (2 : ℕ) ^ J * n := Nat.mul_pos (by positivity) hn₀
  rw [prefix_eq_smoothPart_add_correction (G := G) hf (Nat.mul_pos (by positivity) hn₀),
    hH.map_mul_of_coprime (hcop.pow_left (J + t))]
  congr 1
  rw [show (2 : ℕ) ^ (J + t) * n = 2 ^ t * (2 ^ J * n) by rw [add_comm, pow_add, mul_assoc]]
  rw [correction_eq_sum hN (Nat.mul_pos (by positivity) hpos), correction_eq_sum hN hpos, mul_sum]
  have hsmall : ∀ d ∈ Icc 1 N, d ∣ 2 ^ J * n :=
    fun d h => (hB d h).trans (Nat.mul_dvd_mul_left _ hd)
  rw [filter_true_of_mem fun d h => (hsmall d h).trans (dvd_mul_left _ _),
    filter_true_of_mem hsmall]
  apply sum_congr rfl
  intro d hd
  rw [Nat.mul_div_assoc _ (hsmall d hd),
    hf.2 _ _ (by positivity) (Nat.div_pos (Nat.le_of_dvd hpos (hsmall d hd)) (mem_Icc.mp hd).1),
    f_mul_pow hf (by decide : 0 < 2), mul_assoc]

private theorem repeated_shift [Finite K] {N J B : ℕ}
    (hf : CompletelyMultiplicative f) (hG₁ : G 1 = 1)
    (hH : (smoothPart f G).IsMultiplicative)
    (hN : ∀ d ≥ N, totativeSum f d = G d) (hB : ∀ d ∈ Icc 1 N, d ∣ 2 ^ J * B)
    (hJ : 0 < J) (L : ℕ) :
    ∃ i j, L ≤ i ∧ i < j ∧ ∀ n, Odd n → 0 < n → B ∣ n →
      f (2 ^ i * n + 1) = f (2 ^ j * n + 1) := by
  let T (t n : ℕ) := prefixSum f (2 ^ (J + t) * n + 1)
  let D := f 2 - correction f G 2
  let C := smoothPart f G 2 - D
  have hrec : ∀ t n, 0 < n → B ∣ n →
      T (t + 1) n = C * T t n + D * prefixSum f (2 ^ (J + t) * n) := by
    intro t n hn₀ hbn
    let u := 2 ^ (J + t) * n + 1
    have hu : 0 < u := by dsimp [u]; omega
    have htwo : 2 ∣ (2 : ℕ) ^ (J + t) :=
      dvd_pow_self _ (by omega : J + t ≠ 0)
    have hB' : u.Coprime B := coprime_one_add_of_dvd (hbn.trans (dvd_mul_left _ _))
    have h₂ : u.Coprime 2 := coprime_one_add_of_dvd (htwo.trans (dvd_mul_right _ _))
    have hrough := (h₂.pow_right J).mul_right hB'
    have hmul := prefix_eq_smoothPart_add_correction (G := G) hf
      (Nat.mul_pos (by decide : 0 < 2) hu)
    rw [hH.map_mul_of_coprime h₂.symm, ← prefixSum_rough hf hG₁ hN hB hrough hu,
      correction_mul_of_coprime hf hN hB hrough (by decide : 0 < 2) hu] at hmul
    have hx : (2 : ℕ) ^ (J + (t + 1)) * n + 1 + 1 = 2 * u := by
      dsimp [u]
      rw [show J + (t + 1) = J + t + 1 by omega, pow_succ]
      ring
    have hstep := prefixSum_succ f (2 ^ (J + (t + 1)) * n + 1)
    rw [hx, hf.2 2 u (by decide) hu] at hstep
    have hprev := prefixSum_succ f (2 ^ (J + t) * n)
    dsimp [T, C, D]
    change prefixSum f u = prefixSum f (2 ^ (J + t) * n) + f u at hprev
    change prefixSum f (2 ^ (J + (t + 1)) * n + 1) =
      (smoothPart f G 2 - (f 2 - correction f G 2)) * prefixSum f u +
      (f 2 - correction f G 2) * prefixSum f (2 ^ (J + t) * n)
    rw [hprev] at hmul ⊢
    linear_combination hstep.symm + hmul
  -- Three coefficients suffice for every dyadic scale on the chosen class of n.
  have ht : ∀ t, ∃ v : K × K × K, ∀ n, Odd n → 0 < n → B ∣ n →
      T t n = v.1 * T 0 n + v.2.1 * smoothPart f G n +
        v.2.2 * correction f G (2 ^ J * n) := by
    intro t
    induction t with
    | zero => exact ⟨(1, 0, 0), by simp⟩
    | succ t ih =>
      obtain ⟨⟨a, b, c⟩, hv⟩ := ih
      refine ⟨(C * a, C * b + D * smoothPart f G (2 ^ (J + t)), C * c + D * f 2 ^ t), ?_⟩
      intro n hn hn₀ hd
      rw [hrec t n hn₀ hd, hv n hn hn₀ hd, dyadic_scale hf hH hN hB hn hn₀ hd]
      dsimp
      ring
  have hw : ∀ t, ∃ v : K × K × K, ∀ n, Odd n → 0 < n → B ∣ n →
      f (2 ^ (J + t) * n + 1) = v.1 * T 0 n + v.2.1 * smoothPart f G n +
        v.2.2 * correction f G (2 ^ J * n) := by
    intro t
    obtain ⟨⟨a, b, c⟩, hv⟩ := ht t
    refine ⟨(a, b - smoothPart f G (2 ^ (J + t)), c - f 2 ^ t), ?_⟩
    intro n hn hn₀ hd
    have hs := prefixSum_succ f (2 ^ (J + t) * n)
    change T t n = _ at hs
    rw [hv n hn hn₀ hd, dyadic_scale hf hH hN hB hn hn₀ hd] at hs
    dsimp
    linear_combination -hs
  choose v hv using hw
  obtain ⟨a, b, hab, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => v (L + k))
  have pair (a b : ℕ) (h : a < b) (he : v (L + a) = v (L + b)) :
      ∃ i j, L ≤ i ∧ i < j ∧ ∀ n, Odd n → 0 < n → B ∣ n →
        f (2 ^ i * n + 1) = f (2 ^ j * n + 1) := by
    refine ⟨J + (L + a), J + (L + b), by omega, by omega, ?_⟩
    intro n hn hn₀ hd
    rw [hv _ n hn hn₀ hd, hv _ n hn hn₀ hd, he]
  rcases lt_or_gt_of_ne hab with h | h
  · exact pair a b h heq
  · exact pair b a h heq.symm

private theorem exists_supported_dyadic (hf : CompletelyMultiplicative f) {B : ℕ}
    (hB : 0 < B) (hBo : Odd B) (hsup : {p : ℕ | p.Prime ∧ f p ≠ 0}.Infinite) :
    ∃ s, 2 ≤ s ∧ ∀ i ≥ s, ∃ n, Odd n ∧ 0 < n ∧ B ∣ n ∧ f (2 ^ i * n + 1) ≠ 0 := by
  obtain ⟨q, ⟨hq, hqf⟩, hqd⟩ := hsup.exists_notMem_finset (4 * B).divisors
  have hc : q.Coprime (4 * B) :=
    hq.coprime_iff_not_dvd.mpr fun h => hqd (Nat.mem_divisors.mpr ⟨h, by positivity⟩)
  let w := q ^ (4 * B).totient
  have hw : 1 < w := one_lt_pow₀ hq.one_lt (Nat.totient_pos.mpr (by positivity)).ne'
  have hwf : f w ≠ 0 := by
    dsimp [w]
    rw [f_mul_pow hf hq.pos]
    exact pow_ne_zero _ hqf
  have hwb : 4 * B ∣ w - 1 := (Nat.ModEq.pow_totient hc).symm.dvd'
  obtain ⟨s, n, hn, hsn⟩ := Nat.exists_eq_two_pow_mul_odd (n := w - 1) (by omega)
  have hn₂ : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by obtain ⟨a, ha⟩ := hn; omega)).symm
  have hs : 2 ≤ s := by
    have h₄ : (2 : ℕ) ^ 2 ∣ 2 ^ s * n := by
      rw [← hsn]
      exact (dvd_mul_right (4 : ℕ) B).trans hwb
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      ((hn₂.pow_right 2).symm.dvd_of_dvd_mul_right h₄)
  have hnB : B ∣ n := by
    have hBc : B.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by obtain ⟨a, ha⟩ := hBo; omega)).symm
    exact (hBc.pow_right s).dvd_of_dvd_mul_left
      (hsn ▸ (dvd_mul_left B 4).trans hwb)
  refine ⟨s, hs, ?_⟩
  suffices ∀ t, ∃ n, Odd n ∧ 0 < n ∧ B ∣ n ∧ f (2 ^ (s + t) * n + 1) ≠ 0 by
    intro i hi
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact this t
  intro t
  induction t with
  | zero =>
    refine ⟨n, hn, by obtain ⟨a, ha⟩ := hn; omega, hnB, ?_⟩
    change f (2 ^ s * n + 1) ≠ 0
    rwa [← hsn, Nat.sub_add_cancel (by omega)]
  | succ t ih =>
    obtain ⟨m, hm, hm₀, hmB, hmf⟩ := ih
    let a : ℕ := 2 ^ (s + t - 1)
    have ha : (2 : ℕ) ^ (s + t) = a * 2 := by
      dsimp [a]
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hae : 2 ∣ a := dvd_pow_self _ (by omega : s + t - 1 ≠ 0)
    have ho : Odd (a * m + 1) := by
      obtain ⟨j, hj⟩ := hae.trans (dvd_mul_right a m)
      exact ⟨j, by omega⟩
    refine ⟨m * (a * m + 1), hm.mul ho, Nat.mul_pos hm₀ (by positivity),
      hmB.trans (dvd_mul_right _ _), ?_⟩
    have heq : (2 : ℕ) ^ (s + (t + 1)) * (m * (a * m + 1)) + 1 =
        (2 ^ (s + t) * m + 1) ^ 2 := by
      rw [show s + (t + 1) = s + t + 1 by omega, pow_succ, ha]
      ring
    rw [heq, f_mul_pow hf (by positivity)]
    exact pow_ne_zero _ hmf

private theorem finset_image_eq_of_injective {α : Type*} [DecidableEq α]
    (T : Finset α) {g : α → α} (hg : Function.Injective g) (h : ∀ z ∈ T, g z ∈ T) :
    T.image g = T :=
  eq_of_subset_of_card_le (image_subset_iff.mpr h) (card_image_of_injective T hg).ge

private theorem affine_closed_impossible {p : ℕ} [Fact p.Prime]
    (T : Finset (ZMod p)) (h₀ : 0 ∉ T) (hT : T.Nonempty)
    {v a b : ZMod p} (hv : v ≠ 1) (hv₀ : v ≠ 0)
    (hmul : ∀ z ∈ T, v * z ∈ T)
    (ha : a ≠ 0) (hb : b ≠ 0) (haff : ∀ z ∈ T, a * z - b ∈ T) : False := by
  classical
  let S := ∑ z ∈ T, z
  have h₁ := finset_image_eq_of_injective T (mul_right_injective₀ hv₀) hmul
  have hvs : v * S = S := by
    rw [show S = ∑ z ∈ T, z from rfl, mul_sum]
    conv_rhs => rw [← h₁, sum_image (mul_right_injective₀ hv₀).injOn]
  have hs : S = 0 := by
    apply (mul_eq_zero.mp (show (v - 1) * S = 0 by rw [sub_mul, one_mul, hvs, sub_self])).resolve_left
    exact sub_ne_zero.mpr hv
  have hinj : Function.Injective (fun z : ZMod p => a * z - b) := by
    intro x y h
    exact mul_left_cancel₀ ha (sub_left_inj.mp h)
  have himg := finset_image_eq_of_injective T hinj haff
  have heq : a * S - (T.card : ZMod p) * b = S := by
    rw [show S = ∑ z ∈ T, z from rfl, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    conv_rhs => rw [← himg, sum_image hinj.injOn]
  rw [hs, mul_zero, zero_sub, neg_eq_zero] at heq
  have hcard : T.card < p := by
    simpa only [ZMod.card] using card_lt_univ_of_notMem h₀
  exact (Nat.not_dvd_of_pos_of_lt hT.card_pos hcard)
    ((ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp heq).resolve_right hb))

private theorem finite_zero_primes [Finite K] (hf : CompletelyMultiplicative f)
    (he : EventuallyMultiplicativeTotativeSum f)
    (hsup : {p : ℕ | p.Prime ∧ f p ≠ 0}.Infinite) :
    {p : ℕ | p.Prime ∧ f p = 0}.Finite := by
  classical
  obtain ⟨G, hG₁, hG, N, hN⟩ := he
  have hH := smoothPart_multiplicative hf hG₁ hG
  obtain ⟨j₀, B, hBo, hB⟩ :=
    Nat.exists_eq_two_pow_mul_odd (Nat.factorial_pos N).ne'
  have hB₀ : 0 < B := by obtain ⟨k, hk⟩ := hBo; omega
  have hBJ : ∀ d ∈ Icc 1 N, d ∣ 2 ^ (j₀ + 1) * B := by
    intro d hd
    obtain ⟨hd₀, hdn⟩ := mem_Icc.mp hd
    have h := Nat.dvd_factorial hd₀ hdn
    rw [hB] at h
    exact h.trans ⟨2, by rw [pow_succ]; ring⟩
  obtain ⟨s, _, hs⟩ := exists_supported_dyadic hf hB₀ hBo hsup
  obtain ⟨i, j, hi, hij, hshift⟩ := repeated_shift hf hG₁ hH hN hBJ (by omega) s
  obtain ⟨n₀, hno, hn₀, hnB, hnf⟩ := hs i hi
  let x₀ := 2 ^ i * n₀ + 1
  let y₀ := 2 ^ j * n₀ + 1
  -- This modulus preserves the input's exact dyadic scale and puts every output in class 1.
  let L := 2 ^ (i + 1) * B
  let c : ℕ := 2 ^ (j - i)
  have hc : 1 < c := one_lt_pow₀ (by decide) (by omega : j - i ≠ 0)
  have hci : c * 2 ^ i = 2 ^ j := by
    dsimp [c]
    rw [← pow_add, Nat.sub_add_cancel hij.le]
  have hL : ∀ n, B ∣ n → L ∣ 2 ^ j * n := by
    intro n hd
    exact Nat.mul_dvd_mul
      ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mpr (by omega)) hd
  have hyf : f y₀ ≠ 0 := (hshift n₀ hno hn₀ hnB) ▸ hnf
  have hz : ∀ p, p.Prime → f p = 0 → p ≤ c + (y₀ - 1) := by
    intro p hp hpz
    by_contra! hbound
    let _ : Fact p.Prime := ⟨hp⟩
    have hcast : ∀ d : ℕ, 0 < d → d < p → (d : ZMod p) ≠ 0 := by
      intro d hd₀ hd h
      exact (Nat.not_dvd_of_pos_of_lt hd₀ hd) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    let T : Finset (ZMod p) := univ.filter fun z =>
      ∃ k : ℕ, z = ((1 + L * k : ℕ) : ZMod p) ∧ f (1 + L * k) ≠ 0
    have hmem (z : ZMod p) :
        z ∈ T ↔ ∃ k : ℕ, z = ((1 + L * k : ℕ) : ZMod p) ∧ f (1 + L * k) ≠ 0 := by
      simp [T]
    have hnz : ∀ t : ℕ, 0 < t → f t ≠ 0 → (t : ZMod p) ≠ 0 := by
      intro t ht hft h
      exact (f_ne_zero_iff hf ht).mp hft p hp ((ZMod.natCast_eq_zero_iff _ _).mp h) hpz
    have h₀ : 0 ∉ T := by
      intro h
      obtain ⟨k, hk, hfk⟩ := (hmem _).mp h
      exact hnz _ (by positivity) hfk hk.symm
    have h₁ : 1 ∈ T := (hmem _).mpr ⟨0, by simp [hf.1]⟩
    have hy : ∀ n, B ∣ n → f (2 ^ j * n + 1) ≠ 0 →
        ((2 ^ j * n + 1 : ℕ) : ZMod p) ∈ T := by
      intro n hn hf'
      obtain ⟨k, hk⟩ := hL n hn
      apply (hmem _).mpr
      refine ⟨k, ?_, ?_⟩
      · rw [hk, add_comm]
      · rwa [add_comm, ← hk]
    have hy₀ : (y₀ : ZMod p) ∈ T := hy n₀ hnB hyf
    have hy₁ : (y₀ : ZMod p) ≠ 1 := by
      intro h
      have hy₀₁ : 1 < y₀ := Nat.succ_lt_succ (by positivity : 0 < 2 ^ j * n₀)
      apply hcast (y₀ - 1) (by omega) (by omega)
      rw [Nat.cast_sub (by omega), h, Nat.cast_one, sub_self]
    have hmul : ∀ z ∈ T, (y₀ : ZMod p) * z ∈ T := by
      intro z hz
      obtain ⟨a, ha, hfa⟩ := (hmem _).mp hy₀
      obtain ⟨b, hb, hfb⟩ := (hmem _).mp hz
      have hh : 1 + L * (a + b + L * a * b) = (1 + L * a) * (1 + L * b) := by ring
      apply (hmem _).mpr
      refine ⟨a + b + L * a * b, ?_, ?_⟩
      · rw [ha, hb, hh, Nat.cast_mul]
      · rw [hh, hf.2 _ _ (by positivity) (by positivity)]
        exact mul_ne_zero hfa hfb
    have haff : ∀ z ∈ T, ((c : ZMod p) * (x₀ : ZMod p)) * z - (↑(c - 1) : ZMod p) ∈ T := by
      intro z hz
      obtain ⟨k, hk, hfk⟩ := (hmem _).mp hz
      let n := n₀ + 2 * B * k * x₀
      have hn : 0 < n := by dsimp [n]; omega
      have hn' : Odd n := by
        obtain ⟨a, ha⟩ := hno
        refine ⟨a + B * k * x₀, ?_⟩
        dsimp [n]
        rw [ha]
        ring
      have hnd : B ∣ n :=
        Nat.dvd_add hnB ⟨2 * k * x₀, by ring⟩
      have hx : (2 : ℕ) ^ i * n + 1 = x₀ * (1 + L * k) := by
        dsimp [n, L]
        rw [pow_succ]
        dsimp [x₀]
        ring
      have hxf : f (2 ^ i * n + 1) ≠ 0 := by
        rw [hx, hf.2 _ _ (by dsimp [x₀]; positivity) (by positivity)]
        exact mul_ne_zero hnf hfk
      have hrel : (2 : ℕ) ^ j * n + 1 + (c - 1) = c * (x₀ * (1 + L * k)) := by
        rw [← hx, ← hci]
        have hcc : 1 + (c - 1) = c := by omega
        rw [add_assoc, hcc]
        ring
      have heq := congrArg (fun m : ℕ => (m : ZMod p)) hrel
      push_cast at heq
      rw [hk, mul_assoc]
      push_cast
      rw [← (eq_sub_iff_add_eq.mpr heq)]
      simpa using hy n hnd (hshift n hn' hn hnd ▸ hxf)
    exact affine_closed_impossible T h₀ ⟨1, h₁⟩ hy₁ (hnz _ (by positivity) hyf)
      hmul (mul_ne_zero (hcast c (by omega) (by omega)) (hnz _ (by positivity) hnf))
      (hcast (c - 1) (by omega) (by omega)) haff
  exact (Icc 0 (c + (y₀ - 1))).finite_toSet.subset
    (fun p ⟨hp, hpz⟩ => mem_Icc.mpr ⟨Nat.zero_le _, hz p hp hpz⟩)

/-- A residue class modulo the square prescribes a factor and a coprime quotient. -/
private theorem coprime_factor_of_modEq_square {a z : ℕ}
    (ha : 0 < a) (hz : 0 < z) (hm : z ≡ a [MOD a ^ 2]) :
    ∃ b, 0 < b ∧ a.Coprime b ∧ z = a * b := by
  have hd : a ∣ z := Nat.modEq_zero_iff_dvd.mp
    ((hm.of_dvd (dvd_pow_self _ (by decide))).trans (dvd_refl a).modEq_zero_nat)
  obtain ⟨b, rfl⟩ := hd
  have hq : b ≡ 1 [MOD a] := by
    apply Nat.ModEq.mul_left_cancel' ha.ne'
    simpa only [mul_one, ← pow_two] using hm
  exact ⟨b, Nat.pos_of_mul_pos_left hz,
    (Nat.coprime_of_mul_modEq_one 1 (by simpa only [mul_one] using hq)).symm, rfl⟩

private theorem exists_crt_neighbors {M a b : ℕ}
    (hM : 0 < M) (ha : 0 < a) (hb : 0 < b) (haM : a.Coprime M)
    (hbM : b.Coprime M) (hab : a.Coprime b) :
    ∃ y, 2 < y ∧ M ∣ y ∧ y - 1 ≡ a [MOD a ^ 2] ∧ y + 1 ≡ b [MOD b ^ 2] := by
  let u := Nat.chineseRemainder (haM.pow_left 2).symm 0 (a + 1)
  let w := Nat.chineseRemainder ((hbM.symm.mul_left (hab.pow_left 2)).pow_right 2)
    (u : ℕ) (b - 1)
  let Q := M * a ^ 2 * b ^ 2
  let y := Q * 3 + (w : ℕ)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hy : y ≡ (w : ℕ) [MOD Q] := Nat.ModEq.modulus_mul_add
  have hyu : y ≡ (u : ℕ) [MOD M * a ^ 2] :=
    (hy.of_dvd (dvd_mul_right _ _)).trans w.prop.1
  have hyM := (hyu.of_dvd (dvd_mul_right M (a ^ 2))).trans u.prop.1
  have hyA := (hyu.of_dvd (dvd_mul_left (a ^ 2) M)).trans u.prop.2
  have hyB := (hy.of_dvd (dvd_mul_left (b ^ 2) (M * a ^ 2))).trans w.prop.2
  have hy₀ : 2 < y := by dsimp [y]; omega
  refine ⟨y, hy₀, Nat.modEq_zero_iff_dvd.mp hyM, ?_, ?_⟩
  · simpa using hyA.sub (by omega : 1 ≤ y) (by omega : 1 ≤ a + 1) (Nat.ModEq.refl 1)
  · simpa only [Nat.sub_add_cancel hb] using hyB.add_right 1

private theorem rough_prefix_ne_zero {N M : ℕ}
    (hf : CompletelyMultiplicative f) (hG₁ : G 1 = 1)
    (hH : (smoothPart f G).IsMultiplicative)
    (hN : ∀ d ≥ N, totativeSum f d = G d) (hM : ∀ d ∈ Icc 1 N, d ∣ M)
    (hM₁ : 1 < M) (hzero : ∀ x, 0 < x → M ∣ x → f x = 0 ∧ correction f G x = 0)
    (hnz : ∀ x, 0 < x → x.Coprime M → f x ≠ 0) :
    ∀ a, 0 < a → a.Coprime M → prefixSum f a ≠ 0 := by
  intro a ha haM hfa
  have hrough (x : ℕ) (hx : 0 < x) (hxc : x.Coprime M) :=
    prefixSum_rough hf hG₁ hN hM hxc hx
  have haH : smoothPart f G a = 0 := (hrough a ha haM).symm.trans hfa
  let x := M * a
  let b := x - 1
  have hx : 1 < x := lt_of_lt_of_le hM₁ (Nat.le_mul_of_pos_right M ha)
  have hxM : M ∣ x := dvd_mul_right _ _
  have hxa : a ∣ x := dvd_mul_left _ _
  have hb : 0 < b := by dsimp [b]; omega
  have hbM : b.Coprime M := coprime_sub_one_of_dvd (by omega) hxM
  have hab : a.Coprime b := (coprime_sub_one_of_dvd (by omega) hxa).symm
  have hxH : smoothPart f G x = 0 := by
    change smoothPart f G (M * a) = 0
    rw [hH.map_mul_of_coprime haM.symm, haH, mul_zero]
  have hbx : b + 1 = x := Nat.sub_add_cancel (by omega)
  have hfb := prefixSum_succ f b
  have hfx := hzero x (by omega) hxM
  rw [hbx, prefix_eq_smoothPart_add_correction (G := G) hf (by omega : 0 < x),
    hxH, hfx.2, hfx.1, add_zero, add_zero] at hfb
  have hbH := (hrough b hb hbM).symm.trans hfb.symm
  obtain ⟨y, hy, hyM, hyA, hyB⟩ := exists_crt_neighbors (by omega) ha hb haM hbM hab
  obtain ⟨d, _, had, hd⟩ := coprime_factor_of_modEq_square ha (by omega) hyA
  obtain ⟨e, _, hbe, he⟩ := coprime_factor_of_modEq_square hb (by omega) hyB
  have hl := hrough (y - 1) (by omega) (coprime_sub_one_of_dvd (by omega) hyM)
  have hrC := coprime_one_add_of_dvd hyM
  have hr := hrough (y + 1) (by omega) hrC
  rw [hd, hH.map_mul_of_coprime had, haH, zero_mul] at hl
  rw [he, hH.map_mul_of_coprime hbe, hbH, zero_mul] at hr
  rw [← hd] at hl
  rw [← he] at hr
  have hm := prefixSum_succ f (y - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ y), hl, (hzero y (by omega) hyM).1, add_zero] at hm
  rw [prefixSum_succ, hm, zero_add] at hr
  exact hnz (y + 1) (by omega) hrC hr

private theorem rough_final_contradiction [Finite K] {M : ℕ}
    (hf : CompletelyMultiplicative f) (hH : (smoothPart f G).IsMultiplicative)
    (hM : 1 < M)
    (hrough : ∀ x, 0 < x → x.Coprime M → prefixSum f x = smoothPart f G x)
    (hF : ∀ x, 0 < x → x.Coprime M → prefixSum f x ≠ 0)
    (hfn : ∀ x, 0 < x → x.Coprime M → f x ≠ 0)
    (hfz : ∀ x, 0 < x → M ∣ x → f x = 0) : False := by
  let P : ℕ → ℕ := Nat.rec 1 (fun _ x => x * (M * x + 1))
  have hs (i : ℕ) : P (i + 1) = P i * (M * P i + 1) := rfl
  have hp : ∀ i, 0 < P i := by
    intro i
    induction i with
    | zero => exact Nat.one_pos
    | succ i ih => rw [hs]; positivity
  have hc : ∀ i, (P i).Coprime M := by
    intro i
    induction i with
    | zero => exact Nat.coprime_one_left _
    | succ i ih => rw [hs]; exact ih.mul_left (coprime_one_add_of_dvd (dvd_mul_right _ _))
  have hmono : StrictMono P := strictMono_nat_of_lt_succ fun i => by
    rw [hs]
    have hi := hp i
    have hMp : 0 < M * P i := Nat.mul_pos (by omega) hi
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < M * P i + 1 by omega) hi
  have hrel (i : ℕ) : ∀ d, ∃ k, P (i + d) = P i * ((M * P i) * k + 1) := by
    intro d
    induction d with
    | zero => exact ⟨0, by simp⟩
    | succ d ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + (M * P i * k + 1) ^ 2, ?_⟩
      rw [show i + (d + 1) = (i + d) + 1 by omega, hs, hk]
      ring
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun i => (prefixSum f (P i), f (P i)))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  obtain ⟨k, hk⟩ := hrel i d
  have hk₀ : 0 < k := by
    by_contra! h
    have hkz : k = 0 := by omega
    have hp_lt := hmono hlt
    rw [hkz, mul_zero, zero_add, mul_one] at hk
    omega
  let z := M * P i * k
  let a := z + 1
  have hzM : M ∣ z := ⟨P i * k, by dsimp [z]; ring⟩
  have hzP : P i ∣ z := ⟨M * k, by dsimp [z]; ring⟩
  have hz₀ : 1 < z := lt_of_lt_of_le hM
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by omega) (hp i)) hk₀) hzM)
  have ha₀ : 0 < a := by dsimp [a]; omega
  have haM : a.Coprime M := coprime_one_add_of_dvd hzM
  have haP : a.Coprime (P i) := coprime_one_add_of_dvd hzP
  change P (i + d) = P i * a at hk
  have heqF := congrArg Prod.fst heq
  have heqf := congrArg Prod.snd heq
  change prefixSum f (P i) = prefixSum f (P (i + d)) at heqF
  change f (P i) = f (P (i + d)) at heqf
  rw [hk, hrough _ (Nat.mul_pos (hp i) ha₀) ((hc i).mul_left haM),
    hH.map_mul_of_coprime haP.symm, ← hrough _ (hp i) (hc i), ← hrough a ha₀ haM] at heqF
  rw [hk, hf.2 _ _ (hp i) ha₀] at heqf
  have hFa : prefixSum f a = 1 := mul_left_cancel₀ (hF _ (hp i) (hc i))
    (by rw [mul_one, ← heqF])
  have hfa : f a = 1 := mul_left_cancel₀ (hfn _ (hp i) (hc i)) (by rw [mul_one, ← heqf])
  have hzF : prefixSum f z = 0 := by
    have h := prefixSum_succ f z
    change prefixSum f a = prefixSum f z + f a at h
    rw [hFa, hfa] at h
    exact add_right_cancel (show prefixSum f z + 1 = 0 + 1 by simpa using h.symm)
  have hpF := prefixSum_succ f (z - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ z), hzF, hfz z (by omega) hzM, add_zero] at hpF
  exact hF (z - 1) (by omega) (coprime_sub_one_of_dvd (by omega) hzM) hpF.symm

/-- A finite-field solution with a zero prime is the delta function on positive integers. -/
theorem finite_field_zero_prime [Finite K] (hf : CompletelyMultiplicative f)
    (he : EventuallyMultiplicativeTotativeSum f)
    (hz : ∃ p : ℕ, p.Prime ∧ f p = 0) :
    ∀ n : ℕ, 0 < n → f n = if n = 1 then 1 else 0 := by
  classical
  suffices h : ∀ n, 1 < n → f n = 0 by
    intro n hn
    by_cases h₁ : n = 1
    · simp [h₁, hf.1]
    · simp [h₁, h n (by omega)]
  by_cases hfin : {p : ℕ | p.Prime ∧ f p ≠ 0}.Finite
  · exact finite_supported_primes hf he hfin
  have hzfin := finite_zero_primes hf he hfin
  obtain ⟨p, hp, hpz⟩ := hz
  obtain ⟨G, hG₁, hG, N, hN⟩ := he
  have hH := smoothPart_multiplicative hf hG₁ hG
  let Q := ∏ q ∈ hzfin.toFinset, q
  have hQ : 0 < Q := prod_pos fun q hq => (hzfin.mem_toFinset.mp hq).1.pos
  let M := p * (N.factorial * Q)
  have hM₁ : 1 < M := hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.mul_pos hp.pos (Nat.mul_pos (Nat.factorial_pos N) hQ)) (dvd_mul_right p _))
  have hdM : ∀ d ∈ Icc 1 N, p * d ∣ M := by
    intro d hd
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hd
    exact Nat.mul_dvd_mul_left p ((Nat.dvd_factorial h₁ h₂).trans (dvd_mul_right _ _))
  have hM : ∀ d ∈ Icc 1 N, d ∣ M :=
    fun d hd => (dvd_mul_left d p).trans (hdM d hd)
  have hzero : ∀ x, 0 < x → M ∣ x → f x = 0 ∧ correction f G x = 0 := by
    intro x hx hd
    refine ⟨?_, ?_⟩
    · rw [f_at_mul_div hf ((dvd_mul_right p _).trans hd) hx, hpz, zero_mul]
    · rw [correction_eq_sum hN hx]
      apply sum_eq_zero
      intro d h
      have hd₀ := (mem_Icc.mp (mem_filter.mp h).1).1
      obtain ⟨k, hk⟩ := (hdM d (mem_filter.mp h).1).trans hd
      have hq : d ∣ x := (mem_filter.mp h).2
      have hpq : p ∣ x / d := by
        refine ⟨k, Nat.div_eq_of_eq_mul_left hd₀ ?_⟩
        rw [hk]
        ring
      rw [f_at_mul_div hf hpq (Nat.div_pos (Nat.le_of_dvd hx hq) hd₀), hpz, zero_mul, zero_mul]
  have hfn : ∀ x, 0 < x → x.Coprime M → f x ≠ 0 := by
    intro x hx hc
    apply (f_ne_zero_iff hf hx).mpr
    intro q hqp hqx hqz
    have hqQ : q ∣ Q := dvd_prod_of_mem id (hzfin.mem_toFinset.mpr ⟨hqp, hqz⟩)
    have hqM : q ∣ M := hqQ.trans ((dvd_mul_left Q N.factorial).trans (dvd_mul_left _ p))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hqp, hqx, hqM⟩) hc
  exact (rough_final_contradiction hf hH hM₁ (fun _ hx hc => prefixSum_rough hf hG₁ hN hM hc hx)
    (rough_prefix_ne_zero hf hG₁ hH hN hM hM₁ hzero hfn) hfn
    (fun x hx hd => (hzero x hx hd).1)).elim

end ZeroPrime

section NowhereZero

variable {K : Type*} [Field K] {f G : ℕ → K}

private theorem coprime_two_of_odd {n : ℕ} (hn : Odd n) : n.Coprime 2 :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨a, ha⟩ := hn; omega)).symm

private theorem odd_two_pow_mul_add_one {k n : ℕ} (hk : k ≠ 0) : Odd (2 ^ k * n + 1) := by
  obtain ⟨r, hr⟩ := (dvd_pow_self 2 hk).trans (dvd_mul_right (2 ^ k) n)
  exact ⟨r, by omega⟩

private theorem dyadic_dvd_iff {j k e n : ℕ} (he : Odd e) (hn : Odd n) :
    2 ^ j * e ∣ 2 ^ k * n ↔ j ≤ k ∧ e ∣ n := by
  refine ⟨fun hd => ⟨?_, ?_⟩, fun h => Nat.mul_dvd_mul
    ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mpr h.1) h.2⟩
  · exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((coprime_two_of_odd hn).pow_right j).symm.dvd_of_dvd_mul_right
        ((dvd_mul_right _ _).trans hd))
  · exact ((coprime_two_of_odd he).pow_right k).dvd_of_dvd_mul_left
      ((dvd_mul_left _ _).trans hd)

private def normalizedCorrection (f G : ℕ → K) (N n : ℕ) : K :=
  ∑ d ∈ (Icc 1 N).filter (· ∣ n), error f G d / f d

private theorem correction_eq_normalized {N n : ℕ}
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    (hN : ∀ d ≥ N, totativeSum f d = G d) (hn : 0 < n) :
    correction f G n = f n * normalizedCorrection f G N n := by
  rw [correction_eq_sum hN hn, normalizedCorrection, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hd' := mem_filter.mp hd
  have hd₀ := (mem_Icc.mp hd'.1).1
  rw [f_at_mul_div hf hd'.2 hn]
  field_simp [hz d hd₀]

private theorem normalized_dyadic_eq {N J B k l n m : ℕ}
    (hB : Odd B) (hdB : ∀ d ∈ Icc 1 N, d ∣ 2 ^ J * B)
    (hn : Odd n) (hm : Odd m) (hmod : n ≡ m [MOD B])
    (hkl : k = l ∨ J ≤ k ∧ J ≤ l) :
    normalizedCorrection f G N (2 ^ k * n) = normalizedCorrection f G N (2 ^ l * m) := by
  unfold normalizedCorrection
  congr 1
  ext d
  simp only [mem_filter]
  refine and_congr_right fun hd => ?_
  have hd₀ : 0 < d := (mem_Icc.mp hd).1
  obtain ⟨j, e, he, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd₀.ne'
  obtain ⟨hj, hed⟩ := (dyadic_dvd_iff he hB).mp (hdB _ hd)
  have heq : e ∣ n ↔ e ∣ m := by
    simp only [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (hmod.of_dvd hed).symm.trans h, fun h => (hmod.of_dvd hed).trans h⟩
  rw [dyadic_dvd_iff he hn, dyadic_dvd_iff he hm, heq]
  rcases hkl with rfl | ⟨hk, hl⟩
  · rfl
  · simp [hj.trans hk, hj.trans hl]

private theorem scale_prefix {N k u : ℕ}
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    (hH : (smoothPart f G).IsMultiplicative)
    (hN : ∀ d ≥ N, totativeSum f d = G d) (hu : Odd u) (hu₀ : 0 < u) :
    prefixSum f (2 ^ k * u) =
      smoothPart f G (2 ^ k) * prefixSum f u +
        (f 2 ^ k * normalizedCorrection f G N (2 ^ k * u) -
          smoothPart f G (2 ^ k) * normalizedCorrection f G N u) * f u := by
  have hpow : 0 < (2 : ℕ) ^ k := by positivity
  rw [prefix_eq_smoothPart_add_correction (G := G) hf (Nat.mul_pos hpow hu₀),
    hH.map_mul_of_coprime ((coprime_two_of_odd hu).pow_right k).symm,
    correction_eq_normalized hf hz hN (Nat.mul_pos hpow hu₀),
    hf.2 _ _ hpow hu₀, f_mul_pow hf (by decide : 0 < 2),
    prefix_eq_smoothPart_add_correction (G := G) hf hu₀,
    correction_eq_normalized hf hz hN hu₀]
  ring

private theorem scale_prefix_congr {N J B k u v : ℕ}
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    (hH : (smoothPart f G).IsMultiplicative)
    (hN : ∀ d ≥ N, totativeSum f d = G d)
    (hB : Odd B) (hdB : ∀ d ∈ Icc 1 N, d ∣ 2 ^ J * B)
    (hu : Odd u) (hv : Odd v) (hu₀ : 0 < u) (hv₀ : 0 < v)
    (hmod : u ≡ v [MOD B]) (hp : prefixSum f u = prefixSum f v) (hfv : f u = f v) :
    prefixSum f (2 ^ k * u) = prefixSum f (2 ^ k * v) := by
  have h₀ := normalized_dyadic_eq (f := f) (G := G) hB hdB hu hv hmod
    (k := 0) (l := 0) (Or.inl rfl)
  simp only [pow_zero, one_mul] at h₀
  rw [scale_prefix hf hz hH hN hu hu₀, scale_prefix hf hz hH hN hv hv₀, hp, hfv,
    h₀, normalized_dyadic_eq hB hdB hu hv hmod (Or.inl rfl)]

private theorem endpoint_formula {N J B k u : ℕ}
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    (hH : (smoothPart f G).IsMultiplicative)
    (hN : ∀ d ≥ N, totativeSum f d = G d)
    (hB : Odd B) (hdB : ∀ d ∈ Icc 1 N, d ∣ 2 ^ J * B)
    (hu : Odd u) (hu₀ : 0 < u) (hk : J ≤ k) :
    prefixSum f (2 ^ k * u) =
      smoothPart f G (2 ^ k) * smoothPart f G u +
        f 2 ^ k * f u * normalizedCorrection f G N (2 ^ J * u) := by
  have hpow : 0 < (2 : ℕ) ^ k := by positivity
  rw [prefix_eq_smoothPart_add_correction (G := G) hf (Nat.mul_pos hpow hu₀),
    hH.map_mul_of_coprime ((coprime_two_of_odd hu).pow_right k).symm,
    correction_eq_normalized hf hz hN (Nat.mul_pos hpow hu₀),
    hf.2 _ _ hpow hu₀, f_mul_pow hf (by decide : 0 < 2),
    normalized_dyadic_eq hB hdB hu hu Nat.ModEq.rfl (Or.inr ⟨hk, le_rfl⟩)]

private theorem eventually_periodic_of_step {S : Type*} [Finite S] (s : ℕ → S)
    (hstep : ∀ i j, s i = s j → s (i + 1) = s (j + 1)) :
    ∃ i p : ℕ, 0 < p ∧ ∀ k ≥ i, s (k + p) = s k := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite s
  have aux (i j : ℕ) (hij : i < j) (hij' : s i = s j) :
      ∃ i p : ℕ, 0 < p ∧ ∀ k ≥ i, s (k + p) = s k := by
    refine ⟨i, j - i, by omega, ?_⟩
    have hs : ∀ t, s (j + t) = s (i + t) := by
      intro t
      induction t with
      | zero => simpa using hij'.symm
      | succ t ih => exact hstep _ _ ih
    intro k hk
    simpa only [show j + (k - i) = k + (j - i) by omega,
      show i + (k - i) = k by omega] using hs (k - i)
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux i j h heq
  · exact aux j i h heq.symm

private theorem dyadic_endpoints_periodic [Finite K] {N J B : ℕ} [NeZero B]
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    (hH : (smoothPart f G).IsMultiplicative)
    (hN : ∀ d ≥ N, totativeSum f d = G d)
    (hB : Odd B) (hdB : ∀ d ∈ Icc 1 N, d ∣ 2 ^ J * B) (hJ : 0 < J) :
    ∃ L p, 0 < p ∧ ∀ k ≥ L, ∀ n, 0 < n →
      prefixSum f (2 ^ (k + p) * n) = prefixSum f (2 ^ k * n) := by
  let phase (k : ℕ) : ZMod B × K := (2 ^ k, f 2 ^ k)
  let A (k : ℕ) := smoothPart f G (2 ^ k)
  let U (k n : ℕ) := 2 ^ k * n + 1
  let T (k n : ℕ) := prefixSum f (U k n)
  let P (k n : ℕ) := prefixSum f (2 ^ k * n)
  let row (k : ℕ) := (phase k, A k, T k 1, T k 3)
  have hrstep (k l : ℕ) (hr : phase k = phase l) : phase (k + 1) = phase (l + 1) := by
    have h₁ := congrArg Prod.fst hr
    have h₂ := congrArg Prod.snd hr
    exact Prod.ext (by simpa [phase, pow_succ] using congrArg (· * 2) h₁)
      (by simpa [phase, pow_succ] using congrArg (· * f 2) h₂)
  have hmod (k l n : ℕ) (hr : phase k = phase l) : U k n ≡ U l n [MOD B] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hh := congrArg Prod.fst hr
    change (2 : ZMod B) ^ k = 2 ^ l at hh
    simp only [U, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hh]
  have heqP (k l n : ℕ) (hk : J ≤ k) (hl : J ≤ l) (hn : Odd n) (hn₀ : 0 < n)
      (hp : phase k = phase l) (ha : A k = A l) : P k n = P l n := by
    have hb := congrArg Prod.snd hp
    change f 2 ^ k = f 2 ^ l at hb
    unfold P
    rw [endpoint_formula hf hz hH hN hB hdB hn hn₀ hk,
      endpoint_formula hf hz hH hN hB hdB hn hn₀ hl, hb]
    exact congrArg (fun a => a * smoothPart f G n +
      f 2 ^ l * f n * normalizedCorrection f G N (2 ^ J * n)) ha
  have ho (k n : ℕ) (hk : J ≤ k) : Odd (U k n) := odd_two_pow_mul_add_one (by omega)
  have hu (k n : ℕ) : 0 < U k n := Nat.succ_pos _
  have hsum (k n : ℕ) : T k n = P k n + f (U k n) := prefixSum_succ f _
  have hef (k l n : ℕ) (ht : T k n = T l n) (hp : P k n = P l n) :
      f (U k n) = f (U l n) := by
    linear_combination ht - hsum k n + hsum l n - hp
  have hsc (r k l n : ℕ) (hk : J ≤ k) (hl : J ≤ l) (hph : phase k = phase l)
      (ht : T k n = T l n) (hfv : f (U k n) = f (U l n)) :
      prefixSum f (2 ^ r * U k n) = prefixSum f (2 ^ r * U l n) :=
    scale_prefix_congr hf hz hH hN hB hdB (ho k n hk) (ho l n hl) (hu k n) (hu l n)
      (hmod k l n hph) ht hfv
  have hTnext (k l n : ℕ) (hk : J ≤ k) (hl : J ≤ l) (hph : phase k = phase l)
      (ht : T k n = T l n) (hfv : f (U k n) = f (U l n)) :
      T (k + 1) n = T (l + 1) n := by
    have harg (k : ℕ) : U (k + 1) n + 1 = 2 * U k n := by
      simp only [U, pow_succ]
      ring
    have h' (k : ℕ) : prefixSum f (2 * U k n) = T (k + 1) n + f 2 * f (U k n) := by
      have hs := prefixSum_succ f (U (k + 1) n)
      rw [harg, hf.2 _ _ (by decide) (hu k n)] at hs
      exact hs
    have he := hsc 1 k l n hk hl hph ht hfv
    rw [pow_one, h' k, h' l, hfv] at he
    exact add_right_cancel he
  have hrow (k l : ℕ) (hk : J ≤ k) (hl : J ≤ l)
      (h₀ : row k = row l) (h₁ : row (k + 1) = row (l + 1)) :
      row (k + 2) = row (l + 2) := by
    have hp₀ : phase k = phase l := congrArg Prod.fst h₀
    have hp₁ : phase (k + 1) = phase (l + 1) := congrArg Prod.fst h₁
    have hp₂ := hrstep _ _ hp₁
    have hA₀ : A k = A l := congrArg (fun x => x.2.1) h₀
    have hA₁ : A (k + 1) = A (l + 1) := congrArg (fun x => x.2.1) h₁
    have hT₀ : T k 3 = T l 3 := congrArg (fun x => x.2.2.2) h₀
    have hT₁ : T (k + 1) 3 = T (l + 1) 3 := congrArg (fun x => x.2.2.2) h₁
    have hT₁' : T (k + 1) 1 = T (l + 1) 1 := congrArg (fun x => x.2.2.1) h₁
    have he₀ := hef k l 3 hT₀ (heqP k l 3 hk hl (by decide) (by decide) hp₀ hA₀)
    have he₁ := hef (k + 1) (l + 1) 3 hT₁
      (heqP _ _ 3 (by omega) (by omega) (by decide) (by decide) hp₁ hA₁)
    have he₁' := hef (k + 1) (l + 1) 1 hT₁'
      (heqP _ _ 1 (by omega) (by omega) (by decide) (by decide) hp₁ hA₁)
    have hT₂ := hTnext _ _ 3 (by omega) (by omega) hp₁ hT₁ he₁
    have hT₂' := hTnext _ _ 1 (by omega) (by omega) hp₁ hT₁' he₁'
    let m (k : ℕ) := 3 * U (k + 2) 1
    have hm₁ (k : ℕ) : m k + 1 = 2 ^ 2 * U k 3 := by
      simp only [m, U, pow_add]
      ring
    have hm₂ (k : ℕ) : m k - 1 = 2 ^ 1 * U (k + 1) 3 := by
      apply Nat.sub_eq_of_eq_add
      simp only [m, U, pow_add]
      ring
    have hmf (k : ℕ) : f (m k) = f 3 * f (U (k + 2) 1) :=
      hf.2 _ _ (by decide) (hu _ _)
    have hpR : prefixSum f (m k + 1) = prefixSum f (m l + 1) := by
      rw [hm₁, hm₁]
      exact hsc 2 k l 3 hk hl hp₀ hT₀ he₀
    have hfR : f (m k + 1) = f (m l + 1) := by
      rw [hm₁, hm₁, hf.2 _ _ (by decide) (hu k 3), hf.2 _ _ (by decide) (hu l 3), he₀]
    have hpL : prefixSum f (m k - 1) = prefixSum f (m l - 1) := by
      rw [hm₂, hm₂]
      exact hsc 1 _ _ 3 (by omega) (by omega) hp₁ hT₁ he₁
    have hdiff (k : ℕ) :
        prefixSum f (m k + 1) = prefixSum f (m k - 1) + f (m k) + f (m k + 1) := by
      have hm : 1 ≤ m k := Nat.mul_pos (by decide) (hu _ _)
      have h := prefixSum_succ f (m k - 1)
      rw [Nat.sub_add_cancel hm] at h
      rw [prefixSum_succ, h]
    have hfm : f (m k) = f (m l) := by
      linear_combination hpR - hdiff k + hdiff l - hpL - hfR
    rw [hmf, hmf] at hfm
    have he₂ := mul_left_cancel₀ (hz 3 (by decide)) hfm
    have hP₂ : P (k + 2) 1 = P (l + 2) 1 := by
      linear_combination hT₂' - hsum (k + 2) 1 + hsum (l + 2) 1 - he₂
    have hA₂ : A (k + 2) = A (l + 2) := by
      have hb := congrArg Prod.snd hp₂
      change f 2 ^ (k + 2) = f 2 ^ (l + 2) at hb
      unfold P at hP₂
      rw [endpoint_formula hf hz hH hN hB hdB (by decide : Odd 1) (by decide) (by omega),
        endpoint_formula hf hz hH hN hB hdB (by decide : Odd 1) (by decide) (by omega),
        hb, hH.1] at hP₂
      simp only [mul_one] at hP₂
      exact add_right_cancel hP₂
    exact Prod.ext hp₂ (Prod.ext hA₂ (Prod.ext hT₂' hT₂))
  let state (k : ℕ) := (row (J + k), row (J + k + 1))
  obtain ⟨L, p, hp, hper⟩ := eventually_periodic_of_step state (by
    intro i j h
    exact Prod.ext (congrArg Prod.snd h)
      (hrow (J + i) (J + j) (by omega) (by omega) (congrArg Prod.fst h) (congrArg Prod.snd h)))
  refine ⟨J + L, p, hp, ?_⟩
  intro k hk n hn
  obtain ⟨t, u, huo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hu₀ : 0 < u := by obtain ⟨a, ha⟩ := huo; omega
  have hidx : J + (k + t - J) = k + t := by omega
  have hrow' := congrArg Prod.fst (hper (k + t - J) (by omega))
  change row (J + ((k + t - J) + p)) = row (J + (k + t - J)) at hrow'
  rw [← Nat.add_assoc, hidx] at hrow'
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
    show k + p + t = k + t + p by omega]
  exact heqP _ _ u (by omega) (by omega) huo hu₀ (congrArg Prod.fst hrow')
    (congrArg (fun x => x.2.1) hrow')

private def binaryState (f : ℕ → K) (n : {n : ℕ // 0 < n}) (k r : ℕ) : K :=
  if r < 2 ^ k then f (2 ^ k * n.val + r) else 0

private theorem equal_binary_states [Finite K] {N J B L p : ℕ} [NeZero B]
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    (hH : (smoothPart f G).IsMultiplicative)
    (hN : ∀ d ≥ N, totativeSum f d = G d)
    (hB : Odd B) (hdB : ∀ d ∈ Icc 1 N, d ∣ 2 ^ J * B)
    (hp : 0 < p) (hper : ∀ k ≥ L, ∀ n, 0 < n →
      prefixSum f (2 ^ (k + p) * n) = prefixSum f (2 ^ k * n))
    {n m : {n : ℕ // 0 < n}} (hmod : n.val ≡ m.val [MOD B])
    (h₀ : f n.val = f m.val) (h₁ : f (n.val + 1) = f (m.val + 1))
    (hleft : ∀ k < L + p, prefixSum f (2 ^ k * n.val) = prefixSum f (2 ^ k * m.val))
    (hright : ∀ k < L + p, prefixSum f (2 ^ k * (n.val + 1)) =
      prefixSum f (2 ^ k * (m.val + 1))) :
    binaryState f n = binaryState f m := by
  have hend (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hh : ∀ k < L + p, prefixSum f (2 ^ k * a) = prefixSum f (2 ^ k * b)) :
      ∀ k, prefixSum f (2 ^ k * a) = prefixSum f (2 ^ k * b) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < L + p
      · exact hh k hk
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ k by omega)
        rw [add_comm p s, hper s (by omega) a ha, hper s (by omega) b hb]
        exact ih s (by omega)
  have all : ∀ k r, r ≤ 2 ^ k →
      prefixSum f (2 ^ k * n.val + r) = prefixSum f (2 ^ k * m.val + r) ∧
        f (2 ^ k * n.val + r) = f (2 ^ k * m.val + r) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hzero :
          prefixSum f (2 ^ k * n.val + 0) = prefixSum f (2 ^ k * m.val + 0) ∧
          f (2 ^ k * n.val + 0) = f (2 ^ k * m.val + 0) := by
        simp only [add_zero]
        refine ⟨hend _ _ n.property m.property hleft k, ?_⟩
        rw [hf.2 _ _ (by positivity) n.property, hf.2 _ _ (by positivity) m.property, h₀]
      have hone :
          prefixSum f (2 ^ k * n.val + 2 ^ k) = prefixSum f (2 ^ k * m.val + 2 ^ k) ∧
          f (2 ^ k * n.val + 2 ^ k) = f (2 ^ k * m.val + 2 ^ k) := by
        rw [← Nat.mul_succ, ← Nat.mul_succ]
        refine ⟨hend _ _ (by omega) (by omega) hright k, ?_⟩
        rw [hf.2 _ _ (by positivity) (by omega), hf.2 _ _ (by positivity) (by omega), h₁]
      have heven : ∀ r ≤ 2 ^ k, 2 ∣ r →
          prefixSum f (2 ^ k * n.val + r) = prefixSum f (2 ^ k * m.val + r) ∧
          f (2 ^ k * n.val + r) = f (2 ^ k * m.val + r) := by
        intro r hr hre
        by_cases hr₀ : r = 0
        · simpa only [hr₀] using hzero
        by_cases hr₁ : r = 2 ^ k
        · simpa only [hr₁] using hone
        obtain ⟨t, u, huo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hr₀
        have ht₀ : 0 < t := by
          by_contra! h
          have ht : t = 0 := by omega
          simp only [ht, pow_zero, one_mul] at hre
          exact (Nat.prime_two.coprime_iff_not_dvd.mp (coprime_two_of_odd huo).symm) hre
        have hu₀ : 0 < u := by obtain ⟨j, hj⟩ := huo; omega
        have ht : t < k := by
          by_contra! h
          have hpow : (2 : ℕ) ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) h
          have := hpow.trans (Nat.le_mul_of_pos_right (2 ^ t) hu₀)
          omega
        let q := k - t
        have hq : t + q = k := by dsimp [q]; omega
        have hq₀ : q ≠ 0 := by dsimp [q]; omega
        have hul : u < 2 ^ q := by
          by_contra! h
          have hh := Nat.mul_le_mul_left (2 ^ t) h
          rw [← pow_add, hq] at hh
          omega
        have he (a : ℕ) : 2 ^ k * a + 2 ^ t * u = 2 ^ t * (2 ^ q * a + u) := by
          rw [← hq, pow_add, mul_add, mul_assoc]
        have ho (a : ℕ) : Odd (2 ^ q * a + u) := by
          obtain ⟨v, hv⟩ := (dvd_pow_self 2 hq₀).trans (dvd_mul_right (2 ^ q) a)
          obtain ⟨j, hj⟩ := huo
          exact ⟨v + j, by omega⟩
        obtain ⟨hp', hf'⟩ := ih q (by dsimp [q]; omega) u hul.le
        rw [he, he]
        refine ⟨scale_prefix_congr hf hz hH hN hB hdB (ho _) (ho _) (by positivity)
          (by positivity) ((hmod.mul_left _).add_right _) hp' hf', ?_⟩
        rw [hf.2 _ _ (by positivity) (by positivity), hf.2 _ _ (by positivity) (by positivity), hf']
      intro r hr
      by_cases he : 2 ∣ r
      · exact heven r hr he
      by_cases hlast : r = 2 ^ k
      · simpa only [hlast] using hone
      have hr₀ : 0 < r := by by_contra! h; exact he (by simp [show r = 0 by omega])
      have hre : 2 ∣ r + 1 := by omega
      have hle : 2 ∣ r - 1 := by omega
      obtain ⟨hFr, hfr⟩ := heven (r + 1) (by omega) hre
      obtain ⟨hFl, _⟩ := heven (r - 1) (by omega) hle
      simp only [← Nat.add_assoc] at hFr hfr
      rw [prefixSum_succ, prefixSum_succ, hfr] at hFr
      have hF := add_right_cancel hFr
      have hac (a : ℕ) : (2 ^ k * a + (r - 1)) + 1 = 2 ^ k * a + r := by omega
      have hsn := prefixSum_succ f (2 ^ k * n.val + (r - 1))
      have hsm := prefixSum_succ f (2 ^ k * m.val + (r - 1))
      rw [hac, hFl] at hsn
      rw [hac] at hsm
      exact ⟨hF, add_left_cancel (hsn.symm.trans (hF.trans hsm))⟩
  funext k r
  by_cases hr : r < 2 ^ k
  · simpa only [binaryState, if_pos hr] using (all k r hr.le).2
  · simp [binaryState, hr]

private theorem finite_binary_states [Finite K] {N J B : ℕ} [NeZero B]
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    (hH : (smoothPart f G).IsMultiplicative)
    (hN : ∀ d ≥ N, totativeSum f d = G d)
    (hB : Odd B) (hdB : ∀ d ∈ Icc 1 N, d ∣ 2 ^ J * B) (hJ : 0 < J) :
    Finite (Set.range (binaryState f)) := by
  obtain ⟨L, p, hp, hper⟩ := dyadic_endpoints_periodic hf hz hH hN hB hdB hJ
  let sig (n : {n : ℕ // 0 < n}) :
      ZMod B × K × K × (Fin (L + p) → K) × (Fin (L + p) → K) :=
    (n.val, f n.val, f (n.val + 1), fun j => prefixSum f (2 ^ j.val * n.val),
      fun j => prefixSum f (2 ^ j.val * (n.val + 1)))
  have heq {n m} (h : sig n = sig m) : binaryState f n = binaryState f m :=
    equal_binary_states hf hz hH hN hB hdB hp hper
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Prod.fst h))
      (congrArg (fun s => s.2.1) h) (congrArg (fun s => s.2.2.1) h)
      (fun j hj => congrArg (fun s => s.2.2.2.1 ⟨j, hj⟩) h)
      (fun j hj => congrArg (fun s => s.2.2.2.2 ⟨j, hj⟩) h)
  let proj (s : Set.range sig) : Set.range (binaryState f) :=
    ⟨binaryState f (Classical.choose s.property), ⟨_, rfl⟩⟩
  apply Finite.of_surjective proj
  rintro ⟨_, n, rfl⟩
  let s : Set.range sig := ⟨sig n, ⟨n, rfl⟩⟩
  exact ⟨s, Subtype.ext (heq (Classical.choose_spec s.property))⟩

private def appendBits (n : {n : ℕ // 0 < n}) (k r : ℕ) : {n : ℕ // 0 < n} :=
  ⟨2 ^ k * n.val + r, by have := n.property; positivity⟩

private theorem appendBits_comp (n : {n : ℕ // 0 < n}) (k l r s : ℕ) :
    appendBits (appendBits n k r) l s = appendBits n (k + l) (2 ^ l * r + s) := by
  apply Subtype.ext
  simp only [appendBits, pow_add]
  ring

private theorem appendBits_bound {k l r s : ℕ} (hr : r < 2 ^ k) (hs : s < 2 ^ l) :
    2 ^ l * r + s < 2 ^ (k + l) := by
  have hh := Nat.mul_le_mul_left (2 ^ l) (show r + 1 ≤ 2 ^ k by omega)
  rw [mul_add, mul_one, mul_comm (2 ^ l) (2 ^ k), ← pow_add] at hh
  omega

private theorem binaryState_eval {n m : {n : ℕ // 0 < n}} (h : binaryState f n = binaryState f m)
    {k r : ℕ} (hr : r < 2 ^ k) :
    f (appendBits n k r).val = f (appendBits m k r).val := by
  simpa only [appendBits, binaryState, if_pos hr] using congrFun (congrFun h k) r

private theorem binaryState_append {n m : {n : ℕ // 0 < n}}
    (h : binaryState f n = binaryState f m) {k r : ℕ} (hr : r < 2 ^ k) :
    binaryState f (appendBits n k r) = binaryState f (appendBits m k r) := by
  funext l s
  by_cases hs : s < 2 ^ l
  · have h' := binaryState_eval h (appendBits_bound hr hs)
    rw [← appendBits_comp n, ← appendBits_comp m] at h'
    simpa only [binaryState, if_pos hs, appendBits] using h'
  · simp [binaryState, hs]

private def binaryColor (f : ℕ → K) (n : {n : ℕ // 0 < n}) :
    Set.range (binaryState f) := ⟨binaryState f n, ⟨n, rfl⟩⟩

private def binaryReach (f : ℕ → K) (k : ℕ) (a b : Set.range (binaryState f)) : Prop :=
  ∃ n r, r < 2 ^ k ∧ binaryColor f n = a ∧ binaryColor f (appendBits n k r) = b

private theorem binaryReach_step (k : ℕ) (a b : Set.range (binaryState f)) :
    binaryReach f (k + 1) a b ↔
      ∃ c, binaryReach f k a c ∧ binaryReach f 1 c b := by
  constructor
  · rintro ⟨n, r, hr, rfl, rfl⟩
    have h₁ : r / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hr)
    have h₂ : r % 2 < 2 ^ 1 := Nat.mod_lt _ (by decide)
    refine ⟨binaryColor f (appendBits n k (r / 2)), ⟨n, r / 2, h₁, rfl, rfl⟩,
      ⟨appendBits n k (r / 2), r % 2, h₂, rfl, ?_⟩⟩
    rw [appendBits_comp, show 2 ^ 1 * (r / 2) + r % 2 = r by
      simpa only [pow_one, add_comm] using Nat.mod_add_div r 2]
  · rintro ⟨_, ⟨n, r, hr, rfl, hr'⟩, ⟨m, s, hs, hm, hmb⟩⟩
    have he := binaryState_append (congrArg Subtype.val (hr'.trans hm.symm)) hs
    refine ⟨n, 2 ^ 1 * r + s, appendBits_bound hr hs, rfl, ?_⟩
    rw [← appendBits_comp]
    exact (Subtype.ext he).trans hmb

private theorem binaryReach_at {k : ℕ} {n : {n : ℕ // 0 < n}}
    {b : Set.range (binaryState f)} (h : binaryReach f k (binaryColor f n) b) :
    ∃ r < 2 ^ k, binaryColor f (appendBits n k r) = b := by
  obtain ⟨m, r, hr, hm, hb⟩ := h
  exact ⟨r, hr, (Subtype.ext (binaryState_append (congrArg Subtype.val hm.symm) hr)).trans hb⟩

/-- Arbitrarily long binary blocks have a common value on a fixed suffix. -/
private theorem monochromatic_binary_blocks
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    [Finite (Set.range (binaryState f))] :
    ∃ u k w : ℕ, 0 < u ∧ 0 < k ∧ w < 2 ^ k ∧ ∃ c : K,
      ∀ A, ∃ D ≥ A, 0 < D ∧ ∀ r < D, f ((u * D + r) * 2 ^ k + w) = c := by
  obtain ⟨L₀, p, hp, hper⟩ := eventually_periodic_of_step (binaryReach f) (by
    intro i j h
    funext a b
    apply propext
    rw [binaryReach_step, binaryReach_step, h])
  let L := L₀ + 1
  let D : ℕ := 2 ^ L
  have hD : 0 < D := by dsimp [D]; positivity
  let col (x : ℕ) := binaryColor f ⟨x + 1, Nat.succ_pos _⟩
  obtain ⟨d, hd, a₀, c₀, hcol⟩ :=
    Combinatorics.exists_mono_homothetic_copy (range (2 * D)) col
  let a := a₀ + 1
  have ha : 0 < a := Nat.succ_pos _
  have hc (j : ℕ) (hj : j < 2 * D) :
      binaryState f ⟨a + j * d, by omega⟩ = binaryState f ⟨a, ha⟩ := by
    have he := (hcol j (mem_range.mpr hj)).trans (hcol 0 (mem_range.mpr (by omega))).symm
    have hh := congrArg Subtype.val he
    simp only [col, binaryColor, nsmul_eq_mul, mul_zero, zero_add] at hh
    convert hh using 1
    congr 1
    apply Subtype.ext
    dsimp [a]
    ring
  let k := d + 1
  let m : ℕ := 2 ^ k
  have hm : d < m := (Nat.lt_succ_self d).trans (Nat.lt_pow_self (by decide : 1 < 2))
  let b := d - (a * m) % d
  have hb : b < m := (Nat.sub_le ..).trans_lt hm
  let t := a * m / d + 1
  have ht : 0 < t := Nat.succ_pos _
  have hbt : a * m + b = d * t := by
    dsimp [b, t]
    rw [mul_add, mul_one]
    have h₁ := Nat.mod_add_div (a * m) d
    have h₂ := Nat.mod_lt (a * m) hd
    omega
  have hprog (j : ℕ) (hj : j < 2 * D) : f (t + j * m) = f t := by
    have h := binaryState_eval (hc j hj) hb
    change f (m * (a + j * d) + b) = f (m * a + b) at h
    have hh : m * (a + j * d) + b = d * (t + j * m) := by
      calc
        _ = (a * m + b) + d * (j * m) := by ring
        _ = _ := by rw [hbt]; exact (mul_add d t (j * m)).symm
    rw [hh, mul_comm m a, hbt, hf.2 _ _ hd (by omega), hf.2 _ _ hd ht] at h
    exact mul_left_cancel₀ (hz d hd) h
  let q := t / m
  let w := t % m
  let u := q / D + 1
  have hw : w < m := Nat.mod_lt _ (by positivity : 0 < m)
  have hu : 0 < u := Nat.succ_pos _
  have hq : q ≤ u * D ∧ u * D ≤ q + D := by
    dsimp [u]
    rw [Nat.add_mul, one_mul, mul_comm (q / D)]
    have h₁ := Nat.mod_add_div q D
    have h₂ := Nat.mod_lt q hD
    omega
  have hblock (r : ℕ) (hr : r < D) : f ((u * D + r) * m + w) = f t := by
    let j := u * D + r - q
    have hj : j < 2 * D := by dsimp [j]; omega
    have hj' : q + j = u * D + r := by dsimp [j]; omega
    have ht' : t = q * m + w := by simpa [q, w, mul_comm, add_comm] using (Nat.mod_add_div t m).symm
    convert hprog j hj using 2
    rw [← hj', add_mul]
    omega
  have hre (h : ℕ) : binaryReach f (L + h * p) = binaryReach f L := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Nat.succ_mul, ← add_assoc, hper (L + h * p) (by dsimp [L]; omega), ih]
  refine ⟨u, k, w, hu, by dsimp [k]; omega, hw, f t, ?_⟩
  intro A
  let e := L + A * p
  have hAe : A ≤ e := (Nat.le_mul_of_pos_right A hp).trans (by dsimp [e]; omega)
  refine ⟨2 ^ e, hAe.trans (Nat.lt_pow_self (by decide : 1 < 2)).le, by positivity, ?_⟩
  intro r hr
  let n : {n : ℕ // 0 < n} := ⟨u, hu⟩
  let s := binaryColor f (appendBits n e r)
  have hs : binaryReach f e (binaryColor f n) s := ⟨n, r, hr, rfl, rfl⟩
  rw [show e = L + A * p from rfl, hre A] at hs
  obtain ⟨r', hr', hs'⟩ := binaryReach_at hs
  have he := binaryState_eval (congrArg Subtype.val hs'.symm) hw
  change f (m * (2 ^ e * u + r) + w) = f (m * (D * u + r') + w) at he
  rwa [mul_comm m, mul_comm (2 ^ e) u, mul_comm m, mul_comm D u, hblock r' hr'] at he

private theorem cancel_in_long_blocks
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    {u m w : ℕ} (hm : 0 < m) (hw : w < m) {c : K}
    (hblocks : ∀ A, ∃ D ≥ A, 0 < D ∧ ∀ r < D, f ((u * D + r) * m + w) = c)
    {a : ℕ} (ha : u * m < a) (haM : a ≡ 1 [MOD m]) :
    f a = f (a + m) := by
  let b := a + m
  have ha₀ : 0 < a := by omega
  have hb₀ : 0 < b := by dsimp [b]; omega
  have hab : a ≤ b := Nat.le_add_right _ _
  have hbM : b ≡ 1 [MOD m] :=
    (haM.add (dvd_refl m).modEq_zero_nat).trans (by simp only [add_zero]; rfl)
  obtain ⟨D, hD, hD₀, hblock⟩ := hblocks (b * (2 * (a * m)) + 1)
  let Q := D * m
  have hQ : D ≤ Q := Nat.le_mul_of_pos_right D hm
  let s := u * Q / (a * m)
  let z := m * (s + 1) + w
  have hz₀ : 0 < z := by dsimp [z]; positivity
  have hzM : z ≡ w [MOD m] := Nat.ModEq.modulus_mul_add
  have hrem := Nat.mod_add_div (u * Q) (a * m)
  have hrem' := Nat.mod_lt (u * Q) (Nat.mul_pos ha₀ hm)
  change u * Q % (a * m) + a * m * s = u * Q at hrem
  have haz : a * z = (a * m) * s + a * m + a * w := by dsimp [z]; ring
  have hlo : u * Q ≤ a * z := by omega
  have hhi : a * z ≤ u * Q + 2 * (a * m) := by
    have := Nat.mul_le_mul_left a hw.le
    omega
  have hgap : u * b + 1 ≤ (u + 1) * a := by
    dsimp [b]
    rw [mul_add, add_mul, one_mul]
    omega
  have hgapQ : b * (u * Q) + Q ≤ a * ((u + 1) * Q) := by
    convert Nat.mul_le_mul_left Q hgap using 1 <;> ring
  have hupp : b * z < (u + 1) * Q := by
    have h₁ := Nat.mul_le_mul_left b hhi
    rw [Nat.mul_add b (u * Q) (2 * (a * m))] at h₁
    have h₂ : a * (b * z) = b * (a * z) := by ring
    have h₃ : a * (b * z) < a * ((u + 1) * Q) := by omega
    by_contra! hn
    exact (not_lt_of_ge (Nat.mul_le_mul_left a hn)) h₃
  have hle := Nat.mul_le_mul_right z hab
  have hclass (x : ℕ) (hl : u * Q ≤ x) (hh : x < (u + 1) * Q)
      (hc : x ≡ w [MOD m]) : f x = c := by
    have hq₁ : u * D ≤ x / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [Q, mul_assoc] using hl)
    have hq₂ : x / m < (u + 1) * D := (Nat.div_lt_iff_lt_mul hm).mpr
      (by simpa [Q, mul_assoc] using hh)
    let r := x / m - u * D
    have hr : r < D := by dsimp [r]; rw [add_mul, one_mul] at hq₂; omega
    have hr' : u * D + r = x / m := by dsimp [r]; omega
    have hmod : x % m = w := (show x % m = w % m from hc).trans (Nat.mod_eq_of_lt hw)
    have harg : (u * D + r) * m + w = x := by
      rw [hr', ← hmod, mul_comm, add_comm, Nat.mod_add_div]
    rw [← harg]
    exact hblock r hr
  have haz' := hclass (a * z) hlo (hle.trans_lt hupp) (by simpa using haM.mul hzM)
  have hbz' := hclass (b * z) (hlo.trans hle) hupp (by simpa using hbM.mul hzM)
  have he := haz'.trans hbz'.symm
  rw [hf.2 _ _ ha₀ hz₀, hf.2 _ _ hb₀ hz₀] at he
  exact mul_right_cancel₀ (hz z hz₀) he

private theorem odd_character_of_binary_states
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    [Finite (Set.range (binaryState f))] :
    ∃ k, 0 < k ∧ ∀ a b : ℕ, 0 < a → 0 < b → Odd a → Odd b →
      a ≡ b [MOD 2 ^ k] → f a = f b := by
  obtain ⟨u, k, w, _, hk, hw, c, hblocks⟩ := monochromatic_binary_blocks hf hz
  let m : ℕ := 2 ^ k
  have hm : 0 < m := by dsimp [m]; positivity
  have hon : ∀ a : ℕ, 0 < a → a ≡ 1 [MOD m] → f a = 1 := by
    intro a ha haM
    obtain ⟨r, hr⟩ := haM.symm.dvd'
    have ha' : a = m * r + 1 := by omega
    let z := m * (u * m + 1) + 1
    have hz₀ : 0 < z := Nat.succ_pos _
    have hzbig : u * m < z := by
      have := Nat.le_mul_of_pos_left (u * m + 1) hm
      change u * m < m * (u * m + 1) + 1
      omega
    have hprog : ∀ j, f (z + m * j) = f z := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hmod : z + m * j ≡ 1 [MOD m] := by
          convert (Nat.ModEq.modulus_mul_add (m := m) (a := u * m + 1 + j) (b := 1)) using 1
          dsimp [z]
          ring
        have h := cancel_in_long_blocks hf hz hm hw hblocks (by omega) hmod
        rw [Nat.mul_succ, ← add_assoc, ← h, ih]
    have hx := hprog (r * z)
    have he : z + m * (r * z) = a * z := by rw [ha']; ring
    rw [he, hf.2 _ _ ha hz₀] at hx
    exact mul_right_cancel₀ (hz z hz₀) (by simpa only [one_mul] using hx)
  refine ⟨k, hk, ?_⟩
  intro a b ha hb hao _ hab
  have htot : 0 < m.totient := Nat.totient_pos.mpr hm
  let z := a ^ (m.totient - 1)
  have hz₀ : 0 < z := pow_pos ha _
  have hc : a.Coprime m := (coprime_two_of_odd hao).pow_right _
  have hmod : a * z ≡ 1 [MOD m] := by
    dsimp [z]
    rw [← pow_succ', Nat.sub_add_cancel htot]
    exact Nat.ModEq.pow_totient hc
  have hbmod : b * z ≡ 1 [MOD m] := (hab.mul_right z).symm.trans hmod
  have h := (hon _ (Nat.mul_pos ha hz₀) hmod).trans
    (hon _ (Nat.mul_pos hb hz₀) hbmod).symm
  rw [hf.2 _ _ ha hz₀, hf.2 _ _ hb hz₀] at h
  exact mul_right_cancel₀ (hz z hz₀) h

private theorem reflected_values {k A X h : ℕ}
    (hf : CompletelyMultiplicative f) (hk : 0 < k)
    (hchar : ∀ a b : ℕ, 0 < a → 0 < b → Odd a → Odd b →
      a ≡ b [MOD 2 ^ k] → f a = f b)
    (hX : 2 ^ (k + A) ∣ X) (hh : 0 < h) (hhA : h ≤ A) (hhX : h < X) :
    f (X + h) = f h ∧ f (X - h) = f (2 ^ k - 1) * f h := by
  obtain ⟨t, u, huo, hu⟩ := Nat.exists_eq_two_pow_mul_odd hh.ne'
  have hu₀ : 0 < u := by obtain ⟨r, hr⟩ := huo; omega
  have htA : t ≤ A := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans
    ((hu ▸ Nat.le_mul_of_pos_right (2 ^ t) hu₀).trans hhA)
  have hd : (2 : ℕ) ^ t * 2 ^ k ∣ X := by
    rw [← pow_add]
    exact ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mpr
      (by omega : t + k ≤ k + A)).trans hX
  obtain ⟨v, hv⟩ := hd
  let m : ℕ := 2 ^ k
  let V := m * v
  have hv' : X = 2 ^ t * V := by rw [hv, mul_assoc]
  have hlt : u < V := by
    rw [hu, hv'] at hhX
    by_contra! hn
    exact (not_lt_of_ge (Nat.mul_le_mul_left (2 ^ t) hn)) hhX
  have hm₁ : 1 < m := one_lt_pow₀ (by decide) hk.ne'
  have hm₂ : 2 ∣ m := dvd_pow_self _ hk.ne'
  have hv₂ : 2 ∣ V := hm₂.trans (dvd_mul_right _ _)
  have hplus : Odd (V + u) := by
    obtain ⟨r, hr⟩ := hv₂
    obtain ⟨s, hs⟩ := huo
    exact ⟨r + s, by omega⟩
  have hminus : Odd (V - u) := by
    obtain ⟨r, hr⟩ := hv₂
    obtain ⟨s, hs⟩ := huo
    exact ⟨r - s - 1, by omega⟩
  have hodd : Odd (m - 1) := by
    obtain ⟨r, hr⟩ := hm₂
    exact ⟨r - 1, by omega⟩
  have hmodV : V ≡ 0 [MOD m] := (dvd_mul_right m v).modEq_zero_nat
  have hmodP : V + u ≡ u [MOD m] := by simpa using hmodV.add_right u
  have hmodM : V - u ≡ (m - 1) * u [MOD m] := by
    apply Nat.ModEq.add_right_cancel' u
    have he : (m - 1) * u + u = m * u := by
      calc
        _ = (m - 1 + 1) * u := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [Nat.sub_add_cancel hlt.le, he]
    exact hmodV.trans (dvd_mul_right m u).zero_modEq_nat
  have h₁ := hchar _ _ (by omega) hu₀ hplus huo hmodP
  have h₂ := hchar _ _ (by omega) (Nat.mul_pos (by omega) hu₀) hminus (hodd.mul huo) hmodM
  refine ⟨?_, ?_⟩
  · rw [hv', hu, ← mul_add, hf.2 _ _ (by positivity) (by omega), h₁,
      hf.2 _ _ (by positivity) hu₀]
  · rw [hv', hu, ← Nat.mul_sub_left_distrib, hf.2 _ _ (by positivity) (by omega), h₂,
      hf.2 _ _ (by omega) hu₀, hf.2 _ _ (by positivity) hu₀]
    ring

private theorem prefix_reflection {X a : ℕ} {ε : K}
    (ha : 0 < a) (hxa : a < X)
    (h : ∀ j, 0 < j → j ≤ a → f (X + j) = f j ∧ f (X - j) = ε * f j) :
    prefixSum f (X + a) - prefixSum f (X - a) =
      (1 + ε) * prefixSum f a + f X - ε * f a := by
  have hright : ∀ j ≤ a, prefixSum f (X + j) = prefixSum f X + prefixSum f j := by
    intro j
    induction j with
    | zero => simp [prefixSum]
    | succ j ih =>
      intro hj
      have hj' := (h _ (by omega : 0 < j + 1) hj).1
      rw [← Nat.add_assoc] at hj'
      rw [show X + (j + 1) = X + j + 1 by omega, prefixSum_succ, prefixSum_succ f j,
        ih (by omega), hj', add_assoc]
  have hleft : ∀ j, j + 1 ≤ a →
      prefixSum f (X - 1) = prefixSum f (X - (j + 1)) + ε * prefixSum f j := by
    intro j
    induction j with
    | zero => simp [prefixSum]
    | succ j ih =>
      intro hj
      have hs := prefixSum_succ f (X - ((j + 1) + 1))
      rw [show X - (j + 1 + 1) + 1 = X - (j + 1) by omega, (h _ (by omega) (by omega)).2] at hs
      rw [ih (by omega), hs, prefixSum_succ]
      ring
  have hs := prefixSum_succ f (X - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ X)] at hs
  have ha' := prefixSum_succ f (a - 1)
  rw [Nat.sub_add_cancel ha] at ha'
  have hl := hleft (a - 1) (by omega)
  rw [Nat.sub_add_cancel ha] at hl
  linear_combination hright a le_rfl + hs + hl - ε * ha'

private theorem rigidity_of_odd_character {k : ℕ}
    (hf : CompletelyMultiplicative f) (hz : ∀ n, 0 < n → f n ≠ 0)
    (he : EventuallyMultiplicativeTotativeSum f) (hk : 0 < k)
    (hchar : ∀ a b : ℕ, 0 < a → 0 < b → Odd a → Odd b →
      a ≡ b [MOD 2 ^ k] → f a = f b) :
    ∀ n, 0 < n → f n = 1 := by
  by_contra! h
  obtain ⟨z, hz₀, hzf⟩ := h
  obtain ⟨G, hG₁, hG, N, hN⟩ := he
  let m : ℕ := 2 ^ k
  let M := m * N.factorial
  let ε := f (m - 1)
  have hm : 1 < m := one_lt_pow₀ (by decide) hk.ne'
  have hM₀ : 0 < M := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have hM : ∀ d ∈ Icc 1 N, d ∣ M := by
    intro d hd
    exact (Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2).trans (dvd_mul_left _ _)
  have hF (a : ℕ) (ha : 0 < a) (haM : a.Coprime M) : prefixSum f a = smoothPart f G a :=
    prefixSum_rough hf hG₁ hN hM haM ha
  have hH := smoothPart_multiplicative hf hG₁ hG
  have hFmul (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (haM : a.Coprime M) (hbM : b.Coprime M) (hab : a.Coprime b) :
      prefixSum f (a * b) = prefixSum f a * prefixSum f b := by
    rw [hF _ (Nat.mul_pos ha hb) (haM.mul_left hbM), hH.map_mul_of_coprime hab,
      ← hF a ha haM, ← hF b hb hbM]
  have hdiff (x : ℕ) (hx : 0 < x) :
      prefixSum f (x + 1) - prefixSum f (x - 1) = f x + f (x + 1) := by
    have hs := prefixSum_succ f (x - 1)
    rw [Nat.sub_add_cancel hx] at hs
    rw [prefixSum_succ, hs]
    ring
  have hrough (a : ℕ) (ha : 0 < a) (haM : a.Coprime M) : prefixSum f a = f a := by
    let x₀ := a * M * 2 ^ (k + a)
    have hx₀ : 0 < x₀ := Nat.mul_pos (Nat.mul_pos ha hM₀) (by positivity)
    have hx₀a : a ∣ x₀ := (dvd_mul_right a M).trans (dvd_mul_right _ _)
    have hx₀M : M ∣ x₀ := (dvd_mul_left M a).trans (dvd_mul_right _ _)
    have hx₀pow : 2 ^ (k + a) ∣ x₀ := dvd_mul_left _ _
    obtain ⟨t, ht, hne⟩ : ∃ t, 0 < t ∧ f (x₀ * t) ≠ ε := by
      by_cases hxε : f x₀ = ε
      · refine ⟨z, hz₀, ?_⟩
        rw [hf.2 _ _ hx₀ hz₀, ← hxε]
        exact fun heq => hzf (mul_left_cancel₀ (hz _ hx₀) (heq.trans (mul_one _).symm))
      · exact ⟨1, by decide, by simpa only [mul_one] using hxε⟩
    let x := x₀ * t
    have hx : 0 < x := Nat.mul_pos hx₀ ht
    have hax : a ∣ x := hx₀a.trans (dvd_mul_right _ _)
    have hxM : M ∣ x := hx₀M.trans (dvd_mul_right _ _)
    have hxpow : 2 ^ (k + a) ∣ x := hx₀pow.trans (dvd_mul_right _ _)
    have hxl : 1 < x := (one_lt_pow₀ (by decide : 1 < (2 : ℕ))
      (by omega : k + a ≠ 0)).trans_le (Nat.le_of_dvd hx hxpow)
    have hrpos : 0 < x - 1 := by omega
    have hxa : a < a * x := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hxl ha
    have hdiv : 2 ^ (k + a) ∣ a * x := hxpow.trans (dvd_mul_left _ _)
    have href := prefix_reflection ha hxa fun j hj hj' =>
      reflected_values hf hk hchar hdiv hj hj' (hj'.trans_lt hxa)
    change prefixSum f (a * x + a) - prefixSum f (a * x - a) =
      (1 + ε) * prefixSum f a + f (a * x) - ε * f a at href
    rw [← Nat.mul_succ, ← show a * (x - 1) = a * x - a by rw [Nat.mul_sub_left_distrib, mul_one],
      hFmul a (x + 1) ha (by omega) haM (coprime_one_add_of_dvd hxM)
        (coprime_one_add_of_dvd hax).symm,
      hFmul a (x - 1) ha hrpos haM (coprime_sub_one_of_dvd hx hxM)
        (coprime_sub_one_of_dvd hx hax).symm,
      ← mul_sub, hdiff x hx, hf.2 _ _ ha hx] at href
    have hxp : f (x + 1) = 1 := by
      have hx₁ : 2 ^ (k + 1) ∣ x :=
        ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mpr (by omega)).trans hxpow
      simpa only [hf.1] using (reflected_values hf hk hchar hx₁ (by decide : 0 < 1)
        (by decide : 1 ≤ 1) hxl).1
    rw [hxp] at href
    exact (mul_eq_zero.mp (show (f x - ε) * (prefixSum f a - f a) = 0 by
      linear_combination href)).resolve_left (sub_ne_zero.mpr hne) |> sub_eq_zero.mp
  let W := M * 2 ^ (k + 1)
  have hW : 0 < W := Nat.mul_pos hM₀ (by positivity)
  have hconst (n : ℕ) (hn : 0 < n) : f (W * n) = -ε := by
    let x := W * n
    have hx : 0 < x := Nat.mul_pos hW hn
    have hxM : M ∣ x := (dvd_mul_right M _).trans (dvd_mul_right W _)
    have hxpow : 2 ^ (k + 1) ∣ x := (dvd_mul_left _ M).trans (dvd_mul_right W _)
    have hxl : 1 < x := (one_lt_pow₀ (by decide : 1 < (2 : ℕ))
      (by omega : k + 1 ≠ 0)).trans_le (Nat.le_of_dvd hx hxpow)
    have hh := hdiff x hx
    obtain ⟨hp, hm⟩ := reflected_values hf hk hchar hxpow (by decide : 0 < 1)
      (by decide : 1 ≤ 1) hxl
    rw [hrough (x + 1) (by omega) (coprime_one_add_of_dvd hxM),
      hrough (x - 1) (by omega) (coprime_sub_one_of_dvd hx hxM),
      hp, hm, hf.1, mul_one] at hh
    exact (show f x = -ε by linear_combination -hh)
  have heq := (hconst z hz₀).trans (hconst 1 (by decide)).symm
  rw [mul_one, hf.2 _ _ hW hz₀] at heq
  exact hzf (mul_left_cancel₀ (hz W hW) (by simpa only [mul_one] using heq))

/-- A nowhere-zero finite-field solution is constant on the positive integers. -/
theorem finite_field_nowhere_zero [Finite K] (hf : CompletelyMultiplicative f)
    (he : EventuallyMultiplicativeTotativeSum f) (hz : ∀ n, 0 < n → f n ≠ 0) :
    ∀ n, 0 < n → f n = 1 := by
  obtain ⟨G, hG₁, hG, N, hN⟩ := he
  have hH := smoothPart_multiplicative hf hG₁ hG
  obtain ⟨j, B, hBo, hB⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_pos N).ne'
  have : NeZero B := ⟨by obtain ⟨r, hr⟩ := hBo; omega⟩
  have hBJ : ∀ d ∈ Icc 1 N, d ∣ 2 ^ (j + 1) * B := by
    intro d hd
    obtain ⟨hd₀, hdn⟩ := mem_Icc.mp hd
    have h := Nat.dvd_factorial hd₀ hdn
    rw [hB] at h
    exact h.trans ⟨2, by rw [pow_succ]; ring⟩
  let _ := finite_binary_states hf hz hH hN hBo hBJ (by omega : 0 < j + 1)
  obtain ⟨k, hk, hchar⟩ := odd_character_of_binary_states hf hz
  exact rigidity_of_odd_character hf hz ⟨G, hG₁, hG, N, hN⟩ hk hchar

end NowhereZero

theorem finite_field_rigidity (K : Type u) [Field K] [Finite K] (f : ℕ → K)
    (hf : CompletelyMultiplicative f) (he : EventuallyMultiplicativeTotativeSum f) :
    Rigid f := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ f p = 0
  · exact Or.inl (finite_field_zero_prime hf he h)
  · refine Or.inr (finite_field_nowhere_zero hf he ?_)
    intro n hn
    exact (f_ne_zero_iff hf hn).mpr fun p hp _ hpz => h ⟨p, hp, hpz⟩

end MO334123


theorem OMA.solution : type_of% @OMA.S_mo_334123.main := by
  intro f hf hmul he
  exact MO334123.reduce_to_finite_fields MO334123.finite_field_rigidity ⟨hf, hmul⟩ he
