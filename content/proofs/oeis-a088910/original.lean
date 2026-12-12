import OMAStatements.S_oeis_a088910

/-!
# A088910: Minimal number of terms in a signed sum of distinct prime squares

Source: https://oeis.org/A088910
Credit: @bufoproover

For each positive integer n, let a(n) be the least number k of terms in a
representation of n as a sum of signed prime squares. The k terms are indexed
from 1 through k, the primes are pairwise distinct, and each square has
coefficient either 1 or −1. The sum is taken in the integers. In the
formalization, the primes form a finite set, so k is its cardinality and the
order of the terms does not matter.

It is conjectured that a(n) ≤ 5 for every n ≥ 1. The terms with a(n) = 5
were provided by W. Edwin Clark.
-/

namespace Src.S_oeis_a088910

def Claim : Prop :=
    ∀ n : ℕ, 1 ≤ n →
      ∃ k : ℕ,
        IsLeast
          {j : ℕ | ∃ (s : Finset ℕ) (e : ℕ → ℤ),
            s.card = j ∧
            (∀ p ∈ s, Nat.Prime p ∧ (e p = 1 ∨ e p = -1)) ∧
            Finset.sum s (fun p => e p * (p : ℤ) ^ 2) = (n : ℤ)}
          k ∧ k ≤ 5 

end Src.S_oeis_a088910


open Finset


open Finset

def largeSums : ℕ → Finset (ZMod 120)
| 0 => {0}
| k+1 => (largeSums k).biUnion (fun a => {a+1,a-1,a+49,a-49})

def smallPairs : List (Finset ℕ × Finset ℕ) :=
  [(∅,∅),
  ({2},∅),
  ({2},{2}),
  ({3},∅),
  ({3},{3}),
  ({5},∅),
  ({5},{5}),
  ({2,3},∅),
  ({2,3},{2}),
  ({2,3},{3}),
  ({2,3},{2,3}),
  ({2,5},∅),
  ({2,5},{2}),
  ({2,5},{5}),
  ({2,5},{2,5}),
  ({3,5},∅),
  ({3,5},{3}),
  ({3,5},{5}),
  ({3,5},{3,5}),
  ({2,3,5},∅),
  ({2,3,5},{2}),
  ({2,3,5},{3}),
  ({2,3,5},{5}),
  ({2,3,5},{2,3}),
  ({2,3,5},{2,5}),
  ({2,3,5},{3,5}),
  ({2,3,5},{2,3,5})]

def smallSumZ (A N : Finset ℕ) : ZMod 120 :=
  ∑ p ∈ A, (if p ∈ N then (-1:ZMod 120) else 1) * (p:ZMod 120)^2

def allowed : List (Finset ℕ × Finset ℕ × ℕ) :=
  [({2},{2},4),
   ({2,3},∅,3),
   ({2,3},{3},3),
   ({3,5},{3,5},2),
   ({3,5},{3},0),
   ({3,5},{3},2),
   ({2,3,5},∅,2)]

set_option maxRecDepth 100000 in
lemma classify :
  ∀ P ∈ smallPairs, ∀ k ∈ List.range 6, k ≤ 5 - P.1.card →
    ((149416:ZMod 120) - smallSumZ P.1 P.2) ∈ largeSums k →
    (P.1,P.2,k) ∈ allowed := by
  decide

set_option maxRecDepth 1000000 in
lemma large_residue : ∀ a : ZMod 120, IsUnit a → a ^ 2 = 1 ∨ a ^ 2 = 49 := by
  decide

set_option maxRecDepth 1000000 in
lemma square_one_mod24 : ∀ a : ZMod 24, IsUnit a → a ^ 2 = 1 := by
  decide

set_option maxRecDepth 1000000 in
lemma sum_sq_mod7 : ∀ a b : ZMod 7, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

set_option maxRecDepth 1000000 in
lemma sum_sq_mod19 : ∀ a b : ZMod 19, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

lemma not_dvd_120 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) : ¬ p ∣ 120 := by
  intro hd
  have h120 : (120:ℕ) = (2^3 * 3) * 5 := by norm_num
  rw [h120] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h2 | h3
    · have := hp.dvd_of_dvd_pow h2
      have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp this
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp h3
      omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h
    omega

lemma unit120 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) : IsUnit (p : ZMod 120) :=
  ZMod.isUnit_prime_of_not_dvd hp (not_dvd_120 hp hp5)

lemma mem_largeSums (B : Finset ℕ) (hB : ∀ p ∈ B, 5 < p ∧ Nat.Prime p)
    (e : ℕ → ℤ) (he : ∀ p ∈ B, e p = 1 ∨ e p = -1) :
    (∑ p ∈ B, (e p : ZMod 120) * (p : ZMod 120) ^ 2) ∈ largeSums B.card := by
  induction B using Finset.induction_on with
  | empty => simp [largeSums]
  | @insert p B hp ih =>
      have hsub : ∀ q ∈ B, 5 < q ∧ Nat.Prime q := fun q hq => hB q (Finset.mem_insert_of_mem hq)
      have hsube : ∀ q ∈ B, e q = 1 ∨ e q = -1 := fun q hq => he q (Finset.mem_insert_of_mem hq)
      have hi := ih hsub hsube
      have hpp := hB p (Finset.mem_insert_self p B)
      have hres := large_residue (p:ZMod 120) (unit120 hpp.2 hpp.1)
      have hsign := he p (Finset.mem_insert_self p B)
      rw [Finset.card_insert_of_notMem hp, Finset.sum_insert hp]
      show _ ∈ largeSums (B.card + 1)
      rw [largeSums]
      apply Finset.mem_biUnion.mpr
      refine ⟨∑ q ∈ B, (e q : ZMod 120) * (q:ZMod 120)^2, hi, ?_⟩
      rcases hres with hr | hr <;> rcases hsign with hs | hs
      · have hs' : (e p : ZMod 120) = 1 := by rw [hs]; norm_cast
        simp [hs', hr, add_comm, sub_eq_add_neg]
      · have hs' : (e p : ZMod 120) = -1 := by rw [hs]; norm_cast
        simp [hs', hr, add_comm, sub_eq_add_neg]
      · have hs' : (e p : ZMod 120) = 1 := by rw [hs]; norm_cast
        simp [hs', hr, add_comm, sub_eq_add_neg]
      · have hs' : (e p : ZMod 120) = -1 := by rw [hs]; norm_cast
        simp [hs', hr, add_comm, sub_eq_add_neg]

lemma eq_of_sum_eq {B : Finset ℕ} {e : ℕ → ℤ} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (he : ∀ p ∈ B, e p = 1 ∨ e p = -1)
    (hS : ∑ p ∈ B, e p = σ * (B.card : ℤ)) : ∀ p ∈ B, e p = σ := by
  rcases hσ with rfl | rfl
  · intro p hp
    by_cases h : e p = 1
    · exact h
    · have hne : e p = -1 := (he p hp).resolve_left h
      have hlt := Finset.sum_lt_sum (s := B) (f := e) (g := fun _ => (1:ℤ))
        (fun q hq => by rcases he q hq with h1 | h1 <;> simp [h1])
        ⟨p, hp, by simp [hne]⟩
      simp at hlt
      omega
  · intro p hp
    by_cases h : e p = -1
    · exact h
    · have hpe : e p = 1 := (he p hp).resolve_right h
      have hlt := Finset.sum_lt_sum (s := B) (f := fun _ => (-1:ℤ)) (g := e)
        (fun q hq => by rcases he q hq with h1 | h1 <;> simp [h1])
        ⟨p, hp, by simp [hpe]⟩
      simp at hlt
      omega

lemma not_dvd_24 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) : ¬ p ∣ 24 := by
  intro hd
  have h24 : (24:ℕ) = (2^3) * 3 := by norm_num
  rw [h24] at hd
  rcases hp.dvd_mul.mp hd with h2 | h3
  · have := hp.dvd_of_dvd_pow h2
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp this
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp h3
    omega

lemma signs_of_mod24 {B : Finset ℕ} {e : ℕ → ℤ} {σ : ℤ}
    (hk : B.card ≤ 4) (hσ : σ = 1 ∨ σ = -1)
    (hp : ∀ p ∈ B, 3 < p ∧ Nat.Prime p)
    (he : ∀ p ∈ B, e p = 1 ∨ e p = -1)
    (hmod : ((∑ p ∈ B, e p * (p:ℤ)^2 : ℤ) : ZMod 24) = (Int.cast (σ * (B.card:ℤ)) : ZMod 24)) :
    ∀ p ∈ B, e p = σ := by
  have hsq : ∀ p ∈ B, ((p:ZMod 24)^2) = 1 := by
    intro p hp0
    exact square_one_mod24 _ (ZMod.isUnit_prime_of_not_dvd (hp p hp0).2 (not_dvd_24 (hp p hp0).2 (hp p hp0).1))
  have hcast : ((∑ p ∈ B, e p * (p:ℤ)^2 : ℤ) : ZMod 24) = ∑ p ∈ B, (e p : ZMod 24) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp0
    rw [Int.cast_mul, Int.cast_pow]
    have := hsq p hp0
    rw [show ((p:ℤ):ZMod 24) = (p:ZMod 24) by norm_cast, this, mul_one]
  have hmodEq : (∑ p ∈ B, e p) ≡ σ * (B.card:ℤ) [ZMOD 24] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    calc
      ((∑ p ∈ B, e p : ℤ) : ZMod 24) = ∑ p ∈ B, (e p : ZMod 24) := Int.cast_sum ..
      _ = ((∑ p ∈ B, e p * (p:ℤ)^2 : ℤ) : ZMod 24) := hcast.symm
      _ = (Int.cast (σ * (B.card:ℤ)) : ZMod 24) := hmod
  have hSbound : -(B.card:ℤ) ≤ ∑ p ∈ B, e p ∧ ∑ p ∈ B, e p ≤ B.card := by
    constructor
    · calc -(B.card:ℤ) = ∑ p ∈ B, (-1:ℤ) := by simp
        _ ≤ ∑ p ∈ B, e p := Finset.sum_le_sum (fun q hq => by
          rcases he q hq with h | h <;> simp [h])
    · calc ∑ p ∈ B, e p ≤ ∑ p ∈ B, (1:ℤ) := Finset.sum_le_sum (fun q hq => by
          rcases he q hq with h | h <;> simp [h])
        _ = B.card := by simp
  have hTbound : -(B.card:ℤ) ≤ σ * (B.card:ℤ) ∧ σ * (B.card:ℤ) ≤ B.card := by
    rcases hσ with rfl | rfl <;> simp
  have hcard4 : (B.card:ℤ) ≤ 4 := by exact_mod_cast hk
  have hcard0 : (0:ℤ) ≤ B.card := by positivity
  have hSeq : ∑ p ∈ B, e p = σ * (B.card:ℤ) := by
    rw [Int.modEq_iff_dvd] at hmodEq
    omega
  exact eq_of_sum_eq hσ he hSeq

def psList : List ℕ :=
  [11, 19, 29, 31, 41, 59, 61, 71, 79, 89, 101, 109, 131, 139, 149, 151, 179, 181, 191, 199, 211, 229, 239, 241, 251, 269, 271, 281, 311, 331, 349, 359, 379]

set_option maxRecDepth 1000000 in
lemma mem_ps : ∀ p : Fin 387, Nat.Prime p.val → 5 < p.val → ((p.val:ZMod 5)^2) = 1 → p.val ∈ psList := by
  decide

set_option maxRecDepth 1000000 in
lemma triple_check : ∀ p ∈ psList, ∀ q ∈ psList, ∀ r ∈ psList,
    p ≠ q → q ≠ r → p ≠ r → p^2 + q^2 + r^2 ≠ 149403 := by
  decide

set_option maxRecDepth 1000000 in
lemma mod5_three : ∀ a b c : ZMod 5, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a^2 + b^2 + c^2 = 3 → a^2 = 1 ∧ b^2 = 1 ∧ c^2 = 1 := by
  decide

lemma sum_sq_pos {B : Finset ℕ} (hne : B.Nonempty) (hp : ∀ p ∈ B, 0 < p) :
    0 < ∑ p ∈ B, (p:ℤ)^2 := by
  apply Finset.sum_pos _ hne
  intro p hp0
  have := hp p hp0
  positivity

lemma case_neg4 {B : Finset ℕ} {e : ℕ → ℤ}
    (hk : B.card = 4) (hp : ∀ p ∈ B, 5 < p ∧ Nat.Prime p)
    (he : ∀ p ∈ B, e p = 1 ∨ e p = -1)
    (hsum : ∑ p ∈ B, e p * (p:ℤ)^2 = 149420) : False := by
  have hmod : (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 24) = (Int.cast ((-1:ℤ) * (B.card:ℤ)) : ZMod 24) := by
    rw [hsum, hk]
    decide
  have hs := signs_of_mod24 (B := B) (e := e) (σ := -1) (by omega) (Or.inr rfl)
    (fun p hp0 => ⟨by have := (hp p hp0).1; omega, (hp p hp0).2⟩) he hmod
  have hneg : ∑ p ∈ B, e p * (p:ℤ)^2 = - ∑ p ∈ B, (p:ℤ)^2 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp0
    rw [hs p hp0]
    simp
  have hpos : 0 < ∑ p ∈ B, (p:ℤ)^2 := by
    apply sum_sq_pos _ (fun p hp0 => by have := (hp p hp0).1; omega)
    apply Finset.card_pos.mp
    omega
  rw [hsum] at hneg
  omega

lemma case_neg3 {B : Finset ℕ} {e : ℕ → ℤ}
    (hk : B.card = 3) (hp : ∀ p ∈ B, 5 < p ∧ Nat.Prime p)
    (he : ∀ p ∈ B, e p = 1 ∨ e p = -1)
    (hsum : ∑ p ∈ B, e p * (p:ℤ)^2 = 149421) : False := by
  have hmod : (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 24) = (Int.cast ((-1:ℤ) * (B.card:ℤ)) : ZMod 24) := by
    rw [hsum, hk]
    decide
  have hs := signs_of_mod24 (B := B) (e := e) (σ := -1) (by omega) (Or.inr rfl)
    (fun p hp0 => ⟨by have := (hp p hp0).1; omega, (hp p hp0).2⟩) he hmod
  have hneg : ∑ p ∈ B, e p * (p:ℤ)^2 = - ∑ p ∈ B, (p:ℤ)^2 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p hp0
    rw [hs p hp0]
    simp
  have hpos : 0 < ∑ p ∈ B, (p:ℤ)^2 := by
    apply sum_sq_pos _ (fun p hp0 => by have := (hp p hp0).1; omega)
    apply Finset.card_pos.mp
    omega
  rw [hsum] at hneg
  omega

set_option maxRecDepth 1000000 in
lemma divisor_cases_fin : ∀ d : Fin 194, 0 < d.val → d.val ∣ 37350 →
    Nat.Coprime d.val (37350 / d.val) →
    d.val = 1 ∨ d.val = 2 ∨ d.val = 9 ∨ d.val = 25 ∨ d.val = 83 ∨
    d.val = 18 ∨ d.val = 50 ∨ d.val = 166 := by
  decide

lemma divisor_cases {d e : ℕ} (hd : 0 < d) (hde : d * e = 37350)
    (hcop : Nat.Coprime d e) (hlt : d < e) :
    d = 1 ∨ d = 2 ∨ d = 9 ∨ d = 25 ∨ d = 83 ∨ d = 18 ∨ d = 50 ∨ d = 166 := by
  have hdvd : d ∣ 37350 := ⟨e, hde.symm⟩
  have he_div : e = 37350 / d := by
    have := Nat.mul_div_cancel_left e hd
    rw [hde] at this
    exact this.symm
  have hcop' : Nat.Coprime d (37350 / d) := he_div ▸ hcop
  have hd194 : d < 194 := by
    nlinarith [hde, hlt]
  exact divisor_cases_fin ⟨d, hd194⟩ hd hdvd hcop'

lemma sum_eq_of_mod24 {B : Finset ℕ} {e : ℕ → ℤ} {T : ℤ}
    (hk : B.card ≤ 4)
    (hp : ∀ p ∈ B, 3 < p ∧ Nat.Prime p)
    (he : ∀ p ∈ B, e p = 1 ∨ e p = -1)
    (hT : -4 ≤ T ∧ T ≤ 4)
    (hmod : (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 24) = Int.cast T) :
    ∑ p ∈ B, e p = T := by
  have hsq : ∀ p ∈ B, ((p:ZMod 24)^2) = 1 := by
    intro p hp0
    exact square_one_mod24 _ (ZMod.isUnit_prime_of_not_dvd (hp p hp0).2 (not_dvd_24 (hp p hp0).2 (hp p hp0).1))
  have hcast : (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 24) = ∑ p ∈ B, (e p : ZMod 24) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp0
    rw [Int.cast_mul, Int.cast_pow]
    have := hsq p hp0
    rw [show ((p:ℤ):ZMod 24) = (p:ZMod 24) by norm_cast, this, mul_one]
  have hmodEq : (∑ p ∈ B, e p) ≡ T [ZMOD 24] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    calc
      (Int.cast (∑ p ∈ B, e p) : ZMod 24) = ∑ p ∈ B, (e p : ZMod 24) := Int.cast_sum ..
      _ = (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 24) := hcast.symm
      _ = Int.cast T := hmod
  have hSbound : -(B.card:ℤ) ≤ ∑ p ∈ B, e p ∧ ∑ p ∈ B, e p ≤ B.card := by
    constructor
    · calc -(B.card:ℤ) = ∑ p ∈ B, (-1:ℤ) := by simp
        _ ≤ ∑ p ∈ B, e p := Finset.sum_le_sum (fun q hq => by
          rcases he q hq with h | h <;> simp [h])
    · calc ∑ p ∈ B, e p ≤ ∑ p ∈ B, (1:ℤ) := Finset.sum_le_sum (fun q hq => by
          rcases he q hq with h | h <;> simp [h])
        _ = B.card := by simp
  have hcard4 : (B.card:ℤ) ≤ 4 := by exact_mod_cast hk
  have hcard0 : (0:ℤ) ≤ B.card := by positivity
  rw [Int.modEq_iff_dvd] at hmodEq
  omega

lemma sum_two_sq_contradiction {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hdec : ∀ a b : ZMod ℓ, a^2 + b^2 = 0 → a = 0 ∧ b = 0)
    {B : Finset ℕ} {T : ℤ}
    (hk : B.card = 2)
    (hp : ∀ p ∈ B, 5 < p ∧ Nat.Prime p)
    (hsum : ∑ p ∈ B, (p:ℤ)^2 = T)
    (hT : (Int.cast T : ZMod ℓ) = 0) : False := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hk
  have hpp := hp p (Finset.mem_insert_self p {q})
  have hqp := hp q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have hsum2 : (p:ℤ)^2 + (q:ℤ)^2 = T := by
    simpa [Finset.sum_insert, hpq] using hsum
  have hmod : (p:ZMod ℓ)^2 + (q:ZMod ℓ)^2 = 0 := by
    have hcast := congrArg (fun x : ℤ => (Int.cast x : ZMod ℓ)) hsum2
    push_cast at hcast
    rw [hT] at hcast
    exact hcast
  have hzero := hdec _ _ hmod
  have hdp : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp hzero.1
  have hdq : ℓ ∣ q := (ZMod.natCast_eq_zero_iff q ℓ).mp hzero.2
  have hep : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hpp.2).mp hdp
  have heq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hqp.2).mp hdq
  exact hpq (hep.symm.trans heq)

lemma case_sum2_7 {B : Finset ℕ} {e : ℕ → ℤ}
    (hk : B.card = 2) (hp : ∀ p ∈ B, 5 < p ∧ Nat.Prime p)
    (he : ∀ p ∈ B, e p = 1 ∨ e p = -1)
    (hsum : ∑ p ∈ B, e p * (p:ℤ)^2 = 149450) : False := by
  have hmod : (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 24) = Int.cast ((1:ℤ) * (B.card:ℤ)) := by
    rw [hsum, hk]
    decide
  have hs := signs_of_mod24 (B := B) (e := e) (σ := 1) (by omega) (Or.inl rfl)
    (fun p hp0 => ⟨by have := (hp p hp0).1; omega, (hp p hp0).2⟩) he hmod
  have hsumsq : ∑ p ∈ B, (p:ℤ)^2 = 149450 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro p hp0
    rw [hs p hp0]
    simp
  exact sum_two_sq_contradiction (ℓ := 7) (by norm_num) sum_sq_mod7 hk hp hsumsq (by decide)

lemma case_sum2_19 {B : Finset ℕ} {e : ℕ → ℤ}
    (hk : B.card = 2) (hp : ∀ p ∈ B, 5 < p ∧ Nat.Prime p)
    (he : ∀ p ∈ B, e p = 1 ∨ e p = -1)
    (hsum : ∑ p ∈ B, e p * (p:ℤ)^2 = 149378) : False := by
  have hmod : (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 24) = Int.cast ((1:ℤ) * (B.card:ℤ)) := by
    rw [hsum, hk]
    decide
  have hs := signs_of_mod24 (B := B) (e := e) (σ := 1) (by omega) (Or.inl rfl)
    (fun p hp0 => ⟨by have := (hp p hp0).1; omega, (hp p hp0).2⟩) he hmod
  have hsumsq : ∑ p ∈ B, (p:ℤ)^2 = 149378 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro p hp0
    rw [hs p hp0]
    simp
  exact sum_two_sq_contradiction (ℓ := 19) (by norm_num) sum_sq_mod19 hk hp hsumsq (by decide)

lemma case_sum3 {B : Finset ℕ} {e : ℕ → ℤ}
    (hk : B.card = 3) (hp : ∀ p ∈ B, 5 < p ∧ Nat.Prime p)
    (he : ∀ p ∈ B, e p = 1 ∨ e p = -1)
    (hsum : ∑ p ∈ B, e p * (p:ℤ)^2 = 149403) : False := by
  have hmod : (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 24) = Int.cast ((1:ℤ) * (B.card:ℤ)) := by
    rw [hsum, hk]
    decide
  have hs := signs_of_mod24 (B := B) (e := e) (σ := 1) (by omega) (Or.inl rfl)
    (fun p hp0 => ⟨by have := (hp p hp0).1; omega, (hp p hp0).2⟩) he hmod
  have hsumsq : ∑ p ∈ B, (p:ℤ)^2 = 149403 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro p hp0
    rw [hs p hp0]
    simp
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hk
  have hpp := hp p (Finset.mem_insert_self p _)
  have hqp := hp q (Finset.mem_insert_of_mem (Finset.mem_insert_self q _))
  have hrp := hp r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self r)))
  have hsum3 : (p:ℤ)^2 + (q:ℤ)^2 + (r:ℤ)^2 = 149403 := by
    simpa [Finset.sum_insert, hpq, hpr, hqr, add_assoc] using hsumsq
  -- mod 5: all squares are 1
  have hp0 : (p:ZMod 5) ≠ 0 := by
    intro h
    have : 5 ∣ p := (ZMod.natCast_eq_zero_iff p 5).mp h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hpp.2).mp this
    omega
  have hq0 : (q:ZMod 5) ≠ 0 := by
    intro h
    have : 5 ∣ q := (ZMod.natCast_eq_zero_iff q 5).mp h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hqp.2).mp this
    omega
  have hr0 : (r:ZMod 5) ≠ 0 := by
    intro h
    have : 5 ∣ r := (ZMod.natCast_eq_zero_iff r 5).mp h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hrp.2).mp this
    omega
  have hmod5 : (p:ZMod 5)^2 + (q:ZMod 5)^2 + (r:ZMod 5)^2 = 3 := by
    have hcast := congrArg (fun x : ℤ => (Int.cast x : ZMod 5)) hsum3
    push_cast at hcast
    have h5 : (149403:ZMod 5) = 3 := by decide
    rwa [h5] at hcast
  have hsq5 := mod5_three _ _ _ hp0 hq0 hr0 hmod5
  -- bound each prime by 386
  have hsum_nat : p^2 + q^2 + r^2 = 149403 := by exact_mod_cast hsum3
  have hp387 : p < 387 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have hqpos : 0 < q^2 := pow_pos (by have := hqp.1; omega) 2
    have hrnonneg : 0 ≤ r^2 := Nat.zero_le _
    nlinarith [hsum_nat]
  have hq387 : q < 387 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have hppos : 0 < p^2 := pow_pos (by have := hpp.1; omega) 2
    have hrnonneg : 0 ≤ r^2 := Nat.zero_le _
    nlinarith [hsum_nat]
  have hr387 : r < 387 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have hppos : 0 < p^2 := pow_pos (by have := hpp.1; omega) 2
    have hqnonneg : 0 ≤ q^2 := Nat.zero_le _
    nlinarith [hsum_nat]
  have hpm : p ∈ psList := mem_ps ⟨p, hp387⟩ hpp.2 hpp.1 hsq5.1
  have hqm : q ∈ psList := mem_ps ⟨q, hq387⟩ hqp.2 hqp.1 hsq5.2.1
  have hrm : r ∈ psList := mem_ps ⟨r, hr387⟩ hrp.2 hrp.1 hsq5.2.2
  have hne := triple_check p hpm q hqm r hrm hpq hqr hpr
  apply hne
  exact hsum_nat

lemma np37351 : ¬ Nat.Prime 37351 := Nat.not_prime_of_mul_eq (by norm_num : 41*911 = 37351) (by norm_num) (by norm_num)
lemma np18677 : ¬ Nat.Prime 18677 := Nat.not_prime_of_mul_eq (by norm_num : 19*983 = 18677) (by norm_num) (by norm_num)
lemma np4141 : ¬ Nat.Prime 4141 := Nat.not_prime_of_mul_eq (by norm_num : 41*101 = 4141) (by norm_num) (by norm_num)
lemma np1519 : ¬ Nat.Prime 1519 := Nat.not_prime_of_mul_eq (by norm_num : 7*217 = 1519) (by norm_num) (by norm_num)
lemma np533 : ¬ Nat.Prime 533 := Nat.not_prime_of_mul_eq (by norm_num : 13*41 = 533) (by norm_num) (by norm_num)
lemma np2093 : ¬ Nat.Prime 2093 := Nat.not_prime_of_mul_eq (by norm_num : 7*299 = 2093) (by norm_num) (by norm_num)
lemma np697 : ¬ Nat.Prime 697 := Nat.not_prime_of_mul_eq (by norm_num : 17*41 = 697) (by norm_num) (by norm_num)
lemma np391 : ¬ Nat.Prime 391 := Nat.not_prime_of_mul_eq (by norm_num : 17*23 = 391) (by norm_num) (by norm_num)

lemma diff_sq_contradiction {a b : ℕ}
    (ha : 5 < a) (hpa : Nat.Prime a) (hb : 5 < b) (hpb : Nat.Prime b)
    (hne : a ≠ b) (hdiff : (a:ℤ)^2 - (b:ℤ)^2 = 149400) : False := by
  have hba : b < a := by
    have hlt : (b:ℤ)^2 < (a:ℤ)^2 := by nlinarith
    have := lt_of_pow_lt_pow_left₀ 2 (by positivity : (0:ℤ) ≤ a) hlt
    exact_mod_cast this
  have haodd : Odd a := hpa.odd_of_ne_two (by omega)
  have hbodd : Odd b := hpb.odd_of_ne_two (by omega)
  have heven1 : Even (a - b) := by
    rcases haodd with ⟨ma, hma⟩
    rcases hbodd with ⟨mb, hmb⟩
    refine ⟨ma - mb, by omega⟩
  have heven2 : Even (a + b) := by
    rcases haodd with ⟨ma, hma⟩
    rcases hbodd with ⟨mb, hmb⟩
    refine ⟨ma + mb + 1, by omega⟩
  obtain ⟨d, hd⟩ := heven1
  obtain ⟨e, he⟩ := heven2
  have hd0 : 0 < d := by omega
  have hed_a : e + d = a := by omega
  have hed_b : e - d = b := by omega
  have hlt : d < e := by omega
  have hdZ : (a:ℤ) - b = 2*d := by
    have hcast : ((a - b : ℕ) : ℤ) = ((d + d : ℕ) : ℤ) := by exact_mod_cast hd
    rw [Nat.cast_sub (le_of_lt hba)] at hcast
    push_cast at hcast
    omega
  have heZ : (a:ℤ) + b = 2*e := by
    have : (a:ℤ) + b = e + e := by exact_mod_cast he
    omega
  have hdeZ : (d:ℤ)*e = 37350 := by nlinarith [hdiff, hdZ, heZ]
  have hde : d * e = 37350 := by exact_mod_cast hdeZ
  have hcopab : Nat.Coprime a b := (Nat.coprime_primes hpa hpb).mpr hne
  have hcop : Nat.Coprime d e := by
    apply Nat.coprime_of_dvd'
    intro k hk hdk hek
    have hka : k ∣ a := by
      rw [← hed_a]
      exact dvd_add hek hdk
    have hkb : k ∣ b := by
      rw [← hed_b]
      exact Nat.dvd_sub hek hdk
    have hkgcd : k ∣ Nat.gcd a b := Nat.dvd_gcd hka hkb
    change k ∣ 1
    exact hcopab ▸ hkgcd
  rcases divisor_cases hd0 hde hcop hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he_val : e = 37350 := by
      have := Nat.mul_div_cancel_left e (by norm_num : 0 < 1)
      rw [hde] at this
      norm_num at this
      exact this.symm
    have ha_val : a = 37351 := by omega
    rw [ha_val] at hpa
    exact np37351 hpa
  · have he_val : e = 18675 := by
      have := Nat.mul_div_cancel_left e (by norm_num : 0 < 2)
      rw [hde] at this
      norm_num at this
      exact this.symm
    have ha_val : a = 18677 := by omega
    rw [ha_val] at hpa
    exact np18677 hpa
  · have he_val : e = 4150 := by
      have := Nat.mul_div_cancel_left e (by norm_num : 0 < 9)
      rw [hde] at this
      norm_num at this
      exact this.symm
    have hb_val : b = 4141 := by omega
    rw [hb_val] at hpb
    exact np4141 hpb
  · have he_val : e = 1494 := by
      have := Nat.mul_div_cancel_left e (by norm_num : 0 < 25)
      rw [hde] at this
      norm_num at this
      exact this.symm
    have ha_val : a = 1519 := by omega
    rw [ha_val] at hpa
    exact np1519 hpa
  · have he_val : e = 450 := by
      have := Nat.mul_div_cancel_left e (by norm_num : 0 < 83)
      rw [hde] at this
      norm_num at this
      exact this.symm
    have ha_val : a = 533 := by omega
    rw [ha_val] at hpa
    exact np533 hpa
  · have he_val : e = 2075 := by
      have := Nat.mul_div_cancel_left e (by norm_num : 0 < 18)
      rw [hde] at this
      norm_num at this
      exact this.symm
    have ha_val : a = 2093 := by omega
    rw [ha_val] at hpa
    exact np2093 hpa
  · have he_val : e = 747 := by
      have := Nat.mul_div_cancel_left e (by norm_num : 0 < 50)
      rw [hde] at this
      norm_num at this
      exact this.symm
    have hb_val : b = 697 := by omega
    rw [hb_val] at hpb
    exact np697 hpb
  · have he_val : e = 225 := by
      have := Nat.mul_div_cancel_left e (by norm_num : 0 < 166)
      rw [hde] at this
      norm_num at this
      exact this.symm
    have ha_val : a = 391 := by omega
    rw [ha_val] at hpa
    exact np391 hpa

lemma case_diff2 {B : Finset ℕ} {e : ℕ → ℤ}
    (hk : B.card = 2) (hp : ∀ p ∈ B, 5 < p ∧ Nat.Prime p)
    (he : ∀ p ∈ B, e p = 1 ∨ e p = -1)
    (hsum : ∑ p ∈ B, e p * (p:ℤ)^2 = 149400) : False := by
  have hmod : (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 24) = Int.cast (0:ℤ) := by
    rw [hsum]
    decide
  have hsume := sum_eq_of_mod24 (B := B) (e := e) (T := 0) (by omega)
    (fun p hp0 => ⟨by have := (hp p hp0).1; omega, (hp p hp0).2⟩) he (by norm_num) hmod
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hk
  have hpp := hp p (Finset.mem_insert_self p {q})
  have hqp := hp q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have hsume2 : e p + e q = 0 := by simpa [Finset.sum_insert, hpq] using hsume
  have hsum2 : e p * (p:ℤ)^2 + e q * (q:ℤ)^2 = 149400 := by
    simpa [Finset.sum_insert, hpq] using hsum
  rcases he p (Finset.mem_insert_self p {q}) with hep | hep
  · have heq : e q = -1 := by omega
    have hdiff : (p:ℤ)^2 - (q:ℤ)^2 = 149400 := by
      rw [hep, heq] at hsum2
      linarith
    exact diff_sq_contradiction hpp.1 hpp.2 hqp.1 hqp.2 hpq hdiff
  · have heq : e q = 1 := by omega
    have hdiff : (q:ℤ)^2 - (p:ℤ)^2 = 149400 := by
      rw [hep, heq] at hsum2
      linarith
    exact diff_sq_contradiction hqp.1 hqp.2 hpp.1 hpp.2 (Ne.symm hpq) hdiff

lemma pair_mem (A N:Finset ℕ) (hA:A⊆({2,3,5}:Finset ℕ)) (hN:N⊆A) : (A,N)∈smallPairs := by
  have hAm := Finset.mem_powerset.mpr hA
  fin_cases hAm <;>
    (have hNm := Finset.mem_powerset.mpr hN
     fin_cases hNm <;> decide)

lemma small_sum_int {A N : Finset ℕ} {e : ℕ → ℤ}
    (hN : N = A.filter (fun p => e p = -1)) (he : ∀ p ∈ A, e p = 1 ∨ e p = -1) :
    ∑ p ∈ A, e p * (p:ℤ)^2 =
      ∑ p ∈ A, (if p ∈ N then (-1:ℤ) else 1) * (p:ℤ)^2 := by
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hpN : p ∈ N
  · have hep : e p = -1 := by
      have := hpN
      rw [hN] at this
      exact (Finset.mem_filter.mp this).2
    simp [hpN, hep]
  · have hep : e p = 1 := by
      rcases he p hp with h | h
      · exact h
      · exfalso
        apply hpN
        rw [hN]
        exact Finset.mem_filter.mpr ⟨hp, h⟩
    simp [hpN, hep]

lemma no_rep (s : Finset ℕ) (e : ℕ → ℤ)
    (hcard : s.card ≤ 5)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ (e p = 1 ∨ e p = -1))
    (hsum : ∑ p ∈ s, e p * (p:ℤ)^2 = 149416) : False := by
  generalize hAdef : s.filter (fun p => p < 6) = A
  generalize hBdef : s.filter (fun p => ¬ p < 6) = B
  generalize hNdef : A.filter (fun p => e p = -1) = N
  have hAsub : A ⊆ ({2,3,5} : Finset ℕ) := by
    intro p hpA
    rw [← hAdef] at hpA
    have hps := (Finset.mem_filter.mp hpA).1
    have hlt := (Finset.mem_filter.mp hpA).2
    have hpp := (hp p hps).1
    have hp0ne : p ≠ 0 := hpp.ne_zero
    have hp1ne : p ≠ 1 := hpp.ne_one
    have hp4ne : p ≠ 4 := by
      intro h
      subst h
      exact (by norm_num : ¬ Nat.Prime 4) hpp
    interval_cases p <;> simp_all
  have hNsub : N ⊆ A := by
    rw [← hNdef]
    exact Finset.filter_subset _ _
  have hpair := pair_mem A N hAsub hNsub
  have hcardAB : A.card + B.card = s.card := by
    rw [← hAdef, ← hBdef]
    exact Finset.card_filter_add_card_filter_not (fun p => p < 6)
  have hk : B.card ≤ 5 - A.card := by omega
  have hk6 : B.card ∈ List.range 6 := by
    apply List.mem_range.mpr
    omega
  have hB : ∀ p ∈ B, 5 < p ∧ Nat.Prime p := by
    intro p hpB
    rw [← hBdef] at hpB
    have hmem := Finset.mem_filter.mp hpB
    exact ⟨by omega, (hp p hmem.1).1⟩
  have heB : ∀ p ∈ B, e p = 1 ∨ e p = -1 := by
    intro p hpB
    rw [← hBdef] at hpB
    exact (hp p (Finset.mem_filter.mp hpB).1).2
  have heA : ∀ p ∈ A, e p = 1 ∨ e p = -1 := by
    intro p hpA
    rw [← hAdef] at hpA
    exact (hp p (Finset.mem_filter.mp hpA).1).2
  have hsplit : ∑ p ∈ s, e p * (p:ℤ)^2 =
      (∑ p ∈ A, e p * (p:ℤ)^2) + ∑ p ∈ B, e p * (p:ℤ)^2 :=
    by
      rw [← hAdef, ← hBdef]
      exact (Finset.sum_filter_add_sum_filter_not s (fun p => p < 6) _).symm
  have hlarge := mem_largeSums B hB e heB
  have hsmallZ : (Int.cast (∑ p ∈ A, e p * (p:ℤ)^2) : ZMod 120) = smallSumZ A N := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro p hpA
    have hsign := heA p hpA
    by_cases hpN : p ∈ N
    · have hep : e p = -1 := by
        have := hpN
        rw [← hNdef] at this
        exact (Finset.mem_filter.mp this).2
      simp [smallSumZ, hpN, hep]
    · have hep : e p = 1 := by
        rcases hsign with h | h
        · exact h
        · exfalso
          apply hpN
          rw [← hNdef]
          exact Finset.mem_filter.mpr ⟨hpA, h⟩
      simp [smallSumZ, hpN, hep]
  have hlarge' : (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 120) ∈ largeSums B.card := by
    convert hlarge using 1
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro p hpB
    push_cast
    rfl
  have hsumZ : (Int.cast (∑ p ∈ s, e p * (p:ℤ)^2) : ZMod 120) = 149416 := by
    rw [hsum]
    norm_cast
  have htot : (Int.cast (∑ p ∈ A, e p * (p:ℤ)^2) : ZMod 120) +
      (Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) : ZMod 120) = 149416 := by
    rw [← Int.cast_add, ← hsplit]
    exact hsumZ
  have hcond : (149416:ZMod 120) - smallSumZ A N ∈ largeSums B.card := by
    rw [← hsmallZ]
    have hsub : (149416:ZMod 120) - (Int.cast (∑ p ∈ A, e p * (p:ℤ)^2) : ZMod 120) =
        Int.cast (∑ p ∈ B, e p * (p:ℤ)^2) := by
      rw [← htot]
      simp
    rw [hsub]
    exact hlarge'
  have hcase := classify (A, N) hpair B.card hk6 hk hcond
  simp [allowed] at hcase
  have hlargeSum : ∑ p ∈ B, e p * (p:ℤ)^2 =
      149416 - ∑ p ∈ A, e p * (p:ℤ)^2 := by
    rw [hsplit] at hsum
    omega
  have hsmallInt := small_sum_int hNdef.symm heA
  rw [hsmallInt] at hlargeSum
  rcases hcase with h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl, hk4⟩
    norm_num at hlargeSum
    exact case_neg4 hk4 hB heB hlargeSum
  · rcases h with ⟨rfl, rfl, hk3⟩
    norm_num at hlargeSum
    exact case_sum3 hk3 hB heB hlargeSum
  · rcases h with ⟨rfl, rfl, hk3⟩
    norm_num at hlargeSum
    exact case_neg3 hk3 hB heB hlargeSum
  · rcases h with ⟨rfl, rfl, hk2⟩
    norm_num at hlargeSum
    exact case_sum2_7 hk2 hB heB hlargeSum
  · rcases h with ⟨rfl, rfl, hk0⟩
    norm_num at hlargeSum
    have : ∑ p ∈ B, e p * (p:ℤ)^2 = 0 := by
      rw [hk0]
      simp
    omega
  · rcases h with ⟨rfl, rfl, hk2⟩
    norm_num at hlargeSum
    exact case_diff2 hk2 hB heB hlargeSum
  · rcases h with ⟨rfl, rfl, hk2⟩
    norm_num at hlargeSum
    exact case_sum2_19 hk2 hB heB hlargeSum

theorem Task.claim_fails : ¬ Src.S_oeis_a088910.Claim := by
  intro h
  unfold Src.S_oeis_a088910.Claim at h
  obtain ⟨k, hk, hk5⟩ := h 149416 (by norm_num)
  have hkS : k ∈ {j : ℕ | ∃ (s : Finset ℕ) (e : ℕ → ℤ),
      s.card = j ∧
      (∀ p ∈ s, Nat.Prime p ∧ (e p = 1 ∨ e p = -1)) ∧
      Finset.sum s (fun p => e p * (p : ℤ) ^ 2) = (149416 : ℤ)} := hk.1
  obtain ⟨s, e, hcard, hp, hsum⟩ := hkS
  apply no_rep s e (by omega) hp hsum

namespace Src.S_oeis_a088910.Bridge

lemma claim_of_rep (h : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ OMA.S_oeis_a088910.Rep n k) :
    Claim := by
  intro n _
  obtain ⟨k, hk1, hk5, p, hinj, hprime, e, he, hsum⟩ := h n
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hmem : k ∈ {j : ℕ | ∃ (s : Finset ℕ) (e : ℕ → ℤ),
      s.card = j ∧
      (∀ p ∈ s, Nat.Prime p ∧ (e p = 1 ∨ e p = -1)) ∧
      Finset.sum s (fun p => e p * (p : ℤ) ^ 2) = (n : ℤ)} := by
    refine ⟨Finset.univ.image p, fun q => e (Function.invFun p q), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro q hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
      dsimp only
      rw [Function.leftInverse_invFun hinj i]
      exact ⟨hprime i, he i⟩
    · rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
      simp only [Function.leftInverse_invFun hinj _]
      exact hsum
  exact ⟨sInf _, ⟨Nat.sInf_mem ⟨k, hmem⟩, fun j hj => Nat.sInf_le hj⟩,
    le_trans (Nat.sInf_le hmem) hk5⟩

end Src.S_oeis_a088910.Bridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088910.main) := fun h =>
  Task.claim_fails (Src.S_oeis_a088910.Bridge.claim_of_rep h)
