import OMAStatements.S_arxiv_2609_31489

/-!
# Proof of arXiv:2609.31489 (Hou and Zhao, Conjecture 5.10)

For every `m ≥ 3` and `n = 2 * m + 1`, the Welch function `W(x) = x^(2^m + 3)` on
`GaloisField 2 n` is not 3rd-order sum-free.

## Proof outline
1. For any `m` and `x, z ∈ F` of characteristic 2, the 3rd-order sum of `W` over `span(1, x, z)`
   equals `(x^(2^m) + x) * (z^2 + z) + (z^(2^m) + z) * (x^2 + x)`.
2. For `m = 3` (`n = 7`), the polynomial `X^7 + X + 1` divides `X^128 - X` over `ZMod 2`, hence
   has a root `α ∈ GaloisField 2 7`. The vectors `![1, α, α^3]` are linearly independent over
   `ZMod 2` and have zero Welch sum.
3. For `m ≥ 4` (`n = 2 * m + 1 ≥ 9`), assume for contradiction that `W` is 3rd-order sum-free.
   Define `Ψ u = u + u^(2^(m+1) - 1)` on `U₁ = {u ∈ F \ {0, 1} | tr u⁻¹ = 1}`.
   - Using `S β z = z^(2^(m+1)) + z^2 + β * z`, we construct explicit distinct partners
     `v₁ u, v₂ u ∈ U₁` with `Ψ (v₁ u) = Ψ (v₂ u) = Ψ u` and `u + v₁ u + v₂ u = 0`, and prove via
     a cubic equation that `{u, v₁ u, v₂ u}` is the complete fiber of `Ψ` over `Ψ u`.
   - Any collision `Ψ u₁ = Ψ u₂` between distinct trace-zero elements yields a zero-sum
     3-dimensional subspace, so every fiber in `U₁` has exactly one trace-0 element and two
     trace-1 elements, giving `|U₁,₁| = 2 * |U₁,₀|`.
   - Expressing `|U₁,₀|` and `|U₁,₁|` via the binary Kloosterman sum
     `K(1) = ∑_{x ≠ 0} (-1)^(tr(x + x⁻¹))` yields `3 * K(1) = 2^n + 1`.
   - An elementary fourth-moment computation yields
     `∑_{a ∈ F} K(a)^4 = q * (2 * q^2 - 2 * q - 3)` (`q = 2^n`), giving
     `(q + 1)^4 + 81 ≤ 81 * q * (2 * q^2 - 2 * q - 3)`, which fails for `q = 2^(2*m+1) ≥ 512`.
-/

namespace OMA.P_arxiv_2609_31489

open Finset Polynomial
open OMA.S_arxiv_2609_31489

/-! ### Part 1: Characteristic-2 helpers and Welch 3rd-order derivative -/

section BasicFieldHelpers

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma eq_zero_or_one_of_sq_eq {F : Type*} [Field F] {x : F} (h : x ^ 2 = x) :
    x = 0 ∨ x = 1 := by
  have h1 : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← sq, h, sub_self]
  rcases mul_eq_zero.mp h1 with hx | hx
  · exact Or.inl hx
  · exact Or.inr (sub_eq_zero.mp hx)

private lemma zmod2_smul_eq {F : Type*} [Field F] [Algebra (ZMod 2) F] (c : ZMod 2) (x : F) :
    c • x = if c = 0 then 0 else x := by
  rcases zmod2_cases c with rfl | rfl
  · simp
  · simp

end BasicFieldHelpers

section CharTwoHelpers

variable {F : Type*} [Field F] [CharP F 2]

private lemma two_eq_zero' : (2 : F) = 0 := CharTwo.two_eq_zero

private lemma add_self_eq_zero' (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x

private lemma eq_of_add_eq_zero {x y : F} (h : x + y = 0) : x = y := by
  calc x = x + (x + y) := by rw [h, add_zero]
    _ = (x + x) + y := by rw [add_assoc]
    _ = y := by rw [add_self_eq_zero', zero_add]

private lemma add_eq_iff {x y z : F} : x + y = z ↔ x = y + z := by
  constructor <;> intro h
  · calc x = (x + y) + y := by rw [add_assoc, add_self_eq_zero', add_zero]
      _ = z + y := by rw [h]
      _ = y + z := add_comm z y
  · rw [h, add_comm y z, add_assoc, add_self_eq_zero', add_zero]

private lemma add_sq' (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x * y) * two_eq_zero' (F := F)

private lemma add_pow_two_pow (x y : F) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq']

private lemma sum_pow_two_pow {ι : Type*} (s : Finset ι) (f : ι → F) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k two_ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow, ih, Finset.sum_insert ha]

private lemma eq_of_sq_eq {x y : F} (h : x ^ 2 = y ^ 2) : x = y := by
  have h1 : x + y = 0 := eq_zero_of_pow_eq_zero (by rw [add_sq', h, add_self_eq_zero'])
  exact eq_of_add_eq_zero h1

private lemma pair_expand (a b c : F) :
    a * b * c + (1 + a) * (1 + b) * (1 + c) =
      1 + a + b + c + a * b + a * c + b * c := by
  linear_combination (a * b * c) * two_eq_zero' (F := F)

/-- Explicit 8-term expansion of the 3rd-order derivative of `x^(2^m + 3)` on `span(1, x, z)`. -/
private lemma sum_welch_span [Algebra (ZMod 2) F] (m : ℕ) (x z : F) :
    (∑ c : Fin 3 → ZMod 2, (0 + ∑ i : Fin 3, c i • ![1, x, z] i) ^ (2 ^ m + 3)) =
      (x ^ (2 ^ m) + x) * (z ^ 2 + z) + (z ^ (2 ^ m) + z) * (x ^ 2 + x) := by
  have hsum :
      (∑ c : Fin 3 → ZMod 2, (0 + ∑ i : Fin 3, c i • ![1, x, z] i) ^ (2 ^ m + 3)) =
        (0 : F) ^ (2 ^ m + 3) + (1 : F) ^ (2 ^ m + 3) +
        (x ^ (2 ^ m + 3) + (1 + x) ^ (2 ^ m + 3)) +
        (z ^ (2 ^ m + 3) + (1 + z) ^ (2 ^ m + 3)) +
        ((x + z) ^ (2 ^ m + 3) + (1 + x + z) ^ (2 ^ m + 3)) := by
    let e : (Fin 3 → ZMod 2) ≃ ZMod 2 × (ZMod 2 × ZMod 2) :=
      { toFun := fun c => (c 0, (c 1, c 2))
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun c => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e _
      (fun t => (0 + (t.1 • (1 : F) + t.2.1 • x + t.2.2 • z)) ^ (2 ^ m + 3))]
    · rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hz2 : ∀ f : ZMod 2 → F, ∑ a : ZMod 2, f a = f 0 + f 1 := fun f => by
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
          Finset.sum_pair (by decide)]
      simp_rw [hz2]
      simp only [zero_smul, one_smul, zero_add, add_zero]
      ring
    · intro c
      simp [e, Fin.sum_univ_three, add_assoc]
  rw [hsum]
  have hp : ∀ v : F, v ^ (2 ^ m + 3) = v ^ (2 ^ m) * v ^ 2 * v := fun v => by
    rw [pow_add, pow_succ, pow_succ, pow_one]; ring
  simp only [hp, zero_pow (pow_ne_zero m two_ne_zero), one_pow, add_pow_two_pow, add_sq',
    zero_mul, mul_zero, zero_add, mul_one]
  set X : F := x ^ (2 ^ m)
  set Z : F := z ^ (2 ^ m)
  have h1 : 1 + X + Z = 1 + (X + Z) := by ring
  have h2 : 1 + x ^ 2 + z ^ 2 = 1 + (x ^ 2 + z ^ 2) := by ring
  have h3 : 1 + x + z = 1 + (x + z) := by ring
  rw [h1, h2, h3, pair_expand X (x ^ 2) x, pair_expand Z (z ^ 2) z,
    pair_expand (X + Z) (x ^ 2 + z ^ 2) (x + z)]
  linear_combination
    (2 + X + Z + x + z + x ^ 2 + z ^ 2 + X * x ^ 2 + Z * z ^ 2 + X * x + Z * z +
      x ^ 2 * x + z ^ 2 * z - x * z) * two_eq_zero' (F := F)

end CharTwoHelpers

/-! ### Part 2: Explicit witness for `m = 3` (`n = 7`) -/

section CaseM3

private lemma exists_root_of_dvd_prod_X_sub_C {F : Type*} [Field F] [DecidableEq F]
    (s : Finset F) (q : F[X]) (hdvd : q ∣ ∏ a ∈ s, (X - C a)) (hdeg : 0 < q.natDegree) :
    ∃ a ∈ s, q.IsRoot a := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    have h0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd)
    omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    by_cases hroot : q.IsRoot a
    · exact ⟨a, Finset.mem_insert_self a s, hroot⟩
    · have hcop : IsCoprime (X - C a) q := by
        have hprime : Prime (X - C a) := Polynomial.prime_X_sub_C a
        have hndvd : ¬ (X - C a) ∣ q := by
          intro h; exact hroot (Polynomial.dvd_iff_isRoot.mp h)
        exact (hprime.irreducible.coprime_iff_not_dvd).mpr hndvd
      have hdvd' : q ∣ ∏ b ∈ s, (X - C b) :=
        hcop.symm.dvd_of_dvd_mul_left hdvd
      rcases ih q hdvd' hdeg with ⟨b, hbs, hrb⟩
      exact ⟨b, Finset.mem_insert_of_mem hbs, hrb⟩

private lemma exists_root_case3_gen {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hcard : Fintype.card F = 128) :
    ∃ α : F, α ^ 7 + α + 1 = 0 := by
  set p : F[X] := X ^ 7 + X + 1
  have h2 : (2 : F[X]) = 0 := by
    rw [← Polynomial.C_ofNat]; exact Polynomial.C_eq_zero.mpr two_eq_zero'
  have hsq : ∀ a b : F[X], (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    linear_combination (a * b) * h2
  have d8 : p ∣ X ^ 8 + X ^ 2 + X := ⟨X, by dsimp only [p]; ring⟩
  have d16 : p ∣ X ^ 16 + X ^ 4 + X ^ 2 := by
    have h := dvd_pow d8 (by decide : 2 ≠ 0)
    have heq : (X ^ 8 + X ^ 2 + X : F[X]) ^ 2 = X ^ 16 + X ^ 4 + X ^ 2 := by
      rw [hsq, hsq]; ring
    rwa [heq] at h
  have d32 : p ∣ X ^ 32 + X ^ 4 + X ^ 2 + X := by
    have h := dvd_add (dvd_pow d16 (by decide : 2 ≠ 0)) d8
    have heq : (X ^ 16 + X ^ 4 + X ^ 2 : F[X]) ^ 2 + (X ^ 8 + X ^ 2 + X) =
        X ^ 32 + X ^ 4 + X ^ 2 + X := by
      rw [hsq, hsq]; linear_combination (X ^ 8) * h2
    rwa [heq] at h
  have d64 : p ∣ X ^ 64 + X ^ 4 + X := by
    have h := dvd_add (dvd_pow d32 (by decide : 2 ≠ 0)) d8
    have heq : (X ^ 32 + X ^ 4 + X ^ 2 + X : F[X]) ^ 2 + (X ^ 8 + X ^ 2 + X) =
        X ^ 64 + X ^ 4 + X := by
      rw [hsq, hsq, hsq]; linear_combination (X ^ 8 + X ^ 2) * h2
    rwa [heq] at h
  have d128 : p ∣ X ^ 128 - X := by
    have h := dvd_add (dvd_pow d64 (by decide : 2 ≠ 0)) d8
    have heq : (X ^ 64 + X ^ 4 + X : F[X]) ^ 2 + (X ^ 8 + X ^ 2 + X) = X ^ 128 - X := by
      rw [hsq, hsq]; linear_combination (X ^ 8 + X ^ 2 + X) * h2
    rwa [heq] at h
  -- X^128 - X = ∏ a : F, (X - C a)
  have hprod_eq : (∏ a : F, (X - C a)) = X ^ 128 - X := by
    have hdvd_prod : (∏ a : F, (X - C a)) ∣ (X ^ 128 - X) := by
      apply Finset.prod_dvd_of_coprime
      · intro a _ b _ hab
        exact Polynomial.pairwise_coprime_X_sub_C (fun _ _ h => h) hab
      · intro a _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero, ← hcard]
        exact FiniteField.pow_card a
    have hmonic1 : (∏ a : F, (X - C a)).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
    have hmonic2 : (X ^ 128 - X : F[X]).Monic := by
      apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 128)
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      decide
    have hdeg1 : (∏ a : F, (X - C a)).natDegree = 128 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
      simp [hcard]
    have hdeg2 : (X ^ 128 - X : F[X]).natDegree = 128 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 128
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    rcases hdvd_prod with ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr
      have : (X ^ 128 - X : F[X]).natDegree = 0 := by rw [hr, Polynomial.natDegree_zero]
      omega
    have hrdeg : r.natDegree = 0 := by
      have hmul := hmonic1.natDegree_mul' hr0
      rw [← hr, hdeg1, hdeg2] at hmul; omega
    have hlc : r.leadingCoeff = 1 := by
      have h2lc := hmonic2.leadingCoeff
      rw [hr, Polynomial.leadingCoeff_mul, hmonic1.leadingCoeff, one_mul] at h2lc
      exact h2lc
    have hr1 : r = 1 := by
      have hc0 : r.coeff 0 = 1 := by
        rw [← hrdeg]; exact hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg, hc0, map_one]
    rw [hr, hr1, mul_one]
  rw [← hprod_eq] at d128
  have hdeg_p : 0 < p.natDegree := by
    have : p.natDegree = 7 := by dsimp only [p]; compute_degree!
    omega
  rcases exists_root_of_dvd_prod_X_sub_C Finset.univ p d128 hdeg_p with ⟨α, _, hα⟩
  refine ⟨α, ?_⟩
  simpa [Polynomial.IsRoot, p] using hα

private lemma exists_root_case3 :
    ∃ α : GaloisField 2 7, α ^ 7 + α + 1 = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP (GaloisField 2 7) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 7)).injective 2
  let : Fintype (GaloisField 2 7) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 7) = 128 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 7 (by decide)]
    norm_num
  exact exists_root_case3_gen hcard

private lemma not_isSumFree_case3 :
    ¬ IsSumFree (GaloisField 2 7) 3 (welch 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP (GaloisField 2 7) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 7)).injective 2
  rcases exists_root_case3 with ⟨α, hα⟩
  intro hsf
  have h2 : (2 : GaloisField 2 7) = 0 := two_eq_zero'
  have hlin : LinearIndependent (ZMod 2) (![1, α, α ^ 3] : Fin 3 → GaloisField 2 7) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • (1 : GaloisField 2 7) + c 1 • α + c 2 • α ^ 3 = 0 := by
      simpa [Fin.sum_univ_three] using hc
    have hα0 : α ≠ 0 := by
      intro h0; rw [h0] at hα; simp at hα
    have hα1 : α ≠ 1 := by
      intro h1; rw [h1] at hα
      have : (1 : GaloisField 2 7) = 0 := by linear_combination hα - h2
      exact one_ne_zero this
    have hall : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
      rcases zmod2_cases (c 0) with h0 | h0 <;>
      rcases zmod2_cases (c 1) with h1 | h1 <;>
      rcases zmod2_cases (c 2) with h2' | h2'
      · exact ⟨h0, h1, h2'⟩
      · rw [h0, h1, h2'] at hsum; simp only [zero_smul, one_smul, zero_add] at hsum
        exact absurd (eq_zero_of_pow_eq_zero hsum) hα0
      · rw [h0, h1, h2'] at hsum; simp only [zero_smul, one_smul, zero_add, add_zero] at hsum
        exact absurd hsum hα0
      · rw [h0, h1, h2'] at hsum; simp only [zero_smul, one_smul, zero_add] at hsum
        have hmul : α * (α + 1) ^ 2 = 0 := by
          linear_combination hsum + (α ^ 2) * h2
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h hα0
        · have : α = 1 := eq_of_add_eq_zero (eq_zero_of_pow_eq_zero h)
          exact absurd this hα1
      · rw [h0, h1, h2'] at hsum; simp only [zero_smul, one_smul, add_zero] at hsum
        exact absurd hsum one_ne_zero
      · rw [h0, h1, h2'] at hsum; simp only [zero_smul, one_smul, add_zero] at hsum
        have hcube : α ^ 3 = 1 := (eq_of_add_eq_zero hsum).symm
        have h7 : α ^ 7 = α := by
          calc α ^ 7 = (α ^ 3) ^ 2 * α := by ring
            _ = 1 ^ 2 * α := by rw [hcube]
            _ = α := by ring
        have : (1 : GaloisField 2 7) = 0 := by linear_combination hα - h7 - α * h2
        exact absurd this one_ne_zero
      · rw [h0, h1, h2'] at hsum; simp only [zero_smul, one_smul, add_zero] at hsum
        have : α = 1 := (eq_of_add_eq_zero hsum).symm
        exact absurd this hα1
      · rw [h0, h1, h2'] at hsum; simp only [one_smul] at hsum
        have h3 : α ^ 3 = α + 1 := by
          have : (1 + α) + α ^ 3 = 0 := hsum
          calc α ^ 3 = 1 + α := (eq_of_add_eq_zero this).symm
            _ = α + 1 := add_comm 1 α
        have h7 : α ^ 7 = 1 := by
          calc α ^ 7 = (α ^ 3) ^ 2 * α := by ring
            _ = (α + 1) ^ 2 * α := by rw [h3]
            _ = (α ^ 2 + 1) * α := by rw [add_sq', one_pow]
            _ = α ^ 3 + α := by ring
            _ = (α + 1) + α := by rw [h3]
            _ = 1 := by linear_combination α * h2
        have : α = 0 := by linear_combination hα - h7 - h2
        exact absurd this hα0
    intro i
    fin_cases i
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  have hzero :
      (∑ c : Fin 3 → ZMod 2, welch 3 (0 + ∑ i : Fin 3, c i • ![1, α, α ^ 3] i)) = 0 := by
    unfold welch
    rw [sum_welch_span 3 α (α ^ 3)]
    have h7 : α ^ 7 = α + 1 := eq_of_add_eq_zero (by linear_combination hα)
    have h8 : α ^ 8 + α = α ^ 2 := by
      calc α ^ 8 + α = α * α ^ 7 + α := by ring
        _ = α * (α + 1) + α := by rw [h7]
        _ = α ^ 2 := by linear_combination α * h2
    have h14 : α ^ 14 = α ^ 2 + 1 := by
      calc α ^ 14 = (α ^ 7) ^ 2 := by ring
        _ = (α + 1) ^ 2 := by rw [h7]
        _ = α ^ 2 + 1 := by rw [add_sq', one_pow]
    have h24 : (α ^ 3) ^ 8 + α ^ 3 = α ^ 6 + α ^ 5 + α ^ 4 := by
      calc (α ^ 3) ^ 8 + α ^ 3 = α ^ 3 * α ^ 7 * α ^ 14 + α ^ 3 := by ring
        _ = α ^ 3 * (α + 1) * (α ^ 2 + 1) + α ^ 3 := by rw [h7, h14]
        _ = α ^ 6 + α ^ 5 + α ^ 4 := by linear_combination (α ^ 3) * h2
    rw [show (2 : ℕ) ^ 3 = 8 by norm_num, h8, h24]
    linear_combination (α ^ 8 + α ^ 7 + α ^ 6 + α ^ 5) * h2
  exact hsf 0 ![1, α, α ^ 3] hlin hzero

end CaseM3

/-! ### Part 3: Trace, Artin-Schreier surjectivity, and additive characters on `F = GF(2^(2m+1))` -/

section OddBinaryField

/-- Absolute trace on a field of order `2^n`. -/
private def tr {F : Type*} [Semiring F] (n : ℕ) (x : F) : F :=
  ∑ j ∈ Finset.range n, x ^ (2 ^ j)

private lemma tr_zero {F : Type*} [Semiring F] (n : ℕ) : tr n (0 : F) = 0 := by
  simp [tr, zero_pow (pow_ne_zero _ two_ne_zero)]

private lemma tr_add {F : Type*} [Field F] [CharP F 2] (n : ℕ) (x y : F) :
    tr n (x + y) = tr n x + tr n y := by
  simp only [tr, add_pow_two_pow, Finset.sum_add_distrib]

private lemma tr_one_odd {F : Type*} [Field F] [CharP F 2] (m : ℕ) :
    tr (2 * m + 1) (1 : F) = 1 := by
  simp only [tr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [two_eq_zero', zero_mul, zero_add]

private lemma pow_card_eq {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ (2 * m + 1)) (x : F) :
    x ^ (2 ^ (2 * m + 1)) = x := by
  rw [← hcard]; exact FiniteField.pow_card x

private lemma tr_sq {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ (2 * m + 1)) (x : F) :
    tr (2 * m + 1) (x ^ 2) = tr (2 * m + 1) x := by
  set n := 2 * m + 1
  have h1 : tr n (x ^ 2) = ∑ j ∈ Finset.range n, x ^ (2 ^ (j + 1)) := by
    simp only [tr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm 2, ← pow_succ]
  rw [h1]
  have hshift := Finset.sum_range_succ (fun j => x ^ (2 ^ j)) n
  have hshift' := Finset.sum_range_succ' (fun j => x ^ (2 ^ j)) n
  have htop : x ^ (2 ^ n) = x := pow_card_eq hcard x
  have hbot : x ^ (2 ^ 0) = x := by simp
  have heq : (∑ j ∈ Finset.range n, x ^ (2 ^ (j + 1))) + x ^ (2 ^ 0) =
      (∑ j ∈ Finset.range n, x ^ (2 ^ j)) + x ^ (2 ^ n) := by
    rw [← hshift', hshift]
  rw [htop, hbot] at heq
  exact add_right_cancel heq

private lemma tr_pow_two_pow {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ (2 * m + 1)) (x : F) (k : ℕ) :
    tr (2 * m + 1) (x ^ (2 ^ k)) = tr (2 * m + 1) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, tr_sq hcard, ih]

private lemma wp_pow_two_pow_sum {F : Type*} [Field F] [CharP F 2] (x : F) (k : ℕ) :
    x ^ (2 ^ k) + x = ∑ j ∈ Finset.range k, (x ^ 2 + x) ^ (2 ^ j) := by
  induction k with
  | zero => simp [add_self_eq_zero']
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, add_pow_two_pow, ← pow_mul, mul_comm 2, ← pow_succ]
    calc x ^ (2 ^ (k + 1)) + x
        = (x ^ (2 ^ k) + x ^ (2 ^ k)) + (x ^ (2 ^ (k + 1)) + x) := by
          rw [add_self_eq_zero', zero_add]
      _ = x ^ (2 ^ k) + x + (x ^ (2 ^ (k + 1)) + x ^ (2 ^ k)) := by ring

/-- Canonical additive character `χ(x) = (-1)^(tr x)` on `F`. -/
private def chi {F : Type*} [Semiring F] [DecidableEq F] (n : ℕ) (x : F) : ℤ :=
  if tr n x = 0 then 1 else -1

private lemma chi_zero {F : Type*} [Semiring F] [DecidableEq F] (n : ℕ) :
    chi n (0 : F) = 1 := by
  simp [chi, tr_zero]

variable {m : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

omit [DecidableEq F] in
private lemma tr_eq_zero_or_one (hcard : Fintype.card F = 2 ^ (2 * m + 1)) (x : F) :
    tr (2 * m + 1) x = 0 ∨ tr (2 * m + 1) x = 1 := by
  apply eq_zero_or_one_of_sq_eq
  calc (tr (2 * m + 1) x) ^ 2
      = ∑ j ∈ Finset.range (2 * m + 1), (x ^ (2 ^ j)) ^ 2 := by
        unfold tr
        simpa using sum_pow_two_pow (Finset.range (2 * m + 1)) (fun j => x ^ (2 ^ j)) 1
    _ = tr (2 * m + 1) (x ^ 2) := by
        simp only [tr]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul, ← pow_mul, mul_comm]
    _ = tr (2 * m + 1) x := tr_sq hcard x

private lemma card_tr_eq_zero_and_one (hcard : Fintype.card F = 2 ^ (2 * m + 1)) :
    (Finset.univ.filter (fun x : F => tr (2 * m + 1) x = 0)).card = 2 ^ (2 * m) ∧
    (Finset.univ.filter (fun x : F => tr (2 * m + 1) x = 1)).card = 2 ^ (2 * m) := by
  set S0 := Finset.univ.filter (fun x : F => tr (2 * m + 1) x = 0)
  set S1 := Finset.univ.filter (fun x : F => tr (2 * m + 1) x = 1)
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun x _ => x + 1) ?_ ?_ ?_
    · intro x hx
      simp only [S0, S1, mem_filter, mem_univ, true_and] at hx ⊢
      rw [tr_add, hx, tr_one_odd, zero_add]
    · intro x _ y _ hxy
      exact add_right_cancel hxy
    · intro y hy
      refine ⟨y + 1, ?_, ?_⟩
      · simp only [S0, S1, mem_filter, mem_univ, true_and] at hy ⊢
        rw [tr_add, hy, tr_one_odd, add_self_eq_zero']
      · rw [add_assoc, add_self_eq_zero', add_zero]
  have hunion : S0.card + S1.card = Fintype.card F := by
    rw [← Finset.card_union_of_disjoint]
    · have : S0 ∪ S1 = Finset.univ := by
        ext x
        simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact tr_eq_zero_or_one hcard x
      rw [this, Finset.card_univ]
    · rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [S0, S1, mem_filter, mem_univ, true_and] at hx0 hx1
      exact zero_ne_one (hx0.symm.trans hx1)
  rw [hcard, pow_succ] at hunion
  omega

/-- Artin-Schreier surjectivity: `x ↦ x^2 + x` is 2-to-1 onto `{t | tr t = 0}`. -/
private lemma image_wp_eq_ker_tr (hcard : Fintype.card F = 2 ^ (2 * m + 1)) :
    Finset.univ.image (fun x : F => x ^ 2 + x) =
      Finset.univ.filter (fun t : F => tr (2 * m + 1) t = 0) := by
  set wp : F → F := fun x => x ^ 2 + x
  set K := Finset.univ.filter (fun t : F => tr (2 * m + 1) t = 0)
  have hsub : Finset.univ.image wp ⊆ K := by
    intro t ht
    rcases mem_image.mp ht with ⟨x, _, rfl⟩
    simp only [K, wp, mem_filter, mem_univ, true_and]
    rw [tr_add, tr_sq hcard, add_self_eq_zero']
  have hfiber : ∀ t ∈ Finset.univ.image wp,
      (Finset.univ.filter (fun x : F => wp x = t)).card = 2 := by
    intro t ht
    rcases mem_image.mp ht with ⟨x, _, rfl⟩
    have hset : Finset.univ.filter (fun y : F => wp y = wp x) = {x, x + 1} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, wp]
      constructor
      · intro h
        have h0 : (y + x) ^ 2 = y + x := by
          rw [add_sq']
          have hyx : (y ^ 2 + x ^ 2) + (y + x) = 0 := by
            calc (y ^ 2 + x ^ 2) + (y + x) = (y ^ 2 + y) + (x ^ 2 + x) := by ring
              _ = (x ^ 2 + x) + (x ^ 2 + x) := by rw [h]
              _ = 0 := add_self_eq_zero' _
          exact eq_of_add_eq_zero hyx
        rcases eq_zero_or_one_of_sq_eq h0 with h' | h'
        · left; exact eq_of_add_eq_zero h'
        · right; rw [add_eq_iff, add_comm] at h'; rw [add_comm] at h'; exact h'
      · rintro (rfl | rfl)
        · rfl
        · rw [add_sq', one_pow]
          calc x ^ 2 + 1 + (x + 1) = x ^ 2 + x + (1 + 1) := by ring
            _ = x ^ 2 + x := by rw [add_self_eq_zero', add_zero]
    rw [hset, Finset.card_pair]
    intro h
    have h0 : (0 : F) = 1 := add_left_cancel (a := x) (by rw [add_zero]; exact h)
    exact zero_ne_one h0
  have hcard_img : 2 * (Finset.univ.image wp).card = Fintype.card F := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := wp) (s := Finset.univ)
      (t := Finset.univ.image wp) (fun x hx => mem_image_of_mem wp hx)
    rw [Finset.card_univ] at h1
    rw [Finset.sum_congr rfl hfiber] at h1
    simp only [Finset.sum_const, smul_eq_mul] at h1
    omega
  have hK : K.card = 2 ^ (2 * m) := (card_tr_eq_zero_and_one hcard).1
  rw [hcard, pow_succ] at hcard_img
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

private lemma exists_wp_eq (hcard : Fintype.card F = 2 ^ (2 * m + 1)) {t : F}
    (ht : tr (2 * m + 1) t = 0) : ∃ x : F, x ^ 2 + x = t := by
  have hmem : t ∈ Finset.univ.image (fun x : F => x ^ 2 + x) := by
    rw [image_wp_eq_ker_tr hcard]
    simp [ht]
  rcases mem_image.mp hmem with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

private lemma chi_add (hcard : Fintype.card F = 2 ^ (2 * m + 1)) (x y : F) :
    chi (2 * m + 1) (x + y) = chi (2 * m + 1) x * chi (2 * m + 1) y := by
  unfold chi
  rw [tr_add]
  rcases tr_eq_zero_or_one hcard x with hx | hx <;>
  rcases tr_eq_zero_or_one hcard y with hy | hy <;>
    simp [hx, hy, add_self_eq_zero', one_ne_zero]

private lemma sum_chi_mul (hcard : Fintype.card F = 2 ^ (2 * m + 1)) (b : F) :
    (∑ a : F, chi (2 * m + 1) (a * b)) = if b = 0 then (Fintype.card F : ℤ) else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [chi_zero]
  · rw [if_neg hb]
    have h1 : chi (2 * m + 1) (b⁻¹ * b) = -1 := by
      rw [inv_mul_cancel₀ hb]
      simp [chi, tr_one_odd, one_ne_zero]
    set S : ℤ := ∑ a : F, chi (2 * m + 1) (a * b)
    have hshift : S = -S := by
      calc S = ∑ a : F, chi (2 * m + 1) ((a + b⁻¹) * b) :=
            (Fintype.sum_equiv (Equiv.addRight b⁻¹) _ _ (fun _ => rfl)).symm
        _ = ∑ a : F, -chi (2 * m + 1) (a * b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [add_mul, chi_add hcard, h1, mul_neg_one]
        _ = -S := by rw [Finset.sum_neg_distrib]
    omega

end OddBinaryField

/-! ### Part 4: The map `Ψ`, its fibers on `U₁`, and the Kloosterman relation -/

section PsiFibers

/-- `Ψ m u = u + u^(2^(m+1) - 1)`, so `u * Ψ m u = u^2 + u^(2^(m+1))`. -/
private def Psi {F : Type*} [Semiring F] (m : ℕ) (u : F) : F :=
  u + u ^ (2 ^ (m + 1) - 1)

private lemma mul_Psi {F : Type*} [CommSemiring F] (m : ℕ) (u : F) :
    u * Psi m u = u ^ 2 + u ^ (2 ^ (m + 1)) := by
  unfold Psi
  rw [mul_add, ← sq, ← pow_succ']
  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  rw [Nat.sub_add_cancel hpos]

/-- Linearized operator `S m β z = z^(2^(m+1)) + z^2 + β * z`. -/
private def Sop {F : Type*} [Semiring F] (m : ℕ) (β z : F) : F :=
  z ^ (2 ^ (m + 1)) + z ^ 2 + β * z

private lemma Sop_add {F : Type*} [Field F] [CharP F 2] (m : ℕ) (β x y : F) :
    Sop m β (x + y) = Sop m β x + Sop m β y := by
  unfold Sop
  rw [add_pow_two_pow, add_sq', mul_add]
  ring

private lemma Sop_one {F : Type*} [Field F] [CharP F 2] (m : ℕ) (β : F) :
    Sop m β 1 = β := by
  unfold Sop
  simp [one_pow, add_self_eq_zero']

private lemma y2_sq_add_y2 {F : Type*} [Field F] [CharP F 2] (m : ℕ) (u : F) :
    (∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + 1))) ^ 2 +
      (∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + 1))) =
      (u⁻¹) ^ (2 ^ (m + 1)) + (u⁻¹) ^ 2 := by
  induction m with
  | zero => simp [add_self_eq_zero']
  | succ m ih =>
    rw [Finset.sum_range_succ, add_sq']
    have hlast : ((u⁻¹) ^ (2 ^ (m + 1))) ^ 2 = (u⁻¹) ^ (2 ^ (m + 2)) := by
      rw [← pow_mul, ← pow_succ]
    rw [hlast]
    calc (∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + 1))) ^ 2 + (u⁻¹) ^ (2 ^ (m + 2)) +
          ((∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + 1))) + (u⁻¹) ^ (2 ^ (m + 1)))
        = ((∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + 1))) ^ 2 +
            ∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + 1))) +
            (u⁻¹) ^ (2 ^ (m + 2)) + (u⁻¹) ^ (2 ^ (m + 1)) := by ring
      _ = ((u⁻¹) ^ (2 ^ (m + 1)) + (u⁻¹) ^ 2) +
            (u⁻¹) ^ (2 ^ (m + 2)) + (u⁻¹) ^ (2 ^ (m + 1)) := by rw [ih]
      _ = ((u⁻¹) ^ (2 ^ (m + 1)) + (u⁻¹) ^ (2 ^ (m + 1))) +
            ((u⁻¹) ^ (2 ^ (m + 2)) + (u⁻¹) ^ 2) := by ring
      _ = (u⁻¹) ^ (2 ^ (m + 2)) + (u⁻¹) ^ 2 := by rw [add_self_eq_zero', zero_add]

private lemma Sop_eq_zero_iff {F : Type*} [Field F] [CharP F 2] (m : ℕ) {β z : F} (hz : z ≠ 0) :
    Sop m β z = 0 ↔ Psi m z = β := by
  constructor
  · intro h
    apply mul_left_cancel₀ hz
    rw [mul_Psi]
    have h1 : z ^ (2 ^ (m + 1)) + z ^ 2 = β * z := eq_of_add_eq_zero h
    rw [add_comm, h1, mul_comm]
  · intro h
    unfold Sop
    have hmul := mul_Psi m z
    rw [h] at hmul
    calc z ^ (2 ^ (m + 1)) + z ^ 2 + β * z
        = (z ^ 2 + z ^ (2 ^ (m + 1))) + z * β := by ring
      _ = z * β + z * β := by rw [← hmul]
      _ = 0 := add_self_eq_zero' _

private lemma pow_two_m_add_one_twice {m : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ (2 * m + 1)) (x : F) :
    (x ^ (2 ^ (m + 1))) ^ (2 ^ (m + 1)) = x ^ 2 := by
  calc (x ^ (2 ^ (m + 1))) ^ (2 ^ (m + 1))
      = x ^ (2 ^ (2 * m + 1) * 2) := by
        rw [← pow_mul, ← pow_add, ← pow_succ]
        congr 2; omega
    _ = (x ^ (2 ^ (2 * m + 1))) ^ 2 := pow_mul x _ _
    _ = x ^ 2 := by rw [pow_card_eq hcard]

variable {m : ℕ} {F : Type*} [Field F] [Fintype F] [CharP F 2]

private lemma pow_two_m_add_one_ne_sq (hcard : Fintype.card F = 2 ^ (2 * m + 1))
    {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    u ^ (2 ^ (m + 1)) + u ^ 2 ≠ 0 := by
  intro h
  have h1 : u ^ (2 ^ (m + 1)) = u ^ 2 := eq_of_add_eq_zero h
  have h2 : u ^ (2 ^ m) = u := by
    apply eq_of_sq_eq
    rw [← pow_mul, ← pow_succ, h1]
  have h3 : u ^ (2 ^ (2 * m)) = u := by
    calc u ^ (2 ^ (2 * m)) = u ^ (2 ^ m * 2 ^ m) := by rw [two_mul, pow_add]
      _ = (u ^ (2 ^ m)) ^ (2 ^ m) := pow_mul u _ _
      _ = u := by rw [h2, h2]
  have h4 : u ^ 2 = u := by
    calc u ^ 2 = (u ^ (2 ^ (2 * m))) ^ 2 := by rw [h3]
      _ = u ^ (2 ^ (2 * m + 1)) := by rw [← pow_mul, ← pow_succ]
      _ = u := pow_card_eq hcard u
  rcases eq_zero_or_one_of_sq_eq h4 with rfl | rfl
  · exact hu0 rfl
  · exact hu1 rfl

private lemma Psi_ne_zero (hcard : Fintype.card F = 2 ^ (2 * m + 1))
    {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    Psi m u ≠ 0 := by
  intro h
  have hmul := mul_Psi m u
  rw [h, mul_zero] at hmul
  have : u ^ (2 ^ (m + 1)) + u ^ 2 = 0 := by linear_combination -hmul
  exact pow_two_m_add_one_ne_sq hcard hu0 hu1 this

/-- Every nonzero root of `S m β z = 0` satisfies a monic cubic over `F`. -/
private lemma cubic_of_Sop_eq_zero (hcard : Fintype.card F = 2 ^ (2 * m + 1))
    {β z : F} (hz : z ≠ 0) (hS : Sop m β z = 0) :
    z ^ 3 + (β ^ (2 ^ (m + 1)) + β ^ 2 + 1) * z + β ^ (2 ^ (m + 1) + 1) = 0 := by
  have h1 : z ^ (2 ^ (m + 1)) = z ^ 2 + β * z := by
    have : z ^ (2 ^ (m + 1)) + (z ^ 2 + β * z) = 0 := by
      unfold Sop at hS; linear_combination hS
    exact eq_of_add_eq_zero this
  have hpow : (z ^ (2 ^ (m + 1))) ^ (2 ^ m) = z := by
    rw [← pow_mul, ← pow_add, show m + 1 + m = 2 * m + 1 by omega]
    exact pow_card_eq hcard z
  have hm : β ^ (2 ^ m) * z ^ (2 ^ m) = z ^ 2 + (β + 1) * z := by
    have hstep : z = z ^ (2 ^ (m + 1)) + β ^ (2 ^ m) * z ^ (2 ^ m) := by
      calc z = (z ^ (2 ^ (m + 1))) ^ (2 ^ m) := hpow.symm
        _ = (z ^ 2 + β * z) ^ (2 ^ m) := by rw [h1]
        _ = (z ^ 2) ^ (2 ^ m) + (β * z) ^ (2 ^ m) := add_pow_two_pow _ _ _
        _ = z ^ (2 ^ (m + 1)) + β ^ (2 ^ m) * z ^ (2 ^ m) := by
          rw [← pow_mul, mul_comm 2, ← pow_succ, mul_pow]
    rw [h1] at hstep
    have h0 : β ^ (2 ^ m) * z ^ (2 ^ m) + (z ^ 2 + (β + 1) * z) = 0 := by
      calc β ^ (2 ^ m) * z ^ (2 ^ m) + (z ^ 2 + (β + 1) * z)
          = (z ^ 2 + β * z + β ^ (2 ^ m) * z ^ (2 ^ m)) + z := by ring
        _ = z + z := by rw [← hstep]
        _ = 0 := add_self_eq_zero' z
    exact eq_of_add_eq_zero h0
  have hsq : β ^ (2 ^ (m + 1)) * z ^ (2 ^ (m + 1)) = z ^ 4 + (β ^ 2 + 1) * z ^ 2 := by
    calc β ^ (2 ^ (m + 1)) * z ^ (2 ^ (m + 1))
        = (β ^ (2 ^ m) * z ^ (2 ^ m)) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ]
      _ = (z ^ 2 + (β + 1) * z) ^ 2 := by rw [hm]
      _ = (z ^ 2) ^ 2 + ((β + 1) * z) ^ 2 := add_sq' _ _
      _ = z ^ 4 + (β ^ 2 + 1) * z ^ 2 := by rw [mul_pow, add_sq', one_pow]; ring
  rw [h1] at hsq
  have hfac : z * (z ^ 3 + (β ^ (2 ^ (m + 1)) + β ^ 2 + 1) * z + β ^ (2 ^ (m + 1) + 1)) = 0 := by
    rw [pow_succ β (2 ^ (m + 1))]
    calc z * (z ^ 3 + (β ^ (2 ^ (m + 1)) + β ^ 2 + 1) * z + β ^ (2 ^ (m + 1)) * β)
        = (z ^ 4 + (β ^ 2 + 1) * z ^ 2) + β ^ (2 ^ (m + 1)) * (z ^ 2 + β * z) := by ring
      _ = β ^ (2 ^ (m + 1)) * (z ^ 2 + β * z) + β ^ (2 ^ (m + 1)) * (z ^ 2 + β * z) := by rw [← hsq]
      _ = 0 := add_self_eq_zero' _
  exact (mul_eq_zero.mp hfac).resolve_left hz

/-- Explicit partner `y(u)` for constructing the other two roots in the fiber of `Ψ(u)`. -/
private def yPart (m : ℕ) (u : F) : F :=
  u ^ (2 ^ (m + 1) - 2) + ∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + 1))

private def v1 (m : ℕ) (u : F) : F := u * yPart m u

private def v2 (m : ℕ) (u : F) : F := v1 m u + u

private lemma yPart_sq_add_yPart (hm : 2 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m + 1))
    {u : F} (hu0 : u ≠ 0) :
    u ^ 3 * ((yPart m u) ^ 2 + yPart m u) = (Psi m u) ^ (2 ^ (m + 1) + 1) := by
  have hge4 : 4 ≤ 2 ^ (m + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set a : ℕ := 2 ^ (m + 1)
  have ha2 : 2 * (a - 2) = 2 * a - 4 := by omega
  have hsq_y1 : (u ^ (a - 2)) ^ 2 = u ^ (2 * a - 4) := by
    rw [← pow_mul, mul_comm, ha2]
  have hy : (yPart m u) ^ 2 + yPart m u =
      u ^ (2 * a - 4) + u ^ (a - 2) + (u⁻¹) ^ a + (u⁻¹) ^ 2 := by
    unfold yPart
    rw [add_sq', hsq_y1]
    have hy2 := y2_sq_add_y2 m u
    linear_combination hy2
  apply mul_left_cancel₀ (pow_ne_zero (a + 1) hu0)
  have hLHS : u ^ (a + 1) * (u ^ 3 * ((yPart m u) ^ 2 + yPart m u)) =
      u ^ (a + 2 * a) + u ^ (2 * a + 2) + u ^ 4 + u ^ (a + 2) := by
    rw [hy]
    have hmul4 : u ^ (a + 1) * (u ^ 3 * (u ^ (2 * a - 4) + u ^ (a - 2) + (u⁻¹) ^ a + (u⁻¹) ^ 2)) =
        u ^ (a + 4) * u ^ (2 * a - 4) + u ^ (a + 4) * u ^ (a - 2) +
        u ^ (a + 4) * (u⁻¹) ^ a + u ^ (a + 4) * (u⁻¹) ^ 2 := by ring
    rw [hmul4, ← pow_add, ← pow_add,
      show a + 4 + (2 * a - 4) = a + 2 * a by omega,
      show a + 4 + (a - 2) = 2 * a + 2 by omega]
    have hinv1 : u ^ (a + 4) * (u⁻¹) ^ a = u ^ 4 := by
      rw [pow_add, mul_comm (u ^ a), mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0, one_pow, mul_one]
    have hinv2 : u ^ (a + 4) * (u⁻¹) ^ 2 = u ^ (a + 2) := by
      rw [show a + 4 = (a + 2) + 2 by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hu0,
        one_pow, mul_one]
    rw [hinv1, hinv2]
  have hRHS : u ^ (a + 1) * (Psi m u) ^ (a + 1) =
      u ^ (a + 2 * a) + u ^ (2 * a + 2) + u ^ 4 + u ^ (a + 2) := by
    rw [← mul_pow, pow_succ, mul_Psi, add_pow_two_pow,
      pow_two_m_add_one_twice hcard u,
      ← pow_mul, mul_comm 2, show a * 2 = 2 * a by omega]
    ring
  rw [hLHS, hRHS]

/-- Core identity: `S m (Ψ m u) (v₁ m u) = u^(2^(m+1)) * (tr u⁻¹ + 1)`. -/
private lemma Sop_v1_eq (hm : 2 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m + 1))
    {u : F} (hu0 : u ≠ 0) :
    Sop m (Psi m u) (v1 m u) = u ^ (2 ^ (m + 1)) * (tr (2 * m + 1) u⁻¹ + 1) := by
  have h2 : (2 : F) = 0 := two_eq_zero'
  set a : ℕ := 2 ^ (m + 1)
  have hge4 : 4 ≤ a := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set y1 : F := u ^ (a - 2)
  set y2 : F := ∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + 1))
  have hS_split : Sop m (Psi m u) (v1 m u) =
      u ^ a * (y1 ^ a + y1) + u ^ a * (y2 ^ a + y2) +
      u ^ 2 * (y1 ^ 2 + y1) + u ^ 2 * (y2 ^ 2 + y2) := by
    unfold Sop v1 yPart
    rw [mul_pow, mul_pow, ← mul_assoc, mul_comm (Psi m u) u, mul_Psi]
    simp only [add_pow_two_pow, add_sq']
    ring
  -- Term 1: u^a * (y1^a + y1)
  have hy1_inv : y1 = u ^ a * (u⁻¹) ^ 2 := by
    calc y1 = u ^ (a - 2) * (u * u⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hu0, one_pow, mul_one]
      _ = u ^ (a - 2) * u ^ 2 * (u⁻¹) ^ 2 := by rw [mul_pow, mul_assoc]
      _ = u ^ a * (u⁻¹) ^ 2 := by rw [← pow_add, show a - 2 + 2 = a by omega]
  have ht1 : u ^ a * (y1 ^ a + y1) = u ^ 2 * (u⁻¹) ^ a + u ^ (2 * a - 2) := by
    have hya : y1 ^ a = u ^ 2 * (u⁻¹) ^ (2 * a) := by
      rw [hy1_inv, mul_pow, pow_two_m_add_one_twice hcard u, ← pow_mul, mul_comm 2]
    have hmul1 : u ^ a * y1 ^ a = u ^ 2 * (u⁻¹) ^ a := by
      rw [hya, show 2 * a = a + a by omega, pow_add]
      calc u ^ a * (u ^ 2 * ((u⁻¹) ^ a * (u⁻¹) ^ a))
          = u ^ 2 * ((u ^ a * (u⁻¹) ^ a) * (u⁻¹) ^ a) := by ring
        _ = u ^ 2 * (1 * (u⁻¹) ^ a) := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        _ = u ^ 2 * (u⁻¹) ^ a := by ring
    have hmul2 : u ^ a * y1 = u ^ (2 * a - 2) := by
      dsimp only [y1]
      rw [← pow_add, show a + (a - 2) = 2 * a - 2 by omega]
    rw [mul_add, hmul1, hmul2]
  -- Term 2: u^a * (y2^a + y2) = u^a * tr u⁻¹ + 1
  have hy2_a : y2 ^ a + y2 = tr (2 * m + 1) u⁻¹ + (u⁻¹) ^ a := by
    have hpow_y2 : y2 ^ a = ∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + m + 2)) := by
      dsimp only [y2]
      rw [sum_pow_two_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_add]
      congr 2; omega
    have hsum1 : ∑ j ∈ Finset.range m, (u⁻¹) ^ (2 ^ (j + m + 2)) =
        (∑ j ∈ Finset.range (m - 1), (u⁻¹) ^ (2 ^ (j + m + 2))) + u⁻¹ := by
      have h := Finset.sum_range_succ (fun j => (u⁻¹) ^ (2 ^ (j + m + 2))) (m - 1)
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [h]
      congr 1
      have hexp : m - 1 + m + 2 = 2 * m + 1 := by omega
      rw [hexp, pow_card_eq hcard]
    have htr_split : tr (2 * m + 1) u⁻¹ =
        u⁻¹ + y2 + (u⁻¹) ^ a + ∑ j ∈ Finset.range (m - 1), (u⁻¹) ^ (2 ^ (j + m + 2)) := by
      unfold tr
      have h2m1 : 2 * m + 1 = (m + 2) + (m - 1) := by omega
      rw [h2m1, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [pow_zero, pow_one]
      have hreidx : ∑ j ∈ Finset.range (m - 1), (u⁻¹) ^ (2 ^ (m + 2 + j)) =
          ∑ j ∈ Finset.range (m - 1), (u⁻¹) ^ (2 ^ (j + m + 2)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2; omega
      rw [hreidx]
      dsimp only [y2, a]
      ring
    rw [hpow_y2, hsum1, htr_split]
    linear_combination -((u⁻¹) ^ a) * h2
  have ht2 : u ^ a * (y2 ^ a + y2) = u ^ a * tr (2 * m + 1) u⁻¹ + 1 := by
    rw [hy2_a, mul_add, ← mul_pow, mul_inv_cancel₀ hu0, one_pow]
  -- Term 3: u^2 * (y1^2 + y1)
  have ht3 : u ^ 2 * (y1 ^ 2 + y1) = u ^ (2 * a - 2) + u ^ a := by
    dsimp only [y1]
    rw [mul_add, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    · congr 1; omega
    · congr 1; omega
  -- Term 4: u^2 * (y2^2 + y2)
  have ht4 : u ^ 2 * (y2 ^ 2 + y2) = u ^ 2 * (u⁻¹) ^ a + 1 := by
    rw [y2_sq_add_y2 m u, mul_add, ← mul_pow, mul_inv_cancel₀ hu0, one_pow]
  rw [hS_split, ht1, ht2, ht3, ht4]
  linear_combination (u ^ 2 * (u⁻¹) ^ a + u ^ (2 * a - 2) + 1) * h2

/-- The full fiber structure of `Ψ` on `U₁ = {u ∈ F \ {0, 1} | tr u⁻¹ = 1}`. -/
private lemma fiber_on_U1 (hm : 2 ≤ m) (hcard : Fintype.card F = 2 ^ (2 * m + 1))
    {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) (htr : tr (2 * m + 1) u⁻¹ = 1) :
    let w1 := v1 m u
    let w2 := v2 m u
    w1 ≠ 0 ∧ w1 ≠ 1 ∧ tr (2 * m + 1) w1⁻¹ = 1 ∧ Psi m w1 = Psi m u ∧
    w2 ≠ 0 ∧ w2 ≠ 1 ∧ tr (2 * m + 1) w2⁻¹ = 1 ∧ Psi m w2 = Psi m u ∧
    u ≠ w1 ∧ u ≠ w2 ∧ w1 ≠ w2 ∧ u + w1 + w2 = 0 ∧
    ∀ z : F, z ≠ 0 → Psi m z = Psi m u → z = u ∨ z = w1 ∨ z = w2 := by
  intro w1 w2
  have h2 : (2 : F) = 0 := two_eq_zero'
  set β : F := Psi m u
  have hβ0 : β ≠ 0 := Psi_ne_zero hcard hu0 hu1
  have hSu : Sop m β u = 0 := (Sop_eq_zero_iff m hu0).mpr rfl
  have hSw1 : Sop m β w1 = 0 := by
    rw [Sop_v1_eq hm hcard hu0, htr, add_self_eq_zero', mul_zero]
  have hSw2 : Sop m β w2 = 0 := by
    dsimp only [w2, v2]; rw [Sop_add, hSw1, hSu, add_zero]
  have hy_ne : (yPart m u) ^ 2 + yPart m u ≠ 0 := by
    intro h0
    have h := yPart_sq_add_yPart hm hcard hu0
    rw [h0, mul_zero] at h
    exact pow_ne_zero _ hβ0 h.symm
  have hy0 : yPart m u ≠ 0 := by
    intro h0; apply hy_ne; rw [h0]; simp
  have hy1 : yPart m u ≠ 1 := by
    intro h1; apply hy_ne; rw [h1, one_pow, add_self_eq_zero']
  have hw1_ne0 : w1 ≠ 0 := mul_ne_zero hu0 hy0
  have hw2_ne0 : w2 ≠ 0 := by
    dsimp only [w2, v2, w1, v1]
    intro h0
    have : u * (yPart m u + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h | h
    · exact hu0 h
    · exact hy1 (eq_of_add_eq_zero h)
  have hw1_ne1 : w1 ≠ 1 := by
    intro h1; rw [h1, Sop_one] at hSw1; exact hβ0 hSw1
  have hw2_ne1 : w2 ≠ 1 := by
    intro h1; rw [h1, Sop_one] at hSw2; exact hβ0 hSw2
  have hPsi1 : Psi m w1 = β := (Sop_eq_zero_iff m hw1_ne0).mp hSw1
  have hPsi2 : Psi m w2 = β := (Sop_eq_zero_iff m hw2_ne0).mp hSw2
  have hu_ne1 : u ≠ w1 := by
    intro h
    have : u * (yPart m u + 1) = 0 := by
      dsimp only [w1, v1] at h
      calc u * (yPart m u + 1) = u * yPart m u + u := by ring
        _ = u + u := by rw [← h]
        _ = 0 := add_self_eq_zero' u
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu0 h'
    · exact hy1 (eq_of_add_eq_zero h')
  have hu_ne2 : u ≠ w2 := by
    intro h; dsimp only [w2, v2] at h
    have : w1 = 0 := add_right_cancel (b := u) (by simpa [zero_add] using h.symm)
    exact hw1_ne0 this
  have hw1_ne2 : w1 ≠ w2 := by
    intro h
    have h' : w1 + 0 = w1 + u := by rw [add_zero]; exact h
    exact hu0 (add_left_cancel h').symm
  have hsum0 : u + w1 + w2 = 0 := by
    dsimp only [w2, v2]; linear_combination (u + w1) * h2
  -- Show any root z of the cubic is in {u, w1, w2}
  set c1 : F := β ^ (2 ^ (m + 1)) + β ^ 2 + 1
  set c0 : F := β ^ (2 ^ (m + 1) + 1)
  have hcubic_factor : ∀ z : F,
      z ^ 3 + c1 * z + c0 = (z + u) * (z + w1) * (z + w2) := by
    have hcu : u ^ 3 + c1 * u + c0 = 0 := cubic_of_Sop_eq_zero hcard hu0 hSu
    have hprod : u * w1 * w2 = c0 := by
      have h := yPart_sq_add_yPart hm hcard hu0
      dsimp only [w1, w2, v1, v2, c0, β]
      linear_combination h
    have hc1_eq : c1 = u ^ 2 + w1 * w2 := by
      apply mul_left_cancel₀ hu0
      have hsum_eq : u * c1 + u * (u ^ 2 + w1 * w2) = 0 := by
        calc u * c1 + u * (u ^ 2 + w1 * w2)
            = u ^ 3 + c1 * u + u * w1 * w2 := by ring
          _ = u ^ 3 + c1 * u + c0 := by rw [hprod]
          _ = 0 := hcu
      exact eq_of_add_eq_zero hsum_eq
    intro z
    rw [hc1_eq, ← hprod]
    have hsum_w : w1 + w2 = u := by
      dsimp only [w2, v2]
      calc w1 + (w1 + u) = (w1 + w1) + u := by rw [add_assoc]
        _ = u := by rw [add_self_eq_zero', zero_add]
    calc z ^ 3 + (u ^ 2 + w1 * w2) * z + u * w1 * w2
        = z ^ 3 + (u * (w1 + w2) + w1 * w2) * z + u * w1 * w2 := by rw [hsum_w, sq]
      _ = z ^ 3 + (u + w1 + w2) * z ^ 2 + (u * w1 + u * w2 + w1 * w2) * z + u * w1 * w2 := by
          rw [hsum0, zero_mul, add_zero]; ring
      _ = (z + u) * (z + w1) * (z + w2) := by ring
  have hfiber : ∀ z : F, z ≠ 0 → Psi m z = β → z = u ∨ z = w1 ∨ z = w2 := by
    intro z hz hPz
    have hSz : Sop m β z = 0 := (Sop_eq_zero_iff m hz).mpr hPz
    have hcz : z ^ 3 + c1 * z + c0 = 0 := cubic_of_Sop_eq_zero hcard hz hSz
    rw [hcubic_factor z] at hcz
    rcases mul_eq_zero.mp hcz with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2'
      · left; exact eq_of_add_eq_zero h1
      · right; left; exact eq_of_add_eq_zero h2'
    · right; right; exact eq_of_add_eq_zero h3
  -- Show tr(w⁻¹) = 1 for any w ∈ {w1, w2}
  have htr_mem : ∀ w : F, w ≠ 0 → Psi m w = β →
      tr (2 * m + 1) w⁻¹ = 1 := by
    intro w hw0 hPw
    have hSw : Sop m β w = 0 := (Sop_eq_zero_iff m hw0).mpr hPw
    have hcw : w ^ 3 + c1 * w + c0 = 0 := cubic_of_Sop_eq_zero hcard hw0 hSw
    have hprod_w : w * v1 m w * v2 m w = c0 := by
      have h := yPart_sq_add_yPart hm hcard hw0
      rw [hPw] at h
      dsimp only [v1, v2, c0]
      linear_combination h
    have hc1_w : c1 = w ^ 2 + v1 m w * v2 m w := by
      apply mul_left_cancel₀ hw0
      have hsum_eq : w * c1 + w * (w ^ 2 + v1 m w * v2 m w) = 0 := by
        calc w * c1 + w * (w ^ 2 + v1 m w * v2 m w)
            = w ^ 3 + c1 * w + w * v1 m w * v2 m w := by ring
          _ = w ^ 3 + c1 * w + c0 := by rw [hprod_w]
          _ = 0 := hcw
      exact eq_of_add_eq_zero hsum_eq
    have hvw_root : (v1 m w) ^ 3 + c1 * (v1 m w) + c0 = 0 := by
      rw [hc1_w, ← hprod_w]
      dsimp only [v2]
      linear_combination (v1 m w ^ 3 + w * (v1 m w) ^ 2 + w ^ 2 * v1 m w) * h2
    rw [hcubic_factor (v1 m w)] at hvw_root
    have hvw_in : v1 m w = u ∨ v1 m w = w1 ∨ v1 m w = w2 := by
      rcases mul_eq_zero.mp hvw_root with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2'
        · left; exact eq_of_add_eq_zero h1
        · right; left; exact eq_of_add_eq_zero h2'
      · right; right; exact eq_of_add_eq_zero h3
    have hSvw : Sop m β (v1 m w) = 0 := by
      rcases hvw_in with h | h | h <;> rw [h]
      · exact hSu
      · exact hSw1
      · exact hSw2
    have hid := Sop_v1_eq hm hcard hw0
    rw [hPw, hSvw] at hid
    have htr0 : tr (2 * m + 1) w⁻¹ + 1 = 0 :=
      (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero _ hw0)
    exact eq_of_add_eq_zero htr0
  exact ⟨hw1_ne0, hw1_ne1, htr_mem w1 hw1_ne0 hPsi1, hPsi1,
    hw2_ne0, hw2_ne1, htr_mem w2 hw2_ne0 hPsi2, hPsi2,
    hu_ne1, hu_ne2, hw1_ne2, hsum0, hfiber⟩

/-- A collision `Ψ u₁ = Ψ u₂` between distinct trace-zero elements refutes 3rd-order sum-freedom. -/
private lemma not_isSumFree_of_Psi_collision [DecidableEq F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ (2 * m + 1))
    {u1 u2 : F} (h10 : u1 ≠ 0) (h11 : u1 ≠ 1) (h20 : u2 ≠ 0)
    (htr1 : tr (2 * m + 1) u1 = 0) (htr2 : tr (2 * m + 1) u2 = 0)
    (hne : u1 ≠ u2) (hPsi : Psi m u1 = Psi m u2) :
    ¬ IsSumFree F 3 (fun x => x ^ (2 ^ m + 3)) := by
  intro hsf
  have h2 : (2 : F) = 0 := two_eq_zero'
  set t1 : F := u1 ^ 2 + u1 ^ (2 ^ (m + 1))
  set t2 : F := u2 ^ 2 + u2 ^ (2 ^ (m + 1))
  have ht1_tr : tr (2 * m + 1) t1 = 0 := by
    dsimp only [t1]
    rw [tr_add, tr_sq hcard, tr_pow_two_pow hcard, htr1, add_zero]
  have ht2_tr : tr (2 * m + 1) t2 = 0 := by
    dsimp only [t2]
    rw [tr_add, tr_sq hcard, tr_pow_two_pow hcard, htr2, add_zero]
  rcases exists_wp_eq hcard ht1_tr with ⟨x1, hx1⟩
  rcases exists_wp_eq hcard ht2_tr with ⟨x2, hx2⟩
  have hβ0 : Psi m u1 ≠ 0 := Psi_ne_zero hcard h10 h11
  have ht1_eq : t1 = u1 * Psi m u1 := (mul_Psi m u1).symm
  have ht2_eq : t2 = u2 * Psi m u2 := (mul_Psi m u2).symm
  have ht1_ne0 : t1 ≠ 0 := by rw [ht1_eq]; exact mul_ne_zero h10 hβ0
  have ht2_ne0 : t2 ≠ 0 := by rw [ht2_eq, ← hPsi]; exact mul_ne_zero h20 hβ0
  have ht1_ne_t2 : t1 ≠ t2 := by
    intro h
    rw [ht1_eq, ht2_eq, ← hPsi] at h
    exact hne (mul_right_cancel₀ hβ0 h)
  -- x_i^(2^m) + x_i = u_i
  have htel : ∀ (u x : F), tr (2 * m + 1) u = 0 →
      x ^ 2 + x = u ^ 2 + u ^ (2 ^ (m + 1)) → x ^ (2 ^ m) + x = u := by
    intro u x htru hx
    rw [wp_pow_two_pow_sum x m, hx]
    simp_rw [add_pow_two_pow, Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.range m, (u ^ 2) ^ (2 ^ j) =
        ∑ j ∈ Finset.range m, u ^ (2 ^ (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm 2, ← pow_succ]
    have hs2 : ∑ j ∈ Finset.range m, (u ^ (2 ^ (m + 1))) ^ (2 ^ j) =
        ∑ j ∈ Finset.range m, u ^ (2 ^ (j + m + 1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_add]; congr 2; omega
    rw [hs1, hs2]
    have htr_u : tr (2 * m + 1) u =
        u + (∑ j ∈ Finset.range m, u ^ (2 ^ (j + 1))) +
        (∑ j ∈ Finset.range m, u ^ (2 ^ (j + m + 1))) := by
      unfold tr
      rw [show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add, Finset.sum_range_succ']
      simp only [pow_zero, pow_one]
      have hre : ∑ j ∈ Finset.range m, u ^ (2 ^ (m + 1 + j)) =
          ∑ j ∈ Finset.range m, u ^ (2 ^ (j + m + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2; omega
      rw [hre]
      ring
    rw [htru] at htr_u
    exact (eq_of_add_eq_zero (by linear_combination -htr_u)).symm
  have hxm1 : x1 ^ (2 ^ m) + x1 = u1 := htel u1 x1 htr1 hx1
  have hxm2 : x2 ^ (2 ^ m) + x2 = u2 := htel u2 x2 htr2 hx2
  -- Linear independence of ![1, x1, x2]
  have hlin : LinearIndependent (ZMod 2) (![1, x1, x2] : Fin 3 → F) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • (1 : F) + c 1 • x1 + c 2 • x2 = 0 := by
      simpa [Fin.sum_univ_three] using hc
    have hwp_sum : c 1 • t1 + c 2 • t2 = 0 := by
      have hsq := congrArg (fun v : F => v ^ 2 + v) hsum
      simp only [zero_pow two_ne_zero, add_zero] at hsq
      have hwp_smul : ∀ (a : ZMod 2) (v : F), (a • v) ^ 2 + a • v = a • (v ^ 2 + v) := by
        intro a v; rcases zmod2_cases a with rfl | rfl <;> simp
      have hwp_add : ∀ a b : F, (a + b) ^ 2 + (a + b) = (a ^ 2 + a) + (b ^ 2 + b) := by
        intro a b; rw [add_sq']; ring
      rw [hwp_add, hwp_add, hwp_smul, hwp_smul, hwp_smul, one_pow, add_self_eq_zero',
        smul_zero, zero_add, hx1, hx2] at hsq
      exact hsq
    have hc12 : c 1 = 0 ∧ c 2 = 0 := by
      rcases zmod2_cases (c 1) with h1 | h1 <;>
      rcases zmod2_cases (c 2) with h2' | h2'
      · exact ⟨h1, h2'⟩
      · rw [h1, h2'] at hwp_sum; simp only [zero_smul, one_smul, zero_add] at hwp_sum
        exact absurd hwp_sum ht2_ne0
      · rw [h1, h2'] at hwp_sum; simp only [zero_smul, one_smul, add_zero] at hwp_sum
        exact absurd hwp_sum ht1_ne0
      · rw [h1, h2'] at hwp_sum; simp only [one_smul] at hwp_sum
        exact absurd (eq_of_add_eq_zero hwp_sum) ht1_ne_t2
    have hc0 : c 0 = 0 := by
      rw [hc12.1, hc12.2, zero_smul, zero_smul, add_zero, add_zero] at hsum
      rcases zmod2_cases (c 0) with h0 | h0
      · exact h0
      · rw [h0, one_smul] at hsum; exact absurd hsum one_ne_zero
    intro i
    fin_cases i
    · exact hc0
    · exact hc12.1
    · exact hc12.2
  have hzero :
      (∑ c : Fin 3 → ZMod 2, (0 + ∑ i : Fin 3, c i • ![1, x1, x2] i) ^ (2 ^ m + 3)) = 0 := by
    rw [sum_welch_span m x1 x2, hxm1, hxm2, hx1, hx2, ht1_eq, ht2_eq, ← hPsi]
    linear_combination (u1 * u2 * Psi m u1) * h2
  exact hsf 0 ![1, x1, x2] hlin hzero

/-- Binary Kloosterman sum `K(a) = ∑_{x ≠ 0} χ(x + a * x⁻¹)`. -/
private def Ksum [DecidableEq F] (n : ℕ) (a : F) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : F => x ≠ 0), chi n (x + a * x⁻¹)

/-- Assuming 3rd-order sum-freedom, `3 * K(1) = 2^(2m+1) + 1`. -/
private lemma three_mul_K1_eq [DecidableEq F] [Algebra (ZMod 2) F] (hm : 2 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m + 1))
    (hsf : IsSumFree F 3 (fun x => x ^ (2 ^ m + 3))) :
    3 * Ksum (2 * m + 1) (1 : F) = (2 ^ (2 * m + 1) : ℤ) + 1 := by
  set n := 2 * m + 1
  set U1 : Finset F := Finset.univ.filter (fun u : F => u ≠ 0 ∧ u ≠ 1 ∧ tr n u⁻¹ = 1)
  set U10 : Finset F := U1.filter (fun u => tr n u = 0)
  set U11 : Finset F := U1.filter (fun u => tr n u = 1)
  have hPsi_inj : ∀ u ∈ U10, ∀ v ∈ U10, Psi m u = Psi m v → u = v := by
    intro u hu v hv hP
    by_contra hne
    simp only [U10, U1, mem_filter, mem_univ, true_and] at hu hv
    exact not_isSumFree_of_Psi_collision hcard hu.1.1 hu.1.2.1 hv.1.1
      hu.2 hv.2 hne hP hsf
  -- Every fiber of Psi on U1 has 1 element in U10 and 2 elements in U11
  set B : Finset F := U1.image (Psi m)
  have hfib_card : ∀ β ∈ B,
      (U10.filter (fun z => Psi m z = β)).card = 1 ∧
      (U11.filter (fun z => Psi m z = β)).card = 2 := by
    intro β hβ
    rcases mem_image.mp hβ with ⟨u, hu, rfl⟩
    simp only [U1, mem_filter, mem_univ, true_and] at hu
    have hf := fiber_on_U1 hm hcard hu.1 hu.2.1 hu.2.2
    rcases hf with ⟨hw1_0, hw1_1, hw1_tr, hw1_P, hw2_0, hw2_1, hw2_tr, hw2_P,
      hu_w1, hu_w2, hw1_w2, hsum0, hmem_fib⟩
    set w1 := v1 m u
    set w2 := v2 m u
    have hfib_eq : U1.filter (fun z => Psi m z = Psi m u) = {u, w1, w2} := by
      ext z
      simp only [U1, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hz; exact hmem_fib z hz.1.1 hz.2
      · rintro (rfl | rfl | rfl)
        · exact ⟨hu, rfl⟩
        · exact ⟨⟨hw1_0, hw1_1, hw1_tr⟩, hw1_P⟩
        · exact ⟨⟨hw2_0, hw2_1, hw2_tr⟩, hw2_P⟩
    have htr_sum : tr n u + tr n w1 + tr n w2 = 0 := by
      rw [← tr_add, ← tr_add, hsum0, tr_zero]
    have hU10_eq : U10.filter (fun z => Psi m z = Psi m u) =
        ({u, w1, w2} : Finset F).filter (fun z => tr n z = 0) := by
      rw [← hfib_eq]
      ext z
      simp only [U10, mem_filter]
      tauto
    have hU11_eq : U11.filter (fun z => Psi m z = Psi m u) =
        ({u, w1, w2} : Finset F).filter (fun z => tr n z = 1) := by
      rw [← hfib_eq]
      ext z
      simp only [U11, mem_filter]
      tauto
    have hu_mem : u ∈ U1 := by simp only [U1, mem_filter, mem_univ, true_and]; exact hu
    have hw1_mem : w1 ∈ U1 := by
      simp only [U1, mem_filter, mem_univ, true_and]; exact ⟨hw1_0, hw1_1, hw1_tr⟩
    rcases tr_eq_zero_or_one hcard u with htu | htu <;>
    rcases tr_eq_zero_or_one hcard w1 with htw1 | htw1 <;>
    rcases tr_eq_zero_or_one hcard w2 with htw2 | htw2
    · -- (0, 0, 0): contradicts injectivity on U10!
      have : u = w1 := hPsi_inj u (by simp only [U10, mem_filter]; exact ⟨hu_mem, htu⟩)
        w1 (by simp only [U10, mem_filter]; exact ⟨hw1_mem, htw1⟩) hw1_P.symm
      exact absurd this hu_w1
    · rw [htu, htw1, htw2, add_zero, zero_add] at htr_sum; exact absurd htr_sum one_ne_zero
    · rw [htu, htw1, htw2, zero_add, add_zero] at htr_sum; exact absurd htr_sum one_ne_zero
    · -- (0, 1, 1)
      rw [hU10_eq, hU11_eq]
      have hf0 : ({u, w1, w2} : Finset F).filter (fun z => tr n z = 0) = {u} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hz⟩
          · rfl
          · exact absurd (htw1.symm.trans hz) one_ne_zero
          · exact absurd (htw2.symm.trans hz) one_ne_zero
        · rintro rfl; exact ⟨Or.inl rfl, htu⟩
      have hf1 : ({u, w1, w2} : Finset F).filter (fun z => tr n z = 1) = {w1, w2} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hz⟩
          · exact absurd (htu.symm.trans hz) zero_ne_one
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), htw1⟩
          · exact ⟨Or.inr (Or.inr rfl), htw2⟩
      rw [hf0, hf1, Finset.card_singleton, Finset.card_pair hw1_w2]
      exact ⟨rfl, rfl⟩
    · rw [htu, htw1, htw2, add_zero, add_zero] at htr_sum; exact absurd htr_sum one_ne_zero
    · -- (1, 0, 1)
      rw [hU10_eq, hU11_eq]
      have hf0 : ({u, w1, w2} : Finset F).filter (fun z => tr n z = 0) = {w1} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hz⟩
          · exact absurd (htu.symm.trans hz) one_ne_zero
          · rfl
          · exact absurd (htw2.symm.trans hz) one_ne_zero
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), htw1⟩
      have hf1 : ({u, w1, w2} : Finset F).filter (fun z => tr n z = 1) = {u, w2} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hz⟩
          · exact Or.inl rfl
          · exact absurd (htw1.symm.trans hz) zero_ne_one
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, htu⟩
          · exact ⟨Or.inr (Or.inr rfl), htw2⟩
      rw [hf0, hf1, Finset.card_singleton, Finset.card_pair hu_w2]
      exact ⟨rfl, rfl⟩
    · -- (1, 1, 0)
      rw [hU10_eq, hU11_eq]
      have hf0 : ({u, w1, w2} : Finset F).filter (fun z => tr n z = 0) = {w2} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hz⟩
          · exact absurd (htu.symm.trans hz) one_ne_zero
          · exact absurd (htw1.symm.trans hz) one_ne_zero
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), htw2⟩
      have hf1 : ({u, w1, w2} : Finset F).filter (fun z => tr n z = 1) = {u, w1} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hz⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (htw2.symm.trans hz) zero_ne_one
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, htu⟩
          · exact ⟨Or.inr (Or.inl rfl), htw1⟩
      rw [hf0, hf1, Finset.card_singleton, Finset.card_pair hu_w1]
      exact ⟨rfl, rfl⟩
    · -- (1, 1, 1): sum is 1 ≠ 0
      rw [htu, htw1, htw2, add_self_eq_zero', zero_add] at htr_sum
      exact absurd htr_sum one_ne_zero
  have hU10_card : U10.card = B.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Psi m) (t := B)
      (fun u hu => mem_image_of_mem _ (Finset.mem_filter.mp hu).1)]
    rw [Finset.sum_congr rfl (fun β hβ => (hfib_card β hβ).1)]
    simp
  have hU11_card : U11.card = 2 * B.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Psi m) (t := B)
      (fun u hu => mem_image_of_mem _ (Finset.mem_filter.mp hu).1)]
    rw [Finset.sum_congr rfl (fun β hβ => (hfib_card β hβ).2)]
    simp [mul_comm]
  have hratio : U11.card = 2 * U10.card := by omega
  -- Express K(1) in terms of C00, C01, C10, C11
  set Fstar : Finset F := Finset.univ.filter (fun x : F => x ≠ 0)
  set C00 := Fstar.filter (fun x => tr n x = 0 ∧ tr n x⁻¹ = 0)
  set C01 := Fstar.filter (fun x => tr n x = 0 ∧ tr n x⁻¹ = 1)
  set C10 := Fstar.filter (fun x => tr n x = 1 ∧ tr n x⁻¹ = 0)
  set C11 := Fstar.filter (fun x => tr n x = 1 ∧ tr n x⁻¹ = 1)
  have hC01_eq_U10 : C01 = U10 := by
    ext x
    simp only [C01, Fstar, U10, U1, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hx0, htx, htxi⟩
      have hx1 : x ≠ 1 := by
        intro rfl; rw [tr_one_odd] at htx; exact one_ne_zero htx
      exact ⟨⟨hx0, hx1, htxi⟩, htx⟩
    · rintro ⟨⟨hx0, _, htxi⟩, htx⟩
      exact ⟨hx0, htx, htxi⟩
  have hC01_card : C01.card = U10.card := congrArg Finset.card hC01_eq_U10
  have hC11_eq_U11 : C11.erase 1 = U11 := by
    ext x
    simp only [C11, Fstar, U11, U1, mem_erase, mem_filter, mem_univ, true_and]
    tauto
  have h1_mem_C11 : (1 : F) ∈ C11 := by
    simp only [C11, Fstar, mem_filter, mem_univ, true_and, inv_one]
    exact ⟨one_ne_zero, tr_one_odd m, tr_one_odd m⟩
  have hC11_card : C11.card = U11.card + 1 := by
    rw [← hC11_eq_U11, Finset.card_erase_of_mem h1_mem_C11]
    have hpos : 0 < C11.card := Finset.card_pos.mpr ⟨1, h1_mem_C11⟩
    omega
  have hC01_eq_C10 : C01.card = C10.card := by
    refine Finset.card_bij (fun x _ => x⁻¹) ?_ ?_ ?_
    · intro x hx
      simp only [C01, C10, Fstar, mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨inv_ne_zero hx.1, hx.2.2, by simpa using hx.2.1⟩
    · intro x _ y _ hxy; exact inv_injective hxy
    · intro y hy
      simp only [C01, C10, Fstar, mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨y⁻¹, ⟨inv_ne_zero hy.1, hy.2.2, by simpa using hy.2.1⟩, inv_inv y⟩
  have htr_cards := card_tr_eq_zero_and_one hcard
  have hC0_sum : C00.card + C01.card = 2 ^ (2 * m) - 1 := by
    have hun : C00 ∪ C01 = (Finset.univ.filter (fun x : F => tr n x = 0)).erase 0 := by
      ext x
      simp only [C00, C01, Fstar, mem_union, mem_filter, mem_erase, mem_univ, true_and]
      constructor
      · rintro (⟨hx0, htx, _⟩ | ⟨hx0, htx, _⟩) <;> exact ⟨hx0, htx⟩
      · rintro ⟨hx0, htx⟩
        rcases tr_eq_zero_or_one hcard x⁻¹ with h | h
        · exact Or.inl ⟨hx0, htx, h⟩
        · exact Or.inr ⟨hx0, htx, h⟩
    have hdisj : Disjoint C00 C01 := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      simp only [C00, C01, mem_filter] at h0 h1
      exact zero_ne_one (h0.2.2.symm.trans h1.2.2)
    rw [← Finset.card_union_of_disjoint hdisj, hun,
      Finset.card_erase_of_mem (by simp [tr_zero]), htr_cards.1]
  have hC1_sum : C10.card + C11.card = 2 ^ (2 * m) := by
    have hun : C10 ∪ C11 = Finset.univ.filter (fun x : F => tr n x = 1) := by
      ext x
      simp only [C10, C11, Fstar, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨_, htx, _⟩ | ⟨_, htx, _⟩) <;> exact htx
      · intro htx
        have hx0 : x ≠ 0 := by intro rfl; rw [tr_zero] at htx; exact zero_ne_one htx
        rcases tr_eq_zero_or_one hcard x⁻¹ with h | h
        · exact Or.inl ⟨hx0, htx, h⟩
        · exact Or.inr ⟨hx0, htx, h⟩
    have hdisj : Disjoint C10 C11 := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      simp only [C10, C11, mem_filter] at h0 h1
      exact zero_ne_one (h0.2.2.symm.trans h1.2.2)
    rw [← Finset.card_union_of_disjoint hdisj, hun, htr_cards.2]
  -- Evaluate Ksum n 1
  have hK1 : Ksum n (1 : F) = (C00.card : ℤ) + C11.card - C01.card - C10.card := by
    unfold Ksum
    have hFstar : Fstar = (C00 ∪ C11) ∪ (C01 ∪ C10) := by
      ext x
      simp only [Fstar, C00, C01, C10, C11, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro hx0
        rcases tr_eq_zero_or_one hcard x with hx | hx <;>
        rcases tr_eq_zero_or_one hcard x⁻¹ with hxi | hxi
        · exact Or.inl (Or.inl ⟨hx0, hx, hxi⟩)
        · exact Or.inr (Or.inl ⟨hx0, hx, hxi⟩)
        · exact Or.inr (Or.inr ⟨hx0, hx, hxi⟩)
        · exact Or.inl (Or.inr ⟨hx0, hx, hxi⟩)
      · rintro ((⟨hx0, _⟩ | ⟨hx0, _⟩) | (⟨hx0, _⟩ | ⟨hx0, _⟩)) <;> exact hx0
    have hd0 : Disjoint C00 C11 := by
      rw [Finset.disjoint_left]; intro x h0 h1; simp only [C00, C11, mem_filter] at h0 h1
      exact zero_ne_one (h0.2.1.symm.trans h1.2.1)
    have hd1 : Disjoint C01 C10 := by
      rw [Finset.disjoint_left]; intro x h0 h1; simp only [C01, C10, mem_filter] at h0 h1
      exact zero_ne_one (h0.2.1.symm.trans h1.2.1)
    have hd2 : Disjoint (C00 ∪ C11) (C01 ∪ C10) := by
      rw [Finset.disjoint_left]; intro x h0 h1
      simp only [C00, C11, C01, C10, mem_union, mem_filter] at h0 h1
      rcases h0 with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩ <;> rcases h1 with ⟨_, hc, hd⟩ | ⟨_, hc, hd⟩
      · exact zero_ne_one (hb.symm.trans hd)
      · exact zero_ne_one (ha.symm.trans hc)
      · exact zero_ne_one (hc.symm.trans ha)
      · exact zero_ne_one (hd.symm.trans hb)
    have hval : ∀ x : F, chi n (x + 1 * x⁻¹) = chi n x * chi n x⁻¹ := fun x => by
      rw [one_mul, chi_add hcard]
    simp_rw [hval]
    change ∑ x ∈ Fstar, chi n x * chi n x⁻¹ = _
    rw [hFstar, Finset.sum_union hd2, Finset.sum_union hd0, Finset.sum_union hd1]
    have s00 : ∑ x ∈ C00, chi n x * chi n x⁻¹ = (C00.card : ℤ) := by
      calc ∑ x ∈ C00, chi n x * chi n x⁻¹
          = ∑ _x ∈ C00, (1 : ℤ) := Finset.sum_congr rfl fun x hx => by
            simp only [C00, mem_filter] at hx; simp [chi, hx.2.1, hx.2.2]
        _ = (C00.card : ℤ) := by simp
    have s11 : ∑ x ∈ C11, chi n x * chi n x⁻¹ = (C11.card : ℤ) := by
      calc ∑ x ∈ C11, chi n x * chi n x⁻¹
          = ∑ _x ∈ C11, (1 : ℤ) := Finset.sum_congr rfl fun x hx => by
            simp only [C11, mem_filter] at hx; simp [chi, hx.2.1, hx.2.2, one_ne_zero]
        _ = (C11.card : ℤ) := by simp
    have s01 : ∑ x ∈ C01, chi n x * chi n x⁻¹ = -(C01.card : ℤ) := by
      calc ∑ x ∈ C01, chi n x * chi n x⁻¹
          = ∑ _x ∈ C01, (-1 : ℤ) := Finset.sum_congr rfl fun x hx => by
            simp only [C01, mem_filter] at hx; simp [chi, hx.2.1, hx.2.2, one_ne_zero]
        _ = -(C01.card : ℤ) := by simp
    have s10 : ∑ x ∈ C10, chi n x * chi n x⁻¹ = -(C10.card : ℤ) := by
      calc ∑ x ∈ C10, chi n x * chi n x⁻¹
          = ∑ _x ∈ C10, (-1 : ℤ) := Finset.sum_congr rfl fun x hx => by
            simp only [C10, mem_filter] at hx; simp [chi, hx.2.1, hx.2.2, one_ne_zero]
        _ = -(C10.card : ℤ) := by simp
    rw [s00, s11, s01, s10]; ring
  have hpow_ge : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have hC0_z : (C00.card : ℤ) + (C01.card : ℤ) = (2 ^ (2 * m) : ℤ) - 1 := by
    zify [hpow_ge] at hC0_sum
    exact hC0_sum
  have hC1_z : (C10.card : ℤ) + (C11.card : ℤ) = (2 ^ (2 * m) : ℤ) := by
    exact_mod_cast hC1_sum
  have hC01_C10_z : (C01.card : ℤ) = (C10.card : ℤ) := by exact_mod_cast hC01_eq_C10
  have hC11_z : (C11.card : ℤ) = 2 * (C01.card : ℤ) + 1 := by
    have : C11.card = 2 * C01.card + 1 := by omega
    exact_mod_cast this
  rw [hK1]
  have h2pow : (2 ^ (2 * m + 1) : ℤ) = 2 * (2 ^ (2 * m) : ℤ) := by
    rw [pow_succ]; ring
  rw [h2pow]
  linarith

end PsiFibers

/-! ### Part 5: Elementary fourth moment of binary Kloosterman sums -/

section FourthMoment

variable {m : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

private lemma Ksum_zero (hcard : Fintype.card F = 2 ^ (2 * m + 1)) :
    Ksum (2 * m + 1) (0 : F) = -1 := by
  unfold Ksum
  set Fstar : Finset F := Finset.univ.filter (fun x : F => x ≠ 0)
  have h0 : ∑ x ∈ Fstar, chi (2 * m + 1) (x + (0 : F) * x⁻¹) =
      (∑ x : F, chi (2 * m + 1) (x * 1)) - chi (2 * m + 1) (0 : F) := by
    have hsplit : (Finset.univ : Finset F) = insert 0 Fstar := by
      ext x; simp only [Fstar, mem_univ, mem_insert, mem_filter, true_and, true_iff]
      exact em (x = 0)
    have hnot : (0 : F) ∉ Fstar := by simp [Fstar]
    conv_rhs => rw [hsplit, Finset.sum_insert hnot]
    simp only [zero_mul, add_zero, mul_one]
    ring
  rw [h0, sum_chi_mul hcard 1, if_neg one_ne_zero, chi_zero]
  ring

private lemma fourth_moment_Ksum (hcard : Fintype.card F = 2 ^ (2 * m + 1)) :
    ∑ a : F, (Ksum (2 * m + 1) a) ^ 4 =
      (2 ^ (2 * m + 1) : ℤ) * (2 * (2 ^ (2 * m + 1) : ℤ) ^ 2 - 2 * (2 ^ (2 * m + 1) : ℤ) - 3) := by
  set n := 2 * m + 1
  set q : ℤ := (2 ^ n : ℤ)
  have hq : (Fintype.card F : ℤ) = q := by
    dsimp only [q]; exact_mod_cast hcard
  set Fstar : Finset F := Finset.univ.filter (fun x : F => x ≠ 0)
  have hFstar_card : (Fstar.card : ℤ) = q - 1 := by
    have h1 : Fstar = Finset.univ.erase 0 := by ext x; simp [Fstar]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  -- Expand K(a)^4 and exchange summation with a
  have hexpand : ∀ a : F, (Ksum n a) ^ 4 =
      ∑ x1 ∈ Fstar, ∑ x2 ∈ Fstar, ∑ x3 ∈ Fstar, ∑ x4 ∈ Fstar,
        chi n (x1 + x2 + x3 + x4) * chi n (a * (x1⁻¹ + x2⁻¹ + x3⁻¹ + x4⁻¹)) := by
    intro a
    unfold Ksum
    set f : F → ℤ := fun x => chi n (x + a * x⁻¹)
    change (∑ x ∈ Fstar, f x) ^ 4 = _
    calc (∑ x ∈ Fstar, f x) ^ 4
        = (∑ x1 ∈ Fstar, f x1) * ((∑ x2 ∈ Fstar, f x2) *
            ((∑ x3 ∈ Fstar, f x3) * (∑ x4 ∈ Fstar, f x4))) := by ring
      _ = ∑ x1 ∈ Fstar, ∑ x2 ∈ Fstar, ∑ x3 ∈ Fstar, ∑ x4 ∈ Fstar,
            f x1 * f x2 * f x3 * f x4 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x1 _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x2 _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x3 _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x4 _ => ?_
          ring
      _ = ∑ x1 ∈ Fstar, ∑ x2 ∈ Fstar, ∑ x3 ∈ Fstar, ∑ x4 ∈ Fstar,
            chi n (x1 + x2 + x3 + x4) * chi n (a * (x1⁻¹ + x2⁻¹ + x3⁻¹ + x4⁻¹)) := by
          refine Finset.sum_congr rfl fun x1 _ =>
            Finset.sum_congr rfl fun x2 _ =>
              Finset.sum_congr rfl fun x3 _ =>
                Finset.sum_congr rfl fun x4 _ => ?_
          dsimp only [f, n]
          simp only [chi_add hcard, mul_add]
          ring
  simp_rw [hexpand]
  -- Pull ∑ a inside the four sums
  have hswap :
      (∑ a : F, ∑ x1 ∈ Fstar, ∑ x2 ∈ Fstar, ∑ x3 ∈ Fstar, ∑ x4 ∈ Fstar,
        chi n (x1 + x2 + x3 + x4) * chi n (a * (x1⁻¹ + x2⁻¹ + x3⁻¹ + x4⁻¹))) =
      ∑ x1 ∈ Fstar, ∑ x2 ∈ Fstar, ∑ x3 ∈ Fstar, ∑ x4 ∈ Fstar,
        chi n (x1 + x2 + x3 + x4) * ∑ a : F, chi n (a * (x1⁻¹ + x2⁻¹ + x3⁻¹ + x4⁻¹)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x3 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x4 _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hsum_chi : ∀ b : F, (∑ a : F, chi n (a * b)) = if b = 0 then q else 0 := fun b => by
    dsimp only [n]; rw [sum_chi_mul hcard, hq]
  simp_rw [hsum_chi]
  -- Reindex x_i ↦ y_i⁻¹ on Fstar
  have hinv_sum : ∀ f : F → ℤ, ∑ x ∈ Fstar, f x = ∑ y ∈ Fstar, f y⁻¹ := fun f => by
    refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Fstar, mem_filter, mem_univ, true_and] at hx ⊢; exact inv_ne_zero hx
    · intro x _ y _ hxy; exact inv_injective hxy
    · intro y hy; simp only [Fstar, mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨y⁻¹, inv_ne_zero hy, inv_inv y⟩
    · intro x _; rw [inv_inv]
  have hreidx :
      (∑ x1 ∈ Fstar, ∑ x2 ∈ Fstar, ∑ x3 ∈ Fstar, ∑ x4 ∈ Fstar,
        chi n (x1 + x2 + x3 + x4) * if x1⁻¹ + x2⁻¹ + x3⁻¹ + x4⁻¹ = 0 then q else 0) =
      q * ∑ y1 ∈ Fstar, ∑ y2 ∈ Fstar, ∑ y3 ∈ Fstar, ∑ y4 ∈ Fstar,
        if y1 + y2 + y3 + y4 = 0 then chi n (y1⁻¹ + y2⁻¹ + y3⁻¹ + y4⁻¹) else 0 := by
    rw [hinv_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    rw [hinv_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y2 _ => ?_
    rw [hinv_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y3 _ => ?_
    rw [hinv_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y4 _ => ?_
    rw [inv_inv, inv_inv, inv_inv, inv_inv]
    split_ifs <;> ring
  rw [hreidx]
  -- Split by c = y1 + y2 = y3 + y4
  set g : F → ℤ := fun c =>
    ∑ y1 ∈ Fstar, ∑ y2 ∈ Fstar, if y1 + y2 = c then chi n (y1⁻¹ + y2⁻¹) else 0
  have hby_c :
      (∑ y1 ∈ Fstar, ∑ y2 ∈ Fstar, ∑ y3 ∈ Fstar, ∑ y4 ∈ Fstar,
        if y1 + y2 + y3 + y4 = 0 then chi n (y1⁻¹ + y2⁻¹ + y3⁻¹ + y4⁻¹) else 0) =
      ∑ c : F, (g c) ^ 2 := by
    have hsq : ∀ c : F, (g c) ^ 2 =
        ∑ y1 ∈ Fstar, ∑ y2 ∈ Fstar, ∑ y3 ∈ Fstar, ∑ y4 ∈ Fstar,
          if y1 + y2 = c ∧ y3 + y4 = c then chi n (y1⁻¹ + y2⁻¹ + y3⁻¹ + y4⁻¹) else 0 := by
      intro c
      dsimp only [g]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y3 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y4 _ => ?_
      by_cases h1 : y1 + y2 = c <;> by_cases h2 : y3 + y4 = c
      · dsimp only [n]
        simp only [h1, h2, and_self, ↓reduceIte, ← chi_add hcard, add_assoc]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    symm
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y3 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y4 _ => ?_
    have hcond : ∀ c : F, (y1 + y2 = c ∧ y3 + y4 = c) ↔ (c = y1 + y2 ∧ y1 + y2 + y3 + y4 = 0) := by
      intro c
      constructor
      · rintro ⟨rfl, h2⟩
        refine ⟨rfl, ?_⟩
        calc y1 + y2 + y3 + y4 = (y1 + y2) + (y3 + y4) := by ring
          _ = (y1 + y2) + (y1 + y2) := by rw [h2]
          _ = 0 := add_self_eq_zero' _
      · rintro ⟨rfl, h0⟩
        refine ⟨rfl, ?_⟩
        have : (y3 + y4) + (y1 + y2) = 0 := by linear_combination h0
        exact eq_of_add_eq_zero this
    simp_rw [hcond]
    by_cases h0 : y1 + y2 + y3 + y4 = 0
    · simp [h0]
    · simp [h0]
  rw [hby_c]
  -- Split ∑ c into c = 0 and c ∈ Fstar
  have hsplit_c : ∑ c : F, (g c) ^ 2 = (g 0) ^ 2 + ∑ c ∈ Fstar, (g c) ^ 2 := by
    have hun : (Finset.univ : Finset F) = insert 0 Fstar := by
      ext x; simp only [Fstar, mem_univ, mem_insert, mem_filter, true_and, true_iff]
      exact em (x = 0)
    have hnot : (0 : F) ∉ Fstar := by simp [Fstar]
    conv_lhs => rw [hun, Finset.sum_insert hnot]
  rw [hsplit_c]
  -- Evaluate g 0 = q - 1
  have hg0 : g 0 = q - 1 := by
    dsimp only [g]
    have hinner : ∀ y1 ∈ Fstar,
        (∑ y2 ∈ Fstar, if y1 + y2 = 0 then chi n (y1⁻¹ + y2⁻¹) else 0) = 1 := by
      intro y1 hy1
      have heq : ∀ y2 : F, y1 + y2 = 0 ↔ y2 = y1 := fun y2 => by
        constructor
        · intro h; exact (eq_of_add_eq_zero h).symm
        · rintro rfl; exact add_self_eq_zero' _
      simp_rw [heq]
      simp only [Finset.sum_ite_eq', hy1, ↓reduceIte, add_self_eq_zero', chi_zero]
    rw [Finset.sum_congr rfl hinner]
    simp [hFstar_card]
  -- Evaluate g c for c ∈ Fstar: g c = 2 * ∑ t ∈ T, chi n (c⁻¹ * t⁻¹)
  set T : Finset F := Fstar.filter (fun t => tr n t = 0)
  have hT_card : (T.card : ℤ) = (2 ^ (2 * m) : ℤ) - 1 := by
    have h1 : T = (Finset.univ.filter (fun t : F => tr n t = 0)).erase 0 := by
      ext t; simp [T, Fstar]
    have hT_nat : T.card = 2 ^ (2 * m) - 1 := by
      rw [h1, Finset.card_erase_of_mem (by simp [tr_zero]), (card_tr_eq_zero_and_one hcard).1]
    have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    zify [hpos] at hT_nat
    exact hT_nat
  have hgc : ∀ c ∈ Fstar, g c = 2 * ∑ t ∈ T, chi n (c⁻¹ * t⁻¹) := by
    intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
    dsimp only [g]
    have hcoll :
        (∑ y1 ∈ Fstar, ∑ y2 ∈ Fstar, if y1 + y2 = c then chi n (y1⁻¹ + y2⁻¹) else 0) =
        ∑ y1 ∈ Fstar.erase c, chi n (y1⁻¹ + (y1 + c)⁻¹) := by
      have h1 : ∀ y1 ∈ Fstar,
          (∑ y2 ∈ Fstar, if y1 + y2 = c then chi n (y1⁻¹ + y2⁻¹) else 0) =
          if y1 ≠ c then chi n (y1⁻¹ + (y1 + c)⁻¹) else 0 := by
        intro y1 _
        have heq : ∀ y2 : F, y1 + y2 = c ↔ y2 = y1 + c := fun y2 => by
          rw [add_comm y1 y2, add_eq_iff]
        simp_rw [heq]
        rw [Finset.sum_ite_eq' Fstar (y1 + c)]
        by_cases hyc : y1 = c
        · subst hyc; simp [Fstar, add_self_eq_zero']
        · have hmem : y1 + c ∈ Fstar := by
            simp only [Fstar, mem_filter, mem_univ, true_and]
            intro h0; exact hyc (eq_of_add_eq_zero h0)
          simp [hyc, hmem]
      rw [Finset.sum_congr rfl h1]
      rw [← Finset.sum_filter]
      congr 1; ext y; simp [and_comm]
    rw [hcoll]
    set U : Finset F := (Fstar.erase 1)
    have hreidx_u :
        (∑ y1 ∈ Fstar.erase c, chi n (y1⁻¹ + (y1 + c)⁻¹)) =
        ∑ u ∈ U, chi n (c⁻¹ * (u ^ 2 + u)⁻¹) := by
      refine Finset.sum_bij (fun y1 _ => c⁻¹ * y1) ?_ ?_ ?_ ?_
      · intro y1 hy1
        simp only [U, Fstar, mem_erase, mem_filter, mem_univ, true_and] at hy1 ⊢
        refine ⟨?_, mul_ne_zero (inv_ne_zero hc0) hy1.2⟩
        intro h1
        apply hy1.1
        calc y1 = c * (c⁻¹ * y1) := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
          _ = c * 1 := by rw [h1]
          _ = c := mul_one c
      · intro y1 _ y2 _ h
        exact mul_left_cancel₀ (inv_ne_zero hc0) h
      · intro u hu
        simp only [U, Fstar, mem_erase, mem_filter, mem_univ, true_and] at hu ⊢
        refine ⟨c * u, ⟨?_, mul_ne_zero hc0 hu.2⟩, by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]⟩
        intro hcu
        exact hu.1 (mul_left_cancel₀ hc0 (by simpa using hcu))
      · intro y1 hy1
        simp only [Fstar, mem_erase, mem_filter, mem_univ, true_and] at hy1
        set u := c⁻¹ * y1
        have hy1_eq : y1 = c * u := by
          dsimp only [u]; rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
        have hu0 : u ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hy1.2
        have hu1 : u + 1 ≠ 0 := by
          intro h0; apply hy1.1
          have : u = 1 := eq_of_add_eq_zero h0
          rw [hy1_eq, this, mul_one]
        have hfrac : y1⁻¹ + (y1 + c)⁻¹ = c⁻¹ * (u ^ 2 + u)⁻¹ := by
          have ha : y1⁻¹ = c⁻¹ * u⁻¹ := by rw [hy1_eq, mul_inv]
          have hb : (y1 + c)⁻¹ = c⁻¹ * (u + 1)⁻¹ := by
            rw [hy1_eq, show c * u + c = c * (u + 1) by ring, mul_inv]
          rw [ha, hb, ← mul_add]
          congr 1
          have hu2 : u ^ 2 + u = u * (u + 1) := by ring
          rw [hu2]
          apply mul_left_cancel₀ (mul_ne_zero hu0 hu1)
          rw [mul_inv_cancel₀ (mul_ne_zero hu0 hu1)]
          calc u * (u + 1) * (u⁻¹ + (u + 1)⁻¹)
              = (u * u⁻¹) * (u + 1) + u * ((u + 1) * (u + 1)⁻¹) := by ring
            _ = 1 * (u + 1) + u * 1 := by rw [mul_inv_cancel₀ hu0, mul_inv_cancel₀ hu1]
            _ = (u + u) + 1 := by ring
            _ = 1 := by rw [add_self_eq_zero', zero_add]
        rw [hfrac]
    rw [hreidx_u]
    have hmaps : ∀ u ∈ U, u ^ 2 + u ∈ T := by
      intro u hu
      simp only [U, Fstar, T, mem_erase, mem_filter, mem_univ, true_and] at hu ⊢
      refine ⟨?_, by rw [tr_add, tr_sq hcard, add_self_eq_zero']⟩
      intro h0
      rcases eq_zero_or_one_of_sq_eq (eq_of_add_eq_zero h0) with rfl | rfl
      · exact hu.2 rfl
      · exact hu.1 rfl
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hconst : ∀ u ∈ U.filter (fun u => u ^ 2 + u = t),
        chi n (c⁻¹ * (u ^ 2 + u)⁻¹) = chi n (c⁻¹ * t⁻¹) := by
      intro u hu; rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard2 : (U.filter (fun u => u ^ 2 + u = t)).card = 2 := by
      simp only [T, Fstar, mem_filter, mem_univ, true_and] at ht
      rcases exists_wp_eq hcard ht.2 with ⟨x, hx⟩
      have hx0 : x ≠ 0 := by intro rfl; simp at hx; exact ht.1 hx.symm
      have hx1 : x ≠ 1 := by
        intro rfl; rw [one_pow, add_self_eq_zero'] at hx; exact ht.1 hx.symm
      have hset : U.filter (fun u => u ^ 2 + u = t) = {x, x + 1} := by
        ext u
        simp only [U, Fstar, mem_filter, mem_erase, mem_univ, true_and, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, hu⟩
          have h0 : (u + x) ^ 2 = u + x := by
            rw [add_sq']
            have hux : (u ^ 2 + x ^ 2) + (u + x) = 0 := by
              calc (u ^ 2 + x ^ 2) + (u + x) = (u ^ 2 + u) + (x ^ 2 + x) := by ring
                _ = t + t := by rw [hu, hx]
                _ = 0 := add_self_eq_zero' t
            exact eq_of_add_eq_zero hux
          rcases eq_zero_or_one_of_sq_eq h0 with h | h
          · left; exact eq_of_add_eq_zero h
          · right; rw [add_eq_iff, add_comm] at h; rw [add_comm] at h; exact h
        · rintro (rfl | rfl)
          · exact ⟨⟨hx1, hx0⟩, hx⟩
          · refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro h; exact hx0 (add_right_cancel (b := (1 : F)) (by simpa [zero_add] using h))
            · intro h; exact hx1 (eq_of_add_eq_zero h)
            · rw [add_sq', one_pow]
              calc x ^ 2 + 1 + (x + 1) = (x ^ 2 + x) + (1 + 1) := by ring
                _ = t := by rw [hx, add_self_eq_zero', add_zero]
      rw [hset, Finset.card_pair]
      intro h
      exact zero_ne_one (add_left_cancel (a := x) (by rw [add_zero]; exact h))
    rw [hcard2]
    norm_cast
  -- Sum (g c)^2 over c ∈ Fstar
  have hsum_Fstar : ∑ c ∈ Fstar, (g c) ^ 2 = q ^ 2 - 4 := by
    rw [Finset.sum_congr rfl fun c hc => by rw [hgc c hc]]
    simp_rw [mul_pow, show (2 : ℤ) ^ 2 = 4 by norm_num, ← Finset.mul_sum]
    have hd_reidx :
        (∑ c ∈ Fstar, (∑ t ∈ T, chi n (c⁻¹ * t⁻¹)) ^ 2) =
        ∑ d ∈ Fstar, (∑ t ∈ T, chi n (d * t⁻¹)) ^ 2 :=
      (hinv_sum (fun d => (∑ t ∈ T, chi n (d * t⁻¹)) ^ 2)).symm
    rw [hd_reidx]
    have hexp2 : ∀ d : F, (∑ t ∈ T, chi n (d * t⁻¹)) ^ 2 =
        ∑ t1 ∈ T, ∑ t2 ∈ T, chi n (d * (t1⁻¹ + t2⁻¹)) := by
      intro d
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      rw [mul_add, chi_add hcard]
    simp_rw [hexp2]
    rw [Finset.sum_comm]
    have hsw :
        (∑ t1 ∈ T, ∑ d ∈ Fstar, ∑ t2 ∈ T, chi n (d * (t1⁻¹ + t2⁻¹))) =
        ∑ t1 ∈ T, ∑ t2 ∈ T, ∑ d ∈ Fstar, chi n (d * (t1⁻¹ + t2⁻¹)) := by
      refine Finset.sum_congr rfl fun t1 _ => Finset.sum_comm
    rw [hsw]
    have hinner : ∀ w : F, ∑ d ∈ Fstar, chi n (d * w) = (if w = 0 then q else 0) - 1 := by
      intro w
      have hsplit : (Finset.univ : Finset F) = insert 0 Fstar := by
        ext x; simp only [Fstar, mem_univ, mem_insert, mem_filter, true_and, true_iff]
        exact em (x = 0)
      have hnot : (0 : F) ∉ Fstar := by simp [Fstar]
      have htot := hsum_chi w
      conv_lhs at htot => rw [hsplit, Finset.sum_insert hnot, zero_mul, chi_zero]
      omega
    simp_rw [hinner]
    have hdiag : ∀ t1 ∈ T,
        (∑ t2 ∈ T, ((if t1⁻¹ + t2⁻¹ = 0 then q else 0) - 1)) = q - (T.card : ℤ) := by
      intro t1 ht1
      have heq : ∀ t2 : F, t1⁻¹ + t2⁻¹ = 0 ↔ t2 = t1 := fun t2 => by
        constructor
        · intro h; exact inv_injective (eq_of_add_eq_zero h).symm
        · rintro rfl; exact add_self_eq_zero' _
      simp_rw [heq]
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', ht1, ↓reduceIte,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hdiag]
    simp only [Finset.sum_const, nsmul_eq_mul, hT_card]
    have hq2 : q = 2 * (2 ^ (2 * m) : ℤ) := by
      dsimp only [q, n]; rw [pow_succ]; ring
    rw [hq2]; ring
  rw [hg0, hsum_Fstar]
  ring

private lemma not_isSumFree_ge4 (m : ℕ) (hm : 4 ≤ m) :
    ¬ IsSumFree (GaloisField 2 (2 * m + 1)) 3 (welch m) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP (GaloisField 2 (2 * m + 1)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 (2 * m + 1))).injective 2
  let : Fintype (GaloisField 2 (2 * m + 1)) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 (2 * m + 1)) = 2 ^ (2 * m + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (2 * m + 1) (by omega)
  intro hsf
  have h3K := three_mul_K1_eq (by omega) hcard hsf
  have hmom := fourth_moment_Ksum hcard
  have hK0 := Ksum_zero hcard
  set q : ℤ := (2 ^ (2 * m + 1) : ℤ)
  have hle : (Ksum (2 * m + 1) (1 : GaloisField 2 (2 * m + 1))) ^ 4 + 1 ≤
      q * (2 * q ^ 2 - 2 * q - 3) := by
    rw [← hmom]
    have hsub : ({0, 1} : Finset (GaloisField 2 (2 * m + 1))) ⊆ Finset.univ := Finset.subset_univ _
    have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ => (by positivity : (0 : ℤ) ≤ (Ksum (2 * m + 1) a) ^ 4))
    rw [Finset.sum_pair zero_ne_one, hK0] at hle_sum
    linarith
  have h81 : (q + 1) ^ 4 + 81 ≤ 81 * q * (2 * q ^ 2 - 2 * q - 3) := by
    have hK4 : (q + 1) ^ 4 = 81 * (Ksum (2 * m + 1) (1 : GaloisField 2 (2 * m + 1))) ^ 4 := by
      rw [← h3K]; ring
    linarith
  have hq512 : 512 ≤ q := by
    have : (2 : ℕ) ^ 9 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [q]
    exact_mod_cast (show 512 ≤ 2 ^ (2 * m + 1) by omega)
  have hq2 : 512 * q ≤ q ^ 2 := by nlinarith
  have hq3 : 512 * q ^ 2 ≤ q ^ 3 := by nlinarith
  have hq4 : 512 * q ^ 3 ≤ q ^ 4 := by nlinarith
  nlinarith

end FourthMoment

end OMA.P_arxiv_2609_31489

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31489.main := by
  intro m hm
  by_cases h3 : m = 3
  · subst h3
    exact OMA.P_arxiv_2609_31489.not_isSumFree_case3
  · exact OMA.P_arxiv_2609_31489.not_isSumFree_ge4 m (by omega)
