import OMAStatements.S_arxiv_2412_03500
import Mathlib

/-!
Proof of Conjectures 3.12 and 3.13 of arXiv:2412.03500.

Conjecture 3.12: the matrix `A` is the matrix of multiplication by `γ = τ(ζ) - σ(ζ)` in the basis
`1, ζ, …, ζ^(p-2)`, so `det A = N(γ)`. Both `σ(ζ)` and `ω = τ(ζ) σ(ζ)^(p-1)` are primitive
`p`-th roots of unity and `γ = σ(ζ) (ω - 1)`, hence `N(γ) = N(σ ζ) N(ω - 1) = 1 · p`.

Conjecture 3.13: a `(σ, τ)`-derivation is determined by its value at `ζ`, so `D` is inner iff
`D ζ = β γ` for some `β`, i.e. iff `A X = C` has an integer solution, i.e. (as
`Adj(A) A = A Adj(A) = p I`) iff `p` divides every entry of `Adj(A) C`. For (ii), `γ` divides
`τ x - σ x` for every `x`, and `x ↦ (τ x - σ x) / γ` is a `(σ, τ)`-derivation taking the value `1`
at `ζ`; it is not inner because `γ` is not a unit (its norm is `p`).
-/

open NumberField Polynomial Matrix

namespace OMA.P_arxiv_2412_03500

open OMA.S_arxiv_2412_03500

section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

lemma prim_coe {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ p) : IsPrimitiveRoot (ζ : K) p :=
  hζ.map_of_injective (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective

lemma exists_basis (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ p) :
    ∃ b : Module.Basis (Fin (p - 1)) ℤ (𝓞 K), ∀ i, b i = ζ ^ (i : ℕ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hζK := prim_coe hζ
  let pb := hζK.integralPowerBasis
  have hdim : pb.dim = p - 1 := by
    simp only [pb, IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime hp.out]
  refine ⟨pb.basis.reindex (finCongr hdim), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, PowerBasis.coe_basis]
  simp only [pb, IsPrimitiveRoot.integralPowerBasis_gen]
  rfl

lemma prim_of_root {η : 𝓞 K} (h1 : η ^ p = 1) (hne : η ≠ 1) : IsPrimitiveRoot η p := by
  apply isPrimitiveRoot_of_mem_nthRootsFinset hp.out _ hne
  rw [Polynomial.mem_nthRootsFinset hp.out.pos]
  exact h1

lemma prim_image {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ p) (σ : 𝓞 K →+* 𝓞 K) :
    IsPrimitiveRoot (σ ζ) p := by
  apply prim_of_root
  · rw [← map_pow, hζ.pow_eq_one, map_one]
  · intro h1
    have hs := congrArg σ (hζ.geom_sum_eq_zero hp.out.one_lt)
    simp only [map_sum, map_pow, h1, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, map_zero] at hs
    exact hp.out.ne_zero (by exact_mod_cast hs)

lemma map_expand (b : Module.Basis (Fin (p - 1)) ℤ (𝓞 K)) {ζ : 𝓞 K} (hb : ∀ i, b i = ζ ^ (i : ℕ))
    (φ : 𝓞 K →+* 𝓞 K) (x : 𝓞 K) :
    φ x = ∑ i, b.repr x i • (φ ζ) ^ (i : ℕ) := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_zsmul, hb, map_pow]

lemma ne_at_zeta (b : Module.Basis (Fin (p - 1)) ℤ (𝓞 K)) {ζ : 𝓞 K} (hb : ∀ i, b i = ζ ^ (i : ℕ))
    {σ τ : 𝓞 K →+* 𝓞 K} (hστ : σ ≠ τ) : τ ζ - σ ζ ≠ 0 := by
  intro h
  apply hστ
  ext x
  rw [map_expand b hb σ x, map_expand b hb τ x, sub_eq_zero.mp h]

lemma gamma_dvd (b : Module.Basis (Fin (p - 1)) ℤ (𝓞 K)) {ζ : 𝓞 K} (hb : ∀ i, b i = ζ ^ (i : ℕ))
    (σ τ : 𝓞 K →+* 𝓞 K) (x : 𝓞 K) : τ ζ - σ ζ ∣ τ x - σ x := by
  rw [map_expand b hb σ x, map_expand b hb τ x, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← smul_sub, zsmul_eq_mul]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _

lemma leftMul_eq (b : Module.Basis (Fin (p - 1)) ℤ (𝓞 K)) {ζ : 𝓞 K} (hb : ∀ i, b i = ζ ^ (i : ℕ))
    (γ : 𝓞 K) :
    (fun i j => b.repr (γ * ζ ^ (j : ℕ)) i : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ) =
      Algebra.leftMulMatrix b γ := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb]

lemma norm_gamma (hp2 : p ≠ 2) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ p)
    (b : Module.Basis (Fin (p - 1)) ℤ (𝓞 K)) (hb : ∀ i, b i = ζ ^ (i : ℕ))
    {σ τ : 𝓞 K →+* 𝓞 K} (hστ : σ ≠ τ) : Algebra.norm ℤ (τ ζ - σ ζ) = (p : ℤ) := by
  set s := σ ζ with hs
  set t := τ ζ with ht
  have hsp : IsPrimitiveRoot s p := prim_image hζ σ
  have hγ : t - s ≠ 0 := ne_at_zeta b hb hστ
  set ω := t * s ^ (p - 1) with hω
  have hsω : s * ω = t := by
    have : s ^ (p - 1) * s = s ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    calc s * ω = t * (s ^ (p - 1) * s) := by rw [hω]; ring
      _ = t := by rw [this, hsp.pow_eq_one, mul_one]
  have hωp : ω ^ p = 1 := by
    have htp : t ^ p = 1 := (prim_image hζ τ).pow_eq_one
    rw [hω, mul_pow, htp, one_mul, ← pow_mul, mul_comm (p - 1) p, pow_mul, hsp.pow_eq_one,
      one_pow]
  have hω1 : ω ≠ 1 := by
    intro h
    apply hγ
    rw [← hsω, h, mul_one, sub_self]
  have hωprim : IsPrimitiveRoot ω p := prim_of_root hωp hω1
  have hfac : t - s = s * (ω - 1) := by rw [mul_sub, hsω, mul_one]
  have hirr : Irreducible (cyclotomic p ℚ) := cyclotomic.irreducible_rat hp.out.pos
  have h1 : Algebra.norm ℚ ((s : 𝓞 K) : K) = 1 := (prim_coe hsp).norm_eq_one hp2 hirr
  have h2 : Algebra.norm ℚ ((ω : K) - 1) = p :=
    (prim_coe hωprim).norm_sub_one_of_prime_ne_two' hirr hp2
  have key : ((Algebra.norm ℤ (t - s) : ℤ) : ℚ) = (p : ℚ) := by
    rw [Algebra.coe_norm_int, hfac]
    push_cast
    rw [map_mul, h1, h2, one_mul]
  exact_mod_cast key

end

theorem main_proof : type_of% @OMA.S_arxiv_2412_03500.main := by
  intro p _ hp2 K _ _ _ ζ hζ
  refine ⟨exists_basis ζ hζ, ?_⟩
  intro b hb σ τ hστ
  intro A
  set γ := τ ζ - σ ζ with hγdef
  have hA : A = Algebra.leftMulMatrix b γ := leftMul_eq b hb γ
  have hnorm : Algebra.norm ℤ γ = (p : ℤ) := norm_gamma hp2 hζ b hb hστ
  have hdet : A.det = (p : ℤ) := by
    rw [hA, ← Algebra.norm_eq_matrix_det, hnorm]
  have hγ0 : γ ≠ 0 := ne_at_zeta b hb hστ
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  -- uniqueness of a (σ,τ)-derivation with given value at ζ
  have uniq : ∀ D E : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
      IsSigmaTauDerivation σ τ E → D ζ = E ζ → D = E := by
    intro D E hD hE hDE
    have one : ∀ F : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ F → F 1 = 0 := by
      intro F hF
      simpa using (hF 1 1).symm
    have hpow : ∀ n : ℕ, D (ζ ^ n) = E (ζ ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero, one D hD, one E hE]
      | succ n ih => rw [pow_succ, hD, hE, ih, hDE]
    apply b.ext
    intro i
    rw [hb]
    exact hpow _
  -- the inner derivation attached to β
  have innerD : ∀ β : 𝓞 K, ∃ E : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ E ∧
      ∀ a, E a = β * τ a - σ a * β := by
    intro β
    refine ⟨LinearMap.mulLeft ℤ β ∘ₗ
      (τ.toIntAlgHom.toLinearMap - σ.toIntAlgHom.toLinearMap), ?_, ?_⟩
    · intro a c
      dsimp
      simp only [map_mul]
      ring
    · intro a
      dsimp
      ring
  -- inner iff D ζ = β γ
  have innerIff : ∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
      (IsInnerSigmaTau σ τ D ↔ ∃ β : 𝓞 K, D ζ = γ * β) := by
    intro D hD
    constructor
    · rintro ⟨β, hβ⟩
      exact ⟨β, by rw [hβ ζ, hγdef]; ring⟩
    · rintro ⟨β, hβ⟩
      obtain ⟨E, hE, hEa⟩ := innerD β
      refine ⟨β, fun a => ?_⟩
      rw [uniq D E hD hE (by rw [hβ, hEa, hγdef]; ring), hEa]
  -- matrix form
  have mulRepr : ∀ β : 𝓞 K, A *ᵥ (b.repr β) = b.repr (γ * β) := by
    intro β
    rw [hA]
    exact Algebra.leftMulMatrix_mulVec_repr b γ β
  have adjA : A.adjugate * A = (p : ℤ) • (1 : Matrix _ _ ℤ) := by
    rw [Matrix.adjugate_mul, hdet]
  have Aadj : A * A.adjugate = (p : ℤ) • (1 : Matrix _ _ ℤ) := by
    rw [Matrix.mul_adjugate, hdet]
  have solveIff : ∀ C : Fin (p - 1) → ℤ,
      (∃ X, A *ᵥ X = C) ↔ ∀ i, (p : ℤ) ∣ (A.adjugate *ᵥ C) i := by
    intro C
    constructor
    · rintro ⟨X, rfl⟩ i
      rw [Matrix.mulVec_mulVec, adjA, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact ⟨X i, rfl⟩
    · intro h
      refine ⟨fun i => (A.adjugate *ᵥ C) i / p, ?_⟩
      have hX : (p : ℤ) • (fun i => (A.adjugate *ᵥ C) i / p) = A.adjugate *ᵥ C := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        exact Int.mul_ediv_cancel' (h i)
      have h2 : (p : ℤ) • (A *ᵥ (fun i => (A.adjugate *ᵥ C) i / p)) = (p : ℤ) • C := by
        rw [← Matrix.mulVec_smul, hX, Matrix.mulVec_mulVec, Aadj, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      exact smul_right_injective _ hp0 h2
  have mainIff : ∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
      (IsInnerSigmaTau σ τ D ↔
        ∀ i, (p : ℤ) ∣ (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i) := by
    intro D hD
    rw [innerIff D hD, ← solveIff, b.equivFun.surjective.exists]
    simp only [b.equivFun_apply, mulRepr, DFunLike.coe_fn_eq, b.repr.injective.eq_iff, eq_comm]
  refine ⟨hdet, mainIff, ?_, ?_⟩
  · intro D hD hdiv
    rw [mainIff D hD]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hdiv j) _)
  · -- the derivation x ↦ (τ x - σ x) / γ
    have hdiv : ∀ x, γ ∣ τ x - σ x := gamma_dvd b hb σ τ
    let q : 𝓞 K → 𝓞 K := fun x => Classical.choose (hdiv x)
    have hq : ∀ x, τ x - σ x = γ * q x := fun x => Classical.choose_spec (hdiv x)
    have qeq : ∀ x y, γ * x = γ * y → x = y := fun x y h => mul_left_cancel₀ hγ0 h
    let Dadd : 𝓞 K →+ 𝓞 K :=
      { toFun := q
        map_zero' := qeq _ _ (by rw [← hq, map_zero, map_zero, sub_zero, mul_zero])
        map_add' := fun x y => qeq _ _ (by rw [← hq, mul_add, ← hq, ← hq, map_add, map_add]; ring) }
    let D : 𝓞 K →ₗ[ℤ] 𝓞 K := Dadd.toIntLinearMap
    have hDx : ∀ x, D x = q x := fun x => rfl
    refine ⟨D, ?_, ?_⟩
    · intro a c
      rw [hDx, hDx, hDx]
      apply qeq
      rw [← hq, map_mul, map_mul]
      have ha := hq a
      have hc := hq c
      calc τ a * τ c - σ a * σ c = (τ a - σ a) * τ c + σ a * (τ c - σ c) := by ring
        _ = γ * (q a * τ c + σ a * q c) := by rw [ha, hc]; ring
    · rintro ⟨β, hβ⟩
      have hζ1 : q ζ = 1 := qeq _ _ (by rw [← hq, mul_one])
      have h := hβ ζ
      rw [hDx, hζ1] at h
      have hu : IsUnit γ := by
        refine IsUnit.of_mul_eq_one β ?_
        rw [h, hγdef]; ring
      have hun : IsUnit (Algebra.norm ℤ γ) := hu.map _
      rw [hnorm, Int.isUnit_iff] at hun
      have h3 : (3 : ℤ) ≤ p := by
        have h2le := (Fact.out : p.Prime).two_le
        have : 2 < p := lt_of_le_of_ne h2le (Ne.symm hp2)
        exact_mod_cast this
      omega

end OMA.P_arxiv_2412_03500

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_03500.main :=
  OMA.P_arxiv_2412_03500.main_proof
