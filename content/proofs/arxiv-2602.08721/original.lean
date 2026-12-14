import OMAStatements.S_arxiv_2602_08721

/-!
# Proof of `arxiv-2602.08721` (Kam Cheong Au, Conjecture 1.3 / 3.5)

We prove that the Hilbert series of the ℚ-linear span of the degree-`d` Taylor coefficients
of the 5-variable Wilf–Zeilberger summand `summand (n + 1)` equals
`∏_{k=1}^5 (1 - X^k)⁻¹`.

## Proof outline
1. **Partition generating function**: `(∏_{k=1}^5 (1 - X^k))⁻¹ = ∑_d p_5(d) X^d`, where
   `p_5(d) = |Part5 d| = |AntitoneDeg5 d|`.
2. **`S_5`-symmetry**: Every factor of `summand (n + 1)` is invariant under coordinate
   permutations `renameEquiv ℚ σ`, so `coefficientSpace d` is spanned by the `p_5(d)`
   sequences indexed by `AntitoneDeg5 d`.
3. **Pole-shift obstruction & Additive Ostrowski**: Using the shift automorphism `X ↦ X + 1`
   on `RatFunc ℚ` and a max/min real-part root argument over `ℂ`, no nontrivial polynomial
   over `RatFunc ℚ` in `H_n^{(1)}, …, H_n^{(d)}, O_1(n), …, O_d(n)` vanishes for all
   sufficiently large `n : ℕ`.
4. **Formal truncated exponential representation**: Normalizing `summand (n + 1)` by its
   nonzero constant term `S_0(n)` (since `P_0(n+1) = (n+1)^5(205(n+1)^2 - 160(n+1) + 32) > 0`),
   and splitting `∏_{j=1}^{2n+2} (1 + X_i/j)⁻¹` into even, odd, and `(2n+2)` terms, we express
   `S_0(n)⁻¹ • summand (n + 1)` up to degree `d` as the specialization of a formal series
   `G_formal d = H_U * F_V` over `MvPolynomial (Fin (2 * d)) R_good`.
5. **Linear independence**: Any ℚ-linear relation among the antitone degree-`d` coefficient
   sequences lifts to `Φ = 0` by Additive Ostrowski. Extracting the top `V`-weight monomials
   shows the associated linear functional kills all products of power sums `p_1, …, p_5`,
   hence all symmetric polynomials (via Mathlib's Newton identities + Fundamental Theorem of
   Symmetric Polynomials), and evaluating on monomial symmetric polynomials forces every
   coefficient to vanish.
-/

namespace OMA.Arxiv260208721

open scoped BigOperators
open OMA.S_arxiv_2602_08721

/-! ## Part 1: Partitions into parts ≤ 5 and their generating function -/

/-- Partitions of `d` into parts of sizes `1, …, m`, recorded by multiplicities. -/
abbrev PartM (m d : ℕ) : Type :=
  { a : Fin m → ℕ // ∑ i : Fin m, (i.val + 1) * a i = d }

/-- Partitions of `d` into parts in `{1, 2, 3, 4, 5}`. -/
abbrev Part5 (d : ℕ) : Type := PartM 5 d

/-- Antitone degree-`d` exponent vectors in `Fin 5 →₀ ℕ`. -/
abbrev AntitoneDeg5 (d : ℕ) : Type :=
  { p : Fin 5 →₀ ℕ // p.degree = d ∧ Antitone p }

lemma partM_bound {m d : ℕ} (a : PartM m d) (i : Fin m) : a.1 i < d + 1 := by
  have h1 : (i.val + 1) * a.1 i ≤ ∑ j : Fin m, (j.val + 1) * a.1 j :=
    Finset.single_le_sum (f := fun j : Fin m => (j.val + 1) * a.1 j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : a.1 i ≤ (i.val + 1) * a.1 i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ha2 := a.2
  omega

noncomputable instance instFintypePartM (m d : ℕ) : Fintype (PartM m d) := by
  have hinj : Function.Injective (fun a : PartM m d => fun i : Fin m =>
      (⟨a.1 i, partM_bound a i⟩ : Fin (d + 1))) := by
    intro a b h
    ext i
    exact congr_arg Fin.val (congr_fun h i)
  haveI : Finite (PartM m d) := Finite.of_injective _ hinj
  exact Fintype.ofFinite (PartM m d)

/-- Bijection between `Part5 d` and `AntitoneDeg5 d` via tail sums / consecutive differences. -/
noncomputable def part5EquivAntitoneDeg5 (d : ℕ) : Part5 d ≃ AntitoneDeg5 d where
  toFun a :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin 5 =>
      match i with
      | ⟨0, _⟩ => a.1 0 + a.1 1 + a.1 2 + a.1 3 + a.1 4
      | ⟨1, _⟩ => a.1 1 + a.1 2 + a.1 3 + a.1 4
      | ⟨2, _⟩ => a.1 2 + a.1 3 + a.1 4
      | ⟨3, _⟩ => a.1 3 + a.1 4
      | ⟨4, _⟩ => a.1 4), by
      constructor
      · rw [Finsupp.degree_eq_sum]
        have ha2 := a.2
        simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_five] at ha2 ⊢
        change (a.1 0 + a.1 1 + a.1 2 + a.1 3 + a.1 4) +
          (a.1 1 + a.1 2 + a.1 3 + a.1 4) + (a.1 2 + a.1 3 + a.1 4) +
          (a.1 3 + a.1 4) + a.1 4 = d
        omega
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.le_def] at hij ⊢ <;>
          omega⟩
  invFun p :=
    ⟨fun i =>
      match i with
      | ⟨0, _⟩ => p.1 0 - p.1 1
      | ⟨1, _⟩ => p.1 1 - p.1 2
      | ⟨2, _⟩ => p.1 2 - p.1 3
      | ⟨3, _⟩ => p.1 3 - p.1 4
      | ⟨4, _⟩ => p.1 4, by
      have hdeg : ∑ i : Fin 5, p.1 i = d := by
        rw [← Finsupp.degree_eq_sum]
        exact p.2.1
      have ha : Antitone p.1 := p.2.2
      have h01 : p.1 1 ≤ p.1 0 := ha (by decide : (0 : Fin 5) ≤ 1)
      have h12 : p.1 2 ≤ p.1 1 := ha (by decide : (1 : Fin 5) ≤ 2)
      have h23 : p.1 3 ≤ p.1 2 := ha (by decide : (2 : Fin 5) ≤ 3)
      have h34 : p.1 4 ≤ p.1 3 := ha (by decide : (3 : Fin 5) ≤ 4)
      simp only [Fin.sum_univ_five] at hdeg ⊢
      change (0 + 1) * (p.1 0 - p.1 1) + (1 + 1) * (p.1 1 - p.1 2) +
        (2 + 1) * (p.1 2 - p.1 3) + (3 + 1) * (p.1 3 - p.1 4) + (4 + 1) * p.1 4 = d
      omega⟩
  left_inv a := by
    ext i
    fin_cases i
    · change (a.1 0 + a.1 1 + a.1 2 + a.1 3 + a.1 4) - (a.1 1 + a.1 2 + a.1 3 + a.1 4) = a.1 0; omega
    · change (a.1 1 + a.1 2 + a.1 3 + a.1 4) - (a.1 2 + a.1 3 + a.1 4) = a.1 1; omega
    · change (a.1 2 + a.1 3 + a.1 4) - (a.1 3 + a.1 4) = a.1 2; omega
    · change (a.1 3 + a.1 4) - a.1 4 = a.1 3; omega
    · rfl
  right_inv p := by
    ext i
    have ha : Antitone p.1 := p.2.2
    have h01 : p.1 1 ≤ p.1 0 := ha (by decide : (0 : Fin 5) ≤ 1)
    have h12 : p.1 2 ≤ p.1 1 := ha (by decide : (1 : Fin 5) ≤ 2)
    have h23 : p.1 3 ≤ p.1 2 := ha (by decide : (2 : Fin 5) ≤ 3)
    have h34 : p.1 4 ≤ p.1 3 := ha (by decide : (3 : Fin 5) ≤ 4)
    fin_cases i
    · change (p.1 0 - p.1 1) + (p.1 1 - p.1 2) + (p.1 2 - p.1 3) + (p.1 3 - p.1 4) + p.1 4 = p.1 0; omega
    · change (p.1 1 - p.1 2) + (p.1 2 - p.1 3) + (p.1 3 - p.1 4) + p.1 4 = p.1 1; omega
    · change (p.1 2 - p.1 3) + (p.1 3 - p.1 4) + p.1 4 = p.1 2; omega
    · change (p.1 3 - p.1 4) + p.1 4 = p.1 3; omega
    · rfl

noncomputable instance instFintypeAntitoneDeg5 (d : ℕ) : Fintype (AntitoneDeg5 d) :=
  Fintype.ofEquiv (Part5 d) (part5EquivAntitoneDeg5 d)

lemma card_antitoneDeg5_eq_card_part5 (d : ℕ) :
    Fintype.card (AntitoneDeg5 d) = Fintype.card (Part5 d) :=
  Fintype.card_congr (part5EquivAntitoneDeg5 d).symm

/-- Formal geometric series `∑_{m ≥ 0} X^{k*m}`. -/
noncomputable def geomSeries (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if k ∣ n then (1 : ℚ) else 0

lemma geomSeries_mul_one_sub_X_pow {k : ℕ} (hk : 1 ≤ k) :
    geomSeries k * (1 - PowerSeries.X ^ k : PowerSeries ℚ) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]
  simp only [geomSeries, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    have hnk : ¬ (k ≤ 0) := by omega
    simp [hnk]
  · simp only [hn0, ↓reduceIte]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]
      have hdvd : k ∣ n ↔ k ∣ n - k := by
        constructor
        · rintro ⟨m, hm⟩
          refine ⟨m - 1, ?_⟩
          rcases m with _ | m
          · simp at hm; omega
          · rw [Nat.add_sub_cancel, Nat.mul_add, mul_one] at *
            omega
        · rintro ⟨m, hm⟩
          refine ⟨m + 1, ?_⟩
          rw [Nat.mul_add, mul_one]
          omega
      by_cases h : k ∣ n
      · rw [if_pos h, if_pos (hdvd.mp h), sub_self]
      · rw [if_neg h, if_neg (fun h' => h (hdvd.mpr h')), sub_self]
    · simp only [hkn, ↓reduceIte, sub_zero]
      have hndvd : ¬ (k ∣ n) := by
        rintro ⟨m, hm⟩
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · omega
        · have : k ≤ k * m := Nat.le_mul_of_pos_right k hpos
          omega
      simp [hndvd]

/-- Partition generating series for parts in `{1, …, m}`. -/
noncomputable def partSeries (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d => (Fintype.card (PartM m d) : ℚ)

lemma partSeries_zero : partSeries 0 = 1 := by
  ext d
  simp only [partSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hd : d = 0
  · subst hd
    have hcard : Fintype.card (PartM 0 0) = 1 := by
      let _ : Unique (PartM 0 0) :=
        { default := ⟨Fin.elim0, by simp⟩
          uniq := fun a => by ext i; exact Fin.elim0 i }
      exact Fintype.card_unique
    simp [hcard]
  · simp only [hd, ↓reduceIte]
    have hempty : IsEmpty (PartM 0 d) := ⟨fun a => by
      have := a.2
      simp at this
      exact hd this.symm⟩
    simp [Fintype.card_eq_zero]

lemma partM_heq {m d₁ d₂ : ℕ} (hd : d₁ = d₂) (a : PartM m d₁) (b : PartM m d₂)
    (h : a.1 = b.1) : HEq a b := by
  subst hd
  exact heq_of_eq (Subtype.ext h)

/-- Splitting off the largest part `m + 1` from `PartM (m + 1) d`. -/
def partMSuccEquiv (m d : ℕ) :
    PartM (m + 1) d ≃ Σ c : Fin (d / (m + 1) + 1), PartM m (d - (m + 1) * c.val) where
  toFun a :=
    let c := a.1 (Fin.last m)
    have hc_mul : (m + 1) * c ≤ d := by
      have hsum := a.2
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [Fin.val_last] at hsum
      exact le_trans (Nat.le_add_left _ _) (le_of_eq hsum)
    have hc_lt : c < d / (m + 1) + 1 := by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos m)]
      linarith
    ⟨⟨c, hc_lt⟩, ⟨fun i => a.1 i.castSucc, by
      have hsum := a.2
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [Fin.val_castSucc, Fin.val_last] at hsum
      exact Nat.eq_sub_of_add_eq hsum⟩⟩
  invFun s :=
    ⟨Fin.snoc s.2.1 s.1.val, by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
      have hle : (m + 1) * s.1.val ≤ d := by
        have h1 : s.1.val ≤ d / (m + 1) := Nat.lt_succ_iff.mp s.1.2
        have h2 := Nat.mul_le_mul_left (m + 1) h1
        exact le_trans h2 (Nat.mul_div_le d (m + 1))
      rw [s.2.2, Nat.sub_add_cancel hle]⟩
  left_inv a := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv s := by
    rcases s with ⟨c, b⟩
    refine Sigma.ext (by ext; simp) ?_
    exact partM_heq (by simp) _ _ (by ext i; simp)

lemma prod_geomSeries_eq_partSeries (m : ℕ) :
    (∏ i : Fin m, geomSeries (i.val + 1)) = partSeries m := by
  induction m with
  | zero =>
    simp [partSeries_zero]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ext d
    rw [PowerSeries.coeff_mul]
    simp only [partSeries, geomSeries, PowerSeries.coeff_mk, mul_ite, mul_one, mul_zero]
    have hcard : Fintype.card (PartM (m + 1) d) =
        ∑ c : Fin (d / (m + 1) + 1), Fintype.card (PartM m (d - (m + 1) * c.val)) := by
      rw [Fintype.card_congr (partMSuccEquiv m d), Fintype.card_sigma]
    rw [hcard, Nat.cast_sum]
    rw [← Finset.sum_filter (p := fun p : ℕ × ℕ => (m + 1) ∣ p.2)]
    symm
    refine Finset.sum_nbij (fun c : Fin (d / (m + 1) + 1) => (d - (m + 1) * c.val, (m + 1) * c.val))
      ?_ ?_ ?_ ?_
    · intro c _
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      have hle : (m + 1) * c.val ≤ d := by
        have h1 : c.val ≤ d / (m + 1) := Nat.lt_succ_iff.mp c.2
        exact le_trans (Nat.mul_le_mul_left (m + 1) h1) (Nat.mul_div_le d (m + 1))
      exact ⟨Nat.sub_add_cancel hle, ⟨c.val, rfl⟩⟩
    · intro c₁ _ c₂ _ h
      have h2 : (m + 1) * c₁.val = (m + 1) * c₂.val := congr_arg Prod.snd h
      ext
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h2
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rcases hab with ⟨hab_sum, ⟨c, rfl⟩⟩
      have hc_lt : c < d / (m + 1) + 1 := by
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (Nat.succ_pos m)]
        linarith
      refine ⟨⟨c, hc_lt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext
      · dsimp; omega
      · rfl
    · intro c _
      rfl

lemma prod_Icc_one_five {α : Type*} [CommMonoid α] (f : ℕ → α) :
    (∏ k ∈ Finset.Icc 1 5, f k) = ∏ i : Fin 5, f (i.val + 1) := by
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc, Fin.prod_univ_five]
  simp [mul_assoc]

lemma inv_prod_one_sub_X_pow_eq_partSeries :
    (∏ k ∈ Finset.Icc 1 5, (1 - PowerSeries.X ^ k : PowerSeries ℚ))⁻¹ = partSeries 5 := by
  have hconst : PowerSeries.constantCoeff
      (∏ k ∈ Finset.Icc 1 5, (1 - PowerSeries.X ^ k : PowerSeries ℚ)) ≠ 0 := by
    rw [map_prod]
    have h1 : ∀ k ∈ Finset.Icc 1 5,
        PowerSeries.constantCoeff (1 - PowerSeries.X ^ k : PowerSeries ℚ) = 1 := by
      intro k hk
      have hk0 : k ≠ 0 := by
        simp only [Finset.mem_Icc] at hk
        omega
      simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hk0]
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
    exact one_ne_zero
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hconst]
  rw [← prod_geomSeries_eq_partSeries 5, ← prod_Icc_one_five geomSeries, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  exact geomSeries_mul_one_sub_X_pow hk.1

/-! ## Part 2: `S_5`-symmetry of `summand (n + 1)` -/

lemma powersetCard_map_bij (σ : Equiv.Perm (Fin 5)) (k : ℕ) :
    ∀ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k,
      S.map σ.toEmbedding ∈ (Finset.univ : Finset (Fin 5)).powersetCard k := by
  intro S hS
  rw [Finset.mem_powersetCard] at hS ⊢
  exact ⟨Finset.subset_univ _, by simp [hS.2]⟩

lemma sum_powersetCard_perm {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin 5)) (k : ℕ)
    (f : Finset (Fin 5) → M) :
    ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k, f (S.map σ.toEmbedding) =
      ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k, f S := by
  refine Finset.sum_nbij (fun S => S.map σ.toEmbedding) (powersetCard_map_bij σ k) ?_ ?_ ?_
  · intro S₁ _ S₂ _ h
    ext x
    have := congr_arg (fun T => σ x ∈ T) h
    simpa using this
  · intro T hT
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (powersetCard_map_bij σ.symm k T (Finset.mem_coe.mp hT))
    · ext x
      simp
  · intro _ _
    rfl

lemma prod_powersetCard_perm {M : Type*} [CommMonoid M] (σ : Equiv.Perm (Fin 5)) (k : ℕ)
    (f : Finset (Fin 5) → M) :
    ∏ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k, f (S.map σ.toEmbedding) =
      ∏ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k, f S := by
  refine Finset.prod_nbij (fun S => S.map σ.toEmbedding) (powersetCard_map_bij σ k) ?_ ?_ ?_
  · intro S₁ _ S₂ _ h
    ext x
    have := congr_arg (fun T => σ x ∈ T) h
    simpa using this
  · intro T hT
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (powersetCard_map_bij σ.symm k T (Finset.mem_coe.mp hT))
    · ext x
      simp
  · intro _ _
    rfl

lemma rename_elementary (σ : Equiv.Perm (Fin 5)) (k : ℕ) :
    MvPowerSeries.rename σ (elementary k) = elementary k := by
  unfold elementary
  rw [map_sum]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k,
      MvPowerSeries.rename σ (∏ i ∈ S, MvPowerSeries.X i : ParamSeries) =
        ∏ i ∈ S.map σ.toEmbedding, MvPowerSeries.X i := by
    intro S _
    rw [map_prod, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact MvPowerSeries.rename_X σ i
  rw [Finset.sum_congr rfl hterm]
  exact sum_powersetCard_perm σ k (fun S => ∏ i ∈ S, MvPowerSeries.X i)

lemma rename_factorPolynomial (σ : Equiv.Perm (Fin 5)) (n : ℕ) :
    MvPowerSeries.rename σ (factorPolynomial n) = factorPolynomial n := by
  unfold factorPolynomial
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rcases t with ⟨c, powers⟩
  simp only [Function.comp_apply, map_mul, map_pow, map_natCast, map_prod,
    MvPowerSeries.rename_C, rename_elementary]

lemma rename_rising (σ : Equiv.Perm (Fin 5)) (z : ParamSeries) (m : ℕ) :
    MvPowerSeries.rename σ (rising z m) = rising (MvPowerSeries.rename σ z) m := by
  unfold rising
  change (MvPowerSeries.rename (R := ℚ) σ).toRingHom
    (Polynomial.eval₂ MvPowerSeries.C z (ascPochhammer ℚ m)) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun r => MvPowerSeries.rename_C σ r

lemma prod_pairs_eq_prod_powersetCard (f : Finset (Fin 5) → ParamSeries) :
    (∏ ij ∈ pairs, f {ij.1, ij.2}) =
      ∏ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, f S := by
  refine Finset.prod_nbij (fun ij : Fin 5 × Fin 5 => ({ij.1, ij.2} : Finset (Fin 5)))
    ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [pairs, Finset.mem_filter] at hij
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hij.2)⟩
  · intro ij₁ hij₁ ij₂ hij₂ h
    dsimp only at h
    simp only [Finset.mem_coe, pairs, Finset.mem_filter] at hij₁ hij₂
    have h1 : ij₁.1 ∈ ({ij₂.1, ij₂.2} : Finset (Fin 5)) := by
      rw [← h]; exact Finset.mem_insert_self _ _
    have h2 : ij₁.2 ∈ ({ij₂.1, ij₂.2} : Finset (Fin 5)) := by
      rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h3 : ij₂.1 ∈ ({ij₁.1, ij₁.2} : Finset (Fin 5)) := by
      rw [h]; exact Finset.mem_insert_self _ _
    have h4 : ij₂.2 ∈ ({ij₁.1, ij₁.2} : Finset (Fin 5)) := by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
    have hlt1 := hij₁.2
    have hlt2 := hij₂.2
    ext <;> omega
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS
    rcases Finset.card_eq_two.mp hS.2 with ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨(a, b), ?_, rfl⟩
      simp [pairs, hlt]
    · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
      simp [pairs, hgt]
  · intro _ _
    rfl

lemma constantCoeff_rising (z : ParamSeries) (m : ℕ) :
    MvPowerSeries.constantCoeff (rising z m) =
      (ascPochhammer ℚ m).eval (MvPowerSeries.constantCoeff z) := by
  unfold rising
  rw [Polynomial.hom_eval₂]
  have hcomp : (MvPowerSeries.constantCoeff (σ := Fin 5) (R := ℚ)).comp MvPowerSeries.C =
      RingHom.id ℚ := by
    ext r
    simp
  rw [hcomp, Polynomial.eval₂_id]

lemma rising_one_add_eq_prod (z : ParamSeries) (m : ℕ) :
    rising (1 + z) m = ∏ k ∈ Finset.range m, (MvPowerSeries.C (k + 1 : ℚ) + z) := by
  induction m with
  | zero =>
    simp [rising, ascPochhammer_zero]
  | succ m ih =>
    unfold rising
    rw [ascPochhammer_succ_right, Polynomial.eval₂_mul, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_natCast]
    change rising (1 + z) m * (1 + z + (m : ParamSeries)) = _
    rw [ih, Finset.prod_range_succ]
    congr 1
    rw [show (m : ParamSeries) = MvPowerSeries.C (m : ℚ) by simp]
    rw [show MvPowerSeries.C ((m : ℚ) + 1) = MvPowerSeries.C (m : ℚ) + 1 by simp]
    ring

lemma constantCoeff_prod_denom_ne_zero (n : ℕ) :
    MvPowerSeries.constantCoeff (∏ i : Fin 5, rising (1 + MvPowerSeries.X i) (2 * n)) ≠ 0 := by
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  rw [constantCoeff_rising]
  simp only [map_add, map_one, MvPowerSeries.constantCoeff_X, add_zero]
  rw [← Nat.cast_factorial]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

lemma rename_inv_of_const_ne_zero (σ : Equiv.Perm (Fin 5)) (f : ParamSeries)
    (hf : MvPowerSeries.constantCoeff f ≠ 0) :
    MvPowerSeries.rename σ f⁻¹ = (MvPowerSeries.rename σ f)⁻¹ := by
  have hconst : MvPowerSeries.constantCoeff (MvPowerSeries.rename σ f) ≠ 0 := by
    rwa [MvPowerSeries.constantCoeff_rename]
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one hconst, ← map_mul,
    MvPowerSeries.inv_mul_cancel f hf, map_one]

lemma rename_summand (σ : Equiv.Perm (Fin 5)) (n : ℕ) :
    MvPowerSeries.rename σ (summand n) = summand n := by
  unfold summand
  dsimp only
  set mean : ParamSeries := MvPowerSeries.C (1 / 2 : ℚ) * elementary 1
  have hmean : MvPowerSeries.rename σ mean = mean := by
    simp [mean, map_mul, MvPowerSeries.rename_C, rename_elementary]
  rw [map_mul, map_mul, map_mul, map_pow, map_neg, map_one, rename_factorPolynomial]
  have hnum : MvPowerSeries.rename σ
      (∏ ij ∈ pairs, rising (1 + mean - MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) (n - 1)) =
      ∏ ij ∈ pairs, rising (1 + mean - MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) (n - 1) := by
    have hrew : (∏ ij ∈ pairs,
          rising (1 + mean - MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) (n - 1)) =
        ∏ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
          rising (1 + mean - ∑ i ∈ S, MvPowerSeries.X i) (n - 1) := by
      rw [← prod_pairs_eq_prod_powersetCard (fun S =>
        rising (1 + mean - ∑ i ∈ S, MvPowerSeries.X i) (n - 1))]
      refine Finset.prod_congr rfl fun ij hij => ?_
      simp only [pairs, Finset.mem_filter] at hij
      rw [Finset.sum_pair (ne_of_lt hij.2), sub_sub]
    rw [hrew, map_prod]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
        MvPowerSeries.rename σ (rising (1 + mean - ∑ i ∈ S, MvPowerSeries.X i) (n - 1)) =
          rising (1 + mean - ∑ i ∈ S.map σ.toEmbedding, MvPowerSeries.X i) (n - 1) := by
      intro S _
      rw [rename_rising, map_sub, map_add, map_one, hmean, map_sum, Finset.sum_map]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      exact MvPowerSeries.rename_X σ i
    rw [Finset.prod_congr rfl hterm]
    exact prod_powersetCard_perm σ 2 (fun S => rising (1 + mean - ∑ i ∈ S, MvPowerSeries.X i) (n - 1))
  have hden : MvPowerSeries.rename σ (∏ i : Fin 5, rising (1 + MvPowerSeries.X i) (2 * n))⁻¹ =
      (∏ i : Fin 5, rising (1 + MvPowerSeries.X i) (2 * n))⁻¹ := by
    rw [rename_inv_of_const_ne_zero σ _ (constantCoeff_prod_denom_ne_zero n)]
    congr 1
    rw [map_prod]
    have hterm : ∀ i : Fin 5,
        MvPowerSeries.rename σ (rising (1 + MvPowerSeries.X i) (2 * n)) =
          rising (1 + MvPowerSeries.X (σ i)) (2 * n) := by
      intro i
      rw [rename_rising, map_add, map_one, MvPowerSeries.rename_X]
    simp_rw [hterm]
    exact Equiv.prod_comp σ (fun i => rising (1 + MvPowerSeries.X i) (2 * n))
  rw [hnum, hden]

lemma coeff_equivMapDomain_summand (σ : Equiv.Perm (Fin 5)) (p : Fin 5 →₀ ℕ) (n : ℕ) :
    MvPowerSeries.coeff (p.equivMapDomain σ) (summand n) =
      MvPowerSeries.coeff p (summand n) := by
  have hemb : p.equivMapDomain σ = p.embDomain σ.toEmbedding := by
    ext i
    rw [Finsupp.equivMapDomain_apply]
    conv_rhs => rw [← Equiv.apply_symm_apply σ i]
    exact (Finsupp.embDomain_apply_self σ.toEmbedding p (σ.symm i)).symm
  rw [hemb]
  conv_lhs => rw [← rename_summand σ n]
  exact MvPowerSeries.coeff_embDomain_rename σ.toEmbedding (summand n) p

/-- The antitone degree-`d` coefficient sequences of `summand (n + 1)`. -/
noncomputable def antitoneCoeffSeq (d : ℕ) (q : AntitoneDeg5 d) : ℕ → ℚ :=
  fun n => MvPowerSeries.coeff q.1 (summand (n + 1))

lemma coefficientSpace_eq_span_antitone (d : ℕ) :
    coefficientSpace d = Submodule.span ℚ (Set.range (antitoneCoeffSeq d)) := by
  unfold coefficientSpace
  congr 1
  ext f
  constructor
  · rintro ⟨p, hdeg, rfl⟩
    let σ : Equiv.Perm (Fin 5) := Tuple.sort (p : Fin 5 → ℕ)
    let τ : Equiv.Perm (Fin 5) := (Fin.revPerm.trans σ).symm
    have hanti : Antitone (p.equivMapDomain τ) := by
      intro i j hij
      simp only [Finsupp.equivMapDomain_apply, τ, Equiv.symm_symm, Equiv.trans_apply,
        Fin.revPerm_apply]
      have hmono : Monotone (fun k : Fin 5 => p (σ k)) := Tuple.monotone_sort (p : Fin 5 → ℕ)
      exact hmono (Fin.rev_le_rev.mpr hij)
    have hdeg' : (p.equivMapDomain τ).degree = d := by
      rw [← hdeg, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      simp only [Finsupp.equivMapDomain_apply]
      exact Equiv.sum_comp τ.symm (fun i => p i)
    refine ⟨⟨p.equivMapDomain τ, hdeg', hanti⟩, ?_⟩
    funext n
    exact coeff_equivMapDomain_summand τ p (n + 1)
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, q.2.1, rfl⟩

/-! ## Part 3: Shift automorphism on `RatFunc ℚ`, pole-shift obstruction, and Additive Ostrowski -/

/-- Polynomial shift `p(X) ↦ p(X + 1)`. -/
noncomputable def polyShift : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.compRingHom (Polynomial.X + 1)

/-- Inverse polynomial shift `p(X) ↦ p(X - 1)`. -/
noncomputable def polyUnshift : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.compRingHom (Polynomial.X - 1)

lemma polyUnshift_polyShift (p : Polynomial ℚ) : polyUnshift (polyShift p) = p := by
  simp only [polyUnshift, polyShift, Polynomial.coe_compRingHom, Polynomial.comp_assoc]
  have h : (Polynomial.X + 1 : Polynomial ℚ).comp (Polynomial.X - 1) = Polynomial.X := by
    simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
  rw [h, Polynomial.comp_X]

lemma polyShift_injective : Function.Injective polyShift :=
  Function.LeftInverse.injective polyUnshift_polyShift

/-- Shift endomorphism `f(X) ↦ f(X + 1)` on `RatFunc ℚ`. -/
noncomputable def ratShift : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.liftRingHom ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp polyShift) <| by
    intro p hp
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply] at hp ⊢
    exact RatFunc.algebraMap_ne_zero fun h => hp (polyShift_injective (by simpa using h))

lemma ratShift_algebraMap (p : Polynomial ℚ) :
    ratShift (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.comp (Polynomial.X + 1)) := by
  unfold ratShift
  rw [RatFunc.liftRingHom_algebraMap]
  rfl

lemma ratShift_C (c : ℚ) : ratShift (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, ratShift_algebraMap, Polynomial.C_comp, RatFunc.algebraMap_C]

lemma ratShift_X : ratShift (RatFunc.X : RatFunc ℚ) = RatFunc.X + 1 := by
  rw [← RatFunc.algebraMap_X, ratShift_algebraMap, Polynomial.X_comp, map_add, map_one,
    RatFunc.algebraMap_X]

/-- Embedding `ℚ[X] →+* ℂ[X]`. -/
noncomputable def toC : Polynomial ℚ →+* Polynomial ℂ :=
  Polynomial.mapRingHom (algebraMap ℚ ℂ)

lemma toC_eval_comp_add_one (p : Polynomial ℚ) (z : ℂ) :
    (toC (p.comp (Polynomial.X + 1))).eval z = (toC p).eval (z + 1) := by
  simp only [toC, Polynomial.coe_mapRingHom, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]

lemma toC_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) : toC p ≠ 0 := by
  simp only [toC, Polynomial.coe_mapRingHom]
  exact Polynomial.map_ne_zero hp

lemma toC_roots_nonempty {p : Polynomial ℚ} (hp : 0 < p.natDegree) :
    (toC p).roots.toFinset.Nonempty := by
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  have hdeg : (toC p).degree ≠ 0 := by
    have hnat : (toC p).natDegree = p.natDegree := Polynomial.natDegree_map (algebraMap ℚ ℂ)
    rw [Polynomial.degree_eq_natDegree (toC_ne_zero hp0), hnat]
    exact_mod_cast (ne_of_gt hp)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (toC p) hdeg
  refine ⟨z, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (toC_ne_zero hp0)]
  exact hz

lemma toC_eval_ne_zero_of_isCoprime {A B : Polynomial ℚ} (hcop : IsCoprime A B) {z : ℂ}
    (hB : (toC B).eval z = 0) : (toC A).eval z ≠ 0 := by
  intro hA
  rcases hcop with ⟨u, v, huv⟩
  have h1 := congr_arg (fun q => (toC q).eval z) huv
  simp only [map_add, map_mul, map_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_one, hA, hB, mul_zero, add_zero] at h1
  exact zero_ne_one h1

/-- Any `RatFunc ℚ` fixed by `ratShift` is a constant `RatFunc.C c`. -/
lemma ratShift_fixed {f : RatFunc ℚ} (hf : ratShift f = f) : ∃ c : ℚ, f = RatFunc.C c := by
  set A := f.num
  set B := f.denom
  have hB0 : B ≠ 0 := f.denom_ne_zero
  have hcop : IsCoprime A B := f.isCoprime_num_denom
  have hshiftB0 : B.comp (Polynomial.X + 1) ≠ 0 :=
    fun h => hB0 (polyShift_injective (by simpa [polyShift] using h))
  have hdiv : algebraMap (Polynomial ℚ) (RatFunc ℚ) (A.comp (Polynomial.X + 1)) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (B.comp (Polynomial.X + 1)) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) A / algebraMap (Polynomial ℚ) (RatFunc ℚ) B := by
    have h1 := hf
    rw [← f.num_div_denom, map_div₀, ratShift_algebraMap, ratShift_algebraMap] at h1
    exact h1
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hshiftB0) (RatFunc.algebraMap_ne_zero hB0),
    ← map_mul, ← map_mul] at hdiv
  have hpoly : A.comp (Polynomial.X + 1) * B = A * B.comp (Polynomial.X + 1) :=
    RatFunc.algebraMap_injective ℚ hdiv
  have hBdeg : B.natDegree = 0 := by
    by_contra hpos
    have hne := toC_roots_nonempty (Nat.pos_of_ne_zero hpos)
    obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image _ Complex.re hne
    have hBz₀ : (toC B).eval z₀ = 0 := by
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots (toC_ne_zero hB0)] at hz₀
    have hAz₀ : (toC A).eval z₀ ≠ 0 := toC_eval_ne_zero_of_isCoprime hcop hBz₀
    have hBz1 : (toC B).eval (z₀ + 1) ≠ 0 := by
      intro h0
      have hmem : z₀ + 1 ∈ (toC B).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (toC_ne_zero hB0)]
        exact h0
      have hle := hmax (z₀ + 1) hmem
      simp only [Complex.add_re, Complex.one_re] at hle
      linarith
    have hev := congr_arg (fun q => (toC q).eval z₀) hpoly
    simp only [map_mul, Polynomial.eval_mul, toC_eval_comp_add_one, hBz₀, mul_zero] at hev
    exact mul_ne_zero hAz₀ hBz1 hev.symm
  have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero f.monic_denom hBdeg
  rw [hB1, Polynomial.one_comp, mul_one, mul_one] at hpoly
  have hAdeg : A.natDegree = 0 := by
    by_contra hpos
    have hA0 : A ≠ 0 := by
      intro h
      simp [h] at hpos
    have hne := toC_roots_nonempty (Nat.pos_of_ne_zero hpos)
    obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_max_image _ Complex.re hne
    have hAz₀ : (toC A).eval z₀ = 0 := by
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots (toC_ne_zero hA0)] at hz₀
    have hAz1 : (toC A).eval (z₀ + 1) = 0 := by
      have hev := congr_arg (fun q => (toC q).eval z₀) hpoly
      rw [toC_eval_comp_add_one] at hev
      exact hev.trans hAz₀
    have hmem : z₀ + 1 ∈ (toC A).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (toC_ne_zero hA0)]
      exact hAz1
    have hle := hmax (z₀ + 1) hmem
    simp only [Complex.add_re, Complex.one_re] at hle
    linarith
  refine ⟨A.coeff 0, ?_⟩
  rw [← f.num_div_denom]
  change algebraMap (Polynomial ℚ) (RatFunc ℚ) A / algebraMap (Polynomial ℚ) (RatFunc ℚ) B = _
  rw [hB1, map_one, div_one, Polynomial.eq_C_of_natDegree_eq_zero hAdeg, RatFunc.algebraMap_C,
    Polynomial.coeff_C_zero]

/-- Pole-shift obstruction: no difference `ratShift g - g` can be a nontrivial linear
combination of `1/(X+1)^r` and `1/(2X+3)^r` (`1 ≤ r ≤ d`). -/
lemma pole_shift_obstruction {d : ℕ} {g : RatFunc ℚ} {a b : Fin d → ℚ}
    (h : ratShift g - g =
      (∑ i : Fin d, RatFunc.C (a i) / (RatFunc.X + 1) ^ (i.val + 1)) +
      (∑ j : Fin d, RatFunc.C (b j) / (2 * RatFunc.X + 3) ^ (j.val + 1))) :
    a = 0 ∧ b = 0 := by
  let p1 : Polynomial ℚ := Polynomial.X + 1
  let p2 : Polynomial ℚ := 2 * Polynomial.X + 3
  have hp1_ne : p1 ≠ 0 := by
    intro h0
    have := congr_arg (fun q => q.eval 0) h0
    simp [p1] at this
  have hp2_ne : p2 ≠ 0 := by
    intro h0
    have := congr_arg (fun q => q.eval 0) h0
    simp [p2] at this
  have hp1_alg : algebraMap (Polynomial ℚ) (RatFunc ℚ) p1 = RatFunc.X + 1 := by
    simp [p1, map_add, map_one, RatFunc.algebraMap_X]
  have hp2_alg : algebraMap (Polynomial ℚ) (RatFunc ℚ) p2 = 2 * RatFunc.X + 3 := by
    simp [p2, map_add, map_mul, map_ofNat, RatFunc.algebraMap_X]
  let Qa : Polynomial ℚ := ∑ i : Fin d, Polynomial.C (a i) * p1 ^ (d - (i.val + 1))
  let Qb : Polynomial ℚ := ∑ j : Fin d, Polynomial.C (b j) * p2 ^ (d - (j.val + 1))
  let R : Polynomial ℚ := Qa * p2 ^ d + Qb * p1 ^ d
  have hR_eq : (∑ i : Fin d, RatFunc.C (a i) / (RatFunc.X + 1) ^ (i.val + 1)) +
      (∑ j : Fin d, RatFunc.C (b j) / (2 * RatFunc.X + 3) ^ (j.val + 1)) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) R /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (p1 ^ d * p2 ^ d) := by
    have hp1d0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (p1 ^ d) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero d hp1_ne)
    have hp2d0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (p2 ^ d) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero d hp2_ne)
    have hQa : (∑ i : Fin d, RatFunc.C (a i) / (RatFunc.X + 1) ^ (i.val + 1)) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) Qa / algebraMap (Polynomial ℚ) (RatFunc ℚ) (p1 ^ d) := by
      simp only [Qa, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, RatFunc.algebraMap_C, map_pow, map_pow, hp1_alg]
      have hsplit : (RatFunc.X + 1 : RatFunc ℚ) ^ d =
          (RatFunc.X + 1) ^ (i.val + 1) * (RatFunc.X + 1) ^ (d - (i.val + 1)) := by
        rw [← pow_add, add_comm (i.val + 1), Nat.sub_add_cancel (Nat.succ_le_of_lt i.2)]
      rw [hsplit]
      have hne1 : (RatFunc.X + 1 : RatFunc ℚ) ^ (d - (i.val + 1)) ≠ 0 :=
        pow_ne_zero _ (by rw [← hp1_alg]; exact RatFunc.algebraMap_ne_zero hp1_ne)
      rw [mul_div_mul_right _ _ hne1]
    have hQb : (∑ j : Fin d, RatFunc.C (b j) / (2 * RatFunc.X + 3) ^ (j.val + 1)) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) Qb / algebraMap (Polynomial ℚ) (RatFunc ℚ) (p2 ^ d) := by
      simp only [Qb, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, RatFunc.algebraMap_C, map_pow, map_pow, hp2_alg]
      have hsplit : (2 * RatFunc.X + 3 : RatFunc ℚ) ^ d =
          (2 * RatFunc.X + 3) ^ (j.val + 1) * (2 * RatFunc.X + 3) ^ (d - (j.val + 1)) := by
        rw [← pow_add, add_comm (j.val + 1), Nat.sub_add_cancel (Nat.succ_le_of_lt j.2)]
      rw [hsplit]
      have hne2 : (2 * RatFunc.X + 3 : RatFunc ℚ) ^ (d - (j.val + 1)) ≠ 0 :=
        pow_ne_zero _ (by rw [← hp2_alg]; exact RatFunc.algebraMap_ne_zero hp2_ne)
      rw [mul_div_mul_right _ _ hne2]
    rw [hQa, hQb, div_add_div _ _ hp1d0 hp2d0]
    simp only [R, map_add, map_mul]
    ring
  set A := g.num
  set B := g.denom
  have hB0 : B ≠ 0 := g.denom_ne_zero
  have hcop : IsCoprime A B := g.isCoprime_num_denom
  have hshiftB0 : B.comp (Polynomial.X + 1) ≠ 0 :=
    fun h0 => hB0 (polyShift_injective (by simpa [polyShift] using h0))
  have hrat : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (A.comp (Polynomial.X + 1) * B -
        A * B.comp (Polynomial.X + 1))) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (B.comp (Polynomial.X + 1) * B) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) R /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (p1 ^ d * p2 ^ d) := by
    rw [← hR_eq, ← h]
    have hshift_g : ratShift g =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (A.comp (Polynomial.X + 1)) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (B.comp (Polynomial.X + 1)) := by
      conv_lhs => rw [← g.num_div_denom]
      rw [map_div₀, ratShift_algebraMap, ratShift_algebraMap]
    rw [hshift_g]
    conv_rhs => arg 2; rw [← g.num_div_denom]
    rw [div_sub_div _ _ (RatFunc.algebraMap_ne_zero hshiftB0) (RatFunc.algebraMap_ne_zero hB0)]
    simp only [map_sub, map_mul]
    ring
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (mul_ne_zero hshiftB0 hB0))
      (RatFunc.algebraMap_ne_zero (mul_ne_zero (pow_ne_zero d hp1_ne) (pow_ne_zero d hp2_ne))),
    ← map_mul, ← map_mul] at hrat
  have hpoly : (A.comp (Polynomial.X + 1) * B - A * B.comp (Polynomial.X + 1)) * (p1 ^ d * p2 ^ d) =
      R * (B.comp (Polynomial.X + 1) * B) :=
    RatFunc.algebraMap_injective ℚ hrat
  -- Step A: B must be constant (= 1) by comparing max and min real parts of complex roots of B
  have hBdeg : B.natDegree = 0 := by
    by_contra hpos
    have hne := toC_roots_nonempty (Nat.pos_of_ne_zero hpos)
    obtain ⟨z_max, hz_max, hmax⟩ := Finset.exists_max_image _ Complex.re hne
    obtain ⟨z_min, hz_min, hmin⟩ := Finset.exists_min_image _ Complex.re hne
    have hBzmax : (toC B).eval z_max = 0 := by
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots (toC_ne_zero hB0)] at hz_max
    have hBzmin : (toC B).eval z_min = 0 := by
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots (toC_ne_zero hB0)] at hz_min
    have hAzmax : (toC A).eval z_max ≠ 0 := toC_eval_ne_zero_of_isCoprime hcop hBzmax
    have hAzmin : (toC A).eval z_min ≠ 0 := toC_eval_ne_zero_of_isCoprime hcop hBzmin
    have hBzmax1 : (toC B).eval (z_max + 1) ≠ 0 := by
      intro h0
      have hmem : z_max + 1 ∈ (toC B).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (toC_ne_zero hB0)]
        exact h0
      have hle := hmax (z_max + 1) hmem
      simp only [Complex.add_re, Complex.one_re] at hle
      linarith
    have hBzmin1 : (toC B).eval (z_min - 1) ≠ 0 := by
      intro h0
      have hmem : z_min - 1 ∈ (toC B).roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (toC_ne_zero hB0)]
        exact h0
      have hle := hmin (z_min - 1) hmem
      simp only [Complex.sub_re, Complex.one_re] at hle
      linarith
    have hre_max : z_max.re ≤ -1 := by
      have hev := congr_arg (fun q => (toC q).eval z_max) hpoly
      simp only [map_mul, map_sub, map_pow, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, toC_eval_comp_add_one, hBzmax, mul_zero, zero_sub] at hev
      have hfac : (toC p1).eval z_max ^ d * (toC p2).eval z_max ^ d = 0 := by
        rcases mul_eq_zero.mp hev with h1 | h2
        · exfalso
          exact neg_ne_zero.mpr (mul_ne_zero hAzmax hBzmax1) h1
        · exact h2
      have hp12 : z_max + 1 = 0 ∨ 2 * z_max + 3 = 0 := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left
          have h0 := eq_zero_of_pow_eq_zero h1
          simpa [p1, toC] using h0
        · right
          have h0 := eq_zero_of_pow_eq_zero h2
          simpa [p2, toC] using h0
      rcases hp12 with h1 | h2
      · have := congr_arg Complex.re h1
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
        linarith
      · have := congr_arg Complex.re h2
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, Complex.zero_re] at this
        linarith
    have hre_min : (-1 / 2 : ℝ) ≤ z_min.re := by
      have hev := congr_arg (fun q => (toC q).eval (z_min - 1)) hpoly
      simp only [map_mul, map_sub, map_pow, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, toC_eval_comp_add_one, sub_add_cancel, hBzmin, mul_zero,
        zero_mul, sub_zero] at hev
      have hfac : (toC p1).eval (z_min - 1) ^ d * (toC p2).eval (z_min - 1) ^ d = 0 := by
        rcases mul_eq_zero.mp hev with h1 | h2
        · exfalso
          exact mul_ne_zero hAzmin hBzmin1 h1
        · exact h2
      have hp12 : z_min = 0 ∨ 2 * z_min + 1 = 0 := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left
          have h0 := eq_zero_of_pow_eq_zero h1
          simpa [p1, toC, sub_add_cancel] using h0
        · right
          have h0 := eq_zero_of_pow_eq_zero h2
          simp only [p2, toC, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_ofNat, Polynomial.eval_X] at h0
          linear_combination h0
      rcases hp12 with h1 | h2
      · have := congr_arg Complex.re h1
        simp only [Complex.zero_re] at this
        linarith
      · have := congr_arg Complex.re h2
        simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, Complex.one_re, Complex.zero_re] at this
        linarith
    have hle : z_min.re ≤ z_max.re := hmin z_max hz_max
    linarith
  -- Step B: B = 1, so p1^d ∣ R and p2^d ∣ R; coprimality + degree bound forces Qa = Qb = 0
  have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero g.monic_denom hBdeg
  simp only [hB1, Polynomial.one_comp, mul_one] at hpoly
  have hcop12 : IsCoprime p1 p2 := ⟨-2, 1, by simp [p1, p2]; ring⟩
  have hcop_pow : IsCoprime (p1 ^ d) (p2 ^ d) := (hcop12.pow_left).pow_right
  have hp1_deg : p1.natDegree = 1 := by
    simp only [p1]
    exact Polynomial.natDegree_X_add_C 1
  have hp2_deg : p2.natDegree = 1 := by
    simp only [p2]
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    have hdeg2X : ((2 : Polynomial ℚ) * Polynomial.X).natDegree = 1 := by
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.natDegree_C_mul h2,
        Polynomial.natDegree_X]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg2X
    · rw [hdeg2X, Polynomial.natDegree_ofNat]; omega
  have hp1d_deg : (p1 ^ d).natDegree = d := by
    rw [Polynomial.natDegree_pow, hp1_deg, mul_one]
  have hp2d_deg : (p2 ^ d).natDegree = d := by
    rw [Polynomial.natDegree_pow, hp2_deg, mul_one]
  have hdvd1 : p1 ^ d ∣ Qa := by
    have h1 : p1 ^ d ∣ R := ⟨(A.comp (Polynomial.X + 1) - A) * p2 ^ d, by rw [← hpoly]; ring⟩
    have h2 : p1 ^ d ∣ Qa * p2 ^ d := by
      have hsub : Qa * p2 ^ d = R - Qb * p1 ^ d := by simp [R]
      rw [hsub]
      exact dvd_sub h1 (dvd_mul_left _ _)
    exact hcop_pow.dvd_of_dvd_mul_right h2
  have hdvd2 : p2 ^ d ∣ Qb := by
    have h1 : p2 ^ d ∣ R := ⟨(A.comp (Polynomial.X + 1) - A) * p1 ^ d, by rw [← hpoly]; ring⟩
    have h2 : p2 ^ d ∣ Qb * p1 ^ d := by
      have hsub : Qb * p1 ^ d = R - Qa * p2 ^ d := by simp [R]
      rw [hsub]
      exact dvd_sub h1 (dvd_mul_left _ _)
    exact hcop_pow.symm.dvd_of_dvd_mul_right h2
  have hQa0 : Qa = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd1 hne
    rw [hp1d_deg] at hle
    have hlt : Qa.natDegree < d := by
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · exfalso; exact hne (by simp [Qa])
        · exact hpos
      have hle_pred : Qa.natDegree ≤ d - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        calc (Polynomial.C (a i) * p1 ^ (d - (i.val + 1))).natDegree
            ≤ (Polynomial.C (a i)).natDegree + (p1 ^ (d - (i.val + 1))).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + (d - (i.val + 1)) * 1 := by
              rw [Polynomial.natDegree_C, Polynomial.natDegree_pow, hp1_deg]
          _ ≤ d - 1 := by omega
      omega
    omega
  have hQb0 : Qb = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd2 hne
    rw [hp2d_deg] at hle
    have hlt : Qb.natDegree < d := by
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · exfalso; exact hne (by simp [Qb])
        · exact hpos
      have hle_pred : Qb.natDegree ≤ d - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        calc (Polynomial.C (b j) * p2 ^ (d - (j.val + 1))).natDegree
            ≤ (Polynomial.C (b j)).natDegree + (p2 ^ (d - (j.val + 1))).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + (d - (j.val + 1)) * 1 := by
              rw [Polynomial.natDegree_C, Polynomial.natDegree_pow, hp2_deg]
          _ ≤ d - 1 := by omega
      omega
    omega
  constructor
  · ext i
    have hcomp := congr_arg (fun q => (q.comp (Polynomial.X - 1)).coeff (d - (i.val + 1))) hQa0
    have hp1c : p1.comp (Polynomial.X - 1) = Polynomial.X := by
      simp [p1, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
    simp only [Qa, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, hp1c, Polynomial.zero_comp, Polynomial.coeff_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcomp
    rw [Finset.sum_eq_single i] at hcomp
    · simpa using hcomp
    · intro k _ hki
      have hne : d - (i.val + 1) ≠ d - (k.val + 1) := by
        intro heq
        apply hki
        ext
        omega
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · ext j
    let s : Polynomial ℚ := Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 3)
    have hcomp := congr_arg (fun q => (q.comp s).coeff (d - (j.val + 1))) hQb0
    have hp2c : p2.comp s = Polynomial.X := by
      simp only [p2, s, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
        Polynomial.X_comp]
      have h2 : (2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
        rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, ← map_mul]
        norm_num
      calc (2 : Polynomial ℚ) * (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 3)) + 3
          = ((2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ)) * (Polynomial.X - 3) + 3 := by ring
        _ = 1 * (Polynomial.X - 3) + 3 := by rw [h2]
        _ = Polynomial.X := by ring
    simp only [Qb, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, hp2c, Polynomial.zero_comp, Polynomial.coeff_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcomp
    rw [Finset.sum_eq_single j] at hcomp
    · simpa using hcomp
    · intro k _ hkj
      have hne : d - (j.val + 1) ≠ d - (k.val + 1) := by
        intro heq
        apply hkj
        ext
        omega
      simp [hne]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- Evaluation of a rational function `f : RatFunc ℚ` at a natural number `n`. -/
noncomputable def evalRatFunc (f : RatFunc ℚ) (n : ℕ) : ℚ :=
  f.num.eval (n : ℚ) / f.denom.eval (n : ℚ)

lemma evalRatFunc_div {f : RatFunc ℚ} {p q : Polynomial ℚ}
    (hf : f = algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) q)
    {n : ℕ} (hq : q.eval (n : ℚ) ≠ 0) :
    f.denom.eval (n : ℚ) ≠ 0 ∧ evalRatFunc f n = p.eval (n : ℚ) / q.eval (n : ℚ) := by
  have hdvd : f.denom ∣ q := by
    rw [hf]
    exact RatFunc.denom_div_dvd p q
  have hden_ne : f.denom.eval (n : ℚ) ≠ 0 := by
    rcases hdvd with ⟨r, hr⟩
    intro h0
    apply hq
    rw [hr, Polynomial.eval_mul, h0, zero_mul]
  refine ⟨hden_ne, ?_⟩
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  have hmul : algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * q) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p * f.denom) := by
    rw [map_mul, map_mul]
    have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.num /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) q := by
      rw [f.num_div_denom, hf]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero hq0)).mp h1
  have hpoly : f.num * q = p * f.denom := RatFunc.algebraMap_injective ℚ hmul
  have hev := congr_arg (fun r => r.eval (n : ℚ)) hpoly
  simp only [Polynomial.eval_mul] at hev
  unfold evalRatFunc
  exact (div_eq_div_iff hden_ne hq).mpr hev

lemma evalRatFunc_zero (n : ℕ) : evalRatFunc 0 n = 0 := by
  simp [evalRatFunc, RatFunc.num_zero, RatFunc.denom_zero]

lemma evalRatFunc_one (n : ℕ) : evalRatFunc 1 n = 1 := by
  simp [evalRatFunc, RatFunc.num_one, RatFunc.denom_one]

lemma evalRatFunc_C (c : ℚ) (n : ℕ) : evalRatFunc (RatFunc.C c) n = c := by
  rw [evalRatFunc, RatFunc.num_C, RatFunc.denom_C, Polynomial.eval_C, Polynomial.eval_one, div_one]

lemma evalRatFunc_X (n : ℕ) : evalRatFunc RatFunc.X n = (n : ℚ) := by
  simp [evalRatFunc, RatFunc.num_X, RatFunc.denom_X]

lemma evalRatFunc_add {f g : RatFunc ℚ} {n : ℕ}
    (hf : f.denom.eval (n : ℚ) ≠ 0) (hg : g.denom.eval (n : ℚ) ≠ 0) :
    (f + g).denom.eval (n : ℚ) ≠ 0 ∧
      evalRatFunc (f + g) n = evalRatFunc f n + evalRatFunc g n := by
  have hfg : f + g = algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * g.denom + g.num * f.denom) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => arg 1; rw [← f.num_div_denom]
    conv_lhs => arg 2; rw [← g.num_div_denom]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero g.denom_ne_zero)]
    simp only [map_add, map_mul]
    ring
  have hq : (f.denom * g.denom).eval (n : ℚ) ≠ 0 := by
    rw [Polynomial.eval_mul]
    exact mul_ne_zero hf hg
  obtain ⟨hden, hev⟩ := evalRatFunc_div hfg hq
  refine ⟨hden, ?_⟩
  rw [hev]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, evalRatFunc]
  rw [div_add_div _ _ hf hg]
  ring

lemma evalRatFunc_neg {f : RatFunc ℚ} {n : ℕ} (hf : f.denom.eval (n : ℚ) ≠ 0) :
    (-f).denom.eval (n : ℚ) ≠ 0 ∧ evalRatFunc (-f) n = -evalRatFunc f n := by
  have hneg : -f = algebraMap (Polynomial ℚ) (RatFunc ℚ) (-f.num) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom := by
    conv_lhs => arg 1; rw [← f.num_div_denom]
    rw [map_neg, neg_div]
  obtain ⟨hden, hev⟩ := evalRatFunc_div hneg hf
  refine ⟨hden, ?_⟩
  rw [hev, Polynomial.eval_neg, neg_div]
  rfl

lemma evalRatFunc_mul {f g : RatFunc ℚ} {n : ℕ}
    (hf : f.denom.eval (n : ℚ) ≠ 0) (hg : g.denom.eval (n : ℚ) ≠ 0) :
    (f * g).denom.eval (n : ℚ) ≠ 0 ∧
      evalRatFunc (f * g) n = evalRatFunc f n * evalRatFunc g n := by
  have hfg : f * g = algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * g.num) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => arg 1; rw [← f.num_div_denom]
    conv_lhs => arg 2; rw [← g.num_div_denom]
    rw [div_mul_div_comm, map_mul, map_mul]
  have hq : (f.denom * g.denom).eval (n : ℚ) ≠ 0 := by
    rw [Polynomial.eval_mul]
    exact mul_ne_zero hf hg
  obtain ⟨hden, hev⟩ := evalRatFunc_div hfg hq
  refine ⟨hden, ?_⟩
  rw [hev]
  simp only [Polynomial.eval_mul, evalRatFunc, mul_div_mul_comm]

lemma evalRatFunc_ratShift {f : RatFunc ℚ} {n : ℕ}
    (hf : f.denom.eval ((n + 1 : ℕ) : ℚ) ≠ 0) :
    (ratShift f).denom.eval (n : ℚ) ≠ 0 ∧
      evalRatFunc (ratShift f) n = evalRatFunc f (n + 1) := by
  have hs : ratShift f =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num.comp (Polynomial.X + 1)) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.denom.comp (Polynomial.X + 1)) := by
    conv_lhs => rw [← f.num_div_denom]
    rw [map_div₀, ratShift_algebraMap, ratShift_algebraMap]
  have hq : (f.denom.comp (Polynomial.X + 1)).eval (n : ℚ) ≠ 0 := by
    simpa [Polynomial.eval_comp, Nat.cast_add, Nat.cast_one] using hf
  obtain ⟨hden, hev⟩ := evalRatFunc_div hs hq
  refine ⟨hden, ?_⟩
  rw [hev]
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    evalRatFunc, Nat.cast_add, Nat.cast_one]

lemma poly_eventually_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, p.eval (n : ℚ) ≠ 0 := by
  have hfin : {n : ℕ | p.eval (n : ℚ) = 0}.Finite := by
    have hsub : {n : ℕ | p.eval (n : ℚ) = 0} ⊆
        (Nat.cast : ℕ → ℚ) ⁻¹' (p.roots.toFinset : Set ℚ) := by
      intro n hn
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact hn
    exact ((p.roots.toFinset.finite_toSet).preimage Nat.cast_injective.injOn).subset hsub
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun n hn h0 => ?_⟩
  have hle : n ≤ M := hM h0
  omega

/-- Harmonic and odd-harmonic sequences `H_n^{(r)}` (`k < d`) and `O_r(n)` (`k ≥ d`). -/
def harmSeq (d : ℕ) (k : Fin (2 * d)) (n : ℕ) : ℚ :=
  if k.val < d then
    ∑ m ∈ Finset.range n, (1 : ℚ) / (m + 1 : ℚ) ^ (k.val + 1)
  else
    ∑ m ∈ Finset.range (n + 1), (1 : ℚ) / (2 * m + 1 : ℚ) ^ (k.val - d + 1)

/-- Rational shift increment `harmSeq d k (n + 1) - harmSeq d k n`. -/
noncomputable def shiftStep (d : ℕ) (k : Fin (2 * d)) : RatFunc ℚ :=
  if k.val < d then
    1 / (RatFunc.X + 1) ^ (k.val + 1)
  else
    1 / (2 * RatFunc.X + 3) ^ (k.val - d + 1)

lemma shiftStep_noPole (d : ℕ) (k : Fin (2 * d)) (n : ℕ) :
    (shiftStep d k).denom.eval (n : ℚ) ≠ 0 ∧
      evalRatFunc (shiftStep d k) n = harmSeq d k (n + 1) - harmSeq d k n := by
  unfold shiftStep harmSeq
  split_ifs with hk
  · have hpow : (1 : RatFunc ℚ) / (RatFunc.X + 1) ^ (k.val + 1) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((Polynomial.X + 1) ^ (k.val + 1)) := by
      simp [map_pow, map_add, map_one, RatFunc.algebraMap_X]
    have hq : ((Polynomial.X + 1 : Polynomial ℚ) ^ (k.val + 1)).eval (n : ℚ) ≠ 0 := by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      positivity
    obtain ⟨hden, hev⟩ := evalRatFunc_div hpow hq
    refine ⟨hden, ?_⟩
    rw [hev, Finset.sum_range_succ, add_sub_cancel_left]
    simp
  · have hpow : (1 : RatFunc ℚ) / (2 * RatFunc.X + 3) ^ (k.val - d + 1) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((2 * Polynomial.X + 3) ^ (k.val - d + 1)) := by
      simp [map_pow, map_add, map_mul, map_ofNat, RatFunc.algebraMap_X]
    have hq : ((2 * Polynomial.X + 3 : Polynomial ℚ) ^ (k.val - d + 1)).eval (n : ℚ) ≠ 0 := by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      positivity
    obtain ⟨hden, hev⟩ := evalRatFunc_div hpow hq
    refine ⟨hden, ?_⟩
    rw [hev, Finset.sum_range_succ, add_sub_cancel_left]
    simp only [Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Nat.cast_add, Nat.cast_one]
    ring

/-- Shift operator on `MvPolynomial (Fin (2 * d)) (RatFunc ℚ)`:
`n ↦ n + 1`, `X k ↦ X k + shiftStep d k`. -/
noncomputable def shiftPoly (d : ℕ) :
    MvPolynomial (Fin (2 * d)) (RatFunc ℚ) →+* MvPolynomial (Fin (2 * d)) (RatFunc ℚ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp ratShift)
    (fun k => MvPolynomial.X k + MvPolynomial.C (shiftStep d k))

/-- Subring of `RatFunc ℚ` consisting of functions regular at `n`. -/
def NoPoleSubring (n : ℕ) : Subring (RatFunc ℚ) where
  carrier := { f | f.denom.eval (n : ℚ) ≠ 0 }
  mul_mem' hf hg := (evalRatFunc_mul hf hg).1
  one_mem' := by simp [RatFunc.denom_one]
  add_mem' hf hg := (evalRatFunc_add hf hg).1
  zero_mem' := by simp [RatFunc.denom_zero]
  neg_mem' hf := (evalRatFunc_neg hf).1

/-- Evaluation at `n` as a genuine `RingHom` on `NoPoleSubring n`. -/
noncomputable def evalNoPole (n : ℕ) : NoPoleSubring n →+* ℚ where
  toFun f := evalRatFunc f.1 n
  map_one' := evalRatFunc_one n
  map_mul' f g := (evalRatFunc_mul f.2 g.2).2
  map_zero' := evalRatFunc_zero n
  map_add' f g := (evalRatFunc_add f.2 g.2).2

/-- Evaluation of `P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ)` at `(n, harmSeq d · n)`. -/
noncomputable def evalPolyAt (d : ℕ) (P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ)) (n : ℕ) : ℚ :=
  ∑ m ∈ P.support, evalRatFunc (P.coeff m) n * ∏ k : Fin (2 * d), harmSeq d k n ^ m k

lemma evalPolyAt_eq_of_lift (d n : ℕ) (P : MvPolynomial (Fin (2 * d)) (NoPoleSubring n)) :
    evalPolyAt d (MvPolynomial.map (NoPoleSubring n).subtype P) n =
      MvPolynomial.eval₂ (evalNoPole n) (fun k => harmSeq d k n) P := by
  unfold evalPolyAt
  rw [MvPolynomial.eval₂_eq']
  have hsup : (MvPolynomial.map (NoPoleSubring n).subtype P).support = P.support := by
    ext m
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, Subring.coe_subtype]
    exact ⟨fun h h0 => h (by simp [h0]), fun h h0 => h (Subtype.ext h0)⟩
  rw [hsup]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_map]
  rfl

lemma exists_lift_noPole (d : ℕ) (P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ)) (n : ℕ)
    (h : ∀ m ∈ P.support, (P.coeff m).denom.eval (n : ℚ) ≠ 0) :
    ∃ P' : MvPolynomial (Fin (2 * d)) (NoPoleSubring n),
      MvPolynomial.map (NoPoleSubring n).subtype P' = P := by
  classical
  refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m
      (⟨P.coeff m, if hm : m ∈ P.support then h m hm else by
        simp [MvPolynomial.notMem_support_iff.mp hm]⟩ : NoPoleSubring n), ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.map_monomial]
  rfl

lemma poly_eventually_noPole (d : ℕ) (P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ∈ P.support, (P.coeff m).denom.eval (n : ℚ) ≠ 0 := by
  classical
  have h : ∀ m ∈ P.support, ∃ N : ℕ, ∀ n ≥ N, (P.coeff m).denom.eval (n : ℚ) ≠ 0 :=
    fun m _ => poly_eventually_ne_zero (P.coeff m).denom_ne_zero
  choose f hf using h
  refine ⟨P.support.attach.sup (fun m => f m.1 m.2), fun n hn m hm => ?_⟩
  apply hf m hm
  exact le_trans (Finset.le_sup (f := fun m : {x // x ∈ P.support} => f m.1 m.2)
    (Finset.mem_attach _ ⟨m, hm⟩)) hn

lemma evalPolyAt_eventually_C_mul (d : ℕ) (c : RatFunc ℚ)
    (P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ)) :
    ∃ N : ℕ, ∀ n ≥ N, evalPolyAt d (MvPolynomial.C c * P) n =
      evalRatFunc c n * evalPolyAt d P n := by
  obtain ⟨N1, hN1⟩ := poly_eventually_ne_zero c.denom_ne_zero
  obtain ⟨N2, hN2⟩ := poly_eventually_noPole d P
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hc : c.denom.eval (n : ℚ) ≠ 0 := hN1 n (le_trans (le_max_left _ _) hn)
  obtain ⟨P', rfl⟩ := exists_lift_noPole d P n (hN2 n (le_trans (le_max_right _ _) hn))
  let c' : NoPoleSubring n := ⟨c, hc⟩
  have hmap : MvPolynomial.C c * MvPolynomial.map (NoPoleSubring n).subtype P' =
      MvPolynomial.map (NoPoleSubring n).subtype (MvPolynomial.C c' * P') := by
    simp [map_mul, MvPolynomial.map_C, c']
  rw [hmap, evalPolyAt_eq_of_lift, evalPolyAt_eq_of_lift, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C]
  rfl

lemma evalPolyAt_eventually_shift_sub (d : ℕ) (P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ)) :
    ∃ N : ℕ, ∀ n ≥ N,
      evalPolyAt d (shiftPoly d P - P) n = evalPolyAt d P (n + 1) - evalPolyAt d P n := by
  obtain ⟨N, hN⟩ := poly_eventually_noPole d P
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : n + 1 ≥ N := le_trans hn (Nat.le_succ n)
  obtain ⟨Pn, hPn⟩ := exists_lift_noPole d P n (hN n hn)
  obtain ⟨Pn1, hPn1⟩ := exists_lift_noPole d P (n + 1) (hN (n + 1) hn1)
  -- Lift shiftPoly d P to NoPoleSubring n directly
  let shiftCoeff : NoPoleSubring (n + 1) →+* NoPoleSubring n :=
    { toFun := fun f => ⟨ratShift f.1, (evalRatFunc_ratShift f.2).1⟩
      map_one' := by ext; exact map_one ratShift
      map_mul' := fun f g => by ext; exact map_mul ratShift f.1 g.1
      map_zero' := by ext; exact map_zero ratShift
      map_add' := fun f g => by ext; exact map_add ratShift f.1 g.1 }
  let stepSub (k : Fin (2 * d)) : NoPoleSubring n := ⟨shiftStep d k, (shiftStep_noPole d k n).1⟩
  let Qlift : MvPolynomial (Fin (2 * d)) (NoPoleSubring n) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp shiftCoeff)
      (fun k => MvPolynomial.X k + MvPolynomial.C (stepSub k)) Pn1
  have hQmap : MvPolynomial.map (NoPoleSubring n).subtype Qlift = shiftPoly d P := by
    rw [← hPn1]
    suffices ∀ q : MvPolynomial (Fin (2 * d)) (NoPoleSubring (n + 1)),
        MvPolynomial.map (NoPoleSubring n).subtype
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp shiftCoeff)
            (fun k => MvPolynomial.X k + MvPolynomial.C (stepSub k)) q) =
        shiftPoly d (MvPolynomial.map (NoPoleSubring (n + 1)).subtype q) from this Pn1
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      change MvPolynomial.map (NoPoleSubring n).subtype
        (MvPolynomial.eval₂ (MvPolynomial.C.comp shiftCoeff) _ (MvPolynomial.C r)) =
        MvPolynomial.eval₂ (MvPolynomial.C.comp ratShift) _
          (MvPolynomial.map (NoPoleSubring (n + 1)).subtype (MvPolynomial.C r))
      simp [MvPolynomial.eval₂_C, shiftCoeff]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]
      congr 1
      change MvPolynomial.map (NoPoleSubring n).subtype
        (MvPolynomial.eval₂ _ _ (MvPolynomial.X k)) =
        MvPolynomial.eval₂ _ _ (MvPolynomial.map _ (MvPolynomial.X k))
      simp [MvPolynomial.eval₂_X, stepSub]
  have hsubmap : MvPolynomial.map (NoPoleSubring n).subtype (Qlift - Pn) = shiftPoly d P - P := by
    rw [map_sub, hQmap, hPn]
  rw [← hsubmap, evalPolyAt_eq_of_lift, MvPolynomial.eval₂_sub]
  have h1 : MvPolynomial.eval₂ (evalNoPole n) (fun k => harmSeq d k n) Pn = evalPolyAt d P n := by
    rw [← hPn, evalPolyAt_eq_of_lift]
  have h2 : MvPolynomial.eval₂ (evalNoPole n) (fun k => harmSeq d k n) Qlift =
      evalPolyAt d P (n + 1) := by
    rw [← hPn1, evalPolyAt_eq_of_lift]
    suffices ∀ q : MvPolynomial (Fin (2 * d)) (NoPoleSubring (n + 1)),
        MvPolynomial.eval₂ (evalNoPole n) (fun k => harmSeq d k n)
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp shiftCoeff)
            (fun k => MvPolynomial.X k + MvPolynomial.C (stepSub k)) q) =
        MvPolynomial.eval₂ (evalNoPole (n + 1)) (fun k => harmSeq d k (n + 1)) q from this Pn1
    intro q
    induction q using MvPolynomial.induction_on with
    | C r =>
      change MvPolynomial.eval₂ (evalNoPole n) (fun k => harmSeq d k n)
        (MvPolynomial.eval₂ (MvPolynomial.C.comp shiftCoeff) _ (MvPolynomial.C r)) =
        MvPolynomial.eval₂ (evalNoPole (n + 1)) (fun k => harmSeq d k (n + 1)) (MvPolynomial.C r)
      rw [MvPolynomial.eval₂_C, RingHom.comp_apply, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
      exact (evalRatFunc_ratShift r.2).2
    | add p q hp hq =>
      rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, hp]
      congr 1
      change MvPolynomial.eval₂ (evalNoPole n) (fun k => harmSeq d k n)
        (MvPolynomial.eval₂ (MvPolynomial.C.comp shiftCoeff)
          (fun k => MvPolynomial.X k + MvPolynomial.C (stepSub k)) (MvPolynomial.X k)) =
        MvPolynomial.eval₂ (evalNoPole (n + 1)) (fun k => harmSeq d k (n + 1)) (MvPolynomial.X k)
      rw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_add, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X]
      change harmSeq d k n + evalRatFunc (shiftStep d k) n = harmSeq d k (n + 1)
      rw [(shiftStep_noPole d k n).2]
      ring
  rw [h1, h2]

lemma monomial_mul_C_eq {σ R : Type*} [CommSemiring R] (s : σ →₀ ℕ) (a b : R) :
    MvPolynomial.monomial s a * MvPolynomial.C b = MvPolynomial.monomial s (a * b) := by
  rw [mul_comm, MvPolynomial.C_mul_monomial, mul_comm]

lemma mvpoly_prod_monomial {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (e : ι → (σ →₀ ℕ)) (c : ι → R) :
    (∏ i ∈ s, MvPolynomial.monomial (e i) (c i)) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul]

lemma finsupp_sum_eq_degree {ι : Type*} [Fintype ι] (m : ι →₀ ℕ) :
    (m.sum fun _ e => e) = m.degree := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.degree_eq_sum]

/-- Explicit coefficient formula for `shiftPoly d (monomial m c)`. -/
lemma coeff_shiftPoly_monomial (d : ℕ) (m μ : Fin (2 * d) →₀ ℕ) (c : RatFunc ℚ) :
    MvPolynomial.coeff μ (shiftPoly d (MvPolynomial.monomial m c)) =
      if ∀ k, μ k ≤ m k then
        ratShift c * ∏ k : Fin (2 * d),
          ((m k).choose (μ k) : RatFunc ℚ) * shiftStep d k ^ (m k - μ k)
      else 0 := by
  have hmon : shiftPoly d (MvPolynomial.monomial m c) =
      MvPolynomial.C (ratShift c) *
        ∏ k : Fin (2 * d), (MvPolynomial.X k + MvPolynomial.C (shiftStep d k)) ^ m k := by
    unfold shiftPoly
    rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
    simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon, MvPolynomial.coeff_C_mul]
  have hbin : ∀ k : Fin (2 * d),
      (MvPolynomial.X k + MvPolynomial.C (shiftStep d k)) ^ m k =
        ∑ j : Fin (m k + 1),
          MvPolynomial.monomial (Finsupp.single k j.val)
            (((m k).choose j.val : RatFunc ℚ) * shiftStep d k ^ (m k - j.val)) := by
    intro k
    rw [add_pow, Fin.sum_univ_eq_sum_range (f := fun j =>
      MvPolynomial.monomial (Finsupp.single k j)
        (((m k).choose j : RatFunc ℚ) * shiftStep d k ^ (m k - j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, ← map_pow]
    have hCmul : MvPolynomial.C (shiftStep d k ^ (m k - j)) *
        (((m k).choose j : ℕ) : MvPolynomial (Fin (2 * d)) (RatFunc ℚ)) =
        MvPolynomial.C (((m k).choose j : RatFunc ℚ) * shiftStep d k ^ (m k - j)) := by
      rw [← map_natCast MvPolynomial.C, ← map_mul]
      congr 1
      exact mul_comm _ _
    rw [mul_assoc, hCmul, monomial_mul_C_eq, one_mul]
  simp_rw [hbin]
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  have hprod_mon : ∀ f : (k : Fin (2 * d)) → Fin (m k + 1),
      (∏ k : Fin (2 * d), MvPolynomial.monomial (Finsupp.single k (f k).val)
        (((m k).choose (f k).val : RatFunc ℚ) * shiftStep d k ^ (m k - (f k).val))) =
      MvPolynomial.monomial (∑ k : Fin (2 * d), Finsupp.single k (f k).val)
        (∏ k : Fin (2 * d), (((m k).choose (f k).val : RatFunc ℚ) *
          shiftStep d k ^ (m k - (f k).val))) :=
    fun f => mvpoly_prod_monomial Finset.univ _ _
  simp_rw [hprod_mon, MvPolynomial.coeff_monomial]
  split_ifs with hle
  · let f₀ : (k : Fin (2 * d)) → Fin (m k + 1) := fun k => ⟨μ k, Nat.lt_succ_of_le (hle k)⟩
    rw [Finset.sum_eq_single f₀]
    · have hsum : (∑ k : Fin (2 * d), Finsupp.single k (f₀ k).val) = μ := by
        ext k
        simp [f₀]
      simp [hsum, f₀]
    · intro f _ hf
      have hne : (∑ k : Fin (2 * d), Finsupp.single k (f k).val) ≠ μ := by
        intro heq
        apply hf
        funext k
        ext
        have hk := congr_arg (fun g : Fin (2 * d) →₀ ℕ => g k) heq
        simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, f₀] using hk
      simp [hne]
    · intro hf₀
      exact absurd (Finset.mem_univ f₀) hf₀
  · rw [Finset.sum_eq_zero, mul_zero]
    intro f _
    have hne : (∑ k : Fin (2 * d), Finsupp.single k (f k).val) ≠ μ := by
      intro heq
      apply hle
      intro k
      have hk := congr_arg (fun g : Fin (2 * d) →₀ ℕ => g k) heq
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hk
      rw [← hk]
      exact Nat.lt_succ_iff.mp (f k).2
    simp [hne]

lemma coeff_shiftPoly_eq_zero_of_deg_gt (d : ℕ) (P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ))
    {μ : Fin (2 * d) →₀ ℕ} (hμ : P.totalDegree < μ.degree) :
    MvPolynomial.coeff μ (shiftPoly d P) = 0 := by
  conv_lhs => rw [P.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_shiftPoly_monomial]
  split_ifs with hle
  · exfalso
    have hdeg1 : μ.degree ≤ m.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum fun k _ => hle k
    have hdeg2 : m.degree ≤ P.totalDegree := by
      rw [MvPolynomial.totalDegree, ← finsupp_sum_eq_degree]
      exact Finset.le_sup (f := fun s : Fin (2 * d) →₀ ℕ => s.sum fun _ e => e) hm
    omega
  · rfl

lemma coeff_shiftPoly_top_deg (d : ℕ) (P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ))
    {μ : Fin (2 * d) →₀ ℕ} (hμ : μ.degree = P.totalDegree) :
    MvPolynomial.coeff μ (shiftPoly d P) = ratShift (P.coeff μ) := by
  conv_lhs => rw [P.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : μ ∈ P.support
  · rw [Finset.sum_eq_single μ]
    · rw [coeff_shiftPoly_monomial]
      simp
    · intro m hm hne
      rw [coeff_shiftPoly_monomial]
      split_ifs with hle
      · exfalso
        have hmdeg : m.degree ≤ P.totalDegree := by
          rw [MvPolynomial.totalDegree, ← finsupp_sum_eq_degree]
          exact Finset.le_sup (f := fun s : Fin (2 * d) →₀ ℕ => s.sum fun _ e => e) hm
        have hμ_le : μ.degree ≤ m.degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum fun k _ => hle k
        have heq_deg : μ.degree = m.degree := by omega
        apply hne
        ext k
        by_contra hlt
        have hlt' : μ k < m k := lt_of_le_of_ne (hle k) (Ne.symm hlt)
        have hstrict : ∑ j : Fin (2 * d), μ j < ∑ j : Fin (2 * d), m j :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨k, Finset.mem_univ k, hlt'⟩
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at heq_deg
        omega
      · rfl
    · intro h
      exact absurd hmem h
  · have hc0 : P.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hc0, map_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [coeff_shiftPoly_monomial]
    split_ifs with hle
    · exfalso
      have hmdeg : m.degree ≤ P.totalDegree := by
        rw [MvPolynomial.totalDegree, ← finsupp_sum_eq_degree]
        exact Finset.le_sup (f := fun s : Fin (2 * d) →₀ ℕ => s.sum fun _ e => e) hm
      have hμ_le : μ.degree ≤ m.degree := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        exact Finset.sum_le_sum fun k _ => hle k
      have heq_deg : μ.degree = m.degree := by omega
      have heq : m = μ := by
        ext k
        by_contra hne
        have hlt : μ k < m k := lt_of_le_of_ne (hle k) (Ne.symm hne)
        have hstrict : ∑ j : Fin (2 * d), μ j < ∑ j : Fin (2 * d), m j :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨k, Finset.mem_univ k, hlt⟩
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at heq_deg
        omega
      exact hmem (heq ▸ hm)
    · rfl

lemma coeff_shiftPoly_sub_one_deg (d : ℕ) (P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ))
    {μ : Fin (2 * d) →₀ ℕ} (hμ : μ.degree + 1 = P.totalDegree) :
    MvPolynomial.coeff μ (shiftPoly d P) =
      ratShift (P.coeff μ) +
        ∑ k : Fin (2 * d),
          ratShift (P.coeff (μ + Finsupp.single k 1)) *
            ((μ k + 1 : ℕ) : RatFunc ℚ) * shiftStep d k := by
  let S : Finset (Fin (2 * d) →₀ ℕ) :=
    insert μ (Finset.univ.image (fun k : Fin (2 * d) => μ + Finsupp.single k 1))
  have hPsum : P = ∑ m ∈ P.support ∪ S, MvPolynomial.monomial m (P.coeff m) := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_subset (Finset.subset_union_left : P.support ⊆ P.support ∪ S) fun m _ hm => ?_
    simp [MvPolynomial.notMem_support_iff.mp hm]
  conv_lhs => rw [hPsum, map_sum, MvPolynomial.coeff_sum]
  rw [← Finset.sum_subset (Finset.subset_union_right : S ⊆ P.support ∪ S)]
  · have hμ_notMem : μ ∉ Finset.univ.image (fun k : Fin (2 * d) => μ + Finsupp.single k 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro k hk
      have := congr_arg (fun g : Fin (2 * d) →₀ ℕ => g k) hk
      simp at this
    rw [Finset.sum_insert hμ_notMem]
    congr 1
    · rw [coeff_shiftPoly_monomial]
      simp
    · have hfinj : Set.InjOn (fun k : Fin (2 * d) => μ + Finsupp.single k (1 : ℕ))
          (Finset.univ : Finset (Fin (2 * d))) := by
        intro k₁ _ k₂ _ heq
        dsimp only at heq
        by_contra hne
        have := congr_arg (fun g : Fin (2 * d) →₀ ℕ => g k₁) heq
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
          add_zero] at this
        omega
      rw [Finset.sum_image hfinj]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_shiftPoly_monomial]
      have hle : ∀ j, μ j ≤ (μ + Finsupp.single k (1 : ℕ)) j := by
        intro j
        rw [Finsupp.add_apply]
        exact Nat.le_add_right _ _
      rw [if_pos hle]
      rw [Finset.prod_eq_single k]
      · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_sub_cancel_left,
          pow_one, Nat.choose_succ_self_right, mul_assoc]
      · intro j _ hjk
        simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
  · intro m hm hmS
    by_cases hmP : m ∈ P.support
    · rw [coeff_shiftPoly_monomial]
      split_ifs with hle
      · exfalso
        have hmdeg : m.degree ≤ P.totalDegree := by
          rw [MvPolynomial.totalDegree, ← finsupp_sum_eq_degree]
          exact Finset.le_sup (f := fun s : Fin (2 * d) →₀ ℕ => s.sum fun _ e => e) hmP
        have hμ_le : μ.degree ≤ m.degree := by
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum fun k _ => hle k
        have hdiff_le : ∑ k : Fin (2 * d), (m k - μ k) ≤ 1 := by
          have hsum_eq : ∑ k : Fin (2 * d), (m k - μ k) + ∑ k : Fin (2 * d), μ k =
              ∑ k : Fin (2 * d), m k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hle k)
          rw [Finsupp.degree_eq_sum] at hμ hmdeg
          omega
        by_cases h0 : ∑ k : Fin (2 * d), (m k - μ k) = 0
        · have heq : m = μ := by
            ext k
            have hk0 : m k - μ k = 0 :=
              (Finset.sum_eq_zero_iff.mp h0) k (Finset.mem_univ k)
            have := hle k
            omega
          exact hmS (heq ▸ Finset.mem_insert_self _ _)
        · have h1 : ∑ k : Fin (2 * d), (m k - μ k) = 1 := by omega
          have hex : ∃ k : Fin (2 * d), m k - μ k ≠ 0 := by
            by_contra hall
            push Not at hall
            exact h0 (Finset.sum_eq_zero fun k _ => hall k)
          obtain ⟨k₀, hk₀⟩ := hex
          have hk₀1 : m k₀ - μ k₀ = 1 := by
            have hle1 : m k₀ - μ k₀ ≤ ∑ k : Fin (2 * d), (m k - μ k) :=
              Finset.single_le_sum (f := fun k : Fin (2 * d) => m k - μ k)
                (fun k _ => Nat.zero_le _) (Finset.mem_univ k₀)
            omega
          have hother : ∀ k ≠ k₀, m k - μ k = 0 := by
            intro k hne
            have h2 : (m k - μ k) + (m k₀ - μ k₀) ≤ ∑ j : Fin (2 * d), (m j - μ j) := by
              rw [← Finset.sum_pair hne (f := fun j : Fin (2 * d) => m j - μ j)]
              exact Finset.sum_le_univ_sum_of_nonneg (fun j => Nat.zero_le _)
            omega
          have heq : m = μ + Finsupp.single k₀ 1 := by
            ext k
            by_cases hk : k = k₀
            · subst hk
              have := hle k
              simp only [Finsupp.add_apply, Finsupp.single_eq_same]
              omega
            · have := hle k
              have := hother k hk
              simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hk, add_zero]
              omega
          apply hmS
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, heq.symm⟩)
      · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hmP, MvPolynomial.monomial_zero, map_zero,
        MvPolynomial.coeff_zero]

lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (d : ℕ) (f : Fin (2 * d) → M) :
    (∑ k : Fin (2 * d), f k) =
      (∑ i : Fin d, f ⟨i.val, by omega⟩) + (∑ j : Fin d, f ⟨d + j.val, by omega⟩) := by
  let e : Fin (d + d) ≃ Fin (2 * d) := finCongr (by omega)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  rfl

/-- **Additive Ostrowski theorem** for `H_n^{(1)}, …, H_n^{(d)}, O_1(n), …, O_d(n)` over `RatFunc ℚ`:
any polynomial vanishing at `(n, harmSeq d · n)` for all sufficiently large `n` is identically `0`. -/
theorem additive_ostrowski_harmonic (d : ℕ)
    (P : MvPolynomial (Fin (2 * d)) (RatFunc ℚ))
    (hvan : ∃ N : ℕ, ∀ n ≥ N, evalPolyAt d P n = 0) :
    P = 0 := by
  classical
  let topMon (Q : MvPolynomial (Fin (2 * d)) (RatFunc ℚ)) : Finset (Fin (2 * d) →₀ ℕ) :=
    Q.support.filter (fun m => m.degree = Q.totalDegree)
  suffices hmain : ∀ M K (Q : MvPolynomial (Fin (2 * d)) (RatFunc ℚ)),
      Q.totalDegree = M → (topMon Q).card = K →
      (∃ N : ℕ, ∀ n ≥ N, evalPolyAt d Q n = 0) → Q = 0 from
    hmain P.totalDegree (topMon P).card P rfl rfl hvan
  intro M
  induction M using Nat.strong_induction_on with
  | h M ihM =>
    intro K
    induction K using Nat.strong_induction_on with
    | h K ihK =>
      intro Q hQdeg hQcard hQvan
      by_contra hQ0
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · -- Base case: totalDegree = 0, so Q = C c
        have hQ_C : Q = MvPolynomial.C (Q.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQdeg
        set c := Q.coeff 0
        have hc0 : c ≠ 0 := fun h => hQ0 (by rw [hQ_C, h, map_zero])
        have hnum0 : c.num ≠ 0 := fun h => hc0 (by rw [← c.num_div_denom, h, map_zero, zero_div])
        obtain ⟨N1, hN1⟩ := hQvan
        obtain ⟨N2, hN2⟩ := poly_eventually_ne_zero c.denom_ne_zero
        obtain ⟨N3, hN3⟩ := poly_eventually_ne_zero hnum0
        let n := max N1 (max N2 N3)
        have hn1 : n ≥ N1 := le_max_left _ _
        have hn2 : n ≥ N2 := le_trans (le_max_left _ _) (le_max_right _ _)
        have hn3 : n ≥ N3 := le_trans (le_max_right _ _) (le_max_right _ _)
        have h0 := hN1 n hn1
        have hevQ : evalPolyAt d Q n = evalRatFunc c n := by
          rw [hQ_C]
          unfold evalPolyAt
          rw [MvPolynomial.support_C, if_neg hc0, Finset.sum_singleton]
          simp [c]
        rw [hevQ] at h0
        exact div_ne_zero (hN3 n hn3) (hN2 n hn2) h0
      · -- Inductive case: M ≥ 1
        have hsup_ne : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ0
        obtain ⟨m₀, hm₀_sup, hm₀_deg⟩ :=
          Finset.exists_mem_eq_sup Q.support hsup_ne (fun m => m.sum fun _ e => e)
        have hm₀_deg' : m₀.degree = M := by
          rw [← hQdeg, MvPolynomial.totalDegree, ← finsupp_sum_eq_degree]
          exact hm₀_deg.symm
        set c₀ := Q.coeff m₀
        have hc₀ : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_sup
        -- Normalize Q₁ := C c₀⁻¹ * Q so coeff m₀ Q₁ = 1
        let Q₁ : MvPolynomial (Fin (2 * d)) (RatFunc ℚ) := MvPolynomial.C c₀⁻¹ * Q
        have hQ₁_sup : Q₁.support = Q.support := by
          ext m
          simp only [MvPolynomial.mem_support_iff, Q₁, MvPolynomial.coeff_C_mul]
          exact mul_ne_zero_iff_left (inv_ne_zero hc₀)
        have hQ₁_deg : Q₁.totalDegree = M := by
          rw [← hQdeg, MvPolynomial.totalDegree, MvPolynomial.totalDegree, hQ₁_sup]
        have hQ₁_top : topMon Q₁ = topMon Q := by
          simp only [topMon, hQ₁_sup, hQ₁_deg, hQdeg]
        have hQ₁_m₀ : Q₁.coeff m₀ = 1 := by
          simp [Q₁, MvPolynomial.coeff_C_mul, c₀, inv_mul_cancel₀ hc₀]
        have hQ₁_van : ∃ N : ℕ, ∀ n ≥ N, evalPolyAt d Q₁ n = 0 := by
          obtain ⟨N1, hN1⟩ := hQvan
          obtain ⟨N2, hN2⟩ := evalPolyAt_eventually_C_mul d c₀⁻¹ Q
          refine ⟨max N1 N2, fun n hn => ?_⟩
          rw [hN2 n (le_trans (le_max_right _ _) hn), hN1 n (le_trans (le_max_left _ _) hn),
            mul_zero]
        -- Consider D := shiftPoly d Q₁ - Q₁
        let D : MvPolynomial (Fin (2 * d)) (RatFunc ℚ) := shiftPoly d Q₁ - Q₁
        have hD_van : ∃ N : ℕ, ∀ n ≥ N, evalPolyAt d D n = 0 := by
          obtain ⟨N1, hN1⟩ := hQ₁_van
          obtain ⟨N2, hN2⟩ := evalPolyAt_eventually_shift_sub d Q₁
          refine ⟨max N1 N2, fun n hn => ?_⟩
          rw [hN2 n (le_trans (le_max_right _ _) hn),
            hN1 (n + 1) (le_trans (le_max_left _ _) (le_trans hn (Nat.le_succ n))),
            hN1 n (le_trans (le_max_left _ _) hn), sub_self]
        have hD_deg_le : D.totalDegree ≤ M := by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun m hm => ?_
          rw [finsupp_sum_eq_degree]
          by_contra hgt
          push Not at hgt
          have h0 : D.coeff m = 0 := by
            simp only [D, MvPolynomial.coeff_sub]
            have h1 : MvPolynomial.coeff m (shiftPoly d Q₁) = 0 :=
              coeff_shiftPoly_eq_zero_of_deg_gt d Q₁ (by rw [hQ₁_deg]; exact hgt)
            have h2 : Q₁.coeff m = 0 := by
              by_contra hne
              have hle : m.degree ≤ Q₁.totalDegree := by
                rw [MvPolynomial.totalDegree, ← finsupp_sum_eq_degree]
                exact Finset.le_sup (f := fun s : Fin (2 * d) →₀ ℕ => s.sum fun _ e => e)
                  (MvPolynomial.mem_support_iff.mpr hne)
              omega
            rw [h1, h2, sub_self]
          exact MvPolynomial.mem_support_iff.mp hm h0
        have hD0 : D = 0 := by
          rcases lt_or_eq_of_le hD_deg_le with hlt | heq
          · exact ihM D.totalDegree hlt (topMon D).card D rfl rfl hD_van
          · have hsub : topMon D ⊆ (topMon Q₁).erase m₀ := by
              intro m hm
              simp only [topMon, Finset.mem_filter, heq] at hm
              have hm_deg : m.degree = Q₁.totalDegree := by rw [hQ₁_deg]; exact hm.2
              have hDm : D.coeff m = ratShift (Q₁.coeff m) - Q₁.coeff m := by
                simp only [D, MvPolynomial.coeff_sub, coeff_shiftPoly_top_deg d Q₁ hm_deg]
              have hm_ne_m₀ : m ≠ m₀ := by
                rintro rfl
                rw [hQ₁_m₀, map_one, sub_self] at hDm
                exact MvPolynomial.mem_support_iff.mp hm.1 hDm
              have hm_Q₁ : m ∈ Q₁.support := by
                by_contra hnot
                have hc0 : Q₁.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
                rw [hc0, map_zero, sub_self] at hDm
                exact MvPolynomial.mem_support_iff.mp hm.1 hDm
              exact Finset.mem_erase.mpr ⟨hm_ne_m₀, Finset.mem_filter.mpr ⟨hm_Q₁, hm_deg⟩⟩
            have hm₀_mem : m₀ ∈ topMon Q₁ :=
              Finset.mem_filter.mpr ⟨hQ₁_sup.symm ▸ hm₀_sup, by rw [hQ₁_deg, hm₀_deg']⟩
            have hcard_lt : (topMon D).card < K := by
              calc (topMon D).card ≤ ((topMon Q₁).erase m₀).card := Finset.card_le_card hsub
                _ < (topMon Q₁).card := Finset.card_erase_lt_of_mem hm₀_mem
                _ = K := by rw [hQ₁_top, hQcard]
            exact ihK (topMon D).card hcard_lt D heq rfl hD_van
        -- Therefore shiftPoly d Q₁ = Q₁
        have hshift_eq : shiftPoly d Q₁ = Q₁ := sub_eq_zero.mp hD0
        -- Every degree-M coefficient of Q₁ is constant
        have hconst_top : ∀ m : Fin (2 * d) →₀ ℕ, m.degree = M →
            ∃ q : ℚ, Q₁.coeff m = RatFunc.C q := by
          intro m hm
          have hfix : ratShift (Q₁.coeff m) = Q₁.coeff m := by
            have := congr_arg (MvPolynomial.coeff m) hshift_eq
            rwa [coeff_shiftPoly_top_deg d Q₁ (by rw [hQ₁_deg, hm])] at this
          exact ratShift_fixed hfix
        -- Pick k₀ with m₀ k₀ ≥ 1 and let μ = m₀ - single k₀ 1
        have hexk : ∃ k₀ : Fin (2 * d), 1 ≤ m₀ k₀ := by
          by_contra hall
          push Not at hall
          have h0 : m₀.degree = 0 := by
            rw [Finsupp.degree_eq_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            have := hall k
            omega
          omega
        obtain ⟨k₀, hk₀⟩ := hexk
        let μ : Fin (2 * d) →₀ ℕ := m₀ - Finsupp.single k₀ 1
        have hμ_add : μ + Finsupp.single k₀ 1 = m₀ := by
          ext k
          by_cases hk : k = k₀
          · subst hk
            simp only [μ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp only [μ, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne hk, tsub_zero, add_zero]
        have hμ_deg : μ.degree + 1 = Q₁.totalDegree := by
          rw [hQ₁_deg, ← hm₀_deg', ← hμ_add, map_add, Finsupp.degree_single]
        -- Extract coeff μ of shiftPoly d Q₁ = Q₁
        have hcoeff_μ := congr_arg (MvPolynomial.coeff μ) hshift_eq
        rw [coeff_shiftPoly_sub_one_deg d Q₁ hμ_deg] at hcoeff_μ
        have htop_k : ∀ k : Fin (2 * d), (μ + Finsupp.single k 1).degree = M := by
          intro k
          rw [map_add, Finsupp.degree_single]
          omega
        choose qcoeff hqcoeff using fun k : Fin (2 * d) => hconst_top (μ + Finsupp.single k 1) (htop_k k)
        have hobs : ratShift (-Q₁.coeff μ) - (-Q₁.coeff μ) =
            (∑ i : Fin d, RatFunc.C (qcoeff ⟨i.val, by omega⟩ * (μ ⟨i.val, by omega⟩ + 1 : ℚ)) /
              (RatFunc.X + 1) ^ (i.val + 1)) +
            (∑ j : Fin d, RatFunc.C (qcoeff ⟨d + j.val, by omega⟩ * (μ ⟨d + j.val, by omega⟩ + 1 : ℚ)) /
              (2 * RatFunc.X + 3) ^ (j.val + 1)) := by
          have h1 : ratShift (-Q₁.coeff μ) - (-Q₁.coeff μ) =
              ∑ k : Fin (2 * d), RatFunc.C (qcoeff k * (μ k + 1 : ℚ)) * shiftStep d k := by
            rw [map_neg, sub_neg_eq_add]
            have h2 : ∑ k : Fin (2 * d),
                ratShift (Q₁.coeff (μ + Finsupp.single k 1)) *
                  ((μ k + 1 : ℕ) : RatFunc ℚ) * shiftStep d k =
                ∑ k : Fin (2 * d), RatFunc.C (qcoeff k * (μ k + 1 : ℚ)) * shiftStep d k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hqcoeff k, ratShift_C, map_mul]
              congr 1
              simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
            rw [← h2]
            linear_combination -hcoeff_μ
          rw [h1, sum_fin_two_mul d]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [shiftStep, i.2, ↓reduceIte, mul_one_div]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hge : ¬ (d + j.val < d) := by omega
            simp only [shiftStep, hge, ↓reduceIte, Nat.add_sub_cancel_left, mul_one_div]
        obtain ⟨ha0, hb0⟩ := pole_shift_obstruction hobs
        have hqk0 : qcoeff k₀ = 1 := by
          have h1 := hqcoeff k₀
          rw [hμ_add, hQ₁_m₀, ← map_one RatFunc.C] at h1
          exact RatFunc.C_injective h1.symm
        have hzero : qcoeff k₀ * (μ k₀ + 1 : ℚ) = 0 := by
          by_cases hklt : k₀.val < d
          · have := congr_fun ha0 ⟨k₀.val, hklt⟩
            simpa using this
          · have hkge : d ≤ k₀.val := Nat.le_of_not_lt hklt
            have hjlt : k₀.val - d < d := by omega
            have := congr_fun hb0 ⟨k₀.val - d, hjlt⟩
            have hidx : (⟨d + (k₀.val - d), by omega⟩ : Fin (2 * d)) = k₀ := by
              ext; dsimp; omega
            simpa [hidx] using this
        rw [hqk0, one_mul] at hzero
        have hpos : (0 : ℚ) < (μ k₀ : ℚ) + 1 := by positivity
        linarith

/-! ## Part 4: Formal truncated exponential representation over `R_good` -/

lemma ratFunc_algebraMap_eq_C (c : ℚ) : algebraMap ℚ (RatFunc ℚ) c = RatFunc.C c := by
  have h : algebraMap ℚ (RatFunc ℚ) = RatFunc.C := Subsingleton.elim _ _
  exact congr_arg (fun φ => φ c) h

lemma finsupp_eq_zero_of_degree_zero {ι : Type*} [Fintype ι] {q : ι →₀ ℕ} (hq : q.degree = 0) :
    q = 0 := by
  rw [Finsupp.degree_eq_sum, Finset.sum_eq_zero_iff] at hq
  ext i
  exact hq i (Finset.mem_univ i)

/-- Subalgebra of `RatFunc ℚ` consisting of rational functions with no poles at any `n : ℕ`. -/
def R_good : Subalgebra ℚ (RatFunc ℚ) where
  carrier := { f | ∀ n : ℕ, f.denom.eval (n : ℚ) ≠ 0 }
  mul_mem' hf hg n := (evalRatFunc_mul (hf n) (hg n)).1
  one_mem' _ := by simp [RatFunc.denom_one]
  add_mem' hf hg n := (evalRatFunc_add (hf n) (hg n)).1
  zero_mem' _ := by simp [RatFunc.denom_zero]
  algebraMap_mem' c _ := by
    rw [ratFunc_algebraMap_eq_C, RatFunc.denom_C, Polynomial.eval_one]
    exact one_ne_zero

/-- Evaluation at `n : ℕ` as a `ℚ`-algebra homomorphism `R_good →ₐ[ℚ] ℚ`. -/
noncomputable def evalGood (n : ℕ) : R_good →ₐ[ℚ] ℚ where
  toFun f := evalRatFunc f.1 n
  map_one' := evalRatFunc_one n
  map_mul' f g := (evalRatFunc_mul (f.2 n) (g.2 n)).2
  map_zero' := evalRatFunc_zero n
  map_add' f g := (evalRatFunc_add (f.2 n) (g.2 n)).2
  commutes' c := by
    change evalRatFunc (algebraMap ℚ (RatFunc ℚ) c) n = c
    rw [ratFunc_algebraMap_eq_C]
    exact evalRatFunc_C c n

/-- Polynomial ring `R_good[U_0, …, U_{d-1}, V_0, …, V_{d-1}]`. -/
abbrev Base (d : ℕ) : Type := MvPolynomial (Fin (2 * d)) R_good

/-- Evaluation homomorphism `Base d →ₐ[ℚ] ℚ` at `(n, harmSeq d · n)`. -/
noncomputable def evBase (d n : ℕ) : Base d →ₐ[ℚ] ℚ :=
  { MvPolynomial.eval₂Hom (evalGood n).toRingHom (fun k => harmSeq d k n) with
    commutes' := fun r => by
      change MvPolynomial.eval₂ (evalGood n).toRingHom (fun k => harmSeq d k n)
        (MvPolynomial.C (algebraMap ℚ R_good r)) = r
      rw [MvPolynomial.eval₂_C]
      exact (evalGood n).commutes r }

lemma evBase_C (d n : ℕ) (r : R_good) : evBase d n (MvPolynomial.C r) = evalGood n r :=
  MvPolynomial.eval₂_C _ _ r

lemma evBase_X (d n : ℕ) (k : Fin (2 * d)) : evBase d n (MvPolynomial.X k) = harmSeq d k n :=
  MvPolynomial.eval₂_X _ _ k

/-- Power series evaluation homomorphism `MvPowerSeries (Fin 5) (Base d) →+* ParamSeries`. -/
noncomputable def evSeries (d n : ℕ) : MvPowerSeries (Fin 5) (Base d) →+* ParamSeries :=
  MvPowerSeries.map (evBase d n).toRingHom

/-- Equality of `MvPowerSeries (Fin 5) R` on all monomials of total degree `≤ d`. -/
def AgreeUpTo (d : ℕ) {R : Type*} [CommRing R] (F G : MvPowerSeries (Fin 5) R) : Prop :=
  ∀ p : Fin 5 →₀ ℕ, p.degree ≤ d → MvPowerSeries.coeff p F = MvPowerSeries.coeff p G

lemma AgreeUpTo.refl {d : ℕ} {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 5) R) :
    AgreeUpTo d F F := fun _ _ => rfl

lemma AgreeUpTo.symm {d : ℕ} {R : Type*} [CommRing R] {F G : MvPowerSeries (Fin 5) R}
    (h : AgreeUpTo d F G) : AgreeUpTo d G F := fun p hp => (h p hp).symm

lemma AgreeUpTo.trans {d : ℕ} {R : Type*} [CommRing R] {F G H : MvPowerSeries (Fin 5) R}
    (h1 : AgreeUpTo d F G) (h2 : AgreeUpTo d G H) : AgreeUpTo d F H :=
  fun p hp => (h1 p hp).trans (h2 p hp)

lemma AgreeUpTo.add {d : ℕ} {R : Type*} [CommRing R] {F₁ G₁ F₂ G₂ : MvPowerSeries (Fin 5) R}
    (h1 : AgreeUpTo d F₁ G₁) (h2 : AgreeUpTo d F₂ G₂) : AgreeUpTo d (F₁ + F₂) (G₁ + G₂) := by
  intro p hp
  simp only [map_add, h1 p hp, h2 p hp]

lemma AgreeUpTo.mul {d : ℕ} {R : Type*} [CommRing R] {F₁ G₁ F₂ G₂ : MvPowerSeries (Fin 5) R}
    (h1 : AgreeUpTo d F₁ G₁) (h2 : AgreeUpTo d F₂ G₂) : AgreeUpTo d (F₁ * F₂) (G₁ * G₂) := by
  intro p hp
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hdeg : q.1.degree + q.2.degree = p.degree := by
    rw [← map_add, hq]
  rw [h1 q.1 (by omega), h2 q.2 (by omega)]

lemma AgreeUpTo.prod {d : ℕ} {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    {F G : ι → MvPowerSeries (Fin 5) R} (h : ∀ i ∈ s, AgreeUpTo d (F i) (G i)) :
    AgreeUpTo d (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [AgreeUpTo.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma AgreeUpTo.inv_of_mul_one {d : ℕ} {F H : ParamSeries}
    (hF : MvPowerSeries.constantCoeff F ≠ 0) (hmul : AgreeUpTo d (H * F) 1) :
    AgreeUpTo d H F⁻¹ := by
  have h1 : H = (H * F) * F⁻¹ := by
    rw [mul_assoc, MvPowerSeries.mul_inv_cancel F hF, mul_one]
  rw [h1]
  simpa only [one_mul] using hmul.mul (AgreeUpTo.refl F⁻¹)

lemma coeff_pow_eq_zero_of_const_zero {R : Type*} [CommRing R] {z : MvPowerSeries (Fin 5) R}
    (hz : MvPowerSeries.constantCoeff z = 0) :
    ∀ k : ℕ, ∀ p : Fin 5 →₀ ℕ, p.degree < k → MvPowerSeries.coeff p (z ^ k) = 0 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    omega
  | succ k ih =>
    intro p hp
    rw [pow_succ', MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases hq1 : q.1 = 0
    · rw [hq1, MvPowerSeries.coeff_zero_eq_constantCoeff, hz, zero_mul]
    · have hq1_pos : 0 < q.1.degree :=
        Nat.pos_of_ne_zero (fun h0 => hq1 (finsupp_eq_zero_of_degree_zero h0))
      have hdeg : q.1.degree + q.2.degree = p.degree := by rw [← map_add, hq]
      rw [ih q.2 (by omega), mul_zero]

lemma coeff_mul_pow_eq_zero_of_const_zero {R : Type*} [CommRing R]
    {z₁ z₂ : MvPowerSeries (Fin 5) R}
    (hz₁ : MvPowerSeries.constantCoeff z₁ = 0) (hz₂ : MvPowerSeries.constantCoeff z₂ = 0)
    {k l : ℕ} {p : Fin 5 →₀ ℕ} (hp : p.degree < k + l) :
    MvPowerSeries.coeff p (z₁ ^ k * z₂ ^ l) = 0 := by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hdeg : q.1.degree + q.2.degree = p.degree := by rw [← map_add, hq]
  by_cases h1 : q.1.degree < k
  · rw [coeff_pow_eq_zero_of_const_zero hz₁ k q.1 h1, zero_mul]
  · rw [coeff_pow_eq_zero_of_const_zero hz₂ l q.2 (by omega), mul_zero]

/-- Truncated exponential polynomial `∑_{k=0}^d (1/k!) X^k ∈ ℚ[X]`. -/
noncomputable def expPoly (d : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.C ((k.factorial : ℚ)⁻¹) * Polynomial.X ^ k

/-- Truncated logarithm polynomial `∑_{k=1}^d ((-1)^{k+1}/k) X^k ∈ ℚ[X]`. -/
noncomputable def logPoly (d : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Icc 1 d, Polynomial.C ((-1 : ℚ) ^ (k + 1) / (k : ℚ)) * Polynomial.X ^ k

lemma expPoly_coeff (d k : ℕ) :
    (expPoly d).coeff k = if k ≤ d then (k.factorial : ℚ)⁻¹ else 0 := by
  unfold expPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ d
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Ne.symm hjk]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : k ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    simp [hne]

lemma logPoly_coeff (d k : ℕ) :
    (logPoly d).coeff k = if 1 ≤ k ∧ k ≤ d then (-1 : ℚ) ^ (k + 1) / (k : ℚ) else 0 := by
  unfold logPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : 1 ≤ k ∧ k ≤ d
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Ne.symm hjk]
    · intro h
      exact absurd (Finset.mem_Icc.mpr hk) h
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hne : k ≠ j := by
      have := Finset.mem_Icc.mp hj
      omega
    simp [hne]

lemma expPoly_derivative (d : ℕ) :
    (expPoly d).derivative =
      expPoly d - Polynomial.C ((d.factorial : ℚ)⁻¹) * Polynomial.X ^ d := by
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, expPoly_coeff, expPoly_coeff]
  by_cases hm : m < d
  · have hm1 : m + 1 ≤ d := hm
    have hmd : m ≤ d := le_of_lt hm
    have hne : m ≠ d := ne_of_lt hm
    rw [if_pos hm1, if_pos hmd, if_neg hne, mul_zero, sub_zero, Nat.factorial_succ]
    push_cast
    have hm1_ne : (m + 1 : ℚ) ≠ 0 := by positivity
    field_simp
  · by_cases hmeq : m = d
    · subst hmeq
      simp
    · have h1 : ¬ (m + 1 ≤ d) := by omega
      have h2 : ¬ (m ≤ d) := by omega
      simp [h1, h2, hmeq]

lemma one_add_X_mul_logPoly_derivative (d : ℕ) :
    (1 + Polynomial.X) * (logPoly d).derivative =
      1 + Polynomial.C ((-1 : ℚ) ^ (d + 1)) * Polynomial.X ^ d := by
  ext m
  rw [add_mul, one_mul, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases m with _ | m
  · rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative, logPoly_coeff]
    simp only [↓reduceIte, zero_add, add_zero, le_refl, true_and]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hne : (0 : ℕ) ≠ d := ne_of_lt hd
      have h1d : 1 ≤ d := hd
      simp [hne, h1d]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      logPoly_coeff, logPoly_coeff]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    by_cases hmd : m + 1 < d
    · have h1 : 1 ≤ m + 2 ∧ m + 2 ≤ d := ⟨by omega, hmd⟩
      have h2 : 1 ≤ m + 1 ∧ m + 1 ≤ d := ⟨by omega, le_of_lt hmd⟩
      have hne : m + 1 ≠ d := ne_of_lt hmd
      rw [if_pos h1, if_pos h2, if_neg hne, mul_zero]
      have hne1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hne2 : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
      have hcast1 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
      have hcast2 : ((m + 1 + 1 : ℕ) : ℚ) = (m : ℚ) + 1 + 1 := by push_cast; ring
      rw [hcast1, hcast2, div_mul_cancel₀ _ hne2, div_mul_cancel₀ _ hne1,
        pow_succ (-1 : ℚ) (m + 2)]
      ring
    · by_cases hmeq : m + 1 = d
      · subst hmeq
        have h1 : ¬ (1 ≤ m + 1 + 1 ∧ m + 1 + 1 ≤ m + 1) := by omega
        have h2 : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := ⟨by omega, le_refl _⟩
        rw [if_neg h1, if_pos h2, if_pos rfl, zero_mul, zero_add, mul_one]
        have hne1 : (m : ℚ) + 1 ≠ 0 := by positivity
        have hcast1 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
        rw [hcast1, div_mul_cancel₀ _ hne1]
      · have h1 : ¬ (1 ≤ m + 1 + 1 ∧ m + 1 + 1 ≤ d) := by omega
        have h2 : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ d) := by omega
        rw [if_neg h1, if_neg h2, if_neg hmeq]
        ring

lemma X_dvd_logPoly (d : ℕ) : Polynomial.X ∣ logPoly d := by
  rw [Polynomial.X_dvd_iff, logPoly_coeff]
  simp

/-- Pure polynomial identity: `(expPoly d).comp (logPoly d) ≡ 1 + X (mod X^{d+1})`. -/
lemma coeff_expPoly_comp_logPoly (d : ℕ) :
    ∀ m ≤ d, ((expPoly d).comp (logPoly d)).coeff m = (1 + Polynomial.X : Polynomial ℚ).coeff m := by
  let P : Polynomial ℚ := (expPoly d).comp (logPoly d)
  have hP0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [P]
    rw [Polynomial.eval_comp]
    have hL0 : (logPoly d).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, logPoly_coeff]; simp
    rw [hL0, ← Polynomial.coeff_zero_eq_eval_zero, expPoly_coeff]
    simp
  have hXd_dvd_L : Polynomial.X ^ d ∣ (logPoly d) ^ d := pow_dvd_pow_of_dvd (X_dvd_logPoly d) d
  have hdiff : Polynomial.X ^ d ∣ ((1 + Polynomial.X) * P.derivative - P) := by
    have hderiv : P.derivative =
        ((expPoly d).derivative.comp (logPoly d)) * (logPoly d).derivative := by
      dsimp only [P]
      rw [Polynomial.derivative_comp, mul_comm]
    rw [hderiv, expPoly_derivative, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    have hrew : (1 + Polynomial.X) *
        ((P - Polynomial.C ((d.factorial : ℚ)⁻¹) * (logPoly d) ^ d) * (logPoly d).derivative) - P =
        P * ((1 + Polynomial.X) * (logPoly d).derivative - 1) -
          (1 + Polynomial.X) * Polynomial.C ((d.factorial : ℚ)⁻¹) * (logPoly d).derivative *
            (logPoly d) ^ d := by
      ring
    rw [hrew, one_add_X_mul_logPoly_derivative, add_sub_cancel_left]
    refine dvd_sub ?_ (dvd_mul_of_dvd_right hXd_dvd_L _)
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hrec : ∀ m < d, ((m + 1 : ℚ) * P.coeff (m + 1)) = (1 - (m : ℚ)) * P.coeff m := by
    intro m hm
    rcases hdiff with ⟨Q, hQ⟩
    have hcoeff0 : ((1 + Polynomial.X) * P.derivative - P).coeff m = 0 := by
      rw [hQ, Polynomial.coeff_X_pow_mul']
      rw [if_neg (not_le_of_gt hm)]
    rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add] at hcoeff0
    rcases m with _ | m
    · rw [Polynomial.coeff_X_mul_zero] at hcoeff0
      simp only [Polynomial.coeff_derivative, zero_add, Nat.cast_zero, add_zero, sub_zero,
        one_mul] at hcoeff0 ⊢
      linarith
    · rw [Polynomial.coeff_X_mul] at hcoeff0
      simp only [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one] at hcoeff0 ⊢
      linarith
  intro m hm
  induction m with
  | zero =>
    simpa [P] using hP0
  | succ m ih =>
    rcases m with _ | m
    · have h0 := hrec 0 (by omega)
      rw [hP0] at h0
      simp only [Nat.cast_zero, zero_add, one_mul, sub_zero] at h0
      simpa [P, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] using h0
    · have h1 := hrec (m + 1) (by omega)
      have hm1 : P.coeff (m + 1) = (1 + Polynomial.X : Polynomial ℚ).coeff (m + 1) :=
        ih (by omega)
      have hne : ((m + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hrhs : (1 - ((m + 1 : ℕ) : ℚ)) * P.coeff (m + 1) = 0 := by
        rcases m with _ | m
        · simp
        · rw [hm1]
          simp [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      rw [hrhs] at h1
      have hP_zero : P.coeff (m + 2) = 0 := by
        have h1' : ((m + 1 + 1 : ℕ) : ℚ) * P.coeff (m + 2) = 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using h1
        exact (mul_eq_zero.mp h1').resolve_left hne
      simpa [P, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] using hP_zero

/-- Truncated exponential series in `MvPowerSeries (Fin 5) R`. -/
noncomputable def expTrunc (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : MvPowerSeries (Fin 5) R) : MvPowerSeries (Fin 5) R :=
  ∑ k ∈ Finset.range (d + 1),
    MvPowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * z ^ k

/-- Truncated logarithm series `∑_{r=1}^d ((-1)^{r+1}/r) z^r`. -/
noncomputable def logTrunc (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : MvPowerSeries (Fin 5) R) : MvPowerSeries (Fin 5) R :=
  ∑ r : Fin d,
    MvPowerSeries.C (algebraMap ℚ R ((-1 : ℚ) ^ (r.val + 2) / (r.val + 1 : ℚ))) * z ^ (r.val + 1)

/-- Truncated negative logarithm series `∑_{r=1}^d ((-1)^r/r) z^r = -logTrunc d z`. -/
noncomputable def negLogTrunc (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : MvPowerSeries (Fin 5) R) : MvPowerSeries (Fin 5) R :=
  ∑ r : Fin d,
    MvPowerSeries.C (algebraMap ℚ R ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ))) * z ^ (r.val + 1)

lemma negLogTrunc_eq_neg_logTrunc (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : MvPowerSeries (Fin 5) R) :
    negLogTrunc d z = -logTrunc d z := by
  unfold negLogTrunc logTrunc
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← neg_mul, ← map_neg, ← map_neg]
  congr 2
  rw [pow_succ (-1 : ℚ) (r.val + 1)]
  ring

lemma constantCoeff_logTrunc (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    {z : MvPowerSeries (Fin 5) R} (hz : MvPowerSeries.constantCoeff z = 0) :
    MvPowerSeries.constantCoeff (logTrunc d z) = 0 := by
  unfold logTrunc
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  simp [map_mul, map_pow, hz]

lemma constantCoeff_negLogTrunc (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    {z : MvPowerSeries (Fin 5) R} (hz : MvPowerSeries.constantCoeff z = 0) :
    MvPowerSeries.constantCoeff (negLogTrunc d z) = 0 := by
  rw [negLogTrunc_eq_neg_logTrunc, map_neg, constantCoeff_logTrunc d hz, neg_zero]

lemma constantCoeff_expTrunc (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    {z : MvPowerSeries (Fin 5) R} (hz : MvPowerSeries.constantCoeff z = 0) :
    MvPowerSeries.constantCoeff (expTrunc d z) = 1 := by
  unfold expTrunc
  rw [map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [map_mul, map_pow, hz, zero_pow hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

lemma expTrunc_zero (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R] :
    expTrunc d (0 : MvPowerSeries (Fin 5) R) = 1 := by
  unfold expTrunc
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

lemma map_expTrunc {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ) (z : MvPowerSeries (Fin 5) R) :
    MvPowerSeries.map φ.toRingHom (expTrunc d z) = expTrunc d (MvPowerSeries.map φ.toRingHom z) := by
  unfold expTrunc
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, MvPowerSeries.map_C]
  simp

lemma expTrunc_add (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    {z₁ z₂ : MvPowerSeries (Fin 5) R}
    (hz₁ : MvPowerSeries.constantCoeff z₁ = 0) (hz₂ : MvPowerSeries.constantCoeff z₂ = 0) :
    AgreeUpTo d (expTrunc d z₁ * expTrunc d z₂) (expTrunc d (z₁ + z₂)) := by
  intro p hp
  unfold expTrunc
  rw [Finset.sum_mul_sum]
  simp_rw [map_sum]
  -- Expand RHS via binomial theorem
  have hrhs : ∀ n ∈ Finset.range (d + 1),
      MvPowerSeries.coeff p (MvPowerSeries.C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) * (z₁ + z₂) ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        MvPowerSeries.coeff p
          (MvPowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * z₁ ^ k *
            (MvPowerSeries.C (algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹)) * z₂ ^ (n - k))) := by
    intro n _
    rw [add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    congr 1
    have hchoose : (n.factorial : ℚ)⁻¹ * (n.choose k : ℚ) =
        (k.factorial : ℚ)⁻¹ * ((n - k).factorial : ℚ)⁻¹ := by
      have hfac := Nat.choose_mul_factorial_mul_factorial hkn
      have hfacQ : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast hfac
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp
      linarith
    have hC : MvPowerSeries.C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) * (n.choose k : MvPowerSeries (Fin 5) R) =
        MvPowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) *
          MvPowerSeries.C (algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹)) := by
      rw [← map_mul, ← map_mul, ← hchoose, map_mul, map_mul]
      simp
    calc MvPowerSeries.C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
            (z₁ ^ k * z₂ ^ (n - k) * ↑(n.choose k))
        = (MvPowerSeries.C (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) * ↑(n.choose k)) *
            (z₁ ^ k * z₂ ^ (n - k)) := by ring
      _ = (MvPowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) *
            MvPowerSeries.C (algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹))) *
            (z₁ ^ k * z₂ ^ (n - k)) := by rw [hC]
      _ = MvPowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * z₁ ^ k *
            (MvPowerSeries.C (algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹)) * z₂ ^ (n - k)) := by
          ring
  rw [Finset.sum_congr rfl hrhs]
  -- Compare double sums over {(k, l) : k ≤ d ∧ l ≤ d} vs {(k, l) : k + l ≤ d}
  let term (k l : ℕ) : R :=
    MvPowerSeries.coeff p
      (MvPowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * z₁ ^ k *
        (MvPowerSeries.C (algebraMap ℚ R ((l.factorial : ℚ)⁻¹)) * z₂ ^ l))
  have hzero : ∀ k l, d < k + l → term k l = 0 := by
    intro k l hkl
    dsimp only [term]
    have hrew : MvPowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * z₁ ^ k *
        (MvPowerSeries.C (algebraMap ℚ R ((l.factorial : ℚ)⁻¹)) * z₂ ^ l) =
        MvPowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
          algebraMap ℚ R ((l.factorial : ℚ)⁻¹)) * (z₁ ^ k * z₂ ^ l) := by
      rw [map_mul]; ring
    rw [hrew, MvPowerSeries.coeff_C_mul,
      coeff_mul_pow_eq_zero_of_const_zero hz₁ hz₂ (by omega), mul_zero]
  change ∑ k ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d + 1), term k l =
    ∑ n ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (n + 1), term k (n - k)
  rw [← Finset.sum_product']
  let S_tri : Finset (ℕ × ℕ) :=
    (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun kl => kl.1 + kl.2 ≤ d)
  rw [← Finset.sum_subset (Finset.filter_subset (fun kl : ℕ × ℕ => kl.1 + kl.2 ≤ d) _)]
  · rw [Finset.sum_sigma']
    symm
    refine Finset.sum_nbij (fun nk : (n : ℕ) × ℕ => (nk.2, nk.1 - nk.2)) ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ hnk
      simp only [Finset.mem_sigma, Finset.mem_range] at hnk
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨n₁, k₁⟩ h1 ⟨n₂, k₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h1 h2
      have hk : k₁ = k₂ := congr_arg Prod.fst heq
      have hsub : n₁ - k₁ = n₂ - k₂ := congr_arg Prod.snd heq
      have hn : n₁ = n₂ := by omega
      exact Sigma.ext hn (heq_of_eq hk)
    · rintro ⟨k, l⟩ hkl
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hkl
      refine ⟨⟨k + l, k⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
      · simp
    · intro _ _
      rfl
  · rintro ⟨k, l⟩ hmem hnot
    simp only [Finset.mem_filter, hmem, true_and, not_le] at hnot
    exact hzero k l hnot

lemma expTrunc_sum {ι : Type*} (s : Finset ι) (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : ι → MvPowerSeries (Fin 5) R) (hz : ∀ i ∈ s, MvPowerSeries.constantCoeff (z i) = 0) :
    AgreeUpTo d (∏ i ∈ s, expTrunc d (z i)) (expTrunc d (∑ i ∈ s, z i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [expTrunc_zero, AgreeUpTo.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hza : MvPowerSeries.constantCoeff (z a) = 0 := hz a (Finset.mem_insert_self _ _)
    have hzs : MvPowerSeries.constantCoeff (∑ i ∈ s, z i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi => hz i (Finset.mem_insert_of_mem hi)
    exact ((AgreeUpTo.refl _).mul (ih fun i hi => hz i (Finset.mem_insert_of_mem hi))).trans
      (expTrunc_add d hza hzs)

lemma expTrunc_logTrunc (d : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    {z : MvPowerSeries (Fin 5) R} (hz : MvPowerSeries.constantCoeff z = 0) :
    AgreeUpTo d (expTrunc d (logTrunc d z)) (1 + z) := by
  let φ : ℚ →+* MvPowerSeries (Fin 5) R := MvPowerSeries.C.comp (algebraMap ℚ R)
  have hexp : expTrunc d (logTrunc d z) = Polynomial.eval₂ φ (logTrunc d z) (expPoly d) := by
    unfold expTrunc expPoly
    rw [Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, φ]
  have hlog : logTrunc d z = Polynomial.eval₂ φ z (logPoly d) := by
    unfold logTrunc logPoly
    rw [Polynomial.eval₂_finsetSum]
    symm
    refine Finset.sum_bij (fun k hk => (⟨k - 1, by
        simp only [Finset.mem_Icc] at hk; omega⟩ : Fin d)) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      have := congr_arg Fin.val heq
      dsimp at this
      omega
    · intro r _
      refine ⟨r.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, r.2⟩, ?_⟩
      ext; simp
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk1 : k - 1 + 1 = k := by omega
      have hk2 : k - 1 + 2 = k + 1 := by omega
      have hk1Q : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast hk1
      dsimp only
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      simp only [φ, RingHom.comp_apply, hk1, hk2, hk1Q]
  rw [hexp, hlog, ← Polynomial.eval₂_comp]
  set P := (expPoly d).comp (logPoly d)
  intro p hp
  rw [Polynomial.eval₂_eq_sum_range, map_sum]
  have h1z : 1 + z = Polynomial.eval₂ φ z (1 + Polynomial.X : Polynomial ℚ) := by
    simp [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  rw [h1z, Polynomial.eval₂_eq_sum_range' (n := max (P.natDegree + 1) (d + 2))]
  · rw [map_sum]
    have hP_pad : ∑ i ∈ Finset.range (P.natDegree + 1),
          MvPowerSeries.coeff p (φ (P.coeff i) * z ^ i) =
        ∑ i ∈ Finset.range (max (P.natDegree + 1) (d + 2)),
          MvPowerSeries.coeff p (φ (P.coeff i) * z ^ i) := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => ?_
      have hgt : P.natDegree < i := by
        rw [Finset.mem_range] at hi; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul, map_zero]
    rw [hP_pad]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hid : i ≤ d
    · rw [coeff_expPoly_comp_logPoly d i hid]
    · have hlt : p.degree < i := by omega
      simp only [φ, RingHom.comp_apply, MvPowerSeries.coeff_C_mul,
        coeff_pow_eq_zero_of_const_zero hz i p hlt, mul_zero]
  · calc (1 + Polynomial.X : Polynomial ℚ).natDegree ≤ max 0 1 := by
          simpa using Polynomial.natDegree_add_le (1 : Polynomial ℚ) Polynomial.X
      _ < max (P.natDegree + 1) (d + 2) := by omega

lemma expTrunc_negLogTrunc_param (d : ℕ) {z : ParamSeries}
    (hz : MvPowerSeries.constantCoeff z = 0) :
    AgreeUpTo d (expTrunc d (negLogTrunc d z)) (1 + z)⁻¹ := by
  have hconst : MvPowerSeries.constantCoeff (1 + z) ≠ 0 := by
    simp [map_add, map_one, hz]
  refine AgreeUpTo.inv_of_mul_one hconst ?_
  have h1 : AgreeUpTo d (expTrunc d (negLogTrunc d z) * (1 + z))
      (expTrunc d (negLogTrunc d z) * expTrunc d (logTrunc d z)) :=
    (AgreeUpTo.refl _).mul (expTrunc_logTrunc d hz).symm
  have h2 : AgreeUpTo d (expTrunc d (negLogTrunc d z) * expTrunc d (logTrunc d z))
      (expTrunc d (negLogTrunc d z + logTrunc d z)) :=
    expTrunc_add d (constantCoeff_negLogTrunc d hz) (constantCoeff_logTrunc d hz)
  have h3 : negLogTrunc d z + logTrunc d z = 0 := by
    rw [negLogTrunc_eq_neg_logTrunc, neg_add_cancel]
  rw [h3, expTrunc_zero] at h2
  exact h1.trans h2

/-! ### Explicit `P_0(n+1)` positivity and formal factors in `MvPowerSeries (Fin 5) (Base d)` -/

/-- The constant term polynomial `P_0(X) = 32 X^5 - 160 X^6 + 205 X^7`. -/
noncomputable def P0Poly : Polynomial ℚ :=
  32 * Polynomial.X ^ 5 - 160 * Polynomial.X ^ 6 + 205 * Polynomial.X ^ 7

lemma P0Poly_eval_pos (n : ℕ) : 0 < P0Poly.eval ((n : ℚ) + 1) := by
  simp only [P0Poly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
  set x : ℚ := (n : ℚ) + 1
  have hfac : 32 * x ^ 5 - 160 * x ^ 6 + 205 * x ^ 7 = x ^ 5 * (205 * x ^ 2 - 160 * x + 32) := by
    ring
  rw [hfac]
  have hquad : 0 < 205 * x ^ 2 - 160 * x + 32 := by
    nlinarith [sq_nonneg (x - 16 / 41)]
  have hx5 : 0 < x ^ 5 := by positivity
  exact mul_pos hx5 hquad

lemma P0Poly_eval_ne_zero (n : ℕ) : P0Poly.eval ((n : ℚ) + 1) ≠ 0 :=
  ne_of_gt (P0Poly_eval_pos n)

/-- Element `X + 1` in `R_good`. -/
noncomputable def ratGoodXPlusOne : R_good :=
  ⟨RatFunc.X + 1, fun n => by
    have h := (evalRatFunc_add (by simp [RatFunc.denom_X] : (RatFunc.X : RatFunc ℚ).denom.eval (n : ℚ) ≠ 0)
      (by simp [RatFunc.denom_one] : (1 : RatFunc ℚ).denom.eval (n : ℚ) ≠ 0)).1
    exact h⟩

lemma evalGood_ratGoodXPlusOne (n : ℕ) : evalGood n ratGoodXPlusOne = (n : ℚ) + 1 := by
  change evalRatFunc (RatFunc.X + 1) n = (n : ℚ) + 1
  rw [(evalRatFunc_add (by simp [RatFunc.denom_X]) (by simp [RatFunc.denom_one])).2,
    evalRatFunc_X, evalRatFunc_one]

/-- Element `P_0(X + 1)⁻¹` in `R_good`. -/
noncomputable def P0InvGood : R_good :=
  ⟨algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (P0Poly.comp (Polynomial.X + 1)), fun n => by
    have hq : (P0Poly.comp (Polynomial.X + 1)).eval (n : ℚ) ≠ 0 := by
      simpa [Polynomial.eval_comp] using P0Poly_eval_ne_zero n
    exact (evalRatFunc_div rfl hq).1⟩

lemma evalGood_P0InvGood (n : ℕ) : evalGood n P0InvGood = (P0Poly.eval ((n : ℚ) + 1))⁻¹ := by
  change evalRatFunc (algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (P0Poly.comp (Polynomial.X + 1))) n = _
  have hq : (P0Poly.comp (Polynomial.X + 1)).eval (n : ℚ) ≠ 0 := by
    simpa [Polynomial.eval_comp] using P0Poly_eval_ne_zero n
  rw [(evalRatFunc_div rfl hq).2]
  simp [Polynomial.eval_comp]

/-- Element `(2 X + 2)⁻¹` in `R_good`. -/
noncomputable def inv2XPlus2Good : R_good :=
  ⟨algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (2 * Polynomial.X + 2), fun n => by
    have hq : (2 * Polynomial.X + 2 : Polynomial ℚ).eval (n : ℚ) ≠ 0 := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      positivity
    exact (evalRatFunc_div rfl hq).1⟩

lemma evalGood_inv2XPlus2Good (n : ℕ) : evalGood n inv2XPlus2Good = (2 * (n : ℚ) + 2)⁻¹ := by
  change evalRatFunc (algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (2 * Polynomial.X + 2)) n = _
  have hq : (2 * Polynomial.X + 2 : Polynomial ℚ).eval (n : ℚ) ≠ 0 := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    positivity
  rw [(evalRatFunc_div rfl hq).2]
  simp

/-- Variable `U_r` (`r : Fin d`) in `Base d`. -/
noncomputable def uVar {d : ℕ} (r : Fin d) : Base d :=
  MvPolynomial.X ⟨r.val, by omega⟩

/-- Variable `V_r` (`r : Fin d`) in `Base d`. -/
noncomputable def vVar {d : ℕ} (r : Fin d) : Base d :=
  MvPolynomial.X ⟨d + r.val, by omega⟩

lemma evBase_uVar {d : ℕ} (n : ℕ) (r : Fin d) :
    evBase d n (uVar r) = ∑ m ∈ Finset.range n, (1 : ℚ) / (m + 1 : ℚ) ^ (r.val + 1) := by
  rw [uVar, evBase_X]
  simp [harmSeq, r.2]

lemma evBase_vVar {d : ℕ} (n : ℕ) (r : Fin d) :
    evBase d n (vVar r) = ∑ m ∈ Finset.range (n + 1), (1 : ℚ) / (2 * m + 1 : ℚ) ^ (r.val + 1) := by
  have hge : ¬ (d + r.val < d) := by omega
  rw [vVar, evBase_X]
  simp [harmSeq, hge]

/-- Elementary symmetric series over `Base d`. -/
noncomputable def elementaryBase (d k : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard k, ∏ i ∈ S, MvPowerSeries.X i

lemma evSeries_elementaryBase (d n k : ℕ) :
    evSeries d n (elementaryBase d k) = elementary k := by
  unfold evSeries elementaryBase elementary
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact MvPowerSeries.map_X _ i

lemma constantCoeff_elementaryBase {d k : ℕ} (hk : 1 ≤ k) :
    MvPowerSeries.constantCoeff (elementaryBase d k) = 0 := by
  unfold elementaryBase
  rw [map_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [Finset.mem_powersetCard] at hS
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hne
  rw [map_prod]
  exact Finset.prod_eq_zero hi (MvPowerSeries.constantCoeff_X i)

/-- Power sum series `∑_{i : Fin 5} X_i^k` over `Base d`. -/
noncomputable def psumBase (d k : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  ∑ i : Fin 5, MvPowerSeries.X i ^ k

/-- Pair shift `mean - X_i - X_j` over `Base d`. -/
noncomputable def zPairBase (d : ℕ) (ij : Fin 5 × Fin 5) : MvPowerSeries (Fin 5) (Base d) :=
  MvPowerSeries.C (algebraMap ℚ (Base d) (1 / 2 : ℚ)) * elementaryBase d 1 -
    MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2

lemma constantCoeff_zPairBase (d : ℕ) (ij : Fin 5 × Fin 5) :
    MvPowerSeries.constantCoeff (zPairBase d ij) = 0 := by
  unfold zPairBase
  rw [map_sub, map_sub, map_mul, constantCoeff_elementaryBase (le_refl 1),
    MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_X, mul_zero, sub_zero, sub_zero]

lemma evSeries_zPairBase (d n : ℕ) (ij : Fin 5 × Fin 5) :
    evSeries d n (zPairBase d ij) =
      MvPowerSeries.C (1 / 2 : ℚ) * elementary 1 - MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2 := by
  unfold zPairBase evSeries
  rw [map_sub, map_sub, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X, MvPowerSeries.map_X]
  have hel : MvPowerSeries.map (evBase d n).toRingHom (elementaryBase d 1) = elementary 1 :=
    evSeries_elementaryBase d n 1
  have hhalf : (evBase d n).toRingHom (algebraMap ℚ (Base d) (1 / 2 : ℚ)) = (1 / 2 : ℚ) :=
    (evBase d n).commutes (1 / 2 : ℚ)
  rw [hel, hhalf]

/-- Formal factor polynomial lifted to `Base d`. -/
noncomputable def factorFormal (d : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  (polynomialTerms.map fun (c, powers) =>
    MvPowerSeries.C (algebraMap ℚ (Base d) c) *
      MvPowerSeries.C (MvPolynomial.C ratGoodXPlusOne) ^ powers 5 *
      ∏ i : Fin 5, elementaryBase d (i.val + 1) ^ powers i.castSucc).sum

lemma evSeries_factorFormal (d n : ℕ) :
    evSeries d n (factorFormal d) = factorPolynomial (n + 1) := by
  unfold factorFormal factorPolynomial evSeries
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rcases t with ⟨c, powers⟩
  simp only [Function.comp_apply, map_mul, map_pow, map_prod, MvPowerSeries.map_C]
  congr 1
  · congr 1
    · congr 1
      exact (evBase d n).commutes c
    · congr 1
      have hX : (evBase d n).toRingHom (MvPolynomial.C ratGoodXPlusOne) = (n : ℚ) + 1 := by
        change evBase d n (MvPolynomial.C ratGoodXPlusOne) = _
        rw [evBase_C]
        exact evalGood_ratGoodXPlusOne n
      rw [hX]
      simp [map_add]
  · refine Finset.prod_congr rfl fun i _ => ?_
    change (evSeries d n (elementaryBase d (i.val + 1))) ^ powers i.castSucc = _
    rw [evSeries_elementaryBase]

/-- Purely computable extraction of the terms in `polynomialTerms` with zero `e_1, …, e_5` exponents. -/
def constOnlyTerms (l : List (ℚ × (Fin 6 → ℕ))) : List (ℚ × ℕ) :=
  l.filterMap fun (c, powers) =>
    if powers 0 = 0 ∧ powers 1 = 0 ∧ powers 2 = 0 ∧ powers 3 = 0 ∧ powers 4 = 0 then
      some (c, powers 5)
    else none

lemma constOnlyTerms_polynomialTerms :
    constOnlyTerms polynomialTerms = [(32, 5), (-160, 6), (205, 7)] := by
  decide

lemma list_sum_constOnly (d : ℕ) (l : List (ℚ × (Fin 6 → ℕ))) :
    (l.map fun (c, powers) =>
      algebraMap ℚ (Base d) c * MvPolynomial.C ratGoodXPlusOne ^ powers 5 *
        ∏ i : Fin 5, (0 : Base d) ^ powers i.castSucc).sum =
    ((constOnlyTerms l).map fun (c, k) =>
      algebraMap ℚ (Base d) c * MvPolynomial.C ratGoodXPlusOne ^ k).sum := by
  induction l with
  | nil =>
    rfl
  | cons t l ih =>
    rcases t with ⟨c, powers⟩
    have hfm : constOnlyTerms ((c, powers) :: l) =
        if powers 0 = 0 ∧ powers 1 = 0 ∧ powers 2 = 0 ∧ powers 3 = 0 ∧ powers 4 = 0 then
          (c, powers 5) :: constOnlyTerms l
        else constOnlyTerms l := by
      unfold constOnlyTerms
      rw [List.filterMap_cons]
      dsimp only
      split_ifs <;> rfl
    rw [List.map_cons, List.sum_cons, hfm]
    dsimp only
    by_cases hall : powers 0 = 0 ∧ powers 1 = 0 ∧ powers 2 = 0 ∧ powers 3 = 0 ∧ powers 4 = 0
    · rw [if_pos hall, List.map_cons, List.sum_cons]
      dsimp only
      have hprod1 : (∏ i : Fin 5, (0 : Base d) ^ powers i.castSucc) = 1 := by
        rw [Fin.prod_univ_five]
        rcases hall with ⟨h0, h1, h2, h3, h4⟩
        change (0 : Base d) ^ powers 0 * (0 : Base d) ^ powers 1 * (0 : Base d) ^ powers 2 *
          (0 : Base d) ^ powers 3 * (0 : Base d) ^ powers 4 = 1
        rw [h0, h1, h2, h3, h4]
        simp only [pow_zero, mul_one]
      rw [hprod1, mul_one, ih]
    · rw [if_neg hall]
      have hprod0 : (∏ i : Fin 5, (0 : Base d) ^ powers i.castSucc) = 0 := by
        rw [Fin.prod_univ_five]
        change (0 : Base d) ^ powers 0 * (0 : Base d) ^ powers 1 * (0 : Base d) ^ powers 2 *
          (0 : Base d) ^ powers 3 * (0 : Base d) ^ powers 4 = 0
        by_cases h0 : powers 0 = 0
        · by_cases h1 : powers 1 = 0
          · by_cases h2 : powers 2 = 0
            · by_cases h3 : powers 3 = 0
              · have h4 : powers 4 ≠ 0 := fun h4 => hall ⟨h0, h1, h2, h3, h4⟩
                rw [zero_pow h4, mul_zero]
              · rw [zero_pow h3, mul_zero, zero_mul]
            · rw [zero_pow h2, mul_zero, zero_mul, zero_mul]
          · rw [zero_pow h1, mul_zero, zero_mul, zero_mul, zero_mul]
        · rw [zero_pow h0, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [hprod0, mul_zero, zero_add]
      exact ih

lemma constantCoeff_factorFormal (d : ℕ) :
    MvPowerSeries.constantCoeff (factorFormal d) =
      MvPolynomial.C ⟨algebraMap (Polynomial ℚ) (RatFunc ℚ) (P0Poly.comp (Polynomial.X + 1)),
        fun _ => by simp [RatFunc.denom_algebraMap]⟩ := by
  unfold factorFormal
  rw [map_list_sum, List.map_map]
  have hmap_eq :
      (polynomialTerms.map (MvPowerSeries.constantCoeff ∘ fun (c, powers) =>
        MvPowerSeries.C (algebraMap ℚ (Base d) c) *
          MvPowerSeries.C (MvPolynomial.C ratGoodXPlusOne) ^ powers 5 *
          ∏ i : Fin 5, elementaryBase d (i.val + 1) ^ powers i.castSucc)) =
      (polynomialTerms.map fun (c, powers) =>
        algebraMap ℚ (Base d) c * MvPolynomial.C ratGoodXPlusOne ^ powers 5 *
          ∏ i : Fin 5, (0 : Base d) ^ powers i.castSucc) := by
    refine List.map_congr_left fun t _ => ?_
    rcases t with ⟨c, powers⟩
    dsimp only [Function.comp_apply]
    rw [map_mul, map_mul, map_pow, map_prod, MvPowerSeries.constantCoeff_C,
      MvPowerSeries.constantCoeff_C]
    refine congr_arg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_pow, constantCoeff_elementaryBase (Nat.succ_pos i.val)]
  rw [hmap_eq, list_sum_constOnly d polynomialTerms, constOnlyTerms_polynomialTerms]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hC : ∀ q : ℚ, algebraMap ℚ (Base d) q = MvPolynomial.C (algebraMap ℚ R_good q) := fun _ => rfl
  simp_rw [hC, ← map_pow, ← map_mul, ← map_add]
  refine congr_arg MvPolynomial.C (Subtype.ext ?_)
  change (algebraMap ℚ (RatFunc ℚ) 32 * (RatFunc.X + 1) ^ 5 +
      (algebraMap ℚ (RatFunc ℚ) (-160) * (RatFunc.X + 1) ^ 6 +
        algebraMap ℚ (RatFunc ℚ) 205 * (RatFunc.X + 1) ^ 7)) =
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (P0Poly.comp (Polynomial.X + 1))
  rw [ratFunc_algebraMap_eq_C, ratFunc_algebraMap_eq_C, ratFunc_algebraMap_eq_C]
  have h32 : RatFunc.C (32 : ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) 32 := by
    rw [← RatFunc.algebraMap_C 32, map_ofNat]
  have h160 : RatFunc.C (-160 : ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) (-160) := by
    rw [← RatFunc.algebraMap_C (-160), map_neg, map_ofNat]
  have h205 : RatFunc.C (205 : ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) 205 := by
    rw [← RatFunc.algebraMap_C 205, map_ofNat]
  rw [h32, h160, h205, ← RatFunc.algebraMap_X]
  rw [← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_add (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_pow (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_pow (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_pow (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_mul (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_mul (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_mul (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_add (algebraMap (Polynomial ℚ) (RatFunc ℚ)),
    ← map_add (algebraMap (Polynomial ℚ) (RatFunc ℚ))]
  refine congr_arg (algebraMap (Polynomial ℚ) (RatFunc ℚ)) ?_
  simp only [P0Poly, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
    Polynomial.ofNat_comp, Polynomial.pow_comp, Polynomial.X_comp]
  ring

/-- Normalized formal factor polynomial `F1` with `constantCoeff F1 = 1`. -/
noncomputable def F1 (d : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  MvPowerSeries.C (MvPolynomial.C P0InvGood) * factorFormal d

lemma constantCoeff_F1 (d : ℕ) : MvPowerSeries.constantCoeff (F1 d) = 1 := by
  unfold F1
  rw [map_mul, MvPowerSeries.constantCoeff_C, constantCoeff_factorFormal, ← map_mul]
  have h1 : P0InvGood *
      (⟨algebraMap (Polynomial ℚ) (RatFunc ℚ) (P0Poly.comp (Polynomial.X + 1)),
        fun _ => by simp [RatFunc.denom_algebraMap]⟩ : R_good) = 1 := by
    apply Subtype.ext
    change (algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (P0Poly.comp (Polynomial.X + 1))) *
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (P0Poly.comp (Polynomial.X + 1)) = 1
    have hne : P0Poly.comp (Polynomial.X + 1) ≠ 0 := by
      intro h0
      have := congr_arg (fun q => q.eval 0) h0
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        zero_add, Polynomial.eval_zero] at this
      exact P0Poly_eval_ne_zero 0 (by simpa using this)
    rw [map_one, one_div, inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero hne)]
  rw [h1, map_one]

lemma evSeries_F1 (d n : ℕ) :
    evSeries d n (F1 d) = MvPowerSeries.C (P0Poly.eval ((n : ℚ) + 1))⁻¹ * factorPolynomial (n + 1) := by
  unfold F1
  rw [map_mul, evSeries_factorFormal]
  congr 1
  unfold evSeries
  rw [MvPowerSeries.map_C]
  congr 1
  change evBase d n (MvPolynomial.C P0InvGood) = _
  rw [evBase_C]
  exact evalGood_P0InvGood n

/-- Formal factor `F2` representing `∏_{i} (1 + X_i / (2n + 2))⁻¹` truncated at degree `d`. -/
noncomputable def F2 (d : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  ∏ i : Fin 5, ∑ k ∈ Finset.range (d + 1),
    MvPowerSeries.C (MvPolynomial.C (((-1 : ℚ) ^ k) • (inv2XPlus2Good ^ k))) * MvPowerSeries.X i ^ k

lemma constantCoeff_F2 (d : ℕ) : MvPowerSeries.constantCoeff (F2 d) = 1 := by
  unfold F2
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [map_mul, map_pow, MvPowerSeries.constantCoeff_X, zero_pow hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

lemma evSeries_F2_agree (d n : ℕ) :
    AgreeUpTo d (evSeries d n (F2 d))
      (∏ i : Fin 5, (1 + MvPowerSeries.C ((2 * (n : ℚ) + 2)⁻¹) * MvPowerSeries.X i)⁻¹) := by
  unfold F2
  rw [map_prod]
  refine AgreeUpTo.prod Finset.univ fun i _ => ?_
  have hconst : MvPowerSeries.constantCoeff
      (1 + MvPowerSeries.C ((2 * (n : ℚ) + 2)⁻¹) * MvPowerSeries.X i) ≠ 0 := by
    simp [map_add, map_one, map_mul, MvPowerSeries.constantCoeff_X]
  refine AgreeUpTo.inv_of_mul_one hconst ?_
  set c : ℚ := (2 * (n : ℚ) + 2)⁻¹
  have hmap : evSeries d n (∑ k ∈ Finset.range (d + 1),
        MvPowerSeries.C (MvPolynomial.C (((-1 : ℚ) ^ k) • (inv2XPlus2Good ^ k))) *
          MvPowerSeries.X i ^ k) =
      ∑ k ∈ Finset.range (d + 1), (- (MvPowerSeries.C c * MvPowerSeries.X i)) ^ k := by
    unfold evSeries
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, MvPowerSeries.map_C, MvPowerSeries.map_X]
    have hcoeff : (evBase d n).toRingHom
        (MvPolynomial.C (((-1 : ℚ) ^ k) • (inv2XPlus2Good ^ k))) = (-c) ^ k := by
      change evBase d n (MvPolynomial.C _) = _
      rw [evBase_C, map_smul, map_pow, evalGood_inv2XPlus2Good]
      simp only [smul_eq_mul, c]
      rw [neg_eq_neg_one_mul (2 * (n : ℚ) + 2)⁻¹, mul_pow]
    rw [hcoeff, map_pow, ← mul_pow, map_neg, neg_mul]
  rw [hmap]
  set y : ParamSeries := MvPowerSeries.C c * MvPowerSeries.X i
  have hgeom : (∑ k ∈ Finset.range (d + 1), (-y) ^ k) * (1 + y) = 1 - (-y) ^ (d + 1) := by
    have h := geom_sum_mul (-y) (d + 1)
    linear_combination -h
  rw [hgeom]
  intro p hp
  have hy0 : MvPowerSeries.constantCoeff (-y) = 0 := by
    simp [y, MvPowerSeries.constantCoeff_X]
  rw [map_sub, coeff_pow_eq_zero_of_const_zero hy0 (d + 1) p (by omega), sub_zero]

/-- Formal factor `F3` representing `∏_{i < j} ∏_{k=0}^{n-1} (1 + z_{ij}/(k+1))`. -/
noncomputable def F3 (d : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  ∏ ij ∈ pairs, expTrunc d (∑ r : Fin d,
    MvPowerSeries.C (algebraMap ℚ (Base d) ((-1 : ℚ) ^ (r.val + 2) / (r.val + 1 : ℚ)) * uVar r) *
      zPairBase d ij ^ (r.val + 1))

lemma constantCoeff_F3 (d : ℕ) : MvPowerSeries.constantCoeff (F3 d) = 1 := by
  unfold F3
  rw [map_prod]
  refine Finset.prod_eq_one fun ij _ => ?_
  apply constantCoeff_expTrunc
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_mul, map_pow, constantCoeff_zPairBase, zero_pow (Nat.succ_ne_zero r.val), mul_zero]

lemma evSeries_F3_agree (d n : ℕ) :
    AgreeUpTo d (evSeries d n (F3 d))
      (∏ ij ∈ pairs, ∏ k ∈ Finset.range n,
        (1 + MvPowerSeries.C (((k : ℚ) + 1)⁻¹) *
          (MvPowerSeries.C (1 / 2 : ℚ) * elementary 1 -
            MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2))) := by
  unfold F3
  rw [map_prod]
  refine AgreeUpTo.prod pairs fun ij _ => ?_
  set z : ParamSeries :=
    MvPowerSeries.C (1 / 2 : ℚ) * elementary 1 - MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2
  have hz0 : MvPowerSeries.constantCoeff z = 0 := by
    have hel : MvPowerSeries.constantCoeff (elementary 1) = 0 := by
      rw [← evSeries_elementaryBase d n 1]
      unfold evSeries
      rw [MvPowerSeries.constantCoeff_map, constantCoeff_elementaryBase (le_refl 1), map_zero]
    simp [z, map_sub, map_mul, hel, MvPowerSeries.constantCoeff_X]
  have h1 : AgreeUpTo d
      (∏ k ∈ Finset.range n, (1 + MvPowerSeries.C (((k : ℚ) + 1)⁻¹) * z))
      (∏ k ∈ Finset.range n, expTrunc d (logTrunc d (MvPowerSeries.C (((k : ℚ) + 1)⁻¹) * z))) :=
    AgreeUpTo.prod (Finset.range n) fun k _ =>
      (expTrunc_logTrunc d (by simp [map_mul, hz0])).symm
  have h2 : AgreeUpTo d
      (∏ k ∈ Finset.range n, expTrunc d (logTrunc d (MvPowerSeries.C (((k : ℚ) + 1)⁻¹) * z)))
      (expTrunc d (∑ k ∈ Finset.range n, logTrunc d (MvPowerSeries.C (((k : ℚ) + 1)⁻¹) * z))) :=
    expTrunc_sum (Finset.range n) d _ fun k _ => constantCoeff_logTrunc d (by simp [map_mul, hz0])
  have harg : evSeries d n (expTrunc d (∑ r : Fin d,
        MvPowerSeries.C (algebraMap ℚ (Base d) ((-1 : ℚ) ^ (r.val + 2) / (r.val + 1 : ℚ)) * uVar r) *
          zPairBase d ij ^ (r.val + 1))) =
      expTrunc d (∑ k ∈ Finset.range n, logTrunc d (MvPowerSeries.C (((k : ℚ) + 1)⁻¹) * z)) := by
    unfold evSeries
    rw [map_expTrunc (evBase d n)]
    congr 1
    rw [map_sum]
    unfold logTrunc
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, MvPowerSeries.map_C]
    have hzpair : MvPowerSeries.map (evBase d n).toRingHom (zPairBase d ij) = z :=
      evSeries_zPairBase d n ij
    rw [hzpair]
    have hcoeff : (evBase d n).toRingHom
        (algebraMap ℚ (Base d) ((-1 : ℚ) ^ (r.val + 2) / (r.val + 1 : ℚ)) * uVar r) =
        ((-1 : ℚ) ^ (r.val + 2) / (r.val + 1 : ℚ)) *
          ∑ k ∈ Finset.range n, (1 : ℚ) / ((k : ℚ) + 1) ^ (r.val + 1) := by
      change evBase d n _ = _
      rw [map_mul, AlgHom.commutes, evBase_uVar]
      rfl
    rw [hcoeff, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    simp [one_div, inv_pow]
  rw [harg]
  exact (h1.trans h2).symm

/-- Formal factor `F4` representing `∏_i ∏_{k=0}^{n-1} (1 + X_i / (2(k+1)))⁻¹`. -/
noncomputable def F4 (d : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  ∏ i : Fin 5, expTrunc d (∑ r : Fin d,
    MvPowerSeries.C (algebraMap ℚ (Base d)
      ((-1 : ℚ) ^ (r.val + 1) / ((r.val + 1 : ℚ) * (2 : ℚ) ^ (r.val + 1))) * uVar r) *
      MvPowerSeries.X i ^ (r.val + 1))

lemma constantCoeff_F4 (d : ℕ) : MvPowerSeries.constantCoeff (F4 d) = 1 := by
  unfold F4
  rw [map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  apply constantCoeff_expTrunc
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [map_mul, map_pow, MvPowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero r.val), mul_zero]

lemma evSeries_F4_agree (d n : ℕ) :
    AgreeUpTo d (evSeries d n (F4 d))
      (∏ i : Fin 5, ∏ k ∈ Finset.range n,
        (1 + MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹) := by
  unfold F4
  rw [map_prod]
  refine AgreeUpTo.prod Finset.univ fun i _ => ?_
  have h1 : AgreeUpTo d
      (∏ k ∈ Finset.range n,
        expTrunc d (negLogTrunc d (MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)))
      (∏ k ∈ Finset.range n,
        (1 + MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹) :=
    AgreeUpTo.prod (Finset.range n) fun k _ =>
      expTrunc_negLogTrunc_param d (by simp [map_mul, MvPowerSeries.constantCoeff_X])
  have h2 : AgreeUpTo d
      (∏ k ∈ Finset.range n,
        expTrunc d (negLogTrunc d (MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)))
      (expTrunc d (∑ k ∈ Finset.range n,
        negLogTrunc d (MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i))) :=
    expTrunc_sum (Finset.range n) d _ fun k _ =>
      constantCoeff_negLogTrunc d (by simp [map_mul, MvPowerSeries.constantCoeff_X])
  have harg : evSeries d n (expTrunc d (∑ r : Fin d,
        MvPowerSeries.C (algebraMap ℚ (Base d)
          ((-1 : ℚ) ^ (r.val + 1) / ((r.val + 1 : ℚ) * (2 : ℚ) ^ (r.val + 1))) * uVar r) *
          MvPowerSeries.X i ^ (r.val + 1))) =
      expTrunc d (∑ k ∈ Finset.range n,
        negLogTrunc d (MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)) := by
    unfold evSeries
    rw [map_expTrunc (evBase d n)]
    congr 1
    rw [map_sum]
    unfold negLogTrunc
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, MvPowerSeries.map_C, MvPowerSeries.map_X]
    have hcoeff : (evBase d n).toRingHom
        (algebraMap ℚ (Base d)
          ((-1 : ℚ) ^ (r.val + 1) / ((r.val + 1 : ℚ) * (2 : ℚ) ^ (r.val + 1))) * uVar r) =
        ((-1 : ℚ) ^ (r.val + 1) / ((r.val + 1 : ℚ) * (2 : ℚ) ^ (r.val + 1))) *
          ∑ k ∈ Finset.range n, (1 : ℚ) / ((k : ℚ) + 1) ^ (r.val + 1) := by
      change evBase d n _ = _
      rw [map_mul, AlgHom.commutes, evBase_uVar]
      rfl
    rw [hcoeff, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    refine congr_arg (fun q : ℚ => MvPowerSeries.C q * MvPowerSeries.X i ^ (r.val + 1)) ?_
    have hr : (r.val : ℚ) + 1 ≠ 0 := by positivity
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    push_cast
    rw [mul_inv, mul_pow, inv_pow, inv_pow]
    field_simp
  rw [harg]
  exact h2.symm.trans h1

/-- Formal factor `F5` representing `∏_i ∏_{k=0}^n (1 + X_i / (2k + 1))⁻¹`,
factored by power sums `psumBase d (r + 1)` and odd-harmonic variables `vVar r`. -/
noncomputable def F5 (d : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  ∏ r : Fin d, expTrunc d (
    MvPowerSeries.C (algebraMap ℚ (Base d) ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) * vVar r) *
      psumBase d (r.val + 1))

lemma evSeries_F5_agree (d n : ℕ) :
    AgreeUpTo d (evSeries d n (F5 d))
      (∏ i : Fin 5, ∏ k ∈ Finset.range (n + 1),
        (1 + MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹) := by
  -- Step 1: replace RHS with expTrunc of sum over i, k, r
  have h1 : AgreeUpTo d
      (∏ i : Fin 5, ∏ k ∈ Finset.range (n + 1),
        expTrunc d (negLogTrunc d (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)))
      (∏ i : Fin 5, ∏ k ∈ Finset.range (n + 1),
        (1 + MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹) :=
    AgreeUpTo.prod Finset.univ fun i _ =>
      AgreeUpTo.prod (Finset.range (n + 1)) fun k _ =>
        expTrunc_negLogTrunc_param d (by simp [map_mul, MvPowerSeries.constantCoeff_X])
  have h2 : AgreeUpTo d
      (∏ i : Fin 5, ∏ k ∈ Finset.range (n + 1),
        expTrunc d (negLogTrunc d (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)))
      (∏ i : Fin 5, expTrunc d (∑ k ∈ Finset.range (n + 1),
        negLogTrunc d (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i))) :=
    AgreeUpTo.prod Finset.univ fun i _ =>
      expTrunc_sum (Finset.range (n + 1)) d _ fun k _ =>
        constantCoeff_negLogTrunc d (by simp [map_mul, MvPowerSeries.constantCoeff_X])
  have h3 : AgreeUpTo d
      (∏ i : Fin 5, expTrunc d (∑ k ∈ Finset.range (n + 1),
        negLogTrunc d (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)))
      (expTrunc d (∑ i : Fin 5, ∑ k ∈ Finset.range (n + 1),
        negLogTrunc d (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i))) :=
    expTrunc_sum Finset.univ d _ fun i _ => by
      rw [map_sum]
      exact Finset.sum_eq_zero fun k _ =>
        constantCoeff_negLogTrunc d (by simp [map_mul, MvPowerSeries.constantCoeff_X])
  -- Step 2: compare evSeries d n (F5 d) with the same single expTrunc
  have h4 : AgreeUpTo d (evSeries d n (F5 d))
      (expTrunc d (∑ r : Fin d,
        evSeries d n (MvPowerSeries.C (algebraMap ℚ (Base d)
          ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) * vVar r) * psumBase d (r.val + 1)))) := by
    unfold F5
    rw [map_prod]
    have hmap : ∀ r : Fin d,
        evSeries d n (expTrunc d (MvPowerSeries.C (algebraMap ℚ (Base d)
          ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) * vVar r) * psumBase d (r.val + 1))) =
        expTrunc d (evSeries d n (MvPowerSeries.C (algebraMap ℚ (Base d)
          ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) * vVar r) * psumBase d (r.val + 1))) :=
      fun r => map_expTrunc (evBase d n) d _
    simp_rw [hmap]
    refine expTrunc_sum Finset.univ d _ fun r _ => ?_
    simp only [evSeries, map_mul, MvPowerSeries.constantCoeff_map, MvPowerSeries.constantCoeff_C,
      psumBase, map_sum, map_pow, MvPowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero r.val),
      Finset.sum_const_zero, mul_zero, map_zero]
  have hsum_eq :
      (∑ r : Fin d, evSeries d n (MvPowerSeries.C (algebraMap ℚ (Base d)
        ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) * vVar r) * psumBase d (r.val + 1))) =
      ∑ i : Fin 5, ∑ k ∈ Finset.range (n + 1),
        negLogTrunc d (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i) := by
    unfold negLogTrunc
    have hrhs_swap :
        (∑ i : Fin 5, ∑ k ∈ Finset.range (n + 1),
          ∑ r : Fin d, MvPowerSeries.C (algebraMap ℚ ℚ ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ))) *
            (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i) ^ (r.val + 1)) =
        ∑ r : Fin d, ∑ k ∈ Finset.range (n + 1), ∑ i : Fin 5,
          MvPowerSeries.C (((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) *
            ((2 * (k : ℚ) + 1) ^ (r.val + 1))⁻¹) * MvPowerSeries.X i ^ (r.val + 1) := by
      calc (∑ i : Fin 5, ∑ k ∈ Finset.range (n + 1), ∑ r : Fin d,
              MvPowerSeries.C (algebraMap ℚ ℚ ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ))) *
                (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i) ^ (r.val + 1))
          = ∑ i : Fin 5, ∑ r : Fin d, ∑ k ∈ Finset.range (n + 1),
              MvPowerSeries.C (algebraMap ℚ ℚ ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ))) *
                (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i) ^ (r.val + 1) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ r : Fin d, ∑ i : Fin 5, ∑ k ∈ Finset.range (n + 1),
              MvPowerSeries.C (algebraMap ℚ ℚ ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ))) *
                (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i) ^ (r.val + 1) :=
            Finset.sum_comm
        _ = ∑ r : Fin d, ∑ k ∈ Finset.range (n + 1), ∑ i : Fin 5,
              MvPowerSeries.C (algebraMap ℚ ℚ ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ))) *
                (MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i) ^ (r.val + 1) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun i _ => ?_
            rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
            simp only [Algebra.algebraMap_self, RingHom.id_apply]
            congr 2
            push_cast
            rw [inv_pow]
    rw [hrhs_swap]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold evSeries psumBase
    rw [map_mul, MvPowerSeries.map_C, map_sum]
    have hcoeff : (evBase d n).toRingHom
        (algebraMap ℚ (Base d) ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) * vVar r) =
        ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) *
          ∑ k ∈ Finset.range (n + 1), ((2 * (k : ℚ) + 1) ^ (r.val + 1))⁻¹ := by
      change evBase d n _ = _
      rw [map_mul, AlgHom.commutes, evBase_vVar]
      simp only [one_div, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hcoeff, Finset.mul_sum]
    have hpush : ∀ i : Fin 5,
        MvPowerSeries.C (∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ) * ((2 * (k : ℚ) + 1) ^ (r.val + 1))⁻¹) *
          (MvPowerSeries.map (evBase d n).toRingHom) (MvPowerSeries.X i ^ (r.val + 1)) =
        ∑ k ∈ Finset.range (n + 1),
          MvPowerSeries.C ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ) *
            ((2 * (k : ℚ) + 1) ^ (r.val + 1))⁻¹) * MvPowerSeries.X i ^ (r.val + 1) := by
      intro i
      rw [map_sum, Finset.sum_mul, map_pow, MvPowerSeries.map_X]
    rw [Finset.mul_sum]
    simp_rw [hpush]
    exact Finset.sum_comm
  rw [hsum_eq] at h4
  exact h4.trans (h3.symm.trans (h2.symm.trans h1))

/-- Full formal normalized summand `G_formal d = (F1 * F2 * F3 * F4) * F5`. -/
noncomputable def H_U (d : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  F1 d * F2 d * F3 d * F4 d

noncomputable def G_formal (d : ℕ) : MvPowerSeries (Fin 5) (Base d) :=
  H_U d * F5 d

/-- Product splitting of `∏_{j=0}^{2(n+1)-1} f(j+1)` into odd, even, and `(2n+2)` factors. -/
lemma prod_range_two_mul_succ {α : Type*} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∏ j ∈ Finset.range (2 * (n + 1)), f (j + 1)) =
      (∏ k ∈ Finset.range (n + 1), f (2 * k + 1)) *
        (∏ k ∈ Finset.range n, f (2 * (k + 1))) * f (2 * n + 2) := by
  induction n with
  | zero =>
    simp [Finset.prod_range_succ]
  | succ n ih =>
    have h1 : 2 * (n + 2) = 2 * (n + 1) + 2 := by omega
    rw [h1, Finset.prod_range_succ, Finset.prod_range_succ, ih]
    rw [Finset.prod_range_succ (fun k => f (2 * k + 1)) (n + 1)]
    rw [Finset.prod_range_succ (fun k => f (2 * (k + 1))) n]
    have ha : 2 * (n + 1) + 1 = 2 * (n + 1) + 1 := rfl
    have hb : 2 * (n + 1) + 1 + 1 = 2 * (n + 1) + 2 := by omega
    have hc : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hb, hc]
    ac_rfl

lemma mvPowerSeries_prod_inv {ι : Type*} (s : Finset ι) (f : ι → ParamSeries) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, MvPowerSeries.mul_inv_rev, ih, mul_comm]

/-- Normalization factor `S_0(n)` = constant term of `summand (n + 1)`. -/
noncomputable def S0 (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * P0Poly.eval ((n : ℚ) + 1) * (n.factorial : ℚ) ^ 10 *
    (((2 * (n + 1)).factorial : ℚ) ^ 5)⁻¹

lemma S0_ne_zero (n : ℕ) : S0 n ≠ 0 := by
  unfold S0
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (P0Poly_eval_ne_zero n)) ?_) ?_
  · exact pow_ne_zero n (by norm_num)
  · exact pow_ne_zero 10 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · exact inv_ne_zero (pow_ne_zero 5 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

lemma rising_one_add_factored (z : ParamSeries) (m : ℕ) :
    rising (1 + z) m =
      MvPowerSeries.C (m.factorial : ℚ) *
        ∏ k ∈ Finset.range m, (1 + MvPowerSeries.C (((k : ℚ) + 1)⁻¹) * z) := by
  rw [rising_one_add_eq_prod]
  have hfac : (m.factorial : ℚ) = ∏ k ∈ Finset.range m, ((k : ℚ) + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
      push_cast
      ring
  rw [hfac, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul]
  have hne : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hne, map_one, one_mul]

/-- Key approximation: `evSeries d n (G_formal d)` agrees with `C (S0 n)⁻¹ * summand (n + 1)`
on all monomials of degree `≤ d`. -/
lemma evSeries_G_formal_agree (d n : ℕ) :
    AgreeUpTo d (evSeries d n (G_formal d))
      (MvPowerSeries.C (S0 n)⁻¹ * summand (n + 1)) := by
  -- Express C (S0 n)⁻¹ * summand (n + 1) as the product of the 5 evaluated factors
  have hnorm : MvPowerSeries.C (S0 n)⁻¹ * summand (n + 1) =
      (MvPowerSeries.C (P0Poly.eval ((n : ℚ) + 1))⁻¹ * factorPolynomial (n + 1)) *
      (∏ i : Fin 5, (1 + MvPowerSeries.C ((2 * (n : ℚ) + 2)⁻¹) * MvPowerSeries.X i)⁻¹) *
      (∏ ij ∈ pairs, ∏ k ∈ Finset.range n,
        (1 + MvPowerSeries.C (((k : ℚ) + 1)⁻¹) *
          (MvPowerSeries.C (1 / 2 : ℚ) * elementary 1 -
            MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2))) *
      (∏ i : Fin 5, ∏ k ∈ Finset.range n,
        (1 + MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹) *
      (∏ i : Fin 5, ∏ k ∈ Finset.range (n + 1),
        (1 + MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹) := by
    unfold summand
    dsimp only
    simp only [Nat.add_sub_cancel]
    have hpairs_card : pairs.card = 10 := by decide
    have hnum : (∏ ij ∈ pairs,
          rising (1 + (MvPowerSeries.C (1 / 2 : ℚ) * elementary 1) -
            MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) n) =
        MvPowerSeries.C ((n.factorial : ℚ) ^ 10) *
          ∏ ij ∈ pairs, ∏ k ∈ Finset.range n,
            (1 + MvPowerSeries.C (((k : ℚ) + 1)⁻¹) *
              (MvPowerSeries.C (1 / 2 : ℚ) * elementary 1 -
                MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2)) := by
      have hterm : ∀ ij : Fin 5 × Fin 5,
          rising (1 + (MvPowerSeries.C (1 / 2 : ℚ) * elementary 1) -
            MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) n =
          MvPowerSeries.C (n.factorial : ℚ) *
            ∏ k ∈ Finset.range n,
              (1 + MvPowerSeries.C (((k : ℚ) + 1)⁻¹) *
                (MvPowerSeries.C (1 / 2 : ℚ) * elementary 1 -
                  MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2)) := by
        intro ij
        have hrew : 1 + MvPowerSeries.C (1 / 2 : ℚ) * elementary 1 -
            MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2 =
            1 + (MvPowerSeries.C (1 / 2 : ℚ) * elementary 1 -
              MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) := by ring
        rw [hrew, rising_one_add_factored]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, hpairs_card, map_pow]
    have hden : (∏ i : Fin 5, rising (1 + MvPowerSeries.X i) (2 * (n + 1)))⁻¹ =
        MvPowerSeries.C (((2 * (n + 1)).factorial : ℚ) ^ 5)⁻¹ *
          ((∏ i : Fin 5, (1 + MvPowerSeries.C ((2 * (n : ℚ) + 2)⁻¹) * MvPowerSeries.X i)⁻¹) *
           (∏ i : Fin 5, ∏ k ∈ Finset.range n,
             (1 + MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹) *
           (∏ i : Fin 5, ∏ k ∈ Finset.range (n + 1),
             (1 + MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹)) := by
      have hterm : ∀ i : Fin 5, rising (1 + MvPowerSeries.X i) (2 * (n + 1)) =
          MvPowerSeries.C ((2 * (n + 1)).factorial : ℚ) *
            ((∏ k ∈ Finset.range (n + 1),
                (1 + MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)) *
             (∏ k ∈ Finset.range n,
                (1 + MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)) *
             (1 + MvPowerSeries.C ((2 * (n : ℚ) + 2)⁻¹) * MvPowerSeries.X i)) := by
        intro i
        rw [rising_one_add_factored]
        congr 1
        have hsp := prod_range_two_mul_succ
          (fun m => (1 + MvPowerSeries.C ((m : ℚ)⁻¹) * MvPowerSeries.X i)) n
        have hcast : ∀ j : ℕ, ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := fun j => by push_cast; rfl
        simp_rw [← hcast]
        rw [hsp]
        have h2n2 : ((2 * n + 2 : ℕ) : ℚ) = 2 * (n : ℚ) + 2 := by push_cast; ring
        rw [h2n2]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← map_pow]
      rw [MvPowerSeries.mul_inv_rev, MvPowerSeries.C_inv, mul_comm _ (MvPowerSeries.C _)]
      congr 1
      rw [MvPowerSeries.mul_inv_rev, MvPowerSeries.mul_inv_rev]
      simp_rw [mvPowerSeries_prod_inv]
      ring
    rw [hnum, hden]
    have hS0 : MvPowerSeries.C (S0 n)⁻¹ * (-1 : ParamSeries) ^ n *
        MvPowerSeries.C ((n.factorial : ℚ) ^ 10) *
        MvPowerSeries.C (((2 * (n + 1)).factorial : ℚ) ^ 5)⁻¹ =
        MvPowerSeries.C (P0Poly.eval ((n : ℚ) + 1))⁻¹ := by
      have hm1 : (-1 : ParamSeries) ^ n = MvPowerSeries.C ((-1 : ℚ) ^ n) := by
        simp [map_pow]
      rw [hm1, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      unfold S0
      have h1 : (-1 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have h2 : P0Poly.eval ((n : ℚ) + 1) ≠ 0 := P0Poly_eval_ne_zero n
      have h3 : (n.factorial : ℚ) ^ 10 ≠ 0 :=
        pow_ne_zero 10 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      have h4 : (((2 * (n + 1)).factorial : ℚ) ^ 5)⁻¹ ≠ 0 :=
        inv_ne_zero (pow_ne_zero 5 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      field_simp
    set P1 : ParamSeries := ∏ ij ∈ pairs, ∏ k ∈ Finset.range n,
      (1 + MvPowerSeries.C (((k : ℚ) + 1)⁻¹) *
        (MvPowerSeries.C (1 / 2 : ℚ) * elementary 1 -
          MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2))
    set P2 : ParamSeries := ∏ i : Fin 5, (1 + MvPowerSeries.C ((2 * (n : ℚ) + 2)⁻¹) * MvPowerSeries.X i)⁻¹
    set P3 : ParamSeries := ∏ i : Fin 5, ∏ k ∈ Finset.range n,
      (1 + MvPowerSeries.C (((2 * (k + 1) : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹
    set P4 : ParamSeries := ∏ i : Fin 5, ∏ k ∈ Finset.range (n + 1),
      (1 + MvPowerSeries.C (((2 * k + 1 : ℕ) : ℚ)⁻¹) * MvPowerSeries.X i)⁻¹
    calc MvPowerSeries.C (S0 n)⁻¹ *
          ((-1 : ParamSeries) ^ n * factorPolynomial (n + 1) *
            (MvPowerSeries.C ((n.factorial : ℚ) ^ 10) * P1) *
            (MvPowerSeries.C (((2 * (n + 1)).factorial : ℚ) ^ 5)⁻¹ * (P2 * P3 * P4)))
        = (MvPowerSeries.C (S0 n)⁻¹ * (-1 : ParamSeries) ^ n *
            MvPowerSeries.C ((n.factorial : ℚ) ^ 10) *
            MvPowerSeries.C (((2 * (n + 1)).factorial : ℚ) ^ 5)⁻¹) *
          factorPolynomial (n + 1) * P2 * P1 * P3 * P4 := by ring
      _ = MvPowerSeries.C (P0Poly.eval ((n : ℚ) + 1))⁻¹ * factorPolynomial (n + 1) *
          P2 * P1 * P3 * P4 := by rw [hS0]
  rw [hnorm]
  unfold G_formal H_U
  simp only [map_mul]
  have hF1 : AgreeUpTo d (evSeries d n (F1 d))
      (MvPowerSeries.C (P0Poly.eval ((n : ℚ) + 1))⁻¹ * factorPolynomial (n + 1)) := by
    rw [evSeries_F1]
    exact AgreeUpTo.refl _
  exact (((hF1.mul (evSeries_F2_agree d n)).mul (evSeries_F3_agree d n)).mul
    (evSeries_F4_agree d n)).mul (evSeries_F5_agree d n)

/-! ## Part 5: `V`-weight extraction on `G_formal d` -/

/-- Weighted degree in the `V`-variables (`k ≥ d`) of an exponent vector in `Fin (2 * d) →₀ ℕ`. -/
def vWeight (d : ℕ) (m : Fin (2 * d) →₀ ℕ) : ℕ :=
  ∑ r : Fin d, (r.val + 1) * m ⟨d + r.val, by omega⟩

lemma vWeight_zero (d : ℕ) : vWeight d 0 = 0 := by
  simp [vWeight]

lemma vWeight_add (d : ℕ) (m₁ m₂ : Fin (2 * d) →₀ ℕ) :
    vWeight d (m₁ + m₂) = vWeight d m₁ + vWeight d m₂ := by
  unfold vWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [mul_add]

/-- A polynomial in `Base d` is `V`-free if every monomial in its support has `vWeight = 0`. -/
def IsVFree {d : ℕ} (P : Base d) : Prop :=
  ∀ m ∈ P.support, vWeight d m = 0

lemma isVFree_zero (d : ℕ) : IsVFree (0 : Base d) := by
  intro m hm; simp at hm

lemma isVFree_C {d : ℕ} (c : R_good) : IsVFree (MvPolynomial.C c : Base d) := by
  intro m hm
  by_contra hne0
  have hm0 : m ≠ 0 := fun h => hne0 (by rw [h, vWeight_zero])
  have hc0 : (MvPolynomial.C c : Base d).coeff m = 0 := by
    rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm0)]
  exact MvPolynomial.mem_support_iff.mp hm hc0

lemma isVFree_uVar {d : ℕ} (r : Fin d) : IsVFree (uVar r : Base d) := by
  intro m hm
  have h1 : m = Finsupp.single ⟨r.val, by omega⟩ 1 := by
    have := MvPolynomial.support_X (R := R_good) (n := (⟨r.val, by omega⟩ : Fin (2 * d)))
    rw [uVar, this, Finset.mem_singleton] at hm
    exact hm
  rw [h1]
  unfold vWeight
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : (⟨d + j.val, by omega⟩ : Fin (2 * d)) ≠ ⟨r.val, by omega⟩ := by
    intro heq
    have := congr_arg Fin.val heq
    dsimp at this
    omega
  simp [Finsupp.single_eq_of_ne hne]

lemma isVFree_add {d : ℕ} {P Q : Base d} (hP : IsVFree P) (hQ : IsVFree Q) :
    IsVFree (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

lemma isVFree_neg {d : ℕ} {P : Base d} (hP : IsVFree P) : IsVFree (-P) := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hP m hm

lemma isVFree_sub {d : ℕ} {P Q : Base d} (hP : IsVFree P) (hQ : IsVFree Q) :
    IsVFree (P - Q) := by
  rw [sub_eq_add_neg]
  exact isVFree_add hP (isVFree_neg hQ)

lemma isVFree_mul {d : ℕ} {P Q : Base d} (hP : IsVFree P) (hQ : IsVFree Q) :
    IsVFree (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [vWeight_add, hP m₁ hm₁, hQ m₂ hm₂]

lemma isVFree_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Base d)
    (hf : ∀ i ∈ s, IsVFree (f i)) : IsVFree (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isVFree_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isVFree_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A power series over `Base d` is `V`-free if every `coeff p` is `V`-free. -/
def SeriesVFree {d : ℕ} (F : MvPowerSeries (Fin 5) (Base d)) : Prop :=
  ∀ p : Fin 5 →₀ ℕ, IsVFree (MvPowerSeries.coeff p F)

lemma seriesVFree_C {d : ℕ} {P : Base d} (hP : IsVFree P) :
    SeriesVFree (MvPowerSeries.C P : MvPowerSeries (Fin 5) (Base d)) := by
  intro p
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact hP
  · exact isVFree_zero d

lemma seriesVFree_X {d : ℕ} (i : Fin 5) :
    SeriesVFree (MvPowerSeries.X i : MvPowerSeries (Fin 5) (Base d)) := by
  intro p
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · simpa using isVFree_C (d := d) 1
  · exact isVFree_zero d

lemma seriesVFree_add {d : ℕ} {F G : MvPowerSeries (Fin 5) (Base d)}
    (hF : SeriesVFree F) (hG : SeriesVFree G) : SeriesVFree (F + G) := by
  intro p; rw [map_add]; exact isVFree_add (hF p) (hG p)

lemma seriesVFree_sub {d : ℕ} {F G : MvPowerSeries (Fin 5) (Base d)}
    (hF : SeriesVFree F) (hG : SeriesVFree G) : SeriesVFree (F - G) := by
  intro p; rw [map_sub]; exact isVFree_sub (hF p) (hG p)

lemma seriesVFree_mul {d : ℕ} {F G : MvPowerSeries (Fin 5) (Base d)}
    (hF : SeriesVFree F) (hG : SeriesVFree G) : SeriesVFree (F * G) := by
  intro p
  rw [MvPowerSeries.coeff_mul]
  exact isVFree_sum _ _ fun q _ => isVFree_mul (hF q.1) (hG q.2)

lemma seriesVFree_pow {d : ℕ} {F : MvPowerSeries (Fin 5) (Base d)}
    (hF : SeriesVFree F) (k : ℕ) : SeriesVFree (F ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    simpa using seriesVFree_C (isVFree_C (d := d) 1)
  | succ k ih =>
    rw [pow_succ]
    exact seriesVFree_mul ih hF

lemma seriesVFree_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin 5) (Base d)) (hF : ∀ i ∈ s, SeriesVFree (F i)) :
    SeriesVFree (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro p; simp [isVFree_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact seriesVFree_add (hF a (Finset.mem_insert_self _ _))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma seriesVFree_prod {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin 5) (Base d)) (hF : ∀ i ∈ s, SeriesVFree (F i)) :
    SeriesVFree (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    simpa using seriesVFree_C (isVFree_C (d := d) 1)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact seriesVFree_mul (hF a (Finset.mem_insert_self _ _))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma seriesVFree_expTrunc {d : ℕ} {z : MvPowerSeries (Fin 5) (Base d)}
    (hz : SeriesVFree z) : SeriesVFree (expTrunc d z) := by
  unfold expTrunc
  refine seriesVFree_sum _ _ fun k _ => ?_
  exact seriesVFree_mul (seriesVFree_C (isVFree_C _)) (seriesVFree_pow hz k)

lemma seriesVFree_H_U (d : ℕ) : SeriesVFree (H_U d) := by
  have hel : ∀ k, SeriesVFree (elementaryBase d k) := fun k =>
    seriesVFree_sum _ _ fun S _ => seriesVFree_prod _ _ fun i _ => seriesVFree_X i
  have hF1 : SeriesVFree (F1 d) := by
    unfold F1 factorFormal
    refine seriesVFree_mul (seriesVFree_C (isVFree_C _)) ?_
    suffices ∀ l : List (ℚ × (Fin 6 → ℕ)), SeriesVFree
        ((l.map fun (c, powers) =>
          MvPowerSeries.C (algebraMap ℚ (Base d) c) *
            MvPowerSeries.C (MvPolynomial.C ratGoodXPlusOne) ^ powers 5 *
            ∏ i : Fin 5, elementaryBase d (i.val + 1) ^ powers i.castSucc).sum) from this _
    intro l
    induction l with
    | nil =>
      intro p
      change IsVFree (MvPowerSeries.coeff p 0)
      rw [map_zero]
      exact isVFree_zero d
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine seriesVFree_add ?_ ih
      refine seriesVFree_mul (seriesVFree_mul (seriesVFree_C (isVFree_C _))
        (seriesVFree_pow (seriesVFree_C (isVFree_C _)) _)) ?_
      exact seriesVFree_prod _ _ fun i _ => seriesVFree_pow (hel _) _
  have hF2 : SeriesVFree (F2 d) :=
    seriesVFree_prod _ _ fun i _ =>
      seriesVFree_sum _ _ fun k _ =>
        seriesVFree_mul (seriesVFree_C (isVFree_C _)) (seriesVFree_pow (seriesVFree_X i) k)
  have hF3 : SeriesVFree (F3 d) :=
    seriesVFree_prod _ _ fun ij _ =>
      seriesVFree_expTrunc <| seriesVFree_sum _ _ fun r _ =>
        seriesVFree_mul
          (seriesVFree_C (isVFree_mul (isVFree_C _) (isVFree_uVar r)))
          (seriesVFree_pow (seriesVFree_sub (seriesVFree_sub
            (seriesVFree_mul (seriesVFree_C (isVFree_C _)) (hel 1))
            (seriesVFree_X ij.1)) (seriesVFree_X ij.2)) _)
  have hF4 : SeriesVFree (F4 d) :=
    seriesVFree_prod _ _ fun i _ =>
      seriesVFree_expTrunc <| seriesVFree_sum _ _ fun r _ =>
        seriesVFree_mul
          (seriesVFree_C (isVFree_mul (isVFree_C _) (isVFree_uVar r)))
          (seriesVFree_pow (seriesVFree_X i) _)
  exact seriesVFree_mul (seriesVFree_mul (seriesVFree_mul hF1 hF2) hF3) hF4

lemma constantCoeff_H_U (d : ℕ) : MvPowerSeries.constantCoeff (H_U d) = 1 := by
  unfold H_U
  simp [map_mul, constantCoeff_F1, constantCoeff_F2, constantCoeff_F3, constantCoeff_F4]

/-- Rational power-sum polynomial `psum (Fin 5) ℚ k` coerced into `MvPowerSeries (Fin 5) (Base d)`. -/
lemma psumBase_eq_coe (d k : ℕ) :
    psumBase d k =
      ((MvPolynomial.psum (Fin 5) ℚ k).map (algebraMap ℚ (Base d))).toMvPowerSeries := by
  unfold psumBase MvPolynomial.psum
  change _ = MvPolynomial.coeToMvPowerSeries.ringHom
    ((∑ i : Fin 5, MvPolynomial.X i ^ k : MvPolynomial (Fin 5) ℚ).map (algebraMap ℚ (Base d)))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, MvPolynomial.map_X]
  change MvPowerSeries.X i ^ k = (MvPolynomial.X i : MvPolynomial (Fin 5) (Base d)).toMvPowerSeries ^ k
  rw [MvPolynomial.coe_X]

/-- Expansion of `F5 d` as a sum over `f : Fin d → Fin (d + 1)`. -/
lemma F5_expand (d : ℕ) :
    F5 d = ∑ f : Fin d → Fin (d + 1),
      MvPowerSeries.C (MvPolynomial.monomial
        (∑ r : Fin d, Finsupp.single (⟨d + r.val, by omega⟩ : Fin (2 * d)) (f r).val)
        (algebraMap ℚ R_good (∏ r : Fin d,
          (((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) ^ (f r).val *
            ((f r).val.factorial : ℚ)⁻¹)))) *
      ((∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ (f r).val).map
        (algebraMap ℚ (Base d))).toMvPowerSeries := by
  unfold F5 expTrunc
  have hfac : ∀ r : Fin d,
      (∑ k ∈ Finset.range (d + 1),
        MvPowerSeries.C (algebraMap ℚ (Base d) ((k.factorial : ℚ)⁻¹)) *
          (MvPowerSeries.C (algebraMap ℚ (Base d) ((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) *
            vVar r) * psumBase d (r.val + 1)) ^ k) =
      ∑ k : Fin (d + 1),
        MvPowerSeries.C (MvPolynomial.monomial (Finsupp.single (⟨d + r.val, by omega⟩ : Fin (2 * d)) k.val)
          (algebraMap ℚ R_good (((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) ^ k.val *
            (k.val.factorial : ℚ)⁻¹))) *
        ((MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ k.val).map
          (algebraMap ℚ (Base d))).toMvPowerSeries := by
    intro r
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← mul_assoc, ← map_pow MvPowerSeries.C, ← map_mul MvPowerSeries.C, psumBase_eq_coe]
    have hpow_coe :
        (((MvPolynomial.psum (Fin 5) ℚ (r.val + 1)).map (algebraMap ℚ (Base d))).toMvPowerSeries) ^ k.val =
        ((MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ k.val).map
          (algebraMap ℚ (Base d))).toMvPowerSeries := by
      change (MvPolynomial.coeToMvPowerSeries.ringHom
          ((MvPolynomial.psum (Fin 5) ℚ (r.val + 1)).map (algebraMap ℚ (Base d)))) ^ k.val =
        MvPolynomial.coeToMvPowerSeries.ringHom
          ((MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ k.val).map (algebraMap ℚ (Base d)))
      rw [← map_pow MvPolynomial.coeToMvPowerSeries.ringHom,
        ← map_pow (MvPolynomial.map (algebraMap ℚ (Base d)))]
    rw [hpow_coe]
    congr 2
    rw [mul_pow, vVar, MvPolynomial.X_pow_eq_monomial, ← map_pow (algebraMap ℚ (Base d)),
      ← mul_assoc, ← map_mul (algebraMap ℚ (Base d))]
    have hC : ∀ q : ℚ, algebraMap ℚ (Base d) q = MvPolynomial.C (algebraMap ℚ R_good q) := fun _ => rfl
    rw [hC, MvPolynomial.C_mul_monomial, mul_one]
    congr 1
    exact congr_arg (algebraMap ℚ R_good) (mul_comm _ _)
  simp_rw [hfac]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod MvPowerSeries.C, mvpoly_prod_monomial,
    ← map_prod (algebraMap ℚ R_good)]
  congr 1
  change (∏ r : Fin d, MvPolynomial.coeToMvPowerSeries.ringHom
      ((MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ (f r).val).map (algebraMap ℚ (Base d)))) =
    MvPolynomial.coeToMvPowerSeries.ringHom
      ((∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ (f r).val).map (algebraMap ℚ (Base d)))
  rw [← map_prod MvPolynomial.coeToMvPowerSeries.ringHom,
    ← map_prod (MvPolynomial.map (algebraMap ℚ (Base d)))]

/-- Every monomial `m` in `(coeff p (F5 d)).support` has `vWeight d m = p.degree`. -/
lemma vWeight_F5_coeff {d : ℕ} {p : Fin 5 →₀ ℕ} {m : Fin (2 * d) →₀ ℕ}
    (hm : m ∈ (MvPowerSeries.coeff p (F5 d)).support) :
    vWeight d m = p.degree := by
  rw [F5_expand, map_sum] at hm
  let gterm (f : Fin d → Fin (d + 1)) : Base d :=
    MvPowerSeries.coeff p
      (MvPowerSeries.C (MvPolynomial.monomial
        (∑ r : Fin d, Finsupp.single (⟨d + r.val, by omega⟩ : Fin (2 * d)) (f r).val)
        (algebraMap ℚ R_good (∏ r : Fin d,
          (((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) ^ (f r).val *
            ((f r).val.factorial : ℚ)⁻¹)))) *
      ((∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ (f r).val).map
        (algebraMap ℚ (Base d))).toMvPowerSeries)
  have hex : ∃ f : Fin d → Fin (d + 1), m ∈ (gterm f).support := by
    by_contra hall
    push Not at hall
    have h0 : (∑ f : Fin d → Fin (d + 1), gterm f).coeff m = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun f _ => MvPolynomial.notMem_support_iff.mp (hall f)
    exact MvPolynomial.mem_support_iff.mp hm h0
  obtain ⟨f, hf⟩ := hex
  dsimp only [gterm] at hf
  rw [MvPowerSeries.coeff_C_mul, MvPolynomial.coeff_coe, MvPolynomial.coeff_map] at hf
  have hm_eq : m = ∑ r : Fin d, Finsupp.single (⟨d + r.val, by omega⟩ : Fin (2 * d)) (f r).val := by
    have hne := MvPolynomial.mem_support_iff.mp hf
    have hC : algebraMap ℚ (Base d)
        (MvPolynomial.coeff p (∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ (f r).val)) =
        MvPolynomial.C (algebraMap ℚ R_good _) := rfl
    rw [hC, monomial_mul_C_eq, MvPolynomial.coeff_monomial] at hne
    by_contra hneq
    exact hne (if_neg (Ne.symm hneq))
  have hp_ne : MvPolynomial.coeff p
      (∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ (f r).val) ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hf
    simp at hf
  have hhom : (∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ (f r).val).IsHomogeneous
      (∑ r : Fin d, (r.val + 1) * (f r).val) := by
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun r _ => ?_
    have hps : (MvPolynomial.psum (Fin 5) ℚ (r.val + 1)).IsHomogeneous (r.val + 1) := by
      unfold MvPolynomial.psum
      exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow i _
    exact hps.pow (f r).val
  have hpdeg : p.degree = ∑ r : Fin d, (r.val + 1) * (f r).val := by
    by_contra hne
    exact hp_ne (hhom.coeff_eq_zero hne)
  rw [hpdeg, hm_eq]
  unfold vWeight
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    have hne : (⟨d + r'.val, by omega⟩ : Fin (2 * d)) ≠ ⟨d + r.val, by omega⟩ := by
      intro heq
      apply hr'
      ext
      have := congr_arg Fin.val heq
      dsimp at this
      omega
    simp [hne]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Exponent vector in `Fin (2 * d) →₀ ℕ` corresponding to a partition `a : Part5 d`,
supported on the `V`-variables `d + r` (`r < min 5 d`). -/
noncomputable def partMonomial (d : ℕ) (a : Part5 d) : Fin (2 * d) →₀ ℕ :=
  ∑ r : Fin d, Finsupp.single (⟨d + r.val, by omega⟩ : Fin (2 * d))
    (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0)

lemma partMonomial_vWeight (d : ℕ) (a : Part5 d) : vWeight d (partMonomial d a) = d := by
  unfold vWeight partMonomial
  have hterm : ∀ r : Fin d,
      (∑ r' : Fin d, Finsupp.single (⟨d + r'.val, by omega⟩ : Fin (2 * d))
        (if h : r'.val < 5 then a.1 ⟨r'.val, h⟩ else 0)) ⟨d + r.val, by omega⟩ =
      (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0) := by
    intro r
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      have hne : (⟨d + r'.val, by omega⟩ : Fin (2 * d)) ≠ ⟨d + r.val, by omega⟩ := by
        intro heq
        apply hr'
        ext
        have := congr_arg Fin.val heq
        dsimp at this
        omega
      simp [hne]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  simp_rw [hterm]
  have hzero_big : ∀ i : Fin 5, d ≤ i.val → a.1 i = 0 := by
    intro i hi
    have hle : (i.val + 1) * a.1 i ≤ d :=
      calc (i.val + 1) * a.1 i ≤ ∑ j : Fin 5, (j.val + 1) * a.1 j :=
            Finset.single_le_sum (f := fun j : Fin 5 => (j.val + 1) * a.1 j)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = d := a.2
    by_contra hne
    have : 1 ≤ a.1 i := Nat.pos_of_ne_zero hne
    have : d + 1 ≤ (i.val + 1) * a.1 i := by nlinarith
    omega
  have h1 : (∑ r : Fin d, (r.val + 1) * (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin d => r.val < 5),
        (r.val + 1) * (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp [hr]
  have h2 : (∑ i : Fin 5, (i.val + 1) * a.1 i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < d), (i.val + 1) * a.1 i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [hzero_big i hi, mul_zero]
  have hbij : (∑ r ∈ Finset.univ.filter (fun r : Fin d => r.val < 5),
        (r.val + 1) * (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < d), (i.val + 1) * a.1 i := by
    refine Finset.sum_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin 5)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact r.2
    · intro r₁ _ r₂ _ heq
      exact Fin.ext (congr_arg (Fin.val : Fin 5 → ℕ) heq)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.val, hi⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact i.2
    · intro r hr
      have hlt : r.val < 5 := (Finset.mem_filter.mp hr).2
      simp [hlt]
  calc (∑ r : Fin d, (r.val + 1) * (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0))
      = ∑ i : Fin 5, (i.val + 1) * a.1 i := by rw [h1, hbij, ← h2]
    _ = d := a.2

/-- Nonzero scalar factor associated to a partition `a : Part5 d` in `F5 d`. -/
noncomputable def partScale (d : ℕ) (a : Part5 d) : ℚ :=
  ∏ r : Fin d,
    (((-1 : ℚ) ^ (r.val + 1) / (r.val + 1 : ℚ)) ^ (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0) *
      ((if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0).factorial : ℚ)⁻¹)

lemma partScale_ne_zero (d : ℕ) (a : Part5 d) : partScale d a ≠ 0 := by
  unfold partScale
  refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
  refine mul_ne_zero (pow_ne_zero _ ?_) (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

lemma prod_psum_partMonomial (d : ℕ) (a : Part5 d) :
    (∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^
        (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0)) =
      ∏ i : Fin 5, MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ a.1 i := by
  have hzero_big : ∀ i : Fin 5, d ≤ i.val → a.1 i = 0 := by
    intro i hi
    have hle : (i.val + 1) * a.1 i ≤ d :=
      calc (i.val + 1) * a.1 i ≤ ∑ j : Fin 5, (j.val + 1) * a.1 j :=
            Finset.single_le_sum (f := fun j : Fin 5 => (j.val + 1) * a.1 j)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = d := a.2
    by_contra hne
    have : 1 ≤ a.1 i := Nat.pos_of_ne_zero hne
    have : d + 1 ≤ (i.val + 1) * a.1 i := by nlinarith
    omega
  have h1 : (∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^
        (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0)) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin d => r.val < 5),
        MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^
          (if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0) := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun r _ hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp [hr]
  have h2 : (∏ i : Fin 5, MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ a.1 i) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin 5 => i.val < d),
        MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ a.1 i := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    rw [hzero_big i hi, pow_zero]
  rw [h1, h2]
  refine Finset.prod_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin 5)) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact r.2
  · intro r₁ _ r₂ _ heq
    exact Fin.ext (congr_arg (Fin.val : Fin 5 → ℕ) heq)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val, hi⟩, ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact i.2
  · intro r hr
    have hlt : r.val < 5 := (Finset.mem_filter.mp hr).2
    simp [hlt]

/-- Extracting the `partMonomial d a` coefficient from `coeff p (G_formal d)` for `p.degree = d`
gives `partScale d a` times the `p`-th coefficient of `∏_{i : Fin 5} psum (i + 1) ^ a.1 i`. -/
lemma coeff_partMonomial_G_formal {d : ℕ} {p : Fin 5 →₀ ℕ} (hp : p.degree = d) (a : Part5 d) :
    (MvPowerSeries.coeff p (G_formal d)).coeff (partMonomial d a) =
      algebraMap ℚ R_good
        (partScale d a *
          MvPolynomial.coeff p (∏ i : Fin 5, MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ a.1 i)) := by
  -- Step 1: Only q = (0, p) contributes to coeff (partMonomial d a) in H_U * F5
  unfold G_formal
  rw [MvPowerSeries.coeff_mul, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (0, p)]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_H_U, one_mul]
    -- Step 2: Evaluate (coeff p (F5 d)).coeff (partMonomial d a) via F5_expand
    rw [F5_expand, map_sum, MvPolynomial.coeff_sum]
    let f₀ : Fin d → Fin (d + 1) := fun r =>
      ⟨if h : r.val < 5 then a.1 ⟨r.val, h⟩ else 0, by
        split_ifs with h
        · exact partM_bound a ⟨r.val, h⟩
        · exact Nat.succ_pos d⟩
    rw [Finset.sum_eq_single f₀]
    · rw [MvPowerSeries.coeff_C_mul, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
      have hC : algebraMap ℚ (Base d)
          (MvPolynomial.coeff p
            (∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ (f₀ r).val)) =
          MvPolynomial.C (algebraMap ℚ R_good _) := rfl
      rw [hC, monomial_mul_C_eq, MvPolynomial.coeff_monomial]
      have hmon_eq : (∑ r : Fin d, Finsupp.single (⟨d + r.val, by omega⟩ : Fin (2 * d)) (f₀ r).val) =
          partMonomial d a := rfl
      rw [if_pos hmon_eq, ← map_mul]
      congr 1
      rw [prod_psum_partMonomial d a]
      rfl
    · intro f _ hf
      rw [MvPowerSeries.coeff_C_mul, MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
      have hC : algebraMap ℚ (Base d)
          (MvPolynomial.coeff p
            (∏ r : Fin d, MvPolynomial.psum (Fin 5) ℚ (r.val + 1) ^ (f r).val)) =
          MvPolynomial.C (algebraMap ℚ R_good _) := rfl
      rw [hC, monomial_mul_C_eq, MvPolynomial.coeff_monomial]
      have hne : (∑ r : Fin d, Finsupp.single (⟨d + r.val, by omega⟩ : Fin (2 * d)) (f r).val) ≠
          partMonomial d a := by
        intro heq
        apply hf
        funext r
        ext
        have hr := congr_arg (fun g : Fin (2 * d) →₀ ℕ => g ⟨d + r.val, by omega⟩) heq
        have heval : ∀ g : Fin d → ℕ,
            (∑ r' : Fin d, Finsupp.single (⟨d + r'.val, by omega⟩ : Fin (2 * d)) (g r'))
              ⟨d + r.val, by omega⟩ = g r := by
          intro g
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'
            have hidx : (⟨d + r'.val, by omega⟩ : Fin (2 * d)) ≠ ⟨d + r.val, by omega⟩ := by
              intro h1; apply hr'; ext
              have := congr_arg Fin.val h1; dsimp at this; omega
            simp [hidx]
          · intro hr0; exact absurd (Finset.mem_univ r) hr0
        change (∑ r' : Fin d, Finsupp.single (⟨d + r'.val, by omega⟩ : Fin (2 * d)) (f r').val)
            ⟨d + r.val, by omega⟩ =
          (∑ r' : Fin d, Finsupp.single (⟨d + r'.val, by omega⟩ : Fin (2 * d)) (f₀ r').val)
            ⟨d + r.val, by omega⟩ at hr
        rw [heval, heval] at hr
        exact hr
      rw [if_neg hne]
    · intro hf₀
      exact absurd (Finset.mem_univ f₀) hf₀
  · intro q hq hqne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_contra hnonzero
    have hmem : partMonomial d a ∈
        (MvPowerSeries.coeff q.1 (H_U d) * MvPowerSeries.coeff q.2 (F5 d)).support :=
      MvPolynomial.mem_support_iff.mpr hnonzero
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmem) with ⟨m₁, hm₁, m₂, hm₂, hsum⟩
    have hw1 : vWeight d m₁ = 0 := seriesVFree_H_U d q.1 m₁ hm₁
    have hw2 : vWeight d m₂ = q.2.degree := vWeight_F5_coeff hm₂
    have hw : d = q.2.degree := by
      calc d = vWeight d (partMonomial d a) := (partMonomial_vWeight d a).symm
        _ = vWeight d (m₁ + m₂) := by rw [hsum]
        _ = vWeight d m₁ + vWeight d m₂ := vWeight_add d m₁ m₂
        _ = q.2.degree := by rw [hw1, hw2, zero_add]
    have hdeg_add : q.1.degree + q.2.degree = d := by rw [← map_add, hq, hp]
    have hq1_deg : q.1.degree = 0 := by omega
    have hq1_zero : q.1 = 0 := finsupp_eq_zero_of_degree_zero hq1_deg
    apply hqne
    rcases q with ⟨q1, q2⟩
    dsimp only at hq1_zero hq
    subst hq1_zero
    rw [zero_add] at hq
    rw [hq]
  · intro hnot
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add p)) hnot

/-! ## Part 6: Newton's identities, FTSP, and linear independence of `antitoneCoeffSeq d` -/

/-- Two antitone tuples on `Fin 5` in the same `S_5`-orbit are equal. -/
lemma antitone_eq_of_perm {p q : Fin 5 → ℕ} (hp : Antitone p) (hq : Antitone q)
    (σ : Equiv.Perm (Fin 5)) (h : ∀ i, p (σ i) = q i) : p = q := by
  by_contra hne
  have hex : ∃ i : Fin 5, p i ≠ q i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  -- Pick the first index where p and q differ; by symmetry assume p i₀ > q i₀
  have hgt_imp : ∀ (a b : Fin 5 → ℕ), Antitone a → Antitone b →
      ∀ (τ : Equiv.Perm (Fin 5)), (∀ i, a (τ i) = b i) →
      ∀ i₀ : Fin 5, b i₀ < a i₀ → False := by
    intro a b ha hb τ hτ i₀ hlt
    let x := a i₀
    let Sa : Finset (Fin 5) := Finset.univ.filter (fun j => x ≤ a j)
    let Sb : Finset (Fin 5) := Finset.univ.filter (fun j => x ≤ b j)
    have hcard_eq : Sa.card = Sb.card := by
      refine Finset.card_bij (fun j _ => τ.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [← hτ (τ.symm j), Equiv.apply_symm_apply]
        exact hj
      · intro j₁ _ j₂ _ h1
        exact τ.symm.injective h1
      · intro k hk
        refine ⟨τ k, ?_, Equiv.symm_apply_apply τ k⟩
        simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rwa [hτ k]
    have hSa_ge : i₀.val + 1 ≤ Sa.card := by
      have hsub : Finset.Iic i₀ ⊆ Sa := by
        intro j hj
        simp only [Finset.mem_Iic] at hj
        simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ha hj
      have hcard_Iic : (Finset.Iic i₀).card = i₀.val + 1 := by
        simp [Fin.card_Iic]
      rw [← hcard_Iic]
      exact Finset.card_le_card hsub
    have hSb_le : Sb.card ≤ i₀.val := by
      have hsub : Sb ⊆ Finset.Iio i₀ := by
        intro j hj
        simp only [Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Iio]
        by_contra hge
        have hle : i₀ ≤ j := not_lt.mp hge
        have : b j ≤ b i₀ := hb hle
        omega
      have hcard_Iio : (Finset.Iio i₀).card = i₀.val := by
        simp [Fin.card_Iio]
      rw [← hcard_Iio]
      exact Finset.card_le_card hsub
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  rcases lt_or_gt_of_ne hi₀ with hlt | hgt
  · exact hgt_imp q p hq hp σ.symm (fun i => by rw [← h (σ.symm i), Equiv.apply_symm_apply]) i₀ hlt
  · exact hgt_imp p q hp hq σ h i₀ hgt

/-- Every symmetric polynomial in `MvPolynomial (Fin 5) ℚ` lies in the `ℚ`-subalgebra
generated by the first five power sums `p_1, …, p_5`. -/
lemma isSymmetric_mem_adjoin_psum {F : MvPolynomial (Fin 5) ℚ} (hF : F.IsSymmetric) :
    F ∈ Algebra.adjoin ℚ (Set.range fun i : Fin 5 => MvPolynomial.psum (Fin 5) ℚ (i.val + 1)) := by
  let P := Algebra.adjoin ℚ (Set.range fun i : Fin 5 => MvPolynomial.psum (Fin 5) ℚ (i.val + 1))
  have hesymm_mem : ∀ k ≤ 5, MvPolynomial.esymm (Fin 5) ℚ k ∈ P := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk5
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [MvPolynomial.esymm_zero]
        exact P.one_mem
      · have hnewt := MvPolynomial.mul_esymm_eq_sum (Fin 5) ℚ k
        have hrhs : (-1 : MvPolynomial (Fin 5) ℚ) ^ (k + 1) *
            ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1) ^ a.1 * MvPolynomial.esymm (Fin 5) ℚ a.1 * MvPolynomial.psum (Fin 5) ℚ a.2 ∈ P := by
          refine P.mul_mem (P.pow_mem (P.neg_mem P.one_mem) _) (P.sum_mem fun a ha => ?_)
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
          refine P.mul_mem (P.mul_mem (P.pow_mem (P.neg_mem P.one_mem) _) ?_) ?_
          · exact ih a.1 ha.2 (by omega)
          · have ha2_pos : 1 ≤ a.2 := by omega
            have ha2_le : a.2 ≤ 5 := by omega
            have hmem_range : MvPolynomial.psum (Fin 5) ℚ a.2 ∈
                Set.range fun i : Fin 5 => MvPolynomial.psum (Fin 5) ℚ (i.val + 1) :=
              ⟨⟨a.2 - 1, by omega⟩, by dsimp; congr 1; omega⟩
            exact Algebra.subset_adjoin hmem_range
        rw [← hnewt] at hrhs
        have hsmul : ((k : ℚ)⁻¹) • ((k : MvPolynomial (Fin 5) ℚ) * MvPolynomial.esymm (Fin 5) ℚ k) =
            MvPolynomial.esymm (Fin 5) ℚ k := by
          rw [Algebra.smul_def, ← mul_assoc]
          have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hkpos)
          have h1 : algebraMap ℚ (MvPolynomial (Fin 5) ℚ) (k : ℚ)⁻¹ *
              (k : MvPolynomial (Fin 5) ℚ) = 1 := by
            rw [show (k : MvPolynomial (Fin 5) ℚ) = algebraMap ℚ _ (k : ℚ) by simp,
              ← map_mul, inv_mul_cancel₀ hkne, map_one]
          rw [h1, one_mul]
        rw [← hsmul]
        exact P.smul_mem hrhs _
  obtain ⟨q, hq⟩ := (MvPolynomial.esymmAlgHom_fin_bijective ℚ 5).2 ⟨F, hF⟩
  have hF_eq : F = MvPolynomial.aeval (fun i : Fin 5 => MvPolynomial.esymm (Fin 5) ℚ (i.val + 1)) q := by
    have hval : (MvPolynomial.esymmAlgHom (Fin 5) ℚ 5 q).1 = F := congr_arg Subtype.val hq
    rw [← hval]
    clear hq hval
    induction q using MvPolynomial.induction_on with
    | C r =>
      simp [MvPolynomial.esymmAlgHom]
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Subalgebra.coe_add, hp₁, hp₂]
    | mul_X p i hp =>
      rw [map_mul, Subalgebra.coe_mul, hp]
      simp only [MvPolynomial.aeval_X, MvPolynomial.esymmAlgHom]
      rw [map_mul, MvPolynomial.aeval_X]
  rw [hF_eq]
  clear hq hF_eq
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C]
    exact P.algebraMap_mem r
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add]
    exact P.add_mem hp₁ hp₂
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact P.mul_mem hp (hesymm_mem (i.val + 1) (by omega))

/-- Linear independence of the antitone degree-`d` coefficient sequences of `summand (n + 1)`. -/
theorem linearIndependent_antitoneCoeffSeq (d : ℕ) :
    LinearIndependent ℚ (antitoneCoeffSeq d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Step 1: Build Φ ∈ Base d from the linear combination and show evBase d n Φ = 0 for all n
  let Φ : Base d :=
    ∑ q : AntitoneDeg5 d, MvPolynomial.C (algebraMap ℚ R_good (c q)) *
      MvPowerSeries.coeff q.1 (G_formal d)
  have hΦ_ev : ∀ n : ℕ, evBase d n Φ = 0 := by
    intro n
    unfold Φ
    rw [map_sum]
    have hterm : ∀ q : AntitoneDeg5 d,
        evBase d n (MvPolynomial.C (algebraMap ℚ R_good (c q)) *
          MvPowerSeries.coeff q.1 (G_formal d)) =
        c q * ((S0 n)⁻¹ * antitoneCoeffSeq d q n) := by
      intro q
      rw [map_mul]
      have hC : evBase d n (MvPolynomial.C (algebraMap ℚ R_good (c q))) = c q := by
        rw [evBase_C, AlgHom.commutes]
        rfl
      have hG : evBase d n (MvPowerSeries.coeff q.1 (G_formal d)) =
          (S0 n)⁻¹ * antitoneCoeffSeq d q n := by
        have h1 : evBase d n (MvPowerSeries.coeff q.1 (G_formal d)) =
            MvPowerSeries.coeff q.1 (evSeries d n (G_formal d)) := by
          unfold evSeries
          rw [MvPowerSeries.coeff_map]
          rfl
        rw [h1, evSeries_G_formal_agree d n q.1 (le_of_eq q.2.1), MvPowerSeries.coeff_C_mul]
        rfl
      rw [hC, hG]
    simp_rw [hterm]
    have hpull : (∑ q : AntitoneDeg5 d, c q * ((S0 n)⁻¹ * antitoneCoeffSeq d q n)) =
        (S0 n)⁻¹ * ∑ q : AntitoneDeg5 d, c q * antitoneCoeffSeq d q n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hpull]
    have hcn : (∑ q : AntitoneDeg5 d, c q * antitoneCoeffSeq d q n) = 0 := by
      have := congr_fun hc n
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hcn, mul_zero]
  -- Step 2: Lift Φ to MvPolynomial (Fin (2 * d)) (RatFunc ℚ) and apply Additive Ostrowski
  have hΦ_zero : Φ = 0 := by
    let Φ_rat : MvPolynomial (Fin (2 * d)) (RatFunc ℚ) :=
      MvPolynomial.map R_good.val.toRingHom Φ
    have hvan : ∀ n : ℕ, evalPolyAt d Φ_rat n = 0 := by
      intro n
      let emb : R_good →+* NoPoleSubring n :=
        { toFun := fun f => ⟨f.1, f.2 n⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hlift : Φ_rat = MvPolynomial.map (NoPoleSubring n).subtype (MvPolynomial.map emb Φ) := by
        rw [MvPolynomial.map_map]
        rfl
      rw [hlift, evalPolyAt_eq_of_lift, MvPolynomial.eval₂_map]
      exact hΦ_ev n
    have hΦ_rat_zero : Φ_rat = 0 := additive_ostrowski_harmonic d Φ_rat ⟨0, fun n _ => hvan n⟩
    have hinj : Function.Injective (MvPolynomial.map R_good.val.toRingHom :
        Base d → MvPolynomial (Fin (2 * d)) (RatFunc ℚ)) :=
      MvPolynomial.map_injective _ Subtype.val_injective
    exact hinj (by simpa [Φ_rat] using hΦ_rat_zero)
  -- Step 3: Define the ℚ-linear functional Λ on MvPolynomial (Fin 5) ℚ
  let Λ : MvPolynomial (Fin 5) ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun F => ∑ q : AntitoneDeg5 d, c q * MvPolynomial.coeff q.1 F
      map_add' := fun F G => by
        simp only [MvPolynomial.coeff_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r F => by
        simp only [MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring }
  -- Step 4: Λ kills every product of power sums ∏_{i : Fin 5} psum (i + 1) ^ e i
  have hΛ_psum_prod : ∀ e : Fin 5 → ℕ,
      Λ (∏ i : Fin 5, MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ e i) = 0 := by
    intro e
    by_cases hdeg : ∑ i : Fin 5, (i.val + 1) * e i = d
    · let a : Part5 d := ⟨e, hdeg⟩
      have hcoeff0 : Φ.coeff (partMonomial d a) = 0 := by
        rw [hΦ_zero, MvPolynomial.coeff_zero]
      have hcalc : Φ.coeff (partMonomial d a) =
          algebraMap ℚ R_good
            (partScale d a * Λ (∏ i : Fin 5, MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ e i)) := by
        unfold Φ
        rw [MvPolynomial.coeff_sum]
        have hterm : ∀ q : AntitoneDeg5 d,
            (MvPolynomial.C (algebraMap ℚ R_good (c q)) *
              MvPowerSeries.coeff q.1 (G_formal d)).coeff (partMonomial d a) =
            algebraMap ℚ R_good
              (partScale d a * (c q * MvPolynomial.coeff q.1
                (∏ i : Fin 5, MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ e i))) := by
          intro q
          rw [MvPolynomial.coeff_C_mul, coeff_partMonomial_G_formal q.2.1 a, ← map_mul]
          congr 1
          ring
        simp_rw [hterm, ← map_sum]
        congr 1
        dsimp only [Λ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.mul_sum]
      rw [hcalc] at hcoeff0
      have hinj : Function.Injective (algebraMap ℚ R_good) := by
        intro x y hxy
        have h1 := congr_arg Subtype.val hxy
        change algebraMap ℚ (RatFunc ℚ) x = algebraMap ℚ (RatFunc ℚ) y at h1
        rw [ratFunc_algebraMap_eq_C, ratFunc_algebraMap_eq_C] at h1
        exact RatFunc.C_injective h1
      have hmul0 : partScale d a *
          Λ (∏ i : Fin 5, MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ e i) = 0 :=
        hinj (by simpa using hcoeff0)
      exact (mul_eq_zero.mp hmul0).resolve_left (partScale_ne_zero d a)
    · -- Wrong homogeneous degree: every degree-d coefficient is 0
      have hhom : (∏ i : Fin 5, MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ e i).IsHomogeneous
          (∑ i : Fin 5, (i.val + 1) * e i) := by
        refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => ?_
        have hps : (MvPolynomial.psum (Fin 5) ℚ (i.val + 1)).IsHomogeneous (i.val + 1) := by
          unfold MvPolynomial.psum
          exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_X_pow j _
        exact hps.pow (e i)
      dsimp only [Λ, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hne : q.1.degree ≠ ∑ i : Fin 5, (i.val + 1) * e i := by
        rw [q.2.1]
        exact Ne.symm hdeg
      rw [hhom.coeff_eq_zero hne, mul_zero]
  -- Step 5: Λ kills every polynomial in the subalgebra generated by psum 1..5, hence every symmetric F
  have hΛ_symm : ∀ F : MvPolynomial (Fin 5) ℚ, F.IsSymmetric → Λ F = 0 := by
    intro F hF
    have hmem := isSymmetric_mem_adjoin_psum hF
    let ψ : MvPolynomial (Fin 5) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ :=
      MvPolynomial.aeval (fun i : Fin 5 => MvPolynomial.psum (Fin 5) ℚ (i.val + 1))
    have hrange : Algebra.adjoin ℚ (Set.range fun i : Fin 5 => MvPolynomial.psum (Fin 5) ℚ (i.val + 1)) =
        ψ.range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
    rw [hrange] at hmem
    rcases hmem with ⟨g, rfl⟩
    rw [g.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    change Λ (MvPolynomial.aeval (fun i : Fin 5 => MvPolynomial.psum (Fin 5) ℚ (i.val + 1))
      (MvPolynomial.monomial e (g.coeff e))) = 0
    rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, map_smul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hΛ_psum_prod (fun i => e i), smul_zero]
  -- Step 6: Evaluate Λ on the monomial symmetric polynomial of each μ : AntitoneDeg5 d
  intro μ
  let m_μ : MvPolynomial (Fin 5) ℚ :=
    ∑ σ : Equiv.Perm (Fin 5), MvPolynomial.monomial (μ.1.equivMapDomain σ) (1 : ℚ)
  have hm_symm : m_μ.IsSymmetric := by
    intro τ
    unfold m_μ
    rw [map_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin 5),
        MvPolynomial.rename τ (MvPolynomial.monomial (μ.1.equivMapDomain σ) (1 : ℚ)) =
          MvPolynomial.monomial (μ.1.equivMapDomain (τ * σ)) (1 : ℚ) := by
      intro σ
      rw [MvPolynomial.rename_monomial]
      refine congr_arg (fun d => MvPolynomial.monomial d (1 : ℚ)) ?_
      ext i
      rw [Finsupp.mapDomain_equiv_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
      rfl
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin 5) => MvPolynomial.monomial (μ.1.equivMapDomain σ) (1 : ℚ))
  have hzero := hΛ_symm m_μ hm_symm
  dsimp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at hzero
  rw [Finset.sum_eq_single μ] at hzero
  · have hpos : 0 < MvPolynomial.coeff μ.1 m_μ := by
      unfold m_μ
      rw [MvPolynomial.coeff_sum]
      have hnonneg : ∀ σ : Equiv.Perm (Fin 5),
          0 ≤ MvPolynomial.coeff μ.1 (MvPolynomial.monomial (μ.1.equivMapDomain σ) (1 : ℚ)) := by
        intro σ
        rw [MvPolynomial.coeff_monomial]
        split_ifs <;> norm_num
      have hone_dom : μ.1.equivMapDomain (1 : Equiv.Perm (Fin 5)) = μ.1 := by
        ext i
        rw [Finsupp.equivMapDomain_apply]
        rfl
      have hone : (1 : ℚ) ≤
          ∑ σ : Equiv.Perm (Fin 5),
            MvPolynomial.coeff μ.1 (MvPolynomial.monomial (μ.1.equivMapDomain σ) (1 : ℚ)) := by
        calc (1 : ℚ) = MvPolynomial.coeff μ.1 (MvPolynomial.monomial (μ.1.equivMapDomain 1) (1 : ℚ)) := by
              rw [hone_dom, MvPolynomial.coeff_monomial, if_pos rfl]
          _ ≤ ∑ σ : Equiv.Perm (Fin 5),
                MvPolynomial.coeff μ.1 (MvPolynomial.monomial (μ.1.equivMapDomain σ) (1 : ℚ)) :=
              Finset.single_le_sum (fun σ _ => hnonneg σ) (Finset.mem_univ (1 : Equiv.Perm (Fin 5)))
      linarith
    exact (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hpos)
  · intro q _ hqne
    have hcoeff0 : MvPolynomial.coeff q.1 m_μ = 0 := by
      unfold m_μ
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        apply hqne
        apply Subtype.ext
        ext i
        have hperm : ∀ j, μ.1 (σ.symm j) = q.1 j := by
          intro j
          have := congr_arg (fun g : Fin 5 →₀ ℕ => g j) heq
          simpa [Finsupp.equivMapDomain_apply] using this
        exact (antitone_eq_of_perm μ.2.2 q.2.2 σ.symm hperm).symm ▸ rfl
      · rfl
    rw [hcoeff0, mul_zero]
  · intro hμ
    exact absurd (Finset.mem_univ μ) hμ

/-! ## Part 7: Final assembly -/

theorem finrank_coefficientSpace (d : ℕ) :
    Module.finrank ℚ (coefficientSpace d) = Fintype.card (Part5 d) := by
  rw [coefficientSpace_eq_span_antitone d, finrank_span_eq_card (linearIndependent_antitoneCoeffSeq d),
    card_antitoneDeg5_eq_card_part5 d]

theorem main_proof :
    dimensionSeries =
      (∏ k ∈ Finset.Icc 1 5, (1 - PowerSeries.X ^ k : PowerSeries ℚ))⁻¹ := by
  rw [inv_prod_one_sub_X_pow_eq_partSeries]
  ext d
  simp only [dimensionSeries, partSeries, PowerSeries.coeff_mk, finrank_coefficientSpace]

end OMA.Arxiv260208721

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_08721.main := by
  exact OMA.Arxiv260208721.main_proof

