import OMAStatements.S_arxiv_2102_11836

/-!
# Disproof of real-rootedness of stack-sorting descent polynomials

We construct an explicit permutation `π` of length 111 whose stack-sorting fiber descent
polynomial `fertPoly 111 π` factors as `X ^ 41 * (1 + X) ^ 30 * F (X / (1 + X) ^ 2)` for an
explicit degree-14 polynomial `F` violating Laguerre's inequality `F'(-9/35)^2 - F(-9/35)F''(-9/35) ≥ 0`.
-/

namespace OMA.S_arxiv_2102_11836_Proof

section GammaAndLaguerre

open Polynomial

/-- `HasGammaDeg m p` holds when every nonzero coefficient `p.coeff j` satisfies `2 * j ≤ m`. -/
def HasGammaDeg (m : ℕ) (p : Polynomial ℝ) : Prop :=
  ∀ j, p.coeff j ≠ 0 → 2 * j ≤ m

/-- Expansion of `p(X / (1 + X)^2) * (1 + X)^m` as a polynomial in `ℝ[X]`. -/
noncomputable def gammaEval (m : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m / 2 + 1),
    Polynomial.C (p.coeff j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (m - 2 * j)

lemma HasGammaDeg.mono {m₁ m₂ : ℕ} {p : Polynomial ℝ} (hm : m₁ ≤ m₂)
    (hp : HasGammaDeg m₁ p) : HasGammaDeg m₂ p := fun j hj => le_trans (hp j hj) hm

lemma HasGammaDeg.zero {m : ℕ} : HasGammaDeg m 0 := by
  intro j hj
  simp at hj

lemma HasGammaDeg.one {m : ℕ} : HasGammaDeg m 1 := by
  intro j hj
  rw [Polynomial.coeff_one] at hj
  split_ifs at hj with h
  · subst h; simp
  · exact absurd rfl hj

lemma HasGammaDeg.add {m : ℕ} {p q : Polynomial ℝ}
    (hp : HasGammaDeg m p) (hq : HasGammaDeg m q) : HasGammaDeg m (p + q) := by
  intro j hj
  rw [Polynomial.coeff_add] at hj
  by_cases hpj : p.coeff j = 0
  · exact hq j (by simpa [hpj] using hj)
  · exact hp j hpj

lemma HasGammaDeg.sum {ι : Type*} {s : Finset ι} {m : ℕ} {f : ι → Polynomial ℝ}
    (hf : ∀ i ∈ s, HasGammaDeg m (f i)) : HasGammaDeg m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using HasGammaDeg.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma HasGammaDeg.mul {m₁ m₂ : ℕ} {p q : Polynomial ℝ}
    (hp : HasGammaDeg m₁ p) (hq : HasGammaDeg m₂ q) : HasGammaDeg (m₁ + m₂) (p * q) := by
  intro k hk
  rw [Polynomial.coeff_mul] at hk
  obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hi : p.coeff i ≠ 0 := fun h => hne (by simp [h])
  have hj : q.coeff j ≠ 0 := fun h => hne (by simp [h])
  have hmem : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have h1 := hp i hi
  have h2 := hq j hj
  omega

lemma HasGammaDeg.X_mul {m : ℕ} {p : Polynomial ℝ}
    (hp : HasGammaDeg m p) : HasGammaDeg (m + 2) (Polynomial.X * p) := by
  intro j hj
  cases j with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul] at hj
    have hk := hp k hj
    omega

lemma HasGammaDeg.natDegree_lt {m : ℕ} {p : Polynomial ℝ}
    (hp : HasGammaDeg m p) : p.natDegree < m / 2 + 1 := by
  by_cases h0 : p = 0
  · subst h0; simp
  · have hle := hp p.natDegree (Polynomial.leadingCoeff_ne_zero.mpr h0)
    omega

lemma gammaEval_zero (m : ℕ) : gammaEval m 0 = 0 := by
  simp [gammaEval]

lemma gammaEval_one (m : ℕ) : gammaEval m 1 = (1 + Polynomial.X) ^ m := by
  unfold gammaEval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [Polynomial.coeff_one, hb]
  · simp

lemma gammaEval_add (m : ℕ) (p q : Polynomial ℝ) :
    gammaEval m (p + q) = gammaEval m p + gammaEval m q := by
  simp only [gammaEval, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

lemma gammaEval_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → Polynomial ℝ) :
    gammaEval m (∑ i ∈ s, f i) = ∑ i ∈ s, gammaEval m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [gammaEval_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, gammaEval_add, ih]

lemma gammaEval_succ {m : ℕ} {p : Polynomial ℝ} (hp : HasGammaDeg m p) :
    (1 + Polynomial.X) * gammaEval m p = gammaEval (m + 1) p := by
  unfold gammaEval
  rw [Finset.mul_sum]
  have h1 :
      ∑ j ∈ Finset.range (m / 2 + 1),
          (1 + Polynomial.X) * (Polynomial.C (p.coeff j) * Polynomial.X ^ j *
            (1 + Polynomial.X) ^ (m - 2 * j)) =
        ∑ j ∈ Finset.range (m / 2 + 1),
          Polynomial.C (p.coeff j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (m + 1 - 2 * j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : 2 * j ≤ m := by
      rw [Finset.mem_range] at hj
      omega
    have hexp : m + 1 - 2 * j = (m - 2 * j) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [h1]
  have hsub : m / 2 + 1 ≤ (m + 1) / 2 + 1 := by omega
  refine Finset.sum_subset (f := fun j => Polynomial.C (p.coeff j) * Polynomial.X ^ j *
    (1 + Polynomial.X) ^ (m + 1 - 2 * j)) (Finset.range_mono hsub) ?_
  intro j hj hjn
  rw [Finset.mem_range] at hj hjn
  have hgt : ¬ (2 * j ≤ m) := by omega
  have hcz : p.coeff j = 0 := by
    by_contra hc
    exact hgt (hp j hc)
  simp [hcz]

lemma gammaEval_X_mul (m : ℕ) (p : Polynomial ℝ) :
    Polynomial.X * gammaEval m p = gammaEval (m + 2) (Polynomial.X * p) := by
  unfold gammaEval
  have hm : (m + 2) / 2 = m / 2 + 1 := by omega
  conv_rhs => rw [hm, Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul_zero, map_zero, zero_mul, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_X_mul]
  have hexp : m + 2 - 2 * (j + 1) = m - 2 * j := by omega
  rw [hexp, pow_succ]
  ring

lemma gammaEval_mul {m₁ m₂ : ℕ} {p q : Polynomial ℝ}
    (hp : HasGammaDeg m₁ p) (hq : HasGammaDeg m₂ q) :
    gammaEval (m₁ + m₂) (p * q) = gammaEval m₁ p * gammaEval m₂ q := by
  unfold gammaEval
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm :
      ∀ k ∈ Finset.range ((m₁ + m₂) / 2 + 1),
        Polynomial.C ((p * q).coeff k) * Polynomial.X ^ k *
            (1 + Polynomial.X) ^ (m₁ + m₂ - 2 * k) =
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
            (Polynomial.C (p.coeff ij.1) * Polynomial.X ^ ij.1 *
              (1 + Polynomial.X) ^ (m₁ - 2 * ij.1)) *
            (Polynomial.C (q.coeff ij.2) * Polynomial.X ^ ij.2 *
              (1 + Polynomial.X) ^ (m₂ - 2 * ij.2)) := by
    intro k _
    rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hk : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases h1 : p.coeff ij.1 = 0
    · simp [h1]
    by_cases h2 : q.coeff ij.2 = 0
    · simp [h2]
    have hle1 : 2 * ij.1 ≤ m₁ := hp ij.1 h1
    have hle2 : 2 * ij.2 ≤ m₂ := hq ij.2 h2
    have hexp : m₁ + m₂ - 2 * (ij.1 + ij.2) = (m₁ - 2 * ij.1) + (m₂ - 2 * ij.2) := by omega
    rw [Polynomial.C_mul, ← hk, pow_add, hexp, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm]
  let f : ℕ × ℕ → Polynomial ℝ := fun ij =>
    (Polynomial.C (p.coeff ij.1) * Polynomial.X ^ ij.1 * (1 + Polynomial.X) ^ (m₁ - 2 * ij.1)) *
    (Polynomial.C (q.coeff ij.2) * Polynomial.X ^ ij.2 * (1 + Polynomial.X) ^ (m₂ - 2 * ij.2))
  have hS :
      ∑ k ∈ Finset.range ((m₁ + m₂) / 2 + 1),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, f ij =
        ∑ ij ∈ (Finset.range ((m₁ + m₂) / 2 + 1)).biUnion Finset.HasAntidiagonal.antidiagonal,
          f ij := by
    rw [Finset.sum_biUnion]
    intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro ij hij1 hij2
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij1
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij2
    exact hne (h1.symm.trans h2)
  rw [hS]
  let T : Finset (ℕ × ℕ) := Finset.range (m₁ / 2 + 1) ×ˢ Finset.range (m₂ / 2 + 1)
  have hsub :
      T ⊆ (Finset.range ((m₁ + m₂) / 2 + 1)).biUnion Finset.HasAntidiagonal.antidiagonal := by
    intro ij hij
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    rw [Finset.mem_biUnion]
    exact ⟨ij.1 + ij.2, Finset.mem_range.mpr (by omega),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  have hzero :
      ∀ ij ∈ (Finset.range ((m₁ + m₂) / 2 + 1)).biUnion Finset.HasAntidiagonal.antidiagonal,
        ij ∉ T → f ij = 0 := by
    intro ij _ hij
    by_contra hne
    have hp0 : p.coeff ij.1 ≠ 0 := fun h => hne (by simp [f, h])
    have hq0 : q.coeff ij.2 ≠ 0 := fun h => hne (by simp [f, h])
    have h1 := hp ij.1 hp0
    have h2 := hq ij.2 hq0
    exact hij (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
  rw [← Finset.sum_subset hsub hzero, Finset.sum_product]

lemma aeval_gammaEval {m : ℕ} {p : Polynomial ℝ} (hp : HasGammaDeg m p) :
    ∀ z : ℂ, 1 + z ≠ 0 →
      Polynomial.aeval z (gammaEval m p) = (1 + z) ^ m * Polynomial.aeval (z / (1 + z) ^ 2) p := by
  intro z hz
  unfold gammaEval
  rw [map_sum, Polynomial.aeval_eq_sum_range' hp.natDegree_lt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : 2 * j ≤ m := by
    rw [Finset.mem_range] at hj
    omega
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_add, map_one,
    Algebra.smul_def]
  change (algebraMap ℝ ℂ) (p.coeff j) * z ^ j * (1 + z) ^ (m - 2 * j) =
    (1 + z) ^ m * ((algebraMap ℝ ℂ) (p.coeff j) * (z / (1 + z) ^ 2) ^ j)
  rw [div_pow, ← pow_mul]
  have hz2 : (1 + z) ^ (2 * j) ≠ 0 := pow_ne_zero _ hz
  have hexp : m = (m - 2 * j) + 2 * j := by omega
  conv_rhs => rw [hexp, pow_add]
  field_simp [hz2]

lemma real_rooted_of_gamma_rep {s m : ℕ} {P F : Polynomial ℝ}
    (hF : HasGammaDeg m F)
    (hP : P = Polynomial.X ^ s * gammaEval m F)
    (hroots : ∀ z : ℂ, Polynomial.aeval z P = 0 → z.im = 0) :
    ∀ w : ℂ, Polynomial.aeval w F = 0 → w.im = 0 := by
  intro w hw
  by_cases hw0 : w = 0
  · subst hw0; simp
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * w) two_pos
  let z : ℂ := (1 - 2 * w + u) / (2 * w)
  have hw2 : (2 * w : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hw0
  have h1z : 1 + z = (1 + u) / (2 * w) := by
    dsimp [z]
    field_simp [hw2]
    ring
  have hrel : w * (1 + z) ^ 2 = z := by
    rw [h1z]
    dsimp [z]
    field_simp [hw2]
    linear_combination (1 : ℂ) * hu
  have h1z_ne : 1 + z ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hrel
    have hz0 : z = 0 := hrel.symm
    rw [hz0, add_zero] at h0
    exact one_ne_zero h0
  have hw_eq : z / (1 + z) ^ 2 = w := by
    have hsq : (1 + z) ^ 2 ≠ 0 := pow_ne_zero 2 h1z_ne
    rw [div_eq_iff hsq]
    exact hrel.symm
  have hzP : Polynomial.aeval z P = 0 := by
    rw [hP, map_mul, map_pow, Polynomial.aeval_X, aeval_gammaEval hF z h1z_ne, hw_eq, hw, mul_zero,
      mul_zero]
  have hzim : z.im = 0 := hroots z hzP
  have hzreal : z = (z.re : ℂ) := Complex.ext rfl hzim
  have hweq_real : w = ((z.re / (1 + z.re) ^ 2 : ℝ) : ℂ) := by
    rw [← hw_eq, hzreal]
    push_cast
    rfl
  rw [hweq_real]
  exact Complex.ofReal_im _

private lemma laguerre_mul_linear (x a : ℝ) (g : Polynomial ℝ)
    (hg : 0 ≤ (Polynomial.derivative g).eval x ^ 2 -
      g.eval x * (Polynomial.derivative (Polynomial.derivative g)).eval x) :
    0 ≤ (Polynomial.derivative ((Polynomial.X - Polynomial.C a) * g)).eval x ^ 2 -
      ((Polynomial.X - Polynomial.C a) * g).eval x *
        (Polynomial.derivative (Polynomial.derivative ((Polynomial.X - Polynomial.C a) * g))).eval x := by
  have hd1 :
      Polynomial.derivative ((Polynomial.X - Polynomial.C a) * g) =
        g + (Polynomial.X - Polynomial.C a) * Polynomial.derivative g := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, add_comm]
  have hd2 :
      Polynomial.derivative (Polynomial.derivative ((Polynomial.X - Polynomial.C a) * g)) =
        Polynomial.C 2 * Polynomial.derivative g +
          (Polynomial.X - Polynomial.C a) * Polynomial.derivative (Polynomial.derivative g) := by
    rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    rw [map_ofNat]
    ring
  rw [hd2, hd1]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  have hring :
      (g.eval x + (x - a) * (Polynomial.derivative g).eval x) ^ 2 -
        (x - a) * g.eval x *
          (2 * (Polynomial.derivative g).eval x +
            (x - a) * (Polynomial.derivative (Polynomial.derivative g)).eval x) =
      g.eval x ^ 2 +
        (x - a) ^ 2 * ((Polynomial.derivative g).eval x ^ 2 -
          g.eval x * (Polynomial.derivative (Polynomial.derivative g)).eval x) := by
    ring
  rw [hring]
  nlinarith [sq_nonneg (g.eval x), sq_nonneg (x - a)]

private lemma laguerre_linear_prod (x : ℝ) :
    ∀ (S : Multiset ℝ) (c : ℝ),
      0 ≤ (Polynomial.derivative (Polynomial.C c * (S.map (fun r => Polynomial.X - Polynomial.C r)).prod)).eval x ^ 2 -
        (Polynomial.C c * (S.map (fun r => Polynomial.X - Polynomial.C r)).prod).eval x *
          (Polynomial.derivative (Polynomial.derivative (Polynomial.C c * (S.map (fun r => Polynomial.X - Polynomial.C r)).prod))).eval x := by
  intro S
  induction S using Multiset.induction with
  | empty =>
    intro c
    simp
  | @cons a S ih =>
    intro c
    have hf :
        Polynomial.C c * ((a ::ₘ S).map (fun r => Polynomial.X - Polynomial.C r)).prod =
          (Polynomial.X - Polynomial.C a) *
            (Polynomial.C c * (S.map (fun r => Polynomial.X - Polynomial.C r)).prod) := by
      simp only [Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hf]
    exact laguerre_mul_linear x a _ (ih c)

lemma laguerre_nonneg_of_real_rooted {p : Polynomial ℝ}
    (hroots : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) (x : ℝ) :
    0 ≤ (Polynomial.derivative p).eval x ^ 2 -
      p.eval x * (Polynomial.derivative (Polynomial.derivative p)).eval x := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  let q : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  have hsplits : q.Splits := IsAlgClosed.splits q
  have hcard : q.roots.card = q.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hqfac :
      Polynomial.C q.leadingCoeff *
        (Multiset.map (fun a => Polynomial.X - Polynomial.C a) q.roots).prod = q :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero hp0
  have hmem_im : ∀ r ∈ q.roots, r.im = 0 := by
    intro r hr
    have hroot : q.IsRoot r := (Polynomial.mem_roots hq0).mp hr
    have haeval : Polynomial.aeval r p = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hroot
    exact hroots r haeval
  let S : Multiset ℝ := q.roots.map Complex.re
  have hmap_prod :
      (S.map (fun r => Polynomial.X - Polynomial.C r)).prod.map (algebraMap ℝ ℂ) =
        (q.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r hr => ?_
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hre : algebraMap ℝ ℂ r.re = r := Complex.ext rfl (hmem_im r hr).symm
    rw [hre]
  have hlead : algebraMap ℝ ℂ p.leadingCoeff = q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective]
  have hpeq : p = Polynomial.C p.leadingCoeff * (S.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    rw [Polynomial.map_mul, Polynomial.map_C, hlead, hmap_prod, hqfac]
  rw [hpeq]
  exact laguerre_linear_prod x S p.leadingCoeff

end GammaAndLaguerre

section ListStackSort

open OMA.S_arxiv_2102_11836

/-- The number of descents of a list of natural numbers. -/
def desList (u : List ℕ) : ℕ :=
  ((Finset.range (u.length - 1)).filter (fun i => u.getD (i + 1) 0 < u.getD i 0)).card

/-- The finset of permutations of `w` sent to `w` by `stackSort w.length`. -/
def preimages (w : List ℕ) : Finset (List ℕ) :=
  w.permutations.toFinset.filter (fun u => stackSort w.length u = w)

@[simp] lemma mem_preimages {w u : List ℕ} :
    u ∈ preimages w ↔ u.Perm w ∧ stackSort w.length u = w := by
  simp [preimages]

/-- The stack-sorting fiber descent polynomial of a list `w`. -/
noncomputable def fertList (w : List ℕ) : Polynomial ℝ :=
  ∑ u ∈ preimages w, Polynomial.X ^ (desList u + 1)

/-- Predicate stating that `w` is a permutation of `0, 1, ..., w.length - 1`. -/
def IsPermList (w : List ℕ) : Prop :=
  w.Perm (List.range w.length)

lemma IsPermList.nodup {w : List ℕ} (hw : IsPermList w) : w.Nodup :=
  hw.nodup_iff.mpr List.nodup_range

lemma word_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).Nodup := by
  unfold word
  rw [List.nodup_ofFn]
  intro i j hij
  exact σ.injective (Fin.ext hij)

lemma word_perm_range {n : ℕ} (σ : Equiv.Perm (Fin n)) : (word σ).Perm (List.range n) := by
  refine (List.perm_ext_iff_of_nodup (word_nodup σ) List.nodup_range).mpr ?_
  intro a
  simp only [word, List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact (σ i).isLt
  · intro ha
    refine ⟨σ.symm ⟨a, ha⟩, ?_⟩
    simp

lemma word_injective {n : ℕ} : Function.Injective (@word n) := by
  intro σ τ h
  ext i
  have hi : (word σ)[i.1]? = (word τ)[i.1]? := congrArg (·[i.1]?) h
  simpa [word] using hi

lemma exists_perm_of_isPermList {w : List ℕ} (hw : IsPermList w) :
    ∃ π : Equiv.Perm (Fin w.length), word π = w := by
  have hlt : ∀ i : Fin w.length, w[i.1] < w.length := by
    intro i
    have hmem : w[i.1] ∈ w := List.getElem_mem i.isLt
    exact List.mem_range.mp (hw.mem_iff.mp hmem)
  let f : Fin w.length → Fin w.length := fun i => ⟨w[i.1], hlt i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : w[i.1] = w[j.1] := congrArg Fin.val hij
    exact Fin.ext (hw.nodup.getElem_inj_iff.mp hval)
  let π : Equiv.Perm (Fin w.length) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨π, ?_⟩
  apply List.ext_getElem
  · simp [word]
  · intro i hi1 hi2
    simp [word, π, f]

lemma fertPoly_eq_fertList (n : ℕ) (π : Equiv.Perm (Fin n)) :
    fertPoly n π = fertList (word π) := by
  unfold fertPoly fertList preimages
  have hlen : (word π).length = n := by simp [word]
  rw [hlen]
  refine Finset.sum_nbij word ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨?_, hσ.2⟩
    rw [List.mem_toFinset, List.mem_permutations]
    exact (word_perm_range σ).trans (word_perm_range π).symm
  · intro σ _ τ _ h
    exact word_injective h
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hu
    have hperm : u.Perm (List.range n) := hu.1.trans (word_perm_range π)
    have hulen : u.length = n := by simpa using hperm.length_eq
    have huperm : IsPermList u := by
      unfold IsPermList
      rwa [hulen]
    obtain ⟨σ, hσ⟩ := exists_perm_of_isPermList huperm
    let e := (Fin.castOrderIso hulen).toEquiv
    let σ' : Equiv.Perm (Fin n) := e.symm.trans (σ.trans e)
    have hword : word σ' = u := by
      rw [← hσ]
      apply List.ext_getElem
      · simp [word, hulen]
      · intro i hi1 hi2
        simp [word, σ', e]
    refine ⟨σ', ?_, hword⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hword]; exact hu.2⟩
  · intro σ _
    simp [des, desList, word]

lemma mem_foldr_max : ∀ {u : List ℕ}, u ≠ [] → u.foldr max 0 ∈ u
  | [], h => absurd rfl h
  | x :: t, _ => by
    by_cases ht : t = []
    · subst ht; simp
    · have ih := mem_foldr_max ht
      change max x (t.foldr max 0) ∈ x :: t
      rcases le_total x (t.foldr max 0) with hle | hle
      · rw [max_eq_right hle]
        exact List.mem_cons_of_mem x ih
      · rw [max_eq_left hle]
        exact List.mem_cons_self

lemma le_foldr_max : ∀ {u : List ℕ} {y : ℕ}, y ∈ u → y ≤ u.foldr max 0
  | [], _, hy => by simp at hy
  | x :: t, y, hy => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hy with rfl | hyt
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max hyt) (le_max_right _ _)

lemma foldr_max_perm {u v : List ℕ} (h : u.Perm v) : u.foldr max 0 = v.foldr max 0 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.foldr_cons, ih]
  | swap x y l =>
    simp only [List.foldr_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma takeWhile_append_eq_left {α : Type*} (p : α → Bool) {L R : List α}
    (hL : ∀ x ∈ L, p x = true) (hR : ∀ x, R.head? = some x → p x = false) :
    (L ++ R).takeWhile p = L := by
  induction L with
  | nil =>
    cases R with
    | nil => rfl
    | cons a t =>
      simp only [List.nil_append, List.takeWhile_cons]
      have ha : p a = false := hR a rfl
      simp [ha]
  | cons x L ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    have hx : p x = true := hL x List.mem_cons_self
    simp [hx, ih (fun y hy => hL y (List.mem_cons_of_mem x hy))]

lemma dropWhile_append_eq_right {α : Type*} (p : α → Bool) {L R : List α}
    (hL : ∀ x ∈ L, p x = true) (hR : ∀ x, R.head? = some x → p x = false) :
    (L ++ R).dropWhile p = R := by
  induction L with
  | nil =>
    cases R with
    | nil => rfl
    | cons a t =>
      simp only [List.nil_append, List.dropWhile_cons]
      have ha : p a = false := hR a rfl
      simp [ha]
  | cons x L ih =>
    simp only [List.cons_append, List.dropWhile_cons]
    have hx : p x = true := hL x List.mem_cons_self
    simp [hx, ih (fun y hy => hL y (List.mem_cons_of_mem x hy))]

lemma split_at_max {u : List ℕ} (hu : u ≠ []) (hnd : u.Nodup) :
    let m := u.foldr max 0
    let L := u.takeWhile (fun y => y != m)
    let R := (u.dropWhile (fun y => y != m)).drop 1
    u = L ++ [m] ++ R ∧
      (∀ y ∈ L, y < m) ∧ (∀ y ∈ R, y < m) ∧
      L.Nodup ∧ R.Nodup ∧ L.length + R.length + 1 = u.length := by
  intro m L R
  have hm_mem : m ∈ u := mem_foldr_max hu
  obtain ⟨L₀, R₀, hsplit⟩ := List.append_of_mem hm_mem
  have hnd' : (L₀ ++ m :: R₀).Nodup := hsplit ▸ hnd
  have hmL₀ : m ∉ L₀ := by
    intro hmem
    have hdisj := List.nodup_append.mp hnd'
    exact hdisj.2.2 m hmem m List.mem_cons_self rfl
  have hmR₀ : m ∉ R₀ := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
  have hL₀_lt : ∀ y ∈ L₀, y < m := by
    intro y hy
    have hyu : y ∈ u := by rw [hsplit]; simp [hy]
    have hle : y ≤ m := le_foldr_max hyu
    have hne : y ≠ m := fun h => hmL₀ (h ▸ hy)
    omega
  have hR₀_lt : ∀ y ∈ R₀, y < m := by
    intro y hy
    have hyu : y ∈ u := by rw [hsplit]; simp [hy]
    have hle : y ≤ m := le_foldr_max hyu
    have hne : y ≠ m := fun h => hmR₀ (h ▸ hy)
    omega
  have hL_eq : L = L₀ := by
    dsimp [L]
    rw [hsplit]
    exact takeWhile_append_eq_left (fun y => y != m)
      (fun y hy => by simp [(hL₀_lt y hy).ne])
      (fun x hx => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx; simp)
  have hR_eq : R = R₀ := by
    dsimp [R]
    rw [hsplit]
    rw [dropWhile_append_eq_right (fun y => y != m)
      (fun y hy => by simp [(hL₀_lt y hy).ne])
      (fun x hx => by
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx; simp)]
    rfl
  rw [hL_eq, hR_eq]
  have hndL₀ : L₀.Nodup := (List.nodup_append.mp hnd').1
  have hndR₀ : R₀.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).2
  refine ⟨by simpa [List.append_assoc] using hsplit, hL₀_lt, hR₀_lt, hndL₀, hndR₀, ?_⟩
  have hlen := congrArg List.length hsplit
  simp only [List.length_append, List.length_cons] at hlen
  omega

lemma split_unique_at_max {L R : List ℕ} {m : ℕ}
    (hL : ∀ y ∈ L, y < m) (hR : ∀ y ∈ R, y < m) :
    (L ++ [m] ++ R).foldr max 0 = m ∧
      (L ++ [m] ++ R).takeWhile (fun y => y != m) = L ∧
      ((L ++ [m] ++ R).dropWhile (fun y => y != m)).drop 1 = R := by
  have hm_eq : (L ++ [m] ++ R).foldr max 0 = m := by
    apply le_antisymm
    · induction L with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.foldr_cons]
        exact max_le (le_refl m) (by
          induction R with
          | nil => simp
          | cons a t ih =>
            simp only [List.foldr_cons]
            exact max_le (le_of_lt (hR a List.mem_cons_self))
              (ih (fun y hy => hR y (List.mem_cons_of_mem a hy))))
      | cons a t ih =>
        simp only [List.cons_append, List.foldr_cons]
        exact max_le (le_of_lt (hL a List.mem_cons_self))
          (ih (fun y hy => hL y (List.mem_cons_of_mem a hy)))
    · exact le_foldr_max (by simp)
  refine ⟨hm_eq, ?_, ?_⟩
  · rw [List.append_assoc]
    exact takeWhile_append_eq_left (fun y => y != m)
      (fun y hy => by simp [(hL y hy).ne])
      (fun x hx => by
        simp only [List.singleton_append, List.head?_cons, Option.some.injEq] at hx
        subst hx; simp)
  · rw [List.append_assoc]
    rw [dropWhile_append_eq_right (fun y => y != m)
      (fun y hy => by simp [(hL y hy).ne])
      (fun x hx => by
        simp only [List.singleton_append, List.head?_cons, Option.some.injEq] at hx
        subst hx; simp)]
    rfl

lemma stackSort_perm : ∀ (f : ℕ) {u : List ℕ}, u.Nodup → u.length ≤ f → (stackSort f u).Perm u
  | 0, [], _, _ => by simp [stackSort]
  | 0, _ :: _, _, hlen => by simp at hlen
  | _ + 1, [], _, _ => by simp [stackSort]
  | f + 1, x :: t, hnd, hlen => by
    have hsplit := split_at_max (u := x :: t) (List.cons_ne_nil _ _) hnd
    rcases hsplit with ⟨heq, _, _, hndL, hndR, hsumlen⟩
    simp only [List.length_cons] at hsumlen hlen
    have hLf : ((x :: t).takeWhile (fun y => y != (x :: t).foldr max 0)).length ≤ f := by omega
    have hRf : (((x :: t).dropWhile (fun y => y != (x :: t).foldr max 0)).drop 1).length ≤ f := by omega
    have ihL := stackSort_perm f hndL hLf
    have ihR := stackSort_perm f hndR hRf
    simp only [stackSort]
    have hperm1 : (stackSort f ((x :: t).takeWhile (fun y => y != (x :: t).foldr max 0)) ++
        stackSort f (((x :: t).dropWhile (fun y => y != (x :: t).foldr max 0)).drop 1) ++
        [(x :: t).foldr max 0]).Perm
        ((x :: t).takeWhile (fun y => y != (x :: t).foldr max 0) ++
          ((x :: t).dropWhile (fun y => y != (x :: t).foldr max 0)).drop 1 ++
          [(x :: t).foldr max 0]) :=
      (ihL.append ihR).append_right _
    refine hperm1.trans ?_
    conv_rhs => rw [heq]
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm)

lemma stackSort_length {f : ℕ} {u : List ℕ} (hnd : u.Nodup) (hlen : u.length ≤ f) :
    (stackSort f u).length = u.length :=
  (stackSort_perm f hnd hlen).length_eq

lemma stackSort_fuel_indep :
    ∀ (f₁ f₂ : ℕ) {u : List ℕ}, u.Nodup → u.length ≤ f₁ → u.length ≤ f₂ →
      stackSort f₁ u = stackSort f₂ u
  | 0, f₂, [], _, _, _ => by cases f₂ <;> simp [stackSort]
  | 0, _, _ :: _, _, h1, _ => by simp at h1
  | f₁, 0, [], _, _, _ => by cases f₁ <;> simp [stackSort]
  | _, 0, _ :: _, _, _, h2 => by simp at h2
  | f₁ + 1, f₂ + 1, [], _, _, _ => by simp [stackSort]
  | f₁ + 1, f₂ + 1, x :: t, hnd, h1, h2 => by
    have hsplit := split_at_max (u := x :: t) (List.cons_ne_nil _ _) hnd
    rcases hsplit with ⟨_, _, _, hndL, hndR, hsumlen⟩
    simp only [List.length_cons] at hsumlen h1 h2
    have hL1 : ((x :: t).takeWhile (fun y => y != (x :: t).foldr max 0)).length ≤ f₁ := by omega
    have hL2 : ((x :: t).takeWhile (fun y => y != (x :: t).foldr max 0)).length ≤ f₂ := by omega
    have hR1 : (((x :: t).dropWhile (fun y => y != (x :: t).foldr max 0)).drop 1).length ≤ f₁ := by omega
    have hR2 : (((x :: t).dropWhile (fun y => y != (x :: t).foldr max 0)).drop 1).length ≤ f₂ := by omega
    simp only [stackSort]
    rw [stackSort_fuel_indep f₁ f₂ hndL hL1 hL2, stackSort_fuel_indep f₁ f₂ hndR hR1 hR2]

lemma stackSort_eq_append_max {f : ℕ} {u : List ℕ} (hu : u ≠ []) (hnd : u.Nodup)
    (hlen : u.length ≤ f) :
    ∃ w', stackSort f u = w' ++ [u.foldr max 0] := by
  cases f with
  | zero =>
    exfalso
    cases u with
    | nil => exact hu rfl
    | cons _ _ => simp at hlen
  | succ f' =>
    cases u with
    | nil => exact absurd rfl hu
    | cons x t =>
      refine ⟨stackSort f' ((x :: t).takeWhile (fun y => y != (x :: t).foldr max 0)) ++
        stackSort f' (((x :: t).dropWhile (fun y => y != (x :: t).foldr max 0)).drop 1), rfl⟩

lemma stackSort_split_eq {f : ℕ} {L R : List ℕ} {m : ℕ}
    (hL : ∀ y ∈ L, y < m) (hR : ∀ y ∈ R, y < m) (hndL : L.Nodup) (hndR : R.Nodup)
    (hlen : L.length + R.length + 1 ≤ f) :
    stackSort f (L ++ [m] ++ R) = stackSort L.length L ++ stackSort R.length R ++ [m] := by
  cases f with
  | zero => omega
  | succ f' =>
    have hne : L ++ [m] ++ R ≠ [] := by simp
    obtain ⟨x, t, hxt⟩ := List.exists_cons_of_ne_nil hne
    have hm_eq := split_unique_at_max hL hR
    rw [hxt]
    simp only [stackSort]
    rw [← hxt, hm_eq.1, hm_eq.2.1, hm_eq.2.2]
    have hLf : L.length ≤ f' := by omega
    have hRf : R.length ≤ f' := by omega
    rw [stackSort_fuel_indep f' L.length hndL hLf (le_refl _),
        stackSort_fuel_indep f' R.length hndR hRf (le_refl _)]

lemma exists_map_eq_of_perm_map_aux {α β : Type*} (φ : α → β) :
    ∀ {v v' : List β}, v.Perm v' → ∀ w : List α, w.map φ = v' →
      ∃ u : List α, u.Perm w ∧ u.map φ = v := by
  intro v v' h
  induction h with
  | nil =>
    intro w hw
    cases w with
    | nil => exact ⟨[], List.Perm.nil, rfl⟩
    | cons _ _ => simp at hw
  | @cons b l₁ l₂ _ ih =>
    intro w hw
    cases w with
    | nil => simp at hw
    | cons a w' =>
      simp only [List.map_cons, List.cons.injEq] at hw
      obtain ⟨u', hu', hmap'⟩ := ih w' hw.2
      exact ⟨a :: u', List.Perm.cons a hu', by simp [hw.1, hmap']⟩
  | @swap b₁ b₂ l =>
    intro w hw
    rcases w with _ | ⟨a₁, _ | ⟨a₂, w'⟩⟩
    · simp at hw
    · simp at hw
    · simp only [List.map_cons, List.cons.injEq] at hw
      exact ⟨a₂ :: a₁ :: w', List.Perm.swap a₁ a₂ w', by simp [hw.1, hw.2.1, hw.2.2]⟩
  | trans _ _ ih₁ ih₂ =>
    intro w hw
    obtain ⟨u₂, hu₂, hmap₂⟩ := ih₂ w hw
    obtain ⟨u₁, hu₁, hmap₁⟩ := ih₁ u₂ hmap₂
    exact ⟨u₁, hu₁.trans hu₂, hmap₁⟩

lemma stackSort_map_orderIso (φ : ℕ → ℕ) :
    ∀ (f : ℕ) {u : List ℕ}, u.Nodup →
      (∀ a ∈ u, ∀ b ∈ u, a < b → φ a < φ b) →
      stackSort f (u.map φ) = (stackSort f u).map φ
  | 0, _, _, _ => by simp [stackSort]
  | _ + 1, [], _, _ => by simp [stackSort]
  | f + 1, x :: t, hnd, hφ => by
    have hsplit := split_at_max (u := x :: t) (List.cons_ne_nil _ _) hnd
    rcases hsplit with ⟨heq, hL_lt, hR_lt, hndL, hndR, _⟩
    set m := (x :: t).foldr max 0
    set L := (x :: t).takeWhile (fun y => y != m)
    set R := ((x :: t).dropWhile (fun y => y != m)).drop 1
    have hL_sub : ∀ y ∈ L, y ∈ x :: t := fun y hy => by rw [heq]; simp [hy]
    have hR_sub : ∀ y ∈ R, y ∈ x :: t := fun y hy => by rw [heq]; simp [hy]
    have hm_mem : m ∈ x :: t := mem_foldr_max (List.cons_ne_nil _ _)
    have hLφ_lt : ∀ y ∈ L.map φ, y < φ m := by
      rintro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨a, ha, rfl⟩
      exact hφ a (hL_sub a ha) m hm_mem (hL_lt a ha)
    have hRφ_lt : ∀ y ∈ R.map φ, y < φ m := by
      rintro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨a, ha, rfl⟩
      exact hφ a (hR_sub a ha) m hm_mem (hR_lt a ha)
    have hmap_split : (x :: t).map φ = L.map φ ++ [φ m] ++ R.map φ := by
      conv_lhs => rw [heq]
      simp [List.map_append]
    have huniq := split_unique_at_max hLφ_lt hRφ_lt
    have hmap_ne : (x :: t).map φ ≠ [] := List.cons_ne_nil _ _
    obtain ⟨x', t', hxt'⟩ := List.exists_cons_of_ne_nil hmap_ne
    have hxt'' : x' :: t' = L.map φ ++ [φ m] ++ R.map φ := hxt'.symm.trans hmap_split
    calc
      stackSort (f + 1) ((x :: t).map φ)
          = stackSort (f + 1) (x' :: t') := by rw [hxt']
      _ = stackSort f ((x' :: t').takeWhile (fun y => y != (x' :: t').foldr max 0)) ++
            stackSort f (((x' :: t').dropWhile (fun y => y != (x' :: t').foldr max 0)).drop 1) ++
            [(x' :: t').foldr max 0] := rfl
      _ = stackSort f (L.map φ) ++ stackSort f (R.map φ) ++ [φ m] := by
          rw [hxt'', huniq.1, huniq.2.1, huniq.2.2]
      _ = (stackSort f L).map φ ++ (stackSort f R).map φ ++ [φ m] := by
          rw [stackSort_map_orderIso φ f hndL (fun a ha b hb => hφ a (hL_sub a ha) b (hL_sub b hb)),
              stackSort_map_orderIso φ f hndR (fun a ha b hb => hφ a (hR_sub a ha) b (hR_sub b hb))]
      _ = (stackSort (f + 1) (x :: t)).map φ := by
          simp only [stackSort, List.map_append, List.map_cons, List.map_nil]
          rfl

lemma desList_map_orderIso (φ : ℕ → ℕ) {u : List ℕ}
    (hφ : ∀ a ∈ u, ∀ b ∈ u, a < b → φ a < φ b) :
    desList (u.map φ) = desList u := by
  unfold desList
  simp only [List.length_map]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hi
  have hi1 : i + 1 < u.length := by omega
  have hi0 : i < u.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi0, Option.map_some, Option.getD_some]
  constructor
  · intro hlt
    by_contra hle
    have hge : u[i] ≤ u[i + 1] := Nat.le_of_not_lt hle
    rcases Nat.lt_or_eq_of_le hge with hlt' | heq
    · have := hφ u[i] (List.getElem_mem hi0) u[i + 1] (List.getElem_mem hi1) hlt'
      omega
    · rw [heq] at hlt
      exact lt_irrefl _ hlt
  · intro hlt
    exact hφ u[i + 1] (List.getElem_mem hi1) u[i] (List.getElem_mem hi0) hlt

lemma fertList_map_orderIso {w : List ℕ} (hnd : w.Nodup) (φ : ℕ → ℕ)
    (hφ : ∀ a ∈ w, ∀ b ∈ w, a < b → φ a < φ b) :
    fertList (w.map φ) = fertList w := by
  have hinj : ∀ a ∈ w, ∀ b ∈ w, φ a = φ b → a = b := by
    intro a ha b hb heq
    rcases lt_trichotomy a b with h | h | h
    · exfalso; have := hφ a ha b hb h; omega
    · exact h
    · exfalso; have := hφ b hb a ha h; omega
  have hmap_inj :
      ∀ {u₁ u₂ : List ℕ}, (∀ a ∈ u₁, a ∈ w) → (∀ b ∈ u₂, b ∈ w) →
        u₁.map φ = u₂.map φ → u₁ = u₂ := by
    intro u₁
    induction u₁ with
    | nil =>
      intro u₂ _ _ h
      cases u₂ with
      | nil => rfl
      | cons _ _ => simp at h
    | cons a t₁ ih =>
      intro u₂ hu₁ hu₂ h
      cases u₂ with
      | nil => simp at h
      | cons b t₂ =>
        simp only [List.map_cons, List.cons.injEq] at h
        have ha : a = b := hinj a (hu₁ a List.mem_cons_self) b (hu₂ b List.mem_cons_self) h.1
        have ht := ih (fun x hx => hu₁ x (List.mem_cons_of_mem a hx))
          (fun x hx => hu₂ x (List.mem_cons_of_mem b hx)) h.2
        rw [ha, ht]
  unfold fertList
  symm
  refine Finset.sum_nbij (List.map φ) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_preimages] at hu ⊢
    refine ⟨hu.1.map φ, ?_⟩
    rw [List.length_map]
    have hund : u.Nodup := hu.1.nodup_iff.mpr hnd
    have huφ : ∀ a ∈ u, ∀ b ∈ u, a < b → φ a < φ b :=
      fun a ha b hb => hφ a (hu.1.mem_iff.mp ha) b (hu.1.mem_iff.mp hb)
    rw [stackSort_map_orderIso φ w.length hund huφ, hu.2]
  · intro u₁ hu₁ u₂ hu₂ hmap
    rw [Finset.mem_coe, mem_preimages] at hu₁ hu₂
    exact hmap_inj (fun a ha => hu₁.1.mem_iff.mp ha) (fun b hb => hu₂.1.mem_iff.mp hb) hmap
  · intro v hv
    rw [Finset.mem_coe, mem_preimages] at hv
    obtain ⟨u, huperm, humap⟩ := exists_map_eq_of_perm_map_aux φ hv.1 w rfl
    have hund : u.Nodup := huperm.nodup_iff.mpr hnd
    have huφ : ∀ a ∈ u, ∀ b ∈ u, a < b → φ a < φ b :=
      fun a ha b hb => hφ a (huperm.mem_iff.mp ha) b (huperm.mem_iff.mp hb)
    have hss : (stackSort w.length u).map φ = w.map φ := by
      rw [← stackSort_map_orderIso φ w.length hund huφ, humap]
      simpa [List.length_map] using hv.2
    have hss_perm : (stackSort w.length u).Perm w := (stackSort_perm w.length hund (le_of_eq huperm.length_eq)).trans huperm
    have hss_eq : stackSort w.length u = w :=
      hmap_inj (fun a ha => hss_perm.mem_iff.mp ha) (fun _ hb => hb) hss
    refine ⟨u, ?_, humap⟩
    rw [Finset.mem_coe, mem_preimages]
    exact ⟨huperm, hss_eq⟩
  · intro u hu
    rw [mem_preimages] at hu
    have huφ : ∀ a ∈ u, ∀ b ∈ u, a < b → φ a < φ b :=
      fun a ha b hb => hφ a (hu.1.mem_iff.mp ha) b (hu.1.mem_iff.mp hb)
    rw [desList_map_orderIso φ huφ]

lemma desList_singleton (a : ℕ) : desList [a] = 0 := by
  simp [desList]

lemma desList_append {u v : List ℕ} (hu : u ≠ []) (hv : v ≠ []) :
    desList (u ++ v) = desList u + desList v + if v.head hv < u.getLast hu then 1 else 0 := by
  have hu1 : 1 ≤ u.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hu)
  have hv1 : 1 ≤ v.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hv)
  unfold desList
  have hlen : (u ++ v).length - 1 = (u.length - 1) + 1 + (v.length - 1) := by
    simp only [List.length_append]
    omega
  rw [hlen, Finset.range_add, Finset.filter_union, Finset.card_union_of_disjoint]
  · rw [Finset.range_add, Finset.filter_union, Finset.card_union_of_disjoint]
    · have h1 :
          ((Finset.range (u.length - 1)).filter
            (fun i => (u ++ v).getD (i + 1) 0 < (u ++ v).getD i 0)).card =
          ((Finset.range (u.length - 1)).filter
            (fun i => u.getD (i + 1) 0 < u.getD i 0)).card := by
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
        intro hi
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      have hmid :
          (((Finset.range 1).map (addLeftEmbedding (u.length - 1))).filter
            (fun i => (u ++ v).getD (i + 1) 0 < (u ++ v).getD i 0)).card =
          if v.head hv < u.getLast hu then 1 else 0 := by
        rw [Finset.range_one, Finset.map_singleton, addLeftEmbedding_apply, add_zero]
        have heq1 : (u ++ v).getD (u.length - 1 + 1) 0 = v.head hv := by
          have hidx : u.length - 1 + 1 = u.length := by omega
          rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_eq_getElem (by omega)]
          simp [List.head_eq_getElem]
        have heq2 : (u ++ v).getD (u.length - 1) 0 = u.getLast hu := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega)]
          simp [List.getLast_eq_getElem]
        by_cases hlt : v.head hv < u.getLast hu
        · rw [if_pos hlt]
          have hmem : (u ++ v).getD (u.length - 1 + 1) 0 < (u ++ v).getD (u.length - 1) 0 := by
            rw [heq1, heq2]; exact hlt
          rw [Finset.filter_singleton, if_pos hmem, Finset.card_singleton]
        · rw [if_neg hlt]
          have hnmem : ¬ ((u ++ v).getD (u.length - 1 + 1) 0 < (u ++ v).getD (u.length - 1) 0) := by
            rw [heq1, heq2]; exact hlt
          rw [Finset.filter_singleton, if_neg hnmem, Finset.card_empty]
      have h2 :
          (((Finset.range (v.length - 1)).map (addLeftEmbedding (u.length - 1 + 1))).filter
            (fun i => (u ++ v).getD (i + 1) 0 < (u ++ v).getD i 0)).card =
          ((Finset.range (v.length - 1)).filter
            (fun i => v.getD (i + 1) 0 < v.getD i 0)).card := by
        rw [Finset.filter_map, Finset.card_map]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Function.comp_apply,
          addLeftEmbedding_apply, and_congr_right_iff]
        intro hj
        have hidx1 : u.length - 1 + 1 + j = u.length + j := by omega
        have hidx2 : u.length - 1 + 1 + j + 1 = u.length + (j + 1) := by omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            hidx2, hidx1, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp
      rw [h1, hmid, h2]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at hx1 hx2
      omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at hx1 hx2
    omega

lemma fertList_singleton (a : ℕ) : fertList [a] = Polynomial.X := by
  unfold fertList preimages
  have hsub : ([a].permutations.toFinset.filter (fun u => stackSort [a].length u = [a])) = {[a]} := by
    ext u
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_permutations, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, _⟩
      exact hu.eq_singleton
    · rintro rfl
      simp [stackSort]
  rw [hsub, Finset.sum_singleton, desList_singleton]
  simp

lemma fertList_eq_zero_of_not_max {w' : List ℕ} {m : ℕ}
    (hnd : (w' ++ [m]).Nodup) (hnot : ∃ y ∈ w', m < y) :
    fertList (w' ++ [m]) = 0 := by
  unfold fertList preimages
  have hemp :
      ((w' ++ [m]).permutations.toFinset.filter
        (fun u => stackSort (w' ++ [m]).length u = w' ++ [m])) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hu
    have hu_ne : u ≠ [] := by
      intro h0
      have hlen := hu.1.length_eq
      simp [h0] at hlen
    have hund : u.Nodup := hu.1.nodup_iff.mpr hnd
    obtain ⟨w₀, hw₀⟩ := stackSort_eq_append_max hu_ne hund (le_of_eq hu.1.length_eq)
    rw [hw₀] at hu
    have hlast : u.foldr max 0 = m := by
      have := congrArg List.getLast? hu.2
      simp only [List.getLast?_concat, Option.some.injEq] at this
      exact this
    rcases hnot with ⟨y, hy, hmy⟩
    have hyu : y ∈ u := hu.1.mem_iff.mpr (by simp [hy])
    have hle : y ≤ u.foldr max 0 := le_foldr_max hyu
    omega
  rw [hemp, Finset.sum_empty]

lemma fertList_append_max {w' : List ℕ} {m : ℕ}
    (hw' : w' ≠ []) (hnd : w'.Nodup) (hm : ∀ y ∈ w', y < m) :
    fertList (w' ++ [m]) =
      (Polynomial.X + 1) * fertList w' +
      ∑ i ∈ Finset.Ioo 0 w'.length, fertList (w'.take i) * fertList (w'.drop i) := by
  have hm_nmem : m ∉ w' := fun h => lt_irrefl m (hm m h)
  have hnd_wm : (w' ++ [m]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton m, fun x hx y hy hxy => by
      simp only [List.mem_singleton] at hy
      exact hm_nmem ((hxy.trans hy) ▸ hx)⟩
  let idx : List ℕ → ℕ := fun u => (u.takeWhile (fun y => y != m)).length
  have hmaps : ∀ u ∈ preimages (w' ++ [m]), idx u ∈ Finset.range (w'.length + 1) := by
    intro u hu
    rw [mem_preimages] at hu
    have hu_ne : u ≠ [] := by
      intro h0
      have hlen := hu.1.length_eq
      simp [h0] at hlen
    have hund : u.Nodup := hu.1.nodup_iff.mpr hnd_wm
    have hfold : u.foldr max 0 = m := by
      rw [foldr_max_perm hu.1]
      simpa using (split_unique_at_max (L := w') (R := []) hm (by simp)).1
    have hsplit := split_at_max hu_ne hund
    rw [hfold] at hsplit
    have hlen : u.length = w'.length + 1 := by simpa using hu.1.length_eq
    rw [Finset.mem_range]
    dsimp only [idx]
    omega
  have hfib : fertList (w' ++ [m]) =
      ∑ i ∈ Finset.range (w'.length + 1),
        ∑ u ∈ preimages (w' ++ [m]) with idx u = i, Polynomial.X ^ (desList u + 1) := by
    unfold fertList
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hfib]
  have hw_pos : 0 < w'.length := List.length_pos_of_ne_nil hw'
  have hsplit_range :
      ∀ g : ℕ → Polynomial ℝ,
        ∑ i ∈ Finset.range (w'.length + 1), g i =
          g 0 + g w'.length + ∑ i ∈ Finset.Ioo 0 w'.length, g i := by
    intro g
    rw [Finset.sum_range_succ]
    have h0 : Finset.range w'.length = insert 0 (Finset.Ioo 0 w'.length) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [h0, Finset.sum_insert (by simp)]
    ring
  rw [hsplit_range]
  have hzero_case :
      ∑ u ∈ preimages (w' ++ [m]) with idx u = 0, Polynomial.X ^ (desList u + 1) =
        Polynomial.X * fertList w' := by
    unfold fertList
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun R => m :: R) ?_ ?_ ?_ ?_
    · intro R hR
      rw [mem_preimages] at hR
      rw [Finset.mem_filter, mem_preimages]
      have hR_lt : ∀ y ∈ R, y < m := fun y hy => hm y (hR.1.mem_iff.mp hy)
      have hRnd : R.Nodup := hR.1.nodup_iff.mpr hnd
      have hss : stackSort (w' ++ [m]).length (m :: R) = w' ++ [m] := by
        have hlen : ([] : List ℕ).length + R.length + 1 ≤ (w' ++ [m]).length := by
          simp [hR.1.length_eq]
        have hsp := stackSort_split_eq (L := []) (R := R) (m := m) (by simp) hR_lt
          List.nodup_nil hRnd hlen
        simpa [stackSort, hR.1.length_eq, hR.2] using hsp
      have hidx : idx (m :: R) = 0 := by
        dsimp [idx]
        have htw := (split_unique_at_max (L := []) (R := R) (m := m) (by simp) hR_lt).2.1
        simp only [List.nil_append, List.singleton_append] at htw
        simp [htw]
      refine ⟨⟨?_, hss⟩, hidx⟩
      have hp1 : (m :: R).Perm (m :: w') := List.Perm.cons m hR.1
      exact hp1.trans (by simpa using (List.perm_append_singleton m w').symm)
    · intro R₁ _ R₂ _ h
      exact (List.cons.inj h).2
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter, mem_preimages] at hu
      have hu_ne : u ≠ [] := by
        intro h0
        have hlen := hu.1.1.length_eq
        simp [h0] at hlen
      have hund : u.Nodup := hu.1.1.nodup_iff.mpr hnd_wm
      have hfold : u.foldr max 0 = m := by
        rw [foldr_max_perm hu.1.1]
        simpa using (split_unique_at_max (L := w') (R := []) hm (by simp)).1
      have hsplit := split_at_max hu_ne hund
      rw [hfold] at hsplit
      rcases hsplit with ⟨heq, _, hR_lt, _, hRnd, _⟩
      set L := u.takeWhile (fun y => y != m)
      set R := (u.dropWhile (fun y => y != m)).drop 1
      have hL0 : L = [] := List.eq_nil_of_length_eq_zero hu.2
      have hu_eq : u = m :: R := by simpa [hL0] using heq
      have hRperm : R.Perm w' := by
        have h1 : (m :: R).Perm (m :: w') := by
          rw [← hu_eq]
          exact hu.1.1.trans (by simp [List.perm_append_singleton])
        exact (List.perm_cons m).mp h1
      have hss_eq : stackSort w'.length R ++ [m] = w' ++ [m] := by
        have hlen : ([] : List ℕ).length + R.length + 1 ≤ (w' ++ [m]).length := by
          simp [hRperm.length_eq]
        have hsp := stackSort_split_eq (L := []) (R := R) (m := m) (by simp) hR_lt
          List.nodup_nil hRnd hlen
        have hsp' : stackSort (w' ++ [m]).length (m :: R) = stackSort R.length R ++ [m] := by
          simp [stackSort] at hsp ⊢
          exact hsp
        rw [← hu_eq] at hsp'
        rw [← hRperm.length_eq, ← hsp']
        exact hu.1.2
      have hssR : stackSort w'.length R = w' := (List.append_left_inj [m]).mp hss_eq
      refine ⟨R, ?_, hu_eq.symm⟩
      rw [Finset.mem_coe, mem_preimages]
      exact ⟨hRperm, hssR⟩
    · intro R hR
      rw [mem_preimages] at hR
      have hR_ne : R ≠ [] := by
        intro h0
        have := hR.1.length_eq
        simp [h0] at this
        exact hw' (List.eq_nil_of_length_eq_zero this.symm)
      have hR_lt : ∀ y ∈ R, y < m := fun y hy => hm y (hR.1.mem_iff.mp hy)
      have hdes : desList (m :: R) = desList R + 1 := by
        have hda := desList_append (List.cons_ne_nil m []) hR_ne
        have hlt : R.head hR_ne < ([m] : List ℕ).getLast (List.cons_ne_nil m []) := by
          simpa using hR_lt (R.head hR_ne) (List.head_mem hR_ne)
        rw [List.singleton_append] at hda
        rw [desList_singleton, zero_add, if_pos hlt] at hda
        exact hda
      rw [hdes, pow_add, pow_one]
      ring
  have hlast_case :
      ∑ u ∈ preimages (w' ++ [m]) with idx u = w'.length, Polynomial.X ^ (desList u + 1) =
        fertList w' := by
    unfold fertList
    symm
    refine Finset.sum_nbij (fun L => L ++ [m]) ?_ ?_ ?_ ?_
    · intro L hL
      rw [mem_preimages] at hL
      rw [Finset.mem_filter, mem_preimages]
      have hL_lt : ∀ y ∈ L, y < m := fun y hy => hm y (hL.1.mem_iff.mp hy)
      have hLnd : L.Nodup := hL.1.nodup_iff.mpr hnd
      have hss : stackSort (w' ++ [m]).length (L ++ [m]) = w' ++ [m] := by
        have hlen : L.length + ([] : List ℕ).length + 1 ≤ (w' ++ [m]).length := by
          simp [hL.1.length_eq]
        have hsp := stackSort_split_eq (L := L) (R := []) (m := m) hL_lt (by simp)
          hLnd List.nodup_nil hlen
        simpa [stackSort, hL.1.length_eq, hL.2] using hsp
      have hidx : idx (L ++ [m]) = w'.length := by
        dsimp [idx]
        have htw := (split_unique_at_max (L := L) (R := []) (m := m) hL_lt (by simp)).2.1
        simpa [hL.1.length_eq] using congrArg List.length htw
      exact ⟨⟨hL.1.append_right [m], hss⟩, hidx⟩
    · intro L₁ _ L₂ _ h
      exact (List.append_left_inj [m]).mp h
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter, mem_preimages] at hu
      have hu_ne : u ≠ [] := by
        intro h0
        have hlen := hu.1.1.length_eq
        simp [h0] at hlen
      have hund : u.Nodup := hu.1.1.nodup_iff.mpr hnd_wm
      have hfold : u.foldr max 0 = m := by
        rw [foldr_max_perm hu.1.1]
        simpa using (split_unique_at_max (L := w') (R := []) hm (by simp)).1
      have hsplit := split_at_max hu_ne hund
      rw [hfold] at hsplit
      rcases hsplit with ⟨heq, hL_lt, _, hLnd, _, hsumlen⟩
      set L := u.takeWhile (fun y => y != m)
      set R := (u.dropWhile (fun y => y != m)).drop 1
      have hulen : u.length = w'.length + 1 := by simpa using hu.1.1.length_eq
      have hR0 : R = [] := by
        apply List.eq_nil_of_length_eq_zero
        have hLlen : L.length = w'.length := hu.2
        omega
      have hu_eq : u = L ++ [m] := by simpa [hR0] using heq
      have hLperm : L.Perm w' := by
        have h1 : (L ++ [m]).Perm (w' ++ [m]) := hu_eq ▸ hu.1.1
        exact (List.perm_append_right_iff [m]).mp h1
      have hss_eq : stackSort w'.length L ++ [m] = w' ++ [m] := by
        have hlen : L.length + ([] : List ℕ).length + 1 ≤ (w' ++ [m]).length := by
          simp [hLperm.length_eq]
        have hsp := stackSort_split_eq (L := L) (R := []) (m := m) hL_lt (by simp)
          hLnd List.nodup_nil hlen
        have hsp' : stackSort (w' ++ [m]).length (L ++ [m]) = stackSort L.length L ++ [m] := by
          simpa [stackSort] using hsp
        rw [← hu_eq] at hsp'
        rw [← hLperm.length_eq, ← hsp']
        exact hu.1.2
      have hssL : stackSort w'.length L = w' := (List.append_left_inj [m]).mp hss_eq
      refine ⟨L, ?_, hu_eq.symm⟩
      rw [Finset.mem_coe, mem_preimages]
      exact ⟨hLperm, hssL⟩
    · intro L hL
      rw [mem_preimages] at hL
      have hL_ne : L ≠ [] := by
        intro h0
        have := hL.1.length_eq
        simp [h0] at this
        exact hw' (List.eq_nil_of_length_eq_zero this.symm)
      have hL_lt : ∀ y ∈ L, y < m := fun y hy => hm y (hL.1.mem_iff.mp hy)
      have hdes : desList (L ++ [m]) = desList L := by
        have hda := desList_append hL_ne (List.cons_ne_nil m [])
        have hnlt : ¬ (([m] : List ℕ).head (List.cons_ne_nil m []) < L.getLast hL_ne) := by
          simp only [List.head_cons, not_lt]
          exact le_of_lt (hL_lt (L.getLast hL_ne) (List.getLast_mem hL_ne))
        rw [desList_singleton, add_zero, if_neg hnlt, add_zero] at hda
        exact hda
      rw [hdes]
  have hmid_case :
      ∑ i ∈ Finset.Ioo 0 w'.length,
          ∑ u ∈ preimages (w' ++ [m]) with idx u = i, Polynomial.X ^ (desList u + 1) =
        ∑ i ∈ Finset.Ioo 0 w'.length, fertList (w'.take i) * fertList (w'.drop i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ioo] at hi
    unfold fertList
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun p => p.1 ++ [m] ++ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨L, R⟩ hp
      rw [Finset.mem_product, mem_preimages, mem_preimages] at hp
      rcases hp with ⟨⟨hLperm, hLss⟩, ⟨hRperm, hRss⟩⟩
      have hL_lt : ∀ y ∈ L, y < m := fun y hy =>
        hm y (List.mem_of_mem_take (hLperm.mem_iff.mp hy))
      have hR_lt : ∀ y ∈ R, y < m := fun y hy =>
        hm y (List.mem_of_mem_drop (hRperm.mem_iff.mp hy))
      have hLnd : L.Nodup := hLperm.nodup_iff.mpr (hnd.sublist (List.take_sublist i w'))
      have hRnd : R.Nodup := hRperm.nodup_iff.mpr (hnd.sublist (List.drop_sublist i w'))
      have htake_len : (w'.take i).length = i := List.length_take_of_le (le_of_lt hi.2)
      have hdrop_len : (w'.drop i).length = w'.length - i := List.length_drop
      have hLlen : L.length = i := by simpa [htake_len] using hLperm.length_eq
      have hRlen : R.length = w'.length - i := by simpa [hdrop_len] using hRperm.length_eq
      have hss : stackSort (w' ++ [m]).length (L ++ [m] ++ R) = w' ++ [m] := by
        have hlen : L.length + R.length + 1 ≤ (w' ++ [m]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have hsp := stackSort_split_eq (L := L) (R := R) (m := m) hL_lt hR_lt hLnd hRnd hlen
        rw [hLlen, ← htake_len, hLss, hRlen, ← hdrop_len, hRss] at hsp
        simpa [List.take_append_drop] using hsp
      have hperm : (L ++ [m] ++ R).Perm (w' ++ [m]) := by
        have h1 : (L ++ [m] ++ R).Perm (L ++ R ++ [m]) := by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left L (List.perm_append_comm)
        refine h1.trans ?_
        have h2 : (L ++ R).Perm w' := by
          simpa [List.take_append_drop] using hLperm.append hRperm
        exact h2.append_right [m]
      have hidx : idx (L ++ [m] ++ R) = i := by
        dsimp [idx]
        have htw := (split_unique_at_max (L := L) (R := R) (m := m) hL_lt hR_lt).2.1
        rw [htw, hLlen]
      rw [Finset.mem_filter, mem_preimages]
      exact ⟨⟨hperm, hss⟩, hidx⟩
    · rintro ⟨L₁, R₁⟩ hp₁ ⟨L₂, R₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product, mem_preimages, mem_preimages] at hp₁ hp₂
      have htake_len : (w'.take i).length = i := List.length_take_of_le (le_of_lt hi.2)
      have hL1len : L₁.length = i := by simpa [htake_len] using hp₁.1.1.length_eq
      have hL2len : L₂.length = i := by simpa [htake_len] using hp₂.1.1.length_eq
      have heq' : L₁ ++ ([m] ++ R₁) = L₂ ++ ([m] ++ R₂) := by
        simpa [List.append_assoc] using heq
      obtain ⟨hL, hR⟩ := List.append_inj heq' (hL1len.trans hL2len.symm)
      have hR' : R₁ = R₂ := (List.cons.inj hR).2
      exact Prod.ext hL hR'
    · intro u hu
      rw [Finset.mem_coe, Finset.mem_filter, mem_preimages] at hu
      have hu_ne : u ≠ [] := by
        intro h0
        have hlen := hu.1.1.length_eq
        simp [h0] at hlen
      have hund : u.Nodup := hu.1.1.nodup_iff.mpr hnd_wm
      have hfold : u.foldr max 0 = m := by
        rw [foldr_max_perm hu.1.1]
        simpa using (split_unique_at_max (L := w') (R := []) hm (by simp)).1
      have hsplit := split_at_max hu_ne hund
      rw [hfold] at hsplit
      rcases hsplit with ⟨heq, hL_lt, hR_lt, hLnd, hRnd, hsumlen⟩
      set L := u.takeWhile (fun y => y != m)
      set R := (u.dropWhile (fun y => y != m)).drop 1
      have hLlen : L.length = i := hu.2
      have hulen : u.length = w'.length + 1 := by simpa using hu.1.1.length_eq
      have hRlen : R.length = w'.length - i := by omega
      have hlen_le : L.length + R.length + 1 ≤ (w' ++ [m]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hsp := stackSort_split_eq (L := L) (R := R) (m := m) hL_lt hR_lt hLnd hRnd hlen_le
      rw [← heq] at hsp
      have hss_eq : stackSort L.length L ++ stackSort R.length R ++ [m] = w' ++ [m] :=
        hsp.symm.trans hu.1.2
      have hss_lr : stackSort L.length L ++ stackSort R.length R = w' :=
        (List.append_left_inj [m]).mp hss_eq
      have hLss_len : (stackSort L.length L).length = i := by
        rw [stackSort_length hLnd (le_refl _), hLlen]
      have hLss_eq : stackSort L.length L = w'.take i := by
        have h := congrArg (List.take i) hss_lr
        rwa [List.take_append_of_le_length (le_of_eq hLss_len.symm),
          List.take_of_length_le (le_of_eq hLss_len)] at h
      have hRss_eq : stackSort R.length R = w'.drop i := by
        have h := congrArg (List.drop i) hss_lr
        rwa [List.drop_append_of_le_length (le_of_eq hLss_len.symm),
          List.drop_of_length_le (le_of_eq hLss_len), List.nil_append] at h
      have hLperm : L.Perm (w'.take i) := by
        rw [← hLss_eq]
        exact (stackSort_perm L.length hLnd (le_refl _)).symm
      have hRperm : R.Perm (w'.drop i) := by
        rw [← hRss_eq]
        exact (stackSort_perm R.length hRnd (le_refl _)).symm
      have htake_len : (w'.take i).length = i := List.length_take_of_le (le_of_lt hi.2)
      have hdrop_len : (w'.drop i).length = w'.length - i := List.length_drop
      refine ⟨(L, R), ?_, heq.symm⟩
      rw [Finset.mem_coe, Finset.mem_product, mem_preimages, mem_preimages]
      dsimp only
      refine ⟨⟨hLperm, ?_⟩, ⟨hRperm, ?_⟩⟩
      · rw [htake_len, ← hLss_eq, hLlen]
      · rw [hdrop_len, ← hRss_eq, hRlen]
    · rintro ⟨L, R⟩ hp
      rw [Finset.mem_product, mem_preimages, mem_preimages] at hp
      dsimp only
      have hL_ne : L ≠ [] := by
        intro h0
        have hlen := hp.1.1.length_eq
        simp [h0, List.length_take_of_le (le_of_lt hi.2)] at hlen
        omega
      have hR_ne : R ≠ [] := by
        intro h0
        have hlen := hp.2.1.length_eq
        simp [h0, List.length_drop] at hlen
        omega
      have hL_lt : ∀ y ∈ L, y < m := fun y hy =>
        hm y (List.mem_of_mem_take (hp.1.1.mem_iff.mp hy))
      have hR_lt : ∀ y ∈ R, y < m := fun y hy =>
        hm y (List.mem_of_mem_drop (hp.2.1.mem_iff.mp hy))
      have hdes1 : desList (L ++ [m]) = desList L := by
        have hda := desList_append hL_ne (List.cons_ne_nil m [])
        have hnlt : ¬ (([m] : List ℕ).head (List.cons_ne_nil m []) < L.getLast hL_ne) := by
          simp only [List.head_cons, not_lt]
          exact le_of_lt (hL_lt (L.getLast hL_ne) (List.getLast_mem hL_ne))
        rw [desList_singleton, add_zero, if_neg hnlt, add_zero] at hda
        exact hda
      have hdes2 : desList (L ++ [m] ++ R) = desList L + 1 + desList R := by
        have hda := desList_append (u := L ++ [m]) (v := R) (by simp) hR_ne
        have hlt : R.head hR_ne < (L ++ [m]).getLast (by simp) := by
          simp only [List.getLast_append_singleton]
          exact hR_lt (R.head hR_ne) (List.head_mem hR_ne)
        rw [hda, hdes1, if_pos hlt]
        omega
      rw [hdes2]
      simp only [pow_add, pow_one]
      ring
  rw [hzero_case, hlast_case, hmid_case]
  ring

end ListStackSort

section MasterConvolution

open OMA.S_arxiv_2102_11836

/-- Appends `t` strictly increasing maxima `M, M + 1, ..., M + t - 1` to `w`. -/
def appendMaxima (w : List ℕ) (M t : ℕ) : List ℕ :=
  w ++ List.ofFn (fun i : Fin t => M + i.1)

/-- The `t`-th shifted fiber polynomial `G(w, t)` obtained by appending `t` maxima to `w`. -/
noncomputable def G (w : List ℕ) (t : ℕ) : Polynomial ℝ :=
  fertList (appendMaxima w (w.foldr max 0 + 1) t)

/-- The `n`-th Narayana polynomial `N_n(X)`. -/
noncomputable def narayana (n : ℕ) : Polynomial ℝ :=
  fertList (List.range n)

/-- Defant's binary insertion operator `J(τ, ρ)`. -/
def J (τ ρ : List ℕ) : List ℕ :=
  τ.map (· + ρ.length) ++ ρ ++ [τ.length + ρ.length]

lemma appendMaxima_zero (w : List ℕ) (M : ℕ) : appendMaxima w M 0 = w := by
  simp [appendMaxima]

lemma appendMaxima_succ (w : List ℕ) (M t : ℕ) :
    appendMaxima w M (t + 1) = appendMaxima w M t ++ [M + t] := by
  simp only [appendMaxima, List.ofFn_succ', Fin.val_castSucc, Fin.val_last,
    List.concat_eq_append, List.append_assoc]

lemma mem_appendMaxima_iff {w : List ℕ} {M t x : ℕ} :
    x ∈ appendMaxima w M t ↔ x ∈ w ∨ ∃ i < t, x = M + i := by
  simp only [appendMaxima, List.mem_append, List.mem_ofFn]
  constructor
  · rintro (hx | ⟨i, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨i.1, i.isLt, rfl⟩
  · rintro (hx | ⟨i, hi, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨⟨i, hi⟩, rfl⟩

lemma appendMaxima_nodup {w : List ℕ} {M t : ℕ} (hnd : w.Nodup) (hM : ∀ x ∈ w, x < M) :
    (appendMaxima w M t).Nodup := by
  rw [appendMaxima, List.nodup_append]
  refine ⟨hnd, ?_, ?_⟩
  · rw [List.nodup_ofFn]
    intro i j hij
    dsimp only at hij
    exact Fin.ext (by omega)
  · intro x hx y hy hxy
    rw [List.mem_ofFn] at hy
    rcases hy with ⟨i, rfl⟩
    have := hM x hx
    omega

lemma appendMaxima_ne_nil {w : List ℕ} {M t : ℕ} (hw : w ≠ []) :
    appendMaxima w M t ≠ [] := by
  simp [appendMaxima, hw]

lemma foldr_max_lt {w : List ℕ} {M : ℕ} (hM : ∀ x ∈ w, x < M) (hMpos : 0 < M) :
    w.foldr max 0 < M := by
  induction w with
  | nil => simpa using hMpos
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_lt (hM a List.mem_cons_self) (ih (fun x hx => hM x (List.mem_cons_of_mem a hx)))

lemma G_eq_fertList_appendMaxima {w : List ℕ} {M t : ℕ}
    (hnd : w.Nodup) (hM : ∀ x ∈ w, x < M) :
    G w t = fertList (appendMaxima w M t) := by
  unfold G
  set M₀ := w.foldr max 0 + 1
  let φ : ℕ → ℕ := fun x => if x < M₀ then x else M + (x - M₀)
  have hM₀_lt : ∀ x ∈ w, x < M₀ := fun x hx => Nat.lt_succ_of_le (le_foldr_max hx)
  have hnd₀ : (appendMaxima w M₀ t).Nodup := appendMaxima_nodup hnd hM₀_lt
  have hmap : (appendMaxima w M₀ t).map φ = appendMaxima w M t := by
    simp only [appendMaxima, List.map_append, List.map_ofFn]
    congr 1
    · rw [List.map_congr_left (g := id) (fun x hx => by simp [φ, hM₀_lt x hx]), List.map_id]
    · congr 1
      ext i
      simp [φ]
  have hφ : ∀ a ∈ appendMaxima w M₀ t, ∀ b ∈ appendMaxima w M₀ t, a < b → φ a < φ b := by
    intro a ha b hb hab
    rw [mem_appendMaxima_iff] at ha hb
    rcases ha with ha | ⟨i, _, rfl⟩ <;> rcases hb with hb | ⟨j, _, rfl⟩
    · simp only [φ, if_pos (hM₀_lt a ha), if_pos (hM₀_lt b hb)]
      exact hab
    · simp only [φ, if_pos (hM₀_lt a ha), if_neg (by omega : ¬ (M₀ + j < M₀))]
      exact lt_of_lt_of_le (hM a ha) (by omega)
    · exfalso
      have := hM₀_lt b hb
      omega
    · simp only [φ, if_neg (by omega : ¬ (M₀ + i < M₀)), if_neg (by omega : ¬ (M₀ + j < M₀))]
      omega
  rw [← hmap, fertList_map_orderIso hnd₀ φ hφ]

lemma G_zero (w : List ℕ) : G w 0 = fertList w := by
  simp [G, appendMaxima_zero]

lemma G_appendMaxima {w : List ℕ} {M b t : ℕ} (hnd : w.Nodup) (hM : ∀ x ∈ w, x < M) :
    G (appendMaxima w M b) t = G w (t + b) := by
  have hndb : (appendMaxima w M b).Nodup := appendMaxima_nodup hnd hM
  rw [G_eq_fertList_appendMaxima hndb (M := M + b) (by
    intro x hx
    rw [mem_appendMaxima_iff] at hx
    rcases hx with hx | ⟨i, hi, rfl⟩
    · exact lt_of_lt_of_le (hM x hx) (Nat.le_add_right M b)
    · omega)]
  rw [G_eq_fertList_appendMaxima hnd (M := M) hM]
  congr 1
  simp only [appendMaxima, List.append_assoc]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    simp only [List.length_append, List.length_ofFn] at hk1 hk2
    by_cases hkb : k < b
    · rw [List.getElem_append_left (by simpa using hkb)]
      simp only [List.getElem_ofFn]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hkb)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      omega

lemma G_map_add {w : List ℕ} (hnd : w.Nodup) (c t : ℕ) :
    G (w.map (· + c)) t = G w t := by
  let M₀ := w.foldr max 0 + 1
  have hM₀ : ∀ x ∈ w, x < M₀ := fun x hx => Nat.lt_succ_of_le (le_foldr_max hx)
  have hMc : ∀ y ∈ w.map (· + c), y < M₀ + c := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have := hM₀ x hx
    omega
  rw [G_eq_fertList_appendMaxima (hnd.map (fun _ _ h => by omega)) hMc]
  rw [G_eq_fertList_appendMaxima hnd hM₀]
  have hmap : (appendMaxima w M₀ t).map (· + c) = appendMaxima (w.map (· + c)) (M₀ + c) t := by
    simp only [appendMaxima, List.map_append, List.map_ofFn]
    exact congrArg (w.map (· + c) ++ ·) (congrArg List.ofFn (funext fun i => by dsimp; omega))
  rw [← hmap, fertList_map_orderIso (appendMaxima_nodup hnd hM₀) (· + c) (fun _ _ _ _ h => by omega)]

lemma G_range (a t : ℕ) :
    G (List.range a) t = narayana (a + t) := by
  rw [G_eq_fertList_appendMaxima List.nodup_range (fun x hx => List.mem_range.mp hx)]
  unfold narayana
  congr 1
  unfold appendMaxima
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_append, List.length_range, List.length_ofFn] at hi1
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simpa using hia)]
      simp
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hia)]
      simp only [List.getElem_ofFn, List.getElem_range, List.length_range]
      omega

lemma narayana_one : narayana 1 = Polynomial.X := by
  simpa [narayana, List.range_one] using fertList_singleton 0

lemma narayana_succ {n : ℕ} (hn : 1 ≤ n) :
    narayana (n + 1) =
      (Polynomial.X + 1) * narayana n +
      ∑ i ∈ Finset.Ioo 0 n, narayana i * narayana (n - i) := by
  unfold narayana
  rw [List.range_succ]
  have hne : List.range n ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp at this
    omega
  rw [fertList_append_max hne List.nodup_range (fun y hy => List.mem_range.mp hy)]
  simp only [List.length_range]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Ioo] at hi
  have htake : (List.range n).take i = List.range i := by
    apply List.ext_getElem
    · simp [le_of_lt hi.2]
    · intro k hk1 hk2
      simp
  have hdrop : (List.range n).drop i = (List.range (n - i)).map (· + i) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_drop, List.getElem_range, List.getElem_map]
      omega
  rw [htake, hdrop, fertList_map_orderIso List.nodup_range (· + i) (fun _ _ _ _ h => by omega)]

lemma G_succ {w : List ℕ} (hw : w ≠ []) (hnd : w.Nodup) (t : ℕ) :
    G w (t + 1) =
      (Polynomial.X + 1) * G w t +
      (∑ i ∈ Finset.Ioo 0 w.length, fertList (w.take i) * G (w.drop i) t) +
      (∑ u ∈ Finset.range t, G w u * narayana (t - u)) := by
  conv_lhs => unfold G
  set M₀ := w.foldr max 0 + 1
  have hM₀ : ∀ x ∈ w, x < M₀ := fun x hx => Nat.lt_succ_of_le (le_foldr_max hx)
  rw [appendMaxima_succ]
  have hne : appendMaxima w M₀ t ≠ [] := appendMaxima_ne_nil hw
  have hndt : (appendMaxima w M₀ t).Nodup := appendMaxima_nodup hnd hM₀
  have hm : ∀ y ∈ appendMaxima w M₀ t, y < M₀ + t := by
    intro y hy
    rw [mem_appendMaxima_iff] at hy
    rcases hy with hy | ⟨i, hi, rfl⟩
    · exact lt_of_lt_of_le (hM₀ y hy) (by omega)
    · omega
  rw [fertList_append_max hne hndt hm]
  have hlen : (appendMaxima w M₀ t).length = w.length + t := by
    simp [appendMaxima]
  rw [hlen]
  have hsplit_Ioo :
      ∀ f : ℕ → Polynomial ℝ,
        ∑ i ∈ Finset.Ioo 0 (w.length + t), f i =
          ∑ i ∈ Finset.Ioo 0 w.length, f i +
          (if t = 0 then 0 else f w.length + ∑ u ∈ Finset.Ioo 0 t, f (w.length + u)) := by
    intro f
    cases t with
    | zero => simp
    | succ t' =>
      rw [if_neg (Nat.succ_ne_zero _)]
      have hset :
          Finset.Ioo 0 (w.length + (t' + 1)) =
            Finset.Ioo 0 w.length ∪
            insert w.length ((Finset.Ioo 0 (t' + 1)).map (addLeftEmbedding w.length)) := by
        ext i
        simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_insert, Finset.mem_map,
          addLeftEmbedding_apply]
        have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
        constructor
        · intro ⟨hi0, hilt⟩
          rcases lt_trichotomy i w.length with h | rfl | h
          · exact Or.inl ⟨hi0, h⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨i - w.length, ⟨by omega, by omega⟩, by omega⟩)
        · rintro (⟨h1, h2⟩ | rfl | ⟨u, ⟨hu1, hu2⟩, rfl⟩)
          · omega
          · omega
          · omega
      rw [hset, Finset.sum_union, Finset.sum_insert, Finset.sum_map]
      · simp only [addLeftEmbedding_apply]
      · simp
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_map, addLeftEmbedding_apply] at hi1 hi2
        omega
  rw [hsplit_Ioo]
  have hmid :
      ∑ i ∈ Finset.Ioo 0 w.length,
          fertList ((appendMaxima w M₀ t).take i) * fertList ((appendMaxima w M₀ t).drop i) =
        ∑ i ∈ Finset.Ioo 0 w.length, fertList (w.take i) * G (w.drop i) t := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ioo] at hi
    have htake : (appendMaxima w M₀ t).take i = w.take i := by
      simp [appendMaxima, List.take_append_of_le_length (le_of_lt hi.2)]
    have hdrop : (appendMaxima w M₀ t).drop i = appendMaxima (w.drop i) M₀ t := by
      simp [appendMaxima, List.drop_append_of_le_length (le_of_lt hi.2)]
    have hnd_drop : (w.drop i).Nodup := hnd.sublist (List.drop_sublist i w)
    have hM_drop : ∀ x ∈ w.drop i, x < M₀ := fun x hx => hM₀ x (List.mem_of_mem_drop hx)
    rw [htake, hdrop, G_eq_fertList_appendMaxima hnd_drop hM_drop]
  have htail :
      (if t = 0 then (0 : Polynomial ℝ)
       else
         fertList ((appendMaxima w M₀ t).take w.length) *
           fertList ((appendMaxima w M₀ t).drop w.length) +
         ∑ u ∈ Finset.Ioo 0 t,
           fertList ((appendMaxima w M₀ t).take (w.length + u)) *
             fertList ((appendMaxima w M₀ t).drop (w.length + u))) =
        ∑ u ∈ Finset.range t, G w u * narayana (t - u) := by
    cases t with
    | zero => simp
    | succ t' =>
      rw [if_neg (Nat.succ_ne_zero _)]
      have h0take : (appendMaxima w M₀ (t' + 1)).take w.length = w := by
        simp [appendMaxima]
      have h0drop :
          fertList ((appendMaxima w M₀ (t' + 1)).drop w.length) = narayana (t' + 1) := by
        have hd :
            (appendMaxima w M₀ (t' + 1)).drop w.length =
              (List.range (t' + 1)).map (· + M₀) := by
          simp only [appendMaxima, List.drop_left]
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
            omega
        rw [hd, fertList_map_orderIso List.nodup_range (· + M₀) (fun _ _ _ _ h => by omega)]
        rfl
      have hutake :
          ∀ u ∈ Finset.Ioo 0 (t' + 1),
            fertList ((appendMaxima w M₀ (t' + 1)).take (w.length + u)) = G w u := by
        intro u hu
        rw [Finset.mem_Ioo] at hu
        have htk : (appendMaxima w M₀ (t' + 1)).take (w.length + u) = appendMaxima w M₀ u := by
          unfold appendMaxima
          rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          congr 1
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 hk2
            simp only [List.getElem_take, List.getElem_ofFn]
        rw [htk]
        rfl
      have hudrop :
          ∀ u ∈ Finset.Ioo 0 (t' + 1),
            fertList ((appendMaxima w M₀ (t' + 1)).drop (w.length + u)) = narayana (t' + 1 - u) := by
        intro u hu
        rw [Finset.mem_Ioo] at hu
        have hdr :
            (appendMaxima w M₀ (t' + 1)).drop (w.length + u) =
              (List.range (t' + 1 - u)).map (· + (M₀ + u)) := by
          unfold appendMaxima
          rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
            Nat.add_sub_cancel_left]
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range]
            omega
        rw [hdr, fertList_map_orderIso List.nodup_range (· + (M₀ + u))
          (fun _ _ _ _ h => by omega)]
        rfl
      rw [h0take, h0drop]
      have hr0 : G w 0 = fertList w := G_zero w
      rw [← hr0]
      have hsum_congr :
          ∑ u ∈ Finset.Ioo 0 (t' + 1),
              fertList ((appendMaxima w M₀ (t' + 1)).take (w.length + u)) *
                fertList ((appendMaxima w M₀ (t' + 1)).drop (w.length + u)) =
            ∑ u ∈ Finset.Ioo 0 (t' + 1), G w u * narayana (t' + 1 - u) :=
        Finset.sum_congr rfl fun u hu => by rw [hutake u hu, hudrop u hu]
      rw [hsum_congr]
      have hrange_ins : Finset.range (t' + 1) = insert 0 (Finset.Ioo 0 (t' + 1)) := by
        ext u
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        omega
      conv_rhs => rw [hrange_ins, Finset.sum_insert (by simp)]
      simp
  rw [hmid, htail]
  have hGt : fertList (appendMaxima w M₀ t) = G w t := rfl
  rw [hGt]
  ring

private lemma fertList_append_drop_lt {α β : List ℕ} (hα : α ≠ []) (hβ : β ≠ [])
    (hndα : α.Nodup) (hndβ : β.Nodup) (hlt : ∀ x ∈ α, ∀ y ∈ β, y < x) :
    fertList (α ++ β) = 0 := by
  let m := β.getLast hβ
  have hm_mem : m ∈ β := List.getLast_mem hβ
  have hβ_eq : β.dropLast ++ [m] = β := List.dropLast_append_getLast hβ
  have hsplit : α ++ β = (α ++ β.dropLast) ++ [m] := by
    rw [List.append_assoc, hβ_eq]
  have hnd_ab : (α ++ β).Nodup := by
    rw [List.nodup_append]
    exact ⟨hndα, hndβ, fun x hx y hy hxy => by
      have := hlt x hx y hy
      omega⟩
  rw [hsplit]
  refine fertList_eq_zero_of_not_max (hsplit ▸ hnd_ab) ?_
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil α hα
  exact ⟨x, List.mem_append_left _ hx, hlt x hx m hm_mem⟩

lemma G_rawJ :
    ∀ (t : ℕ) (α β : List ℕ) (M : ℕ),
      α ≠ [] → β ≠ [] → α.Nodup → β.Nodup →
      (∀ x ∈ α, ∀ y ∈ β, y < x) → (∀ x ∈ α, x < M) →
      G (α ++ β ++ [M]) t = ∑ u ∈ Finset.range (t + 1), G α u * G β (t - u) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro α β M hα hβ hndα hndβ hlt hM
    have hnd_ab : (α ++ β).Nodup := by
      rw [List.nodup_append]
      exact ⟨hndα, hndβ, fun x hx y hy hxy => by
        have := hlt x hx y hy
        omega⟩
    have hM_ab : ∀ y ∈ α ++ β, y < M := by
      intro y hy
      rcases List.mem_append.mp hy with hyα | hyβ
      · exact hM y hyα
      · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil α hα
        exact lt_trans (hlt x hx y hyβ) (hM x hx)
    have hnd_w : (α ++ β ++ [M]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd_ab, List.nodup_singleton M, fun x hx y hy hxy => ?_⟩
      simp only [List.mem_singleton] at hy
      have := hM_ab x hx
      omega
    cases t with
    | zero =>
      rw [G_zero, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, G_zero, G_zero]
      have hne_ab : α ++ β ≠ [] := by simp [hα]
      rw [fertList_append_max hne_ab hnd_ab hM_ab]
      rw [fertList_append_drop_lt hα hβ hndα hndβ hlt, mul_zero, zero_add]
      have hlen_ab : (α ++ β).length = α.length + β.length := List.length_append
      rw [hlen_ab]
      have hα_pos : 0 < α.length := List.length_pos_of_ne_nil hα
      have hβ_pos : 0 < β.length := List.length_pos_of_ne_nil hβ
      have hmem : α.length ∈ Finset.Ioo 0 (α.length + β.length) :=
        Finset.mem_Ioo.mpr ⟨hα_pos, by omega⟩
      rw [Finset.sum_eq_single α.length]
      · simp
      · intro i hi hne
        rw [Finset.mem_Ioo] at hi
        rcases lt_or_gt_of_ne hne with hilt | higt
        · have htake : (α ++ β).take i = α.take i :=
            List.take_append_of_le_length (le_of_lt hilt)
          have hdrop : (α ++ β).drop i = α.drop i ++ β :=
            List.drop_append_of_le_length (le_of_lt hilt)
          have hdrop_ne : α.drop i ≠ [] := by
            intro h0
            have := congrArg List.length h0
            simp at this
            omega
          have hdrop_nd : (α.drop i).Nodup := hndα.sublist (List.drop_sublist i α)
          have hdrop_lt : ∀ x ∈ α.drop i, ∀ y ∈ β, y < x :=
            fun x hx y hy => hlt x (List.mem_of_mem_drop hx) y hy
          rw [hdrop, fertList_append_drop_lt hdrop_ne hβ hdrop_nd hndβ hdrop_lt, mul_zero]
        · have htake : (α ++ β).take i = α ++ β.take (i - α.length) := by
            rw [List.take_append, List.take_of_length_le (le_of_lt higt)]
          have htake_ne : β.take (i - α.length) ≠ [] := by
            intro h0
            have := congrArg List.length h0
            simp only [List.length_take, List.length_nil] at this
            omega
          have htake_nd : (β.take (i - α.length)).Nodup :=
            hndβ.sublist (List.take_sublist _ β)
          have htake_lt : ∀ x ∈ α, ∀ y ∈ β.take (i - α.length), y < x :=
            fun x hx y hy => hlt x hx y (List.mem_of_mem_take hy)
          rw [htake, fertList_append_drop_lt hα htake_ne hndα htake_nd htake_lt, zero_mul]
      · intro hnot; exact absurd hmem hnot
    | succ k =>
      let w := α ++ β ++ [M]
      have hw : w ≠ [] := by simp [w]
      rw [G_succ hw hnd_w k]
      have ihk := ih k (Nat.lt_succ_self k) α β M hα hβ hndα hndβ hlt hM
      have hterm1 :
          (Polynomial.X + 1) * G w k =
            ∑ r ∈ Finset.range (k + 1), ((Polynomial.X + 1) * G α (k - r)) * G β r := by
        rw [ihk, ← Finset.sum_range_reflect (fun u => G α u * G β (k - u)) (k + 1)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hsub : k - (k + 1 - 1 - r) = r := by omega
        have hsub2 : k + 1 - 1 - r = k - r := by omega
        rw [hsub, hsub2]
        ring
      have hα_pos : 0 < α.length := List.length_pos_of_ne_nil hα
      have hβ_pos : 0 < β.length := List.length_pos_of_ne_nil hβ
      have hlen_w : w.length = α.length + β.length + 1 := by
        simp only [w, List.length_append, List.length_singleton]
      have hsplit_Ioo :
          ∑ i ∈ Finset.Ioo 0 w.length, fertList (w.take i) * G (w.drop i) k =
            ∑ i ∈ Finset.Ioo 0 α.length, fertList (w.take i) * G (w.drop i) k +
            fertList (w.take α.length) * G (w.drop α.length) k +
            ∑ i ∈ Finset.Ioo α.length w.length, fertList (w.take i) * G (w.drop i) k := by
        rw [hlen_w]
        have hset1 :
            Finset.Ioo 0 (α.length + β.length + 1) =
              Finset.Ioo 0 α.length ∪
              insert α.length (Finset.Ioo α.length (α.length + β.length + 1)) := by
          ext i
          simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_insert]
          omega
        rw [hset1, Finset.sum_union, Finset.sum_insert]
        · ring
        · simp
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_Ioo, Finset.mem_insert] at hi1 hi2
          omega
      have hmid1 :
          ∑ i ∈ Finset.Ioo 0 α.length, fertList (w.take i) * G (w.drop i) k =
            ∑ r ∈ Finset.range (k + 1),
              (∑ i ∈ Finset.Ioo 0 α.length, fertList (α.take i) * G (α.drop i) (k - r)) * G β r := by
        have hcongr :
            ∑ i ∈ Finset.Ioo 0 α.length, fertList (w.take i) * G (w.drop i) k =
              ∑ i ∈ Finset.Ioo 0 α.length,
                ∑ r ∈ Finset.range (k + 1),
                  fertList (α.take i) * G (α.drop i) (k - r) * G β r := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Ioo] at hi
          have htk : w.take i = α.take i := by
            simp only [w, List.append_assoc]
            exact List.take_append_of_le_length (le_of_lt hi.2)
          have hdr : w.drop i = α.drop i ++ β ++ [M] := by
            dsimp only [w]
            rw [List.append_assoc, List.drop_append_of_le_length (le_of_lt hi.2),
              ← List.append_assoc]
          have hdrop_ne : α.drop i ≠ [] := by
            intro h0
            have := congrArg List.length h0
            simp at this
            omega
          have hdrop_nd : (α.drop i).Nodup := hndα.sublist (List.drop_sublist i α)
          have hdrop_lt : ∀ x ∈ α.drop i, ∀ y ∈ β, y < x :=
            fun x hx y hy => hlt x (List.mem_of_mem_drop hx) y hy
          have hdrop_M : ∀ x ∈ α.drop i, x < M :=
            fun x hx => hM x (List.mem_of_mem_drop hx)
          have ihd := ih k (Nat.lt_succ_self k) (α.drop i) β M hdrop_ne hβ hdrop_nd hndβ
            hdrop_lt hdrop_M
          rw [htk, hdr, ihd, ← Finset.sum_range_reflect (fun u => G (α.drop i) u * G β (k - u)) (k + 1)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hsub : k - (k + 1 - 1 - r) = r := by omega
          have hsub2 : k + 1 - 1 - r = k - r := by omega
          rw [hsub, hsub2]
          ring
        rw [hcongr, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_mul]
      have hmid2 :
          fertList (w.take α.length) * G (w.drop α.length) k = G α 0 * G β (k + 1) := by
        have htk : w.take α.length = α := by
          simp only [w, List.append_assoc, List.take_left]
        have hdr : w.drop α.length = appendMaxima β M 1 := by
          simp only [w, List.append_assoc, List.drop_left, appendMaxima, List.ofFn_succ',
            List.ofFn_zero]
          rfl
        have hMβ : ∀ y ∈ β, y < M := by
          intro y hy
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil α hα
          exact lt_trans (hlt x hx y hy) (hM x hx)
        rw [htk, hdr, G_zero, G_appendMaxima hndβ hMβ]
      have hmid3 :
          ∑ i ∈ Finset.Ioo α.length w.length, fertList (w.take i) * G (w.drop i) k = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_Ioo, hlen_w] at hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi.2) with hilt | rfl
        · have htk : w.take i = α ++ β.take (i - α.length) := by
            dsimp only [w]
            rw [List.append_assoc, List.take_append, List.take_of_length_le (le_of_lt hi.1)]
            congr 1
            exact List.take_append_of_le_length (by omega)
          have htk_ne : β.take (i - α.length) ≠ [] := by
            intro h0
            have := congrArg List.length h0
            simp only [List.length_take, List.length_nil] at this
            omega
          have htk_nd : (β.take (i - α.length)).Nodup := hndβ.sublist (List.take_sublist _ β)
          have htk_lt : ∀ x ∈ α, ∀ y ∈ β.take (i - α.length), y < x :=
            fun x hx y hy => hlt x hx y (List.mem_of_mem_take hy)
          rw [htk, fertList_append_drop_lt hα htk_ne hndα htk_nd htk_lt, zero_mul]
        · have htk : w.take (α.length + β.length) = α ++ β := by
            dsimp only [w]
            rw [← List.length_append, List.take_left]
          rw [htk, fertList_append_drop_lt hα hβ hndα hndβ hlt, zero_mul]
      have hterm3 :
          ∑ s ∈ Finset.range k, G w s * narayana (k - s) =
            ∑ r ∈ Finset.range (k + 1),
              (∑ u ∈ Finset.range (k - r), G α u * narayana ((k - r) - u)) * G β r := by
        have hstep1 :
            ∑ s ∈ Finset.range k, G w s * narayana (k - s) =
              ∑ s ∈ Finset.range k, ∑ r ∈ Finset.range (k + 1),
                if r ≤ s then G α (s - r) * narayana (k - s) * G β r else 0 := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mem_range] at hs
          rw [ih s (by omega) α β M hα hβ hndα hndβ hlt hM]
          rw [← Finset.sum_range_reflect (fun u => G α u * G β (s - u)) (s + 1), Finset.sum_mul]
          have hsub :
              ∑ r ∈ Finset.range (s + 1), G α (s + 1 - 1 - r) * G β (s - (s + 1 - 1 - r)) *
                  narayana (k - s) =
                ∑ r ∈ Finset.range (k + 1),
                  if r ≤ s then G α (s - r) * narayana (k - s) * G β r else 0 := by
            symm
            rw [← Finset.sum_filter]
            have hfil : (Finset.range (k + 1)).filter (· ≤ s) = Finset.range (s + 1) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_range]
              omega
            rw [hfil]
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [Finset.mem_range] at hr
            have h1 : s + 1 - 1 - r = s - r := by omega
            have h2 : s - (s - r) = r := by omega
            rw [h1, h2]
            ring
          exact hsub
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        rw [← Finset.sum_filter]
        have hfil : (Finset.range k).filter (fun s => r ≤ s) =
            (Finset.range (k - r)).map (addLeftEmbedding r) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
          constructor
          · intro ⟨hs, hrs⟩
            exact ⟨s - r, by omega, by omega⟩
          · rintro ⟨u, hu, rfl⟩
            omega
        rw [hfil, Finset.sum_map, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu => ?_
        simp only [addLeftEmbedding_apply]
        have h1 : r + u - r = u := by omega
        have h2 : k - (r + u) = (k - r) - u := by omega
        rw [h1, h2]
      rw [hterm1, hsplit_Ioo, hmid1, hmid2, hmid3, add_zero, hterm3]
      have hcombine :
          ∑ r ∈ Finset.range (k + 1), ((Polynomial.X + 1) * G α (k - r)) * G β r +
            (∑ r ∈ Finset.range (k + 1),
              (∑ i ∈ Finset.Ioo 0 α.length, fertList (α.take i) * G (α.drop i) (k - r)) * G β r +
            G α 0 * G β (k + 1)) +
            ∑ r ∈ Finset.range (k + 1),
              (∑ u ∈ Finset.range (k - r), G α u * narayana ((k - r) - u)) * G β r =
            ∑ r ∈ Finset.range (k + 1), G α (k + 1 - r) * G β r + G α 0 * G β (k + 1) := by
        have h3sums :
            ∑ r ∈ Finset.range (k + 1), ((Polynomial.X + 1) * G α (k - r)) * G β r +
              ∑ r ∈ Finset.range (k + 1),
                (∑ i ∈ Finset.Ioo 0 α.length, fertList (α.take i) * G (α.drop i) (k - r)) * G β r +
              ∑ r ∈ Finset.range (k + 1),
                (∑ u ∈ Finset.range (k - r), G α u * narayana ((k - r) - u)) * G β r =
              ∑ r ∈ Finset.range (k + 1), G α (k + 1 - r) * G β r := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hexp : k + 1 - r = (k - r) + 1 := by omega
          rw [hexp, G_succ hα hndα (k - r)]
          ring
        rw [← h3sums]
        ring
      rw [hcombine]
      have hlast : G α 0 * G β (k + 1) = G α (k + 1 - (k + 1)) * G β (k + 1) := by simp
      rw [hlast, ← Finset.sum_range_succ (fun r => G α (k + 1 - r) * G β r) (k + 1)]
      rw [← Finset.sum_range_reflect (fun u => G α u * G β (k + 1 - u)) (k + 2)]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have h1 : k + 2 - 1 - r = k + 1 - r := by omega
      have h2 : k + 1 - (k + 1 - r) = r := by omega
      rw [h1, h2]

lemma isPermList_J {τ ρ : List ℕ} (hτ : IsPermList τ) (hρ : IsPermList ρ) :
    IsPermList (J τ ρ) := by
  unfold IsPermList J
  have hlen : (τ.map (· + ρ.length) ++ ρ ++ [τ.length + ρ.length]).length =
      τ.length + ρ.length + 1 := by
    simp only [List.length_append, List.length_map, List.length_singleton]
  rw [hlen]
  have h1 : (τ.map (· + ρ.length)).Perm ((List.range τ.length).map (· + ρ.length)) :=
    hτ.map (· + ρ.length)
  have h2 : (τ.map (· + ρ.length) ++ ρ).Perm (List.range (ρ.length + τ.length)) := by
    refine (h1.append hρ).trans ?_
    refine (List.perm_append_comm).trans ?_
    rw [List.range_add]
    exact List.Perm.append_left _ (by
      have : (List.range τ.length).map (ρ.length + ·) = (List.range τ.length).map (· + ρ.length) := by
        refine List.map_congr_left fun x _ => by omega
      rw [this])
  rw [Nat.add_comm τ.length ρ.length, List.range_succ]
  exact h2.append_right _

lemma G_J {τ ρ : List ℕ} (hτ : IsPermList τ) (hρ : IsPermList ρ) (hτne : τ ≠ []) (hρne : ρ ≠ [])
    (t : ℕ) :
    G (J τ ρ) t = ∑ u ∈ Finset.range (t + 1), G τ u * G ρ (t - u) := by
  unfold J
  have hτ' : τ.map (· + ρ.length) ≠ [] := by simp [hτne]
  have hndτ' : (τ.map (· + ρ.length)).Nodup :=
    hτ.nodup.map (fun _ _ h => by omega)
  have hlt : ∀ x ∈ τ.map (· + ρ.length), ∀ y ∈ ρ, y < x := by
    intro x hx y hy
    rw [List.mem_map] at hx
    rcases hx with ⟨a, _, rfl⟩
    have hyr := List.mem_range.mp (hρ.mem_iff.mp hy)
    omega
  have hM : ∀ x ∈ τ.map (· + ρ.length), x < τ.length + ρ.length := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    have har := List.mem_range.mp (hτ.mem_iff.mp ha)
    omega
  rw [G_rawJ t (τ.map (· + ρ.length)) ρ (τ.length + ρ.length) hτ' hρne hndτ' hρ.nodup hlt hM]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [G_map_add hτ.nodup]

end MasterConvolution

section GammaComputation

/-- Polynomial addition on coefficient lists. -/
def pAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: pAdd p q

/-- Scalar multiplication on coefficient lists. -/
def pScale (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: p => (c * a) :: pScale c p

/-- Polynomial multiplication on coefficient lists. -/
def pMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => pAdd (pScale a q) (0 :: pMul p q)

/-- Removes trailing zero coefficients from a coefficient list. -/
def pTrim : List ℕ → List ℕ
  | [] => []
  | a :: p =>
    match pTrim p with
    | [] => if a == 0 then [] else [a]
    | q => a :: q

/-- The `t`-th convolution term of two sequences of coefficient lists. -/
def convTerm (A B : List (List ℕ)) (t : ℕ) : List ℕ :=
  pTrim <| (List.range (t + 1)).foldl (fun acc u =>
    pAdd acc (pMul (A.getD u []) (B.getD (t - u) []))) []

/-- Truncated Cauchy convolution of two sequences of coefficient lists up to index `k`. -/
def convSeq (k : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range (k + 1)).map (convTerm A B)

/-- Converts a `List ℕ` of coefficients into a polynomial in `ℝ[X]`. -/
noncomputable def toPoly (p : List ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range p.length, Polynomial.C (p.getD j 0 : ℝ) * Polynomial.X ^ j

lemma toPoly_nil : toPoly [] = 0 := by
  simp [toPoly]

lemma toPoly_cons (a : ℕ) (p : List ℕ) :
    toPoly (a :: p) = Polynomial.C (a : ℝ) + Polynomial.X * toPoly p := by
  unfold toPoly
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']
  ring

lemma toPoly_pAdd : ∀ (p q : List ℕ), toPoly (pAdd p q) = toPoly p + toPoly q
  | [], q => by simp [pAdd, toPoly_nil]
  | a :: p, [] => by simp [pAdd, toPoly_nil]
  | a :: p, b :: q => by
    simp only [pAdd, toPoly_cons, toPoly_pAdd p q, Nat.cast_add, map_add]
    ring

lemma toPoly_pScale (c : ℕ) : ∀ (p : List ℕ), toPoly (pScale c p) = Polynomial.C (c : ℝ) * toPoly p
  | [] => by simp [pScale, toPoly_nil]
  | a :: p => by
    simp only [pScale, toPoly_cons, toPoly_pScale c p, Nat.cast_mul, map_mul]
    ring

lemma toPoly_pMul : ∀ (p q : List ℕ), toPoly (pMul p q) = toPoly p * toPoly q
  | [], _ => by simp [pMul, toPoly_nil]
  | a :: p, q => by
    simp only [pMul, toPoly_pAdd, toPoly_pScale, toPoly_cons, toPoly_pMul p q, Nat.cast_zero,
      map_zero, zero_add]
    ring

lemma toPoly_pTrim : ∀ (p : List ℕ), toPoly (pTrim p) = toPoly p
  | [] => by simp [pTrim]
  | a :: p => by
    have ih := toPoly_pTrim p
    simp only [pTrim]
    cases h : pTrim p with
    | nil =>
      rw [h, toPoly_nil] at ih
      by_cases ha : a = 0
      · subst ha; simp [toPoly_cons, ← ih, toPoly_nil]
      · simp [ha, toPoly_cons, ← ih, toPoly_nil]
    | cons b q =>
      rw [toPoly_cons, ← h, ih, toPoly_cons]

private lemma toPoly_foldl_conv (A B : List (List ℕ)) (t : ℕ) :
    ∀ (m : ℕ) (acc : List ℕ),
      toPoly ((List.range m).foldl (fun acc u =>
        pAdd acc (pMul (A.getD u []) (B.getD (t - u) []))) acc) =
      toPoly acc + ∑ u ∈ Finset.range m, toPoly (A.getD u []) * toPoly (B.getD (t - u) [])
  | 0, acc => by simp
  | m + 1, acc => by
    rw [List.range_succ, List.foldl_concat, toPoly_pAdd, toPoly_pMul,
      toPoly_foldl_conv A B t m acc, Finset.sum_range_succ]
    ring

lemma toPoly_convTerm (A B : List (List ℕ)) (t : ℕ) :
    toPoly (convTerm A B t) =
      ∑ u ∈ Finset.range (t + 1), toPoly (A.getD u []) * toPoly (B.getD (t - u) []) := by
  unfold convTerm
  rw [toPoly_pTrim, toPoly_foldl_conv, toPoly_nil, zero_add]

lemma toPoly_convSeq (k : ℕ) (A B : List (List ℕ)) {t : ℕ} (ht : t ≤ k) :
    toPoly ((convSeq k A B).getD t []) =
      ∑ u ∈ Finset.range (t + 1), toPoly (A.getD u []) * toPoly (B.getD (t - u) []) := by
  unfold convSeq
  have hlt : t < (List.range (k + 1)).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp [toPoly_convTerm]

lemma HasGammaDeg_toPoly {m : ℕ} {p : List ℕ} (hp : ∀ j < p.length, 2 * j ≤ m) :
    HasGammaDeg m (toPoly p) := by
  unfold toPoly
  refine HasGammaDeg.sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  intro k hk
  rw [Polynomial.coeff_C_mul_X_pow] at hk
  split_ifs at hk with h
  · subst h; exact hp k hj
  · exact absurd rfl hk

/-- Convolution power of a sequence of polynomials `f : ℕ → Polynomial ℝ`. -/
noncomputable def seqPow (f : ℕ → Polynomial ℝ) : ℕ → ℕ → Polynomial ℝ
  | 0, t => if t = 0 then 1 else 0
  | k + 1, t => ∑ u ∈ Finset.range (t + 1), seqPow f k u * f (t - u)

lemma seqPow_one (f : ℕ → Polynomial ℝ) (t : ℕ) : seqPow f 1 t = f t := by
  simp only [seqPow, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte,
    ite_mul, one_mul, zero_mul, Nat.sub_zero]

lemma seqPow_add (f : ℕ → Polynomial ℝ) (a b t : ℕ) :
    seqPow f (a + b) t = ∑ u ∈ Finset.range (t + 1), seqPow f a u * seqPow f b (t - u) := by
  induction b generalizing t with
  | zero =>
    simp only [Nat.add_zero, seqPow, mul_ite, mul_one, mul_zero]
    symm
    rw [Finset.sum_eq_single t]
    · simp
    · intro u hu hne
      rw [Finset.mem_range] at hu
      have : t - u ≠ 0 := by omega
      simp [this]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) h
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [seqPow]
    have h1 :
        ∑ u ∈ Finset.range (t + 1), seqPow f (a + b) u * f (t - u) =
          ∑ u ∈ Finset.range (t + 1),
            ∑ v ∈ Finset.range (t + 1),
              if v ≤ u then seqPow f a v * (seqPow f b (u - v) * f (t - u)) else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_range] at hu
      rw [ih u, Finset.sum_mul]
      symm
      rw [← Finset.sum_filter]
      have hfil : (Finset.range (t + 1)).filter (· ≤ u) = Finset.range (u + 1) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hfil]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_range] at hv
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfil : (Finset.range (t + 1)).filter (fun u => v ≤ u) =
        (Finset.range (t - v + 1)).map (addLeftEmbedding v) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
      constructor
      · intro ⟨hu, hvu⟩
        exact ⟨u - v, by omega, by omega⟩
      · rintro ⟨w, hw, rfl⟩
        omega
    rw [hfil, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [addLeftEmbedding_apply]
    have h1' : v + w - v = w := by omega
    have h2' : t - (v + w) = t - v - w := by omega
    rw [h1', h2']

lemma HasGammaDeg_seqPow {c : ℕ} {f : ℕ → Polynomial ℝ}
    (hf : ∀ t, HasGammaDeg (t + c) (f t)) :
    ∀ k t, HasGammaDeg (t + k * c) (seqPow f k t)
  | 0, t => by
    simp only [seqPow, Nat.zero_mul, Nat.add_zero]
    split_ifs
    · exact HasGammaDeg.one
    · exact HasGammaDeg.zero
  | k + 1, t => by
    simp only [seqPow]
    refine HasGammaDeg.sum fun u hu => ?_
    rw [Finset.mem_range] at hu
    have h1 := HasGammaDeg_seqPow hf k u
    have h2 := hf (t - u)
    have hm : (u + k * c) + ((t - u) + c) = t + (k + 1) * c := by
      have : u ≤ t := by omega
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact hm ▸ h1.mul h2

/-- The gamma-basis polynomial sequence `M_n(y)` satisfying `N_{n+1}(X) = X * (1+X)^n * M_n(X/(1+X)^2)`. -/
noncomputable def M_poly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
    M_poly n + Polynomial.X * ∑ j : Fin n, M_poly j.1 * M_poly (n - 1 - j.1)
termination_by n => n

lemma M_poly_succ (n : ℕ) :
    M_poly (n + 1) =
      M_poly n + Polynomial.X * ∑ j ∈ Finset.range n, M_poly j * M_poly (n - 1 - j) := by
  rw [M_poly]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun j => M_poly j * M_poly (n - 1 - j))]

lemma HasGammaDeg_M_poly : ∀ n, HasGammaDeg n (M_poly n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [M_poly]; exact HasGammaDeg.one
    | succ n =>
      rw [M_poly_succ]
      refine (ih n (Nat.lt_succ_self n)).mono (Nat.le_succ n) |>.add ?_
      cases n with
      | zero => simp; exact HasGammaDeg.zero
      | succ m =>
        have hsum :
            HasGammaDeg m (∑ j ∈ Finset.range (m + 1), M_poly j * M_poly (m - j)) := by
          refine HasGammaDeg.sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          have h1 := ih j (by omega)
          have h2 := ih (m - j) (by omega)
          exact HasGammaDeg.mono (by omega : j + (m - j) ≤ m) (h1.mul h2)
        simpa [Nat.succ_sub_one] using hsum.X_mul

lemma narayana_eq_X_gammaEval_M_poly :
    ∀ n : ℕ, narayana (n + 1) = Polynomial.X * gammaEval n (M_poly n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [narayana_one, M_poly, gammaEval_one]
    | succ n =>
      rw [narayana_succ (by omega)]
      rw [ih n (Nat.lt_succ_self n)]
      have hIoo :
          ∑ i ∈ Finset.Ioo 0 (n + 1), narayana i * narayana (n + 1 - i) =
            ∑ j ∈ Finset.range n, narayana (j + 1) * narayana ((n - 1 - j) + 1) := by
        have hset : Finset.Ioo 0 (n + 1) = (Finset.range n).map (addLeftEmbedding 1) := by
          ext i
          simp only [Finset.mem_Ioo, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨i - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩
            omega
        rw [hset, Finset.sum_map]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp only [addLeftEmbedding_apply]
        have h1 : 1 + j = j + 1 := by omega
        have h2 : n + 1 - (j + 1) = (n - 1 - j) + 1 := by omega
        rw [h1, h2]
      rw [hIoo]
      have hsum_eq :
          ∑ j ∈ Finset.range n, narayana (j + 1) * narayana ((n - 1 - j) + 1) =
            Polynomial.X * gammaEval (n + 1)
              (Polynomial.X * ∑ j ∈ Finset.range n, M_poly j * M_poly (n - 1 - j)) := by
        cases n with
        | zero => simp [gammaEval_zero]
        | succ m =>
          have hterm :
              ∀ j ∈ Finset.range (m + 1),
                narayana (j + 1) * narayana ((m - j) + 1) =
                  Polynomial.X * (Polynomial.X * gammaEval m (M_poly j * M_poly (m - j))) := by
            intro j hj
            rw [Finset.mem_range] at hj
            rw [ih j (by omega), ih (m - j) (by omega)]
            have hgd := gammaEval_mul (HasGammaDeg_M_poly j) (HasGammaDeg_M_poly (m - j))
            have hm : j + (m - j) = m := by omega
            rw [hm] at hgd
            rw [hgd]
            ring
          simp only [Nat.succ_sub_one]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum, ← gammaEval_sum,
            gammaEval_X_mul]
      rw [hsum_eq, M_poly_succ n, gammaEval_add, mul_add]
      congr 1
      rw [← gammaEval_succ (HasGammaDeg_M_poly n)]
      ring

def M_val : List (List ℕ) :=
  [[1], [1], [1, 1], [1, 3], [1, 6, 2], [1, 10, 10], [1, 15, 30, 5], [1, 21, 70, 35],
   [1, 28, 140, 140, 14], [1, 36, 252, 420, 126]]

def M2_val : List (List ℕ) :=
  [[1], [2], [3, 2], [4, 8], [5, 20, 5], [6, 40, 30], [7, 70, 105, 14], [8, 112, 280, 112],
   [9, 168, 630, 504, 42], [10, 240, 1260, 1680, 420]]

def M4_val : List (List ℕ) :=
  [[1], [4], [10, 4], [20, 24], [35, 84, 14], [56, 224, 112], [84, 504, 504, 48],
   [120, 1008, 1680, 480], [165, 1848, 4620, 2640, 165], [220, 3168, 11088, 10560, 1980]]

def M8_val : List (List ℕ) :=
  [[1], [8], [36, 8], [120, 80], [330, 440, 44], [792, 1760, 528], [1716, 5720, 3432, 208],
   [3432, 16016, 16016, 2912], [6435, 40040, 60060, 21840, 910],
   [11440, 91520, 192192, 116480, 14560]]

def M16_val : List (List ℕ) :=
  [[1], [16], [136, 16], [816, 288], [3876, 2736, 152], [15504, 18240, 3040],
   [54264, 95760, 31920, 1120], [170544, 421344, 234080, 24640],
   [490314, 1615152, 1345960, 283360, 7084], [1307504, 5537664, 6460608, 2266880, 170016]]

def M32_val : List (List ℕ) :=
  [[1], [32], [528, 32], [5984, 1088], [52360, 19040, 560], [376992, 228480, 20160],
   [2324784, 2113440, 372960, 7104], [12620256, 16062144, 4724160, 269952],
   [61523748, 104403936, 46060560, 5264064, 73112],
   [273438880, 596593920, 368484480, 70187520, 2924480]]

def M34_val : List (List ℕ) :=
  [[1], [34], [595, 34], [7140, 1224], [66045, 22644, 629], [501942, 286824, 23902],
   [3262623, 2796534, 466089, 8398], [18643560, 22372272, 6214520, 335920],
   [95548245, 152877192, 63698830, 6886360, 90610],
   [445891810, 917263152, 535070172, 96409040, 3805620]]

def H_val : List (List ℕ) :=
  [[1, 3], [1, 6, 2], [1, 10, 10], [1, 15, 30, 5], [1, 21, 70, 35], [1, 28, 140, 140, 14]]

def H2_val : List (List ℕ) :=
  [[1, 6, 9], [2, 18, 40, 12], [3, 38, 120, 84, 4], [4, 68, 294, 350, 70],
   [5, 110, 630, 1120, 490, 20], [6, 166, 1224, 3024, 2268, 324]]

def H4_val : List (List ℕ) :=
  [[1, 12, 54, 108, 81], [4, 60, 332, 828, 864, 216], [10, 184, 1234, 3780, 5208, 2520, 216],
   [20, 444, 3564, 13220, 23184, 16884, 3596, 96],
   [35, 924, 8778, 38924, 84600, 84120, 31076, 2712, 16],
   [56, 1736, 19320, 101240, 267212, 343992, 189464, 33752, 1040]]

def H6_val : List (List ℕ) :=
  [[1, 18, 135, 540, 1215, 1458, 729], [6, 126, 1092, 5040, 13230, 19278, 13608, 2916],
   [21, 510, 5070, 26820, 81465, 141498, 129600, 50220, 4860],
   [56, 1560, 17670, 106470, 371370, 757728, 861190, 478530, 99090, 4320],
   [126, 3996, 51255, 349740, 1391085, 3294918, 4518558, 3296520, 1080510, 116460, 2160],
   [252, 9036, 130500, 1002960, 4520094, 12306834, 19969092, 18241080, 8366820, 1574172, 84432, 576]]

def H7_val : List (List ℕ) :=
  [[1, 21, 189, 945, 2835, 5103, 5103, 2187],
   [7, 168, 1715, 9702, 33075, 68796, 83349, 51030, 10206],
   [28, 763, 8785, 55944, 215544, 513639, 737289, 584010, 207522, 20412],
   [84, 2583, 33369, 238070, 1031310, 2794302, 4676329, 4565442, 2294460, 463995, 22680],
   [210, 7245, 104510, 831635, 4031055, 12335295, 23773015, 27785940, 18116210, 5645745, 638820, 15120],
   [462, 17787, 285208, 2520749, 13609883, 46755933, 102752209, 140963641, 113848462, 48678084, 9212154, 567252, 6048]]

def F_val : List ℕ :=
  [2046730147, 55798967400, 665007078582, 4542082059795, 19579531955263,
   55285772256834, 102789979374320, 123549874794906, 92354114409420,
   40646202461592, 9816463749904, 1181193269697, 60893687064, 1045617300, 3804192]

private def checkMRec (L : List (List ℕ)) : Bool :=
  L.getD 0 [] == [1] &&
  (List.range 9).all fun n =>
    let s := (List.range n).foldl (fun acc j =>
      pAdd acc (pMul (L.getD j []) (L.getD (n - 1 - j) []))) []
    L.getD (n + 1) [] == pTrim (pAdd (L.getD n []) (0 :: s))

private lemma checkMRec_M_val : checkMRec M_val = true := by decide
private lemma checkH_val : H_val = (M_val.drop 3).take 6 := by decide
private lemma checkM2 : convSeq 9 M_val M_val = M2_val := by decide
private lemma checkM4 : convSeq 9 M2_val M2_val = M4_val := by decide
private lemma checkM8 : convSeq 9 M4_val M4_val = M8_val := by decide
private lemma checkM16 : convSeq 9 M8_val M8_val = M16_val := by decide
private lemma checkM32 : convSeq 9 M16_val M16_val = M32_val := by decide
private lemma checkM34 : convSeq 9 M32_val M2_val = M34_val := by decide
private lemma checkH2 : convSeq 5 H_val H_val = H2_val := by decide
private lemma checkH4 : convSeq 5 H2_val H2_val = H4_val := by decide
private lemma checkH6 : convSeq 5 H4_val H2_val = H6_val := by decide
private lemma checkH7 : convSeq 5 H6_val H_val = H7_val := by decide
private lemma checkF : convTerm (M34_val.drop 4) H7_val 5 = F_val := by decide

private lemma M_poly_eq_M_val : ∀ n < 10, M_poly n = toPoly (M_val.getD n []) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero =>
      have h0 : M_val.getD 0 [] = [1] := by decide
      rw [h0, M_poly, toPoly_cons, toPoly_nil]
      simp
    | succ n =>
      have hrec : checkMRec M_val = true := checkMRec_M_val
      simp only [checkMRec, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hrec
      have hn_eq := hrec.2 n (by omega)
      rw [hn_eq, toPoly_pTrim, toPoly_pAdd, toPoly_cons, Nat.cast_zero, map_zero,
        zero_add, M_poly_succ]
      rw [ih n (Nat.lt_succ_self n) (by omega)]
      congr 2
      have hfold :
          ∀ m ≤ n,
            toPoly ((List.range m).foldl (fun acc j =>
              pAdd acc (pMul (M_val.getD j []) (M_val.getD (n - 1 - j) []))) []) =
            ∑ j ∈ Finset.range m, M_poly j * M_poly (n - 1 - j) := by
        intro m
        induction m with
        | zero => intro _; simp [toPoly_nil]
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.foldl_concat, toPoly_pAdd, toPoly_pMul, ihm (by omega),
            Finset.sum_range_succ]
          rw [ih m (by omega) (by omega), ih (n - 1 - m) (by omega) (by omega)]
      rw [hfold n (le_refl n)]

private lemma H_poly_eq_H_val : ∀ t < 6, M_poly (t + 3) = toPoly (H_val.getD t []) := by
  intro t ht
  rw [M_poly_eq_M_val (t + 3) (by omega), checkH_val]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    if_pos ht, List.getElem?_drop]
  congr 2
  omega

private lemma seqPow_conv_step {k : ℕ} {f : ℕ → Polynomial ℝ} {A B C : List (List ℕ)}
    {a b : ℕ} (hAB : convSeq k A B = C)
    (hf : ∀ t ≤ k, seqPow f a t = toPoly (A.getD t []))
    (hg : ∀ t ≤ k, seqPow f b t = toPoly (B.getD t [])) :
    ∀ t ≤ k, seqPow f (a + b) t = toPoly (C.getD t []) := by
  intro t ht
  rw [← hAB, toPoly_convSeq k A B ht, seqPow_add]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  rw [hf u (by omega), hg (t - u) (by omega)]

lemma seqPow_M34_eq : ∀ t ≤ 9, seqPow M_poly 34 t = toPoly (M34_val.getD t []) := by
  have h1 : ∀ t ≤ 9, seqPow M_poly 1 t = toPoly (M_val.getD t []) := fun t ht => by
    rw [seqPow_one, M_poly_eq_M_val t (by omega)]
  have h2 := seqPow_conv_step checkM2 h1 h1
  have h4 := seqPow_conv_step checkM4 h2 h2
  have h8 := seqPow_conv_step checkM8 h4 h4
  have h16 := seqPow_conv_step checkM16 h8 h8
  have h32 := seqPow_conv_step checkM32 h16 h16
  exact seqPow_conv_step checkM34 h32 h2

lemma seqPow_H7_eq : ∀ t ≤ 5, seqPow (fun u => M_poly (u + 3)) 7 t = toPoly (H7_val.getD t []) := by
  have h1 : ∀ t ≤ 5, seqPow (fun u => M_poly (u + 3)) 1 t = toPoly (H_val.getD t []) := fun t ht => by
    rw [seqPow_one, H_poly_eq_H_val t (by omega)]
  have h2 := seqPow_conv_step checkH2 h1 h1
  have h4 := seqPow_conv_step checkH4 h2 h2
  have h6 := seqPow_conv_step checkH6 h4 h2
  exact seqPow_conv_step checkH7 h6 h1

lemma F_sum_eq_toPoly :
    ∑ u ∈ Finset.range 6,
        seqPow M_poly 34 (u + 4) * seqPow (fun v => M_poly (v + 3)) 7 (5 - u) =
      toPoly F_val := by
  rw [← checkF, toPoly_convTerm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  rw [seqPow_M34_eq (u + 4) (by omega), seqPow_H7_eq (5 - u) (by omega)]
  congr 2

lemma HasGammaDeg_F_val : HasGammaDeg 30 (toPoly F_val) := by
  refine HasGammaDeg_toPoly ?_
  have hlen : F_val.length = 15 := by decide
  intro j hj
  omega

end GammaComputation

section WitnessAndDisproof

open OMA.S_arxiv_2102_11836

/-- First phase of the witness construction: `34` iterated insertions of `[0]`. -/
def phase1 : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => J (phase1 k) [0]

/-- Second phase of the witness construction: appending `4` maxima to `phase1 33`. -/
def phase2 : List ℕ :=
  appendMaxima (phase1 33) 67 4

/-- Third phase of the witness construction: `7` iterated insertions of `[0, 1, 2, 3]`. -/
def phase3 : ℕ → List ℕ
  | 0 => phase2
  | k + 1 => J (phase3 k) (List.range 4)

/-- The length-111 permutation witness disproving real-rootedness of `fertPoly`. -/
def witnessList : List ℕ :=
  appendMaxima (phase3 7) 106 5

private lemma isPermList_appendMaxima {w : List ℕ} {t : ℕ} (hw : IsPermList w) :
    IsPermList (appendMaxima w w.length t) := by
  unfold IsPermList appendMaxima
  have hlen : (w ++ List.ofFn (fun i : Fin t => w.length + i.1)).length = w.length + t := by
    simp
  rw [hlen, List.range_add]
  refine hw.append ?_
  have hof : List.ofFn (fun i : Fin t => w.length + i.1) = (List.range t).map (w.length + ·) := by
    apply List.ext_getElem <;> simp
  rw [hof]

private lemma phase1_spec :
    ∀ k : ℕ, IsPermList (phase1 k) ∧ (phase1 k).length = 2 * k + 1 ∧ phase1 k ≠ [] ∧
      ∀ t : ℕ, G (phase1 k) t = Polynomial.X ^ (k + 1) * gammaEval t (seqPow M_poly (k + 1) t)
  | 0 => by
    refine ⟨by simp [phase1, IsPermList, List.range_one], by simp [phase1], by simp [phase1], ?_⟩
    intro t
    have h0 : phase1 0 = List.range 1 := by simp [phase1, List.range_one]
    rw [h0, G_range, Nat.add_comm, narayana_eq_X_gammaEval_M_poly, pow_one, seqPow_one]
  | k + 1 => by
    obtain ⟨hperm, hlen, hne, hG⟩ := phase1_spec k
    have hperm0 : IsPermList [0] := by simp [IsPermList, List.range_one]
    have hperm1 : IsPermList (phase1 (k + 1)) := isPermList_J hperm hperm0
    have hlen1 : (phase1 (k + 1)).length = 2 * (k + 1) + 1 := by
      simp [phase1, J, hlen]
      omega
    have hne1 : phase1 (k + 1) ≠ [] := by simp [phase1, J]
    refine ⟨hperm1, hlen1, hne1, ?_⟩
    intro t
    rw [phase1, G_J hperm hperm0 hne (by simp) t]
    have hG0 : ∀ v : ℕ, G [0] v = Polynomial.X * gammaEval v (M_poly v) := by
      intro v
      have hr : ([0] : List ℕ) = List.range 1 := by simp [List.range_one]
      rw [hr, G_range, Nat.add_comm, narayana_eq_X_gammaEval_M_poly]
    have hterm :
        ∀ u ∈ Finset.range (t + 1),
          G (phase1 k) u * G [0] (t - u) =
            Polynomial.X ^ (k + 1 + 1) * gammaEval t (seqPow M_poly (k + 1) u * M_poly (t - u)) := by
      intro u hu
      rw [Finset.mem_range] at hu
      rw [hG u, hG0 (t - u)]
      have hgd1 : HasGammaDeg u (seqPow M_poly (k + 1) u) := by
        have h := HasGammaDeg_seqPow (c := 0) (fun s => by simpa using HasGammaDeg_M_poly s) (k + 1) u
        simpa using h
      have hgd2 : HasGammaDeg (t - u) (M_poly (t - u)) := HasGammaDeg_M_poly (t - u)
      have hmul := gammaEval_mul hgd1 hgd2
      have hsum : u + (t - u) = t := by omega
      rw [hsum] at hmul
      rw [hmul, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← gammaEval_sum]
    rfl

private lemma phase2_spec :
    IsPermList phase2 ∧ phase2.length = 71 ∧ phase2 ≠ [] ∧
      ∀ t : ℕ, G phase2 t = Polynomial.X ^ 34 * gammaEval (t + 4) (seqPow M_poly 34 (t + 4)) := by
  obtain ⟨hperm1, hlen1, hne1, hG1⟩ := phase1_spec 33
  have hlen1' : (phase1 33).length = 67 := by omega
  have hperm2 : IsPermList phase2 := by
    unfold phase2
    rw [← hlen1']
    exact isPermList_appendMaxima hperm1
  have hlen2 : phase2.length = 71 := by
    simp only [phase2, appendMaxima, List.length_append, List.length_ofFn, hlen1']
  have hne2 : phase2 ≠ [] := by
    simp only [phase2, appendMaxima, ne_eq, List.append_eq_nil_iff, hne1, false_and,
      not_false_eq_true]
  refine ⟨hperm2, hlen2, hne2, ?_⟩
  intro t
  unfold phase2
  have hlt : ∀ x ∈ phase1 33, x < 67 := by
    intro x hx
    rw [← hlen1']
    exact List.mem_range.mp (hperm1.mem_iff.mp hx)
  rw [G_appendMaxima hperm1.nodup hlt, hG1 (t + 4)]

private lemma phase3_spec :
    ∀ k : ℕ, IsPermList (phase3 k) ∧ (phase3 k).length = 71 + 5 * k ∧ phase3 k ≠ [] ∧
      ∀ t : ℕ, G (phase3 k) t = Polynomial.X ^ (34 + k) * gammaEval (t + 4 + 3 * k)
        (∑ u ∈ Finset.range (t + 1),
          seqPow M_poly 34 (u + 4) * seqPow (fun v => M_poly (v + 3)) k (t - u))
  | 0 => by
    obtain ⟨hperm2, hlen2, hne2, hG2⟩ := phase2_spec
    refine ⟨hperm2, by simpa [phase3] using hlen2, hne2, ?_⟩
    intro t
    rw [phase3, hG2 t]
    have hsum :
        (∑ u ∈ Finset.range (t + 1),
          seqPow M_poly 34 (u + 4) * seqPow (fun v => M_poly (v + 3)) 0 (t - u)) =
          seqPow M_poly 34 (t + 4) := by
      rw [Finset.sum_eq_single t]
      · rw [show seqPow (fun v => M_poly (v + 3)) 0 (t - t) = 1 from by simp [seqPow], mul_one]
      · intro u hu hne
        rw [Finset.mem_range] at hu
        have hne0 : t - u ≠ 0 := by omega
        rw [show seqPow (fun v => M_poly (v + 3)) 0 (t - u) = 0 from by simp [seqPow, hne0],
          mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) h
    rw [hsum]
  | k + 1 => by
    obtain ⟨hperm, hlen, hne, hG⟩ := phase3_spec k
    have hperm4 : IsPermList (List.range 4) := by simp [IsPermList]
    have hperm1 : IsPermList (phase3 (k + 1)) := isPermList_J hperm hperm4
    have hlen1 : (phase3 (k + 1)).length = 71 + 5 * (k + 1) := by
      simp only [phase3, J, List.length_append, List.length_map, List.length_range,
        List.length_singleton, hlen]
      omega
    have hne1 : phase3 (k + 1) ≠ [] := by
      simp only [phase3, J, ne_eq, List.append_eq_nil_iff, List.cons_ne_self, and_false,
        not_false_eq_true]
    refine ⟨hperm1, hlen1, hne1, ?_⟩
    intro t
    rw [phase3, G_J hperm hperm4 hne (by simp [List.range_succ]) t]
    have hG4 : ∀ v : ℕ, G (List.range 4) v = Polynomial.X * gammaEval (v + 3) (M_poly (v + 3)) := by
      intro v
      rw [G_range]
      have h4 : 4 + v = (v + 3) + 1 := by omega
      rw [h4, narayana_eq_X_gammaEval_M_poly]
    have hgdM34 : ∀ s : ℕ, HasGammaDeg (s + 4) (seqPow M_poly 34 (s + 4)) := by
      intro s
      have h := HasGammaDeg_seqPow (c := 0) (fun r => by simpa using HasGammaDeg_M_poly r) 34 (s + 4)
      simpa using h
    have hgdH : ∀ r : ℕ, HasGammaDeg (r + 3) (M_poly (r + 3)) := fun r => HasGammaDeg_M_poly (r + 3)
    have hgdHk : ∀ r : ℕ, HasGammaDeg (r + 3 * k) (seqPow (fun v => M_poly (v + 3)) k r) := by
      intro r
      rw [Nat.mul_comm 3 k]
      exact HasGammaDeg_seqPow hgdH k r
    have hterm :
        ∀ s ∈ Finset.range (t + 1),
          G (phase3 k) s * G (List.range 4) (t - s) =
            Polynomial.X ^ (34 + (k + 1)) * gammaEval (t + 4 + 3 * (k + 1))
              ((∑ u ∈ Finset.range (s + 1),
                seqPow M_poly 34 (u + 4) * seqPow (fun v => M_poly (v + 3)) k (s - u)) *
                M_poly (t - s + 3)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [hG s, hG4 (t - s)]
      have hgd_sum :
          HasGammaDeg (s + 4 + 3 * k)
            (∑ u ∈ Finset.range (s + 1),
              seqPow M_poly 34 (u + 4) * seqPow (fun v => M_poly (v + 3)) k (s - u)) := by
        refine HasGammaDeg.sum fun u hu => ?_
        rw [Finset.mem_range] at hu
        have hm : (u + 4) + ((s - u) + 3 * k) = s + 4 + 3 * k := by omega
        exact hm ▸ (hgdM34 u).mul (hgdHk (s - u))
      have hmul := gammaEval_mul hgd_sum (hgdH (t - s))
      have hsum : (s + 4 + 3 * k) + (t - s + 3) = t + 4 + 3 * (k + 1) := by omega
      rw [hsum] at hmul
      rw [hmul, show 34 + (k + 1) = (34 + k) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← gammaEval_sum]
    have hsum_eq :
        ∑ s ∈ Finset.range (t + 1),
            (∑ u ∈ Finset.range (s + 1),
              seqPow M_poly 34 (u + 4) * seqPow (fun v => M_poly (v + 3)) k (s - u)) *
              M_poly (t - s + 3) =
          ∑ u ∈ Finset.range (t + 1),
            seqPow M_poly 34 (u + 4) * seqPow (fun v => M_poly (v + 3)) (k + 1) (t - u) := by
      have h1 :
          ∑ s ∈ Finset.range (t + 1),
              (∑ u ∈ Finset.range (s + 1),
                seqPow M_poly 34 (u + 4) * seqPow (fun v => M_poly (v + 3)) k (s - u)) *
                M_poly (t - s + 3) =
            ∑ s ∈ Finset.range (t + 1),
              ∑ u ∈ Finset.range (t + 1),
                if u ≤ s then
                  seqPow M_poly 34 (u + 4) *
                    (seqPow (fun v => M_poly (v + 3)) k (s - u) * M_poly (t - s + 3))
                else 0 := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_range] at hs
        rw [Finset.sum_mul]
        symm
        rw [← Finset.sum_filter]
        have hfil : (Finset.range (t + 1)).filter (· ≤ s) = Finset.range (s + 1) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfil]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_range] at hu
      rw [← Finset.sum_filter]
      have hfil : (Finset.range (t + 1)).filter (fun s => u ≤ s) =
          (Finset.range (t - u + 1)).map (addLeftEmbedding u) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
        constructor
        · intro ⟨hs, hus⟩
          exact ⟨s - u, by omega, by omega⟩
        · rintro ⟨w, hw, rfl⟩
          omega
      rw [hfil, Finset.sum_map]
      rw [show seqPow (fun v => M_poly (v + 3)) (k + 1) (t - u) =
        ∑ w ∈ Finset.range (t - u + 1),
          seqPow (fun v => M_poly (v + 3)) k w * M_poly (t - u - w + 3) from rfl,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [addLeftEmbedding_apply]
      have h1' : u + w - u = w := by omega
      have h2' : t - (u + w) + 3 = (t - u - w) + 3 := by omega
      rw [h1', h2']
    rw [hsum_eq]

lemma witnessList_spec :
    IsPermList witnessList ∧ witnessList.length = 111 ∧
      fertList witnessList = Polynomial.X ^ 41 * gammaEval 30 (toPoly F_val) := by
  obtain ⟨hperm3, hlen3, hne3, hG3⟩ := phase3_spec 7
  have hlen3' : (phase3 7).length = 106 := by omega
  have hpermW : IsPermList witnessList := by
    unfold witnessList
    rw [← hlen3']
    exact isPermList_appendMaxima hperm3
  have hlenW : witnessList.length = 111 := by
    simp only [witnessList, appendMaxima, List.length_append, List.length_ofFn, hlen3']
  have hlt : ∀ x ∈ phase3 7, x < 106 := by
    intro x hx
    rw [← hlen3']
    exact List.mem_range.mp (hperm3.mem_iff.mp hx)
  have hfert : fertList witnessList = Polynomial.X ^ 41 * gammaEval 30 (toPoly F_val) := by
    unfold witnessList
    rw [← G_zero, G_appendMaxima hperm3.nodup hlt, zero_add, hG3 5, F_sum_eq_toPoly]
  exact ⟨hpermW, hlenW, hfert⟩

private lemma gammaEval_F_val_ne_zero : gammaEval 30 (toPoly F_val) ≠ 0 := by
  intro h0
  have hev : (gammaEval 30 (toPoly F_val)).eval 0 = 0 := by rw [h0]; simp
  have hev' : (gammaEval 30 (toPoly F_val)).eval 0 = (toPoly F_val).coeff 0 := by
    unfold gammaEval
    rw [Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hcoeff0 : (toPoly F_val).coeff 0 = (2046730147 : ℝ) := by
    unfold toPoly
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [F_val]
    · intro j _ hj
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hj.symm]
    · simp [F_val]
  rw [hev', hcoeff0] at hev
  norm_num at hev

private lemma laguerre_violation :
    (Polynomial.derivative (toPoly F_val)).eval (-9 / 35 : ℝ) ^ 2 -
      (toPoly F_val).eval (-9 / 35 : ℝ) *
        (Polynomial.derivative (Polynomial.derivative (toPoly F_val))).eval (-9 / 35 : ℝ) < 0 := by
  simp only [toPoly, F_val, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ,
    Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_mul, zero_add,
    Nat.cast_ofNat]
  norm_num

end WitnessAndDisproof

end OMA.S_arxiv_2102_11836_Proof

/-- Disproof of the real-rootedness conjecture for stack-sorting fiber descent polynomials. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2102_11836.main) := by
  intro hmain
  obtain ⟨hpermW, hlenW, hfert⟩ := OMA.S_arxiv_2102_11836_Proof.witnessList_spec
  obtain ⟨π₀, hπ₀⟩ := OMA.S_arxiv_2102_11836_Proof.exists_perm_of_isPermList hpermW
  let e := (Fin.castOrderIso hlenW).toEquiv
  let π : Equiv.Perm (Fin 111) := e.symm.trans (π₀.trans e)
  have hword : OMA.S_arxiv_2102_11836.word π = OMA.S_arxiv_2102_11836_Proof.witnessList := by
    rw [← hπ₀]
    apply List.ext_getElem
    · simp only [OMA.S_arxiv_2102_11836.word, List.length_ofFn, hlenW]
    · intro i hi1 hi2
      simp only [OMA.S_arxiv_2102_11836.word, List.getElem_ofFn, π, e, Equiv.trans_apply,
        RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
      exact congrArg (fun x => (π₀ x).1) (Fin.ext rfl)
  have hP :
      OMA.S_arxiv_2102_11836.fertPoly 111 π =
        Polynomial.X ^ 41 *
          OMA.S_arxiv_2102_11836_Proof.gammaEval 30
            (OMA.S_arxiv_2102_11836_Proof.toPoly OMA.S_arxiv_2102_11836_Proof.F_val) := by
    rw [OMA.S_arxiv_2102_11836_Proof.fertPoly_eq_fertList, hword, hfert]
  have hne : OMA.S_arxiv_2102_11836.fertPoly 111 π ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (pow_ne_zero 41 Polynomial.X_ne_zero)
      OMA.S_arxiv_2102_11836_Proof.gammaEval_F_val_ne_zero
  have hroots_P := hmain 111 π hne
  have hroots_F :=
    OMA.S_arxiv_2102_11836_Proof.real_rooted_of_gamma_rep
      OMA.S_arxiv_2102_11836_Proof.HasGammaDeg_F_val hP hroots_P
  have hnonneg :=
    OMA.S_arxiv_2102_11836_Proof.laguerre_nonneg_of_real_rooted hroots_F (-9 / 35 : ℝ)
  linarith [OMA.S_arxiv_2102_11836_Proof.laguerre_violation]
