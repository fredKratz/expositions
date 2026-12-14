/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit dd98be45a2dc6fd8d86d129f726cb6d557ed9ea7).
Proof from @marcusbuffett (PR #118613, commit 74d8abf7d2427818c9d62d43d82572d50aa2d978).
Source: https://github.com/lefttosolve2/open-math-agents/blob/74d8abf7d2427818c9d62d43d82572d50aa2d978/proofs/arxiv-2203.05783.lean
Changes: added attribution, normalized line endings, and expressed the image of the derivation as a linear-map range to match the upstream statement.
-/

import OMAStatements.S_arxiv_2203_05783

open Polynomial Filter
open scoped Topology

namespace OMA.S_arxiv_2203_05783

noncomputable section

private abbrev A := Polynomial ℝ
private abbrev B := Polynomial A

private def dx : Derivation ℝ B B :=
  PolynomialModule.equivPolynomialSelf.compDer (Polynomial.derivative' (R := ℝ)).mapCoeffs

private def dy : Derivation ℝ B B :=
  (Polynomial.derivative' (R := A)).restrictScalars ℝ

private def D : Derivation ℝ B B :=
  (X : B) • dx + (1 - C (X : A) * X ^ 2) • dy

private def E : Derivation ℝ B B :=
  dx + (2 - 2 * C (X : A) * X) • dy

private lemma dx_coeff (p : B) (j : ℕ) :
    (dx p).coeff j = (p.coeff j).derivative := rfl

private lemma E_coeff (p : B) (j : ℕ) :
    (E p).coeff j = (p.coeff j).derivative + 2 * ((j : A) + 1) * p.coeff (j+1)
      - 2 * (X : A) * (j : A) * p.coeff j := by
  have hc : (2 : B) = C (2 : A) := rfl
  change (dx p + (2 - 2 * C (X : A) * X) * p.derivative).coeff j = _
  rw [sub_mul, mul_assoc, mul_assoc, hc]
  cases j with
  | zero =>
    simp [coeff_add, coeff_sub, dx_coeff, coeff_derivative]
  | succ j =>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, dx_coeff, coeff_derivative,
      Nat.cast_succ]
    ring

private lemma D_coeff (p : B) (j : ℕ) :
    (D p).coeff (j+1) = (p.coeff j).derivative + ((j : A) + 2) * p.coeff (j+2)
      - (X : A) * (j : A) * p.coeff j := by
  change ((X : B) * dx p + (1 - C (X : A) * X ^ 2) * p.derivative).coeff (j+1) = _
  rw [sub_mul, one_mul, mul_assoc]
  cases j with
  | zero =>
    simp [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, dx_coeff, coeff_derivative, pow_two,
      mul_assoc]
    ring
  | succ j =>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, dx_coeff, coeff_derivative,
      Nat.cast_succ, pow_two, mul_assoc]
    ring

private lemma coeff_corrected (p : B) (m j : ℕ) :
    (E p + C (2 * (X : A) * (m : A)) * p).coeff j =
      (p.coeff j).derivative + 2 * ((j : A) + 1) * p.coeff (j+1)
        + (2 * (X : A) * ((m : A) - (j : A))) * p.coeff j := by
  rw [coeff_add, coeff_C_mul, E_coeff]
  ring

private lemma x_mul_deg (p : A) (hp : p ≠ 0) (c : ℝ) (hc : c ≠ 0) :
    ((C c * X) * p).natDegree = p.natDegree + 1 := by
  rw [natDegree_mul (mul_ne_zero (by simpa using hc) X_ne_zero) hp, natDegree_C_mul_X _ hc]
  omega

/-- Eliminate the highest outer degree, then the highest degree of its coefficient. -/
private lemma E_simple : IsSimpleDerivation E := by
  classical
  intro I hI
  by_cases hi : I = ⊥
  · exact Or.inl hi
  right
  have hex : ∃ m : ℕ, ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = m := by
    obtain ⟨p,hp,hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    exact ⟨p.natDegree,p,hp,hp0,rfl⟩
  let m := Nat.find hex
  have hm_min (p : B) (hp : p ∈ I) (hp0 : p ≠ 0) : m ≤ p.natDegree :=
    Nat.find_min' hex ⟨p,hp,hp0,rfl⟩
  have hlead : ∃ k : ℕ, ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = m ∧
      (p.coeff m).natDegree = k := by
    obtain ⟨p,hp,hp0,hm⟩ := Nat.find_spec hex
    exact ⟨(p.coeff m).natDegree,p,hp,hp0,hm,rfl⟩
  obtain ⟨p,hp,hp0,hm,hk⟩ := Nat.find_spec hlead
  have hlc : p.coeff m ≠ 0 := by
    rw [← hm, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp0
  let q := E p + C (2 * (X : A) * (m : A)) * p
  have hq : q ∈ I := I.add_mem (hI p hp) (I.mul_mem_left _ hp)
  have habove : ∀ j, m < j → q.coeff j = 0 := by
    intro j hj
    rw [coeff_corrected, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j+1)]
    simp
  have hqm : q.coeff m = (p.coeff m).derivative := by
    rw [coeff_corrected, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m+1)]
    simp
  have hconst : (p.coeff m).derivative = 0 := by
    by_contra hn
    have hqm0 : q.coeff m ≠ 0 := hqm ▸ hn
    have hq0 : q ≠ 0 := by
      intro he
      exact hqm0 (by simp [he])
    have hdeg : q.natDegree = m :=
      le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr habove) (le_natDegree_of_ne_zero hqm0)
    have hmin := Nat.find_min' hlead ⟨q,hq,hq0,hdeg,rfl⟩
    rw [hqm] at hmin
    have hlt := natDegree_derivative_lt (derivative_ne_zero.mp hn)
    omega
  have hq0 : q = 0 := by
    by_contra hn
    have hle : q.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr habove
    have heq := le_antisymm hle (hm_min q hq hn)
    exact (leadingCoeff_ne_zero.mpr hn) (by rw [← coeff_natDegree, heq, hqm, hconst])
  have hm0 : m = 0 := by
    by_contra hn
    obtain ⟨j,hj_m⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have he := congrArg (fun f : B => f.coeff j) hq0
    change (E p + C (2 * (X : A) * (m : A)) * p).coeff j = _ at he
    rw [coeff_zero, hj_m] at he
    rw [coeff_corrected] at he
    have hfactor : 2 * (X : A) * (((j+1 : ℕ) : A) - (j : A)) = 2 * X := by
      push_cast
      ring
    rw [hfactor] at he
    rw [hj_m] at hconst hlc
    have htail : (p.coeff j).derivative + 2 * (X : A) * p.coeff j =
        -(2 * ((j : A) + 1) * p.coeff (j+1)) := by linear_combination he
    have hj : (p.coeff j) = 0 := by
      by_contra hpj
      have hm2 : (2 * (X : A) * p.coeff j).natDegree = (p.coeff j).natDegree + 1 := by
        exact x_mul_deg (p.coeff j) hpj 2 (by norm_num)
      have hd : ((p.coeff j).derivative + 2 * (X : A) * p.coeff j).natDegree =
          (p.coeff j).natDegree + 1 := by
        rw [natDegree_add_eq_right_of_natDegree_lt, hm2]
        rw [hm2]
        have := natDegree_derivative_le (p.coeff j)
        omega
      have hnat : (((j : A) + 1) : A) = C ((j : ℝ) + 1) := by simp
      have hr : (-(2 * ((j : A) + 1) * p.coeff (j+1))).natDegree = 0 := by
        rw [eq_C_of_derivative_eq_zero hconst, hnat]
        change (-(C (2 : ℝ) * C ((j : ℝ) + 1) * C _)).natDegree = _
        rw [← C_mul, ← C_mul, ← C_neg, natDegree_C]
      rw [htail, hr] at hd
      omega
    rw [hj] at htail
    have hnz : (2 * ((j : A) + 1) * p.coeff (j+1)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hlc
      exact_mod_cast (show (j : ℝ) + 1 ≠ 0 by positivity)
    exact hnz (by simpa using htail.symm)
  have heu : p = C (C ((p.coeff 0).coeff 0)) := by
    have hc : (p.coeff 0).derivative = 0 := hm0 ▸ hconst
    exact (eq_C_of_natDegree_eq_zero (hm.trans hm0)).trans
      (congrArg C (eq_C_of_derivative_eq_zero hc))
  have ha : (p.coeff 0).coeff 0 ≠ 0 := by
    intro hzero
    exact hp0 (by simpa [hzero] using heu)
  apply (Ideal.eq_top_iff_one I).2
  let a := (p.coeff 0).coeff 0
  have hh := I.mul_mem_left (C (C a⁻¹)) hp
  change p = C (C a) at heu
  change a ≠ 0 at ha
  rwa [heu, ← C_mul, ← C_mul, inv_mul_cancel₀ ha, C_1, C_1] at hh

private lemma coeff_reflect (p : B) (j : ℕ) :
    (p.comp (-X)).coeff j = (-1 : A) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial i a =>
    have he : (-X : B)^i = C ((-1 : A)^i) * X^i := by
      calc
        (-X : B)^i = (C (-1 : A) * X)^i := by
          rw [C_neg, C_1]
          congr 1
          exact (neg_one_mul (X : B)).symm
        _ = (C (-1 : A))^i * X^i := mul_pow _ _ _
        _ = C ((-1 : A)^i) * X^i := by rw [map_pow]
    rw [monomial_comp, he, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
    by_cases h : i = j
    · subst j
      simp [mul_comm]
    · simp [coeff_monomial, h]

private lemma even_member (I : Ideal B) (hI : I ≠ ⊥) :
    ∃ p : B, p ≠ 0 ∧ expand A 2 p ∈ I := by
  obtain ⟨p,hp,hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let q := p * p.comp (-X)
  have hq0 : q ≠ 0 := mul_ne_zero hp0 (comp_neg_X_eq_zero_iff.not.mpr hp0)
  have hq : q ∈ I := by simpa [q, mul_comm] using I.mul_mem_left (p.comp (-X)) hp
  have hqeven : q.comp (-X) = q := by
    simp [q, comp_neg_X_comp_neg_X, mul_comm]
  have hExpand : expand A 2 (contract 2 q) = q := by
    apply Polynomial.ext
    intro j
    rw [coeff_expand (by norm_num)]
    split_ifs with hj
    · rw [coeff_contract (by norm_num), Nat.div_mul_cancel hj]
    · have he := congrArg (fun f : B => f.coeff j) hqeven
      rw [coeff_reflect] at he
      have ho : Odd j := Nat.odd_iff.mpr (by omega)
      rw [ho.neg_one_pow] at he
      have hz : 2 * q.coeff j = 0 := by linear_combination -he
      exact ((mul_eq_zero.mp hz).resolve_left (by norm_num)).symm
  exact ⟨contract 2 q, by intro hh; exact hq0 (by simpa [hh] using hExpand.symm), by rwa [hExpand]⟩

private lemma dx_expand (p : B) : dx (expand A 2 p) = expand A 2 (dx p) := by
  ext j
  simp only [dx_coeff, coeff_expand (by norm_num : 0 < (2 : ℕ))]
  split_ifs <;> simp

private lemma D_expand (p : B) :
    D (expand A 2 p) = (X : B) * expand A 2 (E p) := by
  change (X : B) * dx (expand A 2 p) +
     (1 - C (X : A) * X ^ 2) * (expand A 2 p).derivative =
    X * expand A 2 (dx p + (2 - 2 * C (X : A) * X) * p.derivative)
  rw [dx_expand, derivative_expand]
  simp [expand_X, expand_C, map_ofNat]
  ring

private lemma D_X : D (X : B) = 1 - C (X : A) * X ^ 2 := by
  have hx : dx (X : B) = 0 := by ext j; simp only [dx_coeff, coeff_X, coeff_zero]; split_ifs <;> simp
  change (X : B) * dx X + (1 - C (X : A) * X ^ 2) * X.derivative = _
  simp [hx]

/-- The saturation of an invariant ideal along `y` pulls back to an invariant ideal for `E`. -/
private lemma D_simple : IsSimpleDerivation D := by
  intro I hI
  by_cases hi : I = ⊥
  · exact Or.inl hi
  right
  let J : Ideal B :=
    { carrier := {p | ∃ k : ℕ, (X : B) ^ k * expand A 2 p ∈ I}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨k,hk⟩ ⟨l,hl⟩
        refine ⟨k+l, ?_⟩
        change (X : B) ^ (k+l) * expand A 2 (a+b) ∈ I
        have h1 := I.mul_mem_left ((X : B)^l) hk
        have h2 := I.mul_mem_left ((X : B)^k) hl
        convert I.add_mem h1 h2 using 1
        rw [map_add, pow_add]
        ring
      smul_mem' := by
        rintro c a ⟨k,hk⟩
        refine ⟨k, ?_⟩
        change (X : B)^k * expand A 2 (c*a) ∈ I
        rw [map_mul, ← mul_left_comm]
        exact I.mul_mem_left _ hk }
  obtain ⟨p,hp0,hp⟩ := even_member I hi
  have hJ : J ≠ ⊥ := by
    intro hj
    have hpJ : p ∈ J := ⟨0, by simpa using hp⟩
    exact hp0 (by simpa [hj] using hpJ)
  have hstable : ∀ p ∈ J, E p ∈ J := by
    intro p hp
    obtain ⟨k,hk⟩ := hp
    refine ⟨k+2, ?_⟩
    let w : B := expand A 2 p
    have ha := I.mul_mem_left (X : B) (hI _ hk)
    have hb := I.mul_mem_left ((k : B) * D X) hk
    have he : (X : B) * D (X^k * w) - (k : B) * D X * (X^k * w) =
        X^(k+2) * expand A 2 (E p) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, show D w = X * expand A 2 (E p) from D_expand p]
      simp only [smul_eq_mul, nsmul_eq_mul]
      cases k with
      | zero => simp [pow_two]; ring
      | succ k =>
        simp only [Nat.succ_sub_one, pow_add, pow_one, pow_two]
        ring
    rw [← he]
    exact I.sub_mem ha hb
  have hJtop := (E_simple J hstable).resolve_left hJ
  have hJ1 : (1 : B) ∈ J := (Ideal.eq_top_iff_one J).mp hJtop
  obtain ⟨k,hk⟩ := hJ1
  have hpower : (X : B)^k ∈ I := by simpa using hk
  have descend (k : ℕ) (hk : (X : B)^k ∈ I) : (1 : B) ∈ I := by
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      apply ih
      have hd := hI _ hk
      rw [Derivation.leibniz_pow, D_X] at hd
      simp only [Nat.succ_sub_one, smul_eq_mul, nsmul_eq_mul] at hd
      have hh := I.mul_mem_left ((k.succ : B) * C (X : A) * X) hk
      have hsum := I.add_mem hd hh
      have he : (k.succ : B) * (X^k * (1 - C (X : A) * X^2)) +
          ((k.succ : B) * C (X : A) * X) * X^(k+1) = (k.succ : B) * X^k := by
        rw [pow_succ]
        ring
      rw [he] at hsum
      have hunit := I.mul_mem_left (C (C ((k.succ : ℝ)⁻¹))) hsum
      change C (C ((k.succ : ℝ)⁻¹)) * (C (C (k.succ : ℝ)) * X^k) ∈ I at hunit
      rwa [← mul_assoc, ← C_mul, ← C_mul,
        inv_mul_cancel₀ (by positivity : (k.succ : ℝ) ≠ 0), C_1, C_1, one_mul] at hunit
  exact (Ideal.eq_top_iff_one I).mpr (descend k hpower)

/-- A Gaussian integrating factor makes the proposed antiderivative monotone. -/
private lemma no_square (m : ℕ) (hm : 0 < m) {h g : A} (hg : g ≠ 0) :
    h.derivative - (X : A) * (m : A) * h ≠ g ^ 2 := by
  intro he
  have hh : h ≠ 0 := by
    intro hz
    exact (pow_ne_zero 2 hg) (by simpa [hz] using he.symm)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hprod : ((X : A) * (m : A) * h).natDegree = h.natDegree + 1 := by
    rw [mul_comm (X : A) (m : A)]
    exact x_mul_deg h hh m hmR.ne'
  have hlt : h.derivative.natDegree < ((X : A) * (m : A) * h).natDegree := by
    rw [hprod]
    have := natDegree_derivative_le h
    omega
  have hdeg := congrArg natDegree he
  rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hprod, natDegree_pow] at hdeg
  have hodd : Odd h.natDegree := Nat.odd_iff.mpr (by omega)
  have hpos : 0 < h.degree := natDegree_pos_iff_degree_pos.mp (by
    have := hodd.pos
    omega)
  have hl := congrArg leadingCoeff he
  rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt), leadingCoeff_pow] at hl
  change -((X : A) * C (m : ℝ) * h).leadingCoeff = _ at hl
  simp only [leadingCoeff_mul, leadingCoeff_X, one_mul, leadingCoeff_C] at hl
  have hlead : h.leadingCoeff < 0 := by
    nlinarith [sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hg)]
  let H : ℝ → ℝ := fun x => Real.exp (-(m : ℝ) * x^2 / 2) * h.eval x
  have hderiv (x : ℝ) :
      HasDerivAt H (Real.exp (-(m : ℝ) * x^2 / 2) * (g.eval x)^2) x := by
    have hExp := (((hasDerivAt_id x).pow 2).const_mul (-(m : ℝ))).div_const 2
    have hd := hExp.exp.mul (h.hasDerivAt x)
    convert hd using 1 <;> try rfl
    have hx := congrArg (eval x) he
    change eval x (derivative h - X * C (m : ℝ) * h) = _ at hx
    simp only [eval_sub, eval_mul, eval_X, eval_C, eval_pow] at hx
    rw [← hx]
    simp only [id_eq, Pi.pow_apply]
    norm_num
    ring
  have hmono : Monotone H := monotone_of_deriv_nonneg
    (fun x => (hderiv x).differentiableAt)
    (fun x => by rw [(hderiv x).deriv]; positivity)
  have hn : ∀ᶠ x in atTop, h.eval x ≤ 0 :=
    (tendsto_atBot.1 (h.tendsto_atBot_of_leadingCoeff_nonpos hpos hlead.le)) 0
  have hl' : 0 ≤ (h.comp (-X)).leadingCoeff := by
    rw [comp_neg_X_leadingCoeff_eq, hodd.neg_one_pow]
    linarith
  have hp : ∀ᶠ x in atTop, 1 ≤ (h.comp (-X)).eval x :=
    (tendsto_atTop.1 ((h.comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg
      (by simpa using hpos) hl')) 1
  obtain ⟨x, hx, hnx, hpx⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hn.and hp)).exists
  have hxpos : 0 < H (-x) := by
    dsimp [H]
    apply mul_pos (Real.exp_pos _)
    have hp' : 1 ≤ h.eval (-x) := by simpa using hpx
    linarith
  have hxneg : H x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hnx
  exact (not_lt_of_ge (hmono (by linarith : -x ≤ x))) (lt_of_le_of_lt hxneg hxpos)

private lemma D_C (c : A) : D (C c) = (X : B) * C (derivative c) := by
  have hx : dx (C c) = C (derivative c) := by
    ext n
    simp [dx_coeff, coeff_C]
    split_ifs <;> simp_all
  change (X : B) * dx (C c) + (1 - C (X : A) * X ^ 2) * (C c).derivative = _
  simp [hx]

private lemma top_coeff (p : B) (m : ℕ) (hm : p.natDegree = m) :
    (D p).coeff (m + 1) = (p.coeff m).derivative - (X : A) * (m : A) * p.coeff m := by
  rw [D_coeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + 2), mul_zero, add_zero]

private lemma D_degree (p : B) (m : ℕ) (hm : p.natDegree = m) (hm0 : m ≠ 0) :
    (D p).natDegree = m + 1 := by
  have hl : p.coeff m ≠ 0 := by
    rw [← hm, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro hz; simp [hz] at hm; exact hm0 hm.symm)
  have hdeg : ((X : A) * (m : A) * p.coeff m).natDegree = (p.coeff m).natDegree + 1 := by
    rw [mul_comm (X : A) (m : A)]
    exact x_mul_deg (p.coeff m) hl m (by exact_mod_cast hm0)
  have hlt : (p.coeff m).derivative.natDegree < ((X : A) * (m : A) * p.coeff m).natDegree := by
    rw [hdeg]
    have := natDegree_derivative_le (p.coeff m)
    omega
  have hnonzero : (D p).coeff (m+1) ≠ 0 := by
    intro h
    rw [top_coeff p m hm] at h
    have hd := natDegree_sub_eq_right_of_natDegree_lt hlt
    rw [h, natDegree_zero, hdeg] at hd
    omega
  apply le_antisymm _ (le_natDegree_of_ne_zero hnonzero)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [D_coeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i+2)]
  simp

private lemma only_zero_square (g p : B) (he : D p = g^2) : g = 0 := by
  by_contra hg
  have hgd : (g^2).natDegree = g.natDegree * 2 := by rw [natDegree_pow, mul_comm]
  by_cases hp : p.natDegree = 0
  · have hp' := eq_C_of_natDegree_eq_zero hp
    conv at he => lhs; rw [hp', D_C]
    by_cases ha : (p.coeff 0).derivative = 0
    · exact (pow_ne_zero 2 hg) (by simpa [ha] using he.symm)
    · have hdeg := congrArg natDegree he
      rw [mul_comm, natDegree_C_mul_X _ ha, hgd] at hdeg
      omega
  have hd := congrArg natDegree he
  rw [D_degree p _ rfl hp, hgd] at hd
  have hl := congrArg leadingCoeff he
  rw [← coeff_natDegree, D_degree p _ rfl hp, top_coeff p _ rfl, leadingCoeff_pow] at hl
  exact no_square p.natDegree (by omega) (leadingCoeff_ne_zero.mpr hg) hl

private def coords : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] B :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))

private def transport : Derivation ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) :=
  Derivation.mk' (coords.symm.toLinearMap.comp (D.toLinearMap.comp coords.toLinearMap)) (by
    intro a b
    change coords.symm (D (coords (a*b))) =
      a * coords.symm (D (coords b)) + b * coords.symm (D (coords a))
    apply coords.injective
    simp [Derivation.leibniz, smul_eq_mul])

private lemma transport_simple : IsSimpleDerivation transport := by
  intro I hI
  let e : MvPolynomial (Fin 2) ℝ →+* B := coords.toAlgHom.toRingHom
  have hs : Function.Surjective e := coords.surjective
  let J := Ideal.map e I
  have hj : ∀ b ∈ J, D b ∈ J := by
    intro b hb
    dsimp [J] at hb ⊢
    rw [Ideal.mem_map_iff_of_surjective e hs] at hb ⊢
    obtain ⟨a,ha,rfl⟩ := hb
    exact ⟨transport a, hI a ha, coords.apply_symm_apply _⟩
  rcases D_simple J hj with h | h
  · exact Or.inl ((Ideal.map_eq_bot_iff_of_injective coords.injective).mp h)
  · right
    have hmem : (1 : B) ∈ J := (Ideal.eq_top_iff_one J).mp h
    obtain ⟨a, ha, ha1⟩ := (Ideal.mem_map_iff_of_surjective e hs).mp hmem
    exact (Ideal.eq_top_iff_one I).mpr (by
      have : a = 1 := coords.injective (by simpa [e] using ha1)
      simpa [this] using ha)

private lemma transport_mathieu : IsMathieuZhao (LinearMap.range transport.toLinearMap) := by
  intro a b ha
  obtain ⟨p,hp⟩ := LinearMap.mem_range.mp (ha 2 (by decide))
  have he : D (coords p) = (coords a)^2 := by
    have hh := congrArg coords hp
    simpa [transport, Derivation.coe_mk', LinearMap.comp_apply] using hh
  have hz : a = 0 := coords.injective (by simpa using only_zero_square _ _ he)
  refine ⟨1, fun n hn => ?_⟩
  exact LinearMap.mem_range.mpr ⟨0, by simp [hz, zero_pow (by omega : n ≠ 0)]⟩

end
end OMA.S_arxiv_2203_05783

open OMA.S_arxiv_2203_05783 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2203_05783.main) := by
  intro H
  exact H ℝ 2 (by decide) transport transport_simple transport_mathieu
