/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 0a83b21ca75a703baff2dabed25dd06fc7cc351a).
Proof from @bufoproover (PR #195644, commit 52e72ec05ebc19dcfa2a3d3dd6e7c67cf33567f3).
Source: https://github.com/bufoproover/open-math-agents/blob/52e72ec05ebc19dcfa2a3d3dd6e7c67cf33567f3/proofs/arxiv-2506.23950.lean
Changes: added source attribution, normalized line endings, and addressed a Lean warning.
-/

import OMAStatements.S_arxiv_2506_23950

namespace OMA.S_arxiv_2506_23950
open MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators

variable {k : ℕ}

lemma oma_combo_sub (g : Fin k → Fin k → R k) (c u : Fin k → R k) :
    combo g (c - u) = combo g c - combo g u := by
  funext t
  simp only [combo, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma oma_combo_smul (g : Fin k → Fin k → R k) (w : R k) (c : Fin k → R k) :
    combo g (fun l => w * c l) = w • combo g c := by
  funext t
  simp only [combo, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma oma_primitive {g : Fin k → Fin k → R k} {r : Fin k → R k}
    (hr : r ≠ 0) (hrel : oneRelation g r) (p : R k) (hp : Prime p) :
    ∃ l, ¬ p ∣ r l := by
  classical
  by_contra! h
  choose q hq using h
  have hrq : r = fun l => p * q l := funext hq
  have hz : combo g r = 0 := (hrel r).mpr ⟨1, by simp⟩
  rw [hrq, oma_combo_smul] at hz
  have hqz : combo g q = 0 := by
    funext t
    have ht : p * combo g q t = 0 := congrFun hz t
    exact (mul_eq_zero.mp ht).resolve_left hp.ne_zero
  obtain ⟨a, ha⟩ := (hrel q).mp hqz
  have hne : ∃ l, r l ≠ 0 := by
    by_contra! hzero
    exact hr (funext hzero)
  obtain ⟨l, hl⟩ := hne
  have hh : r l = (p * a) * r l := by
    rw [mul_assoc, ← congrFun ha l, ← hq l]
  have hpa : 1 = p * a := mul_right_cancel₀ hl (by simpa using hh)
  exact hp.not_isUnit (isUnit_iff_dvd_one.mpr ⟨a, hpa⟩)

lemma oma_tame_pair {g : Fin k → Fin k → R k} {r : Fin k → R k} {i j : Fin k}
    (hrel : oneRelation g r) (hi : r i ≠ 0) (hij : IsRelPrime (r i) (r j)) : tame g i j := by
  constructor
  · intro c hc hz
    obtain ⟨s, hs⟩ := (hrel c).mp hz
    have H : s * r i = 0 := (congrFun hs i).symm.trans hc.1
    rw [hs, (mul_eq_zero.mp H).resolve_right hi]
    funext l
    exact zero_mul _
  · intro c w hw hc
    obtain ⟨u, hu, he⟩ := hc
    have H : combo g (fun l => w * c l - u l) = 0 := by
      change combo g ((fun l => w * c l) - u) = 0
      rw [oma_combo_sub, oma_combo_smul, he, sub_self]
    obtain ⟨s, hs⟩ := (hrel _).mp H
    have H₁ : w * c i = s * r i := by simpa [hu.1] using congrFun hs i
    have H₂ : w * c j = s * r j := by simpa [hu.2] using congrFun hs j
    have hdiv : r i ∣ c i * r j := by
      refine ⟨c j, mul_left_cancel₀ hw ?_⟩
      linear_combination r j * H₁ - r i * H₂
    obtain ⟨v, hv⟩ := hij.dvd_of_dvd_mul_right hdiv
    have hsv : s = w * v := by
      apply mul_right_cancel₀ hi
      rw [← H₁, hv]
      ring
    have hvj : c j = v * r j := by
      apply mul_left_cancel₀ hw
      rw [H₂, hsv, mul_assoc]
    have hr : combo g r = 0 := (hrel r).mpr ⟨1, by simp⟩
    refine ⟨c - (fun l => v * r l), ⟨?_, ?_⟩, ?_⟩
    · change c i - v * r i = 0
      rw [hv, mul_comm, sub_self]
    · change c j - v * r j = 0
      rw [hvj, sub_self]
    · rw [oma_combo_sub, oma_combo_smul, hr, smul_zero, sub_zero]

lemma oma_avoid {n : ℕ} (hn : 2 ≤ n) (b : Fin n → R n) (d : Fin n → ℕ)
    (i j : Fin n) (hi : b i ≠ 0)
    (hj : ∀ k, k ≠ i → b k ≠ 0 → d j ≤ d k)
    (hp : ∀ p : R n, Prime p → ∃ k, ¬p ∣ b k) :
    ∃ a : Fin n → R n, a j = 0 ∧
      (∀ k, a k ≠ 0 → d j ≤ d k) ∧
      (∀ k, (a k).IsHomogeneous (d k - d j)) ∧
      IsRelPrime (b i) (b j + ∑ k, a k * b k) := by
  classical
  let W : Fin n → Submodule ℂ (R n) := fun k =>
    if k ≠ i ∧ k ≠ j ∧ d j ≤ d k then homogeneousSubmodule _ _ (d k - d j) else ⊥
  let V := ℂ × (∀ k, W k)
  let L : V →ₗ[ℂ] R n := {
    toFun x := x.1 • b j + ∑ k, (x.2 k : R n) * b k
    map_add' x y := by
      change (x.1 + y.1) • b j + ∑ k, ((x.2 k : R n) + y.2 k) * b k = _
      simp only [add_smul, add_mul, Finset.sum_add_distrib]
      abel
    map_smul' c x := by
      change (c * x.1) • b j + ∑ k, (c • (x.2 k : R n)) * b k = _
      simp [mul_smul, smul_add, Finset.smul_sum] }
  obtain ⟨F, hF, hassoc⟩ := exists_prime_factors (b i) hi
  let P : Option (↑F.toFinset) → Submodule ℂ V := fun o =>
    match o with
    | none => LinearMap.ker (LinearMap.fst ℂ ℂ (∀ k, W k))
    | some p => ((Ideal.span ({p.val} : Set (R n))).restrictScalars ℂ).comap L
  have hmem (p : ↑F.toFinset) (x : V) : x ∈ P (some p) ↔ p.val ∣ L x :=
    Ideal.mem_span_singleton
  have hfac (p : ↑F.toFinset) : p.val ∣ b i :=
    dvd_trans (Multiset.dvd_prod (Multiset.mem_toFinset.mp p.property)) hassoc.dvd
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P (by
    intro o ht
    cases o with
    | none =>
      have H : ((1, 0) : V) ∈ P none := by rw [ht]; exact Submodule.mem_top
      change (1 : ℂ) = 0 at H
      exact one_ne_zero H
    | some p =>
      have H : ∀ x : V, p.val ∣ L x := fun x => (hmem p x).mp (by rw [ht]; exact Submodule.mem_top)
      have hpr : Prime p.val := hF _ (Multiset.mem_toFinset.mp p.property)
      obtain ⟨k, hk⟩ := hp _ hpr
      have hki : k ≠ i := by rintro rfl; exact hk (hfac p)
      by_cases hkj : k = j
      · subst k
        apply hk
        simpa [L] using H (1, 0)
      have hbk : b k ≠ 0 := by rintro h; exact hk (h ▸ dvd_zero _)
      have hdk := hj k hki hbk
      let v₀ : Fin n := ⟨0, by omega⟩
      let v₁ : Fin n := ⟨1, by omega⟩
      have hv : ∃ v : Fin n, ¬p.val ∣ (X v : R n) := by
        by_contra! hh
        have A : Associated p.val (X v₀ : R n) :=
          hpr.irreducible.associated_of_dvd MvPolynomial.X_prime.irreducible (hh v₀)
        have B := X_dvd_X.mp (A.dvd_iff_dvd_left.mp (hh v₁))
        exact (by intro h; have := congrArg Fin.val h; simp [v₀, v₁] at this : v₀ ≠ v₁) B
      obtain ⟨v, hv⟩ := hv
      have hw : (X v ^ (d k - d j) : R n) ∈ W k := by
        simpa [W, hki, hkj, hdk] using (isHomogeneous_X ℂ v).pow (d k - d j)
      have H' := H (0, Pi.single k ⟨_, hw⟩)
      change p.val ∣ (0 : ℂ) • b j + ∑ l, ((Pi.single k ⟨_, hw⟩ : ∀ l, W l) l : R n) * b l at H'
      simp only [zero_smul, zero_add] at H'
      rw [Finset.sum_eq_single k] at H'
      · simp only [Pi.single_eq_same] at H'
        exact (hpr.dvd_mul.mp H').elim (fun h => hv (hpr.dvd_of_dvd_pow h)) hk
      · intro l _ hl
        simp [Pi.single_eq_of_ne hl]
      · simp)
  have hc : x.1 ≠ 0 := hx none
  let a : Fin n → R n := fun k => x.1⁻¹ • (x.2 k : R n)
  have ha (k : Fin n) : a k ∈ W k := (W k).smul_mem _ (x.2 k).property
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · simpa [W] using ha j
  · intro k hk
    by_contra! h
    exact hk (by simpa [W, not_le.mpr h] using ha k)
  · intro k
    have H := ha k
    by_cases h : k ≠ i ∧ k ≠ j ∧ d j ≤ d k
    · simpa [W, h] using H
    · have H' : a k = 0 := by simpa [W, h] using H
      rw [H']
      exact isHomogeneous_zero _ _ _
  · apply (isRelPrime_iff_no_prime_factors hi).mpr
    intro p hpi hpj hprime
    obtain ⟨q, hq, hpq⟩ := exists_associated_mem_of_dvd_prod hprime hF (dvd_trans hpi hassoc.symm.dvd)
    apply hx (some ⟨q, Multiset.mem_toFinset.mpr hq⟩)
    apply (hmem _ _).mpr
    apply hpq.dvd_iff_dvd_left.mp
    have E : L x = x.1 • (b j + ∑ k, a k * b k) := by
      change x.1 • b j + ∑ k, (x.2 k : R n) * b k = _
      rw [smul_add, Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      change _ = x.1 • ((x.1⁻¹ • (x.2 k : R n)) * b k)
      rw [← smul_mul_assoc, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [E, Algebra.smul_def, mul_comm]
    exact dvd_mul_of_dvd_left hpj _

lemma oma_change {f : R k} {g : Fin k → Fin k → R k} {d : Fin k → ℕ}
    {r : Fin k → R k} (hg : homogeneous g d) (hm : minimal g)
    (hf : presents f g) (hrel : oneRelation g r) (j : Fin k)
    (a : Fin k → R k) (haj : a j = 0) (hale : ∀ l, a l ≠ 0 → d j ≤ d l)
    (hah : ∀ l, (a l).IsHomogeneous (d l - d j)) :
    ∃ (g' : Fin k → Fin k → R k) (r' : Fin k → R k), homogeneous g' d ∧
      minimal g' ∧ presents f g' ∧ oneRelation g' r' ∧
      (∀ l, l ≠ j → r' l = r l) ∧ r' j = r j + ∑ l, a l * r l := by
  classical
  let B (c : Fin k → R k) := ∑ l, a l * c l
  let D (c : Fin k → R k) (l : Fin k) := if l = j then B c else 0
  let T (c : Fin k → R k) := c + D c
  let U (c : Fin k → R k) := c - D c
  let g' (l t : Fin k) := g l t - a l * g j t
  have hBD (c : Fin k → R k) : B (D c) = 0 := by
    simp [B, D, mul_ite, Finset.sum_ite_eq', haj]
  have hDT (c : Fin k → R k) : D (T c) = D c := by
    have H : B (T c) = B c + B (D c) := by
      simp [B, T, mul_add, Finset.sum_add_distrib]
    simp [D, H, hBD]
  have hDU (c : Fin k → R k) : D (U c) = D c := by
    have H : B (U c) = B c - B (D c) := by
      simp [B, U, mul_sub, Finset.sum_sub_distrib]
    simp [D, H, hBD]
  have hTU (c : Fin k → R k) : T (U c) = c := by simp [T, U, hDU]
  have hUT (c : Fin k → R k) : U (T c) = c := by simp [T, U, hDT]
  have hTs (s : R k) (c : Fin k → R k) : T (fun l => s * c l) = fun l => s * T c l := by
    have H : B (fun l => s * c l) = s * B c := by
      simp only [B, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    funext l
    simp [T, D, H, mul_add, mul_ite]
  have hcombo (c : Fin k → R k) : combo g' c = combo g (U c) := by
    funext t
    simp only [combo, g', U, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp only [D, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, B, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hr' : oneRelation g' (T r) := by
    intro c
    rw [hcombo, hrel]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s, by rw [← hTs, ← hs, hTU]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s, by rw [← hTs, hUT]⟩
  refine ⟨g', T r, ?_, ?_, ?_, hr', ?_, ?_⟩
  · intro l t
    change IsHomogeneous (g l t - a l * g j t) (d l)
    by_cases ha : a l = 0
    · simpa [ha] using hg l t
    have H := (hah l).mul (hg j t)
    rw [Nat.sub_add_cancel (hale l ha)] at H
    exact (hg l t).sub H
  · have hc := hm r ((hrel r).mpr ⟨1, by simp⟩)
    have hTc (l : Fin k) : constantCoeff (T r l) = 0 := by
      by_cases h : l = j <;> simp [T, D, B, h, hc]
    intro c hz l
    obtain ⟨s, rfl⟩ := (hr' c).mp hz
    simp [hTc]
  · intro v
    rw [hf]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨T c, by rwa [hcombo, hUT]⟩
    · rintro ⟨c, hc⟩
      exact ⟨U c, by rwa [hcombo] at hc⟩
  · intro l hl
    simp [T, D, hl]
  · simp [T, D, B]

end OMA.S_arxiv_2506_23950

open OMA.S_arxiv_2506_23950 MvPolynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23950.main := by
  classical
  intro k hk f hfhom hred g d r e hg hpos hm hf hr hrel hd hlinear
  have hne : ∃ i, r i ≠ 0 := by
    by_contra! hzero
    exact hr (funext hzero)
  obtain ⟨i, hi⟩ := hne
  have hprim := oma_primitive hr hrel
  have hconst := hm r ((hrel r).mpr ⟨1, by simp⟩)
  have hui : ¬ IsUnit (r i) := by
    intro hu
    have H := hu.map (constantCoeff : R k →+* ℂ)
    simp [hconst i] at H
  obtain ⟨p, hp, hpi⟩ := WfDvdMonoid.exists_irreducible_factor hui hi
  obtain ⟨l, hl⟩ := hprim p hp.prime
  have hli : l ≠ i := by rintro rfl; exact hl hpi
  have hlr : r l ≠ 0 := by rintro h; exact hl (h ▸ dvd_zero _)
  let s := Finset.univ.filter (fun l : Fin k => l ≠ i ∧ r l ≠ 0)
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image s d
    (⟨l, by simp [s, hli, hlr]⟩ : s.Nonempty)
  have hji : j ≠ i := ((Finset.mem_filter.mp hj).2).1
  obtain ⟨a, haj, hale, hah, hac⟩ := oma_avoid hk r d i j hi
    (fun l hli' hlr' => hjmin l (by simp [s, hli', hlr'])) hprim
  obtain ⟨g', r', hg', hm', hf', hrel', hdiff, hbj⟩ := oma_change hg hm hf hrel j a haj hale hah
  exact ⟨g', hg', hm', hf', i, j, hji.symm,
    oma_tame_pair hrel' (by rwa [hdiff i hji.symm]) (by rwa [hdiff i hji.symm, hbj])⟩
