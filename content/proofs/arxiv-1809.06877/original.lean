/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 4d137869ac4bb44c819fe5cd49eb02b0234d6466).
Proof from @shubhamphal (PR #186173, commit d8fd71189362a3f455064fb9f5e40fd4d6619317).
Source: https://github.com/shubhamphal/open-math-agents/blob/d8fd71189362a3f455064fb9f5e40fd4d6619317/proofs/arxiv-1809.06877.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_1809_06877

namespace Arxiv180906877

universe u

open CategoryTheory

/-! ### Section 1: Projective dimension of variable-ideal quotients -/

/-- Build a short exact sequence in `ModuleCat.{u} R` from linear maps `f : M -> N` and `g : N -> P`
with `f` injective, `g` surjective, `g.comp f = 0`, and `ker g <= range f`. -/
private lemma mkModuleShortExact {R : Type u} [CommRing R]
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hfg : g.comp f = 0)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ y : N, g y = 0 → ∃ x : M, f x = y) :
    (ShortComplex.moduleCatMk f g hfg).ShortExact :=
  { exact := (ShortComplex.moduleCat_exact_iff _).mpr hex
    mono_f := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hf
    epi_g := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr hg }

/-- Transfer `HasProjectiveDimensionLT` across an `R`-linear equivalence. -/
private lemma hasProjDimLT_of_linearEquiv {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (d : ℕ) (h : HasProjectiveDimensionLT (ModuleCat.of R M) d) :
    HasProjectiveDimensionLT (ModuleCat.of R N) d :=
  hasProjectiveDimensionLT_of_iso e.toModuleIso d

/-- A finite product of `R`-modules of projective dimension `< d` has projective dimension `< d`. -/
private lemma hasProjDimLT_pi_fin {R : Type u} [CommRing R] {m : ℕ}
    (M : Fin m → Type u) [∀ b, AddCommGroup (M b)] [∀ b, Module R (M b)] (d : ℕ)
    (h : ∀ b : Fin m, HasProjectiveDimensionLT (ModuleCat.of R (M b)) d) :
    HasProjectiveDimensionLT (ModuleCat.of R (∀ b : Fin m, M b)) d := by
  induction m with
  | zero =>
    have hzero : Limits.IsZero (ModuleCat.of R (∀ b : Fin 0, M b)) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      exact ModuleCat.hom_ext (LinearMap.ext fun f => funext fun b => Fin.elim0 b)
    have h0 : HasProjectiveDimensionLT (ModuleCat.of R (∀ b : Fin 0, M b)) 0 :=
      hzero.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 d (Nat.zero_le d)
  | succ m ih =>
    let N := ∀ b : Fin m, M b.succ
    have hN : HasProjectiveDimensionLT (ModuleCat.of R N) d :=
      ih (fun b => M b.succ) fun b => h b.succ
    let inl : M 0 →ₗ[R] (∀ b : Fin (m + 1), M b) :=
      { toFun := fun x b => if hb : b = 0 then hb ▸ x else 0
        map_add' := fun x y => funext fun b => by
          by_cases hb : b = 0
          · subst hb; simp
          · simp [hb]
        map_smul' := fun r x => funext fun b => by
          by_cases hb : b = 0
          · subst hb; simp
          · simp [hb] }
    let snd : (∀ b : Fin (m + 1), M b) →ₗ[R] N :=
      { toFun := fun f b => f b.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomp : snd.comp inl = 0 := LinearMap.ext fun x => funext fun b => by
      change (if hb : b.succ = 0 then hb ▸ x else 0) = 0
      exact dif_neg (Fin.succ_ne_zero b)
    have hinj : Function.Injective inl := fun x y hxy => by
      have h0 := congrFun hxy 0
      simpa [inl] using h0
    have hsurj : Function.Surjective snd := fun g =>
      ⟨Fin.cases 0 g, funext fun b => by simp [snd]⟩
    have hex : ∀ f : ∀ b : Fin (m + 1), M b, snd f = 0 → ∃ x : M 0, inl x = f := fun f hf => by
      refine ⟨f 0, funext fun b => ?_⟩
      refine Fin.cases ?_ ?_ b
      · simp [inl]
      · intro k
        have hk : f k.succ = 0 := congrFun hf k
        simp [inl, Fin.succ_ne_zero k, hk]
    exact (mkModuleShortExact inl snd hcomp hinj hsurj hex).hasProjectiveDimensionLT_X₂ d (h 0) hN

/-- A component of a finite product is a retract, transferring lower bounds on projective
dimension. -/
private lemma not_hasProjDimLT_pi_fin {R : Type u} [CommRing R] {m : ℕ}
    (M : Fin m → Type u) [∀ b, AddCommGroup (M b)] [∀ b, Module R (M b)]
    (b₀ : Fin m) {d : ℕ}
    (h : ¬ HasProjectiveDimensionLT (ModuleCat.of R (M b₀)) d) :
    ¬ HasProjectiveDimensionLT (ModuleCat.of R (∀ b : Fin m, M b)) d := by
  classical
  intro hpi
  let iMap : M b₀ →ₗ[R] (∀ b : Fin m, M b) := LinearMap.single R M b₀
  let rMap : (∀ b : Fin m, M b) →ₗ[R] M b₀ := LinearMap.proj b₀
  have hret : Retract (ModuleCat.of R (M b₀)) (ModuleCat.of R (∀ b : Fin m, M b)) :=
    { i := ModuleCat.ofHom iMap
      r := ModuleCat.ofHom rMap
      retract := ModuleCat.hom_ext (LinearMap.ext fun x => by simp [iMap, rMap]) }
  exact h (hret.hasProjectiveDimensionLT d)

/-- Exact equality `projectiveDimension X = d` from `HasProjectiveDimensionLE X d` and
`¬ HasProjectiveDimensionLT X d`. -/
private lemma projDim_eq_nat {R : Type u} [CommRing R] (X : ModuleCat.{u} R) (d : ℕ)
    (hle : HasProjectiveDimensionLE X d) (hge : ¬ HasProjectiveDimensionLT X d) :
    CategoryTheory.projectiveDimension X = ((d : ℕ∞) : WithBot ℕ∞) :=
  le_antisymm ((projectiveDimension_le_iff X d).mpr hle)
    ((projectiveDimension_ge_iff X d).mpr hge)

/-- The ideal generated by the variables indexed by `s ⊆ ι` in `MvPolynomial ι K`. -/
private noncomputable def varIdeal (K : Type u) [Field K] {ι : Type} (s : Set ι) :
    Ideal (MvPolynomial ι K) :=
  Ideal.span (MvPolynomial.X '' s)

/-- Monomial criterion for membership in `varIdeal K s`: a polynomial lies in `< X_v : v in s >`
if and only if every monomial in its support has positive degree in at least one `v in s`. -/
private lemma mem_varIdeal_iff {K : Type u} [Field K] {ι : Type} (s : Set ι)
    (f : MvPolynomial ι K) :
    f ∈ varIdeal K s ↔ ∀ m : ι →₀ ℕ, f.coeff m ≠ 0 → ∃ v ∈ s, m v ≠ 0 := by
  classical
  let J : Ideal (MvPolynomial ι K) :=
    { carrier := {g | ∀ m : ι →₀ ℕ, g.coeff m ≠ 0 → ∃ v ∈ s, m v ≠ 0}
      zero_mem' := fun m hm => absurd (MvPolynomial.coeff_zero m) hm
      add_mem' := fun {g₁ g₂} h₁ h₂ m hm => by
        rw [MvPolynomial.coeff_add] at hm
        by_cases hc : g₁.coeff m = 0
        · rw [hc, zero_add] at hm; exact h₂ m hm
        · exact h₁ m hc
      smul_mem' := fun p {g} hg m hm => by
        change (p * g).coeff m ≠ 0 at hm
        rw [MvPolynomial.coeff_mul] at hm
        obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        have hm12 : m₁ + m₂ = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        have hg2 : g.coeff m₂ ≠ 0 := right_ne_zero_of_mul hne
        obtain ⟨v, hvs, hv⟩ := hg m₂ hg2
        refine ⟨v, hvs, ?_⟩
        rw [← hm12, Finsupp.add_apply]
        omega }
  have hle : varIdeal K s ≤ J := by
    rw [varIdeal, Ideal.span_le]
    rintro _ ⟨v, hvs, rfl⟩ m hm
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with heq
    · exact ⟨v, hvs, by rw [← heq, Finsupp.single_eq_same]; exact one_ne_zero⟩
    · exact absurd rfl hm
  constructor
  · exact fun hf => hle hf
  · intro hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hcm : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    obtain ⟨v, hvs, hmv⟩ := hf m hcm
    let m' : ι →₀ ℕ := m - Finsupp.single v 1
    have hmm : m = Finsupp.single v 1 + m' := by
      ext w
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hw : v = w
      · subst hw; simp; omega
      · simp [hw]
    have hfac : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.monomial m' (f.coeff m) * MvPolynomial.X v := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, add_comm, ← hmm]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, hvs, rfl⟩)

/-- Every variable `X_v` with `v ∉ s` is a non-zerodivisor on `MvPolynomial ι K ⧸ varIdeal K s`. -/
private lemma mem_varIdeal_of_X_mul {K : Type u} [Field K] {ι : Type}
    (s : Set ι) {v : ι} (hv : v ∉ s) {f : MvPolynomial ι K}
    (h : MvPolynomial.X v * f ∈ varIdeal K s) : f ∈ varIdeal K s := by
  classical
  rw [mem_varIdeal_iff] at h ⊢
  intro m hm
  have hcm : (MvPolynomial.X v * f).coeff (m + Finsupp.single v 1) ≠ 0 := by
    rwa [add_comm, MvPolynomial.coeff_X_mul]
  obtain ⟨w, hws, hw⟩ := h (m + Finsupp.single v 1) hcm
  have hwv : w ≠ v := fun heq => hv (heq ▸ hws)
  refine ⟨w, hws, ?_⟩
  rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hwv), add_zero] at hw
  exact hw

/-- Every variable ideal `varIdeal K s` is proper (`1 ∉ varIdeal K s`). -/
private lemma one_not_mem_varIdeal {K : Type u} [Field K] {ι : Type} (s : Set ι) :
    (1 : MvPolynomial ι K) ∉ varIdeal K s := by
  rw [mem_varIdeal_iff]
  intro h
  have h1 : (1 : MvPolynomial ι K).coeff 0 ≠ 0 := by simp
  obtain ⟨v, _, hv⟩ := h 0 h1
  exact hv rfl

/-- Simultaneous upper and lower bound for the projective dimension of a variable-ideal quotient:
for every finite subset `t ⊆ s` of variables in `R = MvPolynomial ι K`, the quotient
`Q(t) = R ⧸ varIdeal K t` has projective dimension `≤ t.card` and admits a nonzero class in
`Ext^{t.card}_R(Q(t), Q(s))`. -/
private lemma hasProjDim_and_ext_varIdeal {K : Type u} [Field K] {ι : Type}
    (s t : Finset ι) (hts : t ⊆ s) :
    let R := MvPolynomial ι K
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ varIdeal K (t : Set ι))) t.card ∧
      ∃ e : Abelian.Ext.{u} (ModuleCat.of R (R ⧸ varIdeal K (t : Set ι)))
        (ModuleCat.of R (R ⧸ varIdeal K (s : Set ι))) t.card, e ≠ 0 := by
  classical
  intro R
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · have hbot : varIdeal K ((∅ : Finset ι) : Set ι) = ⊥ := by simp [varIdeal]
      let eR : R ≃ₗ[R] (R ⧸ varIdeal K ((∅ : Finset ι) : Set ι)) :=
        { toFun := Ideal.Quotient.mk _
          invFun := Quotient.lift id fun a b hab => by
            have hsub : a - b ∈ varIdeal K ((∅ : Finset ι) : Set ι) :=
              Ideal.Quotient.eq.mp (Quotient.sound hab)
            rw [hbot, Ideal.mem_bot] at hsub
            exact sub_eq_zero.mp hsub
          left_inv := fun _ => rfl
          right_inv := fun q => Quotient.inductionOn q fun _ => rfl
          map_add' := map_add _
          map_smul' := fun r x => rfl }
      have hprojR : HasProjectiveDimensionLT (ModuleCat.of R R) 1 := inferInstance
      simpa using hasProjDimLT_of_linearEquiv eR 1 hprojR
    · have hle0 : varIdeal K ((∅ : Finset ι) : Set ι) ≤ varIdeal K (s : Set ι) := by
        simp [varIdeal]
      let π : (R ⧸ varIdeal K ((∅ : Finset ι) : Set ι)) →ₗ[R] (R ⧸ varIdeal K (s : Set ι)) :=
        Submodule.factor hle0
      refine ⟨Abelian.Ext.mk₀ (ModuleCat.ofHom π), fun h0 => ?_⟩
      have hπ0 : ModuleCat.ofHom π = 0 := (Abelian.Ext.mk₀_eq_zero_iff _).mp h0
      have h1 : π (Ideal.Quotient.mk _ 1) = 0 := by
        have := congrArg (fun φ => φ (Ideal.Quotient.mk _ 1)) hπ0
        exact this
      have hmem : (1 : R) ∈ varIdeal K (s : Set ι) :=
        (Ideal.Quotient.eq_zero_iff_mem).mp h1
      exact one_not_mem_varIdeal (s : Set ι) hmem
  | @insert v t hv ih =>
    have hts' : t ⊆ s := (Finset.subset_insert v t).trans hts
    have hvs : v ∈ s := hts (Finset.mem_insert_self v t)
    obtain ⟨hle_t, e, he_ne⟩ := ih hts'
    let It : Ideal R := varIdeal K (t : Set ι)
    let It' : Ideal R := varIdeal K ((insert v t : Finset ι) : Set ι)
    let Is : Ideal R := varIdeal K (s : Set ι)
    let Qt := R ⧸ It
    let Qt' := R ⧸ It'
    let Qs := R ⧸ Is
    have hIt_le : It ≤ It' := Ideal.span_mono (Set.image_mono (by simp))
    have hIt'_eq : It' = Ideal.span {MvPolynomial.X v} ⊔ It := by
      simp only [It', It, varIdeal, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    let mulXv : Qt →ₗ[R] Qt := (MvPolynomial.X v : R) • LinearMap.id
    let proj : Qt →ₗ[R] Qt' := Submodule.factor hIt_le
    have hcomp : proj.comp mulXv = 0 := by
      refine LinearMap.ext fun q => Quotient.inductionOn q fun f => ?_
      change Ideal.Quotient.mk It' (MvPolynomial.X v * f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right f It'
        (Ideal.subset_span ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v t), rfl⟩)
    have hinj : Function.Injective mulXv := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      refine Quotient.inductionOn q (fun f hf => ?_) hq
      have hmem : MvPolynomial.X v * f ∈ It := Ideal.Quotient.eq_zero_iff_mem.mp hf
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (mem_varIdeal_of_X_mul (t : Set ι) ((fun h => hv (Finset.mem_coe.mp h))) hmem)
    have hsurj : Function.Surjective proj := fun q' =>
      Quotient.inductionOn q' fun f => ⟨Ideal.Quotient.mk It f, rfl⟩
    have hex : ∀ q : Qt, proj q = 0 → ∃ q₀ : Qt, mulXv q₀ = q := fun q hq => by
      refine Quotient.inductionOn q (fun f hf => ?_) hq
      have hmem : f ∈ It' := Ideal.Quotient.eq_zero_iff_mem.mp hf
      rw [hIt'_eq, Submodule.mem_sup] at hmem
      obtain ⟨a, ha, b, hb, rfl⟩ := hmem
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨g, rfl⟩ := ha
      refine ⟨Ideal.Quotient.mk It g, ?_⟩
      change Ideal.Quotient.mk It (MvPolynomial.X v * g) =
        Ideal.Quotient.mk It (MvPolynomial.X v * g + b)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]
    have hS : (ShortComplex.moduleCatMk mulXv proj hcomp).ShortExact :=
      mkModuleShortExact mulXv proj hcomp hinj hsurj hex
    have hcard : (insert v t).card = t.card + 1 := Finset.card_insert_of_notMem hv
    rw [hcard]
    refine ⟨?_, ?_⟩
    · have hle2 : HasProjectiveDimensionLT (ModuleCat.of R Qt) (t.card + 2) :=
        hasProjectiveDimensionLT_of_ge (ModuleCat.of R Qt) (t.card + 1) (t.card + 2) (by omega)
      exact hS.hasProjectiveDimensionLT_X₃ (t.card + 1) hle_t hle2
    · refine ⟨hS.extClass.comp e (Nat.add_comm 1 t.card), fun h0 => ?_⟩
      obtain ⟨x₂, hx₂⟩ :=
        Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R Qs) e
          (Nat.add_comm 1 t.card) h0
      have hann : (MvPolynomial.X v : R) • 𝟙 (ModuleCat.of R Qs) = 0 := by
        refine ModuleCat.hom_ext (LinearMap.ext fun q => Quotient.inductionOn q fun f => ?_)
        change Ideal.Quotient.mk Is (MvPolynomial.X v * f) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right f Is (Ideal.subset_span ⟨v, Finset.mem_coe.mpr hvs, rfl⟩)
      have hkill : ∀ y : Abelian.Ext (ModuleCat.of R Qt) (ModuleCat.of R Qs) t.card,
          (Abelian.Ext.mk₀ (ModuleCat.ofHom mulXv)).comp y (zero_add t.card) = 0 := fun y => by
        have hSf : ModuleCat.ofHom mulXv = (MvPolynomial.X v : R) • 𝟙 (ModuleCat.of R Qt) :=
          ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
        rw [hSf, Abelian.Ext.mk₀_smul, Abelian.Ext.smul_comp, Abelian.Ext.mk₀_id_comp,
          Abelian.Ext.smul_eq_comp_mk₀, hann, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
      exact he_ne (hx₂.symm.trans (hkill x₂))

/-- For every finite set `s` of variables in `R = MvPolynomial ι K`, the quotient
`R ⧸ < X_v : v ∈ s >` has `HasProjectiveDimensionLE _ s.card` and
`¬ HasProjectiveDimensionLT _ s.card`. -/
private lemma hasProjDim_varIdeal {K : Type u} [Field K] {ι : Type}
    (s : Finset ι) :
    let R := MvPolynomial ι K
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ varIdeal K (s : Set ι))) s.card ∧
      ¬ HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ varIdeal K (s : Set ι))) s.card := by
  classical
  obtain ⟨hle, e, he⟩ := hasProjDim_and_ext_varIdeal (K := K) s s (Finset.Subset.refl s)
  refine ⟨hle, fun hlt => he ?_⟩
  exact Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT e s.card (le_refl s.card)

/-! ### Section 2: Exact projective dimension of the binomial counterexample chain -/

/-- A polynomial `g` avoids a set `s` of variables if every monomial in its support has degree `0`
in every variable of `s`. -/
private def AvoidsVars {K : Type u} [Field K] {ι : Type} (s : Set ι)
    (g : MvPolynomial ι K) : Prop :=
  ∀ m : ι →₀ ℕ, g.coeff m ≠ 0 → ∀ v ∈ s, m v = 0

private lemma avoidsVars_zero {K : Type u} [Field K] {ι : Type} (s : Set ι) :
    AvoidsVars s (0 : MvPolynomial ι K) :=
  fun m hm => absurd (MvPolynomial.coeff_zero m) hm

private lemma avoidsVars_add {K : Type u} [Field K] {ι : Type} {s : Set ι}
    {g₁ g₂ : MvPolynomial ι K} (h₁ : AvoidsVars s g₁) (h₂ : AvoidsVars s g₂) :
    AvoidsVars s (g₁ + g₂) := fun m hm => by
  rw [MvPolynomial.coeff_add] at hm
  by_cases hc : g₁.coeff m = 0
  · rw [hc, zero_add] at hm; exact h₂ m hm
  · exact h₁ m hc

private lemma avoidsVars_sum {K : Type u} [Field K] {ι : Type} {α : Type*} {s : Set ι}
    (S : Finset α) (f : α → MvPolynomial ι K) (hf : ∀ a ∈ S, AvoidsVars s (f a)) :
    AvoidsVars s (∑ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using avoidsVars_zero s
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact avoidsVars_add (hf a (Finset.mem_insert_self a S))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma avoidsVars_mono {K : Type u} [Field K] {ι : Type} {s₁ s₂ : Set ι}
    (hs : s₁ ⊆ s₂) {g : MvPolynomial ι K} (hg : AvoidsVars s₂ g) : AvoidsVars s₁ g :=
  fun m hm v hv => hg m hm v (hs hv)

private lemma avoidsVars_X_mul {K : Type u} [Field K] {ι : Type}
    {s : Set ι} {v : ι} (hv : v ∉ s) {g : MvPolynomial ι K} (hg : AvoidsVars s g) :
    AvoidsVars s (MvPolynomial.X v * g) := fun m hm w hw => by
  classical
  by_cases hmv : m v = 0
  · exfalso; apply hm
    rw [MvPolynomial.X, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpv : p.1 v + p.2 v = 0 := by
      have hpm : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← Finsupp.add_apply, hpm, hmv]
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h1
    · exfalso; rw [← h1, Finsupp.single_eq_same] at hpv; omega
    · exact zero_mul _
  · let m' : ι →₀ ℕ := m - Finsupp.single v 1
    have hmm : m = Finsupp.single v 1 + m' := by
      ext z; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hz : v = z
      · subst hz; simp; omega
      · simp [hz]
    have hm' : g.coeff m' ≠ 0 := by rwa [hmm, MvPolynomial.coeff_X_mul] at hm
    have hwv : w ≠ v := fun heq => hv (heq ▸ hw)
    rw [hmm, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hwv), zero_add]
    exact hg m' hm' w hw

private lemma eq_zero_of_avoidsVars_of_mem {K : Type u} [Field K] {ι : Type} {s : Set ι}
    {g : MvPolynomial ι K} (ha : AvoidsVars s g) (hm : g ∈ varIdeal K s) : g = 0 := by
  ext m
  rw [MvPolynomial.coeff_zero]
  by_contra hc
  obtain ⟨v, hvs, hv⟩ := (mem_varIdeal_iff s g).mp hm m hc
  exact hv (ha m hc v hvs)

/-- Every polynomial decomposes as `t + h` with `AvoidsVars s t` and `h ∈ varIdeal K s`. -/
private lemma exists_avoidsVars_mod {K : Type u} [Field K] {ι : Type} (s : Set ι)
    (g : MvPolynomial ι K) :
    ∃ t : MvPolynomial ι K, AvoidsVars s t ∧ g - t ∈ varIdeal K s := by
  classical
  let t : MvPolynomial ι K :=
    ∑ m ∈ g.support, if ∀ v ∈ s, m v = 0 then MvPolynomial.monomial m (g.coeff m) else 0
  have ht_coeff : ∀ m : ι →₀ ℕ,
      t.coeff m = if ∀ v ∈ s, m v = 0 then g.coeff m else 0 := fun m => by
    simp only [t, MvPolynomial.coeff_sum]
    by_cases hms : m ∈ g.support
    · rw [Finset.sum_eq_single m
        (fun m' _ hm' => by split_ifs <;> simp [MvPolynomial.coeff_monomial, hm'])
        (fun h => absurd hms h)]
      split_ifs <;> simp [MvPolynomial.coeff_monomial]
    · rw [Finset.sum_eq_zero fun m' hm' => by
        have hne : m' ≠ m := fun h => hms (h ▸ hm')
        split_ifs <;> simp [MvPolynomial.coeff_monomial, hne]]
      have hg0 : g.coeff m = 0 := by
        by_contra hc; exact hms (MvPolynomial.mem_support_iff.mpr hc)
      simp [hg0]
  refine ⟨t, fun m hm => ?_, (mem_varIdeal_iff s _).mpr fun m hm => ?_⟩
  · rw [ht_coeff] at hm
    split_ifs at hm with hall
    · exact hall
    · exact absurd rfl hm
  · have hsub : (g - t).coeff m = g.coeff m - t.coeff m := by
      exact eq_sub_of_add_eq (by rw [← MvPolynomial.coeff_add, sub_add_cancel])
    rw [hsub, ht_coeff] at hm
    split_ifs at hm with hall
    · exact absurd (sub_self _) hm
    · by_contra hno
      exact hall fun v hvs => by
        by_contra hmv; exact hno ⟨v, hvs, hmv⟩

/-- If `s' = insert v s` with `v ∉ s`, every polynomial decomposes mod `varIdeal K s` as
`t + X v * u` with `AvoidsVars s' t` and `AvoidsVars s u`. -/
private lemma exists_avoidsVars_insert_mod {K : Type u} [Field K] {ι : Type}
    (s : Set ι) {v : ι} (hv : v ∉ s) (g : MvPolynomial ι K) :
    ∃ t u : MvPolynomial ι K, AvoidsVars (insert v s) t ∧ AvoidsVars s u ∧
      g - (t + MvPolynomial.X v * u) ∈ varIdeal K s := by
  classical
  obtain ⟨w, hw, hgw⟩ := exists_avoidsVars_mod s g
  obtain ⟨t, ht, hwt⟩ := exists_avoidsVars_mod (insert v s) w
  have hwt_av : AvoidsVars s (w - t) := by
    intro m hm z hz
    have hsub : (w - t).coeff m = w.coeff m - t.coeff m := by
      exact eq_sub_of_add_eq (by rw [← MvPolynomial.coeff_add, sub_add_cancel])
    rw [hsub] at hm
    by_cases hwc : w.coeff m = 0
    · rw [hwc, zero_sub, neg_ne_zero] at hm
      exact ht m hm z (Set.mem_insert_of_mem v hz)
    · exact hw m hwc z hz
  let u : MvPolynomial ι K :=
    ∑ m ∈ (w - t).support,
      MvPolynomial.monomial (m - Finsupp.single v 1) ((w - t).coeff m)
  have hmv_pos : ∀ m ∈ (w - t).support, m v ≠ 0 := fun m hm => by
    have hc : (w - t).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    obtain ⟨z, hzs, hmz⟩ := (mem_varIdeal_iff (insert v s) (w - t)).mp hwt m hc
    rcases Set.mem_insert_iff.mp hzs with rfl | hzs'
    · exact hmz
    · exact absurd (hwt_av m hc z hzs') hmz
  have hwt_eq : w - t = MvPolynomial.X v * u := by
    conv_lhs => rw [(w - t).as_sum]
    simp only [u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hpos : m v ≠ 0 := hmv_pos m hm
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e ((w - t).coeff m))
      (Finsupp.ext fun z => ?_)
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hz : v = z
    · subst hz; simp; omega
    · simp [hz]
  have hu : AvoidsVars s u := by
    refine avoidsVars_sum _ _ fun m hm m' hm' z hz => ?_
    rw [MvPolynomial.coeff_monomial] at hm'
    split_ifs at hm' with heq
    · have hc : (w - t).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      have hzv : z ≠ v := fun h => hv (h ▸ hz)
      rw [← heq, Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hzv), Nat.sub_zero]
      exact hwt_av m hc z hz
    · exact absurd rfl hm'
  refine ⟨t, u, ht, hu, ?_⟩
  have heq : g - (t + MvPolynomial.X v * u) = g - w := by
    rw [← hwt_eq]; ring
  rwa [heq]

/-- Uniqueness of the decomposition `t + X v * u` modulo `varIdeal K s`. -/
private lemma eq_zero_of_avoidsVars_insert_mem {K : Type u} [Field K] {ι : Type}
    {s : Set ι} {v : ι} (hv : v ∉ s) {t u : MvPolynomial ι K}
    (ht : AvoidsVars (insert v s) t) (hu : AvoidsVars s u)
    (hmem : t + MvPolynomial.X v * u ∈ varIdeal K s) : t = 0 ∧ u = 0 := by
  classical
  have hav : AvoidsVars s (t + MvPolynomial.X v * u) :=
    avoidsVars_add (avoidsVars_mono (Set.subset_insert v s) ht) (avoidsVars_X_mul hv hu)
  have hsum0 : t + MvPolynomial.X v * u = 0 := eq_zero_of_avoidsVars_of_mem hav hmem
  have ht0 : t = 0 := by
    ext m
    rw [MvPolynomial.coeff_zero]
    by_contra htc
    have hmv0 : m v = 0 := ht m htc v (Set.mem_insert v s)
    have hxu0 : (MvPolynomial.X v * u).coeff m = 0 := by
      rw [MvPolynomial.X, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpv : p.1 v + p.2 v = 0 := by
        have hpm : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← Finsupp.add_apply, hpm, hmv0]
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h1
      · exfalso; rw [← h1, Finsupp.single_eq_same] at hpv; omega
      · exact zero_mul _
    have h0 : (t + MvPolynomial.X v * u).coeff m = 0 := by
      rw [hsum0, MvPolynomial.coeff_zero]
    rw [MvPolynomial.coeff_add, hxu0, add_zero] at h0
    exact htc h0
  refine ⟨ht0, ?_⟩
  rw [ht0, zero_add] at hsum0
  ext m
  rw [MvPolynomial.coeff_zero, ← MvPolynomial.coeff_X_mul, hsum0, MvPolynomial.coeff_zero]

/-- The unique `K`-linear map `MvPolynomial ι K →ₗ[K] M` sending `monomial m α` to `α • φ m`. -/
private noncomputable def monomialLift {K : Type u} [Field K] {ι : Type}
    {M : Type*} [AddCommGroup M] [Module K M] (φ : (ι →₀ ℕ) → M) :
    MvPolynomial ι K →ₗ[K] M where
  toFun f := ∑ m ∈ f.support, f.coeff m • φ m
  map_add' f₁ f₂ := by
    classical
    let U : Finset (ι →₀ ℕ) := f₁.support ∪ f₂.support
    have hsub : ∀ (g : MvPolynomial ι K), g.support ⊆ U →
        ∑ m ∈ g.support, g.coeff m • φ m = ∑ m ∈ U, g.coeff m • φ m := fun g hg =>
      Finset.sum_subset hg fun m _ hm => by
        have hc : g.coeff m = 0 := by
          by_contra h; exact hm (MvPolynomial.mem_support_iff.mpr h)
        rw [hc, zero_smul]
    have h12 : (f₁ + f₂).support ⊆ U := fun m hm => by
      have hc : (f₁ + f₂).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_add] at hc
      by_cases h1 : f₁.coeff m = 0
      · rw [h1, zero_add] at hc
        exact Finset.mem_union_right _ (MvPolynomial.mem_support_iff.mpr hc)
      · exact Finset.mem_union_left _ (MvPolynomial.mem_support_iff.mpr h1)
    rw [hsub (f₁ + f₂) h12, hsub f₁ Finset.subset_union_left, hsub f₂ Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_add, add_smul]
  map_smul' c f := by
    classical
    dsimp only [RingHom.id_apply]
    have hsub : (c • f).support ⊆ f.support := fun m hm => by
      have hc : (c • f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_smul, smul_eq_mul] at hc
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
    rw [Finset.sum_subset hsub fun m _ hm => by
        have hc : (c • f).coeff m = 0 := by
          by_contra h; exact hm (MvPolynomial.mem_support_iff.mpr h)
        rw [hc, zero_smul],
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma monomialLift_monomial {K : Type u} [Field K] {ι : Type}
    {M : Type*} [AddCommGroup M] [Module K M] (φ : (ι →₀ ℕ) → M) (m : ι →₀ ℕ) (α : K) :
    monomialLift φ (MvPolynomial.monomial m α) = α • φ m := by
  classical
  change (∑ m' ∈ (MvPolynomial.monomial m α).support,
    (MvPolynomial.monomial m α).coeff m' • φ m') = α • φ m
  have hsub : (MvPolynomial.monomial m α).support ⊆ {m} := fun m' hm' => by
    have hc := MvPolynomial.mem_support_iff.mp hm'
    rw [MvPolynomial.coeff_monomial] at hc
    by_cases he : m = m'
    · exact Finset.mem_singleton.mpr he.symm
    · simp [he] at hc
  rw [Finset.sum_subset hsub fun m' _ hm' => by
      have hc : (MvPolynomial.monomial m α).coeff m' = 0 := by
        by_contra h; exact hm' (MvPolynomial.mem_support_iff.mpr h)
      rw [hc, zero_smul],
    Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

/-- The standard generating set of the homogeneous quadratic binomial counterexample chain `I_n`
inside `MvPolynomial (Fin c × Fin n) K`: letting `x_a = X_{(0, a)}` and `y_a = X_{(1, a)}` for
`c >= 2`, we include all `x_a x_b`, all `y_a x_a`, and all `y_b (x_a - x_d)` with `b != a` and
`b != d`. -/
private def binomGenSet (K : Type u) [Field K] (c n : ℕ) :
    Set (MvPolynomial (Fin c × Fin n) K) :=
  {g | ∃ r₀ r₁ : Fin c, r₀.val = 0 ∧ r₁.val = 1 ∧
    ((∃ a b : Fin n, g = MvPolynomial.X (r₀, a) * MvPolynomial.X (r₀, b)) ∨
     (∃ a : Fin n, g = MvPolynomial.X (r₁, a) * MvPolynomial.X (r₀, a)) ∨
     (∃ b a d : Fin n, b ≠ a ∧ b ≠ d ∧
       g = MvPolynomial.X (r₁, b) * (MvPolynomial.X (r₀, a) - MvPolynomial.X (r₀, d))))}

private noncomputable def binomIdeal (K : Type u) [Field K] (c n : ℕ) :
    Ideal (MvPolynomial (Fin c × Fin n) K) :=
  Ideal.span (binomGenSet K c n)

private lemma xx_mem_binom {K : Type u} [Field K] {c n : ℕ} {r₀ r₁ : Fin c}
    (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (a b : Fin n) :
    (MvPolynomial.X (r₀, a) * MvPolynomial.X (r₀, b) : MvPolynomial (Fin c × Fin n) K) ∈
      binomIdeal K c n :=
  Ideal.subset_span ⟨r₀, r₁, hr₀, hr₁, Or.inl ⟨a, b, rfl⟩⟩

private lemma yx_mem_binom {K : Type u} [Field K] {c n : ℕ} {r₀ r₁ : Fin c}
    (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (a : Fin n) :
    (MvPolynomial.X (r₁, a) * MvPolynomial.X (r₀, a) : MvPolynomial (Fin c × Fin n) K) ∈
      binomIdeal K c n :=
  Ideal.subset_span ⟨r₀, r₁, hr₀, hr₁, Or.inr (Or.inl ⟨a, rfl⟩)⟩

private lemma yx_sub_mem_binom {K : Type u} [Field K] {c n : ℕ} {r₀ r₁ : Fin c}
    (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) {b a d : Fin n} (hba : b ≠ a) (hbd : b ≠ d) :
    (MvPolynomial.X (r₁, b) * (MvPolynomial.X (r₀, a) - MvPolynomial.X (r₀, d)) :
      MvPolynomial (Fin c × Fin n) K) ∈ binomIdeal K c n :=
  Ideal.subset_span ⟨r₀, r₁, hr₀, hr₁, Or.inr (Or.inr ⟨b, a, d, hba, hbd, rfl⟩)⟩

/-- Cross-annihilation identity: for distinct `b₁ ≠ b₂`, every product `y_{b₁} y_{b₂} x_d` lies in
`binomIdeal K c n`. -/
private lemma yyx_mem_binom {K : Type u} [Field K] {c n : ℕ} {r₀ r₁ : Fin c}
    (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂) (d : Fin n) :
    (MvPolynomial.X (r₁, b₁) * (MvPolynomial.X (r₁, b₂) * MvPolynomial.X (r₀, d)) :
      MvPolynomial (Fin c × Fin n) K) ∈ binomIdeal K c n := by
  by_cases hd2 : d = b₂
  · rw [hd2]; exact Ideal.mul_mem_left _ _ (yx_mem_binom hr₀ hr₁ b₂)
  · by_cases hd1 : d = b₁
    · rw [hd1]
      have hcomm : (MvPolynomial.X (r₁, b₁) * (MvPolynomial.X (r₁, b₂) * MvPolynomial.X (r₀, b₁)) :
          MvPolynomial (Fin c × Fin n) K) =
          MvPolynomial.X (r₁, b₂) * (MvPolynomial.X (r₁, b₁) * MvPolynomial.X (r₀, b₁)) := by ring
      rw [hcomm]; exact Ideal.mul_mem_left _ _ (yx_mem_binom hr₀ hr₁ b₁)
    · have hid : (MvPolynomial.X (r₁, b₁) * (MvPolynomial.X (r₁, b₂) * MvPolynomial.X (r₀, d)) :
          MvPolynomial (Fin c × Fin n) K) =
          MvPolynomial.X (r₁, b₂) *
            (MvPolynomial.X (r₁, b₁) * (MvPolynomial.X (r₀, d) - MvPolynomial.X (r₀, b₂))) +
          MvPolynomial.X (r₁, b₁) * (MvPolynomial.X (r₁, b₂) * MvPolynomial.X (r₀, b₂)) := by ring
      rw [hid]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (yx_sub_mem_binom hr₀ hr₁ (Ne.symm hd1) hb))
        (Ideal.mul_mem_left _ _ (yx_mem_binom hr₀ hr₁ b₂))

/-- For any `b : Fin n` when `2 ≤ n`, choose a distinct column index `otherCol hn b ≠ b`. -/
private def otherCol {n : ℕ} (hn : 2 ≤ n) (b : Fin n) : Fin n :=
  if b.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private lemma otherCol_ne {n : ℕ} (hn : 2 ≤ n) (b : Fin n) : otherCol hn b ≠ b := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [otherCol] at hv
  by_cases hb0 : b.val = 0 <;> simp_all

/-- Every generator of `binomIdeal K c n` lies in the row-0 variable ideal. -/
private lemma binomIdeal_le_row0 {K : Type u} [Field K] {c n : ℕ} :
    binomIdeal K c n ≤ varIdeal K {idx : Fin c × Fin n | idx.1.val = 0} := by
  rw [binomIdeal, Ideal.span_le]
  rintro _ ⟨r₀, r₁, hr₀, _, h⟩
  have hx : ∀ a : Fin n, (MvPolynomial.X (r₀, a) : MvPolynomial (Fin c × Fin n) K) ∈
      varIdeal K {idx : Fin c × Fin n | idx.1.val = 0} :=
    fun a => Ideal.subset_span ⟨(r₀, a), hr₀, rfl⟩
  rcases h with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, a, d, _, _, rfl⟩
  · exact Ideal.mul_mem_right _ _ (hx a)
  · exact Ideal.mul_mem_left _ _ (hx a)
  · exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (hx a) (hx d))

/-- Canonical normal form modulo `binomIdeal K c n` for any element `f` of the row-0 ideal when
`2 ≤ n`: `f` is congruent to `∑ a, t a * x_a + ∑ b, (y_b * u b) * x_{other b}` with each `t a`
avoiding rows `0, 1` and each `u b` avoiding row `0` and `row 1 \ {b}`. -/
private lemma row0_decomp_mod_binom {K : Type u} [Field K] {c n : ℕ} (r₀ r₁ : Fin c)
    (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hn : 2 ≤ n)
    (f : MvPolynomial (Fin c × Fin n) K)
    (hf : f ∈ varIdeal K {idx : Fin c × Fin n | idx.1.val = 0}) :
    let s01 : Set (Fin c × Fin n) := {idx | idx.1 = r₀ ∨ idx.1 = r₁}
    let sP : Fin n → Set (Fin c × Fin n) := fun b =>
      {idx | idx.1 = r₀ ∨ (idx.1 = r₁ ∧ idx.2 ≠ b)}
    ∃ (t u : Fin n → MvPolynomial (Fin c × Fin n) K),
      (∀ a, AvoidsVars s01 (t a)) ∧ (∀ b, AvoidsVars (sP b) (u b)) ∧
      Ideal.Quotient.mk (binomIdeal K c n) f =
        ∑ a : Fin n, Ideal.Quotient.mk (binomIdeal K c n) (t a * MvPolynomial.X (r₀, a)) +
        ∑ b : Fin n, Ideal.Quotient.mk (binomIdeal K c n)
          (MvPolynomial.X (r₁, b) * u b * MvPolynomial.X (r₀, otherCol hn b)) := by
  classical
  intro s01 sP
  let R := MvPolynomial (Fin c × Fin n) K
  let In := binomIdeal K c n
  have hr₀₁ : r₀ ≠ r₁ := fun h => by have := congrArg Fin.val h; omega
  have hsingle : ∀ (m : (Fin c × Fin n) →₀ ℕ) (α : K),
      (∃ a : Fin n, m (r₀, a) ≠ 0) →
      ∃ (t u : Fin n → R),
        (∀ a, AvoidsVars s01 (t a)) ∧ (∀ b, AvoidsVars (sP b) (u b)) ∧
        Ideal.Quotient.mk In (MvPolynomial.monomial m α) =
          ∑ a : Fin n, Ideal.Quotient.mk In (t a * MvPolynomial.X (r₀, a)) +
          ∑ b : Fin n, Ideal.Quotient.mk In
            (MvPolynomial.X (r₁, b) * u b * MvPolynomial.X (r₀, otherCol hn b)) := by
    intro m α ⟨a, ha⟩
    by_cases h2 : 2 ≤ m (r₀, a)
    · refine ⟨0, 0, fun _ => avoidsVars_zero _, fun _ => avoidsVars_zero _, ?_⟩
      simp only [Pi.zero_apply, zero_mul, mul_zero, map_zero, Finset.sum_const_zero, add_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      let m' := m - Finsupp.single (r₀, a) 2
      have hfac : (MvPolynomial.monomial m α : R) =
          MvPolynomial.monomial m' α * (MvPolynomial.X (r₀, a) * MvPolynomial.X (r₀, a)) := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        refine congrArg (fun e => MvPolynomial.monomial e α) (Finsupp.ext fun idx => ?_)
        simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hi : (r₀, a) = idx
        · subst hi; simp; omega
        · simp [hi]
      rw [hfac]; exact Ideal.mul_mem_left _ _ (xx_mem_binom hr₀ hr₁ a a)
    · by_cases hoth0 : ∃ a' : Fin n, a' ≠ a ∧ m (r₀, a') ≠ 0
      · obtain ⟨a', ha'ne, ha'⟩ := hoth0
        refine ⟨0, 0, fun _ => avoidsVars_zero _, fun _ => avoidsVars_zero _, ?_⟩
        simp only [Pi.zero_apply, zero_mul, mul_zero, map_zero, Finset.sum_const_zero, add_zero]
        rw [Ideal.Quotient.eq_zero_iff_mem]
        let m' := m - Finsupp.single (r₀, a) 1 - Finsupp.single (r₀, a') 1
        have hne_idx : (r₀, a) ≠ (r₀, a') := fun h => ha'ne (Prod.mk.inj h).2.symm
        have hfac : (MvPolynomial.monomial m α : R) =
            MvPolynomial.monomial m' α * (MvPolynomial.X (r₀, a) * MvPolynomial.X (r₀, a')) := by
          simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
          refine congrArg (fun e => MvPolynomial.monomial e α) (Finsupp.ext fun idx => ?_)
          simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h1 : (r₀, a) = idx
          · have h2' : (r₀, a') ≠ idx := fun h => hne_idx (h1.trans h.symm)
            simp only [h1, h2', ↓reduceIte]; subst h1; omega
          · by_cases h2' : (r₀, a') = idx
            · simp only [h1, h2', ↓reduceIte]; subst h2'; omega
            · simp only [h1, h2', ↓reduceIte]; omega
        rw [hfac]; exact Ideal.mul_mem_left _ _ (xx_mem_binom hr₀ hr₁ a a')
      · -- Exactly `m (r₀, a) = 1` and `m (r₀, a') = 0` for all `a' ≠ a`.
        have hma1 : m (r₀, a) = 1 := by omega
        have hma' : ∀ a' : Fin n, a' ≠ a → m (r₀, a') = 0 := fun a' hne => by
          by_contra hc; exact hoth0 ⟨a', hne, hc⟩
        let m₁ := m - Finsupp.single (r₀, a) 1
        have hm₁_r0 : ∀ a' : Fin n, m₁ (r₀, a') = 0 := fun a' => by
          simp only [m₁, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases he : a = a'
          · subst he; simp [hma1]
          · have hne : (r₀, a) ≠ (r₀, a') := fun h => he (Prod.mk.inj h).2
            simp [hne, hma' a' (Ne.symm he)]
        have hm_eq1 : (MvPolynomial.monomial m α : R) =
            MvPolynomial.monomial m₁ α * MvPolynomial.X (r₀, a) := by
          simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
          refine congrArg (fun e => MvPolynomial.monomial e α) (Finsupp.ext fun idx => ?_)
          simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hi : (r₀, a) = idx
          · subst hi; simp [hma1]
          · simp [hi]
        by_cases hrow1 : ∃ b : Fin n, m₁ (r₁, b) ≠ 0
        · obtain ⟨b, hb⟩ := hrow1
          by_cases hoth1 : ∃ b' : Fin n, b' ≠ b ∧ m₁ (r₁, b') ≠ 0
          · obtain ⟨b', hb'ne, hb'⟩ := hoth1
            refine ⟨0, 0, fun _ => avoidsVars_zero _, fun _ => avoidsVars_zero _, ?_⟩
            simp only [Pi.zero_apply, zero_mul, mul_zero, map_zero, Finset.sum_const_zero, add_zero]
            rw [hm_eq1, Ideal.Quotient.eq_zero_iff_mem]
            let m₂ := m₁ - Finsupp.single (r₁, b) 1 - Finsupp.single (r₁, b') 1
            have hne_b : (r₁, b) ≠ (r₁, b') := fun h => hb'ne (Prod.mk.inj h).2.symm
            have hfac : (MvPolynomial.monomial m₁ α * MvPolynomial.X (r₀, a) : R) =
                MvPolynomial.monomial m₂ α *
                  (MvPolynomial.X (r₁, b') *
                    (MvPolynomial.X (r₁, b) * MvPolynomial.X (r₀, a))) := by
              simp only [MvPolynomial.X]
              repeat (rw [MvPolynomial.monomial_mul])
              simp only [mul_one]
              refine congrArg (fun e => MvPolynomial.monomial e α) (Finsupp.ext fun idx => ?_)
              simp only [m₂, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases h1 : (r₁, b) = idx
              · have h2' : (r₁, b') ≠ idx := fun h => hne_b (h1.trans h.symm)
                simp only [h1, h2', ↓reduceIte]; subst h1; omega
              · by_cases h2' : (r₁, b') = idx
                · simp only [h1, h2', ↓reduceIte]; subst h2'; omega
                · simp only [h1, h2', ↓reduceIte]; omega
            rw [hfac]; exact Ideal.mul_mem_left _ _ (yyx_mem_binom hr₀ hr₁ hb'ne a)
          · -- Unique `b` in row 1 with `m₁ (r₁, b) ≥ 1`.
            let m₂ := m₁ - Finsupp.single (r₁, b) 1
            have hm₁_eq : (MvPolynomial.monomial m₁ α : R) =
                MvPolynomial.X (r₁, b) * MvPolynomial.monomial m₂ α := by
              simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
              refine congrArg (fun e => MvPolynomial.monomial e α) (Finsupp.ext fun idx => ?_)
              simp only [m₂, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hi : (r₁, b) = idx
              · subst hi; simp; omega
              · simp [hi]
            by_cases hba : b = a
            · refine ⟨0, 0, fun _ => avoidsVars_zero _, fun _ => avoidsVars_zero _, ?_⟩
              simp only [Pi.zero_apply, zero_mul, mul_zero, map_zero, Finset.sum_const_zero,
                add_zero]
              rw [hm_eq1, hm₁_eq, hba, Ideal.Quotient.eq_zero_iff_mem]
              have hcomm : (MvPolynomial.X (r₁, a) * MvPolynomial.monomial m₂ α *
                  MvPolynomial.X (r₀, a) : R) =
                  MvPolynomial.monomial m₂ α *
                    (MvPolynomial.X (r₁, a) * MvPolynomial.X (r₀, a)) := by ring
              rw [hcomm]; exact Ideal.mul_mem_left _ _ (yx_mem_binom hr₀ hr₁ a)
            · refine ⟨0, fun b' => if b' = b then MvPolynomial.monomial m₂ α else 0,
                fun _ => avoidsVars_zero _, fun b' => ?_, ?_⟩
              · dsimp only; split_ifs with he
                · subst he
                  intro m' hm' idx hidx
                  rw [MvPolynomial.coeff_monomial] at hm'
                  split_ifs at hm' with hmeq
                  · rw [← hmeq]
                    rcases hidx with h0 | ⟨h1, h2'⟩
                    · have hne : (r₁, b') ≠ idx := fun h =>
                        hr₀₁ (h0.symm.trans (Prod.mk.inj h).1.symm)
                      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hne, Nat.sub_zero]
                      rcases idx with ⟨rc, jc⟩; dsimp only at h0; rw [h0]; exact hm₁_r0 jc
                    · rcases idx with ⟨rc, jc⟩; dsimp only at h1 h2'; rw [h1]
                      have hne : (r₁, b') ≠ (r₁, jc) := fun h => h2' (Prod.mk.inj h).2.symm
                      rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hne, Nat.sub_zero]
                      by_contra hc; exact hoth1 ⟨jc, h2', hc⟩
                  · exact absurd rfl hm'
                · exact avoidsVars_zero _
              · simp only [Pi.zero_apply, zero_mul, map_zero, Finset.sum_const_zero, zero_add]
                rw [Finset.sum_eq_single b
                  (fun b' _ hne => by simp [hne])
                  (fun h => absurd (Finset.mem_univ b) h)]
                simp only [↓reduceIte, hm_eq1, hm₁_eq, Ideal.Quotient.eq]
                have hdiff : (MvPolynomial.X (r₁, b) * MvPolynomial.monomial m₂ α *
                    MvPolynomial.X (r₀, a) -
                    MvPolynomial.X (r₁, b) * MvPolynomial.monomial m₂ α *
                      MvPolynomial.X (r₀, otherCol hn b) : R) =
                    MvPolynomial.monomial m₂ α *
                      (MvPolynomial.X (r₁, b) *
                        (MvPolynomial.X (r₀, a) - MvPolynomial.X (r₀, otherCol hn b))) := by ring
                rw [hdiff]
                exact Ideal.mul_mem_left _ _
                  (yx_sub_mem_binom hr₀ hr₁ hba (Ne.symm (otherCol_ne hn b)))
        · -- `m₁` has degree 0 in both row 0 and row 1!
          refine ⟨fun a' => if a' = a then MvPolynomial.monomial m₁ α else 0, 0,
            fun a' => ?_, fun _ => avoidsVars_zero _, ?_⟩
          · dsimp only; split_ifs with he
            · intro m' hm' idx hidx
              rw [MvPolynomial.coeff_monomial] at hm'
              split_ifs at hm' with hmeq
              · rw [← hmeq]
                rcases idx with ⟨rc, jc⟩
                rcases hidx with h0 | h1
                · dsimp only at h0; rw [h0]; exact hm₁_r0 jc
                · dsimp only at h1; rw [h1]
                  by_contra hc; exact hrow1 ⟨jc, hc⟩
              · exact absurd rfl hm'
            · exact avoidsVars_zero _
          · simp only [Pi.zero_apply, mul_zero, zero_mul, map_zero, Finset.sum_const_zero, add_zero]
            rw [Finset.sum_eq_single a
              (fun a' _ hne => by simp [hne])
              (fun h => absurd (Finset.mem_univ a) h)]
            simp only [↓reduceIte, hm_eq1]
  -- Sum over `m ∈ f.support`.
  classical
  have hsupp : ∀ m ∈ f.support, ∃ a : Fin n, m (r₀, a) ≠ 0 := fun m hm => by
    have hc : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    obtain ⟨⟨rc, a⟩, hrc, hma⟩ := (mem_varIdeal_iff _ f).mp hf m hc
    have hreq : rc = r₀ := Fin.ext (hrc.trans hr₀.symm)
    exact ⟨a, hreq ▸ hma⟩
  choose tm um htm hum heqm using fun m (hm : m ∈ f.support) => hsingle m (f.coeff m) (hsupp m hm)
  refine ⟨fun a => ∑ m ∈ f.support.attach, tm m.1 m.2 a,
    fun b => ∑ m ∈ f.support.attach, um m.1 m.2 b,
    fun a => avoidsVars_sum _ _ fun m _ => htm m.1 m.2 a,
    fun b => avoidsVars_sum _ _ fun m _ => hum m.1 m.2 b, ?_⟩
  have hflhs : Ideal.Quotient.mk In f =
      ∑ m ∈ f.support.attach,
        Ideal.Quotient.mk In (MvPolynomial.monomial m.1 (f.coeff m.1)) := by
    rw [Finset.sum_attach f.support fun m =>
      Ideal.Quotient.mk In (MvPolynomial.monomial m (f.coeff m)), ← map_sum, ← f.as_sum]
  rw [hflhs, Finset.sum_congr rfl fun m _ => heqm m.1 m.2, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul, map_sum]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum, Finset.sum_mul, map_sum]

/-- Build the canonical `R`-linear map `ι : M_n →ₗ[R] ∀ b : Fin n, P_b` for `c ≥ 2`, `n ≥ 1`,
characterised on the generators `mkM a = ⟨mk In (X (r₀, a)), _⟩` by
`ι (mkM a) b = if b = a then 0 else 1`. -/
private lemma exists_iotaMap {K : Type u} [Field K] {c n : ℕ} (r₀ r₁ : Fin c)
    (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) :
    let R := MvPolynomial (Fin c × Fin n) K
    let s0 : Set (Fin c × Fin n) := {idx | idx.1.val = 0}
    let sP : Fin n → Set (Fin c × Fin n) := fun b =>
      {idx | idx.1 = r₀ ∨ (idx.1 = r₁ ∧ idx.2 ≠ b)}
    let qproj : (R ⧸ binomIdeal K c n) →ₗ[R] (R ⧸ varIdeal K s0) :=
      Submodule.factor binomIdeal_le_row0
    ∃ ι : ↥(LinearMap.ker qproj) →ₗ[R] (∀ b : Fin n, R ⧸ varIdeal K (sP b)),
      ∀ a b : Fin n, ι ⟨Ideal.Quotient.mk (binomIdeal K c n) (MvPolynomial.X (r₀, a)),
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(r₀, a), hr₀, rfl⟩)⟩ b =
          if b = a then 0 else 1 := by
  classical
  intro R s0 sP qproj
  let JP : Fin n → Ideal R := fun b => varIdeal K (sP b)
  let Pmod : Fin n → Type u := fun b => R ⧸ JP b
  let d0 : ((Fin c × Fin n) →₀ ℕ) → ℕ := fun m => ∑ a : Fin n, m (r₀, a)
  let φMon : ((Fin c × Fin n) →₀ ℕ) → (∀ b : Fin n, Pmod b) := fun m =>
    if d0 m = 1 then fun b =>
      ∑ a : Fin n, if m (r₀, a) = 1 ∧ b ≠ a then
        Ideal.Quotient.mk (JP b) (MvPolynomial.monomial (m - Finsupp.single (r₀, a) 1) 1)
      else 0
    else 0
  let Φ₀ : R →ₗ[K] (∀ b : Fin n, Pmod b) := monomialLift φMon
  have hΦ_mon : ∀ (m : (Fin c × Fin n) →₀ ℕ) (α : K),
      Φ₀ (MvPolynomial.monomial m α) = α • φMon m := monomialLift_monomial φMon
  have hx_in_JP : ∀ (b a : Fin n), (MvPolynomial.X (r₀, a) : R) ∈ JP b :=
    fun b a => Ideal.subset_span ⟨(r₀, a), Or.inl rfl, rfl⟩
  have hy_in_JP : ∀ {b b' : Fin n}, b' ≠ b → (MvPolynomial.X (r₁, b') : R) ∈ JP b :=
    fun hb => Ideal.subset_span ⟨(r₁, _), Or.inr ⟨rfl, hb⟩, rfl⟩
  -- Key step: `φMon (Finsupp.single idx 1 + m) = X idx • φMon m` whenever `1 ≤ d0 m`.
  have hφ_step : ∀ (idx : Fin c × Fin n) (m : (Fin c × Fin n) →₀ ℕ), 1 ≤ d0 m →
      φMon (Finsupp.single idx 1 + m) = (MvPolynomial.X idx : R) • φMon m := by
    intro idx m hdm
    by_cases hidx : idx.1 = r₀
    · rcases idx with ⟨rc, a₀⟩; dsimp only at hidx; rw [hidx]
      have hd_add : d0 (Finsupp.single (r₀, a₀) 1 + m) = d0 m + 1 := by
        simp only [d0, Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
        have hs1 : (∑ a : Fin n, if (r₀, a₀) = (r₀, a) then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single a₀ (fun a _ h => if_neg fun e => h (Prod.mk.inj e).2.symm)
            (fun h => absurd (Finset.mem_univ a₀) h), if_pos rfl]
        omega
      have hne1 : d0 (Finsupp.single (r₀, a₀) 1 + m) ≠ 1 := by omega
      funext b
      simp only [φMon, hne1, ↓reduceIte, Pi.zero_apply, Pi.smul_apply]
      split_ifs with hd1
      · rw [Finset.smul_sum]
        refine (Finset.sum_eq_zero fun a _ => ?_).symm
        split_ifs
        · change Ideal.Quotient.mk (JP b) (MvPolynomial.X (r₀, a₀) * _) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right _ _ (hx_in_JP b a₀)
        · exact smul_zero _
      · exact (smul_zero _).symm
    · have hne_r0 : ∀ a : Fin n, idx ≠ (r₀, a) := fun a h => hidx (congrArg Prod.fst h)
      have hd_eq : d0 (Finsupp.single idx 1 + m) = d0 m := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (hne_r0 a), zero_add]
      funext b
      simp only [φMon, hd_eq, Pi.smul_apply]
      split_ifs with hd1
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (hne_r0 a), zero_add]
        split_ifs with hcond
        · change Ideal.Quotient.mk (JP b) _ =
            Ideal.Quotient.mk (JP b)
              (MvPolynomial.X idx * MvPolynomial.monomial (m - Finsupp.single (r₀, a) 1) 1)
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          refine congrArg (Ideal.Quotient.mk (JP b))
            (congrArg (fun e => MvPolynomial.monomial e (1 : K)) (Finsupp.ext fun z => ?_))
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hz : (r₀, a) = z
          · have hiz : idx ≠ z := hz ▸ hne_r0 a
            subst hz; simp only [hiz, ↓reduceIte]; have := hcond.1; omega
          · simp only [hz, ↓reduceIte]; omega
        · exact (smul_zero _).symm
      · exact (smul_zero _).symm
  -- Extend to `Φ₀ (m₁ * m₂) = m₁ • Φ₀ m₂` by induction on `m₁` for `1 ≤ d0 m₂`.
  have hφ_add : ∀ (m₁ m₂ : (Fin c × Fin n) →₀ ℕ), 1 ≤ d0 m₂ →
      φMon (m₁ + m₂) = (MvPolynomial.monomial m₁ (1 : K) : R) • φMon m₂ := by
    intro m₁
    refine Finsupp.induction m₁ ?_ ?_
    · intro m₂ _
      have h1 : (MvPolynomial.monomial 0 (1 : K) : R) = 1 := rfl
      rw [zero_add, h1, one_smul]
    · intro idx k m₁ _ _ ih m₂ hdm₂
      have hind : ∀ t : ℕ,
          φMon (Finsupp.single idx t + (m₁ + m₂)) =
            (MvPolynomial.monomial (Finsupp.single idx t) (1 : K) : R) • φMon (m₁ + m₂) := by
        intro t
        induction t with
        | zero =>
          have h1 : (MvPolynomial.monomial 0 (1 : K) : R) = 1 := rfl
          rw [Finsupp.single_zero, zero_add, h1, one_smul]
        | succ t iht =>
          have hdm' : 1 ≤ d0 (Finsupp.single idx t + (m₁ + m₂)) := by
            refine le_trans hdm₂ (Finset.sum_le_sum fun a _ => ?_)
            simp only [Finsupp.add_apply]; omega
          have hsp : Finsupp.single idx (t + 1) + (m₁ + m₂) =
              Finsupp.single idx 1 + (Finsupp.single idx t + (m₁ + m₂)) := by
            rw [Finsupp.single_add, add_comm (Finsupp.single idx t), add_assoc]
          rw [hsp, hφ_step idx _ hdm', iht, smul_smul, MvPolynomial.X, MvPolynomial.monomial_mul,
            one_mul, ← Finsupp.single_add, Nat.add_comm 1 t]
      rw [add_assoc, hind k, ih m₂ hdm₂, smul_smul, MvPolynomial.monomial_mul, one_mul]
  -- Hence `Φ₀ (f * g) = f • Φ₀ g` for every `f : R` and `g ∈ varIdeal K s0`.
  have hΦ_mul : ∀ (f g : R), g ∈ varIdeal K s0 → Φ₀ (f * g) = f • Φ₀ g := by
    intro f g hg
    have hsupp : ∀ m₂ ∈ g.support, 1 ≤ d0 m₂ := fun m₂ hm₂ => by
      have hc : g.coeff m₂ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₂
      obtain ⟨⟨rc, a⟩, hrc, hma⟩ := (mem_varIdeal_iff s0 g).mp hg m₂ hc
      have hreq : rc = r₀ := Fin.ext (hrc.trans hr₀.symm)
      have hpos : 1 ≤ m₂ (r₀, a) := by have := hreq ▸ hma; omega
      exact le_trans hpos (Finset.single_le_sum (f := fun a' : Fin n => m₂ (r₀, a'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    have hlhs : Φ₀ (f * g) = ∑ m₁ ∈ f.support, ∑ m₂ ∈ g.support,
        Φ₀ (MvPolynomial.monomial m₁ (f.coeff m₁) *
          MvPolynomial.monomial m₂ (g.coeff m₂)) := by
      conv_lhs =>
        rw [← MvPolynomial.support_sum_monomial_coeff f,
          ← MvPolynomial.support_sum_monomial_coeff g]
      rw [Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun m₁ _ => by rw [Finset.mul_sum, map_sum]
    have hrhs : f • Φ₀ g = ∑ m₁ ∈ f.support, ∑ m₂ ∈ g.support,
        MvPolynomial.monomial m₁ (f.coeff m₁) •
          Φ₀ (MvPolynomial.monomial m₂ (g.coeff m₂)) := by
      conv_lhs =>
        rw [← MvPolynomial.support_sum_monomial_coeff f,
          ← MvPolynomial.support_sum_monomial_coeff g]
      simp only [map_sum, funext_iff, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
      exact fun _ => (Finset.sum_congr rfl fun _ _ => Finset.sum_smul).trans Finset.sum_comm
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
    rw [MvPolynomial.monomial_mul, hΦ_mon, hΦ_mon, hφ_add m₁ m₂ (hsupp m₂ hm₂)]
    have hsm : (MvPolynomial.monomial m₁ (f.coeff m₁) : R) =
        f.coeff m₁ • MvPolynomial.monomial m₁ (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, smul_assoc, mul_smul]
    exact congrArg (fun x : ∀ b : Fin n, Pmod b => f.coeff m₁ • x)
      (smul_comm (g.coeff m₂) (MvPolynomial.monomial m₁ (1 : K)) (φMon m₂))
  -- Evaluate `Φ₀ (X (r₀, a))`.
  have hΦ_x : ∀ (a b : Fin n), Φ₀ (MvPolynomial.X (r₀, a)) b = if b = a then 0 else 1 := by
    intro a b
    rw [MvPolynomial.X, hΦ_mon, one_smul]
    have hd1 : d0 (Finsupp.single (r₀, a) 1) = 1 := by
      simp only [d0, Finsupp.single_apply]
      rw [Finset.sum_eq_single a (fun a' _ h => if_neg fun e => h (Prod.mk.inj e).2.symm)
        (fun h => absurd (Finset.mem_univ a) h), if_pos rfl]
    simp only [φMon, hd1, ↓reduceIte]
    rw [Finset.sum_eq_single a
      (fun a' _ hne => by
        have h0 : (Finsupp.single (r₀, a) 1 : (Fin c × Fin n) →₀ ℕ) (r₀, a') = 0 :=
          (by rw [Finsupp.single_apply]; exact if_neg fun e => hne (Prod.mk.inj e).2.symm)
        simp [h0])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp only [Finsupp.single_eq_same, true_and, tsub_self]
    by_cases hba : b = a
    · simp [hba]
    · rw [if_pos hba, if_neg hba]
      change Ideal.Quotient.mk (JP b) 1 = 1
      exact map_one _
  -- Verify `binomIdeal K c n ≤ ker Φ₀`.
  have hker : ∀ h ∈ binomIdeal K c n, Φ₀ h = 0 := by
    intro h hh
    refine Submodule.span_induction (p := fun x _ => Φ₀ x = 0)
      ?_ (map_zero Φ₀)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun f g hg h0 => by
        change Φ₀ (f * g) = 0
        rw [hΦ_mul f g (binomIdeal_le_row0 hg), h0, smul_zero]) hh
    rintro _ ⟨r₀', r₁', h0', h1', hgen⟩
    have he0 : r₀' = r₀ := Fin.ext (h0'.trans hr₀.symm)
    have he1 : r₁' = r₁ := Fin.ext (h1'.trans hr₁.symm)
    have hx_s0 : ∀ a : Fin n, (MvPolynomial.X (r₀, a) : R) ∈ varIdeal K s0 :=
      fun a => Ideal.subset_span ⟨(r₀, a), hr₀, rfl⟩
    rcases hgen with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, a, d, hba, hbd, rfl⟩ <;> rw [he0]
    · rw [hΦ_mul _ _ (hx_s0 b)]; funext b'
      simp only [Pi.smul_apply, hΦ_x, Pi.zero_apply]
      split_ifs
      · exact smul_zero _
      · change Ideal.Quotient.mk (JP b') (MvPolynomial.X (r₀, a) * 1) = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact hx_in_JP b' a
    · rw [he1, hΦ_mul _ _ (hx_s0 a)]; funext b'
      simp only [Pi.smul_apply, hΦ_x, Pi.zero_apply]
      by_cases hba' : b' = a
      · simp [hba']
      · simp only [hba', ↓reduceIte]
        change Ideal.Quotient.mk (JP b') (MvPolynomial.X (r₁, a) * 1) = 0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact hy_in_JP (Ne.symm hba')
    · rw [he1, hΦ_mul _ _ (Ideal.sub_mem _ (hx_s0 a) (hx_s0 d)), map_sub]; funext b'
      simp only [Pi.smul_apply, Pi.sub_apply, hΦ_x, Pi.zero_apply]
      by_cases hbb' : b' = b
      · subst hbb'; simp [hba, hbd]
      · rw [smul_sub]
        have hkill : ∀ q : Pmod b', (MvPolynomial.X (r₁, b) : R) • q = 0 := fun q =>
          Quotient.inductionOn q fun u => Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mul_mem_right u _ (hy_in_JP (Ne.symm hbb')))
        rw [hkill, hkill, sub_self]
  let liftQ : (R ⧸ binomIdeal K c n) → (∀ b : Fin n, Pmod b) :=
    Quotient.lift Φ₀ fun g₁ g₂ h12 => by
      have hsub : g₁ - g₂ ∈ binomIdeal K c n := Ideal.Quotient.eq.mp (Quotient.sound h12)
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hker _ hsub)
  refine ⟨
    { toFun := fun z => liftQ z.1
      map_add' := fun z₁ z₂ => by
        change liftQ (z₁.1 + z₂.1) = liftQ z₁.1 + liftQ z₂.1
        exact Quotient.inductionOn₂ z₁.1 z₂.1 (fun g₁ g₂ => map_add Φ₀ g₁ g₂)
      map_smul' := fun f z => by
        rcases z with ⟨q, hq⟩
        refine Quotient.inductionOn q (fun g hg => ?_) hq
        have hgs0 : g ∈ varIdeal K s0 := Ideal.Quotient.eq_zero_iff_mem.mp hg
        exact hΦ_mul f g hgs0 },
    fun a b => hΦ_x a b⟩

/-- If `t` avoids rows `0, 1` and `t * ∑ a, X (r₀, a) ∈ binomIdeal K c n` (`1 ≤ n`), `t = 0`. -/
private lemma eq_zero_of_mul_row0_sum_mem {K : Type u} [Field K] {c n : ℕ} (r₀ r₁ : Fin c)
    (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hn : 1 ≤ n)
    {t : MvPolynomial (Fin c × Fin n) K}
    (ht : AvoidsVars {idx : Fin c × Fin n | idx.1 = r₀ ∨ idx.1 = r₁} t)
    (ht_mem : t * ∑ a : Fin n, MvPolynomial.X (r₀, a) ∈ binomIdeal K c n) : t = 0 := by
  classical
  let R := MvPolynomial (Fin c × Fin n) K
  have hr₀₁ : r₀ ≠ r₁ := fun h => by have := congrArg Fin.val h; omega
  let a₀ : Fin n := ⟨0, by omega⟩
  let ψMon : ((Fin c × Fin n) →₀ ℕ) → R := fun m =>
    if (∑ a : Fin n, m (r₀, a)) = 1 ∧ m (r₀, a₀) = 1 ∧ (∑ b : Fin n, m (r₁, b)) = 0 then
      MvPolynomial.monomial (m - Finsupp.single (r₀, a₀) 1) 1
    else 0
  let Ψ : R →ₗ[K] R := monomialLift ψMon
  have hΨ_mon : ∀ m α, Ψ (MvPolynomial.monomial m α) = α • ψMon m := monomialLift_monomial ψMon
  have hΨ_kill : ∀ h ∈ binomIdeal K c n, Ψ h = 0 := by
    suffices hmul : ∀ h ∈ binomIdeal K c n, ∀ f : R, Ψ (f * h) = 0 from
      fun h hh => by simpa only [one_mul] using hmul h hh 1
    intro h hh
    refine Submodule.span_induction (p := fun x _ => ∀ f : R, Ψ (f * x) = 0)
      (fun g hg f => ?_) (fun _ => by simp)
      (fun _ _ _ _ h1 h2 f => by rw [mul_add, map_add, h1 f, h2 f, add_zero])
      (fun r x _ hx f => by change Ψ (f * (r * x)) = 0; rw [← mul_assoc]; exact hx (f * r)) hh
    rcases hg with ⟨r₀', r₁', h0', h1', hgen⟩
    have he0 : r₀' = r₀ := Fin.ext (h0'.trans hr₀.symm)
    have he1 : r₁' = r₁ := Fin.ext (h1'.trans hr₁.symm)
    have hmon2 : ∀ (m : (Fin c × Fin n) →₀ ℕ) (α : K) (a b : Fin n),
        Ψ (MvPolynomial.monomial m α *
          (MvPolynomial.X (r₀, a) * MvPolynomial.X (r₀, b))) = 0 := fun m α a b => by
      simp only [MvPolynomial.X]
      repeat (rw [MvPolynomial.monomial_mul])
      rw [mul_one, mul_one, hΨ_mon]
      have hne1 : (∑ a' : Fin n,
          (m + (Finsupp.single (r₀, a) 1 + Finsupp.single (r₀, b) 1) :
            (Fin c × Fin n) →₀ ℕ) (r₀, a')) ≠ 1 := by
        have hle1 : 1 ≤ ∑ a' : Fin n,
            (Finsupp.single (r₀, a) 1 : (Fin c × Fin n) →₀ ℕ) (r₀, a') := by
          simpa only [Finsupp.single_eq_same] using Finset.single_le_sum
            (f := fun a' : Fin n => (Finsupp.single (r₀, a) 1 : (Fin c × Fin n) →₀ ℕ) (r₀, a'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        have hle2 : 1 ≤ ∑ a' : Fin n,
            (Finsupp.single (r₀, b) 1 : (Fin c × Fin n) →₀ ℕ) (r₀, a') := by
          simpa only [Finsupp.single_eq_same] using Finset.single_le_sum
            (f := fun a' : Fin n => (Finsupp.single (r₀, b) 1 : (Fin c × Fin n) →₀ ℕ) (r₀, a'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        simp only [Finsupp.add_apply, Finset.sum_add_distrib]; omega
      dsimp only [ψMon]; rw [if_neg fun h => hne1 h.1, smul_zero]
    have hmony : ∀ (m : (Fin c × Fin n) →₀ ℕ) (α : K) (b a : Fin n),
        Ψ (MvPolynomial.monomial m α *
          (MvPolynomial.X (r₁, b) * MvPolynomial.X (r₀, a))) = 0 := fun m α b a => by
      simp only [MvPolynomial.X]
      repeat (rw [MvPolynomial.monomial_mul])
      rw [mul_one, mul_one, hΨ_mon]
      have hne0 : (∑ b' : Fin n,
          (m + (Finsupp.single (r₁, b) 1 + Finsupp.single (r₀, a) 1) :
            (Fin c × Fin n) →₀ ℕ) (r₁, b')) ≠ 0 := by
        have hle : 1 ≤ ∑ b' : Fin n,
            (Finsupp.single (r₁, b) 1 : (Fin c × Fin n) →₀ ℕ) (r₁, b') := by
          simpa only [Finsupp.single_eq_same] using Finset.single_le_sum
            (f := fun b' : Fin n => (Finsupp.single (r₁, b) 1 : (Fin c × Fin n) →₀ ℕ) (r₁, b'))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        simp only [Finsupp.add_apply, Finset.sum_add_distrib]; omega
      dsimp only [ψMon]; rw [if_neg fun h => hne0 h.2.2, smul_zero]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases hgen with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, a, d, _, _, rfl⟩
    · rw [he0]; exact hmon2 m (f.coeff m) a b
    · rw [he0, he1]; exact hmony m (f.coeff m) a a
    · rw [he0, he1, mul_sub, mul_sub, map_sub, hmony, hmony, sub_self]
  have hΨt : Ψ (t * ∑ a : Fin n, MvPolynomial.X (r₀, a)) = t := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff t]
    conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff t]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum, map_sum]
    have htc : t.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hm0 : ∀ a : Fin n, m (r₀, a) = 0 := fun a => ht m htc (r₀, a) (Or.inl rfl)
    have hm1 : ∀ b : Fin n, m (r₁, b) = 0 := fun b => ht m htc (r₁, b) (Or.inr rfl)
    rw [Finset.sum_eq_single a₀
      (fun a _ hne => by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hΨ_mon]
        have h0 : (m + Finsupp.single (r₀, a) 1 : (Fin c × Fin n) →₀ ℕ) (r₀, a₀) = 0 := by
          rw [Finsupp.add_apply, hm0 a₀, zero_add, Finsupp.single_apply,
            if_neg fun e => hne (Prod.mk.inj e).2]
        dsimp only [ψMon]
        rw [if_neg fun h => by rw [h0] at h; exact zero_ne_one h.2.1, smul_zero])
      (fun h => absurd (Finset.mem_univ a₀) h)]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hΨ_mon]
    have hc1 : (∑ a : Fin n,
        (m + Finsupp.single (r₀, a₀) 1 : (Fin c × Fin n) →₀ ℕ) (r₀, a)) = 1 := by
      rw [Finset.sum_eq_single a₀
        (fun a _ hne => by
          rw [Finsupp.add_apply, hm0 a, zero_add, Finsupp.single_apply,
            if_neg fun e => hne (Prod.mk.inj e).2.symm])
        (fun h => absurd (Finset.mem_univ a₀) h),
        Finsupp.add_apply, hm0 a₀, zero_add, Finsupp.single_eq_same]
    have hc2 : (m + Finsupp.single (r₀, a₀) 1 : (Fin c × Fin n) →₀ ℕ) (r₀, a₀) = 1 := by
      rw [Finsupp.add_apply, hm0 a₀, zero_add, Finsupp.single_eq_same]
    have hc3 : (∑ b : Fin n,
        (m + Finsupp.single (r₀, a₀) 1 : (Fin c × Fin n) →₀ ℕ) (r₁, b)) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        rw [Finsupp.add_apply, hm1 b, zero_add, Finsupp.single_apply,
          if_neg fun e => hr₀₁ (Prod.mk.inj e).1]
    dsimp only [ψMon]
    rw [if_pos ⟨hc1, hc2, hc3⟩, add_tsub_cancel_right,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  exact hΨt.symm.trans (hΨ_kill _ ht_mem)

/-- Exact projective dimensions of the three auxiliary variable-ideal quotients `R ⧸ J_0`,
`R ⧸ J_{0, 1}`, and `R ⧸ J_{P_b}` used in the `binomIdeal` short exact sequences. -/
private lemma hasProjDim_aux_varIdeals {K : Type u} [Field K] {c n : ℕ} (r₀ r₁ : Fin c)
    (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hn : 1 ≤ n) :
    let R := MvPolynomial (Fin c × Fin n) K
    let s0 : Set (Fin c × Fin n) := {idx | idx.1.val = 0}
    let s01 : Set (Fin c × Fin n) := {idx | idx.1 = r₀ ∨ idx.1 = r₁}
    let sP : Fin n → Set (Fin c × Fin n) := fun b =>
      {idx | idx.1 = r₀ ∨ (idx.1 = r₁ ∧ idx.2 ≠ b)}
    (HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ varIdeal K s0)) n ∧
      ¬ HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ varIdeal K s0)) n) ∧
    (HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ varIdeal K s01)) (2 * n) ∧
      ¬ HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ varIdeal K s01)) (2 * n)) ∧
    (∀ b : Fin n,
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ varIdeal K (sP b))) (2 * n - 1) ∧
      ¬ HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ varIdeal K (sP b))) (2 * n - 1)) := by
  classical
  intro R s0 s01 sP
  have hr₀₁ : r₀ ≠ r₁ := fun h => by have := congrArg Fin.val h; omega
  let f0 : Finset (Fin c × Fin n) := Finset.univ.image fun a : Fin n => (r₀, a)
  let f1 : Finset (Fin c × Fin n) := Finset.univ.image fun b : Fin n => (r₁, b)
  let f01 : Finset (Fin c × Fin n) := f0 ∪ f1
  let fP : Fin n → Finset (Fin c × Fin n) := fun b =>
    f0 ∪ (Finset.univ.erase b).image fun b' : Fin n => (r₁, b')
  have hf0_coe : (f0 : Set (Fin c × Fin n)) = s0 := by
    ext ⟨rc, a⟩
    change (rc, a) ∈ (f0 : Set (Fin c × Fin n)) ↔ rc.val = 0
    simp only [f0, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, h1, _⟩ => h1 ▸ hr₀, fun h => ⟨a, Fin.ext (hr₀.trans h.symm), rfl⟩⟩
  have hf01_coe : (f01 : Set (Fin c × Fin n)) = s01 := by
    ext ⟨rc, a⟩
    change (rc, a) ∈ (f01 : Set (Fin c × Fin n)) ↔ rc = r₀ ∨ rc = r₁
    rw [Finset.mem_coe]
    simp [f01, f0, f1, eq_comm]
  have hfP_coe : ∀ b : Fin n, (fP b : Set (Fin c × Fin n)) = sP b := fun b => by
    ext ⟨rc, a⟩
    change (rc, a) ∈ (fP b : Set (Fin c × Fin n)) ↔ rc = r₀ ∨ rc = r₁ ∧ a ≠ b
    rw [Finset.mem_coe]
    simp only [fP, f0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, Finset.mem_erase,
      true_and, and_true, ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨_, h1, _⟩ | ⟨_, hne, h1, rfl⟩)
      · exact Or.inl h1.symm
      · exact Or.inr ⟨h1.symm, hne⟩
    · rintro (h0 | ⟨h1, hne⟩)
      · exact Or.inl ⟨a, h0.symm, rfl⟩
      · exact Or.inr ⟨a, hne, h1.symm, rfl⟩
  have hf0_card : f0.card = n := by
    rw [Finset.card_image_of_injective _ fun a₁ a₂ h => (Prod.mk.inj h).2, Finset.card_fin]
  have hf01_card : f01.card = 2 * n := by
    have hdisj : Disjoint f0 f1 := Finset.disjoint_left.mpr fun _ h0 h1 => by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h0
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h1
      exact hr₀₁ (Prod.mk.inj (ha.trans hb.symm)).1
    rw [Finset.card_union_of_disjoint hdisj, hf0_card,
      Finset.card_image_of_injective _ fun b₁ b₂ h => (Prod.mk.inj h).2, Finset.card_fin]
    omega
  have hfP_card : ∀ b : Fin n, (fP b).card = 2 * n - 1 := fun b => by
    have hdisj : Disjoint f0 ((Finset.univ.erase b).image fun b' : Fin n => (r₁, b')) :=
      Finset.disjoint_left.mpr fun _ h0 h1 => by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h0
        obtain ⟨b', _, hb⟩ := Finset.mem_image.mp h1
        exact hr₀₁ (Prod.mk.inj (ha.trans hb.symm)).1
    rw [Finset.card_union_of_disjoint hdisj, hf0_card,
      Finset.card_image_of_injective _ fun b₁ b₂ h => (Prod.mk.inj h).2,
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
    omega
  refine ⟨?_, ?_, fun b => ?_⟩
  · have h := hasProjDim_varIdeal (K := K) f0; rwa [hf0_coe, hf0_card] at h
  · have h := hasProjDim_varIdeal (K := K) f01; rwa [hf01_coe, hf01_card] at h
  · have h := hasProjDim_varIdeal (K := K) (fP b); rwa [hfP_coe b, hfP_card b] at h

/-- Generic-fiber isomorphism: when `((n - 1 : ℕ) : K) ≠ 0` and `2 ≤ n`, the diagonal reduction
map `ι : ker(R ⧸ I_n → R ⧸ J_0) →ₗ[R] ∀ b, R ⧸ J_{P_b}` is bijective. -/
private lemma bijective_iotaMap_of_ne_zero {K : Type u} [Field K] {c n : ℕ} (r₀ r₁ : Fin c)
    (hr₀ : r₀.val = 0) (hr₁ : r₁.val = 1) (hn2 : 2 ≤ n) (hcast_ne : ((n - 1 : ℕ) : K) ≠ 0)
    (ι : ↥(LinearMap.ker (Submodule.factor
        (binomIdeal_le_row0 (K := K) (c := c) (n := n)))) →ₗ[MvPolynomial (Fin c × Fin n) K]
      ∀ b : Fin n, MvPolynomial (Fin c × Fin n) K ⧸
        varIdeal K {idx : Fin c × Fin n | idx.1 = r₀ ∨ (idx.1 = r₁ ∧ idx.2 ≠ b)})
    (hι_mkM : ∀ (a b : Fin n),
      ι ⟨Ideal.Quotient.mk (binomIdeal K c n) (MvPolynomial.X (r₀, a)),
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(r₀, a), hr₀, rfl⟩)⟩ b =
        if b = a then 0 else 1) :
    Function.Bijective ι := by
  classical
  let R := MvPolynomial (Fin c × Fin n) K
  have hr₀₁ : r₀ ≠ r₁ := fun h => by have := congrArg Fin.val h; omega
  let In : Ideal R := binomIdeal K c n
  let s0 : Set (Fin c × Fin n) := {idx | idx.1.val = 0}
  let s01 : Set (Fin c × Fin n) := {idx | idx.1 = r₀ ∨ idx.1 = r₁}
  let sP : Fin n → Set (Fin c × Fin n) := fun b =>
    {idx | idx.1 = r₀ ∨ (idx.1 = r₁ ∧ idx.2 ≠ b)}
  let JP : Fin n → Ideal R := fun b => varIdeal K (sP b)
  let qproj : (R ⧸ In) →ₗ[R] (R ⧸ varIdeal K s0) := Submodule.factor binomIdeal_le_row0
  let mkM : Fin n → ↥(LinearMap.ker qproj) := fun a =>
    ⟨Ideal.Quotient.mk In (MvPolynomial.X (r₀, a)),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(r₀, a), hr₀, rfl⟩)⟩
  have hsP_insert : ∀ b : Fin n, insert (r₁, b) (sP b) = s01 := fun b => by
    ext ⟨rc, b'⟩
    change ((rc, b') = (r₁, b) ∨ rc = r₀ ∨ rc = r₁ ∧ b' ≠ b) ↔ rc = r₀ ∨ rc = r₁
    by_cases h : b' = b <;> simp [h, or_comm]
  have hsP_notMem : ∀ b : Fin n, (r₁, b) ∉ sP b := fun b h => by
    rcases h with h0 | ⟨_, hne⟩
    · exact hr₀₁ h0.symm
    · exact hne rfl
  have hι_decomp : ∀ (t u : Fin n → R) (b : Fin n),
      ι (∑ a : Fin n, t a • mkM a +
          ∑ b' : Fin n, (MvPolynomial.X (r₁, b') * u b') • mkM (otherCol hn2 b')) b =
        Ideal.Quotient.mk (JP b)
          ((∑ a ∈ Finset.univ.erase b, t a) + MvPolynomial.X (r₁, b) * u b) := by
    intro t u b
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    congr 1
    · rw [← Finset.add_sum_erase Finset.univ (fun a => t a • ι (mkM a) b) (Finset.mem_univ b),
        hι_mkM b b, if_pos rfl, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hι_mkM a b, if_neg (Ne.symm (Finset.ne_of_mem_erase ha))]
      change Ideal.Quotient.mk (JP b) (t a * 1) = Ideal.Quotient.mk (JP b) (t a)
      rw [mul_one]
    · rw [Finset.sum_eq_single b
        (fun b' _ hne => by
          rw [hι_mkM]
          split_ifs
          · exact smul_zero _
          · change Ideal.Quotient.mk (JP b) (MvPolynomial.X (r₁, b') * u b' * 1) = 0
            rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mul_mem_right _ _
              (Ideal.subset_span ⟨(r₁, b'), Or.inr ⟨rfl, hne⟩, rfl⟩))
        (fun h => absurd (Finset.mem_univ b) h),
        hι_mkM, if_neg (Ne.symm (otherCol_ne hn2 b))]
      change Ideal.Quotient.mk (JP b) (MvPolynomial.X (r₁, b) * u b * 1) = _
      rw [mul_one]
  refine ⟨?_, fun w => ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨q, hq⟩ hz
    obtain ⟨t, u, ht, hu, hzeq⟩ : ∃ t u : Fin n → R,
        (∀ a, AvoidsVars s01 (t a)) ∧ (∀ b, AvoidsVars (sP b) (u b)) ∧
        (⟨q, hq⟩ : ↥(LinearMap.ker qproj)) = ∑ a : Fin n, t a • mkM a +
          ∑ b : Fin n, (MvPolynomial.X (r₁, b) * u b) • mkM (otherCol hn2 b) := by
      refine Quotient.inductionOn q (fun f hf => ?_) hq
      obtain ⟨t, u, ht, hu, heq⟩ :=
        row0_decomp_mod_binom r₀ r₁ hr₀ hr₁ hn2 f (Ideal.Quotient.eq_zero_iff_mem.mp hf)
      refine ⟨t, u, ht, hu, Subtype.ext ?_⟩
      change Ideal.Quotient.mk In f = (LinearMap.ker qproj).subtype
        (∑ a : Fin n, t a • mkM a +
          ∑ b : Fin n, (MvPolynomial.X (r₁, b) * u b) • mkM (otherCol hn2 b))
      rw [map_add, map_sum, map_sum]; exact heq
    rw [hzeq] at hz ⊢
    have hall : ∀ b : Fin n, (∑ a ∈ Finset.univ.erase b, t a) = 0 ∧ u b = 0 := fun b => by
      have hb : ι _ b = 0 := congrFun hz b
      rw [hι_decomp t u b, Ideal.Quotient.eq_zero_iff_mem] at hb
      exact eq_zero_of_avoidsVars_insert_mem (hsP_notMem b)
        (by rw [hsP_insert b]; exact avoidsVars_sum _ _ fun a _ => ht a) (hu b) hb
    let S : R := ∑ a : Fin n, t a
    have ht_eq : ∀ b : Fin n, t b = S := fun b => by
      have hsplit := Finset.add_sum_erase Finset.univ t (Finset.mem_univ b)
      rw [(hall b).1, add_zero] at hsplit; exact hsplit
    have hnS : ((n - 1 : ℕ) : K) • S = 0 := by
      have h1 : S = n • S := by
        conv_lhs => change ∑ b : Fin n, t b
        simp only [ht_eq, Finset.sum_const, Finset.card_fin]
      have h2 : (n - 1) • S = 0 := by
        have hsub : (n - 1) + 1 = n := by omega
        have h3 : (n - 1) • S + S = S := by rw [← succ_nsmul, hsub, ← h1]
        exact add_right_cancel (h3.trans (zero_add S).symm)
      rwa [← Nat.cast_smul_eq_nsmul K (n - 1) S] at h2
    have hS0 : S = 0 := by
      have := congrArg (((n - 1 : ℕ) : K)⁻¹ • ·) hnS
      rwa [smul_smul, inv_mul_cancel₀ hcast_ne, one_smul, smul_zero] at this
    simp [ht_eq, hS0, fun b => (hall b).2]
  · have hlift : ∀ b : Fin n, ∃ g : R, Ideal.Quotient.mk (JP b) g = w b :=
      fun b => Quotient.inductionOn (w b) fun g => ⟨g, rfl⟩
    choose g hg using hlift
    let G : R := ∑ b : Fin n, g b
    let f : Fin n → R := fun a => ((n - 1 : ℕ) : K)⁻¹ • G - g a
    refine ⟨∑ a : Fin n, f a • mkM a, funext fun b => ?_⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), hι_mkM, if_pos rfl,
      smul_zero, zero_add]
    have hcongr : (∑ a ∈ Finset.univ.erase b, f a • ι (mkM a) b) =
        Ideal.Quotient.mk (JP b) (∑ a ∈ Finset.univ.erase b, f a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hι_mkM, if_neg (Ne.symm (Finset.ne_of_mem_erase ha))]
      change Ideal.Quotient.mk (JP b) (f a * 1) = Ideal.Quotient.mk (JP b) (f a)
      rw [mul_one]
    rw [hcongr]
    have hsumf : (∑ a ∈ Finset.univ.erase b, f a) = g b := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
      rw [← Nat.cast_smul_eq_nsmul K (n - 1), smul_smul, mul_inv_cancel₀ hcast_ne, one_smul]
      exact sub_eq_of_eq_add (Finset.add_sum_erase Finset.univ g (Finset.mem_univ b)).symm
    rw [hsumf, hg b]

/-- Core projective-dimension calculation for `R ⧸ binomIdeal K c n` in prime characteristic `p`:
for `c ≥ 2` and `n ≥ 1`, `projectiveDimension (R ⧸ I_n) = 2 * n` if `p ∣ n - 1`, and `2 * n - 1`
otherwise. -/
private lemma hasProjDim_of_two_ses {R : Type u} [CommRing R] {n : ℕ} (hn2 : 2 ≤ n)
    {Mmod Qmod : Type u} [AddCommGroup Mmod] [Module R Mmod] [AddCommGroup Qmod] [Module R Qmod]
    (Pmod : Fin n → Type u) [∀ b, AddCommGroup (Pmod b)] [∀ b, Module R (Pmod b)]
    (ι : Mmod →ₗ[R] ∀ b : Fin n, Pmod b)
    (π : (∀ b : Fin n, Pmod b) →ₗ[R] Qmod)
    (jMap : Qmod →ₗ[R] Mmod)
    (hπι : π.comp (LinearMap.range ι).subtype = 0)
    (hπ_surj : Function.Surjective π)
    (hπ_exact : ∀ w : ∀ b : Fin n, Pmod b, π w = 0 → ∃ y : ↥(LinearMap.range ι), y.1 = w)
    (hj_inj : Function.Injective jMap)
    (hιj : (LinearMap.rangeRestrict ι).comp jMap = 0)
    (hj_exact : ∀ z : Mmod, LinearMap.rangeRestrict ι z = 0 → ∃ q : Qmod, jMap q = z)
    (hpd_P : ∀ b : Fin n, HasProjectiveDimensionLE (ModuleCat.of R (Pmod b)) (2 * n - 1))
    (hpd_Q : HasProjectiveDimensionLE (ModuleCat.of R Qmod) (2 * n) ∧
      ¬ HasProjectiveDimensionLT (ModuleCat.of R Qmod) (2 * n)) :
    HasProjectiveDimensionLE (ModuleCat.of R Mmod) (2 * n) ∧
      ¬ HasProjectiveDimensionLT (ModuleCat.of R Mmod) (2 * n) := by
  let Im := ↥(LinearMap.range ι)
  have hSES1 :=
    mkModuleShortExact (R := R) (M := Im) (LinearMap.range ι).subtype π hπι
      Subtype.val_injective hπ_surj hπ_exact
  have hpi_le : HasProjectiveDimensionLT (ModuleCat.of R (∀ b : Fin n, Pmod b)) (2 * n) := by
    have h2n : 2 * n - 1 + 1 = 2 * n := by omega
    exact hasProjDimLT_pi_fin Pmod (2 * n) fun b => h2n ▸ hpd_P b
  have hIm_le : HasProjectiveDimensionLT (ModuleCat.of R Im) (2 * n) :=
    hSES1.hasProjectiveDimensionLT_X₁ (2 * n) hpi_le hpd_Q.1
  have hSES2 := mkModuleShortExact (R := R) (P := Im) jMap (LinearMap.rangeRestrict ι) hιj hj_inj
    (fun y : Im => ⟨y.2.choose, Subtype.ext y.2.choose_spec⟩) hj_exact
  have hIm_le' : HasProjectiveDimensionLT (ModuleCat.of R Im) (2 * n + 1) :=
    hasProjectiveDimensionLT_of_ge (ModuleCat.of R Im) (2 * n) (2 * n + 1) (by omega)
  exact ⟨hSES2.hasProjectiveDimensionLT_X₂ (2 * n + 1) hpd_Q.1 hIm_le',
    fun hlt => hpd_Q.2 (hSES2.hasProjectiveDimensionLT_X₁ (2 * n) hlt hIm_le')⟩

private lemma projDim_binomIdeal_dvd_eq1 {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) (hdvd : p ∣ n - 1) (hn1 : n = 1) :
    let R := MvPolynomial (Fin c × Fin n) K
    CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ binomIdeal K c n)) =
      (((2 * n : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  classical
  intro R
  let r₀ : Fin c := ⟨0, by omega⟩
  let r₁ : Fin c := ⟨1, by omega⟩
  have hr₀ : r₀.val = 0 := rfl
  have hr₁ : r₁.val = 1 := rfl
  have hr₀₁ : r₀ ≠ r₁ := fun h => by have := congrArg Fin.val h; omega
  let In : Ideal R := binomIdeal K c n
  let s0 : Set (Fin c × Fin n) := {idx | idx.1.val = 0}
  let s01 : Set (Fin c × Fin n) := {idx | idx.1 = r₀ ∨ idx.1 = r₁}
  let sP : Fin n → Set (Fin c × Fin n) := fun b =>
    {idx | idx.1 = r₀ ∨ (idx.1 = r₁ ∧ idx.2 ≠ b)}
  let J0 : Ideal R := varIdeal K s0
  let J01 : Ideal R := varIdeal K s01
  let JP : Fin n → Ideal R := fun b => varIdeal K (sP b)
  let Smod := R ⧸ J0
  let Qmod := R ⧸ J01
  let Pmod : Fin n → Type u := fun b => R ⧸ JP b
  obtain ⟨hpd_S, hpd_Q, hpd_P⟩ := hasProjDim_aux_varIdeals (K := K) r₀ r₁ hr₀ hr₁ hn
  -- Fundamental exact sequence `0 → Mmod → R ⧸ In → Smod → 0`.
  let qproj : (R ⧸ In) →ₗ[R] Smod := Submodule.factor binomIdeal_le_row0
  let Mmod := ↥(LinearMap.ker qproj)
  have hSES0 : (ShortComplex.moduleCatMk (LinearMap.ker qproj).subtype qproj
      (LinearMap.ext fun z => z.2)).ShortExact :=
    mkModuleShortExact (LinearMap.ker qproj).subtype qproj (LinearMap.ext fun z => z.2)
      Subtype.val_injective
      (fun q => Quotient.inductionOn q fun g => ⟨Ideal.Quotient.mk In g, rfl⟩)
      (fun y hy => ⟨⟨y, hy⟩, rfl⟩)
  -- Helper reducing `projectiveDimension (R ⧸ In) = d` to `HasProjectiveDimensionLE Mmod d` and
  -- `¬ HasProjectiveDimensionLT Mmod d` whenever `n + 1 ≤ d`.
  have hfinish : ∀ d : ℕ, n + 1 ≤ d →
      HasProjectiveDimensionLE (ModuleCat.of R Mmod) d →
      ¬ HasProjectiveDimensionLT (ModuleCat.of R Mmod) d →
      CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ In)) =
        ((d : ℕ∞) : WithBot ℕ∞) := fun d hnd hMle hMge => by
    refine projDim_eq_nat (ModuleCat.of R (R ⧸ In)) d ?_ fun hlt => hMge ?_
    · have hSle := hpd_S.1
      exact hSES0.hasProjectiveDimensionLT_X₂ (d + 1) hMle
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R Smod) (n + 1) (d + 1) (by omega))
    · have hSle := hpd_S.1
      exact hSES0.hasProjectiveDimensionLT_X₁ d hlt
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R Smod) (n + 1) (d + 1) (by omega))
  let mkM : Fin n → Mmod := fun a =>
    ⟨Ideal.Quotient.mk In (MvPolynomial.X (r₀, a)),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(r₀, a), hr₀, rfl⟩)⟩
  obtain ⟨ι, hι_mkM⟩ := exists_iotaMap (K := K) (n := n) r₀ r₁ hr₀ hr₁
  have hsP_insert : ∀ b : Fin n, insert (r₁, b) (sP b) = s01 := fun b => by
    ext ⟨rc, b'⟩
    change ((rc, b') = (r₁, b) ∨ rc = r₀ ∨ rc = r₁ ∧ b' ≠ b) ↔ rc = r₀ ∨ rc = r₁
    by_cases h : b' = b <;> simp [h, or_comm]
  have hsP_notMem : ∀ b : Fin n, (r₁, b) ∉ sP b := fun b h => by
    rcases h with h0 | ⟨_, hne⟩
    · exact hr₀₁ h0.symm
    · exact hne rfl
  -- Evaluate `ι` on a normal-form element (for `2 ≤ n`).
  have hι_decomp : ∀ (hn2 : 2 ≤ n) (t u : Fin n → R) (b : Fin n),
      ι (∑ a : Fin n, t a • mkM a +
          ∑ b' : Fin n, (MvPolynomial.X (r₁, b') * u b') • mkM (otherCol hn2 b')) b =
        Ideal.Quotient.mk (JP b)
          ((∑ a ∈ Finset.univ.erase b, t a) + MvPolynomial.X (r₁, b) * u b) := by
    intro hn2 t u b
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    congr 1
    · rw [← Finset.add_sum_erase Finset.univ (fun a => t a • ι (mkM a) b) (Finset.mem_univ b),
        hι_mkM b b, if_pos rfl, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hι_mkM a b, if_neg (Ne.symm (Finset.ne_of_mem_erase ha))]
      change Ideal.Quotient.mk (JP b) (t a * 1) = Ideal.Quotient.mk (JP b) (t a)
      rw [mul_one]
    · rw [Finset.sum_eq_single b
        (fun b' _ hne => by
          rw [hι_mkM]
          split_ifs
          · exact smul_zero _
          · change Ideal.Quotient.mk (JP b) (MvPolynomial.X (r₁, b') * u b' * 1) = 0
            rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mul_mem_right _ _
              (Ideal.subset_span ⟨(r₁, b'), Or.inr ⟨rfl, hne⟩, rfl⟩))
        (fun h => absurd (Finset.mem_univ b) h),
        hι_mkM, if_neg (Ne.symm (otherCol_ne hn2 b))]
      change Ideal.Quotient.mk (JP b) (MvPolynomial.X (r₁, b) * u b * 1) = _
      rw [mul_one]
  have hlift_decomp : ∀ (hn2 : 2 ≤ n) (z : Mmod),
      ∃ t u : Fin n → R, (∀ a, AvoidsVars s01 (t a)) ∧ (∀ b, AvoidsVars (sP b) (u b)) ∧
        z = ∑ a : Fin n, t a • mkM a +
          ∑ b : Fin n, (MvPolynomial.X (r₁, b) * u b) • mkM (otherCol hn2 b) := by
    intro hn2 ⟨q, hq⟩
    refine Quotient.inductionOn q (fun f hf => ?_) hq
    have hfs0 : f ∈ J0 := Ideal.Quotient.eq_zero_iff_mem.mp hf
    obtain ⟨t, u, ht, hu, heq⟩ := row0_decomp_mod_binom r₀ r₁ hr₀ hr₁ hn2 f hfs0
    refine ⟨t, u, ht, hu, Subtype.ext ?_⟩
    change Ideal.Quotient.mk In f = (LinearMap.ker qproj).subtype
      (∑ a : Fin n, t a • mkM a +
        ∑ b : Fin n, (MvPolynomial.X (r₁, b) * u b) • mkM (otherCol hn2 b))
    rw [map_add, map_sum, map_sum]
    exact heq
  -- Split into `p ∣ n - 1` vs `¬ p ∣ n - 1`.
  have hcast0 : ((n - 1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p (n - 1)).mpr hdvd
  -- Construct the injective socle map `j : Qmod →ₗ[R] Mmod`, `mk J01 f ↦ f • ∑ a, mkM a`.
  let soc : Mmod := ∑ a : Fin n, mkM a
  have hJ01_ann : ∀ h ∈ J01, h • soc = 0 := by
    intro h hh
    refine Submodule.span_induction (p := fun x _ => x • soc = 0) ?_ (zero_smul R soc)
      (fun _ _ _ _ h1 h2 => by rw [add_smul, h1, h2, add_zero])
      (fun f g _ h0 => by change (f * g) • soc = 0; rw [mul_smul, h0, smul_zero]) hh
    rintro _ ⟨⟨rc, b⟩, hrc, rfl⟩
    apply Subtype.ext
    have hval : ((MvPolynomial.X (rc, b) : R) • soc).1 =
        Ideal.Quotient.mk In
          (MvPolynomial.X (rc, b) * ∑ a : Fin n, MvPolynomial.X (r₀, a)) := by
      change (LinearMap.ker qproj).subtype ((MvPolynomial.X (rc, b) : R) • soc) = _
      rw [map_smul, map_sum, map_mul, map_sum]
      rfl
    change ((MvPolynomial.X (rc, b) : R) • soc).1 = 0
    rw [hval]
    rcases hrc with h0 | h1
    · dsimp only at h0; subst h0
      rw [Finset.mul_sum, Ideal.Quotient.eq_zero_iff_mem]
      exact Submodule.sum_mem _ fun a _ => xx_mem_binom hr₀ hr₁ b a
    · dsimp only at h1; rw [h1]
      rw [Finset.mul_sum, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      have hdiag : Ideal.Quotient.mk In
          (MvPolynomial.X (r₁, b) * MvPolynomial.X (r₀, b)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (yx_mem_binom hr₀ hr₁ b)
      rw [hdiag, zero_add]
      by_cases hn1 : n = 1
      · have hempty : (Finset.univ.erase b : Finset (Fin n)) = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ b),
            Finset.card_fin]; omega
        rw [hempty, Finset.sum_empty]
      · have hn2 : 2 ≤ n := by omega
        have hcongr : ∀ a ∈ Finset.univ.erase b,
            Ideal.Quotient.mk In (MvPolynomial.X (r₁, b) * MvPolynomial.X (r₀, a)) =
              Ideal.Quotient.mk In
                (MvPolynomial.X (r₁, b) * MvPolynomial.X (r₀, otherCol hn2 b)) := by
          intro a ha
          rw [Ideal.Quotient.eq, ← mul_sub]
          exact yx_sub_mem_binom hr₀ hr₁ (Ne.symm (Finset.ne_of_mem_erase ha))
            (Ne.symm (otherCol_ne hn2 b))
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin,
          show ∀ (k : ℕ) (q : R ⧸ In), k • q = ((k : K) • (1 : R)) • q from fun k q => by
            rw [smul_assoc, one_smul, Nat.cast_smul_eq_nsmul],
          hcast0, zero_smul, zero_smul]
  let jMap : Qmod →ₗ[R] Mmod :=
    { toFun := Quotient.lift (fun f : R => f • soc) fun f₁ f₂ h12 => by
        have hsub : f₁ - f₂ ∈ J01 := Ideal.Quotient.eq.mp (Quotient.sound h12)
        exact sub_eq_zero.mp ((sub_smul f₁ f₂ soc).symm.trans (hJ01_ann _ hsub))
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ => add_smul f₁ f₂ soc
      map_smul' := fun r q => Quotient.inductionOn q fun f => mul_smul r f soc }
  -- Injectivity of `jMap` via the degree-(1, 0) monomial projection onto `x_{a₀}`.
  have hj_inj : Function.Injective jMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    refine Quotient.inductionOn q (fun f hf => ?_) hq
    obtain ⟨t, ht, hft⟩ := exists_avoidsVars_mod s01 f
    have hqt : (Ideal.Quotient.mk J01 f : Qmod) = Ideal.Quotient.mk J01 t :=
      Ideal.Quotient.eq.mpr hft
    have hft0 : jMap (Ideal.Quotient.mk J01 t) = 0 := hqt ▸ hf
    change Ideal.Quotient.mk J01 f = 0
    rw [hqt]
    have ht_mem : t * ∑ a : Fin n, MvPolynomial.X (r₀, a) ∈ In := by
      have hv : (LinearMap.ker qproj).subtype (t • soc) = 0 := congrArg Subtype.val hft0
      rw [map_smul, map_sum, Finset.smul_sum] at hv
      have hv' : Ideal.Quotient.mk In (t * ∑ a : Fin n, MvPolynomial.X (r₀, a)) = 0 := by
        rw [Finset.mul_sum, map_sum]; exact hv
      exact Ideal.Quotient.eq_zero_iff_mem.mp hv'
    rw [eq_zero_of_mul_row0_sum_mem r₀ r₁ hr₀ hr₁ hn ht ht_mem, map_zero]
  have hj_surj : Function.Surjective jMap := by
    rintro ⟨q, hq⟩
    refine Quotient.inductionOn q (fun f hf => ?_) hq
    have hfs0 : f ∈ J0 := Ideal.Quotient.eq_zero_iff_mem.mp hf
    let a₀ : Fin n := ⟨0, by omega⟩
    have hfin1 : ∀ a : Fin n, a = a₀ := fun a => Fin.ext (by omega)
    have hsoc1 : soc = mkM a₀ := by
      simp only [soc]
      rw [Finset.sum_eq_single a₀ (fun a _ h => absurd (hfin1 a) h)
        (fun h => absurd (Finset.mem_univ a₀) h)]
    have hgen1 : J0 = Ideal.span {MvPolynomial.X (r₀, a₀)} := by
      refine le_antisymm ?_ (Ideal.span_le.mpr fun _ h => by
        rw [Set.mem_singleton_iff.mp h]; exact Ideal.subset_span ⟨(r₀, a₀), hr₀, rfl⟩)
      dsimp only [J0, varIdeal]; rw [Ideal.span_le]
      rintro _ ⟨⟨rc, a⟩, hrc, rfl⟩
      have h1 : rc = r₀ := Fin.ext (hrc.trans hr₀.symm)
      rw [h1, hfin1 a]; exact Ideal.subset_span rfl
    rw [hgen1, Ideal.mem_span_singleton] at hfs0
    obtain ⟨g, rfl⟩ := hfs0
    refine ⟨Ideal.Quotient.mk J01 g, Subtype.ext ?_⟩
    change (g • soc).1 = Ideal.Quotient.mk In (MvPolynomial.X (r₀, a₀) * g)
    rw [hsoc1, mul_comm]; rfl
  let eQM : Qmod ≃ₗ[R] Mmod := LinearEquiv.ofBijective jMap ⟨hj_inj, hj_surj⟩
  exact hfinish (2 * n) (by omega)
    (hasProjDimLT_of_linearEquiv eQM (2 * n + 1) hpd_Q.1)
    (fun hlt => hpd_Q.2 (hasProjDimLT_of_linearEquiv eQM.symm (2 * n) hlt))

private lemma projDim_binomIdeal_dvd_ge2 {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) (hdvd : p ∣ n - 1) (hn1 : n ≠ 1) :
    let R := MvPolynomial (Fin c × Fin n) K
    CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ binomIdeal K c n)) =
      (((2 * n : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  classical
  intro R
  let r₀ : Fin c := ⟨0, by omega⟩
  let r₁ : Fin c := ⟨1, by omega⟩
  have hr₀ : r₀.val = 0 := rfl
  have hr₁ : r₁.val = 1 := rfl
  have hr₀₁ : r₀ ≠ r₁ := fun h => by have := congrArg Fin.val h; omega
  let In : Ideal R := binomIdeal K c n
  let s0 : Set (Fin c × Fin n) := {idx | idx.1.val = 0}
  let s01 : Set (Fin c × Fin n) := {idx | idx.1 = r₀ ∨ idx.1 = r₁}
  let sP : Fin n → Set (Fin c × Fin n) := fun b =>
    {idx | idx.1 = r₀ ∨ (idx.1 = r₁ ∧ idx.2 ≠ b)}
  let J0 : Ideal R := varIdeal K s0
  let J01 : Ideal R := varIdeal K s01
  let JP : Fin n → Ideal R := fun b => varIdeal K (sP b)
  let Smod := R ⧸ J0
  let Qmod := R ⧸ J01
  let Pmod : Fin n → Type u := fun b => R ⧸ JP b
  obtain ⟨hpd_S, hpd_Q, hpd_P⟩ := hasProjDim_aux_varIdeals (K := K) r₀ r₁ hr₀ hr₁ hn
  -- Fundamental exact sequence `0 → Mmod → R ⧸ In → Smod → 0`.
  let qproj : (R ⧸ In) →ₗ[R] Smod := Submodule.factor binomIdeal_le_row0
  let Mmod := ↥(LinearMap.ker qproj)
  have hSES0 : (ShortComplex.moduleCatMk (LinearMap.ker qproj).subtype qproj
      (LinearMap.ext fun z => z.2)).ShortExact :=
    mkModuleShortExact (LinearMap.ker qproj).subtype qproj (LinearMap.ext fun z => z.2)
      Subtype.val_injective
      (fun q => Quotient.inductionOn q fun g => ⟨Ideal.Quotient.mk In g, rfl⟩)
      (fun y hy => ⟨⟨y, hy⟩, rfl⟩)
  -- Helper reducing `projectiveDimension (R ⧸ In) = d` to `HasProjectiveDimensionLE Mmod d` and
  -- `¬ HasProjectiveDimensionLT Mmod d` whenever `n + 1 ≤ d`.
  have hfinish : ∀ d : ℕ, n + 1 ≤ d →
      HasProjectiveDimensionLE (ModuleCat.of R Mmod) d →
      ¬ HasProjectiveDimensionLT (ModuleCat.of R Mmod) d →
      CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ In)) =
        ((d : ℕ∞) : WithBot ℕ∞) := fun d hnd hMle hMge => by
    refine projDim_eq_nat (ModuleCat.of R (R ⧸ In)) d ?_ fun hlt => hMge ?_
    · have hSle := hpd_S.1
      exact hSES0.hasProjectiveDimensionLT_X₂ (d + 1) hMle
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R Smod) (n + 1) (d + 1) (by omega))
    · have hSle := hpd_S.1
      exact hSES0.hasProjectiveDimensionLT_X₁ d hlt
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R Smod) (n + 1) (d + 1) (by omega))
  let mkM : Fin n → Mmod := fun a =>
    ⟨Ideal.Quotient.mk In (MvPolynomial.X (r₀, a)),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(r₀, a), hr₀, rfl⟩)⟩
  obtain ⟨ι, hι_mkM⟩ := exists_iotaMap (K := K) (n := n) r₀ r₁ hr₀ hr₁
  have hsP_insert : ∀ b : Fin n, insert (r₁, b) (sP b) = s01 := fun b => by
    ext ⟨rc, b'⟩
    change ((rc, b') = (r₁, b) ∨ rc = r₀ ∨ rc = r₁ ∧ b' ≠ b) ↔ rc = r₀ ∨ rc = r₁
    by_cases h : b' = b <;> simp [h, or_comm]
  have hsP_notMem : ∀ b : Fin n, (r₁, b) ∉ sP b := fun b h => by
    rcases h with h0 | ⟨_, hne⟩
    · exact hr₀₁ h0.symm
    · exact hne rfl
  -- Evaluate `ι` on a normal-form element (for `2 ≤ n`).
  have hι_decomp : ∀ (hn2 : 2 ≤ n) (t u : Fin n → R) (b : Fin n),
      ι (∑ a : Fin n, t a • mkM a +
          ∑ b' : Fin n, (MvPolynomial.X (r₁, b') * u b') • mkM (otherCol hn2 b')) b =
        Ideal.Quotient.mk (JP b)
          ((∑ a ∈ Finset.univ.erase b, t a) + MvPolynomial.X (r₁, b) * u b) := by
    intro hn2 t u b
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    congr 1
    · rw [← Finset.add_sum_erase Finset.univ (fun a => t a • ι (mkM a) b) (Finset.mem_univ b),
        hι_mkM b b, if_pos rfl, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hι_mkM a b, if_neg (Ne.symm (Finset.ne_of_mem_erase ha))]
      change Ideal.Quotient.mk (JP b) (t a * 1) = Ideal.Quotient.mk (JP b) (t a)
      rw [mul_one]
    · rw [Finset.sum_eq_single b
        (fun b' _ hne => by
          rw [hι_mkM]
          split_ifs
          · exact smul_zero _
          · change Ideal.Quotient.mk (JP b) (MvPolynomial.X (r₁, b') * u b' * 1) = 0
            rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mul_mem_right _ _
              (Ideal.subset_span ⟨(r₁, b'), Or.inr ⟨rfl, hne⟩, rfl⟩))
        (fun h => absurd (Finset.mem_univ b) h),
        hι_mkM, if_neg (Ne.symm (otherCol_ne hn2 b))]
      change Ideal.Quotient.mk (JP b) (MvPolynomial.X (r₁, b) * u b * 1) = _
      rw [mul_one]
  have hlift_decomp : ∀ (hn2 : 2 ≤ n) (z : Mmod),
      ∃ t u : Fin n → R, (∀ a, AvoidsVars s01 (t a)) ∧ (∀ b, AvoidsVars (sP b) (u b)) ∧
        z = ∑ a : Fin n, t a • mkM a +
          ∑ b : Fin n, (MvPolynomial.X (r₁, b) * u b) • mkM (otherCol hn2 b) := by
    intro hn2 ⟨q, hq⟩
    refine Quotient.inductionOn q (fun f hf => ?_) hq
    have hfs0 : f ∈ J0 := Ideal.Quotient.eq_zero_iff_mem.mp hf
    obtain ⟨t, u, ht, hu, heq⟩ := row0_decomp_mod_binom r₀ r₁ hr₀ hr₁ hn2 f hfs0
    refine ⟨t, u, ht, hu, Subtype.ext ?_⟩
    change Ideal.Quotient.mk In f = (LinearMap.ker qproj).subtype
      (∑ a : Fin n, t a • mkM a +
        ∑ b : Fin n, (MvPolynomial.X (r₁, b) * u b) • mkM (otherCol hn2 b))
    rw [map_add, map_sum, map_sum]
    exact heq
  -- Split into `p ∣ n - 1` vs `¬ p ∣ n - 1`.
  have hcast0 : ((n - 1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p (n - 1)).mpr hdvd
  -- Construct the injective socle map `j : Qmod →ₗ[R] Mmod`, `mk J01 f ↦ f • ∑ a, mkM a`.
  let soc : Mmod := ∑ a : Fin n, mkM a
  have hJ01_ann : ∀ h ∈ J01, h • soc = 0 := by
    intro h hh
    refine Submodule.span_induction (p := fun x _ => x • soc = 0) ?_ (zero_smul R soc)
      (fun _ _ _ _ h1 h2 => by rw [add_smul, h1, h2, add_zero])
      (fun f g _ h0 => by change (f * g) • soc = 0; rw [mul_smul, h0, smul_zero]) hh
    rintro _ ⟨⟨rc, b⟩, hrc, rfl⟩
    apply Subtype.ext
    have hval : ((MvPolynomial.X (rc, b) : R) • soc).1 =
        Ideal.Quotient.mk In
          (MvPolynomial.X (rc, b) * ∑ a : Fin n, MvPolynomial.X (r₀, a)) := by
      change (LinearMap.ker qproj).subtype ((MvPolynomial.X (rc, b) : R) • soc) = _
      rw [map_smul, map_sum, map_mul, map_sum]
      rfl
    change ((MvPolynomial.X (rc, b) : R) • soc).1 = 0
    rw [hval]
    rcases hrc with h0 | h1
    · dsimp only at h0; subst h0
      rw [Finset.mul_sum, Ideal.Quotient.eq_zero_iff_mem]
      exact Submodule.sum_mem _ fun a _ => xx_mem_binom hr₀ hr₁ b a
    · dsimp only at h1; rw [h1]
      rw [Finset.mul_sum, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      have hdiag : Ideal.Quotient.mk In
          (MvPolynomial.X (r₁, b) * MvPolynomial.X (r₀, b)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (yx_mem_binom hr₀ hr₁ b)
      rw [hdiag, zero_add]
      by_cases hn1 : n = 1
      · have hempty : (Finset.univ.erase b : Finset (Fin n)) = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ b),
            Finset.card_fin]; omega
        rw [hempty, Finset.sum_empty]
      · have hn2 : 2 ≤ n := by omega
        have hcongr : ∀ a ∈ Finset.univ.erase b,
            Ideal.Quotient.mk In (MvPolynomial.X (r₁, b) * MvPolynomial.X (r₀, a)) =
              Ideal.Quotient.mk In
                (MvPolynomial.X (r₁, b) * MvPolynomial.X (r₀, otherCol hn2 b)) := by
          intro a ha
          rw [Ideal.Quotient.eq, ← mul_sub]
          exact yx_sub_mem_binom hr₀ hr₁ (Ne.symm (Finset.ne_of_mem_erase ha))
            (Ne.symm (otherCol_ne hn2 b))
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin,
          show ∀ (k : ℕ) (q : R ⧸ In), k • q = ((k : K) • (1 : R)) • q from fun k q => by
            rw [smul_assoc, one_smul, Nat.cast_smul_eq_nsmul],
          hcast0, zero_smul, zero_smul]
  let jMap : Qmod →ₗ[R] Mmod :=
    { toFun := Quotient.lift (fun f : R => f • soc) fun f₁ f₂ h12 => by
        have hsub : f₁ - f₂ ∈ J01 := Ideal.Quotient.eq.mp (Quotient.sound h12)
        exact sub_eq_zero.mp ((sub_smul f₁ f₂ soc).symm.trans (hJ01_ann _ hsub))
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun f₁ f₂ => add_smul f₁ f₂ soc
      map_smul' := fun r q => Quotient.inductionOn q fun f => mul_smul r f soc }
  -- Injectivity of `jMap` via the degree-(1, 0) monomial projection onto `x_{a₀}`.
  have hj_inj : Function.Injective jMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    refine Quotient.inductionOn q (fun f hf => ?_) hq
    obtain ⟨t, ht, hft⟩ := exists_avoidsVars_mod s01 f
    have hqt : (Ideal.Quotient.mk J01 f : Qmod) = Ideal.Quotient.mk J01 t :=
      Ideal.Quotient.eq.mpr hft
    have hft0 : jMap (Ideal.Quotient.mk J01 t) = 0 := hqt ▸ hf
    change Ideal.Quotient.mk J01 f = 0
    rw [hqt]
    have ht_mem : t * ∑ a : Fin n, MvPolynomial.X (r₀, a) ∈ In := by
      have hv : (LinearMap.ker qproj).subtype (t • soc) = 0 := congrArg Subtype.val hft0
      rw [map_smul, map_sum, Finset.smul_sum] at hv
      have hv' : Ideal.Quotient.mk In (t * ∑ a : Fin n, MvPolynomial.X (r₀, a)) = 0 := by
        rw [Finset.mul_sum, map_sum]; exact hv
      exact Ideal.Quotient.eq_zero_iff_mem.mp hv'
    rw [eq_zero_of_mul_row0_sum_mem r₀ r₁ hr₀ hr₁ hn ht ht_mem, map_zero]
  have hn2 : 2 ≤ n := by omega
  have hJP_le : ∀ b : Fin n, JP b ≤ J01 := fun b =>
    Ideal.span_mono (Set.image_mono fun _ h => by
      rcases h with h0 | ⟨h1, _⟩
      · exact Or.inl h0
      · exact Or.inr h1)
  let π : (∀ b : Fin n, Pmod b) →ₗ[R] Qmod :=
    { toFun := fun w => ∑ b : Fin n, Submodule.factor (hJP_le b) (w b)
      map_add' := fun w₁ w₂ => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by simp [map_smul, Finset.smul_sum] }
  let Im := ↥(LinearMap.range ι)
  have hπι : π.comp (LinearMap.range ι).subtype = 0 := by
    refine LinearMap.ext fun ⟨_, z, rfl⟩ => ?_
    obtain ⟨t, u, _, _, rfl⟩ := hlift_decomp hn2 z
    change ∑ b : Fin n, Submodule.factor (hJP_le b) (ι _ b) = 0
    simp only [hι_decomp]
    change ∑ b : Fin n, Ideal.Quotient.mk J01
      ((∑ a ∈ Finset.univ.erase b, t a) + MvPolynomial.X (r₁, b) * u b) = 0
    have hy0 : ∀ b : Fin n,
        (Ideal.Quotient.mk J01 (MvPolynomial.X (r₁, b) * u b) : Qmod) = 0 := fun b =>
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(r₁, b), Or.inr rfl, rfl⟩))
    simp only [map_add, hy0, add_zero, map_sum]
    have hswap : (∑ b : Fin n, ∑ a ∈ Finset.univ.erase b,
        (Ideal.Quotient.mk J01 (t a) : Qmod)) =
        ∑ a : Fin n, (n - 1) • (Ideal.Quotient.mk J01 (t a) : Qmod) := by
      have hlhs : ∀ b : Fin n, (∑ a ∈ Finset.univ.erase b,
          (Ideal.Quotient.mk J01 (t a) : Qmod)) =
          ∑ a : Fin n, if a = b then 0 else Ideal.Quotient.mk J01 (t a) := fun b => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), if_pos rfl, zero_add]
        exact Finset.sum_congr rfl fun a ha => (if_neg (Finset.ne_of_mem_erase ha)).symm
      simp_rw [hlhs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), if_pos rfl, zero_add,
        Finset.sum_congr rfl fun b hb => if_neg (Ne.symm (Finset.ne_of_mem_erase hb)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    rw [hswap]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hns : ∀ (k : ℕ) (q : Qmod), k • q = ((k : K) • (1 : R)) • q := fun k q => by
      rw [smul_assoc, one_smul, Nat.cast_smul_eq_nsmul]
    rw [hns, hcast0, zero_smul, zero_smul]
  have hπ_surj : Function.Surjective π := fun q =>
    Quotient.inductionOn q fun g => by
      let b₀ : Fin n := ⟨0, by omega⟩
      refine ⟨fun b => if b = b₀ then Ideal.Quotient.mk (JP b) g else 0, ?_⟩
      change ∑ b : Fin n, Submodule.factor (hJP_le b) _ = Ideal.Quotient.mk J01 g
      rw [Finset.sum_eq_single b₀ (fun b _ h => by rw [if_neg h, map_zero])
        (fun h => absurd (Finset.mem_univ b₀) h), if_pos rfl]
      rfl
  have hπ_exact : ∀ w : ∀ b : Fin n, Pmod b, π w = 0 → ∃ y : Im, y.1 = w := by
    intro w hw
    have hlift : ∀ b : Fin n, ∃ g : R, Ideal.Quotient.mk (JP b) g = w b :=
      fun b => Quotient.inductionOn (w b) fun g => ⟨g, rfl⟩
    choose g hg using hlift
    choose t u ht hu hgtu using fun b : Fin n => by
      have h := exists_avoidsVars_insert_mod (sP b) (hsP_notMem b) (g b)
      rwa [hsP_insert b] at h
    have hw_eq : ∀ b : Fin n,
        w b = Ideal.Quotient.mk (JP b) (t b + MvPolynomial.X (r₁, b) * u b) :=
      fun b => (hg b).symm.trans (Ideal.Quotient.eq.mpr (hgtu b))
    have hsum_mem : (∑ b : Fin n, t b) ∈ J01 := by
      have h0 : (∑ b : Fin n, Submodule.factor (hJP_le b) (w b)) = 0 := hw
      simp_rw [hw_eq] at h0
      change (∑ b : Fin n, Ideal.Quotient.mk J01 (t b + MvPolynomial.X (r₁, b) * u b)) = 0
        at h0
      have hy0 : ∀ b : Fin n,
          (Ideal.Quotient.mk J01 (MvPolynomial.X (r₁, b) * u b) : Qmod) = 0 := fun b =>
        Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(r₁, b), Or.inr rfl, rfl⟩))
      simp only [map_add, hy0, add_zero, ← map_sum] at h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hsum0 : (∑ b : Fin n, t b) = 0 :=
      eq_zero_of_avoidsVars_of_mem (avoidsVars_sum _ _ fun b _ => ht b) hsum_mem
    let z : Mmod := ∑ a : Fin n, (-t a) • mkM a +
      ∑ b : Fin n, (MvPolynomial.X (r₁, b) * u b) • mkM (otherCol hn2 b)
    refine ⟨⟨ι z, z, rfl⟩, funext fun b => ?_⟩
    change ι z b = w b
    rw [hι_decomp hn2 (fun a => -t a) u b, hw_eq b]
    have herase : (∑ a ∈ Finset.univ.erase b, -t a) = t b := by
      have hsplit := Finset.add_sum_erase Finset.univ t (Finset.mem_univ b)
      rw [hsum0] at hsplit
      rw [Finset.sum_neg_distrib, neg_eq_iff_add_eq_zero, add_comm]
      exact hsplit
    rw [herase]
  -- Now form `0 → Qmod → Mmod → Im → 0`.
  let ιToIm : Mmod →ₗ[R] Im := LinearMap.rangeRestrict ι
  have hιj : ιToIm.comp jMap = 0 := by
    refine LinearMap.ext fun q => Quotient.inductionOn q fun f => Subtype.ext ?_
    funext b
    change ι (f • soc) b = 0
    simp only [soc, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), hι_mkM, if_pos rfl,
      zero_add, Finset.sum_congr rfl fun a ha => by
        rw [hι_mkM, if_neg (Ne.symm (Finset.ne_of_mem_erase ha))],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
    have hns : (n - 1) • (1 : Pmod b) = (((n - 1 : ℕ) : K) • (1 : R)) • (1 : Pmod b) := by
      rw [smul_assoc, one_smul, Nat.cast_smul_eq_nsmul]
    rw [hns, hcast0, zero_smul, zero_smul, smul_zero]
  have hj_exact : ∀ z : Mmod, ιToIm z = 0 → ∃ q : Qmod, jMap q = z := by
    intro z hz
    obtain ⟨t, u, ht, hu, rfl⟩ := hlift_decomp hn2 z
    have hall : ∀ b : Fin n, (∑ a ∈ Finset.univ.erase b, t a) = 0 ∧ u b = 0 := by
      intro b
      have hb : ι _ b = 0 := congrFun (congrArg Subtype.val hz) b
      rw [hι_decomp hn2 t u b, Ideal.Quotient.eq_zero_iff_mem] at hb
      exact eq_zero_of_avoidsVars_insert_mem (hsP_notMem b)
        (by rw [hsP_insert b]; exact avoidsVars_sum _ _ fun a _ => ht a) (hu b) hb
    let S : R := ∑ a : Fin n, t a
    have ht_eq : ∀ b : Fin n, t b = S := fun b => by
      have hsplit := Finset.add_sum_erase Finset.univ t (Finset.mem_univ b)
      rw [(hall b).1, add_zero] at hsplit
      exact hsplit
    refine ⟨Ideal.Quotient.mk J01 S, ?_⟩
    simp only [fun b => (hall b).2, mul_zero, zero_smul, Finset.sum_const_zero, add_zero,
      ht_eq]
    change S • soc = ∑ a : Fin n, S • mkM a
    rw [Finset.smul_sum]
  obtain ⟨hM_le, hM_ge⟩ := hasProjDim_of_two_ses (R := R) hn2 Pmod ι π jMap
    hπι hπ_surj hπ_exact hj_inj hιj hj_exact (fun b => (hpd_P b).1) hpd_Q
  exact hfinish (2 * n) (by omega) hM_le hM_ge

private lemma projDim_binomIdeal_not_dvd {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) (hdvd : ¬ p ∣ n - 1) :
    let R := MvPolynomial (Fin c × Fin n) K
    CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ binomIdeal K c n)) =
      (((2 * n - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  classical
  intro R
  let r₀ : Fin c := ⟨0, by omega⟩
  let r₁ : Fin c := ⟨1, by omega⟩
  have hr₀ : r₀.val = 0 := rfl
  have hr₁ : r₁.val = 1 := rfl
  have hr₀₁ : r₀ ≠ r₁ := fun h => by have := congrArg Fin.val h; omega
  let In : Ideal R := binomIdeal K c n
  let s0 : Set (Fin c × Fin n) := {idx | idx.1.val = 0}
  let s01 : Set (Fin c × Fin n) := {idx | idx.1 = r₀ ∨ idx.1 = r₁}
  let sP : Fin n → Set (Fin c × Fin n) := fun b =>
    {idx | idx.1 = r₀ ∨ (idx.1 = r₁ ∧ idx.2 ≠ b)}
  let J0 : Ideal R := varIdeal K s0
  let J01 : Ideal R := varIdeal K s01
  let JP : Fin n → Ideal R := fun b => varIdeal K (sP b)
  let Smod := R ⧸ J0
  let Qmod := R ⧸ J01
  let Pmod : Fin n → Type u := fun b => R ⧸ JP b
  obtain ⟨hpd_S, hpd_Q, hpd_P⟩ := hasProjDim_aux_varIdeals (K := K) r₀ r₁ hr₀ hr₁ hn
  -- Fundamental exact sequence `0 → Mmod → R ⧸ In → Smod → 0`.
  let qproj : (R ⧸ In) →ₗ[R] Smod := Submodule.factor binomIdeal_le_row0
  let Mmod := ↥(LinearMap.ker qproj)
  have hSES0 : (ShortComplex.moduleCatMk (LinearMap.ker qproj).subtype qproj
      (LinearMap.ext fun z => z.2)).ShortExact :=
    mkModuleShortExact (LinearMap.ker qproj).subtype qproj (LinearMap.ext fun z => z.2)
      Subtype.val_injective
      (fun q => Quotient.inductionOn q fun g => ⟨Ideal.Quotient.mk In g, rfl⟩)
      (fun y hy => ⟨⟨y, hy⟩, rfl⟩)
  -- Helper reducing `projectiveDimension (R ⧸ In) = d` to `HasProjectiveDimensionLE Mmod d` and
  -- `¬ HasProjectiveDimensionLT Mmod d` whenever `n + 1 ≤ d`.
  have hfinish : ∀ d : ℕ, n + 1 ≤ d →
      HasProjectiveDimensionLE (ModuleCat.of R Mmod) d →
      ¬ HasProjectiveDimensionLT (ModuleCat.of R Mmod) d →
      CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ In)) =
        ((d : ℕ∞) : WithBot ℕ∞) := fun d hnd hMle hMge => by
    refine projDim_eq_nat (ModuleCat.of R (R ⧸ In)) d ?_ fun hlt => hMge ?_
    · have hSle := hpd_S.1
      exact hSES0.hasProjectiveDimensionLT_X₂ (d + 1) hMle
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R Smod) (n + 1) (d + 1) (by omega))
    · have hSle := hpd_S.1
      exact hSES0.hasProjectiveDimensionLT_X₁ d hlt
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R Smod) (n + 1) (d + 1) (by omega))
  let mkM : Fin n → Mmod := fun a =>
    ⟨Ideal.Quotient.mk In (MvPolynomial.X (r₀, a)),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(r₀, a), hr₀, rfl⟩)⟩
  obtain ⟨ι, hι_mkM⟩ := exists_iotaMap (K := K) (n := n) r₀ r₁ hr₀ hr₁
  have hsP_insert : ∀ b : Fin n, insert (r₁, b) (sP b) = s01 := fun b => by
    ext ⟨rc, b'⟩
    change ((rc, b') = (r₁, b) ∨ rc = r₀ ∨ rc = r₁ ∧ b' ≠ b) ↔ rc = r₀ ∨ rc = r₁
    by_cases h : b' = b <;> simp [h, or_comm]
  have hsP_notMem : ∀ b : Fin n, (r₁, b) ∉ sP b := fun b h => by
    rcases h with h0 | ⟨_, hne⟩
    · exact hr₀₁ h0.symm
    · exact hne rfl
  -- Evaluate `ι` on a normal-form element (for `2 ≤ n`).
  have hι_decomp : ∀ (hn2 : 2 ≤ n) (t u : Fin n → R) (b : Fin n),
      ι (∑ a : Fin n, t a • mkM a +
          ∑ b' : Fin n, (MvPolynomial.X (r₁, b') * u b') • mkM (otherCol hn2 b')) b =
        Ideal.Quotient.mk (JP b)
          ((∑ a ∈ Finset.univ.erase b, t a) + MvPolynomial.X (r₁, b) * u b) := by
    intro hn2 t u b
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    congr 1
    · rw [← Finset.add_sum_erase Finset.univ (fun a => t a • ι (mkM a) b) (Finset.mem_univ b),
        hι_mkM b b, if_pos rfl, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hι_mkM a b, if_neg (Ne.symm (Finset.ne_of_mem_erase ha))]
      change Ideal.Quotient.mk (JP b) (t a * 1) = Ideal.Quotient.mk (JP b) (t a)
      rw [mul_one]
    · rw [Finset.sum_eq_single b
        (fun b' _ hne => by
          rw [hι_mkM]
          split_ifs
          · exact smul_zero _
          · change Ideal.Quotient.mk (JP b) (MvPolynomial.X (r₁, b') * u b' * 1) = 0
            rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mul_mem_right _ _
              (Ideal.subset_span ⟨(r₁, b'), Or.inr ⟨rfl, hne⟩, rfl⟩))
        (fun h => absurd (Finset.mem_univ b) h),
        hι_mkM, if_neg (Ne.symm (otherCol_ne hn2 b))]
      change Ideal.Quotient.mk (JP b) (MvPolynomial.X (r₁, b) * u b * 1) = _
      rw [mul_one]
  have hlift_decomp : ∀ (hn2 : 2 ≤ n) (z : Mmod),
      ∃ t u : Fin n → R, (∀ a, AvoidsVars s01 (t a)) ∧ (∀ b, AvoidsVars (sP b) (u b)) ∧
        z = ∑ a : Fin n, t a • mkM a +
          ∑ b : Fin n, (MvPolynomial.X (r₁, b) * u b) • mkM (otherCol hn2 b) := by
    intro hn2 ⟨q, hq⟩
    refine Quotient.inductionOn q (fun f hf => ?_) hq
    have hfs0 : f ∈ J0 := Ideal.Quotient.eq_zero_iff_mem.mp hf
    obtain ⟨t, u, ht, hu, heq⟩ := row0_decomp_mod_binom r₀ r₁ hr₀ hr₁ hn2 f hfs0
    refine ⟨t, u, ht, hu, Subtype.ext ?_⟩
    change Ideal.Quotient.mk In f = (LinearMap.ker qproj).subtype
      (∑ a : Fin n, t a • mkM a +
        ∑ b : Fin n, (MvPolynomial.X (r₁, b) * u b) • mkM (otherCol hn2 b))
    rw [map_add, map_sum, map_sum]
    exact heq
  -- Split into `p ∣ n - 1` vs `¬ p ∣ n - 1`.
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n - 1 = 0 := by omega
    exact hdvd (hn1 ▸ dvd_zero p)
  have hcast_ne : ((n - 1 : ℕ) : K) ≠ 0 :=
    fun h0 => hdvd ((CharP.cast_eq_zero_iff K p (n - 1)).mp h0)
  let eMP : Mmod ≃ₗ[R] (∀ b : Fin n, Pmod b) :=
    LinearEquiv.ofBijective ι (bijective_iotaMap_of_ne_zero r₀ r₁ hr₀ hr₁ hn2 hcast_ne ι hι_mkM)
  have hM_le : HasProjectiveDimensionLE (ModuleCat.of R Mmod) (2 * n - 1) :=
    hasProjDimLT_of_linearEquiv eMP.symm (2 * n - 1 + 1)
      (hasProjDimLT_pi_fin Pmod (2 * n - 1 + 1) fun b => (hpd_P b).1)
  have hM_ge : ¬ HasProjectiveDimensionLT (ModuleCat.of R Mmod) (2 * n - 1) := fun hlt =>
    not_hasProjDimLT_pi_fin Pmod (⟨0, by omega⟩ : Fin n) (hpd_P ⟨0, by omega⟩).2
      (hasProjDimLT_of_linearEquiv eMP (2 * n - 1) hlt)
  exact hfinish (2 * n - 1) (by omega) hM_le hM_ge

private lemma projDim_binomIdeal {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) :
    let R := MvPolynomial (Fin c × Fin n) K
    CategoryTheory.projectiveDimension (ModuleCat.of R (R ⧸ binomIdeal K c n)) =
      (((if p ∣ n - 1 then 2 * n else 2 * n - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  intro R
  by_cases hdvd : p ∣ n - 1
  · rw [if_pos hdvd]
    by_cases hn1 : n = 1
    · exact projDim_binomIdeal_dvd_eq1 p hc hn hdvd hn1
    · exact projDim_binomIdeal_dvd_ge2 p hc hn hdvd hn1
  · rw [if_neg hdvd]
    exact projDim_binomIdeal_not_dvd p hc hn hdvd

/-- Transfer `CharP R p` to `ULift.{u} R` via the ring isomorphism `ULift.ringEquiv`. -/
private lemma charP_ulift (p : ℕ) [CharP (ZMod p) p] : CharP (ULift.{u} (ZMod p)) p :=
  ⟨fun k => by
    rw [show (k : ULift.{u} (ZMod p)) = ULift.up (k : ZMod p) from rfl,
      show (0 : ULift.{u} (ZMod p)) = ULift.up (0 : ZMod p) from rfl]
    exact ⟨fun h => (CharP.cast_eq_zero_iff (ZMod p) p k).mp (congrArg ULift.down h),
      fun h => congrArg ULift.up ((CharP.cast_eq_zero_iff (ZMod p) p k).mpr h)⟩⟩

/-! ### Section 3: Main theorems and disproof of Conjecture 1.3 -/


/-- The `c x n` polynomial ring `K[x_{k, j} : 0 <= k < c, 0 <= j < n]`. -/
abbrev ChainRing (K : Type*) [Field K] (c n : ℕ) := MvPolynomial (Fin c × Fin n) K

/-- Invariance of an ideal chain under all injective column renamings (`Sym`-invariance). -/
def IsSymInvariant {K : Type*} [Field K] {c : ℕ}
    (I : ∀ n : ℕ, Ideal (ChainRing K c n)) : Prop :=
  ∀ (m n : ℕ), 0 < m → m ≤ n →
    ∀ (f : Fin m → Fin n), Function.Injective f →
      Ideal.map
        (MvPolynomial.rename (fun j : Fin c × Fin m => (j.1, f j.2)) :
          ChainRing K c m →ₐ[K] ChainRing K c n).toRingHom (I m) ≤ I n

/-- Invariance of an ideal chain under strictly increasing column renamings fixing the first `i`
columns (`Inc^i`-invariance, Le-Nagel-Nguyen-Roemer 2020). -/
def IsIncInvariant {K : Type*} [Field K] {c : ℕ} (i : ℕ)
    (I : ∀ n : ℕ, Ideal (ChainRing K c n)) : Prop :=
  ∀ (m n : ℕ), 0 < m → m ≤ n →
    ∀ (f : Fin m → Fin n), StrictMono f →
      (∀ j : Fin m, j.val < i → (f j).val = j.val) →
        Ideal.map
          (MvPolynomial.rename (fun j : Fin c × Fin m => (j.1, f j.2)) :
            ChainRing K c m →ₐ[K] ChainRing K c n).toRingHom (I m) ≤ I n

/-- Stabilization (finite generation up to symmetry) of an ideal chain under `Inc^i` at `r`. -/
def StabilizesInc {K : Type*} [Field K] {c : ℕ} (i r : ℕ)
    (I : ∀ n : ℕ, Ideal (ChainRing K c n)) : Prop :=
  ∀ n : ℕ, r ≤ n →
    I n = ⨆ (f : {g : Fin r → Fin n //
        StrictMono g ∧ ∀ j : Fin r, j.val < i → (g j).val = j.val}),
      Ideal.map
        (MvPolynomial.rename (fun j : Fin c × Fin r => (j.1, f.1 j.2)) :
          ChainRing K c r →ₐ[K] ChainRing K c n).toRingHom (I r)

/-- Stabilization (finite generation up to symmetry) of an ideal chain under `Sym` at index `r`. -/
def StabilizesSym {K : Type*} [Field K] {c : ℕ} (r : ℕ)
    (I : ∀ n : ℕ, Ideal (ChainRing K c n)) : Prop :=
  ∀ n : ℕ, r ≤ n →
    I n = ⨆ (f : {g : Fin r → Fin n // Function.Injective g}),
      Ideal.map
        (MvPolynomial.rename (fun j : Fin c × Fin r => (j.1, f.1 j.2)) :
          ChainRing K c r →ₐ[K] ChainRing K c n).toRingHom (I r)

/-- The homogeneous quadratic binomial ideal chain
`I_n = < x_a x_b, y_a x_a, y_b (x_a - x_d) (b != a, b != d) >` in `ChainRing K c n`, where
`x_a = X_{(0, a)}` and `y_a = X_{(1, a)}` for `c >= 2` (and `I_n = bot` for `c < 2`). -/
noncomputable def counterexampleChain (K : Type*) [Field K] (c n : ℕ) :
    Ideal (ChainRing K c n) :=
  Ideal.span
    {g | ∃ r₀ r₁ : Fin c, r₀.val = 0 ∧ r₁.val = 1 ∧
      ((∃ a b : Fin n, g = MvPolynomial.X (r₀, a) * MvPolynomial.X (r₀, b)) ∨
       (∃ a : Fin n, g = MvPolynomial.X (r₁, a) * MvPolynomial.X (r₀, a)) ∨
       (∃ b a d : Fin n, b ≠ a ∧ b ≠ d ∧
         g = MvPolynomial.X (r₁, b) * (MvPolynomial.X (r₀, a) - MvPolynomial.X (r₀, d))))}

/-- `counterexampleChain K c` is `Sym`-invariant (invariant under all injective column maps). -/
theorem isSymInvariant_counterexampleChain (K : Type*) [Field K] (c : ℕ) :
    IsSymInvariant (counterexampleChain K c) := by
  intro m n _ _ f hf
  rw [counterexampleChain, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨r₀, r₁, hr₀, hr₁, hgen⟩, rfl⟩
  refine Ideal.subset_span ⟨r₀, r₁, hr₀, hr₁, ?_⟩
  rcases hgen with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, a, d, hba, hbd, rfl⟩
  · left; refine ⟨f a, f b, ?_⟩
    simp [AlgHom.toRingHom_eq_coe, map_mul, MvPolynomial.rename_X]
  · right; left; refine ⟨f a, ?_⟩
    simp [AlgHom.toRingHom_eq_coe, map_mul, MvPolynomial.rename_X]
  · right; right
    refine ⟨f b, f a, f d, fun h => hba (hf h), fun h => hbd (hf h), ?_⟩
    simp [AlgHom.toRingHom_eq_coe, map_mul, map_sub, MvPolynomial.rename_X]

/-- `counterexampleChain K c` is `Inc^i`-invariant for every shift parameter `i : ℕ`. -/
theorem isIncInvariant_counterexampleChain (K : Type*) [Field K] (c i : ℕ) :
    IsIncInvariant i (counterexampleChain K c) :=
  fun m n hm hmn f hf _ => isSymInvariant_counterexampleChain K c m n hm hmn f hf.injective

/-- `counterexampleChain K c` is finitely generated up to `Inc^i`-symmetry, stabilizing at index
`i + 3` for every `i : ℕ` (and in particular at index `3` for `Inc = Inc^0`). -/
theorem stabilizesInc_counterexampleChain (K : Type*) [Field K] (c i : ℕ) :
    StabilizesInc i (i + 3) (counterexampleChain K c) := by
  classical
  intro n hn
  refine le_antisymm ?_ (iSup_le fun f =>
    isIncInvariant_counterexampleChain K c i (i + 3) n (by omega) hn f.1 f.2.1 f.2.2)
  rw [counterexampleChain, Ideal.span_le]
  have hcover : ∀ u v w : Fin n,
      ∃ g : Fin (i + 3) → Fin n,
        (StrictMono g ∧ ∀ j : Fin (i + 3), j.val < i → (g j).val = j.val) ∧
        u ∈ Set.range g ∧ v ∈ Set.range g ∧ w ∈ Set.range g := by
    intro u v w
    let pre : Finset (Fin n) := Finset.univ.filter fun x : Fin n => x.val < i
    have hpre_card : pre.card = i := by
      let emb : Fin i ↪ Fin n := ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
      have hpre_eq : pre = Finset.univ.map emb := by
        ext x; simp only [pre, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
      rw [hpre_eq, Finset.card_map, Finset.card_fin]
    let S : Finset (Fin n) := insert u (insert v (insert w pre))
    have hScard : S.card ≤ i + 3 := by
      have h1 := Finset.card_insert_le u (insert v (insert w pre))
      have h2 := Finset.card_insert_le v (insert w pre)
      have h3 := Finset.card_insert_le w pre
      dsimp only [S]; omega
    obtain ⟨T, hST, hTcard⟩ :=
      Finset.exists_superset_card_eq hScard (by rw [Fintype.card_fin]; exact hn)
    let g := T.orderEmbOfFin hTcard
    have hgrange : Set.range g = (T : Set (Fin n)) := Finset.range_orderEmbOfFin T hTcard
    have hgfix : ∀ m : ℕ, ∀ hm : m < i, (g ⟨m, by omega⟩).val = m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm
        have hmem : (⟨m, by omega⟩ : Fin n) ∈ (T : Set (Fin n)) :=
          hST (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))))
        rw [← hgrange] at hmem
        obtain ⟨k, hk⟩ := hmem
        have hgle : m ≤ (g ⟨m, by omega⟩).val := by
          have hstep : ∀ t : ℕ, ∀ ht : t < i + 3, t ≤ (g ⟨t, ht⟩).val := by
            intro t; induction t with
            | zero => exact fun _ => Nat.zero_le _
            | succ t iht =>
              intro ht
              have h1 := iht (by omega)
              have h2 : (g ⟨t, by omega⟩).val < (g ⟨t + 1, ht⟩).val :=
                Fin.lt_def.mp (g.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self t)))
              omega
          exact hstep m (by omega)
        have hgk : (g k).val = m := congrArg Fin.val hk
        rcases lt_trichotomy k.val m with hlt | heq | hgt
        · have hik := ih k.val hlt (by omega)
          have hkeq : (⟨k.val, by omega⟩ : Fin (i + 3)) = k := Fin.ext rfl
          rw [hkeq] at hik; omega
        · have hkeq : (⟨m, by omega⟩ : Fin (i + 3)) = k := Fin.ext heq.symm
          rw [hkeq, hgk]
        · have hlt' : (⟨m, by omega⟩ : Fin (i + 3)) < k := Fin.lt_def.mpr hgt
          have : (g ⟨m, by omega⟩).val < (g k).val := g.strictMono hlt'
          omega
    refine ⟨g, ⟨g.strictMono, fun j hj => hgfix j.val hj⟩, ?_, ?_, ?_⟩
    · rw [hgrange]; exact hST (Finset.mem_insert_self u _)
    · rw [hgrange]; exact hST (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
    · rw [hgrange]; exact hST (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self w _)))
  rintro _ ⟨r₀, r₁, hr₀, hr₁, hgen⟩
  rcases hgen with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, a, d, hba, hbd, rfl⟩
  · obtain ⟨g, hg, ⟨a', rfl⟩, ⟨b', rfl⟩, _⟩ := hcover a b a
    let gf : {f : Fin (i + 3) → Fin n //
        StrictMono f ∧ ∀ j : Fin (i + 3), j.val < i → (f j).val = j.val} :=
      Subtype.mk g hg
    refine Submodule.mem_iSup_of_mem gf ?_
    have hg0 : (MvPolynomial.X (r₀, a') * MvPolynomial.X (r₀, b') : ChainRing K c (i + 3)) ∈
        counterexampleChain K c (i + 3) :=
      Ideal.subset_span ⟨r₀, r₁, hr₀, hr₁, Or.inl ⟨a', b', rfl⟩⟩
    have h := Ideal.mem_map_of_mem
      (f := (MvPolynomial.rename (fun j : Fin c × Fin (i + 3) => (j.1, g j.2)) :
        ChainRing K c (i + 3) →ₐ[K] ChainRing K c n).toRingHom) hg0
    simpa [AlgHom.toRingHom_eq_coe, map_mul, MvPolynomial.rename_X] using h
  · obtain ⟨g, hg, ⟨a', rfl⟩, _, _⟩ := hcover a a a
    let gf : {f : Fin (i + 3) → Fin n //
        StrictMono f ∧ ∀ j : Fin (i + 3), j.val < i → (f j).val = j.val} :=
      Subtype.mk g hg
    refine Submodule.mem_iSup_of_mem gf ?_
    have hg0 : (MvPolynomial.X (r₁, a') * MvPolynomial.X (r₀, a') : ChainRing K c (i + 3)) ∈
        counterexampleChain K c (i + 3) :=
      Ideal.subset_span ⟨r₀, r₁, hr₀, hr₁, Or.inr (Or.inl ⟨a', rfl⟩)⟩
    have h := Ideal.mem_map_of_mem
      (f := (MvPolynomial.rename (fun j : Fin c × Fin (i + 3) => (j.1, g j.2)) :
        ChainRing K c (i + 3) →ₐ[K] ChainRing K c n).toRingHom) hg0
    simpa [AlgHom.toRingHom_eq_coe, map_mul, MvPolynomial.rename_X] using h
  · obtain ⟨g, hg, ⟨b', rfl⟩, ⟨a', rfl⟩, ⟨d', rfl⟩⟩ := hcover b a d
    let gf : {f : Fin (i + 3) → Fin n //
        StrictMono f ∧ ∀ j : Fin (i + 3), j.val < i → (f j).val = j.val} :=
      Subtype.mk g hg
    refine Submodule.mem_iSup_of_mem gf ?_
    have hg0 : (MvPolynomial.X (r₁, b') *
          (MvPolynomial.X (r₀, a') - MvPolynomial.X (r₀, d')) : ChainRing K c (i + 3)) ∈
        counterexampleChain K c (i + 3) :=
      Ideal.subset_span ⟨r₀, r₁, hr₀, hr₁, Or.inr (Or.inr
        ⟨b', a', d', fun e => hba (congrArg g e), fun e => hbd (congrArg g e), rfl⟩)⟩
    have h := Ideal.mem_map_of_mem
      (f := (MvPolynomial.rename (fun j : Fin c × Fin (i + 3) => (j.1, g j.2)) :
        ChainRing K c (i + 3) →ₐ[K] ChainRing K c n).toRingHom) hg0
    simpa [AlgHom.toRingHom_eq_coe, map_mul, map_sub, MvPolynomial.rename_X] using h

/-- `counterexampleChain K c` stabilizes under the full symmetric monoid `Sym` at index `3`. -/
theorem stabilizesSym_counterexampleChain (K : Type*) [Field K] (c : ℕ) :
    StabilizesSym 3 (counterexampleChain K c) := by
  intro n hn
  refine le_antisymm ?_ (iSup_le fun f =>
    isSymInvariant_counterexampleChain K c 3 n (by omega) hn f.1 f.2)
  have h0 := stabilizesInc_counterexampleChain K c 0 n (by simpa using hn)
  change counterexampleChain K c n ≤ _
  rw [show counterexampleChain K c n = _ from h0]
  exact iSup_le fun f => le_iSup_of_le ⟨f.1, f.2.1.injective⟩ le_rfl

/-- Every ideal `counterexampleChain K c n` is proper (`I_n ≠ ⊤`). -/
theorem proper_counterexampleChain (K : Type*) [Field K] (c n : ℕ) :
    counterexampleChain K c n ≠ ⊤ := fun htop =>
  one_not_mem_varIdeal {idx : Fin c × Fin n | idx.1.val = 0}
    (binomIdeal_le_row0 (htop ▸ Submodule.mem_top))

/-- Exact period-`p` quasi-linear projective dimension of `counterexampleChain K c n`:
for every prime `p`, every field `K` of characteristic `p`, every `c >= 2`, and every `n >= 1`,
`pd_{R_{c, n}}(R_{c, n} / I_n) = 2 * n` if `p | (n - 1)`, and `2 * n - 1` otherwise. -/
theorem projectiveDimension_counterexampleChain (K : Type u) [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) :
    CategoryTheory.projectiveDimension
      (ModuleCat.of (ChainRing K c n) (ChainRing K c n ⧸ counterexampleChain K c n)) =
        (((if p ∣ n - 1 then 2 * n else 2 * n - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
  projDim_binomIdeal p hc hn

/-- Over every field `K` of every prime characteristic `p` and for every `c >= 2`, the projective
dimension `n |-> pd_{R_{c, n}}(R_{c, n} / I_n)` of the `Sym`-invariant (and hence `Inc^i`-invariant
for every `i >= 0`) proper chain `counterexampleChain K c` is not eventually linear. -/
theorem not_eventuallyLinear_counterexampleChain (K : Type u) [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] {c : ℕ} (hc : 2 ≤ c) :
    ¬ ∃ (a b : ℤ) (N : ℕ), 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∃ d : ℕ,
        CategoryTheory.projectiveDimension
          (ModuleCat.of (ChainRing K c n) (ChainRing K c n ⧸ counterexampleChain K c n)) =
            ((d : ℕ∞) : WithBot ℕ∞) ∧
        (d : ℤ) = a * (n : ℤ) + b := by
  rintro ⟨a, b, N, hN, hlin⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  have heval : ∀ n : ℕ, N ≤ n →
      ((if p ∣ n - 1 then 2 * n else 2 * n - 1 : ℕ) : ℤ) = a * (n : ℤ) + b := by
    intro n hn
    obtain ⟨d, hd, hdeq⟩ := hlin n hn
    rw [projectiveDimension_counterexampleChain K p hc (by omega)] at hd
    have hnat : (if p ∣ n - 1 then 2 * n else 2 * n - 1) = d :=
      ENat.natCast_inj.mp (WithBot.coe_inj.mp hd)
    rw [hnat, hdeq]
  clear hlin
  let n₀ : ℕ := p * N + 1
  have hn0_ge : N ≤ n₀ := by
    have hle : 1 * N ≤ p * N := Nat.mul_le_mul_right N (by omega)
    dsimp only [n₀]; omega
  have hd0 : p ∣ n₀ - 1 := ⟨N, rfl⟩
  have hnd1 : ¬ p ∣ (n₀ + 1) - 1 := by
    intro h
    have hsub : (n₀ + 1) - 1 = p * N + 1 := rfl
    rw [hsub] at h
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p N)).mp h
    exact hp.out.not_dvd_one h1
  have hd2 : p ∣ (n₀ + p) - 1 := ⟨N + 1, by
    dsimp only [n₀]; rw [Nat.mul_add, Nat.mul_one]; omega⟩
  have e0 := heval n₀ hn0_ge
  have e1 := heval (n₀ + 1) (by omega)
  have e2 := heval (n₀ + p) (by omega)
  rw [if_pos hd0] at e0
  rw [if_neg hnd1] at e1
  rw [if_pos hd2] at e2
  have hn0_pos : 1 ≤ n₀ := by dsimp only [n₀]; omega
  have hmul1 : a * ((n₀ + 1 : ℕ) : ℤ) = a * (n₀ : ℤ) + a := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have ha1 : a = 1 := by omega
  rw [ha1, one_mul] at e0 e2
  omega

/-- Disproof of Conjecture 1.3 of Le, Nagel, Nguyen, and Roemer (2020) and Conjecture 1.1(i) of
Le and Nguyen (2026): it is false that for every field `K`, every `c > 0`, every `i >= 0`, and
every `Inc^i`-invariant chain `(I_n)_{n >= 1}` of proper ideals in `R_{c, n}`, the projective
dimension `pd_{R_{c, n}}(R_{c, n} / I_n)` is eventually a linear function `a * n + b`. -/
theorem not_arxiv_1809_06877 :
    ¬ (∀ (K : Type u) [Field K] (c i : ℕ), 0 < c →
        ∀ I : (n : ℕ) → Ideal (ChainRing K c n),
          IsIncInvariant i I → (∀ n : ℕ, 0 < n → I n ≠ ⊤) →
            ∃ (a b : ℤ) (N : ℕ), 0 < N ∧
              ∀ n : ℕ, N ≤ n → ∃ d : ℕ,
                CategoryTheory.projectiveDimension
                  (ModuleCat.of (ChainRing K c n) (ChainRing K c n ⧸ I n)) =
                    ((d : ℕ∞) : WithBot ℕ∞) ∧
                (d : ℤ) = a * (n : ℤ) + b) := by
  intro hconj
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let fld : Field (ULift.{u} (ZMod 2)) := inferInstance
  have hchar : @CharP (ULift.{u} (ZMod 2)) fld.toAddMonoidWithOne 2 := charP_ulift 2
  exact @not_eventuallyLinear_counterexampleChain (ULift.{u} (ZMod 2)) fld 2 hprime hchar 2
    (by omega)
    (@hconj (ULift.{u} (ZMod 2)) fld 2 0 (by omega)
      (@counterexampleChain (ULift.{u} (ZMod 2)) fld 2)
      (@isIncInvariant_counterexampleChain (ULift.{u} (ZMod 2)) fld 2 0)
      (fun n _ => @proper_counterexampleChain (ULift.{u} (ZMod 2)) fld 2 n))

end Arxiv180906877

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1809_06877.main) :=
  Arxiv180906877.not_arxiv_1809_06877
