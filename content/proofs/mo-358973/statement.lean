import Mathlib

/-!
# Powers of the Euler class for torsion-free finitely generated subgroups of Homeo₊(S¹)

Source: https://mathoverflow.net/questions/358973 (Sam Nariman, CC BY-SA 4.0).

For any subgroup `G` of the group `Homeo₊(S¹)` of orientation-preserving homeomorphisms of the
circle `S¹ = ℝ / ℤ` (`AddCircle (1 : ℝ)`), the universal central extension
`0 → ℤ → Homeõ₊(S¹) → Homeo₊(S¹) → 1` pulls back to a central extension of `G` by `ℤ`,
classified by the Euler class `χ ∈ H²(G; ℤ)`. Using the canonical normalized section sending
each `g ∈ Homeo₊(S¹)` to its unique orientation-preserving lift `g̃ : ℝ ≃ₜ ℝ` with `g̃(0) ∈ [0, 1)`,
`χ` is represented by the inhomogeneous 2-cocycle `c(g₀, g₁) = ⌊g̃₀(g̃₁(0))⌋ ∈ ℤ`, and its
`k`-th cup power `χ^k ∈ H^{2k}(G; ℤ)` is represented by the `k`-fold Alexander-Whitney cup
product of `c` in `groupCohomology (Rep.trivial ℤ G ℤ) (2 * k)`.

The post asks two related questions:
1. Does there exist a torsion-free, finitely generated subgroup `G ⊂ Homeo₊(S¹)` such that
   `χ^k ≠ 0` in `H^{2k}(G; ℤ)` for all `k`?
2. What is the threshold `k` for which `χ^k ≠ 0` in `H^{2k}(Tor_g^1; ℚ)` for the Torelli group
   `Tor_g^1`, and is it less than `g - 1`?

`theorem main` formalizes Question 1: there exists a finitely generated, torsion-free subgroup
`G` of `Homeo₊(S¹)` such that `χ^k ≠ 0` in `H^{2k}(G; ℤ)` for every `k : ℕ`.
Not stated here: Question 2 (the open-ended threshold question for the Torelli group `Tor_g^1`).
Note also that the post writes `Homeo(S¹)` where orientation-preserving homeomorphisms
`Homeo₊(S¹)` are meant (as reflected in the untwisted integer coefficients `H²(G; ℤ)` and the
examples of Thompson's group `T` and `Γ_g^1`); every subgroup of `Homeo₊(S¹)` is in particular
a subgroup of `Homeo(S¹)`.
-/

namespace OMA.S_mo_358973

open CategoryTheory groupCohomology

/-- An orientation-preserving lift of a homeomorphism `f` of `S¹ = ℝ / ℤ` is a strictly increasing
homeomorphism `F : ℝ ≃ₜ ℝ` commuting with translation by `1` and covering `f`. -/
def IsOrientationPreservingLift (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ))
    (F : ℝ ≃ₜ ℝ) : Prop :=
  StrictMono F ∧
  (∀ x : ℝ, F (x + 1) = F x + 1) ∧
  (∀ x : ℝ, (F x : AddCircle (1 : ℝ)) = f (x : AddCircle (1 : ℝ)))

/-- The group `Homeo₊(S¹)` of orientation-preserving homeomorphisms of `S¹ = ℝ / ℤ`, defined as
the subgroup of `Homeomorph (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ))` consisting of homeomorphisms
that admit an orientation-preserving lift to `ℝ`. -/
def HomeoPlusS1 : Subgroup (AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) where
  carrier := { f | ∃ F : ℝ ≃ₜ ℝ, IsOrientationPreservingLift f F }
  one_mem' := ⟨Homeomorph.refl ℝ, strictMono_id, fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨F, hFmono, hFper, hFcov⟩ ⟨G, hGmono, hGper, hGcov⟩
    refine ⟨G.trans F, hFmono.comp hGmono, ?_, ?_⟩
    · intro x
      simp [Homeomorph.trans_apply, hGper, hFper]
    · intro x
      simp [Homeomorph.trans_apply, Homeomorph.mul_apply, hFcov, hGcov]
  inv_mem' := by
    rintro f ⟨F, hFmono, hFper, hFcov⟩
    refine ⟨F.symm, ?_, ?_, ?_⟩
    · intro a b hab
      by_contra h
      have hle : F.symm b ≤ F.symm a := le_of_not_gt h
      have := hFmono.monotone hle
      rw [F.apply_symm_apply, F.apply_symm_apply] at this
      exact not_lt_of_ge this hab
    · intro x
      apply F.injective
      rw [F.apply_symm_apply, hFper, F.apply_symm_apply]
    · intro x
      apply f.injective
      rw [← hFcov (F.symm x), F.apply_symm_apply]
      exact (f.apply_symm_apply (x : AddCircle (1 : ℝ))).symm

/-- The canonical lift of `f ∈ Homeo₊(S¹)` to `ℝ ≃ₜ ℝ`, uniquely normalized by `0 ≤ F 0 < 1`. -/
noncomputable def canonicalLift (f : HomeoPlusS1) : ℝ ≃ₜ ℝ :=
  Classical.choose (show ∃ F : ℝ ≃ₜ ℝ, IsOrientationPreservingLift f.1 F ∧ 0 ≤ F 0 ∧ F 0 < 1 by
    rcases f.2 with ⟨F₀, hmono, hper, hcov⟩
    let n : ℤ := ⌊F₀ 0⌋
    let shift : ℝ ≃ₜ ℝ := Homeomorph.addRight (-(n : ℝ))
    have hshift : ∀ t : ℝ, shift t = t + -(n : ℝ) := fun _ => rfl
    refine ⟨F₀.trans shift, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b hab
      simp only [Homeomorph.trans_apply, hshift]
      linarith [hmono hab]
    · intro x
      simp only [Homeomorph.trans_apply, hshift, hper]
      ring
    · intro x
      simp only [Homeomorph.trans_apply, hshift]
      have h1 : ((F₀ x + -(n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (F₀ x : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨n, by simp⟩
      rw [h1, hcov]
    · simp only [Homeomorph.trans_apply, hshift, n]
      linarith [Int.floor_le (F₀ 0)]
    · simp only [Homeomorph.trans_apply, hshift, n]
      linarith [Int.lt_floor_add_one (F₀ 0)])

/-- The inhomogeneous Euler 2-cocycle of a subgroup `G ≤ Homeo₊(S¹)` with coefficients in `ℤ`,
given by `c(g₀, g₁) = ⌊g̃₀(g̃₁(0))⌋` where `g̃` is `canonicalLift g`. -/
noncomputable def eulerCocycle (G : Subgroup HomeoPlusS1) :
    (Fin 2 → G) → (Rep.trivial ℤ G ℤ) :=
  fun g => ⌊canonicalLift (g 0).1 (canonicalLift (g 1).1 0)⌋

/-- The Alexander-Whitney cup product on inhomogeneous cochains with trivial `ℤ`-coefficients. -/
def cochainCup {G : Type} [Group G] {p q : ℕ}
    (f : (Fin p → G) → (Rep.trivial ℤ G ℤ))
    (h : (Fin q → G) → (Rep.trivial ℤ G ℤ)) :
    (Fin (p + q) → G) → (Rep.trivial ℤ G ℤ) :=
  fun g => f (fun i => g (Fin.castAdd q i)) * h (fun j => g (Fin.natAdd p j))

/-- The `k`-fold cup power of the Euler 2-cocycle of `G ≤ Homeo₊(S¹)`. -/
noncomputable def eulerCocyclePow (G : Subgroup HomeoPlusS1) :
    (k : ℕ) → (Fin (2 * k) → G) → (Rep.trivial ℤ G ℤ)
  | 0 => fun _ => (1 : ℤ)
  | k + 1 => cochainCup (eulerCocyclePow G k) (eulerCocycle G)

/-- The `k`-th power `χ^k` of the Euler class of `G ≤ Homeo₊(S¹)` in `H^{2k}(G; ℤ)`. -/
noncomputable def eulerClassPow (G : Subgroup HomeoPlusS1) (k : ℕ) :
    groupCohomology (Rep.trivial ℤ G ℤ) (2 * k) :=
  groupCohomology.π (Rep.trivial ℤ G ℤ) (2 * k)
    (groupCohomology.cocyclesMk (eulerCocyclePow G k) (by
      have hspec : ∀ f : HomeoPlusS1,
          IsOrientationPreservingLift f.1 (canonicalLift f) ∧
          0 ≤ canonicalLift f 0 ∧ canonicalLift f 0 < 1 := fun f =>
        Classical.choose_spec (show ∃ F : ℝ ≃ₜ ℝ,
          IsOrientationPreservingLift f.1 F ∧ 0 ≤ F 0 ∧ F 0 < 1 by
            rcases f.2 with ⟨F₀, hmono, hper, hcov⟩
            let n : ℤ := ⌊F₀ 0⌋
            let shift : ℝ ≃ₜ ℝ := Homeomorph.addRight (-(n : ℝ))
            have hshift : ∀ t : ℝ, shift t = t + -(n : ℝ) := fun _ => rfl
            refine ⟨F₀.trans shift, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
            · intro a b hab
              simp only [Homeomorph.trans_apply, hshift]
              linarith [hmono hab]
            · intro x
              simp only [Homeomorph.trans_apply, hshift, hper]
              ring
            · intro x
              simp only [Homeomorph.trans_apply, hshift]
              have h1 : ((F₀ x + -(n : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
                  (F₀ x : AddCircle (1 : ℝ)) := by
                rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
                exact ⟨n, by simp⟩
              rw [h1, hcov]
            · simp only [Homeomorph.trans_apply, hshift, n]
              linarith [Int.floor_le (F₀ 0)]
            · simp only [Homeomorph.trans_apply, hshift, n]
              linarith [Int.lt_floor_add_one (F₀ 0)])
      have hper_int : ∀ (F : ℝ ≃ₜ ℝ), (∀ x : ℝ, F (x + 1) = F x + 1) →
          ∀ (m : ℤ) (x : ℝ), F (x + m) = F x + m := by
        intro F hper m
        induction m using Int.induction_on with
        | zero => intro x; simp
        | succ n ih =>
          intro x
          have h1 : x + ((n : ℤ) + 1 : ℤ) = (x + (n : ℤ)) + 1 := by push_cast; ring
          rw [h1, hper, ih x]; push_cast; ring
        | pred n ih =>
          intro x
          have h1 : F (x + (-(n : ℤ) - 1 : ℤ)) + 1 = F ((x + (-(n : ℤ) - 1 : ℤ)) + 1) :=
            (hper _).symm
          have h2 : (x + (-(n : ℤ) - 1 : ℤ)) + 1 = x + (-(n : ℤ) : ℤ) := by push_cast; ring
          rw [h2, ih x] at h1
          push_cast at h1 ⊢
          linarith
      have hdiff_const : ∀ (f : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) (F₁ F₂ : ℝ ≃ₜ ℝ),
          IsOrientationPreservingLift f F₁ → IsOrientationPreservingLift f F₂ →
          ∃ m : ℤ, ∀ x : ℝ, F₁ x = F₂ x + m := by
        intro f F₁ F₂ h₁ h₂
        have hint : ∀ x : ℝ, ∃ m : ℤ, F₁ x - F₂ x = m := by
          intro x
          have hq : (F₁ x : AddCircle (1 : ℝ)) = (F₂ x : AddCircle (1 : ℝ)) := by
            rw [h₁.2.2, h₂.2.2]
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
          rcases hq with ⟨m, hm⟩
          refine ⟨-m, ?_⟩
          have : (m : ℝ) = -(F₁ x) + F₂ x := by simpa using hm
          push_cast; linarith
        rcases hint 0 with ⟨m₀, hm₀⟩
        refine ⟨m₀, fun x => ?_⟩
        by_contra hne
        rcases hint x with ⟨m₁, hm₁⟩
        have hmne : m₁ ≠ m₀ := by
          intro heq; subst heq; apply hne; linarith
        have hcont : Continuous (fun t : ℝ => F₁ t - F₂ t) :=
          F₁.continuous.sub F₂.continuous
        have hmid : ∃ y : ℝ, F₁ y - F₂ y = (min m₀ m₁ : ℤ) + (1 / 2 : ℝ) := by
          have hlt : min m₀ m₁ < max m₀ m₁ := by
            rcases lt_or_gt_of_ne hmne with h | h
            · simp [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
            · simp [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
          have hstep : ((min m₀ m₁ : ℤ) : ℝ) + 1 ≤ ((max m₀ m₁ : ℤ) : ℝ) := by
            exact_mod_cast Int.add_one_le_of_lt hlt
          have hmem : ∀ a b : ℤ, a < b →
              ((min a b : ℤ) : ℝ) + (1 / 2 : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := by
            intro a b hab
            have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hab
            rw [min_eq_left (le_of_lt hab)]
            exact ⟨by linarith, by linarith⟩
          rcases le_total 0 x with h0x | hx0
          · rcases lt_or_gt_of_ne hmne with hm | hm
            · have hmem' : ((min m₀ m₁ : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc (F₁ x - F₂ x) (F₁ 0 - F₂ 0) := by
                rw [hm₀, hm₁, min_comm]; exact hmem m₁ m₀ hm
              rcases intermediate_value_Icc' h0x hcont.continuousOn hmem' with ⟨y, _, hy⟩
              exact ⟨y, hy⟩
            · have hmem' : ((min m₀ m₁ : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc (F₁ 0 - F₂ 0) (F₁ x - F₂ x) := by
                rw [hm₀, hm₁]; exact hmem m₀ m₁ hm
              rcases intermediate_value_Icc h0x hcont.continuousOn hmem' with ⟨y, _, hy⟩
              exact ⟨y, hy⟩
          · rcases lt_or_gt_of_ne hmne with hm | hm
            · have hmem' : ((min m₀ m₁ : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc (F₁ x - F₂ x) (F₁ 0 - F₂ 0) := by
                rw [hm₀, hm₁, min_comm]; exact hmem m₁ m₀ hm
              rcases intermediate_value_Icc hx0 hcont.continuousOn hmem' with ⟨y, _, hy⟩
              exact ⟨y, hy⟩
            · have hmem' : ((min m₀ m₁ : ℤ) : ℝ) + 1 / 2 ∈ Set.Icc (F₁ 0 - F₂ 0) (F₁ x - F₂ x) := by
                rw [hm₀, hm₁]; exact hmem m₀ m₁ hm
              rcases intermediate_value_Icc' hx0 hcont.continuousOn hmem' with ⟨y, _, hy⟩
              exact ⟨y, hy⟩
        rcases hmid with ⟨y, hy⟩
        rcases hint y with ⟨my, hmy⟩
        let m : ℤ := min m₀ m₁
        have hm_eq : (my : ℝ) = (m : ℝ) + 1 / 2 := by
          dsimp [m]; linarith
        have h2 : (2 * my : ℤ) = 2 * m + 1 := by
          have : ((2 * my : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      have hcomp_lift : ∀ (a b : G) (x : ℝ),
          canonicalLift a.1 (canonicalLift b.1 x) =
            canonicalLift (a * b).1 x + (eulerCocycle G ![a, b] : ℝ) := by
        intro a b x
        have ha := hspec a.1
        have hb := hspec b.1
        have hab := hspec (a * b).1
        have hcomp : IsOrientationPreservingLift (a * b).1.1
            ((canonicalLift b.1).trans (canonicalLift a.1)) := by
          refine ⟨ha.1.1.comp hb.1.1, fun t => ?_, fun t => ?_⟩
          · simp [Homeomorph.trans_apply, hb.1.2.1, ha.1.2.1]
          · simp [Homeomorph.trans_apply, Homeomorph.mul_apply, ha.1.2.2, hb.1.2.2]
        rcases hdiff_const (a * b).1.1 ((canonicalLift b.1).trans (canonicalLift a.1))
            (canonicalLift (a * b).1) hcomp hab.1 with ⟨m, hm⟩
        have hm0 := hm 0
        simp only [Homeomorph.trans_apply] at hm0
        have hm_eq : eulerCocycle G ![a, b] = m := by
          change ⌊canonicalLift a.1 (canonicalLift b.1 0)⌋ = m
          rw [Int.floor_eq_iff, hm0]
          exact ⟨by linarith [hab.2.1], by linarith [hab.2.2]⟩
        rw [hm_eq]
        simpa [Homeomorph.trans_apply] using hm x
      have heuler_cocycle : inhomogeneousCochains.d (Rep.trivial ℤ G ℤ) 2 (eulerCocycle G) = 0 := by
        ext g
        simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply]
        change (eulerCocycle G fun i => g i.succ) +
          (∑ x : Fin 3, (-1 : ℤ) ^ ((x : ℕ) + 1) •
            eulerCocycle G (Fin.contractNth x (· * ·) g)) = 0
        rw [Fin.sum_univ_three]
        have h0 : (fun i : Fin 2 => g i.succ) = ![g 1, g 2] := by
          funext i; fin_cases i <;> rfl
        have hc0 : Fin.contractNth (0 : Fin 3) (· * ·) g = ![g 0 * g 1, g 2] := by
          funext i; fin_cases i <;> simp [Fin.contractNth]
        have hc1 : Fin.contractNth (1 : Fin 3) (· * ·) g = ![g 0, g 1 * g 2] := by
          funext i; fin_cases i <;> simp [Fin.contractNth]
        have hc2 : Fin.contractNth (2 : Fin 3) (· * ·) g = ![g 0, g 1] := by
          funext i; fin_cases i <;> simp [Fin.contractNth]
        rw [h0, hc0, hc1, hc2]
        have hp1 : (-1 : ℤ) ^ ((0 : Fin 3).val + 1) = -1 := by decide
        have hp2 : (-1 : ℤ) ^ ((1 : Fin 3).val + 1) = 1 := by decide
        have hp3 : (-1 : ℤ) ^ ((2 : Fin 3).val + 1) = -1 := by decide
        rw [hp1, hp2, hp3]
        change eulerCocycle G ![g 1, g 2] + ((-1 : ℤ) * eulerCocycle G ![g 0 * g 1, g 2] +
            (1 : ℤ) * eulerCocycle G ![g 0, g 1 * g 2] +
            (-1 : ℤ) * eulerCocycle G ![g 0, g 1]) = 0
        have h1 : canonicalLift (g 0).1 (canonicalLift (g 1).1 (canonicalLift (g 2).1 0)) =
            canonicalLift (g 0 * g 1 * g 2).1 0 +
              (eulerCocycle G ![g 0 * g 1, g 2] : ℝ) + (eulerCocycle G ![g 0, g 1] : ℝ) := by
          rw [hcomp_lift (g 0) (g 1), hcomp_lift (g 0 * g 1) (g 2)]
        have h2 : canonicalLift (g 0).1 (canonicalLift (g 1).1 (canonicalLift (g 2).1 0)) =
            canonicalLift (g 0 * (g 1 * g 2)).1 0 +
              (eulerCocycle G ![g 0, g 1 * g 2] : ℝ) + (eulerCocycle G ![g 1, g 2] : ℝ) := by
          rw [hcomp_lift (g 1) (g 2), hper_int _ (hspec (g 0).1).1.2.1,
            hcomp_lift (g 0) (g 1 * g 2)]
        rw [mul_assoc] at h1
        have hreal : ((eulerCocycle G ![g 1, g 2] + ((-1 : ℤ) * eulerCocycle G ![g 0 * g 1, g 2] +
            (1 : ℤ) * eulerCocycle G ![g 0, g 1 * g 2] +
            (-1 : ℤ) * eulerCocycle G ![g 0, g 1]) : ℤ) : ℝ) = 0 := by
          push_cast; linarith
        exact_mod_cast hreal
      have hcup_cocycle : ∀ {p q : ℕ}
          (f : (Fin p → G) → (Rep.trivial ℤ G ℤ))
          (h : (Fin q → G) → (Rep.trivial ℤ G ℤ)),
          inhomogeneousCochains.d (Rep.trivial ℤ G ℤ) p f = 0 →
          inhomogeneousCochains.d (Rep.trivial ℤ G ℤ) q h = 0 →
          inhomogeneousCochains.d (Rep.trivial ℤ G ℤ) (p + q) (cochainCup f h) = 0 := by
        intro p q f h hf hh
        ext g
        simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply]
        let gL : Fin (p + 1) → G := fun i => g ⟨i.1, by omega⟩
        let gR : Fin (q + 1) → G := fun j => g ⟨p + j.1, by omega⟩
        have hf0 := congr_fun hf gL
        have hh0 := congr_fun hh gR
        simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply] at hf0 hh0
        have hsplit : (∑ j : Fin (p + q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
              cochainCup f h (Fin.contractNth j (· * ·) g)) =
            (∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) •
              cochainCup f h (Fin.contractNth ⟨j.1, by omega⟩ (· * ·) g)) +
            (∑ j : Fin (q + 1), (-1 : ℤ) ^ (p + (j : ℕ) + 1) •
              cochainCup f h (Fin.contractNth ⟨p + j.1, by omega⟩ (· * ·) g)) := by
          have hadd : p + (q + 1) = p + q + 1 := by omega
          let e : Fin (p + (q + 1)) ≃ Fin (p + q + 1) := finCongr hadd
          rw [← Equiv.sum_comp e, Fin.sum_univ_add]
          rfl
        rw [hsplit]
        have h1 : cochainCup f h (fun i => g i.succ) =
            f (fun i => gL i.succ) * h (fun j => gR j.succ) := by
          unfold cochainCup
          refine congrArg₂ (· * ·) (congrArg f (funext fun i => ?_))
            (congrArg h (funext fun j => ?_))
          · exact congrArg g (Fin.ext (by simp))
          · exact congrArg g (Fin.ext (by simp; omega))
        have h2 : ∀ j : Fin p,
            cochainCup f h (Fin.contractNth ⟨j.1, by omega⟩ (· * ·) g) =
              f (Fin.contractNth j.castSucc (· * ·) gL) * h (fun k => gR k.succ) := by
          intro j
          unfold cochainCup
          refine congrArg₂ (· * ·) (congrArg f (funext fun i => ?_))
            (congrArg h (funext fun k => ?_))
          · simp only [Fin.contractNth, Fin.val_castAdd, Fin.val_castSucc, gL]
            by_cases hlt : i.1 < j.1
            · rw [if_pos hlt, if_pos hlt]; exact congrArg g (Fin.ext rfl)
            · by_cases heq : i.1 = j.1
              · rw [if_neg hlt, if_pos heq, if_neg hlt, if_pos heq]
                exact congrArg₂ (· * ·) (congrArg g (Fin.ext rfl)) (congrArg g (Fin.ext (by simp)))
              · rw [if_neg hlt, if_neg heq, if_neg hlt, if_neg heq]
                exact congrArg g (Fin.ext (by simp))
          · simp only [Fin.contractNth, Fin.val_natAdd, gR]
            have hne1 : ¬ (p + k.1 < j.1) := by omega
            have hne2 : ¬ (p + k.1 = j.1) := by omega
            rw [if_neg hne1, if_neg hne2]
            exact congrArg g (Fin.ext (by simp; omega))
        have h3 : ∀ j : Fin (q + 1),
            cochainCup f h (Fin.contractNth ⟨p + j.1, by omega⟩ (· * ·) g) =
              f (fun i => gL i.castSucc) * h (Fin.contractNth j (· * ·) gR) := by
          intro j
          unfold cochainCup
          refine congrArg₂ (· * ·) (congrArg f (funext fun i => ?_))
            (congrArg h (funext fun k => ?_))
          · simp only [Fin.contractNth, Fin.val_castAdd, gL]
            have hlt1 : i.1 < p + j.1 := by omega
            rw [if_pos hlt1]; exact congrArg g (Fin.ext rfl)
          · simp only [Fin.contractNth, Fin.val_natAdd, gR]
            by_cases hlt : k.1 < j.1
            · have hlt1 : p + k.1 < p + j.1 := by omega
              rw [if_pos hlt1, if_pos hlt]; exact congrArg g (Fin.ext (by simp))
            · by_cases heq : k.1 = j.1
              · have hne1 : ¬ (p + k.1 < p + j.1) := by omega
                have heq1 : p + k.1 = p + j.1 := by omega
                rw [if_neg hne1, if_pos heq1, if_neg hlt, if_pos heq]
                exact congrArg₂ (· * ·) (congrArg g (Fin.ext (by simp)))
                  (congrArg g (Fin.ext (by simp; omega)))
              · have hne1 : ¬ (p + k.1 < p + j.1) := by omega
                have hne1' : ¬ (p + k.1 = p + j.1) := by omega
                rw [if_neg hne1, if_neg hne1', if_neg hlt, if_neg heq]
                exact congrArg g (Fin.ext (by simp; omega))
        have hsum1 : (∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) •
              cochainCup f h (Fin.contractNth ⟨j.1, by omega⟩ (· * ·) g)) =
            (∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) •
              f (Fin.contractNth j.castSucc (· * ·) gL)) * h (fun k => gR k.succ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h2 j]
          change (-1 : ℤ) ^ ((j : ℕ) + 1) * (f _ * h _) = ((-1 : ℤ) ^ ((j : ℕ) + 1) * f _) * h _
          ring
        have hsum2 : (∑ j : Fin (q + 1), (-1 : ℤ) ^ (p + (j : ℕ) + 1) •
              cochainCup f h (Fin.contractNth ⟨p + j.1, by omega⟩ (· * ·) g)) =
            (-1 : ℤ) ^ p * f (fun i => gL i.castSucc) *
              (∑ j : Fin (q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
                h (Fin.contractNth j (· * ·) gR)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h3 j]
          change (-1 : ℤ) ^ (p + (j : ℕ) + 1) * (f _ * h _) =
            ((-1 : ℤ) ^ p * f _) * ((-1 : ℤ) ^ ((j : ℕ) + 1) * h _)
          have hpow : (-1 : ℤ) ^ (p + (j : ℕ) + 1) = (-1 : ℤ) ^ p * (-1 : ℤ) ^ ((j : ℕ) + 1) := by
            rw [← pow_add, add_assoc]
          rw [hpow]; ring
        have hlast : (∑ j : Fin (p + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
              f (Fin.contractNth j (· * ·) gL)) =
            (∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) •
              f (Fin.contractNth j.castSucc (· * ·) gL)) +
            (-1 : ℤ) ^ (p + 1) * f (fun i => gL i.castSucc) := by
          rw [Fin.sum_univ_castSucc]
          congr 1
          change (-1 : ℤ) ^ (p + 1) * f _ = (-1 : ℤ) ^ (p + 1) * f _
          refine congrArg ((-1 : ℤ) ^ (p + 1) * ·) (congrArg f (funext fun i => ?_))
          simp only [Fin.contractNth, Fin.val_last, i.2, ↓reduceIte]
        rw [h1, hsum1, hsum2]
        rw [hlast] at hf0
        have hf1 : f (fun i => gL i.succ) +
            (∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) •
              f (Fin.contractNth j.castSucc (· * ·) gL)) =
            -((-1 : ℤ) ^ (p + 1) * f (fun i => gL i.castSucc)) := by
          have hf0' : f (fun i => gL i.succ) +
              ((∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) •
                f (Fin.contractNth j.castSucc (· * ·) gL)) +
               (-1 : ℤ) ^ (p + 1) * f (fun i => gL i.castSucc)) = 0 := hf0
          linarith
        have hh1 : (∑ j : Fin (q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
              h (Fin.contractNth j (· * ·) gR)) =
            -h (fun j => gR j.succ) := by
          have hh0' : h (fun j => gR j.succ) +
              (∑ j : Fin (q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
                h (Fin.contractNth j (· * ·) gR)) = 0 := hh0
          linarith
        change f (fun i => gL i.succ) * h (fun j => gR j.succ) +
          ((∑ j : Fin p, (-1 : ℤ) ^ ((j : ℕ) + 1) •
              f (Fin.contractNth j.castSucc (· * ·) gL)) * h (fun k => gR k.succ) +
           (-1 : ℤ) ^ p * f (fun i => gL i.castSucc) *
              (∑ j : Fin (q + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
                h (Fin.contractNth j (· * ·) gR))) = 0
        rw [← add_assoc, ← add_mul, hf1, hh1]
        have hsign : (-1 : ℤ) ^ (p + 1) = -((-1 : ℤ) ^ p) := by rw [pow_succ]; ring
        rw [hsign]
        ring
      induction k with
      | zero =>
        ext g
        change (1 : ℤ) + ∑ j : Fin 1, (-1 : ℤ) ^ ((j : ℕ) + 1) • (1 : ℤ) = 0
        simp
      | succ k ih =>
        exact hcup_cocycle (eulerCocyclePow G k) (eulerCocycle G) ih heuler_cocycle))

theorem main :
    ∃ G : Subgroup HomeoPlusS1,
      G.FG ∧
      (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) ∧
      (∀ k : ℕ, eulerClassPow G k ≠ 0) := by
  sorry

end OMA.S_mo_358973
