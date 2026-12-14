import OMAStatements.S_arxiv_2310_12748

open CategoryTheory CategoryTheory.Abelian

universe w v u

section glue
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem glue_shift {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂] (Y : C) (n : ℕ)
    (h : Subsingleton (Ext S.X₁ Y n)) : Subsingleton (Ext S.X₃ Y (n + 1)) := by
  refine subsingleton_of_forall_eq 0 (fun x₃ => ?_)
  obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS Y x₃
    (Ext.eq_zero_of_projective _) (n₀ := n) (by omega)
  rw [← hx₁, Subsingleton.elim x₁ 0, Ext.comp_zero]

theorem glue_split {S : ShortComplex C} (hS : S.ShortExact)
    (h : Subsingleton (Ext S.X₃ S.X₁ 1)) : ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 _ := by
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (n₁ := 1) rfl
    (Subsingleton.elim _ _)
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
  rw [Ext.mk₀_comp_mk₀] at hx₂
  exact ⟨s, (Ext.mk₀_bijective _ _).1 hx₂⟩
end glue

section mod
variable {A : Type} [Ring A]

theorem ses_of_surj {P X : Type} [AddCommGroup P] [Module A P] [AddCommGroup X] [Module A X]
    (g : P →ₗ[A] X) (hg : Function.Surjective g) :
    (ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker g).subtype) (ModuleCat.ofHom g)
      (by ext x; exact x.2)).ShortExact := by
  exact LinearMap.shortExact_shortComplexKer hg

theorem ext3_of_data [HasExt.{w} (ModuleCat.{0} A)]
    {M P0 P1 P2 : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup P0] [Module A P0] [AddCommGroup P1] [Module A P1] [AddCommGroup P2] [Module A P2]
    [Module.Projective A P0] [Module.Projective A P1] [Module.Projective A P2]
    (g0 : P0 →ₗ[A] M) (h0 : Function.Surjective g0)
    (g1 : P1 →ₗ[A] LinearMap.ker g0) (h1 : Function.Surjective g1)
    (g2 : P2 →ₗ[A] LinearMap.ker g1) (h2 : Function.Surjective g2)
    (hz : ∀ f : LinearMap.ker g2 →ₗ[A] M, f = 0) :
    Subsingleton (Ext (ModuleCat.of A M) (ModuleCat.of A M) 3) := by
  have hS0 := ses_of_surj g0 h0
  have hS1 := ses_of_surj g1 h1
  have hS2 := ses_of_surj g2 h2
  have b : Subsingleton (Ext (ModuleCat.of A (LinearMap.ker g2)) (ModuleCat.of A M) 0) := by
    refine subsingleton_of_forall_eq 0 (fun x => ?_)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    have hf : f = 0 := ModuleCat.hom_ext (hz f.hom)
    rw [hf, Ext.mk₀_zero]
  have c2 := glue_shift hS2 (ModuleCat.of A M) 0 b
  have c1 := glue_shift hS1 (ModuleCat.of A M) 1 c2
  exact glue_shift hS0 (ModuleCat.of A M) 2 c1

theorem ext1_of_data [HasExt.{w} (ModuleCat.{0} A)]
    {M E : Type} [AddCommGroup M] [Module A M] [AddCommGroup E] [Module A E]
    (g : E →ₗ[A] M) (hg : Function.Surjective g) (e : LinearMap.ker g ≃ₗ[A] M)
    (hs : ∀ s : M →ₗ[A] E, g ∘ₗ s ≠ LinearMap.id) :
    Nontrivial (Ext (ModuleCat.of A M) (ModuleCat.of A M) 1) := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have hS : (ShortComplex.mk (ModuleCat.ofHom ((LinearMap.ker g).subtype ∘ₗ e.symm.toLinearMap))
      (ModuleCat.ofHom g) (by ext x; exact (e.symm x).2)).ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro y
      constructor
      · intro hy
        refine ⟨e ⟨y, hy⟩, ?_⟩
        simp
      · rintro ⟨x, rfl⟩
        exact (e.symm x).2
    · intro a b hab
      apply e.symm.injective
      exact Subtype.ext hab
    · exact hg
  obtain ⟨s, hs'⟩ := glue_split hS hn
  exact hs s.hom (congrArg ModuleCat.Hom.hom hs')
end mod


/-- the group (C5 x C5) : C4, element (a,b,k) stands for (a,b) * h^k, h acting by the scalar 2 -/
structure G5 where
  a : ZMod 5
  b : ZMod 5
  k : ZMod 4
  deriving DecidableEq, Fintype

theorem G5.ext {g g' : G5} (ha : g.a = g'.a) (hb : g.b = g'.b) (hk : g.k = g'.k) : g = g' := by
  cases g; cases g'; simp_all

def pw (k : ZMod 4) : ZMod 5 := 2 ^ k.val

theorem pw_add (k l : ZMod 4) : pw (k + l) = pw k * pw l := by revert k l; decide
theorem pw_zero : pw 0 = 1 := by decide
theorem pw_neg_mul (k : ZMod 4) : pw (-k) * pw k = 1 := by revert k; decide
theorem pw_mul_neg (k : ZMod 4) : pw k * pw (-k) = 1 := by revert k; decide

instance : Group G5 where
  mul g g' := ⟨g.a + pw g.k * g'.a, g.b + pw g.k * g'.b, g.k + g'.k⟩
  one := ⟨0, 0, 0⟩
  inv g := ⟨-(pw (-g.k) * g.a), -(pw (-g.k) * g.b), -g.k⟩
  mul_assoc g g' g'' := by
    apply G5.ext
    · show g.a + pw g.k * g'.a + pw (g.k + g'.k) * g''.a = g.a + pw g.k * (g'.a + pw g'.k * g''.a)
      rw [pw_add]; ring
    · show g.b + pw g.k * g'.b + pw (g.k + g'.k) * g''.b = g.b + pw g.k * (g'.b + pw g'.k * g''.b)
      rw [pw_add]; ring
    · show g.k + g'.k + g''.k = g.k + (g'.k + g''.k)
      ring
  one_mul g := by
    apply G5.ext
    · show (0 : ZMod 5) + pw 0 * g.a = g.a
      rw [pw_zero]; ring
    · show (0 : ZMod 5) + pw 0 * g.b = g.b
      rw [pw_zero]; ring
    · show (0 : ZMod 4) + g.k = g.k
      ring
  mul_one g := by
    apply G5.ext
    · show g.a + pw g.k * 0 = g.a
      ring
    · show g.b + pw g.k * 0 = g.b
      ring
    · show g.k + 0 = g.k
      ring
  inv_mul_cancel g := by
    apply G5.ext
    · show -(pw (-g.k) * g.a) + pw (-g.k) * g.a = 0
      ring
    · show -(pw (-g.k) * g.b) + pw (-g.k) * g.b = 0
      ring
    · show -g.k + g.k = 0
      ring

theorem G5.mul_a (g g' : G5) : (g * g').a = g.a + pw g.k * g'.a := rfl
theorem G5.mul_b (g g' : G5) : (g * g').b = g.b + pw g.k * g'.b := rfl
theorem G5.mul_k (g g' : G5) : (g * g').k = g.k + g'.k := rfl
theorem G5.one_a : (1 : G5).a = 0 := rfl
theorem G5.one_b : (1 : G5).b = 0 := rfl
theorem G5.one_k : (1 : G5).k = 0 := rfl

abbrev K5 := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
abbrev A5 := MonoidAlgebra K5 G5

/-- index set of a sum of r induced modules: (summand, point of N = F5 x F5) -/
abbrev Idx (r : ℕ) := Fin r × ZMod 5 × ZMod 5

/-- inverse action of g on a point of N -/
def iact (g : G5) (n : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (pw (-g.k) * (n.1 - g.a), pw (-g.k) * (n.2 - g.b))

/-- action of g on a point of N -/
def act (g : G5) (n : ZMod 5 × ZMod 5) : ZMod 5 × ZMod 5 :=
  (g.a + pw g.k * n.1, g.b + pw g.k * n.2)

theorem iact_mul (g g' : G5) (n : ZMod 5 × ZMod 5) : iact (g * g') n = iact g' (iact g n) := by
  have h : pw (-(g.k + g'.k)) = pw (-g'.k) * pw (-g.k) := by rw [neg_add, pw_add]; ring
  have h2 := pw_neg_mul g.k
  ext
  · simp only [iact, G5.mul_a, G5.mul_k, h]
    linear_combination (-(pw (-g'.k) * g'.a)) * h2
  · simp only [iact, G5.mul_b, G5.mul_k, h]
    linear_combination (-(pw (-g'.k) * g'.b)) * h2

theorem iact_one (n : ZMod 5 × ZMod 5) : iact 1 n = n := by
  ext <;> simp [iact, G5.one_a, G5.one_b, G5.one_k, pw_zero]

theorem iact_act (g : G5) (n : ZMod 5 × ZMod 5) : iact g (act g n) = n := by
  have h2 := pw_neg_mul g.k
  ext
  · simp only [iact, act]; linear_combination n.1 * h2
  · simp only [iact, act]; linear_combination n.2 * h2

theorem act_iact (g : G5) (n : ZMod 5 × ZMod 5) : act g (iact g n) = n := by
  have h2 := pw_mul_neg g.k
  ext
  · simp only [iact, act]; linear_combination (n.1 - g.a) * h2
  · simp only [iact, act]; linear_combination (n.2 - g.b) * h2

/-- sum of induced modules Ind_H^G chi^(w k): functions on Fin r x N -/
def rhoP {r : ℕ} (w : Fin r → ZMod 4) : Representation K5 G5 (Idx r → K5) where
  toFun g :=
    { toFun := fun F i => pw (g.k * w i.1) * F (i.1, iact g i.2)
      map_add' := fun F F' => by ext i; simp [mul_add]
      map_smul' := fun c F => by ext i; simp [mul_left_comm] }
  map_one' := by
    ext F i
    simp [G5.one_k, pw_zero, iact_one]
  map_mul' g g' := by
    ext F i
    simp [G5.mul_k, add_mul, pw_add, iact_mul, mul_assoc]

/-- the module M = K^2, (a,b,k) acting by (v0, v1) -> (v0, 2^k v1 + b v0) -/
def rhoM : Representation K5 G5 (Fin 2 → K5) where
  toFun g :=
    { toFun := fun v => ![v 0, pw g.k * v 1 + g.b * v 0]
      map_add' := fun v v' => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp <;> ring }
  map_one' := by
    ext v i; fin_cases i <;> simp [G5.one_k, G5.one_b, pw_zero]
  map_mul' g g' := by
    ext v i; fin_cases i <;> simp [G5.mul_k, G5.mul_b, pw_add] <;> ring

noncomputable abbrev MM : ModuleCat.{0} A5 := ModuleCat.of A5 rhoM.asModule
abbrev PP {r : ℕ} (w : Fin r → ZMod 4) : Type := (rhoP w).asModule


theorem G5.inv_mul_k' (g h : G5) : (g⁻¹ * h).k = -g.k + h.k := rfl

theorem G5.inv_mul_ab (g h : G5) : ((g⁻¹ * h).a, (g⁻¹ * h).b) = iact g (h.a, h.b) := by
  ext
  · show -(pw (-g.k) * g.a) + pw (-g.k) * h.a = pw (-g.k) * (h.a - g.a)
    ring
  · show -(pw (-g.k) * g.b) + pw (-g.k) * h.b = pw (-g.k) * (h.b - g.b)
    ring

theorem pw_mul_inv (g h : G5) (x : ZMod 4) :
    pw (-(h.k * x)) * pw (g.k * x) = pw (-((g⁻¹ * h).k * x)) := by
  rw [G5.inv_mul_k', ← pw_add]; congr 1; ring

noncomputable def iFun {r : ℕ} (w : Fin r → ZMod 4) (F : Idx r → K5) : Fin r → A5 :=
  fun k => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm
    (fun h : G5 => -(pw (-(h.k * w k)) * F (k, (h.a, h.b)))))

theorem iFun_coeff {r : ℕ} (w : Fin r → ZMod 4) (F : Idx r → K5) (k : Fin r) (h : G5) :
    (iFun w F k).coeff h = -(pw (-(h.k * w k)) * F (k, (h.a, h.b))) := rfl

theorem iFun_add {r : ℕ} (w : Fin r → ZMod 4) (F F' : Idx r → K5) :
    iFun w (F + F') = iFun w F + iFun w F' := by
  funext k; apply MonoidAlgebra.ext; ext h
  simp only [Pi.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, iFun_coeff]; ring

theorem iFun_smul {r : ℕ} (w : Fin r → ZMod 4) (c : K5) (F : Idx r → K5) :
    iFun w (c • F) = c • iFun w F := by
  funext k; apply MonoidAlgebra.ext; ext h
  simp only [Pi.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, iFun_coeff, smul_eq_mul]
  ring

theorem iFun_rho {r : ℕ} (w : Fin r → ZMod 4) (g : G5) (F : Idx r → K5) :
    iFun w (rhoP w g F) = MonoidAlgebra.of K5 G5 g • iFun w F := by
  funext k; apply MonoidAlgebra.ext; ext h
  simp only [Pi.smul_apply, smul_eq_mul, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single_mul_apply, iFun_coeff, ← pw_mul_inv g h (w k)]
  show -(pw (-(h.k * w k)) * (pw (g.k * w k) * F (k, iact g (h.a, h.b)))) = _
  rw [← G5.inv_mul_ab]; ring

noncomputable def iL {r : ℕ} (w : Fin r → ZMod 4) : PP w →ₗ[A5] (Fin r → A5) where
  toFun x := iFun w ((rhoP w).asModuleEquiv x)
  map_add' x y := by simp only [map_add, iFun_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    induction c using MonoidAlgebra.induction_on with
    | of g =>
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of, iFun_rho]
    | add a b ha hb => rw [add_smul, add_smul, map_add, iFun_add, ha, hb]
    | smul t a ha =>
      rw [smul_assoc, smul_assoc, map_smul, iFun_smul, ha]

noncomputable def sFun {r : ℕ} (w : Fin r → ZMod 4) (φ : Fin r → A5) : Idx r → K5 :=
  fun i => ∑ j : ZMod 4, (φ i.1).coeff ⟨i.2.1, i.2.2, j⟩ * pw (j * w i.1)

theorem sFun_add {r : ℕ} (w : Fin r → ZMod 4) (φ ψ : Fin r → A5) :
    sFun w (φ + ψ) = sFun w φ + sFun w ψ := by
  funext i
  simp only [sFun, Pi.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
    Finset.sum_add_distrib]

theorem sFun_smul {r : ℕ} (w : Fin r → ZMod 4) (c : K5) (φ : Fin r → A5) :
    sFun w (c • φ) = c • sFun w φ := by
  funext i
  simp only [sFun, Pi.smul_apply, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

theorem G5.inv_mul_mk (g : G5) (n : ZMod 5 × ZMod 5) (j : ZMod 4) :
    g⁻¹ * (⟨n.1, n.2, j⟩ : G5) = ⟨(iact g n).1, (iact g n).2, -g.k + j⟩ := by
  have := G5.inv_mul_ab g ⟨n.1, n.2, j⟩
  apply G5.ext
  · exact congrArg Prod.fst this
  · exact congrArg Prod.snd this
  · rfl

theorem sFun_rho {r : ℕ} (w : Fin r → ZMod 4) (g : G5) (φ : Fin r → A5) :
    sFun w (MonoidAlgebra.of K5 G5 g • φ) = rhoP w g (sFun w φ) := by
  funext i
  show _ = pw (g.k * w i.1) * sFun w φ (i.1, iact g i.2)
  simp only [sFun, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single_mul_apply, one_mul, G5.inv_mul_mk g i.2, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft (-g.k)) _ _ (fun j => ?_)
  simp only [Equiv.coe_addLeft]
  have : pw (j * w i.1) = pw (g.k * w i.1) * pw ((-g.k + j) * w i.1) := by
    rw [← pw_add]; congr 1; ring
  rw [this]; ring

noncomputable def sL {r : ℕ} (w : Fin r → ZMod 4) : (Fin r → A5) →ₗ[A5] PP w where
  toFun φ := (rhoP w).asModuleEquiv.symm (sFun w φ)
  map_add' x y := by simp only [sFun_add, map_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    induction c using MonoidAlgebra.induction_on with
    | of g => rw [sFun_rho, Representation.asModuleEquiv_symm_map_rho]
    | add a b ha hb => rw [add_smul, add_smul, sFun_add, map_add, ha, hb]
    | smul t a ha => rw [smul_assoc, smul_assoc, sFun_smul, map_smul, ha]

theorem sFun_iFun {r : ℕ} (w : Fin r → ZMod 4) (F : Idx r → K5) : sFun w (iFun w F) = F := by
  funext i
  have h5 : (5 : K5) = 0 := by decide
  have h : ∀ j : ZMod 4, (iFun w F i.1).coeff ⟨i.2.1, i.2.2, j⟩ * pw (j * w i.1) = -F i := by
    intro j
    rw [iFun_coeff]
    have := pw_neg_mul (j * w i.1)
    linear_combination (-F i) * this
  simp only [sFun, h, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  linear_combination (-F i) * h5

theorem PP_projective {r : ℕ} (w : Fin r → ZMod 4) : Module.Projective A5 (PP w) := by
  refine Module.Projective.of_split (iL w) (sL w) ?_
  apply LinearMap.ext
  intro x
  show (rhoP w).asModuleEquiv.symm (sFun w (iFun w ((rhoP w).asModuleEquiv x))) = x
  rw [sFun_iFun]
  exact (rhoP w).asModuleEquiv.symm_apply_apply x


theorem MM_finite : Module.Finite A5 rhoM.asModule :=
  Module.Finite.of_restrictScalars_finite K5 A5 rhoM.asModule

theorem rhoM_apply (g : G5) (v : Fin 2 → K5) :
    rhoM g v = ![v 0, pw g.k * v 1 + g.b * v 0] := rfl

theorem zmod5_idem (c : K5) (h : c * c = c) : c = 0 ∨ c = 1 := by revert c; decide

theorem zmod5_two (c : K5) (h : c = 2 * c) : c = 0 := by revert c; decide

theorem rhoM_scalar_I (φ : Representation.IntertwiningMap rhoM rhoM) :
    ∃ c : K5, ∀ v, φ v = c • v := by
  have hT := Representation.IntertwiningMap.isIntertwining rhoM rhoM φ (⟨0, 1, 0⟩ : G5)
  have hH := Representation.IntertwiningMap.isIntertwining rhoM rhoM φ (⟨0, 0, 1⟩ : G5)
  have hH1 := hH ![0, 1]
  have hH0 := hH ![1, 0]
  have hT0 := hT ![1, 0]
  have e1 : rhoM (⟨0, 0, 1⟩ : G5) ![0, 1] = (2 : K5) • ![0, 1] := by
    rw [rhoM_apply]; ext i; fin_cases i <;> simp [pw] <;> decide
  have e0 : rhoM (⟨0, 0, 1⟩ : G5) ![1, 0] = ![1, 0] := by
    rw [rhoM_apply]; ext i; fin_cases i <;> simp [pw]
  have e2 : rhoM (⟨0, 1, 0⟩ : G5) ![1, 0] = ![1, 0] + ![0, 1] := by
    rw [rhoM_apply]; ext i; fin_cases i <;> simp [pw]
  rw [e1, map_smul] at hH1
  rw [e0] at hH0
  rw [e2, map_add] at hT0
  have h1 := congrFun hH1 0
  have h2 := congrFun hH0 1
  have h3 := congrFun hT0 1
  have h4 := congrFun hT0 0
  simp [rhoM_apply, pw] at h1 h2 h3 h4
  refine ⟨φ ![1, 0] 0, fun v => ?_⟩
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul]
  have h22 : (2 : K5) ^ ZMod.val (1 : ZMod 4) = 2 := by decide
  rw [h22] at h2
  have h5 := zmod5_two _ h2
  ext i; fin_cases i
  · simp [h4]; ring
  · simp [h5, h3]; ring

theorem rhoM_scalar (f : rhoM.asModule →ₗ[A5] rhoM.asModule) :
    ∃ c : K5, ∀ v, f v = c • v := by
  obtain ⟨c, hc⟩ := rhoM_scalar_I ((Representation.IntertwiningMap.equivLinearMapAsModule rhoM rhoM).symm f)
  exact ⟨c, fun v => hc v⟩

theorem MM_idem (e : MM ⟶ MM) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 MM := by
  obtain ⟨c, hc⟩ := rhoM_scalar e.hom
  have h1 := congrArg (fun h => rhoM.asModuleEquiv (h.hom (rhoM.asModuleEquiv.symm ![1, 0])) 0) he
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hc] at h1
  have h2 : c * c = c := by simpa using h1
  rcases zmod5_idem c h2 with h | h
  · left; ext v; simp [hc, h]
  · right; ext v; simp [hc, h]

theorem MM_not_zero : ¬ Limits.IsZero MM := by
  rw [ModuleCat.isZero_iff_subsingleton]
  intro h
  have h1 := congrArg (fun w => rhoM.asModuleEquiv w 0) (h.elim (rhoM.asModuleEquiv.symm ![1, 0]) 0)
  simp at h1

theorem MM_indec : CategoryTheory.Indecomposable MM := by
  refine ⟨MM_not_zero, fun Y Z i => ?_⟩
  have hid : (i.hom ≫ Limits.biprod.fst ≫ Limits.biprod.inl ≫ i.inv) ≫
      (i.hom ≫ Limits.biprod.fst ≫ Limits.biprod.inl ≫ i.inv) =
      i.hom ≫ Limits.biprod.fst ≫ Limits.biprod.inl ≫ i.inv := by simp
  rcases MM_idem _ hid with h | h
  · left
    rw [Limits.IsZero.iff_id_eq_zero]
    have : 𝟙 Y = Limits.biprod.inl ≫ i.inv ≫ (i.hom ≫ Limits.biprod.fst ≫ Limits.biprod.inl ≫ i.inv) ≫
        i.hom ≫ Limits.biprod.fst := by simp
    rw [this, h]; simp
  · right
    rw [Limits.IsZero.iff_id_eq_zero]
    have h2 : (Limits.biprod.fst ≫ Limits.biprod.inl : Y ⊞ Z ⟶ Y ⊞ Z) = 𝟙 _ := by
      have := congrArg (fun t => i.inv ≫ t ≫ i.hom) h
      simpa using this
    have : 𝟙 Z = (Limits.biprod.inr : Z ⟶ Y ⊞ Z) ≫ (Limits.biprod.fst ≫ Limits.biprod.inl) ≫
        (Limits.biprod.snd : Y ⊞ Z ⟶ Z) := by
      rw [h2]; simp
    rw [this]; simp

def rhoE : Representation K5 G5 (Fin 4 → K5) where
  toFun g :=
    { toFun := fun v => ![v 0, pw g.k * v 1 + g.b * v 0 + g.a * v 2, v 2, pw g.k * v 3 + g.b * v 2]
      map_add' := fun v v' => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp <;> ring }
  map_one' := by
    ext v i; fin_cases i <;> simp [G5.one_k, G5.one_b, G5.one_a, pw_zero]
  map_mul' g g' := by
    ext v i; fin_cases i <;> simp [G5.mul_k, G5.mul_b, G5.mul_a, pw_add] <;> ring

theorem rhoE_apply (g : G5) (v : Fin 4 → K5) :
    rhoE g v = ![v 0, pw g.k * v 1 + g.b * v 0 + g.a * v 2, v 2, pw g.k * v 3 + g.b * v 2] := rfl

def projL : (Fin 4 → K5) →ₗ[K5] (Fin 2 → K5) where
  toFun v := ![v 2, v 3]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

def inclL : (Fin 2 → K5) →ₗ[K5] (Fin 4 → K5) where
  toFun v := ![v 0, v 1, 0, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

def projI : Representation.IntertwiningMap rhoE rhoM :=
  projL.intertwiningMap_of_isIntertwiningMap rhoE rhoM (fun g v => by
    ext i; fin_cases i <;> simp [projL, rhoE_apply, rhoM_apply])

def inclI : Representation.IntertwiningMap rhoM rhoE :=
  inclL.intertwiningMap_of_isIntertwiningMap rhoM rhoE (fun g v => by
    ext i; fin_cases i <;> simp [inclL, rhoE_apply, rhoM_apply])

noncomputable def projA : rhoE.asModule →ₗ[A5] rhoM.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule rhoE rhoM projI

noncomputable def inclA : rhoM.asModule →ₗ[A5] rhoE.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule rhoM rhoE inclI

theorem projA_apply (v : rhoE.asModule) :
    rhoM.asModuleEquiv (projA v) = ![rhoE.asModuleEquiv v 2, rhoE.asModuleEquiv v 3] := rfl

theorem inclA_apply (v : rhoM.asModule) :
    rhoE.asModuleEquiv (inclA v) = ![rhoM.asModuleEquiv v 0, rhoM.asModuleEquiv v 1, 0, 0] := rfl

theorem projA_surj : Function.Surjective projA := by
  intro w
  refine ⟨rhoE.asModuleEquiv.symm ![0, 0, rhoM.asModuleEquiv w 0, rhoM.asModuleEquiv w 1], ?_⟩
  apply rhoM.asModuleEquiv.injective
  rw [projA_apply]
  ext i; fin_cases i <;> simp

theorem inclA_inj : Function.Injective inclA := by
  intro v w h
  apply rhoM.asModuleEquiv.injective
  have h1 := congrArg rhoE.asModuleEquiv h
  rw [inclA_apply, inclA_apply] at h1
  have h2 := congrFun h1 0
  have h3 := congrFun h1 1
  simp at h2 h3
  ext i; fin_cases i
  · exact h2
  · exact h3

theorem range_inclA : LinearMap.range inclA = LinearMap.ker projA := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    apply rhoM.asModuleEquiv.injective
    rw [projA_apply, inclA_apply]
    ext i; fin_cases i <;> simp
  · intro hx
    have h := congrArg rhoM.asModuleEquiv hx
    rw [projA_apply] at h
    have h2 := congrFun h 0
    have h3 := congrFun h 1
    simp at h2 h3
    refine ⟨rhoM.asModuleEquiv.symm ![rhoE.asModuleEquiv x 0, rhoE.asModuleEquiv x 1], ?_⟩
    apply rhoE.asModuleEquiv.injective
    rw [inclA_apply]
    ext i; fin_cases i <;> simp [h2, h3]

noncomputable def kerEquiv : LinearMap.ker projA ≃ₗ[A5] rhoM.asModule :=
  (LinearEquiv.ofEq _ _ range_inclA.symm).trans (LinearEquiv.ofInjective inclA inclA_inj).symm

theorem projA_no_section (s : rhoM.asModule →ₗ[A5] rhoE.asModule) :
    projA ∘ₗ s ≠ LinearMap.id := by
  intro h
  let sI := (Representation.IntertwiningMap.equivLinearMapAsModule rhoM rhoE).symm s
  have hp : ![sI ![1, 0] 2, sI ![1, 0] 3] = (![1, 0] : Fin 2 → K5) :=
    LinearMap.congr_fun h (![1, 0] : Fin 2 → K5)
  have hs := Representation.IntertwiningMap.isIntertwining rhoM rhoE sI (⟨1, 0, 0⟩ : G5) ![1, 0]
  have e0 : rhoM (⟨1, 0, 0⟩ : G5) ![1, 0] = ![1, 0] := by
    rw [rhoM_apply]; ext i; fin_cases i <;> simp [pw]
  rw [e0] at hs
  have h1 := congrFun hs 1
  have h2 := congrFun hp 0
  simp [rhoE_apply, pw] at h1 h2
  rw [h2] at h1
  exact absurd h1 (by decide)

theorem MM_ext1 [HasExt.{w} (ModuleCat.{0} A5)] : Nontrivial (Ext MM MM 1) :=
  ext1_of_data projA projA_surj kerEquiv projA_no_section

def LSm : List (List (ℕ × ℕ)) := [
  [(0, 1), (1, 4)], [(1, 1)]]

def LS0 : List (List (ℕ × ℕ)) := [
  [(2, 3), (3, 4), (4, 4)], [(3, 4), (4, 4)], [(2, 3), (4, 3)], [], [], 
  [(7, 3), (8, 4), (9, 4)], [(8, 4), (9, 4)], [(7, 3), (9, 3)], [], [], 
  [(12, 3), (13, 4), (14, 4)], [(13, 4), (14, 4)], [(12, 3), (14, 3)], [], [], 
  [(17, 3), (18, 4), (19, 4)], [(18, 4), (19, 4)], [(17, 3), (19, 3)], [], [], 
  [(22, 3), (23, 4), (24, 4)], [(23, 4), (24, 4)], [(22, 3), (24, 3)], [], [], 
  [(5, 1), (7, 4), (8, 3), (9, 2), (10, 2), (12, 3), (13, 1), (14, 4), (15, 1), (17, 4), (18, 3), (19, 2)], 
  [(6, 1), (7, 2), (8, 3), (9, 4), (11, 2), (12, 4), (13, 1), (14, 3), (16, 1), (17, 2), (18, 3), (19, 4)], 
  [], [], [], 
  [(5, 1), (7, 4), (8, 3), (9, 2), (10, 3), (12, 2), (13, 4), (14, 1), (15, 3), (17, 2), (18, 4), (19, 1), (20, 1), (22, 4), (23, 3), (24, 2)], 
  [(6, 1), (7, 2), (8, 3), (9, 4), (11, 3), (12, 1), (13, 4), (14, 2), (16, 3), (17, 1), (18, 4), (19, 2), (21, 1), (22, 2), (23, 3), (24, 4)], 
  [], [], [], 
  [(10, 2), (12, 3), (13, 1), (14, 4), (15, 3), (17, 2), (18, 4), (19, 1), (20, 2), (22, 3), (23, 1), (24, 4)], 
  [(11, 2), (12, 4), (13, 1), (14, 3), (16, 3), (17, 1), (18, 4), (19, 2), (21, 2), (22, 4), (23, 1), (24, 3)], 
  [], [], [], 
  [(5, 4), (7, 1), (8, 2), (9, 3), (15, 1), (17, 4), (18, 3), (19, 2), (20, 1), (22, 4), (23, 3), (24, 2)], 
  [(6, 4), (7, 3), (8, 2), (9, 1), (16, 1), (17, 2), (18, 3), (19, 4), (21, 1), (22, 2), (23, 3), (24, 4)]]

def LS1 : List (List (ℕ × ℕ)) := [
  [(3, 2), (4, 2)], [(3, 4), (4, 2)], [], [], [], [(8, 2), (9, 2)], [(8, 4), (9, 2)], [], [], 
  [], [(13, 2), (14, 2)], [(13, 4), (14, 2)], [], [], [], [(18, 2), (19, 2)], 
  [(18, 4), (19, 2)], [], [], [], [(23, 2), (24, 2)], [(23, 4), (24, 2)], [], [], [], 
  [(27, 2), (28, 1), (29, 1)], [(28, 1), (29, 1)], [(27, 2), (29, 2)], [], [], 
  [(32, 2), (33, 1), (34, 1)], [(33, 1), (34, 1)], [(32, 2), (34, 2)], [], [], 
  [(37, 2), (38, 1), (39, 1)], [(38, 1), (39, 1)], [(37, 2), (39, 2)], [], [], 
  [(42, 2), (43, 1), (44, 1)], [(43, 1), (44, 1)], [(42, 2), (44, 2)], [], [], 
  [(47, 2), (48, 1), (49, 1)], [(48, 1), (49, 1)], [(47, 2), (49, 2)], [], [], 
  [(45, 1), (47, 4), (48, 3), (49, 2)], [(46, 1), (47, 2), (48, 3), (49, 4)]]

def LS2 : List (List (ℕ × ℕ)) := [
  [(2, 3), (3, 4), (4, 4)], [(3, 4), (4, 4)], [(2, 3), (4, 3)], [], [], 
  [(7, 3), (8, 4), (9, 4)], [(8, 4), (9, 4)], [(7, 3), (9, 3)], [], [], 
  [(12, 3), (13, 4), (14, 4)], [(13, 4), (14, 4)], [(12, 3), (14, 3)], [], [], 
  [(17, 3), (18, 4), (19, 4)], [(18, 4), (19, 4)], [(17, 3), (19, 3)], [], [], 
  [(22, 3), (23, 4), (24, 4)], [(23, 4), (24, 4)], [(22, 3), (24, 3)], [], [], 
  [(28, 3), (29, 3)], [(28, 1), (29, 3)], [], [], [], [(33, 3), (34, 3)], [(33, 1), (34, 3)], 
  [], [], [], [(38, 3), (39, 3)], [(38, 1), (39, 3)], [], [], [], [(43, 3), (44, 3)], 
  [(43, 1), (44, 3)], [], [], [], [(48, 3), (49, 3)], [(48, 1), (49, 3)], [], [], [], 
  [(52, 3), (53, 4), (54, 4)], [(53, 4), (54, 4)], [(52, 3), (54, 3)], [], [], 
  [(57, 3), (58, 4), (59, 4)], [(58, 4), (59, 4)], [(57, 3), (59, 3)], [], [], 
  [(62, 3), (63, 4), (64, 4)], [(63, 4), (64, 4)], [(62, 3), (64, 3)], [], [], 
  [(67, 3), (68, 4), (69, 4)], [(68, 4), (69, 4)], [(67, 3), (69, 3)], [], [], 
  [(72, 3), (73, 4), (74, 4)], [(73, 4), (74, 4)], [(72, 3), (74, 3)], [], [], 
  [(55, 1), (57, 4), (58, 3), (59, 2), (60, 2), (62, 3), (63, 1), (64, 4), (65, 1), (67, 4), (68, 3), (69, 2)], 
  [(56, 1), (57, 2), (58, 3), (59, 4), (61, 2), (62, 4), (63, 1), (64, 3), (66, 1), (67, 2), (68, 3), (69, 4)], 
  [], [], [], 
  [(55, 1), (57, 4), (58, 3), (59, 2), (60, 3), (62, 2), (63, 4), (64, 1), (65, 3), (67, 2), (68, 4), (69, 1), (70, 1), (72, 4), (73, 3), (74, 2)], 
  [(56, 1), (57, 2), (58, 3), (59, 4), (61, 3), (62, 1), (63, 4), (64, 2), (66, 3), (67, 1), (68, 4), (69, 2), (71, 1), (72, 2), (73, 3), (74, 4)], 
  [], [], [], 
  [(60, 2), (62, 3), (63, 1), (64, 4), (65, 3), (67, 2), (68, 4), (69, 1), (70, 2), (72, 3), (73, 1), (74, 4)], 
  [(61, 2), (62, 4), (63, 1), (64, 3), (66, 3), (67, 1), (68, 4), (69, 2), (71, 2), (72, 4), (73, 1), (74, 3)], 
  [], [], [], 
  [(55, 4), (57, 1), (58, 2), (59, 3), (65, 1), (67, 4), (68, 3), (69, 2), (70, 1), (72, 4), (73, 3), (74, 2)], 
  [(56, 4), (57, 3), (58, 2), (59, 1), (66, 1), (67, 2), (68, 3), (69, 4), (71, 1), (72, 2), (73, 3), (74, 4)]]

theorem rhoP_apply {r : ℕ} (w : Fin r → ZMod 4) (g : G5) (F : Idx r → K5) (i : Idx r) :
    rhoP w g F i = pw (g.k * w i.1) * F (i.1, iact g i.2) := rfl

def toZ5 : ℕ → ZMod 5
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | _ => 0

def fl {r : ℕ} (i : Idx r) : ℕ := 25 * i.1.val + 5 * i.2.1.val + i.2.2.val

def spE (L : List (List (ℕ × ℕ))) (i j : ℕ) : ZMod 5 :=
  match (L.getD i []).lookup j with
  | some v => toZ5 v
  | none => 0

def spM {r' r : ℕ} (L : List (List (ℕ × ℕ))) : Matrix (Idx r') (Idx r) K5 :=
  fun i j => spE L (fl i) (fl j)

def vec (l : List ℕ) (s : ZMod 5) : ZMod 5 := toZ5 (l.getD s.val 0)
def onS (l : List ℕ) (m : ZMod 5 × ZMod 5) : ZMod 5 := if m.2 = 0 then vec l m.1 else 0
def onT (l : List ℕ) (m : ZMod 5 × ZMod 5) : ZMod 5 := if m.1 = 0 then vec l m.2 else 0

def convM {r' r : ℕ} (phi : Fin r' → Fin r → ZMod 5 × ZMod 5 → ZMod 5) :
    Matrix (Idx r') (Idx r) K5 := fun i j => phi i.1 j.1 (i.2 - j.2)

def w0 : Fin 1 → ZMod 4 := ![0]
def w1 : Fin 2 → ZMod 4 := ![2, 1]
def w2 : Fin 3 → ZMod 4 := ![1, 3, 1]
def w3 : Fin 4 → ZMod 4 := ![3, 2, 3, 2]

def phi1 : Fin 1 → Fin 2 → ZMod 5 × ZMod 5 → ZMod 5 := fun _ k =>
  match k.val with
  | 0 => onT [0, 3, 2, 2, 3]
  | _ => onS [0, 4, 2, 3, 1]

def phi2 : Fin 2 → Fin 3 → ZMod 5 × ZMod 5 → ZMod 5 := fun k' k =>
  match k'.val, k.val with
  | 0, 0 => onT [0, 4, 3, 2, 1]
  | 0, 1 => onS [0, 4, 2, 3, 1]
  | 1, 1 => onT [0, 2, 3, 3, 2]
  | 1, 2 => onS [1, 1, 1, 1, 1]
  | _, _ => fun _ => 0

def phi3 : Fin 3 → Fin 4 → ZMod 5 × ZMod 5 → ZMod 5 := fun k' k =>
  match k'.val, k.val with
  | 0, 0 => onT [0, 3, 2, 2, 3]
  | 0, 1 => onS [0, 4, 2, 3, 1]
  | 1, 1 => onT [0, 1, 2, 3, 4]
  | 1, 2 => onS [1, 1, 1, 1, 1]
  | 2, 2 => onT [0, 3, 2, 2, 3]
  | 2, 3 => onS [0, 4, 2, 3, 1]
  | _, _ => fun _ => 0

def EM : Matrix (Fin 2) (Idx 1) K5 := fun a j => if a = 0 then 1 else j.2.2
def SmM : Matrix (Idx 1) (Fin 2) K5 := fun i a => spE LSm (fl i) a.val

/-- homogeneity of a convolution kernel -/
def Homog {r' r : ℕ} (phi : Fin r' → Fin r → ZMod 5 × ZMod 5 → ZMod 5)
    (w : Fin r → ZMod 4) (w' : Fin r' → ZMod 4) : Prop :=
  ∀ (κ : ZMod 4) (k' : Fin r') (k : Fin r) (m : ZMod 5 × ZMod 5),
    phi k' k m * pw (κ * w k) = pw (κ * w' k') * phi k' k (pw (-κ) * m.1, pw (-κ) * m.2)

instance {r' r : ℕ} (phi : Fin r' → Fin r → ZMod 5 × ZMod 5 → ZMod 5)
    (w : Fin r → ZMod 4) (w' : Fin r' → ZMod 4) : Decidable (Homog phi w w') := by
  unfold Homog; infer_instance

theorem homog1 : Homog phi1 w1 w0 := by decide +kernel
theorem homog2 : Homog phi2 w2 w1 := by decide +kernel
theorem homog3 : Homog phi3 w3 w2 := by decide +kernel

def actE (r : ℕ) (g : G5) : Idx r ≃ Idx r where
  toFun j := (j.1, act g j.2)
  invFun j := (j.1, iact g j.2)
  left_inv j := by simp [iact_act]
  right_inv j := by simp [act_iact]

theorem conv_intertw {r' r : ℕ} (phi : Fin r' → Fin r → ZMod 5 × ZMod 5 → ZMod 5)
    (w : Fin r → ZMod 4) (w' : Fin r' → ZMod 4) (h : Homog phi w w') (g : G5) (F : Idx r → K5) :
    (convM phi).mulVec (rhoP w g F) = rhoP w' g ((convM phi).mulVec F) := by
  funext i
  rw [rhoP_apply]
  simp only [Matrix.mulVec, dotProduct, convM, rhoP_apply]
  rw [← Equiv.sum_comp (actE r g), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h1 := h g.k i.1 j.1 (i.2 - act g j.2)
  have h2 := pw_neg_mul g.k
  have e : (pw (-g.k) * (i.2 - act g j.2).1, pw (-g.k) * (i.2 - act g j.2).2)
      = iact g i.2 - j.2 := by
    ext
    · simp only [iact, act, Prod.fst_sub]; linear_combination (-j.2.1) * h2
    · simp only [iact, act, Prod.snd_sub]; linear_combination (-j.2.2) * h2
  rw [e] at h1
  simp only [actE, Equiv.coe_fn_mk, iact_act]
  rw [← mul_assoc, h1, mul_assoc]

theorem E_intertw (g : G5) (F : Idx 1 → K5) :
    EM.mulVec (rhoP w0 g F) = rhoM g (EM.mulVec F) := by
  have hw : ∀ j : Idx 1, pw (g.k * w0 j.1) = 1 := by
    intro j
    have : w0 j.1 = 0 := by simp [w0]
    rw [this, mul_zero, pw_zero]
  have e0 : ∀ a : Fin 2, EM.mulVec (rhoP w0 g F) a = ∑ j : Idx 1, EM a (actE 1 g j) * F j := by
    intro a
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (actE 1 g)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [rhoP_apply, hw]
    simp only [actE, Equiv.coe_fn_mk, iact_act, one_mul]
  funext a
  rw [e0, rhoM_apply]
  fin_cases a
  · simp [EM, Matrix.mulVec, dotProduct]
  · simp only [EM, Matrix.mulVec, dotProduct, actE, act, Equiv.coe_fn_mk, Fin.mk_one,
      Fin.isValue, one_ne_zero, if_false, if_true, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring

theorem Z0 : EM * convM phi1 = 0 := by decide +kernel
theorem I0 : EM * SmM = 1 := by decide +kernel
theorem I1 : convM phi1 * (spM LS0 : Matrix (Idx 2) (Idx 1) K5) + SmM * EM = 1 := by
  decide +kernel

theorem fin2_cases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
theorem fin3_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
theorem fin4_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem Z1 : convM phi1 * convM phi2 = 0 := by decide +kernel

theorem I2_0_0 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * (spM LS1 : Matrix (Idx 3) (Idx 2) K5)
      + (spM LS0 : Matrix (Idx 2) (Idx 1) K5) * convM phi1) ((0 : Fin 2), n) ((0 : Fin 2), n')
      = (1 : Matrix (Idx 2) (Idx 2) K5) ((0 : Fin 2), n) ((0 : Fin 2), n') := by decide +kernel

theorem I2_0_1 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * (spM LS1 : Matrix (Idx 3) (Idx 2) K5)
      + (spM LS0 : Matrix (Idx 2) (Idx 1) K5) * convM phi1) ((0 : Fin 2), n) ((1 : Fin 2), n')
      = (1 : Matrix (Idx 2) (Idx 2) K5) ((0 : Fin 2), n) ((1 : Fin 2), n') := by decide +kernel

theorem I2_1_0 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * (spM LS1 : Matrix (Idx 3) (Idx 2) K5)
      + (spM LS0 : Matrix (Idx 2) (Idx 1) K5) * convM phi1) ((1 : Fin 2), n) ((0 : Fin 2), n')
      = (1 : Matrix (Idx 2) (Idx 2) K5) ((1 : Fin 2), n) ((0 : Fin 2), n') := by decide +kernel

theorem I2_1_1 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * (spM LS1 : Matrix (Idx 3) (Idx 2) K5)
      + (spM LS0 : Matrix (Idx 2) (Idx 1) K5) * convM phi1) ((1 : Fin 2), n) ((1 : Fin 2), n')
      = (1 : Matrix (Idx 2) (Idx 2) K5) ((1 : Fin 2), n) ((1 : Fin 2), n') := by decide +kernel

theorem I2 : convM phi2 * (spM LS1 : Matrix (Idx 3) (Idx 2) K5)
      + (spM LS0 : Matrix (Idx 2) (Idx 1) K5) * convM phi1 = 1 := by
  apply Matrix.ext
  rintro ⟨k, n⟩ ⟨l, n'⟩
  have hi := fin2_cases k
  have hj := fin2_cases l
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact I2_0_0 n n'
  · exact I2_0_1 n n'
  · exact I2_1_0 n n'
  · exact I2_1_1 n n'

theorem Z2_0_0 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * convM phi3) ((0 : Fin 2), n) ((0 : Fin 4), n')
      = (0 : Matrix (Idx 2) (Idx 4) K5) ((0 : Fin 2), n) ((0 : Fin 4), n') := by decide +kernel

theorem Z2_0_1 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * convM phi3) ((0 : Fin 2), n) ((1 : Fin 4), n')
      = (0 : Matrix (Idx 2) (Idx 4) K5) ((0 : Fin 2), n) ((1 : Fin 4), n') := by decide +kernel

theorem Z2_0_2 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * convM phi3) ((0 : Fin 2), n) ((2 : Fin 4), n')
      = (0 : Matrix (Idx 2) (Idx 4) K5) ((0 : Fin 2), n) ((2 : Fin 4), n') := by decide +kernel

theorem Z2_0_3 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * convM phi3) ((0 : Fin 2), n) ((3 : Fin 4), n')
      = (0 : Matrix (Idx 2) (Idx 4) K5) ((0 : Fin 2), n) ((3 : Fin 4), n') := by decide +kernel

theorem Z2_1_0 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * convM phi3) ((1 : Fin 2), n) ((0 : Fin 4), n')
      = (0 : Matrix (Idx 2) (Idx 4) K5) ((1 : Fin 2), n) ((0 : Fin 4), n') := by decide +kernel

theorem Z2_1_1 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * convM phi3) ((1 : Fin 2), n) ((1 : Fin 4), n')
      = (0 : Matrix (Idx 2) (Idx 4) K5) ((1 : Fin 2), n) ((1 : Fin 4), n') := by decide +kernel

theorem Z2_1_2 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * convM phi3) ((1 : Fin 2), n) ((2 : Fin 4), n')
      = (0 : Matrix (Idx 2) (Idx 4) K5) ((1 : Fin 2), n) ((2 : Fin 4), n') := by decide +kernel

theorem Z2_1_3 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi2 * convM phi3) ((1 : Fin 2), n) ((3 : Fin 4), n')
      = (0 : Matrix (Idx 2) (Idx 4) K5) ((1 : Fin 2), n) ((3 : Fin 4), n') := by decide +kernel

theorem Z2 : convM phi2 * convM phi3 = 0 := by
  apply Matrix.ext
  rintro ⟨k, n⟩ ⟨l, n'⟩
  have hi := fin2_cases k
  have hj := fin4_cases l
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
  · exact Z2_0_0 n n'
  · exact Z2_0_1 n n'
  · exact Z2_0_2 n n'
  · exact Z2_0_3 n n'
  · exact Z2_1_0 n n'
  · exact Z2_1_1 n n'
  · exact Z2_1_2 n n'
  · exact Z2_1_3 n n'

theorem I3_0_0 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2) ((0 : Fin 3), n) ((0 : Fin 3), n')
      = (1 : Matrix (Idx 3) (Idx 3) K5) ((0 : Fin 3), n) ((0 : Fin 3), n') := by decide +kernel

theorem I3_0_1 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2) ((0 : Fin 3), n) ((1 : Fin 3), n')
      = (1 : Matrix (Idx 3) (Idx 3) K5) ((0 : Fin 3), n) ((1 : Fin 3), n') := by decide +kernel

theorem I3_0_2 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2) ((0 : Fin 3), n) ((2 : Fin 3), n')
      = (1 : Matrix (Idx 3) (Idx 3) K5) ((0 : Fin 3), n) ((2 : Fin 3), n') := by decide +kernel

theorem I3_1_0 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2) ((1 : Fin 3), n) ((0 : Fin 3), n')
      = (1 : Matrix (Idx 3) (Idx 3) K5) ((1 : Fin 3), n) ((0 : Fin 3), n') := by decide +kernel

theorem I3_1_1 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2) ((1 : Fin 3), n) ((1 : Fin 3), n')
      = (1 : Matrix (Idx 3) (Idx 3) K5) ((1 : Fin 3), n) ((1 : Fin 3), n') := by decide +kernel

theorem I3_1_2 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2) ((1 : Fin 3), n) ((2 : Fin 3), n')
      = (1 : Matrix (Idx 3) (Idx 3) K5) ((1 : Fin 3), n) ((2 : Fin 3), n') := by decide +kernel

theorem I3_2_0 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2) ((2 : Fin 3), n) ((0 : Fin 3), n')
      = (1 : Matrix (Idx 3) (Idx 3) K5) ((2 : Fin 3), n) ((0 : Fin 3), n') := by decide +kernel

theorem I3_2_1 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2) ((2 : Fin 3), n) ((1 : Fin 3), n')
      = (1 : Matrix (Idx 3) (Idx 3) K5) ((2 : Fin 3), n) ((1 : Fin 3), n') := by decide +kernel

theorem I3_2_2 : ∀ (n n' : ZMod 5 × ZMod 5),
    (convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2) ((2 : Fin 3), n) ((2 : Fin 3), n')
      = (1 : Matrix (Idx 3) (Idx 3) K5) ((2 : Fin 3), n) ((2 : Fin 3), n') := by decide +kernel

theorem I3 : convM phi3 * (spM LS2 : Matrix (Idx 4) (Idx 3) K5)
      + (spM LS1 : Matrix (Idx 3) (Idx 2) K5) * convM phi2 = 1 := by
  apply Matrix.ext
  rintro ⟨k, n⟩ ⟨l, n'⟩
  have hi := fin3_cases k
  have hj := fin3_cases l
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact I3_0_0 n n'
  · exact I3_0_1 n n'
  · exact I3_0_2 n n'
  · exact I3_1_0 n n'
  · exact I3_1_1 n n'
  · exact I3_1_2 n n'
  · exact I3_2_0 n n'
  · exact I3_2_1 n n'
  · exact I3_2_2 n n'

theorem comp_zero_vec {n m l : Type} [Fintype n] [Fintype m] [Fintype l]
    (A : Matrix n m K5) (B : Matrix m l K5) (h : A * B = 0) (v : l → K5) :
    A.mulVec (B.mulVec v) = 0 := by
  rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

noncomputable def toA {V W : Type} [AddCommGroup V] [Module K5 V] [AddCommGroup W] [Module K5 W]
    (ρ : Representation K5 G5 V) (σ : Representation K5 G5 W) (f : V →ₗ[K5] W)
    (h : ∀ g v, f (ρ g v) = σ g (f v)) : ρ.asModule →ₗ[A5] σ.asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule ρ σ
    { toLinearMap := f, isIntertwining' := fun g => LinearMap.ext (h g) }

theorem lin_comm {V W : Type} [AddCommGroup V] [Module K5 V] [AddCommGroup W] [Module K5 W]
    (ρ : Representation K5 G5 V) (σ : Representation K5 G5 W)
    (φ : ρ.asModule →ₗ[A5] σ.asModule) (g : G5) (v : ρ.asModule) :
    φ (ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv v)))
      = σ.asModuleEquiv.symm (σ g (σ.asModuleEquiv (φ v))) := by
  have h := φ.map_smul (MonoidAlgebra.single g (1 : K5)) v
  rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul] at h
  exact h


theorem toA_apply {V W : Type} [AddCommGroup V] [Module K5 V] [AddCommGroup W] [Module K5 W]
    (ρ : Representation K5 G5 V) (σ : Representation K5 G5 W) (f : V →ₗ[K5] W)
    (h : ∀ g v, f (ρ g v) = σ g (f v)) (v : ρ.asModule) :
    toA ρ σ f h v = σ.asModuleEquiv.symm (f (ρ.asModuleEquiv v)) := rfl

theorem ht1 (v : Idx 1 → K5) (hv : EM.mulVec v = 0) :
    (convM phi1).mulVec ((spM LS0 : Matrix (Idx 2) (Idx 1) K5).mulVec v) = v := by
  have h2 : (convM phi1 * (spM LS0 : Matrix (Idx 2) (Idx 1) K5) + SmM * EM).mulVec v = v := by
    rw [I1, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_zero, add_zero] at h2
  exact h2

theorem ht2 (v : Idx 2 → K5) (hv : (convM phi1).mulVec v = 0) :
    (convM phi2).mulVec ((spM LS1 : Matrix (Idx 3) (Idx 2) K5).mulVec v) = v := by
  have := congrArg (fun M => M.mulVec v) I2
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, hv,
    Matrix.mulVec_zero, add_zero] at this
  exact this

theorem ht3 (v : Idx 3 → K5) (hv : (convM phi2).mulVec v = 0) :
    (convM phi3).mulVec ((spM LS2 : Matrix (Idx 4) (Idx 3) K5).mulVec v) = v := by
  have := congrArg (fun M => M.mulVec v) I3
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, hv,
    Matrix.mulVec_zero, add_zero] at this
  exact this

noncomputable def g0 : PP w0 →ₗ[A5] rhoM.asModule :=
  toA (rhoP w0) rhoM EM.mulVecLin (fun g v => E_intertw g v)

noncomputable def dA {r' r : ℕ} (phi : Fin r' → Fin r → ZMod 5 × ZMod 5 → ZMod 5)
    (w : Fin r → ZMod 4) (w' : Fin r' → ZMod 4) (h : Homog phi w w') : PP w →ₗ[A5] PP w' :=
  toA (rhoP w) (rhoP w') (convM phi).mulVecLin (fun g v => conv_intertw phi w w' h g v)

theorem g0_apply (v : PP w0) :
    g0 v = rhoM.asModuleEquiv.symm (EM.mulVec ((rhoP w0).asModuleEquiv v)) := by
  rfl

theorem dA_apply {r' r : ℕ} (phi : Fin r' → Fin r → ZMod 5 × ZMod 5 → ZMod 5)
    (w : Fin r → ZMod 4) (w' : Fin r' → ZMod 4) (h : Homog phi w w') (v : PP w) :
    dA phi w w' h v
      = (rhoP w').asModuleEquiv.symm ((convM phi).mulVec ((rhoP w).asModuleEquiv v)) := by
  rfl

theorem g0_surj : Function.Surjective g0 := by
  intro x
  refine ⟨(rhoP w0).asModuleEquiv.symm (SmM.mulVec (rhoM.asModuleEquiv x)), ?_⟩
  rw [g0_apply, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, I0, Matrix.one_mulVec,
    LinearEquiv.symm_apply_apply]

theorem g0_dA_zero (v : PP w1) : g0 (dA phi1 w1 w0 homog1 v) = 0 := by
  rw [g0_apply, dA_apply, LinearEquiv.apply_symm_apply, comp_zero_vec EM (convM phi1) Z0,
    map_zero]

noncomputable def g1 : PP w1 →ₗ[A5] LinearMap.ker g0 :=
  (dA phi1 w1 w0 homog1).codRestrict (LinearMap.ker g0) (fun v => by
    rw [LinearMap.mem_ker]; exact g0_dA_zero v)

theorem g1_coe (v : PP w1) : ((g1 v : LinearMap.ker g0) : PP w0) = dA phi1 w1 w0 homog1 v := rfl

theorem g1_surj : Function.Surjective g1 := by
  rintro ⟨x, hx⟩
  rw [LinearMap.mem_ker, g0_apply] at hx
  have hx' : EM.mulVec ((rhoP w0).asModuleEquiv x) = 0 := by
    have := congrArg rhoM.asModuleEquiv hx
    rw [LinearEquiv.apply_symm_apply, map_zero] at this
    exact this
  refine ⟨(rhoP w1).asModuleEquiv.symm ((spM LS0 : Matrix (Idx 2) (Idx 1) K5).mulVec
    ((rhoP w0).asModuleEquiv x)), Subtype.ext ?_⟩
  rw [g1_coe, dA_apply, LinearEquiv.apply_symm_apply,
    ht1 _ hx', LinearEquiv.symm_apply_apply]

theorem g1_dA_zero (v : PP w2) : g1 (dA phi2 w2 w1 homog2 v) = 0 := by
  apply Subtype.ext
  rw [g1_coe, dA_apply, dA_apply, LinearEquiv.apply_symm_apply,
    comp_zero_vec (convM phi1) (convM phi2) Z1, map_zero]
  rfl

noncomputable def g2 : PP w2 →ₗ[A5] LinearMap.ker g1 :=
  (dA phi2 w2 w1 homog2).codRestrict (LinearMap.ker g1) (fun v => by
    rw [LinearMap.mem_ker]; exact g1_dA_zero v)

theorem g2_coe (v : PP w2) : ((g2 v : LinearMap.ker g1) : PP w1) = dA phi2 w2 w1 homog2 v := rfl

theorem g2_surj : Function.Surjective g2 := by
  rintro ⟨x, hx⟩
  rw [LinearMap.mem_ker] at hx
  have hx' : (convM phi1).mulVec ((rhoP w1).asModuleEquiv x) = 0 := by
    have := congrArg Subtype.val hx
    rw [g1_coe, dA_apply] at this
    have := congrArg (rhoP w0).asModuleEquiv this
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this]; rfl
  refine ⟨(rhoP w2).asModuleEquiv.symm ((spM LS1 : Matrix (Idx 3) (Idx 2) K5).mulVec
    ((rhoP w1).asModuleEquiv x)), Subtype.ext ?_⟩
  rw [g2_coe, dA_apply, LinearEquiv.apply_symm_apply,
    ht2 _ hx', LinearEquiv.symm_apply_apply]

theorem g2_dA_zero (v : PP w3) : g2 (dA phi3 w3 w2 homog3 v) = 0 := by
  apply Subtype.ext
  rw [g2_coe, dA_apply, dA_apply, LinearEquiv.apply_symm_apply,
    comp_zero_vec (convM phi2) (convM phi3) Z2, map_zero]
  rfl

noncomputable def g3 : PP w3 →ₗ[A5] LinearMap.ker g2 :=
  (dA phi3 w3 w2 homog3).codRestrict (LinearMap.ker g2) (fun v => by
    rw [LinearMap.mem_ker]; exact g2_dA_zero v)

theorem g3_coe (v : PP w3) : ((g3 v : LinearMap.ker g2) : PP w2) = dA phi3 w3 w2 homog3 v := rfl

theorem g3_surj : Function.Surjective g3 := by
  rintro ⟨x, hx⟩
  rw [LinearMap.mem_ker] at hx
  have hx' : (convM phi2).mulVec ((rhoP w2).asModuleEquiv x) = 0 := by
    have := congrArg Subtype.val hx
    rw [g2_coe, dA_apply] at this
    have := congrArg (rhoP w1).asModuleEquiv this
    rw [LinearEquiv.apply_symm_apply] at this
    rw [this]; rfl
  refine ⟨(rhoP w3).asModuleEquiv.symm ((spM LS2 : Matrix (Idx 4) (Idx 3) K5).mulVec
    ((rhoP w2).asModuleEquiv x)), Subtype.ext ?_⟩
  rw [g3_coe, dA_apply, LinearEquiv.apply_symm_apply,
    ht3 _ hx', LinearEquiv.symm_apply_apply]

theorem delta_h : ∀ (k : Fin 4) (i : Idx 4),
    rhoP w3 ⟨0, 0, 1⟩ (Pi.single (k, ((0 : ZMod 5), (0 : ZMod 5))) (1 : K5)) i
      = pw (w3 k) * (Pi.single (k, ((0 : ZMod 5), (0 : ZMod 5))) (1 : K5) : Idx 4 → K5) i := by
  decide +kernel

theorem delta_n : ∀ (k : Fin 4) (a b : ZMod 5) (i : Idx 4),
    rhoP w3 ⟨a, b, 0⟩ (Pi.single (k, ((0 : ZMod 5), (0 : ZMod 5))) (1 : K5)) i
      = (Pi.single (k, (a, b)) (1 : K5) : Idx 4 → K5) i := by
  decide +kernel

theorem wt_fin : ∀ (k : Fin 4) (m0 m1 : ZMod 5),
    pw (w3 k) * m0 = m0 → pw (w3 k) * m1 = pw 1 * m1 + 0 * m0 → m0 = 0 ∧ m1 = 0 := by
  decide +kernel


noncomputable def dl (k : Fin 4) (a b : ZMod 5) : PP w3 :=
  (rhoP w3).asModuleEquiv.symm (Pi.single (k, (a, b)) (1 : K5))

theorem hom_zero_basis0 (φ : PP w3 →ₗ[A5] rhoM.asModule) (k : Fin 4) : φ (dl k 0 0) = 0 := by
  have h := lin_comm (rhoP w3) rhoM φ ⟨0, 0, 1⟩ (dl k 0 0)
  have e : (rhoP w3 ⟨0, 0, 1⟩ ((rhoP w3).asModuleEquiv (dl k 0 0)))
      = (rhoP w3).asModuleEquiv (pw (w3 k) • dl k 0 0) := by
    funext i; exact delta_h k i
  rw [e, LinearEquiv.symm_apply_apply, LinearMap.map_smul_of_tower] at h
  have c0 : pw (w3 k) * rhoM.asModuleEquiv (φ (dl k 0 0)) 0
      = rhoM.asModuleEquiv (φ (dl k 0 0)) 0 := congrFun h 0
  have c1 : pw (w3 k) * rhoM.asModuleEquiv (φ (dl k 0 0)) 1
      = pw 1 * rhoM.asModuleEquiv (φ (dl k 0 0)) 1
        + 0 * rhoM.asModuleEquiv (φ (dl k 0 0)) 0 := congrFun h 1
  have := wt_fin k _ _ c0 c1
  apply rhoM.asModuleEquiv.injective
  funext i; fin_cases i
  · exact this.1
  · exact this.2

theorem hom_zero_basis (φ : PP w3 →ₗ[A5] rhoM.asModule) (k : Fin 4) (a b : ZMod 5) :
    φ (dl k a b) = 0 := by
  have h := lin_comm (rhoP w3) rhoM φ ⟨a, b, 0⟩ (dl k 0 0)
  have e : (rhoP w3 ⟨a, b, 0⟩ ((rhoP w3).asModuleEquiv (dl k 0 0)))
      = (rhoP w3).asModuleEquiv (dl k a b) := by
    funext i; exact delta_n k a b i
  rw [e, LinearEquiv.symm_apply_apply, hom_zero_basis0, map_zero, map_zero, map_zero] at h
  exact h

theorem hom_zero (φ : PP w3 →ₗ[A5] rhoM.asModule) : φ = 0 := by
  have hK : ((rhoM.asModuleEquiv.toLinearMap ∘ₗ φ.restrictScalars K5) ∘ₗ
      (rhoP w3).asModuleEquiv.symm.toLinearMap : (Idx 4 → K5) →ₗ[K5] (Fin 2 → K5)) = 0 := by
    apply LinearMap.pi_ext'
    intro i
    apply LinearMap.ext_ring
    obtain ⟨k, a, b⟩ := i
    have := hom_zero_basis φ k a b
    show rhoM.asModuleEquiv (φ (dl k a b)) = 0
    rw [this, map_zero]
  apply LinearMap.ext
  intro v
  have := LinearMap.congr_fun hK ((rhoP w3).asModuleEquiv v)
  have h2 : rhoM.asModuleEquiv (φ ((rhoP w3).asModuleEquiv.symm ((rhoP w3).asModuleEquiv v)))
      = 0 := this
  rw [LinearEquiv.symm_apply_apply] at h2
  apply rhoM.asModuleEquiv.injective
  rw [h2]
  rfl

theorem MM_ext3 [HasExt.{w} (ModuleCat.{0} A5)] : Subsingleton (Ext MM MM 3) := by
  have := PP_projective w0
  have := PP_projective w1
  have := PP_projective w2
  refine ext3_of_data g0 g0_surj g1 g1_surj g2 g2_surj (fun f => ?_)
  have h := hom_zero (f ∘ₗ g3)
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := g3_surj x
  exact LinearMap.congr_fun h y

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_12748.main) := by
  intro h
  have h3 := h G5 K5 MM MM_finite MM_indec (@MM_ext1 (HasExt.standard _)) 3 (by norm_num)
  have h4 := @MM_ext3 (HasExt.standard _)
  exact (not_nontrivial_iff_subsingleton.mpr h4) h3
