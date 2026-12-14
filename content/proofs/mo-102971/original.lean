import OMAStatements.S_mo_102971

/-
Crux: For every group G with a finite underlying type, every n m : ℕ and
every pair of complex representations ρ : Representation G n and
τ : Representation G m, there exists D : ℕ such that for every d : ℕ with
D ≤ d the following holds. For every G-equivariant polynomial map of degree
at most d + 1 from ℂ^n to ℂ^m, its vector of coordinate polynomials belongs to
the ℂ[x₁, …, xₙ]-submodule of ℂ[x₁, …, xₙ]^m spanned by the coordinate
vectors of all G-equivariant polynomial maps of degree at most d.
-/


open AlgebraicGeometry CategoryTheory
open scoped BigOperators
open OMA.S_mo_102971 hiding main

namespace OMA.CompatibleResolution

variable {G : Type} [Group G] {n m d : ℕ}

abbrev Coeff (n m d : ℕ) := (Fin m × Exponent n d) → ℂ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

def pack (c : Coeff n m d) (u : Fin n → ℂ) : Coordinate n m d → ℂ :=
  Sum.elim c u

noncomputable def symbolic (c : Coeff n m d) : Fin m → Poly n :=
  fun j => ∑ e : Exponent n d, MvPolynomial.C (c (j, e)) *
    ∏ i, MvPolynomial.X i ^ (e.val i).val

theorem symbolic_eval (c : Coeff n m d) (u : Fin n → ℂ) (j : Fin m) :
    MvPolynomial.eval u (symbolic c j) = evalPolynomial (pack c u) u j := by
  simp [symbolic, evalPolynomial, pack]

noncomputable def atPoint (u : Fin n → ℂ) : Coeff n m d →ₗ[ℂ] (Fin m → ℂ) where
  toFun c := evalPolynomial (pack c u) u
  map_add' c b := by
    ext j
    simp [evalPolynomial, pack, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext j
    simp [evalPolynomial, pack, mul_assoc, Finset.mul_sum]

theorem atPoint_pack (a : Coordinate n m d → ℂ) :
    atPoint (fun i => a (.inr i)) (fun j => a (.inl j)) =
      evalPolynomial a (fun i => a (.inr i)) := by
  rfl

noncomputable def equivariant (ρ : Representation G n) (τ : Representation G m) (d : ℕ) :
    Submodule ℂ (Coeff n m d) :=
  ⨅ g : G, ⨅ u : Fin n → ℂ,
    LinearMap.ker (atPoint (ρ g u) - (τ g).toLinearMap.comp (atPoint u))

theorem mem_equivariant (ρ : Representation G n) (τ : Representation G m)
    (c : Coeff n m d) :
    c ∈ equivariant ρ τ d ↔ ∀ g u, atPoint (ρ g u) c = τ g (atPoint u c) := by
  simp [equivariant, sub_eq_zero]

def lowerExponent (e : Exponent n (d + 1)) (h : (∑ i, (e.val i).val) ≤ d) :
    Exponent n d :=
  ⟨fun i => ⟨(e.val i).val, Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := fun k => (e.val k).val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)⟩, h⟩

def raiseExponent (e : Exponent n d) : Exponent n (d + 1) :=
  ⟨fun i => (e.val i).castSucc, e.property.trans (Nat.le_succ d)⟩

def exponentEquiv : Exponent n d ≃
    {e : Exponent n (d + 1) // (∑ i, (e.val i).val) ≤ d} where
  toFun e := ⟨raiseExponent e, e.property⟩
  invFun e := lowerExponent e.val e.property
  left_inv e := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl

noncomputable def extendCoeff : Coeff n m d →ₗ[ℂ] Coeff n m (d + 1) where
  toFun c z :=
    if h : (∑ i, (z.2.val i).val) ≤ d then c (z.1, lowerExponent z.2 h) else 0
  map_add' c b := by
    classical
    funext z
    dsimp
    split <;> simp
  map_smul' a c := by
    classical
    funext z
    dsimp
    split <;> simp

theorem extendCoeff_injective : Function.Injective (extendCoeff (n := n) (m := m) (d := d)) := by
  intro c b h
  funext ⟨j, e⟩
  have he := congrFun h (j, raiseExponent e)
  have hl : lowerExponent (raiseExponent e) e.property = e := exponentEquiv.left_inv e
  change (if h' : (∑ i, ((raiseExponent e).val i).val) ≤ d then
      c (j, lowerExponent (raiseExponent e) h') else 0) =
    (if h' : (∑ i, ((raiseExponent e).val i).val) ≤ d then
      b (j, lowerExponent (raiseExponent e) h') else 0) at he
  have h' : (∑ i, ((raiseExponent e).val i).val) ≤ d := e.property
  simpa only [dif_pos h', hl] using he

theorem symbolic_extend (c : Coeff n m d) : symbolic (extendCoeff c) = symbolic c := by
  classical
  funext j
  unfold symbolic
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e : Exponent n (d + 1) =>
    (∑ i, (e.val i).val) ≤ d)]
  have hz : (∑ e : {e : Exponent n (d + 1) // ¬ (∑ i, (e.val i).val) ≤ d},
      MvPolynomial.C (extendCoeff c (j, e.val)) *
      ∏ i, MvPolynomial.X i ^ (e.val.val i).val) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    simp [extendCoeff, e.property]
  rw [hz, add_zero]
  symm
  apply Fintype.sum_equiv exponentEquiv
  intro e
  have hl : lowerExponent (raiseExponent e) e.property = e := exponentEquiv.left_inv e
  have h' : (∑ i, ((raiseExponent e).val i).val) ≤ d := e.property
  change _ = MvPolynomial.C (if h : (∑ i, ((raiseExponent e).val i).val) ≤ d
      then c (j, lowerExponent (raiseExponent e) h) else 0) *
    ∏ i, MvPolynomial.X i ^ ((raiseExponent e).val i).val
  rw [dif_pos h', hl]
  rfl

theorem atPoint_extend (c : Coeff n m d) (u : Fin n → ℂ) :
    atPoint u (extendCoeff c) = atPoint u c := by
  funext j
  change evalPolynomial (pack (extendCoeff c) u) u j = evalPolynomial (pack c u) u j
  rw [← symbolic_eval, ← symbolic_eval, symbolic_extend]

noncomputable def equivariantExtend (ρ : Representation G n) (τ : Representation G m) :
    equivariant ρ τ d →ₗ[ℂ] equivariant ρ τ (d + 1) :=
  (extendCoeff.comp (equivariant ρ τ d).subtype).codRestrict _ fun c => by
    have hc := (mem_equivariant ρ τ c.val).mp c.property
    exact (mem_equivariant ρ τ _).mpr fun g u => by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, atPoint_extend] using hc g u

noncomputable def evaluationSpan (ρ : Representation G n) (τ : Representation G m) (d : ℕ) :
    Submodule (Poly n) (Fin m → Poly n) :=
  Submodule.span (Poly n) (Set.range fun c : equivariant ρ τ d => symbolic c.val)

theorem evaluationSpan_mono (ρ : Representation G n) (τ : Representation G m) :
    Monotone (evaluationSpan ρ τ) := by
  apply monotone_nat_of_le_succ
  intro d
  apply Submodule.span_le.mpr
  rintro _ ⟨c, rfl⟩
  apply Submodule.subset_span
  exact ⟨equivariantExtend ρ τ c, symbolic_extend c.val⟩

theorem evaluationSpan_stabilizes (ρ : Representation G n) (τ : Representation G m) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d → evaluationSpan ρ τ d = evaluationSpan ρ τ (d + 1) := by
  have h := (monotone_stabilizes_iff_noetherian.mpr
    (show IsNoetherian (Poly n) (Fin m → Poly n) from inferInstance)) ⟨_, evaluationSpan_mono ρ τ⟩
  obtain ⟨D, hD⟩ := h
  refine ⟨D, fun d hd => ?_⟩
  have h₁ : evaluationSpan ρ τ D = evaluationSpan ρ τ d := hD d hd
  have h₂ : evaluationSpan ρ τ D = evaluationSpan ρ τ (d + 1) :=
    hD (d + 1) (Nat.le_succ_of_le hd)
  exact h₁.symm.trans h₂

structure CoefficientSplit (ρ : Representation G n) (τ : Representation G m) (d : ℕ) where
  dim : ℕ
  low : Coeff n m (d + 1) →ₗ[ℂ] equivariant ρ τ d
  param : Coeff n m (d + 1) →ₗ[ℂ] (Fin dim → ℂ)
  extra : (Fin dim → ℂ) →ₗ[ℂ] equivariant ρ τ (d + 1)
  low_extend : ∀ c : equivariant ρ τ d, low (extendCoeff c.val) = c
  param_extend : ∀ c : equivariant ρ τ d, param (extendCoeff c.val) = 0
  low_extra : ∀ x, low (extra x).val = 0
  param_extra : ∀ x, param (extra x).val = x
  reconstruct : ∀ c ∈ equivariant ρ τ (d + 1), extendCoeff (low c).val + (extra (param c)).val = c

theorem nonempty_coefficientSplit (ρ : Representation G n) (τ : Representation G m) (d : ℕ) :
    Nonempty (CoefficientSplit ρ τ d) := by
  classical
  let E := equivariant ρ τ d
  let E' := equivariant ρ τ (d + 1)
  let I := extendCoeff.comp E.subtype
  obtain ⟨L, hL⟩ := I.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (extendCoeff_injective.comp Subtype.val_injective))
  have hLI (c : E) : L (I c) = c := DFunLike.congr_fun hL c
  let K := LinearMap.ker (L.comp E'.subtype)
  letI : Module.Free ℂ K := Module.Free.of_basis (Module.Basis.ofVectorSpace ℂ K)
  letI : Module.Finite ℂ K :=
    inferInstanceAs (Module.Finite ℂ ↥(LinearMap.ker (L.comp E'.subtype)))
  let b := Module.finBasis ℂ K
  let B := (E'.subtype.comp K.subtype).comp b.equivFun.symm.toLinearMap
  obtain ⟨P, hP⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (Subtype.val_injective.comp (Subtype.val_injective.comp b.equivFun.symm.injective)))
  have hPB (x : Fin (Module.finrank ℂ K) → ℂ) : P (B x) = x := DFunLike.congr_fun hP x
  let T : Coeff n m (d + 1) →ₗ[ℂ] Coeff n m (d + 1) := LinearMap.id - I.comp L
  have hLT (c) : L (T c) = 0 := by
    change L (c - I (L c)) = 0
    rw [map_sub, hLI, sub_self]
  have hLB (x : Fin (Module.finrank ℂ K) → ℂ) : L (B x) = 0 :=
    (b.equivFun.symm x).property
  refine ⟨⟨_, L, P.comp T, K.subtype.comp b.equivFun.symm.toLinearMap, hLI, ?_, hLB, ?_, ?_⟩⟩
  · intro c
    change P (I c - I (L (I c))) = 0
    rw [hLI, sub_self, map_zero]
  · intro x
    change P (B x - I (L (B x))) = x
    rw [hLB, map_zero, sub_zero, hPB]
  · intro c hc
    have hTc : T c ∈ E' := E'.sub_mem hc (equivariantExtend ρ τ (L c)).property
    let k : K := ⟨⟨T c, hTc⟩, hLT c⟩
    have hk : B (b.equivFun k) = T c := by
      change (b.equivFun.symm (b.equivFun k)).val.val = T c
      rw [b.equivFun.symm_apply_apply]
    have hp : P (T c) = b.equivFun k := by rw [← hPB (b.equivFun k), hk]
    change I (L c) + B (P (T c)) = c
    rw [hp, hk]
    change I (L c) + (c - I (L c)) = c
    abel

variable {ρ : Representation G n} {τ : Representation G m}

theorem exists_correction (h : evaluationSpan ρ τ d = evaluationSpan ρ τ (d + 1))
    (c : equivariant ρ τ (d + 1)) :
    ∃ w : equivariant ρ τ d →₀ Poly n,
      Finsupp.linearCombination (Poly n) (fun b : equivariant ρ τ d => symbolic b.val) w =
        symbolic c.val := by
  apply Finsupp.mem_span_range_iff_exists_finsupp.mp
  change symbolic c.val ∈ evaluationSpan ρ τ d
  rw [h]
  exact Submodule.subset_span ⟨c, rfl⟩

noncomputable def correctionAt (w : equivariant ρ τ d →₀ Poly n) (u : Fin n → ℂ) :
    equivariant ρ τ d :=
  w.sum fun b f => MvPolynomial.eval u f • b

theorem eval_correctionAt (w : equivariant ρ τ d →₀ Poly n)
    (c : equivariant ρ τ (d + 1))
    (hw : Finsupp.linearCombination (Poly n) (fun b : equivariant ρ τ d => symbolic b.val) w =
        symbolic c.val) (u : Fin n → ℂ) :
    atPoint u (correctionAt w u).val = atPoint u c.val := by
  funext j
  have h := congrArg (fun p : Fin m → Poly n => MvPolynomial.eval u (p j)) hw
  rw [Finsupp.linearCombination_apply] at h
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    symbolic_eval] at h
  change (atPoint u ((equivariant ρ τ d).subtype (correctionAt w u))) j = _
  simpa [correctionAt, Finsupp.sum, atPoint, Pi.smul_apply] using h

section PointRings

variable {σ γ : Type}

noncomputable def pointIdeal (S : Set (σ → ℂ)) : Ideal (MvPolynomial σ ℂ) :=
  ⨅ x : S, RingHom.ker (MvPolynomial.eval x.val)

abbrev PointRing (S : Set (σ → ℂ)) := MvPolynomial σ ℂ ⧸ pointIdeal S

theorem mem_pointIdeal {S : Set (σ → ℂ)} {p : MvPolynomial σ ℂ} :
    p ∈ pointIdeal S ↔ ∀ x ∈ S, MvPolynomial.eval x p = 0 := by
  simp [pointIdeal, SetCoe.forall]

theorem pointRing_eq {S : Set (σ → ℂ)} {p q : MvPolynomial σ ℂ}
    (h : ∀ x ∈ S, MvPolynomial.eval x p = MvPolynomial.eval x q) :
    Ideal.Quotient.mk (pointIdeal S) p = Ideal.Quotient.mk (pointIdeal S) q := by
  apply Ideal.Quotient.eq.mpr
  exact mem_pointIdeal.mpr fun x hx => by rw [map_sub, h x hx, sub_self]

noncomputable def pointEval {S : Set (σ → ℂ)} (x : σ → ℂ) (hx : x ∈ S) :
    PointRing S →+* ℂ :=
  Ideal.Quotient.lift _ (MvPolynomial.eval x) fun _ hp => mem_pointIdeal.mp hp x hx

@[simp] theorem pointEval_mk {S : Set (σ → ℂ)} (x : σ → ℂ) (hx : x ∈ S)
    (p : MvPolynomial σ ℂ) :
    pointEval x hx (Ideal.Quotient.mk (pointIdeal S) p) = MvPolynomial.eval x p := rfl

noncomputable def evalCoords (p : γ → MvPolynomial σ ℂ) (x : σ → ℂ) : γ → ℂ :=
  fun i => MvPolynomial.eval x (p i)

theorem eval_subst (p : γ → MvPolynomial σ ℂ) (x : σ → ℂ)
    (q : MvPolynomial γ ℂ) :
    MvPolynomial.eval x (MvPolynomial.aeval p q) = MvPolynomial.eval (evalCoords p x) q := by
  have h : (MvPolynomial.eval x).comp (MvPolynomial.aeval p).toRingHom =
      MvPolynomial.eval (evalCoords p x) := by
    apply MvPolynomial.ringHom_ext <;> simp [evalCoords]
  exact DFunLike.congr_fun h q

noncomputable def pointMap {S : Set (σ → ℂ)} {T : Set (γ → ℂ)}
    (p : γ → MvPolynomial σ ℂ) (h : ∀ x ∈ S, evalCoords p x ∈ T) :
    PointRing T →+* PointRing S :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.aeval p).toRingHom)
    (fun q hq => Ideal.Quotient.eq_zero_iff_mem.mpr <|
      mem_pointIdeal.mpr fun x hx => by
        change MvPolynomial.eval x (MvPolynomial.aeval p q) = 0
        rw [eval_subst]
        exact mem_pointIdeal.mp hq _ (h x hx))

@[simp] theorem pointMap_mk {S : Set (σ → ℂ)} {T : Set (γ → ℂ)}
    (p : γ → MvPolynomial σ ℂ) (h : ∀ x ∈ S, evalCoords p x ∈ T)
    (q : MvPolynomial γ ℂ) :
    pointMap p h (Ideal.Quotient.mk (pointIdeal T) q) =
      Ideal.Quotient.mk (pointIdeal S) (MvPolynomial.aeval p q) := rfl

noncomputable def pointEquiv {S : Set (σ → ℂ)} {T : Set (γ → ℂ)}
    (p : γ → MvPolynomial σ ℂ) (q : σ → MvPolynomial γ ℂ)
    (hp : ∀ x ∈ S, evalCoords p x ∈ T) (hq : ∀ x ∈ T, evalCoords q x ∈ S)
    (hl : ∀ x ∈ S, evalCoords q (evalCoords p x) = x)
    (hr : ∀ x ∈ T, evalCoords p (evalCoords q x) = x) :
    PointRing T ≃+* PointRing S where
  __ := pointMap p hp
  invFun := pointMap q hq
  left_inv z := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    change pointMap q hq (pointMap p hp (Ideal.Quotient.mk _ z)) = _
    simp only [pointMap_mk]
    apply pointRing_eq
    intro x hx
    rw [eval_subst, eval_subst, hr x hx]
  right_inv z := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    change pointMap p hp (pointMap q hq (Ideal.Quotient.mk _ z)) = _
    simp only [pointMap_mk]
    apply pointRing_eq
    intro x hx
    rw [eval_subst, eval_subst, hl x hx]

def productPoints (S : Set (σ → ℂ)) : Set (γ ⊕ σ → ℂ) :=
  {x | (fun i => x (.inr i)) ∈ S}

noncomputable def productRingHom (S : Set (σ → ℂ)) :
    MvPolynomial (γ ⊕ σ) ℂ →+* MvPolynomial γ (PointRing S) :=
  (MvPolynomial.map (Ideal.Quotient.mk _)).comp
    (MvPolynomial.sumAlgEquiv ℂ γ σ).toRingEquiv.toRingHom

@[simp] theorem productRingHom_X_inl (S : Set (σ → ℂ)) (i : γ) :
    productRingHom S (MvPolynomial.X (.inl i)) = MvPolynomial.X i := by
  simp [productRingHom]

@[simp] theorem productRingHom_X_inr (S : Set (σ → ℂ)) (i : σ) :
    productRingHom (γ := γ) S (MvPolynomial.X (.inr i)) =
      MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i)) := by
  simp [productRingHom]

@[simp] theorem productRingHom_C (S : Set (σ → ℂ)) (a : ℂ) :
    productRingHom (γ := γ) S (MvPolynomial.C a) =
      MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.C a)) := by
  simp [productRingHom]

theorem productRingHom_eval (S : Set (σ → ℂ)) (x : σ → ℂ) (hx : x ∈ S)
    (a : γ → ℂ) (p : MvPolynomial (γ ⊕ σ) ℂ) :
    MvPolynomial.eval a (MvPolynomial.map (pointEval x hx) (productRingHom S p)) =
      MvPolynomial.eval (Sum.elim a x) p := by
  have h : ((MvPolynomial.eval a).comp (MvPolynomial.map (pointEval x hx))).comp
      (productRingHom S) = MvPolynomial.eval (Sum.elim a x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (i | i) <;> simp
  exact DFunLike.congr_fun h p

theorem productRingHom_ker (S : Set (σ → ℂ)) :
    RingHom.ker (productRingHom (γ := γ) S) = pointIdeal (productPoints S) := by
  ext p
  rw [RingHom.mem_ker, mem_pointIdeal]
  constructor
  · intro hp y hy
    have he := productRingHom_eval S (fun i => y (.inr i)) hy (fun i => y (.inl i)) p
    rw [hp, map_zero, map_zero] at he
    have hy' : Sum.elim (fun i => y (.inl i)) (fun i => y (.inr i)) = y := by
      funext i
      cases i <;> rfl
    rw [hy'] at he
    exact he.symm
  · intro hp
    ext e
    rw [MvPolynomial.coeff_zero]
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective
      (MvPolynomial.coeff e (productRingHom S p))
    rw [← hq, Ideal.Quotient.eq_zero_iff_mem]
    apply mem_pointIdeal.mpr
    intro x hx
    have hz : MvPolynomial.map (pointEval x hx) (productRingHom S p) = 0 := by
      apply MvPolynomial.funext
      intro a
      rw [productRingHom_eval, map_zero]
      exact hp (Sum.elim a x) hx
    have he := congrArg (MvPolynomial.coeff e) hz
    simpa [MvPolynomial.coeff_map, ← hq] using he

noncomputable def productRingEquiv (S : Set (σ → ℂ)) :
    PointRing (productPoints (γ := γ) S) ≃+* MvPolynomial γ (PointRing S) :=
  (Ideal.quotEquivOfEq (productRingHom_ker S).symm).trans <|
    (productRingHom S).quotientKerEquivOfSurjective
      ((MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp
        (MvPolynomial.sumAlgEquiv ℂ γ σ).surjective)

@[simp] theorem productRingEquiv_mk (S : Set (σ → ℂ)) (p : MvPolynomial (γ ⊕ σ) ℂ) :
    productRingEquiv S (Ideal.Quotient.mk _ p) = productRingHom S p := rfl


theorem productRingHom_zero (S : Set (σ → ℂ)) (p : MvPolynomial (γ ⊕ σ) ℂ) :
    MvPolynomial.eval 0 (productRingHom S p) =
      Ideal.Quotient.mk (pointIdeal S)
        (MvPolynomial.aeval (Sum.elim (fun _ : γ => 0) MvPolynomial.X) p) := by
  have h : (MvPolynomial.eval (0 : γ → PointRing S)).comp (productRingHom S) =
      (Ideal.Quotient.mk (pointIdeal S)).comp
        (MvPolynomial.aeval (Sum.elim (fun _ : γ => 0) MvPolynomial.X)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        productRingHom_C, MvPolynomial.eval_C, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
    · intro i
      cases i with
      | inl k =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          productRingHom_X_inl, MvPolynomial.eval_X, MvPolynomial.aeval_X, Sum.elim_inl,
          Pi.zero_apply, map_zero]
      | inr i =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          productRingHom_X_inr, MvPolynomial.eval_C, MvPolynomial.aeval_X, Sum.elim_inr]
  exact DFunLike.congr_fun h p

end PointRings

section Coordinates

variable {α σ : Type} [Fintype α]

noncomputable def linearForm (f : (α → ℂ) →ₗ[ℂ] ℂ) (x : α → MvPolynomial σ ℂ) :
    MvPolynomial σ ℂ := by
  classical
  exact ∑ i, MvPolynomial.C (f (Pi.single i 1)) * x i

theorem eval_linearForm (f : (α → ℂ) →ₗ[ℂ] ℂ) (x : α → MvPolynomial σ ℂ)
    (y : σ → ℂ) : MvPolynomial.eval y (linearForm f x) = f (evalCoords x y) := by
  classical
  have h : (∑ i : α, MvPolynomial.eval y (x i) • Pi.single i 1) = evalCoords x y := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [evalCoords]
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb.symm]
    · simp
  rw [← h, map_sum]
  simp [linearForm, mul_comm]

end Coordinates

abbrev evaluationPoints (ρ : Representation G n) (τ : Representation G m) (d : ℕ) :
    Set (Coordinate n m d → ℂ) :=
  {a | IsEvaluationZero ρ τ d a}

theorem pack_evaluationPoints (c : Coeff n m d) (u : Fin n → ℂ) :
    pack c u ∈ evaluationPoints ρ τ d ↔ c ∈ equivariant ρ τ d ∧ atPoint u c = 0 := by
  rw [mem_equivariant]
  rfl

structure StepData (ρ : Representation G n) (τ : Representation G m) (d : ℕ) where
  split : CoefficientSplit ρ τ d
  repr : Fin split.dim → equivariant ρ τ d →₀ Poly n
  repr_spec : ∀ k, Finsupp.linearCombination (Poly n)
      (fun c : equivariant ρ τ d => symbolic c.val) (repr k) =
    symbolic (split.extra (Pi.single k 1)).val

theorem nonempty_stepData
    (h : evaluationSpan ρ τ d = evaluationSpan ρ τ (d + 1)) :
    Nonempty (StepData ρ τ d) := by
  obtain ⟨split⟩ := nonempty_coefficientSplit ρ τ d
  choose repr hr using fun k : Fin split.dim =>
    exists_correction h (split.extra (Pi.single k 1))
  exact ⟨⟨split, repr, hr⟩⟩

namespace StepData

variable (B : StepData ρ τ d)

abbrev More := Fin B.split.dim

noncomputable def correction (u : Fin n → ℂ) (a : B.More → ℂ) : equivariant ρ τ d :=
  ∑ k, a k • correctionAt (B.repr k) u

theorem correction_zero (u : Fin n → ℂ) : B.correction u 0 = 0 := by
  simp [correction]

theorem correction_eval (u : Fin n → ℂ) (a : B.More → ℂ) :
    atPoint u (B.correction u a).val = atPoint u (B.split.extra a).val := by
  have h : (∑ k : B.More, a k • Pi.single k 1) = a := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk.symm]
    · simp
  have h₁ := congrArg (fun z => atPoint u ((equivariant ρ τ (d + 1)).subtype (B.split.extra z))) h
  change atPoint u (B.split.extra (∑ k : B.More, a k • Pi.single k 1)).val =
    atPoint u (B.split.extra a).val at h₁
  rw [← h₁]
  change atPoint u ((equivariant ρ τ d).subtype (B.correction u a)) =
    atPoint u ((equivariant ρ τ (d + 1)).subtype (B.split.extra (∑ k : B.More, a k • Pi.single k 1)))
  simp only [correction, map_sum, map_smul, Submodule.subtype_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_correctionAt _ _ (B.repr_spec k)]

noncomputable def correctionForm {σ : Type} (u : Fin n → MvPolynomial σ ℂ)
    (a : B.More → MvPolynomial σ ℂ) (j : Fin m × Exponent n d) : MvPolynomial σ ℂ :=
  ∑ k, a k * (B.repr k).sum (fun c f => MvPolynomial.aeval u f * MvPolynomial.C (c.val j))

theorem eval_correctionForm {σ : Type} (u : Fin n → MvPolynomial σ ℂ)
    (a : B.More → MvPolynomial σ ℂ) (y : σ → ℂ) (j : Fin m × Exponent n d) :
    MvPolynomial.eval y (B.correctionForm u a j) =
      (B.correction (evalCoords u y) (evalCoords a y)).val j := by
  simp only [correctionForm, correction, correctionAt, Finsupp.sum, map_sum, map_mul,
    MvPolynomial.eval_C, eval_subst, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, evalCoords]

noncomputable def paramForm (k : B.More) : AmbientRing n m (d + 1) :=
  linearForm ((LinearMap.proj k).comp B.split.param) fun i => MvPolynomial.X (.inl i)

noncomputable def toProduct : B.More ⊕ Coordinate n m d → AmbientRing n m (d + 1)
  | .inl k => B.paramForm k
  | .inr (.inr i) => MvPolynomial.X (.inr i)
  | .inr (.inl j) =>
    linearForm ((LinearMap.proj j).comp ((equivariant ρ τ d).subtype.comp B.split.low))
      (fun i => MvPolynomial.X (.inl i)) +
    B.correctionForm (fun i => MvPolynomial.X (.inr i)) B.paramForm j

noncomputable def fromProduct : Coordinate n m (d + 1) →
    MvPolynomial (B.More ⊕ Coordinate n m d) ℂ
  | .inr i => MvPolynomial.X (.inr (.inr i))
  | .inl j =>
    linearForm ((LinearMap.proj j).comp extendCoeff)
      (fun i => MvPolynomial.X (.inr (.inl i)) -
        B.correctionForm (fun t => MvPolynomial.X (.inr (.inr t)))
          (fun t => MvPolynomial.X (.inl t)) i) +
    linearForm ((LinearMap.proj j).comp ((equivariant ρ τ (d + 1)).subtype.comp B.split.extra))
      (fun t => MvPolynomial.X (.inl t))

theorem eval_toProduct (c : Coeff n m (d + 1)) (u : Fin n → ℂ) :
    evalCoords B.toProduct (pack c u) =
      Sum.elim (B.split.param c)
        (pack ((B.split.low c).val + (B.correction u (B.split.param c)).val) u) := by
  have hp : evalCoords B.paramForm (pack c u) = B.split.param c := by
    funext k
    change MvPolynomial.eval (pack c u) (B.paramForm k) = _
    rw [paramForm, eval_linearForm]
    have h : evalCoords (fun i => MvPolynomial.X (.inl i)) (pack c u) = c := by
      funext i
      simp [evalCoords, pack]
    rw [h]
    rfl
  have hc : evalCoords (fun i => MvPolynomial.X (.inl i)) (pack c u) = c := by
    funext i
    simp [evalCoords, pack]
  have hu : evalCoords (fun i => MvPolynomial.X (.inr i)) (pack c u) = u := by
    funext i
    simp [evalCoords, pack]
  funext x
  rcases x with k | (j | i)
  · exact congrFun hp k
  · simp only [evalCoords, toProduct, map_add, eval_linearForm, eval_correctionForm, hp, hu, hc,
      LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
    rfl
  · simp [evalCoords, toProduct, pack]

theorem eval_fromProduct (a : B.More → ℂ) (c : Coeff n m d) (u : Fin n → ℂ) :
    evalCoords B.fromProduct (Sum.elim a (pack c u)) =
      pack (extendCoeff (c - (B.correction u a).val) + (B.split.extra a).val) u := by
  have ha : evalCoords (fun i => MvPolynomial.X (.inl i)) (Sum.elim a (pack c u)) = a := by
    funext i
    simp [evalCoords]
  have hu : evalCoords (fun i => MvPolynomial.X (.inr (.inr i)))
      (Sum.elim a (pack c u)) = u := by
    funext i
    simp [evalCoords, pack]
  have hc : evalCoords (fun i => MvPolynomial.X (.inr (.inl i)) -
      B.correctionForm (fun t => MvPolynomial.X (.inr (.inr t)))
        (fun t => MvPolynomial.X (.inl t)) i) (Sum.elim a (pack c u)) =
      c - (B.correction u a).val := by
    funext j
    change MvPolynomial.eval _ (_ - _) = _
    rw [map_sub, eval_correctionForm, hu, ha]
    simp [pack]
  funext x
  rcases x with j | i
  · simp only [evalCoords, fromProduct, map_add, eval_linearForm, ha, hc,
      LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
    rfl
  · simp [evalCoords, fromProduct, pack]

theorem toProduct_mem (x : Coordinate n m (d + 1) → ℂ)
    (hx : x ∈ evaluationPoints ρ τ (d + 1)) :
    evalCoords B.toProduct x ∈ productPoints (evaluationPoints ρ τ d) := by
  let c := fun j => x (.inl j)
  let u := fun i => x (.inr i)
  have hx' : x = pack c u := by
    funext i
    cases i <;> rfl
  rw [hx', pack_evaluationPoints] at hx
  rw [hx', eval_toProduct]
  change pack _ u ∈ evaluationPoints ρ τ d
  rw [pack_evaluationPoints]
  refine ⟨(B.split.low c + B.correction u (B.split.param c)).property, ?_⟩
  have h := congrArg (atPoint (n := n) (m := m) (d := d + 1) u) (B.split.reconstruct c hx.1)
  rw [map_add, atPoint_extend, ← B.correction_eval, hx.2] at h
  simpa only [map_add] using h

theorem fromProduct_mem (x : B.More ⊕ Coordinate n m d → ℂ)
    (hx : x ∈ productPoints (evaluationPoints ρ τ d)) :
    evalCoords B.fromProduct x ∈ evaluationPoints ρ τ (d + 1) := by
  let a := fun k => x (.inl k)
  let c := fun j => x (.inr (.inl j))
  let u := fun i => x (.inr (.inr i))
  have hx' : x = Sum.elim a (pack c u) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  change pack c u ∈ evaluationPoints ρ τ d at hx
  rw [pack_evaluationPoints] at hx
  rw [hx', eval_fromProduct, pack_evaluationPoints]
  let c' : equivariant ρ τ d := ⟨c, hx.1⟩
  refine ⟨(equivariantExtend ρ τ (c' - B.correction u a) + B.split.extra a).property, ?_⟩
  rw [map_add, atPoint_extend, map_sub, B.correction_eval, hx.2, zero_sub, neg_add_cancel]

theorem from_toProduct (x : Coordinate n m (d + 1) → ℂ)
    (hx : x ∈ evaluationPoints ρ τ (d + 1)) :
    evalCoords B.fromProduct (evalCoords B.toProduct x) = x := by
  let c := fun j => x (.inl j)
  let u := fun i => x (.inr i)
  have hx' : x = pack c u := by
    funext i
    cases i <;> rfl
  rw [hx', pack_evaluationPoints] at hx
  rw [hx', eval_toProduct, eval_fromProduct, add_sub_cancel_right, B.split.reconstruct c hx.1]

theorem to_fromProduct (x : B.More ⊕ Coordinate n m d → ℂ)
    (hx : x ∈ productPoints (evaluationPoints ρ τ d)) :
    evalCoords B.toProduct (evalCoords B.fromProduct x) = x := by
  let a := fun k => x (.inl k)
  let c := fun j => x (.inr (.inl j))
  let u := fun i => x (.inr (.inr i))
  have hx' : x = Sum.elim a (pack c u) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  change pack c u ∈ evaluationPoints ρ τ d at hx
  rw [pack_evaluationPoints] at hx
  let c' : equivariant ρ τ d := ⟨c, hx.1⟩ - B.correction u a
  rw [hx', eval_fromProduct, eval_toProduct]
  change Sum.elim (B.split.param (extendCoeff c'.val + (B.split.extra a).val))
    (pack ((B.split.low (extendCoeff c'.val + (B.split.extra a).val)).val +
      (B.correction u (B.split.param (extendCoeff c'.val + (B.split.extra a).val))).val) u) = _
  simp only [map_add, B.split.param_extend, B.split.param_extra, zero_add, B.split.low_extend,
    B.split.low_extra, add_zero]
  change Sum.elim a (pack (c - (B.correction u a).val + (B.correction u a).val) u) = _
  rw [sub_add_cancel]

noncomputable def ringIso : EvaluationRing ρ τ (d + 1) ≃+*
    MvPolynomial B.More (EvaluationRing ρ τ d) :=
  (pointEquiv B.fromProduct B.toProduct B.fromProduct_mem B.toProduct_mem
    B.to_fromProduct B.from_toProduct).trans (productRingEquiv _)

@[simp] theorem ringIso_mk (f : AmbientRing n m (d + 1)) :
    B.ringIso (Ideal.Quotient.mk _ f) = productRingHom _ (MvPolynomial.aeval B.fromProduct f) :=
  rfl

end StepData

open CategoryTheory.Limits

noncomputable abbrev EvalScheme (ρ : Representation G n) (τ : Representation G m) (d : ℕ) :=
  Spec (CommRingCat.of (EvaluationRing ρ τ d))

noncomputable abbrev evalInto (ρ : Representation G n) (τ : Representation G m) (d : ℕ) :
    EvalScheme ρ τ d ⟶ Ambient n m d :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (evaluationIdeal ρ τ d)))

noncomputable def degreeCoords (n m d : ℕ) :
    Coordinate n m (d + 1) → AmbientRing n m d
  | .inr i => MvPolynomial.X (.inr i)
  | .inl (j, e) =>
    if h : (∑ i, (e.val i).val) ≤ d then MvPolynomial.X (.inl (j, lowerExponent e h)) else 0

theorem eval_degreeCoords (c : Coeff n m d) (u : Fin n → ℂ) :
    evalCoords (degreeCoords n m d) (pack c u) = pack (extendCoeff c) u := by
  funext x
  rcases x with ⟨j, e⟩ | i
  · change MvPolynomial.eval (pack c u) (degreeCoords n m d (.inl (j, e))) =
      extendCoeff c (j, e)
    simp only [degreeCoords, extendCoeff, LinearMap.coe_mk, AddHom.coe_mk]
    split <;> simp [pack, *]
  · simp [evalCoords, degreeCoords, pack]

namespace StepData

variable (B : StepData ρ τ d)

noncomputable def projectionRing :
    EvaluationRing ρ τ d →+* EvaluationRing ρ τ (d + 1) :=
  B.ringIso.symm.toRingHom.comp MvPolynomial.C

noncomputable def sectionRing :
    EvaluationRing ρ τ (d + 1) →+* EvaluationRing ρ τ d :=
  (MvPolynomial.eval 0).comp B.ringIso.toRingHom

noncomputable def projection : EvalScheme ρ τ (d + 1) ⟶ EvalScheme ρ τ d :=
  Spec.map (CommRingCat.ofHom B.projectionRing)

noncomputable def zeroSection : EvalScheme ρ τ d ⟶ EvalScheme ρ τ (d + 1) :=
  Spec.map (CommRingCat.ofHom B.sectionRing)

theorem zeroSection_projection : B.zeroSection ≫ B.projection = 𝟙 _ := by
  rw [zeroSection, projection, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change B.sectionRing (B.projectionRing x) = x
  simp [projectionRing, sectionRing]

instance : IsClosedImmersion B.zeroSection := by
  apply IsClosedImmersion.spec_of_surjective
  intro x
  exact ⟨B.projectionRing x, by simp [sectionRing, projectionRing]⟩

noncomputable def chart :
    EvalScheme ρ τ (d + 1) ≅ AffineSpace B.More (EvalScheme ρ τ d) :=
  (Scheme.Spec.mapIso ((B.ringIso.toCommRingCatIso).symm.op)) ≪≫
    (AffineSpace.SpecIso B.More (CommRingCat.of (EvaluationRing ρ τ d))).symm

theorem chart_projection :
    B.chart.hom ≫ (AffineSpace B.More (EvalScheme ρ τ d) ↘ EvalScheme ρ τ d) =
      B.projection := by
  simp only [chart, Iso.trans_hom, Iso.symm_hom, Category.assoc, AffineSpace.SpecIso_inv_over]
  change Spec.map (CommRingCat.ofHom B.ringIso.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom MvPolynomial.C) = B.projection
  rw [← Spec.map_comp]
  rfl

theorem projection_isOpenMap : IsOpenMap B.projection := by
  rw [← B.chart_projection]
  exact (AffineSpace.isOpenMap_over _).comp B.chart.hom.homeomorph.isOpenMap

instance : GeometricallyIrreducible B.projection := by
  rw [← B.chart_projection]
  infer_instance

theorem projectionRing_X (i : Fin n) :
    B.projectionRing (Ideal.Quotient.mk _ (MvPolynomial.X (.inr i))) =
      Ideal.Quotient.mk _ (MvPolynomial.X (.inr i)) := by
  apply B.ringIso.injective
  change B.ringIso (B.ringIso.symm (MvPolynomial.C _)) = _
  rw [RingEquiv.apply_symm_apply, B.ringIso_mk, MvPolynomial.aeval_X]
  exact (productRingHom_X_inr (γ := B.More) (evaluationPoints ρ τ d) (.inr i)).symm

theorem projectionRing_C (a : ℂ) :
    B.projectionRing (Ideal.Quotient.mk _ (MvPolynomial.C a)) =
      Ideal.Quotient.mk _ (MvPolynomial.C a) := by
  apply B.ringIso.injective
  change B.ringIso (B.ringIso.symm (MvPolynomial.C _)) = _
  rw [RingEquiv.apply_symm_apply, B.ringIso_mk, MvPolynomial.aeval_C]
  exact (productRingHom_C (γ := B.More) (evaluationPoints ρ τ d) a).symm

theorem fixedEquations_image (g : G) :
    B.projectionRing '' fixedEquations ρ τ d g =
      fixedEquations ρ τ (d + 1) g := by
  rw [fixedEquations, fixedEquations, ← Set.range_comp]
  congr 1
  funext i
  simp [Function.comp_def, B.projectionRing_C, B.projectionRing_X]

theorem preimage_fixed (g : G) :
    B.projection ⁻¹' PrimeSpectrum.zeroLocus (fixedEquations ρ τ d g) =
      PrimeSpectrum.zeroLocus (fixedEquations ρ τ (d + 1) g) := by
  change PrimeSpectrum.comap B.projectionRing ⁻¹' _ = _
  rw [PrimeSpectrum.preimage_comap_zeroLocus, B.fixedEquations_image]

theorem ineffective_iff (x : EvalScheme ρ τ (d + 1)) :
    (∃ C ∈ irreducibleComponents (EvalScheme ρ τ (d + 1)),
      (∃ g : G, g ≠ 1 ∧ C ⊆ PrimeSpectrum.zeroLocus (fixedEquations ρ τ (d + 1) g)) ∧
        x ∈ C) ↔
    (∃ C ∈ irreducibleComponents (EvalScheme ρ τ d),
      (∃ g : G, g ≠ 1 ∧ C ⊆ PrimeSpectrum.zeroLocus (fixedEquations ρ τ d g)) ∧
        B.projection x ∈ C) := by
  let e := B.projection.irreducibleComponentsEquiv B.projection_isOpenMap
  have he (C : irreducibleComponents (EvalScheme ρ τ d)) :
      (e.symm C).val = B.projection ⁻¹' C.val := rfl
  constructor
  · rintro ⟨C, hC, ⟨g, hg, hgC⟩, hx⟩
    let V := e ⟨C, hC⟩
    have hCV : C = B.projection ⁻¹' V.val := by
      rw [← he V, e.symm_apply_apply]
    refine ⟨V.val, V.property, ⟨g, hg, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨z, rfl⟩ := B.projection.surjective y
      have hzC : z ∈ C := by rw [hCV]; exact hy
      have hz := hgC hzC
      rwa [← B.preimage_fixed] at hz
    · rwa [hCV] at hx
  · rintro ⟨C, hC, ⟨g, hg, hgC⟩, hx⟩
    refine ⟨(e.symm ⟨C, hC⟩).val, (e.symm ⟨C, hC⟩).property, ⟨g, hg, ?_⟩, ?_⟩
    · rw [he, ← B.preimage_fixed]
      exact Set.preimage_mono hgC
    · rwa [he]

theorem preimage_effective :
    B.projection ⁻¹ᵁ effectiveOpen ρ τ d = effectiveOpen ρ τ (d + 1) := by
  ext x
  change (¬ B.projection x ∈ ⋃₀ {C |
      C ∈ irreducibleComponents (EvalScheme ρ τ d) ∧
        ∃ g : G, g ≠ 1 ∧ C ⊆ PrimeSpectrum.zeroLocus (fixedEquations ρ τ d g)}) ↔
    (¬ x ∈ ⋃₀ {C | C ∈ irreducibleComponents (EvalScheme ρ τ (d + 1)) ∧
      ∃ g : G, g ≠ 1 ∧ C ⊆ PrimeSpectrum.zeroLocus (fixedEquations ρ τ (d + 1) g)})
  simpa only [Set.mem_sUnion, Set.mem_setOf_eq, and_assoc] using
    (not_congr (B.ineffective_iff x).symm)

theorem sectionRing_ambient :
    B.sectionRing.comp (Ideal.Quotient.mk (evaluationIdeal ρ τ (d + 1))) =
      (Ideal.Quotient.mk (evaluationIdeal ρ τ d)).comp
        (MvPolynomial.aeval (degreeCoords n m d)).toRingHom := by
  apply RingHom.ext
  intro p
  change MvPolynomial.eval _ (B.ringIso (Ideal.Quotient.mk _ p)) =
    Ideal.Quotient.mk _ (MvPolynomial.aeval (degreeCoords n m d) p)
  rw [B.ringIso_mk]
  refine (productRingHom_zero (γ := B.More) (evaluationPoints ρ τ d)
    (MvPolynomial.aeval B.fromProduct p)).trans ?_
  apply pointRing_eq (S := evaluationPoints ρ τ d)
  intro x _
  let c := fun i => x (.inl i)
  let u := fun i => x (.inr i)
  have hx : x = pack c u := by funext i; cases i <;> rfl
  rw [hx, eval_subst, eval_subst, eval_subst]
  have h : evalCoords (Sum.elim (fun _ : B.More => 0) MvPolynomial.X) (pack c u) =
      Sum.elim (0 : B.More → ℂ) (pack c u) := by
    funext i
    cases i <;> simp [evalCoords]
  rw [h, B.eval_fromProduct, B.correction_zero, Submodule.coe_zero, sub_zero,
    map_zero, Submodule.coe_zero, add_zero, eval_degreeCoords]

theorem degreeInclusion_spec (n m d : ℕ) :
    degreeInclusion n m d =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (degreeCoords n m d)).toRingHom) := by
  unfold degreeInclusion degreeCoords
  rfl

theorem zeroSection_ambient :
    B.zeroSection ≫ evalInto ρ τ (d + 1) = evalInto ρ τ d ≫ degreeInclusion n m d := by
  rw [zeroSection, degreeInclusion_spec, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) B.sectionRing_ambient

end StepData

namespace StepData

variable (B : StepData ρ τ d)

instance projectionSmooth : Smooth B.projection := by
  let C : CommRingCat.of (EvaluationRing ρ τ d) ⟶
      CommRingCat.of (MvPolynomial B.More (EvaluationRing ρ τ d)) :=
    CommRingCat.ofHom MvPolynomial.C
  haveI hC : Smooth (Spec.map C) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    change MvPolynomial.C.Smooth
    exact (RingHom.smooth_algebraMap (R := EvaluationRing ρ τ d)
      (S := MvPolynomial B.More (EvaluationRing ρ τ d))).mpr (by
        constructor <;> infer_instance)
  let e : EvalScheme ρ τ (d + 1) ≅
      Spec (CommRingCat.of (MvPolynomial B.More (EvaluationRing ρ τ d))) :=
    Scheme.Spec.mapIso ((B.ringIso.toCommRingCatIso).symm.op)
  have h : B.projection = e.hom ≫ Spec.map C := by
    change B.projection = Spec.map (CommRingCat.ofHom B.ringIso.symm.toRingHom) ≫ Spec.map C
    rw [← Spec.map_comp]
    rfl
  rw [h]
  infer_instance

instance affineProjectionUniversallyOpen (k : Type) (X : Scheme) :
    UniversallyOpen (AffineSpace k X ↘ X) := by
  constructor
  intro Y Z i j f h
  let h' := (AffineSpace.isPullback_map (n := k) j).flip
  let e := h.isoIsPullback _ _ h'
  have he : e.hom ≫ (AffineSpace k Z ↘ Z) = f :=
    h.isoIsPullback_hom_fst _ _ h'
  change IsOpenMap f
  rw [← he]
  exact (AffineSpace.isOpenMap_over _).comp e.hom.homeomorph.isOpenMap

instance projectionUniversallyOpen : UniversallyOpen B.projection := by
  rw [← B.chart_projection]
  infer_instance

theorem projection_structure :
    B.projection ≫ evalInto ρ τ d ≫ ambientStructure n m d =
      evalInto ρ τ (d + 1) ≫ ambientStructure n m (d + 1) := by
  unfold projection evalInto ambientStructure
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact B.projectionRing_C a

noncomputable def openProjection :
    (effectiveOpen ρ τ (d + 1)).toScheme ⟶ (effectiveOpen ρ τ d).toScheme :=
  ((EvalScheme ρ τ (d + 1)).isoOfEq B.preimage_effective.symm).hom ≫
    morphismRestrict B.projection (effectiveOpen ρ τ d)

theorem openProjection_ι :
    B.openProjection ≫ (effectiveOpen ρ τ d).ι =
      (effectiveOpen ρ τ (d + 1)).ι ≫ B.projection := by
  simp [openProjection, Scheme.isoOfEq_hom_ι]

instance openProjectionSmooth : Smooth B.openProjection := by
  haveI : Smooth (morphismRestrict B.projection (effectiveOpen ρ τ d)) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip B.projectionSmooth
  unfold openProjection
  infer_instance

instance openProjectionUniversallyOpen : UniversallyOpen B.openProjection := by
  haveI : UniversallyOpen (morphismRestrict B.projection (effectiveOpen ρ τ d)) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict _ _).flip B.projectionUniversallyOpen
  unfold openProjection
  infer_instance

theorem openProjection_structure :
    B.openProjection ≫ intoAmbient ρ τ d ≫ ambientStructure n m d =
      intoAmbient ρ τ (d + 1) ≫ ambientStructure n m (d + 1) := by
  change B.openProjection ≫
      ((effectiveOpen ρ τ d).ι ≫ evalInto ρ τ d) ≫ ambientStructure n m d =
    ((effectiveOpen ρ τ (d + 1)).ι ≫ evalInto ρ τ (d + 1)) ≫ ambientStructure n m (d + 1)
  simp only [Category.assoc]
  rw [← Category.assoc B.openProjection, B.openProjection_ι, Category.assoc,
    B.projection_structure]

theorem section_range :
    Set.range ((effectiveOpen ρ τ d).ι ≫ B.zeroSection) ⊆
      Set.range (effectiveOpen ρ τ (d + 1)).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι, ← B.preimage_effective]
  change B.projection (B.zeroSection ((effectiveOpen ρ τ d).ι x)) ∈ effectiveOpen ρ τ d
  have h := congrArg (fun f : EvalScheme ρ τ d ⟶ EvalScheme ρ τ d =>
    f ((effectiveOpen ρ τ d).ι x)) B.zeroSection_projection
  change B.projection (B.zeroSection ((effectiveOpen ρ τ d).ι x)) =
    (effectiveOpen ρ τ d).ι x at h
  rw [h]
  exact x.property

noncomputable def openSection :
    (effectiveOpen ρ τ d).toScheme ⟶ (effectiveOpen ρ τ (d + 1)).toScheme :=
  IsOpenImmersion.lift (effectiveOpen ρ τ (d + 1)).ι
    ((effectiveOpen ρ τ d).ι ≫ B.zeroSection) B.section_range

theorem openSection_ι :
    B.openSection ≫ (effectiveOpen ρ τ (d + 1)).ι =
      (effectiveOpen ρ τ d).ι ≫ B.zeroSection :=
  IsOpenImmersion.lift_fac _ _ _

theorem openSection_projection : B.openSection ≫ B.openProjection = 𝟙 _ := by
  rw [← cancel_mono (effectiveOpen ρ τ d).ι, Category.assoc, B.openProjection_ι,
    ← Category.assoc, B.openSection_ι, Category.assoc, B.zeroSection_projection]
  simp

theorem openSection_ambient :
    B.openSection ≫ intoAmbient ρ τ (d + 1) = intoAmbient ρ τ d ≫ degreeInclusion n m d := by
  change B.openSection ≫ (effectiveOpen ρ τ (d + 1)).ι ≫ evalInto ρ τ (d + 1) =
    ((effectiveOpen ρ τ d).ι ≫ evalInto ρ τ d) ≫ degreeInclusion n m d
  rw [← Category.assoc, B.openSection_ι, Category.assoc, B.zeroSection_ambient, Category.assoc]

end StepData

section PullResolution

variable {X Y Z : Scheme} (f : Z ⟶ X) (p : Y ⟶ X)

theorem pullback_preimage (W : X.Opens) :
    pullback.snd f p ⁻¹ᵁ (p ⁻¹ᵁ W) = pullback.fst f p ⁻¹ᵁ (f ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition]

theorem pullback_restrict_iso (W : X.Opens) [IsIso (morphismRestrict f W)] :
    IsIso (morphismRestrict (pullback.snd f p) (p ⁻¹ᵁ W)) := by
  let r := pullback.snd f p
  let q := pullback.fst f p
  let V := r ⁻¹ᵁ (p ⁻¹ᵁ W)
  let hV : V = q ⁻¹ᵁ (f ⁻¹ᵁ W) := pullback_preimage f p W
  let e := (pullback f p).isoOfEq hV
  let q' : V.toScheme ⟶ (f ⁻¹ᵁ W).toScheme := e.hom ≫ morphismRestrict q (f ⁻¹ᵁ W)
  have hq' : q' ≫ (f ⁻¹ᵁ W).ι = V.ι ≫ q := by
    have he := Scheme.isoOfEq_hom_ι (pullback f p) hV
    dsimp only [q']
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, ← he]
  have hOuter := (isPullback_morphismRestrict r (p ⁻¹ᵁ W)).paste_vert
    (IsPullback.of_hasPullback f p).flip
  have hOuter' : IsPullback (morphismRestrict r (p ⁻¹ᵁ W))
      (q' ≫ (f ⁻¹ᵁ W).ι) (morphismRestrict p W ≫ W.ι) f := by
    rwa [hq', morphismRestrict_ι]
  have he : morphismRestrict r (p ⁻¹ᵁ W) ≫ morphismRestrict p W =
      q' ≫ morphismRestrict f W := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
      ← Category.assoc q', hq', morphismRestrict_ι_assoc]
    simp only [Category.assoc, r, q, pullback.condition, V]
  exact (hOuter'.of_bot he (isPullback_morphismRestrict f W)).isIso_fst_of_isIso

noncomputable def pullResolution {s : X ⟶ Spec (CommRingCat.of ℂ)}
    {t : Y ⟶ Spec (CommRingCat.of ℂ)} (p : Y ⟶ X) [Smooth p] [UniversallyOpen p]
    (h : p ≫ s = t) (R : Resolution s) : Resolution t where
  space := pullback R.map p
  map := pullback.snd R.map p
  proper := by
    letI := R.proper
    infer_instance
  smooth := by
    letI := R.smooth
    rw [← h, ← Category.assoc, ← pullback.condition, Category.assoc]
    infer_instance
  birational := by
    obtain ⟨W, hd, hd', hi⟩ := R.birational
    letI := hi
    refine ⟨p ⁻¹ᵁ W, hd.preimage p.isOpenMap, ?_, pullback_restrict_iso R.map p W⟩
    rw [pullback_preimage]
    exact hd'.preimage (pullback.fst R.map p).isOpenMap

end PullResolution

namespace StepData

variable (B : StepData ρ τ d)

noncomputable def advance
    (R : Resolution (intoAmbient ρ τ d ≫ ambientStructure n m d)) :
    Resolution (intoAmbient ρ τ (d + 1) ≫ ambientStructure n m (d + 1)) :=
  pullResolution B.openProjection B.openProjection_structure R

theorem advance_embedding
    (R : Resolution (intoAmbient ρ τ d ≫ ambientStructure n m d)) :
    ∃ i : R.space ⟶ (B.advance R).space, IsImmersion i ∧
      i ≫ (B.advance R).map ≫ intoAmbient ρ τ (d + 1) =
        R.map ≫ intoAmbient ρ τ d ≫ degreeInclusion n m d := by
  let pb := IsPullback.of_hasPullback R.map B.openProjection
  have w : 𝟙 R.space ≫ R.map = (R.map ≫ B.openSection) ≫ B.openProjection := by
    rw [Category.id_comp, Category.assoc, B.openSection_projection, Category.comp_id]
  let i : R.space ⟶ pullback R.map B.openProjection :=
    pb.lift (𝟙 R.space) (R.map ≫ B.openSection) w
  haveI hi : IsImmersion (i ≫ pullback.fst R.map B.openProjection) := by
    rw [show i ≫ pullback.fst R.map B.openProjection = 𝟙 R.space from
      pb.lift_fst _ _ w]
    infer_instance
  have hi' : IsImmersion i := IsImmersion.of_comp i (pullback.fst R.map B.openProjection)
  refine ⟨i, hi', ?_⟩
  change i ≫ pullback.snd R.map B.openProjection ≫ intoAmbient ρ τ (d + 1) = _
  rw [← Category.assoc, show i ≫ pullback.snd R.map B.openProjection =
    R.map ≫ B.openSection from pb.lift_snd _ _ w, Category.assoc, B.openSection_ambient]

end StepData

end OMA.CompatibleResolution

theorem OMA.solution : type_of% @OMA.S_mo_102971.main := by
  classical
  intro G _ _ n m ρ τ H
  obtain ⟨D, hD⟩ := OMA.CompatibleResolution.evaluationSpan_stabilizes ρ τ
  let B (d : ℕ) (hd : D ≤ d) := Classical.choice
    (OMA.CompatibleResolution.nonempty_stepData (hD d hd))
  let C d := Resolution (intoAmbient ρ τ d ≫ ambientStructure n m d)
  let step : ∀ {d}, C d → C (d + 1) := fun {d} R =>
    if hd : D ≤ d then (B d hd).advance R else Classical.choice (H (d + 1))
  let first : C D := Classical.choice (H D)
  let R (d : ℕ) (hd : D ≤ d) : C d := Nat.leRecOn hd @step first
  refine ⟨D, R, fun d hd => ?_⟩
  have hR : R (d + 1) (Nat.le_succ_of_le hd) = (B d hd).advance (R d hd) := by
    simp only [R, Nat.leRecOn_succ hd, step, dif_pos hd]
  rw [hR]
  exact (B d hd).advance_embedding (R d hd)
