import OMAStatements.S_arxiv_2510_00756

/-!
For a polynomial vector field with coefficient F, use its diagonal action on
two variables t and s. Extend this action to pairs (p(t),q(t,s)) by adding
p(t)F′(s) to the second component. The derivative of the Lie bracket gives
the cocycle identity for this representation.
-/

noncomputable section

namespace WittCounter

open OMA.S_arxiv_2510_00756 Polynomial TensorProduct
open scoped TensorProduct

private abbrev A := ℂ[X]
private abbrev B := A ⊗[ℂ] A
private abbrev M := A × B

local instance : LieRing (Module.End ℂ M) := LieRing.ofAssociativeRing
local instance : LieRing U := LieRing.ofAssociativeRing

private def diag (D : Witt) : B →ₗ[ℂ] B :=
  TensorProduct.map D.toLinearMap LinearMap.id + TensorProduct.map LinearMap.id D.toLinearMap

private theorem diag_pure (D : Witt) (p q : A) :
    diag D (p ⊗ₜ[ℂ] q) = D p ⊗ₜ[ℂ] q + p ⊗ₜ[ℂ] D q := by simp [diag]

private def action (D : Witt) : M →ₗ[ℂ] M where
  toFun v := (D v.1, diag D v.2 + v.1 ⊗ₜ[ℂ] derivative (D X))
  map_add' v w := by simp [add_tmul]; abel
  map_smul' c v := by simp [smul_tmul', smul_add]

private theorem action_formula (D : Witt) (v : M) :
    action D v = (D v.1, diag D v.2 + v.1 ⊗ₜ[ℂ] derivative (D X)) := rfl

private theorem diag_add (D E : Witt) : diag (D+E) = diag D + diag E := by
  apply TensorProduct.ext'
  intro p q
  simp [diag_pure, add_tmul, tmul_add]
  abel

private theorem diag_smul (c : ℂ) (D : Witt) : diag (c • D) = c • diag D := by
  apply TensorProduct.ext'
  intro p q
  simp [diag_pure, smul_tmul', tmul_smul, smul_add]

private theorem diag_bracket (D E : Witt) (q : B) :
    diag ⁅D,E⁆ q = diag D (diag E q) - diag E (diag D q) := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [diag_pure, map_add]
    change (D (E p)-E (D p)) ⊗ₜ[ℂ] q + p ⊗ₜ[ℂ] (D (E q)-E (D q)) = _
    simp only [sub_tmul, tmul_sub]
    abel
  | add p q hp hq => simp only [map_add, hp, hq]; abel

private theorem apply_poly (D : Witt) (p : A) : D p = D X * derivative p := by
  have he : D = mkDerivation ℂ (D X) := derivation_ext (by simp)
  conv_lhs => rw [he]
  simp [mkDerivation_apply, mul_comm]

private theorem cocycle (D E : Witt) :
    derivative (⁅D,E⁆ X) = D (derivative (E X)) - E (derivative (D X)) := by
  change derivative (D (E X) - E (D X)) = _
  rw [apply_poly D (E X), apply_poly E (D X), apply_poly D (derivative (E X)),
    apply_poly E (derivative (D X))]
  simp only [derivative_sub, derivative_mul]
  ring

private def actLie : Witt →ₗ⁅ℂ⁆ Module.End ℂ M where
  toFun := action
  map_add' D E := by
    apply LinearMap.ext
    intro v
    simp [action_formula, diag_add, tmul_add]
    abel
  map_smul' c D := by
    apply LinearMap.ext
    intro v
    simp [action_formula, diag_smul, tmul_smul, smul_add]
  map_lie' {D E} := by
    apply LinearMap.ext
    intro v
    change action ⁅D,E⁆ v = action D (action E v) - action E (action D v)
    simp only [action_formula, map_add, diag_pure, diag_bracket, cocycle, tmul_sub]
    apply Prod.ext
    · rfl
    · dsimp; abel

private def rep : U →ₐ[ℂ] Module.End ℂ M := UniversalEnvelopingAlgebra.lift ℂ actLie

private abbrev incl := UniversalEnvelopingAlgebra.ι ℂ (L := Witt)
private def field (n : ℕ) : Witt := mkDerivation ℂ (X^(n+1) : A)
private def step (n : ℕ) : U := incl (field n)
private def lower : U := incl (derivative' : Witt)
/-- For d = n + 4, this is e_{d-1}e₁ - e_{d-2}e₂ + e_d.
Multiplication on the right by the d-th power of the translation field
balances the Euler weight. -/
private def numerator (n : ℕ) : U :=
  step (n+3) * step 1 - step (n+2) * step 2 + step (n+4)
private def raw (n : ℕ) : U := numerator n * lower^(n+4)

private def Weight (c : ℂ) (a : U) : Prop := ⁅incl e0,a⁆ = c • a

private theorem wstep (n : ℕ) : Weight (n : ℂ) (step n) := by
  have hh : ⁅e0,field n⁆ = (n : ℂ) • field n := by
    apply derivation_ext
    change e0 (field n X) - field n (e0 X) = _
    rw [show field n X = X^(n+1) by simp [field], show e0 X = X by simp [e0]]
    change X * derivative (X^(n+1)) - field n X = (n : ℂ) • field n X
    rw [show field n X = X^(n+1) by simp [field], derivative_X_pow_succ]
    simp [smul_eq_C_mul, pow_succ]
    ring
  change ⁅incl e0,incl (field n)⁆ = _
  rw [← LieHom.map_lie, hh, map_smul]
  rfl

private theorem wlower : Weight (-1) lower := by
  have hh : ⁅e0,(derivative' : Witt)⁆ = -(derivative' : Witt) := by
    apply derivation_ext
    change e0 (derivative X) - derivative (e0 X) = _
    simp [e0]
  change ⁅incl e0,incl (derivative' : Witt)⁆ = _
  rw [← LieHom.map_lie, hh, map_neg, neg_one_smul]
  rfl

private theorem wmul {a b : U} {c d : ℂ} (ha : Weight c a) (hb : Weight d b) :
    Weight (c+d) (a*b) := by
  change incl e0*a-a*incl e0 = c • a at ha
  change incl e0*b-b*incl e0 = d • b at hb
  change incl e0*(a*b)-(a*b)*incl e0 = (c+d) • (a*b)
  rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← ha, ← hb]
  noncomm_ring

private theorem wpow {a : U} {c : ℂ} (ha : Weight c a) (n : ℕ) :
    Weight ((n : ℂ)*c) (a^n) := by
  induction n with
  | zero => simp [Weight, LieRing.of_associative_ring_bracket]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact wmul ih ha

private theorem wnumer (n : ℕ) : Weight ((n+4 : ℕ) : ℂ) (numerator n) := by
  have h₁ := wmul (wstep (n+3)) (wstep 1)
  have h₂ := wmul (wstep (n+2)) (wstep 2)
  have h₃ := wstep (n+4)
  simp only [Weight, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h₁ h₂ h₃ ⊢
  rw [show (n : ℂ)+3+1=n+4 by ring] at h₁
  rw [show (n : ℂ)+2+2=n+4 by ring] at h₂
  unfold numerator
  rw [lie_add, lie_sub, h₁, h₂, h₃, smul_add, smul_sub]

private def witness (n : ℕ) : degZero := ⟨raw n, by
  rw [degZero, Subalgebra.mem_centralizer_iff]
  intro y hy
  obtain rfl : y = incl e0 := Set.mem_singleton_iff.mp hy
  have h := wmul (wnumer n) (wpow wlower (n+4))
  simp only [Weight, mul_neg, mul_one, add_neg_cancel, zero_smul, LieRing.of_associative_ring_bracket] at h
  exact sub_eq_zero.mp h⟩

private def specialize : B →ₗ[ℂ] A :=
  (TensorProduct.lid ℂ A).toLinearMap.comp (TensorProduct.map (leval (0 : ℂ)) LinearMap.id)

private theorem spec_tmul (p q : A) : specialize (p ⊗ₜ[ℂ] q) = p.eval 0 • q := by
  simp [specialize, leval]

private theorem field_apply (n : ℕ) (p : A) : field n p = X^(n+1)*derivative p := by
  simp [field, mkDerivation_apply, mul_comm]

private theorem field_eval (n : ℕ) (p : A) : (field n p).eval 0 = 0 := by
  simp [field_apply]

private theorem deriv_field (n : ℕ) :
    derivative (field n X) = C ((n+1 : ℕ) : ℂ)*X^n := by
  simp [field_apply]

private theorem spec_diag (n : ℕ) (q : B) : specialize (diag (field n) q) =
    field n (specialize q) := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [diag_pure, spec_tmul, field_eval]
  | add p q hp hq => simp [hp, hq]

private theorem rep_step (n : ℕ) (v : M) : rep (step n) v = action (field n) v := by
  change (UniversalEnvelopingAlgebra.lift ℂ actLie (incl (field n))) v = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem rep_lower (v : M) : rep lower v = action derivative' v := by
  change (UniversalEnvelopingAlgebra.lift ℂ actLie (incl derivative')) v = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem eval_step_fst (n : ℕ) (v : M) : (rep (step n) v).1.eval 0 = 0 := by
  rw [rep_step, action_formula]; exact field_eval _ _

private theorem spec_step (n : ℕ) (v : M) : specialize (rep (step n) v).2 =
    X^(n+1)*derivative (specialize v.2) + C (v.1.eval 0) * (C ((n+1 : ℕ) : ℂ)*X^n) := by
  rw [rep_step, action_formula]
  simp [spec_tmul, spec_diag, field_apply, smul_eq_C_mul]

private theorem spec_num (n : ℕ) (v : M) : specialize (rep (numerator n) v).2 =
    C (v.1.eval 0) * C ((n : ℂ)+1) * X^(n+4) := by
  unfold numerator
  simp only [map_add, map_sub, map_mul, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Prod.snd_add, Prod.snd_sub]
  simp only [spec_step, eval_step_fst]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, Nat.add_sub_cancel,
    Nat.reduceSub, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_ofNat,
    map_one, Nat.reduceAdd, pow_zero, pow_one, add_zero, zero_add, zero_mul,
    mul_zero, mul_one, one_mul, map_zero, pow_succ]
  simp
  ring

private theorem lower_first (n : ℕ) (v : M) :
    (rep (lower^n) v).1 = (derivative^[n]) v.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, rep_lower, action_formula]
    change derivative ((rep (lower^n) v).1) = _
    rw [ih, Function.iterate_succ_apply']

private theorem spec_raw (n : ℕ) (v : M) : specialize (rep (raw n) v).2 =
    C (((derivative^[n+4]) v.1).eval 0) * C ((n : ℂ)+1) * X^(n+4) := by
  unfold raw
  rw [map_mul, Module.End.mul_apply, spec_num, lower_first]

private abbrev Opp := MulOpposite degZero

private def observed (k : ℕ) (a : Opp) (v : M) : ℂ :=
  (specialize (rep ((MulOpposite.unop a : degZero) : U) v).2).coeff (k+4)

/-- Right multiplication precomposes the operator on test vectors, so
vanishing of every indicated coefficient defines a right ideal. -/
private def level (n : ℕ) : Submodule Opp Opp where
  carrier := {a | ∀ k, n ≤ k → ∀ v, observed k a v = 0}
  zero_mem' := by simp [observed]
  add_mem' {a b} ha hb := by
    intro k hk v
    change observed k (a+b) v = 0
    simp only [observed, MulOpposite.unop_add, Subalgebra.coe_add, map_add,
      LinearMap.add_apply, Prod.snd_add, coeff_add]
    exact (by rw [ha k hk v, hb k hk v, add_zero] : observed k a v + observed k b v = 0)
  smul_mem' c a ha := by
    intro k hk v
    change observed k (c*a) v = 0
    simpa [observed, Module.End.mul_apply] using
      ha k hk (rep ((MulOpposite.unop c : degZero) : U) v)

private theorem witness_off {n k : ℕ} (h : n < k) (v : M) :
    observed k (MulOpposite.op (witness n)) v = 0 := by
  change (specialize (rep (raw n) v).2).coeff (k+4) = 0
  rw [spec_raw, ← map_mul, coeff_C_mul, coeff_X_pow]
  rw [if_neg (by omega : k+4 ≠ n+4), mul_zero]

private theorem witness_on (n : ℕ) :
    observed n (MulOpposite.op (witness n)) (X^(n+4),0) ≠ 0 := by
  change (specialize (rep (raw n) (X^(n+4),0)).2).coeff (n+4) ≠ 0
  rw [spec_raw, ← map_mul, coeff_C_mul, coeff_X_pow]
  simp only [ite_self, if_true, mul_one]
  rw [iterate_derivative_X_pow_eq_C_mul]
  simp [Nat.descFactorial_self]
  exact_mod_cast Nat.succ_ne_zero n

private def chain : ℕ →o Submodule Opp Opp where
  toFun := level
  monotone' := by
    intro n m h a ha k hk v
    exact ha k (h.trans hk) v

private theorem failure : ¬ IsNoetherianRing Opp := by
  intro hn
  obtain ⟨n,hs⟩ := monotone_stabilizes_iff_noetherian.mpr hn chain
  have hw : MulOpposite.op (witness n) ∈ chain (n+1) := by
    intro k hk v
    exact witness_off (by omega) v
  rw [← hs (n+1) (by omega)] at hw
  exact witness_on n (hw n le_rfl _)

end WittCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_00756.main) := by
  intro h
  exact WittCounter.failure h.2
