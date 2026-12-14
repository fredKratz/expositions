/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 7a048183a988498817edf2ce6e321e96efb0338c).
Proof from @aliuyar1234 (PR #183975, commit 66c68474a30f636e12687dff2bf395a838b6251d).
Source: https://github.com/aliuyar1234/open-math-agents/blob/66c68474a30f636e12687dff2bf395a838b6251d/proofs/arxiv-2505.03976.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2505_03976

/-!
Disproof of Robinson's generalized character conjecture (arXiv:2505.03976) at p = 2.
Counterexample: G = Heis(M_2(ZMod 3)) semidirect (SL(2, ZMod 3) *_(-I) C_4) of order 11664.
Restricting a proposed representation V to the index-2 subgroup G0 of order 5832 and pairing
with the Kronecker square W9 = W3 otimes W3 of the 3D Eisenstein Weil representation gives
sum_{y in G0} psi(G, 2, y) * tr(W9(y^-1)) = -5832, contradicting nonnegativity of the trace
of the G0-averaging projection on Hom(C^9, V).
-/

namespace PsiDisproof.Part1

noncomputable def restrictFDRep {G0 G : Type} [Group G0] [Group G]
    (incl : G0 →* G) (V : FDRep ℂ G) : FDRep ℂ G0 :=
  FDRep.of (V.ρ.comp incl)

theorem restrictFDRep_character {G0 G : Type} [Group G0] [Group G]
    (incl : G0 →* G) (V : FDRep ℂ G) (g : G0) :
    (restrictFDRep incl V).character g = V.character (incl g) := rfl

theorem sum_character_mul_trace_nonneg
    {G0 : Type} [Group G0] [Fintype G0]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : FDRep ℂ G0) (W : G0 →* Matrix.GeneralLinearGroup ι ℂ) :
    0 ≤ (∑ g : G0, V.character g * (W g⁻¹).val.trace).re := by
  let σ : Representation ℂ G0 (ι → ℂ) :=
    Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp W)
  let τ := Representation.linHom σ V.ρ
  have htrace (g : G0) :
      LinearMap.trace ℂ _ (τ g) = V.character g * (W g⁻¹).val.trace := by
    rw [← (Representation.Equiv.dualTensorHom σ V.ρ).conj_apply_self g,
      LinearMap.trace_conj', Representation.tprod_apply, LinearMap.trace_tensorProduct',
      Representation.dual_apply, LinearMap.trace_transpose']
    change LinearMap.trace ℂ _ (Matrix.toLin' (W g⁻¹).val) * V.character g = _
    rw [Matrix.trace_toLin'_eq, mul_comm]
  have hcard : (Fintype.card G0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let := invertibleOfNonzero hcard
  have hsum : (Fintype.card G0 : ℂ)⁻¹ * (∑ g : G0, V.character g * (W g⁻¹).val.trace) =
      (Module.finrank ℂ τ.invariants : ℂ) := by
    rw [← (Representation.isProj_averageMap τ).trace]
    simp [GroupAlgebra.average, map_sum, htrace]
  have h := (inv_mul_eq_iff_eq_mul₀ hcard).mp hsum
  rw [h, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  positivity

end PsiDisproof.Part1

namespace PsiDisproof.Part2

abbrev F := ZMod 3

structure M2 where
  a : F
  b : F
  c : F
  d : F
  deriving DecidableEq, Fintype

namespace M2

def mul (X Y : M2) : M2 :=
  ⟨X.a*Y.a+X.b*Y.c, X.a*Y.b+X.b*Y.d, X.c*Y.a+X.d*Y.c, X.c*Y.b+X.d*Y.d⟩
def one : M2 := ⟨1,0,0,1⟩
def zero : M2 := ⟨0,0,0,0⟩
def neg (X : M2) : M2 := ⟨-X.a,-X.b,-X.c,-X.d⟩
def add (X Y : M2) : M2 := ⟨X.a+Y.a,X.b+Y.b,X.c+Y.c,X.d+Y.d⟩
def adj (X : M2) : M2 := ⟨X.d,-X.b,-X.c,X.a⟩
def det (X : M2) : F := X.a*X.d - X.b*X.c
def B : M2 := ⟨1,1,1,2⟩
theorem B_sq : mul B B = neg one := by decide
theorem assoc (X Y Z : M2) : mul (mul X Y) Z = mul X (mul Y Z) := by
  unfold mul
  congr 1 <;> ring
theorem det_mul (X Y : M2) : (mul X Y).det = X.det * Y.det := by
  unfold mul det
  ring
end M2

abbrev SL2 := {A : M2 // A.det = 1}
instance : Mul SL2 := ⟨fun X Y => ⟨X.1.mul Y.1, by simp [M2.det_mul,X.2,Y.2]⟩⟩
instance : One SL2 := ⟨⟨M2.one, by decide⟩⟩
instance : Inv SL2 := ⟨fun X => ⟨X.1.adj, by simpa [M2.det,M2.adj,mul_comm] using X.2⟩⟩
instance : Group SL2 := Group.ofLeftAxioms (fun X Y Z => Subtype.ext (M2.assoc X.1 Y.1 Z.1))
  (by decide +kernel) (by decide +kernel)

def negSL2 (X : SL2) : SL2 :=
  ⟨X.1.neg, by simpa [M2.det,M2.neg] using X.2⟩

structure H where
  A : SL2
  b : Bool
  deriving DecidableEq, Fintype

def hmul (X Y : H) : H :=
  ⟨if X.b && Y.b then negSL2 (X.A*Y.A) else X.A*Y.A, xor X.b Y.b⟩
instance : Mul H := ⟨hmul⟩
instance : One H := ⟨⟨1,false⟩⟩
instance : Inv H := ⟨fun X => ⟨if X.b then negSL2 X.A⁻¹ else X.A⁻¹,X.b⟩⟩
private theorem neg_mul_s (X Y : SL2) : negSL2 X * Y = negSL2 (X*Y) := by
  apply Subtype.ext
  change M2.mul (M2.neg _) _ = M2.neg (M2.mul _ _)
  simp [M2.mul,M2.neg,neg_add_rev,add_comm]
private theorem mul_neg_s (X Y : SL2) : X * negSL2 Y = negSL2 (X*Y) := by
  apply Subtype.ext
  change M2.mul _ (M2.neg _) = M2.neg (M2.mul _ _)
  simp [M2.mul,M2.neg,neg_add_rev,add_comm]
instance : Group H := Group.ofLeftAxioms (by
  rintro ⟨A,f⟩ ⟨C,g⟩ ⟨D,h⟩
  change hmul (hmul _ _) _ = hmul _ (hmul _ _)
  cases f <;> cases g <;> cases h <;> simp [hmul,mul_assoc,neg_mul_s,mul_neg_s])
  (by decide +kernel) (by decide +kernel)

def omega (X Y : M2) : F := X.a*Y.c-X.c*Y.a + (X.b*Y.d-X.d*Y.b)

structure Heis where
  z : F
  X : M2
  deriving DecidableEq, Fintype

def nmul (v w : Heis) : Heis := ⟨v.z+w.z+omega v.X w.X, v.X.add w.X⟩
instance : Mul Heis := ⟨nmul⟩
instance : One Heis := ⟨⟨0,M2.zero⟩⟩
instance : Inv Heis := ⟨fun v => ⟨-v.z,v.X.neg⟩⟩
instance : Group Heis := Group.ofLeftAxioms (by
  intro u v w
  change nmul (nmul _ _) _ = nmul _ (nmul _ _)
  simp only [nmul,M2.add,omega,Heis.mk.injEq,M2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩)
  (by decide +kernel) (by decide +kernel)

def twist (b : Bool) (X : M2) : M2 := if b then X.mul M2.B else X
def act (h : H) (n : Heis) : Heis := ⟨if h.b then -n.z else n.z, twist h.b (h.A.1.mul n.X)⟩

private theorem twist_twice : ∀ X : M2, twist true (twist true X) = X.neg := by decide +kernel
private theorem twist_left (P X : M2) (b : Bool) :
    P.mul (twist b X) = twist b (P.mul X) := by cases b <;> simp [twist,M2.assoc]
private theorem twist_add (X Y : M2) (b : Bool) :
    twist b (X.add Y) = (twist b X).add (twist b Y) := by
  cases b <;> simp [twist,M2.add,M2.mul,M2.B,add_mul]
  abel_nf
  simp
private theorem left_add (P X Y : M2) : P.mul (X.add Y) = (P.mul X).add (P.mul Y) := by
  unfold M2.add M2.mul
  congr 1 <;> ring
private theorem omega_left (P : SL2) (X Y : M2) :
    omega (P.1.mul X) (P.1.mul Y) = omega X Y := by
  calc
    _ = P.1.det * omega X Y := by unfold omega M2.mul M2.det; ring
    _ = _ := by rw [P.2,one_mul]
private theorem omega_twist (X Y : M2) :
    omega (twist true X) (twist true Y) = -omega X Y := by
  have hc : (3:F) = 0 := by decide
  simp only [twist,if_true,M2.mul,M2.B,omega]
  linear_combination (X.a*Y.c-X.c*Y.a+X.a*Y.d-X.c*Y.b+X.b*Y.c-X.d*Y.a+
    2*(X.b*Y.d-X.d*Y.b))*hc

private theorem act_one : ∀ n : Heis, act 1 n = n := by decide +kernel
private theorem sl_val_mul (P Q : SL2) : (P*Q).1 = P.1.mul Q.1 := rfl
private theorem twist_false (X : M2) : twist false X = X := rfl
private theorem neg_left (P X : M2) : P.neg.mul X = (P.mul X).neg := by
  simp [M2.mul,M2.neg,neg_add_rev,add_comm]
private theorem act_comp (h k : H) (n : Heis) : act (h*k) n = act h (act k n) := by
  obtain ⟨P,b⟩ := h
  obtain ⟨Q,c⟩ := k
  change act (hmul _ _) _ = _
  cases b <;> cases c <;>
    simp [hmul,act,twist_left,twist_twice,twist_false,negSL2,sl_val_mul,neg_left,M2.assoc]
private theorem act_mul (h : H) (n m : Heis) : act h (n*m) = act h n * act h m := by
  obtain ⟨P,b⟩ := h
  change act _ (nmul _ _) = nmul _ _
  cases b <;> simp [act,nmul,left_add,twist_add,omega_twist,omega_left,twist_false,neg_add_rev,
    add_comm,add_assoc]

def action : H →* MulAut Heis where
  toFun h := {
    toFun := act h
    invFun := act h⁻¹
    left_inv := fun n => by rw [← act_comp, inv_mul_cancel, act_one]
    right_inv := fun n => by rw [← act_comp, mul_inv_cancel, act_one]
    map_mul' := act_mul h }
  map_one' := MulEquiv.ext act_one
  map_mul' h k := MulEquiv.ext (act_comp h k)

def evenIncl : SL2 →* H where
  toFun A := ⟨A,false⟩
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev G := SemidirectProduct Heis H action
abbrev G0 := SemidirectProduct Heis SL2 (action.comp evenIncl)
instance : Fintype G := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
instance : Fintype G0 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

def incl : G0 →* G where
  toFun g := ⟨g.left,⟨g.right,false⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem incl_injective : Function.Injective incl := fun _ _ h =>
  SemidirectProduct.ext (congrArg (fun g : G => g.left) h) (congrArg (fun g : G => g.right.A) h)

theorem card_SL2 : Fintype.card SL2 = 24 := by decide +kernel
theorem card_H : Fintype.card H = 48 := by decide +kernel
theorem card_Heis : Fintype.card Heis = 243 := by decide +kernel
theorem card_G : Fintype.card G = 11664 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd,Fintype.card_prod,card_H,card_Heis]
theorem card_G0 : Fintype.card G0 = 5832 := by
  rw [Fintype.card_congr SemidirectProduct.equivProd,Fintype.card_prod,card_SL2,card_Heis]


theorem incl_index : incl.range.index = 2 := by
  have hc : Nat.card incl.range = 5832 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective incl_injective).toEquiv,Nat.card_eq_fintype_card,card_G0]
  have hi := incl.range.index_mul_card
  rw [hc,Nat.card_eq_fintype_card,card_G] at hi
  exact Nat.mul_right_cancel (by decide : 0 < 5832) hi

theorem H_pow : ∀ h : H, h^12 = 1 := by decide +kernel
theorem Heis_pow : ∀ n : Heis, n^3 = 1 := by decide +kernel
theorem G_pow (g : G) : g^36 = 1 := by
  have hr : (g^12).right = 1 :=
    (map_pow (SemidirectProduct.rightHom : G →* H) g 12).trans (H_pow _)
  have he : g^12 = SemidirectProduct.inl (g^12).left := SemidirectProduct.ext rfl hr
  rw [show 36 = 12 * 3 by decide,pow_mul,he,← map_pow,Heis_pow,map_one]


theorem exponent_G : Monoid.exponent G = 36 := by
  let g4 : G := ⟨1,⟨1,true⟩⟩
  let g9 : G := ⟨⟨0,⟨0,0,1,0⟩⟩,⟨⟨⟨1,1,0,1⟩,by decide⟩,false⟩⟩
  have h4 : orderOf g4 = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide +kernel) (by decide +kernel)
  have h9 : orderOf g9 = 9 := orderOf_eq_prime_pow (p := 3) (n := 1) (by decide +kernel) (by decide +kernel)
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one G_pow)
  exact Nat.lcm_dvd (h4 ▸ Monoid.order_dvd_exponent g4) (h9 ▸ Monoid.order_dvd_exponent g9)

def halfSquare (g : G) : G0 := ⟨(g*g).left,(g*g).right.A⟩
theorem incl_square (g : G) : incl (halfSquare g) = g^2 := by
  obtain ⟨n,A,b⟩ := g
  cases b <;> rw [pow_two] <;> rfl

def y28 (g : G) := halfSquare g ^ 14
theorem incl_y28 (g : G) : incl (y28 g) = g^28 := by
  rw [y28,map_pow,incl_square,← pow_mul]

theorem y28_nine (g : G) : (y28 g)^9 = 1 := by
  apply incl_injective
  rw [map_pow,incl_y28,← pow_mul,show 28*9 = 36*7 by decide,pow_mul,G_pow,one_pow,map_one]

abbrev Eisen := QuadraticAlgebra ℤ (-1) (-1)
abbrev Mat3 (R : Type) := Matrix (Fin 3) (Fin 3) R
def dE : Eisen := ⟨1,2⟩
def wPow (k : F) : Eisen := if k = 0 then 1 else if k = 1 then ⟨0,1⟩ else ⟨-1,-1⟩
theorem w_add : ∀ a b : F, wPow (a+b) = wPow a * wPow b := by decide +kernel

noncomputable def rootC : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩
private theorem rootC_sq : rootC * rootC = (-1:ℤ) • (1:ℂ) + (-1:ℤ) • rootC := by
  apply Complex.ext <;> simp [rootC,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
noncomputable def toC : Eisen →+* ℂ := (QuadraticAlgebra.lift ⟨rootC,rootC_sq⟩).toRingHom
private theorem toC_mk (r i : ℤ) : toC ⟨r,i⟩ = r • (1:ℂ) + i • rootC := rfl
private theorem d_nonzero : toC dE ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp [dE,toC_mk,rootC,Complex.add_im] at he

def rho1E (p q : F) : Mat3 Eisen := fun i j =>
  let u : F := j.val
  if (i.val : F) = u + p then wPow (2*p*q+q*u) else 0

def rep3E (A : SL2) : Mat3 Eisen :=
  match A.1.a.val,A.1.b.val,A.1.c.val,A.1.d.val with
  | 0,1,2,0 => !![⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩; ⟨-1,0⟩, ⟨1,1⟩, ⟨0,-1⟩; ⟨-1,0⟩, ⟨0,-1⟩, ⟨1,1⟩]
  | 0,1,2,1 => !![⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩; ⟨1,1⟩, ⟨0,-1⟩, ⟨-1,0⟩; ⟨1,1⟩, ⟨-1,0⟩, ⟨0,-1⟩]
  | 0,1,2,2 => !![⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩; ⟨0,-1⟩, ⟨-1,0⟩, ⟨1,1⟩; ⟨0,-1⟩, ⟨1,1⟩, ⟨-1,0⟩]
  | 0,2,1,0 => !![⟨1,0⟩, ⟨1,0⟩, ⟨1,0⟩; ⟨1,0⟩, ⟨0,1⟩, ⟨-1,-1⟩; ⟨1,0⟩, ⟨-1,-1⟩, ⟨0,1⟩]
  | 0,2,1,1 => !![⟨1,0⟩, ⟨1,0⟩, ⟨1,0⟩; ⟨0,1⟩, ⟨-1,-1⟩, ⟨1,0⟩; ⟨0,1⟩, ⟨1,0⟩, ⟨-1,-1⟩]
  | 0,2,1,2 => !![⟨1,0⟩, ⟨1,0⟩, ⟨1,0⟩; ⟨-1,-1⟩, ⟨1,0⟩, ⟨0,1⟩; ⟨-1,-1⟩, ⟨0,1⟩, ⟨1,0⟩]
  | 1,0,0,1 => !![⟨1,2⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,2⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,2⟩]
  | 1,0,1,1 => !![⟨1,2⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨1,-1⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨1,-1⟩]
  | 1,0,2,1 => !![⟨1,2⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨-2,-1⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨-2,-1⟩]
  | 1,1,0,1 => !![⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩; ⟨1,1⟩, ⟨-1,0⟩, ⟨1,1⟩; ⟨1,1⟩, ⟨1,1⟩, ⟨-1,0⟩]
  | 1,1,1,2 => !![⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩; ⟨0,-1⟩, ⟨1,1⟩, ⟨0,-1⟩; ⟨0,-1⟩, ⟨0,-1⟩, ⟨1,1⟩]
  | 1,1,2,0 => !![⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩; ⟨-1,0⟩, ⟨0,-1⟩, ⟨-1,0⟩; ⟨-1,0⟩, ⟨-1,0⟩, ⟨0,-1⟩]
  | 1,2,0,1 => !![⟨1,0⟩, ⟨0,1⟩, ⟨0,1⟩; ⟨0,1⟩, ⟨1,0⟩, ⟨0,1⟩; ⟨0,1⟩, ⟨0,1⟩, ⟨1,0⟩]
  | 1,2,1,0 => !![⟨1,0⟩, ⟨0,1⟩, ⟨0,1⟩; ⟨1,0⟩, ⟨-1,-1⟩, ⟨1,0⟩; ⟨1,0⟩, ⟨1,0⟩, ⟨-1,-1⟩]
  | 1,2,2,2 => !![⟨1,0⟩, ⟨0,1⟩, ⟨0,1⟩; ⟨-1,-1⟩, ⟨0,1⟩, ⟨-1,-1⟩; ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨0,1⟩]
  | 2,0,0,2 => !![⟨-1,-2⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨-1,-2⟩; ⟨0,0⟩, ⟨-1,-2⟩, ⟨0,0⟩]
  | 2,0,1,2 => !![⟨-1,-2⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨2,1⟩; ⟨0,0⟩, ⟨2,1⟩, ⟨0,0⟩]
  | 2,0,2,2 => !![⟨-1,-2⟩, ⟨0,0⟩, ⟨0,0⟩; ⟨0,0⟩, ⟨0,0⟩, ⟨-1,1⟩; ⟨0,0⟩, ⟨-1,1⟩, ⟨0,0⟩]
  | 2,1,0,2 => !![⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩; ⟨0,-1⟩, ⟨0,-1⟩, ⟨-1,0⟩; ⟨0,-1⟩, ⟨-1,0⟩, ⟨0,-1⟩]
  | 2,1,1,1 => !![⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩; ⟨1,1⟩, ⟨1,1⟩, ⟨0,-1⟩; ⟨1,1⟩, ⟨0,-1⟩, ⟨1,1⟩]
  | 2,1,2,0 => !![⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩; ⟨-1,0⟩, ⟨-1,0⟩, ⟨1,1⟩; ⟨-1,0⟩, ⟨1,1⟩, ⟨-1,0⟩]
  | 2,2,0,2 => !![⟨1,0⟩, ⟨-1,-1⟩, ⟨-1,-1⟩; ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨1,0⟩; ⟨-1,-1⟩, ⟨1,0⟩, ⟨-1,-1⟩]
  | 2,2,1,0 => !![⟨1,0⟩, ⟨-1,-1⟩, ⟨-1,-1⟩; ⟨1,0⟩, ⟨1,0⟩, ⟨0,1⟩; ⟨1,0⟩, ⟨0,1⟩, ⟨1,0⟩]
  | 2,2,2,1 => !![⟨1,0⟩, ⟨-1,-1⟩, ⟨-1,-1⟩; ⟨0,1⟩, ⟨0,1⟩, ⟨-1,-1⟩; ⟨0,1⟩, ⟨-1,-1⟩, ⟨0,1⟩]
  | _,_,_,_ => 0

set_option maxHeartbeats 6000000 in
theorem rep_mul : ∀ A B : SL2, rep3E A * rep3E B = dE • rep3E (A*B) := by decide +kernel
theorem rep_one : rep3E 1 = dE • (1 : Mat3 Eisen) := by decide +kernel

def px (A : SL2) (p q : F) : F := A.1.a*p+A.1.b*q
def qx (A : SL2) (p q : F) : F := A.1.c*p+A.1.d*q

set_option maxHeartbeats 6000000 in
theorem rep_cov : ∀ (A : SL2) (p q : F),
    rep3E A * rho1E p q = rho1E (px A p q) (qx A p q) * rep3E A := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem rho_mul : ∀ p q r s : F, rho1E p q * rho1E r s =
    wPow (p*s-q*r) • rho1E (p+r) (q+s) := by decide +kernel
theorem rho_one : rho1E 0 0 = 1 := by decide +kernel

def tr3E (p q : F) (A : SL2) : Eisen :=
  let v := (-dE) * (rho1E p q * rep3E A).trace
  ⟨v.re / 3,v.im / 3⟩
set_option maxHeartbeats 6000000 in
theorem tr_exact : ∀ (p q : F) (A : SL2),
    dE * tr3E p q A = (rho1E p q * rep3E A).trace := by decide +kernel

private theorem block_mul (p q r s : F) (A B : SL2) :
    (rho1E p q * rep3E A) * (rho1E r s * rep3E B) =
    wPow (p*qx A r s-q*px A r s) • (dE •
      (rho1E (p+px A r s) (q+qx A r s) * rep3E (A*B))) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (rep3E A),rep_cov,Matrix.mul_assoc _ (rep3E A),
    rep_mul,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,rho_mul,Matrix.smul_mul]
  exact smul_comm _ _ _

private theorem toC_smul (v : Eisen) (T : Mat3 Eisen) :
    (v • T).map toC = toC v • T.map toC := by
  ext i j
  exact map_mul toC _ _

noncomputable def W3 (p q : F) (A : SL2) : Mat3 ℂ :=
  (toC dE)⁻¹ • (rho1E p q * rep3E A).map toC

theorem W3_mul (p q r s : F) (A B : SL2) :
    W3 p q A * W3 r s B = toC (wPow (p*qx A r s-q*px A r s)) •
    W3 (p+px A r s) (q+qx A r s) (A*B) := by
  simp only [W3,Matrix.smul_mul,Matrix.mul_smul,← Matrix.map_mul,block_mul,toC_smul,smul_smul]
  congr 1
  field_simp [d_nonzero]
  simp [mul_comm]

theorem W3_one : W3 0 0 1 = 1 := by
  rw [W3,rho_one,one_mul,rep_one,toC_smul,smul_smul,inv_mul_cancel₀ d_nonzero,one_smul]
  exact toC.mapMatrix.map_one

open scoped Kronecker
abbrev Mat9 := Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ
noncomputable def W9mat (g : G0) : Mat9 :=
  toC (wPow g.left.z) • ((W3 g.left.X.a g.left.X.c g.right) ⊗ₖ
    (W3 g.left.X.b g.left.X.d g.right))

theorem W9mat_one : W9mat 1 = 1 := by
  change toC (1:Eisen) • ((W3 0 0 1) ⊗ₖ (W3 0 0 1)) = 1
  rw [W3_one,map_one,one_smul,Matrix.one_kronecker_one]

theorem W9mat_mul (g h : G0) : W9mat (g*h) = W9mat g * W9mat h := by
  obtain ⟨⟨z,X⟩,A⟩ := g
  obtain ⟨⟨t,Y⟩,B⟩ := h
  let r := px A Y.a Y.c
  let s := qx A Y.a Y.c
  let u := px A Y.b Y.d
  let v := qx A Y.b Y.d
  change toC (wPow (z+t+(X.a*s-X.c*r+(X.b*v-X.d*u)))) •
    (W3 (X.a+r) (X.c+s) (A*B) ⊗ₖ W3 (X.b+u) (X.d+v) (A*B)) =
    (toC (wPow z) • (W3 X.a X.c A ⊗ₖ W3 X.b X.d A)) *
    (toC (wPow t) • (W3 Y.a Y.c B ⊗ₖ W3 Y.b Y.d B))
  rw [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_kronecker_mul,W3_mul,W3_mul,
    Matrix.smul_kronecker,Matrix.kronecker_smul]
  simp only [w_add,map_mul,smul_smul,r,s,u,v,mul_assoc]

noncomputable def W9 : G0 →* Matrix.GeneralLinearGroup (Fin 3 × Fin 3) ℂ :=
  MonoidHom.toHomUnits (⟨⟨W9mat,W9mat_one⟩,W9mat_mul⟩ : G0 →* Mat9)

def tr9E (g : G0) : Eisen :=
  wPow g.left.z * tr3E g.left.X.a g.left.X.c g.right * tr3E g.left.X.b g.left.X.d g.right

theorem trace_W3 (p q : F) (A : SL2) : (W3 p q A).trace = toC (tr3E p q A) := by
  rw [W3,Matrix.trace_smul,← AddMonoidHom.map_trace,← tr_exact,map_mul,smul_eq_mul,
    inv_mul_cancel_left₀ d_nonzero]

theorem trace_W9 (g : G0) : (W9 g).val.trace = toC (tr9E g) := by
  change (W9mat g).trace = _
  simp [W9mat,tr9E,Matrix.trace_smul,Matrix.trace_kronecker,trace_W3,mul_assoc]

theorem two_part (x : G) : (∃ k : ℕ, orderOf x = 2^k) ↔ x^4 = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  constructor
  · rintro ⟨k,h⟩
    have hc : (orderOf x).Coprime 9 := h ▸ Nat.Coprime.pow_left k (by decide)
    exact hc.dvd_of_dvd_mul_right (show orderOf x ∣ 4*9 from orderOf_dvd_of_pow_eq_one (G_pow x))
  · intro h
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf x ∣ 2^2 from h)
    exact ⟨k,hk⟩

theorem odd_part (x : G) : (¬ 2 ∣ orderOf x) ↔ x^9 = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm.pow_right 2
    exact hc.dvd_of_dvd_mul_left (show orderOf x ∣ 2^2*9 from orderOf_dvd_of_pow_eq_one (G_pow x))
  · exact fun h k => (by decide : ¬2 ∣ 9) (k.trans h)

private theorem eq_of_cycle {D : Type} [Group D] (x : D) (n k : ℕ) (h : x^n = 1) :
    x^(n*k+1) = x := by rw [pow_succ,pow_mul,h,one_pow,one_mul]

theorem odd_inclusion (g : G) (hg : ¬2 ∣ orderOf g) : ∃! y : G0, incl y = g := by
  have he : incl (y28 g) = g := (incl_y28 g).trans (eq_of_cycle _ 9 3 ((odd_part _).mp hg))
  exact ⟨y28 g,he,fun _ h => incl_injective (h.trans he.symm)⟩

abbrev Fib (y : G0) := {g : G // y28 g = y}
abbrev CP (y : G0) := {x : G // Commute x (incl y) ∧ ∃ k : ℕ, orderOf x = 2^k}

/-- The elements above an odd part are exactly its commuting elements of 2-power order. -/
def fiberEquiv (y : G0) (hy : (incl y)^9 = 1) : Fib y ≃ CP y where
  toFun g := ⟨g.1^9, by
    constructor
    · rw [(congrArg incl g.property.symm).trans (incl_y28 g.val)]
      exact Commute.pow_pow_self g.val 9 28
    · apply (two_part _).mpr
      rw [← pow_mul]
      exact G_pow g.val⟩
  invFun x := ⟨x.1*incl y, by
    apply incl_injective
    have hx := (two_part _).mp x.2.2
    rw [incl_y28,x.2.1.mul_pow,show 28 = 4*7 by decide,pow_mul,hx,one_pow,one_mul]
    exact eq_of_cycle _ 9 3 hy⟩
  left_inv g := by
    apply Subtype.ext
    change g.1^9 * incl y = g.1
    rw [(congrArg incl g.property.symm).trans (incl_y28 g.val),← pow_add]
    exact eq_of_cycle _ 36 1 (G_pow _)
  right_inv x := by
    apply Subtype.ext
    change (x.1*incl y)^9 = x.1
    rw [x.2.1.mul_pow,hy,mul_one]
    exact eq_of_cycle _ 4 2 ((two_part _).mp x.2.2)

theorem psi_card_fiber (y : G0) :
    OMA.S_arxiv_2505_03976.psi G 2 (incl y) = (Nat.card (Fib y) : ℂ) := by
  unfold OMA.S_arxiv_2505_03976.psi
  split_ifs with h
  · have : IsEmpty (Fib y) := ⟨fun g => ((odd_part _).mpr (by
        rw [← g.2,← map_pow,y28_nine,map_one])) h⟩
    simp
  · exact congrArg Nat.cast (Nat.card_congr (fiberEquiv y ((odd_part _).mp h))).symm

theorem psi_sum (f : G0 → ℂ) : ∑ y : G0, OMA.S_arxiv_2505_03976.psi G 2 (incl y) * f y =
    ∑ g : G, f (y28 g) := by
  classical
  rw [← Fintype.sum_fiberwise y28 (fun g => f (y28 g))]
  apply Finset.sum_congr rfl
  intro y _
  rw [psi_card_fiber,Nat.card_eq_fintype_card]
  have hf (i : Fib y) : f (y28 i.val) = f y := congrArg f i.property
  simp only [hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def center (z : F) : G0 := ⟨⟨z,M2.zero⟩,1⟩
private theorem center_left (z : F) (g : G0) :
    center z * g = ⟨⟨z + g.left.z,g.left.X⟩,g.right⟩ := by
  apply SemidirectProduct.ext
  · change nmul ⟨z,M2.zero⟩ (act 1 g.left) = _
    rw [act_one]
    simp [nmul,omega,M2.zero,M2.add]
  · exact one_mul _
private theorem center_comm (z : F) (g : G0) : Commute (center z) g := by
  rw [Commute,SemiconjBy,center_left]
  apply SemidirectProduct.ext
  · change _ = nmul g.left (act ⟨g.right,false⟩ ⟨z,M2.zero⟩)
    simp [act,twist,nmul,omega,M2.zero,M2.mul,M2.add,add_comm]
  · exact (mul_one _).symm
private theorem center_inv : ∀ z : F, (center z)⁻¹ = center (-z) := by decide +kernel
private theorem center_pow : ∀ z : F, center z ^ 28 = center z := by decide +kernel
private theorem trace_center (z : F) (g : G0) : tr9E (center z*g) = wPow z * tr9E g := by
  rw [center_left]
  simp only [tr9E,w_add,mul_assoc]

def elem (b : Bool) (A : SL2) (X : M2) (z : F) : G := ⟨⟨z,X⟩,⟨A,b⟩⟩
def base (A : SL2) (X : M2) : G0 := ⟨⟨0,X⟩,A⟩
private theorem false_value (A : SL2) (X : M2) (z : F) :
    tr9E (y28 (elem false A X z))⁻¹ = wPow (-z) * tr9E ((base A X)^28)⁻¹ := by
  have he : elem false A X z = incl (center z * base A X) := by
    rw [center_left]; simp [elem,base,incl]
  have hy : y28 (elem false A X z) = center z * (base A X)^28 := by
    apply incl_injective
    rw [incl_y28,he,← map_pow,(center_comm _ _).mul_pow,center_pow]
  rw [hy,mul_inv_rev,center_inv,← (center_comm _ _).eq,trace_center]

def squareTrue (X : M2) (A : SL2) : G0 :=
  let Y := (A.1.mul X).mul M2.B
  ⟨⟨omega X Y,X.add Y⟩,negSL2 (A*A)⟩

private theorem square_true (A : SL2) (X : M2) (z : F) :
    halfSquare (elem true A X z) = squareTrue X A := by
  apply SemidirectProduct.ext
  · change nmul ⟨z,X⟩ (act ⟨A,true⟩ ⟨z,X⟩) = _
    simp [nmul,act,twist,squareTrue]
  · rfl

def square0 (g : G0) : G0 := g*g

/-- In a group of exponent 36, the inverse of the 28th power is the eighth power. -/
private theorem true_value (A : SL2) (X : M2) (z : F) :
    (y28 (elem true A X z))⁻¹ = square0 (square0 (squareTrue X A)) := by
  apply incl_injective
  have hh := incl_square (elem true A X z)
  rw [square_true] at hh
  rw [map_inv,incl_y28,square0,square0,map_mul,map_mul,hh,← pow_add,← pow_add]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  exact G_pow _

theorem root_sum : ∑ z : F, wPow (-z) = 0 := by decide +kernel

/-- Exact traces indexed by the two column coordinates, checked below against matrix trace. -/
private def traceRow (A : SL2) : Fin 9 → Eisen :=
  match A.1.a.val,A.1.b.val,A.1.c.val,A.1.d.val with
  | 0,1,2,0 => ![⟨1,0⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨-1,-1⟩]
  | 0,1,2,1 => ![⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨-1,0⟩, ⟨1,1⟩, ⟨-1,0⟩, ⟨1,1⟩]
  | 0,1,2,2 => ![⟨1,2⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,-1⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,-1⟩]
  | 0,2,1,0 => ![⟨1,0⟩, ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨0,1⟩]
  | 0,2,1,1 => ![⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨-1,0⟩]
  | 0,2,1,2 => ![⟨-1,-2⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨2,1⟩, ⟨0,0⟩, ⟨2,1⟩, ⟨0,0⟩]
  | 1,0,0,1 => ![⟨3,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩]
  | 1,0,1,1 => ![⟨-1,-2⟩, ⟨2,1⟩, ⟨2,1⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩]
  | 1,0,2,1 => ![⟨1,2⟩, ⟨1,-1⟩, ⟨1,-1⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩]
  | 1,1,0,1 => ![⟨1,2⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,-1⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,-1⟩, ⟨0,0⟩, ⟨0,0⟩]
  | 1,1,1,2 => ![⟨1,0⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨-1,-1⟩]
  | 1,1,2,0 => ![⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨-1,0⟩]
  | 1,2,0,1 => ![⟨-1,-2⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨2,1⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨2,1⟩, ⟨0,0⟩, ⟨0,0⟩]
  | 1,2,1,0 => ![⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨-1,0⟩, ⟨0,-1⟩]
  | 1,2,2,2 => ![⟨1,0⟩, ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨-1,-1⟩]
  | 2,0,0,2 => ![⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩]
  | 2,0,1,2 => ![⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨0,-1⟩]
  | 2,0,2,2 => ![⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩]
  | 2,1,0,2 => ![⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨-1,0⟩, ⟨1,1⟩, ⟨1,1⟩]
  | 2,1,1,1 => ![⟨1,0⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨0,1⟩]
  | 2,1,2,0 => ![⟨1,2⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨1,-1⟩, ⟨0,0⟩, ⟨1,-1⟩, ⟨0,0⟩]
  | 2,2,0,2 => ![⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨0,-1⟩]
  | 2,2,1,0 => ![⟨-1,-2⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨2,1⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨2,1⟩]
  | 2,2,2,1 => ![⟨1,0⟩, ⟨-1,-1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨0,1⟩, ⟨-1,-1⟩, ⟨0,1⟩]
  | _,_,_,_ => 0

private def quickTrace (p q : F) (A : SL2) : Eisen :=
  traceRow A ⟨3*p.val+q.val,by have := p.val_lt; have := q.val_lt; omega⟩

private theorem quick_eq : ∀ (p q : F) (A : SL2), tr3E p q A = quickTrace p q A := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem true_sum : ∑ A : SL2, ∑ X : M2, tr9E (square0 (square0 (squareTrue X A))) =
    ⟨-1944,0⟩ := by
  simp only [tr9E,quick_eq]
  decide +kernel

def coordinates : (Bool × SL2 × M2 × F) ≃ G where
  toFun t := elem t.1 t.2.1 t.2.2.1 t.2.2.2
  invFun g := (g.right.b,g.right.A,g.left.X,g.left.z)

theorem trace_total : ∑ g : G, tr9E (y28 g)⁻¹ = ⟨-5832,0⟩ := by
  rw [← coordinates.sum_comp (fun g => tr9E (y28 g)⁻¹)]
  change (∑ t : Bool × SL2 × M2 × F, tr9E (y28 (elem t.1 t.2.1 t.2.2.1 t.2.2.2))⁻¹) = _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [false_value,true_value,← Finset.sum_mul,root_sum,zero_mul,Finset.sum_const_zero,
    Finset.sum_const,Finset.card_univ,ZMod.card,add_zero]
  simp only [← Finset.smul_sum,true_sum]
  decide

theorem exists_counterexample :
    ∃ (G G0 : Type) (_ : Group G) (_ : Fintype G) (_ : Group G0) (_ : Fintype G0)
      (incl : G0 →* G) (W9 : G0 →* Matrix.GeneralLinearGroup (Fin 3 × Fin 3) ℂ),
      (∑ y : G0, OMA.S_arxiv_2505_03976.psi G 2 (incl y) * (W9 y⁻¹).val.trace).re < 0 := by
  refine ⟨G,G0,inferInstance,inferInstance,inferInstance,inferInstance,incl,W9,?_⟩
  rw [psi_sum (fun y => (W9 y⁻¹).val.trace)]
  simp only [trace_W9,← map_sum,trace_total,toC_mk]
  norm_num

end PsiDisproof.Part2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2505_03976.main) := by
  intro hmain
  rcases PsiDisproof.Part2.exists_counterexample with
    ⟨G, G0, _, _, _, _, incl, W9, hneg⟩
  rcases hmain G 2 Nat.prime_two with ⟨V, hV⟩
  have hnn := PsiDisproof.Part1.sum_character_mul_trace_nonneg
    (PsiDisproof.Part1.restrictFDRep incl V) W9
  have heq :
      ∑ y : G0, (PsiDisproof.Part1.restrictFDRep incl V).character y * (W9 y⁻¹).val.trace =
      ∑ y : G0, OMA.S_arxiv_2505_03976.psi G 2 (incl y) * (W9 y⁻¹).val.trace := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [PsiDisproof.Part1.restrictFDRep_character, hV]
  rw [heq] at hnn
  exact not_lt_of_ge hnn hneg
