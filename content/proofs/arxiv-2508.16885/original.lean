import OMAStatements.S_arxiv_2508_16885

/-!
# Disproof of `arxiv-2508.16885` (Supersingular obstruction N.3.0.1)

Disproves `OMA.S_arxiv_2508_16885.main` using `F = ZMod 3` (`p = 3`, `r = 1`), extensions
`E₂ = 𝔽₉` (`F9`) and `E₃ = 𝔽₂₇` (`F27`), exponent `e = 6` (`extremal = 3 * 1 * 6 = 18`), and the
separable degree-7 polynomial `f = X^7 + X + 2 ∈ (ZMod 3)[X]`. Its smooth completion has point
counts `(N₁, N₂, N₃) = (4, 10, 10)` over `(𝔽₃, 𝔽₉, 𝔽₂₇)`, corresponding to the three Weil roots
`w_k = √3 · exp(I · (φ + 2πk) / 3)` where `φ = arccos(1 / √3)` (`k = 0, 1, 2`). Every root satisfies
`normSq (w_k) = 3`, `w_k^3 = 3 + 3√2 · I`, and `w_k^6 = -9 + 18√2 · I`, giving power sums
`(0, 0, 18) = (4 - 4, 10 - 10, 28 - 10)` and `a_k = -(w_k^6 + conj(w_k)^6) = 18 = extremal`
(divisible by `3`), contradicting the asserted exclusion of `a 1 = extremal ∧ a 2 = extremal`.
-/

namespace OMA.D_arxiv_2508_16885

open Polynomial Complex
open scoped BigOperators ComplexConjugate
open OMA.S_arxiv_2508_16885

/-! ### Explicit finite fields `𝔽₉` and `𝔽₂₇` over `ZMod 3` -/

private structure F9 where
  a : ZMod 3
  b : ZMod 3
  deriving DecidableEq

private lemma F9.ext {x y : F9} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

private def F9.equiv : (ZMod 3 × ZMod 3) ≃ F9 where
  toFun p := ⟨p.1, p.2⟩
  invFun x := (x.a, x.b)
  left_inv _ := rfl
  right_inv _ := rfl

private local instance : Fintype F9 := Fintype.ofEquiv (ZMod 3 × ZMod 3) F9.equiv

private def F9.add (x y : F9) : F9 := ⟨x.a + y.a, x.b + y.b⟩
private def F9.neg (x : F9) : F9 := ⟨-x.a, -x.b⟩
private def F9.mul (x y : F9) : F9 := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩
private def F9.nsmul (n : ℕ) (x : F9) : F9 := ⟨(n : ZMod 3) * x.a, (n : ZMod 3) * x.b⟩
private def F9.zsmul (n : ℤ) (x : F9) : F9 := ⟨(n : ZMod 3) * x.a, (n : ZMod 3) * x.b⟩

private def F9.inv (x : F9) : F9 :=
  let x2 := F9.mul x x
  let x4 := F9.mul x2 x2
  F9.mul (F9.mul x4 x2) x

private lemma F9.add_assoc_aux (x y z : F9) : F9.add (F9.add x y) z = F9.add x (F9.add y z) := by
  apply F9.ext <;> dsimp [F9.add] <;> ring
private lemma F9.zero_add_aux (x : F9) : F9.add ⟨0, 0⟩ x = x := by
  apply F9.ext <;> dsimp [F9.add] <;> ring
private lemma F9.add_zero_aux (x : F9) : F9.add x ⟨0, 0⟩ = x := by
  apply F9.ext <;> dsimp [F9.add] <;> ring
private lemma F9.add_comm_aux (x y : F9) : F9.add x y = F9.add y x := by
  apply F9.ext <;> dsimp [F9.add] <;> ring
private lemma F9.neg_add_cancel_aux (x : F9) : F9.add (F9.neg x) x = ⟨0, 0⟩ := by
  apply F9.ext <;> dsimp [F9.add, F9.neg] <;> ring
private lemma F9.mul_assoc_aux (x y z : F9) : F9.mul (F9.mul x y) z = F9.mul x (F9.mul y z) := by
  apply F9.ext <;> dsimp [F9.mul] <;> ring
private lemma F9.one_mul_aux (x : F9) : F9.mul ⟨1, 0⟩ x = x := by
  apply F9.ext <;> dsimp [F9.mul] <;> ring
private lemma F9.mul_one_aux (x : F9) : F9.mul x ⟨1, 0⟩ = x := by
  apply F9.ext <;> dsimp [F9.mul] <;> ring
private lemma F9.mul_comm_aux (x y : F9) : F9.mul x y = F9.mul y x := by
  apply F9.ext <;> dsimp [F9.mul] <;> ring
private lemma F9.left_distrib_aux (x y z : F9) : F9.mul x (F9.add y z) = F9.add (F9.mul x y) (F9.mul x z) := by
  apply F9.ext <;> dsimp [F9.add, F9.mul] <;> ring
private lemma F9.right_distrib_aux (x y z : F9) : F9.mul (F9.add x y) z = F9.add (F9.mul x z) (F9.mul y z) := by
  apply F9.ext <;> dsimp [F9.add, F9.mul] <;> ring
private lemma F9.zero_mul_aux (x : F9) : F9.mul ⟨0, 0⟩ x = ⟨0, 0⟩ := by
  apply F9.ext <;> dsimp [F9.mul] <;> ring
private lemma F9.mul_zero_aux (x : F9) : F9.mul x ⟨0, 0⟩ = ⟨0, 0⟩ := by
  apply F9.ext <;> dsimp [F9.mul] <;> ring
private lemma F9.nsmul_zero_aux (x : F9) : F9.nsmul 0 x = ⟨0, 0⟩ := by
  apply F9.ext <;> simp [F9.nsmul]
private lemma F9.nsmul_succ_aux (n : ℕ) (x : F9) : F9.nsmul (n + 1) x = F9.add (F9.nsmul n x) x := by
  apply F9.ext <;> dsimp [F9.nsmul, F9.add] <;> push_cast <;> ring
private lemma F9.zsmul_zero_aux (x : F9) : F9.zsmul 0 x = ⟨0, 0⟩ := by
  apply F9.ext <;> simp [F9.zsmul]
private lemma F9.zsmul_succ_aux (n : ℕ) (x : F9) :
    F9.zsmul (Int.ofNat n.succ) x = F9.add (F9.zsmul (Int.ofNat n) x) x := by
  apply F9.ext <;> dsimp [F9.zsmul, F9.add] <;> push_cast <;> ring
private lemma F9.zsmul_neg_aux (n : ℕ) (x : F9) :
    F9.zsmul (Int.negSucc n) x = F9.neg (F9.zsmul (Int.ofNat (n + 1)) x) := by
  apply F9.ext <;> (dsimp [F9.zsmul, F9.neg]; rw [Int.cast_negSucc]; push_cast; ring)

private local instance : CommRing F9 where
  add := F9.add
  zero := ⟨0, 0⟩
  neg := F9.neg
  sub x y := F9.add x (F9.neg y)
  nsmul := F9.nsmul
  zsmul := F9.zsmul
  mul := F9.mul
  one := ⟨1, 0⟩
  add_assoc := F9.add_assoc_aux
  zero_add := F9.zero_add_aux
  add_zero := F9.add_zero_aux
  add_comm := F9.add_comm_aux
  neg_add_cancel := F9.neg_add_cancel_aux
  nsmul_zero := F9.nsmul_zero_aux
  nsmul_succ := F9.nsmul_succ_aux
  zsmul_zero' := F9.zsmul_zero_aux
  zsmul_succ' := F9.zsmul_succ_aux
  zsmul_neg' := F9.zsmul_neg_aux
  mul_assoc := F9.mul_assoc_aux
  one_mul := F9.one_mul_aux
  mul_one := F9.mul_one_aux
  mul_comm := F9.mul_comm_aux
  left_distrib := F9.left_distrib_aux
  right_distrib := F9.right_distrib_aux
  zero_mul := F9.zero_mul_aux
  mul_zero := F9.mul_zero_aux

private lemma F9.add_def (x y : F9) : x + y = F9.add x y := rfl
private lemma F9.mul_def (x y : F9) : x * y = F9.mul x y := rfl

private lemma F9.mul_inv_cancel_aux : ∀ x : F9, x ≠ 0 → F9.mul x (F9.inv x) = 1 := by
  decide

private local instance : Field F9 where
  inv := F9.inv
  inv_zero := by decide
  mul_inv_cancel := F9.mul_inv_cancel_aux
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnqsmul := _
  qsmul := _

private def emb9 : ZMod 3 →+* F9 where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' x y := by rw [F9.mul_def]; apply F9.ext <;> dsimp [F9.mul] <;> ring
  map_zero' := rfl
  map_add' x y := by rw [F9.add_def]; exact F9.ext rfl (by simp [F9.add])

private local instance : Algebra (ZMod 3) F9 := emb9.toAlgebra

private structure F27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq

private lemma F27.ext {x y : F27} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; congr

private def F27.equiv : (ZMod 3 × ZMod 3 × ZMod 3) ≃ F27 where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun x := (x.a, x.b, x.c)
  left_inv _ := rfl
  right_inv _ := rfl

private local instance : Fintype F27 := Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3) F27.equiv

private def F27.add (x y : F27) : F27 := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
private def F27.neg (x : F27) : F27 := ⟨-x.a, -x.b, -x.c⟩
private def F27.mul (x y : F27) : F27 :=
  ⟨x.a * y.a - (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + (x.b * y.c + x.c * y.b) - x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a + x.c * y.c⟩
private def F27.nsmul (n : ℕ) (x : F27) : F27 :=
  ⟨(n : ZMod 3) * x.a, (n : ZMod 3) * x.b, (n : ZMod 3) * x.c⟩
private def F27.zsmul (n : ℤ) (x : F27) : F27 :=
  ⟨(n : ZMod 3) * x.a, (n : ZMod 3) * x.b, (n : ZMod 3) * x.c⟩

private def F27.inv (x : F27) : F27 :=
  let x2 := F27.mul x x
  let x4 := F27.mul x2 x2
  let x8 := F27.mul x4 x4
  let x16 := F27.mul x8 x8
  F27.mul (F27.mul x16 x8) x

private lemma F27.add_assoc_aux (x y z : F27) : F27.add (F27.add x y) z = F27.add x (F27.add y z) := by
  apply F27.ext <;> dsimp [F27.add] <;> ring
private lemma F27.zero_add_aux (x : F27) : F27.add ⟨0, 0, 0⟩ x = x := by
  apply F27.ext <;> dsimp [F27.add] <;> ring
private lemma F27.add_zero_aux (x : F27) : F27.add x ⟨0, 0, 0⟩ = x := by
  apply F27.ext <;> dsimp [F27.add] <;> ring
private lemma F27.add_comm_aux (x y : F27) : F27.add x y = F27.add y x := by
  apply F27.ext <;> dsimp [F27.add] <;> ring
private lemma F27.neg_add_cancel_aux (x : F27) : F27.add (F27.neg x) x = ⟨0, 0, 0⟩ := by
  apply F27.ext <;> dsimp [F27.add, F27.neg] <;> ring
private lemma F27.mul_assoc_aux (x y z : F27) : F27.mul (F27.mul x y) z = F27.mul x (F27.mul y z) := by
  apply F27.ext <;> dsimp [F27.mul] <;> ring
private lemma F27.one_mul_aux (x : F27) : F27.mul ⟨1, 0, 0⟩ x = x := by
  apply F27.ext <;> dsimp [F27.mul] <;> ring
private lemma F27.mul_one_aux (x : F27) : F27.mul x ⟨1, 0, 0⟩ = x := by
  apply F27.ext <;> dsimp [F27.mul] <;> ring
private lemma F27.mul_comm_aux (x y : F27) : F27.mul x y = F27.mul y x := by
  apply F27.ext <;> dsimp [F27.mul] <;> ring
private lemma F27.left_distrib_aux (x y z : F27) : F27.mul x (F27.add y z) = F27.add (F27.mul x y) (F27.mul x z) := by
  apply F27.ext <;> dsimp [F27.add, F27.mul] <;> ring
private lemma F27.right_distrib_aux (x y z : F27) : F27.mul (F27.add x y) z = F27.add (F27.mul x z) (F27.mul y z) := by
  apply F27.ext <;> dsimp [F27.add, F27.mul] <;> ring
private lemma F27.zero_mul_aux (x : F27) : F27.mul ⟨0, 0, 0⟩ x = ⟨0, 0, 0⟩ := by
  apply F27.ext <;> dsimp [F27.mul] <;> ring
private lemma F27.mul_zero_aux (x : F27) : F27.mul x ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by
  apply F27.ext <;> dsimp [F27.mul] <;> ring
private lemma F27.nsmul_zero_aux (x : F27) : F27.nsmul 0 x = ⟨0, 0, 0⟩ := by
  apply F27.ext <;> simp [F27.nsmul]
private lemma F27.nsmul_succ_aux (n : ℕ) (x : F27) : F27.nsmul (n + 1) x = F27.add (F27.nsmul n x) x := by
  apply F27.ext <;> dsimp [F27.nsmul, F27.add] <;> push_cast <;> ring
private lemma F27.zsmul_zero_aux (x : F27) : F27.zsmul 0 x = ⟨0, 0, 0⟩ := by
  apply F27.ext <;> simp [F27.zsmul]
private lemma F27.zsmul_succ_aux (n : ℕ) (x : F27) :
    F27.zsmul (Int.ofNat n.succ) x = F27.add (F27.zsmul (Int.ofNat n) x) x := by
  apply F27.ext <;> dsimp [F27.zsmul, F27.add] <;> push_cast <;> ring
private lemma F27.zsmul_neg_aux (n : ℕ) (x : F27) :
    F27.zsmul (Int.negSucc n) x = F27.neg (F27.zsmul (Int.ofNat (n + 1)) x) := by
  apply F27.ext <;> (dsimp [F27.zsmul, F27.neg]; rw [Int.cast_negSucc]; push_cast; ring)

private local instance : CommRing F27 where
  add := F27.add
  zero := ⟨0, 0, 0⟩
  neg := F27.neg
  sub x y := F27.add x (F27.neg y)
  nsmul := F27.nsmul
  zsmul := F27.zsmul
  mul := F27.mul
  one := ⟨1, 0, 0⟩
  add_assoc := F27.add_assoc_aux
  zero_add := F27.zero_add_aux
  add_zero := F27.add_zero_aux
  add_comm := F27.add_comm_aux
  neg_add_cancel := F27.neg_add_cancel_aux
  nsmul_zero := F27.nsmul_zero_aux
  nsmul_succ := F27.nsmul_succ_aux
  zsmul_zero' := F27.zsmul_zero_aux
  zsmul_succ' := F27.zsmul_succ_aux
  zsmul_neg' := F27.zsmul_neg_aux
  mul_assoc := F27.mul_assoc_aux
  one_mul := F27.one_mul_aux
  mul_one := F27.mul_one_aux
  mul_comm := F27.mul_comm_aux
  left_distrib := F27.left_distrib_aux
  right_distrib := F27.right_distrib_aux
  zero_mul := F27.zero_mul_aux
  mul_zero := F27.mul_zero_aux

private lemma F27.add_def (x y : F27) : x + y = F27.add x y := rfl
private lemma F27.mul_def (x y : F27) : x * y = F27.mul x y := rfl

private lemma F27.mul_inv_cancel_aux : ∀ x : F27, x ≠ 0 → F27.mul x (F27.inv x) = 1 := by
  decide

private local instance : Field F27 where
  inv := F27.inv
  inv_zero := by decide
  mul_inv_cancel := F27.mul_inv_cancel_aux
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnqsmul := _
  qsmul := _

private def emb27 : ZMod 3 →+* F27 where
  toFun c := ⟨c, 0, 0⟩
  map_one' := rfl
  map_mul' x y := by rw [F27.mul_def]; apply F27.ext <;> dsimp [F27.mul] <;> ring
  map_zero' := rfl
  map_add' x y := by rw [F27.add_def]; apply F27.ext <;> dsimp [F27.add] <;> ring

private local instance : Algebra (ZMod 3) F27 := emb27.toAlgebra

/-! ### Counterexample polynomial `f = X^7 + X + 2 ∈ (ZMod 3)[X]` -/

private noncomputable def fPoly : (ZMod 3)[X] := X ^ 7 + X + C 2

private lemma fPoly_natDegree : fPoly.natDegree = 7 := by
  unfold fPoly
  have h1 : (X + C (2 : ZMod 3)).natDegree < (X ^ 7 : (ZMod 3)[X]).natDegree := by
    have hX2 : (X + C (2 : ZMod 3)).natDegree ≤ 1 := by
      calc (X + C (2 : ZMod 3)).natDegree ≤ max (X : (ZMod 3)[X]).natDegree (C (2 : ZMod 3)).natDegree :=
            natDegree_add_le _ _
        _ ≤ 1 := by simp
    rw [natDegree_X_pow]
    omega
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

private lemma fPoly_separable : fPoly.Separable := by
  rw [Polynomial.separable_def]
  have hderiv : Polynomial.derivative fPoly = (X : (ZMod 3)[X]) ^ 6 + 1 := by
    unfold fPoly
    simp only [derivative_add, derivative_pow, derivative_X, derivative_C, mul_one, add_zero]
    have h7 : ((7 : ℕ) : ZMod 3) = 1 := by decide
    rw [h7, map_one, one_mul]
  rw [hderiv]
  refine ⟨C 2, X, ?_⟩
  unfold fPoly
  have h21 : (C (2 : ZMod 3) + 1 : (ZMod 3)[X]) = 0 := by
    rw [← map_one C, ← map_add C, show (2 : ZMod 3) + 1 = 0 by decide, map_zero]
  have h22 : (C (2 : ZMod 3) * C (2 : ZMod 3) : (ZMod 3)[X]) = 1 := by
    rw [← map_mul C, show (2 : ZMod 3) * 2 = 1 by decide, map_one]
  have hX7 : (X : (ZMod 3)[X]) * X ^ 6 = X ^ 7 := by rw [← pow_succ']
  calc C (2 : ZMod 3) * (X ^ 7 + X + C 2) + X * (X ^ 6 + 1)
      = C 2 * X ^ 7 + C 2 * X + C 2 * C 2 + (X * X ^ 6 + X * 1) := by
        simp only [mul_add]
    _ = (C 2 + 1) * X ^ 7 + (C 2 + 1) * X + C 2 * C 2 := by
        rw [hX7, mul_one, add_mul, add_mul, one_mul, one_mul]; abel
    _ = 1 := by rw [h21, h22, zero_mul, zero_mul, zero_add, zero_add]

private lemma eval_fPoly {E : Type} [Field E] [Algebra (ZMod 3) E] (x : E) :
    (fPoly.map (algebraMap (ZMod 3) E)).eval x = x ^ 7 + x + algebraMap (ZMod 3) E 2 := by
  unfold fPoly
  simp

private lemma card_F3 : Nat.card (ZMod 3) = 3 ^ 1 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma card_F9 : Nat.card F9 = (Nat.card (ZMod 3)) ^ 2 := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide

private lemma card_F27 : Nat.card F27 = (Nat.card (ZMod 3)) ^ 3 := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide

private lemma pointCount_F3 : pointCount (ZMod 3) (ZMod 3) fPoly = 4 := by
  unfold pointCount
  rw [fPoly_natDegree, if_pos rfl]
  have hcard : Nat.card {pt : ZMod 3 × ZMod 3 // pt.2 ^ 2 = (fPoly.map (algebraMap (ZMod 3) (ZMod 3))).eval pt.1} = 3 := by
    simp_rw [eval_fPoly]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  omega

private def countSq9 (v : F9) : ℕ :=
  (Finset.univ.filter (fun y : F9 => y ^ 2 = v)).card

private lemma pointCount_F9 : pointCount (ZMod 3) F9 fPoly = 10 := by
  unfold pointCount
  rw [fPoly_natDegree, if_pos rfl]
  have hcard : Nat.card {pt : F9 × F9 // pt.2 ^ 2 = (fPoly.map (algebraMap (ZMod 3) F9)).eval pt.1} = 9 := by
    simp_rw [eval_fPoly]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum : (Finset.univ.filter (fun pt : F9 × F9 =>
        pt.2 ^ 2 = pt.1 ^ 7 + pt.1 + algebraMap (ZMod 3) F9 2)).card =
        ∑ x : F9, countSq9 (x ^ 7 + x + algebraMap (ZMod 3) F9 2) := by
      unfold countSq9
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    rw [hsum]
    decide
  omega

private def countSq27 (v : F27) : ℕ :=
  (Finset.univ.filter (fun y : F27 => y ^ 2 = v)).card

private lemma pointCount_F27 : pointCount (ZMod 3) F27 fPoly = 10 := by
  unfold pointCount
  rw [fPoly_natDegree, if_pos rfl]
  have hcard : Nat.card {pt : F27 × F27 // pt.2 ^ 2 = (fPoly.map (algebraMap (ZMod 3) F27)).eval pt.1} = 9 := by
    simp_rw [eval_fPoly]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum : (Finset.univ.filter (fun pt : F27 × F27 =>
        pt.2 ^ 2 = pt.1 ^ 7 + pt.1 + algebraMap (ZMod 3) F27 2)).card =
        ∑ x : F27, countSq27 (x ^ 7 + x + algebraMap (ZMod 3) F27 2) := by
      unfold countSq27
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    rw [hsum]
    decide
  omega

/-! ### Explicit Weil roots `w_k = √3 · exp(I · (φ + 2πk) / 3)` -/

private noncomputable def phi : ℝ := Real.arccos (1 / Real.sqrt 3)

private lemma cos_phi : Real.cos phi = 1 / Real.sqrt 3 := by
  unfold phi
  apply Real.cos_arccos
  · have : (0 : ℝ) ≤ 1 / Real.sqrt 3 := by positivity
    linarith
  · rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)

private lemma sin_phi : Real.sin phi = Real.sqrt 2 / Real.sqrt 3 := by
  unfold phi
  rw [Real.sin_arccos]
  have h1 : 1 - (1 / Real.sqrt 3) ^ 2 = 2 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h1, Real.sqrt_div (by norm_num)]

private noncomputable def zeta : ℂ := Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))

private lemma zeta_cube : zeta ^ 3 = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) = (2 * Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

private lemma zeta_ne_one : zeta ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  unfold zeta at him
  rw [mul_comm Complex.I, Complex.exp_mul_I] at him
  have hcos : ((Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) +
      Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)).im = Real.sin (2 * Real.pi / 3) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  rw [hcos, Complex.one_im] at him
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hs] at him
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  linarith

private lemma zeta_sum : 1 + zeta + zeta ^ 2 = 0 := by
  have h0 : (zeta - 1) * (1 + zeta + zeta ^ 2) = 0 := by
    calc (zeta - 1) * (1 + zeta + zeta ^ 2) = zeta ^ 3 - 1 := by ring
      _ = 0 := by rw [zeta_cube, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr zeta_ne_one)

private lemma normSq_exp_I_mul_real (r : ℝ) :
    normSq (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  have := Real.cos_sq_add_sin_sq r
  linarith [sq (Real.cos r), sq (Real.sin r)]

private noncomputable def w0 : ℂ := (Real.sqrt 3 : ℂ) * Complex.exp (Complex.I * ((phi / 3 : ℝ) : ℂ))

private noncomputable def wRoots : Fin 3 → ℂ := fun i => w0 * zeta ^ i.val

private lemma wRoots_normSq (i : Fin 3) : normSq (wRoots i) = Nat.card (ZMod 3) := by
  rw [card_F3, pow_one]
  unfold wRoots w0 zeta
  rw [map_mul, map_mul, map_pow, normSq_exp_I_mul_real, normSq_exp_I_mul_real, one_pow, mul_one, mul_one]
  rw [Complex.normSq_ofReal]
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  norm_num [hsq]

private lemma w0_cube : w0 ^ 3 = 3 + 3 * (Real.sqrt 2 : ℂ) * Complex.I := by
  unfold w0
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hexp : (3 : ℕ) * (Complex.I * ((phi / 3 : ℝ) : ℂ)) = (phi : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_phi, sin_phi]
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hne3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  push_cast
  calc (Real.sqrt 3 : ℂ) ^ 3 * (1 / Real.sqrt 3 + Real.sqrt 2 / Real.sqrt 3 * Complex.I)
      = (Real.sqrt 3 : ℂ) ^ 2 * ((Real.sqrt 3 : ℂ) * (1 / Real.sqrt 3) +
          (Real.sqrt 3 : ℂ) * (Real.sqrt 2 / Real.sqrt 3) * Complex.I) := by ring
    _ = 3 + 3 * (Real.sqrt 2 : ℂ) * Complex.I := by
        rw [hsq3]
        field_simp [hne3]

private lemma wRoots_cube (i : Fin 3) : (wRoots i) ^ 3 = 3 + 3 * (Real.sqrt 2 : ℂ) * Complex.I := by
  unfold wRoots
  rw [mul_pow, ← pow_mul, mul_comm i.val 3, pow_mul, zeta_cube, one_pow, mul_one, w0_cube]

private lemma wRoots_six (i : Fin 3) : (wRoots i) ^ 6 = -9 + 18 * (Real.sqrt 2 : ℂ) * Complex.I := by
  have h6 : (wRoots i) ^ 6 = ((wRoots i) ^ 3) ^ 2 := by ring
  rw [h6, wRoots_cube i]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc (3 + 3 * (Real.sqrt 2 : ℂ) * Complex.I) ^ 2
      = 9 + 18 * (Real.sqrt 2 : ℂ) * Complex.I + 9 * ((Real.sqrt 2 : ℂ) ^ 2) * (Complex.I ^ 2) := by ring
    _ = -9 + 18 * (Real.sqrt 2 : ℂ) * Complex.I := by
        rw [hsq2, Complex.I_sq]; ring

private lemma powerSum_one : powerSum wRoots 1 = (Nat.card (ZMod 3) : ℂ) + 1 - (pointCount (ZMod 3) (ZMod 3) fPoly : ℂ) := by
  rw [card_F3, pointCount_F3]
  unfold powerSum
  rw [Fin.sum_univ_three]
  have hsum : wRoots 0 + wRoots 1 + wRoots 2 = 0 := by
    unfold wRoots
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    calc w0 + w0 * zeta + w0 * zeta ^ 2 = w0 * (1 + zeta + zeta ^ 2) := by ring
      _ = 0 := by rw [zeta_sum, mul_zero]
  have hcsum : conj (wRoots 0) + conj (wRoots 1) + conj (wRoots 2) = 0 := by
    rw [← map_add, ← map_add, hsum, map_zero]
  simp only [pow_one]
  norm_num
  linear_combination hsum + hcsum

private lemma powerSum_two : powerSum wRoots 2 = (Nat.card (ZMod 3) : ℂ) ^ 2 + 1 - (pointCount (ZMod 3) F9 fPoly : ℂ) := by
  rw [card_F3, pointCount_F9]
  unfold powerSum
  rw [Fin.sum_univ_three]
  have hsum : wRoots 0 ^ 2 + wRoots 1 ^ 2 + wRoots 2 ^ 2 = 0 := by
    unfold wRoots
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
    have h4 : zeta ^ 4 = zeta := by
      calc zeta ^ 4 = zeta ^ 3 * zeta := by ring
        _ = zeta := by rw [zeta_cube, one_mul]
    calc w0 ^ 2 + (w0 * zeta) ^ 2 + (w0 * zeta ^ 2) ^ 2
        = w0 ^ 2 * (1 + zeta ^ 2 + zeta ^ 4) := by ring
      _ = w0 ^ 2 * (1 + zeta + zeta ^ 2) := by rw [h4]; ring
      _ = 0 := by rw [zeta_sum, mul_zero]
  have hcsum : conj (wRoots 0) ^ 2 + conj (wRoots 1) ^ 2 + conj (wRoots 2) ^ 2 = 0 := by
    simp_rw [← map_pow]
    rw [← map_add, ← map_add, hsum, map_zero]
  norm_num
  linear_combination hsum + hcsum

private lemma powerSum_three : powerSum wRoots 3 = (Nat.card (ZMod 3) : ℂ) ^ 3 + 1 - (pointCount (ZMod 3) F27 fPoly : ℂ) := by
  rw [card_F3, pointCount_F27]
  unfold powerSum
  have hterm : ∀ i : Fin 3, wRoots i ^ 3 + conj (wRoots i) ^ 3 = 6 := by
    intro i
    rw [← map_pow, wRoots_cube i]
    simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_three]
  norm_num

private lemma neg_power_six (i : Fin 3) :
    ((18 : ℤ) : ℂ) = -(wRoots i ^ 6 + conj (wRoots i) ^ 6) := by
  rw [← map_pow, wRoots_six i]
  simp only [map_add, map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  norm_num
  ring

private theorem disproof_main : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := by
  intro hmain
  have hnot := hmain (ZMod 3) F9 F27 3 1 6
    (by decide) (by decide) (by decide) (by decide)
    card_F3 card_F9 card_F27
    fPoly fPoly_separable (Or.inl fPoly_natDegree)
    wRoots wRoots_normSq powerSum_one powerSum_two powerSum_three
    (fun _ => 18) (fun _ _ _ => le_rfl) neg_power_six (fun _ => ⟨6, by norm_num⟩)
  exact hnot (Or.inr ⟨rfl, rfl⟩)

end OMA.D_arxiv_2508_16885

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) :=
  OMA.D_arxiv_2508_16885.disproof_main
