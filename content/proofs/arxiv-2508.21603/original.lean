import OMAStatements.S_arxiv_2508_21603
import Mathlib.Algebra.MvPolynomial.Derivation

/- Crux. Fix the field ℚ and the parameters M = 1 and s = cL = cM = 0.
   Write v₀ for the vacuum and let C be the ℚ-linear span of the vectors
   O(n₁) ⋯ O(nⱼ) hatO(1)^(2b) v₀ for all b : ℕ, j : ℕ, and
   n₁, …, nⱼ : ℕ. For each w : Multiset ℕ let mom w be the functional
   obtained by applying the product of P(n) - 2δ(n,0) for n in w and
   evaluating the resulting dual polynomial vector at 1.
   For every v : Massive ℚ 1 0 0 0 with v ∈ Vhat ℚ 1 0 0 0 there
   exists c : Massive ℚ 1 0 0 0 with c ∈ C and
     (∀ w : Multiset ℕ, mom w c = mom w v)
   such that for every c′ : Massive ℚ 1 0 0 0 with c′ ∈ C,
     (∀ w : Multiset ℕ, mom w c′ = mom w v) → c′ = c. -/

open OMA.S_arxiv_2508_21603
open scoped BigOperators
namespace Counterexample

private def K := ℚ
private instance : Field K := inferInstanceAs (Field ℚ)
private instance : CharZero K := inferInstanceAs (CharZero ℚ)
private instance : LinearOrder K := inferInstanceAs (LinearOrder ℚ)
private instance : IsStrictOrderedRing K := inferInstanceAs (IsStrictOrderedRing ℚ)

private abbrev U := Ubms K
private abbrev V := Massive K 1 0 0 0
private noncomputable abbrev vac : V := ket K 1 0 0 0
private noncomputable abbrev g := ofGen K
private abbrev Pol := MvPolynomial ℤ K
private abbrev Dual := Module.Dual K Pol

private theorem relation {a b : FreeAlgebra K BmsGen} (h : BmsRel K a b) :
    RingQuot.mkAlgHom K (BmsRel K) a = RingQuot.mkAlgHom K (BmsRel K) b :=
  RingQuot.mkAlgHom_rel K h

private theorem gen_vac (x : BmsGen) (a : K)
    (hx : g x - algebraMap K U a ∈ massiveIdeal K 1 0 0 0) :
    g x • vac = a • vac := by
  let q := (massiveIdeal K 1 0 0 0).mkQ
  have h : q (g x - algebraMap K U a) = 0 := by
    exact Submodule.Quotient.mk_eq_zero _ |>.2 hx
  rw [map_sub, sub_eq_zero] at h
  change g x • q 1 = a • q 1
  calc
    g x • q 1 = q (g x) := by rw [← map_smul, smul_eq_mul, mul_one]
    _ = q (algebraMap K U a) := h
    _ = a • q 1 := by
      rw [← IsScalarTower.algebraMap_smul U a (q 1), ← map_smul, smul_eq_mul, mul_one]

private def chi (j : ℤ) : K := if j = 0 then 1 else 0

private theorem m_vac (j : ℤ) : g (BmsGen.M j) • vac = chi j • vac := by
  apply gen_vac
  apply Submodule.subset_span
  exact Or.inl ⟨j, rfl⟩

private noncomputable def act : U →ₐ[K] Module.End K V := Algebra.lsmul K K V

private theorem act_gen (x : BmsGen) (v : V) : act (g x) v = g x • v := rfl

private theorem central_commute (x : BmsGen)
    (hx : ∀ y, BmsRel K (FreeAlgebra.ι K x * FreeAlgebra.ι K y)
      (FreeAlgebra.ι K y * FreeAlgebra.ι K x)) (a : U) : Commute (g x) a := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (BmsRel K) a
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r (g x)).symm
  | grade1 y =>
    change g x * g y = g y * g x
    unfold g ofGen
    exact ((RingQuot.mkAlgHom K (BmsRel K)).map_mul _ _).symm.trans
      ((relation (hx y)).trans ((RingQuot.mkAlgHom K (BmsRel K)).map_mul _ _))
  | mul a b ha hb => simpa only [map_mul] using ha.mul_right hb
  | add a b ha hb => simpa only [map_add] using ha.add_right hb

private theorem central_zero (x : BmsGen)
    (hx : ∀ a : U, Commute (g x) a) (hv : g x ∈ massiveIdeal K 1 0 0 0) :
    act (g x) = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (massiveIdeal K 1 0 0 0) v
  let q := (massiveIdeal K 1 0 0 0).mkQ
  change g x • q a = 0
  rw [← map_smul, smul_eq_mul, (hx a).eq, ← smul_eq_mul, map_smul]
  have h : q (g x) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hv
  simp [h]

private theorem actCL : act (g BmsGen.CL) = 0 := by
  apply central_zero _ (central_commute _ BmsRel.CLcentral)
  apply Submodule.subset_span
  simp

private theorem actCM : act (g BmsGen.CM) = 0 := by
  apply central_zero _ (central_commute _ BmsRel.CMcentral)
  apply Submodule.subset_span
  simp

-- The dual polynomial representation supplies the vacuum functional.
private noncomputable def der (n : ℤ) : Derivation K Pol Pol :=
  MvPolynomial.mkDerivation K (fun j => ((n - j : ℤ) : K) • MvPolynomial.X (n + j))

private theorem der_X (n j : ℤ) :
    der n (MvPolynomial.X j) = ((n - j : ℤ) : K) • MvPolynomial.X (n + j) := by
  exact MvPolynomial.mkDerivation_X _ _ _

private theorem der_lie (n m : ℤ) :
    ⁅der n, der m⁆ = ((n - m : ℤ) : K) • der (m + n) := by
  apply MvPolynomial.derivation_ext
  intro j
  simp only [Derivation.commutator_apply, der_X, Derivation.map_smul, Derivation.smul_apply]
  have h1 : n + (m + j) = m + n + j := by omega
  have h2 : m + (n + j) = m + n + j := by omega
  rw [h1, h2, smul_smul, smul_smul, smul_smul, ← sub_smul]
  push_cast
  congr 1
  ring

private noncomputable def modelGen : BmsGen → Module.End K Dual
  | .L n => - (der n).toLinearMap.dualMap
  | .M n => (Algebra.lmul K Pol (MvPolynomial.X n)).dualMap
  | .CL | .CM => 0

private noncomputable def modelFree : FreeAlgebra K BmsGen →ₐ[K] Module.End K Dual :=
  FreeAlgebra.lift K modelGen

private theorem model_rel {a b : FreeAlgebra K BmsGen} (h : BmsRel K a b) :
    modelFree a = modelFree b := by
  cases h with
  | LL n m =>
    simp only [modelFree, map_mul, map_add, map_smul, FreeAlgebra.lift_ι_apply,
      modelGen, smul_zero, add_zero]
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro p
    have hh := congrArg (fun d : Derivation K Pol Pol => d p) (der_lie n m)
    simp only [Derivation.commutator_apply, Derivation.smul_apply] at hh
    have hf := congrArg (fun q : Pol => f q) hh
    simp only [map_sub, map_smul, smul_eq_mul] at hf
    simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.dualMap_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_neg, neg_neg,
      smul_eq_mul]
    change f (der m (der n p)) = f (der n (der m p)) + ((n-m : ℤ) : K) * -f (der (m+n) p)
    linarith
  | LM n m =>
    simp only [modelFree, map_mul, map_add, map_smul, FreeAlgebra.lift_ι_apply,
      modelGen, smul_zero, add_zero]
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro p
    simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.dualMap_apply,
      LinearMap.add_apply, LinearMap.smul_apply, map_neg,
      Algebra.lsmul_apply, smul_eq_mul, smul_eq_mul]
    change -f (MvPolynomial.X m * der n p) =
      -f (der n (MvPolynomial.X m * p)) + ((n-m : ℤ) : K) * f (MvPolynomial.X (m+n) * p)
    rw [(der n).leibniz, der_X, smul_eq_mul, smul_eq_mul, mul_smul_comm,
      map_add, map_smul, smul_eq_mul, mul_comm p]
    ring
  | MM n m =>
    simp only [modelFree, map_mul, FreeAlgebra.lift_ι_apply, modelGen]
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro p
    simp only [Module.End.mul_apply, LinearMap.dualMap_apply, Algebra.lmul, Algebra.lsmul_apply, smul_eq_mul]
    change f (MvPolynomial.X m * (MvPolynomial.X n * p)) =
      f (MvPolynomial.X n * (MvPolynomial.X m * p))
    rw [mul_left_comm]
  | CLcentral x =>
    simp [modelFree,modelGen]
  | CMcentral x =>
    simp [modelFree,modelGen]

private noncomputable def model : U →ₐ[K] Module.End K Dual :=
  RingQuot.liftAlgHom K ⟨modelFree, fun _ _ h => model_rel h⟩

private theorem model_gen (x : BmsGen) : model (g x) = modelGen x := by
  rw [model, g, ofGen, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact FreeAlgebra.lift_ι_apply _ _

private noncomputable def eval0 : Dual := (MvPolynomial.aeval chi).toLinearMap

private noncomputable def liftVec (a : U) : Dual := model a eval0

private theorem liftVec_add (a b : U) : liftVec (a+b) = liftVec a + liftVec b := by
  simp [liftVec]

private theorem liftVec_mul (a b : U) : liftVec (a*b) = model a (liftVec b) := by
  simp [liftVec, Module.End.mul_apply]

private theorem model_zero_der (p : Pol) : eval0 (der 0 p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a j ha =>
    rw [(der 0).leibniz, map_add, der_X]
    by_cases h : j = 0 <;> simp [eval0, chi, h, smul_eq_mul] at ha ⊢ <;> simp [ha]

private theorem lift_vec_ideal (a : U) (ha : a ∈ massiveIdeal K 1 0 0 0) :
    liftVec a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩ | hx
    · apply LinearMap.ext
      intro p
      by_cases h : j = 0 <;>
        simp [liftVec, model_gen, modelGen, eval0, chi, LinearMap.dualMap_apply, Algebra.lsmul_apply, h]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · apply LinearMap.ext
        intro p
        simpa [liftVec, model_gen, modelGen, LinearMap.dualMap_apply] using model_zero_der p
      · simp [liftVec, model_gen, modelGen]
      · simp [liftVec, model_gen, modelGen]
  | zero => simp [liftVec]
  | add x y _ _ hx hy => rw [liftVec_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, liftVec_mul, hx, map_zero]

private noncomputable def vec : V →ₗ[K] Dual :=
  ((massiveIdeal K 1 0 0 0).restrictScalars K).liftQ
    ((LinearMap.applyₗ eval0).comp model.toLinearMap)
    (fun a ha => lift_vec_ideal a ha)

private theorem vec_act (a : U) (v : V) : vec (a • v) = model a (vec v) := by
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective (massiveIdeal K 1 0 0 0) v
  change liftVec (a*b) = model a (liftVec b)
  exact liftVec_mul a b

private theorem vec_vac : vec vac = eval0 := by
  change model 1 eval0 = eval0
  simp

-- The central generators act as zero at the chosen parameters.
private abbrev E := Module.End K V

private theorem vz (a : K) : a • (0 : V) = 0 := by module
private theorem zv (v : V) : (0 : K) • v = 0 := by module
private theorem ez (a : K) : a • (0 : E) = 0 := by module
private theorem e_smul_sub (a : K) (v w : E) : a • (v-w) = a • v - a • w := by module
private theorem e_smul_smul (a b : K) (v : E) : a • (b • v) = (a*b) • v := by module

private theorem e_comm (a : K) (e : E) : Commute (a • (1 : E)) e := by
  change (a • (1 : E)) * e = e * (a • (1 : E))
  apply LinearMap.ext
  intro v
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul]


private noncomputable def L (n : ℤ) : E := act (g (BmsGen.L n))
private noncomputable def J (n : ℤ) : E := act (g (BmsGen.M n))
private noncomputable def O (n : ℤ) : E := L n - L (-n)
private noncomputable def H (n : ℤ) : E := L n + L (-n)
private noncomputable def P (n : ℤ) : E := J n + J (-n)
private noncomputable def Q (n : ℤ) : E := J n - J (-n)
private noncomputable def D (n : ℤ) : E := P n - (2 * chi n) • 1

private theorem ll (n m : ℤ) : L n * L m - L m * L n = ((n-m : ℤ) : K) • L (m+n) := by
  have h := congrArg act (relation (BmsRel.LL (k := K) n m))
  simp only [map_mul, map_add, map_smul] at h
  change L n * L m = L m * L n + ((n-m : ℤ) : K) • L (m+n) +
    _ • act (g BmsGen.CL) at h
  rw [actCL, ez, add_zero] at h
  exact sub_eq_of_eq_add' h

private theorem lj (n m : ℤ) : L n * J m - J m * L n = ((n-m : ℤ) : K) • J (m+n) := by
  have h := congrArg act (relation (BmsRel.LM (k := K) n m))
  simp only [map_mul, map_add, map_smul] at h
  change L n * J m = J m * L n + ((n-m : ℤ) : K) • J (m+n) +
    _ • act (g BmsGen.CM) at h
  rw [actCM, ez, add_zero] at h
  exact sub_eq_of_eq_add' h

private theorem jl (n m : ℤ) : J n * L m - L m * J n = ((n-m : ℤ) : K) • J (n+m) := by
  rw [← neg_sub, lj]
  have he : ((n-m : ℤ) : K) = -(↑(m-n) : K) := by push_cast; ring
  rw [he]
  module

private theorem oo (n m : ℤ) :
    O n * O m - O m * O n =
      ((n-m : ℤ) : K) • O (n+m) - ((n+m : ℤ) : K) • O (n-m) := by
  calc
    _ = (L n * L m - L m * L n) - (L n * L (-m) - L (-m) * L n) -
          (L (-n) * L m - L m * L (-n)) + (L (-n) * L (-m) - L (-m) * L (-n)) := by
      unfold O
      simp only [sub_mul, mul_sub, add_mul, mul_add]
      abel
    _ = _ := by
      rw [ll, ll, ll, ll, show -m + -n = -(n+m) by omega,
        show -m + n = n-m by omega, show m + -n = -(n-m) by omega, show m+n=n+m by omega]
      unfold O
      push_cast
      module

private theorem po (n m : ℤ) :
    P n * O m - O m * P n =
      ((n-m : ℤ) : K) • P (n+m) - ((n+m : ℤ) : K) • P (n-m) := by
  have f : -n+m=-(n-m) := by omega
  have j : n + -m=n-m := by omega
  have k : -n + -m = -(n+m) := by omega
  calc
    _ = (J n * L m - L m * J n) - (J n * L (-m) - L (-m) * J n) +
          (J (-n) * L m - L m * J (-n)) - (J (-n) * L (-m) - L (-m) * J (-n)) := by
      unfold P O
      simp only [sub_mul, mul_sub, add_mul, mul_add]
      abel
    _ = _ := by
      rw [jl, jl, jl, jl, f, j, k]
      simp only [P, Int.cast_sub, Int.cast_neg, Int.cast_add, smul_add, add_smul, sub_smul, neg_smul]
      module

private theorem ph (n m : ℤ) :
    P n * H m - H m * P n =
      ((n-m : ℤ) : K) • Q (n+m) + ((n+m : ℤ) : K) • Q (n-m) := by
  have f : -n+m=-(n-m) := by omega
  have j : n + -m=n-m := by omega
  have k : -n + -m = -(n+m) := by omega
  calc
    _ = (J n * L m - L m * J n) + (J n * L (-m) - L (-m) * J n) +
          (J (-n) * L m - L m * J (-n)) + (J (-n) * L (-m) - L (-m) * J (-n)) := by
      unfold P H
      simp only [sub_mul, mul_sub, add_mul, mul_add]
      abel
    _ = _ := by
      rw [jl, jl, jl, jl, f, j, k]
      simp only [Q, Int.cast_sub, Int.cast_neg, Int.cast_add, smul_sub, add_smul, sub_smul, neg_smul]
      module

private theorem qh (n m : ℤ) :
    Q n * H m - H m * Q n =
      ((n-m : ℤ) : K) • P (n+m) + ((n+m : ℤ) : K) • P (n-m) := by
  have f : -n+m=-(n-m) := by omega
  have j : n + -m=n-m := by omega
  have k : -n + -m = -(n+m) := by omega
  calc
    _ = (J n * L m - L m * J n) + (J n * L (-m) - L (-m) * J n) -
          (J (-n) * L m - L m * J (-n)) - (J (-n) * L (-m) - L (-m) * J (-n)) := by
      unfold Q H
      simp only [sub_mul, mul_sub, add_mul, mul_add]
      abel
    _ = _ := by
      rw [jl, jl, jl, jl, f, j, k]
      simp only [P, Int.cast_sub, Int.cast_neg, Int.cast_add, smul_add, add_smul, sub_smul, neg_smul]
      module

private theorem spec_bccaO (n : ℕ) (v : V) : O n v = bccaO K n • v := by
  simp [O, L, bccaO, act, sub_smul]

private theorem spec_bccaP (n : ℕ) (v : V) : P n v = bccaP K n • v := by
  simp [P, J, bccaP, act, add_smul]

private theorem spec_hatO (n : ℕ) (v : V) : H n v = hatO K n • v := by
  simp [H, L, hatO, act, add_smul]

private theorem O_neg (n : ℤ) : O (-n) = - O n := by simp [O, neg_sub]
private theorem O_zero : O 0 = 0 := by simp [O]
private theorem P_neg (n : ℤ) : P (-n) = P n := by simp [P, add_comm]
private theorem Q_neg (n : ℤ) : Q (-n) = - Q n := by simp [Q, neg_sub]
private theorem Q_zero : Q 0 = 0 := by simp [Q]
private theorem chi_neg (n : ℤ) : chi (-n) = chi n := by simp [chi]
private theorem D_neg (n : ℤ) : D (-n) = D n := by simp [D, P_neg, chi_neg]

private theorem j_vac (n : ℤ) : J n vac = chi n • vac := m_vac n

private theorem d_vac (n : ℤ) : D n vac = 0 := by
  simp only [D, P, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.add_apply,
    j_vac, chi_neg]
  module

private theorem q_vac (n : ℤ) : Q n vac = 0 := by
  simp [Q, j_vac, chi_neg]

private theorem dh (n m : ℤ) :
    D n * H m - H m * D n =
      ((n-m : ℤ) : K) • Q (n+m) + ((n+m : ℤ) : K) • Q (n-m) := by
  rw [← ph]
  have eq := e_comm (2 * chi n) (H m)
  simp only [D, sub_mul, mul_sub, eq.eq]
  abel

private theorem do_comm (n m : ℤ) :
    D n * O m - O m * D n =
      ((n-m : ℤ) : K) • D (n+m) - ((n+m : ℤ) : K) • D (n-m)
      - (4 * (m : K) * (chi (n-m) + chi (n+m))) • 1 := by
  have h : D n * O m - O m * D n = P n * O m - O m * P n := by
    have h' := e_comm (2 * chi n) (O m)
    simp only [D, sub_mul, mul_sub, h'.eq]
    abel
  rw [h, po]
  have ha : ((n-m : ℤ) : K) * (2 * chi (n+m)) = -4 * (m : K) * chi (n+m) := by
    by_cases h : n+m=0
    · have hn : n = -m := by omega
      simp [chi, h, hn]
      ring
    · simp [chi, h]
  have hb : ((n+m : ℤ) : K) * (2 * chi (n-m)) = 4 * (m : K) * chi (n-m) := by
    by_cases h : n-m=0
    · have hn : n = m := by omega
      simp [chi, h, hn]
      ring
    · simp [chi, h]
  unfold D
  simp only [e_smul_sub, e_smul_smul, ha, hb]
  module

private theorem V_stable : IsBCCASubmodule K 1 0 0 0 (Vhat K 1 0 0 0) := by
  let T := {N : Submodule K V | hatGens K 1 0 0 0 0 ⊆ (N : Set V) ∧ IsBCCASubmodule K 1 0 0 0 N}
  change IsBCCASubmodule K 1 0 0 0 (sInf T)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn v hv
    rw [Submodule.mem_sInf] at hv ⊢
    exact fun N hN => hN.2.1 n hn _ (hv N hN)
  · intro n v hv
    rw [Submodule.mem_sInf] at hv ⊢
    exact fun N hN => hN.2.2.1 n _ (hv N hN)
  · intro v hv
    rw [Submodule.mem_sInf] at hv ⊢
    exact fun N hN => hN.2.2.2 _ (hv N hN)

private theorem gen_mem_V {v : V} (hv : v ∈ hatGens K 1 0 0 0 0) : v ∈ Vhat K 1 0 0 0 := by
  exact Submodule.mem_sInf.mpr (fun _ hN => hN.1 hv)

-- Multiplication by a centered even variable inserts one moment index.
private noncomputable def lam : V →ₗ[K] K := (LinearMap.applyₗ (1 : Pol)).comp vec

private theorem lam_vac : lam vac = 1 := by
  change vec vac 1 = 1
  rw [vec_vac]
  simp [eval0]

private theorem lam_L (n : ℤ) (v : V) : lam (L n v) = 0 := by
  change vec (g (BmsGen.L n) • v) 1 = 0
  rw [vec_act, model_gen]
  simp [modelGen, LinearMap.dualMap_apply]

private theorem lam_O (n : ℤ) (v : V) : lam (O n v) = 0 := by
  simp [O, lam_L]

private noncomputable def testVar (n : ℕ) : Pol :=
  MvPolynomial.X (n : ℤ) + MvPolynomial.X (-(n : ℤ)) - MvPolynomial.C (2 * chi n)

private noncomputable def test (w : Multiset ℕ) : Pol := (w.map testVar).prod

private noncomputable def mom (w : Multiset ℕ) : V →ₗ[K] K :=
  (LinearMap.applyₗ (test w)).comp vec

private theorem mom_nil (v : V) : mom 0 v = lam v := rfl

private theorem mom_D (n : ℕ) (w : Multiset ℕ) (v : V) :
    mom w (D n v) = mom (n ::ₘ w) v := by
  have ht : test (n ::ₘ w) = testVar n * test w := by
    simp only [test, Multiset.map_cons, Multiset.prod_cons]
  change vec (D n v) (test w) = vec v (test (n ::ₘ w))
  rw [ht]
  unfold D
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, spec_bccaP, map_sub, vec_act]
  simp only [map_sub, map_smul, bccaP, map_add, model_gen, modelGen, LinearMap.add_apply,
    LinearMap.dualMap_apply, Algebra.lmul, Algebra.lsmul_apply, smul_eq_mul, testVar,
    sub_mul, add_mul, MvPolynomial.C_mul', LinearMap.sub_apply, LinearMap.smul_apply]
  change vec v (MvPolynomial.X (n:ℤ) * test w) + vec v (MvPolynomial.X (-(n:ℤ)) * test w) -
    (2 * chi n) * vec v (test w) = _
  rfl

private theorem mom_Do (n : ℤ) (w : Multiset ℕ) (v : V) :
    mom w (D n v) = mom (n.natAbs ::ₘ w) v := by
  cases n with
  | ofNat n => exact mom_D n w v
  | negSucc n =>
    change mom w (D (-(↑(n+1) : ℤ)) v) = _
    rw [D_neg]
    exact mom_D (n+1) w v

private noncomputable def omult (w : List ℕ) : E := (w.map (fun n => O n)).prod
private noncomputable def hp (k : ℕ) : V := (H 1 ^ k) vac

private theorem hp_zero : hp 0 = vac := rfl
private theorem hp_succ (k : ℕ) : hp (k+1) = H 1 (hp k) := by
  simp only [hp, pow_succ', Module.End.mul_apply]

-- The shifted even and odd operators lower powers of H 1 by two and one, respectively.
private noncomputable def hs (k d : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ j : ℕ, j+d ≤ k ∧ (j+d)%2 = k%2 ∧ v = hp j}

private theorem hp_mem (k d j : ℕ) (h : j+d≤k) (h' : (j+d)%2=k%2) :
    hp j ∈ hs k d := Submodule.subset_span ⟨j,h,h',rfl⟩

private theorem H_hs {v : V} {k d : ℕ} (hv : v ∈ hs k d) : H 1 v ∈ hs (k+1) d := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,hj,hj',rfl⟩ := hv
    rw [← hp_succ]
    apply hp_mem <;> omega
  | zero => simp
  | add x y _ _ hx hy => exact map_add (H 1) x y ▸ (hs _ _).add_mem hx hy
  | smul a x _ hx => exact map_smul (H 1) a x ▸ (hs _ _).smul_mem a hx

private theorem comm_app {a b c : E} (h : a*b-b*a=c) (v : V) : a (b v) = b (a v) + c v := by
  have hh := congrArg (fun t : E => t v) h
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at hh
  exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)

private theorem h_actions (k : ℕ) :
    (∀ n : ℤ, D n (hp k) ∈ hs k 2) ∧ ∀ n : ℤ, Q n (hp k) ∈ hs k 1 := by
  induction k with
  | zero => simp [hp_zero, d_vac, q_vac]
  | succ k ih =>
    constructor
    · intro n
      rw [hp_succ, comm_app (dh n 1)]
      refine (hs _ _).add_mem (H_hs (ih.1 n)) ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      have aux (r : ℤ) : Q r (hp k) ∈ hs (k+1) 2 := by
        apply (Submodule.span_le.mpr ?_ : hs k 1 ≤ hs (k+1) 2) (ih.2 r)
        rintro _ ⟨j,hj,hj',rfl⟩
        apply hp_mem <;> omega
      exact (hs _ _).add_mem ((hs _ _).smul_mem _ (aux _)) ((hs _ _).smul_mem _ (aux _))
    · intro n
      rw [hp_succ, comm_app (qh n 1)]
      refine (hs _ _).add_mem (H_hs (ih.2 n)) ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      have aux (r : ℤ) : P r (hp k) ∈ hs (k+1) 1 := by
        have eq : P r = D r + (2 * chi r) • 1 := by unfold D; abel
        rw [eq, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
        refine (hs _ _).add_mem ?_ ((hs _ _).smul_mem _ (hp_mem _ _ _ (by omega) (by omega)))
        apply (Submodule.span_le.mpr ?_ : hs k 2 ≤ hs (k+1) 1) (ih.1 r)
        rintro _ ⟨j,hj,hj',rfl⟩
        apply hp_mem <;> omega
      exact (hs _ _).add_mem ((hs _ _).smul_mem _ (aux _)) ((hs _ _).smul_mem _ (aux _))

private theorem mom_hp_bound (w : Multiset ℕ) (k : ℕ) (h : k < 2*w.card) :
    mom w (hp k) = 0 := by
  induction w using Multiset.induction_on generalizing k with
  | empty => simp at h
  | cons n w ih =>
    rw [← mom_D]
    have hz : D n (hp k) ∈ hs k 2 := (h_actions k).1 n
    generalize D (n : ℤ) (hp k) = z at hz ⊢
    induction hz using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,hj,_,rfl⟩ := hv
      apply ih
      simp only [Multiset.card_cons] at h
      omega
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul a x _ hx => simp [hx]

private theorem q1h : Q 1 * H 1 - H 1 * Q 1 = (2 : K) • P 0 := by
  convert qh 1 1 using 1 <;> norm_num <;> module

private theorem d0h : D 0 * H 1 - H 1 * D 0 = (-2 : K) • Q 1 := by
  rw [dh, show (0:ℤ)+1=1 by norm_num, show (0:ℤ)-1= -1 by norm_num, Q_neg]
  norm_num
  module

private theorem h_diag (k : ℕ) :
    (Q 1 (hp (k+1)) - (4 * (k+1 : ℕ) : K) • hp k ∈ hs (k+1) 3) ∧
    (D 0 (hp (k+2)) - (-4 * (k+2 : ℕ) * (k+1 : ℕ) : K) • hp k ∈ hs (k+2) 4) := by
  have qstep (k : ℕ) :
      Q 1 (hp (k+1)) = H 1 (Q 1 (hp k)) + (2 : K) • D 0 (hp k) + (4 : K) • hp k := by
    rw [hp_succ, comm_app q1h]
    have hc : chi 0 = 1 := by simp [chi]
    simp only [D, hc, mul_one, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply]
    module
  have dstep (k : ℕ) :
      D 0 (hp (k+1)) = H 1 (D 0 (hp k)) + (-2 : K) • Q 1 (hp k) :=
    (hp_succ k).symm ▸ comm_app d0h (hp k)
  have d1 : D 0 (hp 1) = 0 := by simp [dstep, hp_zero, d_vac, q_vac, vz]
  induction k with
  | zero =>
    have q1 : Q 1 (hp 1) = (4 : K) • vac := by simp [qstep, hp_zero, q_vac, d_vac, vz]
    constructor
    · simpa [q1, hp_zero] using (hs 1 3).zero_mem
    · have he : D 0 (hp 2) = (-8 : K) • vac := by
        rw [show (2:ℕ)=1+1 by rfl, dstep 1, d1, q1, map_zero, zero_add]
        module
      rw [he, hp_zero]
      norm_num
  | succ k ih =>
    have aux : D 0 (hp (k+1)) ∈ hs (k+2) 3 := by
      apply (Submodule.span_le.mpr ?_ : hs (k+1) 2 ≤ hs (k+2) 3) ((h_actions (k+1)).1 0)
      rintro _ ⟨j,hj,hj',rfl⟩
      apply hp_mem <;> omega
    have hq : Q 1 (hp (k+2)) - (4 * (k+2 : ℕ) : K) • hp (k+1) ∈ hs (k+2) 3 := by
      rw [qstep]
      convert (hs (k+2) 3).add_mem (H_hs ih.1) ((hs _ _).smul_mem (2 : K) aux) using 1
      push_cast
      simp only [map_sub, map_smul, ← hp_succ]
      module
    refine ⟨hq, ?_⟩
    rw [dstep]
    have hq' : Q 1 (hp (k+2)) - (4 * (k+2 : ℕ) : K) • hp (k+1) ∈ hs (k+3) 4 := by
      apply (Submodule.span_le.mpr ?_ : hs (k+2) 3 ≤ hs (k+3) 4) hq
      rintro _ ⟨j,hj,hj',rfl⟩
      apply hp_mem <;> omega
    convert (hs (k+3) 4).add_mem (H_hs ih.2) ((hs _ _).smul_mem (-2 : K) hq') using 1
    push_cast
    simp only [map_sub, map_smul, ← hp_succ]
    module

private theorem mom_hp_diag (b : ℕ) : mom (Multiset.replicate b 0) (hp (2*b)) ≠ 0 := by
  induction b with
  | zero => simpa [mom_nil, hp_zero, lam_vac]
  | succ b ih =>
    rw [Multiset.replicate_succ, ← mom_D]
    have he : 2*(b+1) = 2*b+2 := by omega
    rw [he]
    have hz : mom (Multiset.replicate b 0)
        (D 0 (hp (2*b+2)) - (-4 * (2*b+2 : ℕ) * (2*b+1 : ℕ) : K) • hp (2*b)) = 0 := by
      have hh : hs (2*b+2) 4 ≤ (mom (Multiset.replicate b 0)).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,_,rfl⟩
        apply LinearMap.mem_ker.mpr
        apply mom_hp_bound
        simp only [Multiset.card_replicate]
        omega
      exact LinearMap.mem_ker.mp (hh (h_diag (2*b)).2)
    rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul] at hz
    change mom (Multiset.replicate b 0) (D 0 (hp (2*b+2))) ≠ 0
    rw [hz]
    exact mul_ne_zero (by positivity) ih

private theorem do_nat (n m : ℕ) (hm : 0 < m) :
    D n * O m - O m * D n =
      (((n:ℤ)-m : ℤ) : K) • D ((n:ℤ)+m) -
      (((n:ℤ)+m : ℤ) : K) • D ((n:ℤ)-m) -
      (if n=m then 4 * (m:K) else 0) • 1 := by
  rw [do_comm]
  have ha : (n:ℤ)+(m:ℤ) ≠ 0 := by omega
  by_cases h : n=m
  · subst n
    simp [chi, ha]
  · have hb : (n:ℤ)-(m:ℤ) ≠ 0 := by omega
    simp [chi, ha, hb, h]

private theorem mom_O_top (m : ℕ) (hm : 0 < m) (w : Multiset ℕ) (v : V)
    (hv : ∀ u : Multiset ℕ, u.card = w.card → mom u v = 0) :
    mom w (O m v) = -4 * (m:K) * (w.count m : K) * mom (w.erase m) v := by
  induction w using Multiset.induction_on generalizing v with
  | empty => simp [mom_nil, lam_O]
  | cons n w ih =>
    rw [← mom_D, comm_app (do_nat n m hm)]
    simp only [map_add, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul,
      Module.End.one_apply, mom_Do]
    rw [hv _ (by simp), hv _ (by simp), mul_zero, mul_zero, sub_self, zero_sub]
    rw [ih (D n v) (fun u hu => by rw [mom_D]; exact hv _ (by simpa [hu]))]
    rw [mom_D]
    by_cases h : n=m
    · subst n
      rw [Multiset.erase_cons_head, Multiset.count_cons_self, if_pos rfl, Nat.cast_add, Nat.cast_one]
      by_cases hw : m ∈ w
      · rw [Multiset.cons_erase hw]
        ring
      · rw [Multiset.count_eq_zero_of_notMem hw]
        simp
    · rw [Multiset.erase_cons_tail _ h, Multiset.count_cons_of_ne (Ne.symm h), if_neg h]
      ring

-- Every vector obtained from a finite hat word has finite moment support.
private noncomputable def cent (n : ℤ) : E := J n - chi n • 1

private theorem D_cent (n : ℤ) : D n = cent n + cent (-n) := by
  simp only [D, cent, P, chi_neg]
  module

private theorem centL (r n : ℤ) :
    cent r * L n - L n * cent r =
      ((r-n : ℤ) : K) • (cent (r+n) + chi (r+n) • 1) := by
  have hc := e_comm (chi r) (L n)
  simp only [cent, sub_mul, mul_sub, hc.eq, sub_add_cancel]
  rw [show J r * L n - L n * (chi r • 1) - (L n * J r - L n * (chi r • 1)) =
    J r * L n - L n * J r by abel, jl]

private noncomputable def ann : ℕ → Submodule K V
  | 0 => ⊥
  | k+1 => ⨅ n : ℤ, (ann k).comap (cent n)

private theorem ann_succ {k : ℕ} {v : V} : v ∈ ann (k+1) ↔ ∀ n : ℤ, cent n v ∈ ann k := by
  simp [ann]

private theorem ann_raise (k : ℕ) : ann k ≤ ann (k+1) := by
  induction k with
  | zero => exact bot_le
  | succ k ih => exact fun v hv => ann_succ.mpr (fun r => ih (ann_succ.mp hv r))

private theorem L_ann (n : ℤ) (k : ℕ) {v : V} (hv : v ∈ ann k) : L n v ∈ ann (k+1) := by
  induction k generalizing v with
  | zero =>
    have hv' : v = 0 := by simpa [ann] using hv
    simp [hv']
  | succ k ih =>
    apply ann_succ.mpr
    intro r
    rw [comm_app (centL r n)]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply]
    exact (ann (k+1)).add_mem (ih (ann_succ.mp hv r))
      ((ann (k+1)).smul_mem _ ((ann (k+1)).add_mem (ann_raise k (ann_succ.mp hv (r+n)))
        ((ann (k+1)).smul_mem _ hv)))

private def bounded (v : V) : Prop :=
  (∃ k : ℕ, v ∈ ann k) ∧ ∃ N : ℕ, ∀ r : ℤ, N < r.natAbs → cent r v = 0

private theorem bounded_vac : bounded vac := by
  have hc (r : ℤ) : cent r vac = 0 := by simp [cent,j_vac]
  exact ⟨⟨1, ann_succ.mpr (fun r => by simp [hc r, ann])⟩, ⟨0, fun r _ => hc r⟩⟩

private theorem bounded_add {v w : V} (hv : bounded v) (hw : bounded w) : bounded (v+w) := by
  obtain ⟨⟨k,hk⟩,N,hN⟩ := hv
  obtain ⟨⟨l,hl⟩,M,hM⟩ := hw
  have hm : Monotone ann := monotone_nat_of_le_succ ann_raise
  exact ⟨⟨max k l, (ann _).add_mem (hm (le_max_left _ _) hk) (hm (le_max_right _ _) hl)⟩,
    ⟨max N M, fun r hr => by rw [map_add, hN _ (by omega), hM _ (by omega), add_zero]⟩⟩

private theorem bounded_smul (a : K) {v : V} (hv : bounded v) : bounded (a • v) := by
  obtain ⟨⟨k,hk⟩,N,hN⟩ := hv
  exact ⟨⟨k, (ann k).smul_mem _ hk⟩, ⟨N, fun r hr => by rw [map_smul, hN _ hr, vz]⟩⟩

private theorem bounded_L (n : ℤ) {v : V} (hv : bounded v) : bounded (L n v) := by
  obtain ⟨⟨k,hk⟩,N,hN⟩ := hv
  refine ⟨⟨k+1, L_ann n k hk⟩, ⟨N+n.natAbs, ?_⟩⟩
  intro r hr
  have htri := Int.natAbs_add_le (r+n) (-n)
  rw [add_neg_cancel_right, Int.natAbs_neg] at htri
  have hbig : N < (r+n).natAbs := by omega
  have hne : r+n ≠ 0 := by intro h; simp [h] at hbig
  rw [comm_app (centL r n)]
  simp [hN _ (by omega : N < r.natAbs), hN _ hbig, chi, hne, zv, vz]

private theorem bounded_H (n : ℤ) {v : V} (hv : bounded v) : bounded (H n v) := by
  exact bounded_add (bounded_L n hv) (bounded_L (-n) hv)

private theorem fin_mom (v : V) (hv : bounded v) : {w : Multiset ℕ | mom w v ≠ 0}.Finite := by
  obtain ⟨⟨k,hk⟩,N,hN⟩ := hv
  have hcard : ∀ w : Multiset ℕ, k ≤ w.card → mom w v = 0 := by
    clear hN
    intro w
    induction w using Multiset.induction_on generalizing k v with
    | empty =>
      intro h
      have : k = 0 := by simpa using h
      subst k
      simp [ann] at hk
      simp [hk]
    | cons n w ih =>
      intro h
      cases k with
      | zero =>
        simp [ann] at hk
        simp [hk]
      | succ k =>
        rw [← mom_D]
        apply ih (k := k) (v := D n v)
        · rw [D_cent, LinearMap.add_apply]
          exact (ann k).add_mem (ann_succ.mp hk n) (ann_succ.mp hk (-(n:ℤ)))
        · simpa using h
  have hind (w : Multiset ℕ) (n : ℕ) (hn : n ∈ w) (h : N<n) : mom w v = 0 := by
    rw [← Multiset.cons_erase hn, ← mom_D, D_cent, LinearMap.add_apply]
    simp [hN (n:ℤ) (by simpa using h), hN (-(n:ℤ)) (by simpa using h)]
  let cap : Multiset ℕ := ∑ n ∈ Finset.range (N+1), Multiset.replicate k n
  apply (Set.finite_Iic cap).subset
  intro w hw
  change w ≤ cap
  rw [Multiset.le_iff_count]
  intro n
  by_cases h : n ∈ w
  · have hN' : n ∈ Finset.range (N+1) := by
      apply Finset.mem_range.mpr
      by_contra! hh
      exact hw (hind _ _ h (by omega))
    have hrep : Multiset.replicate k n ≤ cap := Finset.single_le_sum (fun _ _ => Multiset.zero_le _) hN'
    have hcnt := Multiset.le_iff_count.mp hrep n
    rw [Multiset.count_replicate_self] at hcnt
    have hk' : w.card < k := by by_contra! hh; exact hw (hcard _ hh)
    exact (Multiset.count_le_card _ _).trans ((Nat.le_of_lt hk').trans hcnt)
  · simp [Multiset.count_eq_zero_of_notMem h]

-- The moments of the ordered O words and even H 1 powers are triangular.
private noncomputable def cword (l : List ℕ) (b : ℕ) : V := omult l (hp (2*b))

private theorem cword_cons (n : ℕ) (l : List ℕ) (b : ℕ) :
    cword (n::l) b = O n (cword l b) := rfl

private theorem cword_bound (l : List ℕ) (b : ℕ) (w : Multiset ℕ)
    (h : l.length+b < w.card) : mom w (cword l b) = 0 := by
  induction l generalizing w with
  | nil => exact mom_hp_bound w (2*b) (by simp at h; omega)
  | cons n l ih =>
    rw [cword_cons]
    by_cases hn : n=0
    · subst n
      simp [O_zero]
    · rw [mom_O_top n (Nat.pos_of_ne_zero hn) w _ (fun u hu => ih u (by simp at h; omega))]
      by_cases hw : n ∈ w
      · rw [ih _ (by have := Multiset.card_erase_add_one hw; simp at h; omega), mul_zero]
      · simp [Multiset.count_eq_zero_of_notMem hw]

private theorem cword_top (l : List ℕ) (b : ℕ) (w : Multiset ℕ)
    (hl : ∀ n ∈ l, 0<n) (h : w.card = l.length+b) (h0 : b ≤ w.count 0) :
    mom w (cword l b) ≠ 0 ↔ w = (l : Multiset ℕ) + Multiset.replicate b 0 := by
  induction l generalizing w with
  | nil =>
    have hb : w.card = b := by simpa using h
    have hw : w = Multiset.replicate b 0 := by
      rw [← hb, Multiset.eq_replicate_card]
      have h' : w.count 0 = w.card := le_antisymm (Multiset.count_le_card _ _) (hb ▸ h0)
      exact fun n hn => ((Multiset.count_eq_card.mp h') n hn).symm
    subst w
    simpa [cword, omult] using mom_hp_diag b
  | cons n l ih =>
    have hn : 0<n := hl n (by simp)
    have hn0 : n≠0 := by omega
    rw [cword_cons, mom_O_top n hn w _ (fun u hu => cword_bound l b u (by simp at h; omega))]
    by_cases hw : n ∈ w
    · have hc : w.count n ≠ 0 := by exact Nat.ne_of_gt (Multiset.count_pos.mpr hw)
      have h0' : (w.erase n).count 0 = w.count 0 := by
        rw [← Multiset.count_cons_of_ne (Ne.symm hn0), Multiset.cons_erase hw]
      have hnK : (n : K) ≠ 0 := by exact_mod_cast hn0
      have hcoef : -4 * (n:K) * (w.count n : K) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) hnK) (by exact_mod_cast hc)
      rw [show ((-4 * (n:K) * (w.count n : K)) * mom (w.erase n) (cword l b) ≠ 0) ↔
          mom (w.erase n) (cword l b) ≠ 0 from
        ⟨fun h hz => h (by rw [hz, mul_zero]), mul_ne_zero hcoef⟩,
        ih (w.erase n) (fun m hm => hl m (by simp [hm]))
          (by have := Multiset.card_erase_add_one hw; simp at h; omega) (h0' ▸ h0)]
      constructor
      · intro he
        rw [← Multiset.cons_erase hw, he]
        rfl
      · intro he
        rw [he]
        change ((n ::ₘ (l : Multiset ℕ)) + Multiset.replicate b 0).erase n = _
        rw [Multiset.cons_add, Multiset.erase_cons_head]
    · rw [Multiset.count_eq_zero_of_notMem hw]
      simp only [Nat.cast_zero, mul_zero, zero_mul, ne_eq, not_true_eq_false, false_iff]
      intro he
      exact hw (he.symm ▸ (by simp : n ∈ ((n::l : List ℕ) : Multiset ℕ) + Multiset.replicate b 0))

private def posList (w : Multiset ℕ) : List ℕ := (w.filter (fun n => n ≠ 0)).sort (· ≤ ·)

private theorem coe_posList (w : Multiset ℕ) : (posList w : Multiset ℕ) = w.filter (fun n => n ≠ 0) :=
  Multiset.sort_eq _ _

private theorem posList_pos (w : Multiset ℕ) (n : ℕ) (hn : n ∈ posList w) : 0<n := by
  have hm : n ∈ (posList w : Multiset ℕ) := hn
  rw [coe_posList, Multiset.mem_filter] at hm
  omega

private theorem merge_posList (w : Multiset ℕ) :
    (posList w : Multiset ℕ) + Multiset.replicate (w.count 0) 0 = w := by
  rw [coe_posList, ← Multiset.filter_eq' w 0]
  simpa only [not_not] using (Multiset.filter_add_not (p := fun n : ℕ => n ≠ 0) w)

private noncomputable def cg (w : Multiset ℕ) : V := cword (posList w) (w.count 0)

private noncomputable def C : Submodule K V := Submodule.span K (Set.range cg)

private theorem cg_mem (w : Multiset ℕ) : cg w ∈ C := Submodule.subset_span ⟨w,rfl⟩

private def rank (w : Multiset ℕ) : ℕ := w.card * w.card + w.count 0

private theorem rank_ge {w u : Multiset ℕ} (h : rank u ≤ rank w) :
    u.card < w.card ∨ u.card = w.card ∧ u.count 0 ≤ w.count 0 := by
  have a := Multiset.count_le_card 0 w
  have b := Multiset.count_le_card 0 u
  unfold rank at h
  rcases lt_trichotomy u.card w.card with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', by rw [h'] at h; omega⟩
  · have hsq : (w.card+1)*(w.card+1) ≤ u.card*u.card :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hsq
    omega

private theorem cg_tri {w u : Multiset ℕ} (h : rank u ≤ rank w) :
    mom w (cg u) ≠ 0 ↔ w = u := by
  have hu : (posList u).length + u.count 0 = u.card := by
    simpa using congrArg Multiset.card (merge_posList u)
  rcases rank_ge h with hh | ⟨hh,h0⟩
  · rw [cg, cword_bound _ _ _ (by omega)]
    simp only [ne_eq, not_true_eq_false, false_iff]
    intro e
    subst w
    exact (Nat.lt_irrefl _) hh
  · rw [cg, cword_top _ _ _ (posList_pos u) (by omega) h0, merge_posList]

private theorem O_signed (r : ℤ) : O r = (if r < 0 then (-1 : K) else 1) • O r.natAbs := by
  cases r with
  | ofNat n =>
    change O (↑n : ℤ) = (if (↑n : ℤ) < 0 then (-1 : K) else 1) • O (↑n : ℤ)
    rw [if_neg (by omega : ¬ (↑n : ℤ) < 0)]
    module
  | negSucc n =>
    rw [if_pos (by omega : (Int.negSucc n : ℤ) < 0)]
    change O (-(↑(n+1) : ℤ)) = (-1 : K) • O (↑(n+1) : ℤ)
    rw [O_neg]
    module

private theorem cword_pref (p l : List ℕ) (b : ℕ) :
    cword (p++l) b = omult p (cword l b) := by
  simp [cword, omult, Module.End.mul_apply]

private theorem cword_perm (b : ℕ) {a t : List ℕ} (h : a.Perm t) (p : List ℕ)
    (hb : ∀ l : List ℕ, l.length < p.length+a.length → cword l b ∈ C) :
    cword (p++a) b - cword (p++t) b ∈ C := by
  induction h generalizing p with
  | nil => simp
  | cons n h ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (p++[n]) (fun l hl => hb l (by simp at hl ⊢; omega))
  | swap n m u =>
    simp only [cword_pref, cword_cons, ← map_sub]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← LinearMap.sub_apply, oo]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
    refine C.sub_mem (C.smul_mem _ ?_) (C.smul_mem _ ?_)
    all_goals
      rw [O_signed, LinearMap.smul_apply, map_smul, ← cword_cons, ← cword_pref]
      exact C.smul_mem _ (hb _ (by simp))
  | trans h1 h2 ih1 ih2 =>
    have ee := h1.length_eq
    have ha := ih1 p hb
    have hb' := ih2 p (fun l hl => hb l (by omega))
    simpa only [sub_add_sub_cancel] using C.add_mem ha hb'

private theorem cword_mem (l : List ℕ) (b : ℕ) : cword l b ∈ C := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | h d ih =>
    by_cases h0 : 0 ∈ l
    · obtain ⟨p,t,hl⟩ := List.append_of_mem h0
      rw [hl, cword_pref, cword_cons, Int.natCast_zero, O_zero]
      simp
    · let w : Multiset ℕ := (l : Multiset ℕ) + Multiset.replicate b 0
      have h0' : 0 ∉ (l : Multiset ℕ) := h0
      have hw : w.count 0 = b := by
        dsimp [w]
        rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem h0', zero_add]
        simp
      have hperm : l.Perm (posList w) := by
        apply Multiset.coe_eq_coe.mp
        have he : (posList w : Multiset ℕ) + Multiset.replicate b 0 =
            (l : Multiset ℕ) + Multiset.replicate b 0 := by simpa [w, hw] using merge_posList w
        exact (add_right_cancel he).symm
      have hd := cword_perm b hperm [] (fun t ht => ih t.length (by simpa [← h] using ht) t rfl)
      have hc := cg_mem w
      change cword (posList w) (w.count 0) ∈ C at hc
      rw [hw] at hc
      simpa using C.add_mem hd hc

private noncomputable def Kern : Submodule K V := ⨅ w : Multiset ℕ, (mom w).ker

private theorem mem_Kern (v : V) : v ∈ Kern ↔ ∀ w, mom w v = 0 := by
  simp [Kern, Submodule.mem_iInf]

private theorem Kern_stable : IsBCCASubmodule K 1 0 0 0 Kern := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn v hv
    rw [← spec_bccaO, mem_Kern]
    intro w
    have h := (mem_Kern _).mp hv
    rw [mom_O_top n hn w v (fun t _ => h t), h, mul_zero]
  · intro n v hv
    rw [← spec_bccaP, mem_Kern]
    have e : P n v = D n v + (2 * chi n) • v := by simp [D]
    intro w
    rw [e, map_add, mom_D, (mem_Kern _).mp hv, map_smul, (mem_Kern _).mp hv]
    simp
  · intro v hv
    rw [← act_gen, actCM, LinearMap.zero_apply]
    exact Kern.zero_mem

private theorem cword_O (n : ℕ) (v : V) (hv : v ∈ C) : O n v ∈ C := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    exact cword_mem (n :: posList w) (w.count 0)
  | zero => simpa using C.zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using C.add_mem hx hy
  | smul a x _ hx => simpa only [map_smul] using C.smul_mem a hx

private theorem cword_P (l : List ℕ) (b : ℕ) : ∀ n : ℤ, P n (cword l b) ∈ C := by
  induction l with
  | nil =>
    intro n
    change P n (hp (2*b)) ∈ C
    have h : hs (2*b) 2 ≤ C := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,hj',rfl⟩
      have e : j = 2*(j/2) := by omega
      rw [e]
      exact cword_mem [] (j/2)
    have eq : P n (hp (2*b)) = D n (hp (2*b)) + (2*chi n) • hp (2*b) := by simp [D]
    rw [eq]
    exact C.add_mem (h ((h_actions _).1 n)) (C.smul_mem _ (cword_mem [] b))
  | cons m l ih =>
    intro n
    rw [cword_cons, comm_app (po n m)]
    refine C.add_mem (cword_O m _ (ih n)) ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply]
    exact C.sub_mem (C.smul_mem _ (ih _)) (C.smul_mem _ (ih _))

private theorem C_stable : IsBCCASubmodule K 1 0 0 0 C := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _ v hv
    rw [← spec_bccaO]
    exact cword_O n v hv
  · intro n v hv
    rw [← spec_bccaP]
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,rfl⟩ := hv
      exact cword_P _ _ _
    | zero => simpa using C.zero_mem
    | add x y _ _ hx hy => simpa only [map_add] using C.add_mem hx hy
    | smul a x _ hx => simpa only [map_smul] using C.smul_mem a hx
  · intro v hv
    rw [← act_gen, actCM, LinearMap.zero_apply]
    exact C.zero_mem

private theorem hat_act (n : ℕ) : act (hatO K n) = H n := by
  apply LinearMap.ext
  intro v
  exact (spec_hatO n v).symm

private theorem hat_one (n e : ℕ) (v : V) : hatO K n ^ e • v = (H n ^ e) v := by
  change act (hatO K n ^ e) v = _
  rw [map_pow, hat_act]

private theorem hp_V (b : ℕ) : hp (2*b) ∈ Vhat K 1 0 0 0 := by
  apply gen_mem_V
  refine ⟨[(1,2*b)], ?_, ?_, ?_⟩
  · simp [IsOrderedHatList]
  · simp
  · simp [hatWord, hat_one, hp]

private theorem cword_V (l : List ℕ) (b : ℕ) : cword l b ∈ Vhat K 1 0 0 0 := by
  induction l with
  | nil => exact hp_V b
  | cons n l ih =>
    rw [cword_cons]
    by_cases hn : n = 0
    · subst n
      rw [Int.natCast_zero, O_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · rw [spec_bccaO]
      exact V_stable.1 n (by omega) _ ih

private theorem C_le_V : C ≤ Vhat K 1 0 0 0 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact cword_V _ _

private theorem bounded_sub {v w : V} (hv : bounded v) (hw : bounded w) : bounded (v-w) := by
  have he : v-w = v + (-1 : K) • w := by module
  rw [he]
  exact bounded_add hv (bounded_smul (-1 : K) hw)

private theorem bounded_Pow (n e : ℕ) {v : V} (hv : bounded v) : bounded ((H n ^ e) v) := by
  induction e with
  | zero => simpa using hv
  | succ e ih => simpa only [pow_succ', Module.End.mul_apply] using bounded_H n ih

private theorem bounded_hat (l : List (ℕ × ℕ)) : bounded (hatWord K l • vac) := by
  induction l with
  | nil => simpa [hatWord] using bounded_vac
  | cons p l ih =>
    change bounded ((hatO K p.1 ^ p.2 * hatWord K l) • vac)
    rw [mul_smul, hat_one]
    exact bounded_Pow _ _ ih

private theorem bounded_cword (l : List ℕ) (b : ℕ) : bounded (cword l b) := by
  induction l with
  | nil => exact bounded_Pow 1 (2*b) bounded_vac
  | cons n l ih =>
    rw [cword_cons]
    exact bounded_sub (bounded_L n ih) (bounded_L (-(n : ℤ)) ih)

private theorem bounded_cg (w : Multiset ℕ) : bounded (cg w) := bounded_cword _ _

private theorem bounded_sum {α : Type} (s : Finset α) (f : α → V)
    (h : ∀ x ∈ s, bounded (f x)) : bounded (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [zv] using bounded_smul (0 : K) bounded_vac
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact bounded_add (h _ (Finset.mem_insert_self _ _)) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

-- The triangular moments detect any nonzero linear combination in C.
private theorem C_disjoint : C ⊓ Kern = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro v hv
  obtain ⟨hv,hk⟩ := hv
  obtain ⟨a,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (show v ∈ Submodule.span K (Set.range cg) from hv)
  by_cases hne : a.support.Nonempty
  · obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image a.support rank hne
    have hz := (mem_Kern _).mp hk u
    simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul] at hz
    rw [Finset.sum_eq_single_of_mem u hu] at hz
    · exact False.elim ((mul_ne_zero (Finsupp.mem_support_iff.mp hu) ((cg_tri le_rfl).2 rfl)) hz)
    · intro w hw hwu
      have hzero : mom u (cg w) = 0 := by
        by_contra hn
        exact hwu (((cg_tri (hmax w hw)).mp hn).symm)
      simp [hzero]
  · have hh := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [Finsupp.sum, hh]

-- Subtract the contribution at each maximal rank to obtain a vector in the kernel.
private theorem bounded_split (v : V) (hv : bounded v) : v ∈ C ⊔ Kern := by
  classical
  have aux : ∀ n (v : V), bounded v → (∀ w, n ≤ rank w → mom w v = 0) → v ∈ C ⊔ Kern := by
    intro n
    induction n with
    | zero =>
      intro v hv h
      exact Submodule.mem_sup_right ((mem_Kern _).mpr (fun w => h w (Nat.zero_le _)))
    | succ n ih =>
      intro v hv h
      let s := (fin_mom v hv).toFinset.filter (fun w => rank w = n)
      let a := fun w => mom w v / mom w (cg w)
      let c := ∑ w ∈ s, a w • cg w
      have hc : c ∈ C := Submodule.sum_mem _ (fun w _ => C.smul_mem _ (cg_mem w))
      have hcb : bounded c := bounded_sum _ _ (fun w _ => bounded_smul _ (bounded_cg w))
      have hvc : v-c ∈ C ⊔ Kern := by
        apply ih _ (bounded_sub hv hcb)
        intro w hw
        rw [map_sub, sub_eq_zero]
        simp only [c, map_sum, map_smul, smul_eq_mul]
        have off (u : Multiset ℕ) (hu : u ∈ s) (hne : u ≠ w) : a u * mom w (cg u) = 0 := by
          have hr : rank u = n := (Finset.mem_filter.mp hu).2
          have hz : mom w (cg u) = 0 := by
            by_contra hn
            exact hne (((cg_tri (by omega : rank u ≤ rank w)).mp hn).symm)
          simp [hz]
        by_cases hws : w ∈ s
        · rw [Finset.sum_eq_single_of_mem w hws off]
          exact (div_mul_cancel₀ _ ((cg_tri le_rfl).2 rfl)).symm
        · rw [Finset.sum_eq_zero (fun u hu => off u hu (by rintro rfl; exact hws hu))]
          by_contra hn
          have hr : rank w = n := by
            by_contra he
            exact hn (h w (by omega))
          exact hws (Finset.mem_filter.mpr ⟨(fin_mom v hv).mem_toFinset.mpr hn,hr⟩)
      simpa using (C ⊔ Kern).add_mem hvc (Submodule.mem_sup_left hc)
  let s := (fin_mom v hv).toFinset
  apply aux (s.sup rank+1) v hv
  intro w hw
  by_contra hn
  have hs : w ∈ s := (fin_mom v hv).mem_toFinset.mpr hn
  have hr : rank w ≤ s.sup rank := Finset.le_sup hs
  omega

private theorem V_le_sup : Vhat K 1 0 0 0 ≤ C ⊔ Kern := by
  apply sInf_le
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w,_,_,rfl⟩
    exact bounded_split _ (bounded_hat w)
  · refine ⟨?_, ?_, ?_⟩
    · intro n hn v hv
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
      rw [← spec_bccaO, map_add, spec_bccaO, spec_bccaO]
      exact Submodule.mem_sup.mpr ⟨_,C_stable.1 n hn a ha,_,Kern_stable.1 n hn b hb,rfl⟩
    · intro n v hv
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
      rw [← spec_bccaP, map_add, spec_bccaP, spec_bccaP]
      exact Submodule.mem_sup.mpr ⟨_,C_stable.2.1 n a ha,_,Kern_stable.2.1 n b hb,rfl⟩
    · intro v hv
      rw [← act_gen, actCM, LinearMap.zero_apply]
      exact Submodule.zero_mem _

private noncomputable def B : Submodule K V := Kern ⊓ Vhat K 1 0 0 0

private theorem B_stable : IsBCCASubmodule K 1 0 0 0 B :=
  ⟨fun n hn v hv => ⟨Kern_stable.1 n hn v hv.1,V_stable.1 n hn v hv.2⟩,
    fun n v hv => ⟨Kern_stable.2.1 n v hv.1,V_stable.2.1 n v hv.2⟩,
    fun v hv => ⟨Kern_stable.2.2 v hv.1,V_stable.2.2 v hv.2⟩⟩

private theorem C_sup_B : C ⊔ B = Vhat K 1 0 0 0 := by
  apply le_antisymm (sup_le C_le_V inf_le_right)
  intro v hv
  obtain ⟨c,hc,b,hb,he⟩ := Submodule.mem_sup.mp (V_le_sup hv)
  have hb' : b ∈ Vhat K 1 0 0 0 := by
    have eq : b = v-c := by rw [← he]; abel
    rw [eq]
    exact Submodule.sub_mem _ hv (C_le_V hc)
  exact Submodule.mem_sup.mpr ⟨c,hc,b,⟨hb,hb'⟩,he⟩

private theorem C_inf_B : C ⊓ B = ⊥ := by
  apply le_antisymm _ bot_le
  rw [← C_disjoint]
  exact inf_le_inf_left _ inf_le_left

private theorem C_ne_bot : C ≠ ⊥ := by
  intro h
  have hv : vac ∈ C := cword_mem [] 0
  rw [h, Submodule.mem_bot] at hv
  have hh := lam_vac
  rw [hv,map_zero] at hh
  exact zero_ne_one hh

private theorem P_vac (r : ℤ) : P r vac = (2 * chi r) • vac := by
  have h := d_vac r
  simpa only [D, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] using h

private theorem qHv (r m : ℤ) : Q r (H m vac) =
    (((r-m : ℤ) : K)*(2*chi (r+m)) + ((r+m : ℤ) : K)*(2*chi (r-m))) • vac := by
  rw [comm_app (qh r m), q_vac, map_zero, zero_add]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, P_vac]
  module

private theorem dHv (r m : ℤ) : D r (H m vac) = 0 := by
  rw [comm_app (dh r m), d_vac, map_zero]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, q_vac, vz, add_zero]

private theorem dOv (n m : ℕ) (hm : 0 < m) : D n (O m vac) =
    (if n=m then (-4 : K) * (m : K) else 0) • vac := by
  rw [comm_app (do_nat n m hm), d_vac, map_zero, zero_add]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, d_vac, vz,
    sub_zero, zero_sub]
  split_ifs <;> module

-- A corrected mixed hat word gives a nonzero vector in the complement.
private noncomputable def x : V := H 2 (H 1 vac)

private noncomputable def y : V := x - (3 : K) • O 1 vac + (5/3 : K) • O 3 vac

private theorem x_V : x ∈ Vhat K 1 0 0 0 := by
  apply gen_mem_V
  refine ⟨[(2,1),(1,1)], ?_, rfl, ?_⟩
  · norm_num [IsOrderedHatList, List.pairwise_cons]
  · change x = (hatO K 2 ^ 1 * (hatO K 1 ^ 1 * 1)) • vac
    simp only [pow_one, mul_one, mul_smul, ← spec_hatO]
    rfl

private theorem y_V : y ∈ Vhat K 1 0 0 0 := by
  have hv : vac ∈ Vhat K 1 0 0 0 := hp_V 0
  have ho (n : ℕ) (hn : 1 ≤ n) : O n vac ∈ Vhat K 1 0 0 0 := by
    rw [spec_bccaO]
    exact V_stable.1 _ hn _ hv
  exact Submodule.add_mem _ (Submodule.sub_mem _ x_V (Submodule.smul_mem _ _ (ho 1 (by decide))))
    (Submodule.smul_mem _ _ (ho 3 (by decide)))

private theorem dx (n : ℕ) : D n x =
    (if n=1 then (-12 : K) else if n=3 then 20 else 0) • vac := by
  unfold x
  rw [comm_app (dh n 2), dHv, map_zero, zero_add]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, qHv, smul_smul, ← add_smul]
  have h₁ : (n:ℤ) + 2 + 1 ≠ 0 := by omega
  have h₂ : (n:ℤ) + 2 - 1 ≠ 0 := by omega
  have h₃ : (n:ℤ) - 2 + 1 = 0 ↔ n=1 := by omega
  have h₄ : (n:ℤ) - 2 - 1 = 0 ↔ n=3 := by omega
  simp only [chi, if_neg h₁, if_neg h₂, h₃, h₄]
  by_cases e : n=1
  · subst n
    norm_num <;> module
  by_cases e' : n=3
  · subst n
    norm_num <;> module
  · simp [e,e',zv,vz]

private theorem dy (n : ℕ) : D n y = 0 := by
  have h₁ : D n (O 1 vac) = (if n = 1 then (-4 : K) else 0) • vac := by
    have h := dOv n 1 (by decide)
    change D n (O 1 vac) = (if n = 1 then (-4 : K) * 1 else 0) • vac at h
    simpa only [mul_one] using h
  have h₃ : D n (O 3 vac) = (if n = 3 then (-12 : K) else 0) • vac := by
    have h := dOv n 3 (by decide)
    change D n (O 3 vac) = (if n = 3 then (-4 : K) * 3 else 0) • vac at h
    simpa only [show (-4 : K) * 3 = -12 by norm_num] using h
  simp only [y, map_add, map_sub, map_smul, dx, h₁, h₃]
  by_cases e : n=1
  · subst n
    norm_num
    module
  by_cases e' : n=3
  · subst n
    norm_num
    module
  · simp [e,e',zv,vz]

private theorem y_Kern : y ∈ Kern := by
  apply (mem_Kern _).mpr
  intro w
  cases w using Multiset.induction_on with
  | empty => simp [mom_nil, y, x, lam_O, H, lam_L]
  | cons n w => rw [← mom_D, dy, map_zero]

private theorem qo (n m : ℤ) :
    Q n * O m - O m * Q n =
    ((n-m : ℤ) : K) • Q (n+m) - ((n+m : ℤ) : K) • Q (n-m) := by
  have f : -n+m=-(n-m) := by omega
  have j : n + -m=n-m := by omega
  have k : -n + -m = -(n+m) := by omega
  calc
    _ = (J n * L m - L m * J n) - (J n * L (-m) - L (-m) * J n) -
          (J (-n) * L m - L m * J (-n)) + (J (-n) * L (-m) - L (-m) * J (-n)) := by
      unfold Q O
      simp only [sub_mul, mul_sub]
      abel
    _ = _ := by
      rw [jl, jl, jl, jl, f, j, k]
      simp only [Q, Int.cast_sub, Int.cast_neg, Int.cast_add, smul_sub, add_smul, sub_smul, neg_smul]
      module

private theorem qOv (n m : ℤ) : Q n (O m vac) = 0 := by
  rw [comm_app (qo n m), q_vac, map_zero]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, q_vac, vz, sub_zero, add_zero]

private theorem Qy : Q 2 (Q 1 y) = (32 : K) • vac := by
  have hx : Q 1 x = (4 : K) • H 2 vac := by
    unfold x
    rw [comm_app (qh 1 2), qHv]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_smul]
    have hv (r : ℤ) : P r (H 1 vac) = (2 * chi r) • H 1 vac := by
      simpa only [D, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
        using dHv r 1
    rw [hv, hv]
    norm_num [chi] <;> module
  simp only [y, map_sub, map_add, map_smul, qOv, vz, sub_zero, add_zero, hx, qHv, smul_smul]
  norm_num [chi] <;> module

private theorem B_ne_bot : B ≠ ⊥ := by
  intro h
  have hv : y ∈ B := ⟨y_Kern,y_V⟩
  rw [h, Submodule.mem_bot] at hv
  have hh := congrArg lam Qy
  rw [hv, map_zero, map_zero, map_zero, map_smul, lam_vac] at hh
  norm_num at hh

theorem not_indec : ¬ IsIndecomposable K 1 0 0 0 (Vhat K 1 0 0 0) := by
  intro h
  exact (h.2 C B C_stable B_stable C_sup_B C_inf_B).elim C_ne_bot B_ne_bot

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_21603.main) := by
  intro h
  exact Counterexample.not_indec (h _ 1 0 0 0 (by intro n hn; norm_num)).1
