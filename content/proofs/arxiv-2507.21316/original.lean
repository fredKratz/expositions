import OMAStatements.S_arxiv_2507_21316
import Mathlib

namespace OMA.P_arxiv_2507_21316

open OMA.S_arxiv_2507_21316 Quaternion

/-! ## Monoid homomorphisms out of `G` from the defining relations -/

theorem pow_mod_three {M : Type*} [Monoid M] {p : M} (hp : p ^ 3 = 1) (n : ℕ) :
    p ^ n = p ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hp, one_pow, one_mul]

theorem pow_mod_four {M : Type*} [Monoid M] {q : M} (hq : q ^ 4 = 1) (n : ℕ) :
    q ^ n = q ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hq, one_pow, one_mul]

theorem q_pow_p {M : Type*} [Monoid M] {p q : M} (hqp : q * p = p ^ 2 * q) (c : ℕ) :
    q * p ^ c = p ^ (2 * c) * q := by
  induction c with
  | zero => simp
  | succ c ih =>
    calc q * p ^ (c + 1) = (q * p ^ c) * p := by rw [pow_succ, mul_assoc]
      _ = p ^ (2 * c) * (q * p) := by rw [ih, mul_assoc]
      _ = p ^ (2 * (c + 1)) * q := by
        rw [hqp, ← mul_assoc, ← pow_add, show 2 * (c + 1) = 2 * c + 2 by ring]

theorem q_pow_p_pow {M : Type*} [Monoid M] {p q : M} (hqp : q * p = p ^ 2 * q) (b c : ℕ) :
    q ^ b * p ^ c = p ^ (c * 2 ^ b) * q ^ b := by
  induction b generalizing c with
  | zero => simp
  | succ b ih =>
    calc q ^ (b + 1) * p ^ c = q ^ b * (q * p ^ c) := by rw [pow_succ, mul_assoc]
      _ = (q ^ b * p ^ (2 * c)) * q := by rw [q_pow_p hqp, mul_assoc]
      _ = p ^ (c * 2 ^ (b + 1)) * q ^ (b + 1) := by
        rw [ih, mul_assoc, ← pow_succ, show 2 * c * 2 ^ b = c * 2 ^ (b + 1) by ring]

theorem key_add (a b c : ℕ) (hb : b < 4) (h : b % 2 = 0) :
    (a + c) % 3 % 3 = (a + c * 2 ^ b) % 3 := by
  interval_cases b <;> simp_all <;> omega

theorem key_sub (a b c : ℕ) (hc : c < 3) (hb : b < 4) (h : ¬ b % 2 = 0) :
    (3 - c + a) % 3 % 3 = (a + c * 2 ^ b) % 3 := by
  interval_cases b <;> simp_all <;> omega

/-- The monoid homomorphism `r ↦ p`, `s ↦ q`. -/
def homOf {M : Type*} [Monoid M] (p q : M) (hp : p ^ 3 = 1) (hq : q ^ 4 = 1)
    (hqp : q * p = p ^ 2 * q) : G →* M where
  toFun x := p ^ x.fst.val * q ^ x.snd.val
  map_one' := by
    show p ^ (0 : Fin 3).val * q ^ (0 : Fin 4).val = 1
    simp
  map_mul' x y := by
    show p ^ (mul x y).fst.val * q ^ (mul x y).snd.val =
      p ^ x.fst.val * q ^ x.snd.val * (p ^ y.fst.val * q ^ y.snd.val)
    have e1 : p ^ x.fst.val * q ^ x.snd.val * (p ^ y.fst.val * q ^ y.snd.val) =
        p ^ (x.fst.val + y.fst.val * 2 ^ x.snd.val) * q ^ (x.snd.val + y.snd.val) := by
      rw [mul_assoc, ← mul_assoc (q ^ _), q_pow_p_pow hqp, mul_assoc, ← mul_assoc, ← pow_add,
        ← pow_add]
    have h2 : (mul x y).snd.val = (x.snd.val + y.snd.val) % 4 := by
      simp [mul, Fin.val_add]
    have h1 : (mul x y).fst.val % 3 = (x.fst.val + y.fst.val * 2 ^ x.snd.val) % 3 := by
      simp only [mul]
      split_ifs with h
      · rw [Fin.val_add]
        exact key_add _ _ _ x.snd.isLt h
      · rw [Fin.val_sub]
        exact key_sub _ _ _ y.fst.isLt x.snd.isLt h
    rw [e1, pow_mod_four hq (x.snd.val + y.snd.val), ← h2,
      pow_mod_three hp (x.fst.val + _), ← h1, ← pow_mod_three hp]

theorem homOf_apply {M : Type*} [Monoid M] (p q : M) (hp : p ^ 3 = 1) (hq : q ^ 4 = 1)
    (hqp : q * p = p ^ 2 * q) (x : G) :
    homOf p q hp hq hqp x = p ^ x.fst.val * q ^ x.snd.val := rfl

/-! ## The quaternion representation: no rank one idempotent lifts -/

noncomputable def uq : ℍ[ℝ] := ⟨-1 / 2, Real.sqrt 3 / 2, 0, 0⟩

noncomputable def jq : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

theorem s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

noncomputable def u2 : ℍ[ℝ] := ⟨-1 / 2, -(Real.sqrt 3 / 2), 0, 0⟩

theorem uq_sq : uq ^ 2 = u2 := by
  rw [pow_two]
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [uq, u2] <;> linarith [s3]

theorem uq_cube : uq ^ 3 = 1 := by
  rw [pow_succ, uq_sq]
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [uq, u2] <;> linarith [s3]

theorem jq_sq : jq ^ 2 = -1 := by
  rw [pow_two]
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [jq]

theorem jq_four : jq ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, jq_sq]
  simp

theorem jq_uq : jq * uq = uq ^ 2 * jq := by
  rw [uq_sq]
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp [uq, jq, u2]

noncomputable def rhoQ : G →* ℍ[ℝ] := homOf uq jq uq_cube jq_four jq_uq

noncomputable def Phi : MonoidAlgebra ℤ G →ₐ[ℤ] ℍ[ℝ] := MonoidAlgebra.lift ℤ ℍ[ℝ] G rhoQ

theorem rhoQ_imI (x : Fin 3) (y : Fin 4) :
    (rhoQ ⟨x, y⟩).imI = Real.sqrt 3 / 2 *
      ((if x = 1 then 1 else if x = 2 then -1 else 0) *
        (if y = 0 then 1 else if y = 2 then -1 else 0)) := by
  rw [rhoQ, homOf_apply]
  fin_cases x <;> fin_cases y <;>
    simp only [pow_succ, pow_zero, one_mul, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> simp [uq, jq] <;> (try ring_nf) <;>
    (try simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]) <;> (try ring_nf)

theorem term_imI (n : ℤ) (q : ℍ[ℝ]) : (algebraMap ℤ ℍ[ℝ] n * q).imI = (n : ℝ) * q.imI := by
  have h : algebraMap ℤ ℍ[ℝ] n = (n : ℍ[ℝ]) := eq_intCast _ n
  rw [h, Quaternion.imI_mul]
  simp

theorem imI_sum (s : Finset G) (f : G → ℍ[ℝ]) : (∑ g ∈ s, f g).imI = ∑ g ∈ s, (f g).imI := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Quaternion.imI_add, ih]

def eG : G ≃ Fin 3 × Fin 4 :=
  ⟨fun g => (g.fst, g.snd), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem Phi_imI (a : MonoidAlgebra ℤ G) :
    (Phi a).imI = Real.sqrt 3 / 2 *
      ((a.coeff ⟨1, 0⟩ - a.coeff ⟨1, 2⟩ - a.coeff ⟨2, 0⟩ + a.coeff ⟨2, 2⟩ : ℤ) : ℝ) := by
  rw [Phi, MonoidAlgebra.lift_apply', Finsupp.sum_fintype _ _ (fun g => by simp), imI_sum]
  simp only [term_imI]
  rw [Fintype.sum_equiv eG (fun g => (a.coeff g : ℝ) * (rhoQ g).imI)
    (fun p => (a.coeff ⟨p.1, p.2⟩ : ℝ) * (rhoQ ⟨p.1, p.2⟩).imI) (fun g => rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, rhoQ_imI]
  simp
  ring

/-- A rank one idempotent of the group algebra over `𝔽₂`. -/
noncomputable def yI : A :=
  MonoidAlgebra.single ⟨1, 2⟩ 1 + MonoidAlgebra.single ⟨1, 3⟩ 1 +
    MonoidAlgebra.single ⟨2, 0⟩ 1 + MonoidAlgebra.single ⟨2, 2⟩ 1 +
    MonoidAlgebra.single ⟨2, 3⟩ 1

theorem yI_coeff (g : G) : yI.coeff g =
    (if (⟨1, 2⟩ : G) = g then 1 else 0) + (if (⟨1, 3⟩ : G) = g then 1 else 0) +
    (if (⟨2, 0⟩ : G) = g then 1 else 0) + (if (⟨2, 2⟩ : G) = g then 1 else 0) +
    (if (⟨2, 3⟩ : G) = g then 1 else 0) := by
  simp only [yI, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply]

theorem yI_idem : yI * yI = yI := by
  simp only [yI, mul_add, add_mul, MonoidAlgebra.single_mul_single, mul_one]
  ext g
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply]
  rcases g with ⟨x, z⟩
  revert x z
  decide

theorem not_lift : ¬ allIdempotentsLift := by
  intro h
  obtain ⟨a, k, -, haa, hred⟩ := h yI yI_idem
  have hk : Phi (k • a) = (k : ℍ[ℝ]) * Phi a := by
    first
    | rw [map_zsmul, zsmul_eq_mul]
    | rw [map_smul, Algebra.smul_def, algebraMap_int_eq, eq_intCast]
    | simp [Algebra.smul_def]
  have hQQ : Phi a * Phi a = (k : ℍ[ℝ]) * Phi a := by
    rw [← map_mul, haa, hk]
  have h0 : Phi a * (Phi a - (k : ℍ[ℝ])) = 0 := by
    rw [mul_sub, hQQ, (Int.cast_commute k (Phi a)).eq]
    exact sub_self _
  have hI : (Phi a).imI = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rw [h1]
      rfl
    · rw [sub_eq_zero.mp h1]
      exact Quaternion.imI_intCast k
  rw [Phi_imI] at hI
  have hA : a.coeff ⟨1, 0⟩ - a.coeff ⟨1, 2⟩ - a.coeff ⟨2, 0⟩ + a.coeff ⟨2, 2⟩ = 0 := by
    have h3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have := (mul_eq_zero.mp hI).resolve_left h3
    exact_mod_cast this
  have hc : ∀ g, ((a.coeff g : ℤ) : ZMod 2) = yI.coeff g := fun g => by
    have := congrArg (fun z => z.coeff g) hred
    simpa [red] using this
  have h2 := congrArg (fun n : ℤ => (n : ZMod 2)) hA
  simp only [Int.cast_add, Int.cast_sub, Int.cast_zero, hc, yI_coeff] at h2
  revert h2
  decide

/-! ## The class condition holds for every representation -/

theorem two_x : ∀ x : ZMod 2, x + x = 0 := by decide

theorem zmod2_mul_self : ∀ x : ZMod 2, x * x = x := by decide

theorem trace_mul_self {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (M * M).trace = M.trace := by
  have key : ∑ p : Fin n × Fin n,
      (M p.1 p.2 * M p.2 p.1 - if p.1 = p.2 then M p.1 p.1 else 0) = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (fun p _ => Finset.mem_univ _)
      (fun p _ => Prod.swap_swap p)
    · rintro ⟨i, j⟩ _
      simp only [Prod.swap_prod_mk]
      by_cases h : i = j
      · subst h
        exact two_x _
      · rw [if_neg (Ne.symm h), if_neg h, mul_comm (M j i)]
        exact two_x _
    · rintro ⟨i, j⟩ _ hne heq
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      apply hne
      simp [zmod2_mul_self]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at key
  simp only [Fintype.sum_prod_type] at key
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [key]
  simp

theorem even_finrank_range {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (T : Module.End (ZMod 2) V) (hT : T ^ 3 = 1) :
    Even (Module.finrank (ZMod 2) (LinearMap.range (T - 1))) := by
  have two0 : ∀ S : Module.End (ZMod 2) V, S + S = 0 := fun S => by
    rw [← two_smul (ZMod 2) S, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  have e1 : T ^ 2 * T ^ 2 = T := by
    rw [← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ, hT, one_mul]
  have e2 : T ^ 2 * T = 1 := by rw [← pow_succ, hT]
  have e3 : T * T ^ 2 = 1 := by rw [← pow_succ', hT]
  have hfi : IsIdempotentElem (T ^ 2 + T) := by
    unfold IsIdempotentElem
    rw [add_mul, mul_add, mul_add, e1, e2, e3, ← pow_two]
    calc T + 1 + (1 + T ^ 2) = T ^ 2 + T + (1 + 1) := by abel
      _ = T ^ 2 + T := by rw [two0, add_zero]
  have hsurj : LinearMap.range T = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    refine ⟨(T ^ 2) x, ?_⟩
    rw [← Module.End.mul_apply, e3, Module.End.one_apply]
  have hf : T ^ 2 + T = (T - 1) * T := by
    rw [sub_mul, one_mul, pow_two, sub_eq_add_neg, neg_eq_of_add_eq_zero_left (two0 T)]
  have hrange : LinearMap.range (T ^ 2 + T) = LinearMap.range (T - 1) := by
    rw [hf, Module.End.mul_eq_comp, LinearMap.range_comp_of_range_eq_top (T - 1) hsurj]
  have htr := (LinearMap.IsIdempotentElem.isProj_range _ hfi).trace
  have htr0 : LinearMap.trace (ZMod 2) V (T ^ 2 + T) = 0 := by
    rw [map_add, pow_two]
    have : LinearMap.trace (ZMod 2) V (T * T) = LinearMap.trace (ZMod 2) V T := by
      rw [LinearMap.trace_eq_matrix_trace (ZMod 2) (Module.finBasis (ZMod 2) V),
        LinearMap.trace_eq_matrix_trace (ZMod 2) (Module.finBasis (ZMod 2) V),
        LinearMap.toMatrix_mul, trace_mul_self]
    rw [this]
    exact two_x _
  rw [← hrange, ← ZMod.natCast_eq_zero_iff_even, ← htr, htr0]

def R2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]

def S2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem R2_cube : R2 ^ 3 = 1 := by
  simp [R2, pow_succ, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem S2_four : S2 ^ 4 = 1 := by
  simp [S2, pow_succ, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem S2_R2 : S2 * R2 = R2 ^ 2 * S2 := by
  simp [R2, S2, pow_succ, Matrix.mul_fin_two]

def rho2 : G →* Matrix (Fin 2) (Fin 2) ℤ := homOf R2 S2 R2_cube S2_four S2_R2

def N2 : Matrix (Fin 2) (Fin 2) F := !![1, 1; 1, 0]

def M2inv : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 1]

theorem class2 : integralClass rho2 = (0, 2) := by
  have hr : rho2 r = R2 := by
    rw [rho2, homOf_apply]
    simp [r]
  have hN : (R2.map (Int.castRingHom F)) - 1 = N2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h1 : M2inv * N2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have h2 : N2 * M2inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hT : Matrix.toLin' (R2.map (Int.castRingHom F)) - 1 = Matrix.toLin' N2 := by
    rw [← hN, map_sub, Matrix.toLin'_one]
    rfl
  unfold integralClass species
  rw [hr, hT]
  have hker : LinearMap.ker (Matrix.toLin' N2) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have := congrArg (Matrix.toLin' M2inv) hxy
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.one_mulVec] at this
    exact this
  have hran : LinearMap.range (Matrix.toLin' N2) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    exact ⟨M2inv.mulVec x, by
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩
  rw [hker, hran, finrank_bot, finrank_top, Module.finrank_fin_fun]

theorem class1 : integralClass (1 : G →* Matrix (Fin 1) (Fin 1) ℤ) = (1, 0) := by
  unfold integralClass species
  rw [MonoidHom.one_apply]
  have hm : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.castRingHom F) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have h0 : Matrix.toLin' (1 : Matrix (Fin 1) (Fin 1) F) - 1 = 0 := by
    rw [Matrix.toLin'_one]
    exact sub_self (1 : Module.End F (Fin 1 → F))
  rw [hm, h0, LinearMap.ker_zero, LinearMap.range_zero, finrank_top, finrank_bot,
    Module.finrank_fin_fun]

theorem rhs : projectiveClassCondition := by
  intro n ρ _
  have hr3 : r ^ 3 = 1 := by decide
  have hT : (ρ r) ^ 3 = 1 := by rw [← map_pow, hr3, map_one]
  obtain ⟨w, hw⟩ := even_finrank_range (ρ r) hT
  have m1 : ((1 : ℕ), (0 : ℕ)) ∈ positiveImage :=
    AddSubmonoid.subset_closure ⟨1, 1, class1⟩
  have m2 : ((0 : ℕ), (2 : ℕ)) ∈ positiveImage :=
    AddSubmonoid.subset_closure ⟨2, rho2, class2⟩
  have hs : species (ρ r) = Module.finrank F (LinearMap.ker (ρ r - 1)) • ((1 : ℕ), (0 : ℕ)) +
      w • ((0 : ℕ), (2 : ℕ)) := by
    unfold species
    rw [hw]
    ext <;> simp <;> omega
  rw [hs]
  exact add_mem (nsmul_mem m1 _) (nsmul_mem m2 _)

end OMA.P_arxiv_2507_21316

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_21316.main) := fun h =>
  OMA.P_arxiv_2507_21316.not_lift (h.mpr OMA.P_arxiv_2507_21316.rhs)
