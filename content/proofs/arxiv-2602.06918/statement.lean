import Mathlib

/-!
# Convex lineability in copula and quasi-copula sets

Source https://arxiv.org/abs/2602.06918

Section 4 asks about convex spaceability of the individual copula classes
described in Sections 3.1 and 3.4. In the first conjunct the paper indexes
the Hausdorff dimension by r and uses the support of the invariant copula
of T_r to prescribe the dimension. In the second conjunct the sharp
exponents are finite, with larger test exponents including infinity.
-/

namespace OMA.S_arxiv_2602_06918
open Set

abbrev UnitI := Icc (0 : ℝ) 1
abbrev Square := UnitI × UnitI
abbrev CDF := C(Square, ℝ)

def left : UnitI := ⟨0, by simp⟩
def right : UnitI := ⟨1, by simp⟩

def Copula (F : CDF) : Prop :=
  (∀ x : UnitI, F (left, x) = 0 ∧ F (x, left) = 0) ∧
  (∀ x : UnitI, F (right, x) = x.val ∧ F (x, right) = x.val) ∧
  ∀ a b c d : UnitI, a ≤ b → c ≤ d →
    F (b,c) + F (a,d) ≤ F (a,c) + F (b,d)

noncomputable def lp (p : ℝ) (x y : Square) : ℝ :=
  (|(x.1 : ℝ) - y.1| ^ p + |(x.2 : ℝ) - y.2| ^ p) ^ p⁻¹

def Lip (p : ℝ) (F : CDF) : Prop :=
  ∀ x y, |F x - F y| ≤ lp p x y

def LipInf (F : CDF) : Prop :=
  ∀ x y, |F x-F y| ≤ max |(x.1 : ℝ)-y.1| |(x.2 : ℝ)-y.2|

def sharpClass (p : ℝ) : Set CDF :=
  {F | Copula F ∧ Lip p F ∧ (∀ q, p < q → ¬ Lip q F) ∧ ¬ LipInf F}

def Spaceable (S : Set CDF) : Prop :=
  ∃ K : Set CDF, IsClosed K ∧ Convex ℝ K ∧ K ⊆ S ∧
    ∃ F : ℕ → CDF, LinearIndependent ℝ F ∧ ∀ n, F n ∈ K

/-- The copula measure of the rectangle whose lower and upper corners are `x` and `y`. -/
def rectangleMass (x y : Square) : CDF →ₗ[ℝ] ℝ where
  toFun F := F y + F x - F (x.1,y.2) - F (y.1,x.2)
  map_add' F G := by simp only [ContinuousMap.add_apply]; ring
  map_smul' a F := by simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def clip (l w : ℝ) (x : UnitI) : UnitI :=
  ⟨min 1 (max 0 ((x.val-l)/w)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

noncomputable abbrev low (r : ℝ) := clip 0 r
noncomputable abbrev mid (r : ℝ) := clip r (1-2*r)
noncomputable abbrev high (r : ℝ) := clip (1-r) r

/-- The five nonzero cells of the transformation matrix in Section 3.1. -/
noncomputable def transform (r a : ℝ) (F : CDF) : CDF where
  toFun x :=
    (r-a)*F (low r x.1,low r x.2) + a*F (low r x.1,high r x.2) +
      (1-2*r)*F (mid r x.1,mid r x.2) + a*F (high r x.1,low r x.2) +
      (r-a)*F (high r x.1,high r x.2)
  continuous_toFun := by
    have clip_continuous (l w : ℝ) : Continuous (clip l w) := by
      apply Continuous.subtype_mk
      fun_prop
    have h (l w l' w' : ℝ) : Continuous (fun x : Square => F (clip l w x.1,clip l' w' x.2)) :=
      F.continuous.comp (((clip_continuous l w).comp continuous_fst).prodMk
        ((clip_continuous l' w').comp continuous_snd))
    exact ((((continuous_const.mul (h 0 r 0 r)).add
      (continuous_const.mul (h 0 r (1-r) r))).add
      (continuous_const.mul (h r (1-2*r) r (1-2*r)))).add
      (continuous_const.mul (h (1-r) r 0 r))).add
      (continuous_const.mul (h (1-r) r (1-r) r))

noncomputable def lower (x : UnitI) (t : ℝ) (ht : 0 < t) : UnitI :=
  ⟨max 0 (x.val-t),le_max_left _ _,max_le zero_le_one (by linarith [x.property.2])⟩

noncomputable def upper (x : UnitI) (t : ℝ) (ht : 0 < t) : UnitI :=
  ⟨min 1 (x.val+t),le_min zero_le_one (by linarith [x.property.1]),min_le_left _ _⟩

/-- Points whose every clipped square neighborhood has positive copula mass. -/
def copulaSupport (F : CDF) : Set Square :=
  {x | ∀ t : ℝ, ∀ ht : 0 < t,
    0 < rectangleMass (lower x.1 t ht,lower x.2 t ht)
      (upper x.1 t ht,upper x.2 t ht) F}

theorem main : (∀ r : ℝ, 0 < r → r < 1 / 2 →
      ∃ F₀ : CDF, Copula F₀ ∧ transform r (r / 2) F₀ = F₀ ∧
        Spaceable {F | Copula F ∧ dimH (copulaSupport F) = dimH (copulaSupport F₀)}) ∧
    (∀ p : ℝ, 1 ≤ p → Spaceable (sharpClass p)) := by
  sorry

end OMA.S_arxiv_2602_06918
