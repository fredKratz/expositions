import OMAStatements.S_mo_332892

section
open Set Topology WeakDual
namespace PrimeHull
universe u

def ClopenInterpolation (B : Type u) [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] : Prop :=
  ∀ U : Set (characterSpace ℂ B), IsClopen U → ∃ e : B,
    IsIdempotentElem e ∧ (∀ φ ∈ U, φ e = 1) ∧ (∀ φ ∉ U, φ e = 0)

end PrimeHull
end

noncomputable section
namespace PrimeHull.Wiener
open Finset
variable {A G : Type*} [NormedCommRing A]

noncomputable def mass (x : AddMonoidAlgebra A G) : ℝ :=
  x.coeff.sum (fun _ a => ‖a‖)

private lemma mass_on (x : AddMonoidAlgebra A G) (s : Finset G) (h : x.coeff.support ⊆ s) :
    mass x = ∑ i ∈ s, ‖x.coeff i‖ :=
  Finsupp.sum_of_support_subset _ h _ (by simp)

@[simp] lemma mass_zero : mass (0 : AddMonoidAlgebra A G) = 0 := by simp [mass]

@[simp] lemma mass_single (g : G) (a : A) : mass (AddMonoidAlgebra.single g a) = ‖a‖ := by
  simp [mass, Finsupp.sum_single_index]

lemma mass_add (x y : AddMonoidAlgebra A G) : mass (x+y) ≤ mass x + mass y := by
  classical
  let s := x.coeff.support ∪ y.coeff.support
  have hx : x.coeff.support ⊆ s := Finset.subset_union_left
  have hy : y.coeff.support ⊆ s := Finset.subset_union_right
  rw [mass_on x s hx, mass_on y s hy, mass_on (x+y) s (by
    simpa [s] using Finsupp.support_add (g₁ := x.coeff) (g₂ := y.coeff)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le _ _

@[simp] lemma mass_neg (x : AddMonoidAlgebra A G) : mass (-x) = mass x := by
  simp [mass, Finsupp.sum, Finsupp.support_neg]

lemma mass_eq_zero {x : AddMonoidAlgebra A G} (h : mass x = 0) : x = 0 := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext i
  by_cases hi : i ∈ x.coeff.support
  · exact norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ x.coeff.support) => norm_nonneg (x.coeff j))).mp h i hi)
  · simpa using (Finsupp.notMem_support_iff.mp hi)

lemma mass_sum {ι : Type*} (s : Finset ι) (v : ι → AddMonoidAlgebra A G) :
    mass (∑ i ∈ s, v i) ≤ ∑ i ∈ s, mass (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (mass_add _ _).trans (add_le_add_right ih _)

variable [AddCommMonoid G]

lemma mass_mul (x y : AddMonoidAlgebra A G) : mass (x*y) ≤ mass x * mass y := by
  classical
  rw [AddMonoidAlgebra.mul_def]
  unfold Finsupp.sum
  apply (mass_sum _ _).trans
  unfold mass Finsupp.sum
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (mass_sum _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simpa only [mass_single] using norm_mul_le (x.coeff i) (y.coeff j)

noncomputable def coeffNorm : RingNorm (AddMonoidAlgebra A G) where
  toFun := mass
  map_zero' := mass_zero
  add_le' := mass_add
  neg' := mass_neg
  mul_le' := mass_mul
  eq_zero_of_map_eq_zero' := fun _ h => mass_eq_zero h

scoped instance polynomialNormedRing : NormedCommRing (AddMonoidAlgebra A G) where
  __ := (coeffNorm (A := A) (G := G)).toNormedRing
  mul_comm := mul_comm

variable [NormedAlgebra ℂ A]

scoped instance polynomialNormedAlgebra : NormedAlgebra ℂ (AddMonoidAlgebra A G) where
  norm_smul_le z p := by
    change mass (z • p) ≤ ‖z‖ * mass p
    classical
    rw [mass_on (z • p) p.coeff.support (by
      change (z • p.coeff).support ⊆ p.coeff.support
      exact Finsupp.support_smul), mass, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => norm_smul_le z (p.coeff i)

abbrev Series (A G : Type*) [NormedCommRing A] [AddCommMonoid G] :=
  UniformSpace.Completion (AddMonoidAlgebra A G)

end PrimeHull.Wiener
end

noncomputable section
open UniformSpace
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener
variable {A B G : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [AddCommMonoid G]
  [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def polynomialInclusion : AddMonoidAlgebra A G →ₐ[ℂ] Series A G where
  __ := Completion.coeRingHom
  commutes' _ := rfl

def extend (f : AddMonoidAlgebra A G →ₐ[ℂ] B) (h : Continuous f) : Series A G →ₐ[ℂ] B where
  __ := Completion.extensionHom f.toRingHom h
  commutes' z := by
    change Completion.extensionHom f.toRingHom h (algebraMap ℂ (AddMonoidAlgebra A G) z) = _
    rw [Completion.extensionHom_coe]
    exact f.commutes _

theorem extend_continuous (f : AddMonoidAlgebra A G →ₐ[ℂ] B) (h : Continuous f) :
    Continuous (extend f h) :=
  Completion.continuous_extension

@[simp] theorem extend_inclusion (f : AddMonoidAlgebra A G →ₐ[ℂ] B) (h : Continuous f)
    (p : AddMonoidAlgebra A G) : extend f h (polynomialInclusion p) = f p :=
  Completion.extensionHom_coe f.toRingHom h p

def coefficientMap : A →ₐ[ℂ] Series A G :=
  polynomialInclusion.comp AddMonoidAlgebra.singleZeroAlgHom

@[simp] theorem norm_coefficientMap (a : A) : ‖coefficientMap (G := G) a‖ = ‖a‖ := by
  change ‖((AddMonoidAlgebra.single (0:G) a : AddMonoidAlgebra A G) : Completion (AddMonoidAlgebra A G))‖ = _
  rw [Completion.norm_coe]
  exact mass_single _ _

omit [CompleteSpace B] in
def substitute (f : A →ₐ[ℂ] B) (g : Multiplicative G →* B) : AddMonoidAlgebra A G →ₐ[ℂ] B :=
  AddMonoidAlgebra.liftNCAlgHom f g (fun _ _ => Commute.all _ _)

omit [CompleteSpace B] in
theorem substitute_apply (f : A →ₐ[ℂ] B) (g : Multiplicative G →* B) (p : AddMonoidAlgebra A G) :
    substitute f g p = p.coeff.sum (fun i a => f a * g (.ofAdd i)) := rfl

omit [CompleteSpace B] in
theorem substitute_continuous (f : A →ₐ[ℂ] B) (g : Multiplicative G →* B)
    {K C : ℝ} (hK : 0 ≤ K) (hf : ∀ a, ‖f a‖ ≤ K * ‖a‖)
    (hg : ∀ i, ‖g i‖ ≤ C) : Continuous (substitute f g) := by
  apply (fun h => ((substitute f g).toLinearMap.mkContinuous (K*C) h).continuous)
  intro p
  change ‖substitute f g p‖ ≤ K*C*‖p‖
  rw [substitute_apply]
  change ‖∑ i ∈ p.coeff.support, _‖ ≤ K * C * (∑ i ∈ p.coeff.support, ‖p.coeff i‖)
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ‖f (p.coeff i)‖ * ‖g (.ofAdd i)‖ := norm_mul_le _ _
    _ ≤ (K * ‖p.coeff i‖) * C := mul_le_mul (hf _) (hg _) (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
    _ = _ := by ring

omit [CompleteSpace B] in
@[simp] theorem substitute_single (f : A →ₐ[ℂ] B) (g : Multiplicative G →* B) (i : G) (a : A) :
    substitute f g (AddMonoidAlgebra.single i a) = f a * g (.ofAdd i) := by
  simp [substitute_apply, Finsupp.sum_single_index]

end PrimeHull.Wiener
end

noncomputable section
open UniformSpace Finset
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener
variable {A G H : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [AddCommMonoid G] [AddCommMonoid H]

abbrev pushPolynomial (k : G →+ H) := AddMonoidAlgebra.mapDomainAlgHom ℂ A k

theorem mass_pushPolynomial (k : G →+ H) (p : AddMonoidAlgebra A G) :
    mass (pushPolynomial (A := A) k p) ≤ mass p := by
  have h : pushPolynomial (A := A) k p =
      ∑ i ∈ p.coeff.support, AddMonoidAlgebra.single (k i) (p.coeff i) := by
    calc
      _ = pushPolynomial (A := A) k (p.coeff.sum AddMonoidAlgebra.single) := by
        rw [AddMonoidAlgebra.sum_coeff_single]
      _ = _ := by
        unfold Finsupp.sum
        simp [pushPolynomial]
  rw [h]
  change mass _ ≤ ∑ i ∈ p.coeff.support, ‖p.coeff i‖
  simpa only [mass_single] using
    mass_sum p.coeff.support (fun i => AddMonoidAlgebra.single (k i) (p.coeff i))

def pushSeries (k : G →+ H) : Series A G →ₐ[ℂ] Series A H :=
  extend (polynomialInclusion.comp (pushPolynomial (A := A) k)) (by
    apply (fun h => (((polynomialInclusion (A := A) (G := H)).comp
      (pushPolynomial (A := A) k)).toLinearMap.mkContinuous 1 h).continuous)
    intro p
    change ‖(pushPolynomial (A := A) k p : UniformSpace.Completion (AddMonoidAlgebra A H))‖ ≤ 1 * ‖p‖
    rw [Completion.norm_coe, one_mul]
    exact mass_pushPolynomial k p)

@[simp] theorem pushSeries_inclusion (k : G →+ H) (p : AddMonoidAlgebra A G) :
    pushSeries k (polynomialInclusion p) = polynomialInclusion (pushPolynomial (A := A) k p) :=
  extend_inclusion _ _ _

def monomial (i : G) : Series A G :=
  polynomialInclusion (AddMonoidAlgebra.single i 1)

@[simp] theorem monomial_zero : monomial (A := A) (0 : G) = 1 := by
  change polynomialInclusion (1 : AddMonoidAlgebra A G) = _
  exact map_one _

theorem monomial_add (i j : G) :
    monomial (A := A) (i+j) = monomial (A := A) i * monomial (A := A) j := by
  simp [monomial, ← map_mul]

@[simp] theorem norm_monomial (i : G) : ‖monomial (A := A) i‖ = ‖(1:A)‖ := by
  change ‖((AddMonoidAlgebra.single i (1:A) : AddMonoidAlgebra A G) : Completion (AddMonoidAlgebra A G))‖ = _
  rw [Completion.norm_coe]
  exact mass_single _ _

@[simp] theorem pushSeries_monomial (k : G →+ H) (i : G) :
    pushSeries k (monomial (A := A) i) = monomial (A := A) (k i) := by
  simp [monomial, pushPolynomial]

@[simp] theorem pushSeries_coefficients (k : G →+ H) (a : A) :
    pushSeries k (coefficientMap (G := G) a) = coefficientMap (G := H) a := by
  change pushSeries k (polynomialInclusion (AddMonoidAlgebra.single (0:G) a)) =
    polynomialInclusion (AddMonoidAlgebra.single (0:H) a)
  simp [pushPolynomial]

end PrimeHull.Wiener
end

noncomputable section
open Set Topology WeakDual
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener

variable {A E B : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
  [NormedCommRing E] [NormedAlgebra ℂ E]
  [NormedCommRing B] [NormedAlgebra ℂ B]

def relationIdeal (b : E) : Ideal E := (Ideal.span {b}).closure

scoped instance relationClosed (b : E) : IsClosed (relationIdeal b : Set E) := isClosed_closure

abbrev Quot (b : E) := E ⧸ relationIdeal b

def quotient (b : E) : E →ₐ[ℂ] Quot b := Ideal.Quotient.mkₐ ℂ (relationIdeal b)

theorem quotient_continuous (b : E) : Continuous (quotient b) := by
  apply (fun h => ((quotient b).toLinearMap.mkContinuous 1 h).continuous)
  intro x
  rw [one_mul]
  exact Ideal.Quotient.norm_mk_le (relationIdeal b) x

@[simp] theorem quotient_relation (b : E) : quotient b b = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (subset_closure (Ideal.subset_span (mem_singleton b)))

def induce (b : E) (F : E →ₐ[ℂ] B) (hF : Continuous F) (hb : F b = 0) : Quot b →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ (relationIdeal b) F (by
    have hspan : Ideal.span {b} ≤ RingHom.ker F.toRingHom := Ideal.span_le.mpr (by
      rintro x (rfl : x = b)
      exact hb)
    intro x hx
    exact closure_minimal hspan (isClosed_eq hF continuous_const) hx)

@[simp] theorem induce_quotient (b : E) (F : E →ₐ[ℂ] B) (hF : Continuous F) (hb : F b = 0) (x : E) :
    induce b F hF hb (quotient b x) = F x := rfl

def innerRelation (a : A) : Series A ℕ := monomial 1 - coefficientMap a
def outerRelation (a : A) : Series A ℕ := 1 - coefficientMap a * monomial 1
def overlapRelation (a : A) : Series A ℤ := monomial 1 - coefficientMap a

abbrev Inner (a : A) := Quot (innerRelation a)
abbrev Outer (a : A) := Quot (outerRelation a)
abbrev Overlap (a : A) := Quot (overlapRelation a)

abbrev pos : ℕ →+ ℤ := Int.ofNatHom.toAddMonoidHom
abbrev neg : ℕ →+ ℤ := -pos

def toInner (a : A) : A →ₐ[ℂ] Inner a := (quotient (innerRelation a)).comp coefficientMap
def toOuter (a : A) : A →ₐ[ℂ] Outer a := (quotient (outerRelation a)).comp coefficientMap
def toOverlap (a : A) : A →ₐ[ℂ] Overlap a := (quotient (overlapRelation a)).comp coefficientMap

private theorem push_cont (k : ℕ →+ ℤ) : Continuous (pushSeries (A := A) k) :=
  extend_continuous _ _

def innerOverlap (a : A) : Inner a →ₐ[ℂ] Overlap a :=
  induce (innerRelation a) ((quotient (overlapRelation a)).comp (pushSeries pos))
    ((quotient_continuous _).comp (push_cont _)) (by
      change quotient (overlapRelation a) (pushSeries pos (monomial 1 - coefficientMap a)) = 0
      rw [map_sub, pushSeries_monomial, pushSeries_coefficients]
      exact quotient_relation (overlapRelation a))

private theorem pos_neg_mul : monomial (A := A) (1 : ℤ) * monomial (-1) = 1 := by
  rw [← monomial_add]
  norm_num

def outerOverlap (a : A) : Outer a →ₐ[ℂ] Overlap a :=
  induce (outerRelation a) ((quotient (overlapRelation a)).comp (pushSeries neg))
    ((quotient_continuous _).comp (push_cont _)) (by
      have hh : pushSeries neg (outerRelation a) = overlapRelation a * monomial (-1) := by
        unfold outerRelation overlapRelation
        rw [map_sub, map_one, map_mul, pushSeries_coefficients, pushSeries_monomial, sub_mul, pos_neg_mul]
        rfl
      change quotient (overlapRelation a) (pushSeries neg (outerRelation a)) = 0
      rw [hh, map_mul, quotient_relation, zero_mul])

@[simp] theorem innerOverlap_coeff (a x : A) : innerOverlap a (toInner a x) = toOverlap a x := by
  change quotient _ (pushSeries pos (coefficientMap x)) = _
  rw [pushSeries_coefficients]
  rfl

@[simp] theorem outerOverlap_coeff (a x : A) : outerOverlap a (toOuter a x) = toOverlap a x := by
  change quotient _ (pushSeries neg (coefficientMap x)) = _
  rw [pushSeries_coefficients]
  rfl

end PrimeHull.Wiener
end

noncomputable section
open Set WeakDual
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener

variable {A B : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def restrict (F : A →ₐ[ℂ] B) (φ : characterSpace ℂ B) : characterSpace ℂ A :=
  CharacterSpace.equivAlgHom.symm ((CharacterSpace.equivAlgHom φ).comp F)

@[simp] lemma restrict_apply (F : A →ₐ[ℂ] B) (φ : characterSpace ℂ B) (a : A) :
    restrict F φ a = φ (F a) := rfl

omit [CompleteSpace A] in
private lemma monomial_pow (n : ℕ) :
    (monomial (A := A) (1:ℕ))^n = monomial n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← monomial_add]

omit [CompleteSpace A] in
private lemma generator_bound (F : Series A ℕ →ₐ[ℂ] ℂ) : ‖F (monomial 1)‖ ≤ 1 := by
  by_contra! hn
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (‖(1:A)‖ * ‖(1:Series A ℕ)‖) hn
  have hf := AlgHom.norm_apply_le_self_mul_norm_one F (monomial (A := A) n)
  rw [norm_monomial] at hf
  rw [← monomial_pow, map_pow, norm_pow] at hf
  exact (not_lt_of_ge hf) h

theorem inner_bound (a : A) (φ : characterSpace ℂ (Inner a)) : ‖restrict (toInner a) φ a‖ ≤ 1 := by
  let F := (CharacterSpace.equivAlgHom φ).comp (quotient (innerRelation a))
  have hf : F (monomial 1) = F (coefficientMap a) := sub_eq_zero.mp (by
    rw [← map_sub]
    change φ (quotient (innerRelation a) (innerRelation a)) = 0
    rw [quotient_relation, map_zero])
  change ‖F (coefficientMap a)‖ ≤ 1
  rw [← hf]
  exact generator_bound F

theorem outer_bound (a : A) (φ : characterSpace ℂ (Outer a)) : 1 ≤ ‖restrict (toOuter a) φ a‖ := by
  let F := (CharacterSpace.equivAlgHom φ).comp (quotient (outerRelation a))
  have hzero : F (outerRelation a) = 0 := by
    change φ (quotient (outerRelation a) (outerRelation a)) = 0
    rw [quotient_relation, map_zero]
  have hf : F (coefficientMap a) * F (monomial 1) = 1 := by
    simp only [outerRelation, map_sub, map_mul, map_one, sub_eq_zero] at hzero
    exact hzero.symm
  change 1 ≤ ‖F (coefficientMap a)‖
  have h := congrArg norm hf
  rw [norm_one, norm_mul] at h
  simpa only [h, mul_one] using mul_le_mul_of_nonneg_left (generator_bound F)
    (norm_nonneg (F (coefficientMap a)))

private def diskEval (φ : characterSpace ℂ A) (z : ℂ) (hz : ‖z‖ ≤ 1) : Series A ℕ →ₐ[ℂ] ℂ :=
  extend (substitute (CharacterSpace.equivAlgHom φ) (powersHom ℂ z))
    (substitute_continuous _ _ (norm_nonneg (1:A))
      (fun a => by simpa [mul_comm] using AlgHom.norm_apply_le_self_mul_norm_one φ a)
      (fun i => (by simpa [powersHom] using (pow_le_one₀ (norm_nonneg z) hz : ‖z‖^(Multiplicative.toAdd i) ≤ 1))))

private theorem diskEval_cont (φ : characterSpace ℂ A) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Continuous (diskEval φ z hz) := extend_continuous _ _

@[simp] private theorem diskEval_monomial (φ : characterSpace ℂ A) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    diskEval φ z hz (monomial 1) = z := by
  simp [diskEval, monomial, powersHom]

@[simp] private theorem diskEval_coeff (φ : characterSpace ℂ A) (z : ℂ) (hz : ‖z‖ ≤ 1) (x : A) :
    diskEval φ z hz (coefficientMap x) = φ x := by
  change diskEval φ z hz (polynomialInclusion (AddMonoidAlgebra.single (0:ℕ) x)) = _
  simp [diskEval, powersHom, CharacterSpace.equivAlgHom_coe]

theorem lift_inner (a : A) (φ : characterSpace ℂ A) (ha : ‖φ a‖ ≤ 1) :
    ∃ ψ : characterSpace ℂ (Inner a), restrict (toInner a) ψ = φ := by
  let F := diskEval φ (φ a) ha
  have hF : F (innerRelation a) = 0 := by simp [F, innerRelation]
  let ψ := CharacterSpace.equivAlgHom.symm (induce _ F (diskEval_cont _ _ _) hF)
  refine ⟨ψ, ?_⟩
  apply CharacterSpace.equivAlgHom.injective
  ext x
  change F (coefficientMap x) = φ x
  exact diskEval_coeff _ _ _ _

theorem lift_outer (a : A) (φ : characterSpace ℂ A) (ha : 1 ≤ ‖φ a‖) :
    ∃ ψ : characterSpace ℂ (Outer a), restrict (toOuter a) ψ = φ := by
  have hne : φ a ≠ 0 := fun h => by rw [h,norm_zero] at ha; norm_num at ha
  have hInv : ‖(φ a)⁻¹‖ ≤ 1 := by simpa using (inv_le_one_of_one_le₀ ha)
  let F := diskEval φ (φ a)⁻¹ hInv
  have hF : F (outerRelation a) = 0 := by simp [F, outerRelation, hne]
  let ψ := CharacterSpace.equivAlgHom.symm (induce _ F (diskEval_cont _ _ _) hF)
  refine ⟨ψ, ?_⟩
  apply CharacterSpace.equivAlgHom.injective
  ext x
  change F (coefficientMap x) = φ x
  exact diskEval_coeff _ _ _ _

end PrimeHull.Wiener
end

noncomputable section
open Finset
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

abbrev Poly (A : Type*) [Semiring A] := AddMonoidAlgebra A ℕ
abbrev Laurent (A : Type*) [Semiring A] := AddMonoidAlgebra A ℤ
abbrev basis {G : Type*} (i : G) (a : A) := AddMonoidAlgebra.single i a

@[simp] theorem push_basis (k : ℕ →+ ℤ) (n : ℕ) (a : A) :
    pushPolynomial k (basis n a) = basis (k n) a := by simp [pushPolynomial, basis]

private def upperTerm (j : ℤ) (a : A) : Poly A :=
  match j with
  | .ofNat n => basis n a
  | .negSucc _ => 0

private def lowerTerm (j : ℤ) (a : A) : Poly A :=
  match j with
  | .ofNat _ => 0
  | .negSucc n => basis n a

def upper (w : Laurent A) : Poly A := ∑ i ∈ w.coeff.support, upperTerm i (w.coeff i)
def lower (w : Laurent A) : Poly A := ∑ i ∈ w.coeff.support, lowerTerm i (w.coeff i)

theorem decompose (w : Laurent A) :
    pushPolynomial pos (upper w) + basis (-1:ℤ) 1 * pushPolynomial neg (lower w) = w := by
  classical
  unfold upper lower
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ w.coeff.support, basis i (w.coeff i) := by
      apply Finset.sum_congr rfl
      intro i _
      cases i with
      | ofNat n => simp [upperTerm, lowerTerm, pushPolynomial, basis, pos]
      | negSucc n =>
        simp only [upperTerm, lowerTerm, map_zero, zero_add, push_basis, basis,
          AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
        change (-1 : ℤ) + -(n:ℤ) = Int.negSucc n
        omega
    _ = w := AddMonoidAlgebra.sum_coeff_single w

omit [NormedAlgebra ℂ A] in
theorem mass_upper (w : Laurent A) : mass (upper w) ≤ mass w := by
  apply (mass_sum _ _).trans
  apply Finset.sum_le_sum
  intro i _
  cases i <;> simp [upperTerm, basis]

omit [NormedAlgebra ℂ A] in
theorem mass_lower (w : Laurent A) : mass (lower w) ≤ mass w := by
  apply (mass_sum _ _).trans
  apply Finset.sum_le_sum
  intro i _
  cases i <;> simp [lowerTerm, basis]

private theorem pos_inj : Function.Injective pos := by
  intro m n h
  exact_mod_cast (show (m:ℤ) = n from h)

private theorem neg_inj : Function.Injective neg := by
  intro m n h
  have hh : -(m:ℤ) = -(n:ℤ) := h
  omega

private theorem pushed_at (f : ℕ →+ ℤ) (hf : Function.Injective f) (p : Poly A) (n : ℕ) :
    (pushPolynomial f p).coeff (f n) = p.coeff n := Finsupp.mapDomain_apply hf _ _

private theorem pushed_zero (f : ℕ →+ ℤ) (p : Poly A) {z : ℤ} (hz : z ∉ Set.range f) :
    (pushPolynomial f p).coeff z = 0 := Finsupp.mapDomain_of_notMem_range _ _ hz

theorem common_constant (p q : Poly A) (he : pushPolynomial pos p = pushPolynomial neg q) :
    ∃ a : A, p = basis 0 a ∧ q = basis 0 a := by
  have heq (z : ℤ) := congrArg (fun w : Laurent A => w.coeff z) he
  have h0 : p.coeff 0 = q.coeff 0 := by
    calc
      _ = (pushPolynomial pos p).coeff (pos 0) := (pushed_at _ pos_inj _ _).symm
      _ = (pushPolynomial neg q).coeff (neg 0) := heq 0
      _ = _ := pushed_at _ neg_inj _ _
  refine ⟨p.coeff 0, ?_, ?_⟩
  · apply AddMonoidAlgebra.coeff_injective
    ext n
    cases n with
    | zero => simp [basis]
    | succ n =>
      have hz : pos (n+1) ∉ Set.range neg := by
        rintro ⟨m, hm⟩
        change -(m:ℤ) = (n:ℤ)+1 at hm
        omega
      simpa [basis] using ((pushed_at _ pos_inj p (n+1)).symm.trans
        ((heq _).trans (pushed_zero neg q hz)))
  · apply AddMonoidAlgebra.coeff_injective
    ext n
    cases n with
    | zero => simpa [basis] using h0.symm
    | succ n =>
      have hz : neg (n+1) ∉ Set.range pos := by
        rintro ⟨m, hm⟩
        change (m:ℤ) = -((n:ℤ)+1) at hm
        omega
      simpa [basis] using ((pushed_at _ neg_inj q (n+1)).symm.trans
        ((heq _).symm.trans (pushed_zero pos p hz)))

end PrimeHull.Wiener
end

noncomputable section
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

abbrev innerPolynomial (a : A) : Poly A →ₐ[ℂ] Inner a :=
  (quotient (innerRelation a)).comp polynomialInclusion
abbrev outerPolynomial (a : A) : Poly A →ₐ[ℂ] Outer a :=
  (quotient (outerRelation a)).comp polynomialInclusion

abbrev Xp : Poly A := basis 1 (1:A)
abbrev Zp : Laurent A := basis (1:ℤ) (1:A)
abbrev Yp : Laurent A := basis (-1:ℤ) (1:A)
abbrev Cn (a : A) : Poly A := basis 0 a
abbrev Cz (a : A) : Laurent A := basis 0 a

omit [NormedAlgebra ℂ A] in
private theorem ZY : Zp * Yp = (1 : Laurent A) := by
  change AddMonoidAlgebra.single (1:ℤ) (1:A) * AddMonoidAlgebra.single (-1:ℤ) 1 = AddMonoidAlgebra.single (0:ℤ) 1
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]

@[simp] theorem inner_x (a : A) : innerPolynomial a (Xp - Cn a) = 0 := by
  change quotient _ (polynomialInclusion (Xp - Cn a)) = 0
  rw [map_sub]
  exact quotient_relation (innerRelation a)

@[simp] theorem outer_y (a : A) : outerPolynomial a (1-Cn a*Xp) = 0 := by
  change quotient _ (polynomialInclusion (1-Cn a*Xp)) = 0
  rw [map_sub, map_mul, map_one]
  exact quotient_relation (outerRelation a)

theorem inner_norm_le (a : A) (p : Poly A) : ‖innerPolynomial a p‖ ≤ mass p := by
  exact (Ideal.Quotient.norm_mk_le (relationIdeal (innerRelation a)) (polynomialInclusion p)).trans_eq
    (UniformSpace.Completion.norm_coe p)

theorem outer_norm_le (a : A) (p : Poly A) : ‖outerPolynomial a p‖ ≤ mass p := by
  exact (Ideal.Quotient.norm_mk_le (relationIdeal (outerRelation a)) (polynomialInclusion p)).trans_eq
    (UniformSpace.Completion.norm_coe p)

theorem finite_glue (a : A) (p q : Poly A) (v : Laurent A) :
    let U := pushPolynomial pos p - pushPolynomial neg q - (Zp - Cz a)*v
    ∃ c : A, ‖innerPolynomial a p - toInner a c‖ ≤ mass U ∧
      ‖outerPolynomial a q - toOuter a c‖ ≤ ‖(1:A)‖ * mass U := by
  let U := pushPolynomial pos p - pushPolynomial neg q - (Zp - Cz a)*v
  let x := p - (Xp-Cn a)*upper v - upper U
  let y := q + (1-Cn a*Xp)*lower v + Xp*lower U
  have hfac : 1-Cz a*Yp = (Zp-Cz a)*Yp := by rw [sub_mul, ZY]
  have hmatch : pushPolynomial pos x = pushPolynomial neg y := by
    dsimp only [x,y]
    simp only [map_sub, map_mul, map_add, map_one, Xp, Cn, push_basis]
    change pushPolynomial pos p - (Zp-Cz a)*pushPolynomial pos (upper v) -
      pushPolynomial pos (upper U) = pushPolynomial neg q +
      (1-Cz a*Yp)*pushPolynomial neg (lower v) + Yp*pushPolynomial neg (lower U)
    rw [hfac]
    have hid : pushPolynomial pos p - pushPolynomial neg q = (Zp-Cz a)*v+U := by dsimp [U]; ring
    linear_combination hid - (Zp-Cz a)*decompose v - decompose U
  obtain ⟨c, hxc, hyc⟩ := common_constant x y hmatch
  refine ⟨c, ?_, ?_⟩
  · have hh := congrArg (innerPolynomial a) hxc
    change innerPolynomial a (p-(Xp-Cn a)*upper v-upper U) = toInner a c at hh
    rw [map_sub, map_sub, map_mul (innerPolynomial a) (Xp-Cn a), inner_x, zero_mul, sub_zero] at hh
    have he : innerPolynomial a p-toInner a c = innerPolynomial a (upper U) := by
      linear_combination hh
    rw [he]
    exact (inner_norm_le _ _).trans (mass_upper _)
  · have hh := congrArg (outerPolynomial a) hyc
    change outerPolynomial a (q+(1-Cn a*Xp)*lower v+Xp*lower U) = toOuter a c at hh
    rw [map_add, map_add, map_mul (outerPolynomial a) (1-Cn a*Xp), outer_y, zero_mul, add_zero] at hh
    have he : outerPolynomial a q-toOuter a c = -(outerPolynomial a (Xp*lower U)) := by
      linear_combination hh
    rw [he, norm_neg]
    apply (outer_norm_le _ _).trans
    apply (mass_mul _ _).trans
    rw [show mass (Xp : Poly A) = ‖(1:A)‖ from mass_single _ _]
    exact mul_le_mul_of_nonneg_left (mass_lower _) (norm_nonneg _)

end PrimeHull.Wiener
end

noncomputable section
open Set Topology UniformSpace
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener
variable {A G H T : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
  [AddCommMonoid G] [AddCommMonoid H]

theorem polynomial_near (v : Series A G) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : AddMonoidAlgebra A G, ‖v - polynomialInclusion p‖ < ε := by
  obtain ⟨p, hp⟩ := Completion.denseRange_coe.exists_dist_lt v hε
  refine ⟨p, ?_⟩
  change ‖v - (p : Completion (AddMonoidAlgebra A G))‖ < ε
  simpa only [dist_eq_norm] using hp

theorem polynomial_image_near [PseudoMetricSpace T] (f : Series A G → T)
    (hf : Continuous f) (v : Series A G) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : AddMonoidAlgebra A G, dist (f v) (f (polynomialInclusion p)) < ε := by
  have hx : f v ∈ closure (range (fun p : AddMonoidAlgebra A G => f (polynomialInclusion p))) :=
    map_mem_closure hf (Completion.denseRange_coe v) (by rintro _ ⟨p,rfl⟩; exact ⟨p,rfl⟩)
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨p, hp⟩

theorem norm_pushSeries_le (k : G →+ H) (v : Series A G) : ‖pushSeries k v‖ ≤ ‖v‖ := by
  refine Completion.induction_on (p := fun w : Series A G => ‖pushSeries k w‖ ≤ ‖w‖) v ?_ ?_
  · exact isClosed_le (continuous_norm.comp (extend_continuous _ _)) continuous_norm
  · intro p
    change ‖pushSeries k (polynomialInclusion p)‖ ≤ ‖(p : Completion (AddMonoidAlgebra A G))‖
    rw [pushSeries_inclusion, Completion.norm_coe]
    change ‖(pushPolynomial k p : Completion (AddMonoidAlgebra A H))‖ ≤ _
    rw [Completion.norm_coe]
    exact mass_pushPolynomial k p

private lemma norm_three {D : Type*} [NormedAddCommGroup D] (x y z : D) :
    ‖x+y+z‖ ≤ (‖x‖+‖y‖)+‖z‖ :=
  (norm_add_le (x+y) z).trans (add_le_add (norm_add_le x y) (le_refl ‖z‖))

theorem approximate_multiple (g d : AddMonoidAlgebra A G) {ε : ℝ} (hε : 0 < ε)
    (hq : ‖quotient (polynomialInclusion g) (polynomialInclusion d)‖ < ε) :
    ∃ v : AddMonoidAlgebra A G, mass (d-g*v) < 4*ε := by
  let Gs := polynomialInclusion g
  let l := polynomialInclusion d
  change ‖quotient Gs l‖ < ε at hq
  obtain ⟨b, hb, hbsmall⟩ := Ideal.Quotient.norm_mk_lt (quotient Gs l) hε
  have hj : l-b ∈ relationIdeal Gs := Ideal.Quotient.eq.mp hb.symm
  obtain ⟨y, hy, hyd⟩ := Metric.mem_closure_iff.mp
    (show l-b ∈ closure (Ideal.span {Gs} : Set (Series A G)) from hj) ε hε
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hy
  obtain ⟨v, hv⟩ := polynomial_image_near (fun x => Gs*x) (continuous_const_mul Gs) w hε
  rw [dist_eq_norm] at hv hyd
  refine ⟨v, ?_⟩
  have bound : ‖l-Gs*polynomialInclusion v‖ < 4*ε := by
    calc
      _ = ‖(b + ((l-b)-Gs*w)) + (Gs*w-Gs*polynomialInclusion v)‖ := congrArg norm (by ring)
      _ ≤ (‖b‖ + ‖(l-b)-Gs*w‖) + ‖Gs*w-Gs*polynomialInclusion v‖ :=
        norm_three b ((l-b)-Gs*w) (Gs*w-Gs*polynomialInclusion v)
      _ < _ := by linarith
  have he : polynomialInclusion (d-g*v) = l-Gs*polynomialInclusion v := by
    simp only [l, Gs, map_sub, map_mul]
  rw [← he] at bound
  change ‖((d-g*v : AddMonoidAlgebra A G) : Completion (AddMonoidAlgebra A G))‖ < 4*ε at bound
  rw [Completion.norm_coe] at bound
  exact bound

end PrimeHull.Wiener
end

noncomputable section
open Set Filter Topology WeakDual Finset
namespace PrimeHull
namespace Spectral

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem unit_of_char_ne_zero (a : A) (h : ∀ φ : characterSpace ℂ A, φ a ≠ 0) : IsUnit a := by
  by_contra hn
  obtain ⟨φ, hφ⟩ := CharacterSpace.exists_apply_eq_zero hn
  exact h φ hφ

theorem idem_zero (a : A) (ha : IsIdempotentElem a)
    (h : ∀ φ : characterSpace ℂ A, φ a = 0) : a = 0 := by
  have hu : IsUnit (1-a) := unit_of_char_ne_zero _ (by
    intro φ
    simp [h φ])
  apply hu.mul_left_cancel
  simp [ha.one_sub_mul_self]

theorem idem_ext {a b : A} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ φ : characterSpace ℂ A, φ a = φ b) : a = b := by
  have h₁ : a*(1-b) = 0 := idem_zero _ (ha.mul hb.one_sub) (by
    intro φ
    rw [map_mul, map_sub, map_one, h]
    exact (hb.map φ).mul_one_sub_self)
  have h₂ : b*(1-a) = 0 := idem_zero _ (hb.mul ha.one_sub) (by
    intro φ
    rw [map_mul, map_sub, map_one, ← h]
    exact (ha.map φ).mul_one_sub_self)
  linear_combination h₁ - h₂

def coeff (n : ℕ) : ℂ := Ring.choose (1/2:ℂ) n

lemma coeff_bound (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have h := Ring.choose_smul_choose (1/2:ℂ) (Nat.le_succ n)
    simp only [Nat.choose_succ_self_right, show n.succ - n = 1 by omega, Ring.choose_one_right,
      nsmul_eq_mul, Nat.cast_succ] at h
    change ((n:ℂ)+1) * coeff (n+1) = coeff n * ((1/2:ℂ)-n) at h
    have hnn : ‖(n:ℂ) + 1‖ = (n:ℝ)+1 := by
      norm_cast
    have hab : ‖(1/2:ℂ) - n‖ ≤ (n:ℝ)+1 := by
      calc
        _ ≤ ‖(1/2:ℂ)‖ + ‖(n:ℂ)‖ := norm_sub_le _ _
        _ ≤ _ := by norm_num; linarith
    have hn := congrArg norm h
    simp only [norm_mul, hnn] at hn
    have hab' := mul_le_mul ih hab (norm_nonneg _) (by norm_num)
    nlinarith [show 0 ≤ (n:ℝ) by positivity]

def rootSeries (r : A) : A := ∑' n, coeff n • r ^ n

theorem rootSeries_sq (r : A) (hs : Summable (fun n : ℕ => ‖r ^ n‖)) :
    rootSeries r * rootSeries r = 1 + r := by
  have habs : Summable (fun n : ℕ => ‖coeff n • r ^ n‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [norm_smul]
    simpa using mul_le_mul_of_nonneg_right (coeff_bound n) (norm_nonneg (r^n))
  rw [rootSeries, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm habs habs]
  have hterm (n : ℕ) :
      ∑ kl ∈ antidiagonal n, (coeff kl.1 • r^kl.1) * (coeff kl.2 • r^kl.2) =
        (Nat.choose 1 n : ℂ) • r^n := by
    have hv := Ring.add_choose_eq n (Commute.all (1/2:ℂ) (1/2:ℂ))
    norm_num only [show (1/2:ℂ)+1/2 = (1:ℕ) by norm_num, Ring.choose_natCast] at hv
    rw [← Ring.choose_natCast (R := ℂ) 1 n]
    simp only [Nat.cast_one]
    rw [hv, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro kl hkl
    have hh : kl.1 + kl.2 = n := by simpa using hkl
    rw [← hh, pow_add]
    simp only [coeff, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (Ring.choose _ kl.2)]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := {0,1})]
  · simp
  · intro n hn
    have h : 1 < n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    simp [Nat.choose_eq_zero_of_lt h]

theorem summable_powers (r : A) (hr : ∀ φ : characterSpace ℂ A, ‖φ r‖ ≤ 1/4) :
    Summable (fun n : ℕ => ‖r ^ n‖) := by
  have hrad : spectralRadius ℂ r ≤ ENNReal.ofReal (1/4) := by
    apply iSup_le
    intro z
    apply iSup_le
    intro hz
    obtain ⟨φ, rfl⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hz
    simpa only [ofReal_norm, enorm_eq_nnnorm] using ENNReal.ofReal_le_ofReal (hr φ)
  have hhalf : spectralRadius ℂ r < ENNReal.ofReal (1/2) :=
    lt_of_le_of_lt hrad (by norm_num)
  have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius r).eventually
    (gt_mem_nhds hhalf)
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ => (1/2 : ℝ)^n) (summable_geometric_of_norm_lt_one (by norm_num))
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hn1 : ‖r^n‖ ^ (1/(n:ℝ)) ≤ 1/2 :=
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hn).le
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hn1 n
  rw [← Real.rpow_mul_natCast (norm_nonneg _), one_div, inv_mul_cancel₀ hnR, Real.rpow_one] at hpow
  simpa using hpow

theorem rootSeries_near_one (r : A) (hr : ∀ φ : characterSpace ℂ A, ‖φ r‖ ≤ 1/4)
    (φ : characterSpace ℂ A) : ‖φ (rootSeries r) - 1‖ ≤ 1/3 := by
  have hs := summable_powers r hr
  have habs : Summable (fun n : ℕ => ‖coeff n • r ^ n‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    rw [norm_smul]
    simpa using mul_le_mul_of_nonneg_right (coeff_bound n) (norm_nonneg (r^n))
  have hz (n : ℕ) : ‖coeff n * (φ r)^n‖ ≤ (1/4:ℝ)^n := by
    rw [norm_mul, norm_pow]
    simpa using mul_le_mul (coeff_bound n) (pow_le_pow_left₀ (norm_nonneg _) (hr φ) n)
      (pow_nonneg (norm_nonneg _) n) zero_le_one
  have hgeom : Summable (fun n : ℕ => (1/4:ℝ)^n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hzsum := hgeom.of_nonneg_of_le (fun n => norm_nonneg (coeff n*(φ r)^n)) hz
  have heval : φ (rootSeries r) = ∑' n, coeff n * (φ r)^n := by
    change (CharacterSpace.toCLM φ) (∑' n, coeff n • r ^ n) = _
    rw [(CharacterSpace.toCLM φ).map_tsum habs.of_norm]
    apply tsum_congr
    intro n
    rw [map_smul]
    change coeff n * φ (r^n) = _
    rw [map_pow]
  rw [heval, hzsum.of_norm.tsum_eq_zero_add]
  simp only [coeff, Ring.choose_zero_right, pow_zero, mul_one, add_sub_cancel_left]
  have htail := (summable_nat_add_iff 1).mpr hzsum
  calc
    _ ≤ ∑' n : ℕ, ‖coeff (n+1) * (φ r)^(n+1)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' n : ℕ, (1/4:ℝ)^(n+1) :=
      htail.tsum_le_tsum (fun n => hz (n+1)) ((summable_nat_add_iff 1).mpr hgeom)
    _ = _ := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

end Spectral
end PrimeHull
end

noncomputable section
open WeakDual
namespace PrimeHull.Spectral
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem norm_other_factor {x : ℂ} (h : ‖x‖ ≤ 1/100) : ‖x-1‖ ≤ 101/100 := by
  calc
    _ ≤ ‖x‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

private theorem norm_first_factor {x : ℂ} (h : ‖x-1‖ ≤ 1/100) : ‖x‖ ≤ 101/100 := by
  have hh := norm_add_le (x-1) (1:ℂ)
  simp only [sub_add_cancel, norm_one] at hh
  linarith

private theorem scalar_error {x : ℂ} (h : ‖x‖ ≤ 1/100 ∨ ‖x-1‖ ≤ 1/100) :
    ‖(2*x-1)^2-1‖ ≤ 1/4 := by
  rw [show (2*x-1)^2-1 = 4*x*(x-1) by ring, norm_mul, norm_mul]
  norm_num only [Complex.norm_ofNat]
  rcases h with h | h
  · nlinarith [mul_le_mul h (norm_other_factor h) (norm_nonneg _) (by norm_num)]
  · nlinarith [mul_le_mul (norm_first_factor h) h (norm_nonneg _) (by norm_num)]

private theorem sign_left {x y : ℂ} (hy : ‖y-1‖ ≤ 1/3) (hx : ‖x‖ ≤ 1/100)
    (hs : (2*x-1)^2 = y^2) : 2*x-1 = -y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exfalso
    have hh := norm_sub_le (2*x) (y-1)
    have hd : 2*x-(y-1) = 2 := by linear_combination he
    rw [hd, norm_mul] at hh
    norm_num only [Complex.norm_ofNat] at hh
    linarith
  · exact he

private theorem sign_right {x y : ℂ} (hy : ‖y-1‖ ≤ 1/3) (hx : ‖x-1‖ ≤ 1/100)
    (hs : (2*x-1)^2 = y^2) : 2*x-1 = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exact he
  · exfalso
    have hh := norm_add_le (2*(x-1)) (y-1)
    have hd : 2*(x-1)+(y-1) = -2 := by linear_combination he
    rw [hd, norm_neg, norm_mul] at hh
    norm_num only [Complex.norm_ofNat] at hh
    linarith

theorem sharpen (c : A) (hc : ∀ φ : characterSpace ℂ A, ‖φ c‖ ≤ 1/100 ∨ ‖φ c-1‖ ≤ 1/100) :
    ∃ e : A, IsIdempotentElem e ∧ ∀ φ : characterSpace ℂ A,
      (‖φ c‖ ≤ 1/100 → φ e = 0) ∧ (‖φ c-1‖ ≤ 1/100 → φ e = 1) := by
  have htwo (φ : characterSpace ℂ A) : φ (2:A) = 2 := by
    rw [show (2:A) = 1+1 by norm_num, map_add, map_one]
    norm_num
  have hscalar (φ : characterSpace ℂ A) (z : ℂ) : φ (algebraMap ℂ A z) = z :=
    (CharacterSpace.equivAlgHom φ).commutes z
  let s : A := 2*c-1
  let r := s^2-1
  have hr (φ : characterSpace ℂ A) : ‖φ r‖ ≤ 1/4 := by
    simpa [r, s, htwo] using scalar_error (hc φ)
  let w := rootSeries r
  have hnear (φ : characterSpace ℂ A) : ‖φ w-1‖ ≤ 1/3 := rootSeries_near_one r hr φ
  have hw : w*w = s^2 := by simpa [w, r] using rootSeries_sq r (summable_powers r hr)
  have hu : IsUnit w := unit_of_char_ne_zero _ (by
    intro φ hz
    have ht := hnear φ
    norm_num [hz] at ht)
  let v : A := ↑hu.unit⁻¹
  have hunit : w*v = 1 := hu.unit.mul_inv
  have hv (φ : characterSpace ℂ A) : φ w * φ v = 1 := by rw [← map_mul, hunit, map_one]
  have hs (φ : characterSpace ℂ A) : (2*φ c-1)^2 = (φ w)^2 := by
    simpa [s, sq, htwo] using (congrArg φ hw).symm
  let u := s*v
  have hu₂ : u*u = 1 := calc
    u*u = (w*w)*(v*v) := by rw [hw]; dsimp [u]; ring
    _ = (w*v)^2 := by ring
    _ = 1 := by rw [hunit, one_pow]
  let e := (1/2:ℂ) • (1+u)
  have he : IsIdempotentElem e := by
    change ((1/2:ℂ) • (1+u))*((1/2:ℂ) • (1+u)) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hx : (1+u)*(1+u) = (2:ℂ) • (1+u) := by
      rw [two_smul]
      linear_combination hu₂
    rw [hx, smul_smul]
    norm_num [e]
  refine ⟨e, he, fun φ => ?_⟩
  have form : φ e = (1/2:ℂ)*(1+(2*φ c-1)*φ v) := by simp [e,u,s,Algebra.smul_def,htwo,hscalar]
  constructor
  · intro h
    rw [form, sign_left (hnear φ) h (hs φ), neg_mul, hv]
    norm_num
  · intro h
    rw [form, sign_right (hnear φ) h (hs φ), hv]
    norm_num

end PrimeHull.Spectral
end

noncomputable section
open Set WeakDual Topology
namespace PrimeHull

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def Distinguishes (l : List A) (U : Set (characterSpace ℂ A)) : Prop :=
  ∀ φ ∈ U, ∀ ψ ∉ U, ∃ a ∈ l, ‖φ a‖ < 1 ∧ 1 < ‖ψ a‖

private theorem one_cut (φ ψ : characterSpace ℂ A) (h : φ ≠ ψ) :
    ∃ b : A, ‖φ b‖ < 1 ∧ 1 < ‖ψ b‖ := by
  obtain ⟨a, ha⟩ : ∃ a : A, φ a ≠ ψ a := by
    by_contra! H
    apply h
    apply CharacterSpace.equivAlgHom.injective
    ext a
    exact H a
  let z := 2 / (ψ a - φ a)
  let b := z • (a - algebraMap ℂ A (φ a))
  have hv (χ : characterSpace ℂ A) : χ b = z * (χ a - φ a) := by
    change (CharacterSpace.equivAlgHom χ) (z • (a - algebraMap ℂ A (φ a))) = _
    rw [map_smul, map_sub, AlgHom.commutes]
    rfl
  refine ⟨b, ?_, ?_⟩
  · rw [hv, sub_self, mul_zero, norm_zero]
    norm_num
  · rw [hv]
    have hne : ψ a - φ a ≠ 0 := sub_ne_zero.mpr ha.symm
    have ht : z*(ψ a-φ a) = 2 := div_mul_cancel₀ _ hne
    rw [ht]
    norm_num

theorem finite_cuts (U : Set (characterSpace ℂ A)) (hU : IsClopen U) :
    ∃ l : List A, Distinguishes l U := by
  classical
  let X := characterSpace ℂ A
  let V (a : A) := {p : X × X | ‖p.1 a‖ < 1 ∧ 1 < ‖p.2 a‖}
  have heval (a : A) : Continuous (fun φ : X => φ a) :=
    (WeakDual.eval_continuous a).comp continuous_subtype_val
  have ho (a : A) : IsOpen (V a) :=
    (isOpen_lt ((heval a).comp continuous_fst).norm continuous_const).inter
      (isOpen_lt continuous_const ((heval a).comp continuous_snd).norm)
  have hcov : U ×ˢ Uᶜ ⊆ ⋃ a, V a := by
    rintro ⟨φ, ψ⟩ ⟨hφ, hψ⟩
    obtain ⟨a, ha⟩ := one_cut φ ψ (fun h => hψ (h ▸ hφ))
    exact mem_iUnion.mpr ⟨a, ha⟩
  have hcomp : IsCompact (U ×ˢ Uᶜ) := hU.isClosed.isCompact.prod hU.compl.isClosed.isCompact
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover V ho hcov
  refine ⟨s.toList, fun φ hφ ψ hψ => ?_⟩
  obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp (hs (show (φ,ψ) ∈ U ×ˢ Uᶜ from ⟨hφ,hψ⟩))
  exact ⟨a, Finset.mem_toList.mpr ha, h⟩

end PrimeHull
end

noncomputable section
namespace PrimeHull.Wiener
open scoped PrimeHull.Wiener

variable {A E : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
  [NormedCommRing E] [NormedAlgebra ℂ E]

private theorem quotient_dist_bound (r x y : E) :
    ‖quotient r x - quotient r y‖ ≤ ‖x-y‖ := by
  rw [← map_sub]
  exact Ideal.Quotient.norm_mk_le (relationIdeal r) _

private abbrev overlapPush (a : A) (k : ℕ →+ ℤ) : Series A ℕ →ₐ[ℂ] Overlap a :=
  (quotient (overlapRelation a)).comp (pushSeries k)

private theorem overlap_dist_bound (a : A) (k : ℕ →+ ℤ) (x y : Series A ℕ) :
    ‖overlapPush a k x - overlapPush a k y‖ ≤ ‖x-y‖ := by
  apply (quotient_dist_bound _ _ _).trans
  rw [← map_sub]
  exact norm_pushSeries_le k _

private lemma triangle_sub {D : Type*} [NormedAddCommGroup D] (x y z : D) :
    ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem approximate_pair (a : A) (e : Inner a) (f : Outer a)
    (hmatch : innerOverlap a e = outerOverlap a f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : A, ‖toInner a c - e‖ < ε ∧ ‖toOuter a c - f‖ < ε := by
  let δ := ε / (32 * (‖(1:A)‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hscale : δ * (32 * (‖(1:A)‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨vp, hvp⟩ := Ideal.Quotient.mk_surjective e
  obtain ⟨vq, hvq⟩ := Ideal.Quotient.mk_surjective f
  change quotient (innerRelation a) vp = e at hvp
  change quotient (outerRelation a) vq = f at hvq
  obtain ⟨p, hp⟩ := polynomial_near vp hδ
  obtain ⟨q, hq⟩ := polynomial_near vq hδ
  have hp' : ‖polynomialInclusion p-vp‖ < δ := by rwa [norm_sub_rev]
  have hq' : ‖polynomialInclusion q-vq‖ < δ := by rwa [norm_sub_rev]
  have hc : overlapPush a pos vp = overlapPush a neg vq := by
    change innerOverlap a (quotient _ vp) = outerOverlap a (quotient _ vq)
    rw [hvp, hvq, hmatch]
  let d := pushPolynomial pos p - pushPolynomial neg q
  let g := (Zp - Cz a : Laurent A)
  have hg : polynomialInclusion g = overlapRelation a := by
    rw [show g = Zp-Cz a by rfl, map_sub]
    rfl
  have hdiff : quotient (overlapRelation a) (polynomialInclusion d) =
      overlapPush a pos (polynomialInclusion p) - overlapPush a neg (polynomialInclusion q) := by
    simp only [d, map_sub, overlapPush, AlgHom.comp_apply, pushSeries_inclusion]
  have hd : ‖quotient (polynomialInclusion g) (polynomialInclusion d)‖ < 3*δ := by
    rw [hg, hdiff]
    apply lt_of_le_of_lt (triangle_sub _ (overlapPush a pos vp) _)
    have h₁ := (overlap_dist_bound a pos (polynomialInclusion p) vp).trans_lt hp'
    have h₂ := (overlap_dist_bound a neg vq (polynomialInclusion q)).trans_lt hq
    rw [hc]
    rw [hc] at h₁
    linarith
  obtain ⟨v, hv⟩ := approximate_multiple g d (by positivity : 0 < 3*δ) hd
  obtain ⟨c, hin, hout⟩ := finite_glue a p q v
  change ‖innerPolynomial a p - toInner a c‖ ≤ mass (d-g*v) at hin
  change ‖outerPolynomial a q - toOuter a c‖ ≤ ‖(1:A)‖ * mass (d-g*v) at hout
  have he : ‖innerPolynomial a p - e‖ < δ := by
    rw [← hvp]
    exact (quotient_dist_bound _ _ _).trans_lt hp'
  have hf : ‖outerPolynomial a q - f‖ < δ := by
    rw [← hvq]
    exact (quotient_dist_bound _ _ _).trans_lt hq'
  refine ⟨c, ?_, ?_⟩
  · apply lt_of_le_of_lt (triangle_sub _ (innerPolynomial a p) _)
    rw [norm_sub_rev (toInner a c)]
    nlinarith [mul_nonneg (norm_nonneg (1:A)) hδ.le]
  · apply lt_of_le_of_lt (triangle_sub _ (outerPolynomial a q) _)
    rw [norm_sub_rev (toOuter a c)]
    nlinarith [mul_nonneg (norm_nonneg (1:A)) hδ.le,
      mul_le_mul_of_nonneg_left hv.le (norm_nonneg (1:A))]

end PrimeHull.Wiener
end

noncomputable section
open Set WeakDual
namespace PrimeHull
open Wiener
open scoped PrimeHull.Wiener

universe u
variable {A B : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private def Realizes (U : Set (characterSpace ℂ A)) (e : A) : Prop :=
  IsIdempotentElem e ∧ (∀ φ ∈ U, φ e = 1) ∧ (∀ φ ∉ U, φ e = 0)

private theorem inner_restrict (a : A) (ρ : characterSpace ℂ (Overlap a)) :
    restrict (toInner a) (restrict (innerOverlap a) ρ) = restrict (toOverlap a) ρ := by
  apply CharacterSpace.equivAlgHom.injective
  ext x
  change ρ (innerOverlap a (toInner a x)) = ρ (toOverlap a x)
  rw [innerOverlap_coeff]

private theorem outer_restrict (a : A) (ρ : characterSpace ℂ (Overlap a)) :
    restrict (toOuter a) (restrict (outerOverlap a) ρ) = restrict (toOverlap a) ρ := by
  apply CharacterSpace.equivAlgHom.injective
  ext x
  change ρ (outerOverlap a (toOuter a x)) = ρ (toOverlap a x)
  rw [outerOverlap_coeff]

private theorem eval_close (ψ : characterSpace ℂ B) (x e : B) (b : ℂ) (he : ψ e = b)
    {ε : ℝ} (hxe : ‖x-e‖ < ε) (hε : ε * ‖(1:B)‖ ≤ 1/100) : ‖ψ x-b‖ ≤ 1/100 := by
  rw [← he, ← map_sub]
  exact (AlgHom.norm_apply_le_self_mul_norm_one ψ _).trans
    ((mul_le_mul_of_nonneg_right hxe.le (norm_nonneg _)).trans hε)

set_option maxHeartbeats 1600000 in
private theorem glue_realizations (a : A) (U : Set (characterSpace ℂ A))
    (e : Inner a) (f : Outer a)
    (he : Realizes (restrict (toInner a) ⁻¹' U) e)
    (hf : Realizes (restrict (toOuter a) ⁻¹' U) f) : ∃ c : A, Realizes U c := by
  classical
  have hmatch : innerOverlap a e = outerOverlap a f := by
    apply Spectral.idem_ext (he.1.map _) (hf.1.map _)
    intro ρ
    by_cases h : restrict (toOverlap a) ρ ∈ U
    · have h₁ := he.2.1 (restrict (innerOverlap a) ρ) (by
        change restrict (toInner a) (restrict (innerOverlap a) ρ) ∈ U; rwa [inner_restrict])
      have h₂ := hf.2.1 (restrict (outerOverlap a) ρ) (by
        change restrict (toOuter a) (restrict (outerOverlap a) ρ) ∈ U; rwa [outer_restrict])
      exact h₁.trans h₂.symm
    · have h₁ := he.2.2 (restrict (innerOverlap a) ρ) (by
        change restrict (toInner a) (restrict (innerOverlap a) ρ) ∉ U; rwa [inner_restrict])
      have h₂ := hf.2.2 (restrict (outerOverlap a) ρ) (by
        change restrict (toOuter a) (restrict (outerOverlap a) ρ) ∉ U; rwa [outer_restrict])
      exact h₁.trans h₂.symm
  let ε : ℝ := (1/100) / (‖(1:Inner a)‖ + ‖(1:Outer a)‖ + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hscale : ε * (‖(1:Inner a)‖ + ‖(1:Outer a)‖ + 1) = 1/100 := div_mul_cancel₀ _ (by positivity)
  have hi : ε * ‖(1:Inner a)‖ ≤ 1/100 := by
    rw [← hscale]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (1:Outer a)]) hε.le
  have ho : ε * ‖(1:Outer a)‖ ≤ 1/100 := by
    rw [← hscale]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (1:Inner a)]) hε.le
  obtain ⟨c, hci, hco⟩ := approximate_pair a e f hmatch hε
  have hclose (φ : characterSpace ℂ A) : ‖φ c - (if φ ∈ U then 1 else 0)‖ ≤ 1/100 := by
    rcases le_total ‖φ a‖ 1 with ha | ha
    · obtain ⟨ψ, hψ⟩ := lift_inner a φ ha
      rw [← hψ]
      refine eval_close ψ (toInner a c) e _ ?_ hci hi
      split_ifs with h
      · exact he.2.1 ψ h
      · exact he.2.2 ψ h
    · obtain ⟨ψ, hψ⟩ := lift_outer a φ ha
      rw [← hψ]
      refine eval_close ψ (toOuter a c) f _ ?_ hco ho
      split_ifs with h
      · exact hf.2.1 ψ h
      · exact hf.2.2 ψ h
  obtain ⟨g, hg, hval⟩ := Spectral.sharpen c (fun φ => by
    by_cases h : φ ∈ U
    · exact Or.inr (by simpa only [if_pos h] using hclose φ)
    · exact Or.inl (by simpa only [if_neg h, sub_zero] using hclose φ))
  exact ⟨g, hg, fun φ h => (hval φ).2 (by simpa only [if_pos h] using hclose φ),
    fun φ h => (hval φ).1 (by simpa only [if_neg h, sub_zero] using hclose φ)⟩

private theorem inner_distinguishes (a : A) (l : List A) (U : Set (characterSpace ℂ A))
    (h : Distinguishes (a :: l) U) :
    Distinguishes (l.map (toInner a)) (restrict (toInner a) ⁻¹' U) := by
  intro φ hφ ψ hψ
  obtain ⟨b, hb, h₁, h₂⟩ := h _ hφ _ hψ
  rcases List.mem_cons.mp hb with rfl | hb
  · exact False.elim ((not_lt_of_ge (inner_bound b ψ)) h₂)
  · exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, h₁, h₂⟩

private theorem outer_distinguishes (a : A) (l : List A) (U : Set (characterSpace ℂ A))
    (h : Distinguishes (a :: l) U) :
    Distinguishes (l.map (toOuter a)) (restrict (toOuter a) ⁻¹' U) := by
  intro φ hφ ψ hψ
  obtain ⟨b, hb, h₁, h₂⟩ := h _ hφ _ hψ
  rcases List.mem_cons.mp hb with rfl | hb
  · exact False.elim ((not_lt_of_ge (outer_bound b φ)) h₁)
  · exact ⟨_, List.mem_map.mpr ⟨b, hb, rfl⟩, h₁, h₂⟩

private theorem interpolate_n (n : ℕ) : ∀ (B : Type u) [NormedCommRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (l : List B), l.length ≤ n →
    ∀ U : Set (characterSpace ℂ B), Distinguishes l U → ∃ e : B, Realizes U e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ _ l hlen U hd
    cases l with
    | nil =>
      by_cases h : U.Nonempty
      · obtain ⟨φ, hφ⟩ := h
        have hU (ψ : characterSpace ℂ B) : ψ ∈ U := by
          by_contra hψ
          obtain ⟨_, hx, _⟩ := hd _ hφ _ hψ
          exact List.not_mem_nil hx
        exact ⟨1, IsIdempotentElem.one, fun _ _ => map_one _, fun ψ hψ => (hψ (hU ψ)).elim⟩
      · exact ⟨0, IsIdempotentElem.zero, fun φ hφ => (h ⟨φ,hφ⟩).elim, fun _ _ => map_zero _⟩
    | cons a l =>
      have hn : l.length < n := by simpa only [List.length_cons, Nat.succ_le_iff] using hlen
      obtain ⟨e, he⟩ := ih l.length hn (Inner a) (l.map (toInner a)) (by simp) _
        (inner_distinguishes a l U hd)
      obtain ⟨f, hf⟩ := ih l.length hn (Outer a) (l.map (toOuter a)) (by simp) _
        (outer_distinguishes a l U hd)
      exact glue_realizations a U e f he hf

theorem shilov : ClopenInterpolation A := by
  intro U hU
  obtain ⟨l, hl⟩ := finite_cuts U hU
  exact interpolate_n l.length A l le_rfl U hl

end PrimeHull
end

namespace OMA.Mo332892

open OMA.S_mo_332892 Filter Topology

open OMA.S_mo_332892 Set Metric Filter Function Complex
open scoped Topology BigOperators NNReal ENNReal ContDiff

noncomputable section

abbrev Point (n : ℕ) := Fin n → ℂ

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

private def polynomialRestriction (u : C(X, Point n)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] C(X, ℂ) :=
  MvPolynomial.aeval fun j => ⟨fun x => u x j, (continuous_apply j).comp u.continuous⟩

private lemma polynomialRestriction_apply (u : C(X, Point n))
    (P : MvPolynomial (Fin n) ℂ) (x : X) :
    polynomialRestriction u P x = MvPolynomial.eval (u x) P := by
  change ((ContinuousMap.evalAlgHom ℂ ℂ x).comp (polynomialRestriction u)) P = _
  rw [polynomialRestriction, MvPolynomial.comp_aeval, ← MvPolynomial.aeval_eq_eval]
  rfl

private def polynomialClosure [CompactSpace X] (u : C(X, Point n)) : Subalgebra ℂ C(X, ℂ) :=
  (polynomialRestriction u).range.topologicalClosure

private lemma mem_polynomialClosure_iff [CompactSpace X] {u : C(X, Point n)} {g : C(X, ℂ)} :
    g ∈ polynomialClosure u ↔ ∀ ε > (0 : ℝ), ∃ P : MvPolynomial (Fin n) ℂ,
      ∀ x, ‖MvPolynomial.eval (u x) P - g x‖ < ε := by
  change g ∈ closure (Set.range (polynomialRestriction u)) ↔ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := h ε hε
    refine ⟨P, fun x => ?_⟩
    rw [← polynomialRestriction_apply u P x]
    have hd : ‖polynomialRestriction u P - g‖ < ε := by
      rwa [dist_comm, dist_eq_norm] at hP
    exact ((polynomialRestriction u P - g).norm_coe_le_norm x).trans_lt hd
  · intro h ε hε
    obtain ⟨P, hP⟩ := h (ε / 2) (half_pos hε)
    refine ⟨_, ⟨P, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun x => ?_)
      (half_lt_self hε)
    change ‖polynomialRestriction u P x - g x‖ ≤ ε / 2
    rw [polynomialRestriction_apply]
    exact (hP x).le

private lemma continuousLinearMap_circleIntegral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (sphere c R)) :
    L (∮ z in C(c, R), f z) = ∮ z in C(c, R), L (f z) := by
  have hcomp : Continuous (fun t => f (circleMap c R t)) :=
    hf.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere c hR)
  have hcont : Continuous (fun t => deriv (circleMap c R) t • f (circleMap c R t)) := by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).smul hcomp
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)]
  simp only [map_smul]

private lemma entire_approx_closedBall (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (f : Point n → ℂ) (hf : Differentiable ℂ f) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z ∈ closedBall (0 : Point n) B,
      ‖MvPolynomial.eval z P - f z‖ < ε := by
  induction n generalizing ε with
  | zero =>
    refine ⟨MvPolynomial.C (f 0), fun z _ => ?_⟩
    rw [Subsingleton.elim z 0, MvPolynomial.eval_C, sub_self, norm_zero]
    exact hε
  | succ n ih =>
    let S := closedBall (0 : Point n) B
    let T := closedBall (0 : Point (n + 1)) B
    let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let u : C(S, Point n) := ⟨Subtype.val, continuous_subtype_val⟩
    let v : C(T, Point (n + 1)) := ⟨Subtype.val, continuous_subtype_val⟩
    let A := polynomialClosure u
    let : CompleteSpace A :=
      (polynomialRestriction u).range.isClosed_topologicalClosure.completeSpace_coe
    let slice : ℂ → C(S, ℂ) := fun w =>
      ⟨fun z => f (Fin.cons w (u z)), by
        refine hf.continuous.comp ?_
        exact continuous_pi fun i => Fin.cases continuous_const
          (fun j => (continuous_apply j).comp u.continuous) i⟩
    have hslice : Continuous slice := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      refine hf.continuous.comp (continuous_pi fun i => ?_)
      exact Fin.cases continuous_fst
        (fun j => (continuous_apply j).comp (u.continuous.comp continuous_snd)) i
    have hmem (w : ℂ) : slice w ∈ A := by
      refine mem_polynomialClosure_iff.2 fun e he => ?_
      have hdiff : Differentiable ℂ (fun z : Point n => f (Fin.cons w z)) := by
        refine hf.comp (differentiable_pi.2 fun i => ?_)
        exact Fin.cases (differentiable_const w)
          (fun j => (differentiable_apply j : Differentiable ℂ (fun x : Point n => x j))) i
      obtain ⟨P, hP⟩ := ih _ hdiff e he
      exact ⟨P, fun z => hP z.1 z.2⟩
    let F : ℂ → A := fun w => ⟨slice w, hmem w⟩
    have hF : Continuous F := hslice.subtype_mk hmem
    let R : ℝ≥0 := ⟨B + 1, by linarith⟩
    have hR : 0 < R := by change 0 < B + 1; linarith
    have hformula (w : ℂ) (hw : w ∈ ball 0 (R : ℝ)) :
        (2 * Real.pi * I : ℂ)⁻¹ • (∮ z in C(0, (R : ℝ)), (z - w)⁻¹ • F z) = F w := by
      apply Subtype.ext
      ext y
      let L : A →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ y).comp A.toSubmodule.subtypeL
      change L ((2 * Real.pi * I : ℂ)⁻¹ • (∮ z in C(0, (R : ℝ)), (z - w)⁻¹ • F z)) = L (F w)
      rw [map_smul, continuousLinearMap_circleIntegral L (by exact_mod_cast hR.le)]
      · simp_rw [map_smul]
        refine DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul ?_ hw
        apply Differentiable.diffContOnCl
        change Differentiable ℂ (fun z : ℂ => f (Fin.cons z (u y)))
        refine hf.comp (differentiable_pi.2 fun i => ?_)
        exact Fin.cases differentiable_id (fun j => differentiable_const (u y j)) i
      · refine ((continuous_id.sub continuous_const).continuousOn.inv₀ ?_).smul hF.continuousOn
        intro z hz
        exact sub_ne_zero.2 (ne_of_mem_of_not_mem hz (ne_of_lt hw))
    let p := cauchyPowerSeries F 0 R
    have hp : HasFPowerSeriesOnBall F p 0 R := by
      refine (hasFPowerSeriesOn_cauchy_integral hF.continuousOn.circleIntegrable' hR).congr ?_
      intro w hw
      exact hformula w (by simpa using hw)
    let r : ℝ≥0 := ⟨B + 1 / 2, by linarith⟩
    have hr : (r : ℝ≥0∞) < (R : ℝ≥0∞) := by
      exact_mod_cast (show (r : ℝ) < (R : ℝ) by change B + 1 / 2 < B + 1; linarith)
    have hconv := hp.tendstoUniformlyOn hr
    rw [Metric.tendstoUniformlyOn_iff] at hconv
    obtain ⟨N, hN⟩ := (hconv (ε / 2) (half_pos hε)).exists
    let head : C(T, ℂ) := ⟨fun z => v z 0, (continuous_apply 0).comp v.continuous⟩
    have htailmem (z : T) : Fin.tail (v z) ∈ S := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
      exact fun j => (norm_le_pi_norm (v z) j.succ).trans (mem_closedBall_zero_iff.mp z.2)
    let tail : C(T, S) := ⟨fun z => ⟨Fin.tail (v z), htailmem z⟩,
      (continuous_pi fun j : Fin n => (continuous_apply j.succ).comp v.continuous).subtype_mk htailmem⟩
    let c : ℕ → A := fun k => p k (fun _ => 1)
    let q : C(T, ℂ) := ∑ k ∈ Finset.range N, head ^ k * (c k : C(S, ℂ)).comp tail
    have hhead : head ∈ polynomialClosure v := by
      apply Subalgebra.le_topologicalClosure
      refine ⟨MvPolynomial.X 0, ?_⟩
      ext z
      simp [polynomialRestriction_apply, head]
    have htail (a : A) : (a : C(S, ℂ)).comp tail ∈ polynomialClosure v := by
      refine map_mem_closure (f := fun g : C(S, ℂ) => g.comp tail)
        (ContinuousMap.continuous_precomp tail) a.property ?_
      rintro _ ⟨P, rfl⟩
      refine ⟨MvPolynomial.rename Fin.succ P, ?_⟩
      ext z
      change polynomialRestriction v (MvPolynomial.rename Fin.succ P) z =
        polynomialRestriction u P (tail z)
      rw [polynomialRestriction_apply, polynomialRestriction_apply, MvPolynomial.eval_rename]
      rfl
    have hq : q ∈ polynomialClosure v :=
      (polynomialClosure v).sum_mem fun k _ =>
        (polynomialClosure v).mul_mem ((polynomialClosure v).pow_mem hhead k) (htail (c k))
    obtain ⟨P, hP⟩ := mem_polynomialClosure_iff.1 hq (ε / 2) (half_pos hε)
    refine ⟨P, fun z hz => ?_⟩
    let t : T := ⟨z, hz⟩
    have hhead_ball : head t ∈ ball 0 (r : ℝ) := by
      rw [mem_ball_zero_iff]
      exact (norm_le_pi_norm z 0).trans_lt ((mem_closedBall_zero_iff.mp hz).trans_lt
        (by change B < B + 1 / 2; linarith))
    have hN' := hN (head t) hhead_ball
    rw [dist_comm, dist_eq_norm, zero_add] at hN'
    let L : A →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ (tail t)).comp A.toSubmodule.subtypeL
    have hL (a : A) : ‖L a‖ ≤ ‖a‖ := (a : C(S, ℂ)).norm_coe_le_norm (tail t)
    have hqeval : L (p.partialSum N (head t)) = q t := by
      rw [FormalMultilinearSeries.partialSum, map_sum]
      change (∑ k ∈ Finset.range N, L (p k (fun _ => head t))) = _
      simp only [q, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
        ContinuousMap.comp_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hscale := (p k).map_smul_univ (fun _ : Fin k => head t) (fun _ => (1 : ℂ))
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at hscale
      rw [hscale, map_smul, smul_eq_mul]
      rfl
    have hFeval : L (F (head t)) = f z := by
      change f (Fin.cons (z 0) (Fin.tail z)) = f z
      rw [Fin.cons_self_tail]
    have hfq : ‖q t - f z‖ < ε / 2 := by
      rw [← hqeval, ← hFeval, ← map_sub]
      exact (hL _).trans_lt hN'
    have hbound := norm_sub_le_norm_sub_add_norm_sub (MvPolynomial.eval z P) (q t) (f z)
    have hPt : ‖MvPolynomial.eval z P - q t‖ < ε / 2 := hP t
    linarith

private lemma entire_approx {f : Point n → ℂ} (hf : Differentiable ℂ f)
    {K : Set (Point n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z ∈ K, ‖MvPolynomial.eval z P - f z‖ < ε := by
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : Point n)
  obtain ⟨P, hP⟩ := entire_approx_closedBall n (le_max_right B 0) f hf ε hε
  exact ⟨P, fun z hz => hP z (closedBall_subset_closedBall (le_max_left B 0) (hB hz))⟩

def PolynomialLeftInverseApproximation (φ : Point n → Point n) : Prop :=
  ∀ (K : Set (Point n)), IsCompact K → ∀ ε > (0 : ℝ),
    ∃ P : Fin n → MvPolynomial (Fin n) ℂ,
      ∀ z ∈ K, ‖(fun i => MvPolynomial.eval (φ z) (P i)) - z‖ < ε

private lemma entire_contDiff_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : Point n → E} (hf : Differentiable ℂ f) : ContDiff ℂ 1 f := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiff_succ_iff_fderiv_apply]
  refine ⟨hf, by simp, fun v => contDiff_zero.2 ?_⟩
  have hline (z : Point n) : Differentiable ℂ (fun t : ℂ => f (z + t • v)) :=
    hf.comp ((differentiable_const z).add (differentiable_id.smul_const v))
  have hderiv (z : Point n) : deriv (fun t : ℂ => f (z + t • v)) 0 = fderiv ℂ f z v := by
    have hd : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
      simpa only [zero_smul, add_zero] using (hf z).hasFDerivAt
    exact (hd.comp_hasDerivAt 0 (by simpa using
      ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z)).deriv
  have heq : (fun z => fderiv ℂ f z v) = fun z => (2 * Real.pi * I : ℂ)⁻¹ •
      (∮ ζ in C(0, (1 : ℝ)), (1 / (ζ - 0) ^ 2) • f (z + ζ • v)) := by
    funext z
    rw [((hline z).diffContOnCl (s := ball 0 1)).deriv_eq_smul_circleIntegral one_pos,
      hderiv, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  rw [heq]
  unfold circleIntegral
  simp only [deriv_circleMap, sub_zero]
  refine continuous_const.smul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) ?_ 0 (2 * Real.pi))
  have hcircle : Continuous (fun t : Point n × ℝ => circleMap 0 1 t.2) :=
    (continuous_circleMap 0 1).comp continuous_snd
  refine (hcircle.mul continuous_const).smul
    ((continuous_const.div (hcircle.pow 2) fun t =>
       pow_ne_zero _ (circleMap_ne_center (by norm_num))).smul
      (hf.continuous.comp (continuous_fst.add (hcircle.smul continuous_const))))

private lemma injective_of_polynomialLeftInverseApproximation {φ : Point n → Point n}
    (h : PolynomialLeftInverseApproximation φ) : Injective φ := by
  intro x y hxy
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨P, hP⟩ := h {x, y} (isCompact_singleton.insert x) (‖x - y‖ / 2) (half_pos hpos)
  let z : Point n := fun i => MvPolynomial.eval (φ y) (P i)
  have hx := hP x (by simp)
  have hy := hP y (by simp)
  rw [hxy, norm_sub_rev] at hx
  have hub := norm_sub_le_norm_sub_add_norm_sub x z y
  change ‖x - z‖ < ‖x - y‖ / 2 at hx
  change ‖z - y‖ < ‖x - y‖ / 2 at hy
  linarith

private lemma injective_fderiv_of_polynomialLeftInverseApproximation {φ : Point n → Point n}
    (hφ : Differentiable ℂ φ) (h : PolynomialLeftInverseApproximation φ) (x : Point n) :
    Injective (fderiv ℂ φ x) := by
  apply (fderiv ℂ φ x).toLinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  change fderiv ℂ φ x v = 0 at hv
  by_contra hv0
  let line : ℂ → Point n := fun t => x + t • v
  have hline (t : ℂ) : HasDerivAt line v t := by
    simpa [line] using ((hasDerivAt_id t).smul_const v).const_add x
  let ε := ‖v‖ / 2
  obtain ⟨P, hP⟩ := h (line '' closedBall 0 1)
    ((isCompact_closedBall _ _).image (continuous_iff_continuousAt.2 fun t => (hline t).continuousAt)) ε
    (half_pos (norm_pos_iff.2 hv0))
  let poly : Point n → Point n := fun z i => MvPolynomial.eval z (P i)
  have hpoly : Differentiable ℂ poly := differentiable_pi.2 fun i =>
    fun z => (((AnalyticOnNhd.eval_mvPolynomial (P i)) z (mem_univ z)).differentiableAt)
  let err : ℂ → Point n := fun t => poly (φ (line t)) - line t
  have herr (t : ℂ) : HasDerivAt err
      (fderiv ℂ poly (φ (line t)) (fderiv ℂ φ (line t) v) - v) t :=
    (((hpoly _).hasFDerivAt.comp_hasDerivAt t
      ((hφ _).hasFDerivAt.comp_hasDerivAt t (hline t))).sub (hline t))
  have hd0 : deriv err 0 = -v := by
    rw [(herr 0).deriv, show line 0 = x by simp [line], hv, map_zero, zero_sub]
  have hbound : ‖deriv err 0‖ ≤ ε := by
    simpa using (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := 1) one_pos
      ((show Differentiable ℂ err from fun t => (herr t).differentiableAt).diffContOnCl)
      fun t ht => (hP _ (mem_image_of_mem _ (sphere_subset_closedBall ht))).le)
  rw [hd0, norm_neg] at hbound
  exact (not_le_of_gt (half_lt_self (norm_pos_iff.2 hv0))) hbound

private lemma polynomialLeftInverseApproximation_of_runge {U : Set (Point n)}
    {φ ψ : Point n → Point n} (hφ : Differentiable ℂ φ) (hψ : DifferentiableOn ℂ ψ U)
    (hm : ∀ z, φ z ∈ U) (hl : LeftInverse ψ φ) (h : IsRunge U) :
    PolynomialLeftInverseApproximation φ := by
  intro K hK ε hε
  have happrox (i : Fin n) : ∃ P : MvPolynomial (Fin n) ℂ,
      ∀ z ∈ K, ‖MvPolynomial.eval (φ z) P - z i‖ < ε / 2 := by
    have hdiff : DifferentiableOn ℂ (fun w => ψ w i) U := differentiableOn_pi.mp hψ i
    obtain ⟨p, hp⟩ := h _ hdiff (φ '' K) (hK.image hφ.continuous) (by rintro _ ⟨z, -, rfl⟩; exact hm z)
    obtain ⟨N, hN⟩ := hp (ε / 2) (half_pos hε)
    refine ⟨p N, fun z hz => ?_⟩
    simpa only [hl z] using hN N le_rfl (φ z) (mem_image_of_mem _ hz)
  choose P hP using happrox
  refine ⟨P, fun z hz => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact (pi_norm_le_iff_of_nonneg (half_pos hε).le).2 (fun i => (hP i z hz).le)

private lemma continuous_injective_separates_compact {φ : Point n → Point n} (hφ : Continuous φ)
    (hinj : Injective φ) {L : Set (Point n)} (hL : IsCompact L) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x ∈ L, ∀ y ∈ L, dist x y ≥ r → δ ≤ dist (φ x) (φ y) := by
  let S := (L ×ˢ L) ∩ {p : Point n × Point n | r ≤ dist p.1 p.2}
  have hS : IsCompact S := (hL.prod hL).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne
      (((hφ.comp continuous_fst).dist (hφ.comp continuous_snd)).continuousOn)
    refine ⟨dist (φ p.1) (φ p.2), dist_pos.mpr (fun eq => ?_), fun x hx y hy hxy => ?_⟩
    · have h := hp.2
      change r ≤ dist p.1 p.2 at h
      rw [hinj eq, dist_self] at h
      exact hr.not_ge h
    · exact hmin (show (x, y) ∈ S from ⟨⟨hx, hy⟩, hxy⟩)
  · exact ⟨1, one_pos, fun x hx y hy hxy => False.elim (hne ⟨(x, y), ⟨hx, hy⟩, hxy⟩)⟩

def polynomialHull (K : Set (Point n)) : Set (Point n) :=
  {w | ∀ (p : MvPolynomial (Fin n) ℂ) (b : ℝ),
    (∀ x ∈ K, ‖MvPolynomial.eval x p‖ ≤ b) → ‖MvPolynomial.eval w p‖ ≤ b}

private lemma differentiable_polynomialEval (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z => MvPolynomial.eval z p) :=
  fun z => (AnalyticOnNhd.eval_mvPolynomial p z (mem_univ z)).differentiableAt

theorem analyticDisc_subset_polynomialHull {K : Set (Point n)} {g : ℂ → Point n} {U : Set ℂ}
    (hU : Bornology.IsBounded U) (hg : DiffContOnCl ℂ g U)
    (hmap : MapsTo g (frontier U) K) : MapsTo g (closure U) (polynomialHull K) := by
  intro t ht p b hb
  let F := fun w : ℂ => MvPolynomial.eval (g w) p
  have hd : DiffContOnCl ℂ F U := ⟨
    (differentiable_polynomialEval p).comp_differentiableOn hg.differentiableOn,
    (differentiable_polynomialEval p).continuous.comp_continuousOn hg.continuousOn⟩
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hU hd (fun w hw => hb _ (hmap hw)) ht

private lemma polynomial_norm_eq_of_disc_boundary {K : Set (Point n)}
    {g : ℂ → Point n} {U : Set ℂ} {z b : ℂ} {p : MvPolynomial (Fin n) ℂ}
    (ho : IsOpen U) (hc : IsPreconnected U) (hg : DiffContOnCl ℂ g U)
    (hmap : MapsTo g (closure U) (polynomialHull K)) (hz : z ∈ U) (hb : b ∈ closure U)
    (hmax : IsMaxOn (fun w => ‖MvPolynomial.eval w p‖) K (g z)) :
    ‖MvPolynomial.eval (g b) p‖ = ‖MvPolynomial.eval (g z) p‖ := by
  let F := fun t : ℂ => MvPolynomial.eval (g t) p
  have hd : DiffContOnCl ℂ F U := ⟨
    (differentiable_polynomialEval p).comp_differentiableOn hg.differentiableOn,
    (differentiable_polynomialEval p).continuous.comp_continuousOn hg.continuousOn⟩
  have hM : IsMaxOn (norm ∘ F) U z := fun t ht =>
    hmap (subset_closure ht) p _ (fun w hw => hmax hw)
  exact Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn hc ho hd hz hM hb

theorem polynomialHull_eq_of_disc_transfer {K Y : Set (Point n)} (hK : IsCompact K)
    (hY : Y ⊆ K)
    (hdiscs : ∀ w ∈ K \ Y, ∃ (U : Set ℂ) (g : ℂ → Point n) (z b : ℂ),
      IsOpen U ∧ IsPreconnected U ∧ DiffContOnCl ℂ g U ∧ MapsTo g (closure U) (polynomialHull K) ∧
      z ∈ U ∧ g z = w ∧ b ∈ closure U ∧ g b ∈ Y) :
    polynomialHull Y = polynomialHull K := by
  refine Subset.antisymm (fun _ hw p a h => hw p a (fun x hx => h x (hY hx))) ?_
  intro w hw p a h
  apply hw p a
  intro v hv
  obtain ⟨w₀, hw₀, hmax⟩ := hK.exists_isMaxOn ⟨v, hv⟩
    (differentiable_polynomialEval p).continuous.norm.continuousOn
  apply (hmax hv).trans
  by_cases hmem : w₀ ∈ Y
  · exact h w₀ hmem
  · obtain ⟨U, g, z, b, ho, hc, hg, hmaps, hz, rfl, hb, hgb⟩ :=
      hdiscs w₀ ⟨hw₀, hmem⟩
    exact (polynomial_norm_eq_of_disc_boundary ho hc hg hmaps hz hb hmax).symm.le.trans (h _ hgb)

private lemma entire_norm_bound_on_polynomialHull {K : Set (Point n)} (hK : IsCompact K)
    {w : Point n} (hw : w ∈ polynomialHull K) {f : Point n → ℂ}
    (hf : Differentiable ℂ f) {b : ℝ} (hb : ∀ z ∈ K, ‖f z‖ ≤ b) : ‖f w‖ ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, hp⟩ := entire_approx hf (hK.insert w) (half_pos hε)
  have hpK (z : Point n) (hz : z ∈ K) : ‖MvPolynomial.eval z p‖ ≤ b + ε / 2 := by
    have hdiff := hp z (mem_insert_of_mem _ hz)
    have hn := norm_le_norm_sub_add (MvPolynomial.eval z p) (f z)
    linarith [hb z hz]
  have hpw := hw p (b + ε / 2) hpK
  have hdiff := hp w (mem_insert w K)
  rw [norm_sub_rev] at hdiff
  have hn := norm_le_norm_sub_add (f w) (MvPolynomial.eval w p)
  linarith

theorem image_polynomialHull_subset {φ : Point n → Point n} (hφ : Differentiable ℂ φ)
    {K : Set (Point n)} (hK : IsCompact K) :
    φ '' polynomialHull K ⊆ polynomialHull (φ '' K) := by
  rintro _ ⟨w, hw, rfl⟩ p b hb
  exact entire_norm_bound_on_polynomialHull hK hw ((differentiable_polynomialEval p).comp hφ)
    (fun z hz => hb (φ z) (mem_image_of_mem _ hz))

private lemma exists_preimage_in_polynomialHull {φ : Point n → Point n}
    (hφ : Differentiable ℂ φ) {K : Set (Point n)} (hK : IsCompact K)
    (happrox : ∀ ε > (0 : ℝ), ∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
      ∀ z ∈ K, ‖(fun i => MvPolynomial.eval (φ z) (Q i)) - z‖ < ε)
    {w : Point n} (hw : w ∈ polynomialHull (φ '' K)) : w ∈ φ '' polynomialHull K := by
  let r (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have hr (m : ℕ) : 0 < r m := by dsimp [r]; positivity
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, r m < ε := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm => lt_of_le_of_lt ?_ hN⟩
    have hmN : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    exact one_div_le_one_div_of_le (by positivity) hmN
  choose Q hQ using fun m => happrox (r m) (hr m)
  let q (m : ℕ) (z : Point n) : Point n := fun i => MvPolynomial.eval z (Q m i)
  have hqDiff (m : ℕ) : Differentiable ℂ (q m) :=
    differentiable_pi.2 fun i => differentiable_polynomialEval (Q m i)
  have hwCauchy : CauchySeq (fun m => q m w) := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N, hN⟩ := hsmall (ε / 4) (by positivity)
    refine ⟨N, fun j hj k hk => ?_⟩
    have hbound : ‖q j w - q k w‖ ≤ ε / 2 := by
      apply (pi_norm_le_iff_of_nonneg (half_pos hε).le).2
      intro i
      change ‖MvPolynomial.eval w (Q j i) - MvPolynomial.eval w (Q k i)‖ ≤ ε / 2
      rw [← map_sub]
      refine hw _ _ ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [map_sub]
      calc
        ‖q j (φ z) i - q k (φ z) i‖ ≤
            ‖q j (φ z) - z‖ + ‖q k (φ z) - z‖ := by
          have h := norm_sub_le_norm_sub_add_norm_sub (q j (φ z) i) (z i) (q k (φ z) i)
          rw [norm_sub_rev (z i)] at h
          exact h.trans (add_le_add (norm_le_pi_norm (q j (φ z) - z) i)
            (norm_le_pi_norm (q k (φ z) - z) i))
        _ ≤ ε / 2 := by linarith [hQ j z hz, hQ k z hz, hN j hj, hN k hk]
    exact (dist_eq_norm _ _).trans_le hbound |>.trans_lt (half_lt_self hε)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hwCauchy
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : Point n)
  have transfer {f g : Point n → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
      {b : ℝ} (hb : ∀ z ∈ K, ‖f z - g (φ z)‖ ≤ b) : ‖f y - g w‖ ≤ b := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hUC := (isCompact_closedBall (0 : Point n) (B + 1)).uniformContinuousOn_of_continuous
      hf.continuous.continuousOn
    obtain ⟨δ, hδ, hδbound⟩ := Metric.uniformContinuousOn_iff.1 hUC ε hε
    obtain ⟨N, hN⟩ := hsmall (min 1 δ) (lt_min one_pos hδ)
    have hv (m : ℕ) (hm : N ≤ m) (z : Point n) (hz : z ∈ K) :
        ‖f (q m (φ z)) - g (φ z)‖ ≤ b + ε := by
      have hdist : dist (q m (φ z)) z < min 1 δ := by
        rw [dist_eq_norm]
        exact (hQ m z hz).trans (hN m hm)
      have hzB := hB hz
      have hzB' := closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) hzB
      have hqB : q m (φ z) ∈ closedBall (0 : Point n) (B + 1) := by
        apply mem_closedBall.mpr
        have ht := dist_triangle (q m (φ z)) z 0
        have hnear := hdist.trans_le (min_le_left _ _)
        have hzdist := mem_closedBall.mp hzB
        linarith
      have hfnear := hδbound _ hqB _ hzB' (hdist.trans_le (min_le_right _ _))
      rw [dist_eq_norm] at hfnear
      linarith [norm_sub_le_norm_sub_add_norm_sub (f (q m (φ z))) (f z) (g (φ z)), hb z hz]
    have ht : Tendsto (fun m => ‖f (q m w) - g w‖) atTop (𝓝 ‖f y - g w‖) :=
      ((hf.continuous.continuousAt.tendsto.comp hy).sub tendsto_const_nhds).norm
    apply le_of_tendsto ht
    exact eventually_atTop.2 ⟨N, fun m hm =>
      entire_norm_bound_on_polynomialHull (hK.image hφ.continuous) hw
        ((hf.comp (hqDiff m)).sub hg) (by rintro _ ⟨z, hz, rfl⟩; exact hv m hm z hz)⟩
  refine ⟨y, fun p b hb => ?_, ?_⟩
  · simpa only [sub_zero] using
      transfer (differentiable_polynomialEval p) (differentiable_const (0 : ℂ))
        (by simpa only [sub_zero] using hb)
  · funext i
    have h := transfer (f := fun z => φ z i) (g := fun z => z i)
      (differentiable_pi.1 hφ i) (differentiable_apply i) (b := 0) (by simp)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem polynomialHull_image_eq_of_polynomialLeftInverseApproximation
    {φ : Point n → Point n} (hφ : Differentiable ℂ φ)
    (h : PolynomialLeftInverseApproximation φ) {K : Set (Point n)} (hK : IsCompact K) :
    polynomialHull (φ '' K) = φ '' polynomialHull K :=
  Subset.antisymm (fun _ hw => exists_preimage_in_polynomialHull hφ hK (h K hK) hw)
    (image_polynomialHull_subset hφ hK)

theorem polynomialHull_subset_of_isRunge_fatouBieberbach {U K : Set (Point n)}
    (hU : IsFatouBieberbach U) (hR : IsRunge U) (hK : IsCompact K) (hKU : K ⊆ U) :
    polynomialHull K ⊆ U := by
  obtain ⟨-, -, -, -, φ, ψ, hφ, hψ, hm, hl, hright⟩ := hU
  have hK' : IsCompact (ψ '' K) := hK.image_of_continuousOn (hψ.continuousOn.mono hKU)
  have himage : φ '' (ψ '' K) = K := by
    rw [image_image]
    exact image_congr (fun z hz => hright z (hKU hz)) |>.trans (image_id K)
  rw [← himage, polynomialHull_image_eq_of_polynomialLeftInverseApproximation hφ
    (polynomialLeftInverseApproximation_of_runge hφ hψ hm hl hR) hK']
  rintro _ ⟨z, _, rfl⟩
  exact hm z

open scoped Asymptotics

def evalTuple (P : Fin n → MvPolynomial (Fin n) ℂ) (z : Point n) : Point n :=
  fun i => MvPolynomial.eval z (P i)

private lemma differentiable_evalTuple (P : Fin n → MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (evalTuple P) :=
  differentiable_pi.2 fun i => differentiable_polynomialEval (P i)

def IsEntireChart (f : Point n → Point n) : Prop :=
  Differentiable ℂ f ∧ IsOpen (range f) ∧
    ∃ g : Point n → Point n, DifferentiableOn ℂ g (range f) ∧ LeftInverse g f

private lemma isFatouBieberbach_range_of_isEntireChart {f : Point n → Point n}
    (hf : IsEntireChart f) (hproper : range f ≠ univ) : IsFatouBieberbach (range f) := by
  obtain ⟨hd, hopen, g, hg, hleft⟩ := hf
  have hconn : IsPreconnected (range f) := by
    rw [← image_univ]
    exact isPreconnected_univ.image f hd.continuous.continuousOn
  refine ⟨hopen, hconn, ⟨f 0, mem_range_self 0⟩, hproper, f, g, hd, hg, mem_range_self, hleft, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [hleft z]

private lemma isEntireChart_comp_into_range {f g : Point n → Point n}
    (hf : IsEntireChart f) (hg : IsEntireChart g) (hsub : range g ⊆ range f)
    {ψ : Point n → Point n} (hψ : DifferentiableOn ℂ ψ (range f)) (hleft : LeftInverse ψ f) :
    IsEntireChart (ψ ∘ g) := by
  obtain ⟨hfd, _, _, _, _⟩ := hf
  obtain ⟨hgd, hgo, χ, hχ, hχg⟩ := hg
  have hfψ : ∀ w ∈ range f, f (ψ w) = w := by
    rintro _ ⟨z, rfl⟩
    rw [hleft z]
  have hrange : range (ψ ∘ g) = f ⁻¹' range g := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change f (ψ (g y)) ∈ range g
      rw [hfψ _ (hsub (mem_range_self y))]
      exact mem_range_self _
    · rintro ⟨y, hy⟩
      exact ⟨y, (congrArg ψ hy).trans (hleft x)⟩
  refine ⟨differentiableOn_univ.mp (hψ.comp hgd.differentiableOn fun z _ => hsub (mem_range_self z)),
    hrange ▸ hgo.preimage hfd.continuous, χ ∘ f, ?_, ?_⟩
  · exact hχ.comp hfd.differentiableOn (by rw [hrange]; exact fun _ hx => hx)
  · intro z
    simp only [comp_apply, hfψ _ (hsub (mem_range_self z)), hχg z]

theorem not_main_of_unavoidable_escaping_polynomialHulls
    {f : Point n → Point n} (hf : IsEntireChart f) (hproper : range f ≠ univ)
    {ι : Type*} (B : ι → Set (Point n))
    (hunavoidable : ∀ h : Point n → Point n, IsEntireChart h → ∃ i, B i ⊆ range h)
    (hescape : ∀ i, ∃ K ⊆ B i, IsCompact K ∧ ¬ polynomialHull (f '' K) ⊆ range f) :
    ¬ (type_of% @OMA.S_mo_332892.main) := by
  intro h
  obtain ⟨U, hU, hFB, hRunge⟩ := h n (range f)
    (isFatouBieberbach_range_of_isEntireChart hf hproper)
  have hChart := hFB
  obtain ⟨hUopen, _, _, _, g, χ, hgd, hχ, hmem, hχg, hright⟩ := hChart
  have hgU : range g = U := by
    ext w
    exact ⟨fun ⟨z, hz⟩ => hz ▸ hmem z, fun hw => ⟨χ w, hright w hw⟩⟩
  have hg : IsEntireChart g := ⟨hgd, hgU.symm ▸ hUopen, χ, hgU.symm ▸ hχ, hχg⟩
  have hsub : range g ⊆ range f := hgU.symm ▸ hU
  obtain ⟨hfd, hfopen, ψ, hψ, hleft⟩ := hf
  obtain ⟨i, hi⟩ := hunavoidable (ψ ∘ g)
    (isEntireChart_comp_into_range ⟨hfd, hfopen, ψ, hψ, hleft⟩ hg hsub hψ hleft)
  obtain ⟨K, hK, hKc, hbad⟩ := hescape i
  have himage : f '' K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := hi (hK hz)
    obtain ⟨x, hx⟩ := hsub (mem_range_self y)
    change f (ψ (g y)) ∈ U
    rw [← hx, hleft]
    exact hx ▸ hmem y
  exact hbad ((polynomialHull_subset_of_isRunge_fatouBieberbach hFB hRunge
    (hKc.image hfd.continuous) himage).trans hU)

private lemma exists_first_shell_contact {f : Point n → Point n} (hf : Continuous f)
    (hunbounded : ¬ Bornology.IsBounded (range f)) {R : ℝ} (hR : ‖f 0‖ < R) :
    ∃ x, ‖f x‖ = R ∧ MapsTo f (ball 0 ‖x‖) (ball 0 R) := by
  let S : Set (Point n) := {x | R ≤ ‖f x‖}
  have hSclosed : IsClosed S := isClosed_le continuous_const hf.norm
  have hSne : S.Nonempty := by
    by_contra h
    apply hunbounded
    refine (Metric.isBounded_iff_subset_closedBall (0 : Point n)).2 ⟨R, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine mem_closedBall_zero_iff.2 (le_of_lt ?_)
    exact lt_of_not_ge (fun hx => h ⟨x, hx⟩)
  obtain ⟨x, hx, hdist⟩ := hSclosed.exists_infDist_eq_dist hSne (0 : Point n)
  have hmin (z : Point n) (hz : z ∈ S) : ‖x‖ ≤ ‖z‖ := by
    have h := infDist_le_dist_of_mem hz (x := (0 : Point n))
    rw [hdist, dist_zero_left, dist_zero_left] at h
    exact h
  refine ⟨x, le_antisymm ?_ hx, ?_⟩
  · by_contra! hgt
    let F : ℝ → ℝ := fun t => ‖f (t • x)‖
    have hF : Continuous F := (hf.comp (continuous_id.smul continuous_const)).norm
    have hFr : R ∈ Icc (F 0) (F 1) := by
      exact ⟨by simpa [F] using hR.le, by simpa [F] using hgt.le⟩
    obtain ⟨t, ht, htR⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hF.continuousOn hFr
    have htlt : t < 1 := lt_of_le_of_ne ht.2 (by
      intro heq
      subst t
      exact hgt.ne' (by simpa [F] using htR))
    have hx0 : x ≠ 0 := by rintro rfl; exact hgt.not_gt hR
    have htx : t • x ∈ S := le_of_eq htR.symm
    have hlt : ‖t • x‖ < ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_lt_of_lt_one_left (norm_pos_iff.2 hx0) htlt
    exact hlt.not_ge (hmin _ htx)
  · intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    exact lt_of_not_ge (fun hzR => hz.not_ge (hmin _ hzR))

theorem exists_shell_contact_with_summable_margin
    {f : Point n → Point n} (hf : Continuous f) (hunbounded : ¬ Bornology.IsBounded (range f))
    {R δ : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hδ : Summable δ) (hδpos : ∀ i, 0 ≤ δ i)
    (N : ℕ) :
    ∃ i ≥ N, ∃ x, ‖f x‖ = R i ∧
      MapsTo f (ball 0 (‖x‖ + δ i)) (ball 0 (R (i + 1))) := by
  have hevent := hR.eventually (eventually_gt_atTop (‖f 0‖))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
  let N' := max N N₀
  have hchoice (k : ℕ) : ∃ x, ‖f x‖ = R (N' + k) ∧
      MapsTo f (ball 0 ‖x‖) (ball 0 (R (N' + k))) :=
    exists_first_shell_contact hf hunbounded
      (hN₀ _ ((le_max_right N N₀).trans (Nat.le_add_right N' k)))
  choose x hx hxmaps using hchoice
  by_contra! hfail
  have hgap (k : ℕ) : ‖x (k + 1)‖ ≤ ‖x k‖ + δ (N' + k) := by
    by_contra! hgt
    apply hfail (N' + k) ((le_max_left N N₀).trans (Nat.le_add_right N' k)) (x k) (hx k)
    exact (hxmaps (k + 1)).mono_left (ball_subset_ball hgt.le)
  have hsum : Summable (fun k => δ (N' + k)) := by
    simpa only [add_comm N'] using (summable_nat_add_iff N').2 hδ
  have htel (k : ℕ) :
      ‖x k‖ ≤ ‖x 0‖ + ∑ j ∈ Finset.range k, δ (N' + j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [hgap k]
  let B := ‖x 0‖ + ∑' j, δ (N' + j)
  have hbound (k : ℕ) : x k ∈ closedBall 0 B := by
    refine mem_closedBall_zero_iff.mpr ((htel k).trans (add_le_add_right ?_ _))
    exact Summable.sum_le_tsum (Finset.range k) (fun j _ => hδpos (N' + j)) hsum
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Point n) B).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hR.eventually (eventually_gt_atTop M))
  have hk' : M < R (N' + k) := hk _ (by omega)
  apply hk'.not_ge
  rw [← hx k]
  exact hM _ (hbound k)

theorem exists_finite_shell_centers (R ε : ℝ) (hε : 0 < ε) :
    ∃ A : Finset (Point n), (↑A : Set (Point n)) ⊆ sphere 0 R ∧
      ∀ y ∈ sphere (0 : Point n) R, ∃ a ∈ A, closedBall a (ε / 3) ⊆ ball y ε := by
  classical
  let S := sphere (0 : Point n) R
  have hcover : S ⊆ ⋃ y : S, ball (y : Point n) (ε / 3) :=
    fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (by positivity)⟩
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : Point n) R).elim_finite_subcover _
    (fun _ : S => isOpen_ball) hcover
  refine ⟨A.image Subtype.val, ?_, ?_⟩
  · intro a ha
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp ha
    exact hc ▸ c.2
  · intro y hy
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp (hA hy)
    refine ⟨a.val, Finset.mem_image.mpr ⟨a, ha, rfl⟩, fun z hz => ?_⟩
    have ha' : dist (a : Point n) y < ε / 3 := by
      simpa only [dist_comm] using mem_ball.mp hya
    rw [mem_ball]
    linarith [dist_triangle z (a : Point n) y, mem_closedBall.mp hz]

private lemma exists_normalized_log_on_ball {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hnz : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, g z = g 0 * Complex.exp (L z) := by
  have hq : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball 0 R) :=
    (hg.deriv isOpen_ball).div hg hnz
  obtain ⟨L, hL0, hLd⟩ := hq.isExactOn_ball.with_val_at 0 0
  let k : ℂ → ℂ := fun z => Complex.exp (-L z) * g z
  have hkd (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : HasDerivAt k 0 z := by
    have h1 : HasDerivAt (fun w => Complex.exp (-L w))
        (Complex.exp (-L z) * -(deriv g z / g z)) z := (hLd z hz).neg.cexp
    have h2 := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd := h1.mul h2
    have hzero : Complex.exp (-L z) * -(deriv g z / g z) * g z +
        Complex.exp (-L z) * deriv g z = 0 := by
      field_simp [hnz z hz]
      ring
    rwa [hzero] at hd
  refine ⟨L, hL0, fun z hz => (hLd z hz).differentiableAt.differentiableWithinAt, ?_⟩
  intro z hz
  have hk : k z = k 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected
    (fun w hw => (hkd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hkd w hw).deriv) hz (mem_ball_self hR)
  have hval : Complex.exp (-L z) * g z = g 0 := by simpa [k, hL0] using hk
  calc
    g z = (Complex.exp (L z) * Complex.exp (-L z)) * g z := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = g 0 * Complex.exp (L z) := by rw [mul_assoc, hval, mul_comm]

theorem exists_lower_norm_one_of_bounded_nonvanishing {R m M : ℝ}
    (hR : 1 < R) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ η > (0 : ℝ), ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) →
      (∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 ∧ ‖g z‖ ≤ M) →
      m ≤ ‖g 0‖ → η ≤ ‖g 1‖ := by
  let A := 1 + Real.log (M / m)
  have hA : 0 < A := by
    dsimp [A]
    have h := Real.log_nonneg ((le_div_iff₀ hm).mpr (by simpa using hmM))
    linarith
  refine ⟨m * Real.exp (-(2 * A / (R - 1))), by positivity, fun g hg hbound hg0 => ?_⟩
  obtain ⟨L, hL0, hL, hLe⟩ := exists_normalized_log_on_ball (zero_lt_one.trans hR) hg
    (fun z hz => (hbound z hz).1)
  have hLre (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : (L z).re < A := by
    have hv : ‖g z‖ = ‖g 0‖ * Real.exp (L z).re := by
      rw [hLe z hz, norm_mul, Complex.norm_exp]
    have he : Real.exp (L z).re ≤ M / m := (le_div_iff₀ hm).2 (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hg0 (Real.exp_pos _).le).trans (hv ▸ (hbound z hz).2))
    rw [← Real.log_exp (L z).re]
    have hb := Real.log_le_log (Real.exp_pos _) he
    dsimp [A]
    linarith
  let D : ℂ := ((2 * A : ℝ) : ℂ)
  have hden (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : D - L z ≠ 0 := by
    intro h
    have he := congrArg Complex.re (sub_eq_zero.mp h)
    change 2 * A = (L z).re at he
    linarith [hLre z hz]
  let q : ℂ → ℂ := fun z => L z / (D - L z)
  have hdc : DifferentiableOn ℂ (fun _ : ℂ => D) (ball 0 R) := differentiableOn_const D
  have hq : DifferentiableOn ℂ q (ball 0 R) := hL.div (hdc.sub hL) hden
  have hq0 : q 0 = 0 := by simp [q, hL0]
  have hmaps : MapsTo q (ball 0 R) (closedBall (q 0) 1) := by
    intro z hz
    rw [hq0, mem_closedBall_zero_iff]
    change ‖L z / (D - L z)‖ ≤ 1
    rw [norm_div, div_le_one₀ (norm_pos_iff.mpr (hden z hz))]
    have hs : ‖D - L z‖ ^ 2 = (2 * A) ^ 2 + ‖L z‖ ^ 2 - 2 * (2 * A * (L z).re) := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.sq_norm]
      simp [D, Complex.normSq_ofReal, Complex.mul_re]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      nlinarith [mul_nonneg hA.le (sub_nonneg.mpr (hLre z hz).le)])
  have h1 : (1 : ℂ) ∈ ball 0 R := mem_ball_zero_iff.mpr (by simpa using hR)
  have hq1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hq hmaps h1
  rw [hq0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hq1
  change ‖L 1 / (D - L 1)‖ ≤ 1 / R at hq1
  rw [norm_div] at hq1
  have hnum := (div_le_iff₀ (norm_pos_iff.mpr (hden 1 h1))).mp hq1
  have hnum' : R * ‖L 1‖ ≤ 2 * A + ‖L 1‖ := by
    have ht : ‖D - L 1‖ ≤ 2 * A + ‖L 1‖ := by
      simpa [D, Complex.norm_real, abs_of_nonneg hA.le] using norm_sub_le D (L 1)
    have hmul := mul_le_mul_of_nonneg_left hnum (zero_lt_one.trans hR).le
    rw [← mul_assoc, mul_one_div_cancel (zero_lt_one.trans hR).ne', one_mul] at hmul
    exact hmul.trans ht
  have hL1 : ‖L 1‖ ≤ 2 * A / (R - 1) := (le_div_iff₀ (sub_pos.mpr hR)).2 (by nlinarith)
  have hre : -(2 * A / (R - 1)) ≤ (L 1).re := by
    have habs := abs_re_le_norm (L 1)
    linarith [neg_abs_le ((L 1).re)]
  rw [hLe 1 h1, norm_mul, Complex.norm_exp]
  exact mul_le_mul hg0 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (norm_nonneg _)

private lemma norm_fderiv_le_of_norm_bound {f : Point n → Point n} {x : Point n} {r M : ℝ}
    (hf : DifferentiableOn ℂ f (ball x r)) (hr : 0 < r)
    (hM : ∀ y ∈ ball x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ (2 * M) / r := by
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball hf (fun y hy => ?_) hr
  rw [mem_closedBall, dist_eq_norm]
  linarith [norm_sub_le (f y) (f x), hM y hy, hM x (mem_ball_self hr)]

private lemma entire_fderiv_apply_on_line {f : Point n → Point n} (hf : Differentiable ℂ f)
    (a v : Point n) : Differentiable ℂ (fun t : ℂ => fderiv ℂ f (t • a) v) := by
  let r (k : ℕ) : ℝ := (k : ℝ) + 1
  let ε (k : ℕ) : ℝ := 1 / r k
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hε (k : ℕ) : 0 < ε k := one_div_pos.mpr (hr k)
  have hP (k : ℕ) : ∃ P : Fin n → MvPolynomial (Fin n) ℂ,
      ∀ z ∈ closedBall (0 : Point n) (r k), ‖evalTuple P z - f z‖ ≤ ε k := by
    have H (i : Fin n) := entire_approx (differentiable_pi.1 hf i)
      (isCompact_closedBall (0 : Point n) (r k)) (hε k)
    choose P hP using H
    exact ⟨P, fun z hz => (pi_norm_le_iff_of_nonneg (hε k).le).2 fun i => (hP i z hz).le⟩
  choose P hP using hP
  let F (k : ℕ) (t : ℂ) := fderiv ℂ (evalTuple (P k)) (t • a) v
  have hF (k : ℕ) : Differentiable ℂ (F k) := by
    have ha : AnalyticOnNhd ℂ (evalTuple (P k)) univ :=
      AnalyticOnNhd.pi fun i => AnalyticOnNhd.eval_mvPolynomial (P k i)
    have hd : Differentiable ℂ (fderiv ℂ (evalTuple (P k))) :=
      fun z => (ha.fderiv z (mem_univ z)).differentiableAt
    exact (ContinuousLinearMap.apply ℂ (Point n) v).differentiable.comp
      (hd.comp (differentiable_id.smul_const a))
  have hl : TendstoLocallyUniformlyOn F (fun t : ℂ => fderiv ℂ f (t • a) v) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((continuous_id.smul continuous_const : Continuous (fun t : ℂ => t • a)).continuousOn)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (show 0 < η / (4 * (‖v‖ + 1)) by positivity)
    refine eventually_atTop.2 ⟨max N₀ N₁, fun k hk t ht => ?_⟩
    have hk₀ : B < (k : ℝ) := hN₀.trans_le (by exact_mod_cast (le_max_left N₀ N₁).trans hk)
    have hk₁ : (N₁ : ℝ) + 1 ≤ r k := by
      dsimp [r]
      exact_mod_cast Nat.succ_le_succ ((le_max_right N₀ N₁).trans hk)
    have hsmall : ε k < η / (4 * (‖v‖ + 1)) :=
      (one_div_le_one_div_of_le (by positivity) hk₁).trans_lt hN₁
    have hsub : ball (t • a) 1 ⊆ closedBall (0 : Point n) (r k) := by
      intro y hy
      rw [mem_closedBall, dist_zero_right]
      have h := dist_triangle y (t • a) 0
      rw [dist_zero_right, dist_zero_right] at h
      have hBt : ‖t • a‖ ≤ B := hB t ht
      dsimp [r]
      linarith [mem_ball.mp hy]
    have hdiff := (differentiable_evalTuple (P k)).sub hf
    have hbound := norm_fderiv_le_of_norm_bound hdiff.differentiableOn (x := t • a)
      (r := 1) one_pos (fun y hy => hP k y (hsub hy))
    rw [div_one] at hbound
    have hdc : HasFDerivAt (evalTuple (P k) - f)
        (fderiv ℂ (evalTuple (P k)) (t • a) - fderiv ℂ f (t • a)) (t • a) :=
      ((differentiable_evalTuple (P k) _).hasFDerivAt.sub (hf _).hasFDerivAt)
    have hop := (fderiv ℂ (evalTuple (P k) - f) (t • a)).le_opNorm v
    rw [hdc.fderiv] at hop hbound
    rw [dist_comm, dist_eq_norm]
    change ‖(fderiv ℂ (evalTuple (P k)) (t • a) - fderiv ℂ f (t • a)) v‖ < η
    have hε' : ε k * (4 * (‖v‖ + 1)) < η := (lt_div_iff₀ (by positivity)).mp hsmall
    have hscale : ε k * (2 * ‖v‖) ≤ ε k * (4 * (‖v‖ + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) (hε k).le
    calc
      _ ≤ ‖fderiv ℂ (evalTuple (P k)) (t • a) - fderiv ℂ f (t • a)‖ * ‖v‖ := hop
      _ ≤ 2 * ε k * ‖v‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
      _ = ε k * (2 * ‖v‖) := by ring
      _ ≤ ε k * (4 * (‖v‖ + 1)) := hscale
      _ < η := hε'
  exact differentiableOn_univ.mp (hl.differentiableOn
    (Eventually.of_forall fun k => (hF k).differentiableOn) isOpen_univ)

private lemma entire_det_fderiv_on_line {f : Point n → Point n} (hf : Differentiable ℂ f)
    (a : Point n) : Differentiable ℂ (fun t : ℂ => (fderiv ℂ f (t • a)).det) := by
  classical
  let b := Pi.basisFun ℂ (Fin n)
  let M (t : ℂ) := LinearMap.toMatrix b b (fderiv ℂ f (t • a)).toLinearMap
  have hM (i j : Fin n) : Differentiable ℂ (fun t => M t i j) := by
    simp only [M, LinearMap.toMatrix_apply, b, Pi.basisFun_repr]
    exact differentiable_pi.1 (entire_fderiv_apply_on_line hf a (b j)) i
  have hdet (t : ℂ) : (fderiv ℂ f (t • a)).det = (M t).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [hdet, Matrix.det_apply]
  exact Differentiable.fun_sum fun i _ =>
    (Differentiable.fun_finsetProd fun j _ => hM (i j) j).const_smul i.sign

private lemma exists_uniform_linear_lower_bound {D η : ℝ} (hη : 0 < η) :
    ∃ m > (0 : ℝ), ∀ L : Point n →L[ℂ] Point n, ‖L‖ ≤ D → η ≤ ‖L.det‖ →
      ∀ v : Point n, m * ‖v‖ ≤ ‖L v‖ := by
  let S : Set (Point n →L[ℂ] Point n) :=
    closedBall 0 D ∩ {L | η ≤ ‖L.det‖}
  let T := S ×ˢ sphere (0 : Point n) 1
  have hcomp : IsCompact T := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const ContinuousLinearMap.continuous_det.norm)).prod (isCompact_sphere _ _)
  have hc : Continuous (fun p : (Point n →L[ℂ] Point n) × Point n => ‖p.1 p.2‖) :=
    (continuous_fst.clm_apply continuous_snd).norm
  have hμ : ∃ m > (0 : ℝ), ∀ p ∈ T, m ≤ ‖p.1 p.2‖ := by
    by_cases hne : T.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hc.continuousOn
      have hdet : p.1.det ≠ 0 := norm_pos_iff.mp (hη.trans_le hp.1.2)
      have hinj : Injective p.1 := p.1.toLinearMap.ker_eq_bot.mp (by
        by_contra hker
        exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker))
      have hpne : p.2 ≠ 0 := by
        have hn := mem_sphere_zero_iff_norm.mp hp.2
        intro he
        simp [he] at hn
      exact ⟨‖p.1 p.2‖, norm_pos_iff.mpr (fun h => hpne (hinj (h.trans p.1.map_zero.symm))),
        hmin⟩
    · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨m, hm, hmin⟩ := hμ
  refine ⟨m, hm, fun L hL hd v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hnv := norm_pos_iff.mpr hv
    let u : Point n := (↑‖v‖ : ℂ)⁻¹ • v
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, norm_inv, Complex.norm_real, hnv.ne']
    have hmem : (L, u) ∈ T :=
      ⟨⟨mem_closedBall_zero_iff.mpr hL, hd⟩, mem_sphere_zero_iff_norm.mpr hu⟩
    have hmin' : m ≤ ‖L u‖ := hmin _ hmem
    simp only [u, map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hnv.le, inv_mul_eq_div] at hmin'
    exact (le_div_iff₀ hnv).mp hmin'

private lemma ball_subset_range_of_separated_sphere {f : Point n → Point n}
    (hf : Continuous f) (hopen : IsOpenMap f) {x : Point n} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hsep : ∀ y ∈ sphere x r, ε ≤ dist (f y) (f x)) :
    ball (f x) ε ⊆ range f := by
  let U := f '' ball x r
  have hU : IsOpen U := hopen _ isOpen_ball
  have hcl : closure U ⊆ f '' closedBall x r :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image hf).isClosed
  have hcover : ball (f x) ε ⊆ U ∪ (closure U)ᶜ := by
    intro w hw
    by_cases hwu : w ∈ U
    · exact Or.inl hwu
    · right
      intro hwcl
      obtain ⟨y, hy, rfl⟩ := hcl hwcl
      have hyr : dist y x = r := le_antisymm (mem_closedBall.mp hy)
        (le_of_not_gt fun hyt => hwu (mem_image_of_mem _ (mem_ball.mpr hyt)))
      exact (mem_ball.mp hw).not_ge (hsep y (mem_sphere.mpr hyr))
  have hdis : Disjoint U (closure U)ᶜ :=
    disjoint_compl_right.mono_left subset_closure
  apply Subset.trans _ (image_subset_range _ _ : U ⊆ range f)
  exact (convex_ball (f x) ε).isPreconnected.subset_left_of_subset_union hU
    isClosed_closure.isOpen_compl hdis hcover
    ⟨f x, mem_ball_self hε, mem_image_of_mem _ (mem_ball_self hr)⟩

private lemma exists_uniform_ball_of_lower_fderiv {M s m : ℝ}
    (hM : 0 < M) (hs : 0 < s) (hm : 0 < m) :
    ∃ ε > (0 : ℝ), ∀ (f : Point n → Point n) (x : Point n),
      Differentiable ℂ f → IsOpenMap f →
      (∀ y ∈ ball x s, ‖f y‖ ≤ M) → (∀ v, m * ‖v‖ ≤ ‖fderiv ℂ f x v‖) →
      ball (f x) ε ⊆ range f := by
  let r := min (s / 2) (m * s ^ 2 / (8 * M))
  have hr : 0 < r := lt_min (half_pos hs) (by positivity)
  have hrs : r < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  have hrbound : 4 * M * (r / s) ^ 2 ≤ m * r / 2 := by
    have h₁ := (le_div_iff₀ (show 0 < 8 * M by positivity)).mp
      (show r ≤ m * s ^ 2 / (8 * M) from min_le_right _ _)
    calc
      4 * M * (r / s) ^ 2 = (r * (r * (8 * M))) / (2 * s ^ 2) := by field_simp; ring
      _ ≤ (r * (m * s ^ 2)) / (2 * s ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hr.le) (by positivity)
      _ = m * r / 2 := by field_simp
  refine ⟨m * r / 2, by positivity, fun f x hf hopen hB hl => ?_⟩
  apply ball_subset_range_of_separated_sphere hf.continuous hopen hr (by positivity)
  intro y hy
  let L := fderiv ℂ f x
  let e : Point n → Point n := fun z => f z - f x - L (z - x)
  have he0 : e x = 0 := by simp [e]
  have hlin : HasFDerivAt (fun z => L (z - x)) L x := by
    have hd := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    rw [ContinuousLinearMap.comp_id] at hd
    exact hd
  have heDeriv : HasFDerivAt e (0 : Point n →L[ℂ] Point n) x := by
    have hd := (((hf x).hasFDerivAt).sub_const (f x)).sub hlin
    change HasFDerivAt e (L - L) x at hd
    rw [sub_self] at hd
    exact hd
  have heDiff : Differentiable ℂ e :=
    (hf.sub_const _).sub (L.differentiable.comp (differentiable_id.sub_const _))
  have hlittle : (fun z => e z - e x) =o[𝓝 x] (fun z => ‖z - x‖ ^ (1 : ℕ)) := by
    simpa only [zero_apply, sub_zero, pow_one] using heDeriv.isLittleO.norm_right
  have hmaps : MapsTo e (ball x s) (closedBall (e x) (4 * M)) := by
    intro z hz
    rw [he0, mem_closedBall_zero_iff]
    have hL : ‖L‖ ≤ (2 * M) / s := norm_fderiv_le_of_norm_bound hf.differentiableOn hs hB
    have hdist := mem_ball.mp hz
    rw [dist_eq_norm] at hdist
    have hl' : ‖L (z - x)‖ ≤ 2 * M := calc
      _ ≤ ‖L‖ * ‖z - x‖ := L.le_opNorm _
      _ ≤ (2 * M / s) * s := mul_le_mul hL hdist.le (norm_nonneg _) (by positivity)
      _ = _ := div_mul_cancel₀ _ hs.ne'
    have htriangle : ‖e z‖ ≤ ‖f z - f x‖ + ‖L (z - x)‖ := norm_sub_le _ _
    linarith [norm_sub_le (f z) (f x), hB z hz, hB x (mem_ball_self hs)]
  have hyr := mem_sphere.mp hy
  have hy' : y ∈ ball x s := mem_ball.mpr (hyr ▸ hrs)
  have hSchwarz := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO heDiff.differentiableOn
    hmaps hlittle hy'
  rw [he0, dist_zero_right, hyr] at hSchwarz
  have hLlower := hl (y - x)
  rw [← dist_eq_norm, hyr] at hLlower
  have ht := norm_sub_le_norm_sub_add_norm_sub (L (y - x)) (f y - f x) 0
  rw [sub_zero, sub_zero, norm_sub_rev (L (y - x))] at ht
  change ‖L (y - x)‖ ≤ ‖e y‖ + ‖f y - f x‖ at ht
  rw [dist_eq_norm]
  linarith

theorem exists_uniform_ball_inside_range {M A δ a : ℝ}
    (hM : 0 < M) (hA : 0 ≤ A) (hδ : 0 < δ) (ha : 0 < a) :
    ∃ ε > (0 : ℝ), ∀ (f : Point n → Point n) (x : Point n),
      Differentiable ℂ f → IsOpenMap f →
      (∀ z, (fderiv ℂ f z).det ≠ 0) → a ≤ ‖(fderiv ℂ f 0).det‖ → ‖x‖ ≤ A →
      (∀ y ∈ ball (0 : Point n) (‖x‖ + δ), ‖f y‖ ≤ M) → ball (f x) ε ⊆ range f := by
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  let D := 2 * M / s
  let R := 1 + s / (A + 1)
  have hR : 1 < R := lt_add_of_pos_right _ (by positivity)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point n →L[ℂ] Point n) D).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  obtain ⟨η, hη, hdet⟩ := exists_lower_norm_one_of_bounded_nonvanishing hR ha (le_max_right C a)
  obtain ⟨m, hm, hlin⟩ := exists_uniform_linear_lower_bound (n := n) (D := D) hη
  obtain ⟨ε, hε, hcov⟩ := exists_uniform_ball_of_lower_fderiv (n := n) hM hs hm
  refine ⟨ε, hε, fun f x hf hopen hnz h0 hx hnorm => ?_⟩
  have hballs (t : ℂ) (ht : t ∈ ball 0 R) :
      ball (t • x) s ⊆ ball (0 : Point n) (‖x‖ + δ) := by
    intro y hy
    have ht' := mem_ball_zero_iff.mp ht
    have htx : ‖t • x‖ ≤ ‖x‖ + s := by
      rw [norm_smul]
      calc
        ‖t‖ * ‖x‖ ≤ R * ‖x‖ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
        _ = ‖x‖ + (s / (A + 1)) * ‖x‖ := by dsimp [R]; ring
        _ ≤ ‖x‖ + s := by
          gcongr
          simpa only [div_mul_eq_mul_div] using
            (div_le_iff₀ (by positivity : 0 < A + 1)).mpr
              (mul_le_mul_of_nonneg_left (by linarith : ‖x‖ ≤ A + 1) hs.le)
    rw [mem_ball, dist_zero_right]
    have hd := dist_triangle y (t • x) (0 : Point n)
    rw [dist_zero_right, dist_zero_right] at hd
    dsimp [s] at *
    linarith [mem_ball.mp hy]
  have hDf (t : ℂ) (ht : t ∈ ball 0 R) : ‖fderiv ℂ f (t • x)‖ ≤ D :=
    norm_fderiv_le_of_norm_bound hf.differentiableOn hs (fun y hy => hnorm y (hballs t ht hy))
  have hnormdet (t : ℂ) (ht : t ∈ ball 0 R) :
      ‖(fderiv ℂ f (t • x)).det‖ ≤ max C a :=
    (hC _ (mem_closedBall_zero_iff.mpr (hDf t ht))).trans (le_max_left _ _)
  have hDη : η ≤ ‖(fderiv ℂ f x).det‖ := by
    simpa only [one_smul] using hdet _ (entire_det_fderiv_on_line hf x).differentiableOn
      (fun t ht => ⟨hnz _, hnormdet t ht⟩) (by simpa only [zero_smul] using h0)
  have h1 : (1 : ℂ) ∈ ball 0 R := mem_ball_zero_iff.mpr (by simpa using hR)
  have hDx : ‖fderiv ℂ f x‖ ≤ D := by simpa only [one_smul] using hDf 1 h1
  exact hcov f x hf hopen (fun y hy => hnorm y (hballs 1 h1 (by simpa only [one_smul] using hy)))
    (hlin _ hDx hDη)

private lemma IsEntireChart.isOpenMap {f : Point n → Point n} (hf : IsEntireChart f) :
    IsOpenMap f := by
  obtain ⟨_, ho, g, hg, hl⟩ := hf
  intro U hU
  have heq : f '' U = range f ∩ g ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_range_self z, by simpa only [mem_preimage, hl z] using hz⟩
    · rintro ⟨⟨z, rfl⟩, hz⟩
      refine mem_image_of_mem _ ?_
      simpa only [mem_preimage, hl z] using hz
  rw [heq]
  exact hg.continuousOn.isOpen_inter_preimage ho hU

private lemma IsEntireChart.det_fderiv_ne_zero {f : Point n → Point n} (hf : IsEntireChart f)
    (x : Point n) : (fderiv ℂ f x).det ≠ 0 := by
  obtain ⟨hd, ho, g, hg, hl⟩ := hf
  have hcomp := ((hg.differentiableAt (ho.mem_nhds (mem_range_self x))).hasFDerivAt).comp x
    ((hd x).hasFDerivAt)
  rw [show g ∘ f = id from funext hl] at hcomp
  have heq := hcomp.unique (hasFDerivAt_id x)
  have hdet := congrArg (fun L : Point n →L[ℂ] Point n => LinearMap.det L.toLinearMap) heq
  change LinearMap.det ((fderiv ℂ g (f x)).toLinearMap.comp (fderiv ℂ f x).toLinearMap) =
    LinearMap.det LinearMap.id at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro hz
  change LinearMap.det (fderiv ℂ f x).toLinearMap = 0 at hz
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet

private lemma IsEntireChart.unbounded_range {f : Point n → Point n} (hf : IsEntireChart f)
    (hn : 0 < n) : ¬ Bornology.IsBounded (range f) := by
  intro hb
  obtain ⟨hd, _, g, _, hl⟩ := hf
  have heq (x : Point n) : f x = f 0 := by
    let F : ℂ → Point n := fun t => f (t • x)
    have hF : Differentiable ℂ F := hd.comp (differentiable_id.smul_const x)
    have hbF : Bornology.IsBounded (range F) := hb.subset (by rintro _ ⟨t, rfl⟩; exact mem_range_self _)
    obtain ⟨y, hy⟩ := hF.exists_eq_const_of_bounded hbF
    change (fun t => f (t • x)) = fun _ => y at hy
    simpa only [one_smul, zero_smul] using (congrFun hy (1 : ℂ)).trans (congrFun hy 0).symm
  have h := congrFun (hl.injective (heq (fun _ => 1))) (⟨0, hn⟩ : Fin n)
  exact one_ne_zero h

theorem exists_finite_unavoidable_shell_balls {n : ℕ} (hn : 0 < n) :
    ∃ (centers : ℕ → Finset (Point n)) (radius : ℕ → ℝ),
      (∀ i, 0 < radius i ∧ radius i ≤ 1 ∧
        (↑(centers i) : Set (Point n)) ⊆ sphere 0 (4 * ((i : ℝ) + 1))) ∧
      ∀ f : Point n → Point n, IsEntireChart f → ∀ N : ℕ,
        ∃ i ≥ N, ∃ c ∈ centers i, closedBall c (radius i) ⊆ range f := by
  let R (i : ℕ) : ℝ := 4 * ((i : ℝ) + 1)
  let δ (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i
  let A (i : ℕ) : ℝ := 2 * R (i + 1) * ((i : ℝ) + 1)
  let a (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hRpos (i : ℕ) : 0 < R i := by dsimp [R]; positivity
  have hApos (i : ℕ) : 0 ≤ A i := by dsimp [A]; positivity
  have hδpos (i : ℕ) : 0 < δ i := by dsimp [δ]; positivity
  have hapos (i : ℕ) : 0 < a i := by dsimp [a]; positivity
  have hcov (i : ℕ) := exists_uniform_ball_inside_range (n := n)
    (hRpos (i + 1)) (hApos i) (hδpos i) (hapos i)
  choose ε hε hballs using hcov
  choose centers hcenters hnet using fun i => exists_finite_shell_centers (n := n) (R i) (ε i) (hε i)
  let radius (i : ℕ) := min (ε i / 3) 1
  refine ⟨centers, radius, fun i =>
    ⟨lt_min (div_pos (hε i) (by norm_num)) one_pos, min_le_right _ _, hcenters i⟩, ?_⟩
  intro f hf N
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hf0 : 0 < ‖fderiv ℂ f 0‖ := by
    refine norm_pos_iff.mpr fun hz => ?_
    have hd := hf.det_fderiv_ne_zero 0
    rw [hz] at hd
    exact hd (LinearMap.det_zero' (Pi.basisFun ℂ (Fin n)))
  have hdet0 : 0 < ‖(fderiv ℂ f 0).det‖ := norm_pos_iff.mpr (hf.det_fderiv_ne_zero 0)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hf0 hdet0)
  have hR : Tendsto R atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hδ : Summable δ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨i, hi, x, hx, hmap⟩ := exists_shell_contact_with_summable_margin hf.1.continuous
    (hf.unbounded_range hn) hR hδ (fun i => (hδpos i).le) (max N k)
  have hsmall : a i ≤ min ‖fderiv ℂ f 0‖ ‖(fderiv ℂ f 0).det‖ := by
    refine (one_div_le_one_div_of_le (by positivity) ?_).trans hk.le
    exact_mod_cast Nat.succ_le_succ ((le_max_right N k).trans hi)
  have hnorm : ∀ y ∈ ball (0 : Point n) (‖x‖ + δ i), ‖f y‖ ≤ R (i + 1) :=
    fun y hy => (mem_ball_zero_iff.mp (hmap hy)).le
  have ht : 0 < ‖x‖ + δ i := add_pos_of_nonneg_of_pos (norm_nonneg _) (hδpos i)
  have hD := norm_fderiv_le_of_norm_bound hf.1.differentiableOn ht hnorm
  have hxA : ‖x‖ ≤ A i := by
    have hs : a i * (‖x‖ + δ i) ≤ 2 * R (i + 1) :=
      (le_div_iff₀ ht).mp ((hsmall.trans (min_le_left _ _)).trans hD)
    change (1 / ((i : ℝ) + 1)) * (‖x‖ + δ i) ≤ _ at hs
    rw [one_div_mul_eq_div] at hs
    have hr := (div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mp hs
    exact (le_add_of_nonneg_right (hδpos i).le).trans hr
  have himage := hballs i f x hf.1 hf.isOpenMap hf.det_fderiv_ne_zero
    (hsmall.trans (min_le_right _ _)) hxA hnorm
  have hxR : f x ∈ sphere (0 : Point n) (R i) := mem_sphere_zero_iff_norm.mpr hx
  obtain ⟨c, hc, hball⟩ := hnet i _ hxR
  exact ⟨i, (le_max_left N k).trans hi, c, hc,
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hball.trans himage)⟩

theorem not_main_of_shell_hull_construction
    (hconstruct : ∀ (centers : ℕ → Finset (Point 2)) (radius : ℕ → ℝ),
      (∀ i, 0 < radius i ∧ radius i ≤ 1 ∧
        (↑(centers i) : Set (Point 2)) ⊆ sphere 0 (4 * ((i : ℝ) + 1))) →
      ∃ f : Point 2 → Point 2, IsEntireChart f ∧ (∀ z, f z 0 ≠ 0) ∧
        ∀ i, ∀ c ∈ centers i, ∃ K ⊆ closedBall c (radius i), IsCompact K ∧
          ∃ w ∈ polynomialHull (f '' K), w 0 = 0) :
    ¬ (type_of% @OMA.S_mo_332892.main) := by
  obtain ⟨centers, radius, hcenters, hunavoidable⟩ := exists_finite_unavoidable_shell_balls (by omega : 0 < 2)
  obtain ⟨f, hf, hnz, hescape⟩ := hconstruct centers radius hcenters
  have hproper : range f ≠ univ := by
    intro heq
    obtain ⟨z, hz⟩ := (heq.symm ▸ mem_univ (0 : Point 2) : (0 : Point 2) ∈ range f)
    exact hnz z (congrFun hz 0)
  let B (j : Σ i, {c // c ∈ centers i}) : Set (Point 2) := closedBall j.2.val (radius j.1)
  apply not_main_of_unavoidable_escaping_polynomialHulls hf hproper B
  · intro g hg
    obtain ⟨i, _, c, hc, hb⟩ := hunavoidable g hg 0
    exact ⟨⟨i, ⟨c, hc⟩⟩, hb⟩
  · intro j
    obtain ⟨K, hK, hKc, w, hw, hw0⟩ := hescape j.1 j.2.val j.2.property
    refine ⟨K, hK, hKc, fun h => ?_⟩
    obtain ⟨z, hz⟩ := h hw
    exact hnz z ((congrFun hz 0).trans hw0)

theorem entire_and_fderiv_of_tendstoUniformlyOn_compacts
    {F : ℕ → Point n → Point n} {f : Point n → Point n}
    (hF : ∀ k, Differentiable ℂ (F k))
    (hconv : ∀ K : Set (Point n), IsCompact K → TendstoUniformlyOn F f atTop K) :
    Differentiable ℂ f ∧ ∀ K : Set (Point n), IsCompact K →
      TendstoUniformlyOn (fun k => fderiv ℂ (F k)) (fderiv ℂ f) atTop K := by
  let D (k : ℕ) := fderiv ℂ (F k)
  let G (x : Point n) := limUnder atTop (fun k => D k x)
  have hc (R : ℝ) : UniformCauchySeqOn D atTop (closedBall (0 : Point n) R) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have H := (hconv _ (isCompact_closedBall (0 : Point n) (R + 1))).uniformCauchySeqOn
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp H (ε / 4) (by positivity)
    refine ⟨N, fun j hj k hk z hz => ?_⟩
    have hsub : ball z 1 ⊆ closedBall (0 : Point n) (R + 1) := by
      intro y hy
      rw [mem_closedBall]
      linarith [dist_triangle y z (0 : Point n), mem_closedBall.mp hz, mem_ball.mp hy]
    have hdiff : Differentiable ℂ (F j - F k) := (hF j).sub (hF k)
    have hd : HasFDerivAt (F j - F k) (D j z - D k z) z :=
      ((hF j z).hasFDerivAt.sub (hF k z).hasFDerivAt)
    have hnorm : ‖fderiv ℂ (F j - F k) z‖ ≤ (2 * (ε / 4)) / 1 :=
      norm_fderiv_le_of_norm_bound hdiff.differentiableOn one_pos
        (fun y hy => by
          change ‖F j y - F k y‖ ≤ ε / 4
          have hv := (hN j hj k hk y (hsub hy)).le
          rw [dist_eq_norm] at hv
          exact hv)
    rw [hd.fderiv, div_one] at hnorm
    rw [dist_eq_norm]
    linarith
  have ht (x : Point n) : Tendsto (fun k => D k x) atTop (𝓝 (G x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      ((hc ‖x‖).cauchySeq (mem_closedBall_zero_iff.mpr le_rfl)))
  have hcomp (K : Set (Point n)) (hK : IsCompact K) : TendstoUniformlyOn D G atTop K := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Point n)
    exact ((hc R).tendstoUniformlyOn_of_tendsto (fun x _ => ht x)).mono hR
  have hLoc : TendstoLocallyUniformlyOn D G atTop univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2 fun K _ hK => hcomp K hK
  have hG (x : Point n) : HasFDerivAt f (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hLoc
      (fun k z _ => (hF k z).hasFDerivAt)
      (fun z _ => (hconv {z} isCompact_singleton).tendsto_at (mem_singleton z)) (mem_univ x)
  refine ⟨fun x => (hG x).differentiableAt, fun K hK => ?_⟩
  rw [show fderiv ℂ f = G from funext fun x => (hG x).fderiv]
  exact hcomp K hK

theorem exists_perturbation_bound_for_compact_subset_image_ball {f : Point n → Point n}
    (hf : Continuous f) (hinj : Injective f) {c : Point n} {r : ℝ} {K : Set (Point n)}
    (hK : IsCompact K) (hsub : K ⊆ f '' ball c r) :
    ∃ ε > (0 : ℝ), ∀ g : Point n → Point n, Continuous g → IsOpenMap g →
      (∀ z ∈ closedBall c r, dist (g z) (f z) < ε) → K ⊆ g '' ball c r := by
  let T := K ×ˢ (f '' sphere c r)
  have hT : IsCompact T := hK.prod ((isCompact_sphere _ _).image hf)
  have hsep (p : Point n × Point n) (hp : p ∈ T) : p.1 ≠ p.2 := by
    obtain ⟨x, hx, ex⟩ := hsub hp.1
    obtain ⟨y, hy, ey⟩ := hp.2
    intro heq
    have hxy := hinj (ex.trans (heq.trans ey.symm))
    exact (mem_ball.mp hx).ne ((congrArg (dist · c) hxy).trans (mem_sphere.mp hy))
  have hdist : ∃ d > (0 : ℝ), ∀ p ∈ T, d ≤ dist p.1 p.2 := by
    by_cases hne : T.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hT.exists_isMinOn hne (continuous_fst.dist continuous_snd).continuousOn
      exact ⟨dist p.1 p.2, dist_pos.mpr (hsep p hp), hmin⟩
    · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨d, hd, hdist⟩ := hdist
  let ε := d / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, fun g hg hgo hclose y hy => ?_⟩
  let U := g '' ball c r
  have hU : IsOpen U := hgo _ isOpen_ball
  have hcl : closure U ⊆ g '' closedBall c r :=
    closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall _ _).image hg).isClosed
  have hcover : ball y ε ⊆ U ∪ (closure U)ᶜ := by
    intro w hw
    by_cases hwu : w ∈ U
    · exact Or.inl hwu
    · right
      intro hwcl
      obtain ⟨z, hz, rfl⟩ := hcl hwcl
      have hzr : z ∈ sphere c r := mem_sphere.mpr
        (le_antisymm (mem_closedBall.mp hz)
          (le_of_not_gt fun hzt => hwu (mem_image_of_mem _ (mem_ball.mpr hzt))))
      have h := hdist (y, f z) ⟨hy, mem_image_of_mem _ hzr⟩
      have ht := dist_triangle y (g z) (f z)
      have hw' := mem_ball.mp hw
      rw [dist_comm (g z) y] at hw'
      dsimp [ε] at *
      linarith [hclose z hz]
  obtain ⟨x, hx, rfl⟩ := hsub hy
  have hsmall : ball (f x) ε ⊆ U :=
    (convex_ball _ _).isPreconnected.subset_left_of_subset_union hU
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcover
      ⟨g x, hclose x (ball_subset_closedBall hx), mem_image_of_mem _ hx⟩
  exact hsmall (mem_ball_self hε)

def HasEscapingHullIn (f : Point 2 → Point 2) (U : Set (Point 2)) : Prop :=
  ∃ Y : Set (Point 2), IsCompact Y ∧ Y ⊆ f '' U ∧ ∃ w ∈ polynomialHull Y, w 0 = 0

private lemma isEntireChart_of_injective_of_det_ne_zero {f : Point n → Point n}
    (hf : Differentiable ℂ f) (hinj : Injective f)
    (hdet : ∀ x, (fderiv ℂ f x).det ≠ 0) : IsEntireChart f := by
  let e (x : Point n) : Point n ≃L[ℂ] Point n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f x).toLinearMap
      ((fderiv ℂ f x).toLinearMap.ker_eq_bot.mp (by
        by_contra hker
        exact hdet x (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker)))).toContinuousLinearEquiv
  have he (x : Point n) : HasStrictFDerivAt f (e x : Point n →L[ℂ] Point n) x :=
    (entire_contDiff_one hf).hasStrictFDerivAt one_ne_zero
  have hl : LeftInverse (invFun f) f := leftInverse_invFun hinj
  refine ⟨hf, (isOpenMap_of_hasStrictFDerivAt_equiv he).isOpen_range, invFun f, ?_, hl⟩
  rintro _ ⟨x, rfl⟩
  exact ((he x).to_local_left_inverse (Eventually.of_forall hl)).differentiableAt.differentiableWithinAt

private lemma exists_chart_stability_bound {f : Point 2 → Point 2}
    (hf : IsEntireChart f) (hnz : ∀ x, f x 0 ≠ 0) (R : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ ε > (0 : ℝ), ∀ g : Point 2 → Point 2, Differentiable ℂ g →
      (∀ z ∈ closedBall 0 (R + 1), dist (g z) (f z) < ε) →
      (∀ x ∈ closedBall 0 R, g x 0 ≠ 0 ∧ (fderiv ℂ g x).det ≠ 0) ∧
      (∀ x ∈ closedBall 0 R, ∀ y ∈ closedBall 0 R, s ≤ dist x y → g x ≠ g y) := by
  have hfinj : Injective f := by
    obtain ⟨_, _, _, _, hleft⟩ := hf
    exact hleft.injective
  let B := closedBall (0 : Point 2) R
  let O : Set (Point 2) := {w | w 0 ≠ 0}
  let V : Set (Point 2 →L[ℂ] Point 2) := {L | L.det ≠ 0}
  have hB : IsCompact B := isCompact_closedBall _ _
  have hO : IsOpen O := isOpen_ne.preimage (continuous_apply 0)
  have hV : IsOpen V := isOpen_ne.preimage ContinuousLinearMap.continuous_det
  have hcontD : Continuous (fderiv ℂ f) :=
    (entire_contDiff_one hf.1).continuous_fderiv (by norm_num)
  obtain ⟨η, hη, hne⟩ := (hB.image hf.1.continuous).exists_cthickening_subset_open hO
    (by rintro _ ⟨x, _, rfl⟩; exact hnz x)
  obtain ⟨δ, hδ, hD⟩ := (hB.image hcontD).exists_cthickening_subset_open hV
    (by rintro _ ⟨x, _, rfl⟩; exact hf.det_fderiv_ne_zero x)
  obtain ⟨d, hd, hsep⟩ := continuous_injective_separates_compact hf.1.continuous hfinj hB hs
  let ε := min η (min (δ / 2) (d / 3))
  have hε : 0 < ε := lt_min hη (lt_min (by positivity) (by positivity))
  have hεη : ε ≤ η := min_le_left _ _
  have hεδ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ d / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : B ⊆ closedBall 0 (R + 1) := closedBall_subset_closedBall (by linarith)
  refine ⟨ε, hε, fun g hg hclose => ⟨?_, ?_⟩⟩
  · intro x hx
    refine ⟨hne (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx)
      ((hclose x (hsub hx)).le.trans hεη)), hD (mem_cthickening_of_dist_le _ _ _ _
        (mem_image_of_mem _ hx) ?_)⟩
    have hball : ball x 1 ⊆ closedBall 0 (R + 1) := by
      intro z hz
      rw [mem_closedBall]
      linarith [dist_triangle z x (0 : Point 2), mem_closedBall.mp hx, mem_ball.mp hz]
    have hdiff : Differentiable ℂ (g - f) := hg.sub hf.1
    have hdsub := (hg x).hasFDerivAt.sub (hf.1 x).hasFDerivAt
    have hderiv : ‖fderiv ℂ (g - f) x‖ ≤ 2 * ε / 1 :=
      norm_fderiv_le_of_norm_bound hdiff.differentiableOn one_pos (fun z hz => by
        exact (dist_eq_norm (g z) (f z)) ▸ (hclose z (hball hz)).le)
    rw [hdsub.fderiv, div_one] at hderiv
    rw [dist_eq_norm]
    linarith
  · intro x hx y hy hxy heq
    have h₁ := hclose x (hsub hx)
    have h₂ := hclose y (hsub hy)
    have ht := dist_triangle (f x) (g x) (f y)
    rw [dist_comm (f x) (g x)] at ht
    rw [heq] at ht h₁
    linarith [hsep x hx y hy hxy]

private lemma exists_shell_witness_stability {f : Point 2 → Point 2}
    (hf : IsEntireChart f) {S : Finset (Point 2)} {r R : ℝ}
    (hsub : ∀ c ∈ S, closedBall c r ⊆ closedBall 0 R)
    (hw : ∀ c ∈ S, HasEscapingHullIn f (ball c r)) :
    ∃ ε > (0 : ℝ), ∀ g : Point 2 → Point 2, IsEntireChart g →
      (∀ z ∈ closedBall 0 R, dist (g z) (f z) < ε) →
      ∀ c ∈ S, HasEscapingHullIn g (ball c r) := by
  classical
  have hfcont := hf.1.continuous
  obtain ⟨_, _, _, _, hleft⟩ := hf
  have h (c : Point 2) (hc : c ∈ S) :
      ∃ δ > (0 : ℝ), ∀ g : Point 2 → Point 2, IsEntireChart g →
        (∀ z ∈ closedBall 0 R, dist (g z) (f z) < δ) →
        HasEscapingHullIn g (ball c r) := by
    obtain ⟨Y, hY, hYsub, hYhull⟩ := hw c hc
    obtain ⟨δ, hδ, hYstable⟩ := exists_perturbation_bound_for_compact_subset_image_ball
      hfcont hleft.injective hY hYsub
    exact ⟨δ, hδ, fun g hg hclose => ⟨Y, hY, hYstable g hg.1.continuous hg.isOpenMap
      (fun z hz => hclose z (hsub c hc hz)), hYhull⟩⟩
  choose δ hδ hstable using h
  by_cases hS : S.Nonempty
  · let d (c : Point 2) := if hc : c ∈ S then δ c hc else 1
    obtain ⟨c, hc, hmin⟩ := S.exists_min_image d hS
    refine ⟨d c, by simpa [d, hc] using hδ c hc, fun g hg hclose k hk => ?_⟩
    apply hstable k hk g hg
    intro z hz
    exact (hclose z hz).trans_le (by simpa [d, hk] using hmin k hk)
  · exact ⟨1, one_pos, fun _ _ _ c hc => (hS ⟨c, hc⟩).elim⟩

theorem not_main_of_finite_shell_placement
    (P : (Point 2 → Point 2) → Prop)
    (hinit : ∃ f, P f)
    (hcharts : ∀ f, P f → IsEntireChart f ∧ ∀ z, f z 0 ≠ 0)
    (hplace : ∀ (f : Point 2 → Point 2), P f → ∀ (R r : ℝ) (S : Finset (Point 2)),
      0 < R → 0 < r → (∀ c ∈ S, R < ‖c‖) →
      ∀ ε > (0 : ℝ), ∃ g, P g ∧
        (∀ z ∈ closedBall 0 R, dist (g z) (f z) < ε) ∧
        ∀ c ∈ S, HasEscapingHullIn g (ball c r)) :
    ¬ (type_of% @OMA.S_mo_332892.main) := by
  classical
  apply not_main_of_shell_hull_construction
  intro centers radius hcenters
  let R (i : ℕ) : ℝ := 4 * ((i : ℝ) + 1) - 2
  let B (i : ℕ) : Set (Point 2) := closedBall 0 (R i)
  let s (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hR (i : ℕ) : 0 < R i := by
    dsimp [R]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hs (i : ℕ) : 0 < s i := by dsimp [s]; positivity
  have hRmono : Monotone R := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    dsimp [R]
    linarith
  have hBmono : Monotone B := fun _ _ h => closedBall_subset_closedBall (hRmono h)
  have hcover (x : Point 2) : ∃ i : ℕ, x ∈ closedBall 0 (R i - 1) := by
    obtain ⟨i, hi⟩ := exists_nat_ge ‖x‖
    refine ⟨i, mem_closedBall_zero_iff.mpr ?_⟩
    dsimp [R]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hBcover (x : Point 2) : ∃ i : ℕ, x ∈ B i := by
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨i, closedBall_subset_closedBall (sub_le_self _ zero_le_one) hi⟩
  have hnorm (i : ℕ) {c : Point 2} (hc : c ∈ centers i) : ‖c‖ = 4 * ((i : ℝ) + 1) :=
    mem_sphere_zero_iff_norm.mp ((hcenters i).2.2 hc)
  have hballs (i : ℕ) (c : Point 2) (hc : c ∈ centers i) :
      closedBall c (radius i) ⊆ B (i + 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hdist := dist_triangle z c (0 : Point 2)
    rw [dist_zero_right, dist_zero_right, hnorm i hc] at hdist
    dsimp [R]
    push_cast
    linarith [mem_closedBall.mp hz, (hcenters i).2.1]
  let W (i : ℕ) (f : Point 2 → Point 2) :=
    ∀ c ∈ centers i, HasEscapingHullIn f (ball c (radius i))
  have hstep (i : ℕ) (f : Point 2 → Point 2) (hf : P f) {ε : ℝ} (hε : 0 < ε) :
      ∃ g, P g ∧ (∀ z ∈ B i, dist (g z) (f z) < ε) ∧ W i g :=
    hplace f hf (R i) (radius i) (centers i) (hR i) (hcenters i).1
      (fun c hc => by rw [hnorm i hc]; dsimp [R]; linarith) ε hε
  let Stable (i : ℕ) (f : Point 2 → Point 2) (ε : ℝ) :=
    ∀ g : Point 2 → Point 2, Differentiable ℂ g →
      (∀ z ∈ B i, dist (g z) (f z) < ε) →
      (∀ x ∈ closedBall 0 (R i - 1), g x 0 ≠ 0 ∧ (fderiv ℂ g x).det ≠ 0) ∧
      (∀ x ∈ closedBall 0 (R i - 1), ∀ y ∈ closedBall 0 (R i - 1),
        s i ≤ dist x y → g x ≠ g y)
  have hstable (i : ℕ) (f : Point 2 → Point 2) (hf : P f) :
      ∃ ε > (0 : ℝ), Stable i f ε := by
    obtain ⟨ε, hε, h⟩ := exists_chart_stability_bound (hcharts f hf).1
      (hcharts f hf).2 (R i - 1) (hs i)
    rw [sub_add_cancel] at h
    exact ⟨ε, hε, h⟩
  let Keep (i : ℕ) (f : Point 2 → Point 2) (ε : ℝ) :=
    ∀ g : Point 2 → Point 2, IsEntireChart g →
      (∀ z ∈ B i, dist (g z) (f z) < ε) →
      ∀ j, j + 1 = i → W j g
  have hkeep (i : ℕ) (f : Point 2 → Point 2) (hf : P f)
      (hw : ∀ j, j + 1 = i → W j f) :
      ∃ ε > (0 : ℝ), Keep i f ε := by
    cases i with
    | zero => exact ⟨1, one_pos, fun _ _ _ j hj => by omega⟩
    | succ i =>
      obtain ⟨ε, hε, h⟩ := exists_shell_witness_stability (hcharts f hf).1 (hballs i) (hw i rfl)
      refine ⟨ε, hε, fun g hg hclose j hj => ?_⟩
      have : j = i := by omega
      subst j
      exact h g hg hclose
  let Stage (i : ℕ) := { p : (Point 2 → Point 2) × ℝ //
    P p.1 ∧ 0 < p.2 ∧ Stable i p.1 p.2 ∧ Keep i p.1 p.2 }
  have hstart : Nonempty (Stage 0) := by
    obtain ⟨f, hf⟩ := hinit
    obtain ⟨ε, hε, hs⟩ := hstable 0 f hf
    exact ⟨⟨⟨f, ε⟩, hf, hε, hs, fun _ _ _ j hj => by omega⟩⟩
  have hadvance (i : ℕ) (p : Stage i) :
      ∃ q : Stage (i + 1), q.val.2 ≤ p.val.2 / 2 ∧
        ∀ z ∈ B i, dist (q.val.1 z) (p.val.1 z) < p.val.2 / 4 := by
    obtain ⟨g, hg, hclose, hw⟩ := hstep i p.val.1 p.property.1
      (show 0 < p.val.2 / 4 from div_pos p.property.2.1 (by norm_num))
    obtain ⟨δ, hδ, hstab⟩ := hstable (i + 1) g hg
    obtain ⟨η, hη, hkeep⟩ := hkeep (i + 1) g hg (fun j hj => by
      have : j = i := by omega
      simpa [this] using hw)
    let ε := min (p.val.2 / 2) (min δ η)
    have hε : 0 < ε := lt_min (half_pos p.property.2.1) (lt_min hδ hη)
    have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨⟨⟨g, ε⟩, hg, hε,
      fun k hk h => hstab k hk (fun z hz => (h z hz).trans_le hεδ),
      fun k hk h => hkeep k hk (fun z hz => (h z hz).trans_le hεη)⟩, min_le_left _ _, hclose⟩
  let T (i : ℕ) : Stage i := Nat.rec (Classical.choice hstart)
    (fun i p => (hadvance i p).choose) i
  let F (i : ℕ) := (T i).val.1
  let e (i : ℕ) := (T i).val.2
  have he (i : ℕ) : 0 < e i := (T i).property.2.1
  have hF (i : ℕ) : Differentiable ℂ (F i) := (hcharts _ (T i).property.1).1.1
  have hhalf (i : ℕ) : e (i + 1) ≤ e i / 2 := (hadvance i (T i)).choose_spec.1
  have hclose (i : ℕ) (z : Point 2) (hz : z ∈ B i) :
      dist (F (i + 1) z) (F i z) < e i / 4 := (hadvance i (T i)).choose_spec.2 z hz
  have htelescope (i k : ℕ) : e (k + i) ≤ e i * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, pow_succ]
      linarith [hhalf (k + i)]
  have hgeom (i : ℕ) (z : Point 2) (hz : z ∈ B i) (k : ℕ) :
      dist (F (k + i) z) (F (k + 1 + i) z) ≤ (e i / 4) * (1 / 2 : ℝ) ^ k := by
    rw [Nat.succ_add, dist_comm]
    have h := hclose (k + i) z (hBmono (by omega : i ≤ k + i) hz)
    linarith [htelescope i k]
  let f (z : Point 2) := limUnder atTop (fun i => F i z)
  have hlim (z : Point 2) : Tendsto (fun i => F i z) atTop (𝓝 (f z)) := by
    obtain ⟨i, hi⟩ := hBcover z
    have hc := cauchySeq_of_le_geometric (1 / 2) (e i / 4) (by norm_num) (hgeom i z hi)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
    exact tendsto_nhds_limUnder ⟨y, (tendsto_add_atTop_iff_nat i).mp hy⟩
  have htail (i : ℕ) (z : Point 2) (hz : z ∈ B i) : dist (f z) (F i z) ≤ e i / 2 := by
    have h := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) (e i / 4)
      (by norm_num) (hgeom i z hz) ((tendsto_add_atTop_iff_nat i).mpr (hlim z))
    rw [zero_add, dist_comm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    linarith
  have hzero : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero (fun i => (he i).le)
    · intro i
      simpa using htelescope 0 i
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul (e 0)
  have hconv (K : Set (Point 2)) (hK : IsCompact K) : TendstoUniformlyOn F f atTop K := by
    obtain ⟨A, hA⟩ := hK.isBounded.subset_closedBall (0 : Point 2)
    obtain ⟨i, hi⟩ := exists_nat_ge A
    have hKi : K ⊆ B i := hA.trans (closedBall_subset_closedBall (by
      dsimp [R]
      linarith [Nat.cast_nonneg (α := ℝ) i]))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop i, Metric.tendsto_nhds.mp hzero ε hε] with j hj hz z hzK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (he j).le] at hz
    linarith [htail j z (hBmono hj (hKi hzK))]
  have hfd := (entire_and_fderiv_of_tendstoUniformlyOn_compacts hF hconv).1
  have hguard (i : ℕ) := (T i).property.2.2.1 f hfd
    (fun z hz => (htail i z hz).trans_lt (half_lt_self (he i)))
  have hnz (z : Point 2) : f z 0 ≠ 0 := by
    obtain ⟨i, hi⟩ := hcover z
    exact (hguard i).1 z hi |>.1
  have hdet (z : Point 2) : (fderiv ℂ f z).det ≠ 0 := by
    obtain ⟨i, hi⟩ := hcover z
    exact (hguard i).1 z hi |>.2
  have hinj : Injective f := by
    intro x y hxy
    by_contra hne
    obtain ⟨i, hi⟩ := hcover x
    obtain ⟨j, hj⟩ := hcover y
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    let m := max i (max j k)
    have him : i ≤ m := le_max_left _ _
    have hjm : j ≤ m := (le_max_left j k).trans (le_max_right i _)
    have hkm : k ≤ m := (le_max_right j k).trans (le_max_right i _)
    have hx : x ∈ closedBall (0 : Point 2) (R m - 1) :=
      closedBall_subset_closedBall (sub_le_sub_right (hRmono him) _) hi
    have hy : y ∈ closedBall (0 : Point 2) (R m - 1) :=
      closedBall_subset_closedBall (sub_le_sub_right (hRmono hjm) _) hj
    have hm : s m ≤ dist x y :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkm)).trans hk.le
    exact (hguard m).2 x hx y hy hm hxy
  have hf := isEntireChart_of_injective_of_det_ne_zero hfd hinj hdet
  refine ⟨f, hf, hnz, fun i c hc => ?_⟩
  have hw := (T (i + 1)).property.2.2.2 f hf
    (fun z hz => (htail (i + 1) z hz).trans_lt (half_lt_self (he (i + 1)))) i rfl c hc
  obtain ⟨Y, _, hY, w, hw, hw0⟩ := hw
  refine ⟨closedBall c (radius i), Subset.rfl, isCompact_closedBall _ _, w, ?_, hw0⟩
  exact fun p b hb => hw p b (fun y hy => hb y (hY.trans (image_mono ball_subset_closedBall) hy))

private lemma contDiffOn_of_uniformLimit_entire_on_ball
    {F : ℕ → Point n → Point n} {f : Point n → Point n} {R : ℝ}
    (hF : ∀ k, Differentiable ℂ (F k))
    (hconv : TendstoUniformlyOn F f atTop (ball 0 R)) : ContDiffOn ℂ 1 f (ball 0 R) := by
  let D (k : ℕ) := fderiv ℂ (F k)
  let G (x : Point n) := limUnder atTop (fun k => D k x)
  have hc (x : Point n) (hx : x ∈ ball 0 R) :
      ∃ t > (0 : ℝ), closedBall x t ⊆ ball 0 R ∧
        UniformCauchySeqOn D atTop (closedBall x t) := by
    let t := (R - ‖x‖) / 3
    have ht : 0 < t := by dsimp [t]; linarith [mem_ball_zero_iff.mp hx]
    have hsub {y : Point n} (hy : y ∈ closedBall x t) : ball y t ⊆ ball 0 R := by
      intro z hz
      rw [mem_ball, dist_zero_right]
      have h := dist_triangle z y (0 : Point n)
      have h' := dist_triangle y x (0 : Point n)
      rw [dist_zero_right, dist_zero_right] at h h'
      dsimp [t] at *
      linarith [mem_ball.mp hz, mem_closedBall.mp hy, mem_ball_zero_iff.mp hx]
    refine ⟨t, ht, ?_, ?_⟩
    · exact fun y hy => hsub hy (mem_ball_self ht)
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hconv.uniformCauchySeqOn
      (ε * t / 4) (by positivity)
    refine ⟨N, fun j hj k hk z hz => ?_⟩
    have hdiff : Differentiable ℂ (F j - F k) := (hF j).sub (hF k)
    have hd := ((hF j z).hasFDerivAt.sub (hF k z).hasFDerivAt).fderiv
    have hnorm : ‖fderiv ℂ (F j - F k) z‖ ≤ (2 * (ε * t / 4)) / t :=
      norm_fderiv_le_of_norm_bound hdiff.differentiableOn ht (fun y hy => by
        simpa [dist_eq_norm] using (hN j hj k hk y (hsub hz hy)).le)
    rw [hd] at hnorm
    rw [dist_eq_norm]
    have hhalf : (2 * (ε * t / 4)) / t = ε / 2 := by
      field_simp
      norm_num
    linarith
  have ht (x : Point n) (hx : x ∈ ball 0 R) : Tendsto (fun k => D k x) atTop (𝓝 (G x)) := by
    obtain ⟨t, ht, _, hc⟩ := hc x hx
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (hc.cauchySeq (mem_closedBall_self ht.le)))
  have hLoc : TendstoLocallyUniformlyOn D G atTop (ball 0 R) := by
    rw [tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨t, ht', hsub, hc⟩ := hc x hx
    refine ⟨closedBall x t, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x ht'), ?_⟩
    exact Metric.tendstoUniformlyOn_iff.mp (hc.tendstoUniformlyOn_of_tendsto
      (fun y hy => ht y (hsub hy))) ε hε
  have hG (x : Point n) (hx : x ∈ ball 0 R) : HasFDerivAt f (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball hLoc
      (fun k z _ => (hF k z).hasFDerivAt) (fun z hz => hconv.tendsto_at hz) hx
  have hdiff : DifferentiableOn ℂ f (ball 0 R) := fun x hx => (hG x hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn G (ball 0 R) := hLoc.continuousOn
    (Eventually.of_forall (fun k => ((entire_contDiff_one (hF k)).continuous_fderiv (by norm_num)).continuousOn)).frequently
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨hdiff, by simp, contDiffOn_zero.mpr (hcont.congr fun x hx => (hG x hx).fderiv)⟩

private lemma scalar_attracting_local_conjugacy {g : Point n → Point n}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    (hgD : HasFDerivAt g ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (Point n)) 0) :
    ∃ r > (0 : ℝ), ∃ H : Point n → Point n,
      MapsTo g (ball 0 r) (ball 0 r) ∧ ContDiffOn ℂ 1 H (ball 0 r) ∧ H 0 = 0 ∧
      HasFDerivAt H (ContinuousLinearMap.id ℂ (Point n)) 0 ∧
      (∀ z ∈ ball 0 r, H (g z) = (1 / 2 : ℂ) • H z) ∧
      TendstoUniformlyOn (fun k : ℕ => fun z => (2 : ℂ) ^ k • g^[k] z) H atTop (ball 0 r) := by
  let E : Point n → Point n := fun z => g z - (1 / 2 : ℂ) • z
  have hE0 : E 0 = 0 := by simp [E, hg0]
  have hEd : Differentiable ℂ E := hg.sub (differentiable_id.fun_const_smul (1 / 2 : ℂ))
  have hEderiv : HasFDerivAt E (0 : Point n →L[ℂ] Point n) 0 := by
    simpa [E] using hgD.sub ((hasFDerivAt_id (0 : Point n)).const_smul (1 / 2 : ℂ))
  have hlittle : (fun z => E z - E 0) =o[𝓝 0] (fun z => ‖z - (0 : Point n)‖ ^ (1 : ℕ)) := by
    simpa using hEderiv.isLittleO.norm_right
  have hsmall : ∀ᶠ z in 𝓝 (0 : Point n), ‖E z‖ ≤ (1 / 8 : ℝ) * ‖z‖ := by
    simpa [hE0] using (Asymptotics.isLittleO_iff.mp hlittle (show (0 : ℝ) < 1 / 8 by norm_num))
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  have hcontract (z : Point n) (hz : z ∈ ball 0 r) : ‖g z‖ ≤ (5 / 8 : ℝ) * ‖z‖ := by
    have hv := norm_add_le (E z) ((1 / 2 : ℂ) • z)
    have hs : E z + (1 / 2 : ℂ) • z = g z := sub_add_cancel _ _
    rw [hs, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hv
    linarith [hsmall z hz]
  have hmaps : MapsTo g (ball 0 r) (ball 0 r) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [hcontract z (mem_ball_zero_iff.mpr hz), norm_nonneg z]
  have hquad (z : Point n) (hz : z ∈ ball 0 r) : ‖E z‖ ≤ (1 / (8 * r)) * ‖z‖ ^ 2 := by
    have hmapsE : MapsTo E (ball 0 r) (closedBall (E 0) (r / 8)) := by
      intro y hy
      rw [hE0, mem_closedBall_zero_iff]
      linarith [hsmall y hy, mem_ball_zero_iff.mp hy]
    have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hEd.differentiableOn
      hmapsE hlittle hz
    rw [hE0, dist_zero_right, dist_zero_right] at h
    convert h using 1
    norm_num
    field_simp
  have hG (k : ℕ) (z : Point n) (hz : z ∈ ball 0 r) :
      g^[k] z ∈ ball 0 r ∧ ‖g^[k] z‖ ≤ (5 / 8 : ℝ) ^ k * ‖z‖ := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hmaps ih.1, (hcontract _ ih.1).trans ?_⟩
      rw [pow_succ, mul_comm ((5 / 8 : ℝ) ^ k) (5 / 8), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 (by norm_num)
  let A (k : ℕ) (z : Point n) := (2 : ℂ) ^ k • g^[k] z
  let b : ℝ := 2 * (5 / 8 : ℝ) ^ 2
  have hb₀ : 0 ≤ b := by norm_num [b]
  have hb : b < 1 := by norm_num [b]
  let C (z : Point n) : ℝ := (1 / (4 * r)) * ‖z‖ ^ 2
  have hstep (z : Point n) (hz : z ∈ ball 0 r) (k : ℕ) :
      dist (A k z) (A (k + 1) z) ≤ C z * b ^ k := by
    rw [dist_comm, dist_eq_norm]
    have heq : A (k + 1) z - A k z = (2 : ℂ) ^ (k + 1) • E (g^[k] z) := by
      change (2 : ℂ) ^ (k + 1) • g^[k + 1] z - (2 : ℂ) ^ k • g^[k] z =
        (2 : ℂ) ^ (k + 1) • (g (g^[k] z) - (1 / 2 : ℂ) • g^[k] z)
      rw [Function.iterate_succ_apply', smul_sub, smul_smul]
      congr 2
      rw [pow_succ]
      ring
    rw [heq, norm_smul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ (2 : ℝ) ^ (k + 1) * ((1 / (8 * r)) * ‖g^[k] z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hquad _ (hG k z hz).1) (by positivity)
      _ ≤ (2 : ℝ) ^ (k + 1) * ((1 / (8 * r)) * (((5 / 8 : ℝ) ^ k * ‖z‖) ^ 2)) := by
        gcongr
        exact (hG k z hz).2
      _ = C z * b ^ k := by
        dsimp [C, b]
        rw [pow_succ, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
        ring
  let H (z : Point n) := limUnder atTop (fun k => A k z)
  have hlim (z : Point n) (hz : z ∈ ball 0 r) : Tendsto (fun k => A k z) atTop (𝓝 (H z)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric b (C z) hb (hstep z hz)))
  have htail (z : Point n) (hz : z ∈ ball 0 r) (k : ℕ) :
      dist (A k z) (H z) ≤ C z * b ^ k / (1 - b) :=
    dist_le_of_le_geometric_of_tendsto b (C z) hb (hstep z hz) (hlim z hz) k
  have hH0 : H 0 = 0 := by
    apply tendsto_nhds_unique (hlim 0 (mem_ball_self hr))
    simp [A, Function.iterate_fixed hg0]
  have hHderiv : HasFDerivAt H (ContinuousLinearMap.id ℂ (Point n)) 0 := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    let d := ε * (4 * r) * (1 - b)
    have hd : 0 < d := by dsimp [d]; positivity
    filter_upwards [ball_mem_nhds (0 : Point n) hr, ball_mem_nhds (0 : Point n) hd] with z hz hdz
    have ht := htail z hz 0
    have ha0 : A 0 z = z := by simp [A]
    rw [ha0, pow_zero, mul_one, dist_comm, dist_eq_norm] at ht
    simp only [hH0, sub_zero, ContinuousLinearMap.id_apply]
    apply ht.trans
    dsimp [C]
    apply (div_le_iff₀ (sub_pos.mpr hb)).mpr
    have hnorm : ‖z‖ ≤ d := (mem_ball_zero_iff.mp hdz).le
    calc
      (1 / (4 * r)) * ‖z‖ ^ 2 = (‖z‖ / (4 * r)) * ‖z‖ := by ring
      _ ≤ (d / (4 * r)) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnorm (by positivity)) (norm_nonneg _)
      _ = (ε * ‖z‖) * (1 - b) := by
        dsimp [d]
        field_simp
  have huniform : TendstoUniformlyOn A H atTop (ball 0 r) := by
    have hdecay : Tendsto (fun k : ℕ => (r / 4) * b ^ k / (1 - b)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb).const_mul (r / 4)).div_const (1 - b)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hdecay ε hε] with k hk z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    rw [dist_comm]
    apply (htail z hz k).trans_lt
    apply lt_of_le_of_lt _ hk
    have hC : C z ≤ r / 4 := by
      dsimp [C]
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < 4 * r)]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    gcongr
  have hintertwine (z : Point n) (hz : z ∈ ball 0 r) : H (g z) = (1 / 2 : ℂ) • H z := by
    apply tendsto_nhds_unique (hlim _ (hmaps hz))
    have h := ((tendsto_add_atTop_iff_nat 1).mpr (hlim z hz)).const_smul (1 / 2 : ℂ)
    apply h.congr
    intro k
    dsimp [A]
    rw [smul_smul, pow_succ]
    congr 1
    ring
  refine ⟨r, hr, H, hmaps, ?_, hH0, hHderiv, hintertwine, huniform⟩
  exact contDiffOn_of_uniformLimit_entire_on_ball
    (F := A) (fun k => (hg.iterate k).fun_const_smul ((2 : ℂ) ^ k)) huniform

theorem exists_chart_of_scalar_attracting_automorphism {g h : Point n → Point n} {U : Set (Point n)}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hleft : LeftInverse h g) (hright : RightInverse h g)
    (hg0 : g 0 = 0)
    (hgD : HasFDerivAt g ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (Point n)) 0)
    (hU : IsOpen U) (hU0 : (0 : Point n) ∈ U) (hUinv : MapsTo h U U) :
    ∃ f : Point n → Point n, IsEntireChart f ∧ range f ⊆ U ∧ PolynomialLeftInverseApproximation f := by
  obtain ⟨r, hr, H, _, hH, hH0, hHD, hconj, hconv⟩ :=
    scalar_attracting_local_conjugacy hg hg0 hgD
  have hHstrict : HasStrictFDerivAt H (ContinuousLinearEquiv.refl ℂ (Point n) : Point n →L[ℂ] Point n) 0 :=
    (hH.contDiffAt (ball_mem_nhds _ hr)).hasStrictFDerivAt' hHD one_ne_zero
  let e := hHstrict.toOpenPartialHomeomorph H
  have he0 : (0 : Point n) ∈ e.source := hHstrict.mem_toOpenPartialHomeomorph_source
  have heH : (e : Point n → Point n) = H := hHstrict.toOpenPartialHomeomorph_coe
  have he0' : (0 : Point n) ∈ e.target := by
    simpa [heH, hH0] using e.map_source he0
  have heI0 : e.symm 0 = 0 := by
    simpa [heH, hH0] using e.left_inv he0
  let J : Set (Point n) := {z | (fderiv ℂ H z).det ≠ 0}
  have hJo : IsOpen (ball (0 : Point n) r ∩ J) :=
    (hH.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).isOpen_inter_preimage isOpen_ball
      (isOpen_ne.preimage ContinuousLinearMap.continuous_det)
  have hJ0 : (0 : Point n) ∈ J := by
    change (fderiv ℂ H 0).det ≠ 0
    rw [hHD.fderiv]
    simp [ContinuousLinearMap.det]
  let V := (ball (0 : Point n) r ∩ J) ∩ (U ∩ (e.source ∩ g ⁻¹' e.source))
  have hVo : IsOpen V :=
    hJo.inter (hU.inter (e.open_source.inter (e.open_source.preimage hg.continuous)))
  have hV0 : (0 : Point n) ∈ V := ⟨⟨mem_ball_self hr, hJ0⟩, hU0, he0, by simpa [hg0] using he0⟩
  let W := e.target ∩ e.symm ⁻¹' V
  have hWo : IsOpen W := e.symm.continuousOn.isOpen_inter_preimage e.open_target hVo
  have hW0 : (0 : Point n) ∈ W := ⟨he0', by simpa only [mem_preimage, heI0] using hV0⟩
  obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.mp hWo 0 hW0
  let I : Point n → Point n := e.symm
  have hI (y : Point n) (hy : y ∈ ball 0 s) :
      I y ∈ V ∧ H (I y) = y := ⟨(hsW hy).2, by simpa only [← heH] using e.right_inv (hsW hy).1⟩
  have hId : DifferentiableOn ℂ I (ball 0 s) := by
    intro y hy
    have hiy := hI y hy
    let L : Point n →L[ℂ] Point n := fderiv ℂ H (I y)
    have hdet : L.det ≠ 0 := hiy.1.1.2
    have hlin : Injective L := L.toLinearMap.ker_eq_bot.mp (by
      by_contra hker
      exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker))
    let l := (LinearEquiv.ofInjectiveEndo L.toLinearMap hlin).toContinuousLinearEquiv
    have hCd : ContDiffAt ℂ 1 H (I y) := hH.contDiffAt (isOpen_ball.mem_nhds hiy.1.1.1)
    have hstrict : HasStrictFDerivAt H (l : Point n →L[ℂ] Point n) (I y) :=
      hCd.hasStrictFDerivAt one_ne_zero
    have hinv := (e.eventually_left_inverse hiy.1.2.2.1)
    simp only [heH] at hinv
    have hdiff := (hstrict.to_local_left_inverse hinv).differentiableAt
    rw [hiy.2] at hdiff
    exact hdiff.differentiableWithinAt
  have hscale {y : Point n} (hy : y ∈ ball 0 s) : (1 / 2 : ℂ) • y ∈ ball 0 s := by
    rw [mem_ball_zero_iff, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [mem_ball_zero_iff.mp hy, norm_nonneg y]
  have hIg (y : Point n) (hy : y ∈ ball 0 s) : I ((1 / 2 : ℂ) • y) = g (I y) := by
    have hiy := hI y hy
    have heq : H (g (I y)) = (1 / 2 : ℂ) • y := by rw [hconj _ hiy.1.1.1, hiy.2]
    have h := e.left_inv hiy.1.2.2.2
    simpa only [heH, heq] using h
  let S (k : ℕ) (y : Point n) := ((1 / 2 : ℂ) ^ k) • y
  let A (k : ℕ) (y : Point n) := (2 : ℂ) ^ k • y
  let D (k : ℕ) : Set (Point n) := S k ⁻¹' ball 0 s
  have hSd (k : ℕ) : Differentiable ℂ (S k) :=
    (differentiable_id (𝕜 := ℂ) (E := Point n)).fun_const_smul ((1 / 2 : ℂ) ^ k)
  have hSo (k : ℕ) : IsOpen (D k) := isOpen_ball.preimage (hSd k).continuous
  have hSs (k : ℕ) (y : Point n) : S (k + 1) y = (1 / 2 : ℂ) • S k y := by
    change (1 / 2 : ℂ) ^ (k + 1) • y = (1 / 2 : ℂ) • ((1 / 2 : ℂ) ^ k • y)
    rw [smul_smul, pow_succ, mul_comm ((1 / 2 : ℂ) ^ k)]
  have hDmono : Monotone D := by
    apply monotone_nat_of_le_succ
    intro k y hy
    change S k y ∈ ball 0 s at hy
    change S (k + 1) y ∈ ball 0 s
    rw [hSs]
    exact hscale hy
  have hDnorm (k : ℕ) (y : Point n) : ‖S k y‖ = (1 / 2 : ℝ) ^ k * ‖y‖ := by
    change ‖((1 / 2 : ℂ) ^ k) • y‖ = _
    rw [norm_smul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hDcover (K : Set (Point n)) (hK : IsCompact K) : ∃ k, K ⊆ D k := by
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : Point n)
    have hdecay : Tendsto (fun k : ℕ => M * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul M
    obtain ⟨k, hk⟩ := (eventually_atTop.mp (Metric.tendsto_nhds.mp hdecay s hs))
    refine ⟨k, fun y hy => mem_ball_zero_iff.mpr ?_⟩
    rw [hDnorm]
    have hk' := hk k le_rfl
    rw [Real.dist_eq, sub_zero] at hk'
    calc
      _ ≤ (1 / 2 : ℝ) ^ k * M :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hM hy)) (by positivity)
      _ < s := by rw [mul_comm]; exact (le_abs_self _).trans_lt hk'
  let F (k : ℕ) (y : Point n) := h^[k] (I (S k y))
  have hF (k : ℕ) : DifferentiableOn ℂ (F k) (D k) := by
    intro y hy
    have hsy : S k y ∈ ball 0 s := hy
    have hIat := (hId (S k y) hsy).differentiableAt (isOpen_ball.mem_nhds hsy)
    exact (((hh.iterate k) (I (S k y))).comp y (hIat.comp y (hSd k y))).differentiableWithinAt
  have hFstep (k : ℕ) (y : Point n) (hy : y ∈ D k) : F (k + 1) y = F k y := by
    change h^[k + 1] (I (S (k + 1) y)) = h^[k] (I (S k y))
    rw [hSs, hIg _ hy, Function.iterate_succ_apply, hleft]
  have hFstable {k m : ℕ} (hkm : k ≤ m) {y : Point n} (hy : y ∈ D k) : F m y = F k y := by
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hFstep m y (hDmono hm hy)).trans ih
  have hDex (y : Point n) : ∃ k, y ∈ D k := by
    obtain ⟨k, hk⟩ := hDcover {y} isCompact_singleton
    exact ⟨k, hk (mem_singleton y)⟩
  let f (y : Point n) := F ((hDex y).choose) y
  have hfF {k : ℕ} {y : Point n} (hy : y ∈ D k) : f y = F k y := by
    have h₁ := hFstable (le_max_left (hDex y).choose k) (hDex y).choose_spec
    have h₂ := hFstable (le_max_right (hDex y).choose k) hy
    exact h₁.symm.trans h₂
  have hf : Differentiable ℂ f := by
    intro y
    obtain ⟨k, hk⟩ := hDex y
    have hnh := (hSo k).mem_nhds hk
    exact ((hF k y hk).differentiableAt hnh).congr_of_eventuallyEq
      (eventually_of_mem hnh fun _ hz => hfF hz)
  have hfU : range f ⊆ U := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨k, hk⟩ := hDex y
    rw [hfF hk]
    exact hUinv.iterate k (hI _ hk).1.2.1
  have hAS (k : ℕ) (y : Point n) : A k (S k y) = y := by
    dsimp [A, S]
    rw [smul_smul, ← mul_pow, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_pow, one_smul]
  have happrox : PolynomialLeftInverseApproximation f := by
    intro K hK ε hε
    obtain ⟨k, hk⟩ := hDcover K hK
    let C : ℝ := (2 : ℝ) ^ k
    have hC : 0 < C := by dsimp [C]; positivity
    obtain ⟨m, hm⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hconv
      (ε / (2 * C)) (by positivity))
    let V (z : Point n) := A (m + k) (g^[m + k] z)
    have hV : Differentiable ℂ V := (hg.iterate (m + k)).fun_const_smul ((2 : ℂ) ^ (m + k))
    have herror (y : Point n) (hy : y ∈ K) : ‖V (f y) - y‖ < ε / 2 := by
      have hyD := hk hy
      have hyI : I (S k y) ∈ ball 0 r := (hI _ hyD).1.1.1
      have hGM : g^[m + k] (f y) = g^[m] (I (S k y)) := by
        rw [hfF hyD, Function.iterate_add_apply]
        change g^[m] (g^[k] (h^[k] (I (S k y)))) = _
        rw [hright.iterate k]
      have hbound := hm m le_rfl _ hyI
      rw [(hI _ hyD).2, dist_comm, dist_eq_norm] at hbound
      show ‖A (m + k) (g^[m + k] (f y)) - y‖ < ε / 2
      rw [hGM]
      nth_rw 2 [← hAS k y]
      have hVadd : A (m + k) (g^[m] (I (S k y))) = A k (A m (g^[m] (I (S k y)))) := by
        simp only [A, smul_smul, pow_add, mul_comm ((2 : ℂ) ^ m)]
      rw [hVadd]
      change ‖(2 : ℂ) ^ k • A m (g^[m] (I (S k y))) - (2 : ℂ) ^ k • S k y‖ < _
      rw [← smul_sub, norm_smul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hbound hC)
      dsimp [C]
      field_simp
      exact le_rfl
    have hp (i : Fin n) := entire_approx (differentiable_pi.mp hV i)
      (hK.image hf.continuous) (half_pos hε)
    choose p hp using hp
    refine ⟨p, fun y hy => ?_⟩
    have hpoly : ‖(fun i => MvPolynomial.eval (f y) (p i)) - V (f y)‖ ≤ ε / 2 :=
      (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i => (hp i _ (mem_image_of_mem _ hy)).le
    linarith [norm_sub_le_norm_sub_add_norm_sub
      (fun i => MvPolynomial.eval (f y) (p i)) (V (f y)) y, herror y hy]
  exact ⟨f, isEntireChart_of_injective_of_det_ne_zero hf
      (injective_of_polynomialLeftInverseApproximation happrox)
      (fun x h => LinearMap.det_eq_zero_iff_ker_ne_bot.mp h
        ((fderiv ℂ f x).toLinearMap.ker_eq_bot.mpr
          (injective_fderiv_of_polynomialLeftInverseApproximation hf happrox x))), hfU, happrox⟩

private def pointPair (z w : ℂ) : Point 2 := Fin.cases z (fun _ => w)

private lemma pointPair_zero (z w : ℂ) : pointPair z w 0 = z := rfl

private lemma pointPair_one (z w : ℂ) : pointPair z w 1 = w := rfl

private lemma pointPair_eta (x : Point 2) : pointPair (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

private lemma differentiable_pointPair {f h : Point 2 → ℂ}
    (hf : Differentiable ℂ f) (hh : Differentiable ℂ h) :
    Differentiable ℂ (fun x => pointPair (f x) (h x)) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hh

private def horizontalShear (a : ℂ) (x : Point 2) : Point 2 :=
  pointPair ((x 0 + 1) * Complex.exp (a * x 1) - 1) (x 1)

private def verticalShear (b : ℂ) (x : Point 2) : Point 2 :=
  pointPair (x 0) (x 1 + b * x 0)

private def verticalScale (d : ℂ) (x : Point 2) : Point 2 :=
  pointPair (x 0) (d * x 1)

private lemma horizontalShear_cancel (a : ℂ) : LeftInverse (horizontalShear (-a)) (horizontalShear a) := by
  intro x
  simp only [horizontalShear, pointPair_zero, pointPair_one, sub_add_cancel, neg_mul]
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, add_sub_cancel_right]
  exact pointPair_eta x

private lemma verticalShear_cancel (b : ℂ) : LeftInverse (verticalShear (-b)) (verticalShear b) := by
  intro x
  simp only [verticalShear, pointPair_zero, pointPair_one, neg_mul, add_assoc, add_neg_cancel, add_zero]
  exact pointPair_eta x

private lemma verticalScale_cancel (d : ℂ) (hd : d ≠ 0) :
    LeftInverse (verticalScale d⁻¹) (verticalScale d) := by
  intro x
  simp only [verticalScale, pointPair_zero, pointPair_one, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  exact pointPair_eta x

private lemma differentiable_horizontalShear (a : ℂ) : Differentiable ℂ (horizontalShear a) := by
  change Differentiable ℂ (fun x : Point 2 => pointPair
    ((x 0 + 1) * Complex.exp (a * x 1) - 1) (x 1))
  have hx : Differentiable ℂ (fun x : Point 2 => x 0) := differentiable_apply 0
  have hy : Differentiable ℂ (fun x : Point 2 => x 1) := differentiable_apply 1
  exact differentiable_pointPair (((hx.add_const 1).mul (hy.const_mul a).cexp).sub_const 1) hy

private lemma differentiable_verticalShear (b : ℂ) : Differentiable ℂ (verticalShear b) :=
  differentiable_pointPair (differentiable_apply 0)
    ((differentiable_apply 1).add ((differentiable_apply 0).const_mul b))

private lemma differentiable_verticalScale (d : ℂ) : Differentiable ℂ (verticalScale d) :=
  differentiable_pointPair (differentiable_apply 0) ((differentiable_apply 1).const_mul d)

private lemma horizontalShear_preserves (a : ℂ) {x : Point 2} (hx : x 0 + 1 ≠ 0) :
    horizontalShear a x 0 + 1 ≠ 0 := by
  simp only [horizontalShear, pointPair_zero, sub_add_cancel]
  exact mul_ne_zero hx (Complex.exp_ne_zero _)

private lemma verticalShear_preserves (b : ℂ) {x : Point 2} (hx : x 0 + 1 ≠ 0) :
    verticalShear b x 0 + 1 ≠ 0 := hx

private lemma verticalScale_preserves (d : ℂ) {x : Point 2} (hx : x 0 + 1 ≠ 0) :
    verticalScale d x 0 + 1 ≠ 0 := hx

private lemma horizontalShear_derivs {f h : Point 2 → ℂ}
    {F H : Point 2 →L[ℂ] ℂ}
    (hf : HasFDerivAt f F 0) (hh : HasFDerivAt h H 0) (hf0 : f 0 = 0) (hh0 : h 0 = 0) (a : ℂ) :
    HasFDerivAt (fun x => (f x + 1) * Complex.exp (a * h x) - 1) (F + a • H) 0 := by
  have hd := (((hf.add_const 1).mul ((hh.const_mul a).cexp)).sub_const 1)
  simpa [hf0, hh0, add_comm] using hd

theorem exists_runge_chart_avoiding_hyperplane :
    ∃ f : Point 2 → Point 2, IsEntireChart f ∧ (∀ z, f z 0 ≠ 0) ∧
      PolynomialLeftInverseApproximation f := by
  let g := horizontalShear 1 ∘ verticalShear (-1 / 2) ∘ horizontalShear (-2) ∘
    verticalShear (1 / 4) ∘ verticalScale (1 / 4)
  let h := verticalScale 4 ∘ verticalShear (-1 / 4) ∘ horizontalShear 2 ∘
    verticalShear (1 / 2) ∘ horizontalShear (-1)
  have hg : Differentiable ℂ g := (differentiable_horizontalShear _).comp
    ((differentiable_verticalShear _).comp ((differentiable_horizontalShear _).comp
      ((differentiable_verticalShear _).comp (differentiable_verticalScale _))))
  have hh : Differentiable ℂ h := (differentiable_verticalScale _).comp
    ((differentiable_verticalShear _).comp ((differentiable_horizontalShear _).comp
      ((differentiable_verticalShear _).comp (differentiable_horizontalShear _))))
  have hleft : LeftInverse h g := by
    intro x
    have h₁ := horizontalShear_cancel (1 : ℂ)
    have h₂ : LeftInverse (verticalShear (1 / 2)) (verticalShear (-1 / 2)) := by
      convert verticalShear_cancel (-1 / 2 : ℂ) using 2
      ring
    have h₃ : LeftInverse (horizontalShear 2) (horizontalShear (-2)) := by
      simpa only [neg_neg] using horizontalShear_cancel (-2 : ℂ)
    have h₄ : LeftInverse (verticalShear (-1 / 4)) (verticalShear (1 / 4)) := by
      convert verticalShear_cancel (1 / 4 : ℂ) using 2
      ring
    have h₅ : LeftInverse (verticalScale 4) (verticalScale (1 / 4)) := by
      convert verticalScale_cancel (1 / 4 : ℂ) (by norm_num) using 2
      norm_num
    dsimp only [g, h, Function.comp_apply]
    rw [h₁, h₂, h₃, h₄, h₅]
  have hright : RightInverse h g := by
    intro x
    have h₁ : LeftInverse (horizontalShear 1) (horizontalShear (-1)) := by
      simpa only [neg_neg] using horizontalShear_cancel (-1 : ℂ)
    have h₂ : LeftInverse (verticalShear (-1 / 2)) (verticalShear (1 / 2)) := by
      convert verticalShear_cancel (1 / 2 : ℂ) using 2
      ring
    have h₃ := horizontalShear_cancel (2 : ℂ)
    have h₄ : LeftInverse (verticalShear (1 / 4)) (verticalShear (-1 / 4)) := by
      convert verticalShear_cancel (-1 / 4 : ℂ) using 2
      ring
    have h₅ : LeftInverse (verticalScale (1 / 4)) (verticalScale 4) := by
      convert verticalScale_cancel (4 : ℂ) (by norm_num) using 2
      norm_num
    dsimp only [g, h, Function.comp_apply]
    rw [h₅, h₄, h₃, h₂, h₁]
  have hg0 : g 0 = 0 := by
    have h00 : pointPair (0 : ℂ) 0 = 0 := pointPair_eta (0 : Point 2)
    simp [g, horizontalShear, verticalShear, verticalScale, pointPair_zero, pointPair_one, h00]
  have hgD : HasFDerivAt g ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (Point 2)) 0 := by
    let X := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
    let Y := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1
    have hX : HasFDerivAt (fun x : Point 2 => x 0) X 0 := X.hasFDerivAt
    have hY : HasFDerivAt (fun x : Point 2 => x 1) Y 0 := Y.hasFDerivAt
    have hW := (hY.const_mul (1 / 4 : ℂ)).fun_add (hX.const_mul (1 / 4 : ℂ))
    have hZ := horizontalShear_derivs hX hW rfl (by simp) (-2)
    have hV := hW.fun_add (hZ.const_mul (-1 / 2 : ℂ))
    have hT := horizontalShear_derivs hZ hV (by simp) (by simp) 1
    let L : Point 2 →L[ℂ] Point 2 := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (Point 2)
    have hform : L = ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.proj i).comp L) := by
      ext x i
      rfl
    change HasFDerivAt g L 0
    rw [hform]
    apply hasFDerivAt_pi.mpr
    intro i
    have hzero : (ContinuousLinearMap.proj 0).comp L =
        X + (-2 : ℂ) • ((1 / 4 : ℂ) • Y + (1 / 4 : ℂ) • X) +
        (1 : ℂ) • ((1 / 4 : ℂ) • Y + (1 / 4 : ℂ) • X +
          (-1 / 2 : ℂ) • (X + (-2 : ℂ) • ((1 / 4 : ℂ) • Y + (1 / 4 : ℂ) • X))) := by
      ext x
      simp [X, Y, L, smul_eq_mul]
      ring
    have hone : (ContinuousLinearMap.proj 1).comp L =
        (1 / 4 : ℂ) • Y + (1 / 4 : ℂ) • X +
          (-1 / 2 : ℂ) • (X + (-2 : ℂ) • ((1 / 4 : ℂ) • Y + (1 / 4 : ℂ) • X)) := by
      ext x
      simp [X, Y, L, smul_eq_mul]
      ring
    fin_cases i
    · change HasFDerivAt (fun x => g x 0) ((ContinuousLinearMap.proj 0).comp L) 0
      rw [hzero]
      simpa only [g, Function.comp_apply, horizontalShear, verticalShear, verticalScale,
        pointPair_zero, pointPair_one] using hT
    · change HasFDerivAt (fun x => g x 1) ((ContinuousLinearMap.proj 1).comp L) 0
      rw [hone]
      simpa only [g, Function.comp_apply, horizontalShear, verticalShear, verticalScale,
        pointPair_zero, pointPair_one] using hV
  let U : Set (Point 2) := {x | x 0 + 1 ≠ 0}
  have hU : IsOpen U := by
    have hcont : Continuous (fun x : Point 2 => x 0 + 1) := (continuous_apply 0).add_const _
    exact isOpen_ne.preimage hcont
  have hU0 : (0 : Point 2) ∈ U := by simp [U]
  have hUh : MapsTo h U U := fun _ hx => verticalScale_preserves _ (verticalShear_preserves _
    (horizontalShear_preserves _ (verticalShear_preserves _ (horizontalShear_preserves _ hx))))
  obtain ⟨F, hF, hFU, hFP⟩ := exists_chart_of_scalar_attracting_automorphism
    hg hh hleft hright hg0 hgD hU hU0 hUh
  let p := pointPair 1 0
  let f (z : Point 2) := F z + p
  have hf : Differentiable ℂ f := hF.1.add_const p
  have hFnz (z : Point 2) : f z 0 ≠ 0 := hFU (mem_range_self z)
  have hfp : PolynomialLeftInverseApproximation f := by
    intro K hK ε hε
    obtain ⟨P, hP⟩ := hFP K hK (ε / 2) (half_pos hε)
    have hd (i : Fin 2) :
        Differentiable ℂ (fun w : Point 2 => MvPolynomial.eval (w - p) (P i)) :=
      (differentiable_polynomialEval (P i)).comp (differentiable_id.sub_const p)
    choose Q hQ using fun i => entire_approx (hd i) (hK.image hf.continuous) (half_pos hε)
    refine ⟨Q, fun z hz => ?_⟩
    have hQ' (i : Fin 2) := hQ i (f z) (mem_image_of_mem _ hz)
    have heq : f z - p = F z := add_sub_cancel_right _ _
    simp only [heq] at hQ'
    have hdist : ‖(fun i => MvPolynomial.eval (f z) (Q i)) -
        (fun i => MvPolynomial.eval (F z) (P i))‖ ≤ ε / 2 :=
      (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i => (hQ' i).le
    linarith [norm_sub_le_norm_sub_add_norm_sub
      (fun i => MvPolynomial.eval (f z) (Q i)) (fun i => MvPolynomial.eval (F z) (P i)) z,
      hP z hz]
  exact ⟨f, isEntireChart_of_injective_of_det_ne_zero hf
    (injective_of_polynomialLeftInverseApproximation hfp)
    (fun x h => LinearMap.det_eq_zero_iff_ker_ne_bot.mp h
      ((fderiv ℂ f x).toLinearMap.ker_eq_bot.mpr
        (injective_fderiv_of_polynomialLeftInverseApproximation hf hfp x))), hFnz, hfp⟩

def hyperplaneComplement : Set (Point 2) := {z | z 0 ≠ 0}

private lemma isOpen_hyperplaneComplement : IsOpen hyperplaneComplement :=
  isOpen_ne.preimage (continuous_apply 0)

private def relativeHolomorphicHull (U K : Set (Point 2)) : Set (Point 2) :=
  {w ∈ U | ∀ (p : Point 2 → ℂ), DifferentiableOn ℂ p U →
    ∀ b : ℝ, (∀ x ∈ K, ‖p x‖ ≤ b) → ‖p w‖ ≤ b}

private lemma relativeHolomorphicHull_subset_polynomialHull (U K : Set (Point 2)) :
    relativeHolomorphicHull U K ⊆ polynomialHull K :=
  fun _ hw p b hb => hw.2 _ (differentiable_polynomialEval p).differentiableOn b hb

def IsRelativelyRungeChart (f : Point 2 → Point 2) : Prop :=
  IsEntireChart f ∧ range f ⊆ hyperplaneComplement ∧
  ∀ K : Set (Point 2), IsCompact K →
    relativeHolomorphicHull hyperplaneComplement (f '' K) = f '' polynomialHull K

private lemma relativelyRungeChart_of_polynomialLeftInverseApproximation
    {f : Point 2 → Point 2} (hf : IsEntireChart f) (hsub : range f ⊆ hyperplaneComplement)
    (happrox : PolynomialLeftInverseApproximation f) : IsRelativelyRungeChart f := by
  refine ⟨hf, hsub, fun K hK => Subset.antisymm ?_ ?_⟩
  · rw [← polynomialHull_image_eq_of_polynomialLeftInverseApproximation hf.1 happrox hK]
    exact relativeHolomorphicHull_subset_polynomialHull _ _
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hsub (mem_range_self z), fun p hp b hb => ?_⟩
    have hpf : Differentiable ℂ (p ∘ f) :=
      differentiableOn_univ.mp (hp.comp hf.1.differentiableOn (fun _ _ => hsub (mem_range_self _)))
    exact entire_norm_bound_on_polynomialHull hK hz hpf (fun x hx => hb _ (mem_image_of_mem _ hx))

structure ComplementAutomorphism where
  toFun : Point 2 → Point 2
  invFun : Point 2 → Point 2
  map_mem : MapsTo toFun hyperplaneComplement hyperplaneComplement
  inv_mem : MapsTo invFun hyperplaneComplement hyperplaneComplement
  diff : DifferentiableOn ℂ toFun hyperplaneComplement
  inv_diff : DifferentiableOn ℂ invFun hyperplaneComplement
  left_inv : LeftInvOn invFun toFun hyperplaneComplement
  right_inv : RightInvOn invFun toFun hyperplaneComplement

private lemma ComplementAutomorphism.relativeHolomorphicHull_image (e : ComplementAutomorphism)
    {K : Set (Point 2)} (hK : K ⊆ hyperplaneComplement) :
    relativeHolomorphicHull hyperplaneComplement (e.invFun '' K) =
      e.invFun '' relativeHolomorphicHull hyperplaneComplement K := by
  ext x
  constructor
  · intro hx
    refine ⟨e.toFun x, ⟨e.map_mem hx.1, ?_⟩, e.left_inv hx.1⟩
    intro p hp b hb
    apply hx.2 (p ∘ e.toFun) (hp.comp e.diff e.map_mem) b
    rintro _ ⟨y, hy, rfl⟩
    simpa only [Function.comp_apply, e.right_inv (hK hy)] using hb y hy
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e.inv_mem hy.1, fun p hp b hb => ?_⟩
    exact hy.2 (p ∘ e.invFun) (hp.comp e.inv_diff e.inv_mem) b
      (fun z hz => hb _ (mem_image_of_mem _ hz))

private lemma ComplementAutomorphism.comp_relativelyRungeChart (e : ComplementAutomorphism)
    {f : Point 2 → Point 2} (hf : IsRelativelyRungeChart f) :
    IsRelativelyRungeChart (e.invFun ∘ f) := by
  obtain ⟨⟨hd, hopen, g, hg, hleft⟩, hsub, hhull⟩ := hf
  have hd' : Differentiable ℂ (e.invFun ∘ f) :=
    differentiableOn_univ.mp (e.inv_diff.comp hd.differentiableOn (fun z _ => hsub (mem_range_self z)))
  have hrange : range (e.invFun ∘ f) = hyperplaneComplement ∩ e.toFun ⁻¹' range f := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.inv_mem (hsub (mem_range_self z)), by
        simp only [mem_preimage, Function.comp_apply, e.right_inv (hsub (mem_range_self z)), mem_range_self]⟩
    · rintro ⟨hw, z, hz⟩
      exact ⟨z, (congrArg e.invFun hz).trans (e.left_inv hw)⟩
  have hsub' : range (e.invFun ∘ f) ⊆ hyperplaneComplement := by rw [hrange]; exact inter_subset_left
  refine ⟨⟨hd', ?_, g ∘ e.toFun, ?_, ?_⟩, hsub', ?_⟩
  · rw [hrange]
    exact e.diff.continuousOn.isOpen_inter_preimage isOpen_hyperplaneComplement hopen
  · apply hg.comp (e.diff.mono hsub')
    rw [hrange]
    exact fun _ hw => hw.2
  · intro x
    simpa only [Function.comp_apply, e.right_inv (hsub (mem_range_self x))] using hleft x
  · intro K hK
    rw [image_comp, image_comp]
    rw [e.relativeHolomorphicHull_image ((image_subset_range f K).trans hsub), hhull K hK]

private lemma exists_inverse_approximation_bound {f : Point 2 → Point 2}
    (hf : IsEntireChart f) (hsub : range f ⊆ hyperplaneComplement) {R a : ℝ} (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ e : ComplementAutomorphism,
      (∀ z ∈ closedBall 0 (R + a), dist (e.toFun (f z)) (f z) < δ) →
      ∀ z ∈ closedBall 0 R, dist (e.invFun (f z)) (f z) < ε := by
  have hfcont := hf.1.continuous
  have hfinj : Injective f := by
    obtain ⟨_, _, _, _, hleft⟩ := hf
    exact hleft.injective
  let K := f '' closedBall (0 : Point 2) R
  have hK : IsCompact K := (isCompact_closedBall _ _).image hfcont
  have hKsub : K ⊆ f '' ball 0 (R + a) := image_mono (closedBall_subset_ball (by linarith))
  obtain ⟨η, hη, hstab⟩ := exists_perturbation_bound_for_compact_subset_image_ball
    hfcont hfinj hK hKsub
  refine ⟨min η ε, lt_min hη hε, fun e hclose z hz => ?_⟩
  have hd : Differentiable ℂ (e.toFun ∘ f) :=
    differentiableOn_univ.mp (e.diff.comp hf.1.differentiableOn (fun x _ => hsub (mem_range_self x)))
  have ho : IsOpenMap (e.toFun ∘ f) := by
    intro O hO
    have heq : (e.toFun ∘ f) '' O = hyperplaneComplement ∩ e.invFun ⁻¹' (f '' O) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hfx := hsub (mem_range_self x)
        exact ⟨e.map_mem hfx, by simpa only [mem_preimage, Function.comp_apply, e.left_inv hfx]
          using (mem_image_of_mem f hx)⟩
      · rintro ⟨hw, x, hx, heq⟩
        exact ⟨x, hx, (congrArg e.toFun heq).trans (e.right_inv hw)⟩
    rw [heq]
    exact e.inv_diff.continuousOn.isOpen_inter_preimage isOpen_hyperplaneComplement (hf.isOpenMap _ hO)
  obtain ⟨x, hx, hfx⟩ := hstab (e.toFun ∘ f) hd.continuous ho
    (fun x hx => (hclose x hx).trans_le (min_le_left _ _)) (mem_image_of_mem f hz)
  change e.toFun (f x) = f z at hfx
  have ha : e.invFun (f z) = f x := (congrArg e.invFun hfx).symm.trans (e.left_inv (hsub (mem_range_self x)))
  rw [ha, ← hfx, dist_comm]
  exact (hclose x (ball_subset_closedBall hx)).trans_le (min_le_right _ _)

theorem not_main_of_relative_compact_placement
    (hplace : ∀ (f : Point 2 → Point 2), IsRelativelyRungeChart f →
      ∀ (R r : ℝ) (S : Finset (Point 2)), 0 < R → 0 < r → (∀ c ∈ S, R < ‖c‖) →
      ∀ ε > (0 : ℝ), ∃ e : ComplementAutomorphism,
        (∀ z ∈ closedBall 0 R, dist (e.toFun (f z)) (f z) < ε) ∧
        ∀ c ∈ S, ∃ Y : Set (Point 2), IsCompact Y ∧ Y ⊆ hyperplaneComplement ∧
          e.toFun '' Y ⊆ f '' ball c r ∧ ∃ w ∈ polynomialHull Y, w 0 = 0) :
    ¬ (type_of% @OMA.S_mo_332892.main) := by
  apply not_main_of_finite_shell_placement IsRelativelyRungeChart
  · obtain ⟨f, hf, hnz, hp⟩ := exists_runge_chart_avoiding_hyperplane
    exact ⟨f, relativelyRungeChart_of_polynomialLeftInverseApproximation hf
      (by rintro _ ⟨x, rfl⟩; exact hnz x) hp⟩
  · exact fun f hf => ⟨hf.1, fun z => hf.2.1 (mem_range_self z)⟩
  · intro f hf R r S hR hr hS ε hε

    have hgap : ∃ a > (0 : ℝ), ∀ c ∈ S, R + a < ‖c‖ := by
      by_cases hne : S.Nonempty
      · obtain ⟨c, hc, hmin⟩ := S.exists_min_image (fun x => ‖x‖) hne
        exact ⟨(‖c‖ - R) / 2, half_pos (sub_pos.mpr (hS c hc)), fun x hx => by
          linarith [hmin x hx, hS c hc]⟩
      · exact ⟨1, one_pos, fun x hx => (hne ⟨x, hx⟩).elim⟩
    obtain ⟨a, ha, hgap⟩ := hgap
    obtain ⟨δ, hδ, hcontrol⟩ := exists_inverse_approximation_bound hf.1 hf.2.1 (R := R) ha hε
    obtain ⟨e, he, hY⟩ := hplace f hf (R + a) r S (add_pos hR ha) hr hgap δ hδ
    refine ⟨e.invFun ∘ f, e.comp_relativelyRungeChart hf, ?_, ?_⟩
    · exact hcontrol e he
    · intro c hc
      obtain ⟨Y, hYc, hYM, hYsub, hw⟩ := hY c hc
      refine ⟨Y, hYc, ?_, hw⟩
      intro y hy
      obtain ⟨x, hx, hxy⟩ := hYsub (mem_image_of_mem _ hy)
      exact ⟨x, hx, (congrArg e.invFun hxy).trans (e.left_inv (hYM hy))⟩

private lemma subset_polynomialHull (K : Set (Point n)) : K ⊆ polynomialHull K :=
  fun x hx _ _ hb => hb x hx

private lemma polynomialHull_mono {K L : Set (Point n)} (h : K ⊆ L) :
    polynomialHull K ⊆ polynomialHull L :=
  fun _ hx p b hb => hx p b (fun x hxK => hb x (h hxK))

theorem polynomialHull_closedBall (c : Point n) {r : ℝ} (hr : 0 ≤ r) :
    polynomialHull (closedBall c r) = closedBall c r := by
  refine Subset.antisymm (fun x hx => ?_) (subset_polynomialHull _)
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  intro i
  have hi := hx (MvPolynomial.X i - MvPolynomial.C (c i)) r (fun z hz => by
    simpa using (norm_le_pi_norm (z - c) i).trans (by simpa [mem_closedBall, dist_eq_norm] using hz))
  simpa using hi

private def polynomialSwitch {A : Type*} [Ring A] (p : A) : A := p ^ 2 * (3 - 2 * p)

private lemma norm_polynomialSwitch_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) :
    ‖polynomialSwitch z‖ ≤ ‖z‖ / 2 := by
  have h₁ : ‖(3 : ℂ) - 2 * z‖ ≤ 3 + 2 * ‖z‖ := by
    calc
      _ ≤ ‖(3 : ℂ)‖ + ‖2 * z‖ := norm_sub_le _ _
      _ = _ := by rw [norm_mul]; norm_num
  have h₂ : ‖(3 : ℂ) - 2 * z‖ ≤ 4 := h₁.trans (by linarith)
  rw [polynomialSwitch, norm_mul, norm_pow]
  calc
    ‖z‖ ^ 2 * ‖(3 : ℂ) - 2 * z‖ ≤ ‖z‖ ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = ‖z‖ * (4 * ‖z‖) := by ring
    _ ≤ ‖z‖ * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = ‖z‖ / 2 := by ring

private lemma polynomialSwitch_sub_one (z : ℂ) :
    polynomialSwitch z - 1 = -polynomialSwitch (1 - z) := by
  unfold polynomialSwitch
  ring

private lemma norm_polynomialSwitch_iterate_le (k : ℕ) {z : ℂ} {b : ℝ}
    (hb : b ≤ 1 / 8) (hz : ‖z‖ ≤ b) :
    ‖(polynomialSwitch^[k]) z‖ ≤ b * (1 / 2) ^ k := by
  have hb₀ := (norm_nonneg z).trans hz
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : ‖(polynomialSwitch^[k]) z‖ ≤ 1 / 8 :=
      ih.trans ((mul_le_of_le_one_right hb₀ hpow).trans hb)
    exact (norm_polynomialSwitch_le hle).trans (by linarith)

private lemma polynomialSwitch_iterate_sub_one (k : ℕ) (z : ℂ) :
    (polynomialSwitch^[k]) z - 1 = -(polynomialSwitch^[k]) (1 - z) := by
  induction k with
  | zero => simp [neg_sub]
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [polynomialSwitch_sub_one]
    rw [show 1 - (polynomialSwitch^[k]) z = (polynomialSwitch^[k]) (1 - z) by
      linear_combination -ih]

private lemma exists_interpolating_polynomial (S : Finset (Point n)) (c : Point n) :
    ∃ p : MvPolynomial (Fin n) ℂ, MvPolynomial.eval c p = 1 ∧
      ∀ d ∈ S, d ≠ c → MvPolynomial.eval d p = 0 := by
  classical
  have hex (d : Point n) (hd : d ∈ S.erase c) :
      ∃ i : Fin n, c i ≠ d i := by
    by_contra h
    push Not at h
    exact (Finset.mem_erase.mp hd).1 (funext h).symm
  choose i hi using hex
  let factor (d : Point n) : MvPolynomial (Fin n) ℂ :=
    if hd : d ∈ S.erase c then
      MvPolynomial.C ((c (i d hd) - d (i d hd))⁻¹) *
        (MvPolynomial.X (i d hd) - MvPolynomial.C (d (i d hd)))
    else 1
  refine ⟨∏ d ∈ S.erase c, factor d, ?_, ?_⟩
  · rw [MvPolynomial.eval_prod]
    exact Finset.prod_eq_one fun d hd => by
      simp only [factor, dif_pos hd, map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hi d hd))
  · intro d hd hne
    have hmem := Finset.mem_erase.mpr ⟨hne, hd⟩
    rw [MvPolynomial.eval_prod]
    refine Finset.prod_eq_zero hmem ?_
    simp only [factor, dif_pos hmem, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      sub_self, mul_zero]

private def holomorphicRestrictions (K U : Set ℂ) : Subalgebra ℂ C(K, ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ z : K, g z = f z}
  algebraMap_mem' a := ⟨fun _ => a, differentiableOn_const a, fun _ => by simp⟩
  add_mem' := by
    rintro a b ⟨f, hf, hfa⟩ ⟨g, hg, hgb⟩
    exact ⟨f + g, hf.add hg, fun z => by simp [hfa z, hgb z]⟩
  mul_mem' := by
    rintro a b ⟨f, hf, hfa⟩ ⟨g, hg, hgb⟩
    exact ⟨f * g, hf.mul hg, fun z => by simp [hfa z, hgb z]⟩

private theorem exists_holomorphic_approx_reciprocal_power {K U : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ U) {a : ℂ} (ha : a ∉ K)
    (hcomp : (¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) ∨
      ∃ b ∈ connectedComponentIn Kᶜ a, b ∉ U)
    (c : ℂ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ z ∈ K,
      ‖f z - (c * (a - z)⁻¹) ^ m‖ < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let B := holomorphicRestrictions K U
  let A := B.topologicalClosure
  have hA : IsClosed (A : Set C(K, ℂ)) := B.isClosed_topologicalClosure
  let x₀ : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hx₀ : x₀ ∈ A := B.le_topologicalClosure
    (show x₀ ∈ B from ⟨id, differentiableOn_id, fun _ => rfl⟩)
  let x : A := ⟨x₀, hx₀⟩
  have hspec : spectrum ℂ (x : C(K, ℂ)) = K := by
    rw [ContinuousMap.spectrum_eq_range]
    ext z
    simp [x, x₀]
  have anchor (b : ℂ) (hb : b ∉ U) : b ∉ spectrum ℂ x := by
    rw [spectrum.notMem_iff]
    have hne (z : K) : b - (z : ℂ) ≠ 0 := sub_ne_zero.mpr fun h => hb (h ▸ hKU z.property)
    let g : C(K, ℂ) := ⟨fun z => (b - (z : ℂ))⁻¹,
      (continuous_const.sub continuous_subtype_val).inv₀ hne⟩
    have hg : g ∈ A := B.le_topologicalClosure (show g ∈ B from ⟨fun z => (b - z)⁻¹,
      (differentiableOn_const b).sub differentiableOn_id |>.inv
        (fun z hz => sub_ne_zero.mpr fun h => hb ((show b = z from h) ▸ hz)), fun _ => rfl⟩)
    let v : A := ⟨g, hg⟩
    refine ⟨⟨algebraMap ℂ A b - x, v, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      ext z
      change (b - (z : ℂ)) * (b - (z : ℂ))⁻¹ = 1
      exact mul_inv_cancel₀ (hne z)
    · apply Subtype.ext
      ext z
      change (b - (z : ℂ))⁻¹ * (b - (z : ℂ)) = 1
      exact inv_mul_cancel₀ (hne z)
  have hnot : a ∉ spectrum ℂ x := by
    intro hmem
    rcases hcomp with hunb | ⟨b, hb, hbu⟩
    · apply hunb
      simpa only [hspec] using Subalgebra.spectrum_isBounded_connectedComponentIn A x hmem
    · apply anchor b hbu
      have hsub : connectedComponentIn Kᶜ a ⊆ spectrum ℂ x := by
        rw [Subalgebra.spectrum_sUnion_connectedComponentIn A x, hspec]
        exact (subset_biUnion_of_mem (show a ∈ spectrum ℂ x \ K from ⟨hmem, ha⟩)).trans
          subset_union_right
      exact hsub hb
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp hnot
  let v := ((u⁻¹ : Aˣ) : A)
  have hv (z : K) : (v : C(K, ℂ)) z = (a - (z : ℂ))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have he : v * (algebraMap ℂ A a - x) = 1 := by rw [← hu]; exact u.inv_mul
    have h := congrArg (fun w : A => (w : C(K, ℂ)) z) he
    simpa [x, x₀] using h
  let w : A := (algebraMap ℂ A c * v) ^ m
  have hw (z : K) : (w : C(K, ℂ)) z = (c * (a - (z : ℂ))⁻¹) ^ m := by
    simp [w, hv]
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp w.property ε hε
  obtain ⟨f, hf, hfg⟩ := (show g ∈ B from hg)
  refine ⟨f, hf, fun z hz => ?_⟩
  have h := ContinuousMap.dist_apply_le_dist (f := (w : C(K, ℂ))) (g := g) ⟨z, hz⟩
  rw [hw, hfg, dist_comm, dist_eq_norm] at h
  exact h.trans_lt hd

private lemma exists_holomorphic_separation_of_component {K U : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ U) {a : ℂ} (ha : a ∉ K)
    (hcomp : (¬ Bornology.IsBounded (connectedComponentIn Kᶜ a)) ∨
      ∃ b ∈ connectedComponentIn Kᶜ a, b ∉ U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ 1 < ‖f a‖ ∧ ∀ z ∈ K, ‖f z‖ ≤ 1 := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_const.sub continuous_id : Continuous fun z : ℂ => a - z).continuousOn
  let M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨g, hg, hgap⟩ := exists_holomorphic_approx_reciprocal_power hK hKU ha hcomp 1 1
    (inv_pos.mpr (show 0 < 2 * M by positivity))
  let f (z : ℂ) : ℂ := 2 * (1 - (a - z) * g z)
  refine ⟨f, ((differentiableOn_const (1 : ℂ)).sub
    (((differentiableOn_const a).sub differentiableOn_id).mul hg)).const_mul 2,
    by norm_num [f], ?_⟩
  intro z hz
  have hne : a - z ≠ 0 := sub_ne_zero.mpr fun h => ha (h ▸ hz)
  have he : 1 - (a - z) * g z = (a - z) * ((a - z)⁻¹ - g z) := by
    rw [mul_sub, mul_inv_cancel₀ hne]
  change ‖2 * (1 - (a - z) * g z)‖ ≤ (1 : ℝ)
  rw [he, norm_mul, norm_mul, norm_sub_rev ((a - z)⁻¹) (g z)]
  norm_num only [Complex.norm_ofNat]
  have hF := hgap z hz
  simp only [one_mul, pow_one] at hF
  have hbound := mul_le_mul ((hB z hz).trans (le_max_left _ _)) hF.le (norm_nonneg _)
    (le_of_lt hM)
  calc
    2 * (‖a - z‖ * ‖g z - (a - z)⁻¹‖) ≤ 2 * (M * (2 * M)⁻¹) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = 1 := by field_simp [hM.ne']

private lemma exists_unit_direction_of_two_real_functionals (f g : ℂ →L[ℝ] ℝ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ f w = 0 ∧ 0 ≤ g w := by
  have hex : ∃ w : ℂ, w ≠ 0 ∧ f w = 0 := by
    by_cases h : f 1 = 0
    · exact ⟨1, one_ne_zero, h⟩
    let u : ℂ := (f Complex.I) • (1 : ℂ) - (f 1) • Complex.I
    refine ⟨u, ?_, ?_⟩
    · intro he
      have him := congrArg Complex.im he
      simp [u, Complex.sub_im] at him
      exact h him
    · simp only [u, map_sub, map_smul, smul_eq_mul]
      ring
  obtain ⟨u, hu, hf⟩ := hex
  let v : ℂ := ‖u‖⁻¹ • u
  have hn : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
  have hv : f v = 0 := by simp only [v, map_smul, hf, smul_zero]
  rcases le_total 0 (g v) with hp | hn'
  · exact ⟨v, hn, hv, hp⟩
  · exact ⟨-v, by simpa using hn, by simpa using hv, by simpa using hn'⟩

private lemma unbounded_component_of_unit_ray {C : Set ℂ} {q w : ℂ}
    (hw : ‖w‖ = 1) (havoid : ∀ t : ℝ, 0 ≤ t → q + t • w ∈ Cᶜ) :
    ¬ Bornology.IsBounded (connectedComponentIn Cᶜ q) := by
  let f (t : ℝ) := q + t • w
  let ray := f '' Ici (0 : ℝ)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hcon : IsPreconnected ray := isPreconnected_Ici.image f hf.continuousOn
  have hq : q ∈ ray := ⟨0, mem_Ici.mpr le_rfl, by simp [f]⟩
  have hsub : ray ⊆ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact havoid t ht
  have hcc : ray ⊆ connectedComponentIn Cᶜ q := hcon.subset_connectedComponentIn hq hsub
  intro hb
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall q).mp (hb.subset hcc)
  let t := |R| + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hle := hR (show f t ∈ ray from ⟨t, ht, rfl⟩)
  rw [Metric.mem_closedBall, dist_eq_norm] at hle
  change ‖q + t • w - q‖ ≤ R at hle
  rw [add_sub_cancel_left, norm_smul_of_nonneg ht, hw, mul_one] at hle
  dsimp [t] at hle
  linarith [le_abs_self R]

private lemma exists_entire_separation_union_convex {A B : Set ℂ}
    (hA : IsCompact A) (hB : IsCompact B) (hAc : Convex ℝ A) (hBc : Convex ℝ B)
    {z : ℂ} (hz : z ∉ A ∪ B) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ 1 < ‖f z‖ ∧ ∀ u ∈ A ∪ B, ‖f u‖ ≤ 1 := by
  have hza : z ∉ A := fun h => hz (Or.inl h)
  have hzb : z ∉ B := fun h => hz (Or.inr h)
  obtain ⟨f, a, hfa, hzf⟩ := geometric_hahn_banach_closed_point hAc hA.isClosed hza
  obtain ⟨g, b, hgb, hzg⟩ := geometric_hahn_banach_closed_point hBc hB.isClosed hzb
  obtain ⟨w, hw, hfw, hgw⟩ := exists_unit_direction_of_two_real_functionals f g
  have havoid (t : ℝ) (ht : 0 ≤ t) : z + t • w ∈ (A ∪ B)ᶜ := by
    rintro (ha | hb)
    · have h := hfa _ ha
      rw [map_add, map_smul, smul_eq_mul, hfw, mul_zero, add_zero] at h
      exact (not_lt_of_ge hzf.le) h
    · have h := hgb _ hb
      rw [map_add, map_smul, smul_eq_mul] at h
      linarith [mul_nonneg ht hgw]
  obtain ⟨G, hG, hzG, hK⟩ := exists_holomorphic_separation_of_component (hA.union hB)
    (subset_univ (A ∪ B)) hz (Or.inl (unbounded_component_of_unit_ray hw havoid))
  exact ⟨G, differentiableOn_univ.mp hG, hzG, hK⟩

private lemma relativeHolomorphicHull_mono {K L : Set (Point 2)} (h : K ⊆ L) :
    relativeHolomorphicHull hyperplaneComplement K ⊆ relativeHolomorphicHull hyperplaneComplement L :=
  fun _ hx => ⟨hx.1, fun p hp b hb => hx.2 p hp b (fun x hxK => hb x (h hxK))⟩

private lemma exists_normalized_holomorphic_on {K : Set (Point 2)} (hK : K.Nonempty)
    {w : Point 2} (hwM : w ∈ hyperplaneComplement)
    (hw : w ∉ relativeHolomorphicHull hyperplaneComplement K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Point 2 → ℂ, DifferentiableOn ℂ p hyperplaneComplement ∧ p w = 1 ∧
      ∀ x ∈ K, ‖p x‖ ≤ ε := by
  classical
  change ¬ (w ∈ hyperplaneComplement ∧ ∀ (p : Point 2 → ℂ),
    DifferentiableOn ℂ p hyperplaneComplement → ∀ b : ℝ,
    (∀ x ∈ K, ‖p x‖ ≤ b) → ‖p w‖ ≤ b) at hw
  have hn : ¬ (∀ (p : Point 2 → ℂ), DifferentiableOn ℂ p hyperplaneComplement → ∀ b : ℝ,
      (∀ x ∈ K, ‖p x‖ ≤ b) → ‖p w‖ ≤ b) := fun hp => hw ⟨hwM, hp⟩
  push Not at hn
  obtain ⟨p, hpd, b, hb, hwb⟩ := hn
  obtain ⟨x, hx⟩ := hK
  have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hb x hx)
  have hpw : 0 < ‖p w‖ := hb₀.trans_lt hwb
  have hnz : p w ≠ 0 := norm_pos_iff.mp hpw
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε ((div_lt_one hpw).mpr hwb)
  refine ⟨fun x => ((p w)⁻¹ * p x) ^ k, (hpd.const_mul _).pow _, by simp [hnz], ?_⟩
  intro y hy
  rw [norm_pow, norm_mul, norm_inv, mul_comm, ← div_eq_mul_inv]
  exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hb y hy) hpw.le) k).trans hk.le

private lemma exists_holomorphic_switch_approximation {A B : Set (Point 2)}
    {p : Point 2 → ℂ} (hp : DifferentiableOn ℂ p hyperplaneComplement)
    (hA : ∀ x ∈ A, ‖p x‖ ≤ 1 / 8) (hB : ∀ x ∈ B, ‖p x - 1‖ ≤ 1 / 8)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Point 2 → ℂ, DifferentiableOn ℂ q hyperplaneComplement ∧
      (∀ x ∈ A, ‖q x‖ ≤ ε) ∧ ∀ x ∈ B, ‖q x - 1‖ ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hbound : (1 / 8 : ℝ) * (1 / 2) ^ k ≤ ε :=
    (mul_le_of_le_one_left (by positivity) (by norm_num)).trans hk.le
  have hd : Differentiable ℂ (polynomialSwitch : ℂ → ℂ) := by
    unfold polynomialSwitch
    fun_prop
  refine ⟨fun x => (polynomialSwitch^[k]) (p x), (hd.iterate k).comp_differentiableOn hp, ?_, ?_⟩
  · exact fun x hx => (norm_polynomialSwitch_iterate_le k le_rfl (hA x hx)).trans hbound
  · intro x hx
    rw [polynomialSwitch_iterate_sub_one, norm_neg]
    apply (norm_polynomialSwitch_iterate_le k le_rfl ?_).trans hbound
    rw [norm_sub_rev]
    exact hB x hx

private lemma relativeHolomorphicHull_union_of_switch {A B : Set (Point 2)}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAM : A ⊆ hyperplaneComplement) (hBM : B ⊆ hyperplaneComplement)
    {p : Point 2 → ℂ} (hp : DifferentiableOn ℂ p hyperplaneComplement)
    (hpA : ∀ x ∈ A, ‖p x‖ ≤ 1 / 8) (hpB : ∀ x ∈ B, ‖p x - 1‖ ≤ 1 / 8) :
    relativeHolomorphicHull hyperplaneComplement (A ∪ B) =
      relativeHolomorphicHull hyperplaneComplement A ∪ relativeHolomorphicHull hyperplaneComplement B := by
  refine Subset.antisymm ?_ (union_subset (relativeHolomorphicHull_mono subset_union_left)
    (relativeHolomorphicHull_mono subset_union_right))
  intro w hw
  by_contra hn
  obtain ⟨hnA, hnB⟩ : w ∉ relativeHolomorphicHull hyperplaneComplement A ∧
      w ∉ relativeHolomorphicHull hyperplaneComplement B := by simpa using hn
  obtain ⟨a, had, ha, haA⟩ := exists_normalized_holomorphic_on hAne hw.1 hnA
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨b, hbd, hb, hbB⟩ := exists_normalized_holomorphic_on hBne hw.1 hnB
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨M, hM⟩ := (hA.union hB).exists_bound_of_continuousOn
    (((hbd.sub had).mono (union_subset hAM hBM)).continuousOn)
  let L := max M 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hLbound (x : Point 2) (hx : x ∈ A ∪ B) : ‖b x - a x‖ ≤ L :=
    (hM x hx).trans (le_max_left _ _)
  obtain ⟨q, hqd, hqA, hqB⟩ := exists_holomorphic_switch_approximation hp hpA hpB
    (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hL)
  have hmul {u v : ℂ} (hu : ‖u‖ ≤ (1 / 4) / L) (hv : ‖v‖ ≤ L) : ‖u * v‖ ≤ 1 / 4 := by
    rw [norm_mul]
    exact (mul_le_mul hu hv (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ hL.ne')
  have hbad := hw.2 (fun x => a x + q x * (b x - a x))
    (had.add (hqd.mul (hbd.sub had))) (1 / 2) (fun x hx => by
    rcases hx with hx | hx
    · have hq := hmul (hqA x hx) (hLbound x (Or.inl hx))
      exact (norm_add_le _ _).trans (by linarith [haA x hx])
    · have heq : a x + q x * (b x - a x) = b x + (q x - 1) * (b x - a x) := by ring
      rw [heq]
      have hq := hmul (hqB x hx) (hLbound x (Or.inr hx))
      exact (norm_add_le _ _).trans (by linarith [hbB x hx]))
  norm_num [ha, hb] at hbad

private theorem relativeHolomorphicHull_union_of_separated_second_coordinate
    {A B : Set (Point 2)} (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAM : A ⊆ hyperplaneComplement) (hBM : B ⊆ hyperplaneComplement)
    {a b : ℂ} (hab : a ≠ b)
    (ha : ∀ x ∈ A, ‖x 1 - a‖ ≤ ‖b - a‖ / 8)
    (hb : ∀ x ∈ B, ‖x 1 - b‖ ≤ ‖b - a‖ / 8) :
    relativeHolomorphicHull hyperplaneComplement (A ∪ B) =
      relativeHolomorphicHull hyperplaneComplement A ∪ relativeHolomorphicHull hyperplaneComplement B := by
  let p (x : Point 2) : ℂ := (x 1 - a) / (b - a)
  have hcoord : Differentiable ℂ (fun x : Point 2 => x 1) := differentiable_apply _
  have hp : Differentiable ℂ p := by
    change Differentiable ℂ (fun x : Point 2 => (x 1 - a) / (b - a))
    simp only [div_eq_mul_inv]
    exact (hcoord.sub_const a).mul_const (b - a)⁻¹
  have hn : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  refine relativeHolomorphicHull_union_of_switch hA hB hAne hBne hAM hBM hp.differentiableOn ?_ ?_
  · intro x hx
    change ‖(x 1 - a) / (b - a)‖ ≤ 1 / 8
    rw [norm_div, div_le_iff₀ hn]
    simpa [div_eq_mul_inv, mul_comm] using ha x hx
  · intro x hx
    have heq : p x - 1 = (x 1 - b) / (b - a) := by
      dsimp [p]
      field_simp [sub_ne_zero.mpr hab.symm]
      ring
    rw [heq, norm_div, div_le_iff₀ hn]
    simpa [div_eq_mul_inv, mul_comm] using hb x hx

private def secondCoordinateTranslation (a : ℂ) : ComplementAutomorphism where
  toFun x := pointPair (x 0) (x 1 + a)
  invFun x := pointPair (x 0) (x 1 - a)
  map_mem := fun _ hx => hx
  inv_mem := fun _ hx => hx
  diff := (differentiable_pointPair (differentiable_apply 0)
    ((differentiable_apply 1).add_const a)).differentiableOn
  inv_diff := (differentiable_pointPair (differentiable_apply 0)
    ((differentiable_apply 1).sub_const a)).differentiableOn
  left_inv := fun x _ => by
    simp only [pointPair_zero, pointPair_one, add_sub_cancel_right, pointPair_eta]
  right_inv := fun x _ => by
    simp only [pointPair_zero, pointPair_one, sub_add_cancel, pointPair_eta]

private lemma exists_translate_with_relativeHolomorphicHull_union
    {A B : Set (Point 2)} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAM : A ⊆ hyperplaneComplement) (hBM : B ⊆ hyperplaneComplement) :
    ∃ a : ℂ, let T := (secondCoordinateTranslation a).invFun '' B
      IsCompact T ∧ T ⊆ hyperplaneComplement ∧
      relativeHolomorphicHull hyperplaneComplement (A ∪ T) =
        relativeHolomorphicHull hyperplaneComplement A ∪
        (secondCoordinateTranslation a).invFun '' relativeHolomorphicHull hyperplaneComplement B ∧
      (∀ w ∈ polynomialHull B, (secondCoordinateTranslation a).invFun w ∈ polynomialHull T) ∧
      Disjoint A T := by
  obtain ⟨R, hR⟩ := (hA.union hB).exists_bound_of_continuousOn (continuous_apply 1).continuousOn
  let d : ℝ := 8 * max R 1
  have hd : 0 < d := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let a : ℂ := -(d : ℂ)
  let e := secondCoordinateTranslation a
  have he : Differentiable ℂ e.invFun :=
    differentiable_pointPair (differentiable_apply 0) ((differentiable_apply 1).sub_const a)
  let T := e.invFun '' B
  have hT : IsCompact T := hB.image he.continuous
  have hTM : T ⊆ hyperplaneComplement := by rintro _ ⟨x, hx, rfl⟩; exact e.inv_mem (hBM hx)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hAn (x : Point 2) (hx : x ∈ A) : ‖x 1 - 0‖ ≤ ‖(d : ℂ) - 0‖ / 8 := by
    have h := hR x (Or.inl hx)
    rw [sub_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg hd.le]
    dsimp [d]
    linarith [le_max_left R 1]
  have hTn (x : Point 2) (hx : x ∈ T) : ‖x 1 - (d : ℂ)‖ ≤ ‖(d : ℂ) - 0‖ / 8 := by
    rcases hx with ⟨y, hy, rfl⟩
    have h := hR y (Or.inr hy)
    change ‖y 1 - a - (d : ℂ)‖ ≤ ‖(d : ℂ) - 0‖ / 8
    rw [show y 1 - a - (d : ℂ) = y 1 by dsimp [a]; ring, sub_zero, Complex.norm_real,
      Real.norm_of_nonneg hd.le]
    dsimp [d]
    linarith [le_max_left R 1]
  refine ⟨a, hT, hTM, ?_, fun w hw => image_polynomialHull_subset he hB (mem_image_of_mem _ hw), ?_⟩
  · rw [← e.relativeHolomorphicHull_image hBM]
    exact relativeHolomorphicHull_union_of_separated_second_coordinate
      hA hT hAne (hBne.image _) hAM hTM (Ne.symm hd') hAn hTn
  · refine disjoint_left.mpr fun x hx hx' => ?_
    have h := norm_sub_le (x 1 - 0) (x 1 - (d : ℂ))
    rw [show x 1 - 0 - (x 1 - (d : ℂ)) = d by ring] at h
    have h₁ := hAn x hx
    have h₂ := hTn x hx'
    rw [sub_zero (d : ℂ)] at h₁ h₂
    linarith [norm_pos_iff.mpr hd']

private theorem exists_disjoint_translates_with_relativeHolomorphicHull_union
    {A B : Set (Point 2)} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hAM : A ⊆ hyperplaneComplement)
    (hBM : B ⊆ hyperplaneComplement)
    (hAc : relativeHolomorphicHull hyperplaneComplement A = A)
    (hBc : relativeHolomorphicHull hyperplaneComplement B = B) (m : ℕ) :
    ∃ a : Fin m → ℂ, let T (i : Fin m) := (secondCoordinateTranslation (a i)).invFun '' B
      (∀ i, Disjoint A (T i)) ∧ Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      relativeHolomorphicHull hyperplaneComplement (A ∪ ⋃ i, T i) = A ∪ ⋃ i, T i := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simpa using hAc
  | succ m ih =>
    obtain ⟨a, hAT, hpair, hHull⟩ := ih
    let T (i : Fin m) := (secondCoordinateTranslation (a i)).invFun '' B
    let A' := A ∪ ⋃ i, T i
    have hTc (i : Fin m) : IsCompact (T i) :=
      hB.image_of_continuousOn ((secondCoordinateTranslation (a i)).inv_diff.continuousOn.mono hBM)
    have hTM (i : Fin m) : T i ⊆ hyperplaneComplement := by
      rintro _ ⟨x, hx, rfl⟩
      exact (secondCoordinateTranslation _).inv_mem (hBM hx)
    obtain ⟨b, _, _, hnew, _, hdisj⟩ := exists_translate_with_relativeHolomorphicHull_union
      (hA.union (isCompact_iUnion hTc)) hB (hAne.mono subset_union_left) hBne
      (union_subset hAM (iUnion_subset hTM)) hBM
    let D := (secondCoordinateTranslation b).invFun '' B
    have hAD : Disjoint A D := hdisj.mono_left subset_union_left
    have hTD (i : Fin m) : Disjoint (T i) D :=
      hdisj.mono_left ((subset_iUnion T i).trans subset_union_right)
    let a' : Fin (m + 1) → ℂ := Fin.cons b a
    refine ⟨a', ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [a', Fin.cons_zero] using hAD
      | succ i => simpa only [a', Fin.cons_succ] using hAT i
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => simpa only [a', Fin.cons_zero, Fin.cons_succ] using (hTD j).symm
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa only [a', Fin.cons_zero, Fin.cons_succ] using hTD i
        | succ j => simpa only [a', Fin.cons_succ] using hpair (ne_of_apply_ne Fin.succ hij)
    · have he : (⋃ i : Fin (m + 1), (secondCoordinateTranslation (a' i)).invFun '' B)
          = D ∪ ⋃ i, T i := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          cases i using Fin.cases with
          | zero => exact Or.inl (by simpa only [a', Fin.cons_zero] using hi)
          | succ i => exact Or.inr (mem_iUnion.mpr ⟨i, by simpa only [a', Fin.cons_succ] using hi⟩)
        · rintro (hx | hx)
          · exact mem_iUnion.mpr ⟨0, by simpa only [a', Fin.cons_zero] using hx⟩
          · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
            exact mem_iUnion.mpr ⟨i.succ, by simpa only [a', Fin.cons_succ] using hi⟩
      change relativeHolomorphicHull hyperplaneComplement
        (A ∪ ⋃ i : Fin (m + 1), (secondCoordinateTranslation (a' i)).invFun '' B) = _
      rw [he, ← union_assoc, union_right_comm A D]
      change relativeHolomorphicHull hyperplaneComplement (A' ∪ D) = A' ∪ D
      exact hnew.trans (by rw [show relativeHolomorphicHull hyperplaneComplement A' = A' from hHull, hBc])

private lemma subset_relativeHolomorphicHull {K : Set (Point 2)}
    (hK : K ⊆ hyperplaneComplement) : K ⊆ relativeHolomorphicHull hyperplaneComplement K :=
  fun x hx => ⟨hK hx, fun _ _ _ hb => hb x hx⟩

private lemma relativeHolomorphicHull_union_finset {K : Set (Point 2)}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKM : K ⊆ hyperplaneComplement)
    (hHull : relativeHolomorphicHull hyperplaneComplement K = K)
    (S : Finset (Point 2))
    (hSM : ∀ c ∈ S, c ∈ hyperplaneComplement) (_hS : ∀ c ∈ S, c ∉ K) :
    relativeHolomorphicHull hyperplaneComplement (K ∪ (S : Set (Point 2))) =
      K ∪ (S : Set (Point 2)) := by
  apply Subset.antisymm _ (subset_relativeHolomorphicHull (union_subset hKM hSM))
  intro w hw
  by_contra h
  have hk : w ∉ relativeHolomorphicHull hyperplaneComplement K := by
    rw [hHull]
    exact fun hwK => h (Or.inl hwK)
  obtain ⟨q, hqw, hqS⟩ := exists_interpolating_polynomial S w
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (differentiable_polynomialEval q).continuous.continuousOn
  let L := max B 1
  have hL : 0 < L := one_pos.trans_le (le_max_right _ _)
  obtain ⟨p, hpd, hpw, hpK⟩ := exists_normalized_holomorphic_on hKne hw.1 hk
    (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hL)
  have hb := hw.2 (fun x => p x * MvPolynomial.eval x q)
    (hpd.mul (differentiable_polynomialEval q).differentiableOn) (1 / 2) (fun x hx => by
      rcases hx with hx | hx
      · rw [norm_mul]
        exact (mul_le_mul (hpK x hx) ((hB x hx).trans (le_max_left _ _)) (norm_nonneg _)
          (by positivity)).trans_eq (div_mul_cancel₀ _ hL.ne')
      · rw [hqS x hx (fun he => h (Or.inr (he ▸ hx))), mul_zero, norm_zero]
        norm_num)
  norm_num [hpw, hqw] at hb

private structure ComplementFlow (V : Point 2 → Point 2) where
  atTime : ℂ → ComplementAutomorphism
  zero_apply : EqOn (atTime 0).toFun id hyperplaneComplement
  add_apply (s t : ℂ) :
    EqOn (atTime (s + t)).toFun ((atTime s).toFun ∘ (atTime t).toFun) hyperplaneComplement
  differentiable : DifferentiableOn ℂ (fun q : ℂ × Point 2 => (atTime q.1).toFun q.2)
    (univ ×ˢ hyperplaneComplement)
  hasDerivAt (t : ℂ) {x : Point 2} (hx : x ∈ hyperplaneComplement) :
    HasDerivAt (fun s => (atTime s).toFun x) (V ((atTime t).toFun x)) t

private lemma differentiableOn_pointPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f g : E → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fun x => pointPair (f x) (g x)) U := by
  apply differentiableOn_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

private lemma hasDerivAt_pointPair {f g : ℂ → ℂ} {a b t : ℂ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => pointPair (f s) (g s)) (pointPair a b) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

private lemma exp_mul_add (s t a : ℂ) :
    Complex.exp ((s + t) * a) = Complex.exp (s * a) * Complex.exp (t * a) := by
  rw [add_mul, Complex.exp_add]

private lemma exp_mul_neg_cancel (t a : ℂ) :
    Complex.exp (t * a) * Complex.exp (-t * a) = 1 := by
  rw [← exp_mul_add, add_neg_cancel, zero_mul, Complex.exp_zero]

private def multiplicativeHorizontalShear (a : ℂ → ℂ) (t : ℂ) (x : Point 2) : Point 2 :=
  pointPair (x 0 * Complex.exp (t * a (x 1))) (x 1)

private lemma multiplicativeHorizontalShear_cancel (a : ℂ → ℂ) (t : ℂ) :
    LeftInverse (multiplicativeHorizontalShear a (-t)) (multiplicativeHorizontalShear a t) := by
  intro x
  simp only [multiplicativeHorizontalShear, pointPair_zero, pointPair_one, mul_assoc,
    exp_mul_neg_cancel, mul_one, pointPair_eta]

private def multiplicativeHorizontalShearAut (a : ℂ → ℂ) (ha : Differentiable ℂ a)
    (t : ℂ) : ComplementAutomorphism where
  toFun := multiplicativeHorizontalShear a t
  invFun := multiplicativeHorizontalShear a (-t)
  map_mem := fun x hx => mul_ne_zero hx (Complex.exp_ne_zero _)
  inv_mem := fun x hx => mul_ne_zero hx (Complex.exp_ne_zero _)
  diff := (differentiable_pointPair (f := fun x => x 0 * Complex.exp (t * a (x 1)))
    ((differentiable_apply 0).mul ((ha.comp (differentiable_apply 1)).const_mul t).cexp)
    (differentiable_apply 1)).differentiableOn
  inv_diff := (differentiable_pointPair (f := fun x => x 0 * Complex.exp (-t * a (x 1)))
    ((differentiable_apply 0).mul ((ha.comp (differentiable_apply 1)).const_mul (-t)).cexp)
    (differentiable_apply 1)).differentiableOn
  left_inv := fun x _ => multiplicativeHorizontalShear_cancel a t x
  right_inv := fun x _ => by
    simpa only [neg_neg] using multiplicativeHorizontalShear_cancel a (-t) x

private def multiplicativeHorizontalShearFlow (a : ℂ → ℂ) (ha : Differentiable ℂ a) :
    ComplementFlow (fun x => pointPair (x 0 * a (x 1)) 0) where
  atTime := multiplicativeHorizontalShearAut a ha
  zero_apply := fun x _ => by
    simp [multiplicativeHorizontalShearAut, multiplicativeHorizontalShear, pointPair_eta]
  add_apply := fun s t x _ => by
    simp only [multiplicativeHorizontalShearAut, multiplicativeHorizontalShear,
      Function.comp_apply, pointPair_one, pointPair_zero, exp_mul_add, mul_comm, mul_left_comm]
  differentiable := by
    change DifferentiableOn ℂ (fun q : ℂ × Point 2 => pointPair
      (q.2 0 * Complex.exp (q.1 * a (q.2 1))) (q.2 1)) _
    have h (i : Fin 2) : Differentiable ℂ (fun q : ℂ × Point 2 => q.2 i) :=
      (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i).comp differentiable_snd
    exact differentiableOn_pointPair
      ((h 0).mul (differentiable_fst.mul (ha.comp (h 1))).cexp).differentiableOn
      (h 1).differentiableOn
  hasDerivAt := fun t {x} _ => by
    change HasDerivAt (fun s => pointPair (x 0 * Complex.exp (s * a (x 1))) (x 1))
      (pointPair ((x 0 * Complex.exp (t * a (x 1))) * a (x 1)) 0) t
    apply hasDerivAt_pointPair _ (hasDerivAt_const t (x 1))
    simpa [mul_assoc] using (((hasDerivAt_id t).mul_const (a (x 1))).cexp.const_mul (x 0))

private def additiveVerticalShear (a : ℂ → ℂ) (t : ℂ) (x : Point 2) : Point 2 :=
  pointPair (x 0) (x 1 + t * a (x 0))

private def multiplicativeVerticalShear (a : ℂ → ℂ) (t : ℂ) (x : Point 2) : Point 2 :=
  pointPair (x 0) (x 1 * Complex.exp (t * a (x 0)))

private lemma differentiableOn_punctured_firstCoord {a : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a ({0}ᶜ : Set ℂ)) :
    DifferentiableOn ℂ (fun x : Point 2 => a (x 0)) hyperplaneComplement :=
  ha.comp (differentiable_apply 0).differentiableOn (fun _ hx => hx)

namespace CircularWitness

def sign (j : Bool) : ℝ := if j then -1 else 1

@[simp] lemma sign_sq (j : Bool) : sign j ^ 2 = 1 := by cases j <;> norm_num [sign]
@[simp] lemma sign_abs (j : Bool) : |sign j| = 1 := by cases j <;> norm_num [sign]
@[simp] lemma sign_flip (j : Bool) : sign (!j) = -sign j := by cases j <;> norm_num [sign]

def center (j : Bool) : ℂ := -(sign j : ℂ)
def pole (j : Bool) : ℂ := (2 * sign j : ℝ)
def region (j : Bool) : Set ℂ := ball (center j) 3
def cut (j : Bool) : Set ℂ := ball (pole j) (1 / 32)
def base (j : Bool) : Set ℂ := sphere (center j) 3 \ cut j
def projection : Set ℂ := base false ∪ base true

@[simp] lemma center_norm (j : Bool) : ‖center j‖ = 1 := by simp [center, Complex.norm_real]
@[simp] lemma pole_norm (j : Bool) : ‖pole j‖ = 2 := by cases j <;> norm_num [pole, sign]
@[simp] lemma center_flip (j : Bool) : center (!j) = -center j := by simp [center]
lemma pole_sub_center (j : Bool) : pole j - center j = (3 * sign j : ℝ) := by
  simp [pole, center]
  ring

lemma cut_subset_opposite (j : Bool) : cut j ⊆ region (!j) := by
  intro z hz
  have h := dist_triangle z (pole j) (center (!j))
  have hp : dist (pole j) (center (!j)) = 1 := by
    cases j <;> norm_num [dist_eq_norm, center, pole, sign]
  have hc : dist z (pole j) < 1 / 32 := hz
  change dist z (center (!j)) < 3
  linarith

lemma zero_mem_region (j : Bool) : (0 : ℂ) ∈ region j := by
  simp [region, mem_ball]

def crossing : ℂ := -(Real.sqrt 8 : ℂ) * I

lemma crossing_mem (j : Bool) : crossing ∈ base j := by
  have hs : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3),
      Complex.sq_norm, Complex.normSq_apply]
    cases j <;> norm_num [crossing, center, sign, Complex.mul_re, Complex.mul_im,
      ← pow_two, hs]
  · intro hm
    have h := (abs_re_le_norm (crossing - pole j)).trans_lt (mem_ball_iff_norm.mp hm)
    cases j <;> norm_num [crossing, pole, sign, Complex.mul_re] at h

lemma base_compact (j : Bool) : IsCompact (base j) := (isCompact_sphere _ _).diff isOpen_ball

lemma base_norm {j : Bool} {z : ℂ} (hz : z ∈ base j) : 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4 := by
  have hh : ‖z - center j‖ = 3 := mem_sphere_iff_norm.mp hz.1
  have h₁ := norm_sub_le z (center j)
  have h₂ := norm_add_le (z - center j) (center j)
  rw [sub_add_cancel, hh, center_norm] at h₂
  rw [hh, center_norm] at h₁
  exact ⟨by linarith, by linarith⟩

def offset (j : Bool) (z : ℂ) : ℂ := if j then z ^ 2 else 4
def scale (j : Bool) (z : ℂ) : ℂ := if j then 2 * Complex.exp (z / 4) else 2

lemma scale_ne (j : Bool) (z : ℂ) : scale j z ≠ 0 := by
  cases j <;> simp [scale, Complex.exp_ne_zero]

lemma abs_cut_sq {j : Bool} {z : ℂ} (hz : z ∈ cut j) : ‖z ^ 2 - 4‖ ≤ 1 / 4 := by
  have hc : ‖z - pole j‖ < 1 / 32 := mem_ball_iff_norm.mp hz
  have hp : pole j ^ 2 = 4 := by cases j <;> norm_num [pole, sign]
  have h := norm_add_le (z - pole j) (2 * pole j)
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp, pole_norm,
    show z - pole j + 2 * pole j = z + pole j by ring] at h
  have h' : ‖z + pole j‖ ≤ 5 := by linarith
  rw [show z ^ 2 - 4 = (z - pole j) * (z + pole j) by linear_combination hp, norm_mul]
  exact (mul_le_mul hc.le h' (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma scale_cut (j : Bool) {z : ℂ} (hz : z ∈ cut j) :
    ‖scale j z‖ + 1 / 4 ≤ ‖scale (!j) z‖ := by
  have hc : ‖z - pole j‖ < 1 / 32 := mem_ball_iff_norm.mp hz
  have hre := (abs_re_le_norm (z - pole j)).trans_lt hc
  have hexp : ‖(2 : ℂ) * Complex.exp (z / 4)‖ = 2 * Real.exp (z.re / 4) := by
    rw [norm_mul, Complex.norm_exp, show ‖(2 : ℂ)‖ = 2 by simp]
    congr 2
    simp
  cases j
  · have hre' : |z.re - 2| < 1 / 32 := by simpa [pole, sign] using hre
    simp only [scale, Bool.not_false, Bool.false_eq_true, if_false, if_true, Complex.norm_ofNat, hexp]
    linarith [Real.add_one_le_exp (z.re / 4), (abs_lt.mp hre').1]
  · have hre' : |z.re - -2| < 1 / 32 := by simpa [pole, sign] using hre
    have hz' : z.re / 4 ≤ -(1 / 4) := by linarith [(abs_lt.mp hre').2]
    have h₁ : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4)]
    have h₂ : Real.exp (z.re / 4) ≤ 4 / 5 := by
      calc
        _ ≤ Real.exp (-(1 / 4)) := Real.exp_le_exp.mpr hz'
        _ = (Real.exp (1 / 4))⁻¹ := Real.exp_neg _
        _ ≤ (5 / 4)⁻¹ := inv_anti₀ (by norm_num) h₁
        _ = 4 / 5 := by norm_num
    simp only [scale, Bool.not_true, Bool.false_eq_true, if_false, if_true, Complex.norm_ofNat, hexp]
    linarith

lemma chart_line (j : Bool) {u : ℂ} (hu : u ≠ 0) :
    ‖pole j + u⁻¹ - center j‖ = 3 ↔ u.re = -sign j / 6 := by
  have he : pole j + u⁻¹ - center j = u⁻¹ + (3 * sign j : ℝ) := by
    rw [← pole_sub_center]
    ring
  have hns : 0 < normSq u := normSq_pos.mpr hu
  rw [he, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3),
    Complex.sq_norm, normSq_add, normSq_inv]
  simp only [normSq_ofReal, Complex.conj_ofReal, Complex.mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, inv_re]
  rw [← sub_eq_zero]
  have h : (normSq u)⁻¹ + 3 * sign j * (3 * sign j) +
      2 * (u.re / normSq u * (3 * sign j)) - 3 ^ 2 =
      (1 + 6 * sign j * u.re) / normSq u := by
    linear_combination 9 * sign_sq j
  rw [h, div_eq_zero_iff, or_iff_left hns.ne']
  constructor
  · intro h
    apply (eq_div_iff (by norm_num : (6 : ℝ) ≠ 0)).2
    linear_combination sign j * h - 6 * u.re * sign_sq j
  · intro h
    rw [h]
    linear_combination -(sign_sq j)

def planarChart (j : Bool) (u : ℂ) : ℂ := pole j + u⁻¹

def interval (j : Bool) : Set ℂ :=
  {u | u.re = -sign j / 6} ∩ closedBall 0 32

lemma interval_ne (j : Bool) {u : ℂ} (hu : u ∈ interval j) : u ≠ 0 := by
  rintro rfl
  have h : (0 : ℂ).re = -sign j / 6 := hu.1
  cases j <;> norm_num [sign] at h

lemma base_eq_image (j : Bool) : base j = planarChart j '' interval j := by
  ext z
  constructor
  · intro hz
    have hc : 1 / 32 ≤ ‖z - pole j‖ := le_of_not_gt fun h => hz.2 (mem_ball_iff_norm.mpr h)
    have hne : z - pole j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hc)
    let u := (z - pole j)⁻¹
    have he : planarChart j u = z := by simp [planarChart, u]
    refine ⟨u, ⟨(chart_line j (inv_ne_zero hne)).1 ?_, mem_closedBall_zero_iff.mpr ?_⟩, he⟩
    · change ‖planarChart j u - center j‖ = 3
      rw [he]
      exact mem_sphere_iff_norm.mp hz.1
    · dsimp [u]
      rw [norm_inv, ← inv_inv (32 : ℝ)]
      exact inv_anti₀ (by norm_num) (by simpa using hc)
  · rintro ⟨u, hu, rfl⟩
    have hne := interval_ne j hu
    refine ⟨mem_sphere_iff_norm.mpr ((chart_line j hne).2 hu.1), ?_⟩
    rw [cut, mem_ball_iff_norm, planarChart, add_sub_cancel_left, norm_inv, not_lt]
    simpa [one_div] using inv_anti₀ (norm_pos_iff.mpr hne) (mem_closedBall_zero_iff.mp hu.2)

lemma interval_compact (j : Bool) : IsCompact (interval j) :=
  (isCompact_closedBall _ _).inter_left (isClosed_eq Complex.continuous_re continuous_const)

lemma interval_convex (j : Bool) : Convex ℝ (interval j) := by
  exact (convex_singleton (-sign j / 6)).linear_preimage Complex.reCLM.toLinearMap |>.inter (convex_closedBall _ _)

lemma interval_mid (j : Bool) : ((-sign j / 6 : ℝ) : ℂ) ∈ interval j := by
  refine ⟨Complex.ofReal_re _, mem_closedBall_zero_iff.mpr ?_⟩
  cases j <;> norm_num [sign, Complex.norm_real]

lemma notMem_projection {z : ℂ} (h : ∀ j, z ∉ base j) : z ∉ projection :=
  fun hz => hz.elim (h false) (h true)

lemma norm_center_lower (j : Bool) {z : ℂ} {t : ℝ} (ht : 1 ≤ t) :
    t * ‖z - center j‖ - (t - 1) ≤ ‖t • z - center j‖ := by
  have he : t • (z - center j) = (t • z - center j) - (t - 1) • center j := by
    module
  have h := norm_sub_le (t • z - center j) ((t - 1) • center j)
  rw [← he, norm_smul_of_nonneg (by linarith : 0 ≤ t),
    norm_smul_of_nonneg (sub_nonneg.mpr ht), center_norm, mul_one] at h
  linarith

lemma zero_component_of_closed {z : ℂ} (hz : z ∉ projection)
    (hz' : ∀ j, ‖z - center j‖ ≤ 3) : (0 : ℂ) ∈ connectedComponentIn projectionᶜ z := by
  let F (t : ℝ) : ℂ := t • z
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hmap : MapsTo F (Icc 0 1) projectionᶜ := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht₁
    · simpa [F] using hz
    · apply notMem_projection
      intro j hj
      have h := norm_add_le (t • (z - center j)) ((1 - t) • (-center j))
      have he : t • (z - center j) + (1 - t) • (-center j) = F t - center j := by
        simp only [F, smul_sub, sub_smul, one_smul, smul_neg]
        abel
      rw [he, norm_smul_of_nonneg ht.1, norm_smul_of_nonneg (by linarith),
        norm_neg, center_norm, mul_one] at h
      have hh := mul_le_mul_of_nonneg_left (hz' j) ht.1
      have heq : ‖F t - center j‖ = 3 := mem_sphere_iff_norm.mp hj.1
      linarith
  have hx : z ∈ F '' Icc 0 1 := ⟨1, by norm_num, by simp [F]⟩
  have hy : (0 : ℂ) ∈ F '' Icc 0 1 := ⟨0, by norm_num, by simp [F]⟩
  exact (isPreconnected_Icc.image F hF.continuousOn).subset_connectedComponentIn hx hmap.image_subset hy

lemma unbounded_component_of_outside {z : ℂ} (hz : z ∉ projection)
    (hz' : ∀ j, 3 ≤ ‖z - center j‖) : ¬ Bornology.IsBounded (connectedComponentIn projectionᶜ z) := by
  let F (t : ℝ) : ℂ := t • z
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hmap : MapsTo F (Ici 1) projectionᶜ := by
    intro t ht
    rcases eq_or_lt_of_le (show 1 ≤ t from ht) with rfl | ht₁
    · simpa [F] using hz
    · apply notMem_projection
      intro j hj
      have hh := mul_le_mul_of_nonneg_left (hz' j) (by linarith : 0 ≤ t)
      have hb := norm_center_lower j (z := z) ht
      have heq : ‖F t - center j‖ = 3 := mem_sphere_iff_norm.mp hj.1
      change ‖t • z - center j‖ = 3 at heq
      linarith
  have hsub : F '' Ici 1 ⊆ connectedComponentIn projectionᶜ z :=
    (isPreconnected_Ici.image F hF.continuousOn).subset_connectedComponentIn
      ⟨1, mem_Ici.mpr le_rfl, one_smul _ _⟩ hmap.image_subset
  have hzne : z ≠ 0 := by
    rintro rfl
    have h := hz' false
    simp at h
  intro hb
  obtain ⟨R, hR⟩ := (hb.subset hsub).exists_norm_le
  obtain ⟨t, ht⟩ := exists_gt (max 1 (R / ‖z‖))
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans ht.le
  have hbound := hR (F t) ⟨t, ht₁, rfl⟩
  have hlt : R < t * ‖z‖ := (div_lt_iff₀ (norm_pos_iff.mpr hzne)).mp
    ((le_max_right _ _).trans_lt ht)
  rw [show ‖F t‖ = t * ‖z‖ from norm_smul_of_nonneg (by linarith) z] at hbound
  linarith

lemma norm_sub_two_sq (z : ℂ) : ‖z - 2‖ ^ 2 = ‖z‖ ^ 2 + 4 - 4 * z.re := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_sub]
  simp [Complex.mul_re]
  ring

lemma cap_connected (r : ℝ) {k : ℝ} (hk : 0 < k) :
    IsPreconnected ({w : ℂ | k < w.re} ∩ sphere 0 r) := by
  let A : Set ℂ := {w : ℂ | k < w.re} ∩ closedBall 0 r
  let F (w : ℂ) : ℂ := (r / ‖w‖) • w
  have hA : Convex ℝ A := (convex_halfSpace_re_gt k).inter (convex_closedBall _ _)
  have hn (w : ℂ) (hw : w ∈ A) : 0 < ‖w‖ :=
    hk.trans ((show k < w.re from hw.1).trans_le (re_le_norm _))
  have hF : ContinuousOn F A := by
    exact (continuousOn_const.div continuous_norm.continuousOn (fun w hw => (hn w hw).ne')).smul
      continuousOn_id
  have he : F '' A = {w : ℂ | k < w.re} ∩ sphere 0 r := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwr := mem_closedBall_zero_iff.mp hw.2
      have hq : 1 ≤ r / ‖w‖ := (le_div_iff₀ (hn w hw)).mpr (by simpa using hwr)
      have hure : 0 < w.re := hk.trans hw.1
      refine ⟨(show k < w.re from hw.1).trans_le ?_, mem_sphere_zero_iff_norm.mpr ?_⟩
      · change w.re ≤ ((r / ‖w‖) • w).re
        rw [Complex.smul_re]
        simpa using mul_le_mul_of_nonneg_right hq hure.le
      · rw [norm_smul_of_nonneg (by linarith : 0 ≤ r / ‖w‖), div_mul_cancel₀ _ (hn _ hw).ne']
    · rintro ⟨hz, hr⟩
      have h : z ∈ A := ⟨hz, sphere_subset_closedBall hr⟩
      have hzr := mem_sphere_zero_iff_norm.mp hr
      have hr' : r ≠ 0 := hzr ▸ (hn z h).ne'
      exact ⟨z, h, by simp [F, hzr, hr']⟩
  exact he ▸ hA.isPreconnected.image F hF

lemma zero_mem_projection_compl : (0 : ℂ) ∈ projectionᶜ := by
  apply notMem_projection
  intro j hj
  have h := (base_norm hj).1
  norm_num at h

lemma real_segment_to_zero (j : Bool) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 4) :
    (0 : ℂ) ∈ connectedComponentIn projectionᶜ ((r * sign j : ℝ) : ℂ) := by
  let F (t : ℝ) : ℂ := (t * sign j : ℝ)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hF' : MapsTo F (Icc 0 r) projectionᶜ := by
    intro t ht
    have hnorm (a : ℝ) : ‖((a * sign j : ℝ) : ℂ)‖ = |a| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sign_abs, mul_one]
    have h1 : ‖F t - center j‖ = t + 1 := by
      rw [show F t - center j = (((t + 1) * sign j : ℝ) : ℂ) by
        dsimp [F, center]
        push_cast
        ring, hnorm, abs_of_nonneg (by linarith [ht.1])]
    have h2 : ‖F t - center (!j)‖ = |t - 1| := by
      rw [show F t - center (!j) = (((t - 1) * sign j : ℝ) : ℂ) by
        simp [F, center]
        ring, hnorm]
    have hn (k : Bool) : F t ∉ base k := by
      intro hk
      have hn := mem_sphere_iff_norm.mp hk.1
      by_cases hkj : k = j
      · subst k
        rw [h1] at hn
        have ht2 : t = 2 := by linarith
        exact hk.2 (by simp [F, ht2, cut, pole, mem_ball, dist_self])
      · have hk' : k = !j := by cases j <;> cases k <;> simp_all
        rw [hk', h2] at hn
        have htlt : t < 4 := ht.2.trans_lt hr'
        rw [abs_eq (by norm_num : (0 : ℝ) ≤ 3)] at hn
        rcases hn with h | h <;> linarith [ht.1]
    exact notMem_projection hn
  exact (isPreconnected_Icc.image F hF.continuousOn).subset_connectedComponentIn
    ⟨r, ⟨hr, le_rfl⟩, rfl⟩ hF'.image_subset ⟨0, ⟨le_rfl, hr⟩, by simp [F]⟩

lemma zero_component_of_lens (j : Bool) {z : ℂ} (hout : 3 < ‖z - center j‖)
    (hin : ‖z - center (!j)‖ < 3) : (0 : ℂ) ∈ connectedComponentIn projectionᶜ z := by
  let A (w : ℂ) := (sign j : ℂ) * w + center j
  let w := (sign j : ℂ) * (z - center j)
  have hs : (sign j : ℂ) ^ 2 = 1 := by exact_mod_cast sign_sq j
  have hsn : ‖(sign j : ℂ)‖ = 1 := by simp [Complex.norm_real]
  have hAz : A w = z := by
    dsimp [A, w]
    linear_combination (z - center j) * hs
  have hAj (u : ℂ) : ‖A u - center j‖ = ‖u‖ := by simp [A, Complex.norm_real]
  have hAk (u : ℂ) : ‖A u - center (!j)‖ = ‖u - 2‖ := by
    have he : A u - center (!j) = (sign j : ℂ) * (u - 2) := by
      simp [A, center]
      ring
    rw [he, norm_mul, hsn, one_mul]
  let r := ‖w‖
  have hr : 3 < r := by simpa [r, ← hAj w, hAz] using hout
  have hsph : w ∈ sphere (0 : ℂ) r := mem_sphere_zero_iff_norm.mpr rfl
  have hw : ‖w - 2‖ < 3 := (hAk w) ▸ (hAz.symm ▸ hin)
  let k := (r ^ 2 - 5) / 4
  have hk : 0 < k := by dsimp [k]; nlinarith
  let C := {u : ℂ | k < u.re} ∩ sphere 0 r
  have hwC : w ∈ C := by
    have h := (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)).mpr hw
    rw [norm_sub_two_sq] at h
    exact ⟨by dsimp [k, r]; linarith, hsph⟩
  have hCmap (u : ℂ) (hu : u ∈ C) : A u ∈ projectionᶜ := by
    have hnorm := mem_sphere_zero_iff_norm.mp hu.2
    have h1 : 3 < ‖A u - center j‖ := by rwa [hAj, hnorm]
    have h2 : ‖A u - center (!j)‖ < 3 := by
      rw [hAk, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3), norm_sub_two_sq, hnorm]
      have h : k < u.re := hu.1
      dsimp [k] at h
      linarith
    apply notMem_projection
    intro l hl
    have heq := mem_sphere_iff_norm.mp hl.1
    cases j <;> cases l <;> first | exact h1.ne' heq | exact h2.ne heq
  have hrC : (r : ℂ) ∈ C := by
    refine ⟨?_, mem_sphere_zero_iff_norm.mpr (by simp [Complex.norm_real, abs_of_pos (by linarith : 0 < r)])⟩
    exact (hwC.1 : k < w.re).trans_le (re_le_norm _)
  have hc : Continuous A := by dsimp [A]; fun_prop
  have ha : A (r : ℂ) ∈ connectedComponentIn projectionᶜ z :=
    ((cap_connected r hk).image A hc.continuousOn).subset_connectedComponentIn ⟨w, hwC, hAz⟩
      (show A '' C ⊆ projectionᶜ from MapsTo.image_subset hCmap) ⟨r, hrC, rfl⟩
  have hr5 : r < 5 := by
    have h := norm_add_le (w - 2) (2 : ℂ)
    rw [sub_add_cancel, Complex.norm_ofNat] at h
    change ‖w‖ < 5
    linarith
  have he : A (r : ℂ) = ((r - 1) * sign j : ℝ) := by
    dsimp [A, center]
    push_cast
    ring
  rw [connectedComponentIn_eq ha, he]
  exact real_segment_to_zero j (by linarith) (by linarith)

lemma projection_component {z : ℂ} (hz : z ∉ projection) :
    ¬ Bornology.IsBounded (connectedComponentIn projectionᶜ z) ∨
      (0 : ℂ) ∈ connectedComponentIn projectionᶜ z := by
  by_cases hclose : ∀ j, ‖z - center j‖ ≤ 3
  · exact Or.inr (zero_component_of_closed hz hclose)
  by_cases hout : ∀ j, 3 ≤ ‖z - center j‖
  · exact Or.inl (unbounded_component_of_outside hz hout)
  push Not at hclose hout
  obtain ⟨j, hj⟩ := hclose
  obtain ⟨k, hk⟩ := hout
  have h : k = !j := by cases j <;> cases k <;> first | rfl | (exfalso; linarith)
  exact Or.inr (zero_component_of_lens j hj (h ▸ hk))

end CircularWitness

open CircularWitness (base region cut projection crossing offset scale)

private def fullCutBase := base

private def fullCutGraph (j : Bool) (t z : ℂ) : Point 2 :=
  pointPair z (offset j z + scale j z * t)

private def fullCutParameter : Set ℂ := closedBall 0 1

private def fullCutPiece (j : Bool) (P : Set ℂ) : Set (Point 2) :=
  (fun q : ℂ × ℂ => fullCutGraph j q.2 q.1) '' (P ×ˢ fullCutParameter)

private lemma fullCutPiece_compact (j : Bool) {P : Set ℂ} (hP : IsCompact P) :
    IsCompact (fullCutPiece j P) := by
  apply (hP.prod (isCompact_closedBall _ _)).image
  cases j <;> simp only [fullCutGraph, offset, scale, Bool.false_eq_true, if_false, if_true]
  all_goals
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · change Continuous (fun q : ℂ × ℂ => _ + _ * q.2)
      fun_prop

private lemma differentiable_fullCutGraph (j : Bool) (t : ℂ) :
    Differentiable ℂ (fullCutGraph j t) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i
  · exact differentiable_id
  · change Differentiable ℂ (fun z => offset j z + scale j z * t)
    cases j <;> simp only [offset, scale, Bool.false_eq_true, if_false, if_true] <;> fun_prop

private lemma fullCutGraph_transfer (j : Bool) {z t : ℂ}
    (hz : z ∈ cut j) (ht : t ∈ fullCutParameter) :
    ∃ s ∈ fullCutParameter, fullCutGraph (!j) s z = fullCutGraph j t z := by
  have ht' := mem_closedBall_zero_iff.mp ht
  have hsc := CircularWitness.scale_cut j hz
  have hd : ‖offset j z - offset (!j) z‖ ≤ 1 / 4 := by
    cases j
    · change ‖4 - z ^ 2‖ ≤ 1 / 4
      rw [norm_sub_rev]
      exact CircularWitness.abs_cut_sq hz
    · exact CircularWitness.abs_cut_sq hz
  let s := (offset j z - offset (!j) z + scale j z * t) / scale (!j) z
  have hs : s * scale (!j) z = offset j z - offset (!j) z + scale j z * t :=
    div_mul_cancel₀ _ (CircularWitness.scale_ne _ _)
  refine ⟨s, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · dsimp [s]
    rw [norm_div, div_le_one (norm_pos_iff.mpr (CircularWitness.scale_ne _ _))]
    have h := norm_add_le (offset j z - offset (!j) z) (scale j z * t)
    rw [norm_mul] at h
    linarith [mul_le_of_le_one_right (norm_nonneg (scale j z)) ht']
  · simp only [fullCutGraph]
    congr 1
    rw [mul_comm (scale (!j) z), hs]
    ring

private lemma fullCutGraph_mem_hull_piece (j : Bool) {t : ℂ} (ht : t ∈ fullCutParameter)
    {z : ℂ} (hz : z ∈ closure (region j)) :
    fullCutGraph j t z ∈ polynomialHull (fullCutPiece j (sphere (CircularWitness.center j) 3)) := by
  have hd := differentiable_fullCutGraph j t
  exact analyticDisc_subset_polynomialHull (U := region j) (K := fullCutPiece j (sphere (CircularWitness.center j) 3)) (g := fullCutGraph j t) isBounded_ball
    ⟨hd.differentiableOn, hd.continuous.continuousOn⟩
    (fun u hu => ⟨(u, t), ⟨frontier_ball_subset_sphere hu, ht⟩, rfl⟩) hz

private lemma fullCutPiece_in_product (j : Bool) :
    fullCutPiece j (fullCutBase j) ⊆ hyperplaneComplement := by
  rintro _ ⟨⟨z, t⟩, ⟨hz, _⟩, rfl⟩
  change z ≠ 0
  exact norm_pos_iff.mp (by linarith [(CircularWitness.base_norm hz).1])

private lemma fullCutPiece_nonempty (j : Bool) :
    (fullCutPiece j (fullCutBase j)).Nonempty :=
  ⟨fullCutGraph j 0 crossing, ⟨(crossing, 0), ⟨CircularWitness.crossing_mem j,
    mem_closedBall_self zero_le_one⟩, rfl⟩⟩

private theorem fullCutWitness_properties :
    let Y := fullCutPiece false (fullCutBase false) ∪ fullCutPiece true (fullCutBase true)
    IsCompact Y ∧ Y ⊆ hyperplaneComplement ∧ (0 : Point 2) ∈ polynomialHull Y := by
  let A (j : Bool) := fullCutPiece j (sphere (CircularWitness.center j) 3)
  let B (j : Bool) := fullCutPiece j (fullCutBase j)
  let Y := B false ∪ B true
  let K := A false ∪ A true
  have hAc (j : Bool) : IsCompact (A j) := fullCutPiece_compact j (isCompact_sphere _ _)
  have hsub (j : Bool) : B j ⊆ A j := image_mono (prod_mono sdiff_subset Subset.rfl)
  have hAK (j : Bool) : A j ⊆ K := by cases j <;> first | exact subset_union_left | exact subset_union_right
  have hBY (j : Bool) : B j ⊆ Y := by cases j <;> first | exact subset_union_left | exact subset_union_right
  change IsCompact Y ∧ Y ⊆ hyperplaneComplement ∧ (0 : Point 2) ∈ polynomialHull Y
  refine ⟨(fullCutPiece_compact false (CircularWitness.base_compact false)).union
    (fullCutPiece_compact true (CircularWitness.base_compact true)),
    union_subset (fullCutPiece_in_product false) (fullCutPiece_in_product true), ?_⟩
  have hdeleted (j : Bool) (v : Point 2) (hv : v ∈ A j) (hn : v ∉ Y) :
      ∃ (U : Set ℂ) (g : ℂ → Point 2) (z b : ℂ),
        IsOpen U ∧ IsPreconnected U ∧ DiffContOnCl ℂ g U ∧
        MapsTo g (closure U) (polynomialHull K) ∧ z ∈ U ∧ g z = v ∧
          b ∈ closure U ∧ g b ∈ Y := by
    obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hv
    have hc : z ∈ cut j := by
      by_contra h
      exact hn (hBY j ⟨(z, t), ⟨⟨hz, h⟩, ht⟩, rfl⟩)
    obtain ⟨s, hs, he⟩ := fullCutGraph_transfer j hc ht
    have hd := differentiable_fullCutGraph (!j) s
    refine ⟨region (!j), fullCutGraph (!j) s, z, crossing, isOpen_ball,
      (convex_ball _ _).isPreconnected, ⟨hd.differentiableOn, hd.continuous.continuousOn⟩,
      fun u hu => polynomialHull_mono (hAK _) (fullCutGraph_mem_hull_piece _ hs hu),
      CircularWitness.cut_subset_opposite j hc, he, ?_,
      hBY _ ⟨(crossing, s), ⟨CircularWitness.crossing_mem _, hs⟩, rfl⟩⟩
    apply frontier_subset_closure
    rw [region, frontier_ball _ (by norm_num : (3 : ℝ) ≠ 0)]
    exact (CircularWitness.crossing_mem (!j)).1
  rw [polynomialHull_eq_of_disc_transfer ((hAc false).union (hAc true))
    (union_subset_union (hsub false) (hsub true)) (by
      rintro w ⟨hw | hw, hn⟩
      · exact hdeleted false w hw hn
      · exact hdeleted true w hw hn)]
  have he : fullCutGraph true 0 0 = 0 := by
    ext i
    fin_cases i <;> simp [fullCutGraph, offset, pointPair_zero, pointPair_one]
  rw [← he]
  exact polynomialHull_mono (hAK true) (fullCutGraph_mem_hull_piece true
    (mem_closedBall_self zero_le_one) (subset_closure (CircularWitness.zero_mem_region true)))

private lemma overlap_coords {z : ℂ} (h₀ : z ∈ base false) (h₁ : z ∈ base true) :
    z.re = 0 ∧ z ^ 2 = -8 := by
  have normsq (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have h0 := congrArg (fun x : ℝ => x ^ 2) (mem_sphere_iff_norm.mp h₀.1)
  have h1 := congrArg (fun x : ℝ => x ^ 2) (mem_sphere_iff_norm.mp h₁.1)
  rw [normsq] at h0 h1
  norm_num [CircularWitness.center, CircularWitness.sign] at h0 h1
  have hre : z.re = 0 := by nlinarith
  refine ⟨hre, Complex.ext ?_ ?_⟩
  · norm_num [pow_two, Complex.mul_re, hre]
    nlinarith
  · simp [pow_two, Complex.mul_im, hre]

private lemma disjoint_fullCutPieces :
    Disjoint (fullCutPiece false (fullCutBase false)) (fullCutPiece true (fullCutBase true)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ ⟨⟨w, s⟩, ⟨hw, hs⟩, h⟩
  have hz' : w = z := congrFun h 0
  subst w
  obtain ⟨hre, hsq⟩ := overlap_coords (z := z) hz hw
  have ht' := mem_closedBall_zero_iff.mp ht
  have hs' := mem_closedBall_zero_iff.mp hs
  have he : (z ^ 2 + (2 * exp (z / 4)) * s) = 4 + 2 * t := congrFun h 1
  have he' : (12 : ℂ) = (2 * exp (z / 4)) * s - 2 * t := by rw [show z ^ 2 = -8 from hsq] at he; linear_combination -he
  have hExp : ‖exp (z / 4)‖ = 1 := by
    rw [Complex.norm_exp, show (z / 4).re = 0 by rw [show (z / 4).re = z.re / 4 from Complex.div_ofReal_re z 4]; rw [hre, zero_div],
      Real.exp_zero]
  have hn := norm_sub_le ((2 * exp (z / 4)) * s) (2 * t)
  rw [← he', norm_mul (2 * exp _), norm_mul (2 : ℂ), norm_mul (2 : ℂ), hExp] at hn
  norm_num at hn
  linarith

private lemma projection_compact : IsCompact projection :=
  (CircularWitness.base_compact false).union (CircularWitness.base_compact true)

private lemma projection_subset : projection ⊆ ({0}ᶜ : Set ℂ) := by
  intro z hz
  change z ≠ 0
  rintro rfl
  exact CircularWitness.zero_mem_projection_compl hz

private lemma projection_pole_component {z : ℂ} (hz : z ∉ projection) :
    ¬ Bornology.IsBounded (connectedComponentIn projectionᶜ z) ∨
      ∃ b ∈ connectedComponentIn projectionᶜ z, b ∉ ({0}ᶜ : Set ℂ) :=
  (CircularWitness.projection_component hz).imp id (fun h => ⟨0, h, by simp⟩)

private lemma projection_radial_clearance {z : ℂ} (hz : z ∈ projection) :
    ∃ r > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) r, ∀ w ∈ projection, 2 * t ≤ ‖(1 + t) • z - w‖ := by
  have hz4 : ‖z‖ ≤ 4 := hz.elim (fun h => (CircularWitness.base_norm h).2)
    (fun h => (CircularWitness.base_norm h).2)
  let r (j : Bool) := if ‖z - CircularWitness.center j‖ < 3 then
    (3 - ‖z - CircularWitness.center j‖) / 6 else 1
  have hr (j : Bool) : 0 < r j := by dsimp [r]; split <;> positivity
  refine ⟨min (r false) (r true), lt_min (hr _) (hr _), ?_⟩
  intro t ht w hw
  have h (j : Bool) (hw : w ∈ base j) : 2 * t ≤ ‖(1 + t) • z - w‖ := by
    let a : ℂ := (1 + t) • z
    let c := CircularWitness.center j
    have hc : ‖w - c‖ = 3 := mem_sphere_iff_norm.mp hw.1
    have htr := norm_sub_norm_le (a - c) (w - c)
    have htr' := norm_sub_norm_le (w - c) (a - c)
    rw [sub_sub_sub_cancel_right, hc] at htr htr'
    by_cases hlt : ‖z - c‖ < 3
    · have hrt : t < r j := ht.2.trans_le (by cases j <;> first | apply min_le_left | apply min_le_right)
      have ht' : 6 * t < 3 - ‖z - c‖ := by
        change t < (if ‖z - c‖ < 3 then (3 - ‖z - c‖) / 6 else 1) at hrt
        rw [if_pos hlt] at hrt
        linarith
      have h := norm_add_le (z - c) (t • z)
      have he : z - c + t • z = a - c := by simp [a, add_smul]; abel
      rw [he, norm_smul_of_nonneg ht.1.le] at h
      rw [norm_sub_rev w a] at htr'
      change 3 - ‖a - c‖ ≤ ‖a - w‖ at htr'
      linarith [mul_le_mul_of_nonneg_left hz4 ht.1.le]
    · have h := CircularWitness.norm_center_lower j (z := z) (t := 1 + t) (by linarith [ht.1])
      have hn := mul_le_mul_of_nonneg_left (le_of_not_gt hlt) (by linarith [ht.1] : 0 ≤ 1 + t)
      change (1 + t) * ‖z - c‖ - (1 + t - 1) ≤ ‖a - c‖ at h
      linarith
  exact hw.elim (h false) (h true)

private lemma projection_weak_peaks (z : ℂ) (hz : z ∈ projection)
    (C : Set ℂ) (hC : IsCompact C) (hCP : C ⊆ projection) (hzC : z ∉ C)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({0}ᶜ : Set ℂ) ∧ f z = 1 ∧
      (∀ u ∈ projection, ‖f u‖ ≤ 5) ∧ ∀ u ∈ C, ‖f u‖ ≤ δ := by
  obtain ⟨r, hr, hclear⟩ := projection_radial_clearance hz
  obtain ⟨d, hd, hdC⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl z hzC
  let t := min (r / 2) (min (d / 8) (δ * d / 16))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht_r : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let a : ℂ := (1 + t) • z
  have hclear' (w : ℂ) (hw : w ∈ projection) : 2 * t ≤ ‖a - w‖ :=
    hclear t ⟨ht, ht_r⟩ w hw
  have ha : a ∉ projection := by
    intro ha
    have h := hclear' a ha
    simp at h
    linarith
  have hne (w : ℂ) (hw : w ∈ projection) : a - w ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < 2 * t).trans_le (hclear' w hw))
  have haz : ‖a - z‖ ≤ 4 * t := by
    have hz4 : ‖z‖ ≤ 4 := hz.elim (fun h => (CircularWitness.base_norm h).2)
      (fun h => (CircularWitness.base_norm h).2)
    rw [show a - z = t • z by simp [a, add_smul], norm_smul_of_nonneg ht.le]
    linarith [mul_le_mul_of_nonneg_left hz4 ht.le]
  let q (w : ℂ) := (a - z) * (a - w)⁻¹
  have hqP (w : ℂ) (hw : w ∈ projection) : ‖q w‖ ≤ 2 := by
    dsimp [q]
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.mpr (hne w hw))]
    linarith [hclear' w hw]
  have hqC (w : ℂ) (hw : w ∈ C) : ‖q w‖ ≤ δ / 2 := by
    have hdw : d ≤ ‖w - z‖ := le_of_not_gt (fun h => hdC (mem_ball_iff_norm.mpr h) hw)
    have ha_d : ‖a - z‖ ≤ d / 2 := by
      have hh := (min_le_right (r / 2) _).trans (min_le_left (d / 8) (δ * d / 16))
      change t ≤ d / 8 at hh
      linarith
    have htri := norm_add_le (w - a) (a - z)
    rw [sub_add_sub_cancel, norm_sub_rev w a] at htri
    dsimp [q]
    rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.mpr (hne w (hCP hw)))]
    have hh := (min_le_right (r / 2) _).trans (min_le_right (d / 8) (δ * d / 16))
    change t ≤ δ * d / 16 at hh
    nlinarith [mul_le_mul_of_nonneg_left (show d / 2 ≤ ‖a - w‖ by linarith) hδ.le]
  let η := min (1 / 4) (δ / 8)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨g, hg, hgap⟩ := exists_holomorphic_approx_reciprocal_power
    projection_compact projection_subset ha (projection_pole_component ha) (a - z) 1 hη
  have hgap' (w : ℂ) (hw : w ∈ projection) : ‖g w - q w‖ < η := by simpa [q] using hgap w hw
  have hqz : q z = 1 := mul_inv_cancel₀ (hne z hz)
  have hgz : (3 / 4 : ℝ) ≤ ‖g z‖ := by
    have h := norm_le_norm_sub_add (1 : ℂ) (g z)
    rw [norm_one, norm_sub_rev] at h
    have hh := hgap' z hz
    rw [hqz] at hh
    linarith [min_le_left (1 / 4 : ℝ) (δ / 8)]
  have hgn : g z ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨fun w => g w / g z, hg.div_const _, div_self hgn, ?_, ?_⟩
  · intro w hw
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hgn)]
    linarith [norm_le_norm_sub_add (g w) (q w), hgap' w hw, hqP w hw,
      min_le_left (1 / 4 : ℝ) (δ / 8)]
  · intro w hw
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hgn)]
    nlinarith [norm_le_norm_sub_add (g w) (q w), hgap' w (hCP hw), hqC w hw,
      min_le_right (1 / 4 : ℝ) (δ / 8), mul_le_mul_of_nonneg_left hgz hδ.le]

private lemma exists_large_fiber_separator {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {w : ℂ} (hw : 1 < ‖g w‖) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ 5 < ‖h w‖ ∧
      ∀ u, ‖g u‖ ≤ 1 → ‖h u‖ ≤ 1 := by
  have hpos : 0 < ‖g w‖ := zero_lt_one.trans hw
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 5)
    ((inv_lt_one₀ hpos).mpr hw)
  refine ⟨fun u => g u ^ m, hg.pow _, ?_, fun u hu => ?_⟩
  · rw [norm_pow]
    rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ (pow_pos hpos _) (by norm_num)] at hm
    simpa using hm
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hu

private lemma fullCutProjection_eq_image :
    projection = (fun w : Point 2 => w 0) ''
      (fullCutPiece false (fullCutBase false) ∪ fullCutPiece true (fullCutBase true)) := by
  have he (j : Bool) : fullCutBase j = (fun w : Point 2 => w 0) '' fullCutPiece j (fullCutBase j) := by
    refine Subset.antisymm ?_ ?_
    · intro z hz
      exact ⟨fullCutGraph j 0 z, ⟨(z, 0), ⟨hz, by norm_num [fullCutParameter]⟩, rfl⟩, rfl⟩
    · rintro _ ⟨w, ⟨⟨z, t⟩, ⟨hz, _⟩, rfl⟩, rfl⟩
      exact hz
  rw [image_union]
  exact congrArg₂ (· ∪ ·) (he false) (he true)

private def fullCutFiber (j : Bool) (z : ℂ) : Set ℂ :=
  {w | pointPair z w ∈ fullCutPiece j (fullCutBase j)}

private lemma fullCutFiber_eq_image {j : Bool} {z : ℂ} (hz : z ∈ fullCutBase j) :
    fullCutFiber j z = (fun t => fullCutGraph j t z 1) '' fullCutParameter := by
  ext w
  constructor
  · rintro ⟨⟨u, t⟩, ⟨_, ht⟩, he⟩
    have hu : u = z := congrFun he 0
    subst u
    exact ⟨t, ht, congrFun he 1⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(z, t), ⟨hz, ht⟩, (pointPair_eta (fullCutGraph j t z)).symm⟩

private lemma fullCutFiber_eq_empty {j : Bool} {z : ℂ} (hz : z ∉ fullCutBase j) :
    fullCutFiber j z = ∅ := by
  ext w
  exact ⟨fun ⟨⟨u, t⟩, ⟨hu, _⟩, he⟩ =>
    (hz ((show u = z from congrFun he 0) ▸ hu)).elim, fun h => h.elim⟩

private lemma isCompact_fullCutFiber (j : Bool) (z : ℂ) :
    IsCompact (fullCutFiber j z) := by
  by_cases hz : z ∈ fullCutBase j
  · rw [fullCutFiber_eq_image hz]
    exact (isCompact_closedBall _ _).image (by
      simp only [fullCutGraph, pointPair_one]
      fun_prop)
  · rw [fullCutFiber_eq_empty hz]
    exact isCompact_empty

private lemma convex_fullCutFiber (j : Bool) (z : ℂ) :
    Convex ℝ (fullCutFiber j z) := by
  by_cases hz : z ∈ fullCutBase j
  · rw [fullCutFiber_eq_image hz]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • v, (convex_closedBall (0 : ℂ) 1) hu hv ha hb hab, ?_⟩
    have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [fullCutGraph, pointPair_one, Complex.real_smul]
    linear_combination -(offset j z) * hab'
  · rw [fullCutFiber_eq_empty hz]
    exact convex_empty

private theorem relativeHolomorphicHull_eq_of_fiber_peaks {K : Set (Point 2)}
    (hK : IsCompact K) (hKM : K ⊆ hyperplaneComplement)
    {P : Set ℂ} (hP : P = (fun y : Point 2 => y 0) '' K)
    (hProj : ∀ z ∈ ({0}ᶜ : Set ℂ), z ∉ P →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({0}ᶜ : Set ℂ) ∧ 1 < ‖f z‖ ∧
        ∀ u ∈ P, ‖f u‖ ≤ 1)
    (hPeak : ∀ z ∈ P, ∀ C : Set ℂ, IsCompact C → C ⊆ P → z ∉ C →
      ∀ δ > (0 : ℝ), ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({0}ᶜ : Set ℂ) ∧
        f z = 1 ∧ (∀ u ∈ P, ‖f u‖ ≤ 5) ∧ ∀ u ∈ C, ‖f u‖ ≤ δ)
    (hFiber : ∀ x : Point 2, x 0 ∈ P → x ∉ K →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ 1 < ‖g (x 1)‖ ∧
        ∀ y ∈ K, y 0 = x 0 → ‖g (y 1)‖ ≤ 1) :
    relativeHolomorphicHull hyperplaneComplement K = K := by
  refine Subset.antisymm ?_ (subset_relativeHolomorphicHull hKM)
  intro x hx
  have hu (y : Point 2) (hy : y ∈ K) : y 0 ∈ P :=
    hP ▸ mem_image_of_mem (fun y => y 0) hy
  have hxP : x 0 ∈ P := by
    by_contra hnot
    obtain ⟨f, hf, hfx, hfP⟩ := hProj (x 0) hx.1 hnot
    exact (not_lt_of_ge (hx.2 _ (differentiableOn_punctured_firstCoord hf) 1
      (fun y hy => hfP (y 0) (hu y hy)))) hfx
  by_contra hxK
  obtain ⟨g₀, hg₀, hg₀x, hg₀F⟩ := hFiber x hxP hxK
  obtain ⟨g, hg, hgx, hgF'⟩ := exists_large_fiber_separator hg₀ hg₀x
  have hgF (y : Point 2) (hy : y ∈ K) (he : y 0 = x 0) : ‖g (y 1)‖ ≤ 1 :=
    hgF' _ (hg₀F y hy he)
  let b := (1 + ‖g (x 1)‖ / 5) / 2
  have hb₁ : 1 < b := by dsimp [b]; linarith
  have hbx : 5 * b < ‖g (x 1)‖ := by dsimp [b]; linarith
  have hb : 0 < b := zero_lt_one.trans hb₁
  let G (y : Point 2) := g (y 1)
  have hd : Differentiable ℂ G := hg.comp (differentiable_apply 1)
  let T := K ∩ {y : Point 2 | b ≤ ‖G y‖}
  have hTc : IsCompact T := hK.inter_right (isClosed_le continuous_const hd.continuous.norm)
  let C := (fun y : Point 2 => y 0) '' T
  have hC : IsCompact C := hTc.image (continuous_apply 0)
  have hCP : C ⊆ P := by rw [hP]; exact image_mono inter_subset_left
  have hxC : x 0 ∉ C := by
    rintro ⟨y, hy, he⟩
    exact (not_lt_of_ge (hy.2.trans (hgF y hy.1 he))) hb₁
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  let δ := b / M
  have hδ : 0 < δ := div_pos hb hM
  have hδM : δ * M = b := div_mul_cancel₀ _ hM.ne'
  obtain ⟨f, hf, hfx, hfP, hfC⟩ := hPeak (x 0) hxP C hC hCP hxC δ hδ
  let F (y : Point 2) := f (y 0) * G y
  have hFd : DifferentiableOn ℂ F hyperplaneComplement :=
    (differentiableOn_punctured_firstCoord hf).mul hd.differentiableOn
  have hbad := hx.2 F hFd (5 * b) (fun y hy => by
    change ‖f (y 0) * G y‖ ≤ _
    rw [norm_mul]
    by_cases hyt : y ∈ T
    · have hfc := hfC (y 0) (mem_image_of_mem _ hyt)
      have hgM : ‖G y‖ ≤ M := (hM₀ y hy).trans (le_max_left _ _)
      exact ((mul_le_mul hfc hgM (norm_nonneg _) hδ.le).trans_eq hδM).trans (by nlinarith)
    · have hgb : ‖G y‖ ≤ b := (lt_of_not_ge (fun hh => hyt ⟨hy, hh⟩)).le
      exact mul_le_mul (hfP (y 0) (hu y hy)) hgb (norm_nonneg _) (by positivity))
  exact (not_lt_of_ge (by simpa only [F, G, hfx, one_mul] using hbad)) hbx

private theorem fullCutWitness_relativeHull :
    let Y := fullCutPiece false (fullCutBase false) ∪ fullCutPiece true (fullCutBase true)
    relativeHolomorphicHull hyperplaneComplement Y = Y := by
  let Y := fullCutPiece false (fullCutBase false) ∪ fullCutPiece true (fullCutBase true)
  obtain ⟨hY, hYM, _⟩ := fullCutWitness_properties
  change relativeHolomorphicHull hyperplaneComplement Y = Y
  apply relativeHolomorphicHull_eq_of_fiber_peaks hY hYM fullCutProjection_eq_image
    (fun _ _ h => exists_holomorphic_separation_of_component projection_compact
      projection_subset h (projection_pole_component h)) projection_weak_peaks
  intro x _ hx
  let A := fullCutFiber false (x 0)
  let B := fullCutFiber true (x 0)
  have hxAB : x 1 ∉ A ∪ B := by
    intro h
    apply hx
    change pointPair (x 0) (x 1) ∈ Y at h
    exact (pointPair_eta x) ▸ h
  obtain ⟨g, hg, hgx, hgAB⟩ := exists_entire_separation_union_convex
    (isCompact_fullCutFiber false (x 0)) (isCompact_fullCutFiber true (x 0))
    (convex_fullCutFiber false (x 0)) (convex_fullCutFiber true (x 0)) hxAB
  refine ⟨g, hg, hgx, fun y hy hey => hgAB (y 1) ?_⟩
  change pointPair (x 0) (y 1) ∈ Y
  rw [← hey]
  exact (pointPair_eta y).symm ▸ hy

private lemma unbounded_entire_superlevel_component {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {b : ℝ} {w : ℂ} (hw : b < ‖g w‖) :
    ¬ Bornology.IsBounded (connectedComponentIn {z | b < ‖g z‖} w) := by
  let S : Set ℂ := {z | b < ‖g z‖}
  let C := connectedComponentIn S w
  have hwS : w ∈ S := hw
  have hS : IsOpen S := isOpen_lt continuous_const hg.continuous.norm
  have hCo : IsOpen C := hS.connectedComponentIn
  have hwC : w ∈ C := mem_connectedComponentIn hwS
  have hbound (z : ℂ) (hz : z ∈ frontier C) : ‖g z‖ ≤ b := by
    by_contra! h
    let x : S := ⟨z, h⟩
    have hc : x ∈ closure (connectedComponent (⟨w, hwS⟩ : S)) := by
      rw [closure_subtype, ← connectedComponentIn_eq_image hwS]
      exact frontier_subset_closure hz
    rw [isClosed_connectedComponent.closure_eq] at hc
    have hzC : z ∈ C := by
      simpa only [C, connectedComponentIn_eq_image hwS] using mem_image_of_mem Subtype.val hc
    exact hz.2 (hCo.interior_eq.symm ▸ hzC)
  intro hC
  exact (not_lt_of_ge (Complex.norm_le_of_forall_mem_frontier_norm_le hC
    ⟨hg.differentiableOn, hg.continuous.continuousOn⟩ hbound (subset_closure hwC))) hw

private lemma isPreconnected_complex_norm_exterior {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z‖} := by
  have hdim : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ Nat.one_lt_ofNat
  let F (q : ℝ × ℂ) : ℂ := q.1 • q.2
  have hF : Continuous F := by dsimp [F]; fun_prop
  suffices he : {z : ℂ | r < ‖z‖} = F '' (Ioi r ×ˢ sphere (0 : ℂ) 1) by
    rw [he]
    exact (isPreconnected_Ioi.prod (isPreconnected_sphere hdim _ _)).image _ hF.continuousOn
  ext z
  constructor
  · intro hz
    have hzn : 0 < ‖z‖ := hr.trans_lt hz
    have hz' : ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hzn)
    refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, hz'⟩, ?_⟩
    simp [F, hzn.ne']
  · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    have ht' : r < t := ht
    have hun : ‖u‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hu
    change r < ‖t • u‖
    rwa [norm_smul_of_nonneg (hr.trans ht'.le), hun, mul_one]

private theorem isPathConnected_hyperplaneComplement_sdiff {A : Set (Point 2)} (hA : IsCompact A)
    (hHull : relativeHolomorphicHull hyperplaneComplement A = A) :
    IsPathConnected (hyperplaneComplement \ A) := by
  let U := hyperplaneComplement \ A
  have hU : IsOpen U := isOpen_hyperplaneComplement.sdiff hA.isClosed
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn (continuous_apply (1 : Fin 2)).continuousOn
  let R := max B 0
  let L : Set (Point 2) := {y | y ∈ hyperplaneComplement ∧ R < ‖y 1‖}
  have hLU : L ⊆ U := by
    intro y hy
    exact ⟨hy.1, fun h => (not_lt_of_ge ((hB y h).trans (le_max_left _ _))) hy.2⟩
  have hL : IsPreconnected L := by
    let F (q : ℂ × ℂ) := pointPair q.1 q.2
    have hF : Continuous F := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    have he : L = F '' (({0}ᶜ : Set ℂ) ×ˢ {w | R < ‖w‖}) := by
      ext w
      exact ⟨fun h => ⟨(w 0, w 1), ⟨h.1, h.2⟩, pointPair_eta w⟩,
        fun ⟨q, hq, he⟩ => he ▸ ⟨hq.1, hq.2⟩⟩
    rw [he]
    exact ((isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
      (0 : ℂ)).isPreconnected.prod (isPreconnected_complex_norm_exterior (le_max_right _ _))).image _
      hF.continuousOn
  let q := pointPair 1 ((R + 1 : ℝ) : ℂ)
  have hqL : q ∈ L := by
    refine ⟨one_ne_zero, ?_⟩
    change R < ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp [R]; positivity)]
    linarith
  have hqU := hLU hqL
  have hqc := hL.subset_connectedComponentIn hqL hLU
  have hfull : U ⊆ connectedComponentIn U q := by
    intro x hx
    have hn : x ∉ relativeHolomorphicHull hyperplaneComplement A := hHull.symm ▸ hx.2
    have hxM : x ∈ hyperplaneComplement := hx.1
    simp only [relativeHolomorphicHull, mem_ofPred_eq, hxM, true_and] at hn
    push Not at hn
    obtain ⟨f, hf, b, hb, hgt⟩ := hn
    let line (w : ℂ) := pointPair (x 0) w
    have hline : Differentiable ℂ line :=
      (differentiableOn_pointPair (differentiableOn_const (x 0)) differentiableOn_id)
        |> differentiableOn_univ.mp
    have hlineM : MapsTo line univ hyperplaneComplement := fun _ _ => hxM
    let g : ℂ → ℂ := f ∘ line
    have hg : Differentiable ℂ g :=
      differentiableOn_univ.mp (hf.comp hline.differentiableOn hlineM)
    have hgw : b < ‖g (x 1)‖ := by simpa [g, line, pointPair_eta] using hgt
    let C := connectedComponentIn {w | b < ‖g w‖} (x 1)
    have hC : ¬ Bornology.IsBounded C := unbounded_entire_superlevel_component hg hgw
    have hC' (w : ℂ) (hw : w ∈ C) : b < ‖g w‖ :=
      connectedComponentIn_subset {w | b < ‖g w‖} (x 1) hw
    have hsub : line '' C ⊆ U := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hxM, fun h => (not_lt_of_ge (hb _ h)) (hC' w hw)⟩
    obtain ⟨u, hu, hRu⟩ : ∃ u ∈ C, R < ‖u‖ := by
      by_contra! hn
      exact hC ((isCompact_closedBall (0 : ℂ) R).isBounded.subset
        (fun w hw => by simpa [mem_closedBall, dist_zero_right] using hn w hw))
    have huL : line u ∈ L := ⟨hxM, hRu⟩
    have hj := (isPreconnected_connectedComponentIn.image line hline.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem line hu) hsub
    rw [connectedComponentIn_eq (hqc huL)]
    exact hj (show x ∈ line '' C from ⟨x 1, mem_connectedComponentIn hgw, pointPair_eta x⟩)
  have he : U = connectedComponentIn U q := hfull.antisymm (connectedComponentIn_subset _ _)
  exact hU.isConnected_iff_isPathConnected.mp ⟨⟨q, hqU⟩, he ▸ isPreconnected_connectedComponentIn⟩

private lemma differentiableOn_punctured_time_firstCoord {a : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a ({0}ᶜ : Set ℂ)) :
    DifferentiableOn ℂ (fun q : ℂ × Point 2 => a (q.2 0)) (univ ×ˢ hyperplaneComplement) :=
  (differentiableOn_punctured_firstCoord ha).comp differentiable_snd.differentiableOn
    (fun _ hq => hq.2)

private def additiveVerticalShearAut (a : ℂ → ℂ) (ha : DifferentiableOn ℂ a ({0}ᶜ : Set ℂ))
    (t : ℂ) : ComplementAutomorphism where
  toFun := additiveVerticalShear a t
  invFun := additiveVerticalShear a (-t)
  map_mem := fun _ hx => hx
  inv_mem := fun _ hx => hx
  diff := differentiableOn_pointPair (differentiable_apply 0).differentiableOn
    ((differentiable_apply 1).differentiableOn.add ((differentiableOn_punctured_firstCoord ha).const_mul t))
  inv_diff := differentiableOn_pointPair (differentiable_apply 0).differentiableOn
    ((differentiable_apply 1).differentiableOn.add ((differentiableOn_punctured_firstCoord ha).const_mul (-t)))
  left_inv := fun x _ => by
    simp [additiveVerticalShear, pointPair_zero, pointPair_one, add_assoc, pointPair_eta]
  right_inv := fun x _ => by
    simp [additiveVerticalShear, pointPair_zero, pointPair_one, add_assoc, pointPair_eta]

private def additiveVerticalShearFlow (a : ℂ → ℂ)
    (ha : DifferentiableOn ℂ a ({0}ᶜ : Set ℂ)) :
    ComplementFlow (fun x => pointPair 0 (a (x 0))) where
  atTime := additiveVerticalShearAut a ha
  zero_apply := fun x _ => by
    simp [additiveVerticalShearAut, additiveVerticalShear, pointPair_eta]
  add_apply := fun s t x _ => by
    simp only [additiveVerticalShearAut, additiveVerticalShear, Function.comp_apply,
      pointPair_zero, pointPair_one, add_mul, add_assoc, add_comm]
  differentiable := by
    change DifferentiableOn ℂ (fun q : ℂ × Point 2 => pointPair
      (q.2 0) (q.2 1 + q.1 * a (q.2 0))) _
    have h (i : Fin 2) : Differentiable ℂ (fun q : ℂ × Point 2 => q.2 i) :=
      (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i).comp differentiable_snd
    exact differentiableOn_pointPair (h 0).differentiableOn
      ((h 1).differentiableOn.add
        (differentiable_fst.differentiableOn.mul (differentiableOn_punctured_time_firstCoord ha)))
  hasDerivAt := fun t {x} _ => by
    change HasDerivAt (fun s => pointPair (x 0) (x 1 + s * a (x 0)))
      (pointPair 0 (a (x 0))) t
    apply hasDerivAt_pointPair (hasDerivAt_const t (x 0))
    simpa using ((hasDerivAt_id t).mul_const (a (x 0))).const_add (x 1)

private lemma multiplicativeVerticalShear_cancel (a : ℂ → ℂ) (t : ℂ) :
    LeftInverse (multiplicativeVerticalShear a (-t)) (multiplicativeVerticalShear a t) := by
  intro x
  simp only [multiplicativeVerticalShear, pointPair_zero, pointPair_one, mul_assoc,
    exp_mul_neg_cancel, mul_one, pointPair_eta]

private def multiplicativeVerticalShearAut (a : ℂ → ℂ)
    (ha : DifferentiableOn ℂ a ({0}ᶜ : Set ℂ)) (t : ℂ) : ComplementAutomorphism where
  toFun := multiplicativeVerticalShear a t
  invFun := multiplicativeVerticalShear a (-t)
  map_mem := fun _ hx => hx
  inv_mem := fun _ hx => hx
  diff := differentiableOn_pointPair (differentiable_apply 0).differentiableOn
    ((differentiable_apply 1).differentiableOn.mul ((differentiableOn_punctured_firstCoord ha).const_mul t).cexp)
  inv_diff := differentiableOn_pointPair (differentiable_apply 0).differentiableOn
    ((differentiable_apply 1).differentiableOn.mul
      ((differentiableOn_punctured_firstCoord ha).const_mul (-t)).cexp)
  left_inv := fun x _ => multiplicativeVerticalShear_cancel a t x
  right_inv := fun x _ => by
    simpa only [neg_neg] using multiplicativeVerticalShear_cancel a (-t) x

private def multiplicativeVerticalShearFlow (a : ℂ → ℂ)
    (ha : DifferentiableOn ℂ a ({0}ᶜ : Set ℂ)) :
    ComplementFlow (fun x => pointPair 0 (x 1 * a (x 0))) where
  atTime := multiplicativeVerticalShearAut a ha
  zero_apply := fun x _ => by
    simp [multiplicativeVerticalShearAut, multiplicativeVerticalShear, pointPair_eta]
  add_apply := fun s t x _ => by
    simp only [multiplicativeVerticalShearAut, multiplicativeVerticalShear,
      Function.comp_apply, pointPair_one, pointPair_zero, exp_mul_add, mul_assoc, mul_comm]
  differentiable := by
    change DifferentiableOn ℂ (fun q : ℂ × Point 2 => pointPair
      (q.2 0) (q.2 1 * Complex.exp (q.1 * a (q.2 0)))) _
    have h (i : Fin 2) : Differentiable ℂ (fun q : ℂ × Point 2 => q.2 i) :=
      (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i).comp differentiable_snd
    exact differentiableOn_pointPair (h 0).differentiableOn
      ((h 1).differentiableOn.mul
        (differentiable_fst.differentiableOn.mul (differentiableOn_punctured_time_firstCoord ha)).cexp)
  hasDerivAt := fun t {x} _ => by
    change HasDerivAt (fun s => pointPair (x 0) (x 1 * Complex.exp (s * a (x 0))))
      (pointPair 0 ((x 1 * Complex.exp (t * a (x 0))) * a (x 0))) t
    apply hasDerivAt_pointPair (hasDerivAt_const t (x 0))
    simpa [mul_assoc] using (((hasDerivAt_id t).mul_const (a (x 0))).cexp.const_mul (x 1))

private def horizontalLaurentMonomial (m : ℤ) (j : ℕ) (x : Point 2) : Point 2 :=
  pointPair (x 0 * x 0 ^ m * x 1 ^ j) 0

private def verticalLaurentMonomial (m : ℤ) (j : ℕ) (x : Point 2) : Point 2 :=
  pointPair 0 (x 0 ^ m * x 1 ^ j)

private lemma differentiableOn_laurentPower (m : ℤ) :
    DifferentiableOn ℂ (fun z : ℂ => z ^ m) ({0}ᶜ : Set ℂ) :=
  differentiableOn_zpow m _ (Or.inl (by simp))

private def horizontalMonomialFlow (j : ℕ) : ComplementFlow (horizontalLaurentMonomial 0 j) := by
  unfold horizontalLaurentMonomial
  simp only [zpow_zero, mul_one]
  exact multiplicativeHorizontalShearFlow (fun z : ℂ => z ^ j) ((differentiable_id (𝕜 := ℂ)).pow j)

private def verticalMonomialFlow (m : ℤ) : ComplementFlow (verticalLaurentMonomial m 0) := by
  unfold verticalLaurentMonomial
  simp only [pow_zero, mul_one]
  exact additiveVerticalShearFlow (fun z : ℂ => z ^ m) (differentiableOn_laurentPower m)

private def verticalLinearMonomialFlow (m : ℤ) : ComplementFlow (verticalLaurentMonomial m 1) := by
  unfold verticalLaurentMonomial
  simp only [pow_one]
  have h : (fun x : Point 2 => pointPair 0 (x 0 ^ m * x 1)) =
      (fun x : Point 2 => pointPair 0 (x 1 * x 0 ^ m)) := by
    funext x
    rw [mul_comm]
  rw [h]
  exact multiplicativeVerticalShearFlow (fun z : ℂ => z ^ m) (differentiableOn_laurentPower m)

private lemma fderiv_pointPair_apply {f g : Point 2 → ℂ} {F G : Point 2 →L[ℂ] ℂ}
    {x : Point 2} (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x) (v : Point 2) :
    fderiv ℂ (fun y => pointPair (f y) (g y)) x v = pointPair (F v) (G v) := by
  have hd : HasFDerivAt (fun y => pointPair (f y) (g y))
      (ContinuousLinearMap.pi (fun i : Fin 2 => Fin.cases F (fun _ => G) i)) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hf
    · exact hg
  rw [hd.fderiv]
  ext i
  fin_cases i <;> rfl

private lemma fderiv_horizontalLaurentMonomial_zero (j : ℕ) (x v : Point 2) :
    fderiv ℂ (horizontalLaurentMonomial 0 j) x v =
      pointPair (v 0 * x 1 ^ j + x 0 * ((j : ℂ) * x 1 ^ (j - 1)) * v 1) 0 := by
  unfold horizontalLaurentMonomial
  simp only [zpow_zero, mul_one]
  have hd := (hasFDerivAt_apply (𝕜 := ℂ) 0 x).mul
    ((hasDerivAt_pow j (x 1)).comp_hasFDerivAt x (hasFDerivAt_apply 1 x))
  change HasFDerivAt (fun y : Point 2 => y 0 * y 1 ^ j) _ x at hd
  rw [fderiv_pointPair_apply hd (hasFDerivAt_const (0 : ℂ) x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    zero_apply, Function.comp_apply]
  congr 1
  ring

private lemma fderiv_verticalLaurentMonomial (m : ℤ) (j : ℕ) {x : Point 2}
    (hx : x ∈ hyperplaneComplement) (v : Point 2) :
    fderiv ℂ (verticalLaurentMonomial m j) x v =
      pointPair 0 (((m : ℂ) * x 0 ^ (m - 1)) * v 0 * x 1 ^ j +
        x 0 ^ m * ((j : ℂ) * x 1 ^ (j - 1)) * v 1) := by
  unfold verticalLaurentMonomial
  have hd := ((hasDerivAt_zpow m (x 0) (Or.inl hx)).comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℂ) 0 x)).mul
    ((hasDerivAt_pow j (x 1)).comp_hasFDerivAt x (hasFDerivAt_apply 1 x))
  change HasFDerivAt (fun y : Point 2 => y 0 ^ m * y 1 ^ j) _ x at hd
  rw [fderiv_pointPair_apply (hasFDerivAt_const (0 : ℂ) x) hd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    zero_apply, Function.comp_apply]
  congr 1
  ring

private lemma mul_zpow_sub_one {z : ℂ} (hz : z ≠ 0) (m : ℤ) : z * z ^ (m - 1) = z ^ m := by
  have hm : 1 + (m - 1) = m := by omega
  simpa only [hm, zpow_one] using (zpow_add₀ hz 1 (m - 1)).symm

private lemma coeff_mul_pow_sub_one (w : ℂ) (j : ℕ) :
    (j : ℂ) * w ^ (j - 1) * w = (j : ℂ) * w ^ j := by
  cases j with
  | zero => simp
  | succ j => simp [pow_succ, mul_assoc]

private lemma point2_ext {u v : Point 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma bracket_horizontal_succ_vertical_zero (m : ℤ) (j : ℕ) {x : Point 2}
    (hx : x ∈ hyperplaneComplement) :
    VectorField.lieBracket ℂ (horizontalLaurentMonomial 0 (j + 1))
        (verticalLaurentMonomial m 0) x =
      pointPair (-((j : ℂ) + 1) * (x 0 * x 0 ^ m * x 1 ^ j))
        ((m : ℂ) * (x 0 ^ m * x 1 ^ (j + 1))) := by
  simp only [VectorField.lieBracket_eq]
  rw [fderiv_verticalLaurentMonomial _ _ hx,
    fderiv_horizontalLaurentMonomial_zero]
  apply point2_ext
  · simp only [Pi.sub_apply, pointPair_zero, pointPair_one, verticalLaurentMonomial,
      pow_zero, mul_one, zero_mul, zero_add, zero_sub, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  · simp only [Pi.sub_apply, pointPair_zero, pointPair_one, horizontalLaurentMonomial,
      zpow_zero, mul_one, pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero]
    rw [show (m : ℂ) * x 0 ^ (m - 1) * (x 0 * x 1 ^ (j + 1)) =
        (m : ℂ) * ((x 0 * x 0 ^ (m - 1)) * x 1 ^ (j + 1)) by ring,
      mul_zpow_sub_one hx]

private lemma bracket_horizontal_vertical_linear (m : ℤ) (j : ℕ) {x : Point 2}
    (hx : x ∈ hyperplaneComplement) :
    VectorField.lieBracket ℂ (horizontalLaurentMonomial 0 j) (verticalLaurentMonomial m 1) x =
      pointPair (-(j : ℂ) * (x 0 * x 0 ^ m * x 1 ^ j))
        ((m : ℂ) * (x 0 ^ m * x 1 ^ (j + 1))) := by
  simp only [VectorField.lieBracket_eq]
  rw [fderiv_verticalLaurentMonomial _ _ hx,
    fderiv_horizontalLaurentMonomial_zero]
  apply point2_ext
  · simp only [Pi.sub_apply, pointPair_zero, pointPair_one, verticalLaurentMonomial,
      pow_one, zero_mul, zero_add, zero_sub]
    rw [show x 0 * ((j : ℂ) * x 1 ^ (j - 1)) * (x 0 ^ m * x 1) =
        x 0 * x 0 ^ m * ((j : ℂ) * x 1 ^ (j - 1) * x 1) by ring, coeff_mul_pow_sub_one]
    ring
  · simp only [Pi.sub_apply, pointPair_zero, pointPair_one, horizontalLaurentMonomial,
      zpow_zero, mul_one, pow_one, mul_zero, add_zero, sub_zero]
    rw [pow_succ, show (m : ℂ) * x 0 ^ (m - 1) * (x 0 * x 1 ^ j) * x 1 =
        (m : ℂ) * ((x 0 * x 0 ^ (m - 1)) * (x 1 ^ j * x 1)) by ring, mul_zpow_sub_one hx]

private lemma bracket_vertical_inverse_vertical (j : ℕ) {x : Point 2}
    (hx : x ∈ hyperplaneComplement) :
    VectorField.lieBracket ℂ (verticalLaurentMonomial (-1) 0) (verticalLaurentMonomial 1 (j + 1)) x =
      pointPair 0 (((j : ℂ) + 1) * x 1 ^ j) := by
  simp only [VectorField.lieBracket_eq]
  rw [fderiv_verticalLaurentMonomial _ _ hx,
    fderiv_verticalLaurentMonomial _ _ hx]
  apply point2_ext
  · simp only [Pi.sub_apply, pointPair_zero, sub_self]
  · simp only [Pi.sub_apply, pointPair_one, pointPair_zero, verticalLaurentMonomial,
      mul_zero, zero_mul, zero_add, sub_zero, zpow_one, zpow_neg_one, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, pow_zero, mul_one, Nat.cast_zero]
    rw [show x 0 * (((j : ℂ) + 1) * x 1 ^ j) * (x 0)⁻¹ =
        (x 0 * (x 0)⁻¹) * (((j : ℂ) + 1) * x 1 ^ j) by ring, mul_inv_cancel₀ hx, one_mul]

private inductive InCompleteFlowLieAlgebra : (Point 2 → Point 2) → Prop
  | ofFlow {V : Point 2 → Point 2} : ComplementFlow V → InCompleteFlowLieAlgebra V
  | congr {V W : Point 2 → Point 2} (hV : InCompleteFlowLieAlgebra V)
      (h : EqOn V W hyperplaneComplement) : InCompleteFlowLieAlgebra W
  | add {V W : Point 2 → Point 2} : InCompleteFlowLieAlgebra V →
      InCompleteFlowLieAlgebra W → InCompleteFlowLieAlgebra (V + W)
  | smul (c : ℂ) {V : Point 2 → Point 2} : InCompleteFlowLieAlgebra V →
      InCompleteFlowLieAlgebra (c • V)
  | bracket {V W : Point 2 → Point 2} : ComplementFlow V →
      InCompleteFlowLieAlgebra W → InCompleteFlowLieAlgebra (VectorField.lieBracket ℂ V W)

private lemma InCompleteFlowLieAlgebra.sub {V W : Point 2 → Point 2}
    (hV : InCompleteFlowLieAlgebra V) (hW : InCompleteFlowLieAlgebra W) :
    InCompleteFlowLieAlgebra (V - W) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hV.add (hW.smul (-1))

private lemma horizontalLaurentMonomial_mem_completeFlowLieAlgebra (m : ℤ) (j : ℕ) :
    InCompleteFlowLieAlgebra (horizontalLaurentMonomial m j) := by
  let A := VectorField.lieBracket ℂ (horizontalLaurentMonomial 0 (j + 1)) (verticalLaurentMonomial m 0)
  let B := VectorField.lieBracket ℂ (horizontalLaurentMonomial 0 j) (verticalLaurentMonomial m 1)
  have hA : InCompleteFlowLieAlgebra A :=
    InCompleteFlowLieAlgebra.bracket (horizontalMonomialFlow _) (.ofFlow (verticalMonomialFlow _))
  have hB : InCompleteFlowLieAlgebra B :=
    InCompleteFlowLieAlgebra.bracket (horizontalMonomialFlow _) (.ofFlow (verticalLinearMonomialFlow _))
  apply (hB.sub hA).congr
  intro x hx
  change B x - A x = _
  rw [show A x = _ from bracket_horizontal_succ_vertical_zero m j hx,
    show B x = _ from bracket_horizontal_vertical_linear m j hx]
  apply point2_ext <;> simp only [Pi.sub_apply, pointPair_zero, pointPair_one, horizontalLaurentMonomial] <;> ring

private lemma verticalLaurentMonomial_succ_mem_of_ne_zero {m : ℤ} (hm : m ≠ 0) (j : ℕ) :
    InCompleteFlowLieAlgebra (verticalLaurentMonomial m (j + 1)) := by
  let A := VectorField.lieBracket ℂ (horizontalLaurentMonomial 0 (j + 1)) (verticalLaurentMonomial m 0)
  let B := VectorField.lieBracket ℂ (horizontalLaurentMonomial 0 j) (verticalLaurentMonomial m 1)
  have hA : InCompleteFlowLieAlgebra A :=
    InCompleteFlowLieAlgebra.bracket (horizontalMonomialFlow _) (.ofFlow (verticalMonomialFlow _))
  have hB : InCompleteFlowLieAlgebra B :=
    InCompleteFlowLieAlgebra.bracket (horizontalMonomialFlow _) (.ofFlow (verticalLinearMonomialFlow _))
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  apply (((hB.smul ((j : ℂ) + 1)).sub (hA.smul (j : ℂ))).smul (m : ℂ)⁻¹).congr
  intro x hx
  change (m : ℂ)⁻¹ • (((j : ℂ) + 1) • B x - (j : ℂ) • A x) = _
  rw [show A x = _ from bracket_horizontal_succ_vertical_zero m j hx,
    show B x = _ from bracket_horizontal_vertical_linear m j hx]
  apply point2_ext <;> simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pointPair_zero,
    pointPair_one, verticalLaurentMonomial] <;> field_simp [hmC] <;> ring

private lemma verticalLaurentMonomial_mem_completeFlowLieAlgebra (m : ℤ) (j : ℕ) :
    InCompleteFlowLieAlgebra (verticalLaurentMonomial m j) := by
  cases j with
  | zero => exact .ofFlow (verticalMonomialFlow m)
  | succ j =>
    by_cases hm : m = 0
    · subst m
      have hB := InCompleteFlowLieAlgebra.bracket (verticalMonomialFlow (-1))
        (verticalLaurentMonomial_succ_mem_of_ne_zero (show (1 : ℤ) ≠ 0 by decide) (j + 1))
      have hj : ((j : ℂ) + 1 + 1) ≠ 0 := by
        exact_mod_cast (show j + 1 + 1 ≠ 0 by omega)
      apply (hB.smul (((j : ℂ) + 1 + 1)⁻¹)).congr
      intro x hx
      change ((j : ℂ) + 1 + 1)⁻¹ •
        VectorField.lieBracket ℂ (verticalLaurentMonomial (-1) 0)
          (verticalLaurentMonomial 1 (j + 1 + 1)) x = _
      rw [bracket_vertical_inverse_vertical (j + 1) hx]
      apply point2_ext <;> simp only [Pi.smul_apply, smul_eq_mul, pointPair_zero, pointPair_one,
        verticalLaurentMonomial, zpow_zero, one_mul, Nat.cast_add, Nat.cast_one, mul_zero]
      rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]
    · exact verticalLaurentMonomial_succ_mem_of_ne_zero hm j

private theorem laurentPolynomial_mem_completeFlowLieAlgebra (S : Finset (ℤ × ℕ))
    (a b : ℤ × ℕ → ℂ) :
    InCompleteFlowLieAlgebra (∑ p ∈ S, (a p • horizontalLaurentMonomial p.1 p.2 +
      b p • verticalLaurentMonomial p.1 p.2)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (InCompleteFlowLieAlgebra.ofFlow (verticalMonomialFlow 0)).smul 0
  | insert p S hp ih =>
    rw [Finset.sum_insert hp]
    exact ((horizontalLaurentMonomial_mem_completeFlowLieAlgebra p.1 p.2).smul (a p)).add
      ((verticalLaurentMonomial_mem_completeFlowLieAlgebra p.1 p.2).smul (b p)) |>.add ih

private def ComplementAutomorphism.identity : ComplementAutomorphism where
  toFun := id
  invFun := id
  map_mem := fun _ hx => hx
  inv_mem := fun _ hx => hx
  diff := differentiable_id.differentiableOn
  inv_diff := differentiable_id.differentiableOn
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

private def ComplementAutomorphism.comp (g h : ComplementAutomorphism) : ComplementAutomorphism where
  toFun := g.toFun ∘ h.toFun
  invFun := h.invFun ∘ g.invFun
  map_mem := g.map_mem.comp h.map_mem
  inv_mem := h.inv_mem.comp g.inv_mem
  diff := g.diff.comp h.diff h.map_mem
  inv_diff := h.inv_diff.comp g.inv_diff g.inv_mem
  left_inv := fun _ hx => by
    simp only [Function.comp_apply, g.left_inv (h.map_mem hx), h.left_inv hx]
  right_inv := fun _ hx => by
    simp only [Function.comp_apply, h.right_inv (g.inv_mem hx), g.right_inv hx]

private def composeComplementSteps (A : ℕ → ComplementAutomorphism) : ℕ → ComplementAutomorphism
  | 0 => ComplementAutomorphism.identity
  | k + 1 => (A k).comp (composeComplementSteps A k)

private lemma discreteGronwall_of_lt_radius {e : ℕ → ℝ} {a b ρ : ℝ} {N : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hzero : e 0 = 0)
    (hsmall : (N : ℝ) * b * Real.exp ((N : ℝ) * a) < ρ)
    (hstep : ∀ k < N, e k < ρ → e (k + 1) ≤ (1 + a) * e k + b) :
    ∀ k ≤ N, e k ≤ (k : ℝ) * b * Real.exp ((k : ℝ) * a) := by
  intro k
  induction k with
  | zero => simp [hzero]
  | succ k ih =>
    intro hk
    have hkN : k < N := by omega
    have hcast : (k : ℝ) ≤ N := by exact_mod_cast hkN.le
    have he := ih hkN.le
    have hnear : e k < ρ := by
      apply lt_of_le_of_lt (he.trans ?_) hsmall
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcast hb)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcast ha)) (Real.exp_pos _).le
        (mul_nonneg (Nat.cast_nonneg _) hb)
    have hExp : 1 + a ≤ Real.exp a := by simpa [add_comm] using Real.add_one_le_exp a
    have hExpSucc : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * a) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) ha)
    calc
      e (k + 1) ≤ (1 + a) * e k + b := hstep k hkN hnear
      _ ≤ (1 + a) * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) + b := by
        gcongr
      _ ≤ Real.exp a * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) +
          b * Real.exp (((k + 1 : ℕ) : ℝ) * a) :=
        add_le_add (mul_le_mul_of_nonneg_right hExp (by positivity))
          (le_mul_of_one_le_right hb hExpSucc)
      _ = ((k + 1 : ℕ) : ℝ) * b * Real.exp (((k + 1 : ℕ) : ℝ) * a) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul (k : ℝ) 1 a, one_mul, Real.exp_add]
        ring

private theorem exists_complementAutomorphism_of_euler_steps
    {K : Set (Point 2)} {L ρ ε : ℝ} (hL : 0 ≤ L) (hρ : 0 < ρ) (hε : 0 < ε)
    (P : ℕ → Point 2 → Point 2) (hstart : EqOn (P 0) id K)
    {N : ℕ} (hN : 0 < N) (V : ℕ → Point 2 → Point 2)
    (A : ℕ → ComplementAutomorphism)
    (hLip : ∀ k < N, ∀ x ∈ K, ∀ y, dist y (P k x) < ρ →
      ‖V k y - V k (P k x)‖ ≤ L * dist y (P k x))
    (hEuler : ∀ k < N, ∀ x ∈ K,
      dist (P k x + (1 / (N : ℝ)) • V k (P k x)) (P (k + 1) x)
        ≤ min ρ ε / (4 * Real.exp L * N))
    (hAut : ∀ k < N, ∀ x ∈ K, ∀ y, dist y (P k x) < ρ →
      dist ((A k).toFun y) (y + (1 / (N : ℝ)) • V k y)
        ≤ min ρ ε / (4 * Real.exp L * N)) :
    ∃ e : ComplementAutomorphism, ∀ x ∈ K, dist (e.toFun x) (P N x) < ε := by
  let δ : ℝ := 1 / (N : ℝ)
  let η : ℝ := min ρ ε / (4 * Real.exp L * N)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hscale : (N : ℝ) * (δ * L) = L := by
    dsimp [δ]
    field_simp
  have htotal : (N : ℝ) * (2 * η) * Real.exp ((N : ℝ) * (δ * L)) = min ρ ε / 2 := by
    rw [hscale]
    dsimp [η]
    field_simp
    ring
  refine ⟨composeComplementSteps A N, fun x hx => ?_⟩
  let err (k : ℕ) := dist ((composeComplementSteps A k).toFun x) (P k x)
  have hzero : err 0 = 0 := by
    change dist x (P 0 x) = 0
    rw [hstart hx, id_eq, dist_self]
  have hstep (k : ℕ) (hk : k < N) (hnear : err k < ρ) :
      err (k + 1) ≤ (1 + δ * L) * err k + 2 * η := by
    let y := (composeComplementSteps A k).toFun x
    have hLip' := hLip k hk x hx y hnear
    have hdiff : dist (y + δ • V k y) (P k x + δ • V k (P k x)) ≤ (1 + δ * L) * err k := by
      rw [dist_eq_norm, add_sub_add_comm, ← smul_sub]
      calc
        _ ≤ ‖y - P k x‖ + ‖δ • (V k y - V k (P k x))‖ := norm_add_le _ _
        _ ≤ (1 + δ * L) * err k := by
          rw [norm_smul, Real.norm_of_nonneg hδ, ← dist_eq_norm]
          change err k + δ * ‖V k y - V k (P k x)‖ ≤ _
          calc
            _ ≤ err k + δ * (L * err k) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hLip' hδ)
            _ = _ := by ring
    change dist ((A k).toFun y) (P (k + 1) x) ≤ _
    have hA := hAut k hk x hx y hnear
    have hP := hEuler k hk x hx
    calc
      _ ≤ dist ((A k).toFun y) (y + δ • V k y) +
          (dist (y + δ • V k y) (P k x + δ • V k (P k x)) +
            dist (P k x + δ • V k (P k x)) (P (k + 1) x)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ ≤ η + ((1 + δ * L) * err k + η) := add_le_add hA (add_le_add hdiff hP)
      _ = _ := by ring
  have hstrict : min ρ ε / 2 < ρ := by linarith [min_le_left ρ ε]
  have hbound := discreteGronwall_of_lt_radius (mul_nonneg hδ hL)
    (mul_nonneg (by norm_num) hη) hzero (htotal ▸ hstrict) hstep N le_rfl
  rw [htotal] at hbound
  exact hbound.trans_lt (by linarith [min_le_right ρ ε])

private lemma uniform_euler_defect {K : Set (Point 2)} (hK : IsCompact K)
    (F W : ℝ → Point 2 → Point 2)
    (hW : ContinuousOn (Function.uncurry W) (Icc (0 : ℝ) 1 ×ˢ K))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      HasDerivWithinAt (fun s => F s x) (W t x) (Icc 0 1) t)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc s 1 → t - s < δ →
      ∀ x ∈ K, dist (F s x + (t - s) • W s x) (F t x) ≤ η * (t - s) := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hW) η hη
  refine ⟨δ, hδ, fun s t hs ht hts x hx => ?_⟩
  let G (u : ℝ) := F u x - (u - s) • W s x
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 ht.2
  have hG (u : ℝ) (hu : u ∈ Icc s t) :
      HasDerivWithinAt G (W u x - W s x) (Icc s t) u := by
    have hl := (((hasDerivAt_id u).sub_const s).smul (hasDerivAt_const u (W s x)))
    have hl' : HasDerivAt (fun y : ℝ => (y - s) • W s x) (W s x) u := by
      simpa using! hl
    exact ((hderiv u (hsub hu) x hx).mono hsub).sub hl'.hasDerivWithinAt
  have hbound (u : ℝ) (hu : u ∈ Ico s t) : ‖W u x - W s x‖ ≤ η := by
    have hu' := Ico_subset_Icc_self hu
    have hd : dist (u, x) (s, x) < δ := by
      rw [dist_prod_same_right, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      exact (sub_le_sub_right hu.2.le s).trans_lt hts
    have h := hclose (u, x) ⟨hsub hu', hx⟩ (s, x) ⟨hs, hx⟩ hd
    exact (by simpa only [Function.uncurry_apply_pair, dist_eq_norm] using h.le)
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hG hbound t ⟨ht.1, le_rfl⟩
  rw [dist_comm, dist_eq_norm, ← sub_sub]
  simpa only [G, sub_self, zero_smul, sub_zero, sub_right_comm (F t x)] using he

private def HasAutomorphismEulerApproximation (V : Point 2 → Point 2) : Prop :=
  ∀ K : Set (Point 2), IsCompact K → K ⊆ hyperplaneComplement →
    ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) δ,
      ∃ e : ComplementAutomorphism, ∀ x ∈ K,
        dist (e.toFun x) (x + h • V x) ≤ η * h

private lemma HasDerivAt.real_time_of_complex {f : ℂ → Point 2} {v : Point 2} {t : ℝ}
    (h : HasDerivAt f v (t : ℂ)) : HasDerivAt (fun s : ℝ => f (s : ℂ)) v t := by
  apply hasDerivAt_pi.mpr
  intro i
  exact ((hasDerivAt_pi.mp h) i).comp_ofReal

private lemma ComplementFlow.continuousOn_velocity {V : Point 2 → Point 2}
    (F : ComplementFlow V) : ContinuousOn V hyperplaneComplement := by

  let G (q : ℂ × Point 2) := (F.atTime q.1).toFun q.2
  have hc : ContinuousOn G (univ ×ˢ hyperplaneComplement) := F.differentiable.continuousOn
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_hyperplaneComplement x hx
  let T := closedBall (0 : ℂ) 1 ×ˢ closedBall x (r / 2)
  have hcT : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsub : T ⊆ univ ×ˢ hyperplaneComplement := by
    intro q hq
    exact ⟨mem_univ _, hball (closedBall_subset_ball (half_lt_self hr) hq.2)⟩
  obtain ⟨s, hs, hG⟩ := Metric.uniformContinuousOn_iff.mp
    (hcT.uniformContinuousOn_of_continuous (hc.mono hsub)) (ε / 2) (half_pos hε)
  refine ⟨min s (r / 2), lt_min hs (half_pos hr), fun y hy => ?_⟩
  have hyt : y ∈ closedBall x (r / 2) := (lt_min_iff.mp hy).2.le
  have hyM := hball (closedBall_subset_ball (half_lt_self hr) hyt)
  have hdy (t : ℂ) : HasDerivAt (fun u => G (u, y) - G (u, x))
      (V ((F.atTime t).toFun y) - V ((F.atTime t).toFun x)) t :=
    (F.hasDerivAt t hyM).sub (F.hasDerivAt t hx)
  have hd : Differentiable ℂ (fun u => G (u, y) - G (u, x)) := fun t => (hdy t).differentiableAt
  have hD := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ))
    (R := 1) (C := ε / 2) one_pos hd.diffContOnCl (fun t ht => by
      have ht' := sphere_subset_closedBall ht
      have hd' : dist (t, y) (t, x) < s := by
        rw [dist_prod_same_left]
        exact (lt_min_iff.mp hy).1
      exact (by simpa only [dist_eq_norm] using
        (hG (t, y) ⟨ht', hyt⟩ (t, x) ⟨ht', mem_closedBall_self (half_pos hr).le⟩ hd').le))
  rw [(hdy 0).deriv, F.zero_apply hyM, F.zero_apply hx, id_eq, id_eq, div_one] at hD
  rw [dist_eq_norm]
  exact hD.trans_lt (half_lt_self hε)

private lemma ComplementFlow.hasAutomorphismEulerApproximation {V : Point 2 → Point 2}
    (F : ComplementFlow V) : HasAutomorphismEulerApproximation V := by
  intro K hK hKM η hη
  let G (t : ℝ) (x : Point 2) := (F.atTime (t : ℂ)).toFun x
  have hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ K) := by
    let C : ℝ × Point 2 → ℂ × Point 2 := fun q => (q.1, q.2)
    have hC : Continuous C := ((Complex.ofRealCLM.continuous.comp continuous_fst).prodMk continuous_snd)
    exact F.differentiable.continuousOn.comp hC.continuousOn
      (fun _ hq => ⟨mem_univ _, hKM hq.2⟩)
  have hW : ContinuousOn (Function.uncurry fun t x => V (G t x)) (Icc (0 : ℝ) 1 ×ˢ K) :=
    F.continuousOn_velocity.comp hG (fun _ hq => (F.atTime _).map_mem (hKM hq.2))
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, HasDerivWithinAt
      (fun s : ℝ => G s x) (V (G t x)) (Icc 0 1) t := by
    intro t _ x hx
    exact (HasDerivAt.real_time_of_complex (F.hasDerivAt (t : ℂ) (hKM hx))).hasDerivWithinAt
  obtain ⟨δ, hδ, herror⟩ := uniform_euler_defect hK G (fun t x => V (G t x)) hW hi hη
  refine ⟨min δ 1, lt_min hδ one_pos, fun h hh => ⟨F.atTime (h : ℂ), fun x hx => ?_⟩⟩
  have hb := herror 0 h ⟨le_rfl, zero_le_one⟩ ⟨hh.1.le, ((lt_min_iff.mp hh.2).2).le⟩
    (by simpa using (lt_min_iff.mp hh.2).1) x hx
  have hzero : G 0 x = x := by simpa [G] using F.zero_apply (hKM hx)
  simpa only [sub_zero, hzero, dist_comm] using hb

private lemma HasAutomorphismEulerApproximation.congr {V W : Point 2 → Point 2}
    (hV : HasAutomorphismEulerApproximation V) (h : EqOn V W hyperplaneComplement) :
    HasAutomorphismEulerApproximation W := by
  intro K hK hKM η hη
  obtain ⟨δ, hδ, he⟩ := hV K hK hKM η hη
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨e, he⟩ := he t ht
  exact ⟨e, fun x hx => by rw [← h (hKM hx)]; exact he x hx⟩

private lemma HasAutomorphismEulerApproximation.of_approx {V : Point 2 → Point 2}
    (h : ∀ K : Set (Point 2), IsCompact K → K ⊆ hyperplaneComplement →
      ∀ ε > (0 : ℝ), ∃ W : Point 2 → Point 2, HasAutomorphismEulerApproximation W ∧
        ∀ x ∈ K, ‖W x - V x‖ ≤ ε) :
    HasAutomorphismEulerApproximation V := by
  intro K hK hKM η hη
  obtain ⟨W, hW, hclose⟩ := h K hK hKM (η / 2) (half_pos hη)
  obtain ⟨δ, hδ, hstep⟩ := hW K hK hKM (η / 2) (half_pos hη)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨e, he⟩ := hstep t ht
  refine ⟨e, fun x hx => ?_⟩
  have hb : dist (x + t • W x) (x + t • V x) ≤ (η / 2) * t := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hclose x hx) ht.1.le
  exact (dist_triangle _ (x + t • W x) _).trans ((add_le_add (he x hx) hb).trans_eq (by ring))

private lemma HasAutomorphismEulerApproximation.pos_smul {V : Point 2 → Point 2}
    (hV : HasAutomorphismEulerApproximation V) {c : ℝ} (hc : 0 < c) :
    HasAutomorphismEulerApproximation (c • V) := by
  intro K hK hKM η hη
  obtain ⟨δ, hδ, hstep⟩ := hV K hK hKM (η / c) (div_pos hη hc)
  refine ⟨δ / c, div_pos hδ hc, fun t ht => ?_⟩
  obtain ⟨e, he⟩ := hstep (t * c) ⟨mul_pos ht.1 hc, (lt_div_iff₀ hc).mp ht.2⟩
  refine ⟨e, fun x hx => ?_⟩
  change dist (e.toFun x) (x + t • (c • V x)) ≤ _
  rw [← mul_smul]
  exact (he x hx).trans_eq (by field_simp)

private lemma HasAutomorphismEulerApproximation.add {V W : Point 2 → Point 2}
    (hV : HasAutomorphismEulerApproximation V) (hW : HasAutomorphismEulerApproximation W)
    (hVc : ContinuousOn V hyperplaneComplement) (hWc : ContinuousOn W hyperplaneComplement) :
    HasAutomorphismEulerApproximation (V + W) := by
  intro K hK hKM η hη
  obtain ⟨ρ, hρ, hT⟩ := hK.exists_cthickening_subset_open isOpen_hyperplaneComplement hKM
  let T := cthickening ρ K
  have hTc : IsCompact T := hK.cthickening
  obtain ⟨s, hs, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hTc.uniformContinuousOn_of_continuous (hWc.mono hT)) (η / 3) (by positivity)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hVc.mono hKM)
  have hthird : 0 < η / 3 := by positivity
  obtain ⟨δV, hδV, hstepV⟩ := hV K hK hKM (η / 3) hthird
  obtain ⟨δW, hδW, hstepW⟩ := hW T hTc hT (η / 3) hthird
  let C := η / 3 + max B 0
  have hC : 0 < C := add_pos_of_pos_of_nonneg hthird (le_max_right _ _)
  let r := min s ρ
  have hr : 0 < r := lt_min hs hρ
  refine ⟨min (min δV δW) (r / C), lt_min (lt_min hδV hδW) (div_pos hr hC), fun t ht => ?_⟩
  have htV := (lt_min_iff.mp (lt_min_iff.mp ht.2).1).1
  have htW := (lt_min_iff.mp (lt_min_iff.mp ht.2).1).2
  obtain ⟨g, hg⟩ := hstepV t ⟨ht.1, htV⟩
  obtain ⟨e, he⟩ := hstepW t ⟨ht.1, htW⟩
  refine ⟨e.comp g, fun x hx => ?_⟩
  let y := g.toFun x
  have hy : dist y x < r := by
    have hmove : dist (x + t • V x) x ≤ t * max B 0 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_left ((hB x hx).trans (le_max_left _ _)) ht.1.le
    have h := (dist_triangle y (x + t • V x) x).trans (add_le_add (hg x hx) hmove)
    exact h.trans_lt (by
      have hh := (lt_div_iff₀ hC).mp (lt_min_iff.mp ht.2).2
      calc
        η / 3 * t + t * max B 0 = t * C := by dsimp [C]; ring
        _ < r := hh)
  have hyT : y ∈ T := mem_cthickening_of_dist_le y x ρ K hx (hy.le.trans (min_le_right _ _))
  have hxT : x ∈ T := self_subset_cthickening _ hx
  have hdiff : dist (y + t • W y) (x + t • (V x + W x)) ≤ (η / 3) * t + (η / 3) * t := by
    rw [smul_add, ← add_assoc, dist_eq_norm, add_sub_add_comm, ← smul_sub]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · simpa only [dist_eq_norm] using hg x hx
    · rw [norm_smul, Real.norm_of_nonneg ht.1.le, mul_comm]
      apply mul_le_mul_of_nonneg_right _ ht.1.le
      exact (by simpa only [dist_eq_norm] using (hclose y hyT x hxT (hy.trans_le (min_le_left _ _))).le)
  change dist (e.toFun y) (x + t • (V x + W x)) ≤ _
  exact (dist_triangle _ (y + t • W y) _).trans ((add_le_add (he y hyT) hdiff).trans_eq (by ring))

namespace HolomorphicRegularity

open Metric Topology Filter Set MeasureTheory Complex
open scoped ContDiff Real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)}

private def ev (n : ℕ) (i : Fin n) : Fin n → ℂ := Pi.single i 1

private theorem norm_smul_ev (t : ℂ) (i : Fin n) : ‖t • ev n i‖ = ‖t‖ := by
  rw [norm_smul, ev, Pi.norm_single, norm_one, mul_one]

private theorem add_smul_ev_mem_ball {z₀ z : Fin n → ℂ} {R r : ℝ} (hrR : 2 * r ≤ R)
    (hz : z ∈ ball z₀ r) {t : ℂ} (ht : ‖t‖ ≤ r) (i : Fin n) : z + t • ev n i ∈ ball z₀ R := by
  rw [mem_ball] at hz ⊢
  calc dist (z + t • ev n i) z₀ ≤ dist (z + t • ev n i) z + dist z z₀ := dist_triangle _ _ _
    _ = ‖t • ev n i‖ + dist z z₀ := by rw [dist_eq_norm, add_sub_cancel_left]
    _ = ‖t‖ + dist z z₀ := by rw [norm_smul_ev]
    _ < R := by linarith

private theorem differentiableOn_slice (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : Fin n → ℂ} (i : Fin n) {s : Set ℂ} (hs : ∀ t ∈ s, z + t • ev n i ∈ U) :
    DifferentiableOn ℂ (fun t : ℂ => f (z + t • ev n i)) s := by
  intro t ht
  have h1 : DifferentiableAt ℂ f (z + t • ev n i) := hf.differentiableAt (hU.mem_nhds (hs t ht))
  have h2 : DifferentiableAt ℂ (fun t : ℂ => z + t • ev n i) t :=
    (differentiableAt_const z).add (differentiableAt_id.smul_const (ev n i))
  exact (h1.comp t h2).differentiableWithinAt

private theorem deriv_slice (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : Fin n → ℂ}
    (hz : z ∈ U) (i : Fin n) :
    deriv (fun t : ℂ => f (z + t • ev n i)) 0 = fderiv ℂ f z (ev n i) := by
  have h1 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • ev n i) := by
    rw [zero_smul, add_zero]
    exact (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℂ => z + t • ev n i) (ev n i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (ev n i)).const_add z
  exact (h1.comp_hasDerivAt (0 : ℂ) h2).deriv

variable [CompleteSpace E] in
private theorem fderiv_apply_ev_eq_circleIntegral (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z₀ z : Fin n → ℂ} {R r : ℝ} (hr0 : 0 < r) (hRU : ball z₀ R ⊆ U) (hrR : 2 * r ≤ R)
    (hz : z ∈ ball z₀ r) (i : Fin n) :
    fderiv ℂ f z (ev n i) =
      (2 * Real.pi * I)⁻¹ • ∮ ζ in C(0, r), (1 / (ζ - 0) ^ 2) • f (z + ζ • ev n i) := by
  have hmaps : ∀ t ∈ closedBall (0 : ℂ) r, z + t • ev n i ∈ U := fun t ht =>
    hRU (add_smul_ev_mem_ball hrR hz (by simpa [mem_closedBall, dist_zero_right] using ht) i)
  have hzU : z ∈ U := by
    have := hmaps 0 (mem_closedBall_self hr0.le)
    rwa [zero_smul, add_zero] at this
  have key := (differentiableOn_slice hU hf i hmaps).deriv_eq_smul_circleIntegral hr0
  rw [deriv_slice hU hf hzU i] at key
  rw [key, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

variable [CompleteSpace E] in
private theorem continuousOn_fderiv_apply_ev (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (i : Fin n) : ContinuousOn (fun z => fderiv ℂ f z (ev n i)) U := by
  intro z₀ hz₀
  apply ContinuousAt.continuousWithinAt
  obtain ⟨R, hR0, hRU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set r : ℝ := R / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hrR : 2 * r ≤ R := by rw [hr]; linarith
  have hF : Continuous (fun p : ↥(ball z₀ r) × ℝ => deriv (circleMap 0 r) p.2 •
      ((1 / (circleMap 0 r p.2 - 0) ^ 2) •
        f ((p.1 : Fin n → ℂ) + circleMap 0 r p.2 • ev n i))) := by
    have h1 : Continuous (fun p : ↥(ball z₀ r) × ℝ => deriv (circleMap 0 r) p.2) := by
      simp_rw [deriv_circleMap]
      exact ((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const
    have h2 : Continuous (fun p : ↥(ball z₀ r) × ℝ => (1 / (circleMap 0 r p.2 - 0) ^ 2)) := by
      refine continuous_const.div
        ((((continuous_circleMap 0 r).comp continuous_snd).sub continuous_const).pow 2)
        (fun p => ?_)
      exact pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center hr0.ne'))
    have h3 : Continuous (fun p : ↥(ball z₀ r) × ℝ =>
        f ((p.1 : Fin n → ℂ) + circleMap 0 r p.2 • ev n i)) := by
      refine hf.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).add
          (((continuous_circleMap 0 r).comp continuous_snd).smul continuous_const)) (fun p => ?_)
      refine hRU (add_smul_ev_mem_ball hrR p.1.2 ?_ i)
      rw [norm_circleMap_zero]
      exact le_of_eq (abs_of_pos hr0)
    exact h1.smul (h2.smul h3)
  have hI : Continuous (fun x : ↥(ball z₀ r) => (2 * Real.pi * I)⁻¹ •
      ∮ ζ in C(0, r), (1 / (ζ - 0) ^ 2) • f ((x : Fin n → ℂ) + ζ • ev n i)) := by
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume)
      (f := fun (x : ↥(ball z₀ r)) (θ : ℝ) => deriv (circleMap 0 r) θ •
        ((1 / (circleMap 0 r θ - 0) ^ 2) • f ((x : Fin n → ℂ) + circleMap 0 r θ • ev n i)))
      hF 0 (2 * Real.pi)
    exact this.const_smul _
  have hcont : ContinuousOn (fun z : Fin n → ℂ => (2 * Real.pi * I)⁻¹ •
      ∮ ζ in C(0, r), (1 / (ζ - 0) ^ 2) • f (z + ζ • ev n i)) (ball z₀ r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hI
  have heq : EqOn (fun z => fderiv ℂ f z (ev n i)) (fun z : Fin n → ℂ => (2 * Real.pi * I)⁻¹ •
      ∮ ζ in C(0, r), (1 / (ζ - 0) ^ 2) • f (z + ζ • ev n i)) (ball z₀ r) :=
    fun z hz => fderiv_apply_ev_eq_circleIntegral hU hf hr0 hRU hrR hz i
  exact (hcont.congr heq).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr0))

private theorem fderiv_eq_sum (z : Fin n → ℂ) :
    fderiv ℂ f z = ∑ i, ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) E
      (ContinuousLinearMap.proj i) (fderiv ℂ f z (ev n i)) := by
  ext v
  rw [sum_apply]
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ContinuousLinearMap.smulRight_apply, map_smul, ev]

variable [CompleteSpace E] in

theorem contDiffOn_one_of_differentiableOn_pi (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ 1 f U := by
  have hcont : ContinuousOn (fderiv ℂ f) U := by
    have h : ContinuousOn (fun z => ∑ i, ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) E
        (ContinuousLinearMap.proj i) (fderiv ℂ f z (ev n i))) U :=
      continuousOn_finsetSum _ fun i _ =>
        (ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) E
          (ContinuousLinearMap.proj i)).continuous.comp_continuousOn
          (continuousOn_fderiv_apply_ev hU hf i)
    exact h.congr fun z _ => fderiv_eq_sum z
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨hf, fun h => absurd h (by simp), contDiffOn_zero.mpr hcont⟩

variable [CompleteSpace E] in
private theorem differentiableOn_fderiv_apply (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (v : Fin n → ℂ) : DifferentiableOn ℂ (fun z => fderiv ℂ f z v) U := by
  intro z₀ hz₀
  have hC1 : ContDiffOn ℂ 1 f U := contDiffOn_one_of_differentiableOn_pi hU hf
  have hDc : ContinuousOn (fun z => fderiv ℂ f z) U :=
    hC1.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ > 0, closedBall z₀ ρ ⊆ U :=
    nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  set r : ℝ := ρ / 3 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  set R : ℝ := r / (‖v‖ + 1) with hR
  have hv0 : 0 < ‖v‖ + 1 := by positivity
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRv : R * ‖v‖ ≤ r := by
    rw [hR, div_mul_eq_mul_div, div_le_iff₀ hv0]; nlinarith [norm_nonneg v]
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn (hDc.mono hρU)
  have hmem : ∀ z ∈ ball z₀ r, ∀ w : ℂ, ‖w‖ ≤ 2 * R → z + w • v ∈ closedBall z₀ ρ := by
    intro z hz w hw
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z + w • v - z₀‖ = ‖(z - z₀) + w • v‖ := by congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖w • v‖ := norm_add_le _ _
      _ ≤ r + 2 * R * ‖v‖ := by rw [norm_smul]; gcongr
      _ ≤ r + 2 * r := by nlinarith
      _ = ρ := by rw [hr]; ring
  have hmemU : ∀ z ∈ ball z₀ r, ∀ w : ℂ, ‖w‖ ≤ 2 * R → z + w • v ∈ U :=
    fun z hz w hw => hρU (hmem z hz w hw)
  have hdiffAt : ∀ z ∈ ball z₀ r, ∀ w : ℂ, ‖w‖ ≤ 2 * R →
      HasFDerivAt f (fderiv ℂ f (z + w • v)) (z + w • v) :=
    fun z hz w hw => (hf.differentiableAt (hU.mem_nhds (hmemU z hz w hw))).hasFDerivAt
  have hslice : ∀ z ∈ ball z₀ r, fderiv ℂ f z v = (2 * π * Complex.I : ℂ)⁻¹ •
      ∮ w in C(0, R), (1 / (w - 0)) ^ 1 • (w - 0)⁻¹ • f (z + w • v) := by
    intro z hz
    set φ : ℂ → E := fun w => f (z + w • v) with hφ
    have hline : ∀ w : ℂ, HasDerivAt (fun w : ℂ => z + w • v) v w := fun w => by
      simpa using ((hasDerivAt_id w).smul_const v).const_add z
    have hφd : DifferentiableOn ℂ φ (closedBall (0 : ℂ) R) := by
      intro w hw
      have hw' : ‖w‖ ≤ 2 * R := by rw [mem_closedBall, dist_zero_right] at hw; linarith
      exact ((hdiffAt z hz w hw').comp_hasDerivAt w
        (hline w)).differentiableAt.differentiableWithinAt
    have hps := hφd.hasFPowerSeriesOnBall (R := ⟨R, hR0.le⟩) (by exact_mod_cast hR0)
    have h1 : deriv φ 0 = cauchyPowerSeries φ 0 R 1 (fun _ => 1) := hps.hasFPowerSeriesAt.deriv
    have h2 : deriv φ 0 = fderiv ℂ f z v := by
      have h0 : HasFDerivAt f (fderiv ℂ f (z + (0 : ℂ) • v)) (z + (0 : ℂ) • v) :=
        hdiffAt z hz 0 (by rw [norm_zero]; positivity)
      have := (h0.comp_hasDerivAt (0 : ℂ) (hline 0)).deriv
      simp only [zero_smul, add_zero] at this
      exact this
    rw [← h2, h1, cauchyPowerSeries_apply]
  set K : ℝ → ℂ := fun θ => deriv (circleMap 0 R) θ *
    ((1 / (circleMap 0 R θ - 0)) ^ 1 * (circleMap 0 R θ - 0)⁻¹) with hK
  set F : (Fin n → ℂ) → ℝ → E := fun z θ => K θ • f (z + circleMap 0 R θ • v) with hF
  set F' : (Fin n → ℂ) → ℝ → ((Fin n → ℂ) →L[ℂ] E) :=
    fun z θ => K θ • fderiv ℂ f (z + circleMap 0 R θ • v) with hF'
  have hne : ∀ θ : ℝ, circleMap 0 R θ - 0 ≠ 0 := fun θ => by
    rw [sub_zero]; exact circleMap_ne_center hR0.ne'
  have hKc : Continuous K := by
    rw [hK]
    have hd : Continuous fun θ : ℝ => deriv (circleMap 0 R) θ := by
      have : (fun θ : ℝ => deriv (circleMap 0 R) θ) = fun θ => circleMap 0 R θ * Complex.I :=
        funext (deriv_circleMap 0 R)
      rw [this]; exact (continuous_circleMap 0 R).mul continuous_const
    exact hd.mul
      (((continuous_const.div ((continuous_circleMap 0 R).sub continuous_const) hne).pow 1).mul
        (((continuous_circleMap 0 R).sub continuous_const).inv₀ hne))
  have hKn : ∀ θ, ‖K θ‖ = R⁻¹ := by
    intro θ
    rw [hK]
    simp only [norm_mul, deriv_circleMap, Complex.norm_I, mul_one, sub_zero, norm_pow, norm_div,
      norm_one, norm_inv, norm_circleMap_zero, abs_of_pos hR0]
    field_simp
  have hcR : ∀ θ : ℝ, ‖circleMap 0 R θ‖ ≤ 2 * R := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hR0]; linarith
  have hcirc : ∀ z, (∮ w in C(0, R), (1 / (w - 0)) ^ 1 • (w - 0)⁻¹ • f (z + w • v)) =
      ∫ θ in Ioc 0 (2 * π), F z θ := by
    intro z
    rw [circleIntegral, intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    simp only [hF, hK, smul_smul]
  have hFc : ∀ z ∈ ball z₀ r, Continuous (F z) := by
    intro z hz
    rw [hF]
    refine hKc.smul ?_
    exact hf.continuousOn.comp_continuous
      (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
      fun θ => hmemU z hz _ (hcR θ)
  have hF'c : Continuous (F' z₀) := by
    rw [hF']
    refine hKc.smul ?_
    exact hDc.comp_continuous
      (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
      fun θ => hmemU z₀ (mem_ball_self hr0) _ (hcR θ)
  have hG : HasFDerivAt (fun z => ∫ θ in Ioc 0 (2 * π), F z θ)
      (∫ θ in Ioc 0 (2 * π), F' z₀ θ) z₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Ioc 0 (2 * π))) (s := ball z₀ r)
      (bound := fun _ => R⁻¹ * M) (ball_mem_nhds z₀ hr0) ?_ ?_ ?_ ?_ ?_ ?_
    · exact eventually_of_mem (ball_mem_nhds z₀ hr0) fun z hz =>
        (hFc z hz).aestronglyMeasurable
    · exact (hFc z₀ (mem_ball_self hr0)).integrableOn_Ioc
    · exact hF'c.aestronglyMeasurable
    · refine ae_of_all _ fun θ z hz => ?_
      rw [hF', norm_smul, hKn θ]
      exact mul_le_mul_of_nonneg_left (hM _ (hmem z hz _ (hcR θ))) (by positivity)
    · exact continuous_const.integrableOn_Ioc
    · refine ae_of_all _ fun θ z hz => ?_
      have h1 := hdiffAt z hz (circleMap 0 R θ) (hcR θ)
      have h2 : HasFDerivAt (fun z : Fin n → ℂ => f (z + circleMap 0 R θ • v))
          (fderiv ℂ f (z + circleMap 0 R θ • v)) z := by
        have := h1.comp z ((hasFDerivAt_id z).add_const (circleMap 0 R θ • v))
        rwa [ContinuousLinearMap.comp_id] at this
      have h3 := h2.const_smul (K θ)
      simp only [hF, hF']
      exact h3
  have hev : ∀ᶠ z in 𝓝 z₀,
      fderiv ℂ f z v = (2 * π * Complex.I : ℂ)⁻¹ • ∫ θ in Ioc 0 (2 * π), F z θ :=
    eventually_of_mem (ball_mem_nhds z₀ hr0) fun z hz => by rw [hslice z hz, hcirc]
  exact ((hG.differentiableAt.const_smul ((2 * π * Complex.I : ℂ)⁻¹)).congr_of_eventuallyEq
    hev).differentiableWithinAt

variable [CompleteSpace E] in
private theorem differentiableOn_fderiv (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z => fderiv ℂ f z) U := by
  classical
  set Φ := ContinuousLinearEquiv.piRing (𝕜 := ℂ) (E := E) (Fin n) with hΦ
  have hcomp : (fun z => fderiv ℂ f z) =
      fun z => Φ.symm (fun i => fderiv ℂ f z (Pi.single i 1)) := by
    funext z
    apply Φ.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    rfl
  rw [hcomp]
  exact Φ.symm.differentiable.comp_differentiableOn
    (differentiableOn_pi.2 fun i => differentiableOn_fderiv_apply hU hf _)

variable [CompleteSpace E] in

theorem contDiffOn_infty_of_differentiableOn_pi (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ∞ f U := by
  suffices h : ∀ (m : ℕ) (E' : Type _) [NormedAddCommGroup E'] [NormedSpace ℂ E']
      [CompleteSpace E'] (g : (Fin n → ℂ) → E'), DifferentiableOn ℂ g U → ContDiffOn ℂ m g U by
    exact contDiffOn_infty.2 fun m => h m E f hf
  intro m
  induction m with
  | zero =>
    intro E' _ _ _ g hg
    exact contDiffOn_zero.2 hg.continuousOn
  | succ m ih =>
    intro E' _ _ _ g hg
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hg, by simp, ih _ (fun y => fderiv ℂ g y) (differentiableOn_fderiv hU hg)⟩

end HolomorphicRegularity

private lemma holomorphic_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {s : Set E} {f : E → F} (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hU : IsOpen (e.symm ⁻¹' s) := hs.preimage e.symm.continuous
  have hg : DifferentiableOn ℂ (f ∘ e.symm) (e.symm ⁻¹' s) :=
    hf.comp e.symm.differentiableOn fun _ hz => hz
  have h := (HolomorphicRegularity.contDiffOn_infty_of_differentiableOn_pi hU hg).comp_continuousLinearMap
    (e : E →L[ℂ] _)
  have hfun : (f ∘ e.symm) ∘ (e : E →L[ℂ] _) = f := by
    funext z; simp
  have hset : (e : E →L[ℂ] _) ⁻¹' (e.symm ⁻¹' s) = s := by
    ext z; simp
  rwa [hfun, hset] at h

private lemma holomorphic_fderiv_differentiableOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U :=
  ((contDiffOn_infty.mp (holomorphic_contDiffOn hU hf) 2).fderiv_of_isOpen hU
    (show (1 : ℕ∞ω) + 1 ≤ (2 : ℕ∞ω) by norm_num)).differentiableOn_one

private lemma ComplementAutomorphism.uniform_linearization (e : ComplementAutomorphism)
    {K : Set (Point 2)} (hK : IsCompact K) (hKM : K ⊆ hyperplaneComplement)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ y, dist y x < r →
      ‖e.toFun y - e.toFun x - fderiv ℂ e.toFun x (y - x)‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨ρ, hρ, hT⟩ := hK.exists_cthickening_subset_open isOpen_hyperplaneComplement hKM
  have hd := (holomorphic_fderiv_differentiableOn isOpen_hyperplaneComplement e.diff).continuousOn
  obtain ⟨s, hs, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.cthickening.uniformContinuousOn_of_continuous (hd.mono hT)) ε hε
  refine ⟨min s ρ, lt_min hs hρ, fun x hx y hy => ?_⟩
  let L := fderiv ℂ e.toFun x
  let g (z : Point 2) := e.toFun z - L z
  have hball : ball x (min s ρ) ⊆ cthickening ρ K := fun z hz =>
    mem_cthickening_of_dist_le z x ρ K hx (hz.le.trans (min_le_right _ _))
  have hg (z : Point 2) (hz : z ∈ ball x (min s ρ)) :
      HasFDerivAt g (fderiv ℂ e.toFun z - L) z :=
    ((e.diff z (hT (hball hz))).differentiableAt
      (isOpen_hyperplaneComplement.mem_nhds (hT (hball hz)))).hasFDerivAt.sub
        L.hasFDerivAt
  have hbound (z : Point 2) (hz : z ∈ ball x (min s ρ)) :
      ‖fderiv ℂ g z‖ ≤ ε := by
    rw [(hg z hz).fderiv]
    have hz' : dist z x < s := (show dist z x < min s ρ from hz).trans_le (min_le_left _ _)
    have hx' : x ∈ cthickening ρ K :=
      mem_cthickening_of_dist_le x x ρ K hx (by simpa only [dist_self] using hρ.le)
    have hb := (hclose z (hball hz) x hx' hz').le
    rwa [dist_eq_norm] at hb
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (f := g)
    (fun z hz => (hg z hz).differentiableAt) hbound (convex_ball _ _)
    (mem_ball_self (lt_min hs hρ)) (show y ∈ ball x (min s ρ) from hy)
  convert hb using 1
  congr 1
  simp only [g, map_sub]
  abel

private lemma HasAutomorphismEulerApproximation.conjugate {V : Point 2 → Point 2}
    (hV : HasAutomorphismEulerApproximation V) (hVc : ContinuousOn V hyperplaneComplement)
    (e : ComplementAutomorphism) :
    HasAutomorphismEulerApproximation
      (fun x => fderiv ℂ e.toFun (e.invFun x) (V (e.invFun x))) := by
  intro K hK hKM η hη
  let J := e.invFun '' K
  have hJ : IsCompact J := hK.image_of_continuousOn (e.inv_diff.continuousOn.mono hKM)
  have hJM : J ⊆ hyperplaneComplement := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.inv_mem (hKM hx)
  obtain ⟨B₀, hB⟩ := hJ.exists_bound_of_continuousOn (hVc.mono hJM)
  obtain ⟨C₀, hC⟩ := hJ.exists_bound_of_continuousOn
    ((holomorphic_fderiv_differentiableOn isOpen_hyperplaneComplement e.diff).continuousOn.mono hJM)
  let B := max B₀ 0 + 1
  let C := max C₀ 0 + 1
  have hBp : 0 < B := by dsimp [B]; positivity
  have hCp : 0 < C := by dsimp [C]; positivity
  let α := min 1 (η / (2 * C))
  let β := η / (2 * B)
  have hα : 0 < α := lt_min one_pos (by positivity)
  have hβ : 0 < β := by positivity
  obtain ⟨r, hr, hlin⟩ := e.uniform_linearization hJ hJM hβ
  obtain ⟨δ, hδ, hstep⟩ := hV J hJ hJM α hα
  refine ⟨min δ (r / B), lt_min hδ (div_pos hr hBp), fun t ht => ?_⟩
  obtain ⟨a, ha⟩ := hstep t ⟨ht.1, (lt_min_iff.mp ht.2).1⟩
  let eInv : ComplementAutomorphism :=
    ⟨e.invFun, e.toFun, e.inv_mem, e.map_mem, e.inv_diff, e.diff, e.right_inv, e.left_inv⟩
  refine ⟨e.comp (a.comp eInv), fun x hx => ?_⟩
  let z := e.invFun x
  let y := a.toFun z
  let L := fderiv ℂ e.toFun z
  have hzJ : z ∈ J := mem_image_of_mem _ hx
  have hstepNorm : ‖y - z - t • V z‖ ≤ α * t := by
    simpa only [dist_eq_norm, ← sub_sub] using ha z hzJ
  have hmove : ‖y - z‖ ≤ B * t := by
    calc
      ‖y - z‖ ≤ ‖y - z - t • V z‖ + ‖t • V z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y - z - t • V z) (t • V z)
      _ ≤ α * t + t * max B₀ 0 := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        exact add_le_add hstepNorm
          (mul_le_mul_of_nonneg_left ((hB z hzJ).trans (le_max_left _ _)) ht.1.le)
      _ ≤ B * t := by
        have hα₁ : α ≤ 1 := min_le_left _ _
        dsimp [B]
        nlinarith [mul_le_mul_of_nonneg_right hα₁ ht.1.le]
  have hyr : dist y z < r := by
    rw [dist_eq_norm]
    exact hmove.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hBp).mp (lt_min_iff.mp ht.2).2)
  have h1 : ‖e.toFun y - e.toFun z - L (y - z)‖ ≤ η / 2 * t :=
    (hlin z hzJ y hyr).trans (by
      calc
        β * ‖y - z‖ ≤ β * (B * t) := mul_le_mul_of_nonneg_left hmove hβ.le
        _ = _ := by dsimp [β]; field_simp)
  have h2 : ‖L (y - z - t • V z)‖ ≤ η / 2 * t := by
    have hL : ‖L‖ ≤ C := (hC z hzJ).trans (by dsimp [C]; linarith [le_max_left C₀ 0])
    calc
      ‖L (y - z - t • V z)‖ ≤ ‖L‖ * ‖y - z - t • V z‖ := L.le_opNorm _
      _ ≤ C * (α * t) := mul_le_mul hL hstepNorm (norm_nonneg _) hCp.le
      _ ≤ C * ((η / (2 * C)) * t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.1.le) hCp.le
      _ = _ := by field_simp
  change dist (e.toFun y) (x + t • L (V z)) ≤ η * t
  rw [← e.right_inv (hKM hx), dist_eq_norm]
  change ‖e.toFun y - (e.toFun z + t • L (V z))‖ ≤ η * t
  have heq : e.toFun y - (e.toFun z + t • L (V z)) =
      (e.toFun y - e.toFun z - L (y - z)) + L (y - z - t • V z) := by
    rw [map_sub L (y - z), ContinuousLinearMap.map_smul_of_tower]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma fderiv_prod_apply_time {G : ℂ × Point 2 → Point 2} {t : ℂ} {x : Point 2}
    (hG : DifferentiableAt ℂ G (t, x)) :
    fderiv ℂ G (t, x) (1, 0) = deriv (fun u : ℂ => G (u, x)) t := by
  exact (hG.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv.symm

private lemma fderiv_prod_apply_space {G : ℂ × Point 2 → Point 2} {t : ℂ} {x : Point 2}
    (hG : DifferentiableAt ℂ G (t, x)) (v : Point 2) :
    fderiv ℂ G (t, x) (0, v) = fderiv ℂ (fun y => G (t, y)) x v := by
  have hd := hG.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  exact (congrArg (fun L : Point 2 →L[ℂ] Point 2 => L v) hd.fderiv).symm

private def ComplementFlow.joint {V : Point 2 → Point 2} (F : ComplementFlow V)
    (q : ℂ × Point 2) : Point 2 := (F.atTime q.1).toFun q.2

private def ComplementFlow.backward {V : Point 2 → Point 2} (F : ComplementFlow V)
    (q : ℂ × Point 2) : Point 2 := F.joint (-q.1, q.2)

private lemma ComplementFlow.differentiableOn_backward {V : Point 2 → Point 2}
    (F : ComplementFlow V) :
    DifferentiableOn ℂ F.backward (univ ×ˢ hyperplaneComplement) :=
  F.differentiable.comp (differentiable_fst.neg.prodMk differentiable_snd).differentiableOn
    (fun _ hq => ⟨mem_univ _, hq.2⟩)

private lemma ComplementFlow.backward_fderiv_at_zero {V : Point 2 → Point 2}
    (F : ComplementFlow V) {x : Point 2} (hx : x ∈ hyperplaneComplement) (s : ℂ) (v : Point 2) :
    fderiv ℂ F.backward (0, x) (s, v) = -(s • V x) + v := by
  have hM : IsOpen ((univ : Set ℂ) ×ˢ hyperplaneComplement) :=
    isOpen_univ.prod isOpen_hyperplaneComplement
  have hG := (F.differentiableOn_backward (0, x) ⟨mem_univ _, hx⟩).differentiableAt
    (hM.mem_nhds ⟨mem_univ _, hx⟩)
  have ht : HasDerivAt (fun u : ℂ => F.backward (u, x)) (-V x) 0 := by
    have hneg : HasDerivAt (fun u : ℂ => -u) (-1) 0 := (hasDerivAt_id _).neg
    simpa [ComplementFlow.backward, ComplementFlow.joint, F.zero_apply hx, id_eq] using!
      ((F.hasDerivAt (-0) hx).scomp 0 hneg)
  have he : (fun y => F.backward (0, y)) =ᶠ[𝓝 x] id :=
    by
      filter_upwards [isOpen_hyperplaneComplement.mem_nhds hx] with y hy
      simpa [ComplementFlow.backward, ComplementFlow.joint] using F.zero_apply hy
  have hs := fderiv_prod_apply_time hG
  have hv := fderiv_prod_apply_space hG v
  rw [ht.deriv] at hs
  rw [he.fderiv_eq, fderiv_id] at hv
  change _ = v at hv
  rw [show (s, v) = s • ((1 : ℂ), (0 : Point 2)) + (0, v) by simp,
    map_add, map_smul, hs, hv, smul_neg]

private lemma ComplementFlow.differentiableOn_velocity {V : Point 2 → Point 2}
    (F : ComplementFlow V) : DifferentiableOn ℂ V hyperplaneComplement := by
  have hM : IsOpen ((univ : Set ℂ) ×ˢ hyperplaneComplement) :=
    isOpen_univ.prod isOpen_hyperplaneComplement
  have hd := (holomorphic_fderiv_differentiableOn hM F.differentiableOn_backward).comp
    (((differentiable_const (0 : ℂ)).prodMk differentiable_id).differentiableOn :
      DifferentiableOn ℂ (fun x : Point 2 => ((0 : ℂ), x)) hyperplaneComplement)
    (fun _ hx => ⟨mem_univ _, hx⟩)
  refine ((hd.clm_apply (differentiableOn_const ((1 : ℂ), (0 : Point 2)))).neg).congr ?_
  intro x hx
  change V x = -fderiv ℂ F.backward (0, x) (1, 0)
  simp [F.backward_fderiv_at_zero hx]

private def ComplementFlow.pulledVelocity {V : Point 2 → Point 2} (F : ComplementFlow V)
    (W : Point 2 → Point 2) (q : ℂ × Point 2) : Point 2 :=
  fderiv ℂ F.backward (q.1, F.joint q) (0, W (F.joint q))

private lemma ComplementFlow.pulledVelocity_zero {V W : Point 2 → Point 2} (F : ComplementFlow V)
    {x : Point 2} (hx : x ∈ hyperplaneComplement) : F.pulledVelocity W (0, x) = W x := by
  have hz : F.joint (0, x) = x := F.zero_apply hx
  simp only [ComplementFlow.pulledVelocity, hz, F.backward_fderiv_at_zero hx, zero_smul,
    neg_zero, zero_add]

private lemma ComplementFlow.differentiableOn_pulledVelocity {V W : Point 2 → Point 2}
    (F : ComplementFlow V) (hW : DifferentiableOn ℂ W hyperplaneComplement) :
    DifferentiableOn ℂ (F.pulledVelocity W) (univ ×ˢ hyperplaneComplement) := by
  have hM : IsOpen ((univ : Set ℂ) ×ˢ hyperplaneComplement) :=
    isOpen_univ.prod isOpen_hyperplaneComplement
  have hF : DifferentiableOn ℂ F.joint (univ ×ˢ hyperplaneComplement) := F.differentiable
  have hmap : MapsTo F.joint (univ ×ˢ hyperplaneComplement) hyperplaneComplement :=
    fun q hq => (F.atTime q.1).map_mem hq.2
  exact ((holomorphic_fderiv_differentiableOn hM F.differentiableOn_backward).comp
    (differentiable_fst.differentiableOn.prodMk hF)
    (fun _ hq => ⟨mem_univ _, hmap hq⟩)).clm_apply
    ((differentiableOn_const (0 : ℂ)).prodMk (hW.comp hF hmap))

private lemma ComplementFlow.hasDerivAt_pulledVelocity_zero {V W : Point 2 → Point 2}
    (F : ComplementFlow V) (hW : DifferentiableOn ℂ W hyperplaneComplement)
    {x : Point 2} (hx : x ∈ hyperplaneComplement) :
    HasDerivAt (fun t : ℂ => F.pulledVelocity W (t, x))
      (VectorField.lieBracket ℂ V W x) 0 := by
  let H := F.backward
  let D := fderiv ℂ H
  have hM : IsOpen ((univ : Set ℂ) ×ˢ hyperplaneComplement) :=
    isOpen_univ.prod isOpen_hyperplaneComplement
  have hDx := (holomorphic_fderiv_differentiableOn hM F.differentiableOn_backward
    (0, x) ⟨mem_univ _, hx⟩).differentiableAt (hM.mem_nhds ⟨mem_univ _, hx⟩)
  have hH₂ : ContDiffAt ℂ 2 H (0, x) :=
    (contDiffOn_infty.mp (holomorphic_contDiffOn hM F.differentiableOn_backward) 2).contDiffAt
      (hM.mem_nhds ⟨mem_univ _, hx⟩)
  have hz : F.joint (0, x) = x := F.zero_apply hx
  have hv : HasDerivAt (fun t : ℂ => F.joint (t, x)) (V x) 0 := by
    exact (F.hasDerivAt 0 hx).congr_deriv (congrArg V hz)
  have hA : HasDerivAt (fun t : ℂ => D (t, F.joint (t, x)))
      (fderiv ℂ D (0, x) (1, V x)) 0 :=
    hDx.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id _).prodMk hv)
      (by simp only [hz])
  have hB : HasDerivAt (fun t : ℂ => (0, W (F.joint (t, x))))
      ((0 : ℂ), fderiv ℂ W x (V x)) 0 := by
    have hdW := (hW x hx).differentiableAt (isOpen_hyperplaneComplement.mem_nhds hx)
    exact (hasDerivAt_const _ _).prodMk (hdW.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hz.symm)

  have hmixed : fderiv ℂ D (0, x) (1, V x) (0, W x) = -(fderiv ℂ V x (W x)) := by
    rw [(hH₂.isSymmSndFDerivAt (by simp)).eq (1, V x) (0, W x)]
    have hslice := hDx.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (0 : ℂ) x)
    have hev := hslice.clm_apply (hasFDerivAt_const (1, V x) x)
    have heq : (fun y : Point 2 => D (0, y) (1, V x)) =ᶠ[𝓝 x] (fun y => -V y + V x) :=
      by
        filter_upwards [isOpen_hyperplaneComplement.mem_nhds hx] with y hy
        simp only [D, H, F.backward_fderiv_at_zero hy, one_smul]
    have hVx := (F.differentiableOn_velocity x hx).differentiableAt
      (isOpen_hyperplaneComplement.mem_nhds hx)
    have he := (hev.congr_of_eventuallyEq heq.symm).unique
      (hVx.hasFDerivAt.neg.add_const (V x))
    simpa using congrArg (fun L : Point 2 →L[ℂ] Point 2 => L (W x)) he
  have h := hA.clm_apply hB
  simpa only [ComplementFlow.pulledVelocity, hz, hmixed, D, H, F.backward_fderiv_at_zero hx,
    zero_smul, neg_zero, zero_add, VectorField.lieBracket_eq, sub_eq_add_neg, add_comm] using h

private def ComplementFlow.rescale {V : Point 2 → Point 2} (F : ComplementFlow V) (c : ℂ) :
    ComplementFlow (c • V) where
  atTime := fun t => F.atTime (c * t)
  zero_apply := by simpa only [mul_zero] using F.zero_apply
  add_apply := fun s t => by simpa only [mul_add] using F.add_apply (c * s) (c * t)
  differentiable := F.differentiable.comp
    ((differentiable_fst.const_mul c).prodMk differentiable_snd).differentiableOn
    (fun _ hq => ⟨mem_univ _, hq.2⟩)
  hasDerivAt := fun t {x} hx => by
    have hct : HasDerivAt (fun s : ℂ => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact (F.hasDerivAt (c * t) hx).scomp t hct

private def ComplementFlow.reverseTimeAutomorphism {V : Point 2 → Point 2}
    (F : ComplementFlow V) (t : ℂ) : ComplementAutomorphism where
  toFun := (F.atTime (-t)).toFun
  invFun := (F.atTime t).toFun
  map_mem := (F.atTime (-t)).map_mem
  inv_mem := (F.atTime t).map_mem
  diff := (F.atTime (-t)).diff
  inv_diff := (F.atTime t).diff
  left_inv := fun x hx => by
    have h := F.add_apply t (-t) hx
    rw [add_neg_cancel] at h
    exact h.symm.trans (F.zero_apply hx)
  right_inv := fun x hx => by
    have h := F.add_apply (-t) t hx
    rw [neg_add_cancel] at h
    exact h.symm.trans (F.zero_apply hx)

private lemma ComplementFlow.euler_pulledVelocity {V W : Point 2 → Point 2}
    (F : ComplementFlow V) (hW : HasAutomorphismEulerApproximation W)
    (hWd : DifferentiableOn ℂ W hyperplaneComplement) (t : ℂ) :
    HasAutomorphismEulerApproximation (fun x => F.pulledVelocity W (t, x)) := by
  apply (hW.conjugate hWd.continuousOn (F.reverseTimeAutomorphism t)).congr
  intro x hx
  let y := F.joint (t, x)
  have hyM : y ∈ hyperplaneComplement := (F.atTime t).map_mem hx
  have hd := (F.differentiableOn_backward (t, y) ⟨mem_univ _, hyM⟩).differentiableAt
    ((isOpen_univ.prod isOpen_hyperplaneComplement).mem_nhds ⟨mem_univ _, hyM⟩)
  exact (fderiv_prod_apply_space hd (W y)).symm

private lemma ComplementFlow.euler_lieBracket {V W : Point 2 → Point 2}
    (F : ComplementFlow V) (hWd : DifferentiableOn ℂ W hyperplaneComplement)
    (hW : HasAutomorphismEulerApproximation W) (hWneg : HasAutomorphismEulerApproximation (-W)) :
    HasAutomorphismEulerApproximation (VectorField.lieBracket ℂ V W) := by
  apply HasAutomorphismEulerApproximation.of_approx
  intro K hK hKM η hη
  let Q := F.pulledVelocity W
  let A (t : ℝ) (x : Point 2) := Q ((t : ℂ), x)
  let D (t : ℝ) (x : Point 2) := fderiv ℂ Q ((t : ℂ), x) (1, 0)
  have hM : IsOpen ((univ : Set ℂ) ×ˢ hyperplaneComplement) :=
    isOpen_univ.prod isOpen_hyperplaneComplement
  have hQ : DifferentiableOn ℂ Q (univ ×ˢ hyperplaneComplement) :=
    F.differentiableOn_pulledVelocity hWd
  have hC : Continuous (fun q : ℝ × Point 2 => ((q.1 : ℂ), q.2)) :=
    (Complex.ofRealCLM.continuous.comp continuous_fst).prodMk continuous_snd
  have hD : ContinuousOn (Function.uncurry D) (Icc (0 : ℝ) 1 ×ˢ K) :=
    ((holomorphic_fderiv_differentiableOn hM hQ).continuousOn.clm_apply
      continuousOn_const).comp hC.continuousOn (fun _ hq => ⟨mem_univ _, hKM hq.2⟩)
  have htDeriv (t : ℂ) {x : Point 2} (hx : x ∈ hyperplaneComplement) :
      HasDerivAt (fun s : ℂ => Q (s, x)) (fderiv ℂ Q (t, x) (1, 0)) t := by
    have hd : DifferentiableAt ℂ Q (t, x) :=
      (hQ (t, x) ⟨mem_univ _, hx⟩).differentiableAt (hM.mem_nhds ⟨mem_univ _, hx⟩)
    exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      HasDerivWithinAt (fun s => A s x) (D t x) (Icc 0 1) t :=
    fun t _ x hx => (OMA.Mo332892.HasDerivAt.real_time_of_complex (htDeriv (t : ℂ) (hKM hx))).hasDerivWithinAt
  obtain ⟨δ, hδ, hb⟩ := uniform_euler_defect hK A D hD hi hη
  let t := min δ 1 / 2
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have ht : 0 < t := half_pos hmin
  have hhalf : t < min δ 1 := half_lt_self hmin
  have htδ : t < δ := hhalf.trans_le (min_le_left _ _)
  have ht1 : t ≤ 1 := hhalf.le.trans (min_le_right _ _)
  let U : Point 2 → Point 2 := (t⁻¹ : ℝ) • ((fun x => Q ((t : ℂ), x)) + (-W))
  have hQt : DifferentiableOn ℂ (fun x => Q ((t : ℂ), x)) hyperplaneComplement :=
    hQ.comp ((differentiable_const (t : ℂ)).prodMk differentiable_id).differentiableOn
      (fun _ hx => ⟨mem_univ _, hx⟩)
  refine ⟨U, ((F.euler_pulledVelocity hW hWd (t : ℂ)).add hWneg
    hQt.continuousOn hWd.continuousOn.neg).pos_smul (inv_pos.mpr ht), fun x hx => ?_⟩
  have hD₀ : D 0 x = VectorField.lieBracket ℂ V W x := by
    simpa [D, Q] using (htDeriv 0 (hKM hx)).unique (F.hasDerivAt_pulledVelocity_zero hWd (hKM hx))
  have hA₀ : A 0 x = W x := by simpa [A, Q] using F.pulledVelocity_zero (W := W) (hKM hx)
  have he := hb 0 t ⟨le_rfl, zero_le_one⟩ ⟨ht.le, ht1⟩ (by simpa using htδ) x hx
  rw [hA₀, hD₀, sub_zero, dist_comm, dist_eq_norm] at he
  have heq : U x - VectorField.lieBracket ℂ V W x =
      t⁻¹ • (A t x - (W x + t • VectorField.lieBracket ℂ V W x)) := by
    change t⁻¹ • (A t x + -W x) - _ = _
    rw [← sub_eq_add_neg, sub_add_eq_sub_sub, smul_sub (t⁻¹) (A t x - W x),
      smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ht.le)).trans_eq (by field_simp)

private lemma ComplementFlow.euler_lieBracket_smul {V W : Point 2 → Point 2}
    (F : ComplementFlow V) (hWd : DifferentiableOn ℂ W hyperplaneComplement)
    (hW : ∀ c : ℂ, HasAutomorphismEulerApproximation (c • W)) (c : ℂ) :
    HasAutomorphismEulerApproximation (c • VectorField.lieBracket ℂ V W) := by
  have hcd : DifferentiableOn ℂ (c • W) hyperplaneComplement := hWd.const_smul c
  have hn : HasAutomorphismEulerApproximation (-(c • W)) := by simpa using hW (-c)
  apply (F.euler_lieBracket hcd (hW c) hn).congr
  intro x hx
  exact VectorField.lieBracket_const_smul_right
    ((hWd x hx).differentiableAt (isOpen_hyperplaneComplement.mem_nhds hx))

private lemma InCompleteFlowLieAlgebra.euler {V : Point 2 → Point 2}
    (hV : InCompleteFlowLieAlgebra V) :
    DifferentiableOn ℂ V hyperplaneComplement ∧
      ∀ c : ℂ, HasAutomorphismEulerApproximation (c • V) := by
  induction hV with
  | ofFlow F =>
    exact ⟨F.differentiableOn_velocity, fun c => (F.rescale c).hasAutomorphismEulerApproximation⟩
  | congr _ heq ih =>
    exact ⟨ih.1.congr (fun _ hx => (heq hx).symm), fun c =>
      (ih.2 c).congr (fun _ hx => congrArg (c • ·) (heq hx))⟩
  | add _ _ ihV ihW =>
    refine ⟨ihV.1.add ihW.1, fun c => ?_⟩
    simpa only [smul_add] using (ihV.2 c).add (ihW.2 c)
      (ihV.1.const_smul c).continuousOn (ihW.1.const_smul c).continuousOn
  | smul d _ ih =>
    exact ⟨ih.1.const_smul d, fun c => by simpa only [smul_smul] using ih.2 (c * d)⟩
  | bracket F _ ih =>
    refine ⟨?_, F.euler_lieBracket_smul ih.1 ih.2⟩
    have hV := F.differentiableOn_velocity
    simp only [VectorField.lieBracket_eq]
    exact ((holomorphic_fderiv_differentiableOn isOpen_hyperplaneComplement ih.1).clm_apply hV).sub
      ((holomorphic_fderiv_differentiableOn isOpen_hyperplaneComplement hV).clm_apply ih.1)

private theorem laurentPolynomial_hasAutomorphismEulerApproximation (S : Finset (ℤ × ℕ))
    (a b : ℤ × ℕ → ℂ) :
    HasAutomorphismEulerApproximation (∑ p ∈ S, (a p • horizontalLaurentMonomial p.1 p.2 +
      b p • verticalLaurentMonomial p.1 p.2)) := by
  simpa only [one_smul] using (laurentPolynomial_mem_completeFlowLieAlgebra S a b).euler.2 1

private lemma exists_uniform_mesh_lt {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, 0 < N ∧ 1 / (N : ℝ) < r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  have hN' : (0 : ℝ) < N := (div_pos one_pos hr).trans hN
  exact ⟨N, by exact_mod_cast hN', (div_lt_comm₀ hN' hr).mpr hN⟩

private theorem exists_complementAutomorphism_approx_isotopy_of_uniform_steps
    {K : Set (Point 2)} (hK : IsCompact K)
    (F V : ℝ → Point 2 → Point 2) (hstart : EqOn (F 0) id K)
    {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ y, dist y (F t x) < ρ →
      ‖V t y - V t (F t x)‖ ≤ L * dist y (F t x))
    (hW : ContinuousOn (Function.uncurry fun t x => V t (F t x)) (Icc (0 : ℝ) 1 ×ˢ K))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      HasDerivWithinAt (fun s => F s x) (V t (F t x)) (Icc 0 1) t)
    (hstep : ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ h ∈ Ioo (0 : ℝ) δ,
      ∃ e : ComplementAutomorphism, ∀ x ∈ K, ∀ y, dist y (F t x) < ρ →
        dist (e.toFun y) (y + h • V t y) ≤ η * h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ComplementAutomorphism, ∀ x ∈ K, dist (e.toFun x) (F 1 x) < ε := by
  let η := min ρ ε / (4 * Real.exp L)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, heuler⟩ := uniform_euler_defect hK F (fun t x => V t (F t x)) hW hderiv hη
  obtain ⟨σ, hσ, hauto⟩ := hstep η hη
  obtain ⟨N, hN, hsmall⟩ := exists_uniform_mesh_lt (lt_min hδ hσ)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let t (k : ℕ) : ℝ := k / (N : ℝ)
  have ht (k : ℕ) (hk : k ≤ N) : t k ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [t]; positivity, (div_le_one hN').mpr (by exact_mod_cast hk)⟩
  have hdiff (k : ℕ) : t (k + 1) - t k = 1 / (N : ℝ) := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have hηeq : η * (1 / (N : ℝ)) = min ρ ε / (4 * Real.exp L * N) := by
    dsimp only [η]
    rw [div_mul_div_comm, mul_one]
  have ha (k : ℕ) (hk : k < N) : ∃ e : ComplementAutomorphism,
      ∀ x ∈ K, ∀ y, dist y (F (t k) x) < ρ →
      dist (e.toFun y) (y + (1 / (N : ℝ)) • V (t k) y) ≤ η * (1 / (N : ℝ)) :=
    hauto (t k) (ht k hk.le) _ ⟨div_pos one_pos hN', (lt_min_iff.mp hsmall).2⟩
  choose A hA using ha
  let B (k : ℕ) : ComplementAutomorphism := if hk : k < N then A k hk else ComplementAutomorphism.identity
  have hstart' : EqOn (fun x => F (t 0) x) id K := by simpa [t] using hstart
  obtain ⟨e, he⟩ := exists_complementAutomorphism_of_euler_steps hL hρ hε
    (fun k => F (t k)) hstart' hN (fun k => V (t k)) B
    (fun k hk => hLip (t k) (ht k hk.le)) (fun k hk x hx => by
      have hk' : k + 1 ≤ N := hk
      have hmon : t k ≤ t (k + 1) := sub_nonneg.mp (by rw [hdiff]; positivity)
      have hb := heuler (t k) (t (k + 1)) (ht k hk.le) ⟨hmon, (ht _ hk').2⟩
        (by rw [hdiff]; exact (lt_min_iff.mp hsmall).1) x hx
      rw [hdiff, hηeq] at hb
      exact hb) (fun k hk x hx y hy => by
      simpa only [B, dif_pos hk, hηeq] using hA k hk x hx y hy)
  have htN : t N = 1 := div_self hN'.ne'
  exact ⟨e, fun x hx => by simpa only [htN] using he x hx⟩

private def isotopyTube (F : ℝ → Point 2 → Point 2) (K : Set (Point 2)) (r : ℝ) :
    Set (ℝ × Point 2) :=
  {p | p.1 ∈ Icc 0 1 ∧ ∃ x ∈ K, dist p.2 (F p.1 x) ≤ r}

private lemma isCompact_isotopyTube {K : Set (Point 2)} (hK : IsCompact K)
    {F : ℝ → Point 2 → Point 2}
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ K)) (r : ℝ) :
    IsCompact (isotopyTube F K r) := by
  let J := Icc (0 : ℝ) 1 ×ˢ K ×ˢ closedBall (0 : Point 2) r
  let G (q : ℝ × (Point 2 × Point 2)) : ℝ × Point 2 :=
    (q.1, F q.1 q.2.1 + q.2.2)
  have hcomp : IsCompact J := isCompact_Icc.prod (hK.prod (isCompact_closedBall _ _))
  have hproj : Continuous (fun q : ℝ × (Point 2 × Point 2) => (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hGc : ContinuousOn G J :=
    continuous_fst.continuousOn.prodMk
      ((hF.comp hproj.continuousOn (fun q hq => ⟨hq.1, hq.2.1⟩)).add
        (continuous_snd.comp continuous_snd).continuousOn)
  have hEq : G '' J = isotopyTube F K r := by
    ext ⟨t,y⟩
    constructor
    · rintro ⟨⟨s, x, v⟩, ⟨hs, hx, hv⟩, heq⟩
      have he : (s, F s x + v) = (t, y) := heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨hs, x, hx, by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact mem_closedBall_zero_iff.mp hv⟩
    · rintro ⟨ht, x, hx, hdist⟩
      refine ⟨(t, x, y - F t x), ⟨ht, hx, mem_closedBall_zero_iff.mpr ?_⟩, ?_⟩
      · rwa [← dist_eq_norm]
      · simp [G]
  rw [← hEq]
  exact hcomp.image_of_continuousOn hGc

private lemma isCompact_isotopyTube_slice {K : Set (Point 2)} (hK : IsCompact K)
    {F : ℝ → Point 2 → Point 2}
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ K)) (r t : ℝ) :
    IsCompact {y : Point 2 | (t, y) ∈ isotopyTube F K r} := by
  let T := isotopyTube F K r
  have he : {y : Point 2 | (t, y) ∈ T} = Prod.snd '' (T ∩ Prod.fst ⁻¹' {t}) := by
    ext y
    exact ⟨fun h => ⟨(t, y), ⟨h, rfl⟩, rfl⟩, by
      rintro ⟨⟨s, w⟩, ⟨hw, hs⟩, rfl⟩
      have heq : s = t := hs
      change (t, w) ∈ T
      simpa only [heq] using hw⟩
  rw [he]
  exact ((isCompact_isotopyTube hK hF r).inter_right
    (isClosed_singleton.preimage continuous_fst)).image continuous_snd

private lemma exists_isotopyTube_subset_open {K : Set (Point 2)} (hK : IsCompact K)
    {F : ℝ → Point 2 → Point 2}
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ K))
    {U : Set (ℝ × Point 2)} (hU : IsOpen U)
    (hsub : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (t, F t x) ∈ U) :
    ∃ ρ > 0, isotopyTube F K (2 * ρ) ⊆ U := by
  let K₀ := isotopyTube F K 0
  have hK₀ : IsCompact K₀ := isCompact_isotopyTube hK hF 0
  have hK₀U : K₀ ⊆ U := by
    rintro ⟨t,y⟩ ⟨ht, x, hx, hd⟩
    have he : y = F t x := dist_le_zero.mp hd
    simpa only [he] using hsub t ht x hx
  obtain ⟨s, hs, hsU⟩ := hK₀.exists_cthickening_subset_open hU hK₀U
  refine ⟨s / 2, half_pos hs, fun ⟨t,y⟩ ⟨ht, x, hx, hd⟩ => hsU ?_⟩
  have hmem : (t, F t x) ∈ K₀ := ⟨ht, x, hx, by rw [dist_self]⟩
  apply mem_cthickening_of_dist_le _ _ _ _ hmem
  rw [dist_prod_same_left]
  exact hd.trans_eq (by ring)

private lemma uniform_automorphism_euler_steps_moving
    {K : Set (Point 2)} (hK : IsCompact K) (F V : ℝ → Point 2 → Point 2)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ K))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hTube : ∀ p ∈ isotopyTube F K (2 * ρ), p.2 ∈ hyperplaneComplement)
    (hV : ContinuousOn (Function.uncurry V) (isotopyTube F K (2 * ρ)))
    (happrox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ η > (0 : ℝ), ∃ W : Point 2 → Point 2,
      HasAutomorphismEulerApproximation W ∧
        ∀ y, (s, y) ∈ isotopyTube F K (2 * ρ) → ‖W y - V s y‖ ≤ η)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ h ∈ Ioo (0 : ℝ) δ,
      ∃ e : ComplementAutomorphism, ∀ x ∈ K, ∀ y, dist y (F t x) < ρ →
        dist (e.toFun y) (y + h • V t y) ≤ η * h := by
  classical
  let T := isotopyTube F K (2 * ρ)
  have hthird : 0 < η / 3 := by positivity
  obtain ⟨a, ha, hFclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF) ρ hρ
  obtain ⟨b, hb, hVclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_isotopyTube hK hF (2 * ρ)).uniformContinuousOn_of_continuous hV) (η / 3) hthird
  let r := min a b
  obtain ⟨S, hSI, hSfin, hcover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).finite_cover_balls
    (show 0 < r from lt_min ha hb)
  have loc (s : S) : ∃ δ > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) δ, ∃ e : ComplementAutomorphism,
      ∀ y, (s.val, y) ∈ T → dist (e.toFun y) (y + h • V s.val y) ≤ (2 * η / 3) * h := by
    obtain ⟨W, hW, hWV⟩ := happrox s.val (hSI s.property) (η / 3) hthird
    let J := {y : Point 2 | (s.val, y) ∈ T}
    have hJ : IsCompact J := isCompact_isotopyTube_slice hK hF (2 * ρ) s.val
    have hJM : J ⊆ hyperplaneComplement := fun y hy => hTube (s.val, y) hy
    obtain ⟨δ, hδ, he⟩ := hW J hJ hJM (η / 3) hthird
    refine ⟨δ, hδ, fun h hh => ?_⟩
    obtain ⟨e, he⟩ := he h hh
    refine ⟨e, fun y hy => ?_⟩
    have hz : dist (y + h • W y) (y + h • V s.val y) ≤ (η / 3) * h := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hh.1.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hWV y hy) hh.1.le
    exact (dist_triangle _ (y + h • W y) _).trans ((add_le_add (he y hy) hz).trans_eq (by ring))
  choose δ hδ hloc using loc
  let : Fintype S := hSfin.fintype
  have : Nonempty S := by
    obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp (hcover (left_mem_Icc.mpr zero_le_one))
    exact ⟨⟨t, ht⟩⟩
  obtain ⟨u, _, hu⟩ := (Finset.univ : Finset S).exists_min_image δ Finset.univ_nonempty
  refine ⟨δ u, hδ u, fun t ht h hh => ?_⟩
  obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hcover ht)
  let s' : S := ⟨s, hs⟩
  have hhs : h < δ s' := hh.2.trans_le (hu s' (Finset.mem_univ _))
  obtain ⟨e, he⟩ := hloc s' h ⟨hh.1, hhs⟩
  refine ⟨e, fun x hx y hy => ?_⟩
  have hstF : dist (t, x) (s, x) < a := by
    rw [dist_prod_same_right]
    exact (mem_ball.mp hts).trans_le (min_le_left _ _)
  have htsF := hFclose (t, x) ⟨ht, hx⟩ (s, x) ⟨hSI hs, hx⟩ hstF
  have hyT : (t, y) ∈ T := ⟨ht, x, hx, by linarith⟩
  have hyS : (s, y) ∈ T := ⟨hSI hs, x, hx, by
    have ht₀ : dist (F t x) (F s x) < ρ := htsF
    linarith [dist_triangle y (F t x) (F s x)]⟩
  have hstV : dist (s, y) (t, y) < b := by
    rw [dist_prod_same_right, dist_comm]
    exact (mem_ball.mp hts).trans_le (min_le_right _ _)
  have hnorm : ‖V s y - V t y‖ ≤ η / 3 :=
    (by simpa only [dist_eq_norm, Function.uncurry_apply_pair] using
      (hVclose (s, y) hyS (t, y) hyT hstV).le)
  have hlast : dist (y + h • V s y) (y + h • V t y) ≤ (η / 3) * h := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hh.1.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hnorm hh.1.le
  exact (dist_triangle _ (y + h • V s y) _).trans
    ((add_le_add (he y hyS) hlast).trans_eq (by ring))

private theorem exists_complementAutomorphism_approx_isotopy_of_moving_tube
    {K : Set (Point 2)} (hK : IsCompact K)
    (F V : ℝ → Point 2 → Point 2) (hstart : EqOn (F 0) id K)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ K))
    {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hTube : ∀ p ∈ isotopyTube F K (2 * ρ), p.2 ∈ hyperplaneComplement)
    (hV : ContinuousOn (Function.uncurry V) (isotopyTube F K (2 * ρ)))
    (hLip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ y, dist y (F t x) < ρ →
      ‖V t y - V t (F t x)‖ ≤ L * dist y (F t x))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      HasDerivWithinAt (fun s => F s x) (V t (F t x)) (Icc 0 1) t)
    (happrox : ∀ t ∈ Icc (0 : ℝ) 1, ∀ η > (0 : ℝ), ∃ W : Point 2 → Point 2,
      HasAutomorphismEulerApproximation W ∧
        ∀ y, (t, y) ∈ isotopyTube F K (2 * ρ) → ‖W y - V t y‖ ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ComplementAutomorphism, ∀ x ∈ K, dist (e.toFun x) (F 1 x) < ε := by
  have hgraph : ContinuousOn (fun p : ℝ × Point 2 => (p.1, F p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ K) := continuous_fst.continuousOn.prodMk hF
  have hW : ContinuousOn (Function.uncurry fun t x => V t (F t x)) (Icc (0 : ℝ) 1 ×ˢ K) := by
    exact hV.comp hgraph (fun p hp => ⟨hp.1, p.2, hp.2, by rw [dist_self]; positivity⟩)
  exact exists_complementAutomorphism_approx_isotopy_of_uniform_steps hK F V hstart hρ hL
    hLip hW hderiv (fun η hη => uniform_automorphism_euler_steps_moving hK F V hF hρ hTube
      hV happrox hη) hε

end
end OMA.Mo332892

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def circleLaurentCoeff (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℤ) : E :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c) ^ (-n - 1) • f z

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem circleLaurentCoeff_def (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℤ) :
    circleLaurentCoeff f c R n =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - c) ^ (-n - 1) • f z := (rfl)

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem circleLaurentCoeff_eq_zero_of_differentiable_on_off_countable_of_neg
    {f : ℂ → E} {c : ℂ} {R : ℝ} {s : Set ℂ} (hR : 0 ≤ R) (hs : s.Countable)
    (hc : ContinuousOn f (closedBall c R)) (hd : ∀ z ∈ ball c R \ s, DifferentiableAt ℂ f z)
    {n : ℤ} (hn : n < 0) : circleLaurentCoeff f c R n = 0 := by
  have hk : 0 ≤ -n - 1 := by omega
  have hzero : (∮ z in C(c, R), (z - c) ^ (-n - 1) • f z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR hs
      (((continuousOn_id.sub continuousOn_const).zpow₀ _ fun _ _ => Or.inr hk).smul hc)
      (fun z hz => ((differentiableAt_id.sub_const c).zpow (Or.inr hk)).smul (hd z hz))
  rw [circleLaurentCoeff_def, hzero, smul_zero]

end TauCeti
end

noncomputable section
namespace TauCeti
open Metric Set
open scoped ENNReal
variable {α : Type*} [PseudoMetricSpace α] {c : α}

theorem sphere_subset_closedBall_sdiff_ball {r t R : ℝ} (hrt : r ≤ t) (htR : t ≤ R) :
    sphere c t ⊆ closedBall c R \ ball c r :=
  closedBall_sdiff_ball.symm.trans_subset
    (sdiff_subset_sdiff (closedBall_subset_closedBall htR) (ball_subset_ball hrt))

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem hasSum_circleIntegral_geometric_inv_sub {f : ℂ → E} {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : CircleIntegrable f c r) (hw : r < dist w c) :
    HasSum (fun n : ℕ => ∮ z in C(c, r), ((z - c) / (w - c)) ^ n • (w - c)⁻¹ • f z)
      (∮ z in C(c, r), (w - z)⁻¹ • f z) := by
  have hw_norm : r < ‖w - c‖ := by simpa only [dist_eq_norm] using hw
  have hwc_pos : 0 < ‖w - c‖ := hr.trans hw_norm
  have hwc_ne : w - c ≠ 0 := norm_pos_iff.mp hwc_pos
  have hrw : r / ‖w - c‖ ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hr.le hwc_pos.le, (div_lt_one hwc_pos).2 hw_norm⟩
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n θ => (r * ‖w - c‖⁻¹) * ‖f (circleMap c r θ)‖ * (r / ‖w - c‖) ^ n)
      (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · simp only [deriv_circleMap]
    apply_rules [MeasureTheory.AEStronglyMeasurable.smul, hf.def'.1] <;>
      apply Measurable.aestronglyMeasurable
    · fun_prop
    · fun_prop
    · fun_prop
  · refine Eventually.of_forall fun θ _ => ?_
    simp only [deriv_circleMap, circleMap_sub_center, norm_smul, norm_mul, norm_circleMap_zero,
      abs_of_pos hr, norm_I, mul_one, norm_pow, norm_div, norm_inv]
    exact le_of_eq (by ring)
  · exact Eventually.of_forall fun _ _ => (summable_geometric_of_lt_one hrw.1 hrw.2).mul_left _
  · have hint :
        IntervalIntegrable (fun θ => ‖f (circleMap c r θ)‖) MeasureTheory.volume 0 (2 * π) :=
      hf.norm
    simpa only [tsum_mul_left, tsum_geometric_of_lt_one hrw.1 hrw.2, mul_assoc] using
      (hint.const_mul (r * ‖w - c‖⁻¹)).mul_const (1 - r / ‖w - c‖)⁻¹
  · refine Eventually.of_forall fun θ _ => HasSum.const_smul _ ?_
    simp only [smul_smul]
    refine HasSum.smul_const ?_ _
    have hlt : ‖(circleMap c r θ - c) / (w - c)‖ < 1 := by
      simpa only [circleMap_sub_center, norm_div, norm_circleMap_zero, abs_of_pos hr] using hrw.2
    have hlim : (1 - (circleMap c r θ - c) / (w - c))⁻¹ * (w - c)⁻¹ =
        (w - circleMap c r θ)⁻¹ := by
      rw [← mul_inv]
      congr 1
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hwc_ne]
      ring
    rw [← hlim]
    exact (hasSum_geometric_of_norm_lt_one hlt).mul_right (w - c)⁻¹

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem hasSum_circleLaurentCoeff_neg_add_one {f : ℂ → E} {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : CircleIntegrable f c r) (hw : r < dist w c) :
    HasSum (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • circleLaurentCoeff f c r (-((n : ℤ) + 1)))
      (-((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z)) := by
  have hsum := (hasSum_circleIntegral_geometric_inv_sub hr hf hw).const_smul
    (2 * π * I : ℂ)⁻¹
  have hrhs : (2 * π * I : ℂ)⁻¹ • (∮ z in C(c, r), (w - z)⁻¹ • f z) =
      -((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z) := by
    have hcongr : (∮ z in C(c, r), (w - z)⁻¹ • f z) =
        ∮ z in C(c, r), (-1 : ℂ) • ((z - w)⁻¹ • f z) := by
      refine circleIntegral.integral_congr hr.le fun z _ => ?_
      have hneg : w - z = -(z - w) := by ring
      rw [hneg, inv_neg, neg_one_smul, neg_smul]
    rw [hcongr, circleIntegral.integral_smul, neg_one_smul, smul_neg]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n => ?_
  have hexp : -(-((n : ℤ) + 1)) - 1 = (n : ℤ) := by omega
  rw [circleLaurentCoeff_def, hexp, smul_comm ((w - c) ^ (-((n : ℤ) + 1))),
    ← circleIntegral.integral_smul]
  congr 1
  refine circleIntegral.integral_congr hr.le fun z _ => ?_
  simp only [smul_smul, ← Int.negSucc_eq, zpow_negSucc, zpow_natCast, pow_succ, mul_inv,
    div_eq_mul_inv, mul_pow, inv_pow]
  congr 1
  ring

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem circleLaurentCoeff_natCast (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℕ) :
    circleLaurentCoeff f c R (n : ℤ) = (cauchyPowerSeries f c R).coeff n := by
  have h := (cauchyPowerSeries f c R).apply_eq_pow_smul_coeff (n := n) (z := 1)
  rw [one_pow, one_smul] at h
  rw [← h, cauchyPowerSeries_apply, circleLaurentCoeff_def]
  simp only [one_div, smul_smul,
    show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, pow_succ, mul_inv, inv_pow]

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem hasSum_circleLaurentCoeff_natCast {f : ℂ → E} {c w : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hw : w ∈ ball c R) :
    HasSum (fun n : ℕ => (w - c) ^ n • circleLaurentCoeff f c R n)
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) := by
  have hw' : ‖w - c‖ < R := mem_ball_iff_norm.1 hw
  have hsum := hasSum_cauchyPowerSeries_integral hf hw'
  rw [add_sub_cancel] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [(cauchyPowerSeries f c R).apply_eq_pow_smul_coeff, circleLaurentCoeff_natCast]

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
    {f : ℂ → E} {c : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {s : Set ℂ} (hs : s.Countable)
    (hc : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ (ball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) (n : ℤ) :
    circleLaurentCoeff f c R n = circleLaurentCoeff f c r n := by
  have hn : ∀ z ∈ closedBall c R \ ball c r, z - c ≠ 0 := by
    intro z hz
    exact sub_ne_zero.mpr fun h => hz.2 (h.symm ▸ mem_ball_self hr)
  unfold circleLaurentCoeff
  congr 1
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR hs
  · exact ((continuousOn_id.sub continuousOn_const).zpow₀ (-n - 1)
      fun z hz => Or.inl (hn z hz)).smul hc
  · intro z hz
    have hzA : z ∈ closedBall c R \ ball c r :=
      ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
    exact ((differentiableAt_id.sub_const c).zpow (Or.inl (hn z hzA))).smul (hd z hz)

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure HasLaurentSeriesOnAnnulus (f : ℂ → E) (a : ℤ → E) (c : ℂ) (r : ℝ) (R : ℝ≥0∞) : Prop where

  r_nonneg : 0 ≤ r

  r_lt : ENNReal.ofReal r < R

  hasSum : ∀ {w : ℂ}, w ∈ eball c R \ closedBall c r →
    HasSum (fun n : ℤ => (w - c) ^ n • a n) (f w)

end TauCeti
end

noncomputable section
namespace TauCeti

theorem sub_inv_smul_eq_dslope_add_sub_inv_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) {a b : 𝕜} (h : b ≠ a) :
    (b - a)⁻¹ • f b = dslope f a b + (b - a)⁻¹ • f a := by
  rw [dslope_of_ne f h, slope_def_module, smul_sub, sub_add_cancel]

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem circleIntegral_dslope_eq {f : ℂ → E} {c w : ℂ} {ρ : ℝ}
    (hf : CircleIntegrable f c ρ) (hw : w ∉ sphere c |ρ|) :
    (∮ z in C(c, ρ), dslope f w z) =
      (∮ z in C(c, ρ), (z - w)⁻¹ • f z) - (∮ z in C(c, ρ), (z - w)⁻¹) • f w := by
  have hi₁ : CircleIntegrable (fun z => (z - w)⁻¹ • f z) c ρ := by
    exact hf.continuousOn_smul (g := fun z => (z - w)⁻¹)
      ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
        sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw))
  have hi₂ : CircleIntegrable (fun z => (z - w)⁻¹ • f w) c ρ := by
    exact (circleIntegrable_const (f w) c ρ).continuousOn_smul (g := fun z => (z - w)⁻¹)
      ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
        sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw))
  rw [← circleIntegral.integral_smul_const, ← circleIntegral.integral_sub hi₁ hi₂]

  simp only [circleIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [eq_sub_of_add_eq (sub_inv_smul_eq_dslope_add_sub_inv_smul f
    (ne_of_mem_of_not_mem (circleMap_mem_sphere' c ρ θ) hw)).symm]

end TauCeti
end

noncomputable section
namespace TauCeti.Contour
open Complex Metric MeasureTheory Set
open scoped Interval

theorem circleIntegral_sub_inv_eq_zero_of_lt_dist {c w : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw : R < dist w c) : (∮ z in C(c, R), (z - w)⁻¹) = 0 := by
  have hdiff : DifferentiableOn ℂ (fun z => (z - w)⁻¹) ({w}ᶜ) := by
    intro z hz
    have hzw : z ≠ w := by simpa using hz
    exact ((differentiableAt_id.sub_const w).inv (sub_ne_zero.mpr hzw)).differentiableWithinAt
  have hsub : closedBall c R ⊆ ({w}ᶜ) := by
    intro z hz
    have hzc : dist z c ≤ R := mem_closedBall.mp hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    exact absurd hzc (not_le.mpr hw)
  exact (hdiff.diffContOnCl_ball hsub).circleIntegral_eq_zero hR

end TauCeti.Contour
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem
    two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
    {f : ℂ → E} {c w : ℂ} {r R : ℝ} (hr : 0 ≤ r)
    {s : Set ℂ} (hs : s.Countable) (hw : w ∈ ball c R \ closedBall c r)
    (hc : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ (ball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) :
    (2 * π * I : ℂ)⁻¹ •
        ((∮ z in C(c, R), (z - w)⁻¹ • f z) -
          ∮ z in C(c, r), (z - w)⁻¹ • f z) = f w := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [circleIntegral.integral_radius_zero, sub_zero]
    simp only [ball_zero, sdiff_empty, closedBall_zero] at hw hc hd
    exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (hs.insert c) hw.1 hc fun z hz ↦
        hd z ⟨⟨hz.1, fun h ↦ hz.2 (h ▸ mem_insert z s)⟩, fun h ↦ hz.2 (mem_insert_of_mem c h)⟩
  have hrw : r < dist w c := lt_of_not_ge hw.2
  have hrR : r ≤ R := (hrw.trans hw.1).le
  have hR : 0 < R := hr.trans_le hrR
  have hU : IsOpen (ball c R \ closedBall c r) := isOpen_ball.sdiff isClosed_closedBall
  have hUA : ball c R \ closedBall c r ⊆ closedBall c R \ ball c r :=
    fun _ hz => ⟨ball_subset_closedBall hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩
  have hA : closedBall c R \ ball c r ∈ 𝓝 w := mem_of_superset (hU.mem_nhds hw) hUA

  have hdf : DifferentiableAt ℂ f w := by
    obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hw)
    have hf := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
      (R := ⟨ε, hε.le⟩) hs (hc.mono (hεU.trans hUA))
      (fun z hz => hd z ⟨hεU (ball_subset_closedBall hz.1), hz.2⟩) hε
    exact hf.analyticAt.differentiableAt

  have hcd : ContinuousOn (dslope f w) (closedBall c R \ ball c r) :=
    (continuousOn_dslope hA).2 ⟨hc, hdf⟩
  have hid := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hrR (hs.insert w) hcd (fun z hz =>
      (differentiableAt_dslope_of_ne
        (ne_of_mem_of_not_mem (mem_insert w s) hz.2).symm).2
          (hd z (sdiff_subset_sdiff_right (subset_insert w s) hz)))
  have hwR : w ∉ sphere c |R| := fun h => (ne_of_lt hw.1) (abs_of_pos hR ▸ mem_sphere.mp h)
  have hwr : w ∉ sphere c |r| := fun h => hw.2 (sphere_subset_closedBall (abs_of_pos hr ▸ h))
  rw [circleIntegral_dslope_eq
      ((hc.mono (sphere_subset_closedBall_sdiff_ball hrR le_rfl)).circleIntegrable hR.le) hwR,
    circleIntegral_dslope_eq
      ((hc.mono (sphere_subset_closedBall_sdiff_ball le_rfl hrR)).circleIntegrable hr.le) hwr,
    circleIntegral.integral_sub_inv_of_mem_ball hw.1,
    Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist hr.le hrw, zero_smul, sub_zero] at hid
  have hdiff : (∮ z in C(c, R), (z - w)⁻¹ • f z) -
      (∮ z in C(c, r), (z - w)⁻¹ • f z) = (2 * π * I : ℂ) • f w :=
    sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hid).trans (add_comm _ _))
  rw [hdiff, inv_smul_smul₀ (by simp [Real.pi_ne_zero])]

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]

set_option maxHeartbeats 800000 in
theorem hasSum_circleLaurentCoeff_of_differentiable_on_annulus_off_countable
    {f : ℂ → E} {c w : ℂ} {r ρ R : ℝ} {s : Set ℂ}
    (hρ : 0 < ρ) (hrρ : r ≤ ρ) (hρR : ρ ≤ R) (hs : s.Countable)
    (hw : w ∈ ball c R) (hrw : 0 < r → r < dist w c)
    (hc : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ (ball c R \ closedBall c r) \ s, DifferentiableAt ℂ f z) :
    HasSum (fun n : ℤ => (w - c) ^ n • circleLaurentCoeff f c ρ n) (f w) := by
  have hrR : r ≤ R := hrρ.trans hρR

  have hcoeff_R : ∀ n : ℤ, circleLaurentCoeff f c R n = circleLaurentCoeff f c ρ n := fun n =>
    circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable hρ hρR hs
      (hc.mono fun z hz => ⟨hz.1, fun h => hz.2 (ball_subset_ball hrρ h)⟩)
      (fun z hz => hd z ⟨⟨hz.1.1, fun h => hz.1.2 (closedBall_subset_closedBall hrρ h)⟩, hz.2⟩) n
  have hint_R : CircleIntegrable f c R :=
    (hc.mono (sphere_subset_closedBall_sdiff_ball hrR le_rfl)).circleIntegrable
      (hρ.trans_le hρR).le
  have hpos : HasSum (fun n : ℕ => (w - c) ^ (n : ℤ) • circleLaurentCoeff f c ρ (n : ℤ))
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) := by
    refine (hasSum_circleLaurentCoeff_natCast hint_R hw).congr_fun fun n => ?_
    rw [zpow_natCast, hcoeff_R]
  rcases lt_or_ge 0 r with hr | hr
  ·
    have hcoeff_r : ∀ n : ℤ, circleLaurentCoeff f c ρ n = circleLaurentCoeff f c r n := fun n =>
      circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable hr hrρ hs
        (hc.mono fun z hz => ⟨closedBall_subset_closedBall hρR hz.1, hz.2⟩)
        (fun z hz => hd z ⟨⟨ball_subset_ball hρR hz.1.1, hz.1.2⟩, hz.2⟩) n
    have hint_r : CircleIntegrable f c r :=
      (hc.mono (sphere_subset_closedBall_sdiff_ball le_rfl hrR)).circleIntegrable hr.le
    have hneg : HasSum
        (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • circleLaurentCoeff f c ρ (-((n : ℤ) + 1)))
        (-((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (z - w)⁻¹ • f z)) := by
      refine (hasSum_circleLaurentCoeff_neg_add_one hr hint_r (hrw hr)).congr_fun fun n => ?_
      rw [hcoeff_r]
    have hcauchy :=
      two_pi_I_inv_smul_circleIntegral_sub_inv_smul_sub_of_differentiable_on_annulus_off_countable
        hr.le hs ⟨hw, fun h => (hrw hr).not_ge (mem_closedBall.1 h)⟩ hc hd
    rw [smul_sub, sub_eq_add_neg] at hcauchy
    exact hcauchy ▸ hpos.of_nat_of_neg_add_one hneg
  ·

    rw [ball_eq_empty.2 hr, sdiff_empty] at hc
    have hs' : (closedBall c r ∪ s).Countable := (subsingleton_closedBall c hr).countable.union hs
    have hd' : ∀ z ∈ ball c R \ (closedBall c r ∪ s), DifferentiableAt ℂ f z := by
      simpa only [sdiff_sdiff] using hd
    have hneg : HasSum
        (fun n : ℕ => (w - c) ^ (-((n : ℤ) + 1)) • circleLaurentCoeff f c ρ (-((n : ℤ) + 1)))
        0 := by
      refine hasSum_zero.congr_fun fun n => ?_
      rw [circleLaurentCoeff_eq_zero_of_differentiable_on_off_countable_of_neg hρ.le hs'
        (hc.mono (closedBall_subset_closedBall hρR))
        (fun z hz => hd' z ⟨ball_subset_ball hρR hz.1, hz.2⟩) (by omega), smul_zero]
    have hcauchy :=
      Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        hs' hw hc hd'
    rw [← add_zero (f w), ← hcauchy]
    exact hpos.of_nat_of_neg_add_one hneg

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def laurentPosPowerSeries (a : ℤ → E) : FormalMultilinearSeries ℂ ℂ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)

end TauCeti
end

noncomputable section
namespace TauCeti
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_laurentPosPowerSeries (a : ℤ → E) (n : ℕ) :
    ‖laurentPosPowerSeries a n‖ = ‖a n‖ :=
  ContinuousMultilinearMap.norm_mkPiRing (a n)

end TauCeti
end

noncomputable section
namespace TauCeti
open Metric Set
open scoped ENNReal
variable {α : Type*} [PseudoMetricSpace α] {c : α}

theorem closedBall_subset_eball {r : ℝ} {R : ℝ≥0∞} (h : ENNReal.ofReal r < R) :
    closedBall c r ⊆ eball c R :=
  fun z hz => (edist_dist z c ▸ ENNReal.ofReal_le_ofReal hz).trans_lt h

end TauCeti
end

noncomputable section
namespace TauCeti
open Metric Set
open scoped ENNReal
variable {α : Type*} [PseudoMetricSpace α] {c : α}

theorem closedBall_sdiff_ball_subset_eball_sdiff_closedBall {r r' R' : ℝ} {R : ℝ≥0∞}
    (hrr' : r < r') (hR'R : ENNReal.ofReal R' < R) :
    closedBall c R' \ ball c r' ⊆ eball c R \ closedBall c r :=
  sdiff_subset_sdiff (closedBall_subset_eball hR'R) (closedBall_subset_ball hrr')

end TauCeti
end

noncomputable section
namespace TauCeti
open Metric Set
open scoped ENNReal
variable {α : Type*} [PseudoMetricSpace α] {c : α}

theorem sphere_subset_eball_sdiff_closedBall {r ρ : ℝ} {R : ℝ≥0∞}
    (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    sphere c ρ ⊆ eball c R \ closedBall c r :=
  closedBall_sdiff_ball.symm.trans_subset
    (closedBall_sdiff_ball_subset_eball_sdiff_closedBall hrρ hρR)

end TauCeti
end

noncomputable section
namespace TauCeti.HasLaurentSeriesOnAnnulus
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem le_radius_laurentPosPowerSeries {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) :
    R ≤ (laurentPosPowerSeries a).radius := by
  refine le_of_forall_lt fun q hqR => ?_
  obtain ⟨q', hq'max, hq'R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (max_lt h.r_lt hqR)
  have hrq' : r < (q' : ℝ) :=
    (ENNReal.ofReal_lt_coe_iff h.r_nonneg).mp ((le_max_left _ _).trans_lt hq'max)
  have hq'_pos : 0 < (q' : ℝ) := h.r_nonneg.trans_lt hrq'
  have hqq' : q < (q' : ℝ≥0∞) := (le_max_right _ _).trans_lt hq'max
  let w₁ : ℂ := c + (q' : ℝ)
  have hw₁ : w₁ ∈ eball c R \ closedBall c r :=
    sphere_subset_eball_sdiff_closedBall hrq' (by simpa using hq'R)
      (by simp [w₁, abs_of_pos hq'_pos])
  have htend₁ : Tendsto (fun n : ℕ => ‖laurentPosPowerSeries a n‖ * (q' : ℝ) ^ n) atTop (𝓝 0) := by
    have hcof := ((h.hasSum hw₁).summable.tendsto_cofinite_zero.comp
      Nat.cast_injective.tendsto_cofinite).norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at hcof
    refine hcof.congr fun n => ?_
    rw [norm_laurentPosPowerSeries]
    simp [w₁, zpow_natCast, norm_smul, abs_of_pos hq'_pos, mul_comm]
  exact hqq'.trans_le ((laurentPosPowerSeries a).le_radius_of_tendsto htend₁)

end TauCeti.HasLaurentSeriesOnAnnulus
end

noncomputable section
namespace TauCeti.HasLaurentSeriesOnAnnulus
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem summable_norm_mul_pow {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    Summable (fun n : ℕ => ‖a n‖ * ρ ^ n) := by
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  let ρnn : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  have hcoe : (ρnn : ℝ) = ρ := rfl
  have hlt : (ρnn : ℝ≥0∞) < (laurentPosPowerSeries a).radius := by
    rw [← ENNReal.ofReal_coe_nnreal, hcoe]
    exact hρR.trans_le h.le_radius_laurentPosPowerSeries
  simpa only [norm_laurentPosPowerSeries, hcoe] using
    (laurentPosPowerSeries a).summable_norm_mul_pow hlt

end TauCeti.HasLaurentSeriesOnAnnulus
end

noncomputable section
namespace TauCeti.HasLaurentSeriesOnAnnulus
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private noncomputable def negCoordPowerSeries (a : ℤ → E) : FormalMultilinearSeries ℂ ℂ E
  | 0 => 0
  | n + 1 => ContinuousMultilinearMap.mkPiRing ℂ (Fin (n + 1)) (a (-((n : ℤ) + 1)))

end TauCeti.HasLaurentSeriesOnAnnulus
end

noncomputable section
namespace TauCeti.HasLaurentSeriesOnAnnulus
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem norm_negCoordPowerSeries_succ (a : ℤ → E) (n : ℕ) :
    ‖negCoordPowerSeries a (n + 1)‖ = ‖a (-((n : ℤ) + 1))‖ :=
  ContinuousMultilinearMap.norm_mkPiRing (a (-((n : ℤ) + 1)))

end TauCeti.HasLaurentSeriesOnAnnulus
end

noncomputable section
namespace TauCeti.HasLaurentSeriesOnAnnulus
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem le_radius_negCoordPowerSeries {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    ENNReal.ofReal ρ⁻¹ ≤ (negCoordPowerSeries a).radius := by
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  let w₂ : ℂ := c + ρ
  have hw₂ : w₂ ∈ eball c R \ closedBall c r :=
    sphere_subset_eball_sdiff_closedBall hrρ hρR (by simp [w₂, abs_of_pos hρ_pos])
  have hinj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := by
    intro m n hmn; dsimp only at hmn; omega
  have htend_succ :
      Tendsto (fun n : ℕ => ‖negCoordPowerSeries a (n + 1)‖ * (ρ⁻¹) ^ (n + 1)) atTop (𝓝 0) := by
    have hcof := ((h.hasSum hw₂).summable.tendsto_cofinite_zero.comp hinj.tendsto_cofinite).norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at hcof
    refine hcof.congr fun n => ?_
    simp only [Function.comp_def, norm_negCoordPowerSeries_succ, inv_pow, ← zpow_negSucc,
      Int.negSucc_eq]
    simp [w₂, norm_smul, abs_of_pos hρ_pos, mul_comm]
  let ρnn : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.2 hρ_pos.le⟩
  have hcoe : (ρnn : ℝ) = ρ⁻¹ := rfl
  have hrad : (ρnn : ℝ≥0∞) ≤ (negCoordPowerSeries a).radius :=
    (negCoordPowerSeries a).le_radius_of_tendsto (r := ρnn)
      ((tendsto_add_atTop_iff_nat 1).mp htend_succ)
  rwa [← ENNReal.ofReal_coe_nnreal, hcoe] at hrad

end TauCeti.HasLaurentSeriesOnAnnulus
end

noncomputable section
namespace TauCeti.HasLaurentSeriesOnAnnulus
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem summable_norm_mul_zpow_neg_add_one {f : ℂ → E} {a : ℤ → E} {c : ℂ} {r ρ : ℝ} {R : ℝ≥0∞}
    (h : HasLaurentSeriesOnAnnulus f a c r R) (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) :
    Summable (fun n : ℕ => ‖a (-((n : ℤ) + 1))‖ * ρ ^ (-((n : ℤ) + 1))) := by
  have hρ_pos : 0 < ρ := h.r_nonneg.trans_lt hrρ
  let r₁ : ℝ := (r + ρ) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [h.r_nonneg]
  have hrr₁ : r < r₁ := by dsimp [r₁]; linarith
  have hr₁ρ : r₁ < ρ := by dsimp [r₁]; linarith
  have hr₁R : ENNReal.ofReal r₁ < R :=
    ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hr₁ρ).trans hρR
  let ρnn : ℝ≥0 := ⟨ρ⁻¹, inv_nonneg.2 hρ_pos.le⟩
  have hcoe : (ρnn : ℝ) = ρ⁻¹ := rfl
  have hlt : (ρnn : ℝ≥0∞) < (negCoordPowerSeries a).radius := by
    refine lt_of_lt_of_le ?_ (h.le_radius_negCoordPowerSeries hrr₁ hr₁R)
    rw [← ENNReal.ofReal_coe_nnreal, hcoe]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hr₁_pos)).mpr (inv_strictAnti₀ hr₁_pos hr₁ρ)
  have hsum := (summable_nat_add_iff 1).mpr ((negCoordPowerSeries a).summable_norm_mul_pow hlt)
  refine hsum.congr fun n => ?_
  simp only [norm_negCoordPowerSeries_succ, hcoe, inv_pow, ← zpow_negSucc, Int.negSucc_eq]

end TauCeti.HasLaurentSeriesOnAnnulus
end

noncomputable section
namespace TauCeti.HasLaurentSeriesOnAnnulus
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem exists_summable_norm_bound_on_closedAnnulus {f : ℂ → E} {a : ℤ → E} {c : ℂ}
    {r r' R' : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R)
    (hrr' : r < r') (hr'R' : r' ≤ R') (hR'R : ENNReal.ofReal R' < R) :
    ∃ B : ℤ → ℝ, Summable B ∧
      ∀ n : ℤ, ∀ w ∈ closedBall c R' \ ball c r', ‖(w - c) ^ n • a n‖ ≤ B n := by
  have hr'_pos : 0 < r' := h.r_nonneg.trans_lt hrr'
  have hrR' : r < R' := hrr'.trans_le hr'R'
  have hr'R : ENNReal.ofReal r' < R :=
    (ENNReal.ofReal_le_ofReal hr'R').trans_lt hR'R
  refine ⟨fun n : ℤ => if 0 ≤ n then ‖a n‖ * R' ^ n else ‖a n‖ * r' ^ n, ?_, ?_⟩
  · apply Summable.of_nat_of_neg_add_one
    · simpa only [Nat.cast_nonneg, ↓reduceIte, zpow_natCast] using
        h.summable_norm_mul_pow hrR' hR'R
    · simpa only [← Int.negSucc_eq, Int.negSucc_not_nonneg, ↓reduceIte] using
        h.summable_norm_mul_zpow_neg_add_one hrr' hr'R
  · intro n w hw
    have hw_le : ‖w - c‖ ≤ R' := by simpa only [mem_closedBall, dist_eq_norm] using hw.1
    have hr'_le : r' ≤ ‖w - c‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hw.2
    dsimp only
    rw [norm_smul, norm_zpow, mul_comm]
    cases n with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, zpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_le n) (norm_nonneg _)
    | negSucc k =>
      simp only [Int.negSucc_not_nonneg, ↓reduceIte, zpow_negSucc]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hr'_pos (k + 1)) (pow_le_pow_left₀ hr'_pos.le hr'_le (k + 1)))
        (norm_nonneg _)

end TauCeti.HasLaurentSeriesOnAnnulus
end

noncomputable section
namespace TauCeti.HasLaurentSeriesOnAnnulus
open Complex Set Metric Filter
open scoped Real NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem tendstoUniformlyOn_closedAnnulus {f : ℂ → E} {a : ℤ → E} {c : ℂ}
    {r r' R' : ℝ} {R : ℝ≥0∞} (h : HasLaurentSeriesOnAnnulus f a c r R)
    (hrr' : r < r') (hr'R' : r' ≤ R') (hR'R : ENNReal.ofReal R' < R) :
    TendstoUniformlyOn (fun (t : Finset ℤ) w => ∑ n ∈ t, (w - c) ^ n • a n) f atTop
      (closedBall c R' \ ball c r') := by
  obtain ⟨B, hB, hbound⟩ := h.exists_summable_norm_bound_on_closedAnnulus hrr' hr'R' hR'R
  have hsub : closedBall c R' \ ball c r' ⊆ eball c R \ closedBall c r :=
    closedBall_sdiff_ball_subset_eball_sdiff_closedBall hrr' hR'R
  let e : E →ₗᵢ[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  have he : TendstoUniformlyOn
      (fun (t : Finset ℤ) w => ∑ n ∈ t, e ((w - c) ^ n • a n)) (fun w => e (f w)) atTop
      (closedBall c R' \ ball c r') := by
    refine (tendstoUniformlyOn_tsum hB fun n w hw => ?_).congr_right fun w hw => ?_
    · rw [e.norm_map]
      exact hbound n w hw
    · exact ((h.hasSum (hsub hw)).map e e.continuous).tsum_eq
  rw [Metric.tendstoUniformlyOn_iff] at he ⊢
  intro ε hε
  filter_upwards [he ε hε] with t ht w hw
  simpa only [← map_sum, e.isometry.dist_eq] using ht w hw

end TauCeti.HasLaurentSeriesOnAnnulus
end

namespace OMA.Mo332892

open Set Metric Filter Function Complex
open scoped Topology ENNReal BigOperators NNReal
noncomputable section

theorem tendstoUniformlyOn_laurent_sum_punctured
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ)) {r R : ℝ}
    (hr : 0 < r) (hR : r ≤ R) :
    TendstoUniformlyOn
      (fun (S : Finset ℤ) (z : ℂ) => ∑ m ∈ S, z ^ m • TauCeti.circleLaurentCoeff f 0 1 m)
      f atTop (closedBall 0 R \ ball 0 r) := by
  let a := min (r / 2) 1
  let b := max (R + 1) 1
  have ha : 0 < a := lt_min (half_pos hr) one_pos
  have har : a < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hb : R < b := by
    exact (lt_add_of_pos_right R one_pos).trans_le (le_max_left _ _)
  have hopen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ ({0}ᶜ : Set ℂ) := by
    intro z hz
    change z ≠ 0
    rintro rfl
    exact hz.2 (mem_ball_self ha)
  have H : TauCeti.HasLaurentSeriesOnAnnulus f
      (TauCeti.circleLaurentCoeff f 0 1) 0 a (ENNReal.ofReal b) := by
    refine ⟨ha.le, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).mpr
      (har.trans (hR.trans_lt hb)), ?_⟩
    intro z hz
    rw [Metric.eball_ofReal] at hz
    have hz' : z ∈ ball (0 : ℂ) b := hz.1
    simpa only [sub_zero] using
      (TauCeti.hasSum_circleLaurentCoeff_of_differentiable_on_annulus_off_countable
          (w := z) (s := ∅) (show (0 : ℝ) < 1 by norm_num) (min_le_right _ _)
          (le_max_right _ _) Set.countable_empty hz' (fun _ => lt_of_not_ge hz.2)
          (hf.continuousOn.mono hsub) (fun w hw =>
            hf.differentiableAt (hopen.mem_nhds (hsub ⟨ball_subset_closedBall hw.1.1,
              fun h => hw.1.2 (ball_subset_closedBall h)⟩))))
  simpa only [sub_zero] using H.tendstoUniformlyOn_closedAnnulus har hR
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hr.le.trans hR)).mpr hb)

private theorem exists_laurentPolynomial_approx_on_product
    (f : Point 2 → ℂ) (hf : DifferentiableOn ℂ f hyperplaneComplement)
    {r R B ε : ℝ} (hr : 0 < r) (hR : r ≤ R) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ S : Finset (ℤ × ℕ), ∃ a : ℤ × ℕ → ℂ, ∀ z w : ℂ,
      z ∈ closedBall 0 R \ ball 0 r → w ∈ closedBall 0 B →
      ‖(∑ p ∈ S, a p * (z ^ p.1 * w ^ p.2)) - f (pointPair z w)‖ < ε := by
  classical
  let U := ({0} : Set ℂ)ᶜ
  let T := closedBall (0 : ℂ) B
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let u : C(T, Point 1) := ⟨fun w _ => w.val,
    continuous_pi fun _ => continuous_subtype_val⟩
  let A := polynomialClosure u
  let : CompleteSpace A := (polynomialRestriction u).range.isClosed_topologicalClosure.completeSpace_coe
  have hM (z : U) (w : ℂ) : pointPair z.val w ∈ hyperplaneComplement := by
    change pointPair z.val w 0 ≠ 0
    rw [pointPair_zero]
    exact z.property
  let g (z : U) : C(T, ℂ) :=
    ⟨fun w => f (pointPair z.val w.val), hf.continuousOn.comp_continuous
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_subtype_val)
      (fun w => hM z w.val)⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hf.continuousOn.comp_continuous
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_subtype_val.comp continuous_fst
        · exact continuous_subtype_val.comp continuous_snd)
      (fun q : U × T => hM q.1 q.2.val)
  have hgmem (z : U) : g z ∈ A := by
    refine mem_polynomialClosure_iff.2 fun e he => ?_
    let F : Point 1 → ℂ := fun w => f (pointPair z.val (w 0))
    have hF : Differentiable ℂ F := differentiableOn_univ.mp
      (hf.comp (differentiableOn_pointPair (differentiableOn_const z.val)
        (differentiable_apply 0).differentiableOn) (fun w _ => hM z (w 0)))
    obtain ⟨P, hP⟩ := entire_approx_closedBall 1 hB F hF e he
    refine ⟨P, fun w => hP (u w) ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]
    exact fun _ => mem_closedBall_zero_iff.mp w.property
  let F (z : ℂ) : A := if hz : z ∈ U then ⟨g ⟨z, hz⟩, hgmem ⟨z, hz⟩⟩ else 0
  have hFc : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hg.subtype_mk hgmem).congr (fun z => by simp [F, z.property])
  let Eval (w : T) : A →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ w).comp A.toSubmodule.subtypeL
  have hEval (z : ℂ) (hz : z ∈ U) (w : T) : Eval w (F z) = f (pointPair z w.val) := by
    simp only [F, dif_pos hz]
    rfl
  have hF : DifferentiableOn ℂ F U := by
    intro c hc
    have hc₀ : c ≠ 0 := hc
    let ρ : ℝ≥0 := ⟨‖c‖ / 2, (half_pos (norm_pos_iff.mpr hc₀)).le⟩
    have hρ : 0 < ρ := by exact_mod_cast (half_pos (norm_pos_iff.mpr hc₀))
    have hρU : closedBall c (ρ : ℝ) ⊆ U := by
      intro z hz
      change z ≠ 0
      rintro rfl
      rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hz
      change ‖c‖ ≤ ‖c‖ / 2 at hz
      exact (not_le_of_gt (half_lt_self (norm_pos_iff.mpr hc₀))) hz
    have hform (z : ℂ) (hz : z ∈ ball c (ρ : ℝ)) :
        (2 * Real.pi * I : ℂ)⁻¹ • (∮ ζ in C(c, (ρ : ℝ)), (ζ - z)⁻¹ • F ζ) = F z := by
      apply Subtype.ext
      ext w
      change Eval w ((2 * Real.pi * I : ℂ)⁻¹ •
        (∮ ζ in C(c, (ρ : ℝ)), (ζ - z)⁻¹ • F ζ)) = Eval w (F z)
      have hn (ζ : ℂ) (hζ : ζ ∈ sphere c (ρ : ℝ)) : ζ - z ≠ 0 :=
        sub_ne_zero.2 (ne_of_mem_of_not_mem hζ (ne_of_lt hz))
      have hζU : sphere c (ρ : ℝ) ⊆ U := sphere_subset_closedBall.trans hρU
      have hcont : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹ • F ζ) (sphere c (ρ : ℝ)) :=
        (((continuous_id.sub continuous_const).continuousOn.inv₀ hn).smul (hFc.mono hζU))
      rw [map_smul, continuousLinearMap_circleIntegral (Eval w) ρ.coe_nonneg hcont,
        hEval z (hρU (ball_subset_closedBall hz)) w]
      have heq : EqOn (fun ζ : ℂ => Eval w ((ζ - z)⁻¹ • F ζ))
          (fun ζ => (ζ - z)⁻¹ • f (pointPair ζ w.val)) (sphere c (ρ : ℝ)) := by
        intro ζ hζ
        change Eval w ((ζ - z)⁻¹ • F ζ) = (ζ - z)⁻¹ • f (pointPair ζ w.val)
        rw [map_smul, hEval ζ (hζU hζ)]
      rw [circleIntegral.integral_congr ρ.coe_nonneg heq]
      refine DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul ?_ hz
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (show (ρ : ℝ) ≠ 0 by exact_mod_cast hρ.ne')]
      exact hf.comp (differentiableOn_pointPair differentiableOn_id (differentiableOn_const w.val))
        (fun ζ hζ => hM ⟨ζ, hρU hζ⟩ w.val)
    have hFcirc : CircleIntegrable F c (ρ : ℝ) := by
      apply ContinuousOn.circleIntegrable'
      rw [abs_of_nonneg ρ.coe_nonneg]
      exact hFc.mono (sphere_subset_closedBall.trans hρU)
    have hcauchy := hasFPowerSeriesOn_cauchy_integral hFcirc hρ
    have hps : HasFPowerSeriesOnBall F (cauchyPowerSeries F c ρ) c ρ :=
      hcauchy.congr (fun z hz => hform z (by simpa using hz))
    exact hps.hasFPowerSeriesAt.differentiableAt.differentiableWithinAt
  let K := closedBall (0 : ℂ) R \ ball 0 r
  have hKU : K ⊆ U := by
    intro z hz
    change z ≠ 0
    rintro rfl
    exact hz.2 (mem_ball_self hr)
  let c : ℤ → A := TauCeti.circleLaurentCoeff F 0 1
  have hSconv := tendstoUniformlyOn_laurent_sum_punctured hF hr hR
  rw [Metric.tendstoUniformlyOn_iff] at hSconv
  obtain ⟨S, hS⟩ := (hSconv (ε / 2) (half_pos hε)).exists
  have hdist (z : ℂ) (hz : z ∈ K) (w : T) :
      ‖(∑ m ∈ S, z ^ m * Eval w (c m)) - f (pointPair z w.val)‖ < ε / 2 := by
    have hh := hS z hz
    rw [dist_comm, dist_eq_norm] at hh
    have hL (a : A) : ‖Eval w a‖ ≤ ‖a‖ := (a : C(T, ℂ)).norm_coe_le_norm w
    change ‖(∑ m ∈ S, z ^ m • c m) - F z‖ < _ at hh
    have h := (hL _).trans_lt hh
    simpa only [map_sub, map_sum, map_smul, smul_eq_mul, hEval _ (hKU hz)] using h
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hgweight : ContinuousOn (fun z : ℂ => ∑ m ∈ S, ‖z ^ m‖) K :=
    continuousOn_finsetSum _ fun m _ => ((differentiableOn_laurentPower m).continuousOn.mono hKU).norm
  obtain ⟨C₀, hC⟩ := hK.exists_bound_of_continuousOn hgweight
  let C := max C₀ 1
  have hCpos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  let δ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hpoly (m : ℤ) : ∃ P : Polynomial ℂ,
      ∀ w : T, ‖P.eval w.val - Eval w (c m)‖ ≤ δ := by
    obtain ⟨P, hP⟩ := mem_polynomialClosure_iff.1 (c m).property δ hδ
    refine ⟨MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) P, fun w => ?_⟩
    have he : (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) P : Polynomial ℂ).eval w.val =
        MvPolynomial.eval (u w) P := MvPolynomial.eval₂_const_uniqueAlgEquiv
    rw [he]
    exact (hP w).le
  choose P hP using hpoly
  let N := S.sup (fun m => (P m).natDegree) + 1
  refine ⟨S ×ˢ Finset.range N, fun p => (P p.1).coeff p.2, fun z w hz hw => ?_⟩
  let v : T := ⟨w, hw⟩
  have hpEval (m : ℤ) (hm : m ∈ S) :
      (P m).eval w = ∑ j ∈ Finset.range N, (P m).coeff j * w ^ j :=
    Polynomial.eval_eq_sum_range'
      (show (P m).natDegree < N from Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (P l).natDegree) hm)) w
  have heq : (∑ p ∈ S ×ˢ Finset.range N, (P p.1).coeff p.2 * (z ^ p.1 * w ^ p.2)) =
      ∑ m ∈ S, z ^ m * (P m).eval w := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hpEval m hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnear : ‖(∑ m ∈ S, z ^ m * (P m).eval w) -
      (∑ m ∈ S, z ^ m * Eval v (c m))‖ ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ m ∈ S, ‖z ^ m * (P m).eval w - z ^ m * Eval v (c m)‖ ≤
          ∑ m ∈ S, ‖z ^ m‖ * δ := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hP m v) (norm_nonneg _)
      _ = (∑ m ∈ S, ‖z ^ m‖) * δ := (Finset.sum_mul ..).symm
      _ ≤ C * δ := by
        have hb : |∑ m ∈ S, ‖z ^ m‖| ≤ C₀ := by
          simpa only [Real.norm_eq_abs] using hC z hz
        exact mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hb.trans (le_max_left _ _))) hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp
  rw [heq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ m ∈ S, z ^ m * Eval v (c m)) _).trans_lt
    ((add_lt_add_of_le_of_lt hnear (hdist z hz v)).trans_eq (by ring))

private lemma exists_annulus_product_of_isCompact {K : Set (Point 2)}
    (hK : IsCompact K) (hKM : K ⊆ hyperplaneComplement) :
    ∃ r B : ℝ, 0 < r ∧ r ≤ B ∧ 1 ≤ B ∧ ∀ x ∈ K,
      x 0 ∈ closedBall 0 B \ ball 0 r ∧ x 1 ∈ closedBall 0 B := by
  have hd₀ : Differentiable ℂ (fun x : Point 2 => x 0) := differentiable_apply 0
  have hInv : DifferentiableOn ℂ (fun x : Point 2 => (x 0)⁻¹) hyperplaneComplement :=
    hd₀.differentiableOn.inv (fun _ hx => hx)
  obtain ⟨m, hm⟩ := hK.exists_bound_of_continuousOn (hInv.continuousOn.mono hKM)
  let r := (max m 1)⁻¹
  have hm₀ : 0 < max m 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hr : 0 < r := inv_pos.mpr hm₀
  obtain ⟨B₀, hB⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  let B := max (max B₀ r) 1
  have hB₁ : 1 ≤ B := le_max_right _ _
  have hrB : r ≤ B := (le_max_right B₀ r).trans (le_max_left _ _)
  refine ⟨r, B, hr, hrB, hB₁, fun x hx => ?_⟩
  have hbound (i : Fin 2) : ‖x i‖ ≤ B :=
    (norm_le_pi_norm x i).trans ((hB x hx).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hAnn : x 0 ∈ closedBall 0 B \ ball 0 r := by
    refine ⟨mem_closedBall_zero_iff.mpr (hbound 0), ?_⟩
    rw [mem_ball_zero_iff, not_lt]
    have hmid : ‖(x 0)⁻¹‖ ≤ max m 1 := (hm x hx).trans (le_max_left _ _)
    rw [norm_inv] at hmid
    exact (inv_le_comm₀ hm₀ (norm_pos_iff.mpr (hKM hx))).mpr hmid
  have hDisc : x 1 ∈ closedBall 0 B := mem_closedBall_zero_iff.mpr (hbound 1)
  exact ⟨hAnn, hDisc⟩

private lemma exists_laurentPolynomial_approx_on_compact {K : Set (Point 2)}
    (hK : IsCompact K) (hKM : K ⊆ hyperplaneComplement)
    {f : Point 2 → ℂ} (hf : DifferentiableOn ℂ f hyperplaneComplement)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℤ × ℕ), ∃ a : ℤ × ℕ → ℂ, ∀ x ∈ K,
      ‖(∑ p ∈ S, a p * (x 0 ^ p.1 * x 1 ^ p.2)) - f x‖ < ε := by
  obtain ⟨r, B, hr, hrB, hB, hbox⟩ := exists_annulus_product_of_isCompact hK hKM
  obtain ⟨S, a, ha⟩ := exists_laurentPolynomial_approx_on_product f hf hr hrB
    (zero_le_one.trans hB) hε
  refine ⟨S, a, fun x hx => ?_⟩
  simpa only [pointPair_eta] using ha (x 0) (x 1) (hbox x hx).1 (hbox x hx).2

private lemma laurent_sum_of_subset {S T : Finset (ℤ × ℕ)} (hST : S ⊆ T)
    (a : ℤ × ℕ → ℂ) (z w : ℂ) :
    (∑ p ∈ T, (if p ∈ S then a p else 0) * (z ^ p.1 * w ^ p.2)) =
      ∑ p ∈ S, a p * (z ^ p.1 * w ^ p.2) := by
  rw [← Finset.sum_subset hST (fun p _ hp => by simp [hp])]
  exact Finset.sum_congr rfl fun p hp => by simp [hp]

private theorem hasAutomorphismEulerApproximation_of_differentiableOn
    {V : Point 2 → Point 2} (hV : DifferentiableOn ℂ V hyperplaneComplement) :
    HasAutomorphismEulerApproximation V := by
  classical
  apply HasAutomorphismEulerApproximation.of_approx
  intro K hK hKM η hη
  have hd₀ : Differentiable ℂ (fun x : Point 2 => x 0) := differentiable_apply 0
  have hd₁ : Differentiable ℂ (fun x : Point 2 => x 1) := differentiable_apply 1
  have hInv : DifferentiableOn ℂ (fun x : Point 2 => (x 0)⁻¹) hyperplaneComplement :=
    hd₀.differentiableOn.inv (fun _ hx => hx)
  obtain ⟨r, B, hr, hrB, hB₁, hbox⟩ := exists_annulus_product_of_isCompact hK hKM
  have hBpos : 0 < B := zero_lt_one.trans_le hB₁
  let ε := η / B
  have hε : 0 < ε := div_pos hη hBpos
  have hεB : ε * B = η := div_mul_cancel₀ _ hBpos.ne'
  let u (x : Point 2) := V x 0 / x 0
  let v (x : Point 2) := V x 1
  have hu : DifferentiableOn ℂ u hyperplaneComplement := by
    have hnum : DifferentiableOn ℂ (fun x : Point 2 => V x 0) hyperplaneComplement :=
      hd₀.comp_differentiableOn hV
    change DifferentiableOn ℂ (fun x : Point 2 => V x 0 / x 0) hyperplaneComplement
    simp only [div_eq_mul_inv]
    exact hnum.fun_mul hInv
  have hv : DifferentiableOn ℂ v hyperplaneComplement := hd₁.comp_differentiableOn hV
  obtain ⟨S₀, a₀, ha⟩ := exists_laurentPolynomial_approx_on_product u hu hr hrB hBpos.le hε
  obtain ⟨S₁, a₁, hb⟩ := exists_laurentPolynomial_approx_on_product v hv hr hrB hBpos.le hε
  let S := S₀ ∪ S₁
  let a (p : ℤ × ℕ) := if p ∈ S₀ then a₀ p else 0
  let b (p : ℤ × ℕ) := if p ∈ S₁ then a₁ p else 0
  let W := ∑ p ∈ S, (a p • horizontalLaurentMonomial p.1 p.2 + b p • verticalLaurentMonomial p.1 p.2)
  refine ⟨W, laurentPolynomial_hasAutomorphismEulerApproximation S a b, fun x hx => ?_⟩
  obtain ⟨hAnn, hDisc⟩ := hbox x hx
  have h0 := ha (x 0) (x 1) hAnn hDisc
  have h1 := hb (x 0) (x 1) hAnn hDisc
  rw [pointPair_eta] at h0 h1
  have hcoord₀ : W x 0 = x 0 * (∑ p ∈ S₀, a₀ p * (x 0 ^ p.1 * x 1 ^ p.2)) := by
    simp only [W, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      horizontalLaurentMonomial, verticalLaurentMonomial, pointPair_zero, mul_zero, add_zero]
    rw [← laurent_sum_of_subset (Finset.subset_union_left : S₀ ⊆ S) a₀ (x 0) (x 1),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change a p * (x 0 * x 0 ^ p.1 * x 1 ^ p.2) = x 0 * (a p * (x 0 ^ p.1 * x 1 ^ p.2))
    ring
  have hcoord₁ : W x 1 = ∑ p ∈ S₁, a₁ p * (x 0 ^ p.1 * x 1 ^ p.2) := by
    simp only [W, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      horizontalLaurentMonomial, verticalLaurentMonomial, pointPair_one, mul_zero, zero_add]
    exact laurent_sum_of_subset (Finset.subset_union_right : S₁ ⊆ S) a₁ (x 0) (x 1)
  apply (pi_norm_le_iff_of_nonneg hη.le).mpr
  intro i
  fin_cases i
  · change ‖W x 0 - V x 0‖ ≤ η
    rw [hcoord₀]
    have hcancel : x 0 * u x = V x 0 := by
      dsimp only [u]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hKM hx)]
    rw [← hcancel, ← mul_sub, norm_mul]
    exact (mul_le_mul (mem_closedBall_zero_iff.mp hAnn.1) h0.le (norm_nonneg _) hBpos.le).trans_eq (mul_comm B ε ▸ hεB)
  · change ‖W x 1 - V x 1‖ ≤ η
    rw [hcoord₁]
    exact h1.le.trans (by simpa only [mul_one, hεB] using mul_le_mul_of_nonneg_left hB₁ hε.le)

private theorem exists_complementAutomorphism_approx_isotopy_of_compact_slices
    {K : Set (Point 2)} (hK : IsCompact K)
    (F V : ℝ → Point 2 → Point 2) (hstart : EqOn (F 0) id K)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ K))
    {U : Set (ℝ × Point 2)} (hU : IsOpen U)
    (hUM : ∀ p ∈ U, p.2 ∈ hyperplaneComplement)
    {ρ : ℝ} (hρ : 0 < ρ) (hTU : isotopyTube F K (2 * ρ) ⊆ U)
    (hV : ContinuousOn (Function.uncurry V) U)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (V t) {y | (t, y) ∈ U})
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      HasDerivWithinAt (fun s => F s x) (V t (F t x)) (Icc 0 1) t)
    (hApprox : ∀ t ∈ Icc (0 : ℝ) 1, ∀ η > (0 : ℝ), ∃ W : Point 2 → Point 2,
      DifferentiableOn ℂ W hyperplaneComplement ∧
        ∀ y, (t, y) ∈ isotopyTube F K (2 * ρ) → ‖W y - V t y‖ ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ComplementAutomorphism, ∀ x ∈ K, dist (e.toFun x) (F 1 x) < ε := by
  let T := isotopyTube F K (2 * ρ)
  have hTc : IsCompact T := isCompact_isotopyTube hK hF _
  obtain ⟨B₀, hB⟩ := hTc.exists_bound_of_continuousOn (hV.mono hTU)
  let B := max B₀ 0
  let L := (2 * B) / ρ
  have hL : 0 ≤ L := by dsimp [L, B]; positivity
  have hOpen (t : ℝ) : IsOpen {y : Point 2 | (t, y) ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hLip (t : ℝ) (ht : t ∈ Icc 0 1) (x : Point 2) (hx : x ∈ K)
      (y : Point 2) (hy : dist y (F t x) < ρ) :
      ‖V t y - V t (F t x)‖ ≤ L * dist y (F t x) := by
    have hsub : ball (F t x) ρ ⊆ {z : Point 2 | (t, z) ∈ U} :=
      fun z hz => hTU ⟨ht, x, hx, (mem_ball.mp hz).le.trans (by linarith)⟩
    have hloc (z : Point 2) (hz : z ∈ ball (F t x) ρ) : ‖fderiv ℂ (V t) z‖ ≤ L := by
      have hsub' (w : Point 2) (hw : w ∈ ball z ρ) : (t, w) ∈ T := by
        refine ⟨ht, x, hx, ?_⟩
        have hb := dist_triangle w z (F t x)
        linarith [mem_ball.mp hw, mem_ball.mp hz]
      exact norm_fderiv_le_of_norm_bound
        ((hDiff t ht).mono fun w hw => hTU (hsub' w hw)) hρ
        (fun w hw => (hB (t, w) (hsub' w hw)).trans (le_max_left _ _))
    rw [dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (f := V t)
      (fun z hz => (hDiff t ht).differentiableAt ((hOpen t).mem_nhds (hsub hz)))
      hloc (convex_ball _ _) (mem_ball_self hρ) (mem_ball.mpr hy)
  refine exists_complementAutomorphism_approx_isotopy_of_moving_tube hK F V hstart hF hρ hL
    (fun p hp => hUM p (hTU hp)) (hV.mono hTU) hLip hderiv ?_ hε
  intro t ht η hη
  obtain ⟨W, hW, hclose⟩ := hApprox t ht η hη
  exact ⟨W, hasAutomorphismEulerApproximation_of_differentiableOn hW, hclose⟩

private def reciprocalGraph (x : Point 2) : Point 3 := Fin.snoc x (x 0)⁻¹

private lemma differentiableOn_reciprocalGraph :
    DifferentiableOn ℂ reciprocalGraph hyperplaneComplement := by
  apply differentiableOn_pi.mpr
  intro i
  fin_cases i
  · exact (differentiable_apply 0).differentiableOn
  · exact (differentiable_apply 1).differentiableOn
  · exact (differentiable_apply 0).differentiableOn.inv (fun _ hx => hx)

private def reciprocalGraphPower : ℤ → MvPolynomial (Fin 3) ℂ
  | .ofNat k => MvPolynomial.X 0 ^ k
  | .negSucc k => MvPolynomial.X 2 ^ (k + 1)

private lemma eval_reciprocalGraphPower (m : ℤ) (x : Point 2) :
    MvPolynomial.eval (reciprocalGraph x) (reciprocalGraphPower m) = x 0 ^ m := by
  cases m with
  | ofNat k => change _ = x 0 ^ (k : ℤ); simp [reciprocalGraphPower, reciprocalGraph]
  | negSucc k =>
    change MvPolynomial.eval (reciprocalGraph x) (MvPolynomial.X 2 ^ (k + 1)) = _
    rw [map_pow, MvPolynomial.eval_X, zpow_negSucc]
    change reciprocalGraph x (Fin.last 2) ^ (k + 1) = _
    have hl : reciprocalGraph x (Fin.last 2) = (x 0)⁻¹ := Fin.snoc_last _ _
    rw [hl, inv_pow]

private def reciprocalGraphPolynomial (S : Finset (ℤ × ℕ)) (a : ℤ × ℕ → ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ p ∈ S, MvPolynomial.C (a p) * (reciprocalGraphPower p.1 * MvPolynomial.X 1 ^ p.2)

private lemma eval_reciprocalGraphPolynomial (S : Finset (ℤ × ℕ)) (a : ℤ × ℕ → ℂ)
    (x : Point 2) :
    MvPolynomial.eval (reciprocalGraph x) (reciprocalGraphPolynomial S a) =
      ∑ p ∈ S, a p * (x 0 ^ p.1 * x 1 ^ p.2) := by
  simp only [reciprocalGraphPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    eval_reciprocalGraphPower, map_pow, MvPolynomial.eval_X]
  rfl

private theorem polynomialHull_reciprocalGraph_eq_relative
    {K : Set (Point 2)} (hK : IsCompact K) (hKM : K ⊆ hyperplaneComplement) :
    polynomialHull (reciprocalGraph '' K) =
      reciprocalGraph '' relativeHolomorphicHull hyperplaneComplement K := by
  refine Subset.antisymm ?_ ?_
  · intro y hy
    let q : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 2 - 1
    have hqeval (z : Point 3) : MvPolynomial.eval z q = z 0 * z 2 - 1 := by
      simp [q]
    have hq := hy q 0 (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hqeval]
      change ‖x 0 * (x 0)⁻¹ - 1‖ ≤ 0
      rw [mul_inv_cancel₀ (hKM hx), sub_self, norm_zero])
    rw [hqeval] at hq
    have hmul : y 0 * y 2 = 1 := sub_eq_zero.mp (norm_le_zero_iff.mp hq)
    have hy0 : y 0 ≠ 0 := by
      intro h
      simp [h] at hmul
    let x : Point 2 := Fin.init y
    have hxM : x ∈ hyperplaneComplement := hy0
    have hey : reciprocalGraph x = y := by
      have h2 : (x 0)⁻¹ = y (Fin.last 2) := by
        change (y 0)⁻¹ = y 2
        apply mul_left_cancel₀ hy0
        rw [mul_inv_cancel₀ hy0, hmul]
      simp only [reciprocalGraph, h2, x, Fin.snoc_init_self]
    refine ⟨x, ⟨hxM, fun f hf b hb => ?_⟩, hey⟩
    by_contra! hbad
    let ε := (‖f x‖ - b) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨S, a, ha⟩ := exists_laurentPolynomial_approx_on_compact (hK.insert x)
      (insert_subset hxM hKM) hf hε
    let p := reciprocalGraphPolynomial S a
    let v (z : Point 2) := MvPolynomial.eval (reciprocalGraph z) p
    have ha' (z : Point 2) (hz : z ∈ insert x K) : ‖v z - f z‖ < ε := by
      simpa only [v, p, eval_reciprocalGraphPolynomial] using ha z hz
    have hbound : ‖v x‖ ≤ b + ε := by
      change ‖MvPolynomial.eval (reciprocalGraph x) p‖ ≤ b + ε
      rw [hey]
      refine hy p (b + ε) ?_
      rintro _ ⟨z, hz, rfl⟩
      change ‖v z‖ ≤ b + ε
      have hzerr := ha' z (mem_insert_of_mem _ hz)
      have htri := norm_add_le (v z - f z) (f z)
      rw [sub_add_cancel] at htri
      linarith [hb z hz]
    have hxerr := ha' x (mem_insert _ _)
    have htri := norm_add_le (f x - v x) (v x)
    rw [sub_add_cancel, norm_sub_rev (f x)] at htri
    dsimp [ε] at *
    linarith
  · rintro _ ⟨x, hx, rfl⟩ p b hb
    exact hx.2 _ ((differentiable_polynomialEval p).comp_differentiableOn
      differentiableOn_reciprocalGraph) b (fun y hy => hb _ (mem_image_of_mem _ hy))

private lemma ComplementAutomorphism.exists_close_on_compact_neighborhood (e : ComplementAutomorphism)
    {A : Set (Point 2)} (hA : IsCompact A) (hAM : A ⊆ hyperplaneComplement)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ A, ∀ y, dist y x < δ → dist (e.toFun y) (e.toFun x) < ε := by
  obtain ⟨r, hr, hsub⟩ := hA.exists_cthickening_subset_open isOpen_hyperplaneComplement hAM
  obtain ⟨s, hs, hsclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hA.cthickening.uniformContinuousOn_of_continuous (e.diff.continuousOn.mono hsub)) ε hε
  refine ⟨min r s, lt_min hr hs, fun x hx y hy => ?_⟩
  exact hsclose y (mem_cthickening_of_dist_le y x r A hx (hy.le.trans (min_le_left _ _))) x
    (self_subset_cthickening A hx) (hy.trans_le (min_le_right _ _))

private def ApproximableCenterMove (A : Set (Point 2)) (x y : Point 2) : Prop :=
  ∀ ε > (0 : ℝ), ∃ e : ComplementAutomorphism,
    (∀ a ∈ A, dist (e.toFun a) a < ε) ∧ dist (e.toFun x) y < ε

private lemma ApproximableCenterMove.refl (A : Set (Point 2)) (x : Point 2) :
    ApproximableCenterMove A x x := by
  intro ε hε
  exact ⟨ComplementAutomorphism.identity, fun _ _ => by simpa [ComplementAutomorphism.identity] using hε,
    by simpa [ComplementAutomorphism.identity] using hε⟩

private lemma ApproximableCenterMove.trans {A : Set (Point 2)} (hA : IsCompact A)
    (hAM : A ⊆ hyperplaneComplement) {x y z : Point 2} (hy : y ∈ hyperplaneComplement)
    (hxy : ApproximableCenterMove A x y) (hyz : ApproximableCenterMove A y z) :
    ApproximableCenterMove A x z := by
  intro ε hε
  obtain ⟨g, hg, hgy⟩ := hyz (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hclose⟩ := g.exists_close_on_compact_neighborhood (hA.insert y)
    (insert_subset hy hAM) (half_pos hε)
  obtain ⟨e, he, hex⟩ := hxy δ hδ
  refine ⟨g.comp e, fun a ha => ?_, ?_⟩
  · change dist (g.toFun (e.toFun a)) a < ε
    have hga := hclose a (mem_insert_of_mem _ ha) _ (he a ha)
    linarith [dist_triangle (g.toFun (e.toFun a)) (g.toFun a) a, hg a ha]
  · change dist (g.toFun (e.toFun x)) z < ε
    have hgz := hclose y (mem_insert _ _) _ hex
    linarith [dist_triangle (g.toFun (e.toFun x)) (g.toFun y) z]

private def BanachClopenInterpolation : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ∀ S : Set (WeakDual.characterSpace ℂ A), IsClopen S →
      ∃ a : A, (∀ χ ∈ S, χ a = 1) ∧ ∀ χ ∉ S, χ a = 0

set_option maxHeartbeats 1000000 in

private lemma exists_polynomial_switch_of_hull_eq {n : ℕ} (hŠ : BanachClopenInterpolation)
    {A B : Set (Point n)} (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hd : Disjoint A B)
    (hHull : polynomialHull (A ∪ B) = A ∪ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℂ,
      (∀ x ∈ A, ‖MvPolynomial.eval x p‖ < ε) ∧
      ∀ x ∈ B, ‖MvPolynomial.eval x p - 1‖ < ε := by
  let K := A ∪ B
  let : CompactSpace K := isCompact_iff_compactSpace.mp (hA.union hB)
  let u : C(K, Point n) := ⟨Subtype.val, continuous_subtype_val⟩
  let C := polynomialClosure u
  let : CompleteSpace C := (polynomialRestriction u).range.isClosed_topologicalClosure.completeSpace_coe
  let R : MvPolynomial (Fin n) ℂ →ₐ[ℂ] C := (polynomialRestriction u).codRestrict C
    fun p => (polynomialRestriction u).range.le_topologicalClosure ⟨p, rfl⟩
  let coord (χ : WeakDual.characterSpace ℂ C) : Point n := fun j => χ (R (MvPolynomial.X j))
  have hcoord : Continuous coord := continuous_pi fun j =>
    (WeakDual.eval_continuous (𝕜 := ℂ) (R (MvPolynomial.X j))).comp continuous_subtype_val
  have hχ (χ : WeakDual.characterSpace ℂ C) : coord χ ∈ K := by
    rw [← show polynomialHull K = K from hHull]
    intro p b hb
    have hχp : MvPolynomial.eval (coord χ) p = χ (R p) := by
      let φ := WeakDual.CharacterSpace.equivAlgHom χ
      have he : MvPolynomial.aeval (coord χ) = φ.comp R := by
        apply MvPolynomial.algHom_ext
        intro j
        rw [MvPolynomial.aeval_X]
        rfl
      exact DFunLike.congr_fun he p
    rw [hχp]
    obtain ⟨x₀, hx₀⟩ := hAne
    have hb₀ : 0 ≤ b := (norm_nonneg _).trans (hb x₀ (Or.inl hx₀))
    have hone : ‖(1 : C)‖ ≤ (1 : ℝ) := by
      change ‖(1 : C(K, ℂ))‖ ≤ 1
      exact (ContinuousMap.norm_le _ zero_le_one).2 (fun _ => by simp)
    have hnorm : ‖χ (R p)‖ ≤ ‖R p‖ := by
      calc
        ‖χ (R p)‖ ≤ ‖R p‖ * ‖(1 : C)‖ :=
          AlgHom.norm_apply_le_self_mul_norm_one (WeakDual.CharacterSpace.equivAlgHom χ) (R p)
        _ ≤ ‖R p‖ := mul_le_of_le_one_right (norm_nonneg _) hone
    refine hnorm.trans ((ContinuousMap.norm_le _ hb₀).2 fun x => ?_)
    change ‖polynomialRestriction u p x‖ ≤ b
    rw [polynomialRestriction_apply]
    exact hb x x.property
  let S := coord ⁻¹' B
  have hS : IsClopen S := by
    refine ⟨hB.isClosed.preimage hcoord, ?_⟩
    have he : S = (coord ⁻¹' A)ᶜ := by
      ext χ
      constructor
      · exact fun hb ha => disjoint_left.mp hd ha hb
      · exact fun ha => (hχ χ).resolve_left ha
    rw [he]
    exact (hA.isClosed.preimage hcoord).isOpen_compl
  obtain ⟨q, hqB, hqA⟩ := hŠ C S hS
  let eval (x : K) : WeakDual.characterSpace ℂ C := WeakDual.CharacterSpace.equivAlgHom.symm
    ((ContinuousMap.evalAlgHom ℂ ℂ x).comp C.val)
  have heval (x : K) : coord (eval x) = x.val := by
    funext j
    change polynomialRestriction u (MvPolynomial.X j) x = x.val j
    rw [polynomialRestriction_apply, MvPolynomial.eval_X]
    rfl
  obtain ⟨p, hp⟩ := mem_polynomialClosure_iff.mp q.property ε hε
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    let x' : K := ⟨x, Or.inl hx⟩
    have he : (q : C(K, ℂ)) x' = 0 := hqA (eval x') (by
      change coord (eval x') ∉ B
      rw [heval]
      exact fun h => disjoint_left.mp hd hx h)
    simpa only [he, sub_zero, show u x' = x from rfl] using hp x'
  · intro x hx
    let x' : K := ⟨x, Or.inr hx⟩
    have he : (q : C(K, ℂ)) x' = 1 := hqB (eval x') (by
      change coord (eval x') ∈ B
      rwa [heval])
    simpa only [he, show u x' = x from rfl] using hp x'

private lemma exists_holomorphic_switch_of_relativeHull_eq (hŠ : BanachClopenInterpolation)
    {A B : Set (Point 2)} (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty)
    (hAM : A ⊆ hyperplaneComplement) (hBM : B ⊆ hyperplaneComplement)
    (hd : Disjoint A B) (hHull : relativeHolomorphicHull hyperplaneComplement (A ∪ B) = A ∪ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Point 2 → ℂ, DifferentiableOn ℂ p hyperplaneComplement ∧
      (∀ x ∈ A, ‖p x‖ < ε) ∧ ∀ x ∈ B, ‖p x - 1‖ < ε := by
  let G := reciprocalGraph
  have hG : Injective G := by
    intro x y he
    have him := congrArg Fin.init he
    simpa [G, reciprocalGraph] using him
  have hAc : IsCompact (G '' A) := hA.image_of_continuousOn
    (differentiableOn_reciprocalGraph.continuousOn.mono hAM)
  have hBc : IsCompact (G '' B) := hB.image_of_continuousOn
    (differentiableOn_reciprocalGraph.continuousOn.mono hBM)
  have hconv : polynomialHull (G '' A ∪ G '' B) = G '' A ∪ G '' B := by
    rw [← image_union, polynomialHull_reciprocalGraph_eq_relative
      (hA.union hB) (union_subset hAM hBM), hHull]
  obtain ⟨p, hpA, hpB⟩ := exists_polynomial_switch_of_hull_eq hŠ hAc hBc
    (hAne.image _) (disjoint_image_of_injective hG hd) hconv hε
  exact ⟨fun x => MvPolynomial.eval (G x) p, (differentiable_polynomialEval p).comp_differentiableOn
    differentiableOn_reciprocalGraph, fun x hx => hpA _ (mem_image_of_mem _ hx),
    fun x hx => hpB _ (mem_image_of_mem _ hx)⟩

private lemma exists_global_approx_of_switches {ι : Type*} [Fintype ι]
    {C : ι → Set (Point 2)} (hC : ∀ i, IsCompact (C i))
    (hCM : ∀ i, C i ⊆ hyperplaneComplement)
    {V : ι → Point 2 → Point 2} {p : ι → Point 2 → ℂ}
    (hp : ∀ i, DifferentiableOn ℂ (p i) hyperplaneComplement)
    (hpon : ∀ i, ∀ x ∈ C i, ‖p i x - 1‖ ≤ 1 / 8)
    (hpoff : ∀ i j, i ≠ j → ∀ x ∈ C j, ‖p i x‖ ≤ 1 / 8)
    (happrox : ∀ i, ∀ ε > (0 : ℝ), ∃ W : Point 2 → Point 2,
      DifferentiableOn ℂ W hyperplaneComplement ∧ ∀ x ∈ C i, ‖W x - V i x‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Point 2 → Point 2, DifferentiableOn ℂ W hyperplaneComplement ∧
      ∀ j, ∀ x ∈ C j, ‖W x - V j x‖ ≤ ε := by
  classical
  choose W hW hWV using fun i => happrox i (ε / 2) (half_pos hε)
  let K := ⋃ i, C i
  have hk : IsCompact K := isCompact_iUnion hC
  have hkm : K ⊆ hyperplaneComplement := iUnion_subset hCM
  choose B hB using fun i => hk.exists_bound_of_continuousOn ((hW i).continuousOn.mono hkm)
  let M := (∑ i, max (B i) 0) + 1
  have hM : 0 < M := by
    have hnon : 0 ≤ ∑ i, max (B i) 0 := Finset.sum_nonneg fun i _ => le_max_right _ _
    dsimp [M]
    linarith
  let δ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hq (i : ι) := exists_holomorphic_switch_approximation (hp i)
    (show ∀ x ∈ ⋃ j : {j : ι // i ≠ j}, C j.val, ‖p i x‖ ≤ 1 / 8 from by
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact hpoff i j.val j.property x hj) (hpon i) hδ
  choose q hqd hqoff hqon using hq
  let G (x : Point 2) := ∑ i, q i x • W i x
  refine ⟨G, DifferentiableOn.fun_sum (fun i _ => (hqd i).smul (hW i)), ?_⟩
  intro j x hx
  let ind (i : ι) : ℂ := if i = j then 1 else 0
  have hind : (∑ i, ind i • W i x) = W j x := by
    rw [Finset.sum_eq_single j]
    · simp [ind]
    · intro i _ hi
      simp [ind, hi]
    · simp
  have hq' (i : ι) : ‖q i x - ind i‖ ≤ δ := by
    by_cases he : i = j
    · subst i
      simpa [ind] using hqon j x hx
    · simpa [ind, he] using hqoff i x (mem_iUnion.mpr ⟨⟨j, he⟩, hx⟩)
  have hG : ‖G x - W j x‖ ≤ ε / 2 := by
    rw [← hind]
    change ‖(∑ i, q i x • W i x) - ∑ i, ind i • W i x‖ ≤ ε / 2
    rw [← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    calc
      _ ≤ ∑ i, ‖(q i x - ind i) • W i x‖ := norm_sum_le _ _
      _ ≤ ∑ i, δ * max (B i) 0 := Finset.sum_le_sum (fun i _ => by
        rw [norm_smul]
        exact mul_le_mul (hq' i) ((hB i x (mem_iUnion.mpr ⟨j, hx⟩)).trans (le_max_left _ _))
          (norm_nonneg _) hδ.le)
      _ = δ * ∑ i, max (B i) 0 := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * M := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hδ.le
      _ = ε / 2 := by
        dsimp [δ]
        field_simp [hM.ne']
  have htri := norm_sub_le_norm_sub_add_norm_sub (G x) (W j x) (V j x)
  linarith [hWV j x hx]

private lemma exists_complementAutomorphism_approx_piecewise_isotopy {ι : Type*} [Fintype ι]
    {K C : ι → Set (Point 2)} (hK : ∀ i, IsCompact (K i)) (hC : ∀ i, IsCompact (C i))
    (hCM : ∀ i, C i ⊆ hyperplaneComplement) (hpair : Pairwise fun i j => Disjoint (C i) (C j))
    (F : ι → ℝ → Point 2 → Point 2) (V : ι → Point 2 → Point 2)
    (hstart : ∀ i, EqOn (F i 0) id (K i))
    (hFc : ∀ i, ContinuousOn (Function.uncurry (F i)) (Icc (0 : ℝ) 1 ×ˢ K i))
    (hFC : ∀ i t, t ∈ Icc (0 : ℝ) 1 → MapsTo (F i t) (K i) (interior (C i)))
    (hV : ∀ i, DifferentiableOn ℂ (V i) (interior (C i)))
    (hDeriv : ∀ i t, t ∈ Icc (0 : ℝ) 1 → ∀ x ∈ K i,
      HasDerivWithinAt (fun s => F i s x) (V i (F i t x)) (Icc 0 1) t)
    {p : ι → Point 2 → ℂ} (hp : ∀ i, DifferentiableOn ℂ (p i) hyperplaneComplement)
    (hpon : ∀ i, ∀ x ∈ C i, ‖p i x - 1‖ ≤ 1 / 8)
    (hpoff : ∀ i j, i ≠ j → ∀ x ∈ C j, ‖p i x‖ ≤ 1 / 8)
    (happrox : ∀ i, ∀ ε > (0 : ℝ), ∃ W : Point 2 → Point 2,
      DifferentiableOn ℂ W hyperplaneComplement ∧ ∀ x ∈ C i, ‖W x - V i x‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ComplementAutomorphism, ∀ i, ∀ x ∈ K i, dist (e.toFun x) (F i 1 x) < ε := by
  classical
  let I := Icc (0 : ℝ) 1
  let A := ⋃ i, K i
  let O := ⋃ i, interior (C i)
  have hAK : IsCompact A := isCompact_iUnion hK
  have ho : IsOpen O := isOpen_iUnion fun _ => isOpen_interior
  have hKC (i : ι) : K i ⊆ C i := by
    intro x hx
    have h := hFC i 0 (left_mem_Icc.mpr zero_le_one) hx
    rw [hstart i hx] at h
    exact interior_subset h
  let ft (t : ℝ) (x : Point 2) := ∑ i, if x ∈ K i then F i t x else 0
  let v (x : Point 2) := ∑ i, if x ∈ interior (C i) then V i x else 0
  have hft (i : ι) (t : ℝ) {x : Point 2} (hx : x ∈ K i) : ft t x = F i t x := by
    dsimp only [ft]
    rw [Finset.sum_eq_single i, if_pos hx]
    · intro j _ hj
      exact if_neg (fun h => disjoint_left.mp (hpair hj) (hKC j h) (hKC i hx))
    · simp
  have hv (i : ι) {x : Point 2} (hx : x ∈ interior (C i)) : v x = V i x := by
    dsimp only [v]
    rw [Finset.sum_eq_single i, if_pos hx]
    · intro j _ hj
      exact if_neg (fun h => disjoint_left.mp (hpair hj) (interior_subset h) (interior_subset hx))
    · simp
  have hvd : DifferentiableOn ℂ v O := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply DifferentiableAt.differentiableWithinAt
    apply ((hV i).differentiableAt (isOpen_interior.mem_nhds hi)).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hi] with y hy
    exact hv i hy
  have hftc : ContinuousOn (Function.uncurry ft) (I ×ˢ A) := by
    rw [show A = ⋃ i, K i from rfl, prod_iUnion]
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => isClosed_Icc.prod (hK i).isClosed) ?_
    intro i
    exact (hFc i).congr (fun y hy => hft i y.1 hy.2)
  let U : Set (ℝ × Point 2) := univ ×ˢ O
  have hU : IsOpen U := isOpen_univ.prod ho
  have hUM : ∀ q ∈ U, q.2 ∈ hyperplaneComplement := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hCM i (interior_subset hi)
  have hgraph (t : ℝ) (ht : t ∈ I) (x : Point 2) (hx : x ∈ A) : (t, ft t x) ∈ U := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hft i t hi]
    exact ⟨mem_univ _, mem_iUnion.mpr ⟨i, hFC i t ht hi⟩⟩
  obtain ⟨ρ, hρ, hTube⟩ := exists_isotopyTube_subset_open hAK hftc hU hgraph
  have h0 : EqOn (ft 0) id A := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [hft i 0 hi]
    exact hstart i hi
  have hstep (t : ℝ) (ht : t ∈ I) (x : Point 2) (hx : x ∈ A) :
      HasDerivWithinAt (fun s => ft s x) (v (ft t x)) I t := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    simp only [hft i _ hi, hv i (hFC i t ht hi)]
    exact hDeriv i t ht x hi
  have happrox' (t : ℝ) (_ : t ∈ I) (η : ℝ) (hη : 0 < η) :
      ∃ W : Point 2 → Point 2, DifferentiableOn ℂ W hyperplaneComplement ∧
        ∀ y, (t, y) ∈ isotopyTube ft A (2 * ρ) → ‖W y - v y‖ ≤ η := by
    obtain ⟨W, hW, hcl⟩ := exists_global_approx_of_switches hC hCM hp hpon hpoff happrox hη
    refine ⟨W, hW, fun y hy => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show y ∈ O from (hTube hy).2)
    rw [hv i hi]
    exact hcl i y (interior_subset hi)
  obtain ⟨e, he⟩ := exists_complementAutomorphism_approx_isotopy_of_compact_slices
    hAK ft (fun _ => v) h0 hftc hU hUM hρ hTube
    (hvd.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2))
    (fun _ _ => hvd.mono (fun _ hy => hy.2)) hstep happrox' hε
  exact ⟨e, fun i x hx => by simpa only [hft i 1 hx] using he x (mem_iUnion.mpr ⟨i, hx⟩)⟩

private lemma exists_switch_neighborhoods_of_relativeHull_eq (hŠ : BanachClopenInterpolation)
    {ι : Type*} [Fintype ι] {K : ι → Set (Point 2)} (hK : ∀ i, IsCompact (K i))
    (hKM : ∀ i, K i ⊆ hyperplaneComplement) (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (hHull : relativeHolomorphicHull hyperplaneComplement (⋃ i, K i) = ⋃ i, K i) :
    ∃ (p : ι → Point 2 → ℂ) (O : ι → Set (Point 2)),
      (∀ i, DifferentiableOn ℂ (p i) hyperplaneComplement) ∧
      (∀ i, IsOpen (O i) ∧ K i ⊆ O i ∧ O i ⊆ hyperplaneComplement) ∧
      (Pairwise fun i j => Disjoint (O i) (O j)) ∧
      (∀ i x, x ∈ O i → ‖p i x - 1‖ < 1 / 8) ∧
      ∀ i j, i ≠ j → ∀ x ∈ O j, ‖p i x‖ < 1 / 8 := by
  classical
  have hex (i : ι) : ∃ p : Point 2 → ℂ, DifferentiableOn ℂ p hyperplaneComplement ∧
      (∀ x ∈ K i, ‖p x - 1‖ < 1 / 8) ∧ ∀ j, i ≠ j → ∀ x ∈ K j, ‖p x‖ < 1 / 8 := by
    let A := ⋃ j : {j : ι // i ≠ j}, K j.val
    have hsub (j : ι) (hij : i ≠ j) : K j ⊆ A := subset_iUnion (fun k : {k : ι // i ≠ k} => K k.val) ⟨j, hij⟩
    by_cases hA : A.Nonempty
    swap
    · exact ⟨fun _ => 1, differentiableOn_const 1, fun _ _ => by norm_num,
        fun j hij x hx => (hA ⟨x, hsub j hij hx⟩).elim⟩
    have he : A ∪ K i = ⋃ j, K j := by
      ext x
      constructor
      · rintro (hx | hx)
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
          exact mem_iUnion.mpr ⟨j.val, hj⟩
        · exact mem_iUnion.mpr ⟨i, hx⟩
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        by_cases hij : i = j
        · subst j
          exact Or.inr hj
        · exact Or.inl (hsub j hij hj)
    have hdis : Disjoint A (K i) :=
      disjoint_iUnion_left.mpr fun j => (hd j.property).symm
    obtain ⟨p, hp, hpA, hpB⟩ := exists_holomorphic_switch_of_relativeHull_eq hŠ
      (isCompact_iUnion fun j : {j : ι // i ≠ j} => hK j.val) (hK i) hA
      (iUnion_subset fun j => hKM j.val) (hKM i) hdis (he.symm ▸ hHull)
      (by norm_num : (0 : ℝ) < 1 / 8)
    exact ⟨p, hp, hpB, fun j hij x hx => hpA x (hsub j hij hx)⟩
  choose p hp hpon hpoff using hex
  let value (i j : ι) : ℂ := if i = j then 1 else 0
  let O (j : ι) := ⋂ i, hyperplaneComplement ∩ (fun x => ‖p i x - value i j‖) ⁻¹' Iio (1 / 8)
  have hopen (j : ι) : IsOpen (O j) := isOpen_iInter_of_finite fun i =>
    (((hp i).continuousOn.sub continuousOn_const).norm.isOpen_inter_preimage
      isOpen_hyperplaneComplement isOpen_Iio)
  have hon (i : ι) (x : Point 2) (hx : x ∈ O i) : ‖p i x - 1‖ < 1 / 8 := by
    simpa [value] using (mem_iInter.mp hx i).2
  have hoff (i j : ι) (hij : i ≠ j) (x : Point 2) (hx : x ∈ O j) : ‖p i x‖ < 1 / 8 := by
    simpa [value, hij] using (mem_iInter.mp hx i).2
  refine ⟨p, O, hp, fun j => ⟨hopen j, ?_, fun x hx => (mem_iInter.mp hx j).1⟩,
    ?_, hon, hoff⟩
  · intro x hx
    refine mem_iInter.mpr fun i => ⟨hKM j hx, ?_⟩
    change ‖p i x - value i j‖ < 1 / 8
    by_cases h : i = j
    · subst i
      simpa [value] using hpon j x hx
    · simpa [value, h] using hpoff i j h x hx
  · intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    have h := norm_le_norm_sub_add (1 : ℂ) (p i x)
    rw [norm_one, norm_sub_rev] at h
    linarith [hon i x hxi, hoff i j hij x hxj]

private structure CompactShrink (K C : Set (Point 2)) (center : Point 2) (ε : ℝ) where
  map : ℝ → Point 2 → Point 2
  velocity : Point 2 → Point 2
  start : EqOn (map 0) id K
  continuous : ContinuousOn (Function.uncurry map) (Icc (0 : ℝ) 1 ×ˢ K)
  stays : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (map t) K (interior C)
  differentiable : DifferentiableOn ℂ velocity (interior C)
  derivative : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
    HasDerivWithinAt (fun s => map s x) (velocity (map t x)) (Icc 0 1) t
  approximable : ∀ δ > (0 : ℝ), ∃ W : Point 2 → Point 2,
    DifferentiableOn ℂ W hyperplaneComplement ∧ ∀ x ∈ C, ‖W x - velocity x‖ ≤ δ
  finish : ∀ x ∈ K, dist (map 1 x) center < ε

private def graphChart (d : ℂ) (c a : ℂ → ℂ) (p : ℂ × ℂ) : Point 2 :=
  let z := d + p.1⁻¹
  pointPair z (c z + a z * p.2)

private def graphCoord (d : ℂ) (c a : ℂ → ℂ) (x : Point 2) : ℂ × ℂ :=
  ((x 0 - d)⁻¹, (x 1 - c (x 0)) / a (x 0))

private lemma graphCoord_chart {d : ℂ} {c a : ℂ → ℂ} (ha : ∀ z, a z ≠ 0) (p : ℂ × ℂ) :
    graphCoord d c a (graphChart d c a p) = p := by
  apply Prod.ext
  · change ((d + p.1⁻¹) - d)⁻¹ = p.1
    simp
  · change (c (d + p.1⁻¹) + a (d + p.1⁻¹) * p.2 - c (d + p.1⁻¹)) / a (d + p.1⁻¹) = p.2
    rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ (ha _)]

private lemma graphChart_coord {d : ℂ} {c a : ℂ → ℂ} (ha : ∀ z, a z ≠ 0) (x : Point 2) :
    graphChart d c a (graphCoord d c a x) = x := by
  have he : d + ((x 0 - d)⁻¹)⁻¹ = x 0 := by simp
  change pointPair (d + ((x 0 - d)⁻¹)⁻¹)
    (c (d + ((x 0 - d)⁻¹)⁻¹) + a (d + ((x 0 - d)⁻¹)⁻¹) * ((x 1 - c (x 0)) / a (x 0))) = x
  rw [he, mul_comm (a _), div_mul_cancel₀ _ (ha _), add_sub_cancel]
  exact pointPair_eta x

private lemma graphChart_first_ne {d : ℂ} {c a : ℂ → ℂ} {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    graphChart d c a p 0 ≠ d := by
  change d + p.1⁻¹ ≠ d
  exact add_ne_left.mpr (inv_ne_zero hp)

private lemma graphChart_continuousOn (d : ℂ) {c a : ℂ → ℂ} (hc : Continuous c)
    (ha : Continuous a) : ContinuousOn (graphChart d c a) {p : ℂ × ℂ | p.1 ≠ 0} := by
  have hz : ContinuousOn (fun p : ℂ × ℂ => d + p.1⁻¹) {p | p.1 ≠ 0} :=
    continuousOn_const.add (continuous_fst.continuousOn.inv₀ (fun p hp => hp))
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact hz
  · exact (hc.comp_continuousOn hz).add ((ha.comp_continuousOn hz).mul continuous_snd.continuousOn)

private lemma graphCoord_continuousOn (d : ℂ) {c a : ℂ → ℂ} (hc : Continuous c)
    (ha : Continuous a) (hn : ∀ z, a z ≠ 0) :
    ContinuousOn (graphCoord d c a) {x : Point 2 | x 0 ≠ d} := by
  apply ContinuousOn.prodMk
  · exact ((continuous_apply _).sub continuous_const).continuousOn.inv₀
      (fun x hx => sub_ne_zero.mpr hx)
  · exact (((continuous_apply _).sub (hc.comp (continuous_apply _))).continuousOn).div
      (ha.comp (continuous_apply _)).continuousOn (fun x _ => hn _)

private lemma graphChart_isOpen_image {d : ℂ} {c a : ℂ → ℂ} (hc : Continuous c)
    (ha : Continuous a) (hn : ∀ z, a z ≠ 0)
    {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hV' : ∀ p ∈ V, p.1 ≠ 0) :
    IsOpen (graphChart d c a '' V) := by
  have he : graphChart d c a '' V =
      {x : Point 2 | x 0 ≠ d} ∩ graphCoord d c a ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨graphChart_first_ne (hV' p hp), by simpa only [mem_preimage, graphCoord_chart hn]⟩
    · rintro ⟨_, hx⟩
      exact ⟨graphCoord d c a x, hx, graphChart_coord hn x⟩
  rw [he]
  exact (graphCoord_continuousOn d hc ha hn).isOpen_inter_preimage
    (isOpen_ne_fun (continuous_apply _) continuous_const) hV

private def graphWarp (m : ℂ) (L : ℝ) (t : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  let e := exp (-(L : ℂ) * t)
  (m + e * (p.1 - m), e * p.2)

private lemma graphWarp_real (m : ℂ) (L t : ℝ) (p : ℂ × ℂ) :
    graphWarp m L t p = (m, 0) + Real.exp (-(L * t)) • (p - (m, 0)) := by
  have h : exp (-(L : ℂ) * (t : ℂ)) = (Real.exp (-(L * t)) : ℂ) := by
    rw [ofReal_exp]
    push_cast
    ring_nf
  unfold graphWarp
  dsimp only
  rw [h]
  apply Prod.ext <;> simp [Complex.real_smul]

private lemma graphWarp_mem {Q : Set (ℂ × ℂ)} (hQc : Convex ℝ Q) {m : ℂ}
    (hm : (m, 0) ∈ Q) {p : ℂ × ℂ} (hp : p ∈ Q)
    {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) : graphWarp m L t p ∈ Q := by
  let e := Real.exp (-(L * t))
  have he₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hL ht))
  have he₀ : 0 ≤ e := (Real.exp_pos _).le
  have h := hQc hm hp (sub_nonneg.mpr he₁) he₀ (sub_add_cancel _ _)
  rw [graphWarp_real]
  convert h using 1
  module

private def graphVelocity (d m : ℂ) (c a : ℂ → ℂ) (L : ℝ) (x : Point 2) : Point 2 :=
  let z := x 0
  let v := (L : ℂ) * ((z - d) - m * (z - d) ^ 2)
  pointPair v (deriv c z * v + (deriv a z * v / a z - L) * (x 1 - c z))

private lemma graphVelocity_hol (d m : ℂ) {c a : ℂ → ℂ} (hc : Differentiable ℂ c)
    (ha : Differentiable ℂ a) (hn : ∀ z, a z ≠ 0) (L : ℝ) :
    Differentiable ℂ (graphVelocity d m c a L) := by
  let z (x : Point 2) := x 0
  let v (x : Point 2) := (L : ℂ) * ((z x - d) - m * (z x - d) ^ 2)
  have hz : Differentiable ℂ z := differentiable_apply _
  have hv : Differentiable ℂ v := by dsimp [v, z]; fun_prop
  change Differentiable ℂ (fun x => pointPair (v x)
    (deriv c (z x) * v x + (deriv a (z x) * v x / a (z x) - (L : ℂ)) * (x 1 - c (z x))))
  have hdiv : Differentiable ℂ (fun x => deriv a (z x) * v x / a (z x)) := by
    have hnum : Differentiable ℂ (fun x : Point 2 => deriv a (z x) * v x) :=
      (ha.deriv.comp hz).mul hv
    simp only [div_eq_mul_inv]
    exact hnum.fun_mul ((ha.fun_inv hn).comp hz)
  exact differentiable_pointPair hv (((hc.deriv.comp hz).mul hv).add
    ((hdiv.sub_const _).mul ((differentiable_apply _).sub (hc.comp hz))))

private lemma graphWarp_hasDerivAt {d m : ℂ} {c a : ℂ → ℂ} (hc : Differentiable ℂ c)
    (ha : Differentiable ℂ a) (hn : ∀ z, a z ≠ 0) (L t : ℝ) (p : ℂ × ℂ)
    (hp : (graphWarp m L t p).1 ≠ 0) :
    HasDerivAt (fun s : ℝ => graphChart d c a (graphWarp m L s p))
      (graphVelocity d m c a L (graphChart d c a (graphWarp m L t p))) t := by
  let T : ℂ := t
  let e (s : ℂ) := exp (-(L : ℂ) * s)
  let u (s : ℂ) := m + e s * (p.1 - m)
  let v (s : ℂ) := e s * p.2
  let z (s : ℂ) := d + (u s)⁻¹
  have hne : u T ≠ 0 := hp
  have he : HasDerivAt e (e T * (-(L : ℂ))) T := by
    simpa [e] using ((hasDerivAt_id T).const_mul (-(L : ℂ))).cexp
  have hu : HasDerivAt u (-(L : ℂ) * (u T - m)) T := by
    have hu' : -(L : ℂ) * (u T - m) = e T * (-(L : ℂ)) * (p.1 - m) := by
      dsimp [u]
      ring
    rw [hu']
    exact (he.mul_const (p.1 - m)).const_add m
  have hv : HasDerivAt v (-(L : ℂ) * v T) T := by
    have hv' : -(L : ℂ) * v T = e T * (-(L : ℂ)) * p.2 := by dsimp [v]; ring
    rw [hv']
    exact he.mul_const p.2
  let V := (L : ℂ) * ((z T - d) - m * (z T - d) ^ 2)
  have hz : HasDerivAt z V T := by
    have hV : V = -(-(L : ℂ) * (u T - m)) / u T ^ 2 := by
      dsimp [V, z]
      rw [add_sub_cancel_left]
      field_simp [hne]
    rw [hV]
    exact (hu.inv hne).const_add d
  have hsecond := ((hc (z T)).hasDerivAt.comp T hz).add
    (((ha (z T)).hasDerivAt.comp T hz).mul hv)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hz.comp_ofReal
  · change HasDerivAt (fun s : ℝ => c (z s) + a (z s) * v s)
      (deriv c (z T) * V + (deriv a (z T) * V / a (z T) - (L : ℂ)) *
        (c (z T) + a (z T) * v T - c (z T))) t
    rw [add_sub_cancel_left]
    convert hsecond.comp_ofReal using 1
    · rfl
    · simp only [Function.comp_apply]
      field_simp [hn]
      ring

private lemma exists_graphChart_shrink (d m : ℂ) {c a : ℂ → ℂ} (hc : Differentiable ℂ c)
    (ha : Differentiable ℂ a) (hn : ∀ z, a z ≠ 0)
    {Q : Set (ℂ × ℂ)} (hQ : IsCompact Q) (hQc : Convex ℝ Q)
    (hQ₀ : (m, 0) ∈ Q) (hQne : ∀ p ∈ Q, p.1 ≠ 0)
    {O : Set (Point 2)} (hO : IsOpen O) (hOM : O ⊆ hyperplaneComplement)
    (hKO : graphChart d c a '' Q ⊆ O) :
    let K := graphChart d c a '' Q
    ∃ (C : Set (Point 2)) (q : Point 2), IsCompact C ∧ C ⊆ O ∧ C ⊆ hyperplaneComplement ∧
      q ∈ C ∧ ∀ ε > (0 : ℝ), Nonempty (CompactShrink K C q ε) := by
  let E := graphChart d c a
  let D := graphCoord d c a
  let q₀ : ℂ × ℂ := (m, 0)
  let K := E '' Q
  have hEc := graphChart_continuousOn d hc.continuous ha.continuous
  let W := {p : ℂ × ℂ | p.1 ≠ 0} ∩ E ⁻¹' O
  have hWo : IsOpen W := hEc.isOpen_inter_preimage
    (isOpen_ne_fun continuous_fst continuous_const) hO
  have hQW : Q ⊆ W := fun p hp => ⟨hQne p hp, hKO (mem_image_of_mem E hp)⟩
  obtain ⟨r, hr, hW⟩ := hQ.exists_cthickening_subset_open hWo hQW
  let C := E '' cthickening r Q
  have hCO : C ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hW hp).2
  have hC : IsCompact C :=
    hQ.cthickening.image_of_continuousOn (hEc.mono (hW.trans inter_subset_left))
  have hKC : K ⊆ interior C := by
    have hsub : E '' thickening r Q ⊆ C := image_mono (thickening_subset_cthickening _ _)
    have ho : IsOpen (E '' thickening r Q) :=
      graphChart_isOpen_image hc.continuous ha.continuous hn isOpen_thickening
        (fun p hp => (hW (thickening_subset_cthickening _ _ hp)).1)
    exact (image_mono (self_subset_thickening hr _)).trans (interior_maximal hsub ho)
  refine ⟨C, E q₀, hC, hCO, hCO.trans hOM, interior_subset (hKC (mem_image_of_mem E hQ₀)), ?_⟩
  intro ε hε
  obtain ⟨η, hη, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hQ.uniformContinuousOn_of_continuous (hEc.mono hQne)) ε hε
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn
    (continuous_id.sub continuous_const : Continuous (fun p : ℂ × ℂ => p - q₀)).continuousOn
  let R := max M 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨L, hL⟩ := exists_gt (max 0 (-Real.log (η / R)))
  have hL₀ : 0 < L := (le_max_left _ _).trans_lt hL
  have hscale : Real.exp (-L) < η / R := by
    rw [← Real.exp_log (div_pos hη hR)]
    exact Real.exp_lt_exp.mpr (neg_lt.mp ((le_max_right _ _).trans_lt hL))
  let F (t : ℝ) (x : Point 2) := E (graphWarp m L t (D x))
  have hD (x : Point 2) (hx : x ∈ K) : D x ∈ Q := by
    rcases hx with ⟨p, hp, rfl⟩
    simpa [D, E, graphCoord_chart hn] using hp
  have hKne (x : Point 2) (hx : x ∈ K) : x 0 ≠ d := by
    rcases hx with ⟨p, hp, rfl⟩
    exact graphChart_first_ne (hQne p hp)
  have hwarp (t : ℝ) (ht : 0 ≤ t) (x : Point 2) (hx : x ∈ K) : graphWarp m L t (D x) ∈ Q :=
    graphWarp_mem hQc hQ₀ (hD x hx) hL₀.le ht
  have hcont : ContinuousOn (uncurry F) (Icc (0 : ℝ) 1 ×ˢ K) := by
    let V := Icc (0 : ℝ) 1 ×ˢ K
    have hDC : ContinuousOn (fun p : ℝ × Point 2 => D p.2) V :=
      (graphCoord_continuousOn d hc.continuous ha.continuous hn).comp
        continuous_snd.continuousOn (fun p hp => hKne p.2 hp.2)
    have hh : ContinuousOn (fun p : ℝ × Point 2 => q₀ + Real.exp (-(L * p.1)) • (D p.2 - q₀)) V :=
      continuousOn_const.add ((by fun_prop : Continuous (fun p : ℝ × Point 2 => Real.exp (-(L * p.1)))).continuousOn.smul
        (hDC.sub continuousOn_const))
    apply hEc.comp
    · simpa only [graphWarp_real] using hh
    · exact fun p hp => hQne _ (hwarp _ hp.1.1 _ hp.2)
  refine ⟨CompactShrink.mk F (graphVelocity d m c a L) ?_ hcont
    (fun t ht x hx => hKC (mem_image_of_mem _ (hwarp t ht.1 _ hx)))
    (graphVelocity_hol d m hc ha hn L).differentiableOn
    (fun t ht x hx => (graphWarp_hasDerivAt hc ha hn L t (D x)
      (hQne _ (hwarp t ht.1 x hx))).hasDerivWithinAt) ?_ ?_⟩
  · intro x _
    have h : graphWarp m L 0 (D x) = D x := by simp [graphWarp]
    exact (congrArg E h).trans (graphChart_coord hn x)
  · intro δ hδ
    exact ⟨graphVelocity d m c a L, (graphVelocity_hol d m hc ha hn L).differentiableOn,
      fun x _ => by simpa using hδ.le⟩
  · intro x hx
    apply hclose _ (hwarp 1 zero_le_one x hx) _ hQ₀
    rw [graphWarp_real, mul_one, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg (Real.exp_pos _).le]
    exact ((mul_le_mul_of_nonneg_left ((hM (D x) (hD x hx)).trans (le_max_left _ _))
      (Real.exp_pos _).le).trans_lt ((lt_div_iff₀ hR).mp hscale))

private lemma exists_shrink_translated_fullCutPiece (j : Bool) (b : ℂ)
    {O : Set (Point 2)} (hO : IsOpen O) (hOM : O ⊆ hyperplaneComplement)
    (hKO : (secondCoordinateTranslation b).invFun '' fullCutPiece j (fullCutBase j) ⊆ O) :
    let K := (secondCoordinateTranslation b).invFun '' fullCutPiece j (fullCutBase j)
    ∃ (C : Set (Point 2)) (q : Point 2), IsCompact C ∧ C ⊆ O ∧ C ⊆ hyperplaneComplement ∧
      q ∈ C ∧ ∀ ε > (0 : ℝ), Nonempty (CompactShrink K C q ε) := by
  let c (z : ℂ) := CircularWitness.offset j z - b
  let a := CircularWitness.scale j
  let E := graphChart (CircularWitness.pole j) c a
  let Q := CircularWitness.interval j ×ˢ (closedBall (0 : ℂ) 1)
  have hc : Differentiable ℂ c := by
    cases j <;> simp only [c, CircularWitness.offset, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have ha : Differentiable ℂ a := by
    change Differentiable ℂ (fun z => CircularWitness.scale j z)
    cases j <;> simp only [CircularWitness.scale, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have he (z u : ℂ) : (secondCoordinateTranslation b).invFun (fullCutGraph j u z) =
      pointPair z (c z + a z * u) := by
    simp only [secondCoordinateTranslation, fullCutGraph, pointPair_zero, pointPair_one, c, a]
    congr 1
    ring
  have hEq : (secondCoordinateTranslation b).invFun '' fullCutPiece j (fullCutBase j) = E '' Q := by
    change (secondCoordinateTranslation b).invFun '' fullCutPiece j (CircularWitness.base j) = E '' Q
    rw [CircularWitness.base_eq_image]
    ext x
    constructor
    · rintro ⟨_, ⟨⟨_, u⟩, ⟨⟨z, hz, rfl⟩, hu⟩, rfl⟩, rfl⟩
      exact ⟨(z, u), ⟨hz, hu⟩, (he _ _).symm⟩
    · rintro ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
      exact ⟨fullCutGraph j u (CircularWitness.planarChart j z),
        ⟨(CircularWitness.planarChart j z, u), ⟨⟨z, hz, rfl⟩, hu⟩, rfl⟩, he _ _⟩
  rw [hEq] at hKO ⊢
  exact exists_graphChart_shrink (CircularWitness.pole j) ((-CircularWitness.sign j / 6 : ℝ) : ℂ)
    hc ha (CircularWitness.scale_ne j) ((CircularWitness.interval_compact _).prod (isCompact_closedBall _ _))
    ((CircularWitness.interval_convex _).prod (convex_closedBall _ _))
    ⟨CircularWitness.interval_mid j, mem_closedBall_self zero_le_one⟩
    (fun p hp => CircularWitness.interval_ne j hp.1) hO hOM hKO

private lemma exists_complementAutomorphism_shrink_pieces {ι : Type*} [Fintype ι]
    {A : Set (Point 2)} (hA : IsCompact A)
    {K : ι → Set (Point 2)} (hK : ∀ i, IsCompact (K i))
    {O : Option ι → Set (Point 2)} (hO : IsOpen (O none))
    (hAO : A ⊆ O none) (hOM : ∀ i, O i ⊆ hyperplaneComplement)
    (hpair : Pairwise fun i j => Disjoint (O i) (O j))
    {p : Option ι → Point 2 → ℂ} (hp : ∀ i, DifferentiableOn ℂ (p i) hyperplaneComplement)
    (hpon : ∀ i x, x ∈ O i → ‖p i x - 1‖ < 1 / 8)
    (hpoff : ∀ i j, i ≠ j → ∀ x ∈ O j, ‖p i x‖ < 1 / 8)
    {C : ι → Set (Point 2)} (hC : ∀ i, IsCompact (C i)) (hCO : ∀ i, C i ⊆ O (some i))
    {q : ι → Point 2} {ε : ℝ} (S : ∀ i, CompactShrink (K i) (C i) (q i) (ε / 2))
    (hε : 0 < ε) : ∃ e : ComplementAutomorphism,
      (∀ x ∈ A, dist (e.toFun x) x < ε) ∧ ∀ i, MapsTo e.toFun (K i) (ball (q i) ε) := by
  obtain ⟨r, hr, hC₀⟩ := hA.exists_cthickening_subset_open hO hAO
  let K' : Option ι → Set (Point 2) := fun i => i.elim A K
  let C' : Option ι → Set (Point 2) := fun i => i.elim (cthickening r A) C
  let F : Option ι → ℝ → Point 2 → Point 2 := fun i => i.elim (fun _ x => x) (fun j => (S j).map)
  let V : Option ι → Point 2 → Point 2 := fun i => i.elim (fun _ => 0) (fun j => (S j).velocity)
  have hc : ∀ i, IsCompact (C' i) := fun i => i.rec hA.cthickening hC
  have hsub : ∀ i, C' i ⊆ O i := fun i => i.rec hC₀ hCO
  have hstay : ∀ i t, t ∈ Icc (0 : ℝ) 1 → MapsTo (F i t) (K' i) (interior (C' i)) := by
    intro i t ht x hx
    cases i with
    | none => exact thickening_subset_interior_cthickening r A (self_subset_thickening hr A hx)
    | some j => exact (S j).stays t ht hx
  obtain ⟨e, he⟩ := exists_complementAutomorphism_approx_piecewise_isotopy
    (K := K') (C := C') (fun i => i.rec hA hK) hc (fun i => (hsub i).trans (hOM i))
    (fun i j hij => (hpair hij).mono (hsub i) (hsub j)) F V
    (fun i => i.rec (fun _ _ => rfl) (fun j => (S j).start))
    (fun i => i.rec continuous_snd.continuousOn (fun j => (S j).continuous))
    hstay
    (fun i => i.rec (differentiableOn_const 0) (fun j => (S j).differentiable))
    (by
      intro i t ht x hx
      cases i with
      | none => exact (hasDerivAt_const t x).hasDerivWithinAt
      | some j => exact (S j).derivative t ht x hx)
    hp (fun i x hx => (hpon i x (hsub i hx)).le)
    (fun i j hij x hx => (hpoff i j hij x (hsub j hx)).le)
    (by
      intro i η hη
      cases i with
      | none =>
        exact ⟨fun _ => 0, differentiableOn_const 0, fun x _ => by
          change ‖(0 : Point 2) - 0‖ ≤ η
          simpa using hη.le⟩
      | some j => exact (S j).approximable η hη)
    (half_pos hε)
  refine ⟨e, fun x hx => (he none x hx).trans (half_lt_self hε), fun i x hx => ?_⟩
  have h₁ : dist (e.toFun x) ((S i).map 1 x) < ε / 2 := he (some i) x hx
  have h₂ := (S i).finish x hx
  exact mem_ball.mpr (by linarith [dist_triangle (e.toFun x) ((S i).map 1 x) (q i)])

private lemma exists_local_center_moves {A : Set (Point 2)} (hA : IsCompact A)
    (hne : A.Nonempty) (hAM : A ⊆ hyperplaneComplement)
    (hHull : relativeHolomorphicHull hyperplaneComplement A = A)
    {x : Point 2} (hx : x ∈ hyperplaneComplement \ A) :
    ∃ r > (0 : ℝ), ball x r ⊆ hyperplaneComplement \ A ∧
      ∀ a ∈ ball x r, ∀ b ∈ ball x r, ApproximableCenterMove A a b := by
  obtain ⟨p, hp, hpx, hpA⟩ := exists_normalized_holomorphic_on hne hx.1
    (by rw [hHull]; exact hx.2) (by norm_num : (0 : ℝ) < 1 / 16)
  let O₀ := hyperplaneComplement ∩ {y | ‖p y‖ < 1 / 8}
  let O₁ := hyperplaneComplement ∩ {y | ‖p y - 1‖ < 1 / 8}
  have ho₀ : IsOpen O₀ := hp.continuousOn.norm.isOpen_inter_preimage
    isOpen_hyperplaneComplement isOpen_Iio
  have ho₁ : IsOpen O₁ := (hp.continuousOn.sub continuousOn_const).norm.isOpen_inter_preimage
    isOpen_hyperplaneComplement isOpen_Iio
  have hA₀ : A ⊆ O₀ := fun y hy => ⟨hAM hy, (hpA y hy).trans_lt (by norm_num)⟩
  have hd : Disjoint O₀ O₁ := by
    refine disjoint_left.mpr fun y hy₀ hy₁ => ?_
    have h := norm_le_norm_sub_add (1 : ℂ) (p y)
    rw [norm_one, norm_sub_rev] at h
    have h0 : ‖p y‖ < 1 / 8 := hy₀.2
    have h1 : ‖p y - 1‖ < 1 / 8 := hy₁.2
    linarith
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp ho₁ x ⟨hx.1, by norm_num [hpx]⟩
  have hC : closedBall x (R / 2) ⊆ O₁ := (closedBall_subset_ball (half_lt_self hR)).trans hball
  let O : Option Unit → Set (Point 2) := fun i => i.elim O₀ (fun _ => O₁)
  let Q : Option Unit → Point 2 → ℂ := fun i => i.elim (fun y => 1 - p y) (fun _ => p)
  refine ⟨R / 2, half_pos hR, fun y hy => ?_, fun a ha b hb ε hε => ?_⟩
  · have hy' := hC (ball_subset_closedBall hy)
    exact ⟨hy'.1, fun h => disjoint_left.mp hd (hA₀ h) hy'⟩
  let C (_ : Unit) := closedBall x (R / 2)
  let K (_ : Unit) : Set (Point 2) := {a}
  let S (i : Unit) : CompactShrink (K i) (C i) b (ε / 2) := {
    map := fun t y => y + t • (b - a)
    velocity := fun _ => b - a
    start := fun y _ => by simp
    continuous := by apply Continuous.continuousOn; unfold Function.uncurry; fun_prop
    stays := by
      intro t ht y hy
      have hy' : y = a := hy
      subst y
      apply ball_subset_interior_closedBall
      apply (convex_ball x (R / 2)).segment_subset ha hb
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, by simp [AffineMap.lineMap_apply, smul_sub]; abel⟩
    differentiable := differentiableOn_const _
    derivative := fun t _ y _ => by
      simpa using (((hasDerivAt_id t).smul_const (b - a)).const_add y).hasDerivWithinAt
    approximable := fun δ hδ => ⟨fun _ => b - a, differentiableOn_const _, fun _ _ => by simpa using hδ.le⟩
    finish := fun y hy => by
      have hy' : y = a := hy
      subst y
      simpa using half_pos hε }
  obtain ⟨g, hg, hgb⟩ := exists_complementAutomorphism_shrink_pieces (O := O) (p := Q)
    hA (K := K) (fun _ => isCompact_singleton) ho₀ hA₀
    (fun i => i.rec inter_subset_left (fun _ => inter_subset_left))
    (by
      intro i j hij
      rcases i with _ | ⟨⟩ <;> rcases j with _ | ⟨⟩
      · exact (hij rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hij rfl).elim)
    (fun i => i.rec ((differentiableOn_const 1).sub hp) (fun _ => hp))
    (by
      intro i y hy
      cases i with
      | none =>
        change ‖1 - p y - 1‖ < _
        simpa [sub_right_comm (1 : ℂ)] using hy.2
      | some j => exact hy.2)
    (by
      intro i j hij y hy
      rcases i with _ | ⟨⟩ <;> rcases j with _ | ⟨⟩
      · exact (hij rfl).elim
      · change ‖1 - p y‖ < _
        rw [norm_sub_rev]
        exact hy.2
      · exact hy.2
      · exact (hij rfl).elim)
    (fun _ => isCompact_closedBall _ _) (fun _ => hC) S hε
  exact ⟨g, hg, mem_ball.mp (hgb () (mem_singleton a))⟩

private theorem exists_complementAutomorphism_move_center {A : Set (Point 2)} (hA : IsCompact A)
    (hAne : A.Nonempty) (hAM : A ⊆ hyperplaneComplement)
    (hAc : relativeHolomorphicHull hyperplaneComplement A = A)
    {x y : Point 2} (hx : x ∈ hyperplaneComplement \ A) (hy : y ∈ hyperplaneComplement \ A) :
    ApproximableCenterMove A x y := by
  let U := hyperplaneComplement \ A
  let S : Set (Point 2) := {q | ApproximableCenterMove A x q}
  have hpos : IsOpen (U ∩ S) := by
    apply Metric.isOpen_iff.mpr
    rintro a ⟨ha, hs⟩
    obtain ⟨r, hr, hb, hm⟩ := exists_local_center_moves hA hAne hAM hAc ha
    exact ⟨r, hr, fun b hb' => ⟨hb hb', hs.trans hA hAM ha.1
      (hm a (mem_ball_self hr) b hb')⟩⟩
  have hneg : IsOpen (U \ S) := by
    apply Metric.isOpen_iff.mpr
    rintro a ⟨ha, hs⟩
    obtain ⟨r, hr, hb, hm⟩ := exists_local_center_moves hA hAne hAM hAc ha
    exact ⟨r, hr, fun b hb' => ⟨hb hb', fun he => hs
      (he.trans hA hAM (hb hb').1 (hm b hb' a (mem_ball_self hr)))⟩⟩
  have hconn := (isPathConnected_hyperplaneComplement_sdiff hA hAc).isConnected.isPreconnected
  have hdisj : Disjoint (U ∩ S) (U \ S) :=
    disjoint_left.mpr (fun _ h₁ h₂ => h₂.2 h₁.2)
  have hcover : U ⊆ (U ∩ S) ∪ (U \ S) := by
    intro a ha
    by_cases hh : a ∈ S
    · exact Or.inl ⟨ha, hh⟩
    · exact Or.inr ⟨ha, hh⟩
  rcases hconn.subset_or_subset hpos hneg hdisj hcover with h | h
  · exact (h hy).2
  · exact ((h hx).2 (ApproximableCenterMove.refl A x)).elim

private lemma exists_complementAutomorphism_place_centers {ι : Type*} [Fintype ι]
    {A : Set (Point 2)} (hA : IsCompact A) (hne : A.Nonempty)
    (hAM : A ⊆ hyperplaneComplement) (hHull : relativeHolomorphicHull hyperplaneComplement A = A)
    {q : ι → Point 2} (hq : Injective q) (hqA : ∀ i, q i ∈ hyperplaneComplement \ A)
    {U : ι → Set (Point 2)} (ho : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hUA : ∀ i, U i ⊆ hyperplaneComplement \ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ComplementAutomorphism, (∀ x ∈ A, dist (e.toFun x) x < ε) ∧
      ∀ i, e.toFun (q i) ∈ U i := by
  classical
  have hdense (S : Finset (Point 2)) : Dense ((S : Set (Point 2))ᶜ) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        rw [Finset.coe_insert, ← singleton_union, compl_union]
        exact (dense_compl_singleton a).inter_of_isOpen_right ih S.finite_toSet.isClosed.isOpen_compl
  have step (s : Finset ι) : ∃ u : ι → Point 2, Injective u ∧
      (∀ i, u i ∈ hyperplaneComplement \ A) ∧ (∀ i ∈ s, u i ∈ U i) ∧
      ∀ η > (0 : ℝ), ∃ e : ComplementAutomorphism,
        (∀ x ∈ A, dist (e.toFun x) x < η) ∧ ∀ i, dist (e.toFun (q i)) (u i) < η := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨q, hq, hqA, by simp, fun η hη => ⟨ComplementAutomorphism.identity, ?_, ?_⟩⟩
      · intro x hx
        change dist x x < η
        simpa using hη
      · intro i
        change dist (q i) (q i) < η
        simpa using hη
    | insert i s hi ih =>
      obtain ⟨u, hu, huA, hus, hmove⟩ := ih
      let S := (Finset.univ.erase i).image u
      have hS (x : Point 2) (hx : x ∈ S) : x ∈ hyperplaneComplement \ A := by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact huA j
      obtain ⟨v, hv, hvS⟩ := (hdense S).inter_open_nonempty (U i) (ho i) (hU i)
      let w := Function.update u i v
      have hstay {j : ι} (hj : j ≠ i) : u j ∈ S :=
        Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
      have hvA := hUA i hv
      have hSM : ∀ x ∈ S, x ∈ hyperplaneComplement := fun x hx => (hS x hx).1
      have hSA : ∀ x ∈ S, x ∉ A := fun x hx => (hS x hx).2
      have hmove' := exists_complementAutomorphism_move_center
        (hA.union S.finite_toSet.isCompact) (hne.mono subset_union_left)
        (union_subset hAM hSM) (relativeHolomorphicHull_union_finset hA hne hAM hHull S hSM hSA)
        (x := u i) (y := v)
        ⟨(huA i).1, fun h => h.elim (huA i).2 (fun hh => by
          obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hh
          exact (Finset.mem_erase.mp hj).1 (hu he))⟩
        ⟨hvA.1, fun h => h.elim hvA.2 hvS⟩
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · intro j k hjk
        by_cases hji : j = i
        · subst j
          by_contra hne'
          have he : v = u k := by simpa [w, Ne.symm hne'] using hjk
          exact hvS (he ▸ hstay (Ne.symm hne'))
        · by_cases hki : k = i
          · subst k
            have he : u j = v := by simpa [w, hji] using hjk
            exact (hvS (he ▸ hstay hji)).elim
          · exact hu (by simpa [w, hji, hki] using hjk)
      · intro j
        by_cases hj : j = i
        · subst j
          simpa [w] using hvA
        · simpa [w, hj] using huA j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [w] using hv
        · simpa [w, ne_of_mem_of_not_mem hj hi] using hus j hj
      · intro η hη
        obtain ⟨g, hg, hgv⟩ := hmove' (η / 2) (half_pos hη)
        obtain ⟨δ, hδ, hδclose⟩ := g.exists_close_on_compact_neighborhood
          (hA.union (finite_range u).isCompact) (union_subset hAM (range_subset_iff.mpr fun j => (huA j).1))
          (half_pos hη)
        obtain ⟨e, he, heu⟩ := hmove δ hδ
        refine ⟨g.comp e, fun a ha => ?_, fun j => ?_⟩
        · change dist (g.toFun (e.toFun a)) a < η
          have h₁ := hδclose a (Or.inl ha) _ (he a ha)
          have h₂ := hg a (Or.inl ha)
          linarith [dist_triangle (g.toFun (e.toFun a)) (g.toFun a) a]
        · change dist (g.toFun (e.toFun (q j))) (w j) < η
          have h₁ := hδclose (u j) (Or.inr (mem_range_self j)) _ (heu j)
          have h₂ : dist (g.toFun (u j)) (w j) < η / 2 := by
            by_cases hj : j = i
            · subst j
              simpa [w] using hgv
            · simpa [w, hj] using hg (u j) (Or.inr (hstay hj))
          linarith [dist_triangle (g.toFun (e.toFun (q j))) (g.toFun (u j)) (w j)]
  obtain ⟨u, _, _, hu, hmove⟩ := step Finset.univ
  have hball (i : ι) := Metric.isOpen_iff.mp (ho i) (u i) (hu i (Finset.mem_univ i))
  choose r hr hsub using hball
  have hsmall' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t < r i :=
    Filter.eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr i))
  obtain ⟨δ, hsmall, hδ⟩ := (hsmall'.and self_mem_nhdsWithin).exists
  obtain ⟨e, he, hm⟩ := hmove (min δ ε) (lt_min hδ hε)
  exact ⟨e, fun x hx => (he x hx).trans_le (min_le_right _ _),
    fun i => hsub i (mem_ball.mpr ((hm i).trans_le ((min_le_left _ _).trans (hsmall i).le)))⟩

private lemma exists_complementAutomorphism_place_escaping_hulls
    (hŠ : BanachClopenInterpolation) {m : ℕ}
    {A : Set (Point 2)} (hA : IsCompact A) (hne : A.Nonempty)
    (hAM : A ⊆ hyperplaneComplement) (hHull : relativeHolomorphicHull hyperplaneComplement A = A)
    {U : Fin m → Set (Point 2)} (ho : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hUA : ∀ i, U i ⊆ hyperplaneComplement \ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ComplementAutomorphism,
      (∀ x ∈ A, dist (e.toFun x) x < ε) ∧
      ∀ i, ∃ Y : Set (Point 2), IsCompact Y ∧ Y ⊆ hyperplaneComplement ∧
        e.toFun '' Y ⊆ U i ∧ ∃ w ∈ polynomialHull Y, w 0 = 0 := by
  let B (j : Bool) := fullCutPiece j (fullCutBase j)
  let Y := B false ∪ B true
  obtain ⟨hY, hYM, hz⟩ := fullCutWitness_properties
  have hYne : Y.Nonempty := (fullCutPiece_nonempty false).mono subset_union_left
  have hYHull : relativeHolomorphicHull hyperplaneComplement Y = Y := fullCutWitness_relativeHull
  obtain ⟨b, hAT, hpair, hT⟩ := exists_disjoint_translates_with_relativeHolomorphicHull_union
    hA hY hne hYne hAM hYM hHull hYHull m
  let τ (i : Fin m) := secondCoordinateTranslation (b i)
  let T (i : Fin m) := (τ i).invFun '' Y
  let ι := Fin m × Bool
  let P (s : ι) := (τ s.1).invFun '' B s.2
  let K : Option ι → Set (Point 2) := fun i => i.elim A P
  have hPY (s : ι) : B s.2 ⊆ Y := by
    obtain ⟨i, j⟩ := s
    cases j
    · exact subset_union_left
    · exact subset_union_right
  have hPT (s : ι) : P s ⊆ T s.1 := image_mono (hPY s)
  have hPc (s : ι) : IsCompact (P s) := by
    exact (fullCutPiece_compact s.2 (CircularWitness.base_compact s.2)).image_of_continuousOn
      ((τ s.1).inv_diff.continuousOn.mono ((hPY s).trans hYM))
  have hPM (s : ι) : P s ⊆ hyperplaneComplement :=
    ((τ s.1).inv_mem.mono_left ((hPY s).trans hYM)).image_subset
  have hKpair : Pairwise fun i j => Disjoint (K i) (K j) := by
    intro i j hij
    rcases i with _ | ⟨i, a⟩ <;> rcases j with _ | ⟨j, d⟩
    · exact (hij rfl).elim
    · exact (hAT j).mono_right (hPT (j, d))
    · exact (hAT i).symm.mono_left (hPT (i, a))
    · by_cases h : i = j
      · subst j
        have had : a ≠ d := fun he => hij (congrArg (fun k => some (i, k)) he)
        have hd : Disjoint (B a) (B d) := by
          cases a <;> cases d
          · exact (had rfl).elim
          · exact disjoint_fullCutPieces
          · exact disjoint_fullCutPieces.symm
          · exact (had rfl).elim
        exact hd.image (τ i).right_inv.injOn ((hPY (i, a)).trans hYM) ((hPY (i, d)).trans hYM)
      · exact (hpair h).mono (hPT (i, a)) (hPT (j, d))
  have hKUnion : (⋃ i, K i) = A ∪ ⋃ i, T i := by
    rw [iUnion_option, iUnion_prod']
    congr 1
    apply iUnion_congr
    intro i
    change (⋃ j, P (i, j)) = T i
    rw [show T i = P (i, false) ∪ P (i, true) from image_union _ _ _]
    rw [union_comm (P (i, false)), union_eq_iUnion]
    exact iUnion_congr fun j => by cases j <;> rfl
  obtain ⟨p, O, hp, hO, hdis, hpon, hpoff⟩ := exists_switch_neighborhoods_of_relativeHull_eq
    hŠ (K := K) (fun i => i.rec hA hPc) (fun i => i.rec hAM hPM) hKpair (by rw [hKUnion]; exact hT)
  have hC' (s : ι) := exists_shrink_translated_fullCutPiece s.2 (b s.1)
    (hO (some s)).1 (hO (some s)).2.2 (hO (some s)).2.1
  choose C q hC hCO hCM hq hshrink using hC'
  have hqo (s : ι) : q s ∈ O (some s) := hCO s (hq s)
  have hqA (s : ι) : q s ∈ hyperplaneComplement \ A :=
    ⟨hCM s (hq s), fun h => disjoint_left.mp (hdis (by simp : some s ≠ none)) (hqo s) ((hO none).2.1 h)⟩
  have hqinj : Injective q := by
    intro s t he
    by_contra hne'
    exact disjoint_left.mp (hdis ((fun h => hne' (Option.some.inj h) : some s ≠ some t))) (hqo s) (he.symm ▸ hqo t)
  obtain ⟨g, hg, hgu⟩ := exists_complementAutomorphism_place_centers hA hne hAM hHull hqinj hqA
    (fun s => ho s.1) (fun s => hU s.1) (fun s => hUA s.1) (half_pos hε)
  obtain ⟨δ, hδ, hclose⟩ := g.exists_close_on_compact_neighborhood hA hAM (half_pos hε)
  have hpre (s : ι) : IsOpen (hyperplaneComplement ∩ g.toFun ⁻¹' U s.1) :=
    g.diff.continuousOn.isOpen_inter_preimage isOpen_hyperplaneComplement (ho s.1)
  have hlocal (s : ι) := Metric.isOpen_iff.mp (hpre s) (q s) ⟨(hqA s).1, hgu s⟩
  choose r hr hrsub using hlocal
  have hsmall' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s, t < r s :=
    Filter.eventually_all.mpr fun s => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr s))
  obtain ⟨η, hsmall, hη⟩ := (hsmall'.and self_mem_nhdsWithin).exists
  let a := min δ η
  have ha : 0 < a := lt_min hδ hη
  let S (s : ι) : CompactShrink (P s) (C s) (q s) (a / 2) :=
    (hshrink s _ (half_pos ha)).some
  obtain ⟨e, he, heP⟩ := exists_complementAutomorphism_shrink_pieces hA hPc (hO none).1
    (hO none).2.1 (fun j => (hO j).2.2) hdis hp hpon hpoff hC hCO S ha
  refine ⟨g.comp e, fun x hx => ?_, fun i => ⟨T i, ?_, ?_, ?_, ?_⟩⟩
  · change dist (g.toFun (e.toFun x)) x < ε
    have h₁ := hclose x hx _ ((he x hx).trans_le (min_le_left _ _))
    have h₂ := hg x hx
    linarith [dist_triangle (g.toFun (e.toFun x)) (g.toFun x) x]
  · exact hY.image_of_continuousOn ((τ i).inv_diff.continuousOn.mono hYM)
  · exact ((τ i).inv_mem.mono_left hYM).image_subset
  · rintro _ ⟨x, hx, rfl⟩
    have hxu : ∀ j, x ∈ P (i, j) → g.toFun (e.toFun x) ∈ U i := by
      intro j hxj
      have hb : e.toFun x ∈ ball (q (i, j)) a := heP (i, j) hxj
      exact (hrsub (i, j) (ball_subset_ball ((min_le_right _ _).trans (hsmall (i, j)).le) hb)).2
    have hsplit : T i = P (i, false) ∪ P (i, true) := image_union _ _ _
    rcases hsplit ▸ hx with hh | hh
    · exact hxu false hh
    · exact hxu true hh
  · have hdiff : Differentiable ℂ (τ i).invFun := by
      change Differentiable ℂ (fun x : Point 2 => pointPair (x 0) (x 1 - b i))
      exact differentiable_pointPair (differentiable_apply 0) ((differentiable_apply 1).sub_const _)
    exact ⟨(τ i).invFun 0, image_polynomialHull_subset hdiff hY (mem_image_of_mem _ hz), rfl⟩

private theorem not_main_of_clopenInterpolation
    (hŠ : BanachClopenInterpolation) :
    ¬ (type_of% @OMA.S_mo_332892.main) := by
  apply not_main_of_relative_compact_placement
  intro f hf R r S hR hr hS ε hε
  classical
  let A := f '' closedBall (0 : Point 2) R
  let indices := {c // c ∈ S}
  let e := Fintype.equivFin indices
  let u (i : Fin (Fintype.card indices)) := (e.symm i).val
  have hAc : IsCompact A := (isCompact_closedBall _ _).image hf.1.1.continuous
  have hAne : A.Nonempty := ⟨f 0, mem_image_of_mem _ (mem_closedBall_self hR.le)⟩
  have hAM : A ⊆ hyperplaneComplement := (image_subset_range _ _).trans hf.2.1
  have hAHull : relativeHolomorphicHull hyperplaneComplement A = A := by
    have he := hf.2.2 (closedBall (0 : Point 2) R) (isCompact_closedBall _ _)
    rw [polynomialHull_closedBall _ hR.le] at he
    exact he
  let U (i : Fin (Fintype.card indices)) := f '' (ball (u i) r \ closedBall 0 R)
  have ho (i : Fin (Fintype.card indices)) : IsOpen (U i) :=
    hf.1.isOpenMap _ (isOpen_ball.sdiff isClosed_closedBall)
  have hne (i : Fin (Fintype.card indices)) : (U i).Nonempty :=
    ⟨f (u i), mem_image_of_mem _ ⟨mem_ball_self hr,
      fun h => (hS (u i) (e.symm i).property).not_ge (mem_closedBall_zero_iff.mp h)⟩⟩
  obtain ⟨_, _, _, _, hleft⟩ := hf.1
  have hUA (i : Fin (Fintype.card indices)) : U i ⊆ hyperplaneComplement \ A := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hf.2.1 (mem_range_self _), ?_⟩
    rintro ⟨y, hy, he⟩
    exact hx.2 (hleft.injective he ▸ hy)
  obtain ⟨g, hg, hY⟩ := exists_complementAutomorphism_place_escaping_hulls
    hŠ hAc hAne hAM hAHull ho hne hUA hε
  refine ⟨g, fun x hx => hg _ (mem_image_of_mem _ hx), fun c hc => ?_⟩
  obtain ⟨Y, hYc, hYM, hsub, hescape⟩ := hY (e ⟨c, hc⟩)
  refine ⟨Y, hYc, hYM, ?_, hescape⟩
  exact hsub.trans (by simpa only [U, u, Equiv.symm_apply_apply] using image_mono sdiff_subset)

private theorem banachClopenInterpolation_of_PrimeHull : BanachClopenInterpolation := by
  intro A _ _ _ S hS
  obtain ⟨q, _, h1, h0⟩ := PrimeHull.shilov (A := A) S hS
  exact ⟨q, h1, h0⟩

end
end OMA.Mo332892

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332892.main) :=
  OMA.Mo332892.not_main_of_clopenInterpolation
    OMA.Mo332892.banachClopenInterpolation_of_PrimeHull
