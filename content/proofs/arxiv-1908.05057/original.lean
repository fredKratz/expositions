import OMAStatements.S_arxiv_1908_05057

import Mathlib

/-!
# A nonrigid simple Lie algebra

Proof by FelixGraeber. In response to Conjecture 1 of H. Abchir, F.-E. Abid
and M. Boucetta (arXiv:1908.05057). The statement was formalized by marcusbuffett.
Conjugate traceless real three-by-three matrices by exp(x+x^2). The two
simple-root spaces distinguish this operation from every scalar adjoint exponential.
-/

section
noncomputable section
namespace FelixRack

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev TraceV := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).ker

def bracket (x y : TraceV) : TraceV :=
  ⟨x.val*y.val-y.val*x.val, by
    change Matrix.trace (x.val*y.val-y.val*x.val) = 0
    rw [Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]⟩

def rootUnit (i j : Fin 3) (ne : i ≠ j) : TraceV :=
  ⟨Matrix.single i j 1, Matrix.trace_single_eq_of_ne i j 1 ne⟩

private lemma entry_bracket_unit (i j : Fin 3) (h : i ≠ j) (y : TraceV) :
    (bracket (rootUnit i j h) y).val i j = y.val j j - y.val i i := by
  change (Matrix.single i j (1:ℝ) * (y.val:Mat3) : Mat3) i j - ((y.val:Mat3) * Matrix.single i j (1:ℝ) : Mat3) i j = _
  simp [Matrix.single_mul_apply_same,Matrix.mul_single_apply_same]

private lemma ad_twice (i j : Fin 3) (h : i≠j) (y : TraceV) :
    bracket (rootUnit i j h) (bracket (rootUnit i j h) y) =
      (-2*y.val j i) • rootUnit i j h := by
  apply Subtype.ext
  let E : Mat3 := Matrix.single i j 1
  have hsq : E*E = 0 := Matrix.single_mul_single_of_ne _ _ _ _ h.symm _
  have he : E*y.val*E = (y.val j i) • E := by
    simp [E,Matrix.single_mul_mul_single,Matrix.smul_single]
  change E*(E*y.val-y.val*E)-(E*y.val-y.val*E)*E = (-2*y.val j i) • E
  rw [mul_sub,sub_mul,←mul_assoc E E,←mul_assoc E y.val, mul_assoc y.val E,hsq,zero_mul,mul_zero,sub_zero,zero_sub,he]
  module

private lemma unit_from_entry (I : Submodule ℝ TraceV)
    (closed : ∀ x y, y∈I → bracket x y ∈ I)
    (i j : Fin 3) (h : i≠j) {y : TraceV} (hy : y∈I) (hn : y.val j i≠0) :
    rootUnit i j h ∈ I := by
  have hm := closed (rootUnit i j h) _ (closed (rootUnit i j h) y hy)
  rw [ad_twice] at hm
  have hn' : -2*y.val j i ≠ 0 := mul_ne_zero (by norm_num) hn
  simpa only [smul_smul,inv_mul_cancel₀ hn',one_smul] using I.smul_mem (-2*y.val j i)⁻¹ hm

private lemma h_diag (i j : Fin 3) (h : i≠j) (k : Fin 3) :
    (bracket (rootUnit j i h.symm) (rootUnit i j h)).val k k =
      (if j=k then 1 else 0) - (if i=k then 1 else 0) := by
  change (Matrix.single j i (1:ℝ) * Matrix.single i j 1 : Mat3) k k -
    (Matrix.single i j (1:ℝ) * Matrix.single j i 1 : Mat3) k k = _
  simp [Matrix.single_mul_single_same,Matrix.single_apply]

private lemma unit_spreads (I : Submodule ℝ TraceV)
    (closed : ∀ x y, y∈I → bracket x y ∈ I)
    (i j : Fin 3) (h : i≠j) (hi : rootUnit i j h ∈ I) :
    ∀ a b : Fin 3, ∀ hab : a≠b, rootUnit a b hab ∈ I := by
  intro a b hab
  let H := bracket (rootUnit j i h.symm) (rootUnit i j h)
  have hH : H∈I := closed _ _ hi
  have hne : H.val a a ≠ H.val b b := by
    simp only [H,h_diag]
    have distinguish (i j a b : Fin 3) (h : i≠j) (hab : a≠b) :
        ((if j=a then (1:ℝ) else 0)-(if i=a then 1 else 0)) ≠
          ((if j=b then 1 else 0)-(if i=b then 1 else 0)) := by
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        first | exact (h rfl).elim | exact (hab rfl).elim | norm_num
    exact distinguish i j a b h hab
  apply unit_from_entry I closed a b hab (closed (rootUnit b a hab.symm) H hH)
  rw [entry_bracket_unit]
  exact sub_ne_zero.mpr hne


private lemma diagonal_sum_zero (y : TraceV) :
    y.val 0 0 + y.val 1 1 + y.val 2 2 = 0 := by
  have h : Matrix.trace y.val = 0 := y.property
  simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_succ,add_assoc] using h

theorem trace_simple (I : Submodule ℝ TraceV)
    (closed : ∀ x y, y∈I → bracket x y ∈ I) : I=⊥ ∨ I=⊤ := by
  classical
  by_cases h : ∃ (i j : Fin 3) (hij : i≠j), rootUnit i j hij ∈ I
  · right
    obtain ⟨i,j,hij,hu⟩ := h
    have allU := unit_spreads I closed i j hij hu
    let u (a b : Fin 3) (h : a≠b) := rootUnit a b h
    have hu' (a b : Fin 3) (h : a≠b) : u a b h ∈ I := allU a b h
    let H (a : Fin 3) (ha : a≠2) := bracket (u a 2 ha) (u 2 a ha.symm)
    have hH (a : Fin 3) (ha : a≠2) : H a ha∈I := closed _ _ (hu' _ _ _)
    apply top_unique
    intro y _
    have hsum := diagonal_sum_zero y
    have rep : y.val 0 1 • u 0 1 (by decide) +
      y.val 0 2 • u 0 2 (by decide) +
      y.val 1 0 • u 1 0 (by decide) +
      y.val 1 2 • u 1 2 (by decide) +
      y.val 2 0 • u 2 0 (by decide) +
      y.val 2 1 • u 2 1 (by decide) +
      y.val 0 0 • H 0 (by decide) +
      y.val 1 1 • H 1 (by decide) = y := by
      apply Subtype.ext
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [u,H,bracket,rootUnit,Matrix.single_apply, Matrix.single_mul_single_same] <;> linarith
    rw [← rep]
    repeat first | apply I.add_mem | exact I.smul_mem _ (hu' _ _ _) | exact I.smul_mem _ (hH _ _)
  · left
    apply bot_unique
    intro y hy
    have off (y : TraceV) (hy : y∈I) (a b : Fin 3) (hab : a≠b) : y.val a b = 0 := by
      by_contra hn
      exact h ⟨b,a,hab.symm,unit_from_entry I closed _ _ hab.symm hy hn⟩
    have same (a b : Fin 3) : y.val a a = y.val b b := by
      by_cases hab : a = b
      · rw [hab]
      have hm := off _ (closed (rootUnit a b hab) y hy) a b hab
      rw [entry_bracket_unit] at hm
      exact (sub_eq_zero.mp hm).symm
    have hs := diagonal_sum_zero y
    have h0 := same 0 2
    have h1 := same 1 2
    change y = 0
    apply Subtype.ext
    ext a b
    change y.val a b = 0
    by_cases hab : a=b
    · subst b
      have hn := same a 2
      linarith
    · exact off _ hy a b hab

end FelixRack
end

section
noncomputable section
open scoped Matrix.Norms.Operator
open NormedSpace
namespace FelixRack

abbrev trK := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).ker

def projection : Mat3 →L[ℝ] TraceV :=
  (trK.projectionOnto _ trK.exists_isCompl.choose_spec).toContinuousLinearMap

lemma project_mem (x : Mat3) (h : x ∈ trK) : (projection x).val = x :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left trK.exists_isCompl.choose_spec ⟨x,h⟩)

abbrev intoM : TraceV →L[ℝ] Mat3 := trK.subtypeL
abbrev mulM := ContinuousLinearMap.mul ℝ Mat3

def adjMap : TraceV →L[ℝ] TraceV →L[ℝ] TraceV :=
  ((ContinuousLinearMap.compL ℝ TraceV Mat3 TraceV) projection).comp
    (((ContinuousLinearMap.compL ℝ TraceV Mat3 Mat3).flip intoM).comp
      ((mulM - mulM.flip).comp intoM))

@[simp] lemma adjMap_apply (x y : TraceV) : adjMap x y = bracket x y := by
  apply Subtype.ext
  change (projection (x.val*y.val - y.val*x.val)).val = _
  exact project_mem _ (bracket x y).property

def phi (x : TraceV) : Mat3 := x.val + x.val^2

def roomAct (a b : Mat3) : TraceV →L[ℝ] TraceV :=
  projection.comp (((mulM.flip b).comp (mulM a)).comp intoM)

def rackMap (x : TraceV) : TraceV →L[ℝ] TraceV :=
  roomAct (exp (phi x)) (exp (-(phi x)))

lemma exp_cancel (a : Mat3) : exp (-a) * exp a = 1 := by
  exact (Matrix.exp_add_of_commute (-a) a (Commute.refl a).neg_left).symm.trans
    (by rw [neg_add_cancel,exp_zero])

lemma exp_cancel' (a : Mat3) : exp a * exp (-a) = 1 := by
  simpa using exp_cancel (-a)

lemma conjugate_mem (x : TraceV) (a : Mat3) : exp a * x.val * exp (-a) ∈ trK := by
  change (exp a * x.val * exp (-a)).trace = 0
  rw [Matrix.trace_mul_cycle, exp_cancel, one_mul]
  exact x.property

@[simp] lemma rackMap_val (x y : TraceV) : (rackMap x y).val =
    exp (x.val+x.val^2)*y.val*exp (-(x.val+x.val^2)) :=
  project_mem _ (conjugate_mem y (phi x))

def liftUnit (x : TraceV) : Mat3ˣ :=
  ⟨exp (phi x), exp (-(phi x)), exp_cancel' _, exp_cancel _⟩

lemma as_conj (x y : TraceV) : (rackMap x y).val =
    (liftUnit x : Mat3) * y.val * (↑(liftUnit x)⁻¹:Mat3) := rackMap_val _ _

lemma equiv_phi (x y : TraceV) : phi (rackMap x y) =
    ↑(liftUnit x) * phi y * (↑(liftUnit x)⁻¹ : Mat3) := by
  change (rackMap x y).val + (rackMap x y).val^2 = _ * (y.val+y.val^2) * _
  rw [as_conj]
  symm
  simp only [mul_add, add_mul, pow_two]
  simp [mul_assoc]

lemma equiv_unit (x y : TraceV) : liftUnit (rackMap x y) =
    liftUnit x * liftUnit y * (liftUnit x)⁻¹ := by
  apply Units.ext
  change exp (phi (rackMap x y)) = _
  rw [equiv_phi, Matrix.exp_units_conj]
  rfl

lemma rack_zero : rackMap 0 = 1 := by
  ext y : 1
  apply Subtype.ext
  simp

lemma rack_bijective (x : TraceV) : Function.Bijective (rackMap x) := by
  let g := liftUnit x
  constructor
  · intro v w h
    have h' := congrArg Subtype.val h
    rw [as_conj, as_conj] at h'
    apply Subtype.ext
    have := congrArg (fun A : Mat3 => (↑g⁻¹ : Mat3) * A * ↑g) h'
    simpa [g, mul_assoc] using this
  · intro y
    let v : TraceV := ⟨exp (-(phi x))*y.val*exp (phi x), by
      simpa using conjugate_mem y (-(phi x))⟩
    refine ⟨v,Subtype.ext ?_⟩
    rw [as_conj]
    change ↑g * ((↑g⁻¹:Mat3)*y.val*↑g) * (↑g⁻¹:Mat3) = y.val
    simp [mul_assoc]

lemma rack_distrib (x y z : TraceV) :
    rackMap x (rackMap y z) = rackMap (rackMap x y) (rackMap x z) := by
  apply Subtype.ext
  simp only [as_conj,equiv_unit,Units.val_mul,mul_inv_rev,inv_inv]
  simp [mul_assoc]

lemma bracket_simple : OMA.S_arxiv_1908_05057.IsSimpleBracket adjMap := by
  change (∀ x : TraceV, adjMap x x = 0) ∧
    (∀ x y z : TraceV, adjMap x (adjMap y z) = adjMap (adjMap x y) z + adjMap y (adjMap x z)) ∧
    (∃ x y : TraceV, adjMap x y ≠ 0) ∧
    (∀ I : Submodule ℝ TraceV, (∀ x y, y ∈ I → adjMap x y ∈ I) → I = ⊥ ∨ I = ⊤)
  simp_rw [adjMap_apply]
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    simp [bracket]
  · intro x y z
    apply Subtype.ext
    simp only [bracket,Submodule.coe_add]
    noncomm_ring
  · let A := rootUnit 0 1 (by decide)
    let B := rootUnit 1 2 (by decide)
    refine ⟨A,B,fun h => ?_⟩
    have h' := congrArg (fun y : TraceV => y.val 0 2) h
    norm_num [A,B,bracket,rootUnit,Matrix.mul_apply, Fin.sum_univ_three,Matrix.single] at h'
  · exact trace_simple

end FelixRack
end

section
noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace FelixRack

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem radius_comp_top (p : FormalMultilinearSeries ℝ E F)
    (q : FormalMultilinearSeries ℝ F G) (hp : p.radius = ⊤) (hq : q.radius = ⊤) :
    (q.comp p).radius = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨P, _, hP⟩ := p.nnnorm_mul_pow_le_of_lt_radius (r := 2*r) (hp.symm ▸ ENNReal.coe_lt_top)
  obtain ⟨Q, _, hQ⟩ := q.nnnorm_mul_pow_le_of_lt_radius (r := P) (by simp [hq])
  apply (q.comp p).le_radius_of_bound_nnreal Q
  intro n
  have hb (c : Composition n) :
      ‖q.compAlongComposition p c‖₊ * (2*r)^n ≤ Q := by
    calc
      _ ≤ (‖q c.length‖₊ * ∏ i, ‖p (c.blocksFun i)‖₊) * (2*r)^n := by
        gcongr
        exact q.compAlongComposition_nnnorm p c
      _ = ‖q c.length‖₊ * ∏ i, (‖p (c.blocksFun i)‖₊ * (2*r)^(c.blocksFun i)) := by
        simp [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, c.sum_blocksFun, mul_assoc]
      _ ≤ ‖q c.length‖₊ * ∏ _i : Fin c.length, P := by
        gcongr with i
        exact hP _
      _ ≤ Q := by simpa using hQ c.length
  have hsum : (‖q.comp p n‖₊ * r^n) * 2^n ≤ Q * 2^n := by
    calc
      _ = ‖q.comp p n‖₊ * (2*r)^n := by ring
      _ ≤ (∑ c : Composition n, ‖q.compAlongComposition p c‖₊) * (2*r)^n := by
        exact mul_le_mul_of_nonneg_right (nnnorm_sum_le _ _) (by positivity)
      _ = ∑ c : Composition n, ‖q.compAlongComposition p c‖₊ * (2*r)^n := Finset.sum_mul ..
      _ ≤ ∑ _c : Composition n, Q := Finset.sum_le_sum fun c _ => hb c
      _ ≤ Q * 2^n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow, composition_card,
          Nat.cast_ofNat]
        rw [mul_comm Q]
        gcongr
        all_goals norm_num
  exact le_of_mul_le_mul_right hsum (by positivity)

def EntireAt (f : E → F) (x : E) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ E F, HasFPowerSeriesOnBall f p x ⊤

lemma EntireAt.analytic [CompleteSpace F] {f : E → F} {x : E} (hf : EntireAt f x) : AnalyticOnNhd ℝ f univ := by
  obtain ⟨p,hp⟩ := hf
  simpa using hp.analyticOnNhd

lemma EntireAt.comp [CompleteSpace F] [CompleteSpace G] {f : E → F} {g : F → G}
    (hg : EntireAt g (f 0)) (hf : EntireAt f 0) : EntireAt (g ∘ f) 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have hr := radius_comp_top p q (top_unique hp.r_le) (top_unique hq.r_le)
  have hs := (q.comp p).hasFPowerSeriesOnBall (by simp [hr])
  rw [hr] at hs
  obtain ⟨r,hlocal⟩ := hq.hasFPowerSeriesAt.comp hp.hasFPowerSeriesAt
  have hnear : g ∘ f =ᶠ[𝓝 0] (q.comp p).sum := by
    filter_upwards [Metric.eball_mem_nhds (0:E) hlocal.r_pos] with y hy
    simpa using hlocal.sum hy
  have ha : AnalyticOnNhd ℝ (g ∘ f) univ :=
    fun x _ => ((EntireAt.analytic ⟨q,hq⟩) _ (mem_univ _)).comp
      ((EntireAt.analytic ⟨p,hp⟩) x (mem_univ x))
  have h := ha.eq_of_eventuallyEq (EntireAt.analytic ⟨_,hs⟩) hnear
  exact ⟨_, h.symm ▸ hs⟩

lemma EntireAt.clm (f : E →L[ℝ] F) (x : E) : EntireAt f x :=
  ⟨_, f.hasFPowerSeriesOnBall x⟩

lemma EntireAt.add {f g : E → F} {x : E} (hf : EntireAt f x) (hg : EntireAt g x) :
    EntireAt (fun z => f z + g z) x := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  exact ⟨_,hf.add hg⟩

lemma EntireAt.neg {f : E → F} {x : E} (hf : EntireAt f x) : EntireAt (fun z => -f z) x := by
  obtain ⟨_,hf⟩ := hf
  exact ⟨_,hf.neg⟩

lemma EntireAt.bilinear {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace F] [CompleteSpace G] [CompleteSpace H] {f : E → F} {g : E → G}
    (B : F →L[ℝ] G →L[ℝ] H) (hf : EntireAt f 0) (hg : EntireAt g 0) :
    EntireAt (fun z => B (f z) (g z)) 0 := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  apply EntireAt.comp (f := fun z => (f z,g z)) (g := fun z => B z.1 z.2)
  · exact ⟨_,B.hasFPowerSeriesOnBall_bilinear _⟩
  · exact ⟨_,by simpa using hf.prod hg⟩

end FelixRack
end

section
noncomputable section
open NormedSpace
open scoped Matrix.Norms.Operator
namespace FelixRack

private lemma post {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : F →L[ℝ] G) {f : E → F} (h : EntireAt f 0) :
    EntireAt (fun x => B (f x)) 0 :=
  (EntireAt.clm B _).comp h

private theorem analytic_sandwich {V A : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (i : V →L[ℝ] A) (π : A →L[ℝ] V) :
    let m := ContinuousLinearMap.mul ℝ A
    let f := fun x : V => i x + (i x)^2
    let L := fun x : V => π.comp (((m.flip (exp (-(f x)))).comp (m (exp (f x)))).comp i)
    ContDiff ℝ ⊤ L ∧ ∃ p : FormalMultilinearSeries ℝ V (V →L[ℝ] V),
      ∀ x, HasSum (fun n => p n (fun _ => x)) (L x) := by
  intro m f L
  have hι := EntireAt.clm i (0 : V)
  have hφ : EntireAt f 0 := by
    unfold f
    simp only [pow_two]
    exact hι.add (EntireAt.bilinear m hι hι)
  have hzp : f 0 = 0 := by simp [f]
  have hexp : EntireAt (exp : A → A) 0 := ⟨_,exp_hasFPowerSeriesOnBall⟩
  have hg : EntireAt (fun x => exp (f x)) 0 :=
    EntireAt.comp (hzp ▸ hexp) hφ
  have hg' : EntireAt (fun x => exp (-(f x))) 0 :=
    EntireAt.comp (by simpa [hzp] using hexp) hφ.neg
  have hA := post m hg
  have hB := post m.flip hg'
  have hC := EntireAt.bilinear (ContinuousLinearMap.compL ℝ A A A) hB hA
  have hD := post ((ContinuousLinearMap.compL ℝ V A A).flip i) hC
  have hL : EntireAt L 0 := post ((ContinuousLinearMap.compL ℝ V A V) π) hD
  refine ⟨hL.analytic.contDiff,?_⟩
  obtain ⟨p,hp⟩ := hL
  exact ⟨p,fun x => by simpa using hp.hasSum (y:=x) (by simp)⟩

private theorem finiteCompleteRack (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : CompleteSpace V := FiniteDimensional.complete ℝ V

local instance : CompleteSpace TraceV := finiteCompleteRack TraceV

lemma rack_axioms : OMA.S_arxiv_1908_05057.IsAnalyticRack rackMap := by
  have h := analytic_sandwich (V:=TraceV) (A:=Mat3) intoM projection
  exact ⟨rack_zero,rack_bijective,rack_distrib,h.1,h.2⟩

end FelixRack
end

section
noncomputable section
open NormedSpace
open scoped Matrix.Norms.Operator
namespace FelixRack

private lemma tangent_conj {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x y : A) :
    HasDerivAt (fun t : ℝ => exp (t • x+(t • x)^2)*y*exp (-(t • x+(t • x)^2)))
      (x*y-y*x) 0 := by
  let f := fun t : ℝ => t • x+(t • x)^2
  have hlin : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const x
  have hφ : HasDerivAt f x 0 := by
    simpa only [f,Pi.add_def,Pi.mul_def,sq,zero_smul,zero_mul,mul_zero,add_zero] using hlin.add (hlin.mul hlin)
  have h0 : f 0 = 0 := by simp [f]
  have he : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) 0 := hasFDerivAt_exp_zero
  have hg : HasDerivAt (fun t : ℝ => exp (f t)) x 0 := by
    with_unfolding_all exact he.comp_hasDerivAt_of_eq 0 hφ h0.symm
  have hg' : HasDerivAt (fun t : ℝ => exp (-(f t))) (-x) 0 := by
    with_unfolding_all exact he.comp_hasDerivAt_of_eq 0 hφ.neg (by change 0= -f 0; rw [h0,neg_zero])
  have hb := (hg.mul_const y).mul hg'
  change HasDerivAt (fun t : ℝ => exp (f t)*y*exp (-(f t))) _ 0
  simpa [Pi.mul_def,h0,exp_zero,sub_eq_add_neg,add_comm] using hb

lemma tangent_rack : OMA.S_arxiv_1908_05057.HasTangentBracket rackMap adjMap := by
  intro x y
  have hd := tangent_conj (x.val : Mat3) (y.val : Mat3)
  have hp := projection.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  change HasDerivAt (fun t : ℝ => projection
    (exp (phi (t•x))*y.val*exp (-(phi (t•x))))) (adjMap x y) 0
  have heq : projection (bracket x y).val = adjMap x y := by
    rw [adjMap_apply]
    apply Subtype.ext
    exact project_mem _ (bracket x y).property
  rw [← heq]
  exact hp

end FelixRack
end

section
open NormedSpace Matrix
open scoped Matrix.Norms.Operator
noncomputable section
namespace FelixRack

private theorem endTop (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsTopologicalRing (V →L[ℝ] V) := inferInstance

local instance : IsTopologicalRing (TraceV →L[ℝ] TraceV) := endTop TraceV

private theorem finiteComplete (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : CompleteSpace V := FiniteDimensional.complete ℝ V

local instance : CompleteSpace TraceV := finiteComplete TraceV

private lemma exp_on_eigen {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (T : V →L[ℝ] V) (u : V) (c : ℝ) (h : T u = c • u) :
    (exp T) u = Real.exp c • u := by
  have hp (n : ℕ) : (T^n) u = c^n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change T ((T^n) u) = (c * c^n) • u
      rw [ih,map_smul,h,smul_smul,mul_comm]
  have hs := exp_series_hasSum_exp' (𝕂:=ℝ) T
  let ev := ContinuousLinearMap.apply ℝ V u
  have ho := ev.hasSum hs
  have hr := (exp_series_hasSum_exp' (𝕂:=ℝ) c).smul_const u
  rw [←Real.exp_eq_exp_ℝ] at hr
  apply HasSum.unique ho
  apply hr.congr_fun
  intro n
  change (n.factorial : ℝ)⁻¹ • (T^n) u = ((n.factorial : ℝ)⁻¹ • c^n) • u
  rw [hp,smul_smul]
  rfl

private def diagX : TraceV :=
  ⟨Matrix.diagonal ![(1:ℝ),0,-1], by
    change Matrix.trace (Matrix.diagonal ![(1:ℝ),0,-1])=0
    simp [Matrix.trace_diagonal,Fin.sum_univ_succ]⟩

private lemma diag_eigen (i j : Fin 3) (h : i≠j)
    (gap : (![1,0,-1] : Fin 3 → ℝ) i - (![1,0,-1] : Fin 3 → ℝ) j = 1) :
    bracket diagX (rootUnit i j h) = rootUnit i j h := by
  apply Subtype.ext
  ext a b
  change ((Matrix.diagonal ![(1:ℝ),0,-1] * Matrix.single i j 1 : Mat3) a b -
    (Matrix.single i j 1 * Matrix.diagonal ![(1:ℝ),0,-1] : Mat3) a b) = Matrix.single i j 1 a b
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.single_apply]
  by_cases h' : i = a ∧ j = b
  · rcases h' with ⟨rfl,rfl⟩
    simpa using gap
  · simp [h']

private lemma diag_phi : diagX.val + diagX.val^2 = Matrix.diagonal ![(2:ℝ),0,0] := by
  change Matrix.diagonal ![(1:ℝ),0,-1] + (Matrix.diagonal ![(1:ℝ),0,-1])^2 = _
  rw [sq,Matrix.diagonal_mul_diagonal,Matrix.diagonal_add]
  congr 1
  ext i
  fin_cases i <;> norm_num [Matrix.cons_val_succ]

theorem rack_no_scalar (B : TraceV →L[ℝ] TraceV →L[ℝ] TraceV)
    (L : TraceV → TraceV →L[ℝ] TraceV)
    (hb : ∀ x y, B x y = bracket x y)
    (hL : ∀ x y, (L x y).val =
      exp (x.val+x.val^2)*y.val*exp (-(x.val+x.val^2))) :
    ¬ ∃ c : TraceV → ℝ, ∀ x, L x = exp (c x • B x) := by
  rintro ⟨c,hc⟩
  let q := c diagX
  have pick (i j : Fin 3) (h : i≠j)
      (gap : (![1,0,-1] : Fin 3 → ℝ) i - (![1,0,-1] : Fin 3 → ℝ) j = 1) :
      Real.exp q = Real.exp ((![2,0,0] : Fin 3 → ℝ) i) * Real.exp (-(![2,0,0] : Fin 3 → ℝ) j) := by
    let u := rootUnit i j h
    have he : (q • B diagX) u = q • u := by simp [u,hb,diag_eigen i j h gap]
    have hex := exp_on_eigen _ _ _ he
    have he' : L diagX u = Real.exp q • u := (congrArg (fun g : TraceV →L[ℝ] TraceV => g u) (hc diagX)).trans hex
    have hm := congrArg (fun a : TraceV => a.val i j) he'
    change (L diagX u).val i j = Real.exp q * Matrix.single i j (1:ℝ) i j at hm
    rw [hL,diag_phi,Matrix.diagonal_neg,Matrix.exp_diagonal,Matrix.exp_diagonal,
      Matrix.mul_diagonal,Matrix.diagonal_mul] at hm
    simpa [u,rootUnit,←Real.exp_eq_exp_ℝ] using hm.symm
  have h01 := pick 0 1 (by decide) (by norm_num)
  have h12 := pick 1 2 (by decide) (by change (0:ℝ)-(-1)=1; norm_num)
  change Real.exp q = Real.exp 2 * Real.exp (-0) at h01
  change Real.exp q = Real.exp 0 * Real.exp (-0) at h12
  norm_num at h01 h12
  linarith

end FelixRack
end

section
open scoped Matrix.Norms.Operator
open FelixRack
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1908_05057.main) := by
  intro h
  obtain ⟨p,P,F,_,_,_,hF⟩ := h TraceV adjMap bracket_simple rackMap rack_axioms tangent_rack
  exact (rack_no_scalar adjMap rackMap adjMap_apply rackMap_val) ⟨fun x => F (P (fun _ => x)),hF⟩
end
