import OMAStatements.S_arxiv_2101_03538
import Mathlib

namespace OMA.Sol_arxiv_2101_03538

open OMA.S_arxiv_2101_03538

/-- A two-dimensional representation with `n = 2`: `t ↦ T`, every braid generator `↦ -1`,
the singular generator `↦ P`. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def T : Mat := !![1, 0; 0, -1]
def P : Mat := !![1, 1; 1, 1]

lemma TT : T * T = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]

def img : Generator 2 → Mat
  | .loop _ => T
  | .crossing (.braid _ _) => -1
  | .crossing (.singular _) => P

noncomputable def rho0 : Free 2 →ₐ[ℂ] Mat := FreeAlgebra.lift ℂ img

lemma rho0_t (b : Bool) : rho0 (t 2 b) = T := by
  simp [rho0, t, img]

lemma rho0_g (i : Fin (2 - 1)) (b : Bool) : rho0 (g i b) = -1 := by
  simp [rho0, g, img]

lemma rho0_p (i : Fin (2 - 1)) : rho0 (p i) = P := by
  simp [rho0, p, img]

lemma fin1_eq (i j : Fin (2 - 1)) : i = j := by
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  omega

lemma rho0_rel (q : ℂˣ) : ∀ ⦃x y : Free 2⦄, Relations q 2 x y → rho0 x = rho0 y := by
  intro x y h
  cases h with
  | tInv b => simp only [map_mul, map_one, rho0_t, TT]
  | gInv i b => simp only [map_mul, map_one, rho0_g]; simp
  | gFar i j h =>
      exfalso
      have := fin1_eq i j
      subst this
      unfold farApart at h
      omega
  | braid i j h =>
      exfalso
      have := fin1_eq i j
      subst this
      unfold adjacent at h
      omega
  | pFar i j h =>
      exfalso
      have := fin1_eq i j
      subst this
      unfold farApart at h
      omega
  | gPFar i j h =>
      exfalso
      have := fin1_eq i j
      subst this
      unfold farApart at h
      omega
  | gPSame i => simp only [map_mul, rho0_g, rho0_p]; simp
  | mixed i j h =>
      exfalso
      have := fin1_eq i j
      subst this
      unfold adjacent at h
      omega
  | tGFar i h =>
      exfalso
      have := i.isLt
      omega
  | tPFar i h =>
      exfalso
      have := i.isLt
      omega
  | tBraid i h => simp only [map_mul, rho0_t, rho0_g]; simp [TT]
  | tMixed i h =>
      simp only [map_mul, rho0_t, rho0_g, rho0_p]
      simp only [mul_neg, neg_mul, mul_one]
      rw [TT, mul_assoc, TT]
      simp
  | quadratic i =>
      simp only [map_mul, map_add, AlgHom.commutes, rho0_g]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp only [mul_neg, mul_one, neg_neg]
      rw [neg_add_eq_sub, ← sub_smul]
      simp

noncomputable def rho (q : ℂˣ) : Hecke q 2 →ₐ[ℂ] Mat :=
  RingQuot.liftAlgHom ℂ ⟨rho0, rho0_rel q⟩

lemma rho_word (q : ℂˣ) (w : List (Generator 2)) :
    rho q (word q w) = (w.map img).prod := by
  unfold word
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [rho, RingQuot.liftAlgHom_mkAlgHom_apply, rho0]

/-- Words with no singular generator map into `span {1, T}`. -/
lemma prod_mem_S (w : List (Generator 2)) (hw : ∀ x ∈ w, degree x = 0) :
    (w.map img).prod ∈ Submodule.span ℂ ({1, T} : Set Mat) := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil]; exact Submodule.subset_span (by simp)
  | cons x w ih =>
    have ih' := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have hx := hw x (by simp)
    rw [List.map_cons, List.prod_cons]
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp ih'
    rw [← hab]
    apply Submodule.mem_span_pair.mpr
    rcases x with b' | c
    · refine ⟨b, a, ?_⟩
      simp only [img, mul_add, mul_smul_comm, mul_one, TT]
      abel
    · rcases c with ⟨i, b'⟩ | i
      · refine ⟨-a, -b, ?_⟩
        simp only [img, neg_mul, one_mul, neg_smul]
        abel
      · simp [degree, crossingDegree] at hx

lemma prod_cross0 (w : List (Crossing 2)) (hw : (w.map crossingDegree).sum = 0) :
    ((w.map Generator.crossing).map img).prod ∈ Submodule.span ℂ ({1} : Set Mat) := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil]; exact Submodule.subset_span (by simp)
  | cons c w ih =>
    rw [List.map_cons, List.sum_cons] at hw
    rcases c with ⟨i, b⟩ | i
    · simp only [crossingDegree, zero_add] at hw
      have := ih hw
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp this
      apply Submodule.mem_span_singleton.mpr
      refine ⟨-a, ?_⟩
      simp only [List.map_cons, List.prod_cons, img, ← ha]
      simp
    · simp [crossingDegree] at hw

lemma prod_cross1 (w : List (Crossing 2)) (hw : (w.map crossingDegree).sum = 1) :
    ((w.map Generator.crossing).map img).prod ∈ Submodule.span ℂ ({P} : Set Mat) := by
  induction w with
  | nil => simp at hw
  | cons c w ih =>
    rw [List.map_cons, List.sum_cons] at hw
    rcases c with ⟨i, b⟩ | i
    · simp only [crossingDegree, zero_add] at hw
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (ih hw)
      apply Submodule.mem_span_singleton.mpr
      refine ⟨-a, ?_⟩
      simp only [List.map_cons, List.prod_cons, img, ← ha]
      simp
    · simp only [crossingDegree] at hw
      have hw0 : (w.map crossingDegree).sum = 0 := by omega
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (prod_cross0 w hw0)
      apply Submodule.mem_span_singleton.mpr
      refine ⟨a, ?_⟩
      simp only [List.map_cons, List.prod_cons, img, ← ha]
      simp

lemma loopPower_deg (prime : Bool) (i : Fin 2) (k : ℤ) :
    ∀ x ∈ loopPower prime i k, degree x = 0 := by
  intro x hx
  simp only [loopPower, List.mem_flatten, List.mem_replicate] at hx
  obtain ⟨l, ⟨_, rfl⟩, hx⟩ := hx
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (⟨j, _, rfl⟩ | rfl) | ⟨j, _, rfl⟩ <;> rfl

def W : Submodule ℂ Mat := Submodule.span ℂ ({P, T * P} : Set Mat)

lemma cand_le (q : ℂˣ) (prime : Bool) :
    Submodule.span ℂ (candidates q 2 1 prime) ≤ W.comap (rho q).toLinearMap := by
  rw [Submodule.span_le]
  rintro v ⟨ks, a, _, ha, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply]
  rw [map_mul, rho_word]
  have h1 : ((ks.flatMap fun (i, k) => loopPower prime i k).map img).prod ∈
      Submodule.span ℂ ({1, T} : Set Mat) := by
    apply prod_mem_S
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨e, _, he⟩ := hx
    exact loopPower_deg prime e.1 e.2 x he
  have h2 : rho q a ∈ Submodule.span ℂ ({P} : Set Mat) := by
    have hle : typeA q 2 1 ≤ (Submodule.span ℂ ({P} : Set Mat)).comap (rho q).toLinearMap := by
      rw [typeA, Submodule.span_le]
      rintro v ⟨w, hw, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply]
      rw [rho_word]
      exact prod_cross1 w hw
    exact hle ha
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp h1
  obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp h2
  rw [← hαβ, ← hγ]
  apply Submodule.mem_span_pair.mpr
  refine ⟨α * γ, β * γ, ?_⟩
  simp only [add_mul, smul_mul_smul_comm, one_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [smul_add, smul_smul, smul_smul, mul_comm γ α, mul_comm γ β]

lemma PT_not_mem : P * T ∉ W := by
  intro h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp h
  have h1 := congrFun (congrFun hab 0) 0
  have h2 := congrFun (congrFun hab 0) 1
  simp [P, T, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  rw [h1] at h2
  norm_num at h2

end OMA.Sol_arxiv_2101_03538

open OMA.Sol_arxiv_2101_03538 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_03538.main) := by
  intro h
  have hspan := h 1 2 1 (by norm_num) false
  set v : OMA.S_arxiv_2101_03538.Hecke 1 2 :=
    OMA.S_arxiv_2101_03538.word 1
      [OMA.S_arxiv_2101_03538.Generator.crossing
        (OMA.S_arxiv_2101_03538.Crossing.singular ⟨0, by norm_num⟩),
       OMA.S_arxiv_2101_03538.Generator.loop false] with hv
  have hmem : v ∈ OMA.S_arxiv_2101_03538.component 1 2 1 := by
    apply Submodule.subset_span
    exact ⟨_, rfl, rfl⟩
  rw [← hspan] at hmem
  have := cand_le 1 false hmem
  change rho 1 v ∈ W at this
  rw [hv, rho_word] at this
  apply PT_not_mem
  simpa [img] using this
