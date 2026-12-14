import OMAStatements.S_mo_129030
import Mathlib

/-!
# Condition (1), expansion and injectivity on the pieces do not give condition (2)

The answer to the precise question of https://mathoverflow.net/questions/129030 is no.

Counterexample (formalized below): `m = 1`, `φ(t) = 3 t² - 2 t` and `J = {0, 1}`. Both points
are fixed by `φ`, and `φ'(0) = -2`, `φ'(1) = 4`, so `φ` is expanding on `J` (with `n = 1`). Take
the trivial topological partition `k = 1`, `U_1 = J`. Then `φ(U_1) = U_1`, so condition (1)
holds, and `φ` is the identity on the closure `J` of `U_1`, hence one-to-one there. But for the
only sequence `1, 1, 1, …` the set `⋂ φ^{-n}(closure U_1)` contains both `0` and `1`, so
condition (2) fails. In `ℝ^1 = EuclideanSpace ℝ (Fin 1)` the map is written
`x ↦ (3 x₀ - 2) • x`, whose derivative at `x` is `v ↦ (3 x₀ - 2) • v + (3 v₀) • x`.

Remark (not formalized, and not needed for the disproof): the failure is not an artefact of
this degenerate example. For `φ(z) = z²` on `ℝ² = ℂ` and `J` the unit circle, the three open
arcs between the cube roots of unity satisfy all the hypotheses, with `J` and the arcs
connected; yet the two distinct points `1` and `exp(2πi/3)` both lie in the closure of the first
arc, and their images under every odd iterate (`1` and `exp(4πi/3)`) both lie in the closure of
the third arc, so they share the sequence `1, 3, 1, 3, …`. Condition (2), which quantifies over
all sequences and uses closures, fails because of such boundary points.
-/

namespace Mo129030Proof

open OMA.S_mo_129030

/-- The map `x ↦ (3 x₀ - 2) x` on `ℝ^1`, that is `t ↦ 3 t² - 2 t`. -/
noncomputable def phi : E 1 → E 1 := fun x => (3 * x 0 - 2) • x

/-- The point `1` of `ℝ^1`. -/
noncomputable def e : E 1 := EuclideanSpace.single 0 1

/-- The invariant set `{0, 1}`. -/
def J : Set (E 1) := {0, e}

theorem e_apply : e 0 = 1 := by simp [e]

theorem e_ne_zero : (0 : E 1) ≠ e := by
  intro h
  have := congrFun (congrArg (fun x : E 1 => (x : Fin 1 → ℝ)) h) 0
  simp [e] at this

theorem phi_zero : phi 0 = 0 := by simp [phi]

theorem phi_e : phi e = e := by
  simp only [phi, e_apply]
  norm_num

theorem phi_fixed {x : E 1} (hx : x ∈ J) : phi x = x := by
  rcases hx with rfl | hx
  · exact phi_zero
  · rw [Set.mem_singleton_iff.mp hx]; exact phi_e

theorem eq_smul_e (v : E 1) : v = v 0 • e := by
  ext i
  fin_cases i
  simp [e]

theorem hasFDerivAt_phi (x : E 1) :
    HasFDerivAt phi ((3 * x 0 - 2) • ContinuousLinearMap.id ℝ (E 1) +
      ((3 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ)).smulRight x) x := by
  have hc : HasFDerivAt (fun y : E 1 => 3 * y 0 - 2)
      ((3 : ℝ) • (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ)) x :=
    (((EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).hasFDerivAt).const_mul 3).sub_const 2
  exact hc.smul (hasFDerivAt_id x)

theorem fderiv_phi (x v : E 1) :
    fderiv ℝ phi x v = (3 * x 0 - 2) • v + (3 * v 0) • x := by
  rw [(hasFDerivAt_phi x).fderiv]
  simp

theorem contDiff_phi : ContDiff ℝ 1 phi := by
  unfold phi
  fun_prop

theorem expanding_phi : Expanding phi J := by
  refine ⟨1, ?_⟩
  intro x hx v hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [Function.iterate_one, fderiv_phi]
  rcases hx with rfl | hx
  · have h0 : (3 * (0 : E 1) 0 - 2) • v + (3 * v 0) • (0 : E 1) = (-2 : ℝ) • v := by
      simp
    rw [h0, norm_smul]
    norm_num
    linarith
  · rw [Set.mem_singleton_iff.mp hx]
    have h1 : (3 * e 0 - 2) • v + (3 * v 0) • e = (4 : ℝ) • v := by
      rw [e_apply]
      conv_rhs => rw [eq_smul_e v]
      conv_lhs => rw [eq_smul_e v]
      simp only [smul_smul, e_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
      rw [← add_smul]
      congr 1
      ring
    rw [h1, norm_smul]
    norm_num
    linarith

theorem closure_J : closure J = J :=
  ((Set.finite_singleton e).insert 0).isClosed.closure_eq

theorem image_J : phi '' J = J := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [phi_fixed hx]; exact hx
  · intro x hx
    exact ⟨x, hx, phi_fixed hx⟩

theorem mem_inter {x : E 1} (hx : x ∈ J) : x ∈ ⋂ n : ℕ, phi^[n] ⁻¹' closure J := by
  refine Set.mem_iInter.mpr (fun n => ?_)
  show phi^[n] x ∈ closure J
  rw [Function.iterate_fixed (phi_fixed hx) n]
  exact subset_closure hx

theorem no_main : ¬ (type_of% @OMA.S_mo_129030.main) := by
  intro h
  have key := h 1 phi J 1 (fun _ => J) contDiff_phi
    ((Set.finite_singleton e).insert 0).isCompact image_J expanding_phi
    ⟨fun _ => ⟨Set.univ, isOpen_univ, (Set.univ_inter J).symm⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun x hx => Set.mem_iUnion.mpr ⟨0, subset_closure hx⟩⟩
    (fun _ _ => Or.inr (by
      intro x hx
      exact ⟨x, hx, phi_fixed hx⟩))
    (fun _ => by
      rw [closure_J]
      intro x hx y hy hxy
      rwa [phi_fixed hx, phi_fixed hy] at hxy)
    (fun _ => 0)
  exact e_ne_zero
    (key (mem_inter (Set.mem_insert 0 _)) (mem_inter (Set.mem_insert_of_mem 0 rfl)))

end Mo129030Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129030.main) :=
  Mo129030Proof.no_main
