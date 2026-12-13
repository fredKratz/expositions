import OMAStatements.S_arxiv_1807_01552
import Mathlib

open OMA.S_arxiv_1807_01552 Matrix
open scoped Matrix.Norms.Operator

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private def r0 : List ℂ := [1, -1, 2, -2]
private noncomputable def a0 : M := !![0, 4; 1 / 4, 0]
private def b0 : M := !![0, 4; 1, 0]

private lemma mz (x : M) : x ∈ zeros r0 M ↔ (x ^ 2 - 1) * (x ^ 2 - 4) = 0 := by
  change _ = 0 ↔ _; simp only [r0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_one, map_neg, map_ofNat]
  exact ⟨fun e => by convert e using 1; noncomm_ring, fun e => by convert e using 1; noncomm_ring⟩

private lemma ha : a0 ^ 2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [a0, sq, mul_apply, Fin.sum_univ_two, one_apply]
private lemma hb : b0 ^ 2 = 4 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [b0, sq, mul_apply, Fin.sum_univ_two, ofNat_apply]
private def U : Set (zeros r0 M) := {z | z.1 ^ 2 = 1}

private lemma hcl : IsClopen U := ⟨isClosed_eq (continuous_subtype_val.pow 2) continuous_const, by
  have he : U = {z | IsUnit (z.1 ^ 2 - 4)} := Set.ext fun z =>
    ⟨fun (hz : z.1 ^ 2 = 1) => by show IsUnit (z.1 ^ 2 - 4); rw [hz, isUnit_iff_isUnit_det]; norm_num [det_fin_two, ofNat_apply, one_apply],
     fun hz => sub_eq_zero.mp (hz.mul_right_cancel (by simpa using (mz z.1).1 z.2))⟩
  rw [he]; exact Units.isOpen.preimage ((continuous_subtype_val.pow 2).sub continuous_const)⟩

private lemma sm : ‖a0 - b0‖ < 1 := by
  rw [linfty_opNorm_def]
  norm_num [Finset.univ_fin2, Fin.sum_univ_two, a0, b0, Matrix.sub_apply, NNReal.coe_max]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1807_01552.main) := by
  intro h
  let x : zeros r0 M := ⟨a0, (mz a0).2 (by simp [ha])⟩
  let y : zeros r0 M := ⟨b0, (mz b0).2 (by simp [hb])⟩
  have hd : y ∉ connectedComponent x := fun hy => by
    have hz := hcl.connectedComponent_subset (show x ∈ U from ha) hy
    change b0 ^ 2 = 1 at hz; rw [hb] at hz
    have := congrArg (fun m : M => m 0 0) hz
    norm_num [ofNat_apply, one_apply] at this
  obtain ⟨u, hu, v, hv, huv, hg⟩ := (h r0 (by norm_num [r0]) (by decide)).1 M x y hd
  have hlt : ‖u - v‖ < 1 := hg.trans_lt sm
  simp [r0] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> first | exact huv rfl | norm_num at hlt
