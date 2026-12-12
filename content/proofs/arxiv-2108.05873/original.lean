import OMAStatements.S_arxiv_2108_05873
import Mathlib

open OMA.S_arxiv_2108_05873

namespace ReverseOrderExample

def unitWeight : Weight 1 := ⟨1, 1, one_mul _, one_mul _, by simp⟩

def J : Mat 3 3 := fun i j => if i.val = j.val then (if i.val = 2 then -1 else 1) else 0

def middleWeight : Weight 3 where
  form := J
  inverse := J
  leftInv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> simp (disch := decide)
  rightInv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> simp (disch := decide)
  hermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.conjTranspose_apply]

def A : Mat 1 3 := fun _ j => if j.val = 0 then 1 else 0
def B : Mat 3 1 := fun _ _ => 1
def X : Mat 3 1 := fun i _ => if i.val = 0 then 1 else 0
def Y : Mat 1 3 := fun _ j => if j.val = 2 then -1 else 1

end ReverseOrderExample

open ReverseOrderExample

set_option maxHeartbeats 2400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_05873.main) := by
  intro claim
  have facts : IsMP unitWeight middleWeight A X ∧ IsMP middleWeight unitWeight B Y ∧
      IsMP unitWeight unitWeight (A * B) (Y * X) := by
    unfold IsMP
    repeat' constructor
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [adj, unitWeight, middleWeight, J, A, B, X, Y, Matrix.conjTranspose_apply,
          Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_one, Matrix.one_apply] <;> simp (disch := decide)
  have h := ((claim 1 3 1 unitWeight middleWeight unitWeight A B X Y facts.1 facts.2.1).mp facts.2.2).1
  have bad := congrArg (fun T : Mat 3 1 => T 1 0) h
  norm_num [adj, unitWeight, middleWeight, J, A, B, X, Y, Matrix.conjTranspose_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_one, Matrix.one_apply] at bad <;> simp (disch := decide) at bad
