-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2605_29186

noncomputable section

namespace OMA.Work

open OMA.S_arxiv_2605_29186

def params : Parameters :=
  ⟨1 / 18, 1, 0, 1 / 100, 1 / 30, 1 / 30, 30⟩

def limiter (t : ℝ) : ℝ :=
  min 1 (max 0 (100 * t))

private def u : Grid 3 :=
  fun _ _ => 1

private def v : Grid 3 :=
  fun i _ => if i.val = 0 then 349 / 484 else 329 / 484

private def forcing : Grid 3 :=
  fun i _ => if i.val = 0 then 13 / 5 else -2 / 5

theorem limiter_monotone :
    MonotoneOn limiter (Set.Ici 0) := by
  intro x _ y _ hxy
  unfold limiter
  exact min_le_min le_rfl
    (max_le_max le_rfl
      (mul_le_mul_of_nonneg_left hxy (by norm_num)))

set_option maxHeartbeats 800000 in
theorem limiter_lipschitz :
    LipschitzOnWith (100 : NNReal) limiter (Set.Ici 0) := by
  have hlip : LipschitzWith (100 : NNReal) limiter := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    change |limiter x - limiter y| ≤ 100 * |x - y|
    have h₀ : 0 ≤ |x - y| := abs_nonneg _
    have h₁ : x - y ≤ |x - y| := le_abs_self _
    have h₂ : -(x - y) ≤ |x - y| := neg_le_abs _
    rw [abs_le]
    constructor <;>
      simp only [limiter, min_def, max_def] <;>
      split_ifs at * <;>
      linarith
  exact hlip.lipschitzOnWith

theorem limiter_zero : limiter 0 = 0 := by
  norm_num [limiter]

theorem limiter_range (t : ℝ) :
    limiter t ∈ Set.Icc 0 1 := by
  change
    0 ≤ min 1 (max 0 (100 * t)) ∧
      min 1 (max 0 (100 * t)) ≤ 1
  exact
    ⟨le_min (by norm_num) (le_max_left _ _),
      min_le_left _ _⟩

set_option maxHeartbeats 800000 in
private theorem applied_u :
    applied params limiter u = forcing := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [applied, peclet, baseline, activation, score, value,
      params, limiter, u, forcing]

set_option maxHeartbeats 800000 in
private theorem applied_v :
    applied params limiter v = forcing := by
  funext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [applied, peclet, baseline, activation, score, value,
      params, limiter, v, forcing]

theorem not_unique :
    ¬ (∀ (f a b : Grid 3),
      applied params limiter a = f →
      applied params limiter b = f → a = b) := by
  intro h
  have huv : u = v := h forcing u v applied_u applied_v
  have hzero := congrArg (fun w : Grid 3 => w 0 0) huv
  norm_num [u, v] at hzero

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_29186.main) := by
  intro h
  apply OMA.Work.not_unique
  exact h 3 (by norm_num) OMA.Work.params
    (by norm_num [OMA.Work.params])
    (by norm_num [OMA.Work.params])
    (by norm_num [OMA.Work.params])
    (by norm_num [OMA.Work.params])
    (by norm_num [OMA.Work.params])
    OMA.Work.limiter
    OMA.Work.limiter_monotone
    ⟨100, OMA.Work.limiter_lipschitz⟩
    OMA.Work.limiter_zero
    (fun t _ => OMA.Work.limiter_range t)
