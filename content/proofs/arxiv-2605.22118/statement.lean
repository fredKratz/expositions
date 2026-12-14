import Mathlib

open Function
open scoped BigOperators

namespace OMA.S_arxiv_2605_22118

abbrev Index (d : Fin 3 → ℕ) := (i : Fin 3) → Fin (d i)
abbrev Tensor (d : Fin 3 → ℕ) := Index d → ℂ
abbrev VectorTuple (d : Fin 3 → ℕ) := (i : Fin 3) → Fin (d i) → ℂ

def decomposable {d : Fin 3 → ℕ} (x : VectorTuple d) : Tensor d :=
  fun I => ∏ i : Fin 3, x i (I i)

/-- Contract against the two tuple vectors in the other factors. -/
def contraction {d : Fin 3 → ℕ} (T : Tensor d) (x : VectorTuple d)
    (i : Fin 3) (p : Fin (d i)) : ℂ :=
  ∑ I : Index d, if I i = p then
    T I * (∏ j ∈ Finset.univ.erase i, x j (I j)) else 0

def IsSingular {d : Fin 3 → ℕ} (T : Tensor d) (x : VectorTuple d) : Prop :=
  (∀ i, x i ≠ 0) ∧
    ∀ i, ∃ c : ℂ, ∀ p : Fin (d i), contraction T x i p = c * x i p

def singularSpan {d : Fin 3 → ℕ} (T : Tensor d) : Submodule ℂ (Tensor d) :=
  Submodule.span ℂ {U | ∃ x : VectorTuple d, IsSingular T x ∧ decomposable x = U}

/-- The linear equations defining the critical space. -/
def InCriticalSpace {d : Fin 3 → ℕ} (T U : Tensor d) : Prop :=
  ∀ (i : Fin 3) (p q : Fin (d i)), p < q →
    (∑ I : Index d, if I i = p then
      T I * U (update I i q) - T (update I i q) * U I else 0) = 0

def criticalSpace {d : Fin 3 → ℕ} (T : Tensor d) : Submodule ℂ (Tensor d) where
  carrier := {U | InCriticalSpace T U}
  zero_mem' := by
    intro i p q hpq
    simp
  add_mem' := by
    intro U V hU hV i p q hpq
    have h : (∑ I : Index d, ((if I i = p then
        T I * U (update I i q) - T (update I i q) * U I else 0) +
        (if I i = p then T I * V (update I i q) - T (update I i q) * V I else 0))) = 0 := by
      rw [Finset.sum_add_distrib, hU i p q hpq, hV i p q hpq, add_zero]
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro I hI
    split_ifs
    · simp only [Pi.add_apply]
      ring
    · simp
  smul_mem' := by
    intro c U hU i p q hpq
    have h := congrArg (fun z : ℂ => c * z) (hU i p q hpq)
    simp only [mul_zero, Finset.mul_sum] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro I hI
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp

def format (a b : ℕ) : Fin 3 → ℕ :=
  ![a + 1, b + 1, a + b + 2]

def exceptional (a b : ℕ) : Prop :=
  (a = 2 ∧ (b = 2 ∨ b = 3 ∨ b = 4)) ∨ (b = 2 ∧ (a = 3 ∨ a = 4))

def codimensionFormula (a b : ℕ) : ℕ :=
  (a + b - 1).choose a * (a + b - 1).choose b -
    (a + b - 2).choose a * (a + b - 2).choose b * (a + b + 2)

/-- Conjecture 7.2 of Turatti and Ventura. A nonzero polynomial describes a
nonempty Zariski-open set of tensors where the conclusion holds. -/
theorem main : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
    ∃ P : MvPolynomial (Index (format a b)) ℂ, P ≠ 0 ∧
      ∀ T : Tensor (format a b), MvPolynomial.eval T P ≠ 0 →
        (exceptional a b →
          Module.finrank ℂ (criticalSpace T) =
            Module.finrank ℂ (singularSpan T) + codimensionFormula a b) ∧
        (¬ exceptional a b → singularSpan T = criticalSpace T) := by
  sorry

end OMA.S_arxiv_2605_22118
