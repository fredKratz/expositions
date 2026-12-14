import OMAStatements.S_arxiv_2010_03890

open OMA.S_arxiv_2010_03890
open scoped Matrix.Norms.Operator

namespace AlternatingExample

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ

-- D doubles the second coordinate. S sends the first coordinate to the second.
private def D : M := !![1, 0; 0, 2]
private def S : M := !![0, 0; 2, 0]
-- R transfers both coordinates to the first.
private def R : M := !![1, 1; 0, 0]

private noncomputable def inputs : Finset M := by classical exact {D, S}
private noncomputable def controls : Finset M := by classical exact {1, R}

private lemma input_cases {x : M} (h : x ∈ inputs) : x = D ∨ x = S := by
  classical simpa [inputs] using h

private lemma control_cases {x : M} (h : x ∈ controls) : x = 1 ∨ x = R := by
  classical simpa [controls] using h

private lemma DR : D * R = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D, R, Matrix.mul_apply, Fin.sum_univ_two]

private lemma RR : R * R = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R, Matrix.mul_apply, Fin.sum_univ_two]

private lemma stable_bound (p : ℕ → M) (N : ℕ) (h : ∀ n ≥ N, p n = p N) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖p n‖ ≤ C := by
  let total := ∑ i ∈ Finset.range (N + 1), ‖p i‖
  have small (i : ℕ) (hi : i ≤ N) : ‖p i‖ ≤ total :=
    Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_range.mpr (by omega))
  have ht : 0 ≤ total := (norm_nonneg _).trans (small N le_rfl)
  refine ⟨total + 1, by linarith, fun n => ?_⟩
  rcases le_total n N with hn | hn
  · linarith [small n hn]
  · rw [h n hn]
    linarith [small N le_rfl]

private lemma pointwise (a : ℕ → M) (ha : ∀ n, a n ∈ inputs) :
    ∃ C : ℝ, 0 < C ∧ HasResponse controls a C := by
  classical
  by_cases tail : ∃ N, ∀ n ≥ N, a n = D
  · obtain ⟨N, hN⟩ := tail
    let p := prefixProduct a (fun _ => R)
    have step (n : ℕ) (hn : N ≤ n) : p (n+1) = R * p n := by
      simp [p, prefixProduct, hN n hn, DR]
    have constancy (n : ℕ) (hn : N+1 ≤ n) : p n = p (N+1) := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        rw [step n (by omega), ih, step N le_rfl, ← Matrix.mul_assoc, RR]
    obtain ⟨C, hC, hb⟩ := stable_bound p (N+1) constancy
    exact ⟨C, hC, fun _ => R, by simp [controls], fun k => hb (k+1)⟩
  · push Not at tail
    have hits (N : ℕ) : ∃ n ≥ N, a n = S := by
      obtain ⟨n, hn, hd⟩ := tail N
      exact ⟨n, hn, (input_cases (ha n)).resolve_left hd⟩
    obtain ⟨i, _, hi⟩ := hits 0
    obtain ⟨j, hj, hjS⟩ := hits (i+1)
    let p := prefixProduct a (fun _ => (1 : M))
    have step (n : ℕ) : p (n+1) = a n * p n := by simp [p, prefixProduct]
    have row (n : ℕ) (hn : i+1 ≤ n) : ∀ c, p n 0 c = 0 := by
      induction n, hn using Nat.le_induction with
      | base => simp [step, hi, S, Matrix.mul_apply, Fin.sum_univ_two]
      | succ n _ ih =>
        rcases input_cases (ha n) with h | h <;>
          simp [step, h, D, S, Matrix.mul_apply, Fin.sum_univ_two, ih]
    have killed : p (j+1) = 0 := by
      ext r c
      fin_cases r <;> simp [step, hjS, S, Matrix.mul_apply, Fin.sum_univ_two, row j hj]
    have constancy (n : ℕ) (hn : j+1 ≤ n) : p n = p (j+1) := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n _ ih => rw [step, ih, killed, Matrix.mul_zero]
    obtain ⟨C, hC, hb⟩ := stable_bound p (j+1) constancy
    exact ⟨C, hC, fun _ => 1, by simp [controls], fun k => hb (k+1)⟩

-- One entry is bounded by its absolute row sum, hence by the operator norm.
private lemma entry_le (P : M) (r : Fin 2) : P r 0 ≤ ‖P‖ := by
  have h₁ : ‖P r 0‖₊ ≤ ∑ j, ‖P r j‖₊ := by
    rw [Fin.sum_univ_two]
    exact le_self_add
  have h₂ := Finset.le_sup (f := fun i => ∑ j, ‖P i j‖₊) (Finset.mem_univ r)
  have h := h₁.trans h₂
  rw [← Matrix.linfty_opNNNorm_def] at h
  exact (le_abs_self _).trans (show ‖P r 0‖ ≤ ‖P‖ from h)

-- The two possible effects of an input D on the first column.
private lemma d_step (b P : M) (hb : b ∈ controls) :
    (((D*b)*P) 0 0 = P 0 0 ∧ ((D*b)*P) 1 0 = 2 * P 1 0) ∨
    (((D*b)*P) 0 0 = P 0 0 + P 1 0 ∧ ((D*b)*P) 1 0 = 0) := by
  rcases control_cases hb with rfl | rfl
  · left
    simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  · right
    rw [DR]
    simp [R, Matrix.mul_apply, Fin.sum_univ_two]

private lemma s_step (b P : M) (hb : b ∈ controls) (hz : P 1 0 = 0) :
    ((S*b)*P) 0 0 = 0 ∧ ((S*b)*P) 1 0 = 2 * P 0 0 := by
  rcases control_cases hb with rfl | rfl <;>
    simp [S, R, Matrix.mul_apply, Fin.sum_univ_two, hz]

private def spaced (L n : ℕ) : M := if n % (L+1) = 0 then S else D

private lemma no_uniform (C : ℝ) : ∃ a : ℕ → M, (∀ n, a n ∈ inputs) ∧
    ¬ HasResponse controls a C := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt C
  refine ⟨spaced L, fun n => ?_, ?_⟩
  · by_cases h : n % (L+1) = 0 <;> simp [spaced, inputs, h]
  rintro ⟨b, hb, hbound⟩
  let p := prefixProduct (spaced L) b
  let t (k : ℕ) := k * (L+1)
  have spike (k : ℕ) : spaced L (t k) = S := by simp [spaced, t]
  have gap (k j : ℕ) (hj : j < L) : spaced L (t k + 1 + j) = D := by
    have hr : (1+j) % (L+1) = 1+j := Nat.mod_eq_of_lt (by omega)
    simp [spaced, t, Nat.add_assoc, Nat.mul_add_mod_self_right, hr]
  have step (n : ℕ) : p (n+1) = (spaced L n * b n) * p n := rfl
  have bound (n : ℕ) : p (n+1) 1 0 ≤ C := (entry_le _ _).trans (hbound n)
  -- At successive spikes the second coordinate must at least double.
  have growth (k : ℕ) : p (t k+1) 0 0 = 0 ∧ (k : ℝ)+1 ≤ p (t k+1) 1 0 := by
    induction k with
    | zero =>
      have hs := s_step (b 0) (1 : M) (hb 0) (by simp)
      simpa [t, step, spaced, p, prefixProduct] using
        (show ((S * b 0) * (1:M)) 0 0 = 0 ∧ (0:ℝ)+1 ≤ ((S * b 0) * (1:M)) 1 0 by
          rw [hs.1, hs.2]; norm_num)
    | succ k ih =>
      -- While D is repeated, either a reset has occurred, or the second
      -- coordinate continues to grow at each step.
      have during (j : ℕ) (hj : j ≤ L) :
          ((k:ℝ)+1 ≤ p (t k+1+j) 0 0 ∧ p (t k+1+j) 1 0 = 0) ∨
          (p (t k+1+j) 0 0 = 0 ∧ (k:ℝ)+1+j ≤ p (t k+1+j) 1 0) := by
        induction j with
        | zero => right; simpa using ih
        | succ j rec =>
          have hd := d_step (b (t k+1+j)) (p (t k+1+j)) (hb _)
          rw [show t k+1+(j+1) = (t k+1+j)+1 by omega, step, gap k j (by omega)]
          push_cast
          rcases rec (by omega) with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
            rcases hd with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] <;>
            first | left; constructor <;> linarith | right; constructor <;> linarith
      have next : t (k+1) = t k+1+L := by dsimp [t]; ring
      obtain h | h := during L le_rfl
      · have hs := s_step _ (p (t (k+1))) (hb (t (k+1))) (by rw [next]; exact h.2)
        rw [step, spike, hs.1, hs.2, next]
        push_cast
        exact ⟨rfl, by linarith [h.1]⟩
      · have he : t k+1+L = (t k+L)+1 := by omega
        rw [he] at h
        linarith [h.2, bound (t k+L)]
  linarith [(growth L).2, bound (t L)]

private theorem counterexample : ¬ (type_of% @OMA.S_arxiv_2010_03890.main) := by
  intro general
  obtain ⟨C, _, hC⟩ := general 2 2 (by decide) (by decide) inputs controls pointwise
  obtain ⟨a, ha, hf⟩ := no_uniform C
  exact hf (hC a ha)

end AlternatingExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2010_03890.main) :=
  AlternatingExample.counterexample
