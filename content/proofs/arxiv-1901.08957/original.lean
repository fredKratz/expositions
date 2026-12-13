import OMAStatements.S_arxiv_1901_08957
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #186581 by xor2k.

namespace H1901
open OMA.S_arxiv_1901_08957

lemma pot_le (α r₀ d : ℝ) (hα : 0 < α) (hd : 0 ≤ d) :
    potential α r₀ d ≤ (Real.exp (α * r₀) - 2) * Real.exp (-(α * d)) := by
  unfold potential
  have h1 : Real.exp (-(2 * α * d)) ≤ Real.exp (-(α * d)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have := Real.exp_pos (α * r₀)
  nlinarith

lemma pot_abs (α r₀ d : ℝ) (hα : 0 < α) (hd : 0 ≤ d) :
    |potential α r₀ d| ≤ (Real.exp (α * r₀) + 2) * Real.exp (-(α * d)) := by
  unfold potential
  have h1 : Real.exp (-(2 * α * d)) ≤ Real.exp (-(α * d)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have := Real.exp_pos (α * r₀)
  have := Real.exp_pos (-(2 * α * d))
  have := Real.exp_pos (-(α * d))
  rw [abs_le]; constructor <;> nlinarith

lemma sumZ (k : ℝ) (hk : 0 < k) : Summable (fun a : ℤ => Real.exp (-(k * |(a:ℝ)|))) := by
  have hg : Summable (fun n : ℕ => Real.exp (-k) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by simpa using Real.exp_lt_exp.mpr (show -k < 0 by linarith))
  apply Summable.of_nat_of_neg
  · refine hg.congr (fun n => ?_)
    rw [← Real.exp_nat_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; ring_nf
  · refine hg.congr (fun n => ?_)
    rw [← Real.exp_nat_mul]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; ring_nf

noncomputable def gZ (k : ℝ) (a : ℤ) : ℝ := Real.exp (-(k * |(a:ℝ)|))

lemma sum3 (k : ℝ) (hk : 0 < k) :
    Summable (fun n : Index => gZ k n.1 * (gZ k n.2.1 * gZ k n.2.2)) := by
  have h : Summable (fun x => ‖gZ k x‖) := by
    simpa [gZ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using sumZ k hk
  have h2 : Summable (fun x : ℤ × ℤ => ‖gZ k x.1 * gZ k x.2‖) := by
    have := summable_mul_of_summable_norm h h
    simpa [Real.norm_eq_abs, abs_mul, gZ, abs_of_pos (Real.exp_pos _)] using this
  exact summable_mul_of_summable_norm h h2

lemma sq_bound (a b c : ℝ) : (|a| + |b| + |c|) / 2 ≤ Real.sqrt (a^2 + b^2 + c^2) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_abs a; have := sq_abs b; have := sq_abs c
  nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|b| - |c|), sq_nonneg (|a| - |c|), abs_nonneg a, abs_nonneg b, abs_nonneg c]

end H1901

namespace H1901
open OMA.S_arxiv_1901_08957

noncomputable def Dε (ε : ℝ) (h : ε ≠ 0) : Periodic :=
  ⟨LinearEquiv.smulOfNeZero ℝ Point ε h, 0, fun _ => 0, by intro i j _; exact Fin.ext (by have := i.2; have := j.2; omega)⟩

lemma energy_D (α r₀ ε : ℝ) (h : ε ≠ 0) :
    energy α r₀ (Dε ε h) = ∑' n : Index, potential α r₀ (euclideanNorm (ε • integerPoint n)) := by
  show (∑ i : Fin 1, ∑ j : Fin 1, ∑' n : Index, potential α r₀ (euclideanNorm ((ε • integerPoint n) + (0 : Point) - (0 : Point)))) / ((0+1 : ℕ) : ℝ) = _
  simp

lemma norm_eq (ε : ℝ) (n : Index) :
    euclideanNorm (ε • integerPoint n) = Real.sqrt ((ε * n.1)^2 + (ε * n.2.1)^2 + (ε * n.2.2)^2) := by
  simp [euclideanNorm, integerPoint]

lemma norm_ge (ε : ℝ) (hε : 0 < ε) (n : Index) :
    ε * (|(n.1:ℝ)| + |(n.2.1:ℝ)| + |(n.2.2:ℝ)|) / 2 ≤ euclideanNorm (ε • integerPoint n) := by
  rw [norm_eq]
  have := sq_bound (ε * n.1) (ε * n.2.1) (ε * n.2.2)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε] at this
  linarith

lemma norm_axis (ε : ℝ) (hε : 0 < ε) (a : ℕ) :
    euclideanNorm (ε • integerPoint ((a:ℤ), 0, 0)) = ε * a := by
  rw [norm_eq]; simp
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

lemma summ (α r₀ ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    Summable (fun n : Index => potential α r₀ (euclideanNorm (ε • integerPoint n))) := by
  have hk : 0 < α * ε / 2 := by positivity
  refine Summable.of_norm_bounded ((sum3 _ hk).mul_left (Real.exp (α * r₀) + 2)) (fun n => ?_)
  rw [Real.norm_eq_abs]
  have hd := norm_ge ε hε n
  have h0 : 0 ≤ euclideanNorm (ε • integerPoint n) := Real.sqrt_nonneg _
  refine (pot_abs α r₀ _ hα h0).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [gZ, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

lemma unbounded (α r₀ : ℝ) (hα : 0 < α) (h2 : Real.exp (α * r₀) < 2) (E : ℝ) :
    ∃ D : Periodic, energy α r₀ D < E := by
  set c := (Real.exp (α * r₀) - 2) * Real.exp (-α) with hc
  have hcneg : c < 0 := mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  obtain ⟨N, hN⟩ := exists_nat_gt (|E| / (-c) + 1)
  have hNpos : (0:ℝ) < N := by
    have : 0 ≤ |E| / (-c) := div_nonneg (abs_nonneg _) (by linarith)
    linarith
  have hε : (0:ℝ) < 1 / N := by positivity
  refine ⟨Dε (1 / N) hε.ne', ?_⟩
  rw [energy_D]
  set f := fun n : Index => potential α r₀ (euclideanNorm ((1 / (N:ℝ)) • integerPoint n))
  have hs : Summable f := summ α r₀ _ hα hε
  have hnp : ∀ n, f n ≤ 0 := by
    intro n
    have h0 : 0 ≤ euclideanNorm ((1 / (N:ℝ)) • integerPoint n) := Real.sqrt_nonneg _
    refine (pot_le α r₀ _ hα h0).trans ?_
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  let emb : ℕ ↪ Index := ⟨fun a => ((a:ℤ), 0, 0), by intro a b h; simpa using h⟩
  have key := hs.neg.sum_le_tsum ((Finset.range N).map emb) (fun i _ => by simpa using hnp i)
  rw [tsum_neg, Finset.sum_map] at key
  have hterm : ∀ a ∈ Finset.range N, f (emb a) ≤ c := by
    intro a ha
    have ha' : (a:ℝ) < N := by exact_mod_cast Finset.mem_range.mp ha
    show potential α r₀ (euclideanNorm ((1 / (N:ℝ)) • integerPoint ((a:ℤ), 0, 0))) ≤ c
    rw [norm_axis _ hε]
    have h0 : 0 ≤ 1 / (N:ℝ) * a := by positivity
    have h1 : 1 / (N:ℝ) * a ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hNpos]; linarith
    refine (pot_le α r₀ _ hα h0).trans ?_
    rw [hc]
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    apply Real.exp_le_exp.mpr; nlinarith
  have hsum : ∑ a ∈ Finset.range N, f (emb a) ≤ N * c := by
    have := Finset.sum_le_sum hterm
    simpa using this
  have : ∑' n, f n ≤ N * c := by
    have : -∑ a ∈ Finset.range N, f (emb a) ≤ -∑' n, f n := by simpa using key
    linarith
  have hE : (N:ℝ) * c < -|E| := by
    have h3 : |E| / (-c) < N := by linarith
    rw [div_lt_iff₀ (by linarith)] at h3
    linarith
  have := neg_abs_le E
  show ∑' n, f n < E
  linarith

lemma noMin (α r₀ : ℝ) (hα : 0 < α) (h2 : Real.exp (α * r₀) < 2) (C : Periodic) :
    ¬ MinPeriodic α r₀ C := by
  intro h
  obtain ⟨D, hD⟩ := unbounded α r₀ hα h2 (energy α r₀ C)
  exact absurd (h D) (not_le.mpr hD)

end H1901

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_08957.main) := by
  intro h
  obtain ⟨α₀, α₁, h⟩ := h 1 one_pos
  have e2 : ∀ α : ℝ, α ≤ 1/2 → Real.exp (α * 1) < 2 := by
    intro α hα
    have : Real.exp (α * 1) ≤ Real.exp (1/2) := Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (1/2) < 2 := by
      have := Real.exp_one_lt_d9
      have h4 : Real.exp (1/2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1/2)]
    linarith
  have work : ∀ α : ℝ, 0 < α → α ≤ 1/2 → α = α₀ ∨ α = α₁ := by
    intro α hα hα2
    have nm := H1901.noMin α 1 hα (e2 α hα2)
    obtain ⟨c1, c2, c3⟩ := h α hα
    by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.1 with h1 | h1
    · obtain ⟨C, hC, _⟩ := c1 h1; exact nm C hC
    rcases lt_or_gt_of_ne hne.2 with h2 | h2
    · obtain ⟨C, hC, _⟩ := c3 h1 h2; exact nm C hC
    · obtain ⟨_, C, hC, _⟩ := c2 h2; exact nm C hC
  have a := work (1/4) (by norm_num) (by norm_num)
  have b := work (1/3) (by norm_num) (by norm_num)
  have c := work (1/2) (by norm_num) (by norm_num)
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> linarith
