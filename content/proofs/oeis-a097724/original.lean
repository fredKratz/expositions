import OMAStatements.S_oeis_a097724
import Mathlib

namespace OMA.A097724proof

open OMA.S_oeis_a097724 Polynomial

/-- The sum of `u k X` over the end heights of the paths counted by `ends n h b`. -/
noncomputable def P (n h : ℕ) (b : Bool) : ℤ[X] := ((ends n h b).map (fun k => u k X)).sum

noncomputable def V (n : ℕ) : ℤ[X] := if n = 0 then 0 else u (n - 1) (X + 1)

noncomputable def W (h : ℕ) : ℤ[X] := if h = 0 then 0 else u (h - 1) X

lemma u_ss (n : ℕ) (x : ℤ[X]) : u (n + 1 + 1) x = x * u (n + 1) x - u n x := by rw [u]

lemma u0 (x : ℤ[X]) : u 0 x = 1 := by rw [u]

lemma u1 (x : ℤ[X]) : u 1 x = x := by rw [u]

lemma W0 : W 0 = 0 := by simp [W]

lemma Ws (j : ℕ) : W (j + 1) = u j X := by simp [W]

lemma Vs (n : ℕ) : V (n + 1) = u n (X + 1) := by simp [V]

lemma U_step (n : ℕ) : u (n + 1) (X + 1) = (X + 1) * u n (X + 1) - V n := by
  rcases n with _ | n
  · simp [u, V]
  · rw [u_ss]; simp [V]

lemma P_form (n : ℕ) : ∀ h, P n h false = u h X * u n (X + 1) ∧
    P n h true = u h X * u n (X + 1) - W h * V n := by
  induction n with
  | zero => intro h; simp [P, ends, u, V]
  | succ n ih =>
    intro h
    have U := U_step n
    rcases h with _ | j
    · obtain ⟨h0F, -⟩ := ih 0
      obtain ⟨-, h1T⟩ := ih 1
      have e0 : P (n + 1) 0 false = P n 0 false + P n 1 true := by
        simp [P, ends, List.map_append, List.sum_append]
      have e1 : P (n + 1) 0 true = P n 0 false + P n 1 true := by
        simp [P, ends, List.map_append, List.sum_append]
      rw [e0, e1, h0F, h1T, U, Ws, W0, u0, u1]
      constructor <;> ring
    · obtain ⟨hjF, -⟩ := ih j
      obtain ⟨hj1F, -⟩ := ih (j + 1)
      obtain ⟨-, hj2T⟩ := ih (j + 1 + 1)
      have e0 : P (n + 1) (j + 1) false = P n (j + 1) false + P n (j + 1 + 1) true + P n j false := by
        simp only [P, ends, List.map_append, List.sum_append]
      have e1 : P (n + 1) (j + 1) true = P n (j + 1) false + P n (j + 1 + 1) true := by
        simp [P, ends, List.map_append, List.sum_append]
      rw [e0, e1, hjF, hj1F, hj2T, U, u_ss, Ws, Ws, Vs]
      constructor <;> ring

lemma ends_le (n : ℕ) : ∀ h b, ∀ x ∈ ends n h b, x ≤ n + h := by
  induction n with
  | zero => intro h b x hx; simp [ends] at hx; omega
  | succ n ih =>
    intro h b x hx
    rcases h with _ | j <;> cases b <;> simp only [ends, List.mem_append] at hx <;>
      first
      | (rcases hx with (hx | hx) | hx
         · have := ih _ _ x hx; omega
         · have := ih _ _ x hx; omega
         · first | simp at hx | (have := ih _ _ x hx; omega))

lemma list_sum_eq (L : List ℕ) (f : ℕ → ℤ[X]) (N : ℕ) (hL : ∀ x ∈ L, x < N) :
    (L.map f).sum = ∑ k ∈ Finset.range N, (L.count k : ℤ[X]) * f k := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]
    have hx : x ∈ Finset.range N := Finset.mem_range.mpr (hL x List.mem_cons_self)
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, if_pos hx]
    ring

theorem a097724 : type_of% @OMA.S_oeis_a097724.main := by
  intro n
  have h := (P_form n 0).1
  simp only [u, one_mul] at h
  rw [← h, P, list_sum_eq _ _ (n + 1) (fun x hx => by have := ends_le n 0 false x hx; omega)]
  rfl

end OMA.A097724proof

theorem OMA.solution : type_of% @OMA.S_oeis_a097724.main := OMA.A097724proof.a097724
