import OMAStatements.S_arxiv_2109_14852

/-!
# Disproof of `arxiv-2109.14852` (Zhang, Conjecture 1.5)

Proves `¬ type_of% @OMA.S_arxiv_2109_14852.main` by choosing `c = 2`, `d = 5`, `e = 3`, `a = 1`,
`m = 2`, and primes `p = 10k + 3 > max B 20` (infinitely many by Dirichlet's theorem
`Nat.forall_exists_prime_gt_and_modEq`). For every such prime, `t = p / 2 = 5k + 1`, both
permutations `1` and `Equiv.swap 0 1` of `Fin 2` are admissible with equal minimum cost `3`,
opposite signs `+1` and `-1`, and identically equal denominator products
`(k - 1)! * 2! * (3k)! * 1! = k! * 0! * (3k - 1)! * 3! = 6k * (k - 1)! * (3k - 1)!`.
Hence `hasse p 5 3 (p * 1 / 2) 2 = 0` in `ZMod p`, contradicting the conjectured nonvanishing.
-/

namespace OMA.D_arxiv_2109_14852

open OMA.S_arxiv_2109_14852

private lemma gcdA_three_five : Nat.gcdA 3 5 % (5 : ℕ) = (2 : ℤ) := by
  have h := Nat.gcd_eq_gcd_ab 3 5
  have hg : Nat.gcd 3 5 = 1 := rfl
  rw [hg] at h
  omega

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  rcases fin2_cases (σ 0) with h0 | h0 <;> rcases fin2_cases (σ 1) with h1 | h1
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  · left
    ext i
    rcases fin2_cases i with rfl | rfl <;> simp [h0, h1]
  · right
    ext i
    rcases fin2_cases i with rfl | rfl <;> simp [h0, h1]
  · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

private lemma y_00 (k : ℕ) : y (10 * k + 3) 5 3 (5 * k + 1) 0 0 = 2 := by
  unfold y; rw [gcdA_three_five]; omega

private lemma y_01 (k : ℕ) : y (10 * k + 3) 5 3 (5 * k + 1) 0 1 = 0 := by
  unfold y; rw [gcdA_three_five]; omega

private lemma y_10 (k : ℕ) : y (10 * k + 3) 5 3 (5 * k + 1) 1 0 = 3 := by
  unfold y; rw [gcdA_three_five]; omega

private lemma y_11 (k : ℕ) : y (10 * k + 3) 5 3 (5 * k + 1) 1 1 = 1 := by
  unfold y; rw [gcdA_three_five]; omega

private lemma x_00 (k : ℕ) : x (10 * k + 3) 5 3 (5 * k + 1) 0 0 = (k : ℤ) - 1 := by
  unfold x; rw [y_00]; omega

private lemma x_01 (k : ℕ) : x (10 * k + 3) 5 3 (5 * k + 1) 0 1 = (k : ℤ) := by
  unfold x; rw [y_01]; omega

private lemma x_10 (k : ℕ) : x (10 * k + 3) 5 3 (5 * k + 1) 1 0 = 3 * (k : ℤ) - 1 := by
  unfold x; rw [y_10]; omega

private lemma x_11 (k : ℕ) : x (10 * k + 3) 5 3 (5 * k + 1) 1 1 = 3 * (k : ℤ) := by
  unfold x; rw [y_11]; omega

private lemma cost_eq_three (k : ℕ) (σ : Equiv.Perm (Fin 2)) :
    cost (10 * k + 3) 5 3 (5 * k + 1) σ = 3 := by
  unfold cost
  rw [Fin.sum_univ_two]
  rcases perm_fin2_cases σ with rfl | rfl
  · simp [y_00, y_11]
  · simp [y_01, y_10]

private lemma all_admissible (k : ℕ) (hk : 1 ≤ k) (σ : Equiv.Perm (Fin 2)) :
    admissible (10 * k + 3) 5 3 (5 * k + 1) σ := by
  refine ⟨fun τ => by rw [cost_eq_three, cost_eq_three], fun i => ?_⟩
  rcases perm_fin2_cases σ with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
  · simp [x_00]; omega
  · simp [x_11]
  · simp [x_01]
  · simp [x_10]; omega

private lemma denom_eq (k : ℕ) (hk : 1 ≤ k) :
    (∏ i : Fin 2,
      (x (10 * k + 3) 5 3 (5 * k + 1) i ((1 : Equiv.Perm (Fin 2)) i)).toNat.factorial *
      (y (10 * k + 3) 5 3 (5 * k + 1) i ((1 : Equiv.Perm (Fin 2)) i)).toNat.factorial) =
    (∏ i : Fin 2,
      (x (10 * k + 3) 5 3 (5 * k + 1) i (Equiv.swap (0 : Fin 2) 1 i)).toNat.factorial *
      (y (10 * k + 3) 5 3 (5 * k + 1) i (Equiv.swap (0 : Fin 2) 1 i)).toNat.factorial) := by
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Fin.val_zero, Fin.val_one, x_00, x_01, x_10, x_11, y_00, y_01, y_10, y_11]
  have h1 : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have h2 : (3 * (k : ℤ)).toNat = 3 * k := by omega
  have h3 : (k : ℤ).toNat = k := by omega
  have h4 : (3 * (k : ℤ) - 1).toNat = 3 * k - 1 := by omega
  rw [h1, h2, h3, h4]
  have hf1 : k.factorial = k * (k - 1).factorial :=
    (Nat.mul_factorial_pred (by omega)).symm
  have hf2 : (3 * k).factorial = (3 * k) * (3 * k - 1).factorial :=
    (Nat.mul_factorial_pred (by omega)).symm
  rw [hf1, hf2]
  change (k - 1).factorial * 2 * (3 * k * (3 * k - 1).factorial * 1) =
    k * (k - 1).factorial * 1 * ((3 * k - 1).factorial * 6)
  ring

private lemma hasse_eq_zero (k : ℕ) (hk : 1 ≤ k) :
    hasse (10 * k + 3) 5 3 (5 * k + 1) 2 = 0 := by
  unfold hasse
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
    simp at h0
  classical
  rw [show Finset.univ.filter (admissible (10 * k + 3) 5 3 (5 * k + 1)) =
      ({1, Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2))) by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun _ => perm_fin2_cases σ, fun _ => all_admissible k hk σ⟩]
  rw [Finset.sum_pair hne]
  unfold summand
  rw [denom_eq k hk]
  have hs1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) = 1 := by
    simp
  have hs2 : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  rw [hs1, hs2]
  push_cast
  ring

private theorem disproof_main : ¬ type_of% @OMA.S_arxiv_2109_14852.main := by
  intro hmain
  obtain ⟨B, hB⟩ := hmain 2 5 (by decide) (by decide)
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 20) (q := 10) (a := 3) (by decide) (by decide)
  have hp_rem : p % 10 = 3 := by
    simpa [Nat.ModEq] using hp_mod
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 10 * k + 3 := ⟨p / 10, by omega⟩
  have hk : 1 ≤ k := by omega
  have hcop : (10 * k + 3).Coprime (2 * 5) := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
    have hrem : (10 * k + 3) % (2 * 5) = 3 := by omega
    rw [hrem]
    decide
  have hne := hB (10 * k + 3) (by omega) hp_prime hcop 3 (by decide) (by decide) (by decide) (by omega)
    1 (by decide) (by decide) 2 (by decide) (by decide)
  have ht : (10 * k + 3) * 1 / 2 = 5 * k + 1 := by omega
  rw [ht] at hne
  exact hne (hasse_eq_zero k hk)

end OMA.D_arxiv_2109_14852

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2109_14852.main) :=
  OMA.D_arxiv_2109_14852.disproof_main
