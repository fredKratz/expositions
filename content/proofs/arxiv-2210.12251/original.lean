import OMAStatements.S_arxiv_2210_12251

namespace OMA.X_arxiv_2210_12251

def mm : Fin 26 → ℕ := ![2, 2, 3, 5, 6, 9, 3, 4, 6, 13, 30, 1, 4, 7, 8, 10, 11, 12, 14, 16, 18, 20,
  22, 23, 24, 25]
def dd : Fin 26 → ℕ := ![3, 5, 6, 10, 10, 10, 15, 15, 15, 15, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30]
def ww : Fin 26 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1]

theorem cover2 : ∀ r < 30, (∑ i, if r % dd i = mm i % dd i then ww i else 0) = 2 := by decide

theorem hm : ∀ i, 1 ≤ mm i ∧ mm i ≤ dd i := by decide
theorem hd : ∀ i, dd i ∣ 30 := by decide
theorem hw : ∀ i, 0 < ww i := by decide

theorem parity : ∀ i : Fin 26,
    (if 5 % dd i = mm i % dd i then 1 else 0) + (if 21 % dd i = mm i % dd i then 1 else 0) +
      (if 26 % dd i = mm i % dd i then 1 else 0) =
    (if 6 % dd i = mm i % dd i then 1 else 0) + (if 15 % dd i = mm i % dd i then 1 else 0) +
      (if i = 0 then 2 else 0) := by decide

theorem cond_iff (n : ℕ) (hn : 0 < n) (i : Fin 26) :
    (n % dd i = mm i % dd i ∧ mm i ≤ n) ↔ (n % 30) % dd i = mm i % dd i := by
  rw [Nat.mod_mod_of_dvd _ (hd i)]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    obtain ⟨h1, h2⟩ := hm i
    rcases Nat.lt_or_ge (mm i) (dd i) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at h
      have := Nat.mod_le n (dd i)
      omega
    · have h4 : mm i = dd i := le_antisymm h2 h3
      rw [h4, Nat.mod_self] at h
      have := Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h)
      omega

end OMA.X_arxiv_2210_12251

open OMA.X_arxiv_2210_12251 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_12251.main) := by
  intro h
  obtain ⟨W, hW⟩ := h 26 mm dd (fun i => (ww i : ℚ) / 2)
    (fun i => ⟨(hm i).1, by have := hm i; omega, by have := hw i; positivity⟩)
    (by
      simp only [OMA.S_arxiv_2210_12251.half, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp [mm, dd, ww]
      norm_num)
    (by
      intro n hn
      have h2 := cover2 (n % 30) (Nat.mod_lt _ (by norm_num))
      have : (∑ i, if n % dd i = mm i % dd i ∧ mm i ≤ n then (ww i : ℚ) / 2 else 0) =
          ((∑ i, if (n % 30) % dd i = mm i % dd i then ww i else 0 : ℕ) : ℚ) / 2 := by
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [if_congr (cond_iff n hn i) rfl rfl]
        split_ifs <;> simp
      rw [this, h2]; norm_num)
  have hc : ∀ n : ℕ, (∃ i, n % dd i = mm i % dd i) →
      (W.filter (fun i => n % dd i = mm i % dd i)).card = 1 := by
    intro n hn
    have := hW n
    rw [if_pos hn] at this
    exact this
  have c5 := hc 5 (by decide)
  have c6 := hc 6 (by decide)
  have c15 := hc 15 (by decide)
  have c21 := hc 21 (by decide)
  have c26 := hc 26 (by decide)
  rw [Finset.card_filter] at c5 c6 c15 c21 c26
  have key : (∑ i ∈ W, ((if 5 % dd i = mm i % dd i then 1 else 0) +
      (if 21 % dd i = mm i % dd i then 1 else 0) + (if 26 % dd i = mm i % dd i then 1 else 0))) =
      ∑ i ∈ W, ((if 6 % dd i = mm i % dd i then 1 else 0) +
      (if 15 % dd i = mm i % dd i then 1 else 0) + (if i = 0 then 2 else 0)) :=
    Finset.sum_congr rfl (fun i _ => parity i)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq'] at key
  rw [c5, c6, c15, c21, c26] at key
  split_ifs at key <;> omega
