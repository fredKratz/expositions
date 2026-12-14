import OMAStatements.S_arxiv_2205_06033

open OMA.S_arxiv_2205_06033

private theorem S (m : Multiset ℕ) (h : ∀ k ∈ m, 16 ≤ k ∧ k ≤ 19) :
    m.sum = 16 * m.count 16 + 17 * m.count 17 + 18 * m.count 18 + 19 * m.count 19 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    obtain ⟨_,_⟩ := h a (by simp)
    interval_cases a <;> simp [ih fun k hk => h k (by simp [hk])] <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_06033.main) := by
  intro hc
  let V : Finset ℕ := {17,18,19}
  obtain ⟨M, hm⟩ := hc 4 15 V (by decide) (by decide) (by decide) (by decide)
  let N := (16 * M + 6) * 15
  let p : Nat.Partition N :=
    ⟨Multiset.replicate (16 * M + 6) 15, fun h => by rw [(Multiset.mem_replicate.mp h).2]; decide, by rw [Multiset.sum_replicate, smul_eq_mul]⟩
  have : Nonempty {q : Nat.Partition N // Ipart 4 15 V q} :=
    ⟨p, Multiset.mem_replicate.mpr ⟨by omega, rfl⟩, fun k hk => by rw [(Multiset.mem_replicate.mp hk).2]; decide⟩
  have : IsEmpty {q : Nat.Partition N // Epart 4 15 V q} := by
    constructor
    rintro ⟨q,-,hq,he⟩
    have H := S q.parts fun k hk => by have := hq k hk; omega
    rw [q.parts_sum] at H
    obtain ⟨x,hx⟩ := he 17 (by decide)
    obtain ⟨y,hy⟩ := he 18 (by decide)
    obtain ⟨z,hz⟩ := he 19 (by decide)
    rw [hx,hy,hz] at H
    have hmod := congrArg (fun n : ℕ => (n : ZMod 16)) H
    have bad : ∀ i j k : ZMod 16, 17*i^2 + 18*j^2 + 19*k^2 ≠ 10 := by decide
    apply bad x y z
    push_cast [N] at hmod
    simp only [show (16 : ZMod 16) = 0 by decide, zero_mul, zero_add,
      show (6 : ZMod 16) * 15 = 10 by decide, show V.card - 1 = 2 by decide] at hmod
    exact hmod.symm
  exact not_le_of_gt (by rw [Nat.card_of_isEmpty]; exact Nat.card_pos) (hm N (by omega))
