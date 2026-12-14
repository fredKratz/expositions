import OMAStatements.S_arxiv_2602_06553
import Mathlib

-- Disproof: terms z^3, x^6, y^6, x z^2 (focused). After one step the rank is (9/4, 0, ...);
-- from step 7 on the state is z-centred with terms x^2 y^3 z^Z, z^2 and order 2, so the rank
-- starts (9/4, 5/Z) with 5/Z > 0 and never drops below the step-1 rank.

namespace OMA.P2602
open OMA.S_arxiv_2602_06553

def T0 : List Term :=
  [⟨.pureZ, ⟨0, 0, 0, 3⟩⟩, ⟨.pureBase, ⟨6, 0, 0, 0⟩⟩, ⟨.pureBase, ⟨0, 6, 0, 0⟩⟩,
    ⟨.mixed, ⟨1, 0, 0, 2⟩⟩]

def S1 : State :=
  ⟨[⟨.pureZ, ⟨0, 0, 0, 3⟩⟩, ⟨.pureBase, ⟨3, 0, 0, 0⟩⟩, ⟨.pureBase, ⟨0, 6, 0, 0⟩⟩,
    ⟨.mixed, ⟨0, 0, 0, 2⟩⟩], ⟨3, 0, 0, 0⟩⟩

def SZ (Z B : ℕ) : State :=
  ⟨[⟨.pureZ, ⟨2, 3, 0, Z⟩⟩, ⟨.mixed, ⟨0, 0, 0, 2⟩⟩], ⟨0, 0, 0, B⟩⟩

lemma focused : Focused T0 := by unfold Focused; decide

lemma state_ext (s t : State) (h1 : s.terms = t.terms) (h2 : s.boundary = t.boundary) : s = t := by
  cases s; cases t; simp_all

lemma next1 : next (initialState T0) 1 = S1 := state_ext _ _ (by decide) (by decide)

lemma next7 : next (initialState T0) 7 = SZ 4 2 := state_ext _ _ (by decide) (by decide)

lemma mono_small : ∀ i ≤ 6, monomialPhase (next (initialState T0) i) = false := by decide

lemma order_SZ (Z B : ℕ) : order (SZ Z B) = 2 := by
  simp [order, SZ, pureZ, zPower]

lemma center_SZ (Z B : ℕ) (hZ : 3 ≤ Z) : center (SZ Z B) = .z := by
  have hZ0 : (Z == 0) = false := by simp; omega
  simp [center, SZ, pureMaximum, setExponent, extract, base, hZ0]

lemma step_SZ (Z B : ℕ) (hZ : 3 ≤ Z) : step (SZ Z B) = SZ (Z + Z - 2) (B + 2) := by
  have hc := center_SZ Z B hZ
  have ho := order_SZ Z B
  unfold step
  rw [hc, ho]
  simp [SZ, setExponent, extract, degree, zPower]
  try omega

lemma closed (n : ℕ) : ∃ Z B, 3 ≤ Z ∧ next (initialState T0) (n + 7) = SZ Z B := by
  induction n with
  | zero => exact ⟨4, 2, by norm_num, next7⟩
  | succ n ih =>
    obtain ⟨Z, B, hZ, h⟩ := ih
    refine ⟨Z + Z - 2, B + 2, by omega, ?_⟩
    show step (next (initialState T0) (n + 7)) = _
    rw [h, step_SZ Z B hZ]

lemma lead_SZ (Z B : ℕ) : leadingRank (SZ Z B) = 9 / 4 := by
  unfold leadingRank
  rw [order_SZ]
  simp [monomialPhase, SZ]
  norm_num

lemma wo_SZ (Z B : ℕ) (hZ : 3 ≤ Z) : 0 < weightedOrder (SZ Z B) := by
  have ho := order_SZ Z B
  have hZ0 : Z ≠ 0 := by omega
  unfold weightedOrder
  rw [ho]
  simp [SZ, zPower, OMA.S_arxiv_2602_06553.residual, hZ0]
  positivity

lemma lead_S1 : leadingRank S1 = 9 / 4 := by
  have : order S1 = 2 := by decide
  unfold leadingRank
  rw [this]
  simp [monomialPhase, S1]
  norm_num

lemma wo_S1 : weightedOrder S1 = 0 := by
  have : order S1 = 2 := by decide
  unfold weightedOrder
  rw [this]
  simp [S1, zPower, OMA.S_arxiv_2602_06553.residual]
  norm_num

end OMA.P2602

open OMA.S_arxiv_2602_06553 OMA.P2602 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_06553.main) := by
  rintro ⟨m, _hm, H⟩
  obtain ⟨j, hj, -, hlt⟩ := H T0 focused 6 mono_small
  have h1 := hlt 1 (by norm_num)
  obtain ⟨Z, B, hZ, hJ⟩ := closed (j - 7)
  rw [show j - 7 + 7 = j by omega] at hJ
  rw [hJ, next1] at h1
  have a1 : (rank (SZ Z B)).1 = 9 / 4 := lead_SZ Z B
  have a2 : (rank S1).1 = 9 / 4 := lead_S1
  have b1 : 0 < (rank (SZ Z B)).2.1 := wo_SZ Z B hZ
  have b2 : (rank S1).2.1 = 0 := wo_S1
  unfold RankLT at h1
  rw [a1, a2, b2] at h1
  rcases h1 with h | ⟨-, h | ⟨h, -⟩⟩
  · exact lt_irrefl _ h
  · linarith
  · linarith
