import OMAStatements.S_oeis_a060941

/-!
# Proof of OEIS A060941 (Peter Bala's Duchon numbers supercongruence)

We prove that for every prime `p ≥ 7`, `b p ≡ b 1 [ZMOD (p : ℤ) ^ 3]`, where `A(x) = ∑ duchon(n) x^n`
is the generating function of Duchon's numbers and `b n = [x^n] A(x)^n`.

Outline:
1. Using the signed height `ht w k = 2 * east w k - 3 * north w k`, cyclic rotations of balanced
   length-`5n` words, and unique decomposition of good words into primitive Duchon paths, we prove
   Bizley's combinatorial identity:
   - `A * (1 - P) = 1` in `PowerSeries ℚ`, where `P` counts primitive Duchon paths;
   - `coeff n L = ∑_{m=1}^n (1/m) * coeff n (P ^ m)` for `L(x) = ∑_{n≥1} (C(5n, 2n) / (5n)) x^n`.
2. Using formal differentiation on `PowerSeries ℚ`, this implies `deriv A = A * deriv L`, so
   `B := A ^ p` satisfies `deriv B = B * deriv (p • L)`. Comparing coefficients up to degree `p`
   against the truncated exponential `E = ∑_{m=0}^p (p^m / m!) • L^m` yields
   `b p = ∑_{m=0}^p (p^m / m!) * coeff p (L ^ m)`.
3. Clearing the `p`-coprime denominator `((p - 1)! : ℚ) ^ p` and reducing modulo `p ^ 3`:
   - `m = 0` gives `0`;
   - `m = 1` gives `(1/5) * C(5p, 2p) ≡ 2 = b 1 (mod p^3)` by Jacobsthal-Kazandzidis;
   - `m = 2` vanishes mod `p^3` because for every `1 ≤ j ≤ p - 1`, Legendre's floor count gives
     `p ∣ C(5j, 2j) ∨ p ∣ C(5(p - j), 2(p - j))`;
   - `3 ≤ m ≤ p - 1` vanishes mod `p^3` since `p^3 ∣ p^m` and `p ∤ m!`;
   - `m = p` gives `p^(p - 1) / (p - 1)! * 2^p ≡ 0 (mod p^3)` since `p - 1 ≥ 6 ≥ 3`.
-/

namespace OMA.P_oeis_a060941

open OMA.S_oeis_a060941 PowerSeries

open scoped Classical

noncomputable section

/-! ### Part 1: Signed height, cyclic rotations, and Bizley's identity -/

private lemma east_add_north {m : ℕ} (w : Fin m → Bool) {k : ℕ} (hk : k ≤ m) :
    east w k + north w k = k := by
  unfold east north
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = true))
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = false)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1.2] at hi2
    exact Bool.noConfusion hi2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = true)) ∪
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = false)) =
      Finset.univ.filter (fun i : Fin m => (i : ℕ) < k) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases w i <;> simp
  rw [hunion]
  have hbij : (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k)).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i1 _ i2 _ h
      exact Fin.ext h
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp [hj]
  rw [hbij, Finset.card_range]

private lemma east_zero {m : ℕ} (w : Fin m → Bool) : east w 0 = 0 := by
  simp [east]

private lemma north_zero {m : ℕ} (w : Fin m → Bool) : north w 0 = 0 := by
  simp [north]

private lemma east_succ {m : ℕ} (w : Fin m → Bool) {k : ℕ} (hk : k < m) :
    east w (k + 1) = east w k + if w ⟨k, hk⟩ = true then 1 else 0 := by
  unfold east
  by_cases hw : w ⟨k, hk⟩ = true
  · have hsplit :
        Finset.univ.filter (fun i : Fin m => (i : ℕ) < k + 1 ∧ w i = true) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = true)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hwi⟩
        by_cases heq : (i : ℕ) = k
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, hwi⟩
      · rintro (heq | ⟨hlt, hwi⟩)
        · have hi : i = ⟨k, hk⟩ := Fin.ext heq
          subst hi
          exact ⟨by omega, hw⟩
        · exact ⟨by omega, hwi⟩
    have hnot : (⟨k, hk⟩ : Fin m) ∉
        Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = true) := by
      simp
    rw [hsplit, Finset.card_insert_of_notMem hnot, if_pos hw]
  · have hsame :
        Finset.univ.filter (fun i : Fin m => (i : ℕ) < k + 1 ∧ w i = true) =
        Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hwi⟩
        refine ⟨?_, hwi⟩
        by_contra hge
        have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        subst heq
        exact hw hwi
      · rintro ⟨hlt, hwi⟩
        exact ⟨by omega, hwi⟩
    rw [hsame, if_neg hw, add_zero]

private lemma north_succ {m : ℕ} (w : Fin m → Bool) {k : ℕ} (hk : k < m) :
    north w (k + 1) = north w k + if w ⟨k, hk⟩ = false then 1 else 0 := by
  unfold north
  by_cases hw : w ⟨k, hk⟩ = false
  · have hsplit :
        Finset.univ.filter (fun i : Fin m => (i : ℕ) < k + 1 ∧ w i = false) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = false)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hwi⟩
        by_cases heq : (i : ℕ) = k
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, hwi⟩
      · rintro (heq | ⟨hlt, hwi⟩)
        · have hi : i = ⟨k, hk⟩ := Fin.ext heq
          subst hi
          exact ⟨by omega, hw⟩
        · exact ⟨by omega, hwi⟩
    have hnot : (⟨k, hk⟩ : Fin m) ∉
        Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = false) := by
      simp
    rw [hsplit, Finset.card_insert_of_notMem hnot, if_pos hw]
  · have hsame :
        Finset.univ.filter (fun i : Fin m => (i : ℕ) < k + 1 ∧ w i = false) =
        Finset.univ.filter (fun i : Fin m => (i : ℕ) < k ∧ w i = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hwi⟩
        refine ⟨?_, hwi⟩
        by_contra hge
        have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        subst heq
        exact hw hwi
      · rintro ⟨hlt, hwi⟩
        exact ⟨by omega, hwi⟩
    rw [hsame, if_neg hw, add_zero]

private def stepVal (b : Bool) : ℤ := if b then 2 else -3

private def ht {m : ℕ} (w : Fin m → Bool) (k : ℕ) : ℤ :=
  2 * (east w k : ℤ) - 3 * (north w k : ℤ)

private lemma ht_zero {m : ℕ} (w : Fin m → Bool) : ht w 0 = 0 := by
  simp [ht, east_zero, north_zero]

private lemma ht_succ {m : ℕ} (w : Fin m → Bool) {k : ℕ} (hk : k < m) :
    ht w (k + 1) = ht w k + stepVal (w ⟨k, hk⟩) := by
  unfold ht stepVal
  rw [east_succ w hk, north_succ w hk]
  cases h : w ⟨k, hk⟩ <;> simp <;> ring

private lemma ht_nonneg_iff {m : ℕ} (w : Fin m → Bool) (k : ℕ) :
    0 ≤ ht w k ↔ 3 * north w k ≤ 2 * east w k := by
  unfold ht; omega

private lemma ht_pos_iff {m : ℕ} (w : Fin m → Bool) (k : ℕ) :
    0 < ht w k ↔ 3 * north w k < 2 * east w k := by
  unfold ht; omega

private lemma ht_end_zero_iff {n : ℕ} (w : Fin (5 * n) → Bool) :
    ht w (5 * n) = 0 ↔ east w (5 * n) = 3 * n := by
  have hsum := east_add_north w (le_refl (5 * n))
  unfold ht
  omega

private lemma ht_zero_dvd_five {m : ℕ} (w : Fin m → Bool) {k : ℕ} (hk : k ≤ m)
    (h0 : ht w k = 0) : ∃ r : ℕ, k = 5 * r ∧ east w k = 3 * r ∧ north w k = 2 * r := by
  have hsum := east_add_north w hk
  unfold ht at h0
  refine ⟨north w k / 2, ?_, ?_, ?_⟩ <;> omega

private def rot {m : ℕ} (w : Fin m → Bool) (s : Fin m) : Fin m → Bool :=
  fun i => w ⟨(i.1 + s.1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro hm; exact Fin.elim0 (hm ▸ s)))⟩

private lemma rot_zero {m : ℕ} (w : Fin m → Bool) (hm : 0 < m) :
    rot w ⟨0, hm⟩ = w := by
  ext i
  simp [rot, Nat.mod_eq_of_lt i.2]

private lemma rot_rot {m : ℕ} (w : Fin m → Bool) (s t : Fin m) :
    rot (rot w s) t = rot w ⟨(t.1 + s.1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.2)⟩ := by
  ext i
  simp only [rot]
  congr 1
  ext
  simp [Nat.add_assoc, Nat.mod_add_mod, Nat.add_mod_mod]

private lemma ht_rot {m : ℕ} (w : Fin m → Bool) (s : Fin m) (h0 : ht w m = 0)
    {k : ℕ} (hk : k ≤ m) :
    ht (rot w s) k = ht w ((s.1 + k) % m) - ht w s.1 := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) s.2
  induction k with
  | zero =>
    rw [ht_zero, add_zero, Nat.mod_eq_of_lt s.2, sub_self]
  | succ k ih =>
    have hk' : k < m := by omega
    rw [ht_succ (rot w s) hk', ih (by omega)]
    have hstep : rot w s ⟨k, hk'⟩ = w ⟨(s.1 + k) % m, Nat.mod_lt _ hm⟩ := by
      simp [rot, Nat.add_comm]
    rw [hstep]
    set r := (s.1 + k) % m
    have hr_lt : r < m := Nat.mod_lt _ hm
    by_cases hwrap : r + 1 < m
    · have hmod : (s.1 + (k + 1)) % m = r + 1 := by
        have h1 : s.1 + (k + 1) = (s.1 + k) + 1 := by omega
        rw [h1, Nat.add_mod, show (s.1 + k) % m = r from rfl]
        by_cases hm1 : m = 1
        · omega
        · rw [Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt hwrap]
      rw [hmod, ht_succ w hr_lt]
      ring
    · have hrm : r + 1 = m := by omega
      have hmod : (s.1 + (k + 1)) % m = 0 := by
        have h1 : s.1 + (k + 1) = (s.1 + k) + 1 := by omega
        rw [h1]
        have hd : m ∣ (s.1 + k) + 1 := by
          have := Nat.div_add_mod (s.1 + k) m
          refine ⟨(s.1 + k) / m + 1, ?_⟩
          have : m * ((s.1 + k) / m + 1) = m * ((s.1 + k) / m) + m := by ring
          omega
        exact Nat.mod_eq_zero_of_dvd hd
      rw [hmod, ht_zero]
      have hsucc := ht_succ w hr_lt
      rw [hrm, h0] at hsucc
      linarith

private def IsBalanced {n : ℕ} (w : Fin (5 * n) → Bool) : Prop :=
  east w (5 * n) = 3 * n

private def IsGood {n : ℕ} (w : Fin (5 * n) → Bool) : Prop :=
  IsBalanced w ∧ ∀ k ≤ 5 * n, 3 * north w k ≤ 2 * east w k

private def IsPrim {n : ℕ} (w : Fin (5 * n) → Bool) : Prop :=
  0 < n ∧ IsGood w ∧ ∀ k, 0 < k → k < 5 * n → 3 * north w k < 2 * east w k

private def balancedWords (n : ℕ) : Finset (Fin (5 * n) → Bool) :=
  Finset.univ.filter IsBalanced

private def goodWords (n : ℕ) : Finset (Fin (5 * n) → Bool) :=
  Finset.univ.filter IsGood

private def primWords (n : ℕ) : Finset (Fin (5 * n) → Bool) :=
  Finset.univ.filter IsPrim

private lemma duchon_eq_card_goodWords (n : ℕ) :
    duchon n = (goodWords n).card := by
  unfold duchon goodWords IsGood IsBalanced
  congr 1
  ext w
  simp

private lemma card_balancedWords (n : ℕ) :
    (balancedWords n).card = (5 * n).choose (2 * n) := by
  have hsym : (5 * n).choose (2 * n) = (5 * n).choose (3 * n) := by
    have h := Nat.choose_symm (show 2 * n ≤ 5 * n by omega)
    have hsub : 5 * n - 2 * n = 3 * n := by omega
    rw [hsub] at h
    exact h.symm
  rw [hsym]
  conv_rhs => rw [← Fintype.card_fin (5 * n), ← Finset.card_univ, ← Finset.card_powersetCard (3 * n)]
  refine Finset.card_bij (fun w _ => Finset.univ.filter (fun i : Fin (5 * n) => w i = true)) ?_ ?_ ?_
  · intro w hw
    simp only [balancedWords, Finset.mem_filter, Finset.mem_univ, true_and, IsBalanced] at hw
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have heq : Finset.univ.filter (fun i : Fin (5 * n) => w i = true) =
        Finset.univ.filter (fun i : Fin (5 * n) => (i : ℕ) < 5 * n ∧ w i = true) := by
      ext i; simp
    rw [heq]
    exact hw
  · intro w1 _ w2 _ h
    ext i
    have hi : i ∈ Finset.univ.filter (fun j : Fin (5 * n) => w1 j = true) ↔
        i ∈ Finset.univ.filter (fun j : Fin (5 * n) => w2 j = true) := by rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hw1 : w1 i <;> cases hw2 : w2 i <;> simp_all
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨fun i => decide (i ∈ S), ?_, ?_⟩
    · simp only [balancedWords, Finset.mem_filter, Finset.mem_univ, true_and, IsBalanced, east]
      have heq : Finset.univ.filter (fun i : Fin (5 * n) => (i : ℕ) < 5 * n ∧ decide (i ∈ S) = true) = S := by
        ext i; simp
      rw [heq]
      exact hS.2
    · ext i; simp

private def retCount {n : ℕ} (w : Fin (5 * n) → Bool) : ℕ :=
  (Finset.univ.filter (fun s : Fin (5 * n) => IsGood (rot w s))).card

private lemma isBalanced_rot {n : ℕ} {w : Fin (5 * n) → Bool} (hw : IsBalanced w)
    (s : Fin (5 * n)) : IsBalanced (rot w s) := by
  rw [IsBalanced, ← ht_end_zero_iff] at hw ⊢
  rw [ht_rot w s hw (le_refl _), Nat.add_mod_right, Nat.mod_eq_of_lt s.2, sub_self]

private lemma isGood_rot_iff_min {n : ℕ} {w : Fin (5 * n) → Bool} (hw : IsBalanced w)
    (s : Fin (5 * n)) :
    IsGood (rot w s) ↔ ∀ j : Fin (5 * n), ht w s.1 ≤ ht w j.1 := by
  have h0 : ht w (5 * n) = 0 := (ht_end_zero_iff w).mpr hw
  have hbal : IsBalanced (rot w s) := isBalanced_rot hw s
  have hm : 0 < 5 * n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.2
  constructor
  · intro hgood j
    set k := (j.1 + 5 * n - s.1) % (5 * n)
    have hk_le : k ≤ 5 * n := le_of_lt (Nat.mod_lt _ hm)
    have hnn : 0 ≤ ht (rot w s) k := (ht_nonneg_iff _ _).mpr (hgood.2 k hk_le)
    rw [ht_rot w s h0 hk_le] at hnn
    have hmod : (s.1 + k) % (5 * n) = j.1 := by
      have h1 : (s.1 + (j.1 + 5 * n - s.1) % (5 * n)) % (5 * n) =
          (s.1 + (j.1 + 5 * n - s.1)) % (5 * n) := by
        rw [Nat.add_mod_mod]
      have h2 : s.1 + (j.1 + 5 * n - s.1) = j.1 + 5 * n := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    rw [hmod] at hnn
    omega
  · intro hmin
    refine ⟨hbal, fun k hk => ?_⟩
    rw [← ht_nonneg_iff, ht_rot w s h0 hk]
    have hle := hmin ⟨(s.1 + k) % (5 * n), Nat.mod_lt _ hm⟩
    dsimp only at hle
    omega

private lemma isGood_rot_iff_ht_zero {n : ℕ} {w : Fin (5 * n) → Bool} (hw : IsGood w)
    (s : Fin (5 * n)) :
    IsGood (rot w s) ↔ ht w s.1 = 0 := by
  have hm : 0 < 5 * n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.2
  rw [isGood_rot_iff_min hw.1 s]
  constructor
  · intro hmin
    have h1 := hmin ⟨0, hm⟩
    rw [ht_zero] at h1
    have h2 : 0 ≤ ht w s.1 := (ht_nonneg_iff w s.1).mpr (hw.2 s.1 (le_of_lt s.2))
    omega
  · intro h0 j
    have h2 : 0 ≤ ht w j.1 := (ht_nonneg_iff w j.1).mpr (hw.2 j.1 (le_of_lt j.2))
    omega

private lemma retCount_pos {n : ℕ} (hn : 0 < n) {w : Fin (5 * n) → Bool} (hw : IsBalanced w) :
    0 < retCount w := by
  have hne : (Finset.univ : Finset (Fin (5 * n))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨s0, _, hs0⟩ := Finset.exists_min_image Finset.univ (fun s : Fin (5 * n) => ht w s.1) hne
  unfold retCount
  refine Finset.card_pos.mpr ⟨s0, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [isGood_rot_iff_min hw s0]
  intro j
  exact hs0 j (Finset.mem_univ j)

private lemma retCount_rot {n : ℕ} (w : Fin (5 * n) → Bool) (s : Fin (5 * n)) :
    retCount (rot w s) = retCount w := by
  have hm : 0 < 5 * n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.2
  unfold retCount
  refine Finset.card_bij
    (fun t _ => (⟨(t.1 + s.1) % (5 * n), Nat.mod_lt _ hm⟩ : Fin (5 * n))) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rwa [rot_rot] at ht
  · intro t1 _ t2 _ heq
    have hmod : (t1.1 + s.1) % (5 * n) = (t2.1 + s.1) % (5 * n) := congrArg Fin.val heq
    ext
    have h1 : t1.1 < 5 * n := t1.2
    have h2 : t2.1 < 5 * n := t2.2
    have hs : s.1 < 5 * n := s.2
    have hsub1 : (t1.1 + s.1) % (5 * n) = if t1.1 + s.1 < 5 * n then t1.1 + s.1 else t1.1 + s.1 - 5 * n := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsub2 : (t2.1 + s.1) % (5 * n) = if t2.1 + s.1 < 5 * n then t2.1 + s.1 else t2.1 + s.1 - 5 * n := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub1, hsub2] at hmod
    split_ifs at hmod <;> omega
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    set t : Fin (5 * n) := ⟨(u.1 + 5 * n - s.1) % (5 * n), Nat.mod_lt _ hm⟩
    have ht_eq : (t.1 + s.1) % (5 * n) = u.1 := by
      dsimp only [t]
      rw [Nat.mod_add_mod]
      have h1 : u.1 + 5 * n - s.1 + s.1 = u.1 + 5 * n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
    refine ⟨t, ?_, Fin.ext ht_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rot_rot]
    have hfin : (⟨(t.1 + s.1) % (5 * n), Nat.mod_lt _ hm⟩ : Fin (5 * n)) = u := Fin.ext ht_eq
    rwa [hfin]

private lemma bizley_sum_inv {n : ℕ} (hn : 0 < n) :
    ∑ w ∈ goodWords n, (1 : ℚ) / (retCount w : ℚ) =
    ((5 * n).choose (2 * n) : ℚ) / (5 * n : ℚ) := by
  have hm : 0 < 5 * n := by omega
  have h5n_ne : (5 * n : ℚ) ≠ 0 := by positivity
  have hprod : (5 * n : ℚ) * ∑ w ∈ goodWords n, (1 : ℚ) / (retCount w : ℚ) =
      ((5 * n).choose (2 * n) : ℚ) := by
    rw [← card_balancedWords n]
    have hL : (5 * n : ℚ) * ∑ w ∈ goodWords n, (1 : ℚ) / (retCount w : ℚ) =
        ∑ p ∈ (goodWords n ×ˢ (Finset.univ : Finset (Fin (5 * n)))),
          (1 : ℚ) / (retCount p.1 : ℚ) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      push_cast
      ring
    rw [hL]
    set T : Finset ((Fin (5 * n) → Bool) × Fin (5 * n)) :=
      (balancedWords n ×ˢ (Finset.univ : Finset (Fin (5 * n)))).filter
        (fun p => IsGood (rot p.1 p.2))
    have hbij :
        ∑ p ∈ (goodWords n ×ˢ (Finset.univ : Finset (Fin (5 * n)))),
          (1 : ℚ) / (retCount p.1 : ℚ) =
        ∑ p ∈ T, (1 : ℚ) / (retCount p.1 : ℚ) := by
      refine Finset.sum_nbij
        (fun p => (rot p.1 p.2, ⟨(5 * n - p.2.1) % (5 * n), Nat.mod_lt _ hm⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product, goodWords, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hp
        simp only [T, Finset.mem_filter, Finset.mem_product, balancedWords, Finset.mem_univ,
          true_and, and_true]
        refine ⟨isBalanced_rot hp.1 p.2, ?_⟩
        rw [rot_rot]
        have hzero : ((5 * n - p.2.1) % (5 * n) + p.2.1) % (5 * n) = 0 := by
          rw [Nat.mod_add_mod, Nat.sub_add_cancel (le_of_lt p.2.2), Nat.mod_self]
        have hfin : (⟨((5 * n - p.2.1) % (5 * n) + p.2.1) % (5 * n), Nat.mod_lt _ hm⟩ : Fin (5 * n)) =
            ⟨0, hm⟩ := Fin.ext hzero
        rw [hfin, rot_zero p.1 hm]
        exact hp
      · intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        have h2 : (5 * n - p1.2.1) % (5 * n) = (5 * n - p2.2.1) % (5 * n) :=
          congrArg (fun x => x.2.1) heq
        have hp2_eq : p1.2 = p2.2 := by
          ext
          by_cases h10 : p1.2.1 = 0 <;> by_cases h20 : p2.2.1 = 0
          · omega
          · rw [h10, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (show 5 * n - p2.2.1 < 5 * n by omega)] at h2
            omega
          · rw [h20, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt (show 5 * n - p1.2.1 < 5 * n by omega)] at h2
            omega
          · rw [Nat.mod_eq_of_lt (show 5 * n - p1.2.1 < 5 * n by omega),
              Nat.mod_eq_of_lt (show 5 * n - p2.2.1 < 5 * n by omega)] at h2
            omega
        have hrot : rot p1.1 p1.2 = rot p2.1 p2.2 := congrArg Prod.fst heq
        rw [← hp2_eq] at hrot
        have hw_eq : p1.1 = p2.1 := by
          have hback := congrArg (fun w => rot w ⟨(5 * n - p1.2.1) % (5 * n), Nat.mod_lt _ hm⟩) hrot
          rw [rot_rot, rot_rot] at hback
          have hzero : ((5 * n - p1.2.1) % (5 * n) + p1.2.1) % (5 * n) = 0 := by
            rw [Nat.mod_add_mod, Nat.sub_add_cancel (le_of_lt p1.2.2), Nat.mod_self]
          have hfin : (⟨((5 * n - p1.2.1) % (5 * n) + p1.2.1) % (5 * n), Nat.mod_lt _ hm⟩ : Fin (5 * n)) =
              ⟨0, hm⟩ := Fin.ext hzero
          rw [hfin, rot_zero p1.1 hm, rot_zero p2.1 hm] at hback
          exact hback
        exact Prod.ext hw_eq hp2_eq
      · intro q hq
        rw [Finset.mem_coe] at hq
        simp only [T, Finset.mem_filter, Finset.mem_product, balancedWords, Finset.mem_univ, true_and] at hq
        set s : Fin (5 * n) := ⟨(5 * n - q.2.1) % (5 * n), Nat.mod_lt _ hm⟩
        refine ⟨(rot q.1 q.2, s), ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_product]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, Finset.mem_univ _⟩
        · dsimp only
          apply Prod.ext
          · rw [rot_rot]
            have hzero : (s.1 + q.2.1) % (5 * n) = 0 := by
              dsimp only [s]
              rw [Nat.mod_add_mod, Nat.sub_add_cancel (le_of_lt q.2.2), Nat.mod_self]
            have hfin : (⟨(s.1 + q.2.1) % (5 * n), Nat.mod_lt _ hm⟩ : Fin (5 * n)) = ⟨0, hm⟩ :=
              Fin.ext hzero
            rw [hfin, rot_zero q.1 hm]
          · ext
            dsimp only [s]
            by_cases hq0 : q.2.1 = 0
            · simp [hq0]
            · rw [Nat.mod_eq_of_lt (show 5 * n - q.2.1 < 5 * n by omega)]
              have hsub : 5 * n - (5 * n - q.2.1) = q.2.1 := by omega
              rw [hsub, Nat.mod_eq_of_lt q.2.2]
      · intro p _
        dsimp only
        rw [retCount_rot]
    rw [hbij]
    have hT : ∑ p ∈ T, (1 : ℚ) / (retCount p.1 : ℚ) =
        ∑ v ∈ balancedWords n,
          ∑ _s ∈ Finset.univ.filter (fun s : Fin (5 * n) => IsGood (rot v s)),
            (1 : ℚ) / (retCount v : ℚ) := by
      dsimp only [T]
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
    rw [hT]
    have hcard : ∀ v ∈ balancedWords n,
        ∑ _s ∈ Finset.univ.filter (fun s : Fin (5 * n) => IsGood (rot v s)),
          (1 : ℚ) / (retCount v : ℚ) = 1 := by
      intro v hv
      simp only [balancedWords, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.sum_const, nsmul_eq_mul]
      change (retCount v : ℚ) * ((1 : ℚ) / (retCount v : ℚ)) = 1
      have hpos : (retCount v : ℚ) ≠ 0 := by
        exact_mod_cast (retCount_pos hn hv).ne'
      field_simp
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact (eq_div_iff h5n_ne).mpr (by linarith)

/-! ### Part 2: Unique primitive decomposition and `goodWithRet` bijection -/

private def goodWithRet (n m : ℕ) : Finset (Fin (5 * n) → Bool) :=
  (goodWords n).filter (fun w => retCount w = m)

private def primCount (k : ℕ) : ℕ :=
  if k = 0 then 0 else (primWords k).card

private def P_series : PowerSeries ℚ :=
  PowerSeries.mk fun k => (primCount k : ℚ)

private def concatWord {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) : Fin (a + b) → Bool :=
  fun i => if h : i.1 < a then u ⟨i.1, h⟩ else v ⟨i.1 - a, by omega⟩

private lemma east_concat_le {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool)
    {k : ℕ} (hk : k ≤ a) :
    east (concatWord u v) k = east u k := by
  unfold east
  refine Finset.card_bij
    (fun i hi => ⟨i.1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hlt : i.1 < a := by omega
    simpa [concatWord, hlt] using hi.2
  · intro i1 _ i2 _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, by omega⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hj.1, by simp [concatWord, j.2, hj.2]⟩

private lemma north_concat_le {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool)
    {k : ℕ} (hk : k ≤ a) :
    north (concatWord u v) k = north u k := by
  have h1 := east_add_north (concatWord u v) (show k ≤ a + b by omega)
  have h2 := east_add_north u hk
  rw [east_concat_le u v hk] at h1
  omega

private lemma ht_concat_le {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool)
    {k : ℕ} (hk : k ≤ a) :
    ht (concatWord u v) k = ht u k := by
  unfold ht
  rw [east_concat_le u v hk, north_concat_le u v hk]

private lemma ht_concat_add {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool)
    {k : ℕ} (hk : k ≤ b) :
    ht (concatWord u v) (a + k) = ht u a + ht v k := by
  induction k with
  | zero =>
    rw [add_zero, ht_zero, add_zero, ht_concat_le u v (le_refl a)]
  | succ k ih =>
    have hlt : a + k < a + b := by omega
    rw [show a + (k + 1) = (a + k) + 1 by omega, ht_succ (concatWord u v) hlt,
      ih (by omega), ht_succ v (by omega)]
    have hstep : concatWord u v ⟨a + k, hlt⟩ = v ⟨k, by omega⟩ := by
      simp [concatWord]
    rw [hstep]
    ring

private def castWord {m n : ℕ} (h : m = n) (w : Fin m → Bool) : Fin n → Bool :=
  fun i => w ⟨i.1, h ▸ i.2⟩

private lemma ht_castWord {m n : ℕ} (h : m = n) (w : Fin m → Bool) (k : ℕ) :
    ht (castWord h w) k = ht w k := by
  subst h; rfl

private lemma retCount_eq_card_ht_zero {n : ℕ} {w : Fin (5 * n) → Bool} (hw : IsGood w) :
    retCount w = (Finset.univ.filter (fun s : Fin (5 * n) => ht w s.1 = 0)).card := by
  unfold retCount
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isGood_rot_iff_ht_zero hw s

private lemma card_goodWithRet_eq_coeff_pow (m : ℕ) :
    ∀ n : ℕ, ((goodWithRet n m).card : ℚ) = coeff n (P_series ^ m) := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, coeff_one]
    cases n with
    | zero =>
      simp only [ite_true]
      have hcard : (goodWithRet 0 0).card = 1 := by
        have huniv : goodWithRet 0 0 = Finset.univ := by
          ext w
          simp only [goodWithRet, goodWords, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · unfold IsBalanced east; simp
          · intro k hk
            have hk0 : k = 0 := by omega
            subst hk0; unfold east north; simp
          · unfold retCount; simp
        rw [huniv, Finset.card_univ]
        decide
      norm_cast
    | succ n =>
      simp only [Nat.succ_ne_zero, ite_false]
      have hempty : goodWithRet (n + 1) 0 = ∅ := by
        ext w
        simp only [goodWithRet, goodWords, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨hw, h0⟩
        have hpos := retCount_pos (Nat.succ_pos n) hw.1
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  | succ m ih =>
    intro n
    rw [pow_succ', coeff_mul]
    cases n with
    | zero =>
      have hempty : goodWithRet 0 (m + 1) = ∅ := by
        ext w
        simp only [goodWithRet, goodWords, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨_, hret⟩
        simp [retCount] at hret
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      simp [P_series, primCount]
    | succ n' =>
      set N := n' + 1
      have hN : 0 < N := Nat.succ_pos n'
      have hRHS :
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, coeff p.1 P_series * coeff p.2 (P_series ^ m) =
          ∑ k ∈ Finset.Icc 1 N, (primWords k).card * ((goodWithRet (N - k) m).card : ℚ) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a P_series * coeff b (P_series ^ m))]
        have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot0 : 0 ∉ Finset.Icc 1 N := by simp
        rw [hrange, Finset.sum_insert hnot0]
        have hP0 : coeff 0 P_series = 0 := by simp [P_series, primCount]
        rw [hP0, zero_mul, zero_add]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [← ih (N - k)]
        simp [P_series, primCount, show k ≠ 0 by omega]
      rw [hRHS]
      norm_cast
      -- Bijection between goodWithRet N (m+1) and Σ k ∈ Icc 1 N, primWords k ×ˢ goodWithRet (N - k) m
      set Sig := (Finset.Icc 1 N).sigma (fun k => primWords k ×ˢ goodWithRet (N - k) m)
      have hcard_sig :
          Sig.card = ∑ k ∈ Finset.Icc 1 N, (primWords k).card * (goodWithRet (N - k) m).card := by
        rw [Finset.card_sigma]
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.card_product _ _
      rw [← hcard_sig]
      symm
      refine Finset.card_bij
        (fun x hx =>
          castWord (show 5 * x.1 + 5 * (N - x.1) = 5 * N by
            have hk := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx).1).2
            omega) (concatWord x.2.1 x.2.2)) ?_ ?_ ?_
      · intro x hx
        rcases x with ⟨k, u, v⟩
        rw [Finset.mem_sigma] at hx
        rcases hx with ⟨hk, huv⟩
        rw [Finset.mem_Icc] at hk
        dsimp only at hk
        rw [Finset.mem_product] at huv
        rcases huv with ⟨hu, hv⟩
        simp only [primWords, Finset.mem_filter, Finset.mem_univ, true_and, IsPrim] at hu
        simp only [goodWithRet, goodWords, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have heq_len : 5 * k + 5 * (N - k) = 5 * N := by omega
        set w := castWord heq_len (concatWord u v)
        have hht_le : ∀ j ≤ 5 * k, ht w j = ht u j := fun j hj => by
          dsimp only [w]; rw [ht_castWord, ht_concat_le u v hj]
        have hht_ge : ∀ j ≤ 5 * (N - k), ht w (5 * k + j) = ht v j := fun j hj => by
          dsimp only [w]
          rw [ht_castWord, ht_concat_add u v hj, (ht_end_zero_iff u).mpr hu.2.1.1, zero_add]
        have hw_good : IsGood w := by
          refine ⟨?_, fun j hj => ?_⟩
          · rw [IsBalanced, ← ht_end_zero_iff]
            have h5N : ht w (5 * N) = ht w (5 * k + 5 * (N - k)) := congrArg (ht w) heq_len.symm
            rw [h5N, hht_ge (5 * (N - k)) (le_refl _)]
            exact (ht_end_zero_iff v).mpr hv.1.1
          · rw [← ht_nonneg_iff]
            by_cases hjk : j ≤ 5 * k
            · rw [hht_le j hjk]
              exact (ht_nonneg_iff u j).mpr (hu.2.1.2 j hjk)
            · have hj' : j = 5 * k + (j - 5 * k) := by omega
              rw [hj', hht_ge (j - 5 * k) (by omega)]
              exact (ht_nonneg_iff v (j - 5 * k)).mpr (hv.1.2 (j - 5 * k) (by omega))
        simp only [goodWithRet, goodWords, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hw_good, ?_⟩
        rw [retCount_eq_card_ht_zero hw_good]
        have hsplit_z :
            Finset.univ.filter (fun s : Fin (5 * N) => ht w s.1 = 0) =
            insert ⟨0, by omega⟩
              ((Finset.univ.filter (fun t : Fin (5 * (N - k)) => ht v t.1 = 0)).image
                (fun t => ⟨5 * k + t.1, by omega⟩)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, Fin.ext_iff]
          constructor
          · intro hs0
            by_cases h0 : s.1 = 0
            · exact Or.inl h0
            · right
              have hge : 5 * k ≤ s.1 := by
                by_contra hlt
                have hpos : 0 < ht u s.1 :=
                  (ht_pos_iff u s.1).mpr (hu.2.2 s.1 (by omega) (by omega))
                rw [hht_le s.1 (by omega)] at hs0
                omega
              refine ⟨⟨s.1 - 5 * k, by omega⟩, ?_, by dsimp only; omega⟩
              have heq_s : s.1 = 5 * k + (s.1 - 5 * k) := by omega
              rw [heq_s, hht_ge (s.1 - 5 * k) (by omega)] at hs0
              exact hs0
          · rintro (h0 | ⟨t, ht0, hst⟩)
            · rw [h0, ht_zero]
            · rw [← hst, hht_ge t.1 (le_of_lt t.2)]
              exact ht0
        have hnot0 : (⟨0, by omega⟩ : Fin (5 * N)) ∉
            (Finset.univ.filter (fun t : Fin (5 * (N - k)) => ht v t.1 = 0)).image
              (fun t => ⟨5 * k + t.1, by omega⟩) := by
          simp only [Finset.mem_image, Fin.ext_iff]
          rintro ⟨t, _, h⟩
          omega
        rw [hsplit_z, Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (fun t1 t2 h => by
            ext; have := congrArg Fin.val h; dsimp only at this; omega)]
        rw [← retCount_eq_card_ht_zero hv.1, hv.2]
      · intro x1 hx1 x2 hx2 heq
        rcases x1 with ⟨k1, u1, v1⟩
        rcases x2 with ⟨k2, u2, v2⟩
        rw [Finset.mem_sigma] at hx1 hx2
        rcases hx1 with ⟨hk1, huv1⟩
        rcases hx2 with ⟨hk2, huv2⟩
        rw [Finset.mem_Icc] at hk1 hk2
        dsimp only at hk1 hk2
        rw [Finset.mem_product] at huv1 huv2
        simp only [primWords, Finset.mem_filter, Finset.mem_univ, true_and, IsPrim] at huv1 huv2
        have hlen1 : 5 * k1 + 5 * (N - k1) = 5 * N := by omega
        have hlen2 : 5 * k2 + 5 * (N - k2) = 5 * N := by omega
        have hht_eq : ∀ j : ℕ,
            ht (castWord hlen1 (concatWord u1 v1)) j =
            ht (castWord hlen2 (concatWord u2 v2)) j := fun j => congrArg (fun w => ht w j) heq
        have hk_eq : k1 = k2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := hht_eq (5 * k1)
            rw [ht_castWord, ht_castWord, ht_concat_le u1 v1 (le_refl _),
              ht_concat_le u2 v2 (by omega), (ht_end_zero_iff u1).mpr huv1.1.2.1.1] at h1
            have hpos := (ht_pos_iff u2 (5 * k1)).mpr (huv2.1.2.2 (5 * k1) (by omega) (by omega))
            omega
          · have h1 := hht_eq (5 * k2)
            rw [ht_castWord, ht_castWord, ht_concat_le u1 v1 (by omega),
              ht_concat_le u2 v2 (le_refl _), (ht_end_zero_iff u2).mpr huv2.1.2.1.1] at h1
            have hpos := (ht_pos_iff u1 (5 * k2)).mpr (huv1.1.2.2 (5 * k2) (by omega) (by omega))
            omega
        subst hk_eq
        have huv_eq : (u1, v1) = (u2, v2) := by
          apply Prod.ext
          · ext i
            have hi := congrFun heq ⟨i.1, by omega⟩
            simpa [castWord, concatWord, i.2] using hi
          · ext i
            have hi := congrFun heq ⟨5 * k1 + i.1, by omega⟩
            simpa [castWord, concatWord, show ¬ (5 * k1 + i.1 < 5 * k1) by omega] using hi
        exact Sigma.ext rfl (heq_of_eq huv_eq)
      · intro w hw
        simp only [goodWithRet, goodWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨hw_good, hw_ret⟩
        set Z : Finset ℕ := (Finset.Icc 1 (5 * N)).filter (fun t => ht w t = 0)
        have hZ_ne : Z.Nonempty := by
          refine ⟨5 * N, ?_⟩
          simp only [Z, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, le_refl _⟩, (ht_end_zero_iff w).mpr hw_good.1⟩
        set t0 := Z.min' hZ_ne
        have ht0_mem : t0 ∈ Z := Finset.min'_mem Z hZ_ne
        simp only [Z, Finset.mem_filter, Finset.mem_Icc] at ht0_mem
        obtain ⟨k, hk_eq, _, _⟩ := ht_zero_dvd_five w ht0_mem.1.2 ht0_mem.2
        have hk_mem : k ∈ Finset.Icc 1 N := by
          rw [Finset.mem_Icc]; omega
        have heq_len : 5 * k + 5 * (N - k) = 5 * N := by omega
        let u : Fin (5 * k) → Bool := fun i => w ⟨i.1, by omega⟩
        let v : Fin (5 * (N - k)) → Bool := fun i => w ⟨5 * k + i.1, by omega⟩
        have hw_concat : castWord heq_len (concatWord u v) = w := by
          ext i
          dsimp only [castWord, concatWord, u, v]
          split_ifs with hlt
          · rfl
          · congr 1; ext; dsimp only; omega
        have hht_u : ∀ j ≤ 5 * k, ht u j = ht w j := fun j hj => by
          rw [← hw_concat, ht_castWord, ht_concat_le u v hj]
        have hht_v : ∀ j ≤ 5 * (N - k), ht v j = ht w (5 * k + j) := fun j hj => by
          rw [← hw_concat, ht_castWord, ht_concat_add u v hj]
          have hu0 : ht u (5 * k) = 0 := by
            rw [hht_u (5 * k) (le_refl _), ← hk_eq]; exact ht0_mem.2
          rw [hu0, zero_add]
        have hu_prim : u ∈ primWords k := by
          simp only [primWords, Finset.mem_filter, Finset.mem_univ, true_and, IsPrim]
          refine ⟨by omega, ⟨?_, fun j hj => ?_⟩, fun j hj1 hj2 => ?_⟩
          · rw [IsBalanced, ← ht_end_zero_iff, hht_u (5 * k) (le_refl _), ← hk_eq]
            exact ht0_mem.2
          · rw [← ht_nonneg_iff, hht_u j hj]
            exact (ht_nonneg_iff w j).mpr (hw_good.2 j (by omega))
          · rw [← ht_pos_iff, hht_u j (le_of_lt hj2)]
            have hnn : 0 ≤ ht w j := (ht_nonneg_iff w j).mpr (hw_good.2 j (by omega))
            have hne : ht w j ≠ 0 := by
              intro h0
              have hmem : j ∈ Z := by
                simp only [Z, Finset.mem_filter, Finset.mem_Icc]
                exact ⟨⟨by omega, by omega⟩, h0⟩
              have hle := Finset.min'_le Z j hmem
              omega
            omega
        have hv_good : IsGood v := by
          refine ⟨?_, fun j hj => ?_⟩
          · rw [IsBalanced, ← ht_end_zero_iff, hht_v (5 * (N - k)) (le_refl _), heq_len]
            exact (ht_end_zero_iff w).mpr hw_good.1
          · rw [← ht_nonneg_iff, hht_v j hj]
            exact (ht_nonneg_iff w (5 * k + j)).mpr (hw_good.2 (5 * k + j) (by omega))
        have hv_ret : retCount v = m := by
          rw [retCount_eq_card_ht_zero hv_good]
          rw [retCount_eq_card_ht_zero hw_good] at hw_ret
          have hsplit_z :
              Finset.univ.filter (fun s : Fin (5 * N) => ht w s.1 = 0) =
              insert ⟨0, by omega⟩
                ((Finset.univ.filter (fun t : Fin (5 * (N - k)) => ht v t.1 = 0)).image
                  (fun t => ⟨5 * k + t.1, by omega⟩)) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_image, Fin.ext_iff]
            constructor
            · intro hs0
              by_cases h0 : s.1 = 0
              · exact Or.inl h0
              · right
                have hge : 5 * k ≤ s.1 := by
                  have hmem : s.1 ∈ Z := by
                    simp only [Z, Finset.mem_filter, Finset.mem_Icc]
                    exact ⟨⟨by omega, le_of_lt s.2⟩, hs0⟩
                  have hle := Finset.min'_le Z s.1 hmem
                  omega
                refine ⟨⟨s.1 - 5 * k, by omega⟩, ?_, by dsimp only; omega⟩
                rw [hht_v (s.1 - 5 * k) (by omega), show 5 * k + (s.1 - 5 * k) = s.1 by omega]
                exact hs0
            · rintro (h0 | ⟨t, ht0, hst⟩)
              · rw [h0, ht_zero]
              · rw [← hst, ← hht_v t.1 (le_of_lt t.2)]
                exact ht0
          have hnot0 : (⟨0, by omega⟩ : Fin (5 * N)) ∉
              (Finset.univ.filter (fun t : Fin (5 * (N - k)) => ht v t.1 = 0)).image
                (fun t => ⟨5 * k + t.1, by omega⟩) := by
            simp only [Finset.mem_image, Fin.ext_iff]
            rintro ⟨t, _, h⟩
            omega
          rw [hsplit_z, Finset.card_insert_of_notMem hnot0,
            Finset.card_image_of_injective _ (fun t1 t2 h => by
              ext; have := congrArg Fin.val h; dsimp only at this; omega)] at hw_ret
          omega
        refine ⟨⟨k, (u, v)⟩, ?_, hw_concat⟩
        rw [Finset.mem_sigma]
        refine ⟨hk_mem, Finset.mem_product.mpr ⟨hu_prim, ?_⟩⟩
        simp only [goodWithRet, goodWords, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hv_good, hv_ret⟩

private lemma retCount_le_n {n : ℕ} {w : Fin (5 * n) → Bool} (hw : IsGood w) :
    retCount w ≤ n := by
  rw [retCount_eq_card_ht_zero hw]
  have hsub :
      (Finset.univ.filter (fun s : Fin (5 * n) => ht w s.1 = 0)).card ≤
      (Finset.range n).card := by
    refine Finset.card_le_card_of_injOn (fun s => s.1 / 5) ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      have := s.2
      omega
    · intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hs1 hs2
      obtain ⟨r1, hr1, _, _⟩ := ht_zero_dvd_five w (le_of_lt s1.2) hs1.2
      obtain ⟨r2, hr2, _, _⟩ := ht_zero_dvd_five w (le_of_lt s2.2) hs2.2
      dsimp only at heq
      ext
      omega
  rwa [Finset.card_range] at hsub

private def AQ : PowerSeries ℚ :=
  PowerSeries.mk fun n => (duchon n : ℚ)

private def L_series : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else ((5 * n).choose (2 * n) : ℚ) / (5 * n : ℚ)

private lemma coeff_P_pow_eq_zero_of_lt {m n : ℕ} (h : n < m) :
    coeff n (P_series ^ m) = 0 := by
  rw [← card_goodWithRet_eq_coeff_pow m n]
  have hempty : goodWithRet n m = ∅ := by
    ext w
    simp only [goodWithRet, goodWords, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨hw, hret⟩
    have hle := retCount_le_n hw
    omega
  rw [hempty, Finset.card_empty, Nat.cast_zero]

private lemma coeff_AQ_eq_sum_P_pow (n : ℕ) :
    coeff n AQ = ∑ m ∈ Finset.range (n + 1), coeff n (P_series ^ m) := by
  simp only [AQ, coeff_mk, duchon_eq_card_goodWords]
  have hpart : (goodWords n).card = ∑ m ∈ Finset.range (n + 1), (goodWithRet n m).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_range, goodWithRet, Finset.mem_filter]
      constructor
      · intro hw
        have hgood : IsGood w := (Finset.mem_filter.mp hw).2
        exact ⟨retCount w, Nat.lt_succ_of_le (retCount_le_n hgood), hw, rfl⟩
      · rintro ⟨_, _, hw, _⟩
        exact hw
    · intro m1 _ m2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w h1 h2
      simp only [goodWithRet, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro m _
  exact card_goodWithRet_eq_coeff_pow m n

private lemma AQ_mul_one_sub_P : AQ * (1 - P_series) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_one]
  cases n with
  | zero =>
    have hA0 : coeff 0 AQ = 1 := by
      rw [coeff_AQ_eq_sum_P_pow 0]; simp
    have hP0 : coeff 0 P_series = 0 := by simp [P_series, primCount]
    rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff, hA0, hP0]
    simp
  | succ n' =>
    simp only [Nat.succ_ne_zero, ite_false]
    set N := n' + 1
    have hAP : coeff N (AQ * P_series) =
        ∑ m ∈ Finset.range N, coeff N (P_series ^ (m + 1)) := by
      rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a AQ * coeff b P_series)]
      have h1 :
          ∑ k ∈ Finset.range (N + 1), coeff k AQ * coeff (N - k) P_series =
          ∑ k ∈ Finset.range (N + 1),
            (∑ m ∈ Finset.range N, coeff k (P_series ^ m)) * coeff (N - k) P_series := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        by_cases hp2 : N - k = 0
        · rw [hp2, show coeff 0 P_series = 0 by simp [P_series, primCount], mul_zero, mul_zero]
        · have hp1_lt : k < N := by omega
          rw [coeff_AQ_eq_sum_P_pow k]
          congr 1
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro m _ hnot
          rw [Finset.mem_range] at hnot
          exact coeff_P_pow_eq_zero_of_lt (by omega)
      rw [h1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [pow_succ, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (P_series ^ m) * coeff b P_series)]
    rw [hAP, coeff_AQ_eq_sum_P_pow N]
    rw [Finset.sum_range_succ']
    have h0 : coeff N (P_series ^ 0) = 0 := by
      rw [pow_zero, coeff_one, if_neg (Nat.succ_ne_zero n')]
    rw [h0, add_zero, sub_self]

private lemma coeff_L_eq_sum_P_pow {n : ℕ} (hn : 0 < n) :
    coeff n L_series =
    ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℚ)) * coeff n (P_series ^ m) := by
  simp only [L_series, coeff_mk, show n ≠ 0 by omega, ite_false]
  rw [← bizley_sum_inv hn]
  have hpart : goodWords n = (Finset.Icc 1 n).biUnion (fun m => goodWithRet n m) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_Icc, goodWithRet, Finset.mem_filter]
    constructor
    · intro hw
      have hgood : IsGood w := (Finset.mem_filter.mp hw).2
      exact ⟨retCount w, ⟨retCount_pos hn hgood.1, retCount_le_n hgood⟩, hw, rfl⟩
    · rintro ⟨_, _, hw, _⟩
      exact hw
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) (fun m => goodWithRet n m) := by
    intro m1 _ m2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    simp only [goodWithRet, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro m _
  have hcongr : ∑ w ∈ goodWithRet n m, (1 : ℚ) / (retCount w : ℚ) =
      ∑ _w ∈ goodWithRet n m, (1 : ℚ) / (m : ℚ) := by
    apply Finset.sum_congr rfl
    intro w hw
    simp only [goodWithRet, Finset.mem_filter] at hw
    rw [hw.2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← card_goodWithRet_eq_coeff_pow m n]
  ring

/-! ### Part 3: Formal derivative and truncated exponential for `AQ ^ p` -/

private def psDeriv (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f

private lemma coeff_psDeriv (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (psDeriv f) = ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f := by
  simp [psDeriv]

private lemma psDeriv_add (f g : PowerSeries ℚ) :
    psDeriv (f + g) = psDeriv f + psDeriv g := by
  ext n; simp [psDeriv, mul_add]

private lemma psDeriv_sub (f g : PowerSeries ℚ) :
    psDeriv (f - g) = psDeriv f - psDeriv g := by
  ext n; simp [psDeriv, mul_sub]

private lemma psDeriv_smul (c : ℚ) (f : PowerSeries ℚ) :
    psDeriv (c • f) = c • psDeriv f := by
  ext n; simp [psDeriv]; ring

private lemma psDeriv_one : psDeriv 1 = 0 := by
  ext n
  rw [coeff_psDeriv, coeff_one, if_neg (Nat.succ_ne_zero n), mul_zero, map_zero]

private lemma psDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    psDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, psDeriv (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext n; simp [psDeriv]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, psDeriv_add, ih]

private lemma psDeriv_mul (f g : PowerSeries ℚ) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  ext n
  rw [coeff_psDeriv, map_add, coeff_mul, coeff_mul, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a f * coeff b g),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (psDeriv f) * coeff b g),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a f * coeff b (psDeriv g))]
  have hL :
      ((n + 1 : ℕ) : ℚ) * ∑ k ∈ Finset.range (n + 2), coeff k f * coeff (n + 1 - k) g =
      ∑ k ∈ Finset.range (n + 2),
        ((k : ℚ) * coeff k f * coeff (n + 1 - k) g +
         coeff k f * ((n + 1 - k : ℕ) : ℚ) * coeff (n + 1 - k) g) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hsum : (k : ℚ) + ((n + 1 - k : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      norm_cast; omega
    calc
      ((n + 1 : ℕ) : ℚ) * (coeff k f * coeff (n + 1 - k) g)
        = ((k : ℚ) + ((n + 1 - k : ℕ) : ℚ)) * (coeff k f * coeff (n + 1 - k) g) := by rw [hsum]
      _ = (k : ℚ) * coeff k f * coeff (n + 1 - k) g +
            coeff k f * ((n + 1 - k : ℕ) : ℚ) * coeff (n + 1 - k) g := by ring
  rw [hL, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_psDeriv, show n + 1 - (k + 1) = n - k by omega]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coeff_psDeriv, show n + 1 - k = (n - k) + 1 by omega]
    ring

private lemma psDeriv_pow (f : PowerSeries ℚ) (m : ℕ) :
    psDeriv (f ^ m) = (m : ℚ) • (f ^ (m - 1) * psDeriv f) := by
  induction m with
  | zero =>
    rw [pow_zero, psDeriv_one, Nat.cast_zero, zero_smul]
  | succ m ih =>
    rw [pow_succ, psDeriv_mul, ih]
    cases m with
    | zero =>
      simp [pow_zero]
    | succ m' =>
      ext n
      simp only [map_add, coeff_smul, smul_eq_mul, Nat.add_sub_cancel]
      have hpow : f ^ (m' + 1) = f ^ m' * f := pow_succ f m'
      have heq : coeff n (f ^ m' * psDeriv f * f) = coeff n (f ^ (m' + 1) * psDeriv f) := by
        rw [hpow]; ring_nf
      rw [smul_mul_assoc, coeff_smul, smul_eq_mul, heq]
      push_cast
      ring

private lemma psDeriv_L_eq : psDeriv L_series = AQ * psDeriv P_series := by
  ext n
  rw [coeff_psDeriv, coeff_L_eq_sum_P_pow (Nat.succ_pos n)]
  rw [Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.Icc 1 (n + 1),
      ((n + 1 : ℕ) : ℚ) * ((1 / (m : ℚ)) * coeff (n + 1) (P_series ^ m)) =
      coeff n (P_series ^ (m - 1) * psDeriv P_series) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_ne : (m : ℚ) ≠ 0 := by have := hm.1; positivity
    have hd := congrArg (coeff n) (psDeriv_pow P_series m)
    rw [coeff_psDeriv, coeff_smul, smul_eq_mul] at hd
    calc
      ((n + 1 : ℕ) : ℚ) * ((1 / (m : ℚ)) * coeff (n + 1) (P_series ^ m))
        = (1 / (m : ℚ)) * (((n + 1 : ℕ) : ℚ) * coeff (n + 1) (P_series ^ m)) := by ring
      _ = (1 / (m : ℚ)) * ((m : ℚ) * coeff n (P_series ^ (m - 1) * psDeriv P_series)) := by rw [hd]
      _ = coeff n (P_series ^ (m - 1) * psDeriv P_series) := by field_simp
  rw [Finset.sum_congr rfl hterm]
  have hshift :
      ∑ m ∈ Finset.Icc 1 (n + 1), coeff n (P_series ^ (m - 1) * psDeriv P_series) =
      ∑ j ∈ Finset.range (n + 1), coeff n (P_series ^ j * psDeriv P_series) := by
    refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m1 hm1 m2 hm2 h; rw [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; dsimp only at h; omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro m _; rfl
  rw [hshift, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a AQ * coeff b (psDeriv P_series))]
  have hsum :
      ∑ j ∈ Finset.range (n + 1), coeff n (P_series ^ j * psDeriv P_series) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (n + 1), coeff k (P_series ^ j)) * coeff (n - k) (psDeriv P_series) := by
    have hexp : ∀ j, coeff n (P_series ^ j * psDeriv P_series) =
        ∑ k ∈ Finset.range (n + 1), coeff k (P_series ^ j) * coeff (n - k) (psDeriv P_series) :=
      fun j => by
        rw [coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (P_series ^ j) * coeff b (psDeriv P_series))]
    simp_rw [hexp, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  congr 1
  rw [coeff_AQ_eq_sum_P_pow k]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hnot
  rw [Finset.mem_range] at hnot
  exact coeff_P_pow_eq_zero_of_lt (by omega)

private lemma psDeriv_AQ_eq : psDeriv AQ = AQ * psDeriv L_series := by
  have hd := congrArg psDeriv AQ_mul_one_sub_P
  rw [psDeriv_mul, psDeriv_one, psDeriv_sub, psDeriv_one, zero_sub, mul_neg] at hd
  have h1 : psDeriv AQ * (1 - P_series) = AQ * psDeriv P_series := by
    linear_combination hd
  calc
    psDeriv AQ = psDeriv AQ * (1 - P_series) * AQ := by
      rw [mul_assoc, mul_comm (1 - P_series) AQ, AQ_mul_one_sub_P, mul_one]
    _ = (AQ * psDeriv P_series) * AQ := by rw [h1]
    _ = AQ * (AQ * psDeriv P_series) := by ring
    _ = AQ * psDeriv L_series := by rw [psDeriv_L_eq]

private lemma coeff_L_pow_eq_zero_of_lt {m n : ℕ} (h : n < m) :
    coeff n (L_series ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (L_series ^ m) * coeff b L_series)]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hj2 : n - j = 0
    · rw [hj2, show coeff 0 L_series = 0 by simp [L_series], mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma coeff_AQ_pow_eq_truncExp (p : ℕ) (hp : 0 < p) :
    ∀ n ≤ p,
      coeff n (AQ ^ p) =
      ∑ m ∈ Finset.range (p + 1),
        ((p : ℚ) ^ m / (m.factorial : ℚ)) * coeff n (L_series ^ m) := by
  set E : PowerSeries ℚ :=
    ∑ m ∈ Finset.range (p + 1), ((p : ℚ) ^ m / (m.factorial : ℚ)) • (L_series ^ m)
  have hE_coeff : ∀ n, coeff n E =
      ∑ m ∈ Finset.range (p + 1),
        ((p : ℚ) ^ m / (m.factorial : ℚ)) * coeff n (L_series ^ m) := by
    intro n
    dsimp only [E]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [coeff_smul, smul_eq_mul]
  have hB_deriv : psDeriv (AQ ^ p) = AQ ^ p * ((p : ℚ) • psDeriv L_series) := by
    rw [psDeriv_pow, psDeriv_AQ_eq]
    have hpow : AQ ^ (p - 1) * AQ = AQ ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    ext n
    simp only [coeff_smul, smul_eq_mul]
    have hmul : AQ ^ (p - 1) * (AQ * psDeriv L_series) = AQ ^ p * psDeriv L_series := by
      rw [← mul_assoc, hpow]
    rw [hmul, mul_smul_comm, coeff_smul, smul_eq_mul]
  have hE_deriv : ∀ k < p, coeff k (psDeriv E) = coeff k (E * ((p : ℚ) • psDeriv L_series)) := by
    intro k hk
    have hdE : psDeriv E =
        (∑ m ∈ Finset.range p, ((p : ℚ) ^ m / (m.factorial : ℚ)) • (L_series ^ m)) *
          ((p : ℚ) • psDeriv L_series) := by
      dsimp only [E]
      rw [psDeriv_sum, Finset.sum_range_succ']
      have h0 : psDeriv (((p : ℚ) ^ 0 / ((0 : ℕ).factorial : ℚ)) • (L_series ^ 0)) = 0 := by
        rw [pow_zero, pow_zero, psDeriv_smul, psDeriv_one, smul_zero]
      rw [h0, add_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [psDeriv_smul, psDeriv_pow, Nat.add_sub_cancel]
      ext r
      simp only [coeff_smul, smul_eq_mul, smul_mul_assoc, mul_smul_comm]
      have hfac : (((m + 1).factorial : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_ne : (m.factorial : ℚ) ≠ 0 := by positivity
      have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hfac, pow_succ]
      field_simp
    rw [hdE]
    have hE_split : E =
        (∑ m ∈ Finset.range p, ((p : ℚ) ^ m / (m.factorial : ℚ)) • (L_series ^ m)) +
        ((p : ℚ) ^ p / (p.factorial : ℚ)) • (L_series ^ p) := by
      dsimp only [E]
      rw [Finset.sum_range_succ]
    conv_rhs => rw [hE_split, add_mul, map_add]
    have htail : coeff k (((p : ℚ) ^ p / (p.factorial : ℚ)) • (L_series ^ p) *
        ((p : ℚ) • psDeriv L_series)) = 0 := by
      rw [smul_mul_assoc, coeff_smul, smul_eq_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => coeff a (L_series ^ p) * coeff b ((p : ℚ) • psDeriv L_series))]
      have hzero : ∑ j ∈ Finset.range (k + 1),
          coeff j (L_series ^ p) * coeff (k - j) ((p : ℚ) • psDeriv L_series) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        rw [coeff_L_pow_eq_zero_of_lt (by omega), zero_mul]
      rw [hzero, mul_zero]
    rw [htail, add_zero]
  have hmain : ∀ n ≤ p, coeff n (AQ ^ p) = coeff n E := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        intro _
        rw [hE_coeff 0, Finset.sum_range_succ']
        have hsum0 : ∑ m ∈ Finset.range p,
            ((p : ℚ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℚ)) * coeff 0 (L_series ^ (m + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          rw [coeff_L_pow_eq_zero_of_lt (Nat.succ_pos m), mul_zero]
        rw [hsum0, zero_add]
        have hA0 : coeff 0 AQ = 1 := by rw [coeff_AQ_eq_sum_P_pow 0]; simp
        rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hA0]
        simp
      | succ k =>
        intro hk_le
        have hk_lt : k < p := by omega
        have h1 : ((k + 1 : ℕ) : ℚ) * coeff (k + 1) (AQ ^ p) =
            coeff k (AQ ^ p * ((p : ℚ) • psDeriv L_series)) := by
          rw [← coeff_psDeriv, hB_deriv]
        have h2 : ((k + 1 : ℕ) : ℚ) * coeff (k + 1) E =
            coeff k (E * ((p : ℚ) • psDeriv L_series)) := by
          rw [← coeff_psDeriv, hE_deriv k hk_lt]
        have h3 : coeff k (AQ ^ p * ((p : ℚ) • psDeriv L_series)) =
            coeff k (E * ((p : ℚ) • psDeriv L_series)) := by
          rw [coeff_mul, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => coeff a (AQ ^ p) * coeff b ((p : ℚ) • psDeriv L_series)),
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => coeff a E * coeff b ((p : ℚ) • psDeriv L_series))]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [ih j hj (by omega)]
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact mul_left_cancel₀ hne (by rw [h1, h2, h3])
  intro n hn
  rw [hmain n hn, hE_coeff n]

/-! ### Part 4: Divisibility, Kummer's floor lemma, and Jacobsthal-Kazandzidis mod `p ^ 3` -/

private lemma five_dvd_choose_five (n : ℕ) (hn : 0 < n) :
    5 ∣ (5 * n).choose (2 * n) := by
  have h1 : 2 * (5 * n).choose (2 * n) = 5 * (5 * n - 1).choose (2 * n - 1) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (show 2 * n ≤ 5 * n by omega)
    have hmul2 := Nat.choose_mul_factorial_mul_factorial (show 2 * n - 1 ≤ 5 * n - 1 by omega)
    have hsub1 : 5 * n - 2 * n = 3 * n := by omega
    have hsub2 : 5 * n - 1 - (2 * n - 1) = 3 * n := by omega
    rw [hsub1] at hmul
    rw [hsub2] at hmul2
    have hf5 : (5 * n).factorial = (5 * n) * (5 * n - 1).factorial := by
      conv_lhs => rw [show 5 * n = (5 * n - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega)]
    have hf2 : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel (by omega)]
    rw [hf5, hf2] at hmul
    have hpos : 0 < n * (2 * n - 1).factorial * (3 * n).factorial := by positivity
    apply Nat.mul_right_cancel hpos
    calc
      2 * (5 * n).choose (2 * n) * (n * (2 * n - 1).factorial * (3 * n).factorial)
        = (5 * n).choose (2 * n) * (2 * n * (2 * n - 1).factorial) * (3 * n).factorial := by ring
      _ = 5 * n * (5 * n - 1).factorial := hmul
      _ = 5 * n * ((5 * n - 1).choose (2 * n - 1) * (2 * n - 1).factorial * (3 * n).factorial) := by
            rw [hmul2]
      _ = 5 * (5 * n - 1).choose (2 * n - 1) * (n * (2 * n - 1).factorial * (3 * n).factorial) := by
            ring
  have hdvd : 5 ∣ 2 * (5 * n).choose (2 * n) := ⟨(5 * n - 1).choose (2 * n - 1), h1⟩
  exact (show Nat.Coprime 5 2 by decide).dvd_of_dvd_mul_left hdvd

private def nonMul (p N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun j => ¬ p ∣ j)

private def Fp (p N : ℕ) : ℕ :=
  ∏ j ∈ nonMul p N, j

private lemma Fp_zero (p : ℕ) : Fp p 0 = 1 := by
  simp [Fp, nonMul]

private lemma Fp_succ_of_dvd {p N : ℕ} (h : p ∣ N) : Fp p (N + 1) = Fp p N := by
  unfold Fp nonMul
  rw [Finset.range_add_one, Finset.filter_insert, if_neg (not_not.mpr h)]

private lemma Fp_succ_of_not_dvd {p N : ℕ} (h : ¬ p ∣ N) : Fp p (N + 1) = N * Fp p N := by
  unfold Fp nonMul
  rw [Finset.range_add_one, Finset.filter_insert, if_pos h]
  have hnot : N ∉ (Finset.range N).filter (fun j => ¬ p ∣ j) := by simp
  rw [Finset.prod_insert hnot]

private lemma factorial_decomp (p : ℕ) (hp : 0 < p) (N : ℕ) :
    N.factorial = p ^ (N / p) * (N / p).factorial * Fp p (N + 1) := by
  induction N with
  | zero =>
    simp [Fp_succ_of_dvd (dvd_zero p), Fp_zero]
  | succ N ih =>
    by_cases h : p ∣ N + 1
    · rcases h with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hne
        · omega
        · exact Nat.pos_of_ne_zero hne
      have hdiv1 : (N + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left q hp]
      have hdiv0 : N / p = q - 1 := by
        have hN : N = p * (q - 1) + (p - 1) := by
          have : p * q = p * (q - 1) + p := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
          omega
        rw [hN, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]
      have hq_eq : q = (N / p) + 1 := by omega
      rw [Nat.factorial_succ, ih, Fp_succ_of_dvd ⟨q, hq⟩, hdiv1, hq_eq,
        pow_succ, Nat.factorial_succ]
      have hNp : N + 1 = p * (N / p + 1) := by rw [hq, hq_eq]
      rw [hNp]; ring
    · have hdiv : (N + 1) / p = N / p := by
        have hm := Nat.div_add_mod N p
        have hlt : N % p < p := Nat.mod_lt N hp
        have hlt1 : N % p + 1 < p := by
          by_contra hge
          have heq : N % p + 1 = p := by omega
          apply h
          refine ⟨N / p + 1, ?_⟩
          have : p * (N / p + 1) = p * (N / p) + p := by ring
          omega
        have hN1 : N + 1 = p * (N / p) + (N % p + 1) := by omega
        rw [hN1, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt1, add_zero]
      rw [Nat.factorial_succ, ih, Fp_succ_of_not_dvd h, hdiv]
      ring

private lemma coprime_Fp {p : ℕ} (hp : p.Prime) (N : ℕ) : Nat.Coprime (Fp p N) p := by
  unfold Fp
  refine Nat.Coprime.prod_left ?_
  intro j hj
  simp only [nonMul, Finset.mem_filter] at hj
  exact (hp.coprime_iff_not_dvd.mpr hj.2).symm

private lemma kummer_five_pair {p j : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hj1 : 1 ≤ j) (hjp : j < p) :
    p ∣ (5 * j).choose (2 * j) ∨ p ∣ (5 * (p - j)).choose (2 * (p - j)) := by
  have hdvd_of_gt : ∀ r : ℕ, 1 ≤ r → r < p →
      (2 * r) / p + (3 * r) / p < (5 * r) / p → p ∣ (5 * r).choose (2 * r) := by
    intro r hr1 hrp hlt
    have hmul := Nat.choose_mul_factorial_mul_factorial (show 2 * r ≤ 5 * r by omega)
    rw [show 5 * r - 2 * r = 3 * r by omega] at hmul
    rw [factorial_decomp p hp.pos (5 * r), factorial_decomp p hp.pos (2 * r),
      factorial_decomp p hp.pos (3 * r)] at hmul
    have h5lt : (5 * r) / p < p :=
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
    have h2lt : (2 * r) / p < p :=
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
    have h3lt : (3 * r) / p < p :=
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
    have hcop_fac : ∀ t < p, Nat.Coprime t.factorial p := by
      intro t ht
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (by
        intro hd
        have := hp.dvd_factorial.mp hd
        omega)
    have hcop_den :
        Nat.Coprime (((2 * r) / p).factorial * Fp p (2 * r + 1) *
          (((3 * r) / p).factorial * Fp p (3 * r + 1))) p :=
      (((hcop_fac _ h2lt).mul_left (coprime_Fp hp _)).mul_left
        ((hcop_fac _ h3lt).mul_left (coprime_Fp hp _)))
    have hpow_pos : 0 < p ^ ((2 * r) / p + (3 * r) / p) := pow_pos hp.pos _
    have hcancel :
        (5 * r).choose (2 * r) *
          (((2 * r) / p).factorial * Fp p (2 * r + 1) *
            (((3 * r) / p).factorial * Fp p (3 * r + 1))) =
        p ^ ((5 * r) / p - ((2 * r) / p + (3 * r) / p)) *
          (((5 * r) / p).factorial * Fp p (5 * r + 1)) := by
      apply Nat.mul_left_cancel hpow_pos
      calc
        p ^ ((2 * r) / p + (3 * r) / p) *
            ((5 * r).choose (2 * r) *
              (((2 * r) / p).factorial * Fp p (2 * r + 1) *
                (((3 * r) / p).factorial * Fp p (3 * r + 1))))
          = (5 * r).choose (2 * r) *
              (p ^ ((2 * r) / p) * ((2 * r) / p).factorial * Fp p (2 * r + 1)) *
              (p ^ ((3 * r) / p) * ((3 * r) / p).factorial * Fp p (3 * r + 1)) := by
                rw [pow_add]; ring
        _ = p ^ ((5 * r) / p) * ((5 * r) / p).factorial * Fp p (5 * r + 1) := hmul
        _ = p ^ ((2 * r) / p + (3 * r) / p) *
              (p ^ ((5 * r) / p - ((2 * r) / p + (3 * r) / p)) *
                (((5 * r) / p).factorial * Fp p (5 * r + 1))) := by
                  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]; ring
    have hp_dvd : p ∣ (5 * r).choose (2 * r) *
        (((2 * r) / p).factorial * Fp p (2 * r + 1) *
          (((3 * r) / p).factorial * Fp p (3 * r + 1))) := by
      rw [hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    exact hcop_den.symm.dvd_of_dvd_mul_right hp_dvd
  by_cases hgt : (2 * j) / p + (3 * j) / p < (5 * j) / p
  · exact Or.inl (hdvd_of_gt j hj1 hjp hgt)
  · right
    apply hdvd_of_gt (p - j) (by omega) (by omega)
    have hnot_dvd : ∀ c : ℕ, 1 ≤ c → c ≤ 5 → ¬ p ∣ (c * j) := by
      intro c hc1 hc5 hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · have := Nat.le_of_dvd (by omega) h2; omega
    have hcomp : ∀ c : ℕ, 1 ≤ c → c ≤ 5 →
        (c * (p - j)) / p = c - 1 - (c * j) / p := by
      intro c hc1 hc5
      have hnd := hnot_dvd c hc1 hc5
      have hmod_pos : 0 < (c * j) % p := by
        by_contra h0
        exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
      have hmod_lt : (c * j) % p < p := Nat.mod_lt _ hp.pos
      have hdm := Nat.div_add_mod (c * j) p
      have hq_lt : (c * j) / p < c := by
        have : c * j < p * c := by nlinarith
        exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
      have hcp : c * (p - j) = p * (c - 1 - (c * j) / p) + (p - (c * j) % p) := by
        have h1 : c * (p - j) + c * j = c * p := by
          rw [← mul_add, Nat.sub_add_cancel (by omega)]
        have h2 : p * (c - 1 - (c * j) / p) + p * ((c * j) / p) + p = c * p := by
          have : (c - 1 - (c * j) / p) + (c * j) / p + 1 = c := by omega
          calc
            p * (c - 1 - (c * j) / p) + p * ((c * j) / p) + p
              = p * ((c - 1 - (c * j) / p) + (c * j) / p + 1) := by ring
            _ = p * c := by rw [this]
            _ = c * p := mul_comm p c
        omega
      rw [hcp, Nat.mul_add_div hp.pos,
        show (p - c * j % p) / p = 0 from Nat.div_eq_of_lt (by omega), add_zero]
    have h2 := hcomp 2 (by decide) (by decide)
    have h3 := hcomp 3 (by decide) (by decide)
    have h5 := hcomp 5 (by decide) (by decide)
    have hge : (2 * j) / p + (3 * j) / p ≤ (5 * j) / p := by
      have h1 := Nat.div_add_mod (2 * j) p
      have h2' := Nat.div_add_mod (3 * j) p
      have h3' := Nat.div_add_mod (5 * j) p
      have hmul_le : p * ((2 * j) / p + (3 * j) / p) ≤ 5 * j := by
        rw [mul_add]; omega
      exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
    have heq : (2 * j) / p + (3 * j) / p = (5 * j) / p := by omega
    have h5lt : (5 * j) / p < 5 := by
      have : 5 * j < p * 5 := by nlinarith
      exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
    have h2lt : (2 * j) / p < 2 := by
      have : 2 * j < p * 2 := by nlinarith
      exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
    have h3lt : (3 * j) / p < 3 := by
      have : 3 * j < p * 3 := by nlinarith
      exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
    omega

private lemma isUnit_natCast_zmod_pow {p k a : ℕ} (hcop : Nat.Coprime a p) :
    IsUnit (a : ZMod (p ^ k)) :=
  (ZMod.isUnit_iff_coprime a (p ^ k)).mpr (hcop.pow_right k)

private lemma isUnit_of_not_dvd {p k j : ℕ} (hp : p.Prime) (hj : ¬ p ∣ j) :
    IsUnit (j : ZMod (p ^ k)) :=
  isUnit_natCast_zmod_pow ((hp.coprime_iff_not_dvd.mpr hj).symm)

private lemma isUnit_two_zmod_pow {p m : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    IsUnit (2 : ZMod (p ^ m)) := by
  have h : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  exact_mod_cast isUnit_of_not_dvd (k := m) hp h

private lemma isUnit_three_zmod_pow {p m : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    IsUnit (3 : ZMod (p ^ m)) := by
  have h : ¬ p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  exact_mod_cast isUnit_of_not_dvd (k := m) hp h

private lemma isUnit_five_zmod_pow {p m : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    IsUnit (5 : ZMod (p ^ m)) := by
  have h : ¬ p ∣ 5 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  exact_mod_cast isUnit_of_not_dvd (k := m) hp h

private lemma not_dvd_sub_of_dvd {p B j : ℕ} (hpB : p ∣ B) (hj : ¬ p ∣ j) (hle : j ≤ B) :
    ¬ p ∣ (B - j) := by
  intro hdvd
  apply hj
  rcases hpB with ⟨a, ha⟩
  rcases hdvd with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  rw [Nat.mul_sub]
  omega

private lemma zmod_inv_eq_of_isUnit {m : ℕ} (a : ZMod m) (h : IsUnit a) :
    a * a⁻¹ = 1 :=
  ZMod.mul_inv_of_unit a h

private lemma prod_add_cube_zero {m : ℕ} (S : Finset ℕ) (A : ZMod m)
    (hA3 : A ^ 3 = 0) (hu : ∀ j ∈ S, IsUnit (j : ZMod m)) :
    2 * ∏ j ∈ S, (A + (j : ZMod m)) =
    (∏ j ∈ S, (j : ZMod m)) *
      (2 + 2 * A * (∑ j ∈ S, (j : ZMod m)⁻¹) +
        A ^ 2 * ((∑ j ∈ S, (j : ZMod m)⁻¹) ^ 2 - ∑ j ∈ S, ((j : ZMod m)⁻¹) ^ 2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hua : IsUnit (a : ZMod m) := hu a (Finset.mem_insert_self a s)
    have hus : ∀ j ∈ s, IsUnit (j : ZMod m) := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have ihs := ih hus
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hmul_inv : (a : ZMod m) * (a : ZMod m)⁻¹ = 1 := zmod_inv_eq_of_isUnit (a : ZMod m) hua
    set P := ∏ j ∈ s, (j : ZMod m)
    set Q := ∏ j ∈ s, (A + (j : ZMod m))
    set s1 := ∑ j ∈ s, (j : ZMod m)⁻¹
    set s2 := ∑ j ∈ s, ((j : ZMod m)⁻¹) ^ 2
    set u := (a : ZMod m)
    set v := (a : ZMod m)⁻¹
    calc
      2 * ((A + u) * Q) = (A + u) * (2 * Q) := by ring
      _ = (A + u) * (P * (2 + 2 * A * s1 + A ^ 2 * (s1 ^ 2 - s2))) := by rw [ihs]
      _ = (u * P) * (2 + 2 * A * (v + s1) + A ^ 2 * ((v + s1) ^ 2 - (v ^ 2 + s2)))
          + P * (1 - u * v) * (2 * A + 2 * A ^ 2 * s1)
          + P * (A ^ 3) * (s1 ^ 2 - s2) := by ring
      _ = (u * P) * (2 + 2 * A * (v + s1) + A ^ 2 * ((v + s1) ^ 2 - (v ^ 2 + s2))) := by
          rw [hmul_inv, hA3]; ring

private lemma sum_inv_sq_zmod_p {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∑ j ∈ nonMul p p, ((j : ZMod (p ^ 1))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  set S : ZMod (p ^ 1) := ∑ j ∈ nonMul p p, ((j : ZMod (p ^ 1))⁻¹) ^ 2
  have hval_nd : ∀ u : (ZMod (p ^ 1))ˣ, ¬ p ∣ (u : ZMod (p ^ 1)).val := by
    intro u hdvd
    have hu : IsUnit (((u : ZMod (p ^ 1)).val : ZMod (p ^ 1))) := by
      rw [ZMod.natCast_zmod_val]; exact u.isUnit
    have hcop : Nat.Coprime (u : ZMod (p ^ 1)).val (p ^ 1) :=
      (ZMod.isUnit_iff_coprime _ _).mp hu
    have h1 : p ∣ Nat.gcd (u : ZMod (p ^ 1)).val (p ^ 1) :=
      Nat.dvd_gcd hdvd (by rw [pow_one])
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hbij : ∑ u : (ZMod (p ^ 1))ˣ, (((u : ZMod (p ^ 1))⁻¹) ^ 2) = S := by
    symm
    refine Finset.sum_nbij (fun j =>
      if h : ¬ p ∣ j then (isUnit_of_not_dvd (k := 1) hp h).unit else 1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range] at hj1 hj2
      dsimp only at heq
      rw [dif_pos hj1.2, dif_pos hj2.2] at heq
      have hcast : (j1 : ZMod (p ^ 1)) = (j2 : ZMod (p ^ 1)) := by
        have := congrArg Units.val heq
        simpa using this
      have hv := congrArg ZMod.val hcast
      have hlt1 : j1 < p ^ 1 := by rw [pow_one]; exact hj1.1
      have hlt2 : j2 < p ^ 1 := by rw [pow_one]; exact hj2.1
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    · intro u _
      refine ⟨(u : ZMod (p ^ 1)).val, ?_, ?_⟩
      · rw [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_of_lt_of_eq (ZMod.val_lt (u : ZMod (p ^ 1))) (pow_one p), hval_nd u⟩
      · dsimp only
        rw [dif_pos (hval_nd u)]
        ext
        simp
    · intro j hj
      have hjnd : ¬ p ∣ j := (Finset.mem_filter.mp hj).2
      rw [dif_pos hjnd]
      simp
  have h2u : IsUnit (2 : ZMod (p ^ 1)) := isUnit_two_zmod_pow hp hp7
  have h3u : IsUnit (3 : ZMod (p ^ 1)) := isUnit_three_zmod_pow hp hp7
  set u2 : (ZMod (p ^ 1))ˣ := h2u.unit
  have hscale : (4 : ZMod (p ^ 1)) * S = S := by
    have hreindex : S =
        ∑ u : (ZMod (p ^ 1))ˣ, ((((u2 * u : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1))⁻¹) ^ 2) := by
      rw [← hbij]
      symm
      exact Equiv.sum_comp (Equiv.mulLeft u2) (fun u : (ZMod (p ^ 1))ˣ => (((u : ZMod (p ^ 1))⁻¹) ^ 2))
    have hfac : S = ((2 : ZMod (p ^ 1))⁻¹) ^ 2 * S := by
      conv_lhs => rw [hreindex]
      rw [← hbij, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      have hmul : ((u2 * u : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) =
          (2 : ZMod (p ^ 1)) * (u : ZMod (p ^ 1)) := by simp [u2]
      rw [hmul]
      have hinv_eq : ((2 : ZMod (p ^ 1)) * (u : ZMod (p ^ 1)))⁻¹ =
          (2 : ZMod (p ^ 1))⁻¹ * (u : ZMod (p ^ 1))⁻¹ := by
        have h1 : ((2 : ZMod (p ^ 1)) * (u : ZMod (p ^ 1))) *
            ((2 : ZMod (p ^ 1))⁻¹ * (u : ZMod (p ^ 1))⁻¹) = 1 := by
          calc
            ((2 : ZMod (p ^ 1)) * (u : ZMod (p ^ 1))) *
                ((2 : ZMod (p ^ 1))⁻¹ * (u : ZMod (p ^ 1))⁻¹)
              = ((2 : ZMod (p ^ 1)) * (2 : ZMod (p ^ 1))⁻¹) *
                ((u : ZMod (p ^ 1)) * (u : ZMod (p ^ 1))⁻¹) := by ring
            _ = 1 * 1 := by rw [zmod_inv_eq_of_isUnit _ h2u, zmod_inv_eq_of_isUnit _ u.isUnit]
            _ = 1 := one_mul 1
        have hprod : IsUnit ((2 : ZMod (p ^ 1)) * (u : ZMod (p ^ 1))) := h2u.mul u.isUnit
        exact hprod.mul_left_cancel ((zmod_inv_eq_of_isUnit _ hprod).trans h1.symm)
      rw [hinv_eq, mul_pow]
    have h2sq : (4 : ZMod (p ^ 1)) * ((2 : ZMod (p ^ 1))⁻¹) ^ 2 = 1 := by
      have h4 : (4 : ZMod (p ^ 1)) = (2 : ZMod (p ^ 1)) * (2 : ZMod (p ^ 1)) := by norm_num
      rw [h4]
      calc
        (2 : ZMod (p ^ 1)) * (2 : ZMod (p ^ 1)) * ((2 : ZMod (p ^ 1))⁻¹) ^ 2
          = ((2 : ZMod (p ^ 1)) * (2 : ZMod (p ^ 1))⁻¹) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [zmod_inv_eq_of_isUnit _ h2u]
        _ = 1 := one_pow 2
    calc
      (4 : ZMod (p ^ 1)) * S = (4 : ZMod (p ^ 1)) * (((2 : ZMod (p ^ 1))⁻¹) ^ 2 * S) := by
        conv_lhs => rw [hfac]
      _ = ((4 : ZMod (p ^ 1)) * ((2 : ZMod (p ^ 1))⁻¹) ^ 2) * S := by ring
      _ = 1 * S := by rw [h2sq]
      _ = S := one_mul S
  have h3S : (3 : ZMod (p ^ 1)) * S = 0 := by
    have h3 : (3 : ZMod (p ^ 1)) = 4 - 1 := by norm_num
    rw [h3, sub_mul, one_mul, hscale, sub_self]
  exact h3u.mul_left_cancel (by rw [mul_zero]; exact h3S)

private lemma castHom_inv_pow {p a b j : ℕ} (hp : p.Prime) (hab : a ≤ b) (hj : ¬ p ∣ j) :
    ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)) ((j : ZMod (p ^ b))⁻¹) =
      (j : ZMod (p ^ a))⁻¹ := by
  have hua : IsUnit (j : ZMod (p ^ a)) := isUnit_of_not_dvd hp hj
  have hub : IsUnit (j : ZMod (p ^ b)) := isUnit_of_not_dvd hp hj
  apply hua.mul_left_cancel
  have h1 : (j : ZMod (p ^ a)) *
      ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)) ((j : ZMod (p ^ b))⁻¹) =
      ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a))
        ((j : ZMod (p ^ b)) * (j : ZMod (p ^ b))⁻¹) := by
    rw [map_mul, map_natCast]
  rw [h1, zmod_inv_eq_of_isUnit _ hub, map_one, zmod_inv_eq_of_isUnit _ hua]

private lemma exists_pow_mul_of_castHom_eq_zero {p a b : ℕ} (hp : p.Prime) (hab : a ≤ b)
    {x : ZMod (p ^ b)}
    (hx : ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)) x = 0) :
    ∃ c : ZMod (p ^ b), x = ((p ^ a : ℕ) : ZMod (p ^ b)) * c := by
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have hval : (x.val : ZMod (p ^ a)) = 0 := by
    have h1 := congrArg (ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)))
      (ZMod.natCast_zmod_val x)
    rw [map_natCast, hx] at h1
    exact h1
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff x.val (p ^ a)).1 hval
  refine ⟨(q : ZMod (p ^ b)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]

private lemma nonMul_add_shift {p A B : ℕ} (hA : p ∣ A) :
    nonMul p (A + B) = nonMul p A ∪ (nonMul p B).image (fun j => A + j) := by
  ext x
  simp only [nonMul, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hx, hnd⟩
    by_cases hlt : x < A
    · exact Or.inl ⟨hlt, hnd⟩
    · refine Or.inr ⟨x - A, ⟨by omega, ?_⟩, by omega⟩
      intro hdvd
      apply hnd
      have h1 : p ∣ A + (x - A) := dvd_add hA hdvd
      rwa [Nat.add_sub_cancel' (by omega)] at h1
  · rintro (⟨hlt, hnd⟩ | ⟨j, ⟨hjlt, hjnd⟩, rfl⟩)
    · exact ⟨by omega, hnd⟩
    · refine ⟨by omega, ?_⟩
      intro hdvd
      apply hjnd
      exact (Nat.dvd_add_right hA).mp hdvd

private lemma nonMul_disjoint_shift {p A B : ℕ} :
    Disjoint (nonMul p A) ((nonMul p B).image (fun j => A + j)) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  simp only [nonMul, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hxA hxB
  rcases hxB with ⟨j, _, rfl⟩
  omega

private lemma Fp_add_eq_prod {p A B : ℕ} (hA : p ∣ A) :
    Fp p (A + B) = Fp p A * ∏ j ∈ nonMul p B, (A + j) := by
  unfold Fp
  rw [nonMul_add_shift hA, Finset.prod_union nonMul_disjoint_shift]
  congr 1
  rw [Finset.prod_image]
  intro x _ y _ hxy
  dsimp only at hxy
  omega

private lemma sum_inv_zmod_p2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∑ j ∈ nonMul p p, (j : ZMod (p ^ 2))⁻¹ = 0 := by
  set S : ZMod (p ^ 2) := ∑ j ∈ nonMul p p, (j : ZMod (p ^ 2))⁻¹
  have hrev : ∑ j ∈ nonMul p p, ((p - j : ℕ) : ZMod (p ^ 2))⁻¹ = S := by
    refine Finset.sum_nbij (fun j => p - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hj0 : 0 < j := by
        by_contra h0; apply hj.2; rw [show j = 0 by omega]; exact dvd_zero p
      exact ⟨by omega, not_dvd_sub_of_dvd (dvd_refl p) hj.2 (by omega)⟩
    · intro j1 hj1 j2 hj2 heq
      rw [Finset.mem_coe] at hj1 hj2
      simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj1 hj2
      dsimp only at heq
      omega
    · intro j hj
      rw [Finset.mem_coe] at hj
      simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj
      have hj0 : 0 < j := by
        by_contra h0; apply hj.2; rw [show j = 0 by omega]; exact dvd_zero p
      refine ⟨p - j, ?_, ?_⟩
      · rw [Finset.mem_coe, nonMul, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, not_dvd_sub_of_dvd (dvd_refl p) hj.2 (by omega)⟩
      · dsimp only; omega
    · intro j _; rfl
  have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hpair : ∀ j ∈ nonMul p p,
      (j : ZMod (p ^ 2))⁻¹ + ((p - j : ℕ) : ZMod (p ^ 2))⁻¹ =
      -(p : ZMod (p ^ 2)) * ((j : ZMod (p ^ 2))⁻¹) ^ 2 := by
    intro j hj
    simp only [nonMul, Finset.mem_filter, Finset.mem_range] at hj
    have hu1 : IsUnit (j : ZMod (p ^ 2)) := isUnit_of_not_dvd hp hj.2
    have hu2 : IsUnit ((p - j : ℕ) : ZMod (p ^ 2)) :=
      isUnit_of_not_dvd hp (not_dvd_sub_of_dvd (dvd_refl p) hj.2 (by omega))
    have hinv1 := zmod_inv_eq_of_isUnit _ hu1
    have hinv2 := zmod_inv_eq_of_isUnit _ hu2
    have hsub : ((p - j : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - (j : ZMod (p ^ 2)) :=
      Nat.cast_sub (by omega)
    apply (hu1.mul hu2).mul_left_cancel
    have hL : (j : ZMod (p ^ 2)) * ((p - j : ℕ) : ZMod (p ^ 2)) *
        ((j : ZMod (p ^ 2))⁻¹ + ((p - j : ℕ) : ZMod (p ^ 2))⁻¹) = (p : ZMod (p ^ 2)) := by
      calc
        (j : ZMod (p ^ 2)) * ((p - j : ℕ) : ZMod (p ^ 2)) *
            ((j : ZMod (p ^ 2))⁻¹ + ((p - j : ℕ) : ZMod (p ^ 2))⁻¹)
          = ((j : ZMod (p ^ 2)) * (j : ZMod (p ^ 2))⁻¹) * ((p - j : ℕ) : ZMod (p ^ 2))
            + (j : ZMod (p ^ 2)) * (((p - j : ℕ) : ZMod (p ^ 2)) * ((p - j : ℕ) : ZMod (p ^ 2))⁻¹) := by
              ring
        _ = 1 * ((p - j : ℕ) : ZMod (p ^ 2)) + (j : ZMod (p ^ 2)) * 1 := by rw [hinv1, hinv2]
        _ = (p : ZMod (p ^ 2)) := by rw [hsub]; ring
    have hR : (j : ZMod (p ^ 2)) * ((p - j : ℕ) : ZMod (p ^ 2)) *
        (-(p : ZMod (p ^ 2)) * ((j : ZMod (p ^ 2))⁻¹) ^ 2) = (p : ZMod (p ^ 2)) := by
      rw [hsub]
      calc
        (j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) - (j : ZMod (p ^ 2))) *
            (-(p : ZMod (p ^ 2)) * ((j : ZMod (p ^ 2))⁻¹) ^ 2)
          = -((p : ZMod (p ^ 2)) ^ 2) * ((j : ZMod (p ^ 2)) * (j : ZMod (p ^ 2))⁻¹) * (j : ZMod (p ^ 2))⁻¹
            + (p : ZMod (p ^ 2)) * ((j : ZMod (p ^ 2)) * (j : ZMod (p ^ 2))⁻¹) ^ 2 := by ring
        _ = -0 * 1 * (j : ZMod (p ^ 2))⁻¹ + (p : ZMod (p ^ 2)) * 1 ^ 2 := by rw [hp2, hinv1]
        _ = (p : ZMod (p ^ 2)) := by ring
    rw [hL, hR]
  have h2S : (2 : ZMod (p ^ 2)) * S =
      -(p : ZMod (p ^ 2)) * ∑ j ∈ nonMul p p, ((j : ZMod (p ^ 2))⁻¹) ^ 2 := by
    calc
      (2 : ZMod (p ^ 2)) * S = S + S := by ring
      _ = ∑ j ∈ nonMul p p, (j : ZMod (p ^ 2))⁻¹ +
            ∑ j ∈ nonMul p p, ((p - j : ℕ) : ZMod (p ^ 2))⁻¹ := by rw [hrev]
      _ = ∑ j ∈ nonMul p p, ((j : ZMod (p ^ 2))⁻¹ + ((p - j : ℕ) : ZMod (p ^ 2))⁻¹) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ j ∈ nonMul p p, (-(p : ZMod (p ^ 2)) * ((j : ZMod (p ^ 2))⁻¹) ^ 2) :=
            Finset.sum_congr rfl hpair
      _ = -(p : ZMod (p ^ 2)) * ∑ j ∈ nonMul p p, ((j : ZMod (p ^ 2))⁻¹) ^ 2 := by
            rw [← Finset.mul_sum]
  have hcast2 : ZMod.castHom (Nat.pow_dvd_pow p (show 1 ≤ 2 by decide)) (ZMod (p ^ 1))
      (∑ j ∈ nonMul p p, ((j : ZMod (p ^ 2))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have hc : ∑ j ∈ nonMul p p,
        ZMod.castHom (Nat.pow_dvd_pow p (show 1 ≤ 2 by decide)) (ZMod (p ^ 1))
          (((j : ZMod (p ^ 2))⁻¹) ^ 2) =
        ∑ j ∈ nonMul p p, ((j : ZMod (p ^ 1))⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_pow, castHom_inv_pow hp (by decide) (Finset.mem_filter.mp hj).2]
    rw [hc]
    exact sum_inv_sq_zmod_p hp hp7
  obtain ⟨c, hc⟩ := exists_pow_mul_of_castHom_eq_zero hp (show 1 ≤ 2 by decide) hcast2
  rw [hc] at h2S
  have hzero : -(p : ZMod (p ^ 2)) * (((p ^ 1 : ℕ) : ZMod (p ^ 2)) * c) = 0 := by
    rw [pow_one]
    calc
      -(p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * c)
        = -((p : ZMod (p ^ 2)) ^ 2) * c := by ring
      _ = 0 := by rw [hp2]; ring
  rw [hzero] at h2S
  exact (isUnit_two_zmod_pow hp hp7).mul_left_cancel (by rw [mul_zero]; exact h2S)

private lemma Fp_mul_p_congr {p q : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (Fp p (q * p) : ZMod (p ^ 3)) = (Fp p p : ZMod (p ^ 3)) ^ q := by
  induction q with
  | zero => simp [Fp_zero]
  | succ q ih =>
    have hsplit : (q + 1) * p = q * p + p := by ring
    have hqp : p ∣ q * p := dvd_mul_left p q
    rw [hsplit, Fp_add_eq_prod hqp, Nat.cast_mul, ih, Nat.cast_prod]
    have hA3 : ((q * p : ℕ) : ZMod (p ^ 3)) ^ 3 = 0 := by
      have hpow : (q * p) ^ 3 = p ^ 3 * q ^ 3 := by ring
      rw [← Nat.cast_pow, hpow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hprod := prod_add_cube_zero (m := p ^ 3) (nonMul p p) ((q * p : ℕ) : ZMod (p ^ 3))
      hA3 (fun j hj => isUnit_of_not_dvd hp (Finset.mem_filter.mp hj).2)
    have hcast1 : ZMod.castHom (Nat.pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2))
        (∑ j ∈ nonMul p p, (j : ZMod (p ^ 3))⁻¹) = 0 := by
      rw [map_sum]
      have hc : ∑ j ∈ nonMul p p,
          ZMod.castHom (Nat.pow_dvd_pow p (show 2 ≤ 3 by decide)) (ZMod (p ^ 2))
            ((j : ZMod (p ^ 3))⁻¹) =
          ∑ j ∈ nonMul p p, (j : ZMod (p ^ 2))⁻¹ :=
        Finset.sum_congr rfl fun j hj => castHom_inv_pow hp (by decide) (Finset.mem_filter.mp hj).2
      rw [hc]
      exact sum_inv_zmod_p2 hp hp7
    have hcast2 : ZMod.castHom (Nat.pow_dvd_pow p (show 1 ≤ 3 by decide)) (ZMod (p ^ 1))
        (∑ j ∈ nonMul p p, ((j : ZMod (p ^ 3))⁻¹) ^ 2) = 0 := by
      rw [map_sum]
      have hc : ∑ j ∈ nonMul p p,
          ZMod.castHom (Nat.pow_dvd_pow p (show 1 ≤ 3 by decide)) (ZMod (p ^ 1))
            (((j : ZMod (p ^ 3))⁻¹) ^ 2) =
          ∑ j ∈ nonMul p p, ((j : ZMod (p ^ 1))⁻¹) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by
          rw [map_pow, castHom_inv_pow hp (by decide) (Finset.mem_filter.mp hj).2]
      rw [hc]
      exact sum_inv_sq_zmod_p hp hp7
    obtain ⟨c1, hc1⟩ := exists_pow_mul_of_castHom_eq_zero hp (show 2 ≤ 3 by decide) hcast1
    obtain ⟨c2, hc2⟩ := exists_pow_mul_of_castHom_eq_zero hp (show 1 ≤ 3 by decide) hcast2
    have hp3 : ((p : ZMod (p ^ 3)) ^ 3) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hAS1 : ((q * p : ℕ) : ZMod (p ^ 3)) * (∑ j ∈ nonMul p p, (j : ZMod (p ^ 3))⁻¹) = 0 := by
      rw [hc1]
      calc
        ((q * p : ℕ) : ZMod (p ^ 3)) * (((p ^ 2 : ℕ) : ZMod (p ^ 3)) * c1)
          = (p : ZMod (p ^ 3)) ^ 3 * ((q : ZMod (p ^ 3)) * c1) := by push_cast; ring
        _ = 0 := by rw [hp3, zero_mul]
    have hA2S2 : ((q * p : ℕ) : ZMod (p ^ 3)) ^ 2 *
        (∑ j ∈ nonMul p p, ((j : ZMod (p ^ 3))⁻¹) ^ 2) = 0 := by
      rw [hc2]
      calc
        ((q * p : ℕ) : ZMod (p ^ 3)) ^ 2 * (((p ^ 1 : ℕ) : ZMod (p ^ 3)) * c2)
          = (p : ZMod (p ^ 3)) ^ 3 * ((q : ZMod (p ^ 3)) ^ 2 * c2) := by push_cast; ring
        _ = 0 := by rw [hp3, zero_mul]
    have hA2S12 : ((q * p : ℕ) : ZMod (p ^ 3)) ^ 2 *
        (∑ j ∈ nonMul p p, (j : ZMod (p ^ 3))⁻¹) ^ 2 = 0 := by
      calc
        ((q * p : ℕ) : ZMod (p ^ 3)) ^ 2 * (∑ j ∈ nonMul p p, (j : ZMod (p ^ 3))⁻¹) ^ 2
          = (((q * p : ℕ) : ZMod (p ^ 3)) * ∑ j ∈ nonMul p p, (j : ZMod (p ^ 3))⁻¹) ^ 2 := by ring
        _ = 0 := by rw [hAS1]; norm_num
    have h2eq : (2 : ZMod (p ^ 3)) *
        ∏ j ∈ nonMul p p, (((q * p : ℕ) : ZMod (p ^ 3)) + (j : ZMod (p ^ 3))) =
        (2 : ZMod (p ^ 3)) * (Fp p p : ZMod (p ^ 3)) := by
      have hR : (∏ j ∈ nonMul p p, (j : ZMod (p ^ 3))) = (Fp p p : ZMod (p ^ 3)) := by
        unfold Fp; rw [Nat.cast_prod]
      rw [hprod, hR]
      calc
        (Fp p p : ZMod (p ^ 3)) *
            (2 + 2 * ↑(q * p) * ∑ j ∈ nonMul p p, (j : ZMod (p ^ 3))⁻¹ +
              ↑(q * p) ^ 2 * ((∑ j ∈ nonMul p p, (j : ZMod (p ^ 3))⁻¹) ^ 2 -
                ∑ j ∈ nonMul p p, ((j : ZMod (p ^ 3))⁻¹) ^ 2))
          = (Fp p p : ZMod (p ^ 3)) *
              (2 + 2 * (↑(q * p) * ∑ j ∈ nonMul p p, (j : ZMod (p ^ 3))⁻¹) +
                (↑(q * p) ^ 2 * (∑ j ∈ nonMul p p, (j : ZMod (p ^ 3))⁻¹) ^ 2 -
                 ↑(q * p) ^ 2 * ∑ j ∈ nonMul p p, ((j : ZMod (p ^ 3))⁻¹) ^ 2)) := by ring
        _ = (Fp p p : ZMod (p ^ 3)) * (2 + 2 * 0 + (0 - 0)) := by rw [hAS1, hA2S12, hA2S2]
        _ = 2 * (Fp p p : ZMod (p ^ 3)) := by ring
    have hcancel := (isUnit_two_zmod_pow hp hp7).mul_left_cancel h2eq
    have hcast_prod : (∏ j ∈ nonMul p p, ((q * p + j : ℕ) : ZMod (p ^ 3))) =
        ∏ j ∈ nonMul p p, (((q * p : ℕ) : ZMod (p ^ 3)) + (j : ZMod (p ^ 3))) := by
      apply Finset.prod_congr rfl; intro j _; rw [Nat.cast_add]
    rw [hcast_prod, hcancel]
    exact (pow_succ (Fp p p : ZMod (p ^ 3)) q).symm

private lemma choose_5p_2p_mod_p3 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (((5 * p).choose (2 * p) : ℕ) : ZMod (p ^ 3)) = 10 := by
  have hmul := Nat.choose_mul_factorial_mul_factorial (show 2 * p ≤ 5 * p by omega)
  rw [show 5 * p - 2 * p = 3 * p by omega] at hmul
  rw [factorial_decomp p hp.pos (5 * p), factorial_decomp p hp.pos (2 * p),
    factorial_decomp p hp.pos (3 * p)] at hmul
  rw [Nat.mul_div_cancel 5 hp.pos, Nat.mul_div_cancel 2 hp.pos, Nat.mul_div_cancel 3 hp.pos,
    Fp_succ_of_dvd (dvd_mul_left p 5), Fp_succ_of_dvd (dvd_mul_left p 2),
    Fp_succ_of_dvd (dvd_mul_left p 3)] at hmul
  have hpos : 0 < p ^ 5 * (2).factorial * (3).factorial := by positivity
  have hid : (5 * p).choose (2 * p) * (Fp p (2 * p) * Fp p (3 * p)) = 10 * Fp p (5 * p) := by
    apply Nat.mul_left_cancel hpos
    calc
      p ^ 5 * (2).factorial * (3).factorial * ((5 * p).choose (2 * p) * (Fp p (2 * p) * Fp p (3 * p)))
        = (5 * p).choose (2 * p) * (p ^ 2 * (2).factorial * Fp p (2 * p)) *
            (p ^ 3 * (3).factorial * Fp p (3 * p)) := by ring
      _ = p ^ 5 * (5).factorial * Fp p (5 * p) := hmul
      _ = p ^ 5 * (2).factorial * (3).factorial * (10 * Fp p (5 * p)) := by
            have : (5).factorial = (2).factorial * (3).factorial * 10 := by decide
            rw [this]; ring
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) hid
  push_cast at hcast
  rw [Fp_mul_p_congr hp hp7 (q := 2), Fp_mul_p_congr hp hp7 (q := 3),
    Fp_mul_p_congr hp hp7 (q := 5)] at hcast
  have hunit : IsUnit ((Fp p p : ZMod (p ^ 3)) ^ 5) :=
    (isUnit_natCast_zmod_pow (coprime_Fp hp p)).pow 5
  apply hunit.mul_left_cancel
  calc
    (Fp p p : ZMod (p ^ 3)) ^ 5 * (((5 * p).choose (2 * p) : ℕ) : ZMod (p ^ 3))
      = (((5 * p).choose (2 * p) : ℕ) : ZMod (p ^ 3)) *
          ((Fp p p : ZMod (p ^ 3)) ^ 2 * (Fp p p : ZMod (p ^ 3)) ^ 3) := by ring
    _ = 10 * (Fp p p : ZMod (p ^ 3)) ^ 5 := hcast
    _ = (Fp p p : ZMod (p ^ 3)) ^ 5 * 10 := by ring

/-! ### Part 5: Evaluating `b p` modulo `p ^ 3` -/

private lemma duchon_one : duchon 1 = 2 := by decide

private lemma b_one : b 1 = 2 := by
  unfold b
  rw [pow_one]
  simp [A, duchon_one]

private lemma b_cast_eq_coeff_AQ (n : ℕ) :
    (b n : ℚ) = coeff n (AQ ^ n) := by
  unfold b
  have hmap : AQ = A.map (Int.castRingHom ℚ) := by
    ext k; simp [AQ, A]
  rw [hmap, ← map_pow, coeff_map]
  rfl

private def L_int (k : ℕ) : ℕ := (5 * k).choose (2 * k) / 5

private lemma L_int_mul_five {k : ℕ} (hk : 0 < k) :
    5 * L_int k = (5 * k).choose (2 * k) :=
  Nat.mul_div_cancel' (five_dvd_choose_five k hk)

private lemma coeff_L_eq_L_int {k : ℕ} (hk : 0 < k) :
    coeff k L_series = (L_int k : ℚ) / (k : ℚ) := by
  simp only [L_series, coeff_mk, show k ≠ 0 by omega, ite_false]
  have h5 := L_int_mul_five hk
  have h5q : (5 : ℚ) * (L_int k : ℚ) = ((5 * k).choose (2 * k) : ℚ) := by exact_mod_cast h5
  rw [← h5q]
  have hk_ne : (k : ℚ) ≠ 0 := by positivity
  field_simp

private lemma scaled_L_pow_int {p m : ℕ} (_hp : p.Prime) (hm : 1 ≤ m) (hmp : m ≤ p) :
    ∀ n < p, ∃ z : ℤ,
      (((p - 1).factorial : ℚ) ^ m) * coeff n (L_series ^ m) = (z : ℚ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro n hn
    cases m with
    | zero =>
      rw [pow_one, pow_one]
      cases n with
      | zero =>
        refine ⟨0, ?_⟩
        simp [L_series]
      | succ n' =>
        have hdvd : (n' + 1) ∣ (p - 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos n') (by omega)
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(q * L_int (n' + 1) : ℕ), ?_⟩
        rw [coeff_L_eq_L_int (Nat.succ_pos n')]
        have hqq : ((p - 1).factorial : ℚ) = ((n' + 1 : ℕ) : ℚ) * (q : ℚ) := by exact_mod_cast hq
        rw [hqq]
        have hne : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
    | succ m' =>
      rw [pow_succ (a := ((p - 1).factorial : ℚ)), pow_succ L_series, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => coeff a (L_series ^ (m' + 1)) * coeff b L_series),
        Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range (n + 1), ∃ z : ℤ,
          ((p - 1).factorial : ℚ) ^ (m' + 1) * ((p - 1).factorial : ℚ) *
            (coeff j (L_series ^ (m' + 1)) * coeff (n - j) L_series) = (z : ℚ) := by
        intro j hj
        rw [Finset.mem_range] at hj
        obtain ⟨z1, hz1⟩ := ih (by omega) (by omega) j (by omega)
        by_cases hq2 : n - j = 0
        · refine ⟨0, ?_⟩
          rw [hq2, show coeff 0 L_series = 0 by simp [L_series], mul_zero, mul_zero, Int.cast_zero]
        · have hdvd : (n - j) ∣ (p - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
          rcases hdvd with ⟨r, hr⟩
          refine ⟨z1 * (r * L_int (n - j) : ℕ), ?_⟩
          have hrq : ((p - 1).factorial : ℚ) = ((n - j : ℕ) : ℚ) * (r : ℚ) := by exact_mod_cast hr
          have hq2_ne : ((n - j : ℕ) : ℚ) ≠ 0 := by
            have : 0 < n - j := by omega
            positivity
          calc
            ((p - 1).factorial : ℚ) ^ (m' + 1) * ((p - 1).factorial : ℚ) *
                (coeff j (L_series ^ (m' + 1)) * coeff (n - j) L_series)
              = (((p - 1).factorial : ℚ) ^ (m' + 1) * coeff j (L_series ^ (m' + 1))) *
                  (((p - 1).factorial : ℚ) * coeff (n - j) L_series) := by ring
            _ = (z1 : ℚ) * ((((n - j : ℕ) : ℚ) * (r : ℚ)) * ((L_int (n - j) : ℚ) / ((n - j : ℕ) : ℚ))) := by
                  rw [hz1, hrq, coeff_L_eq_L_int (by omega)]
            _ = ((z1 * (r * L_int (n - j) : ℕ) : ℤ) : ℚ) := by push_cast; field_simp
      choose f hf using hterm
      refine ⟨∑ j ∈ (Finset.range (n + 1)).attach, f j.1 j.2, ?_⟩
      rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (n + 1))]
      apply Finset.sum_congr rfl
      intro j _
      exact hf j.1 j.2

private lemma scaled_L_pow_p_int {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) (hmp : m ≤ p) :
    ∃ z : ℤ,
      (((p - 1).factorial : ℚ) ^ m) * coeff p (L_series ^ m) = (z : ℚ) := by
  have hsplit : m = (m - 1) + 1 := by omega
  have hF : ((p - 1).factorial : ℚ) ^ m = ((p - 1).factorial : ℚ) ^ (m - 1) * ((p - 1).factorial : ℚ) := by
    conv_lhs => rw [hsplit, pow_succ]
  have hL : L_series ^ m = L_series ^ (m - 1) * L_series := by
    conv_lhs => rw [hsplit, pow_succ]
  simp_rw [hF, hL, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (L_series ^ (m - 1)) * coeff b L_series),
    Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (p + 1), ∃ z : ℤ,
      ((p - 1).factorial : ℚ) ^ (m - 1) * ((p - 1).factorial : ℚ) *
        (coeff j (L_series ^ (m - 1)) * coeff (p - j) L_series) = (z : ℚ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hq2 : p - j = 0
    · refine ⟨0, ?_⟩
      rw [hq2, show coeff 0 L_series = 0 by simp [L_series], mul_zero, mul_zero, Int.cast_zero]
    · by_cases hq1 : j = 0
      · refine ⟨0, ?_⟩
        rw [hq1, coeff_L_pow_eq_zero_of_lt (by omega), zero_mul, mul_zero, Int.cast_zero]
      · have hq1_lt : j < p := by omega
        have hq2_lt : p - j < p := by omega
        obtain ⟨z1, hz1⟩ := scaled_L_pow_int hp (m := m - 1) (by omega) (by omega) j hq1_lt
        have hdvd : (p - j) ∣ (p - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
        rcases hdvd with ⟨r, hr⟩
        refine ⟨z1 * (r * L_int (p - j) : ℕ), ?_⟩
        have hrq : ((p - 1).factorial : ℚ) = ((p - j : ℕ) : ℚ) * (r : ℚ) := by exact_mod_cast hr
        have hq2_ne : ((p - j : ℕ) : ℚ) ≠ 0 := by
          have : 0 < p - j := by omega
          positivity
        calc
          ((p - 1).factorial : ℚ) ^ (m - 1) * ((p - 1).factorial : ℚ) *
              (coeff j (L_series ^ (m - 1)) * coeff (p - j) L_series)
            = (((p - 1).factorial : ℚ) ^ (m - 1) * coeff j (L_series ^ (m - 1))) *
                (((p - 1).factorial : ℚ) * coeff (p - j) L_series) := by ring
          _ = (z1 : ℚ) * ((((p - j : ℕ) : ℚ) * (r : ℚ)) * ((L_int (p - j) : ℚ) / ((p - j : ℕ) : ℚ))) := by
                rw [hz1, hrq, coeff_L_eq_L_int (by omega)]
          _ = ((z1 * (r * L_int (p - j) : ℕ) : ℤ) : ℚ) := by push_cast; field_simp
  choose f hf using hterm
  refine ⟨∑ j ∈ (Finset.range (p + 1)).attach, f j.1 j.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (p + 1))]
  apply Finset.sum_congr rfl
  intro j _
  exact hf j.1 j.2

private lemma coeff_p_L_pow_p (p : ℕ) :
    coeff p (L_series ^ p) = (2 : ℚ) ^ p := by
  have hgen : ∀ m : ℕ, coeff m (L_series ^ m) = (coeff 1 L_series) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (L_series ^ m) * coeff b L_series)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h0 : coeff (m + 1) (L_series ^ m) * coeff (m + 1 - (m + 1)) L_series = 0 := by
        rw [Nat.sub_self, show coeff 0 L_series = 0 by simp [L_series], mul_zero]
      have hrest : ∑ k ∈ Finset.range m,
          coeff k (L_series ^ m) * coeff (m + 1 - k) L_series = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_range] at hk
        rw [coeff_L_pow_eq_zero_of_lt hk, zero_mul]
      rw [h0, hrest, zero_add, add_zero, show m + 1 - m = 1 by omega, ih]
  rw [hgen p]
  have h1 : coeff 1 L_series = 2 := by
    rw [coeff_L_eq_L_int (by decide)]
    have : L_int 1 = 2 := by decide
    rw [this]; norm_num
  rw [h1]

private lemma main_proof :
    ∀ p : ℕ, p.Prime → 7 ≤ p → b p ≡ b 1 [ZMOD (p : ℤ) ^ 3] := by
  intro p hp hp7
  rw [b_one, show ((p : ℤ) ^ 3) = (((p ^ 3 : ℕ) : ℤ)) by push_cast; rfl,
    ← ZMod.intCast_eq_intCast_iff]
  -- Multiply the degree-p truncated exponential identity by D = ((p - 1)!) ^ (p + 1)
  set F := (p - 1).factorial
  set D : ℕ := F ^ (p + 1)
  have hEq := coeff_AQ_pow_eq_truncExp p hp.pos p (le_refl p)
  rw [← b_cast_eq_coeff_AQ p] at hEq
  have hscaled := congrArg (fun x : ℚ => (D : ℚ) * x) hEq
  rw [Finset.mul_sum] at hscaled
  -- Split the sum over m ∈ range (p + 1) into m = 0, m = 1, m = 2, 3 ≤ m ≤ p - 1, and m = p
  have hrange : Finset.range (p + 1) =
      insert 0 (insert 1 (insert 2 (insert p (Finset.Icc 3 (p - 1))))) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)] at hscaled
  -- Evaluate each of the 5 parts as an integer multiple (with p^3 dividing parts 2, mid, and p)
  have hm0 : (D : ℚ) * (((p : ℚ) ^ 0 / ((0 : ℕ).factorial : ℚ)) * coeff p (L_series ^ 0)) = 0 := by
    rw [pow_zero, pow_zero, coeff_one, if_neg hp.ne_zero, mul_zero, mul_zero]
  have hm1 : (D : ℚ) * (((p : ℚ) ^ 1 / ((1 : ℕ).factorial : ℚ)) * coeff p (L_series ^ 1)) =
      ((D * L_int p : ℕ) : ℚ) := by
    rw [pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one, coeff_L_eq_L_int hp.pos]
    have hp_ne : (p : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hm2 : ∃ z2 : ℤ,
      (D : ℚ) * (((p : ℚ) ^ 2 / ((2 : ℕ).factorial : ℚ)) * coeff p (L_series ^ 2)) =
      ((p : ℤ) ^ 3 * z2 : ℤ) := by
    rw [pow_two (a := L_series), coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a L_series * coeff b L_series)]
    have hsplit_p : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit_p, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    have hL0 : coeff 0 L_series = 0 := by simp [L_series]
    rw [hL0, zero_mul, zero_add, Nat.sub_self, hL0, mul_zero, zero_add]
    rw [Finset.mul_sum]
    have hterm2 : ∀ j ∈ Finset.Icc 1 (p - 1), ∃ w : ℤ,
        (D : ℚ) * (((p : ℚ) ^ 2 / ((2 : ℕ).factorial : ℚ)) *
          (coeff j L_series * coeff (p - j) L_series)) = ((p : ℤ) ^ 3 * w : ℤ) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_dvd : j ∣ F := Nat.dvd_factorial hj.1 hj.2
      have hpj_dvd : (p - j) ∣ F := Nat.dvd_factorial (by omega) (by omega)
      have h2_dvd : 2 ∣ F := Nat.dvd_factorial (by decide) (by omega)
      rcases hj_dvd with ⟨r1, hr1⟩
      rcases hpj_dvd with ⟨r2, hr2⟩
      rcases h2_dvd with ⟨r3, hr3⟩
      have hpair_dvd : p ∣ L_int j * L_int (p - j) := by
        have h5cop : Nat.Coprime p 5 := hp.coprime_iff_not_dvd.mpr (by
          intro h; have := Nat.le_of_dvd (by decide) h; omega)
        rcases kummer_five_pair hp hp7 hj.1 (by omega) with hL | hR
        · rw [← L_int_mul_five hj.1] at hL
          exact dvd_mul_of_dvd_left (h5cop.dvd_of_dvd_mul_left hL) _
        · rw [← L_int_mul_five (by omega)] at hR
          exact dvd_mul_of_dvd_right (h5cop.dvd_of_dvd_mul_left hR) _
      rcases hpair_dvd with ⟨q, hq⟩
      refine ⟨(F ^ (p - 2) * r1 * r2 * r3 * q : ℕ), ?_⟩
      have hD_fac : D = F ^ (p - 2) * F * F * F := by
        dsimp only [D]
        have : p + 1 = (p - 2) + 1 + 1 + 1 := by omega
        conv_lhs => rw [this, pow_succ, pow_succ, pow_succ]
      rw [hD_fac, coeff_L_eq_L_int hj.1, coeff_L_eq_L_int (by omega)]
      have hr1q : (F : ℚ) = (j : ℚ) * (r1 : ℚ) := by exact_mod_cast hr1
      have hr2q : (F : ℚ) = ((p - j : ℕ) : ℚ) * (r2 : ℚ) := by exact_mod_cast hr2
      have hr3q : (F : ℚ) = 2 * (r3 : ℚ) := by exact_mod_cast hr3
      have hqq : (L_int j : ℚ) * (L_int (p - j) : ℚ) = (p : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hj_pos : 0 < j := by omega
      have hj_ne : (j : ℚ) ≠ 0 := by positivity
      have hpj_ne : ((p - j : ℕ) : ℚ) ≠ 0 := by
        have : 0 < p - j := by omega
        positivity
      push_cast
      calc
        ((F : ℚ) ^ (p - 2) * (F : ℚ) * (F : ℚ) * (F : ℚ)) *
            ((p : ℚ) ^ 2 / (((2 : ℕ).factorial : ℕ) : ℚ) *
              ((L_int j : ℚ) / (j : ℚ) * ((L_int (p - j) : ℚ) / ((p - j : ℕ) : ℚ))))
          = ((F : ℚ) ^ (p - 2) * ((j : ℚ) * (r1 : ℚ)) * (((p - j : ℕ) : ℚ) * (r2 : ℚ)) * (2 * (r3 : ℚ))) *
              ((p : ℚ) ^ 2 / 2 * (((L_int j : ℚ) * (L_int (p - j) : ℚ)) / ((j : ℚ) * ((p - j : ℕ) : ℚ)))) := by
                rw [← hr1q, ← hr2q, ← hr3q]
                have : (((2 : ℕ).factorial : ℕ) : ℚ) = 2 := by norm_num
                rw [this]; ring
        _ = (F : ℚ) ^ (p - 2) * (r1 : ℚ) * (r2 : ℚ) * (r3 : ℚ) * (p : ℚ) ^ 2 *
              ((L_int j : ℚ) * (L_int (p - j) : ℚ)) := by field_simp
        _ = (p : ℚ) ^ 3 * ((F : ℚ) ^ (p - 2) * (r1 : ℚ) * (r2 : ℚ) * (r3 : ℚ) * (q : ℚ)) := by
              rw [hqq]; ring
    choose g hg using hterm2
    refine ⟨∑ j ∈ (Finset.Icc 1 (p - 1)).attach, g j.1 j.2, ?_⟩
    rw [← Finset.sum_attach (Finset.Icc 1 (p - 1)), Finset.mul_sum]
    have hsum :
        ∑ j ∈ (Finset.Icc 1 (p - 1)).attach,
          (D : ℚ) * ((p : ℚ) ^ 2 / ((2 : ℕ).factorial : ℚ) *
            (coeff j.1 L_series * coeff (p - j.1) L_series)) =
        ∑ j ∈ (Finset.Icc 1 (p - 1)).attach, (((p : ℤ) ^ 3 * g j.1 j.2 : ℤ) : ℚ) :=
      Finset.sum_congr rfl fun j _ => hg j.1 j.2
    rw [hsum]
    push_cast
    rw [← Finset.mul_sum]
  have hmid : ∃ zmid : ℤ,
      ∑ m ∈ Finset.Icc 3 (p - 1),
        (D : ℚ) * (((p : ℚ) ^ m / (m.factorial : ℚ)) * coeff p (L_series ^ m)) =
      ((p : ℤ) ^ 3 * zmid : ℤ) := by
    have hterm_mid : ∀ m ∈ Finset.Icc 3 (p - 1), ∃ w : ℤ,
        (D : ℚ) * (((p : ℚ) ^ m / (m.factorial : ℚ)) * coeff p (L_series ^ m)) =
        ((p : ℤ) ^ 3 * w : ℤ) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      obtain ⟨zm, hzm⟩ := scaled_L_pow_p_int hp (m := m) (by omega) (by omega)
      have hm_dvd : m.factorial ∣ F := Nat.factorial_dvd_factorial hm.2
      rcases hm_dvd with ⟨rm, hrm⟩
      refine ⟨((p : ℤ) ^ (m - 3) * (F ^ (p - m) * rm : ℕ) * zm), ?_⟩
      have hD_fac : D = F ^ (p - m) * F * F ^ m := by
        dsimp only [D]
        rw [← pow_succ, ← pow_add]
        congr 1; omega
      have hrmq : (F : ℚ) = (m.factorial : ℚ) * (rm : ℚ) := by exact_mod_cast hrm
      have hm_ne : (m.factorial : ℚ) ≠ 0 := by positivity
      have hp_split : (p : ℚ) ^ m = (p : ℚ) ^ 3 * (p : ℚ) ^ (m - 3) := by
        rw [← pow_add]; congr 1; omega
      have hdiv : (F : ℚ) / (m.factorial : ℚ) = (rm : ℚ) := by
        rw [hrmq]; field_simp
      rw [hD_fac]
      push_cast
      calc
        ((F : ℚ) ^ (p - m) * (F : ℚ) * (F : ℚ) ^ m) *
            ((p : ℚ) ^ m / (m.factorial : ℚ) * coeff p (L_series ^ m))
          = (p : ℚ) ^ m * (F : ℚ) ^ (p - m) * ((F : ℚ) / (m.factorial : ℚ)) *
              ((F : ℚ) ^ m * coeff p (L_series ^ m)) := by ring
        _ = ((p : ℚ) ^ 3 * (p : ℚ) ^ (m - 3)) * (F : ℚ) ^ (p - m) *
              (rm : ℚ) * (zm : ℚ) := by
                rw [hp_split, hdiv, hzm]
        _ = (p : ℚ) ^ 3 * ((p : ℚ) ^ (m - 3) * ((F : ℚ) ^ (p - m) * (rm : ℚ)) * (zm : ℚ)) := by
              ring
    choose g hg using hterm_mid
    refine ⟨∑ m ∈ (Finset.Icc 3 (p - 1)).attach, g m.1 m.2, ?_⟩
    rw [← Finset.sum_attach (Finset.Icc 3 (p - 1))]
    have hsum :
        ∑ m ∈ (Finset.Icc 3 (p - 1)).attach,
          (D : ℚ) * (((p : ℚ) ^ m.1 / (m.1.factorial : ℚ)) * coeff p (L_series ^ m.1)) =
        ∑ m ∈ (Finset.Icc 3 (p - 1)).attach, (((p : ℤ) ^ 3 * g m.1 m.2 : ℤ) : ℚ) :=
      Finset.sum_congr rfl fun m _ => hg m.1 m.2
    rw [hsum]
    push_cast
    rw [← Finset.mul_sum]
  have hmp : ∃ zp : ℤ,
      (D : ℚ) * (((p : ℚ) ^ p / (p.factorial : ℚ)) * coeff p (L_series ^ p)) =
      ((p : ℤ) ^ 3 * zp : ℤ) := by
    rw [coeff_p_L_pow_p p]
    refine ⟨((p : ℤ) ^ (p - 4) * (F ^ p : ℕ) * (2 : ℤ) ^ p), ?_⟩
    have hpfac : (p.factorial : ℚ) = (p : ℚ) * (F : ℚ) := by
      have h1 : p.factorial = p * F := by
        dsimp only [F]
        conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hp.one_le]
      exact_mod_cast h1
    have hD_fac : (D : ℚ) = (F : ℚ) * (F : ℚ) ^ p := by
      dsimp only [D]; push_cast; rw [pow_succ']
    have hp_split : (p : ℚ) ^ p = (p : ℚ) * (p : ℚ) ^ 3 * (p : ℚ) ^ (p - 4) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hp_ne : (p : ℚ) ≠ 0 := by positivity
    have hF_ne : (F : ℚ) ≠ 0 := by positivity
    rw [hD_fac, hpfac, hp_split]
    push_cast
    field_simp
  rcases hm2 with ⟨z2, hz2⟩
  rcases hmid with ⟨zmid, hzmid⟩
  rcases hmp with ⟨zp, hzp⟩
  rw [hm0, hm1, hz2, hzmid, hzp] at hscaled
  have hint_eq : (D : ℤ) * b p = (D * L_int p : ℕ) + (p : ℤ) ^ 3 * (z2 + zp + zmid) := by
    have hq : (((D : ℤ) * b p : ℤ) : ℚ) =
        (((D * L_int p : ℕ) + (p : ℤ) ^ 3 * (z2 + zp + zmid) : ℤ) : ℚ) := by
      push_cast at hscaled ⊢
      linarith
    exact Int.cast_injective hq
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) hint_eq
  push_cast at hzmod
  have hp3 : ((p : ZMod (p ^ 3)) ^ 3) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hp3, zero_mul, add_zero] at hzmod
  have hLint_zmod : (L_int p : ZMod (p ^ 3)) = 2 := by
    have h5 := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) (L_int_mul_five hp.pos)
    push_cast at h5
    rw [choose_5p_2p_mod_p3 hp hp7] at h5
    apply (isUnit_five_zmod_pow hp hp7).mul_left_cancel
    rw [h5]
    norm_num
  rw [hLint_zmod] at hzmod
  have hF_cop : Nat.Coprime F p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (by
      intro hd
      have := hp.dvd_factorial.mp hd
      omega)
  have hD_unit : IsUnit (D : ZMod (p ^ 3)) :=
    isUnit_natCast_zmod_pow (hF_cop.pow_left (p + 1))
  rw [show (2 : ZMod (p ^ 3)) = ((2 : ℤ) : ZMod (p ^ 3)) by norm_num] at hzmod
  exact hD_unit.mul_left_cancel hzmod

end

end OMA.P_oeis_a060941

theorem OMA.solution : type_of% @OMA.S_oeis_a060941.main :=
  OMA.P_oeis_a060941.main_proof
