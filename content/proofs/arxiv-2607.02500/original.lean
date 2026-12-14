import OMAStatements.S_arxiv_2607_02500
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.EquivFin

-- Problem: The structure of FAC posets and the Aharoni--Korman conjecture (Question 9.4)
-- Upstream: formal-conjectures statements/arxiv-2607.02500.lean:0 (declaration OMA.S_arxiv_2607_02500.main)
-- Credit: @draonbioetl
-- The statement fails already for k = 2: an explicit countable vacillating FAC poset is constructed.

namespace FAC2607

/-- The poset. Smaller first index means higher in the order. -/
inductive P : Type
  | r (n x y : ℕ)
  | w (n c i : ℕ)
  | v (n c i : ℕ)
  | z (n i : ℕ)

section
open P

def ltP : P → P → Prop
  | r m x y, r n x' y' => n + 2 ≤ m ∨ (m = n ∧ x ≤ x' ∧ y ≤ y' ∧ x + y < x' + y') ∨
      (m = n + 1 ∧ (min x y < min x' y' ∨ x + y ≤ 3 * (x' + y')))
  | r m x y, w n c i => n + 2 ≤ m ∨ (m = n + 1 ∧ (min x y < c ∨ (min x y = c ∧ x + y < i)))
  | r m x y, v n c _ => n + 2 ≤ m ∨ (m = n + 1 ∧ min x y ≤ c)
  | r m _ _, z n _ => n + 1 ≤ m
  | w n c i, r m x y => m < n ∨ (m = n ∧ (c < min x y ∨ (c = min x y ∧ i ≤ 3 * (x + y))))
  | v n c _, r m x y => m < n ∨ (m = n ∧ c < min x y)
  | z n _, r m _ _ => m < n
  | w n c i, w m c' i' => m < n ∨ (m = n ∧ (c < c' ∨ (c = c' ∧ i < i')))
  | w n c _, v m c' _ => m < n ∨ (m = n ∧ c ≤ c')
  | v n c _, w m c' _ => m < n ∨ (m = n ∧ c < c')
  | v n c i, v m c' i' => m < n ∨ (m = n ∧ (c < c' ∨ (c = c' ∧ i' < i)))
  | w n _ _, z m _ => m ≤ n
  | v n _ _, z m _ => m ≤ n
  | z n _, w m _ _ => m < n
  | z n _, v m _ _ => m < n
  | z n i, z m i' => m < n ∨ (m = n ∧ i' < i)

theorem ltP_irrefl (a : P) : ¬ ltP a a := by
  cases a <;> simp only [ltP] <;> omega

theorem ltP_trans (a b c : P) (h1 : ltP a b) (h2 : ltP b c) : ltP a c := by
  cases a <;> cases b <;> cases c <;> simp only [ltP] at h1 h2 ⊢ <;> omega

instance : PartialOrder P where
  le a b := a = b ∨ ltP a b
  lt a b := ltP a b
  le_refl a := Or.inl rfl
  le_trans a b c := by
    rintro (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (ltP_trans _ _ _ h1 h2)
  le_antisymm a b := by
    rintro (rfl | h1) (h2 | h2)
    · rfl
    · rfl
    · exact h2.symm
    · exact absurd (ltP_trans _ _ _ h1 h2) (ltP_irrefl _)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · exact ltP_irrefl _ h
      · exact ltP_irrefl _ (ltP_trans _ _ _ h h2)
    · rintro ⟨rfl | h, h2⟩
      · exact absurd (Or.inl rfl) h2
      · exact h

theorem lt_def (a b : P) : a < b ↔ ltP a b := Iff.rfl

def code : P → ℕ × ℕ × ℕ × ℕ
  | r n x y => (0, n, x, y)
  | w n c i => (1, n, c, i)
  | v n c i => (2, n, c, i)
  | z n i => (3, n, i, 0)

instance : Countable P := by
  apply Function.Injective.countable (f := code)
  intro a b h
  cases a <;> cases b <;> simp_all [code]

def sg : P → ℕ
  | r _ x y => x + y
  | _ => 0

def lvl : P → ℕ
  | r n _ _ => n
  | w n _ _ => n
  | v n _ _ => n
  | z n _ => n

def idx : P → ℕ
  | r _ _ _ => 0
  | w _ _ i => i
  | v _ _ i => i
  | z _ i => i

theorem lvl_le {a b : P} (h : a < b) : lvl b ≤ lvl a := by
  cases a <;> cases b <;> simp only [lt_def, ltP, true_and, and_true, false_or, lvl] at h ⊢ <;> omega

theorem tri {C : Set P} (hC : IsChain (· ≤ ·) C) {a b : P} (ha : a ∈ C) (hb : b ∈ C) :
    a = b ∨ a < b ∨ b < a := by
  by_cases h : a = b
  · exact Or.inl h
  · rcases hC ha hb h with h1 | h1
    · exact Or.inr (Or.inl (lt_of_le_of_ne h1 h))
    · exact Or.inr (Or.inr (lt_of_le_of_ne h1 (Ne.symm h)))

theorem triT {a b : P} (ha : ∀ n x y, a ≠ r n x y) (hb : ∀ n x y, b ≠ r n x y) :
    a = b ∨ a < b ∨ b < a := by
  cases a <;> cases b <;>
    first
    | exact absurd rfl (ha _ _ _)
    | exact absurd rfl (hb _ _ _)
    | (simp only [lt_def, ltP, true_and, and_true, false_or, w.injEq, v.injEq, z.injEq, reduceCtorEq]; omega)

theorem finL (n N : ℕ) : {p : P | ∃ x y, p = r n x y ∧ x + y ≤ N}.Finite := by
  apply ((Set.finite_Iic (N, N)).image (fun q : ℕ × ℕ => r n q.1 q.2)).subset
  rintro p ⟨x, y, rfl, h⟩
  exact ⟨(x, y), ⟨by simp only; omega, by simp only; omega⟩, rfl⟩

theorem exMin (f : ℕ → ℕ) : ∃ j, ∀ i, f j ≤ f i := by
  obtain ⟨m, ⟨j, hj⟩, hm⟩ := (wellFounded_lt (α := ℕ)).has_min (Set.range f) ⟨f 0, 0, rfl⟩
  exact ⟨j, fun i => by have := hm (f i) ⟨i, rfl⟩; omega⟩

/-! ### FAC -/

theorem fac_level (A : Set P) (hA : IsAntichain (· ≤ ·) A) (n : ℕ) :
    {p | p ∈ A ∧ ∃ x y, p = r n x y}.Finite := by
  by_cases h0 : ∃ x y, r n x y ∈ A
  · obtain ⟨x0, y0, h0⟩ := h0
    have hA' : ∀ a ∈ A, ∀ b ∈ A, ¬ a < b := fun a ha b hb h => hA ha hb h.ne h.le
    -- code each element by a natural number below 2 * (x0 + y0 + 1)
    have key : ∀ x y, r n x y ∈ A → x ≤ x0 ∨ y ≤ y0 := by
      intro x y h
      have := hA' _ h0 _ h
      simp only [lt_def, ltP, true_and, and_true, false_or] at this
      omega
    let f : P → ℕ ⊕ ℕ := fun p => match p with
      | r _ x y => if x ≤ x0 then Sum.inl x else Sum.inr y
      | _ => Sum.inl 0
    apply Set.Finite.of_injOn (f := f) (t := Sum.inl '' Set.Iic x0 ∪ Sum.inr '' Set.Iic y0)
    · rintro p ⟨hp, x, y, rfl⟩
      by_cases hx : x ≤ x0
      · left; exact ⟨x, hx, by simp [f, hx]⟩
      · right; refine ⟨y, ?_, by simp [f, hx]⟩
        rcases key x y hp with h | h
        · exact absurd h hx
        · exact h
    · rintro p ⟨hp, x, y, rfl⟩ p' ⟨hp', x', y', rfl⟩ h
      have h1 := hA' _ hp _ hp'
      have h2 := hA' _ hp' _ hp
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2
      simp only [f] at h
      simp only [r.injEq, true_and]
      split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> omega
    · exact ((Set.finite_Iic x0).image _).union ((Set.finite_Iic y0).image _)
  · convert Set.finite_empty
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp, x, y, rfl⟩
    exact h0 ⟨x, y, hp⟩

theorem fac (A : Set P) (hA : IsAntichain (· ≤ ·) A) : A.Finite := by
  have hA' : ∀ a ∈ A, ∀ b ∈ A, ¬ a < b := fun a ha b hb h => hA ha hb h.ne h.le
  have hT : {p | p ∈ A ∧ ∀ n x y, p ≠ r n x y}.Finite := by
    apply Set.Subsingleton.finite
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    rcases triT ha' hb' with h | h | h
    · exact h
    · exact absurd h (hA' _ ha _ hb)
    · exact absurd h (hA' _ hb _ ha)
  by_cases h0 : ∃ m x y, r m x y ∈ A
  · obtain ⟨m, x0, y0, h0⟩ := h0
    apply (hT.union (Set.Finite.biUnion (Set.finite_Iic (m + 1)) (fun n _ => fac_level A hA n))).subset
    intro p hp
    by_cases hr : ∃ n x y, p = r n x y
    · right
      obtain ⟨n, x, y, rfl⟩ := hr
      simp only [Set.mem_iUnion]
      refine ⟨n, ?_, hp, x, y, rfl⟩
      have := hA' _ hp _ h0
      simp only [lt_def, ltP, true_and, and_true, false_or] at this
      simp only [Set.mem_Iic]
      omega
    · left
      exact ⟨hp, fun n x y h => hr ⟨n, x, y, h⟩⟩
  · apply hT.subset
    intro p hp
    exact ⟨hp, fun n x y h => h0 ⟨n, x, y, h ▸ hp⟩⟩

/-! ### Ascending sequences -/

theorem classify (x : ℕ → P) (hx : StrictMono x) : ∃ j₀ n,
    (∃ a b : ℕ → ℕ, ∀ j, x (j₀ + j) = r n (a j) (b j)) ∨
    (∃ c : ℕ → ℕ, (∀ j, ∃ i, x (j₀ + j) = w n (c j) i ∨ x (j₀ + j) = v n (c j) i) ∧
      ∀ M, ∃ j, M < c j) ∨
    (∃ c, ∃ i : ℕ → ℕ, ∀ j, x (j₀ + j) = w n c (i j)) := by
  obtain ⟨j₁, hj₁⟩ := exMin (fun j => lvl (x j))
  obtain ⟨n, hn⟩ : ∃ n, n = lvl (x j₁) := ⟨_, rfl⟩
  have hl : ∀ j, j₁ ≤ j → lvl (x j) = n := by
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · exact hn.symm
    · have := lvl_le (hx h)
      have := hj₁ j
      omega
  by_cases hr : ∃ j, j₁ ≤ j ∧ ∃ a b, x j = r n a b
  · obtain ⟨j₂, h12, a, b, hab⟩ := hr
    have : ∀ j, ∃ a b, x (j₂ + j) = r n a b := by
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | h
      · exact ⟨a, b, hab⟩
      · have h1 : x j₂ < x (j₂ + j) := hx (by omega)
        have h2 := hl (j₂ + j) (by omega)
        rw [hab] at h1
        generalize x (j₂ + j) = q at h1 h2
        cases q <;> simp only [lt_def, ltP, true_and, and_true, false_or, lvl] at h1 h2
        · subst h2; exact ⟨_, _, rfl⟩
        all_goals omega
    choose a b hab using this
    exact ⟨j₂, n, Or.inl ⟨a, b, hab⟩⟩
  have hr' : ∀ j, j₁ ≤ j → ∀ a b, x j ≠ r n a b := fun j hj a b h => hr ⟨j, hj, a, b, h⟩
  by_cases hz : ∃ j, j₁ ≤ j ∧ ∃ i, x j = z n i
  · exfalso
    obtain ⟨j₂, h12, i, hi⟩ := hz
    have hh : ∀ j, ∃ i, x (j₂ + j) = z n i := by
      intro j
      rcases Nat.eq_zero_or_pos j with rfl | h
      · exact ⟨i, hi⟩
      · have h1 : x j₂ < x (j₂ + j) := hx (by omega)
        have h2 := hl (j₂ + j) (by omega)
        rw [hi] at h1
        generalize x (j₂ + j) = q at h1 h2
        cases q <;> simp only [lt_def, ltP, true_and, and_true, false_or, lvl] at h1 h2
        · omega
        · omega
        · omega
        · subst h2; exact ⟨_, rfl⟩
    choose f hf using hh
    obtain ⟨m, hm⟩ := exMin f
    have h1 : x (j₂ + m) < x (j₂ + (m + 1)) := hx (by omega)
    rw [hf, hf] at h1
    simp only [lt_def, ltP, true_and, and_true, false_or] at h1
    have := hm (m + 1)
    omega
  have hwv : ∀ j, ∃ c i, x (j₁ + j) = w n c i ∨ x (j₁ + j) = v n c i := by
    intro j
    have h2 := hl (j₁ + j) (by omega)
    have h3 := hr' (j₁ + j) (by omega)
    have h4 : ∀ i, x (j₁ + j) ≠ z n i := fun i h => hz ⟨j₁ + j, by omega, i, h⟩
    generalize x (j₁ + j) = q at h2 h3 h4
    cases q <;> simp only [lvl] at h2 <;> subst h2
    · exact absurd rfl (h3 _ _)
    · exact ⟨_, _, Or.inl rfl⟩
    · exact ⟨_, _, Or.inr rfl⟩
    · exact absurd rfl (h4 _)
  choose c i hc using hwv
  have hmono : ∀ j j', j ≤ j' → c j ≤ c j' := by
    intro j j' hj
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · exact le_rfl
    · have h1 : x (j₁ + j) < x (j₁ + j') := hx (by omega)
      rcases hc j with h2 | h2 <;> rcases hc j' with h3 | h3 <;> rw [h2, h3] at h1 <;>
        simp only [lt_def, ltP, true_and, and_true, false_or] at h1 <;> omega
  by_cases hM : ∀ M, ∃ j, M < c j
  · exact ⟨j₁, n, Or.inr (Or.inl ⟨c, fun j => ⟨i j, hc j⟩, hM⟩)⟩
  · simp only [not_forall, not_exists, not_lt] at hM
    obtain ⟨M, hM⟩ := hM
    obtain ⟨j₂, hj₂⟩ := exMin (fun j => M - c j)
    have hcc : ∀ j, c (j₂ + j) = c j₂ := by
      intro j
      have h1 := hj₂ (j₂ + j)
      have h2 := hM (j₂ + j)
      have h3 := hM j₂
      have h4 := hmono j₂ (j₂ + j) (by omega)
      omega
    by_cases hv : ∃ j, j₂ ≤ j ∧ x (j₁ + j) = v n (c j) (i j)
    · exfalso
      obtain ⟨j₃, h3, hv⟩ := hv
      have hcc' : ∀ j, c (j₃ + j) = c j₂ := fun j => by
        have := hcc (j₃ - j₂ + j)
        rwa [show j₂ + (j₃ - j₂ + j) = j₃ + j by omega] at this
      have hh : ∀ j, x (j₁ + (j₃ + j)) = v n (c j₂) (i (j₃ + j)) := by
        intro j
        rcases hc (j₃ + j) with h | h
        · exfalso
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · rw [Nat.add_zero] at h
            rw [h] at hv
            exact absurd hv (by simp)
          · have h1 : x (j₁ + j₃) < x (j₁ + (j₃ + j)) := hx (by omega)
            rw [hv, h] at h1
            have h5 := hcc' 0
            have h6 := hcc' j
            rw [Nat.add_zero] at h5
            simp only [lt_def, ltP, true_and, and_true, false_or] at h1
            omega
        · rw [h, hcc']
      obtain ⟨m, hm⟩ := exMin (fun j => i (j₃ + j))
      have h1 : x (j₁ + (j₃ + m)) < x (j₁ + (j₃ + (m + 1))) := hx (by omega)
      rw [hh, hh] at h1
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1
      have := hm (m + 1)
      omega
    · refine ⟨j₁ + j₂, n, Or.inr (Or.inr ⟨c j₂, fun j => i (j₂ + j), fun j => ?_⟩)⟩
      rw [Nat.add_assoc]
      rcases hc (j₂ + j) with h | h
      · rw [h, hcc]
      · exact absurd ⟨j₂ + j, by omega, h⟩ hv

/-- A descending sequence sitting directly above an ascending sequence. -/
def Good (x : ℕ → P) : Prop := ∃ V : ℕ → P, (∀ k, V (k + 1) < V k) ∧ (∀ j k, x j < V k) ∧
  ∀ d, (∀ j, x j < d) → (∀ k, V k < d) ∨ ∃ k, d = V k

theorem good_tail (x : ℕ → P) (hx : StrictMono x) (j₀ : ℕ) (h : Good (fun j => x (j₀ + j))) :
    Good x := by
  obtain ⟨V, h1, h2, h3⟩ := h
  refine ⟨V, h1, fun j k => ?_, fun d hd => h3 d (fun j => hd _)⟩
  exact lt_of_le_of_lt (hx.monotone (by omega)) (h2 j k)

theorem good_z (x : ℕ → P) (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ j, ∃ i, x j = w n (c j) i ∨ x j = v n (c j) i) (hM : ∀ M, ∃ j, M < c j) : Good x := by
  refine ⟨fun k => z n k, fun k => ?_, fun j k => ?_, fun d hd => ?_⟩
  · simp only [lt_def, ltP, true_and, and_true, false_or]; omega
  · obtain ⟨i, h | h⟩ := hc j <;> rw [h] <;> simp only [lt_def, ltP, true_and, and_true, false_or] <;> omega
  · cases d with
    | r m a b =>
      left; intro k
      obtain ⟨j, hj⟩ := hM (a + b)
      have h1 := hd j
      obtain ⟨i, h | h⟩ := hc j <;> rw [h] at h1 <;> simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢ <;> omega
    | w m a b =>
      left; intro k
      obtain ⟨j, hj⟩ := hM a
      have h1 := hd j
      obtain ⟨i, h | h⟩ := hc j <;> rw [h] at h1 <;> simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢ <;> omega
    | v m a b =>
      left; intro k
      obtain ⟨j, hj⟩ := hM a
      have h1 := hd j
      obtain ⟨i, h | h⟩ := hc j <;> rw [h] at h1 <;> simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢ <;> omega
    | z m a =>
      have h1 := hd 0
      by_cases hm : m = n
      · right; exact ⟨a, by rw [hm]⟩
      · left; intro k
        obtain ⟨i, h | h⟩ := hc 0 <;> rw [h] at h1 <;> simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢ <;> omega

theorem good_w (x : ℕ → P) (hx : StrictMono x) (n c : ℕ) (i : ℕ → ℕ)
    (hi : ∀ j, x j = w n c (i j)) : Good x := by
  have hi' : ∀ j, j ≤ i j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have h1 : x j < x (j + 1) := hx (by omega)
      rw [hi, hi] at h1
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1
      omega
  refine ⟨fun k => v n c k, fun k => ?_, fun j k => ?_, fun d hd => ?_⟩
  · simp only [lt_def, ltP, true_and, and_true, false_or]; omega
  · rw [hi]; simp only [lt_def, ltP, true_and, and_true, false_or]; omega
  · simp only [hi] at hd
    cases d with
    | r m a b =>
      left; intro k
      have h1 := hd (3 * (a + b) + 1)
      have h2 := hi' (3 * (a + b) + 1)
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
      omega
    | w m a b =>
      left; intro k
      have h1 := hd b
      have h2 := hi' b
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
      omega
    | v m a b =>
      have h1 := hd 0
      by_cases hm : m = n ∧ a = c
      · right; exact ⟨b, by rw [hm.1, hm.2]⟩
      · left; intro k
        simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
        omega
    | z m a =>
      left; intro k
      have h1 := hd 0
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
      omega

theorem good_r (x : ℕ → P) (hx : StrictMono x) (n : ℕ) (a b : ℕ → ℕ)
    (hab : ∀ j, x j = r n (a j) (b j)) (b₀ : P) (hb : ∀ j, x j < b₀) : Good x := by
  have hs : ∀ j, j ≤ a j + b j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have h1 : x j < x (j + 1) := hx (by omega)
      rw [hab, hab] at h1
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1
      omega
  have hm : ∀ j j', j ≤ j' → min (a j) (b j) ≤ min (a j') (b j') := by
    intro j j' hj
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · exact le_rfl
    · have h1 := hx h
      rw [hab, hab] at h1
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1
      omega
  have hL : ∀ p q, ¬ ∀ j, x j < r n p q := by
    intro p q h
    have h1 := h (p + q)
    have h2 := hs (p + q)
    rw [hab] at h1
    simp only [lt_def, ltP, true_and, and_true, false_or] at h1
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | succ m => exact ⟨m, rfl⟩
    | zero =>
      exfalso
      have h0 := hb 0
      cases b₀ with
      | r k p q =>
        rw [hab] at h0
        simp only [lt_def, ltP, true_and, and_true, false_or] at h0
        have : k = 0 := by omega
        subst this
        exact hL p q hb
      | w k p q => rw [hab] at h0; simp only [lt_def, ltP, true_and, and_true, false_or] at h0; omega
      | v k p q => rw [hab] at h0; simp only [lt_def, ltP, true_and, and_true, false_or] at h0; omega
      | z k p => rw [hab] at h0; simp only [lt_def, ltP, true_and, and_true, false_or] at h0; omega
  by_cases hM : ∀ M, ∃ j, M < min (a j) (b j)
  · refine ⟨fun k => z m k, fun k => ?_, fun j k => ?_, fun d hd => ?_⟩
    · simp only [lt_def, ltP, true_and, and_true, false_or]; omega
    · rw [hab]; simp only [lt_def, ltP, true_and, and_true, false_or]; omega
    · cases d with
      | r k p q =>
        left; intro l
        have hk : k ≠ m + 1 := by rintro rfl; exact hL p q hd
        obtain ⟨j, hj⟩ := hM (p + q)
        have h1 := hd (j + 3 * (p + q) + 1)
        have h2 := hs (j + 3 * (p + q) + 1)
        have h3 := hm j (j + 3 * (p + q) + 1) (by omega)
        rw [hab] at h1
        simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
        omega
      | w k p q =>
        left; intro l
        obtain ⟨j, hj⟩ := hM p
        have h1 := hd j
        rw [hab] at h1
        simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
        omega
      | v k p q =>
        left; intro l
        obtain ⟨j, hj⟩ := hM p
        have h1 := hd j
        rw [hab] at h1
        simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
        omega
      | z k p =>
        have h1 := hd 0
        rw [hab] at h1
        by_cases hk : k = m
        · right; exact ⟨p, by rw [hk]⟩
        · left; intro l
          simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
          omega
  · simp only [not_forall, not_exists, not_lt] at hM
    obtain ⟨M, hM⟩ := hM
    obtain ⟨j₂, hj₂⟩ := exMin (fun j => M - min (a j) (b j))
    obtain ⟨c, hc⟩ : ∃ c, c = min (a j₂) (b j₂) := ⟨_, rfl⟩
    have hle : ∀ j, min (a j) (b j) ≤ c := by
      intro j
      have h1 := hj₂ j
      have h2 := hM j
      have h3 := hM j₂
      omega
    have hge : ∀ j, j₂ ≤ j → c ≤ min (a j) (b j) := fun j hj => hc ▸ hm j₂ j hj
    refine ⟨fun k => v m c k, fun k => ?_, fun j k => ?_, fun d hd => ?_⟩
    · simp only [lt_def, ltP, true_and, and_true, false_or]; omega
    · have := hle j
      rw [hab]; simp only [lt_def, ltP, true_and, and_true, false_or]; omega
    · cases d with
      | r k p q =>
        left; intro l
        have hk : k ≠ m + 1 := by rintro rfl; exact hL p q hd
        have h1 := hd (j₂ + 3 * (p + q) + 1)
        have h2 := hs (j₂ + 3 * (p + q) + 1)
        have h3 := hge (j₂ + 3 * (p + q) + 1) (by omega)
        rw [hab] at h1
        simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
        omega
      | w k p q =>
        left; intro l
        have h1 := hd (j₂ + q)
        have h2 := hs (j₂ + q)
        have h3 := hge (j₂ + q) (by omega)
        rw [hab] at h1
        simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
        omega
      | v k p q =>
        have h1 := hd j₂
        rw [hab] at h1
        by_cases hk : k = m ∧ p = c
        · right; exact ⟨q, by rw [hk.1, hk.2]⟩
        · left; intro l
          simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
          omega
      | z k p =>
        left; intro l
        have h1 := hd 0
        rw [hab] at h1
        simp only [lt_def, ltP, true_and, and_true, false_or] at h1 ⊢
        omega

theorem good (x : ℕ → P) (hx : StrictMono x) (b₀ : P) (hb : ∀ j, x j < b₀) : Good x := by
  obtain ⟨j₀, n, ⟨a, b, h⟩ | ⟨c, h, hM⟩ | ⟨c, i, h⟩⟩ := classify x hx
  · exact good_tail x hx j₀ (good_r _ (fun i j hij => hx (by omega)) n a b h b₀ (fun j => hb _))
  · exact good_tail x hx j₀ (good_z _ n c h hM)
  · exact good_tail x hx j₀ (good_w _ (fun i j hij => hx (by omega)) n c i h)

/-! ### Vacillating -/

theorem noSeq (R : P → P → Prop) (hirr : ∀ a, ¬ R a a) (htr : ∀ a b c, R a b → R b c → R a c)
    (B : ℕ → Set P) (hB : ∀ i, ¬ ∃ f : ℕ → P, (∀ j, f j ∈ B i) ∧ (∀ j, R (f j) (f (j + 1))))
    (hsum : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, R x y) (N : ℕ) :
    ∀ V : ℕ → P, (∀ k, R (V k) (V (k + 1))) → (∀ k, ∃ i, i ≤ N ∧ V k ∈ B i) → False := by
  induction N with
  | zero =>
    intro V hV hi
    refine hB 0 ⟨V, fun k => ?_, hV⟩
    obtain ⟨i, h0, h⟩ := hi k
    rwa [Nat.le_zero.1 h0] at h
  | succ N ih =>
    intro V hV hi
    by_cases hk : ∃ k, V k ∈ B (N + 1)
    · obtain ⟨k₀, hk₀⟩ := hk
      have hlt : ∀ j, R (V k₀) (V (k₀ + j + 1)) := by
        intro j
        induction j with
        | zero => exact hV k₀
        | succ j ih' => exact htr _ _ _ ih' (hV _)
      refine hB (N + 1) ⟨fun j => V (k₀ + j), fun j => ?_, fun j => hV _⟩
      cases j with
      | zero => exact hk₀
      | succ j =>
        obtain ⟨i, h0, h⟩ := hi (k₀ + (j + 1))
        rcases Nat.eq_or_lt_of_le h0 with rfl | h1
        · exact h
        · exact absurd (htr _ _ _ (hlt j) (hsum i (N + 1) h1 _ h _ hk₀)) (hirr _)
    · refine ih V hV (fun k => ?_)
      obtain ⟨i, h0, h⟩ := hi k
      refine ⟨i, ?_, h⟩
      rcases Nat.eq_or_lt_of_le h0 with rfl | h1
      · exact absurd ⟨k, h⟩ hk
      · omega

theorem noSeq' (R : P → P → Prop) (hirr : ∀ a, ¬ R a a) (htr : ∀ a b c, R a b → R b c → R a c)
    (B : ℕ → Set P) (hB : ∀ i, ¬ ∃ f : ℕ → P, (∀ j, f j ∈ B i) ∧ (∀ j, R (f j) (f (j + 1))))
    (hsum : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, R x y) (N : ℕ) (y : P) (hy : y ∈ B N)
    (V : ℕ → P) (hV : ∀ k, R (V k) (V (k + 1))) (hVC : ∀ k, V k ∈ ⋃ i, B i)
    (hVy : ∀ k, R (V k) y) : False := by
  refine noSeq R hirr htr B hB hsum N V hV (fun k => ?_)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hVC k)
  refine ⟨i, ?_, hi⟩
  by_contra h
  exact hirr _ (htr _ _ _ (hVy k) (hsum N i (by omega) _ hy _ hi))

theorem satmem {C : Set P} (hC : IsChain (· ≤ ·) C)
    (hsat : ∀ x ∉ C, ∀ y ∈ C, ∀ z ∈ C, y < x → x < z → ¬ IsChain (· ≤ ·) (insert x C))
    (s a b : P) (ha : a ∈ C) (hb : b ∈ C) (h1 : a < s) (h2 : s < b)
    (hcmp : ∀ d ∈ C, s = d ∨ s < d ∨ d < s) : s ∈ C := by
  by_contra hs
  refine hsat s hs a ha b hb h1 h2 (hC.insert (fun d hd _ => ?_))
  rcases hcmp d hd with rfl | h | h
  · exact Or.inl le_rfl
  · exact Or.inl h.le
  · exact Or.inr h.le

theorem vac_gt (C : Set P) (hC : IsChain (· ≤ ·) C)
    (hsat : ∀ x ∉ C, ∀ y ∈ C, ∀ z ∈ C, y < x → x < z → ¬ IsChain (· ≤ ·) (insert x C)) :
    ¬ OMA.S_arxiv_2607_02500.HasForbiddenSum (fun x y : P => y < x) C := by
  rintro ⟨B, rfl, hB, hsum⟩
  obtain ⟨b₀, hb₀⟩ := (hB 0).1.nonempty
  have hmem : ∀ i, ∀ p ∈ B i, p ∈ ⋃ i, B i := fun i p hp => Set.mem_iUnion.2 ⟨i, hp⟩
  obtain ⟨x, hx1, hx⟩ : ∃ x : ℕ → P, (∀ j, x j ∈ B 1) ∧ StrictMono x := by
    let f := (hB 1).1.natEmbedding
    obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq
      (fun a b : P => b < a) (fun n => (f n : P))
    · exact absurd ⟨fun n => (f (g n) : P), fun j => (f (g j)).2,
        fun j => hg j (j + 1) (by omega)⟩ (hB 1).2
    · refine ⟨fun n => (f (g n) : P), fun j => (f (g j)).2, fun m n hmn => ?_⟩
      rcases tri hC (hmem 1 _ (f (g m)).2) (hmem 1 _ (f (g n)).2) with h | h | h
      · have h1 := g.injective (f.injective (Subtype.ext h))
        omega
      · exact h
      · exact absurd h (hg m n hmn)
  have hb : ∀ j, x j < b₀ := fun j => hsum 0 1 (by omega) _ hb₀ _ (hx1 j)
  obtain ⟨V, hV, hxV, hd⟩ := good x hx b₀ hb
  have hVa : StrictAnti V := strictAnti_nat_of_succ_lt hV
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ k, V (k₀ + k) < b₀ := by
    rcases hd b₀ hb with h | ⟨k, rfl⟩
    · exact ⟨0, fun k => h _⟩
    · exact ⟨k + 1, fun l => hVa (by omega)⟩
  refine noSeq' (fun x y : P => y < x) (fun a => lt_irrefl a) (fun a b c h1 h2 => lt_trans h2 h1) B
    (fun i => (hB i).2) hsum 1 (x 0) (hx1 0) (fun k => V (k₀ + k)) (fun k => hV _) (fun k => ?_)
    (fun k => hxV _ _)
  refine satmem hC hsat _ (x 0) b₀ (hmem 1 _ (hx1 0)) (hmem 0 _ hb₀) (hxV _ _) (hk₀ k)
    (fun d hdC => ?_)
  by_cases h : ∀ j, x j < d
  · rcases hd d h with h1 | ⟨l, rfl⟩
    · exact Or.inr (Or.inl (h1 _))
    · rcases lt_trichotomy (k₀ + k) l with h1 | h1 | h1
      · exact Or.inr (Or.inr (hVa h1))
      · exact Or.inl (by rw [h1])
      · exact Or.inr (Or.inl (hVa h1))
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    right; right
    rcases tri hC (hmem 1 _ (hx1 j)) hdC with h | h | h
    · exact h ▸ hxV _ _
    · exact absurd h hj
    · exact lt_trans h (hxV _ _)

theorem vac_lt (C : Set P) (hC : IsChain (· ≤ ·) C)
    (hsat : ∀ x ∉ C, ∀ y ∈ C, ∀ z ∈ C, y < x → x < z → ¬ IsChain (· ≤ ·) (insert x C)) :
    ¬ OMA.S_arxiv_2607_02500.HasForbiddenSum (fun x y : P => x < y) C := by
  rintro ⟨B, rfl, hB, hsum⟩
  have hmem : ∀ i, ∀ p ∈ B i, p ∈ ⋃ i, B i := fun i p hp => Set.mem_iUnion.2 ⟨i, hp⟩
  choose x hxB using fun i => (hB i).1.nonempty
  have hx : StrictMono x := fun i j hij => hsum i j hij _ (hxB i) _ (hxB j)
  obtain ⟨j₀, n, ⟨a, b, h⟩ | ⟨c, h, hM⟩ | ⟨c, i, h⟩⟩ := classify x hx
  · refine (hB (j₀ + 1)).1 ((finL n (a 2 + b 2)).subset (fun p hp => ?_))
    have h1 := hsum j₀ (j₀ + 1) (by omega) _ (hxB j₀) _ hp
    have h2 := hsum (j₀ + 1) (j₀ + 2) (by omega) _ hp _ (hxB (j₀ + 2))
    have h3 := h 0
    rw [Nat.add_zero] at h3
    rw [h3] at h1
    rw [h 2] at h2
    cases p with
    | r k p q =>
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2
      have : k = n := by omega
      subst this
      exact ⟨p, q, rfl, by omega⟩
    | w k p q => simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2; omega
    | v k p q => simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2; omega
    | z k p => simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2; omega
  · obtain ⟨j, hj⟩ := hM (c 0 + 1)
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = c 0 + 1 := ⟨_, rfl⟩
    have h0 : ∀ k, x j₀ < w n γ k := by
      intro k
      obtain ⟨i, h1 | h1⟩ := h 0 <;> rw [Nat.add_zero] at h1 <;> rw [h1] <;>
        simp only [lt_def, ltP, true_and, and_true, false_or] <;> omega
    have h2 : ∀ k, w n γ k < x (j₀ + j) := by
      intro k
      obtain ⟨i, h1 | h1⟩ := h j <;> rw [h1] <;> simp only [lt_def, ltP, true_and, and_true, false_or] <;> omega
    refine noSeq' (fun x y : P => x < y) (fun a => lt_irrefl a) (fun a b c h1 h2 => lt_trans h1 h2)
      B (fun i => (hB i).2) hsum (j₀ + j) _ (hxB (j₀ + j)) (fun k => w n γ k) (fun k => ?_)
      (fun k => ?_) h2
    · simp only [lt_def, ltP, true_and, and_true, false_or]; omega
    · refine satmem hC hsat _ _ _ (hmem _ _ (hxB j₀)) (hmem _ _ (hxB (j₀ + j))) (h0 k) (h2 k)
        (fun d hd => ?_)
      cases d with
      | r m p q =>
        right
        have hmn : m ≠ n := by
          rintro rfl
          obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hd
          have h3 := hsum l (j₀ + (l + 1)) (by omega) _ hl _ (hxB _)
          obtain ⟨i, h1 | h1⟩ := h (l + 1) <;> rw [h1] at h3 <;> simp only [lt_def, ltP, true_and, and_true, false_or] at h3 <;>
            omega
        have h3 := tri hC (hmem _ _ (hxB j₀)) hd
        obtain ⟨i, h1 | h1⟩ := h 0 <;> rw [Nat.add_zero] at h1 <;> rw [h1] at h3 <;>
          simp only [lt_def, ltP, true_and, and_true, false_or, reduceCtorEq] at h3 ⊢ <;> omega
      | w m p q => exact triT (by simp) (by simp)
      | v m p q => exact triT (by simp) (by simp)
      | z m p => exact triT (by simp) (by simp)
  · refine (hB (j₀ + 1)).1 (((Set.finite_Iic (i 2)).image (fun k => w n c k)).subset
      (fun p hp => ?_))
    have h1 := hsum j₀ (j₀ + 1) (by omega) _ (hxB j₀) _ hp
    have h2 := hsum (j₀ + 1) (j₀ + 2) (by omega) _ hp _ (hxB (j₀ + 2))
    have h3 := h 0
    rw [Nat.add_zero] at h3
    rw [h3] at h1
    rw [h 2] at h2
    cases p with
    | r k p q => simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2; omega
    | w k p q =>
      simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2
      have hk : k = n := by omega
      have hp : p = c := by omega
      subst hk hp
      refine ⟨q, ?_, rfl⟩
      simp only [Set.mem_Iic]
      omega
    | v k p q => simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2; omega
    | z k p => simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2; omega

/-! ### No two chains -/

structure Sol (C : Fin 2 → Set P) (S : P → P → Prop) : Prop where
  ch : ∀ i a b, a ∈ C i → b ∈ C i → a = b ∨ a < b ∨ b < a
  dj : ∀ i j a, a ∈ C i → a ∈ C j → i = j
  rf : ∀ a, S a a
  sy : ∀ a b, S a b → S b a
  tr : ∀ a b c, S a b → S b c → S a c
  an : ∀ a b, S a b → ¬ a < b
  fin : ∀ a, {b | S a b}.Finite
  cv : ∀ p, (∃ i, p ∈ C i) ∨ ∀ i, ∃ a ∈ C i, S p a

theorem cnt (g : ℕ → P) (I Q : ℕ) (hinj : ∀ i j, I ≤ i → I ≤ j → g i = g j → i = j)
    (F : Set P) (hF : F.Finite) (κ : P → ℕ)
    (hκ : ∀ i j, I ≤ i → I ≤ j → g i ∉ F → g j ∉ F → κ (g i) = κ (g j) → g i = g j)
    (hb : ∀ i, I ≤ i → g i ∉ F → 3 * κ (g i) ≤ 2 * i + Q) : False := by
  classical
  obtain ⟨F, rfl⟩ := hF.exists_finset_coe
  simp only [Finset.mem_coe] at hκ hb
  obtain ⟨N, hN⟩ : ∃ N, N = 3 * F.card + 2 * I + Q + 4 := ⟨_, rfl⟩
  have h0 : (Finset.Ico I (I + N)).card = N := by simp
  have h1 : ((Finset.Ico I (I + N)).filter (fun i => g i ∈ F)).card ≤ F.card := by
    apply Finset.card_le_card_of_injOn g
    · intro i hi
      exact (Finset.mem_filter.1 hi).2
    · intro i hi j hj h
      have hi := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
      have hj := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
      exact hinj i j hi.1 hj.1 h
  have h2 : ((Finset.Ico I (I + N)).filter (fun i => ¬ g i ∈ F)).card ≤
      (Finset.range ((2 * (I + N) + Q) / 3 + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i => κ (g i))
    · intro i hi
      have hi2 := (Finset.mem_filter.1 hi).2
      have hi := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
      have := hb i hi.1 hi2
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro i hi j hj h
      have hi2 := (Finset.mem_filter.1 hi).2
      have hj2 := (Finset.mem_filter.1 hj).2
      have hi := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
      have hj := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
      exact hinj i j hi.1 hj.1 (hκ i j hi.1 hj.1 hi2 hj2 h)
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.Ico I (I + N)) (fun i => g i ∈ F)
  rw [Finset.card_range] at h2
  omega

variable {C : Fin 2 → Set P} {S : P → P → Prop}

theorem Sol.eqS (h : Sol C S) {a b : P} (hS : S a b) (hc : a = b ∨ a < b ∨ b < a) : a = b := by
  rcases hc with h1 | h1 | h1
  · exact h1
  · exact absurd h1 (h.an _ _ hS)
  · exact absurd h1 (h.an _ _ (h.sy _ _ hS))

theorem isR (p : P) : (∃ n x y, p = r n x y) ∨ ∀ n x y, p ≠ r n x y := by
  by_cases h : ∃ n x y, p = r n x y
  · exact Or.inl h
  · exact Or.inr (fun n x y hp => h ⟨n, x, y, hp⟩)

theorem Sol.covR (h : Sol C S) (p : P) (hp : ∀ i, p ∉ C i) :
    ∃ m x y, S p (r m x y) ∧ ∃ i, r m x y ∈ C i := by
  have hcv := (h.cv p).resolve_left (fun ⟨i, hi⟩ => hp i hi)
  obtain ⟨a, ha, hSa⟩ := hcv 0
  obtain ⟨b, hb, hSb⟩ := hcv 1
  rcases isR a with ⟨m, x, y, rfl⟩ | h1
  · exact ⟨m, x, y, hSa, 0, ha⟩
  rcases isR b with ⟨m, x, y, rfl⟩ | h2
  · exact ⟨m, x, y, hSb, 1, hb⟩
  have := h.eqS (h.tr _ _ _ (h.sy _ _ hSa) hSb) (triT h1 h2)
  subst this
  exact absurd (h.dj _ _ _ ha hb) (by decide)

theorem Sol.covT (h : Sol C S) (p : P) (hp : ∀ i, p ∉ C i) (hT : ∀ n x y, p ≠ r n x y) (i : Fin 2) :
    ∃ m x y, S p (r m x y) ∧ r m x y ∈ C i := by
  have hcv := (h.cv p).resolve_left (fun ⟨i, hi⟩ => hp i hi)
  obtain ⟨a, ha, hSa⟩ := hcv i
  rcases isR a with ⟨m, x, y, rfl⟩ | h1
  · exact ⟨m, x, y, hSa, ha⟩
  · have := h.eqS hSa (triT hT h1)
    subst this
    exact absurd ha (hp i)

theorem Sol.sgInj (h : Sol C S) (i : Fin 2) (n x y x' y' : ℕ) (h1 : r n x y ∈ C i)
    (h2 : r n x' y' ∈ C i) (hs : x + y = x' + y') : r n x y = r n x' y' := by
  rcases h.ch i _ _ h1 h2 with h3 | h3 | h3
  · exact h3
  · simp only [lt_def, ltP, true_and, and_true, false_or] at h3; omega
  · simp only [lt_def, ltP, true_and, and_true, false_or] at h3; omega

theorem Sol.lem1 (h : Sol C S) (n γ N : ℕ) (hN : ∀ i, N ≤ i → ∀ k, w n γ i ∉ C k) (j : Fin 2) :
    {p | p ∈ C j ∧ ∃ x y, (p = r n x y ∧ min x y < γ) ∨ (p = r (n + 1) x y ∧ γ ≤ min x y)}.Infinite
    := by
  intro hF
  have hex : ∀ i, ∃ g, N ≤ i → g ∈ C j ∧ S (w n γ i) g ∧ ∃ m x y, g = r m x y := by
    intro i
    by_cases hi : N ≤ i
    · obtain ⟨m, x, y, h1, h2⟩ := h.covT (w n γ i) (hN i hi) (by simp) j
      exact ⟨_, fun _ => ⟨h2, h1, m, x, y, rfl⟩⟩
    · exact ⟨w n γ i, fun h => absurd h hi⟩
  choose g hg using hex
  have key : ∀ i, N ≤ i →
      g i ∉ {p | p ∈ C j ∧ ∃ x y, (p = r n x y ∧ min x y < γ) ∨ (p = r (n + 1) x y ∧ γ ≤ min x y)} →
      ∃ x y, g i = r n x y ∧ 3 * (x + y) < i := by
    intro i hi hni
    obtain ⟨h1, h2, m, x, y, h3⟩ := hg i hi
    have h4 := h.an _ _ h2
    have h5 := h.an _ _ (h.sy _ _ h2)
    rw [h3] at h4 h5
    simp only [lt_def, ltP, true_and, and_true, false_or] at h4 h5
    have h6 : m = n + 1 → ¬ γ ≤ min x y := fun hm h7 =>
      hni ⟨h1, x, y, Or.inr ⟨by rw [h3, hm], h7⟩⟩
    have h8 : m = n → ¬ min x y < γ := fun hm h7 =>
      hni ⟨h1, x, y, Or.inl ⟨by rw [h3, hm], h7⟩⟩
    have hm : m = n := by omega
    exact ⟨x, y, by rw [h3, hm], by omega⟩
  refine cnt g N 0 ?_ _ hF sg ?_ ?_
  · intro i i' hi hi' hgg
    have h1 := (hg i hi).2.1
    have h2 := (hg i' hi').2.1
    rw [hgg] at h1
    have h3 := h.eqS (h.tr _ _ _ h1 (h.sy _ _ h2)) (triT (by simp) (by simp))
    simp only [w.injEq] at h3
    exact h3.2.2
  · intro i i' hi hi' hn hn' hs
    obtain ⟨x, y, h1, -⟩ := key i hi hn
    obtain ⟨x', y', h2, -⟩ := key i' hi' hn'
    have h3 := (hg i hi).1
    have h4 := (hg i' hi').1
    rw [h1, h2] at hs ⊢
    rw [h1] at h3
    rw [h2] at h4
    exact h.sgInj j n x y x' y' h3 h4 hs
  · intro i hi hn
    obtain ⟨x, y, h1, h2⟩ := key i hi hn
    rw [h1]
    simp only [sg]
    omega

theorem Sol.infOf (_h : Sol C S) (Q : P → Prop) (hinf : {p | (∃ k, p ∈ C k) ∧ Q p}.Infinite) :
    ∃ j, {p | p ∈ C j ∧ Q p}.Infinite := by
  by_contra hc
  simp only [not_exists, Set.not_infinite] at hc
  apply hinf
  apply ((hc 0).union (hc 1)).subset
  rintro p ⟨⟨k, hk⟩, hQ⟩
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) k with rfl | rfl
  · exact Or.inl ⟨hk, hQ⟩
  · exact Or.inr ⟨hk, hQ⟩

theorem Sol.lem2aux (h : Sol C S) (n γ : ℕ)
    (hinf : {p | (∃ k, p ∈ C k) ∧ ∃ x y, p = r (n + 1) x y ∧ γ ≤ min x y}.Infinite)
    (hno : ∀ x y, (∃ k, r n x y ∈ C k) → ¬ min x y < γ) :
    ∀ x y, (∃ k, r n x y ∈ C k) → γ < min x y := by
  rintro x0 y0 ⟨i, hi⟩
  by_contra hlt
  obtain ⟨j, hj⟩ := h.infOf _ hinf
  have hfin : {p | p ∈ C i ∧ ∃ x y, p = r (n + 1) x y ∧ γ ≤ min x y}.Finite := by
    apply (finL (n + 1) (3 * (x0 + y0))).subset
    rintro p ⟨hp, x, y, rfl, hxy⟩
    refine ⟨x, y, rfl, ?_⟩
    have h1 := h.ch i _ _ hp hi
    simp only [lt_def, ltP, true_and, and_true, false_or, r.injEq] at h1
    omega
  have hij : i ≠ j := by rintro rfl; exact hj hfin
  have h1 := h.lem1 n γ (3 * (x0 + y0) + 1) (by
    intro t ht k hk
    rcases (by decide : ∀ i j : Fin 2, i ≠ j → ∀ k, k = i ∨ k = j) i j hij k with rfl | rfl
    · have h1 := h.ch _ _ _ hk hi
      simp only [lt_def, ltP, true_and, and_true, false_or, reduceCtorEq] at h1
      omega
    · apply hj
      apply (finL (n + 1) t).subset
      rintro p ⟨hp, x, y, rfl, hxy⟩
      refine ⟨x, y, rfl, ?_⟩
      have h1 := h.ch _ _ _ hp hk
      simp only [lt_def, ltP, true_and, and_true, false_or, reduceCtorEq] at h1
      omega) i
  apply h1
  apply hfin.subset
  rintro p ⟨hp, x, y, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
  · exact absurd h2 (hno x y ⟨i, hp⟩)
  · exact ⟨hp, x, y, rfl, h2⟩

theorem Sol.lem2 (h : Sol C S) (n γ : ℕ)
    (hinf : {p | (∃ k, p ∈ C k) ∧ ∃ x y, p = r (n + 1) x y ∧ γ ≤ min x y}.Infinite) :
    ∀ x y, (∃ k, r n x y ∈ C k) → γ < min x y := by
  induction γ with
  | zero => exact fun x y hk => h.lem2aux n 0 hinf (by intro x y _ h; omega) x y hk
  | succ γ ih =>
    refine fun x y hk => h.lem2aux n (γ + 1) hinf ?_ x y hk
    intro x y hk hlt
    have := ih (hinf.mono (by
      rintro p ⟨h1, x, y, rfl, h2⟩
      exact ⟨h1, x, y, rfl, by omega⟩)) x y hk
    omega

theorem Sol.exFin (h : Sol C S) : ∃ n, {p | (∃ k, p ∈ C k) ∧ ∃ x y, p = r n x y}.Finite := by
  by_contra hc
  simp only [not_exists] at hc
  have key : ∀ γ n x y, (∃ k, r n x y ∈ C k) → γ ≤ min x y := by
    intro γ
    induction γ with
    | zero => intros; omega
    | succ γ ih =>
      intro n x y hk
      refine h.lem2 n γ (Set.Infinite.mono ?_ (hc (n + 1))) x y hk
      rintro p ⟨hp, x, y, rfl⟩
      exact ⟨hp, x, y, rfl, ih _ _ _ hp⟩
  obtain ⟨p, hp, x, y, rfl⟩ := Set.Infinite.nonempty (hc 0)
  have := key (min x y + 1) 0 x y hp
  omega

theorem Sol.star (h : Sol C S) (n : ℕ)
    (hn : {p | (∃ k, p ∈ C k) ∧ ∃ x y, p = r n x y}.Finite) (q : ℕ) (F' : Set P) (hF' : F'.Finite) :
    ∃ u, q ≤ u ∧ ∃ x y, r (n + 1) x y ∉ F' ∧ S (r n u q) (r (n + 1) x y) ∧
      (∃ k, r (n + 1) x y ∈ C k) ∧ q ≤ min x y := by
  classical
  by_contra hc
  obtain ⟨M, hM⟩ := (hn.image sg).bddAbove
  have hM' : ∀ x y, (∃ k, r n x y ∈ C k) → x + y ≤ M := fun x y hk =>
    hM ⟨r n x y, ⟨hk, x, y, rfl⟩, rfl⟩
  have hex : ∀ u, ∃ g, q + M + 1 ≤ u → S (r n u q) g ∧ (∃ k, g ∈ C k) ∧ ∃ m x y, g = r m x y := by
    intro u
    by_cases hu : q + M + 1 ≤ u
    · obtain ⟨m, x, y, h1, h2⟩ := h.covR (r n u q) (fun k hk => by
        have := hM' u q ⟨k, hk⟩
        omega)
      exact ⟨_, fun _ => ⟨h1, h2, m, x, y, rfl⟩⟩
    · exact ⟨r n u q, fun h => absurd h hu⟩
  choose g hg using hex
  have key : ∀ u, q + M + 1 ≤ u → g u ∉ {p | (∃ k, p ∈ C k) ∧ ∃ x y, p = r n x y} ∪ F' →
      ∃ m x y, n = m + 1 ∧ g u = r m x y ∧ 3 * (x + y) < u + q := by
    intro u hu hni
    obtain ⟨h1, h2, m, x, y, h3⟩ := hg u hu
    have h4 := h.an _ _ h1
    have h5 := h.an _ _ (h.sy _ _ h1)
    have h6 : m ≠ n := fun hm => hni (Or.inl ⟨h2, x, y, by rw [h3, hm]⟩)
    rw [h3] at h4 h5
    simp only [lt_def, ltP, true_and, and_true, false_or] at h4 h5
    have h7 : m ≠ n + 1 := by
      intro hm
      rw [hm] at h3
      refine hc ⟨u, by omega, x, y, fun h8 => hni (Or.inr (h3 ▸ h8)), h3 ▸ h1, h3 ▸ h2, by omega⟩
    exact ⟨m, x, y, by omega, h3, by omega⟩
  refine cnt g (q + M + 1) (2 * q + 3) ?_ _ (hn.union hF')
    (fun p => 2 * sg p + if p ∈ C 0 then 0 else 1) ?_ ?_
  · intro i i' hi hi' hgg
    have h1 := (hg i hi).1
    have h2 := (hg i' hi').1
    rw [hgg] at h1
    have h3 := h.eqS (h.tr _ _ _ h1 (h.sy _ _ h2)) (by
      simp only [lt_def, ltP, true_and, and_true, false_or, r.injEq]
      omega)
    simp only [r.injEq] at h3
    exact h3.2.1
  · intro i i' hi hi' hn' hn'' hs
    obtain ⟨m, x, y, h0, h1, -⟩ := key i hi hn'
    obtain ⟨m', x', y', h0', h2, -⟩ := key i' hi' hn''
    have hmm : m' = m := by omega
    subst hmm
    obtain ⟨k, h3⟩ := (hg i hi).2.1
    obtain ⟨k', h4⟩ := (hg i' hi').2.1
    rw [h1, h2] at hs ⊢
    rw [h1] at h3
    rw [h2] at h4
    simp only [sg] at hs
    have hC : ∀ p k, p ∈ C k → p ∉ C 0 → p ∈ C 1 := by
      intro p k hk h0
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) k with rfl | rfl
      · exact absurd hk h0
      · exact hk
    split_ifs at hs with ha hb hb
    · exact h.sgInj 0 _ _ _ _ _ ha hb (by omega)
    · omega
    · omega
    · exact h.sgInj 1 _ _ _ _ _ (hC _ _ h3 ha) (hC _ _ h4 hb) (by omega)
  · intro i hi hn'
    obtain ⟨m, x, y, h0, h1, h2⟩ := key i hi hn'
    rw [h1]
    simp only [sg]
    split_ifs <;> omega

theorem Sol.false (h : Sol C S) : False := by
  classical
  obtain ⟨n, hn⟩ := h.exFin
  have hinf : ∀ q, {p | (∃ k, p ∈ C k) ∧ ∃ x y, p = r (n + 1) x y ∧ q ≤ min x y}.Infinite := by
    intro q hfin
    obtain ⟨u, -, x, y, h1, -, h3, h4⟩ := h.star n hn q _ hfin
    exact h1 ⟨h3, x, y, rfl, h4⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ q, {p | p ∈ C i ∧ ∃ x y, p = r (n + 1) x y ∧ q ≤ min x y}.Infinite := by
    by_contra hc
    simp only [not_exists, not_forall, Set.not_infinite] at hc
    choose q hq using hc
    obtain ⟨j, hj⟩ := h.infOf _ (hinf (max (q 0) (q 1)))
    apply hj
    apply (hq j).subset
    rintro p ⟨hp, x, y, rfl, hxy⟩
    refine ⟨hp, x, y, rfl, ?_⟩
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl <;> omega
  obtain ⟨p0, hp0, x0, y0, rfl, -⟩ := (hi 0).nonempty
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = min x0 y0 := ⟨_, rfl⟩
  have b1 : {p | (∃ k, p ∈ C k) ∧ ∃ x y, p = r (n + 1 + 1) x y ∧ c0 ≤ min x y}.Finite := by
    by_contra hc
    have := h.lem2 (n + 1) c0 hc x0 y0 ⟨i, hp0⟩
    omega
  have b2 : ∀ k x y, r (n + 1) x y ∈ C k → k = i := by
    intro k xd yd hd
    by_contra hki
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = max c0 (min xd yd) + 1 := ⟨_, rfl⟩
    have hl := h.lem1 (n + 1) γ 0 (by
      intro t _ l hl
      rcases (by decide : ∀ i j : Fin 2, i ≠ j → ∀ k, k = i ∨ k = j) k i hki l with rfl | rfl
      · have h1 := h.ch _ _ _ hl hd
        simp only [lt_def, ltP, true_and, and_true, false_or, reduceCtorEq] at h1
        omega
      · have h1 := h.ch _ _ _ hl hp0
        simp only [lt_def, ltP, true_and, and_true, false_or, reduceCtorEq] at h1
        omega) i
    obtain ⟨ps, hps, xs, ys, rfl, hs⟩ := (hi γ).nonempty
    apply hl
    apply ((finL (n + 1) (xs + ys)).union b1).subset
    rintro p ⟨hp, x, y, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
    · left
      refine ⟨x, y, rfl, ?_⟩
      have h1 := h.ch _ _ _ hp hps
      simp only [lt_def, ltP, true_and, and_true, false_or, r.injEq] at h1
      omega
    · right
      exact ⟨⟨i, hp⟩, x, y, rfl, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, q = c0 + 1 := ⟨_, rfl⟩
  have hFf : ({p | (∃ k, p ∈ C k) ∧ ∃ x y, p = r (n + 1 + 1) x y ∧ c0 ≤ min x y} ∪
    {p | (∃ k, p ∈ C k) ∧ ∃ x y, p = r n x y}).Finite := b1.union hn
  obtain ⟨F, hF⟩ := hFf.exists_finset_coe
  have hZ : {p | (∃ x y, p = r (n + 1) x y) ∧ p ∈ C i ∧ ∃ u, q + 1 ≤ u ∧ S (r n u (q + 1)) p}.Infinite
      := by
    intro hfin
    obtain ⟨u, hu, x, y, h1, h2, ⟨k, h3⟩, h4⟩ := h.star n hn (q + 1) _ hfin
    have := b2 k x y h3
    subst this
    exact h1 ⟨⟨x, y, rfl⟩, h3, u, hu, h2⟩
  obtain ⟨G, hGZ, hGc⟩ := hZ.exists_subset_card_eq (2 * q + F.card + 1)
  have hGfin : (⋃ c ∈ G, {b | S c b}).Finite :=
    Set.Finite.biUnion G.finite_toSet (fun c _ => h.fin c)
  obtain ⟨M, hM⟩ := (hGfin.image sg).bddAbove
  have hM' : ∀ c ∈ G, ∀ m x y, S c (r m x y) → x + y ≤ M := by
    intro c hc m x y hS
    refine hM ⟨r m x y, ?_, rfl⟩
    simp only [Set.mem_iUnion]
    exact ⟨c, hc, hS⟩
  have hGq : ∀ c ∈ G, ∀ x y, S c (r (n + 1) x y) → q < min x y := by
    intro c hc x y hS
    by_contra hlt
    obtain ⟨-, -, u, hu, hSu⟩ := hGZ hc
    refine h.an _ _ (h.sy _ _ (h.tr _ _ _ hSu hS)) ?_
    simp only [lt_def, ltP, true_and, and_true, false_or]
    omega
  obtain ⟨e, he, p, t, rfl, hpt⟩ := (hi (q + M + 1)).nonempty
  have hWfin : {a | a ∈ C i ∧ ∃ x y, a = r (n + 1) x y ∧ x ≤ p ∧ y ≤ t}.Finite := by
    apply (finL (n + 1) (p + t)).subset
    rintro a ⟨-, x, y, rfl, h1, h2⟩
    exact ⟨x, y, rfl, by omega⟩
  obtain ⟨W, hW⟩ := hWfin.exists_finset_coe
  have hWm : ∀ a, a ∈ W ↔ a ∈ C i ∧ ∃ x y, a = r (n + 1) x y ∧ x ≤ p ∧ y ≤ t := by
    intro a
    rw [← Finset.mem_coe, hW]
    rfl
  have hFm : ∀ a, a ∈ F ↔ ((∃ k, a ∈ C k) ∧ ∃ x y, a = r (n + 1 + 1) x y ∧ c0 ≤ min x y) ∨
      ((∃ k, a ∈ C k) ∧ ∃ x y, a = r n x y) := by
    intro a
    rw [← Finset.mem_coe, hF]
    rfl
  have hWc : W.card ≤ p + t + 1 := by
    rw [← Finset.card_range (p + t + 1)]
    apply Finset.card_le_card_of_injOn sg
    · intro a ha
      obtain ⟨-, x, y, rfl, h1, h2⟩ := (hWm a).1 ha
      simp only [sg, Finset.coe_range, Set.mem_Iio]
      omega
    · intro a ha b hb hab
      obtain ⟨ha, x, y, rfl, -⟩ := (hWm a).1 ha
      obtain ⟨hb, x', y', rfl, -⟩ := (hWm b).1 hb
      exact h.sgInj i _ _ _ _ _ ha hb hab
  have hGW : G ⊆ W := by
    intro c hc
    obtain ⟨⟨x, y, rfl⟩, h2, -⟩ := hGZ hc
    have := hM' _ hc _ _ _ (h.rf _)
    exact (hWm _).2 ⟨h2, x, y, rfl, by omega, by omega⟩
  have hWG := Finset.card_sdiff_add_card_eq_card hGW
  obtain ⟨gx, hgx⟩ : ∃ gx : ℕ → ℕ, ∀ k, gx k = min (q + k) p := ⟨_, fun _ => rfl⟩
  obtain ⟨gy, hgy⟩ : ∃ gy : ℕ → ℕ, ∀ k, gy k = q + (k - (p - q)) := ⟨_, fun _ => rfl⟩
  have hex : ∀ k, ∃ g, k < p + t - 2 * q + 1 →
      S (r (n + 1) (gx k) (gy k)) g ∧ g ∈ (W \ G) ∪ F := by
    intro k
    by_cases hk : k < p + t - 2 * q + 1
    · have hx := hgx k
      have hy := hgy k
      obtain ⟨m, x, y, hS, l, hl⟩ : ∃ m x y, S (r (n + 1) (gx k) (gy k)) (r m x y) ∧
          ∃ l, r m x y ∈ C l := by
        by_cases hE : ∃ l, r (n + 1) (gx k) (gy k) ∈ C l
        · exact ⟨_, _, _, h.rf _, hE⟩
        · exact h.covR _ (fun l hl => hE ⟨l, hl⟩)
      refine ⟨r m x y, fun _ => ⟨hS, ?_⟩⟩
      have h1 := h.an _ _ hS
      have h2 := h.an _ _ (h.sy _ _ hS)
      rw [Finset.mem_union, Finset.mem_sdiff, hFm]
      by_cases hm : m = n + 1
      · subst hm
        left
        have := b2 _ _ _ hl
        subst this
        refine ⟨(hWm _).2 ⟨hl, x, y, rfl, ?_⟩, fun hG => ?_⟩
        · have h3 := h.ch _ _ _ hl he
          simp only [lt_def, ltP, true_and, and_true, false_or, r.injEq] at h1 h2 h3
          omega
        · have h3 := hGq _ hG _ _ (h.sy _ _ hS)
          have h4 := hM' _ hG _ _ _ (h.sy _ _ hS)
          omega
      · right
        simp only [lt_def, ltP, true_and, and_true, false_or] at h1 h2
        by_cases hm' : m = n
        · subst hm'
          exact Or.inr ⟨⟨l, hl⟩, x, y, rfl⟩
        · have hm2 : m = n + 1 + 1 := by omega
          subst hm2
          exact Or.inl ⟨⟨l, hl⟩, x, y, rfl, by omega⟩
    · exact ⟨r 0 0 0, fun h => absurd h hk⟩
  choose g hg using hex
  have hcard : (Finset.range (p + t - 2 * q + 1)).card ≤ ((W \ G) ∪ F).card := by
    apply Finset.card_le_card_of_injOn g
    · intro k hk
      exact (hg k (Finset.mem_range.1 hk)).2
    · intro k hk k' hk' hgg
      have hk := Finset.mem_range.1 hk
      have hk' := Finset.mem_range.1 hk'
      have h1 := (hg k hk).1
      have h2 := (hg k' hk').1
      rw [hgg] at h1
      have hx := hgx k
      have hy := hgy k
      have hx' := hgx k'
      have hy' := hgy k'
      have h3 := h.eqS (h.tr _ _ _ h1 (h.sy _ _ h2)) (by
        simp only [lt_def, ltP, true_and, and_true, false_or, r.injEq]
        omega)
      simp only [r.injEq] at h3
      omega
  have hun := Finset.card_union_le (W \ G) F
  rw [Finset.card_range] at hcard
  omega

end

theorem cvAux (A : Set P) (p : P) (hp : p ∈ A) (hA : A.Finite) (C : Fin 2 → Set P)
    (hcard : Nat.card {i : Fin 2 // (A ∩ C i).Nonempty} = min A.ncard 2) :
    (∃ i, p ∈ C i) ∨ ∀ i, ∃ a ∈ C i, a ∈ A := by
  have hpos : 0 < A.ncard := (Set.ncard_pos hA).2 ⟨p, hp⟩
  by_cases h1 : A.ncard = 1
  · left
    rw [h1] at hcard
    have hne : Nonempty {i : Fin 2 // (A ∩ C i).Nonempty} := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      rw [Nat.card_of_isEmpty] at hcard
      omega
    obtain ⟨⟨i, a, haA, haC⟩⟩ := hne
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.1 h1
    rw [hb] at hp haA
    rw [Set.mem_singleton_iff] at hp haA
    exact ⟨i, by rw [hp, ← haA]; exact haC⟩
  · right
    have h2 : Nat.card {i : Fin 2 // (A ∩ C i).Nonempty} = 2 := by omega
    have h3 : {i : Fin 2 | (A ∩ C i).Nonempty} = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact h2.ge
    intro i
    obtain ⟨a, haA, haC⟩ : (A ∩ C i).Nonempty := by
      have : i ∈ {i : Fin 2 | (A ∩ C i).Nonempty} := h3 ▸ Set.mem_univ i
      exact this
    exact ⟨a, haC, haA⟩

end FAC2607

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2607_02500.main) := by
  intro hmain
  obtain ⟨C, hch, hdj, part, hpart⟩ := hmain FAC2607.P FAC2607.fac
    (fun C hC hsat => ⟨FAC2607.vac_lt C hC hsat, FAC2607.vac_gt C hC hsat⟩) 2 le_rfl
  refine FAC2607.Sol.false (C := C) (S := fun a b => part.r a b) ?_
  have hanti : ∀ a b, part.r a b → ¬ a < b := by
    intro a b hab hlt
    have h1 : IsAntichain (· ≤ ·) {x | Quotient.mk part x = Quotient.mk part a} :=
      (hpart (Quotient.mk part a)).1
    have ha : a ∈ {x | Quotient.mk part x = Quotient.mk part a} := rfl
    have hb : b ∈ {x | Quotient.mk part x = Quotient.mk part a} :=
      Quotient.sound (part.symm hab)
    exact h1 ha hb hlt.ne hlt.le
  have hset : ∀ a, {b | Quotient.mk part b = Quotient.mk part a} = {b | part.r a b} := by
    intro a
    ext b
    exact ⟨fun h => part.symm (Quotient.exact h), fun h => Quotient.sound (part.symm h)⟩
  constructor
  · exact fun i a b ha hb => FAC2607.tri (hch i) ha hb
  · intro i j a hi hj
    by_contra hne
    exact Set.disjoint_left.1 (hdj i j hne) hi hj
  · exact fun a => part.refl a
  · exact fun a b h => part.symm h
  · exact fun a b c h1 h2 => part.trans h1 h2
  · exact hanti
  · intro a
    have := FAC2607.fac _ (hpart (Quotient.mk part a)).1
    rwa [hset a] at this
  · intro p
    have h1 := hpart (Quotient.mk part p)
    have h2 := FAC2607.cvAux {x | Quotient.mk part x = Quotient.mk part p} p rfl
      (FAC2607.fac _ h1.1) C h1.2
    rw [hset p] at h2
    exact h2
