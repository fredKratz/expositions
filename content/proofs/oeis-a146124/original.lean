import OMAStatements.S_oeis_a146124

namespace Antigravity3_oeis_a146124

open OMA.S_oeis_a146124

lemma adj_symm {n : ℕ} {p q : Fin n × Fin n} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

lemma adj_ne {n : ℕ} {p q : Fin n × Fin n} (h : Adj p q) : p ≠ q := by
  intro heq
  subst heq
  rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega

lemma adj_iff_dist {n : ℕ} (p q : Fin n × Fin n) :
    Adj p q ↔
      (p.1.val = q.1.val ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
      (p.2.val = q.2.val ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) := by
  unfold Adj
  simp only [Fin.ext_iff]

instance instDecidableAdj {n : ℕ} (p q : Fin n × Fin n) : Decidable (Adj p q) := by
  unfold Adj; infer_instance

def NoIso1 {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, ∃ q ∈ S, Adj p q

def NoIso0 {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p : Fin n × Fin n, p ∉ S → ∃ q : Fin n × Fin n, q ∉ S ∧ Adj p q

instance instDecidableNoIso1 {n : ℕ} (S : Finset (Fin n × Fin n)) : Decidable (NoIso1 S) := by
  unfold NoIso1; infer_instance

instance instDecidableNoIso0 {n : ℕ} (S : Finset (Fin n × Fin n)) : Decidable (NoIso0 S) := by
  unfold NoIso0; infer_instance

def NoIso1Set (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.powersetCard 5 (Finset.univ : Finset (Fin n × Fin n))).filter NoIso1

def HasIso0Set (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (NoIso1Set n).filter (fun S => ¬ NoIso0 S)

def Valid5 (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (NoIso1Set n).filter NoIso0

lemma filter_card_add_neg {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hu : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma list_sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), ih hl.2]

lemma testBit_eq_false_of_lt {m k : ℕ} (h : m < 2 ^ k) : m.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

lemma valid5_card_add_hasIso0 (n : ℕ) :
    (Valid5 n).card + (HasIso0Set n).card = (NoIso1Set n).card := by
  exact filter_card_add_neg (NoIso1Set n) NoIso0

lemma a_eq_valid5_card (n : ℕ) : a n = (Valid5 n).card := by
  unfold a
  let P : (Fin n → Fin n → ℕ) → Prop := fun x =>
    (∀ i j, IsSquare (x i j)) ∧ (∑ p : Fin n × Fin n, x p.1 p.2 = 5) ∧
      ∀ p : Fin n × Fin n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2
  have h01 : ∀ x : Fin n → Fin n → ℕ, P x → ∀ p : Fin n × Fin n, x p.1 p.2 = 0 ∨ x p.1 p.2 = 1 := by
    intro x hx p
    rcases hx.1 p.1 p.2 with ⟨r, hr⟩
    by_cases hr0 : r = 0
    · left; rw [hr, hr0]
    · by_cases hr1 : r = 1
      · right; rw [hr, hr1]
      · exfalso
        have hr2 : 2 ≤ r := by omega
        have hge4 : 4 ≤ x p.1 p.2 := by rw [hr]; nlinarith
        rcases hx.2.2 p with ⟨q, hadj, hxq⟩
        have hne : p ≠ q := adj_ne hadj
        have hsub : ({p, q} : Finset (Fin n × Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le : ∑ u ∈ ({p, q} : Finset (Fin n × Fin n)), x u.1 u.2 ≤
            ∑ u : Fin n × Fin n, x u.1 u.2 :=
          Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_pair hne, hxq] at hsum_le
        have := hx.2.1
        omega
  let toSet : {x : Fin n → Fin n → ℕ // P x} → {S : Finset (Fin n × Fin n) // S ∈ Valid5 n} :=
    fun ⟨x, hx⟩ =>
      ⟨Finset.univ.filter (fun p : Fin n × Fin n => x p.1 p.2 = 1), by
        have hcard : (Finset.univ.filter (fun p : Fin n × Fin n => x p.1 p.2 = 1)).card = 5 := by
          have hsum : ∑ p : Fin n × Fin n, x p.1 p.2 =
              ∑ p : Fin n × Fin n, (if x p.1 p.2 = 1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rcases h01 x hx p with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [hx.2.1] at hsum
          rw [Finset.sum_boole, Nat.cast_id] at hsum
          exact hsum.symm
        simp only [Valid5, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        refine ⟨⟨hcard, ?_⟩, ?_⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hx.2.2 p with ⟨q, hadj, hxq⟩
          exact ⟨q, by simp [hxq, hp], hadj⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hp0 : x p.1 p.2 = 0 := (h01 x hx p).resolve_right hp
          rcases hx.2.2 p with ⟨q, hadj, hxq⟩
          exact ⟨q, by simp [hxq, hp0], hadj⟩⟩
  let fromSet : {S : Finset (Fin n × Fin n) // S ∈ Valid5 n} → {x : Fin n → Fin n → ℕ // P x} :=
    fun ⟨S, hS⟩ =>
      ⟨fun i j => if (i, j) ∈ S then 1 else 0, by
        simp only [Valid5, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and] at hS
        refine ⟨?_, ?_, ?_⟩
        · intro i j
          dsimp only
          split_ifs
          · exact ⟨1, by ring⟩
          · exact ⟨0, by ring⟩
        · simp only [Finset.sum_boole, Nat.cast_id]
          have hfilt : Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S) = S := by
            ext p; simp
          rw [hfilt]
          exact hS.1.1
        · intro p
          by_cases hp : p ∈ S
          · rcases hS.1.2 p hp with ⟨q, hq, hadj⟩
            exact ⟨q, hadj, by simp [hp, hq]⟩
          · rcases hS.2 p hp with ⟨q, hq, hadj⟩
            exact ⟨q, hadj, by simp [hp, hq]⟩⟩
  have heq : {x : Fin n → Fin n → ℕ // P x} ≃ {S : Finset (Fin n × Fin n) // S ∈ Valid5 n} :=
    { toFun := toSet
      invFun := fromSet
      left_inv := by
        rintro ⟨x, hx⟩
        ext i j
        dsimp [toSet, fromSet]
        rcases h01 x hx (i, j) with h0 | h1
        · simp [h0]
        · simp [h1]
      right_inv := by
        rintro ⟨S, hS⟩
        ext p
        simp [toSet, fromSet] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

-- Bitmask helpers: (∑ i ∈ T, 2 ^ i).testBit k = decide (k ∈ T)
lemma testBit_add_two_pow_of_false {m a : ℕ} (hm : m.testBit a = false) (k : ℕ) :
    (2 ^ a + m).testBit k = (decide (k = a) || m.testBit k) := by
  have hmod_a : (m / 2 ^ a) % 2 = 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hm
    simpa [Nat.and_one_is_mod] using hm
  by_cases hka : k < a
  · have hne : k ≠ a := by omega
    simp only [hne, decide_false, Bool.false_or, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ a = 2 ^ k * 2 ^ (a - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]
    have heven : 2 ^ (a - k) % 2 = 0 := by
      have h1 : 1 ≤ a - k := by omega
      have h2 : 2 ^ (a - k) = 2 * 2 ^ (a - k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      omega
    rw [Nat.and_comm 1 _, Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have hmod_eq : (2 ^ (a - k) + m / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by omega
    rw [hmod_eq]
  · by_cases heq : k = a
    · subst heq
      simp only [decide_true, Bool.true_or, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h1 : (2 ^ k + m) / 2 ^ k = 1 + m / 2 ^ k := by
        have hmul : 2 ^ k + m = 2 ^ k * 1 + m := by ring
        rw [hmul, Nat.mul_add_div (Nat.two_pow_pos k)]
      rw [h1, Nat.and_comm 1 _, Nat.and_one_is_mod]
      have hodd : (1 + m / 2 ^ k) % 2 = 1 := by omega
      rw [hodd]; rfl
    · have hgt : a < k := by omega
      have hne : k ≠ a := heq
      simp only [hne, decide_false, Bool.false_or, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv_eq : (2 ^ a + m) / 2 ^ k = m / 2 ^ k := by
        set r := m % 2 ^ k
        have hmr : m = 2 ^ k * (m / 2 ^ k) + r := (Nat.div_add_mod m (2 ^ k)).symm
        have hr_lt : r < 2 ^ k := Nat.mod_lt m (Nat.two_pow_pos k)
        have hpow_ak : 2 ^ k = 2 ^ (k - (a + 1)) * 2 ^ (a + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hr_bit : (r / 2 ^ a) % 2 = 0 := by
          have h1 : m / 2 ^ a = 2 ^ (k - a) * (m / 2 ^ k) + r / 2 ^ a := by
            have hmr' : m = 2 ^ a * (2 ^ (k - a) * (m / 2 ^ k)) + r := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
              exact hmr
            conv_lhs => rw [hmr']
            rw [Nat.mul_add_div (Nat.two_pow_pos a)]
          have h2 : 2 ^ (k - a) = 2 * 2 ^ (k - a - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [h1, h2, mul_assoc] at hmod_a
          omega
        have hr_rem_lt : r % 2 ^ (a + 1) < 2 ^ a := by
          have h1 : r % 2 ^ (a + 1) = (r / 2 ^ a % 2) * 2 ^ a + r % 2 ^ a := by
            have h0 := Nat.div_add_mod r (2 ^ a)
            have h2 := Nat.div_add_mod (r / 2 ^ a) 2
            have h3 : r / 2 ^ (a + 1) = (r / 2 ^ a) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
            have h4 := Nat.div_add_mod r (2 ^ (a + 1))
            rw [h3, pow_succ] at h4
            have h2' := congrArg (2 ^ a * ·) h2
            rw [pow_succ]
            linarith
          rw [hr_bit] at h1
          have := Nat.mod_lt r (Nat.two_pow_pos a)
          omega
        have hsum_lt : 2 ^ a + r < 2 ^ k := by
          have hq : r / 2 ^ (a + 1) < 2 ^ (k - (a + 1)) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (a + 1)), ← hpow_ak]
            exact hr_lt
          have hdecomp := Nat.div_add_mod r (2 ^ (a + 1))
          have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
          nlinarith
        have hsum_eq : 2 ^ a + m = 2 ^ k * (m / 2 ^ k) + (2 ^ a + r) := by linarith
        rw [hsum_eq, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hsum_lt, add_zero]
      rw [hdiv_eq]

lemma testBit_sum_two_pow (T : Finset ℕ) (k : ℕ) :
    (∑ i ∈ T, 2 ^ i).testBit k = decide (k ∈ T) := by
  induction T using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have hfa : (∑ i ∈ s, 2 ^ i).testBit a = false := by rw [ih a]; simp [has]
    rw [testBit_add_two_pow_of_false hfa, ih k]
    simp [Finset.mem_insert]

-- Small cases: a 2 = 0 and a 3 = 32
lemma a_two : a 2 = 0 := by
  rw [a_eq_valid5_card]
  have hemp : Valid5 2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    simp only [Valid5, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hle := Finset.card_le_card hS.1.1.1
    simp at hle
    omega
  rw [hemp, Finset.card_empty]

def isValidMask3 (m : ℕ) : Bool :=
  let pop := ((List.range 9).filter (fun i => m.testBit i)).length
  pop == 5 &&
  (List.range 9).all (fun i =>
    let r := i / 3
    let c := i % 3
    let b := m.testBit i
    (r > 0 && m.testBit (i - 3) == b) ||
    (r < 2 && m.testBit (i + 3) == b) ||
    (c > 0 && m.testBit (i - 1) == b) ||
    (c < 2 && m.testBit (i + 1) == b))

def countValid3Tree (lo : ℕ) : ℕ → ℕ
  | 0 => if isValidMask3 lo then 1 else 0
  | d + 1 => countValid3Tree lo d + countValid3Tree (lo + 2 ^ d) d

lemma countValid3Tree_eq (lo d : ℕ) :
    countValid3Tree lo d = ((Finset.Ico lo (lo + 2 ^ d)).filter (fun m => isValidMask3 m = true)).card := by
  induction d generalizing lo with
  | zero =>
    simp only [countValid3Tree, pow_zero]
    have hIco : Finset.Ico lo (lo + 1) = {lo} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hIco]
    by_cases h : isValidMask3 lo = true <;> simp [h, Finset.filter_singleton]
  | succ d ih =>
    simp only [countValid3Tree]
    rw [ih lo, ih (lo + 2 ^ d)]
    have hsplit : Finset.Ico lo (lo + 2 ^ (d + 1)) =
        Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union, pow_succ]
      omega
    have hdisj : Disjoint
        ((Finset.Ico lo (lo + 2 ^ d)).filter (fun m => isValidMask3 m = true))
        ((Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).filter (fun m => isValidMask3 m = true)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

lemma card_validMask3 : ((Finset.range 512).filter (fun m => isValidMask3 m = true)).card = 32 := by
  have h1 : Finset.range 512 = Finset.Ico 0 (0 + 2 ^ 9) := by
    ext x; simp only [Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1, ← countValid3Tree_eq 0 9]
  decide

lemma a_three : a 3 = 32 := by
  rw [a_eq_valid5_card, ← card_validMask3]
  let idx : Fin 3 × Fin 3 → ℕ := fun p => 3 * p.1.val + p.2.val
  have hidx_inj : Function.Injective idx := by
    intro p q h
    dsimp [idx] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let mask3 : Finset (Fin 3 × Fin 3) → ℕ := fun S => ∑ p ∈ S, 2 ^ idx p
  have htb : ∀ (S : Finset (Fin 3 × Fin 3)) (k : ℕ),
      (mask3 S).testBit k = decide (k ∈ S.image idx) := by
    intro S k
    dsimp [mask3]
    rw [← Finset.sum_image (fun p _ q _ h => hidx_inj h)]
    exact testBit_sum_two_pow (S.image idx) k
  have htb_p : ∀ (S : Finset (Fin 3 × Fin 3)) (p : Fin 3 × Fin 3),
      (mask3 S).testBit (idx p) = decide (p ∈ S) := by
    intro S p
    rw [htb]
    simp [hidx_inj.eq_iff]
  have hmask_lt : ∀ S : Finset (Fin 3 × Fin 3), mask3 S < 512 := by
    intro S
    have h1 : mask3 S ≤ ∑ i ∈ Finset.range 9, 2 ^ i := by
      dsimp [mask3]
      rw [← Finset.sum_image (fun p _ q _ h => hidx_inj h)]
      refine Finset.sum_le_sum_of_subset ?_
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨p, _, rfl⟩
      rw [Finset.mem_range]
      dsimp [idx]; omega
    have h2 : ∑ i ∈ Finset.range 9, 2 ^ i = 511 := by decide
    omega
  refine Finset.card_bij (fun S _ => mask3 S) ?_ ?_ ?_
  · intro S hS
    simp only [Valid5, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hS
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hmask_lt S, ?_⟩
    unfold isValidMask3
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    constructor
    · have h2 : ((List.range 9).filter (fun i => (mask3 S).testBit i)).toFinset = S.image idx := by
        ext k
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, htb, decide_eq_true_eq]
        constructor
        · exact fun h => h.2
        · intro hk
          rcases Finset.mem_image.mp hk with ⟨p, _, rfl⟩
          exact ⟨by dsimp [idx]; omega, hk⟩
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), h2,
        Finset.card_image_of_injective S hidx_inj, hS.1.1]
    · intro i hi
      let p : Fin 3 × Fin 3 := (⟨i / 3, by omega⟩, ⟨i % 3, by omega⟩)
      have hip : idx p = i := by dsimp [idx, p]; omega
      have hnbr : ∃ q : Fin 3 × Fin 3, Adj p q ∧ (decide (q ∈ S) = decide (p ∈ S)) := by
        by_cases hp : p ∈ S
        · rcases hS.1.2 p hp with ⟨q, hq, hadj⟩
          exact ⟨q, hadj, by simp [hp, hq]⟩
        · rcases hS.2 p hp with ⟨q, hq, hadj⟩
          exact ⟨q, hadj, by simp [hp, hq]⟩
      rcases hnbr with ⟨q, hadj, hsame⟩
      rw [adj_iff_dist] at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      rw [← hip, htb_p]
      have hq_tb : (mask3 S).testBit (idx q) = decide (p ∈ S) := by rw [htb_p, hsame]
      rcases hadj with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
      · right; refine ⟨by dsimp [p] at hc; omega, ?_⟩
        have : idx q = idx p + 1 := by dsimp [idx] at hr hc ⊢; omega
        rw [← this, hq_tb]
      · left; right; refine ⟨by dsimp [p] at hc; omega, ?_⟩
        have : idx q = idx p - 1 := by dsimp [idx] at hr hc ⊢; omega
        rw [← this, hq_tb]
      · left; left; right; refine ⟨by dsimp [p] at hr; omega, ?_⟩
        have : idx q = idx p + 3 := by dsimp [idx] at hr hc ⊢; omega
        rw [← this, hq_tb]
      · left; left; left; refine ⟨by dsimp [p] at hr; omega, ?_⟩
        have : idx q = idx p - 3 := by dsimp [idx] at hr hc ⊢; omega
        rw [← this, hq_tb]
  · intro S₁ _ S₂ _ heq
    ext p
    have h1 := congrArg (fun m => m.testBit (idx p)) heq
    rw [htb_p, htb_p] at h1
    simpa using h1
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    let S : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun p => m.testBit (idx p) = true)
    have hSm : mask3 S = m := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [htb]
      by_cases hk : k < 9
      · let p : Fin 3 × Fin 3 := (⟨k / 3, by omega⟩, ⟨k % 3, by omega⟩)
        have hkp : idx p = k := by dsimp [idx, p]; omega
        rw [← hkp]
        have hmem : (idx p ∈ S.image idx) ↔ p ∈ S := ⟨fun h => by
          rcases Finset.mem_image.mp h with ⟨q, hq, hqe⟩
          rwa [hidx_inj hqe] at hq, fun h => Finset.mem_image_of_mem idx h⟩
        have hdec : decide (idx p ∈ S.image idx) = decide (p ∈ S) := by simp [hmem]
        rw [hdec]; simp [S]
      · have hmf : m.testBit k = false := testBit_eq_false_of_lt (lt_of_lt_of_le hm.1
          (by change 2 ^ 9 ≤ 2 ^ k; exact Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hmf]
        simp only [decide_eq_false_iff_not, Finset.mem_image, not_exists, not_and]
        intro p _ hpk
        dsimp [idx] at hpk; omega
    refine ⟨S, ?_, hSm⟩
    have hm2 := hm.2
    unfold isValidMask3 at hm2
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hm2
    simp only [Valid5, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    have hcard : S.card = 5 := by
      have h1 : S.image idx = ((List.range 9).filter (fun i => m.testBit i)).toFinset := by
        ext k
        simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨p, hp, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨by dsimp [idx]; omega, hp⟩
        · rintro ⟨hk, htbk⟩
          refine ⟨(⟨k / 3, by omega⟩, ⟨k % 3, by omega⟩), ?_, by dsimp [idx]; omega⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have : idx (⟨k / 3, by omega⟩, ⟨k % 3, by omega⟩) = k := by dsimp [idx]; omega
          rwa [this]
      rw [← Finset.card_image_of_injective S hidx_inj, h1,
        List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      exact hm2.1
    have hstep : ∀ p : Fin 3 × Fin 3, ∃ q : Fin 3 × Fin 3, Adj p q ∧ (q ∈ S ↔ p ∈ S) := by
      intro p
      have hall := hm2.2 (idx p) (by dsimp [idx]; omega)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
      have hr : idx p / 3 = p.1.val := by dsimp [idx]; omega
      have hc : idx p % 3 = p.2.val := by dsimp [idx]; omega
      rw [hr, hc] at hall
      rcases hall with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), ?_, ?_⟩
        · rw [adj_iff_dist]; right; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
        · have : idx (⟨p.1.val - 1, by omega⟩, p.2) = idx p - 3 := by dsimp [idx]; omega
          simp [S, this, h2]
      · refine ⟨(⟨p.1.val + 1, by omega⟩, p.2), ?_, ?_⟩
        · rw [adj_iff_dist]; right; exact ⟨rfl, Or.inl rfl⟩
        · have : idx (⟨p.1.val + 1, by omega⟩, p.2) = idx p + 3 := by dsimp [idx]; omega
          simp [S, this, h2]
      · refine ⟨(p.1, ⟨p.2.val - 1, by omega⟩), ?_, ?_⟩
        · rw [adj_iff_dist]; left; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
        · have : idx (p.1, ⟨p.2.val - 1, by omega⟩) = idx p - 1 := by dsimp [idx]; omega
          simp [S, this, h2]
      · refine ⟨(p.1, ⟨p.2.val + 1, by omega⟩), ?_, ?_⟩
        · rw [adj_iff_dist]; left; exact ⟨rfl, Or.inl rfl⟩
        · have : idx (p.1, ⟨p.2.val + 1, by omega⟩) = idx p + 1 := by dsimp [idx]; omega
          simp [S, this, h2]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · intro p hp
      rcases hstep p with ⟨q, hadj, hiff⟩
      exact ⟨q, hiff.mpr hp, hadj⟩
    · intro p hp
      rcases hstep p with ⟨q, hadj, hiff⟩
      exact ⟨q, fun hq => hp (hiff.mp hq), hadj⟩

-- =========================================================================
-- Part 3: Dominoes and Trominoes in Fin n × Fin n
-- =========================================================================

def IsDomino {n : ℕ} (D : Finset (Fin n × Fin n)) : Prop :=
  D.card = 2 ∧ ∃ p ∈ D, ∃ q ∈ D, Adj p q

def IsTromino {n : ℕ} (T : Finset (Fin n × Fin n)) : Prop :=
  T.card = 3 ∧ ∃ c ∈ T, ∀ p ∈ T, p = c ∨ Adj c p

instance {n : ℕ} (D : Finset (Fin n × Fin n)) : Decidable (IsDomino D) := by
  unfold IsDomino; infer_instance

instance {n : ℕ} (T : Finset (Fin n × Fin n)) : Decidable (IsTromino T) := by
  unfold IsTromino; infer_instance

def DomSet (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.powersetCard 2 (Finset.univ : Finset (Fin n × Fin n))).filter IsDomino

def TromSet (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (Finset.powersetCard 3 (Finset.univ : Finset (Fin n × Fin n))).filter IsTromino

def hDom {n : ℕ} (r : Fin n) (c : Fin (n - 1)) (hn : 1 ≤ n) : Finset (Fin n × Fin n) :=
  {(r, ⟨c.val, by omega⟩), (r, ⟨c.val + 1, by omega⟩)}

def vDom {n : ℕ} (r : Fin (n - 1)) (c : Fin n) (hn : 1 ≤ n) : Finset (Fin n × Fin n) :=
  {(⟨r.val, by omega⟩, c), (⟨r.val + 1, by omega⟩, c)}

lemma domSet_card {n : ℕ} (hn : 1 ≤ n) : (DomSet n).card = 2 * n * (n - 1) := by
  let H : Finset (Finset (Fin n × Fin n)) :=
    (Finset.univ : Finset (Fin n × Fin (n - 1))).image (fun x => hDom x.1 x.2 hn)
  let V : Finset (Finset (Fin n × Fin n)) :=
    (Finset.univ : Finset (Fin (n - 1) × Fin n)).image (fun x => vDom x.1 x.2 hn)
  have hdisj : Disjoint H V := by
    rw [Finset.disjoint_left]
    intro D hH hV
    rcases Finset.mem_image.mp hH with ⟨⟨r1, c1⟩, _, rfl⟩
    rcases Finset.mem_image.mp hV with ⟨⟨r2, c2⟩, _, heq⟩
    dsimp only at heq
    have hm1 : (⟨r2.val, by omega⟩, c2) ∈ hDom r1 c1 hn := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hm2 : (⟨r2.val + 1, by omega⟩, c2) ∈ hDom r1 c1 hn := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [hDom, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hm1 hm2
    omega
  have hHcard : H.card = n * (n - 1) := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro ⟨r1, c1⟩ ⟨r2, c2⟩ heq
      dsimp only at heq
      have hm1 : (r1, ⟨c1.val, by omega⟩) ∈ hDom r2 c2 hn := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hm2 : (r1, ⟨c1.val + 1, by omega⟩) ∈ hDom r2 c2 hn := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [hDom, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hm1 hm2
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have hVcard : V.card = (n - 1) * n := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro ⟨r1, c1⟩ ⟨r2, c2⟩ heq
      dsimp only at heq
      have hm1 : (⟨r1.val, by omega⟩, c1) ∈ vDom r2 c2 hn := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hm2 : (⟨r1.val + 1, by omega⟩, c1) ∈ vDom r2 c2 hn := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [vDom, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hm1 hm2
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have heq : DomSet n = H ∪ V := by
    ext D
    simp only [DomSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨_, hcard, p, hp, q, hq, hadj⟩
      have hne : p ≠ q := adj_ne hadj
      have hD : D = {p, q} := by
        have hsub : ({p, q} : Finset _) ⊆ D := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard])).symm
      rw [hD]
      rw [adj_iff_dist] at hadj
      rcases hadj with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
      · left
        refine Finset.mem_image.mpr ⟨(p.1, ⟨p.2.val, by omega⟩), Finset.mem_univ _, ?_⟩
        ext x; simp only [hDom, Finset.mem_insert, Finset.mem_singleton]
        have hp' : (p.1, (⟨p.2.val, by omega⟩ : Fin n)) = p := Prod.ext rfl (Fin.ext rfl)
        have hq' : (p.1, (⟨p.2.val + 1, by omega⟩ : Fin n)) = q := Prod.ext (Fin.ext hr) (Fin.ext hc)
        rw [hp', hq']
      · left
        refine Finset.mem_image.mpr ⟨(q.1, ⟨q.2.val, by omega⟩), Finset.mem_univ _, ?_⟩
        ext x; simp only [hDom, Finset.mem_insert, Finset.mem_singleton]
        have hq' : (q.1, (⟨q.2.val, by omega⟩ : Fin n)) = q := Prod.ext rfl (Fin.ext rfl)
        have hp' : (q.1, (⟨q.2.val + 1, by omega⟩ : Fin n)) = p := Prod.ext (Fin.ext hr.symm) (Fin.ext hc)
        rw [hq', hp', or_comm]
      · right
        refine Finset.mem_image.mpr ⟨(⟨p.1.val, by omega⟩, p.2), Finset.mem_univ _, ?_⟩
        ext x; simp only [vDom, Finset.mem_insert, Finset.mem_singleton]
        have hp' : ((⟨p.1.val, by omega⟩ : Fin n), p.2) = p := Prod.ext (Fin.ext rfl) rfl
        have hq' : ((⟨p.1.val + 1, by omega⟩ : Fin n), p.2) = q := Prod.ext (Fin.ext hr) (Fin.ext hc)
        rw [hp', hq']
      · right
        refine Finset.mem_image.mpr ⟨(⟨q.1.val, by omega⟩, q.2), Finset.mem_univ _, ?_⟩
        ext x; simp only [vDom, Finset.mem_insert, Finset.mem_singleton]
        have hq' : ((⟨q.1.val, by omega⟩ : Fin n), q.2) = q := Prod.ext (Fin.ext rfl) rfl
        have hp' : ((⟨q.1.val + 1, by omega⟩ : Fin n), q.2) = p := Prod.ext (Fin.ext hr) (Fin.ext hc.symm)
        rw [hq', hp', or_comm]
    · rintro (hH | hV)
      · rcases Finset.mem_image.mp hH with ⟨⟨r, c⟩, _, rfl⟩
        have hne : (r, (⟨c.val, by omega⟩ : Fin n)) ≠ (r, ⟨c.val + 1, by omega⟩) := by
          intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega
        have hcard : (hDom r c hn).card = 2 := Finset.card_pair hne
        exact ⟨hcard, hcard, _, Finset.mem_insert_self _ _, _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · rcases Finset.mem_image.mp hV with ⟨⟨r, c⟩, _, rfl⟩
        have hne : ((⟨r.val, by omega⟩ : Fin n), c) ≠ (⟨r.val + 1, by omega⟩, c) := by
          intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega
        have hcard : (vDom r c hn).card = 2 := Finset.card_pair hne
        exact ⟨hcard, hcard, _, Finset.mem_insert_self _ _, _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Or.inr ⟨rfl, Or.inl rfl⟩⟩
  rw [heq, Finset.card_union_of_disjoint hdisj, hHcard, hVcard]
  ring

-- Tromino center is unique!
lemma tromino_unique_center {n : ℕ} {T : Finset (Fin n × Fin n)} (hT : IsTromino T)
    {c₁ c₂ : Fin n × Fin n} (hc₁ : c₁ ∈ T) (h1 : ∀ p ∈ T, p = c₁ ∨ Adj c₁ p)
    (hc₂ : c₂ ∈ T) (h2 : ∀ p ∈ T, p = c₂ ∨ Adj c₂ p) : c₁ = c₂ := by
  by_contra hne
  have h12 : Adj c₁ c₂ := (h1 c₂ hc₂).resolve_left (Ne.symm hne)
  have hex : ∃ w ∈ T, w ≠ c₁ ∧ w ≠ c₂ := by
    have hlt : ({c₁, c₂} : Finset _).card < T.card := by rw [Finset.card_pair hne, hT.1]; omega
    have hsub : ({c₁, c₂} : Finset _) ⊆ T := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, hwT, hwnot⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
    exact ⟨w, hwT, hwnot.1, hwnot.2⟩
  rcases hex with ⟨w, hwT, hw1, hw2⟩
  have ha1 : Adj c₁ w := (h1 w hwT).resolve_left hw1
  have ha2 : Adj c₂ w := (h2 w hwT).resolve_left hw2
  -- Triangle-free grid: chessboard parity!
  have hpar : ∀ u v : Fin n × Fin n, Adj u v → (u.1.val + u.2.val) % 2 ≠ (v.1.val + v.2.val) % 2 := by
    intro u v h
    rw [adj_iff_dist] at h
    rcases h with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩ <;> omega
  have p12 := hpar c₁ c₂ h12
  have p1w := hpar c₁ w ha1
  have p2w := hpar c₂ w ha2
  omega

lemma tromSet_card {n : ℕ} (hn : 2 ≤ n) :
    (TromSet n).card = 2 * n * (n - 2) + 4 * (n - 1) * (n - 1) := by
  -- Every tromino has a unique center c and 2 neighbors of c:
  -- so (TromSet n).card = ∑ c : Fin n × Fin n, ((nbrs c).card.choose 2)
  let nbrs : Fin n × Fin n → Finset (Fin n × Fin n) :=
    fun c => Finset.univ.filter (Adj c)
  have hcard_bij : (TromSet n).card =
      ∑ c : Fin n × Fin n, (Finset.powersetCard 2 (nbrs c)).card := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun x _ => insert x.1 x.2) ?_ ?_ ?_
    · rintro ⟨c, U⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hx
      have hcnot : c ∉ U := fun h => adj_ne ((Finset.mem_filter.mp (hx.1 h)).2) rfl
      have hcard : (insert c U).card = 3 := by rw [Finset.card_insert_of_notMem hcnot, hx.2]
      simp only [TromSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨hcard, hcard, c, Finset.mem_insert_self _ _, ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpU
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_filter.mp (hx.1 hpU)).2
    · rintro ⟨c₁, U₁⟩ hx₁ ⟨c₂, U₂⟩ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hx₁ hx₂
      have hc₁not : c₁ ∉ U₁ := fun h => adj_ne ((Finset.mem_filter.mp (hx₁.1 h)).2) rfl
      have hc₂not : c₂ ∉ U₂ := fun h => adj_ne ((Finset.mem_filter.mp (hx₂.1 h)).2) rfl
      have hT : IsTromino (insert c₁ U₁) := by
        refine ⟨by rw [Finset.card_insert_of_notMem hc₁not, hx₁.2], c₁, Finset.mem_insert_self _ _, ?_⟩
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpU
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_filter.mp (hx₁.1 hpU)).2
      have h2 : ∀ p ∈ insert c₁ U₁, p = c₂ ∨ Adj c₂ p := by
        intro p hp
        rw [heq] at hp
        rcases Finset.mem_insert.mp hp with rfl | hpU
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_filter.mp (hx₂.1 hpU)).2
      have hc12 : c₁ = c₂ := tromino_unique_center hT (Finset.mem_insert_self _ _)
        (fun p hp => by rcases Finset.mem_insert.mp hp with rfl | hpU; exact Or.inl rfl; exact Or.inr (Finset.mem_filter.mp (hx₁.1 hpU)).2)
        (by rw [heq]; exact Finset.mem_insert_self _ _) h2
      subst hc12
      have hU : U₁ = U₂ := by
        ext p
        have := congrArg (fun S => p ∈ S) heq
        simp only [Finset.mem_insert] at this
        by_cases hpc : p = c₁
        · subst hpc; simp [hc₁not, hc₂not]
        · simpa [hpc] using this
      subst hU; rfl
    · intro T hT
      simp only [TromSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      rcases hT.2.2 with ⟨c, hcT, hcadj⟩
      refine ⟨⟨c, T.erase c⟩, ?_, Finset.insert_erase hcT⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨?_, by rw [Finset.card_erase_of_mem hcT, hT.1]⟩
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hne, hpT⟩
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hcadj p hpT).resolve_left hne
  rw [hcard_bij]
  have hdeg : ∀ c : Fin n × Fin n,
      (nbrs c).card =
        (if 0 < c.1.val then 1 else 0) + (if c.1.val + 1 < n then 1 else 0) +
        (if 0 < c.2.val then 1 else 0) + (if c.2.val + 1 < n then 1 else 0) := by
    intro ⟨r, c⟩
    let up : Finset (Fin n × Fin n) := if h : 0 < r.val then {(⟨r.val - 1, by omega⟩, c)} else ∅
    let dn : Finset (Fin n × Fin n) := if h : r.val + 1 < n then {(⟨r.val + 1, h⟩, c)} else ∅
    let lf : Finset (Fin n × Fin n) := if h : 0 < c.val then {(r, ⟨c.val - 1, by omega⟩)} else ∅
    let rt : Finset (Fin n × Fin n) := if h : c.val + 1 < n then {(r, ⟨c.val + 1, h⟩)} else ∅
    have hunion : nbrs (r, c) = up ∪ dn ∪ lf ∪ rt := by
      ext ⟨r', c'⟩
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and, adj_iff_dist,
        Finset.mem_union, up, dn, lf, rt]
      split_ifs <;> simp only [Finset.mem_singleton, Finset.notMem_empty, Prod.mk.injEq, Fin.ext_iff] <;>
        constructor <;> intro h <;> (try rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) <;>
        (try rcases h with ((h | h) | h) | h) <;>
        (try rcases h with ⟨h1, h2⟩) <;> omega
    have hd1 : Disjoint up dn := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [up, dn] at hx1 hx2
      split_ifs at hx1 hx2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hx1 hx2
      subst hx1; have := congrArg (fun p => p.1.val) hx2; dsimp at this; omega
    have hd2 : Disjoint (up ∪ dn) lf := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_union, up, dn, lf] at hx1 hx2
      split_ifs at hx1 hx2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at hx1 hx2
      all_goals (try rcases hx1 with rfl | rfl)
      all_goals have := congrArg (fun p => p.2.val) hx2; dsimp at this; omega
    have hd3 : Disjoint (up ∪ dn ∪ lf) rt := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_union, up, dn, lf, rt] at hx1 hx2
      split_ifs at hx1 hx2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at hx1 hx2
      all_goals (try rcases hx1 with (rfl | rfl) | rfl)
      all_goals have := congrArg (fun p => p.2.val) hx2; dsimp at this; omega
    rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
    simp only [up, dn, lf, rt]
    split_ifs <;> simp
  have hch : ∀ c : Fin n × Fin n,
      ((Finset.powersetCard 2 (nbrs c)).card : ℤ) =
        (if 0 < c.1.val ∧ c.1.val + 1 < n then 1 else 0) +
        (if 0 < c.2.val ∧ c.2.val + 1 < n then 1 else 0) +
        (if 0 < c.1.val ∧ 0 < c.2.val then 1 else 0) +
        (if 0 < c.1.val ∧ c.2.val + 1 < n then 1 else 0) +
        (if c.1.val + 1 < n ∧ 0 < c.2.val then 1 else 0) +
        (if c.1.val + 1 < n ∧ c.2.val + 1 < n then 1 else 0) := by
    intro c
    rw [Finset.card_powersetCard, hdeg c]
    set a := (if 0 < c.1.val then 1 else 0)
    set b := (if c.1.val + 1 < n then 1 else 0)
    set d := (if 0 < c.2.val then 1 else 0)
    set e := (if c.2.val + 1 < n then 1 else 0)
    by_cases h1 : 0 < c.1.val <;> by_cases h2 : c.1.val + 1 < n <;>
      by_cases h3 : 0 < c.2.val <;> by_cases h4 : c.2.val + 1 < n <;>
      (simp [a, b, d, e, h1, h2, h3, h4]; try decide)
  have hsum_z : (∑ c : Fin n × Fin n, ((Finset.powersetCard 2 (nbrs c)).card : ℤ)) =
      2 * (n : ℤ) * ((n : ℤ) - 2) + 4 * ((n : ℤ) - 1) * ((n : ℤ) - 1) := by
    simp_rw [hch, Finset.sum_add_distrib]
    have s_mid : (∑ i : Fin n, (if 0 < i.val ∧ i.val + 1 < n then (1 : ℤ) else 0)) = (n : ℤ) - 2 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n)).card = n - 2 := by
        rw [← Finset.card_range (n - 2)]
        refine Finset.card_bij (fun (i : Fin n) _ => i.val - 1) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_range]; omega
        · intro i hi j hj heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨⟨k + 1, by omega⟩, by simp; omega, rfl⟩
      rw [hcard]
      omega
    have s_gt0 : (∑ i : Fin n, (if 0 < i.val then (1 : ℤ) else 0)) = (n : ℤ) - 1 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin n => 0 < i.val)).card = n - 1 := by
        have : Finset.univ.filter (fun i : Fin n => 0 < i.val) = Finset.univ.erase ⟨0, by omega⟩ := by
          ext i; simp [Fin.ext_iff]; omega
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
      rw [hcard]; omega
    have s_lt : (∑ i : Fin n, (if i.val + 1 < n then (1 : ℤ) else 0)) = (n : ℤ) - 1 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin n => i.val + 1 < n)).card = n - 1 := by
        have : Finset.univ.filter (fun i : Fin n => i.val + 1 < n) = Finset.univ.erase ⟨n - 1, by omega⟩ := by
          ext i; simp [Fin.ext_iff]; omega
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
      rw [hcard]; omega
    have prod_sum : ∀ (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q],
        (∑ c : Fin n × Fin n, (if P c.1 ∧ Q c.2 then (1 : ℤ) else 0)) =
        (∑ i : Fin n, (if P i then (1 : ℤ) else 0)) * (∑ j : Fin n, (if Q j then (1 : ℤ) else 0)) := by
      intro P Q _ _
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hP : P i <;> by_cases hQ : Q j <;> simp [hP, hQ]
    have t1 : (∑ c : Fin n × Fin n, (if 0 < c.1.val ∧ c.1.val + 1 < n then (1 : ℤ) else 0)) =
        (n : ℤ) * ((n : ℤ) - 2) := by
      rw [Fintype.sum_prod_type]
      trans ∑ i : Fin n, (n : ℤ) * (if 0 < i.val ∧ i.val + 1 < n then (1 : ℤ) else 0)
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : 0 < i.val ∧ i.val + 1 < n <;> simp [h]
      · rw [← Finset.mul_sum, s_mid]
    have t2 : (∑ c : Fin n × Fin n, (if 0 < c.2.val ∧ c.2.val + 1 < n then (1 : ℤ) else 0)) =
        (n : ℤ) * ((n : ℤ) - 2) := by
      rw [Fintype.sum_prod_type]
      simp only [s_mid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [t1, t2,
      prod_sum (fun i => 0 < i.val) (fun j => 0 < j.val),
      prod_sum (fun i => 0 < i.val) (fun j => j.val + 1 < n),
      prod_sum (fun i => i.val + 1 < n) (fun j => 0 < j.val),
      prod_sum (fun i => i.val + 1 < n) (fun j => j.val + 1 < n),
      s_gt0, s_lt]
    ring
  have hcast : ((∑ c : Fin n × Fin n, (Finset.powersetCard 2 (nbrs c)).card : ℕ) : ℤ) =
      ((2 * n * (n - 2) + 4 * (n - 1) * (n - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum, hsum_z]
    have h1 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := Nat.cast_sub hn
    have h2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
    push_cast [h1, h2]
    ring
  exact Int.ofNat.inj hcast

-- =========================================================================
-- Part 4: Decomposition of NoIso1Set into NonAdjSplit and Conn5 via `ball`
-- =========================================================================

def NonAdj {n : ℕ} (D T : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ D, ∀ q ∈ T, p ≠ q ∧ ¬ Adj p q

instance {n : ℕ} (D T : Finset (Fin n × Fin n)) : Decidable (NonAdj D T) := by
  unfold NonAdj; infer_instance

def NonAdjPairs (n : ℕ) : Finset (Finset (Fin n × Fin n) × Finset (Fin n × Fin n)) :=
  (DomSet n ×ˢ TromSet n).filter (fun x => NonAdj x.1 x.2)

def TouchingDT (n : ℕ) : Finset (Finset (Fin n × Fin n) × Finset (Fin n × Fin n)) :=
  (DomSet n ×ˢ TromSet n).filter (fun x => ¬ NonAdj x.1 x.2)

def NonAdjSplit (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (NonAdjPairs n).image (fun x => x.1 ∪ x.2)

def Conn5 (n : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  (NoIso1Set n).filter (fun S => S ∉ NonAdjSplit n)

lemma nonAdjPairs_add_touchingDT (n : ℕ) :
    (NonAdjPairs n).card + (TouchingDT n).card = (DomSet n).card * (TromSet n).card := by
  rw [← Finset.card_product]
  exact filter_card_add_neg (DomSet n ×ˢ TromSet n) (fun x => NonAdj x.1 x.2)

lemma nonAdjSplit_subset_noIso1 (n : ℕ) : NonAdjSplit n ⊆ NoIso1Set n := by
  intro S hS
  rcases Finset.mem_image.mp hS with ⟨⟨D, T⟩, hDT, rfl⟩
  simp only [NonAdjPairs, DomSet, TromSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powersetCard, Finset.subset_univ, true_and] at hDT
  rcases hDT with ⟨⟨⟨hDc, hD⟩, ⟨hTc, hT⟩⟩, hna⟩
  have hdisj : Disjoint D T := by
    rw [Finset.disjoint_left]
    intro p hpD hpT
    exact (hna p hpD p hpT).1 rfl
  simp only [NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨by rw [Finset.card_union_of_disjoint hdisj, hDc, hTc], ?_⟩
  intro p hp
  rcases Finset.mem_union.mp hp with hpD | hpT
  · rcases hD.2 with ⟨u, hu, v, hv, huv⟩
    have hDuv : D = {u, v} := by
      have hsub : ({u, v} : Finset _) ⊆ D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (adj_ne huv), hDc])).symm
    rw [hDuv, Finset.mem_insert, Finset.mem_singleton] at hpD
    rcases hpD with hpu | hpv
    · rw [hpu]; exact ⟨v, Finset.mem_union_left _ hv, huv⟩
    · rw [hpv]; exact ⟨u, Finset.mem_union_left _ hu, adj_symm huv⟩
  · rcases hT.2 with ⟨c, hc, hcadj⟩
    by_cases hpc : p = c
    · rw [hpc]
      have hex : ∃ w ∈ T, w ≠ c := by
        have hlt : ({c} : Finset _).card < T.card := by simp [hTc]
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, hwT, hwn⟩
        exact ⟨w, hwT, by simpa using hwn⟩
      rcases hex with ⟨w, hwT, hwne⟩
      exact ⟨w, Finset.mem_union_right _ hwT, (hcadj w hwT).resolve_left hwne⟩
    · exact ⟨c, Finset.mem_union_right _ hc, adj_symm ((hcadj p hpT).resolve_left hpc)⟩

lemma nonAdjSplit_card (n : ℕ) : (NonAdjSplit n).card = (NonAdjPairs n).card := by
  refine Finset.card_image_of_injOn ?_
  rintro ⟨D₁, T₁⟩ h₁ ⟨D₂, T₂⟩ h₂ heq
  have hchar : ∀ (D T : Finset (Fin n × Fin n)), (D, T) ∈ NonAdjPairs n →
      D = (D ∪ T).filter (fun p => ((D ∪ T).filter (Adj p)).card = 1 ∧
        ∀ q ∈ D ∪ T, Adj p q → ((D ∪ T).filter (Adj q)).card = 1) := by
    intro D T hDT
    simp only [NonAdjPairs, DomSet, TromSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_powersetCard, Finset.subset_univ, true_and] at hDT
    rcases hDT with ⟨⟨⟨hDc, hD⟩, ⟨hTc, hT⟩⟩, hna⟩
    rcases hD.2 with ⟨u, hu, v, hv, huv⟩
    have hDuv : D = {u, v} := by
      have hsub : ({u, v} : Finset _) ⊆ D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (adj_ne huv), hDc])).symm
    rcases hT.2 with ⟨c, hc, hcadj⟩
    have hdegD : ∀ x ∈ D, ((D ∪ T).filter (Adj x)).card = 1 := by
      intro x hx
      rw [hDuv, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu | hxv
      · rw [hxu]
        have : (D ∪ T).filter (Adj u) = {v} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hyD | hyT, huy⟩
            · rw [hDuv, Finset.mem_insert, Finset.mem_singleton] at hyD
              rcases hyD with hyu | hyv
              · rw [hyu] at huy; exact absurd huy (fun h => adj_ne h rfl)
              · exact hyv
            · exact absurd huy (hna u hu y hyT).2
          · rintro rfl; exact ⟨Or.inl hv, huv⟩
        rw [this, Finset.card_singleton]
      · rw [hxv]
        have : (D ∪ T).filter (Adj v) = {u} := by
          ext y; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hyD | hyT, hvy⟩
            · rw [hDuv, Finset.mem_insert, Finset.mem_singleton] at hyD
              rcases hyD with hyu | hyv
              · exact hyu
              · rw [hyv] at hvy; exact absurd hvy (fun h => adj_ne h rfl)
            · exact absurd hvy (hna v hv y hyT).2
          · rintro rfl; exact ⟨Or.inl hu, adj_symm huv⟩
        rw [this, Finset.card_singleton]
    have hdegC : ((D ∪ T).filter (Adj c)).card = 2 := by
      have : (D ∪ T).filter (Adj c) = T.erase c := by
        ext y; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨hyD | hyT, hcy⟩
          · exact absurd (adj_symm hcy) (hna y hyD c hc).2
          · exact ⟨(adj_ne hcy).symm, hyT⟩
        · rintro ⟨hne, hyT⟩
          exact ⟨Or.inr hyT, (hcadj y hyT).resolve_left hne⟩
      rw [this, Finset.card_erase_of_mem hc, hTc]
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hpD
      refine ⟨Or.inl hpD, hdegD p hpD, fun q hq hpq => ?_⟩
      rcases hq with hqD | hqT
      · exact hdegD q hqD
      · exact absurd hpq (hna p hpD q hqT).2
    · rintro ⟨hpD | hpT, hdegp, hcond⟩
      · exact hpD
      · exfalso
        by_cases hpc : p = c
        · subst hpc; omega
        · have := hcond c (Or.inr hc) (adj_symm ((hcadj p hpT).resolve_left hpc))
          omega
  have hD : D₁ = D₂ := by
    rw [hchar D₁ T₁ h₁, hchar D₂ T₂ h₂]
    dsimp at heq
    rw [heq]
  have hdisj1 : Disjoint D₁ T₁ := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact ((Finset.mem_filter.mp h₁).2 p hp1 p hp2).1 rfl
  have hdisj2 : Disjoint D₂ T₂ := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact ((Finset.mem_filter.mp h₂).2 p hp1 p hp2).1 rfl
  have hT : T₁ = T₂ := by
    have h1' : (D₁ ∪ T₁) \ D₁ = T₁ := Finset.union_sdiff_cancel_left hdisj1
    have h2' : (D₂ ∪ T₂) \ D₂ = T₂ := Finset.union_sdiff_cancel_left hdisj2
    dsimp at heq
    rw [← h1', ← h2', heq, hD]
  exact Prod.ext hD hT

lemma conn5_add_nonAdjSplit (n : ℕ) :
    (Conn5 n).card + (NonAdjSplit n).card = (NoIso1Set n).card := by
  have h1 := filter_card_add_neg (NoIso1Set n) (fun S => S ∈ NonAdjSplit n)
  have h2 : (NoIso1Set n).filter (fun S => S ∈ NonAdjSplit n) = NonAdjSplit n := by
    ext S
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => nonAdjSplit_subset_noIso1 n h
  rw [h2] at h1
  unfold Conn5
  omega

-- Connectedness via `ball`
def ball {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n × Fin n) : ℕ → Finset (Fin n × Fin n)
  | 0 => if p ∈ S then {p} else ∅
  | k + 1 => ball S p k ∪ S.filter (fun v => ∃ u ∈ ball S p k, Adj u v)

lemma ball_subset {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n × Fin n) (k : ℕ) :
    ball S p k ⊆ S := by
  induction k with
  | zero =>
    unfold ball; split_ifs with h
    · exact Finset.singleton_subset_iff.mpr h
    · exact Finset.empty_subset _
  | succ k ih =>
    unfold ball
    exact Finset.union_subset ih (Finset.filter_subset _ _)

lemma ball_mono {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n × Fin n) (k : ℕ) :
    ball S p k ⊆ ball S p (k + 1) := by
  simp only [ball]; exact Finset.subset_union_left

lemma ball_mono_le {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n × Fin n) {a b : ℕ} (h : a ≤ b) :
    ball S p a ⊆ ball S p b := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (ball_mono S p _)

lemma ball_stable {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n × Fin n) {k : ℕ}
    (hst : ball S p (k + 1) = ball S p k) (m : ℕ) :
    ball S p (k + m) = ball S p k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ball S p (k + m) ∪ S.filter (fun v => ∃ u ∈ ball S p (k + m), Adj u v) = ball S p k
    rw [ih]
    exact hst

lemma ball_stabilizes {n : ℕ} (S : Finset (Fin n × Fin n)) {p : Fin n × Fin n} (hp : p ∈ S) :
    ball S p S.card = ball S p (S.card - 1) := by
  by_contra hne
  have hstrict : ∀ j ≤ S.card - 1, ball S p j ⊂ ball S p (j + 1) := by
    intro j hj
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨ball_mono S p j, fun heq => hne ?_⟩
    have h1 := ball_stable S p heq.symm (S.card - j)
    have h2 := ball_stable S p heq.symm (S.card - 1 - j)
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
    rw [Nat.add_sub_cancel' (by omega)] at h1
    rw [Nat.add_sub_cancel' (by omega)] at h2
    exact h1.trans h2.symm
  have hgrow : ∀ j ≤ S.card, j + 1 ≤ (ball S p j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [ball, hp]
    | succ j ih =>
      intro hj
      have hj1 : j ≤ S.card - 1 := by omega
      have hlt := Finset.card_lt_card (hstrict j hj1)
      have := ih (by omega)
      omega
  have hle := Finset.card_le_card (ball_subset S p S.card)
  have := hgrow S.card (le_refl _)
  omega

lemma ball_closed {n : ℕ} (S : Finset (Fin n × Fin n)) {p : Fin n × Fin n} (hp : p ∈ S)
    {u v : Fin n × Fin n} (hu : u ∈ ball S p (S.card - 1)) (hv : v ∈ S) (hadj : Adj u v) :
    v ∈ ball S p (S.card - 1) := by
  have h1 : v ∈ ball S p S.card := by
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
    rw [show S.card = (S.card - 1) + 1 by omega]
    unfold ball
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, u, hu, hadj⟩)
  rwa [ball_stabilizes S hp] at h1

lemma ball_dist {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n × Fin n) (k : ℕ)
    {v : Fin n × Fin n} (hv : v ∈ ball S p k) :
    Int.natAbs ((v.1.val : ℤ) - p.1.val) + Int.natAbs ((v.2.val : ℤ) - p.2.val) ≤ k := by
  induction k generalizing v with
  | zero =>
    unfold ball at hv; split_ifs at hv with hp
    · rw [Finset.mem_singleton] at hv; subst hv; simp
    · simp at hv
  | succ k ih =>
    unfold ball at hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact le_trans (ih hv1) (Nat.le_succ k)
    · rcases Finset.mem_filter.mp hv2 with ⟨_, u, hu, hadj⟩
      have ihu := ih hu
      rw [adj_iff_dist] at hadj
      rcases hadj with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩ <;> omega

lemma ball_step_left {n : ℕ} (S : Finset (Fin n × Fin n)) {a b : Fin n × Fin n}
    (ha : a ∈ S) (hb : b ∈ S) (hab : Adj a b) (k : ℕ) :
    ball S b k ⊆ ball S a (k + 1) := by
  induction k with
  | zero =>
    intro x hx
    simp only [ball, hb, ↓reduceIte, Finset.mem_singleton] at hx
    subst hx
    unfold ball
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, a, by simp [ball, ha], hab⟩)
  | succ k ih =>
    intro x hx
    unfold ball at hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact ball_mono S a (k + 1) (ih hx1)
    · rcases Finset.mem_filter.mp hx2 with ⟨hxS, u, hu, hux⟩
      unfold ball
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxS, u, ih hu, hux⟩)

lemma ball_symm {n : ℕ} (S : Finset (Fin n × Fin n)) (p : Fin n × Fin n) (k : ℕ) :
    ∀ u ∈ ball S p k, p ∈ ball S u k := by
  induction k with
  | zero =>
    intro u hu
    unfold ball at hu; split_ifs at hu with hp
    · rw [Finset.mem_singleton] at hu; subst hu; simp [ball, hp]
    · simp at hu
  | succ k ih =>
    intro u hu
    unfold ball at hu
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · exact ball_mono S u k (ih u hu1)
    · rcases Finset.mem_filter.mp hu2 with ⟨huS, w, hw, hwu⟩
      have hwS : w ∈ S := ball_subset S p k hw
      exact ball_step_left S huS hwS (adj_symm hwu) k (ih w hw)

def IsConnected {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  S.Nonempty ∧ ∀ p ∈ S, ball S p (S.card - 1) = S

lemma isConnected_of_one {n : ℕ} {S : Finset (Fin n × Fin n)} {p : Fin n × Fin n}
    (hp : p ∈ S) (hball : ball S p (S.card - 1) = S) : IsConnected S := by
  refine ⟨⟨p, hp⟩, fun u hu => ?_⟩
  apply Finset.Subset.antisymm (ball_subset S u _)
  intro v hv
  have hu' : u ∈ ball S p (S.card - 1) := hball.symm ▸ hu
  have hv' : v ∈ ball S p (S.card - 1) := hball.symm ▸ hv
  have hpu : p ∈ ball S u (S.card - 1) := ball_symm S p _ u hu'
  have hstep : ∀ k, ∀ w ∈ ball S p k, w ∈ ball S u (S.card - 1 + k) := by
    intro k
    induction k with
    | zero =>
      intro w hw; simp only [ball, hp, ↓reduceIte, Finset.mem_singleton] at hw
      subst hw; simpa using hpu
    | succ k ih =>
      intro w hw; unfold ball at hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · exact ball_mono S u _ (ih w hw1)
      · rcases Finset.mem_filter.mp hw2 with ⟨hwS, z, hz, hzw⟩
        change w ∈ ball S u ((S.card - 1 + k) + 1)
        unfold ball
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, z, ih z hz, hzw⟩)
  have hvu : v ∈ ball S u (S.card - 1 + (S.card - 1)) := hstep _ v hv'
  have hst : ball S u (S.card - 1 + 1) = ball S u (S.card - 1) := by
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p, hp⟩
    rw [show S.card - 1 + 1 = S.card by omega]
    exact ball_stabilizes S hu
  rwa [ball_stable S u hst (S.card - 1)] at hvu

lemma connected_card3_isTromino {n : ℕ} {T : Finset (Fin n × Fin n)}
    (hcard : T.card = 3) (hno : NoIso1 T) : IsTromino T := by
  refine ⟨hcard, ?_⟩
  rcases Finset.card_eq_three.mp hcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hx := hno x (by simp)
  have hy := hno y (by simp)
  have hz := hno z (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with ⟨q1, hq1x | hq1y | hq1z, h1⟩
  · rw [hq1x] at h1; exact absurd h1 (fun h => adj_ne h rfl)
  · rw [hq1y] at h1
    rcases hz with ⟨q3, hq3x | hq3y | hq3z, h3⟩
    · rw [hq3x] at h3
      exact ⟨x, by simp, fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr h1
        · exact Or.inr (adj_symm h3)⟩
    · rw [hq3y] at h3
      exact ⟨y, by simp, fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inr (adj_symm h1)
        · exact Or.inl rfl
        · exact Or.inr (adj_symm h3)⟩
    · rw [hq3z] at h3; exact absurd h3 (fun h => adj_ne h rfl)
  · rw [hq1z] at h1
    rcases hy with ⟨q2, hq2x | hq2y | hq2z, h2⟩
    · rw [hq2x] at h2
      exact ⟨x, by simp, fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (adj_symm h2)
        · exact Or.inr h1⟩
    · rw [hq2y] at h2; exact absurd h2 (fun h => adj_ne h rfl)
    · rw [hq2z] at h2
      exact ⟨z, by simp, fun p hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inr (adj_symm h1)
        · exact Or.inr (adj_symm h2)
        · exact Or.inl rfl⟩

lemma conn5_isConnected {n : ℕ} {S : Finset (Fin n × Fin n)} (hS : S ∈ Conn5 n) :
    IsConnected S := by
  simp only [Conn5, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and] at hS
  rcases hS with ⟨⟨hcard, hno⟩, hnotSplit⟩
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨p, hp⟩
  let C := ball S p (S.card - 1)
  have hCsub : C ⊆ S := ball_subset S p _
  have hCno : NoIso1 C := by
    intro u hu
    rcases hno u (hCsub hu) with ⟨v, hvS, huv⟩
    exact ⟨v, ball_closed S hp hu hvS huv, huv⟩
  have hRno : NoIso1 (S \ C) := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huS, huC⟩
    rcases hno u huS with ⟨v, hvS, huv⟩
    refine ⟨v, Finset.mem_sdiff.mpr ⟨hvS, fun hvC => huC (ball_closed S hp hvC huS (adj_symm huv))⟩, huv⟩
  have hCge2 : 2 ≤ C.card := by
    have hpC : p ∈ C := ball_mono_le S p (Nat.zero_le _) (by simp [ball, hp])
    rcases hCno p hpC with ⟨q, hqC, hpq⟩
    have hsub : ({p, q} : Finset _) ⊆ C := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (adj_ne hpq)] at this
    exact this
  by_cases hRemp : (S \ C) = ∅
  · have hCeq : C = S := Finset.Subset.antisymm hCsub (Finset.sdiff_eq_empty_iff_subset.mp hRemp)
    exact isConnected_of_one hp hCeq
  · exfalso
    have hRne : (S \ C).Nonempty := Finset.nonempty_iff_ne_empty.mpr hRemp
    have hRge2 : 2 ≤ (S \ C).card := by
      rcases hRne with ⟨r, hr⟩
      rcases hRno r hr with ⟨q, hq, hrq⟩
      have hsub : ({r, q} : Finset _) ⊆ S \ C := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (adj_ne hrq)] at this
      exact this
    have hsum : C.card + (S \ C).card = 5 := by
      have := Finset.card_sdiff_add_card_eq_card hCsub
      omega
    have hna : NonAdj C (S \ C) := by
      intro u hu v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvC⟩
      refine ⟨fun h => hvC (h ▸ hu), fun huv => hvC (ball_closed S hp hu hvS huv)⟩
    have hna' : NonAdj (S \ C) C := fun u hu v hv =>
      ⟨(hna v hv u hu).1.symm, fun huv => (hna v hv u hu).2 (adj_symm huv)⟩
    have hunion : C ∪ (S \ C) = S := Finset.union_sdiff_of_subset hCsub
    have hcases : (C.card = 2 ∧ (S \ C).card = 3) ∨ (C.card = 3 ∧ (S \ C).card = 2) := by omega
    apply hnotSplit
    rcases hcases with ⟨hC2, hR3⟩ | ⟨hC3, hR2⟩
    · refine Finset.mem_image.mpr ⟨(C, S \ C), ?_, hunion⟩
      simp only [NonAdjPairs, DomSet, TromSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hD : IsDomino C := by
        rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨u, hu⟩
        rcases hCno u hu with ⟨v, hv, huv⟩
        exact ⟨hC2, u, hu, v, hv, huv⟩
      exact ⟨⟨⟨hC2, hD⟩, ⟨hR3, connected_card3_isTromino hR3 hRno⟩⟩, hna⟩
    · refine Finset.mem_image.mpr ⟨(S \ C, C), ?_, by rw [Finset.union_comm, hunion]⟩
      simp only [NonAdjPairs, DomSet, TromSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hD : IsDomino (S \ C) := by
        rcases Finset.card_pos.mp (by omega : 0 < (S \ C).card) with ⟨u, hu⟩
        rcases hRno u hu with ⟨v, hv, huv⟩
        exact ⟨hR2, u, hu, v, hv, huv⟩
      exact ⟨⟨⟨hR2, hD⟩, ⟨hC3, connected_card3_isTromino hC3 hCno⟩⟩, hna'⟩

lemma exists_erase_connected {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hconn : IsConnected S) (hcard : 2 ≤ S.card) {p₀ : Fin n × Fin n} (hp₀ : p₀ ∈ S) :
    ∃ q ∈ S, q ≠ p₀ ∧ IsConnected (S.erase q) := by
  have hex : ∃ k : ℕ, ball S p₀ k = S := ⟨S.card - 1, hconn.2 p₀ hp₀⟩
  let k := Nat.find hex
  have hk : ball S p₀ k = S := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    have hc : (ball S p₀ 0).card = 1 := by simp [ball, hp₀]
    rw [hk] at hc
    omega
  have hprev_ne : ball S p₀ (k - 1) ≠ S := Nat.find_min hex (by omega)
  have hprev_ssub : ball S p₀ (k - 1) ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨ball_subset S p₀ _, hprev_ne⟩
  rcases Finset.exists_of_ssubset hprev_ssub with ⟨q, hqS, hqnot⟩
  have hqne : q ≠ p₀ := fun h => hqnot (ball_mono_le S p₀ (Nat.zero_le _) (by simp [ball, hp₀, h]))
  have hnot_le : ∀ j ≤ k - 1, q ∉ ball S p₀ j := fun j hj h =>
    hqnot (ball_mono_le S p₀ hj h)
  have hball_eq : ∀ j ≤ k - 1, ball (S.erase q) p₀ j = ball S p₀ j := by
    intro j
    induction j with
    | zero =>
      intro _
      have hp0' : p₀ ∈ S.erase q := Finset.mem_erase.mpr ⟨hqne.symm, hp₀⟩
      simp [ball, hp₀, hp0']
    | succ j ih =>
      intro hj
      have hj1 : j ≤ k - 1 := by omega
      unfold ball
      rw [ih hj1]
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (h | ⟨⟨_, hvS⟩, u, hu, huv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hvS, u, hu, huv⟩
      · rintro (h | ⟨hvS, u, hu, huv⟩)
        · exact Or.inl h
        · right
          have hvq : v ≠ q := by
            intro rfl
            apply hnot_le (j + 1) hj
            unfold ball
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvS, u, hu, huv⟩)
          exact ⟨⟨hvq, hvS⟩, u, hu, huv⟩
  have hreach_k : ball (S.erase q) p₀ k = S.erase q := by
    apply Finset.Subset.antisymm (ball_subset _ _ _)
    intro v hv
    have hv_er := Finset.mem_erase.mp hv
    have hv_k : v ∈ ball S p₀ k := hk.symm ▸ hv_er.2
    rw [show k = (k - 1) + 1 by omega] at hv_k ⊢
    unfold ball at hv_k ⊢
    rw [hball_eq (k - 1) (le_refl _)]
    rcases Finset.mem_union.mp hv_k with h1 | h2
    · exact Finset.mem_union_left _ h1
    · rcases Finset.mem_filter.mp h2 with ⟨_, u, hu, huv⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, u, hu, huv⟩)
  have hreach_card : ball (S.erase q) p₀ ((S.erase q).card - 1) = S.erase q := by
    have hp0' : p₀ ∈ S.erase q := Finset.mem_erase.mpr ⟨hqne.symm, hp₀⟩
    have hst : ball (S.erase q) p₀ ((S.erase q).card - 1 + 1) =
        ball (S.erase q) p₀ ((S.erase q).card - 1) := by
      have hpos : 1 ≤ (S.erase q).card := by rw [Finset.card_erase_of_mem hqS]; omega
      rw [show (S.erase q).card - 1 + 1 = (S.erase q).card by omega]
      exact ball_stabilizes (S.erase q) hp0'
    by_cases hle : k ≤ (S.erase q).card - 1
    · have h1 : ball (S.erase q) p₀ k ⊆ ball (S.erase q) p₀ ((S.erase q).card - 1) :=
        ball_mono_le (S.erase q) p₀ hle
      rw [hreach_k] at h1
      exact Finset.Subset.antisymm (ball_subset _ _ _) h1
    · have hk_eq : ((S.erase q).card - 1) + (k - ((S.erase q).card - 1)) = k := by omega
      calc ball (S.erase q) p₀ ((S.erase q).card - 1)
          = ball (S.erase q) p₀ (((S.erase q).card - 1) + (k - ((S.erase q).card - 1))) :=
            (ball_stable (S.erase q) p₀ hst _).symm
        _ = ball (S.erase q) p₀ k := by rw [hk_eq]
        _ = S.erase q := hreach_k
  exact ⟨q, hqS, hqne, isConnected_of_one (Finset.mem_erase.mpr ⟨hqne.symm, hp₀⟩) hreach_card⟩

lemma touchingDT_union_connected {n : ℕ} {D T : Finset (Fin n × Fin n)}
    (hDT : (D, T) ∈ TouchingDT n) :
    IsConnected (D ∪ T) ∧ (D ∪ T).card ≤ 5 := by
  simp only [TouchingDT, DomSet, TromSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powersetCard, Finset.subset_univ, true_and] at hDT
  rcases hDT with ⟨⟨⟨hDc, hD⟩, ⟨hTc, hT⟩⟩, htouch⟩
  have hle5 : (D ∪ T).card ≤ 5 := by
    have := Finset.card_union_le D T; omega
  rcases hD.2 with ⟨u, hu, v, hv, huv⟩
  have hDuv : D = {u, v} := by
    have hsub : ({u, v} : Finset _) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (adj_ne huv), hDc])).symm
  rcases hT.2 with ⟨c, hc, hcadj⟩
  have hex : ∃ p ∈ D, ∃ q ∈ T, p = q ∨ Adj p q := by
    by_contra h
    push Not at h
    exact htouch h
  rcases hex with ⟨p, hpD, q, hqT, hpq⟩
  have hpos : 1 ≤ (D ∪ T).card := Finset.card_pos.mpr ⟨p, Finset.mem_union_left _ hpD⟩
  have hstep1 : ∀ x ∈ D ∪ T, x ∈ ball (D ∪ T) p 4 := by
    have hD_in : ∀ x ∈ D, x ∈ ball (D ∪ T) p 1 := by
      intro x hx
      rw [hDuv, Finset.mem_insert, Finset.mem_singleton] at hpD hx
      rcases hpD with hpu | hpv <;> rcases hx with hxu | hxv
      · rw [hpu, hxu]; exact ball_mono _ _ 0 (by simp [ball, Finset.mem_union_left _ hu])
      · rw [hpu, hxv]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hv, u, by simp [ball, Finset.mem_union_left _ hu], huv⟩)
      · rw [hpv, hxu]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hu, v, by simp [ball, Finset.mem_union_left _ hv], adj_symm huv⟩)
      · rw [hpv, hxv]; exact ball_mono _ _ 0 (by simp [ball, Finset.mem_union_left _ hv])
    have hq_in : q ∈ ball (D ∪ T) p 1 := by
      rcases hpq with rfl | hadj
      · exact ball_mono _ _ 0 (by simp [ball, Finset.mem_union_left _ hpD])
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hqT, p, by simp [ball, Finset.mem_union_left _ hpD], hadj⟩)
    have hc_in : c ∈ ball (D ∪ T) p 2 := by
      rcases hcadj q hqT with rfl | hcq
      · exact ball_mono _ _ 1 hq_in
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc, q, hq_in, adj_symm hcq⟩)
    have hT_in : ∀ x ∈ T, x ∈ ball (D ∪ T) p 3 := by
      intro x hx
      rcases hcadj x hx with rfl | hcx
      · exact ball_mono _ _ 2 hc_in
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx, c, hc_in, hcx⟩)
    intro x hx
    rcases Finset.mem_union.mp hx with hxD | hxT
    · exact ball_mono_le _ _ (by omega) (hD_in x hxD)
    · exact ball_mono_le _ _ (by omega) (hT_in x hxT)
  have hst : ball (D ∪ T) p ((D ∪ T).card - 1 + 1) = ball (D ∪ T) p ((D ∪ T).card - 1) := by
    rw [show (D ∪ T).card - 1 + 1 = (D ∪ T).card by omega]
    exact ball_stabilizes (D ∪ T) (Finset.mem_union_left _ hpD)
  have hball_eq : ball (D ∪ T) p ((D ∪ T).card - 1) = D ∪ T := by
    apply Finset.Subset.antisymm (ball_subset _ _ _)
    intro x hx
    have hx4 := hstep1 x hx
    rw [show (4 : ℕ) = ((D ∪ T).card - 1) + (4 - ((D ∪ T).card - 1)) by omega] at hx4
    rwa [ball_stable (D ∪ T) p hst] at hx4
  exact ⟨isConnected_of_one (Finset.mem_union_left _ hpD) hball_eq, hle5⟩

-- =========================================================================
-- Part 5: 5x5 Bitmask Certificates, Conn5 card, and TouchingDT card
-- =========================================================================

def idx5 (p : Fin 5 × Fin 5) : ℕ := 5 * p.1.val + p.2.val

lemma idx5_inj : Function.Injective idx5 := by
  intro p q h; dsimp [idx5] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def mask5 (S : Finset (Fin 5 × Fin 5)) : ℕ := ∑ p ∈ S, 2 ^ idx5 p

def unmask5 (m : ℕ) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p => m.testBit (idx5 p) = true)

lemma testBit_mask5 (S : Finset (Fin 5 × Fin 5)) (k : ℕ) :
    (mask5 S).testBit k = decide (k ∈ S.image idx5) := by
  dsimp [mask5]
  rw [← Finset.sum_image (fun p _ q _ h => idx5_inj h)]
  exact testBit_sum_two_pow (S.image idx5) k

lemma testBit_mask5_pt (S : Finset (Fin 5 × Fin 5)) (p : Fin 5 × Fin 5) :
    (mask5 S).testBit (idx5 p) = decide (p ∈ S) := by
  rw [testBit_mask5]
  simp [idx5_inj.eq_iff]

lemma mask5_lt (S : Finset (Fin 5 × Fin 5)) : mask5 S < 2 ^ 25 := by
  have h1 : mask5 S ≤ ∑ i ∈ Finset.range 25, 2 ^ i := by
    dsimp [mask5]
    rw [← Finset.sum_image (fun p _ q _ h => idx5_inj h)]
    refine Finset.sum_le_sum_of_subset ?_
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, _, rfl⟩
    rw [Finset.mem_range]; dsimp [idx5]; omega
  have h2 : ∑ i ∈ Finset.range 25, 2 ^ i = 2 ^ 25 - 1 := by decide
  omega

lemma unmask5_mask5 (S : Finset (Fin 5 × Fin 5)) : unmask5 (mask5 S) = S := by
  ext p; simp [unmask5, testBit_mask5_pt]

lemma mask5_unmask5 {m : ℕ} (hm : m < 2 ^ 25) : mask5 (unmask5 m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_mask5]
  by_cases hk : k < 25
  · let p : Fin 5 × Fin 5 := (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
    have hkp : idx5 p = k := by dsimp [idx5, p]; omega
    rw [← hkp]
    have hmem : (idx5 p ∈ (unmask5 m).image idx5) ↔ p ∈ unmask5 m := ⟨fun h => by
      rcases Finset.mem_image.mp h with ⟨q, hq, hqe⟩
      rwa [idx5_inj hqe] at hq, fun h => Finset.mem_image_of_mem idx5 h⟩
    have hdec : decide (idx5 p ∈ (unmask5 m).image idx5) = decide (p ∈ unmask5 m) := by simp [hmem]
    rw [hdec]; simp [unmask5]
  · have hmf : m.testBit k = false := testBit_eq_false_of_lt (lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hmf]
    simp only [decide_eq_false_iff_not, Finset.mem_image, not_exists, not_and]
    intro p _ hpk; dsimp [idx5] at hpk; omega

lemma mask5_union (A B : Finset (Fin 5 × Fin 5)) :
    mask5 (A ∪ B) = (mask5 A) ||| (mask5 B) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, testBit_mask5, testBit_mask5, testBit_mask5, Finset.image_union]
  simp [Finset.mem_union]

def expand5 (m : ℕ) : ℕ :=
  m ||| ((m <<< 5) &&& 33554431) ||| (m >>> 5) |||
    ((m &&& 16236015) <<< 1) ||| ((m &&& 32472030) >>> 1)

def maxRowMask (m : ℕ) : ℕ :=
  if 1048576 ≤ m then 4
  else if 32768 ≤ m then 3
  else if 1024 ≤ m then 2
  else if 32 ≤ m then 1
  else 0

def maxColMask (m : ℕ) : ℕ :=
  if (m &&& 17318416) ≠ 0 then 4
  else if (m &&& 8659208) ≠ 0 then 3
  else if (m &&& 4329604) ≠ 0 then 2
  else if (m &&& 2164802) ≠ 0 then 1
  else 0

lemma testBit_expand5_pt {m : ℕ} (hm : m < 2 ^ 25) (p : Fin 5 × Fin 5) :
    (expand5 m).testBit (idx5 p) = true ↔
      m.testBit (idx5 p) = true ∨ ∃ q : Fin 5 × Fin 5, Adj p q ∧ m.testBit (idx5 q) = true := by
  have h1 : ∀ (k : ℕ), k < 25 →
      ((33554431 : ℕ).testBit k = true) := by decide
  have hnot4 : ∀ (r c : Fin 5), (16236015 : ℕ).testBit (5 * r.val + c.val) = decide (c.val < 4) := by decide
  have hnot0 : ∀ (r c : Fin 5), (32472030 : ℕ).testBit (5 * r.val + c.val) = decide (0 < c.val) := by decide
  rcases p with ⟨r, c⟩
  unfold expand5
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hidx_lt : idx5 (r, c) < 25 := by dsimp [idx5]; omega
  rw [h1 (idx5 (r, c)) hidx_lt]
  simp only [and_true]
  constructor
  · intro h
    rcases h with (((hm0 | ⟨hge5, hdn⟩) | hup) | ⟨hge1, hrt_m, hrt_c⟩) | ⟨hlf_m, hlf_c⟩
    · exact Or.inl hm0
    · right
      have hr1 : 1 ≤ r.val := by dsimp [idx5] at hge5; omega
      refine ⟨(⟨r.val - 1, by omega⟩, c), ?_, ?_⟩
      · rw [adj_iff_dist]; right; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
      · have : idx5 (⟨r.val - 1, by omega⟩, c) = idx5 (r, c) - 5 := by dsimp [idx5]; omega
        rwa [this]
    · right
      by_cases hr4 : r.val < 4
      · refine ⟨(⟨r.val + 1, by omega⟩, c), ?_, ?_⟩
        · rw [adj_iff_dist]; right; exact ⟨rfl, Or.inl rfl⟩
        · have : idx5 (⟨r.val + 1, by omega⟩, c) = 5 + idx5 (r, c) := by dsimp [idx5]; omega
          rwa [this]
      · exfalso
        have hge25 : 25 ≤ 5 + idx5 (r, c) := by dsimp [idx5]; omega
        have hf := testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hge25))
        rw [hf] at hup; contradiction
    · right
      have hc0 : 0 < c.val := by
        by_contra hc0
        have hc_eq : c.val = 0 := by omega
        have hr1 : 0 < r.val := by dsimp [idx5] at hge1; omega
        have heq : idx5 (r, c) - 1 = 5 * (⟨r.val - 1, by omega⟩ : Fin 5).val + (⟨4, by omega⟩ : Fin 5).val := by
          dsimp [idx5]; omega
        rw [heq, hnot4] at hrt_c; simp at hrt_c
      refine ⟨(r, ⟨c.val - 1, by omega⟩), ?_, ?_⟩
      · rw [adj_iff_dist]; left; exact ⟨rfl, Or.inr (by dsimp; omega)⟩
      · have : idx5 (r, ⟨c.val - 1, by omega⟩) = idx5 (r, c) - 1 := by dsimp [idx5]; omega
        rwa [this]
    · right
      have hc4 : c.val < 4 := by
        by_contra hc4
        have hc_eq : c.val = 4 := by omega
        by_cases hr4 : r.val < 4
        · have heq : 1 + idx5 (r, c) = 5 * (⟨r.val + 1, by omega⟩ : Fin 5).val + (⟨0, by omega⟩ : Fin 5).val := by
            dsimp [idx5]; omega
          rw [heq, hnot0] at hlf_c; simp at hlf_c
        · have hge25 : 25 ≤ 1 + idx5 (r, c) := by dsimp [idx5]; omega
          have hf := testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hge25))
          rw [hf] at hlf_m; contradiction
      refine ⟨(r, ⟨c.val + 1, by omega⟩), ?_, ?_⟩
      · rw [adj_iff_dist]; left; exact ⟨rfl, Or.inl rfl⟩
      · have : idx5 (r, ⟨c.val + 1, by omega⟩) = 1 + idx5 (r, c) := by dsimp [idx5]; omega
        rwa [this]
  · rintro (hm0 | ⟨⟨r', c'⟩, hadj, hmq⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hm0)))
    · rw [adj_iff_dist] at hadj
      rcases hadj with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
      · dsimp only at hr hc
        right
        have heq : 1 + idx5 (r, c) = idx5 (r', c') := by dsimp [idx5]; omega
        rw [heq]
        refine ⟨hmq, ?_⟩
        have : idx5 (r', c') = 5 * r'.val + c'.val := rfl
        rw [this, hnot0]; simp; omega
      · dsimp only at hr hc
        left; right
        have hge1 : 1 ≤ idx5 (r, c) := by dsimp [idx5]; omega
        have heq : idx5 (r, c) - 1 = idx5 (r', c') := by dsimp [idx5]; omega
        rw [heq]
        refine ⟨hge1, hmq, ?_⟩
        have : idx5 (r', c') = 5 * r'.val + c'.val := rfl
        rw [this, hnot4]; simp; omega
      · dsimp only at hr hc
        left; left; right
        have heq : 5 + idx5 (r, c) = idx5 (r', c') := by dsimp [idx5]; omega
        rwa [heq]
      · dsimp only at hr hc
        left; left; left; right
        have hge5 : 5 ≤ idx5 (r, c) := by dsimp [idx5]; omega
        have heq : idx5 (r, c) - 5 = idx5 (r', c') := by dsimp [idx5]; omega
        rw [heq]
        exact ⟨hge5, hmq⟩

lemma touches_iff_expand5 {A B : Finset (Fin 5 × Fin 5)} :
    ¬ NonAdj A B ↔ ((expand5 (mask5 A)) &&& (mask5 B)) ≠ 0 := by
  have hnz : ∀ x y : ℕ, (x &&& y) ≠ 0 ↔ ∃ k, x.testBit k = true ∧ y.testBit k = true := by
    intro x y
    constructor
    · intro h
      by_contra hall
      push Not at hall
      apply h
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hx : x.testBit k
      · simp
      · have := hall k hx; simp [this]
    · rintro ⟨k, hx, hy⟩ h0
      have := congrArg (fun z => z.testBit k) h0
      rw [Nat.testBit_and, Nat.zero_testBit, hx, hy] at this
      contradiction
  rw [hnz]
  constructor
  · intro hna
    have hex : ∃ p ∈ A, ∃ q ∈ B, p = q ∨ Adj p q := by
      by_contra h; push Not at h; exact hna h
    rcases hex with ⟨p, hp, q, hq, hpq⟩
    refine ⟨idx5 q, ?_, by rw [testBit_mask5_pt]; simp [hq]⟩
    rw [testBit_expand5_pt (mask5_lt A)]
    rcases hpq with rfl | hadj
    · left; rw [testBit_mask5_pt]; simp [hp]
    · right; exact ⟨p, adj_symm hadj, by rw [testBit_mask5_pt]; simp [hp]⟩
  · rintro ⟨k, h1, h2⟩ hna
    rw [testBit_mask5] at h2
    simp only [decide_eq_true_eq, Finset.mem_image] at h2
    rcases h2 with ⟨q, hqB, rfl⟩
    rw [testBit_expand5_pt (mask5_lt A)] at h1
    rcases h1 with hqA | ⟨p, hqp, hpA⟩
    · rw [testBit_mask5_pt] at hqA; simp at hqA
      exact (hna q hqA q hqB).1 rfl
    · rw [testBit_mask5_pt] at hpA; simp at hpA
      exact (hna p hpA q hqB).2 (adj_symm hqp)

lemma minRow_zero_iff (S : Finset (Fin 5 × Fin 5)) :
    (∃ p ∈ S, p.1.val = 0) ↔ ((mask5 S) &&& 31) ≠ 0 := by
  have h31 : ∀ k : ℕ, (31 : ℕ).testBit k = decide (k < 5) := by
    intro k
    by_cases hk : k < 5
    · interval_cases k <;> decide
    · have hlt : (31 : ℕ) < 2 ^ k := lt_of_lt_of_le (show 31 < 2 ^ 5 by omega)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have hf := testBit_eq_false_of_lt hlt
      simp [hk, hf]
  constructor
  · rintro ⟨p, hp, hr⟩ h0
    have htb := congrArg (fun z => z.testBit (idx5 p)) h0
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_mask5_pt, h31] at htb
    have hlt5 : idx5 p < 5 := by dsimp [idx5]; omega
    simp [hp, hlt5] at htb
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit, h31]
    by_cases hk : k < 5
    · simp only [hk, decide_true, Bool.and_true]
      rw [testBit_mask5, decide_eq_false_iff_not]
      rintro hmem
      rcases Finset.mem_image.mp hmem with ⟨p, hp, hpk⟩
      dsimp [idx5] at hpk
      exact hall p hp (by omega)
    · simp [hk]

lemma minCol_zero_iff (S : Finset (Fin 5 × Fin 5)) :
    (∃ p ∈ S, p.2.val = 0) ↔ ((mask5 S) &&& 1082401) ≠ 0 := by
  have hc0 : ∀ r c : Fin 5, (1082401 : ℕ).testBit (5 * r.val + c.val) = decide (c.val = 0) := by decide
  constructor
  · rintro ⟨p, hp, hc⟩ h0
    have := congrArg (fun z => z.testBit (idx5 p)) h0
    rw [Nat.testBit_and, Nat.zero_testBit, testBit_mask5_pt] at this
    have hbit : (1082401 : ℕ).testBit (idx5 p) = true := by
      change (1082401 : ℕ).testBit (5 * p.1.val + p.2.val) = true
      rw [hc0]; simp [hc]
    simp [hp, hbit] at this
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 25
    · let p : Fin 5 × Fin 5 := (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
      have hkp : idx5 p = k := by dsimp [idx5, p]; omega
      rw [← hkp, testBit_mask5_pt]
      by_cases hp : p ∈ S
      · have hne0 : p.2.val ≠ 0 := hall p hp
        have hbit : (1082401 : ℕ).testBit (idx5 p) = false := by
          change (1082401 : ℕ).testBit (5 * p.1.val + p.2.val) = false
          rw [hc0]; simp [hne0]
        simp [hbit]
      · simp [hp]
    · have hlt : mask5 S < 2 ^ k := lt_of_lt_of_le (mask5_lt S)
        (Nat.pow_le_pow_right (by omega) (by omega))
      have hf := testBit_eq_false_of_lt hlt
      simp [hf]

lemma maxRowMask_spec {S : Finset (Fin 5 × Fin 5)} (hne : S.Nonempty) :
    (∀ p ∈ S, p.1.val ≤ maxRowMask (mask5 S)) ∧ (∃ p ∈ S, p.1.val = maxRowMask (mask5 S)) := by
  have hge_iff : ∀ r : ℕ, r < 5 → (2 ^ (5 * r) ≤ mask5 S ↔ ∃ p ∈ S, r ≤ p.1.val) := by
    intro r hr
    constructor
    · intro hle
      by_contra hall
      push Not at hall
      have hlt : mask5 S < 2 ^ (5 * r) := by
        have h1 : mask5 S ≤ ∑ i ∈ Finset.range (5 * r), 2 ^ i := by
          dsimp [mask5]
          rw [← Finset.sum_image (fun p _ q _ h => idx5_inj h)]
          refine Finset.sum_le_sum_of_subset ?_
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
          rw [Finset.mem_range]
          have := hall p hp
          dsimp [idx5]; omega
        have h2 : ∑ i ∈ Finset.range (5 * r), 2 ^ i + 1 = 2 ^ (5 * r) := by
          have : ∀ m, ∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m := by
            intro m; induction m with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
          exact this (5 * r)
        omega
      omega
    · rintro ⟨p, hp, hpr⟩
      have h1 : 2 ^ idx5 p ≤ mask5 S :=
        Finset.single_le_sum (f := fun x => 2 ^ idx5 x) (fun _ _ => Nat.zero_le _) hp
      have h2 : 2 ^ (5 * r) ≤ 2 ^ idx5 p := Nat.pow_le_pow_right (by omega) (by dsimp [idx5]; omega)
      omega
  unfold maxRowMask
  by_cases h4 : 1048576 ≤ mask5 S
  · simp only [h4, ↓reduceIte]
    have h4' : 2 ^ (5 * 4) ≤ mask5 S := h4
    rcases (hge_iff 4 (by omega)).mp h4' with ⟨p, hp, hpr⟩
    exact ⟨fun q _ => by omega, p, hp, by omega⟩
  · simp only [h4, ↓reduceIte]
    have hlt4 : ∀ q ∈ S, q.1.val < 4 := by
      intro q hq; by_contra hge; exact h4 ((hge_iff 4 (by omega)).mpr ⟨q, hq, by omega⟩)
    by_cases h3 : 32768 ≤ mask5 S
    · simp only [h3, ↓reduceIte]
      rcases (hge_iff 3 (by omega)).mp h3 with ⟨p, hp, hpr⟩
      exact ⟨fun q hq => by have := hlt4 q hq; omega, p, hp, by have := hlt4 p hp; omega⟩
    · simp only [h3, ↓reduceIte]
      have hlt3 : ∀ q ∈ S, q.1.val < 3 := by
        intro q hq; by_contra hge; exact h3 ((hge_iff 3 (by omega)).mpr ⟨q, hq, by omega⟩)
      by_cases h2 : 1024 ≤ mask5 S
      · simp only [h2, ↓reduceIte]
        rcases (hge_iff 2 (by omega)).mp h2 with ⟨p, hp, hpr⟩
        exact ⟨fun q hq => by have := hlt3 q hq; omega, p, hp, by have := hlt3 p hp; omega⟩
      · simp only [h2, ↓reduceIte]
        have hlt2 : ∀ q ∈ S, q.1.val < 2 := by
          intro q hq; by_contra hge; exact h2 ((hge_iff 2 (by omega)).mpr ⟨q, hq, by omega⟩)
        by_cases h1 : 32 ≤ mask5 S
        · simp only [h1, ↓reduceIte]
          rcases (hge_iff 1 (by omega)).mp h1 with ⟨p, hp, hpr⟩
          exact ⟨fun q hq => by have := hlt2 q hq; omega, p, hp, by have := hlt2 p hp; omega⟩
        · simp only [h1, ↓reduceIte]
          have hlt1 : ∀ q ∈ S, q.1.val < 1 := by
            intro q hq; by_contra hge; exact h1 ((hge_iff 1 (by omega)).mpr ⟨q, hq, by omega⟩)
          rcases hne with ⟨p, hp⟩
          exact ⟨fun q hq => by have := hlt1 q hq; omega, p, hp, by have := hlt1 p hp; omega⟩

lemma maxColMask_spec {S : Finset (Fin 5 × Fin 5)} (hne : S.Nonempty) :
    (∀ p ∈ S, p.2.val ≤ maxColMask (mask5 S)) ∧ (∃ p ∈ S, p.2.val = maxColMask (mask5 S)) := by
  have hcol : ∀ (cMask c0 : ℕ),
      (∀ r c : Fin 5, cMask.testBit (5 * r.val + c.val) = decide (c.val = c0)) →
      (((mask5 S) &&& cMask) ≠ 0 ↔ ∃ p ∈ S, p.2.val = c0) := by
    intro cMask c0 hcm
    constructor
    · intro hne0
      by_contra hall; push Not at hall; apply hne0
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k < 25
      · let p : Fin 5 × Fin 5 := (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩)
        have hkp : idx5 p = k := by dsimp [idx5, p]; omega
        rw [← hkp, testBit_mask5_pt]
        by_cases hp : p ∈ S
        · have hbit : cMask.testBit (idx5 p) = false := by
            change cMask.testBit (5 * p.1.val + p.2.val) = false
            rw [hcm]; simp [hall p hp]
          simp [hbit]
        · simp [hp]
      · have hlt : mask5 S < 2 ^ k := lt_of_lt_of_le (mask5_lt S)
          (Nat.pow_le_pow_right (by omega) (by omega))
        have hf := testBit_eq_false_of_lt hlt
        simp [hf]
    · rintro ⟨p, hp, hpc⟩ h0
      have := congrArg (fun z => z.testBit (idx5 p)) h0
      rw [Nat.testBit_and, Nat.zero_testBit, testBit_mask5_pt] at this
      have hbit : cMask.testBit (idx5 p) = true := by
        change cMask.testBit (5 * p.1.val + p.2.val) = true
        rw [hcm]; simp [hpc]
      simp [hp, hbit] at this
  have hm4 : ∀ r c : Fin 5, (17318416 : ℕ).testBit (5 * r.val + c.val) = decide (c.val = 4) := by decide
  have hm3 : ∀ r c : Fin 5, (8659208 : ℕ).testBit (5 * r.val + c.val) = decide (c.val = 3) := by decide
  have hm2 : ∀ r c : Fin 5, (4329604 : ℕ).testBit (5 * r.val + c.val) = decide (c.val = 2) := by decide
  have hm1 : ∀ r c : Fin 5, (2164802 : ℕ).testBit (5 * r.val + c.val) = decide (c.val = 1) := by decide
  unfold maxColMask
  by_cases h4 : (mask5 S &&& 17318416) ≠ 0
  · rw [if_pos h4]
    rcases (hcol 17318416 4 hm4).mp h4 with ⟨p, hp, hpc⟩
    exact ⟨fun q _ => by omega, p, hp, hpc⟩
  · rw [if_neg h4]
    have hne4 : ∀ q ∈ S, q.2.val ≠ 4 := fun q hq he => h4 ((hcol 17318416 4 hm4).mpr ⟨q, hq, he⟩)
    by_cases h3 : (mask5 S &&& 8659208) ≠ 0
    · rw [if_pos h3]
      rcases (hcol 8659208 3 hm3).mp h3 with ⟨p, hp, hpc⟩
      exact ⟨fun q hq => by have := hne4 q hq; omega, p, hp, hpc⟩
    · rw [if_neg h3]
      have hne3 : ∀ q ∈ S, q.2.val ≠ 3 := fun q hq he => h3 ((hcol 8659208 3 hm3).mpr ⟨q, hq, he⟩)
      by_cases h2 : (mask5 S &&& 4329604) ≠ 0
      · rw [if_pos h2]
        rcases (hcol 4329604 2 hm2).mp h2 with ⟨p, hp, hpc⟩
        exact ⟨fun q hq => by have := hne4 q hq; have := hne3 q hq; omega, p, hp, hpc⟩
      · rw [if_neg h2]
        have hne2 : ∀ q ∈ S, q.2.val ≠ 2 := fun q hq he => h2 ((hcol 4329604 2 hm2).mpr ⟨q, hq, he⟩)
        by_cases h1 : (mask5 S &&& 2164802) ≠ 0
        · rw [if_pos h1]
          rcases (hcol 2164802 1 hm1).mp h1 with ⟨p, hp, hpc⟩
          exact ⟨fun q hq => by have := hne4 q hq; have := hne3 q hq; have := hne2 q hq; omega, p, hp, hpc⟩
        · rw [if_neg h1]
          have hne1 : ∀ q ∈ S, q.2.val ≠ 1 := fun q hq he => h1 ((hcol 2164802 1 hm1).mpr ⟨q, hq, he⟩)
          rcases hne with ⟨p, hp⟩
          exact ⟨fun q hq => by have := hne4 q hq; have := hne3 q hq; have := hne2 q hq; have := hne1 q hq; omega,
            p, hp, by have := hne4 p hp; have := hne3 p hp; have := hne2 p hp; have := hne1 p hp; omega⟩

-- Certificates for Conn5 (pentominoes)
def poly1 : List ℕ := [1, 2, 4, 8, 16]
def poly2 : List ℕ := [3, 6, 12, 24, 33, 66, 132, 264, 528]
def poly3 : List ℕ :=
  [7, 14, 28, 35, 67, 70, 97, 98, 134, 140, 194, 196, 268, 280, 388, 392, 536, 776, 784,
   1057, 2114, 4228, 8456, 16912]
def poly4 : List ℕ :=
  [15, 30, 39, 71, 78, 99, 102, 135, 142, 156, 195, 198, 204, 225, 226, 228, 270, 284, 390,
   396, 408, 450, 452, 456, 540, 780, 792, 900, 904, 912, 1059, 1121, 1122, 2115, 2118, 2145,
   2146, 2242, 2244, 3105, 3138, 4230, 4236, 4290, 4292, 4484, 4488, 6210, 6276, 8460, 8472,
   8580, 8584, 8968, 8976, 12420, 12552, 16920, 17160, 17168, 24840, 25104, 33825, 67650,
   135300, 270600, 541200]
def pentMasks : List ℕ :=
  [31, 47, 79, 103, 110, 143, 167, 199, 227, 229, 230, 236, 271, 391, 451, 481, 482, 484, 488,
   1063, 1123, 1126, 1249, 1250, 1252, 2119, 2147, 2150, 2243, 2273, 2274, 2276, 3107, 3139,
   3142, 3169, 3170, 3266, 3268, 4231, 4291, 4321, 4322, 4324, 6211, 6241, 6242, 7201, 7234,
   7300, 33827, 33889, 33890, 35873, 35906, 67651, 67681, 67682, 68641, 68674, 99361, 100418,
   1082401]

def canGrowBit (m i : ℕ) : Bool :=
  (!m.testBit i) && (expand5 m).testBit i

lemma poly_cert_12 :
    poly1.all (fun m => (List.range 25).all (fun i => !canGrowBit m i || (m ||| (1 <<< i)) ∈ poly2)) = true := by
  decide

lemma poly_cert_23 :
    poly2.all (fun m => (List.range 25).all (fun i => !canGrowBit m i || (m ||| (1 <<< i)) ∈ poly3)) = true := by
  decide

lemma poly_cert_34 :
    poly3.all (fun m => (List.range 25).all (fun i => !canGrowBit m i || (m ||| (1 <<< i)) ∈ poly4)) = true := by
  decide

lemma poly_cert_45 :
    poly4.all (fun m => (List.range 25).all (fun i =>
      !canGrowBit m i || (((m ||| (1 <<< i)) &&& 1082401) == 0) || (m ||| (1 <<< i)) ∈ pentMasks)) = true := by
  decide

lemma pentMasks_nodup : pentMasks.Nodup := by decide
lemma pentMasks_lt : pentMasks.all (fun m => m < 2 ^ 25) = true := by decide
lemma pentMasks_row0 : pentMasks.all (fun m => (m &&& 31) != 0) = true := by decide
lemma pentMasks_col0 : pentMasks.all (fun m => (m &&& 1082401) != 0) = true := by decide

def isConn5Mask (m : ℕ) : Bool :=
  let pop := ((List.range 25).filter (fun i => m.testBit i)).length
  let start := (List.range 25).find? (fun i => m.testBit i)
  match start with
  | none => false
  | some s =>
    let b0 := 1 <<< s
    let b1 := (expand5 b0) &&& m
    let b2 := (expand5 b1) &&& m
    let b3 := (expand5 b2) &&& m
    let b4 := (expand5 b3) &&& m
    pop == 5 && b4 == m

lemma pentMasks_conn : pentMasks.all isConn5Mask = true := by decide

lemma pentMasks_sums :
    pentMasks.length = 63 ∧
    (pentMasks.map (fun m => maxRowMask m + maxColMask m)).sum = 240 ∧
    (pentMasks.map (fun m => maxRowMask m * maxColMask m)).sum = 196 := by
  decide

lemma mask5_insert_adj {S : Finset (Fin 5 × Fin 5)} {q : Fin 5 × Fin 5}
    (hqnot : q ∉ S) (hadj : ∃ u ∈ S, Adj u q) :
    canGrowBit (mask5 S) (idx5 q) = true ∧
      mask5 (insert q S) = (mask5 S) ||| (1 <<< idx5 q) := by
  have htb0 : (mask5 S).testBit (idx5 q) = false := by rw [testBit_mask5_pt]; simp [hqnot]
  have htb1 : (expand5 (mask5 S)).testBit (idx5 q) = true := by
    rw [testBit_expand5_pt (mask5_lt S)]
    rcases hadj with ⟨u, hu, huq⟩
    right; exact ⟨u, adj_symm huq, by rw [testBit_mask5_pt]; simp [hu]⟩
  refine ⟨by simp [canGrowBit, htb0, htb1], ?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, testBit_mask5, testBit_mask5, Nat.testBit_shiftLeft]
  by_cases hk : k = idx5 q
  · subst hk
    simp [Finset.mem_image, Finset.mem_insert]
  · have hfalse : (decide (idx5 q ≤ k) && (1 : ℕ).testBit (k - idx5 q)) = false := by
      by_cases hge : idx5 q ≤ k
      · have hpos : 1 ≤ k - idx5 q := by omega
        have h1 : (1 : ℕ).testBit (k - idx5 q) = false :=
          testBit_eq_false_of_lt (lt_of_lt_of_le (show 1 < 2 ^ 1 by omega)
            (Nat.pow_le_pow_right (by omega) hpos))
        simp [h1]
      · simp [hge]
    rw [hfalse, Bool.or_false]
    congr 1
    simp [Finset.image_insert, hk]

lemma conn5_norm_mem_pentMasks {P : Finset (Fin 5 × Fin 5)}
    (hcard : P.card = 5) (hconn : IsConnected P)
    (hrow0 : ∃ p ∈ P, p.1.val = 0) (hcol0 : ∃ p ∈ P, p.2.val = 0) :
    mask5 P ∈ pentMasks := by
  rcases hrow0 with ⟨p₀, hp₀, hp₀r⟩
  have hpeel : ∀ (S : Finset (Fin 5 × Fin 5)), IsConnected S → 2 ≤ S.card → p₀ ∈ S →
      ∃ q ∈ S, q ≠ p₀ ∧ IsConnected (S.erase q) ∧ ∃ u ∈ S.erase q, Adj u q := by
    intro S hc hsz hp
    rcases exists_erase_connected hc hsz hp with ⟨q, hqS, hqne, hcer⟩
    have hno : ∃ u ∈ S.erase q, Adj u q := by
      have hbal := hc.2 p₀ hp
      have hqbal : q ∈ ball S p₀ (S.card - 1) := hbal.symm ▸ hqS
      have hrec : ∀ k, ∀ v ∈ ball S p₀ k, v ≠ p₀ → ∃ u ∈ S, u ≠ v ∧ Adj u v := by
        intro k
        induction k with
        | zero =>
          intro v hv hne; simp only [ball, hp, ↓reduceIte, Finset.mem_singleton] at hv
          exact absurd hv hne
        | succ k ih =>
          intro v hv hne
          unfold ball at hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact ih v hv1 hne
          · rcases Finset.mem_filter.mp hv2 with ⟨_, u, hu, huv⟩
            exact ⟨u, ball_subset S p₀ k hu, adj_ne huv, huv⟩
      rcases hrec (S.card - 1) q hqbal hqne with ⟨u, huS, huqne, huq⟩
      exact ⟨u, Finset.mem_erase.mpr ⟨huqne, huS⟩, huq⟩
    exact ⟨q, hqS, hqne, hcer, hno⟩
  rcases hpeel P hconn (by omega) hp₀ with ⟨q5, hq5, hq5ne, hc4, hu4⟩
  set P4 := P.erase q5
  have hcard4 : P4.card = 4 := by rw [Finset.card_erase_of_mem hq5, hcard]
  have hp0_4 : p₀ ∈ P4 := Finset.mem_erase.mpr ⟨hq5ne.symm, hp₀⟩
  rcases hpeel P4 hc4 (by omega) hp0_4 with ⟨q4, hq4, hq4ne, hc3, hu3⟩
  set P3 := P4.erase q4
  have hcard3 : P3.card = 3 := by rw [Finset.card_erase_of_mem hq4, hcard4]
  have hp0_3 : p₀ ∈ P3 := Finset.mem_erase.mpr ⟨hq4ne.symm, hp0_4⟩
  rcases hpeel P3 hc3 (by omega) hp0_3 with ⟨q3, hq3, hq3ne, hc2, hu2⟩
  set P2 := P3.erase q3
  have hcard2 : P2.card = 2 := by rw [Finset.card_erase_of_mem hq3, hcard3]
  have hp0_2 : p₀ ∈ P2 := Finset.mem_erase.mpr ⟨hq3ne.symm, hp0_3⟩
  rcases hpeel P2 hc2 (by omega) hp0_2 with ⟨q2, hq2, hq2ne, _, hu1⟩
  set P1 := P2.erase q2
  have hcard1 : P1.card = 1 := by rw [Finset.card_erase_of_mem hq2, hcard2]
  have hp0_1 : p₀ ∈ P1 := Finset.mem_erase.mpr ⟨hq2ne.symm, hp0_2⟩
  have hP1eq : P1 = {p₀} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hp0_1, fun x hx => by
      rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
      rw [ha, Finset.mem_singleton] at hx hp0_1
      exact hx.trans hp0_1.symm⟩
  have hm1 : mask5 P1 ∈ poly1 := by
    rw [hP1eq]
    simp only [mask5, Finset.sum_singleton, idx5, hp₀r, Nat.mul_zero, Nat.zero_add, poly1]
    have := p₀.2.isLt
    interval_cases p₀.2.val <;> decide
  have hm2 : mask5 P2 ∈ poly2 := by
    have hins := mask5_insert_adj (Finset.notMem_erase q2 P2) hu1
    rw [Finset.insert_erase hq2] at hins
    change canGrowBit (mask5 P1) (idx5 q2) = true ∧ mask5 P2 = mask5 P1 ||| (1 <<< idx5 q2) at hins
    rw [hins.2]
    have hcert := List.all_eq_true.mp poly_cert_12 (mask5 P1) hm1
    have hcert2 := List.all_eq_true.mp hcert (idx5 q2) (List.mem_range.mpr (by dsimp [idx5]; omega))
    simpa [hins.1] using hcert2
  have hm3 : mask5 P3 ∈ poly3 := by
    have hins := mask5_insert_adj (Finset.notMem_erase q3 P3) hu2
    rw [Finset.insert_erase hq3] at hins
    change canGrowBit (mask5 P2) (idx5 q3) = true ∧ mask5 P3 = mask5 P2 ||| (1 <<< idx5 q3) at hins
    rw [hins.2]
    have hcert := List.all_eq_true.mp poly_cert_23 (mask5 P2) hm2
    have hcert2 := List.all_eq_true.mp hcert (idx5 q3) (List.mem_range.mpr (by dsimp [idx5]; omega))
    simpa [hins.1] using hcert2
  have hm4 : mask5 P4 ∈ poly4 := by
    have hins := mask5_insert_adj (Finset.notMem_erase q4 P4) hu3
    rw [Finset.insert_erase hq4] at hins
    change canGrowBit (mask5 P3) (idx5 q4) = true ∧ mask5 P4 = mask5 P3 ||| (1 <<< idx5 q4) at hins
    rw [hins.2]
    have hcert := List.all_eq_true.mp poly_cert_34 (mask5 P3) hm3
    have hcert2 := List.all_eq_true.mp hcert (idx5 q4) (List.mem_range.mpr (by dsimp [idx5]; omega))
    simpa [hins.1] using hcert2
  have hins := mask5_insert_adj (Finset.notMem_erase q5 P) hu4
  rw [Finset.insert_erase hq5] at hins
  change canGrowBit (mask5 P4) (idx5 q5) = true ∧ mask5 P = mask5 P4 ||| (1 <<< idx5 q5) at hins
  rw [hins.2]
  have hcert := List.all_eq_true.mp poly_cert_45 (mask5 P4) hm4
  have hcert2 := List.all_eq_true.mp hcert (idx5 q5) (List.mem_range.mpr (by dsimp [idx5]; omega))
  have hcol_nz : ((mask5 P4 ||| (1 <<< idx5 q5)) &&& 1082401) ≠ 0 := by
    rw [← hins.2]
    exact (minCol_zero_iff P).mp hcol0
  simpa [hins.1, hcol_nz] using hcert2

lemma pentMask_unmask5_props {m : ℕ} (hm : m ∈ pentMasks) :
    (unmask5 m).card = 5 ∧ IsConnected (unmask5 m) ∧
      (∃ p ∈ unmask5 m, p.1.val = 0) ∧ (∃ p ∈ unmask5 m, p.2.val = 0) := by
  have hlt : m < 2 ^ 25 := by simpa using List.all_eq_true.mp pentMasks_lt m hm
  have hmu : mask5 (unmask5 m) = m := mask5_unmask5 hlt
  have hrow0 : ∃ p ∈ unmask5 m, p.1.val = 0 := by
    rw [minRow_zero_iff, hmu]
    simpa using List.all_eq_true.mp pentMasks_row0 m hm
  have hcol0 : ∃ p ∈ unmask5 m, p.2.val = 0 := by
    rw [minCol_zero_iff, hmu]
    simpa using List.all_eq_true.mp pentMasks_col0 m hm
  have hcm := List.all_eq_true.mp pentMasks_conn m hm
  unfold isConn5Mask at hcm
  cases hfind : (List.range 25).find? (fun i => m.testBit i) with
  | none => rw [hfind] at hcm; contradiction
  | some s =>
    rw [hfind] at hcm
    simp only [Bool.and_eq_true, beq_iff_eq] at hcm
    rcases hcm with ⟨hpop, hb4⟩
    have hs_mem : s ∈ List.range 25 ∧ m.testBit s = true := by
      have h1 := List.mem_of_find?_eq_some hfind
      have h2 := List.find?_some hfind
      exact ⟨h1, h2⟩
    have hs_lt : s < 25 := List.mem_range.mp hs_mem.1
    have hcard : (unmask5 m).card = 5 := by
      have h1 : (unmask5 m).image idx5 = ((List.range 25).filter (fun i => m.testBit i)).toFinset := by
        ext k
        simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨p, hp, rfl⟩
          simp only [unmask5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨by dsimp [idx5]; omega, hp⟩
        · rintro ⟨hk, htb⟩
          refine ⟨(⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩), ?_, by dsimp [idx5]; omega⟩
          simp only [unmask5, Finset.mem_filter, Finset.mem_univ, true_and]
          have : idx5 (⟨k / 5, by omega⟩, ⟨k % 5, by omega⟩) = k := by dsimp [idx5]; omega
          rwa [this]
      rw [← Finset.card_image_of_injective _ idx5_inj, h1,
        List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      exact hpop
    let p₀ : Fin 5 × Fin 5 := (⟨s / 5, by omega⟩, ⟨s % 5, by omega⟩)
    have hp₀_idx : idx5 p₀ = s := by dsimp [idx5, p₀]; omega
    have hp₀_mem : p₀ ∈ unmask5 m := by simp [unmask5, hp₀_idx, hs_mem.2]
    have hstep_ball : ∀ (k : ℕ) (bk : ℕ), bk < 2 ^ 25 →
        (∀ p : Fin 5 × Fin 5, bk.testBit (idx5 p) = true → p ∈ ball (unmask5 m) p₀ k) →
        ((expand5 bk &&& m) < 2 ^ 25 ∧
         ∀ p : Fin 5 × Fin 5, (expand5 bk &&& m).testBit (idx5 p) = true →
           p ∈ ball (unmask5 m) p₀ (k + 1)) := by
      intro k bk hbk_lt hbk
      refine ⟨Nat.lt_of_le_of_lt Nat.and_le_right hlt, fun p hp => ?_⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hp
      have hpS : p ∈ unmask5 m := by simp [unmask5, hp.2]
      rw [testBit_expand5_pt hbk_lt] at hp
      rcases hp.1 with h0 | ⟨q, hpq, hq⟩
      · exact ball_mono _ _ k (hbk p h0)
      · unfold ball
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, q, hbk q hq, adj_symm hpq⟩)
    have hb0_lt : (1 <<< s) < 2 ^ 25 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by omega) hs_lt
    have hb0_spec : ∀ p : Fin 5 × Fin 5, (1 <<< s).testBit (idx5 p) = true → p ∈ ball (unmask5 m) p₀ 0 := by
      intro p hp
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hp
      simp only [decide_eq_true_eq] at hp
      have hpeq : p = p₀ := idx5_inj (hp.symm.trans hp₀_idx.symm)
      subst hpeq; simp [ball, hp₀_mem]
    have hb1 := hstep_ball 0 _ hb0_lt hb0_spec
    have hb2 := hstep_ball 1 _ hb1.1 hb1.2
    have hb3 := hstep_ball 2 _ hb2.1 hb2.2
    have hb4' := hstep_ball 3 _ hb3.1 hb3.2
    have hball4 : ball (unmask5 m) p₀ 4 = unmask5 m := by
      apply Finset.Subset.antisymm (ball_subset _ _ _)
      intro p hp
      simp only [unmask5, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hb4'.2 p (hb4.symm ▸ hp)
    have hconn : IsConnected (unmask5 m) := isConnected_of_one hp₀_mem (by rw [hcard]; exact hball4)
    exact ⟨hcard, hconn, hrow0, hcol0⟩

-- Translation helper between Fin n × Fin n and Fin 5 × Fin 5
def shiftUp {n : ℕ} (r0 c0 : ℕ) (P : Finset (Fin 5 × Fin 5))
    (hr : ∀ p ∈ P, r0 + p.1.val < n) (hc : ∀ p ∈ P, c0 + p.2.val < n) :
    Finset (Fin n × Fin n) :=
  P.attach.image fun ⟨p, hp⟩ => (⟨r0 + p.1.val, hr p hp⟩, ⟨c0 + p.2.val, hc p hp⟩)

lemma mem_shiftUp {n : ℕ} {r0 c0 : ℕ} {P : Finset (Fin 5 × Fin 5)}
    {hr : ∀ p ∈ P, r0 + p.1.val < n} {hc : ∀ p ∈ P, c0 + p.2.val < n}
    {x : Fin n × Fin n} :
    x ∈ shiftUp r0 c0 P hr hc ↔
      ∃ p ∈ P, x.1.val = r0 + p.1.val ∧ x.2.val = c0 + p.2.val := by
  simp only [shiftUp, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl, rfl⟩
  · rintro ⟨p, hp, h1, h2⟩
    exact ⟨p, hp, Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)⟩

lemma shiftUp_card {n : ℕ} {r0 c0 : ℕ} {P : Finset (Fin 5 × Fin 5)}
    {hr : ∀ p ∈ P, r0 + p.1.val < n} {hc : ∀ p ∈ P, c0 + p.2.val < n} :
    (shiftUp r0 c0 P hr hc).card = P.card := by
  unfold shiftUp
  rw [Finset.card_image_of_injective, Finset.card_attach]
  rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
  have h1 := congrArg (fun x : Fin n × Fin n => x.1.val) heq
  have h2 := congrArg (fun x : Fin n × Fin n => x.2.val) heq
  change r0 + p.1.val = r0 + q.1.val at h1
  change c0 + p.2.val = c0 + q.2.val at h2
  exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

lemma shiftUp_adj {n : ℕ} {r0 c0 : ℕ} {P : Finset (Fin 5 × Fin 5)}
    {hr : ∀ p ∈ P, r0 + p.1.val < n} {hc : ∀ p ∈ P, c0 + p.2.val < n}
    {p q : Fin 5 × Fin 5} (hp : p ∈ P) (hq : q ∈ P) :
    Adj ((⟨r0 + p.1.val, hr p hp⟩ : Fin n), (⟨c0 + p.2.val, hc p hp⟩ : Fin n))
        (⟨r0 + q.1.val, hr q hq⟩, ⟨c0 + q.2.val, hc q hq⟩) ↔ Adj p q := by
  rw [adj_iff_dist, adj_iff_dist]
  dsimp
  omega

lemma shiftUp_connected {n : ℕ} {r0 c0 : ℕ} {P : Finset (Fin 5 × Fin 5)}
    {hr : ∀ p ∈ P, r0 + p.1.val < n} {hc : ∀ p ∈ P, c0 + p.2.val < n}
    (hconn : IsConnected P) : IsConnected (shiftUp r0 c0 P hr hc) := by
  rcases hconn.1 with ⟨p₀, hp₀⟩
  let f : (p : Fin 5 × Fin 5) → p ∈ P → Fin n × Fin n :=
    fun p hp => (⟨r0 + p.1.val, hr p hp⟩, ⟨c0 + p.2.val, hc p hp⟩)
  have hbal : ∀ k, ∀ p (hp : p ∈ P), p ∈ ball P p₀ k →
      f p hp ∈ ball (shiftUp r0 c0 P hr hc) (f p₀ hp₀) k := by
    intro k
    induction k with
    | zero =>
      intro p hp hmem
      simp only [ball, hp₀, ↓reduceIte, Finset.mem_singleton] at hmem
      subst hmem
      have hmem' : f p hp ∈ shiftUp r0 c0 P hr hc := mem_shiftUp.mpr ⟨p, hp, rfl, rfl⟩
      simp [ball, hmem']
    | succ k ih =>
      intro p hp hmem
      unfold ball at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact ball_mono _ _ k (ih p hp h1)
      · rcases Finset.mem_filter.mp h2 with ⟨_, u, hu, hup⟩
        have huP : u ∈ P := ball_subset P p₀ k hu
        unfold ball
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨mem_shiftUp.mpr ⟨p, hp, rfl, rfl⟩, f u huP, ih u huP hu, ?_⟩)
        exact (shiftUp_adj huP hp).mpr hup
  have hball_eq : ball (shiftUp r0 c0 P hr hc) (f p₀ hp₀) ((shiftUp r0 c0 P hr hc).card - 1) =
      shiftUp r0 c0 P hr hc := by
    apply Finset.Subset.antisymm (ball_subset _ _ _)
    intro x hx
    rcases mem_shiftUp.mp hx with ⟨p, hp, h1, h2⟩
    have hx_eq : x = f p hp := Prod.ext (Fin.ext h1) (Fin.ext h2)
    rw [hx_eq, shiftUp_card]
    exact hbal (P.card - 1) p hp ((hconn.2 p₀ hp₀).symm ▸ hp)
  exact isConnected_of_one (mem_shiftUp.mpr ⟨p₀, hp₀, rfl, rfl⟩) hball_eq

lemma connected_not_nonAdjSplit {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hconn : IsConnected S) : S ∉ NonAdjSplit n := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨⟨D, T⟩, hDT, rfl⟩
  simp only [NonAdjPairs, DomSet, TromSet, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powersetCard, Finset.subset_univ, true_and] at hDT
  rcases hDT with ⟨⟨⟨hDc, _⟩, ⟨hTc, _⟩⟩, hna⟩
  rcases Finset.card_pos.mp (by omega : 0 < D.card) with ⟨d, hd⟩
  rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨t, ht⟩
  have hsub : ∀ k, ball (D ∪ T) d k ⊆ D := by
    intro k
    induction k with
    | zero =>
      intro x hx; simp only [ball, Finset.mem_union_left _ hd, ↓reduceIte, Finset.mem_singleton] at hx
      subst hx; exact hd
    | succ k ih =>
      intro x hx; unfold ball at hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact ih h1
      · rcases Finset.mem_filter.mp h2 with ⟨hxDT, u, hu, hux⟩
        have huD := ih hu
        rcases Finset.mem_union.mp hxDT with hxD | hxT
        · exact hxD
        · exact absurd hux (hna u huD x hxT).2
  have ht_in : t ∈ ball (D ∪ T) d ((D ∪ T).card - 1) :=
    (hconn.2 d (Finset.mem_union_left _ hd)).symm ▸ Finset.mem_union_right _ ht
  exact (hna t (hsub _ ht_in) t ht).1 rfl

def pentFinset : Finset ℕ := pentMasks.toFinset

lemma mem_pentFinset (m : ℕ) : m ∈ pentFinset ↔ m ∈ pentMasks := List.mem_toFinset

lemma pentFinset_card : pentFinset.card = 63 := by
  unfold pentFinset; rw [List.toFinset_card_of_nodup pentMasks_nodup]; exact pentMasks_sums.1

lemma pentFinset_sum_add :
    (∑ m ∈ pentFinset, (maxRowMask m + maxColMask m)) = 240 := by
  unfold pentFinset; rw [← list_sum_map_eq_sum_toFinset pentMasks_nodup]; exact pentMasks_sums.2.1

lemma pentFinset_sum_mul :
    (∑ m ∈ pentFinset, (maxRowMask m * maxColMask m)) = 196 := by
  unfold pentFinset; rw [← list_sum_map_eq_sum_toFinset pentMasks_nodup]; exact pentMasks_sums.2.2

set_option maxHeartbeats 400000 in
lemma conn5_card {n : ℕ} (hn : 4 ≤ n) :
    ((Conn5 n).card : ℤ) = 63 * (n : ℤ) ^ 2 - 240 * (n : ℤ) + 196 := by
  let Pairs := pentFinset.sigma fun m => Finset.range (n - maxRowMask m) ×ˢ Finset.range (n - maxColMask m)
  have hcard_bij : (Conn5 n).card = Pairs.card := by
    symm
    refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
    · have hm : x.1 ∈ pentMasks := by
        simp only [Pairs, Finset.mem_sigma, mem_pentFinset] at hx
        exact hx.1
      have hrc : x.2.1 < n - maxRowMask x.1 ∧ x.2.2 < n - maxColMask x.1 := by
        simp only [Pairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
        exact hx.2
      have hprops := pentMask_unmask5_props hm
      have hlt : x.1 < 2 ^ 25 := by simpa using List.all_eq_true.mp pentMasks_lt x.1 hm
      have hmu : mask5 (unmask5 x.1) = x.1 := mask5_unmask5 hlt
      have hmr := (maxRowMask_spec hprops.2.1.1).1
      have hmc := (maxColMask_spec hprops.2.1.1).1
      rw [hmu] at hmr hmc
      exact shiftUp x.2.1 x.2.2 (unmask5 x.1)
        (fun p hp => by have := hmr p hp; omega)
        (fun p hp => by have := hmc p hp; omega)
    · intro x hx
      have hm : x.1 ∈ pentMasks := by
        simp only [Pairs, Finset.mem_sigma, mem_pentFinset] at hx; exact hx.1
      have hrc : x.2.1 < n - maxRowMask x.1 ∧ x.2.2 < n - maxColMask x.1 := by
        simp only [Pairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
        exact hx.2
      have hprops := pentMask_unmask5_props hm
      have hlt : x.1 < 2 ^ 25 := by simpa using List.all_eq_true.mp pentMasks_lt x.1 hm
      have hmu : mask5 (unmask5 x.1) = x.1 := mask5_unmask5 hlt
      have hmr := (maxRowMask_spec hprops.2.1.1).1
      have hmc := (maxColMask_spec hprops.2.1.1).1
      rw [hmu] at hmr hmc
      have hrx : ∀ p ∈ unmask5 x.1, x.2.1 + p.1.val < n := fun p hp => by have := hmr p hp; omega
      have hcx : ∀ p ∈ unmask5 x.1, x.2.2 + p.2.val < n := fun p hp => by have := hmc p hp; omega
      let Sx : Finset (Fin n × Fin n) := shiftUp x.2.1 x.2.2 (unmask5 x.1) hrx hcx
      have hconn' : IsConnected Sx := shiftUp_connected hprops.2.1
      have hcard5 : Sx.card = 5 := by
        dsimp [Sx]; rw [shiftUp_card, hprops.1]
      have hno1 : NoIso1 Sx := by
        intro u hu
        have hbal := hconn'.2 u hu
        have hne : ∃ v ∈ Sx, v ≠ u := by
          have : ({u} : Finset _).card < Sx.card := by simp [hcard5]
          rcases Finset.exists_mem_notMem_of_card_lt_card this with ⟨v, hv, hvu⟩
          exact ⟨v, hv, by simpa using hvu⟩
        rcases hne with ⟨v, hv, hvu⟩
        have hvbal : v ∈ ball Sx u 4 := by
          have h4 : v ∈ ball Sx u (Sx.card - 1) := hbal.symm ▸ hv
          rw [hcard5] at h4
          exact h4
        have hstep : ∀ k, (∃ w ∈ ball Sx u k, w ≠ u) →
            ∃ q ∈ Sx, Adj u q := by
          intro k
          induction k with
          | zero =>
            rintro ⟨w, hw, hwu⟩; simp only [ball, hu, ↓reduceIte, Finset.mem_singleton] at hw
            exact absurd hw hwu
          | succ k ih =>
            rintro ⟨w, hw, hwu⟩; unfold ball at hw
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact ih ⟨w, h1, hwu⟩
            · rcases Finset.mem_filter.mp h2 with ⟨hwS, z, hz, hzw⟩
              by_cases hzu : z = u
              · subst hzu; exact ⟨w, hwS, hzw⟩
              · exact ih ⟨z, hz, hzu⟩
        exact hstep 4 ⟨v, hvbal, hvu⟩
      simp only [Conn5, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨⟨hcard5, hno1⟩, connected_not_nonAdjSplit hconn'⟩
    · rintro ⟨m₁, r₁, c₁⟩ hx₁ ⟨m₂, r₂, c₂⟩ hx₂ heq
      have hm₁ : m₁ ∈ pentMasks := by simp only [Pairs, Finset.mem_sigma, mem_pentFinset] at hx₁; exact hx₁.1
      have hm₂ : m₂ ∈ pentMasks := by simp only [Pairs, Finset.mem_sigma, mem_pentFinset] at hx₂; exact hx₂.1
      have hrc₁ : r₁ < n - maxRowMask m₁ ∧ c₁ < n - maxColMask m₁ := by
        simp only [Pairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx₁; exact hx₁.2
      have hrc₂ : r₂ < n - maxRowMask m₂ ∧ c₂ < n - maxColMask m₂ := by
        simp only [Pairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx₂; exact hx₂.2
      have hp₁ := pentMask_unmask5_props hm₁
      have hp₂ := pentMask_unmask5_props hm₂
      have hlt₁ : m₁ < 2 ^ 25 := by simpa using List.all_eq_true.mp pentMasks_lt m₁ hm₁
      have hlt₂ : m₂ < 2 ^ 25 := by simpa using List.all_eq_true.mp pentMasks_lt m₂ hm₂
      have hr₁ : ∀ p ∈ unmask5 m₁, r₁ + p.1.val < n := fun p hp => by
        have h := (maxRowMask_spec hp₁.2.1.1).1 p hp; rw [mask5_unmask5 hlt₁] at h; omega
      have hc₁ : ∀ p ∈ unmask5 m₁, c₁ + p.2.val < n := fun p hp => by
        have h := (maxColMask_spec hp₁.2.1.1).1 p hp; rw [mask5_unmask5 hlt₁] at h; omega
      have hr₂ : ∀ p ∈ unmask5 m₂, r₂ + p.1.val < n := fun p hp => by
        have h := (maxRowMask_spec hp₂.2.1.1).1 p hp; rw [mask5_unmask5 hlt₂] at h; omega
      have hc₂ : ∀ p ∈ unmask5 m₂, c₂ + p.2.val < n := fun p hp => by
        have h := (maxColMask_spec hp₂.2.1.1).1 p hp; rw [mask5_unmask5 hlt₂] at h; omega
      change shiftUp r₁ c₁ (unmask5 m₁) hr₁ hc₁ = shiftUp r₂ c₂ (unmask5 m₂) hr₂ hc₂ at heq
      have hr_eq : r₁ = r₂ := by
        rcases hp₁.2.2.1 with ⟨p₁, hp1, hpr1⟩
        have hmem1 : ((⟨r₁ + p₁.1.val, hr₁ p₁ hp1⟩ : Fin n), (⟨c₁ + p₁.2.val, hc₁ p₁ hp1⟩ : Fin n)) ∈
            shiftUp r₂ c₂ (unmask5 m₂) hr₂ hc₂ := by
          rw [← heq]; exact mem_shiftUp.mpr ⟨p₁, hp1, rfl, rfl⟩
        rcases mem_shiftUp.mp hmem1 with ⟨q₂, _, hq2r, _⟩
        rcases hp₂.2.2.1 with ⟨p₂, hp2, hpr2⟩
        have hmem2 : ((⟨r₂ + p₂.1.val, hr₂ p₂ hp2⟩ : Fin n), (⟨c₂ + p₂.2.val, hc₂ p₂ hp2⟩ : Fin n)) ∈
            shiftUp r₁ c₁ (unmask5 m₁) hr₁ hc₁ := by
          rw [heq]; exact mem_shiftUp.mpr ⟨p₂, hp2, rfl, rfl⟩
        rcases mem_shiftUp.mp hmem2 with ⟨q₁, _, hq1r, _⟩
        dsimp at hq2r hq1r; omega
      have hc_eq : c₁ = c₂ := by
        rcases hp₁.2.2.2 with ⟨p₁, hp1, hpc1⟩
        have hmem1 : ((⟨r₁ + p₁.1.val, hr₁ p₁ hp1⟩ : Fin n), (⟨c₁ + p₁.2.val, hc₁ p₁ hp1⟩ : Fin n)) ∈
            shiftUp r₂ c₂ (unmask5 m₂) hr₂ hc₂ := by
          rw [← heq]; exact mem_shiftUp.mpr ⟨p₁, hp1, rfl, rfl⟩
        rcases mem_shiftUp.mp hmem1 with ⟨q₂, _, _, hq2c⟩
        rcases hp₂.2.2.2 with ⟨p₂, hp2, hpc2⟩
        have hmem2 : ((⟨r₂ + p₂.1.val, hr₂ p₂ hp2⟩ : Fin n), (⟨c₂ + p₂.2.val, hc₂ p₂ hp2⟩ : Fin n)) ∈
            shiftUp r₁ c₁ (unmask5 m₁) hr₁ hc₁ := by
          rw [heq]; exact mem_shiftUp.mpr ⟨p₂, hp2, rfl, rfl⟩
        rcases mem_shiftUp.mp hmem2 with ⟨q₁, _, _, hq1c⟩
        dsimp at hq2c hq1c; omega
      have hUeq : unmask5 m₁ = unmask5 m₂ := by
        ext p
        constructor
        · intro hp
          have hmem : ((⟨r₁ + p.1.val, hr₁ p hp⟩ : Fin n), (⟨c₁ + p.2.val, hc₁ p hp⟩ : Fin n)) ∈
              shiftUp r₂ c₂ (unmask5 m₂) hr₂ hc₂ := by
            rw [← heq]; exact mem_shiftUp.mpr ⟨p, hp, rfl, rfl⟩
          rcases mem_shiftUp.mp hmem with ⟨q, hq, hqr, hqc⟩
          dsimp at hqr hqc
          have : p = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rwa [this]
        · intro hp
          have hmem : ((⟨r₂ + p.1.val, hr₂ p hp⟩ : Fin n), (⟨c₂ + p.2.val, hc₂ p hp⟩ : Fin n)) ∈
              shiftUp r₁ c₁ (unmask5 m₁) hr₁ hc₁ := by
            rw [heq]; exact mem_shiftUp.mpr ⟨p, hp, rfl, rfl⟩
          rcases mem_shiftUp.mp hmem with ⟨q, hq, hqr, hqc⟩
          dsimp at hqr hqc
          have : p = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rwa [this]
      have hm_eq : m₁ = m₂ := by rw [← mask5_unmask5 hlt₁, ← mask5_unmask5 hlt₂, hUeq]
      subst hm_eq hr_eq hc_eq; rfl
    · intro S hS
      have hconn := conn5_isConnected hS
      have hcard5 : S.card = 5 := by
        simp only [Conn5, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard] at hS
        exact hS.1.1.2
      have hdiam : ∀ u ∈ S, ∀ v ∈ S,
          u.1.val ≤ v.1.val + 4 ∧ u.2.val ≤ v.2.val + 4 := by
        intro u hu v hv
        have hu_bal : u ∈ ball S v 4 := by
          have h4 : u ∈ ball S v (S.card - 1) := (hconn.2 v hv).symm ▸ hu
          rw [hcard5] at h4
          exact h4
        have hd := ball_dist S v 4 hu_bal
        omega
      let rows : Finset ℕ := S.image (fun p => p.1.val)
      let cols : Finset ℕ := S.image (fun p => p.2.val)
      have hrows_ne : rows.Nonempty := hconn.1.image _
      have hcols_ne : cols.Nonempty := hconn.1.image _
      let r0 := rows.min' hrows_ne
      let c0 := cols.min' hcols_ne
      have hr0_le : ∀ u ∈ S, r0 ≤ u.1.val := fun u hu =>
        Finset.min'_le rows u.1.val (Finset.mem_image_of_mem _ hu)
      have hc0_le : ∀ u ∈ S, c0 ≤ u.2.val := fun u hu =>
        Finset.min'_le cols u.2.val (Finset.mem_image_of_mem _ hu)
      have hr0_ex : ∃ u ∈ S, u.1.val = r0 := by
        have hm := Finset.min'_mem rows hrows_ne
        rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩; exact ⟨u, hu, heq⟩
      have hc0_ex : ∃ u ∈ S, u.2.val = c0 := by
        have hm := Finset.min'_mem cols hcols_ne
        rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩; exact ⟨u, hu, heq⟩
      have hr_lt5 : ∀ u ∈ S, u.1.val - r0 < 5 := by
        intro u hu; rcases hr0_ex with ⟨v, hv, hvr⟩
        have := (hdiam u hu v hv).1; omega
      have hc_lt5 : ∀ u ∈ S, u.2.val - c0 < 5 := by
        intro u hu; rcases hc0_ex with ⟨v, hv, hvc⟩
        have := (hdiam u hu v hv).2; omega
      let P : Finset (Fin 5 × Fin 5) :=
        S.attach.image fun ⟨u, hu⟩ => (⟨u.1.val - r0, hr_lt5 u hu⟩, ⟨u.2.val - c0, hc_lt5 u hu⟩)
      have hPmem : ∀ p : Fin 5 × Fin 5, p ∈ P ↔ ∃ u ∈ S, u.1.val = r0 + p.1.val ∧ u.2.val = c0 + p.2.val := by
        intro p
        simp only [P, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have := hr0_le u hu; have := hc0_le u hu
          exact ⟨u, hu, by dsimp; omega, by dsimp; omega⟩
        · rintro ⟨u, hu, h1, h2⟩
          exact ⟨u, hu, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
      have hPcard : P.card = 5 := by
        have hPeq : P.card = S.card := by
          unfold P
          rw [Finset.card_image_of_injective, Finset.card_attach]
          rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
          have h1 := congrArg (fun x : Fin 5 × Fin 5 => x.1.val) heq
          have h2 := congrArg (fun x : Fin 5 × Fin 5 => x.2.val) heq
          change u.1.val - r0 = v.1.val - r0 at h1
          change u.2.val - c0 = v.2.val - c0 at h2
          have := hr0_le u hu; have := hr0_le v hv; have := hc0_le u hu; have := hc0_le v hv
          exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        rw [hPeq, hcard5]
      have hPconn : IsConnected P := by
        rcases hconn.1 with ⟨u₀, hu₀⟩
        let g : (u : Fin n × Fin n) → u ∈ S → Fin 5 × Fin 5 :=
          fun u hu => (⟨u.1.val - r0, hr_lt5 u hu⟩, ⟨u.2.val - c0, hc_lt5 u hu⟩)
        have hbal : ∀ k, ∀ u (hu : u ∈ S), u ∈ ball S u₀ k → g u hu ∈ ball P (g u₀ hu₀) k := by
          intro k
          induction k with
          | zero =>
            intro u hu hmem
            simp only [ball, hu₀, ↓reduceIte, Finset.mem_singleton] at hmem
            subst hmem
            have hmem' : g u hu ∈ P := (hPmem _).mpr ⟨u, hu, by dsimp [g]; have := hr0_le u hu; omega,
              by dsimp [g]; have := hc0_le u hu; omega⟩
            simp [ball, hmem']
          | succ k ih =>
            intro u hu hmem
            unfold ball at hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact ball_mono _ _ k (ih u hu h1)
            · rcases Finset.mem_filter.mp h2 with ⟨_, w, hw, hwu⟩
              have hwS : w ∈ S := ball_subset S u₀ k hw
              unfold ball
              refine Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨(hPmem _).mpr ⟨u, hu, by dsimp [g]; have := hr0_le u hu; omega,
                  by dsimp [g]; have := hc0_le u hu; omega⟩,
                 g w hwS, ih w hwS hw, ?_⟩)
              rw [adj_iff_dist] at hwu ⊢
              have := hr0_le u hu; have := hr0_le w hwS; have := hc0_le u hu; have := hc0_le w hwS
              dsimp [g]; omega
        have hball_eq : ball P (g u₀ hu₀) (P.card - 1) = P := by
          apply Finset.Subset.antisymm (ball_subset _ _ _)
          intro p hp
          rcases (hPmem p).mp hp with ⟨u, hu, h1, h2⟩
          have hp_eq : p = g u hu := Prod.ext (Fin.ext (by dsimp [g]; omega)) (Fin.ext (by dsimp [g]; omega))
          rw [hp_eq]
          have hcard_eq : P.card - 1 = S.card - 1 := by omega
          rw [hcard_eq]
          exact hbal (S.card - 1) u hu ((hconn.2 u₀ hu₀).symm ▸ hu)
        exact isConnected_of_one ((hPmem _).mpr ⟨u₀, hu₀, by dsimp [g]; have := hr0_le u₀ hu₀; omega,
          by dsimp [g]; have := hc0_le u₀ hu₀; omega⟩) hball_eq
      have hProw0 : ∃ p ∈ P, p.1.val = 0 := by
        rcases hr0_ex with ⟨u, hu, hur⟩
        refine ⟨(⟨0, by omega⟩, ⟨u.2.val - c0, hc_lt5 u hu⟩), (hPmem _).mpr ⟨u, hu, by dsimp; omega, by dsimp; have := hc0_le u hu; omega⟩, rfl⟩
      have hPcol0 : ∃ p ∈ P, p.2.val = 0 := by
        rcases hc0_ex with ⟨u, hu, huc⟩
        refine ⟨(⟨u.1.val - r0, hr_lt5 u hu⟩, ⟨0, by omega⟩), (hPmem _).mpr ⟨u, hu, by dsimp; have := hr0_le u hu; omega, by dsimp; omega⟩, rfl⟩
      have hmP : mask5 P ∈ pentMasks := conn5_norm_mem_pentMasks hPcard hPconn hProw0 hPcol0
      have hmr_ex := (maxRowMask_spec hPconn.1).2
      have hmc_ex := (maxColMask_spec hPconn.1).2
      have hr0_lt : r0 < n - maxRowMask (mask5 P) := by
        rcases hmr_ex with ⟨p, hp, hpr⟩
        rcases (hPmem p).mp hp with ⟨u, _, h1, _⟩
        have := u.1.isLt; omega
      have hc0_lt : c0 < n - maxColMask (mask5 P) := by
        rcases hmc_ex with ⟨p, hp, hpc⟩
        rcases (hPmem p).mp hp with ⟨u, _, _, h2⟩
        have := u.2.isLt; omega
      refine ⟨⟨mask5 P, (r0, c0)⟩, ?_, ?_⟩
      · simp only [Pairs, Finset.mem_sigma, mem_pentFinset, Finset.mem_product, Finset.mem_range]
        exact ⟨hmP, hr0_lt, hc0_lt⟩
      · ext u
        dsimp only
        rw [mem_shiftUp, unmask5_mask5]
        constructor
        · rintro ⟨p, hp, h1, h2⟩
          rcases (hPmem p).mp hp with ⟨v, hv, hv1, hv2⟩
          have : u = v := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rwa [this]
        · intro hu
          have := hr0_le u hu; have := hc0_le u hu
          refine ⟨(⟨u.1.val - r0, hr_lt5 u hu⟩, ⟨u.2.val - c0, hc_lt5 u hu⟩),
            (hPmem _).mpr ⟨u, hu, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega, by dsimp; omega⟩
  rw [hcard_bij]
  have hpairs_card : (Pairs.card : ℤ) =
      ∑ m ∈ pentFinset, ((n : ℤ) - (maxRowMask m : ℤ)) * ((n : ℤ) - (maxColMask m : ℤ)) := by
    simp only [Pairs, Finset.card_sigma, Finset.card_product, Finset.card_range, Nat.cast_sum,
      Nat.cast_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ∈ pentMasks := (mem_pentFinset m).mp hm
    have hprops := pentMask_unmask5_props hm'
    have hlt : m < 2 ^ 25 := by simpa using List.all_eq_true.mp pentMasks_lt m hm'
    have hmr_le : maxRowMask m ≤ 4 := by
      rcases (maxRowMask_spec hprops.2.1.1).2 with ⟨p, _, hp⟩
      rw [mask5_unmask5 hlt] at hp; omega
    have hmc_le : maxColMask m ≤ 4 := by
      rcases (maxColMask_spec hprops.2.1.1).2 with ⟨p, _, hp⟩
      rw [mask5_unmask5 hlt] at hp; omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [hpairs_card]
  have hexpand : ∀ m ∈ pentFinset,
      ((n : ℤ) - (maxRowMask m : ℤ)) * ((n : ℤ) - (maxColMask m : ℤ)) =
      (n : ℤ) ^ 2 - ((maxRowMask m + maxColMask m : ℕ) : ℤ) * (n : ℤ) +
        ((maxRowMask m * maxColMask m : ℕ) : ℤ) := by
    intro m _; push_cast; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have h1 : pentFinset.card = 63 := pentFinset_card
  have h2 : (∑ m ∈ pentFinset, ((maxRowMask m + maxColMask m : ℕ) : ℤ)) = 240 := by
    rw [← Nat.cast_sum, pentFinset_sum_add]; norm_num
  have h3 : (∑ m ∈ pentFinset, ((maxRowMask m * maxColMask m : ℕ) : ℤ)) = 196 := by
    rw [← Nat.cast_sum, pentFinset_sum_mul]; norm_num
  rw [h1, h2, h3]
  norm_num

-- Certificates for TouchingDT
def domMasks5 : List ℕ :=
  ((List.range 5).flatMap fun r => (List.range 4).map fun c => 2 ^ (5 * r + c) + 2 ^ (5 * r + (c + 1))) ++
  ((List.range 4).flatMap fun r => (List.range 5).map fun c => 2 ^ (5 * r + c) + 2 ^ (5 * (r + 1) + c))

def tromMasks5 : List ℕ :=
  ((List.range 5).flatMap fun r => (List.range 3).map fun c =>
    2 ^ (5 * r + c) + 2 ^ (5 * r + (c + 1)) + 2 ^ (5 * r + (c + 2))) ++
  ((List.range 3).flatMap fun r => (List.range 5).map fun c =>
    2 ^ (5 * r + c) + 2 ^ (5 * (r + 1) + c) + 2 ^ (5 * (r + 2) + c)) ++
  ((List.range 4).flatMap fun r => (List.range 4).flatMap fun c =>
    [ 2 ^ (5 * r + c) + 2 ^ (5 * r + (c + 1)) + 2 ^ (5 * (r + 1) + c),
      2 ^ (5 * r + c) + 2 ^ (5 * r + (c + 1)) + 2 ^ (5 * (r + 1) + (c + 1)),
      2 ^ (5 * r + c) + 2 ^ (5 * (r + 1) + c) + 2 ^ (5 * (r + 1) + (c + 1)),
      2 ^ (5 * r + (c + 1)) + 2 ^ (5 * (r + 1) + c) + 2 ^ (5 * (r + 1) + (c + 1)) ])

def touchForDom (d : ℕ) : List ℕ :=
  tromMasks5.filter fun t =>
    ((expand5 d &&& t) != 0) && (((d ||| t) &&& 31) != 0) && (((d ||| t) &&& 1082401) != 0)

lemma domMasks5_nodup : domMasks5.Nodup := by decide
lemma tromMasks5_nodup : tromMasks5.Nodup := by decide
lemma touchForDom_nodup (d : ℕ) : (touchForDom d).Nodup := tromMasks5_nodup.filter _

lemma domMasks5_len : domMasks5.length = 40 := by decide
lemma tromMasks5_len : tromMasks5.length = 94 := by decide
lemma domMasks5_lt : domMasks5.all (fun m => m < 2 ^ 25) = true := by decide
lemma tromMasks5_lt : tromMasks5.all (fun m => m < 2 ^ 25) = true := by decide

lemma touchForDom_sums :
    (domMasks5.map fun d => (touchForDom d).length).sum = 172 ∧
    (domMasks5.map fun d => ((touchForDom d).map fun t => maxRowMask (d ||| t) + maxColMask (d ||| t)).sum).sum = 576 ∧
    (domMasks5.map fun d => ((touchForDom d).map fun t => maxRowMask (d ||| t) * maxColMask (d ||| t)).sum).sum = 416 := by
  decide

lemma domSet5_image_mask5 : (DomSet 5).image mask5 = domMasks5.toFinset := by
  have hsub : domMasks5.toFinset ⊆ (DomSet 5).image mask5 := by
    intro m hm
    rw [List.mem_toFinset] at hm
    have hlt : m < 2 ^ 25 := by simpa using List.all_eq_true.mp domMasks5_lt m hm
    refine Finset.mem_image.mpr ⟨unmask5 m, ?_, mask5_unmask5 hlt⟩
    -- Check directly from the definition of domMasks5!
    unfold domMasks5 at hm
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨r, hr, c, hc, rfl⟩ | ⟨r, hr, c, hc, rfl⟩
    · let p1 : Fin 5 × Fin 5 := (⟨r, hr⟩, ⟨c, by omega⟩)
      let p2 : Fin 5 × Fin 5 := (⟨r, hr⟩, ⟨c + 1, by omega⟩)
      have hne : p1 ≠ p2 := by intro h; have := congrArg (fun x => x.2.val) h; dsimp [p1, p2] at this; omega
      have hS : unmask5 (2 ^ (5 * r + c) + 2 ^ (5 * r + (c + 1))) = {p1, p2} := by
        have hm' : mask5 ({p1, p2} : Finset _) = 2 ^ (5 * r + c) + 2 ^ (5 * r + (c + 1)) := by
          simp [mask5, Finset.sum_pair hne, idx5, p1, p2]
        rw [← hm', unmask5_mask5]
      rw [hS]
      simp only [DomSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, IsDomino]
      exact ⟨Finset.card_pair hne, Finset.card_pair hne, p1, by simp, p2, by simp, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · let p1 : Fin 5 × Fin 5 := (⟨r, by omega⟩, ⟨c, hc⟩)
      let p2 : Fin 5 × Fin 5 := (⟨r + 1, by omega⟩, ⟨c, hc⟩)
      have hne : p1 ≠ p2 := by intro h; have := congrArg (fun x => x.1.val) h; dsimp [p1, p2] at this; omega
      have hS : unmask5 (2 ^ (5 * r + c) + 2 ^ (5 * (r + 1) + c)) = {p1, p2} := by
        have hm' : mask5 ({p1, p2} : Finset _) = 2 ^ (5 * r + c) + 2 ^ (5 * (r + 1) + c) := by
          simp [mask5, Finset.sum_pair hne, idx5, p1, p2]
        rw [← hm', unmask5_mask5]
      rw [hS]
      simp only [DomSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, IsDomino]
      exact ⟨Finset.card_pair hne, Finset.card_pair hne, p1, by simp, p2, by simp, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  have hcard1 : domMasks5.toFinset.card = 40 := by
    rw [List.toFinset_card_of_nodup domMasks5_nodup, domMasks5_len]
  have hcard2 : ((DomSet 5).image mask5).card = 40 := by
    rw [Finset.card_image_of_injective _ (fun A B h => by rw [← unmask5_mask5 A, ← unmask5_mask5 B, h]),
      domSet_card (by omega)]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

lemma tromSet5_image_mask5 : (TromSet 5).image mask5 = tromMasks5.toFinset := by
  have hsub : tromMasks5.toFinset ⊆ (TromSet 5).image mask5 := by
    intro m hm
    rw [List.mem_toFinset] at hm
    have hlt : m < 2 ^ 25 := by simpa using List.all_eq_true.mp tromMasks5_lt m hm
    refine Finset.mem_image.mpr ⟨unmask5 m, ?_, mask5_unmask5 hlt⟩
    have hmk : ∀ (a b c : Fin 5 × Fin 5), a ≠ b → a ≠ c → b ≠ c → Adj b a → Adj b c →
        unmask5 (2 ^ idx5 a + 2 ^ idx5 b + 2 ^ idx5 c) ∈ TromSet 5 := by
      intro a b c hab hac hbc hba hbc'
      have hmask : mask5 ({a, b, c} : Finset _) = 2 ^ idx5 a + 2 ^ idx5 b + 2 ^ idx5 c := by
        have hnot1 : a ∉ ({b, c} : Finset _) := by simp [hab, hac]
        rw [mask5, Finset.sum_insert hnot1, Finset.sum_pair hbc]; ring
      rw [← hmask, unmask5_mask5]
      have hcard : ({a, b, c} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      simp only [TromSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, IsTromino]
      refine ⟨hcard, hcard, b, by simp, fun p hp => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Or.inr hba
      · exact Or.inl rfl
      · exact Or.inr hbc'
    unfold tromMasks5 at hm
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with (⟨r, hr, c, hc, rfl⟩ | ⟨r, hr, c, hc, rfl⟩) | ⟨r, hr, c, hc, rfl | rfl | rfl | rfl⟩
    · exact hmk (⟨r, hr⟩, ⟨c, by omega⟩) (⟨r, hr⟩, ⟨c + 1, by omega⟩) (⟨r, hr⟩, ⟨c + 2, by omega⟩)
        (by intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega)
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact hmk (⟨r, by omega⟩, ⟨c, hc⟩) (⟨r + 1, by omega⟩, ⟨c, hc⟩) (⟨r + 2, by omega⟩, ⟨c, hc⟩)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (Or.inr ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩)
    · have := hmk (⟨r, by omega⟩, ⟨c + 1, by omega⟩) (⟨r, by omega⟩, ⟨c, by omega⟩) (⟨r + 1, by omega⟩, ⟨c, by omega⟩)
        (by intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩)
      simpa [idx5, add_comm, add_left_comm] using this
    · have := hmk (⟨r, by omega⟩, ⟨c, by omega⟩) (⟨r, by omega⟩, ⟨c + 1, by omega⟩) (⟨r + 1, by omega⟩, ⟨c + 1, by omega⟩)
        (by intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (Or.inl ⟨rfl, Or.inr rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩)
      simpa [idx5, add_comm, add_left_comm] using this
    · have := hmk (⟨r, by omega⟩, ⟨c, by omega⟩) (⟨r + 1, by omega⟩, ⟨c, by omega⟩) (⟨r + 1, by omega⟩, ⟨c + 1, by omega⟩)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega)
        (Or.inr ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inl rfl⟩)
      simpa [idx5, add_comm, add_left_comm] using this
    · have := hmk (⟨r, by omega⟩, ⟨c + 1, by omega⟩) (⟨r + 1, by omega⟩, ⟨c + 1, by omega⟩) (⟨r + 1, by omega⟩, ⟨c, by omega⟩)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.1.val) h; dsimp at this; omega)
        (by intro h; have := congrArg (fun x => x.2.val) h; dsimp at this; omega)
        (Or.inr ⟨rfl, Or.inr rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
      simpa [idx5, add_assoc, add_comm, add_left_comm] using this
  have hcard1 : tromMasks5.toFinset.card = 94 := by
    rw [List.toFinset_card_of_nodup tromMasks5_nodup, tromMasks5_len]
  have hcard2 : ((TromSet 5).image mask5).card = 94 := by
    rw [Finset.card_image_of_injective _ (fun A B h => by rw [← unmask5_mask5 A, ← unmask5_mask5 B, h]),
      tromSet_card (by omega)]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

def touchFinset : Finset (ℕ × ℕ) :=
  (domMasks5.toFinset.sigma fun d => (touchForDom d).toFinset).image fun x => (x.1, x.2)

lemma mem_touchFinset (p : ℕ × ℕ) :
    p ∈ touchFinset ↔ p.1 ∈ domMasks5 ∧ p.2 ∈ touchForDom p.1 := by
  rcases p with ⟨d, t⟩
  simp only [touchFinset, Finset.mem_image, Finset.mem_sigma, List.mem_toFinset]
  constructor
  · rintro ⟨⟨d', t'⟩, ⟨hd, ht⟩, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hd, ht⟩
  · rintro ⟨hd, ht⟩
    exact ⟨⟨d, t⟩, ⟨hd, ht⟩, rfl⟩

lemma sum_touchFinset (f : ℕ → ℕ → ℕ) :
    (∑ p ∈ touchFinset, f p.1 p.2) =
      (domMasks5.map fun d => ((touchForDom d).map fun t => f d t).sum).sum := by
  unfold touchFinset
  rw [Finset.sum_image (by rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)]
  rw [Finset.sum_sigma, list_sum_map_eq_sum_toFinset domMasks5_nodup]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [list_sum_map_eq_sum_toFinset (touchForDom_nodup d)]

lemma touchFinset_card : touchFinset.card = 172 := by
  have h1 : touchFinset.card = ∑ p ∈ touchFinset, (1 : ℕ) := by simp
  rw [h1, sum_touchFinset (fun _ _ => 1)]
  have hmap : ∀ d, ((touchForDom d).map fun _ => (1 : ℕ)).sum = (touchForDom d).length := fun d => by simp
  simp_rw [hmap]
  exact touchForDom_sums.1

lemma touchFinset_sum_add :
    (∑ p ∈ touchFinset, (maxRowMask (p.1 ||| p.2) + maxColMask (p.1 ||| p.2))) = 576 := by
  rw [sum_touchFinset (fun d t => maxRowMask (d ||| t) + maxColMask (d ||| t))]
  exact touchForDom_sums.2.1

lemma touchFinset_sum_mul :
    (∑ p ∈ touchFinset, (maxRowMask (p.1 ||| p.2) * maxColMask (p.1 ||| p.2))) = 416 := by
  rw [sum_touchFinset (fun d t => maxRowMask (d ||| t) * maxColMask (d ||| t))]
  exact touchForDom_sums.2.2

lemma touchFinset_props {p : ℕ × ℕ} (hp : p ∈ touchFinset) :
    p.1 < 2 ^ 25 ∧ p.2 < 2 ^ 25 ∧ unmask5 p.1 ∈ DomSet 5 ∧ unmask5 p.2 ∈ TromSet 5 ∧
    ¬ NonAdj (unmask5 p.1) (unmask5 p.2) ∧
    (∃ x ∈ unmask5 p.1 ∪ unmask5 p.2, x.1.val = 0) ∧
    (∃ x ∈ unmask5 p.1 ∪ unmask5 p.2, x.2.val = 0) ∧
    (unmask5 p.1 ∪ unmask5 p.2).Nonempty := by
  rcases p with ⟨d, t⟩
  rcases (mem_touchFinset (d, t)).mp hp with ⟨hd, ht⟩
  unfold touchForDom at ht
  simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at ht
  rcases ht with ⟨ht, ⟨htouch, hrow⟩, hcol⟩
  have hdlt : d < 2 ^ 25 := by simpa using List.all_eq_true.mp domMasks5_lt d hd
  have htlt : t < 2 ^ 25 := by simpa using List.all_eq_true.mp tromMasks5_lt t ht
  have hD5 : unmask5 d ∈ DomSet 5 := by
    have : d ∈ (DomSet 5).image mask5 := by rw [domSet5_image_mask5]; exact List.mem_toFinset.mpr hd
    rcases Finset.mem_image.mp this with ⟨D, hD, hDeq⟩
    rw [← hDeq, unmask5_mask5]
    exact hD
  have hT5 : unmask5 t ∈ TromSet 5 := by
    have : t ∈ (TromSet 5).image mask5 := by rw [tromSet5_image_mask5]; exact List.mem_toFinset.mpr ht
    rcases Finset.mem_image.mp this with ⟨T, hT, hTeq⟩
    rw [← hTeq, unmask5_mask5]
    exact hT
  have hmd : mask5 (unmask5 d) = d := mask5_unmask5 hdlt
  have hmt : mask5 (unmask5 t) = t := mask5_unmask5 htlt
  have hna : ¬ NonAdj (unmask5 d) (unmask5 t) := by
    rw [touches_iff_expand5, hmd, hmt]; exact htouch
  have hmu : mask5 (unmask5 d ∪ unmask5 t) = d ||| t := by rw [mask5_union, hmd, hmt]
  have hr0 : ∃ x ∈ unmask5 d ∪ unmask5 t, x.1.val = 0 := by rw [minRow_zero_iff, hmu]; exact hrow
  have hc0 : ∃ x ∈ unmask5 d ∪ unmask5 t, x.2.val = 0 := by rw [minCol_zero_iff, hmu]; exact hcol
  rcases hr0 with ⟨x0, hx0, hx0r⟩
  exact ⟨hdlt, htlt, hD5, hT5, hna, ⟨x0, hx0, hx0r⟩, hc0, ⟨x0, hx0⟩⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
lemma touchingDT_card {n : ℕ} (hn : 4 ≤ n) :
    ((TouchingDT n).card : ℤ) = 172 * (n : ℤ) ^ 2 - 576 * (n : ℤ) + 416 := by
  let Pairs := touchFinset.sigma fun p =>
    Finset.range (n - maxRowMask (p.1 ||| p.2)) ×ˢ Finset.range (n - maxColMask (p.1 ||| p.2))
  have hcard_bij : (TouchingDT n).card = Pairs.card := by
    symm
    refine Finset.card_bij (fun x hx => ?_) ?_ ?_ ?_
    · have hp : x.1 ∈ touchFinset := by
        simp only [Pairs, Finset.mem_sigma] at hx; exact hx.1
      have hrc : x.2.1 < n - maxRowMask (x.1.1 ||| x.1.2) ∧ x.2.2 < n - maxColMask (x.1.1 ||| x.1.2) := by
        simp only [Pairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx; exact hx.2
      have hpr := touchFinset_props hp
      have hmu : mask5 (unmask5 x.1.1 ∪ unmask5 x.1.2) = x.1.1 ||| x.1.2 := by
        rw [mask5_union, mask5_unmask5 hpr.1, mask5_unmask5 hpr.2.1]
      have hmr := (maxRowMask_spec hpr.2.2.2.2.2.2.2).1
      have hmc := (maxColMask_spec hpr.2.2.2.2.2.2.2).1
      rw [hmu] at hmr hmc
      exact (shiftUp x.2.1 x.2.2 (unmask5 x.1.1)
          (fun q hq => by have := hmr q (Finset.mem_union_left _ hq); omega)
          (fun q hq => by have := hmc q (Finset.mem_union_left _ hq); omega),
        shiftUp x.2.1 x.2.2 (unmask5 x.1.2)
          (fun q hq => by have := hmr q (Finset.mem_union_right _ hq); omega)
          (fun q hq => by have := hmc q (Finset.mem_union_right _ hq); omega))
    · intro x hx
      have hp : x.1 ∈ touchFinset := by
        simp only [Pairs, Finset.mem_sigma] at hx; exact hx.1
      have hrc : x.2.1 < n - maxRowMask (x.1.1 ||| x.1.2) ∧ x.2.2 < n - maxColMask (x.1.1 ||| x.1.2) := by
        simp only [Pairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx; exact hx.2
      have hpr := touchFinset_props hp
      have hmu : mask5 (unmask5 x.1.1 ∪ unmask5 x.1.2) = x.1.1 ||| x.1.2 := by
        rw [mask5_union, mask5_unmask5 hpr.1, mask5_unmask5 hpr.2.1]
      have hmr := (maxRowMask_spec hpr.2.2.2.2.2.2.2).1
      have hmc := (maxColMask_spec hpr.2.2.2.2.2.2.2).1
      rw [hmu] at hmr hmc
      have hrD : ∀ q ∈ unmask5 x.1.1, x.2.1 + q.1.val < n := fun q hq => by have := hmr q (Finset.mem_union_left _ hq); omega
      have hcD : ∀ q ∈ unmask5 x.1.1, x.2.2 + q.2.val < n := fun q hq => by have := hmc q (Finset.mem_union_left _ hq); omega
      have hrT : ∀ q ∈ unmask5 x.1.2, x.2.1 + q.1.val < n := fun q hq => by have := hmr q (Finset.mem_union_right _ hq); omega
      have hcT : ∀ q ∈ unmask5 x.1.2, x.2.2 + q.2.val < n := fun q hq => by have := hmc q (Finset.mem_union_right _ hq); omega
      have hD5 := hpr.2.2.1
      have hT5 := hpr.2.2.2.1
      simp only [DomSet, TromSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hD5 hT5
      simp only [TouchingDT, DomSet, TromSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine ⟨by rw [shiftUp_card, hD5.1], by rw [shiftUp_card, hD5.1], ?_⟩
        rcases hD5.2.2 with ⟨u, hu, v, hv, huv⟩
        exact ⟨(⟨x.2.1 + u.1.val, hrD u hu⟩, ⟨x.2.2 + u.2.val, hcD u hu⟩),
          mem_shiftUp.mpr ⟨u, hu, rfl, rfl⟩,
          (⟨x.2.1 + v.1.val, hrD v hv⟩, ⟨x.2.2 + v.2.val, hcD v hv⟩),
          mem_shiftUp.mpr ⟨v, hv, rfl, rfl⟩,
          (shiftUp_adj (hr := hrD) (hc := hcD) hu hv).mpr huv⟩
      · refine ⟨by rw [shiftUp_card, hT5.1], by rw [shiftUp_card, hT5.1], ?_⟩
        rcases hT5.2.2 with ⟨c, hc, hcadj⟩
        refine ⟨(⟨x.2.1 + c.1.val, hrT c hc⟩, ⟨x.2.2 + c.2.val, hcT c hc⟩),
          mem_shiftUp.mpr ⟨c, hc, rfl, rfl⟩, fun u hu => ?_⟩
        rcases mem_shiftUp.mp hu with ⟨q, hq, h1, h2⟩
        rcases hcadj q hq with rfl | hcq
        · left; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        · right
          have hu_eq : u = (⟨x.2.1 + q.1.val, hrT q hq⟩, ⟨x.2.2 + q.2.val, hcT q hq⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
          rw [hu_eq]
          exact (shiftUp_adj (hr := hrT) (hc := hcT) hc hq).mpr hcq
      · intro hna
        apply hpr.2.2.2.2.1
        intro u hu v hv
        have h := hna (⟨x.2.1 + u.1.val, hrD u hu⟩, ⟨x.2.2 + u.2.val, hcD u hu⟩)
          (mem_shiftUp.mpr ⟨u, hu, rfl, rfl⟩)
          (⟨x.2.1 + v.1.val, hrT v hv⟩, ⟨x.2.2 + v.2.val, hcT v hv⟩)
          (mem_shiftUp.mpr ⟨v, hv, rfl, rfl⟩)
        refine ⟨fun heq => h.1 (by subst heq; rfl), fun hadj => h.2 ?_⟩
        rw [adj_iff_dist] at hadj ⊢; dsimp; omega
    · rintro ⟨⟨d₁, t₁⟩, r₁, c₁⟩ hx₁ ⟨⟨d₂, t₂⟩, r₂, c₂⟩ hx₂ heq
      have hp₁ : (d₁, t₁) ∈ touchFinset := by simp only [Pairs, Finset.mem_sigma] at hx₁; exact hx₁.1
      have hp₂ : (d₂, t₂) ∈ touchFinset := by simp only [Pairs, Finset.mem_sigma] at hx₂; exact hx₂.1
      have hrc₁ : r₁ < n - maxRowMask (d₁ ||| t₁) ∧ c₁ < n - maxColMask (d₁ ||| t₁) := by
        simp only [Pairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx₁; exact hx₁.2
      have hrc₂ : r₂ < n - maxRowMask (d₂ ||| t₂) ∧ c₂ < n - maxColMask (d₂ ||| t₂) := by
        simp only [Pairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx₂; exact hx₂.2
      have hpr₁ := touchFinset_props hp₁
      have hpr₂ := touchFinset_props hp₂
      have hmu₁ : mask5 (unmask5 d₁ ∪ unmask5 t₁) = d₁ ||| t₁ := by rw [mask5_union, mask5_unmask5 hpr₁.1, mask5_unmask5 hpr₁.2.1]
      have hmu₂ : mask5 (unmask5 d₂ ∪ unmask5 t₂) = d₂ ||| t₂ := by rw [mask5_union, mask5_unmask5 hpr₂.1, mask5_unmask5 hpr₂.2.1]
      have hrD₁ : ∀ q ∈ unmask5 d₁, r₁ + q.1.val < n := fun q hq => by
        have h := (maxRowMask_spec hpr₁.2.2.2.2.2.2.2).1 q (Finset.mem_union_left _ hq); rw [hmu₁] at h; omega
      have hcD₁ : ∀ q ∈ unmask5 d₁, c₁ + q.2.val < n := fun q hq => by
        have h := (maxColMask_spec hpr₁.2.2.2.2.2.2.2).1 q (Finset.mem_union_left _ hq); rw [hmu₁] at h; omega
      have hrT₁ : ∀ q ∈ unmask5 t₁, r₁ + q.1.val < n := fun q hq => by
        have h := (maxRowMask_spec hpr₁.2.2.2.2.2.2.2).1 q (Finset.mem_union_right _ hq); rw [hmu₁] at h; omega
      have hcT₁ : ∀ q ∈ unmask5 t₁, c₁ + q.2.val < n := fun q hq => by
        have h := (maxColMask_spec hpr₁.2.2.2.2.2.2.2).1 q (Finset.mem_union_right _ hq); rw [hmu₁] at h; omega
      have hrD₂ : ∀ q ∈ unmask5 d₂, r₂ + q.1.val < n := fun q hq => by
        have h := (maxRowMask_spec hpr₂.2.2.2.2.2.2.2).1 q (Finset.mem_union_left _ hq); rw [hmu₂] at h; omega
      have hcD₂ : ∀ q ∈ unmask5 d₂, c₂ + q.2.val < n := fun q hq => by
        have h := (maxColMask_spec hpr₂.2.2.2.2.2.2.2).1 q (Finset.mem_union_left _ hq); rw [hmu₂] at h; omega
      have hrT₂ : ∀ q ∈ unmask5 t₂, r₂ + q.1.val < n := fun q hq => by
        have h := (maxRowMask_spec hpr₂.2.2.2.2.2.2.2).1 q (Finset.mem_union_right _ hq); rw [hmu₂] at h; omega
      have hcT₂ : ∀ q ∈ unmask5 t₂, c₂ + q.2.val < n := fun q hq => by
        have h := (maxColMask_spec hpr₂.2.2.2.2.2.2.2).1 q (Finset.mem_union_right _ hq); rw [hmu₂] at h; omega
      have heqD : shiftUp r₁ c₁ (unmask5 d₁) hrD₁ hcD₁ = shiftUp r₂ c₂ (unmask5 d₂) hrD₂ hcD₂ :=
        congrArg Prod.fst heq
      have heqT : shiftUp r₁ c₁ (unmask5 t₁) hrT₁ hcT₁ = shiftUp r₂ c₂ (unmask5 t₂) hrT₂ hcT₂ :=
        congrArg Prod.snd heq
      have hr_eq : r₁ = r₂ := by
        have hle1 : r₂ ≤ r₁ := by
          rcases hpr₁.2.2.2.2.2.1 with ⟨p, hp, hpr⟩
          rcases Finset.mem_union.mp hp with hpD | hpT
          · have hm : ((⟨r₁ + p.1.val, hrD₁ p hpD⟩ : Fin n), (⟨c₁ + p.2.val, hcD₁ p hpD⟩ : Fin n)) ∈
                shiftUp r₂ c₂ (unmask5 d₂) hrD₂ hcD₂ := by
              rw [← heqD]; exact mem_shiftUp.mpr ⟨p, hpD, rfl, rfl⟩
            rcases mem_shiftUp.mp hm with ⟨q, _, hqr, _⟩; dsimp at hqr; omega
          · have hm : ((⟨r₁ + p.1.val, hrT₁ p hpT⟩ : Fin n), (⟨c₁ + p.2.val, hcT₁ p hpT⟩ : Fin n)) ∈
                shiftUp r₂ c₂ (unmask5 t₂) hrT₂ hcT₂ := by
              rw [← heqT]; exact mem_shiftUp.mpr ⟨p, hpT, rfl, rfl⟩
            rcases mem_shiftUp.mp hm with ⟨q, _, hqr, _⟩; dsimp at hqr; omega
        have hle2 : r₁ ≤ r₂ := by
          rcases hpr₂.2.2.2.2.2.1 with ⟨p, hp, hpr⟩
          rcases Finset.mem_union.mp hp with hpD | hpT
          · have hm : ((⟨r₂ + p.1.val, hrD₂ p hpD⟩ : Fin n), (⟨c₂ + p.2.val, hcD₂ p hpD⟩ : Fin n)) ∈
                shiftUp r₁ c₁ (unmask5 d₁) hrD₁ hcD₁ := by
              rw [heqD]; exact mem_shiftUp.mpr ⟨p, hpD, rfl, rfl⟩
            rcases mem_shiftUp.mp hm with ⟨q, _, hqr, _⟩; dsimp at hqr; omega
          · have hm : ((⟨r₂ + p.1.val, hrT₂ p hpT⟩ : Fin n), (⟨c₂ + p.2.val, hcT₂ p hpT⟩ : Fin n)) ∈
                shiftUp r₁ c₁ (unmask5 t₁) hrT₁ hcT₁ := by
              rw [heqT]; exact mem_shiftUp.mpr ⟨p, hpT, rfl, rfl⟩
            rcases mem_shiftUp.mp hm with ⟨q, _, hqr, _⟩; dsimp at hqr; omega
        omega
      have hc_eq : c₁ = c₂ := by
        have hle1 : c₂ ≤ c₁ := by
          rcases hpr₁.2.2.2.2.2.2.1 with ⟨p, hp, hpc⟩
          rcases Finset.mem_union.mp hp with hpD | hpT
          · have hm : ((⟨r₁ + p.1.val, hrD₁ p hpD⟩ : Fin n), (⟨c₁ + p.2.val, hcD₁ p hpD⟩ : Fin n)) ∈
                shiftUp r₂ c₂ (unmask5 d₂) hrD₂ hcD₂ := by
              rw [← heqD]; exact mem_shiftUp.mpr ⟨p, hpD, rfl, rfl⟩
            rcases mem_shiftUp.mp hm with ⟨q, _, _, hqc⟩; dsimp at hqc; omega
          · have hm : ((⟨r₁ + p.1.val, hrT₁ p hpT⟩ : Fin n), (⟨c₁ + p.2.val, hcT₁ p hpT⟩ : Fin n)) ∈
                shiftUp r₂ c₂ (unmask5 t₂) hrT₂ hcT₂ := by
              rw [← heqT]; exact mem_shiftUp.mpr ⟨p, hpT, rfl, rfl⟩
            rcases mem_shiftUp.mp hm with ⟨q, _, _, hqc⟩; dsimp at hqc; omega
        have hle2 : c₁ ≤ c₂ := by
          rcases hpr₂.2.2.2.2.2.2.1 with ⟨p, hp, hpc⟩
          rcases Finset.mem_union.mp hp with hpD | hpT
          · have hm : ((⟨r₂ + p.1.val, hrD₂ p hpD⟩ : Fin n), (⟨c₂ + p.2.val, hcD₂ p hpD⟩ : Fin n)) ∈
                shiftUp r₁ c₁ (unmask5 d₁) hrD₁ hcD₁ := by
              rw [heqD]; exact mem_shiftUp.mpr ⟨p, hpD, rfl, rfl⟩
            rcases mem_shiftUp.mp hm with ⟨q, _, _, hqc⟩; dsimp at hqc; omega
          · have hm : ((⟨r₂ + p.1.val, hrT₂ p hpT⟩ : Fin n), (⟨c₂ + p.2.val, hcT₂ p hpT⟩ : Fin n)) ∈
                shiftUp r₁ c₁ (unmask5 t₁) hrT₁ hcT₁ := by
              rw [heqT]; exact mem_shiftUp.mpr ⟨p, hpT, rfl, rfl⟩
            rcases mem_shiftUp.mp hm with ⟨q, _, _, hqc⟩; dsimp at hqc; omega
        omega
      have hUeq : ∀ (A B : Finset (Fin 5 × Fin 5))
          {hrA : ∀ p ∈ A, r₁ + p.1.val < n} {hcA : ∀ p ∈ A, c₁ + p.2.val < n}
          {hrB : ∀ p ∈ B, r₂ + p.1.val < n} {hcB : ∀ p ∈ B, c₂ + p.2.val < n},
          shiftUp r₁ c₁ A hrA hcA = shiftUp r₂ c₂ B hrB hcB → A = B := by
        intro A B hrA hcA hrB hcB hAB
        ext p
        constructor
        · intro hp
          have hm : (⟨r₁ + p.1.val, hrA p hp⟩, ⟨c₁ + p.2.val, hcA p hp⟩) ∈ shiftUp r₂ c₂ B hrB hcB := by
            rw [← hAB]; exact mem_shiftUp.mpr ⟨p, hp, rfl, rfl⟩
          rcases mem_shiftUp.mp hm with ⟨q, hq, h1, h2⟩; dsimp at h1 h2
          have : p = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)); rwa [this]
        · intro hp
          have hm : (⟨r₂ + p.1.val, hrB p hp⟩, ⟨c₂ + p.2.val, hcB p hp⟩) ∈ shiftUp r₁ c₁ A hrA hcA := by
            rw [hAB]; exact mem_shiftUp.mpr ⟨p, hp, rfl, rfl⟩
          rcases mem_shiftUp.mp hm with ⟨q, hq, h1, h2⟩; dsimp at h1 h2
          have : p = q := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)); rwa [this]
      have hd_eq : d₁ = d₂ := by
        have := hUeq _ _ heqD
        rw [← mask5_unmask5 (m := d₁) hpr₁.1, ← mask5_unmask5 (m := d₂) hpr₂.1, this]
      have ht_eq : t₁ = t₂ := by
        have := hUeq _ _ heqT
        rw [← mask5_unmask5 (m := t₁) hpr₁.2.1, ← mask5_unmask5 (m := t₂) hpr₂.2.1, this]
      subst hd_eq ht_eq hr_eq hc_eq; rfl
    · rintro ⟨D, T⟩ hDT
      have hconn_le := touchingDT_union_connected hDT
      set U := D ∪ T
      have hdiam : ∀ u ∈ U, ∀ v ∈ U, u.1.val ≤ v.1.val + 4 ∧ u.2.val ≤ v.2.val + 4 := by
        intro u hu v hv
        have hu_bal : u ∈ ball U v (U.card - 1) := (hconn_le.1.2 v hv).symm ▸ hu
        have hd := ball_dist U v (U.card - 1) hu_bal
        have := hconn_le.2; omega
      let rows : Finset ℕ := U.image (fun p => p.1.val)
      let cols : Finset ℕ := U.image (fun p => p.2.val)
      let r0 := rows.min' (hconn_le.1.1.image _)
      let c0 := cols.min' (hconn_le.1.1.image _)
      have hr0_le : ∀ u ∈ U, r0 ≤ u.1.val := fun u hu =>
        Finset.min'_le rows u.1.val (Finset.mem_image_of_mem _ hu)
      have hc0_le : ∀ u ∈ U, c0 ≤ u.2.val := fun u hu =>
        Finset.min'_le cols u.2.val (Finset.mem_image_of_mem _ hu)
      have hr0_ex : ∃ u ∈ U, u.1.val = r0 := by
        rcases Finset.mem_image.mp (Finset.min'_mem rows (hconn_le.1.1.image _)) with ⟨u, hu, heq⟩
        exact ⟨u, hu, heq⟩
      have hc0_ex : ∃ u ∈ U, u.2.val = c0 := by
        rcases Finset.mem_image.mp (Finset.min'_mem cols (hconn_le.1.1.image _)) with ⟨u, hu, heq⟩
        exact ⟨u, hu, heq⟩
      have hr_lt5 : ∀ u ∈ U, u.1.val - r0 < 5 := by
        intro u hu; rcases hr0_ex with ⟨v, hv, hvr⟩; have := (hdiam u hu v hv).1; omega
      have hc_lt5 : ∀ u ∈ U, u.2.val - c0 < 5 := by
        intro u hu; rcases hc0_ex with ⟨v, hv, hvc⟩; have := (hdiam u hu v hv).2; omega
      let D0 : Finset (Fin 5 × Fin 5) :=
        D.attach.image fun ⟨u, hu⟩ => (⟨u.1.val - r0, hr_lt5 u (Finset.mem_union_left _ hu)⟩,
          ⟨u.2.val - c0, hc_lt5 u (Finset.mem_union_left _ hu)⟩)
      let T0 : Finset (Fin 5 × Fin 5) :=
        T.attach.image fun ⟨u, hu⟩ => (⟨u.1.val - r0, hr_lt5 u (Finset.mem_union_right _ hu)⟩,
          ⟨u.2.val - c0, hc_lt5 u (Finset.mem_union_right _ hu)⟩)
      have hD0_mem : ∀ p, p ∈ D0 ↔ ∃ u ∈ D, u.1.val = r0 + p.1.val ∧ u.2.val = c0 + p.2.val := by
        intro p; simp only [D0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have := hr0_le u (Finset.mem_union_left _ hu); have := hc0_le u (Finset.mem_union_left _ hu)
          exact ⟨u, hu, by dsimp; omega, by dsimp; omega⟩
        · rintro ⟨u, hu, h1, h2⟩
          exact ⟨u, hu, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
      have hT0_mem : ∀ p, p ∈ T0 ↔ ∃ u ∈ T, u.1.val = r0 + p.1.val ∧ u.2.val = c0 + p.2.val := by
        intro p; simp only [T0, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have := hr0_le u (Finset.mem_union_right _ hu); have := hc0_le u (Finset.mem_union_right _ hu)
          exact ⟨u, hu, by dsimp; omega, by dsimp; omega⟩
        · rintro ⟨u, hu, h1, h2⟩
          exact ⟨u, hu, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
      have hDT' := hDT
      simp only [TouchingDT, DomSet, TromSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at hDT'
      have hD0_in : D0 ∈ DomSet 5 := by
        have hcD0 : D0.card = 2 := by
          have hDeq : D0.card = D.card := by
            unfold D0
            rw [Finset.card_image_of_injective, Finset.card_attach]
            rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
            have h1 := congrArg (fun x : Fin 5 × Fin 5 => x.1.val) heq
            have h2 := congrArg (fun x : Fin 5 × Fin 5 => x.2.val) heq
            change u.1.val - r0 = v.1.val - r0 at h1
            change u.2.val - c0 = v.2.val - c0 at h2
            have := hr0_le u (Finset.mem_union_left _ hu); have := hr0_le v (Finset.mem_union_left _ hv)
            have := hc0_le u (Finset.mem_union_left _ hu); have := hc0_le v (Finset.mem_union_left _ hv)
            exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
          rw [hDeq, hDT'.1.1.1]
        simp only [DomSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, IsDomino]
        rcases hDT'.1.1.2.2 with ⟨u, hu, v, hv, huv⟩
        have huU := Finset.mem_union_left T hu; have hvU := Finset.mem_union_left T hv
        refine ⟨hcD0, hcD0,
          (⟨u.1.val - r0, hr_lt5 u huU⟩, ⟨u.2.val - c0, hc_lt5 u huU⟩),
          (hD0_mem _).mpr ⟨u, hu, by dsimp; have := hr0_le u huU; omega, by dsimp; have := hc0_le u huU; omega⟩,
          (⟨v.1.val - r0, hr_lt5 v hvU⟩, ⟨v.2.val - c0, hc_lt5 v hvU⟩),
          (hD0_mem _).mpr ⟨v, hv, by dsimp; have := hr0_le v hvU; omega, by dsimp; have := hc0_le v hvU; omega⟩, ?_⟩
        rw [adj_iff_dist] at huv ⊢
        have := hr0_le u huU; have := hr0_le v hvU; have := hc0_le u huU; have := hc0_le v hvU
        dsimp; omega
      have hT0_in : T0 ∈ TromSet 5 := by
        have hcT0 : T0.card = 3 := by
          have hTeq : T0.card = T.card := by
            unfold T0
            rw [Finset.card_image_of_injective, Finset.card_attach]
            rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
            have h1 := congrArg (fun x : Fin 5 × Fin 5 => x.1.val) heq
            have h2 := congrArg (fun x : Fin 5 × Fin 5 => x.2.val) heq
            change u.1.val - r0 = v.1.val - r0 at h1
            change u.2.val - c0 = v.2.val - c0 at h2
            have := hr0_le u (Finset.mem_union_right _ hu); have := hr0_le v (Finset.mem_union_right _ hv)
            have := hc0_le u (Finset.mem_union_right _ hu); have := hc0_le v (Finset.mem_union_right _ hv)
            exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
          rw [hTeq, hDT'.1.2.1]
        simp only [TromSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, IsTromino]
        rcases hDT'.1.2.2.2 with ⟨c, hc, hcadj⟩
        have hcU := Finset.mem_union_right D hc
        refine ⟨hcT0, hcT0, (⟨c.1.val - r0, hr_lt5 c hcU⟩, ⟨c.2.val - c0, hc_lt5 c hcU⟩),
          (hT0_mem _).mpr ⟨c, hc, by dsimp; have := hr0_le c hcU; omega, by dsimp; have := hc0_le c hcU; omega⟩,
          fun p hp => ?_⟩
        rcases (hT0_mem p).mp hp with ⟨q, hq, h1, h2⟩
        rcases hcadj q hq with rfl | hcq
        · left; exact Prod.ext (Fin.ext (by dsimp; have := hr0_le q hcU; omega)) (Fin.ext (by dsimp; have := hc0_le q hcU; omega))
        · right; rw [adj_iff_dist] at hcq ⊢
          have := hr0_le c hcU; have := hc0_le c hcU; dsimp; omega
      have hmD0 : mask5 D0 ∈ domMasks5 := by
        rw [← List.mem_toFinset, ← domSet5_image_mask5]; exact Finset.mem_image_of_mem _ hD0_in
      have hmT0 : mask5 T0 ∈ tromMasks5 := by
        rw [← List.mem_toFinset, ← tromSet5_image_mask5]; exact Finset.mem_image_of_mem _ hT0_in
      have hna0 : ¬ NonAdj D0 T0 := by
        intro hna; apply hDT'.2
        intro u hu v hv
        have huU := Finset.mem_union_left T hu; have hvU := Finset.mem_union_right D hv
        have := hr0_le u huU; have := hr0_le v hvU; have := hc0_le u huU; have := hc0_le v hvU
        let pu : Fin 5 × Fin 5 := (⟨u.1.val - r0, hr_lt5 u huU⟩, ⟨u.2.val - c0, hc_lt5 u huU⟩)
        let pv : Fin 5 × Fin 5 := (⟨v.1.val - r0, hr_lt5 v hvU⟩, ⟨v.2.val - c0, hc_lt5 v hvU⟩)
        have hpu : pu ∈ D0 := (hD0_mem pu).mpr ⟨u, hu, by dsimp [pu]; omega, by dsimp [pu]; omega⟩
        have hpv : pv ∈ T0 := (hT0_mem pv).mpr ⟨v, hv, by dsimp [pv]; omega, by dsimp [pv]; omega⟩
        have h := hna pu hpu pv hpv
        refine ⟨fun heq => h.1 (by subst heq; rfl), fun hadj => h.2 ?_⟩
        rw [adj_iff_dist] at hadj ⊢; dsimp [pu, pv]; omega
      have hU0_mem : ∀ p, p ∈ D0 ∪ T0 ↔ ∃ u ∈ U, u.1.val = r0 + p.1.val ∧ u.2.val = c0 + p.2.val := by
        intro p; simp only [Finset.mem_union, hD0_mem, hT0_mem, U]
        constructor
        · rintro (⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩)
          · exact ⟨u, Or.inl hu, h1, h2⟩
          · exact ⟨u, Or.inr hu, h1, h2⟩
        · rintro ⟨u, huD | huT, h1, h2⟩
          · exact Or.inl ⟨u, huD, h1, h2⟩
          · exact Or.inr ⟨u, huT, h1, h2⟩
      have hrow0 : ∃ p ∈ D0 ∪ T0, p.1.val = 0 := by
        rcases hr0_ex with ⟨u, hu, hur⟩
        exact ⟨(⟨0, by omega⟩, ⟨u.2.val - c0, hc_lt5 u hu⟩),
          (hU0_mem _).mpr ⟨u, hu, by dsimp; omega, by dsimp; have := hc0_le u hu; omega⟩, rfl⟩
      have hcol0 : ∃ p ∈ D0 ∪ T0, p.2.val = 0 := by
        rcases hc0_ex with ⟨u, hu, huc⟩
        exact ⟨(⟨u.1.val - r0, hr_lt5 u hu⟩, ⟨0, by omega⟩),
          (hU0_mem _).mpr ⟨u, hu, by dsimp; have := hr0_le u hu; omega, by dsimp; omega⟩, rfl⟩
      have hmem_touch : (mask5 D0, mask5 T0) ∈ touchFinset := by
        rw [mem_touchFinset]
        refine ⟨hmD0, ?_⟩
        unfold touchForDom
        simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne]
        refine ⟨hmT0, ⟨touches_iff_expand5.mp hna0, ?_⟩, ?_⟩
        · rw [← mask5_union]; exact (minRow_zero_iff _).mp hrow0
        · rw [← mask5_union]; exact (minCol_zero_iff _).mp hcol0
      have hU0_ne : (D0 ∪ T0).Nonempty := by rcases hrow0 with ⟨p, hp, _⟩; exact ⟨p, hp⟩
      have hr0_lt : r0 < n - maxRowMask (mask5 D0 ||| mask5 T0) := by
        rw [← mask5_union]
        rcases (maxRowMask_spec hU0_ne).2 with ⟨p, hp, hpr⟩
        rcases (hU0_mem p).mp hp with ⟨u, _, h1, _⟩
        have := u.1.isLt; omega
      have hc0_lt : c0 < n - maxColMask (mask5 D0 ||| mask5 T0) := by
        rw [← mask5_union]
        rcases (maxColMask_spec hU0_ne).2 with ⟨p, hp, hpc⟩
        rcases (hU0_mem p).mp hp with ⟨u, _, _, h2⟩
        have := u.2.isLt; omega
      refine ⟨⟨(mask5 D0, mask5 T0), (r0, c0)⟩, ?_, ?_⟩
      · simp only [Pairs, Finset.mem_sigma, Finset.mem_product, Finset.mem_range]
        exact ⟨hmem_touch, hr0_lt, hc0_lt⟩
      · apply Prod.ext
        · ext u; dsimp only; rw [mem_shiftUp, unmask5_mask5]
          constructor
          · rintro ⟨p, hp, h1, h2⟩
            rcases (hD0_mem p).mp hp with ⟨v, hv, hv1, hv2⟩
            have : u = v := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)); rwa [this]
          · intro hu
            have huU := Finset.mem_union_left T hu
            have := hr0_le u huU; have := hc0_le u huU
            exact ⟨(⟨u.1.val - r0, hr_lt5 u huU⟩, ⟨u.2.val - c0, hc_lt5 u huU⟩),
              (hD0_mem _).mpr ⟨u, hu, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega, by dsimp; omega⟩
        · ext u; dsimp only; rw [mem_shiftUp, unmask5_mask5]
          constructor
          · rintro ⟨p, hp, h1, h2⟩
            rcases (hT0_mem p).mp hp with ⟨v, hv, hv1, hv2⟩
            have : u = v := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)); rwa [this]
          · intro hu
            have huU := Finset.mem_union_right D hu
            have := hr0_le u huU; have := hc0_le u huU
            exact ⟨(⟨u.1.val - r0, hr_lt5 u huU⟩, ⟨u.2.val - c0, hc_lt5 u huU⟩),
              (hT0_mem _).mpr ⟨u, hu, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega, by dsimp; omega⟩
  rw [hcard_bij]
  have hpairs_card : (Pairs.card : ℤ) =
      ∑ p ∈ touchFinset, ((n : ℤ) - (maxRowMask (p.1 ||| p.2) : ℤ)) *
        ((n : ℤ) - (maxColMask (p.1 ||| p.2) : ℤ)) := by
    simp only [Pairs, Finset.card_sigma, Finset.card_product, Finset.card_range, Nat.cast_sum,
      Nat.cast_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := touchFinset_props hp
    have hmu : mask5 (unmask5 p.1 ∪ unmask5 p.2) = p.1 ||| p.2 := by
      rw [mask5_union, mask5_unmask5 hpr.1, mask5_unmask5 hpr.2.1]
    have hmr_le : maxRowMask (p.1 ||| p.2) ≤ 4 := by
      rcases (maxRowMask_spec hpr.2.2.2.2.2.2.2).2 with ⟨q, _, hq⟩
      rw [hmu] at hq; omega
    have hmc_le : maxColMask (p.1 ||| p.2) ≤ 4 := by
      rcases (maxColMask_spec hpr.2.2.2.2.2.2.2).2 with ⟨q, _, hq⟩
      rw [hmu] at hq; omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [hpairs_card]
  have hexpand : ∀ p ∈ touchFinset,
      ((n : ℤ) - (maxRowMask (p.1 ||| p.2) : ℤ)) * ((n : ℤ) - (maxColMask (p.1 ||| p.2) : ℤ)) =
      (n : ℤ) ^ 2 - ((maxRowMask (p.1 ||| p.2) + maxColMask (p.1 ||| p.2) : ℕ) : ℤ) * (n : ℤ) +
        ((maxRowMask (p.1 ||| p.2) * maxColMask (p.1 ||| p.2) : ℕ) : ℤ) := by
    intro p _; push_cast; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have h1 : touchFinset.card = 172 := touchFinset_card
  have h2 : (∑ p ∈ touchFinset, ((maxRowMask (p.1 ||| p.2) + maxColMask (p.1 ||| p.2) : ℕ) : ℤ)) = 576 := by
    rw [← Nat.cast_sum, touchFinset_sum_add]; norm_num
  have h3 : (∑ p ∈ touchFinset, ((maxRowMask (p.1 ||| p.2) * maxColMask (p.1 ||| p.2) : ℕ) : ℤ)) = 416 := by
    rw [← Nat.cast_sum, touchFinset_sum_mul]; norm_num
  rw [h1, h2, h3]
  norm_num

-- =========================================================================
-- Part 6: Counting HasIso0Set n for n ≥ 4 (= 8*n^2 + 4*n - 32)
-- =========================================================================

def IsIso0 {n : ℕ} (S : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Prop :=
  z ∉ S ∧ ∀ q : Fin n × Fin n, Adj z q → q ∈ S

instance {n : ℕ} (S : Finset (Fin n × Fin n)) (z : Fin n × Fin n) : Decidable (IsIso0 S z) := by
  unfold IsIso0; infer_instance

def IsoAt (n : ℕ) (z : Fin n × Fin n) : Finset (Finset (Fin n × Fin n)) :=
  (NoIso1Set n).filter (fun S => IsIso0 S z)

def nbrsOf {n : ℕ} (z : Fin n × Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (Adj z)

lemma adj_parity {n : ℕ} {u v : Fin n × Fin n} (h : Adj u v) :
    (u.1.val + u.2.val) % 2 ≠ (v.1.val + v.2.val) % 2 := by
  rw [adj_iff_dist] at h
  rcases h with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩ <;> omega

lemma adj_manhattan_one {n : ℕ} {u v : Fin n × Fin n} (h : Adj u v) :
    Int.natAbs ((u.1.val : ℤ) - v.1.val) + Int.natAbs ((u.2.val : ℤ) - v.2.val) = 1 := by
  rw [adj_iff_dist] at h
  rcases h with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩ <;> omega

lemma nbrsOf_card {n : ℕ} (z : Fin n × Fin n) :
    (nbrsOf z).card =
      (if 0 < z.1.val then 1 else 0) + (if z.1.val + 1 < n then 1 else 0) +
      (if 0 < z.2.val then 1 else 0) + (if z.2.val + 1 < n then 1 else 0) := by
  rcases z with ⟨r, c⟩
  let up : Finset (Fin n × Fin n) := if h : 0 < r.val then {(⟨r.val - 1, by omega⟩, c)} else ∅
  let dn : Finset (Fin n × Fin n) := if h : r.val + 1 < n then {(⟨r.val + 1, h⟩, c)} else ∅
  let lf : Finset (Fin n × Fin n) := if h : 0 < c.val then {(r, ⟨c.val - 1, by omega⟩)} else ∅
  let rt : Finset (Fin n × Fin n) := if h : c.val + 1 < n then {(r, ⟨c.val + 1, h⟩)} else ∅
  have hunion : nbrsOf (r, c) = up ∪ dn ∪ lf ∪ rt := by
    ext ⟨r', c'⟩
    simp only [nbrsOf, Finset.mem_filter, Finset.mem_univ, true_and, adj_iff_dist,
      Finset.mem_union, up, dn, lf, rt]
    split_ifs <;> simp only [Finset.mem_singleton, Finset.notMem_empty, Prod.mk.injEq, Fin.ext_iff,
      or_false, false_or] <;>
      constructor <;> intro h <;> (try exact False.elim h) <;>
      (try rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) <;>
      (try rcases h with ((h | h) | h) | h) <;>
      (try rcases h with (h | h) | h) <;>
      (try rcases h with h | h) <;>
      (try rcases h with ⟨h1, h2⟩) <;> omega
  have hd1 : Disjoint up dn := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [up, dn] at hx1 hx2
    split_ifs at hx1 hx2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at hx1 hx2
    subst hx1; have := congrArg (fun p => p.1.val) hx2; dsimp at this; omega
  have hd2 : Disjoint (up ∪ dn) lf := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_union, up, dn, lf] at hx1 hx2
    split_ifs at hx1 hx2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at hx1 hx2
    all_goals (try rcases hx1 with rfl | rfl)
    all_goals have := congrArg (fun p => p.2.val) hx2; dsimp at this; omega
  have hd3 : Disjoint (up ∪ dn ∪ lf) rt := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_union, up, dn, lf, rt] at hx1 hx2
    split_ifs at hx1 hx2 <;> simp only [Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at hx1 hx2
    all_goals (try rcases hx1 with (rfl | rfl) | rfl)
    all_goals have := congrArg (fun p => p.2.val) hx2; dsimp at this; omega
  rw [hunion, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]
  simp only [up, dn, lf, rt]
  split_ifs <;> simp

lemma isCorner_iff {n : ℕ} (hn : 2 ≤ n) (z : Fin n × Fin n) :
    (nbrsOf z).card = 2 ↔
      (z.1.val = 0 ∨ z.1.val + 1 = n) ∧ (z.2.val = 0 ∨ z.2.val + 1 = n) := by
  rw [nbrsOf_card]
  have hr := z.1.isLt; have hc := z.2.isLt
  split_ifs <;> omega

lemma isInterior_iff {n : ℕ} (z : Fin n × Fin n) :
    (nbrsOf z).card = 4 ↔
      0 < z.1.val ∧ z.1.val + 1 < n ∧ 0 < z.2.val ∧ z.2.val + 1 < n := by
  rw [nbrsOf_card]
  split_ifs <;> omega

lemma indep_four_in_noIso1 {n : ℕ} {S I : Finset (Fin n × Fin n)}
    (hS : S ∈ NoIso1Set n) (hsub : I ⊆ S) (hcardI : 4 ≤ I.card)
    (hindep : ∀ u ∈ I, ∀ v ∈ I, ¬ Adj u v) :
    ∃ w ∈ S, w ∉ I ∧ I ⊆ nbrsOf w ∧ (nbrsOf w).card = 4 := by
  simp only [NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
  have hS5 := hS.1
  have hno := hS.2
  have hI_le4 : I.card ≤ 4 := by
    by_contra h5
    have hIeq : I = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    rcases Finset.card_pos.mp (by omega : 0 < I.card) with ⟨u, hu⟩
    rcases hno u (hsub hu) with ⟨v, hvS, huv⟩
    exact hindep u hu v (hIeq ▸ hvS) huv
  have hdiff : (S \ I).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hsub; omega
  rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
  have hw_mem : w ∈ S \ I := by rw [hw]; simp
  rcases Finset.mem_sdiff.mp hw_mem with ⟨hwS, hwI⟩
  have hIsub : I ⊆ nbrsOf w := by
    intro u hu
    rcases hno u (hsub hu) with ⟨v, hvS, huv⟩
    have hvnotI : v ∉ I := fun hvI => hindep u hu v hvI huv
    have hvdiff : v ∈ S \ I := Finset.mem_sdiff.mpr ⟨hvS, hvnotI⟩
    rw [hw, Finset.mem_singleton] at hvdiff
    subst hvdiff
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm huv⟩
  have hnw_le4 : (nbrsOf w).card ≤ 4 := by rw [nbrsOf_card]; split_ifs <;> omega
  have hnw_ge4 : 4 ≤ (nbrsOf w).card := le_trans hcardI (Finset.card_le_card hIsub)
  exact ⟨w, hwS, hwI, hIsub, by omega⟩

lemma no_interior_iso0 {n : ℕ} {S : Finset (Fin n × Fin n)} {z : Fin n × Fin n}
    (hS : S ∈ NoIso1Set n) (hz : IsIso0 S z) :
    (nbrsOf z).card ≤ 3 := by
  by_contra hgt
  have h4 : (nbrsOf z).card = 4 := by
    have : (nbrsOf z).card ≤ 4 := by rw [nbrsOf_card]; split_ifs <;> omega
    omega
  have hsub : nbrsOf z ⊆ S := fun q hq => hz.2 q (Finset.mem_filter.mp hq).2
  have hindep : ∀ u ∈ nbrsOf z, ∀ v ∈ nbrsOf z, ¬ Adj u v := by
    intro u hu v hv huv
    have p1 := adj_parity (Finset.mem_filter.mp hu).2
    have p2 := adj_parity (Finset.mem_filter.mp hv).2
    have p3 := adj_parity huv
    omega
  rcases indep_four_in_noIso1 hS hsub (by omega) hindep with ⟨w, hwS, _, hzw, _⟩
  have hinter := (isInterior_iff z).mp h4
  have hup : (⟨z.1.val - 1, by omega⟩, z.2) ∈ nbrsOf w := hzw (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [adj_iff_dist]; right; exact ⟨rfl, Or.inr (by dsimp; omega)⟩⟩)
  have hdn : (⟨z.1.val + 1, by omega⟩, z.2) ∈ nbrsOf w := hzw (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [adj_iff_dist]; right; exact ⟨rfl, Or.inl rfl⟩⟩)
  have a1 := adj_manhattan_one (Finset.mem_filter.mp hup).2
  have a2 := adj_manhattan_one (Finset.mem_filter.mp hdn).2
  dsimp at a1 a2
  have hwz : w = z := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact hz.1 (hwz ▸ hwS)

lemma nbrsOf_subset_nbrsOf_imp_corner {n : ℕ} (hn : 4 ≤ n) {z w : Fin n × Fin n}
    (hzw : z ≠ w) (hsub : nbrsOf z ⊆ nbrsOf w) :
    (nbrsOf z).card = 2 ∧ Int.natAbs ((z.1.val : ℤ) - w.1.val) = 1 ∧
      Int.natAbs ((z.2.val : ℤ) - w.2.val) = 1 := by
  have hge2 : 2 ≤ (nbrsOf z).card := by
    rw [nbrsOf_card]; have := z.1.isLt; have := z.2.isLt; split_ifs <;> omega
  have hcard_le2 : (nbrsOf z).card ≤ 2 := by
    by_contra h3
    have hcases : (0 < z.1.val ∧ z.1.val + 1 < n) ∨ (0 < z.2.val ∧ z.2.val + 1 < n) := by
      rw [nbrsOf_card] at h3; split_ifs at h3 <;> omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hm1 : (⟨z.1.val - 1, by omega⟩, z.2) ∈ nbrsOf z := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [adj_iff_dist]; right; exact ⟨rfl, Or.inr (by dsimp; omega)⟩⟩
      have hm2 : (⟨z.1.val + 1, h2⟩, z.2) ∈ nbrsOf z := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [adj_iff_dist]; right; exact ⟨rfl, Or.inl rfl⟩⟩
      have hu1 := adj_manhattan_one (Finset.mem_filter.mp (hsub hm1)).2
      have hu2 := adj_manhattan_one (Finset.mem_filter.mp (hsub hm2)).2
      dsimp at hu1 hu2
      exact hzw (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · have hm1 : (z.1, ⟨z.2.val - 1, by omega⟩) ∈ nbrsOf z := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [adj_iff_dist]; left; exact ⟨rfl, Or.inr (by dsimp; omega)⟩⟩
      have hm2 : (z.1, ⟨z.2.val + 1, h2⟩) ∈ nbrsOf z := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [adj_iff_dist]; left; exact ⟨rfl, Or.inl rfl⟩⟩
      have hu1 := adj_manhattan_one (Finset.mem_filter.mp (hsub hm1)).2
      have hu2 := adj_manhattan_one (Finset.mem_filter.mp (hsub hm2)).2
      dsimp at hu1 hu2
      exact hzw (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have h2 : (nbrsOf z).card = 2 := by omega
  have hcorn := (isCorner_iff (by omega) z).mp h2
  have hdiag : Int.natAbs ((z.1.val : ℤ) - w.1.val) = 1 ∧ Int.natAbs ((z.2.val : ℤ) - w.2.val) = 1 := by
    have hv : ∃ r' : Fin n, (r', z.2) ∈ nbrsOf z := by
      rcases hcorn.1 with hr0 | hrn
      · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩⟩⟩
      · exact ⟨⟨n - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩⟩⟩
    have hh : ∃ c' : Fin n, (z.1, c') ∈ nbrsOf z := by
      rcases hcorn.2 with hc0 | hcn
      · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩⟩⟩
      · exact ⟨⟨n - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩⟩⟩
    rcases hv with ⟨r', hr'⟩
    rcases hh with ⟨c', hc'⟩
    have a1 := adj_manhattan_one (Finset.mem_filter.mp hr').2
    have a2 := adj_manhattan_one (Finset.mem_filter.mp hc').2
    have b1 := adj_manhattan_one (Finset.mem_filter.mp (hsub hr')).2
    have b2 := adj_manhattan_one (Finset.mem_filter.mp (hsub hc')).2
    dsimp only at a1 a2 b1 b2
    have hne_rc : z.1.val ≠ w.1.val ∨ z.2.val ≠ w.2.val := by
      by_contra heq; push Not at heq
      exact hzw (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
    omega
  exact ⟨h2, hdiag⟩

lemma two_common_nbrs_diag {n : ℕ} {z₁ z₂ u v : Fin n × Fin n}
    (hz : z₁ ≠ z₂) (huv : u ≠ v)
    (h1 : Adj z₁ u) (h2 : Adj z₂ u) (h3 : Adj z₁ v) (h4 : Adj z₂ v) :
    Int.natAbs ((z₁.1.val : ℤ) - z₂.1.val) = 1 ∧ Int.natAbs ((z₁.2.val : ℤ) - z₂.2.val) = 1 := by
  have hne_z : z₁.1.val ≠ z₂.1.val ∨ z₁.2.val ≠ z₂.2.val := by
    by_contra heq; push Not at heq; exact hz (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
  have hne_uv : u.1.val ≠ v.1.val ∨ u.2.val ≠ v.2.val := by
    by_contra heq; push Not at heq; exact huv (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
  rw [adj_iff_dist] at h1 h2 h3 h4
  rcases h1 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> rcases h2 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
    rcases h3 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> rcases h4 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega

lemma unique_iso0 {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n × Fin n)} {z₁ z₂ : Fin n × Fin n}
    (hS : S ∈ NoIso1Set n) (hz₁ : IsIso0 S z₁) (hz₂ : IsIso0 S z₂) : z₁ = z₂ := by
  by_contra hne
  have hsub1 : nbrsOf z₁ ⊆ S := fun q hq => hz₁.2 q (Finset.mem_filter.mp hq).2
  have hsub2 : nbrsOf z₂ ⊆ S := fun q hq => hz₂.2 q (Finset.mem_filter.mp hq).2
  have hge1 : 2 ≤ (nbrsOf z₁).card := by rw [nbrsOf_card]; have := z₁.1.isLt; have := z₁.2.isLt; split_ifs <;> omega
  have hge2 : 2 ≤ (nbrsOf z₂).card := by rw [nbrsOf_card]; have := z₂.1.isLt; have := z₂.2.isLt; split_ifs <;> omega
  have hle1 : (nbrsOf z₁).card ≤ 3 := no_interior_iso0 hS hz₁
  have hle2 : (nbrsOf z₂).card ≤ 3 := no_interior_iso0 hS hz₂
  by_cases hpar : (z₁.1.val + z₁.2.val) % 2 = (z₂.1.val + z₂.2.val) % 2
  · let I := nbrsOf z₁ ∪ nbrsOf z₂
    have hIsub : I ⊆ S := Finset.union_subset hsub1 hsub2
    have hindep : ∀ u ∈ I, ∀ v ∈ I, ¬ Adj u v := by
      intro u hu v hv huv
      have pu : (u.1.val + u.2.val) % 2 ≠ (z₁.1.val + z₁.2.val) % 2 := by
        rcases Finset.mem_union.mp hu with h | h
        · exact (adj_parity (Finset.mem_filter.mp h).2).symm
        · have := adj_parity (Finset.mem_filter.mp h).2; omega
      have pv : (v.1.val + v.2.val) % 2 ≠ (z₁.1.val + z₁.2.val) % 2 := by
        rcases Finset.mem_union.mp hv with h | h
        · exact (adj_parity (Finset.mem_filter.mp h).2).symm
        · have := adj_parity (Finset.mem_filter.mp h).2; omega
      have := adj_parity huv
      omega
    have hIge4 : 4 ≤ I.card := by
      by_contra hlt4
      dsimp only [I] at hlt4
      have hinter_ge1 : 1 ≤ (nbrsOf z₁ ∩ nbrsOf z₂).card := by
        have := Finset.card_union_add_card_inter (nbrsOf z₁) (nbrsOf z₂)
        omega
      by_cases hint2 : 2 ≤ (nbrsOf z₁ ∩ nbrsOf z₂).card
      · rcases Finset.one_lt_card.mp (by omega : 1 < (nbrsOf z₁ ∩ nbrsOf z₂).card) with ⟨u, hu, v, hv, huv⟩
        have hdiag := two_common_nbrs_diag hne huv
          (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        have hint_le2 : (nbrsOf z₁ ∩ nbrsOf z₂).card ≤ 2 := by
          have hsub_pair : nbrsOf z₁ ∩ nbrsOf z₂ ⊆ {(z₁.1, z₂.2), (z₂.1, z₁.2)} := by
            rintro ⟨xr, xc⟩ hx
            have x1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
            have x2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
            rw [adj_iff_dist] at x1 x2
            dsimp only at x1 x2
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
            rcases x1 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> rcases x2 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;>
              first | (left; constructor <;> omega) | (right; constructor <;> omega)
          exact le_trans (Finset.card_le_card hsub_pair) (Finset.card_le_two)
        have hsum_le5 : (nbrsOf z₁).card + (nbrsOf z₂).card ≤ 5 := by
          have := Finset.card_union_add_card_inter (nbrsOf z₁) (nbrsOf z₂); omega
        have hcorn_or : (nbrsOf z₁).card = 2 ∨ (nbrsOf z₂).card = 2 := by omega
        rcases hcorn_or with hc1 | hc2
        · have hc := (isCorner_iff (by omega) z₁).mp hc1
          have h4 : (nbrsOf z₂).card = 4 := (isInterior_iff z₂).mpr (by have := z₂.1.isLt; have := z₂.2.isLt; omega)
          omega
        · have hc := (isCorner_iff (by omega) z₂).mp hc2
          have h4 : (nbrsOf z₁).card = 4 := (isInterior_iff z₁).mpr (by have := z₁.1.isLt; have := z₁.2.isLt; omega)
          omega
      · have hint1 : (nbrsOf z₁ ∩ nbrsOf z₂).card = 1 := by omega
        have hc1 : (nbrsOf z₁).card = 2 := by
          have := Finset.card_union_add_card_inter (nbrsOf z₁) (nbrsOf z₂); omega
        have hc2 : (nbrsOf z₂).card = 2 := by
          have := Finset.card_union_add_card_inter (nbrsOf z₁) (nbrsOf z₂); omega
        rcases Finset.card_pos.mp (by omega : 0 < (nbrsOf z₁ ∩ nbrsOf z₂).card) with ⟨u, hu⟩
        have a1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
        have a2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        rw [adj_iff_dist] at a1 a2
        have h1 := (isCorner_iff (by omega) z₁).mp hc1
        have h2 := (isCorner_iff (by omega) z₂).mp hc2
        have hne_z : z₁.1.val ≠ z₂.1.val ∨ z₁.2.val ≠ z₂.2.val := by
          by_contra heq; push Not at heq; exact hne (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
        rcases a1 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> rcases a2 with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> omega
    rcases indep_four_in_noIso1 hS hIsub hIge4 hindep with ⟨w, hwS, _, hIw, _⟩
    have hz1w : z₁ ≠ w := fun h => hz₁.1 (h ▸ hwS)
    have hz2w : z₂ ≠ w := fun h => hz₂.1 (h ▸ hwS)
    have hd1 := nbrsOf_subset_nbrsOf_imp_corner hn hz1w (Finset.Subset.trans Finset.subset_union_left hIw)
    have hd2 := nbrsOf_subset_nbrsOf_imp_corner hn hz2w (Finset.Subset.trans Finset.subset_union_right hIw)
    have hc1 := (isCorner_iff (by omega) z₁).mp hd1.1
    have hc2 := (isCorner_iff (by omega) z₂).mp hd2.1
    have hne_z : z₁.1.val ≠ z₂.1.val ∨ z₁.2.val ≠ z₂.2.val := by
      by_contra heq; push Not at heq; exact hne (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
    omega
  · -- Opposite parity: nbrsOf z₁ and nbrsOf z₂ are DISJOINT subsets of S!
    have hdisj : Disjoint (nbrsOf z₁) (nbrsOf z₂) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have p1 := adj_parity (Finset.mem_filter.mp hu1).2
      have p2 := adj_parity (Finset.mem_filter.mp hu2).2
      omega
    have hS5 : S.card = 5 := by
      simp only [NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard] at hS; exact hS.1.2
    have hno : NoIso1 S := by
      simp only [NoIso1Set, Finset.mem_filter] at hS; exact hS.2
    have hsum_le5 : (nbrsOf z₁).card + (nbrsOf z₂).card ≤ 5 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card (Finset.union_subset hsub1 hsub2)).trans (le_of_eq hS5)
    -- Helper: cannot have one corner (card 2) and one edge cell (card 3) of opposite parity!
    have hno23 : ∀ a b : Fin n × Fin n, IsIso0 S a → IsIso0 S b →
        (a.1.val + a.2.val) % 2 ≠ (b.1.val + b.2.val) % 2 →
        (nbrsOf a).card = 2 → (nbrsOf b).card = 3 → False := by
      intro a b ha hb hpab hca hcb
      have hdab : Disjoint (nbrsOf a) (nbrsOf b) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have := adj_parity (Finset.mem_filter.mp hu1).2
        have := adj_parity (Finset.mem_filter.mp hu2).2; omega
      have hSeq : nbrsOf a ∪ nbrsOf b = S := by
        refine Finset.eq_of_subset_of_card_le (Finset.union_subset
          (fun q hq => ha.2 q (Finset.mem_filter.mp hq).2)
          (fun q hq => hb.2 q (Finset.mem_filter.mp hq).2)) ?_
        rw [Finset.card_union_of_disjoint hdab, hca, hcb, hS5]
      -- Every element of nbrsOf b must have a neighbor in nbrsOf a (since nbrsOf b is independent),
      -- so every element of nbrsOf b is at Manhattan distance ≤ 2 from a!
      have hall_le2 : ∀ u ∈ nbrsOf b,
          Int.natAbs ((u.1.val : ℤ) - a.1.val) + Int.natAbs ((u.2.val : ℤ) - a.2.val) ≤ 2 := by
        intro u hu
        rcases hno u (hb.2 u (Finset.mem_filter.mp hu).2) with ⟨v, hvS, huv⟩
        rw [← hSeq, Finset.mem_union] at hvS
        rcases hvS with hva | hvb
        · have m1 := adj_manhattan_one huv
          have m2 := adj_manhattan_one (Finset.mem_filter.mp hva).2
          omega
        · exfalso
          have := adj_parity (Finset.mem_filter.mp hu).2
          have := adj_parity (Finset.mem_filter.mp hvb).2
          have := adj_parity huv; omega
      -- Since b has card 3, either b has both vertical neighbors or both horizontal neighbors!
      have hcases : (0 < b.1.val ∧ b.1.val + 1 < n) ∨ (0 < b.2.val ∧ b.2.val + 1 < n) := by
        rw [nbrsOf_card] at hcb; split_ifs at hcb <;> omega
      -- Also b has a third neighbor in the perpendicular direction!
      have hca_corn := (isCorner_iff (by omega) a).mp hca
      have hbd1 : ∀ u ∈ nbrsOf b, u ≠ a := fun u hu heq => ha.1 (heq ▸ hb.2 u (Finset.mem_filter.mp hu).2)
      -- Since every u ∈ nbrsOf b has dist(u, a) ≤ 2 and u ≠ a and parity(u) = parity(a), dist(u, a) = 2!
      -- Thus dist(b, a) = 1 or 3; if dist(b, a) = 1 then b ∈ nbrsOf a ⊆ S, contradicting b ∉ S!
      -- Wait: dist(u, a) = 2 for ALL 3 neighbors of b -> impossible!
      -- Because a cell b with 3 neighbors has 2 opposite neighbors u1, u2 with dist(u1, u2) = 2,
      -- and the midpoint is b; if dist(u1, a) ≤ 2 and dist(u2, a) ≤ 2 and dist(b, a) ≥ 2 (since b ∉ nbrsOf a and b ≠ a),
      -- check directly: for u1=(b.1-1, b.2), u2=(b.1+1, b.2), dist(u1,a)≤2 and dist(u2,a)≤2 forces |b.1-a.1| ≤ 1 and |b.1-a.1| + |b.2-a.2| ≤ 2!
      -- Since parity(b) ≠ parity(a), dist(b, a) = 1 -> Adj a b -> b ∈ S, contradiction!!
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have d1 := hall_le2 (⟨b.1.val - 1, by omega⟩, b.2) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [adj_iff_dist]; right; exact ⟨rfl, Or.inr (by dsimp; omega)⟩⟩)
        have d2 := hall_le2 (⟨b.1.val + 1, by omega⟩, b.2) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [adj_iff_dist]; right; exact ⟨rfl, Or.inl rfl⟩⟩)
        dsimp at d1 d2
        have hadj_ab : Adj a b := by
          rw [adj_iff_dist]
          omega
        exact hb.1 (ha.2 b hadj_ab)
      · have d1 := hall_le2 (b.1, ⟨b.2.val - 1, by omega⟩) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [adj_iff_dist]; left; exact ⟨rfl, Or.inr (by dsimp; omega)⟩⟩)
        have d2 := hall_le2 (b.1, ⟨b.2.val + 1, by omega⟩) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [adj_iff_dist]; left; exact ⟨rfl, Or.inl rfl⟩⟩)
        dsimp at d1 d2
        have hadj_ab : Adj a b := by
          rw [adj_iff_dist]
          omega
        exact hb.1 (ha.2 b hadj_ab)
    by_cases h23 : (nbrsOf z₁).card = 2 ∧ (nbrsOf z₂).card = 3
    · exact hno23 z₁ z₂ hz₁ hz₂ hpar h23.1 h23.2
    · by_cases h32 : (nbrsOf z₁).card = 3 ∧ (nbrsOf z₂).card = 2
      · exact hno23 z₂ z₁ hz₂ hz₁ (fun h => hpar h.symm) h32.2 h32.1
      · -- Both z₁ and z₂ have card 2 (corners of opposite parity)!
        have hc1 : (nbrsOf z₁).card = 2 := by omega
        have hc2 : (nbrsOf z₂).card = 2 := by omega
        have hcorn1 := (isCorner_iff (by omega) z₁).mp hc1
        have hcorn2 := (isCorner_iff (by omega) z₂).mp hc2
        have hUcard : (nbrsOf z₁ ∪ nbrsOf z₂).card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
        have hdiff : (S \ (nbrsOf z₁ ∪ nbrsOf z₂)).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hsub1 hsub2)
          omega
        rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
        have hw_uniq : ∀ v ∈ S, v ∉ nbrsOf z₁ ∪ nbrsOf z₂ → v = w := by
          intro v hv hnot
          have : v ∈ S \ (nbrsOf z₁ ∪ nbrsOf z₂) := Finset.mem_sdiff.mpr ⟨hv, hnot⟩
          rwa [hw, Finset.mem_singleton] at this
        -- Pick two elements u1 ∈ nbrsOf z₁ and u2 ∈ nbrsOf z₂ at distance ≥ 3 from each other and non-adjacent to the other 3!
        -- Since z₁ and z₂ are opposite-parity corners, either z₁.1 = z₂.1 or z₁.2 = z₂.2 (not both, since z₁ ≠ z₂).
        have hsame_rc : z₁.1.val = z₂.1.val ∨ z₁.2.val = z₂.2.val := by
          rcases hcorn1.1 with r1 | r1 <;> rcases hcorn1.2 with c1 | c1 <;>
            rcases hcorn2.1 with r2 | r2 <;> rcases hcorn2.2 with c2 | c2 <;> omega
        rcases hsame_rc with hsr | hsc
        · have hv1 : ∃ r' : Fin n, (r', z₁.2) ∈ nbrsOf z₁ ∧ Int.natAbs ((r'.val : ℤ) - z₁.1.val) = 1 := by
            rcases hcorn1.1 with hr0 | hrn
            · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩⟩, by dsimp; omega⟩
            · exact ⟨⟨n - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩⟩, by dsimp; omega⟩
          rcases hv1 with ⟨r', hr1, hr1d⟩
          let v₁ : Fin n × Fin n := (r', z₁.2)
          let v₂ : Fin n × Fin n := (r', z₂.2)
          have hv2 : v₂ ∈ nbrsOf z₂ := by
            simp only [nbrsOf, Finset.mem_filter, Finset.mem_univ, true_and, adj_iff_dist, v₂]
            right
            by_cases h : z₂.1.val + 1 = r'.val
            · exact Or.inl h
            · exact Or.inr (by omega)
          have hnoU : ∀ u ∈ nbrsOf z₁ ∪ nbrsOf z₂, ¬ Adj v₁ u ∧ ¬ Adj v₂ u := by
            intro u hu
            have hne_c : Int.natAbs ((z₁.2.val : ℤ) - z₂.2.val) = n - 1 := by
              have : z₁.2.val ≠ z₂.2.val := fun h => hne (Prod.ext (Fin.ext hsr) (Fin.ext h))
              rcases hcorn1.2 with c1 | c1 <;> rcases hcorn2.2 with c2 | c2 <;> omega
            constructor
            · intro hadj
              rcases Finset.mem_union.mp hu with h1 | h2
              · have p1 := adj_parity (Finset.mem_filter.mp hr1).2
                have p2 := adj_parity (Finset.mem_filter.mp h1).2
                have p3 := adj_parity hadj
                dsimp [v₁] at p1 p3; omega
              · have m1 := adj_manhattan_one hadj
                have m2 := adj_manhattan_one (Finset.mem_filter.mp h2).2
                dsimp [v₁] at m1; omega
            · intro hadj
              rcases Finset.mem_union.mp hu with h1 | h2
              · have m1 := adj_manhattan_one hadj
                have m2 := adj_manhattan_one (Finset.mem_filter.mp h1).2
                dsimp [v₂] at m1; omega
              · have p1 := adj_parity (Finset.mem_filter.mp hv2).2
                have p2 := adj_parity (Finset.mem_filter.mp h2).2
                have p3 := adj_parity hadj
                dsimp [v₂] at p1 p3; omega
          rcases hno v₁ (hsub1 hr1) with ⟨q1, hq1S, hq1⟩
          rcases hno v₂ (hsub2 hv2) with ⟨q2, hq2S, hq2⟩
          have hq1w : q1 = w := hw_uniq q1 hq1S (fun h => (hnoU q1 h).1 hq1)
          have hq2w : q2 = w := hw_uniq q2 hq2S (fun h => (hnoU q2 h).2 hq2)
          subst hq1w hq2w
          have m1 := adj_manhattan_one hq1
          have m2 := adj_manhattan_one hq2
          have hne_c : Int.natAbs ((z₁.2.val : ℤ) - z₂.2.val) = n - 1 := by
            have : z₁.2.val ≠ z₂.2.val := fun h => hne (Prod.ext (Fin.ext hsr) (Fin.ext h))
            rcases hcorn1.2 with c1 | c1 <;> rcases hcorn2.2 with c2 | c2 <;> omega
          dsimp [v₁, v₂] at m1 m2; omega
        · have hh1 : ∃ c' : Fin n, (z₁.1, c') ∈ nbrsOf z₁ ∧ Int.natAbs ((c'.val : ℤ) - z₁.2.val) = 1 := by
            rcases hcorn1.2 with hc0 | hcn
            · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩⟩, by dsimp; omega⟩
            · exact ⟨⟨n - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩⟩, by dsimp; omega⟩
          rcases hh1 with ⟨c', hc1', hc1d⟩
          let v₁ : Fin n × Fin n := (z₁.1, c')
          let v₂ : Fin n × Fin n := (z₂.1, c')
          have hv2 : v₂ ∈ nbrsOf z₂ := by
            simp only [nbrsOf, Finset.mem_filter, Finset.mem_univ, true_and, adj_iff_dist, v₂]
            left
            by_cases h : z₂.2.val + 1 = c'.val
            · exact Or.inl h
            · exact Or.inr (by omega)
          have hne_r : Int.natAbs ((z₁.1.val : ℤ) - z₂.1.val) = n - 1 := by
            have : z₁.1.val ≠ z₂.1.val := fun h => hne (Prod.ext (Fin.ext h) (Fin.ext hsc))
            rcases hcorn1.1 with r1 | r1 <;> rcases hcorn2.1 with r2 | r2 <;> omega
          have hnoU : ∀ u ∈ nbrsOf z₁ ∪ nbrsOf z₂, ¬ Adj v₁ u ∧ ¬ Adj v₂ u := by
            intro u hu
            constructor
            · intro hadj
              rcases Finset.mem_union.mp hu with h1 | h2
              · have p1 := adj_parity (Finset.mem_filter.mp hc1').2
                have p2 := adj_parity (Finset.mem_filter.mp h1).2
                have p3 := adj_parity hadj
                dsimp [v₁] at p1 p3; omega
              · have m1 := adj_manhattan_one hadj
                have m2 := adj_manhattan_one (Finset.mem_filter.mp h2).2
                dsimp [v₁] at m1; omega
            · intro hadj
              rcases Finset.mem_union.mp hu with h1 | h2
              · have m1 := adj_manhattan_one hadj
                have m2 := adj_manhattan_one (Finset.mem_filter.mp h1).2
                dsimp [v₂] at m1; omega
              · have p1 := adj_parity (Finset.mem_filter.mp hv2).2
                have p2 := adj_parity (Finset.mem_filter.mp h2).2
                have p3 := adj_parity hadj
                dsimp [v₂] at p1 p3; omega
          rcases hno v₁ (hsub1 hc1') with ⟨q1, hq1S, hq1⟩
          rcases hno v₂ (hsub2 hv2) with ⟨q2, hq2S, hq2⟩
          have hq1w : q1 = w := hw_uniq q1 hq1S (fun h => (hnoU q1 h).1 hq1)
          have hq2w : q2 = w := hw_uniq q2 hq2S (fun h => (hnoU q2 h).2 hq2)
          subst hq1w hq2w
          have m1 := adj_manhattan_one hq1
          have m2 := adj_manhattan_one hq2
          dsimp [v₁, v₂] at m1 m2; omega

-- D4 symmetries preserve IsoAt cardinality!
lemma isoAt_card_of_aut {n : ℕ} (e : (Fin n × Fin n) ≃ (Fin n × Fin n))
    (he : ∀ p q, Adj (e p) (e q) ↔ Adj p q) (z : Fin n × Fin n) :
    (IsoAt n (e z)).card = (IsoAt n z).card := by
  symm
  refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [IsoAt, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at hS ⊢
    refine ⟨⟨by rw [Finset.card_map, hS.1.1], ?_⟩, ?_⟩
    · intro p hp
      rcases Finset.mem_map.mp hp with ⟨u, hu, rfl⟩
      rcases hS.1.2 u hu with ⟨v, hv, huv⟩
      exact ⟨e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, (he u v).mpr huv⟩
    · refine ⟨fun h => hS.2.1 (by rcases Finset.mem_map.mp h with ⟨u, hu, hu'⟩; rwa [e.injective hu'] at hu), ?_⟩
      intro q hq
      have hq' : Adj z (e.symm q) := by
        rw [← he, e.apply_symm_apply]; exact hq
      exact Finset.mem_map.mpr ⟨e.symm q, hS.2.2 _ hq', e.apply_symm_apply q⟩
  · intro S₁ _ S₂ _ h
    ext u
    have := congrArg (fun T => e u ∈ T) h
    simpa [Finset.mem_map] using this
  · intro T hT
    refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
    · simp only [IsoAt, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hT ⊢
      refine ⟨⟨by rw [Finset.card_map, hT.1.1], ?_⟩, ?_⟩
      · intro p hp
        rcases Finset.mem_map.mp hp with ⟨u, hu, rfl⟩
        rcases hT.1.2 u hu with ⟨v, hv, huv⟩
        refine ⟨e.symm v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
        simp only [Equiv.toEmbedding_apply]
        rw [← he, e.apply_symm_apply, e.apply_symm_apply]; exact huv
      · refine ⟨fun h => hT.2.1 (by rcases Finset.mem_map.mp h with ⟨u, hu, hu'⟩; have := e.symm.injective (hu'.trans (e.symm_apply_apply z).symm); rwa [this] at hu), ?_⟩
        intro q hq
        exact Finset.mem_map.mpr ⟨e q, hT.2.2 _ ((he z q).mpr hq), e.symm_apply_apply q⟩
    · ext u; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa using hv
      · intro hu; exact ⟨e.symm u, ⟨u, hu, rfl⟩, e.apply_symm_apply u⟩

def flipRowEquiv (n : ℕ) : (Fin n × Fin n) ≃ (Fin n × Fin n) where
  toFun p := (Fin.rev p.1, p.2)
  invFun p := (Fin.rev p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def flipColEquiv (n : ℕ) : (Fin n × Fin n) ≃ (Fin n × Fin n) where
  toFun p := (p.1, Fin.rev p.2)
  invFun p := (p.1, Fin.rev p.2)
  left_inv p := by simp
  right_inv p := by simp

def swapEquiv (n : ℕ) : (Fin n × Fin n) ≃ (Fin n × Fin n) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

lemma flipRowEquiv_adj (n : ℕ) (p q : Fin n × Fin n) :
    Adj (flipRowEquiv n p) (flipRowEquiv n q) ↔ Adj p q := by
  rw [adj_iff_dist, adj_iff_dist]
  simp only [flipRowEquiv, Equiv.coe_fn_mk, Fin.val_rev]
  have := p.1.isLt; have := q.1.isLt; omega

lemma flipColEquiv_adj (n : ℕ) (p q : Fin n × Fin n) :
    Adj (flipColEquiv n p) (flipColEquiv n q) ↔ Adj p q := by
  rw [adj_iff_dist, adj_iff_dist]
  simp only [flipColEquiv, Equiv.coe_fn_mk, Fin.val_rev]
  have := p.2.isLt; have := q.2.isLt; omega

lemma swapEquiv_adj (n : ℕ) (p q : Fin n × Fin n) :
    Adj (swapEquiv n p) (swapEquiv n q) ↔ Adj p q := by
  rw [adj_iff_dist, adj_iff_dist]
  simp only [swapEquiv, Equiv.coe_fn_mk]
  tauto

-- Corner (0, 0) count = 2 * n * (n - 1) for n ≥ 4!
lemma isoAt_origin_card {n : ℕ} (hn : 4 ≤ n) :
    (IsoAt n (⟨0, by omega⟩, ⟨0, by omega⟩)).card = 2 * n * (n - 1) := by
  let p00 : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p01 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p10 : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p11 : Fin n × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  let p02 : Fin n × Fin n := (⟨0, by omega⟩, ⟨2, by omega⟩)
  let p20 : Fin n × Fin n := (⟨2, by omega⟩, ⟨0, by omega⟩)
  let p12 : Fin n × Fin n := (⟨1, by omega⟩, ⟨2, by omega⟩)
  let p21 : Fin n × Fin n := (⟨2, by omega⟩, ⟨1, by omega⟩)
  let p03 : Fin n × Fin n := (⟨0, by omega⟩, ⟨3, by omega⟩)
  let p30 : Fin n × Fin n := (⟨3, by omega⟩, ⟨0, by omega⟩)
  let T0 : Finset (Fin n × Fin n) := {p01, p10, p11}
  let B0 : Finset (Fin n × Fin n) := {p00, p01, p10, p11}
  -- Split IsoAt n p00 into 3 disjoint parts:
  -- A: p11 ∈ S and S \ T0 is a domino
  -- B: p11 ∈ S and S \ T0 is NOT a domino (4 sets!)
  -- C: p11 ∉ S (4 sets!)
  let A := (IsoAt n p00).filter (fun S => p11 ∈ S ∧ IsDomino (S \ T0))
  let B := (IsoAt n p00).filter (fun S => p11 ∈ S ∧ ¬ IsDomino (S \ T0))
  let C := (IsoAt n p00).filter (fun S => p11 ∉ S)
  have hpart : (IsoAt n p00).card = A.card + B.card + C.card := by
    have h1 := filter_card_add_neg (IsoAt n p00) (fun S => p11 ∈ S)
    have h2 := filter_card_add_neg ((IsoAt n p00).filter (fun S => p11 ∈ S)) (fun S => IsDomino (S \ T0))
    have hA : ((IsoAt n p00).filter (fun S => p11 ∈ S)).filter (fun S => IsDomino (S \ T0)) = A := by
      ext S; simp [A, and_assoc]
    have hB : ((IsoAt n p00).filter (fun S => p11 ∈ S)).filter (fun S => ¬ IsDomino (S \ T0)) = B := by
      ext S; simp [B, and_assoc]
    have hC : (IsoAt n p00).filter (fun S => ¬ p11 ∈ S) = C := rfl
    rw [hA, hB] at h2
    rw [hC] at h1
    omega
  have hT0_card : T0.card = 3 := by
    have h1 : p01 ≠ p10 := by intro h; have := congrArg (fun x => x.1.val) h; dsimp [p01, p10] at this; omega
    have h2 : p01 ≠ p11 := by intro h; have := congrArg (fun x => x.1.val) h; dsimp [p01, p11] at this; omega
    have h3 : p10 ≠ p11 := by intro h; have := congrArg (fun x => x.2.val) h; dsimp [p10, p11] at this; omega
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  have hmem_iso : ∀ S, S ∈ IsoAt n p00 ↔
      S.card = 5 ∧ NoIso1 S ∧ p00 ∉ S ∧ p01 ∈ S ∧ p10 ∈ S := by
    intro S
    simp only [IsoAt, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    simp only [IsIso0]
    constructor
    · rintro ⟨⟨h5, hno⟩, h00, hadj⟩
      refine ⟨h5, hno, h00, hadj p01 (Or.inl ⟨rfl, Or.inl rfl⟩), hadj p10 (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
    · rintro ⟨h5, hno, h00, h01, h10⟩
      refine ⟨⟨h5, hno⟩, h00, fun q hq => ?_⟩
      rw [adj_iff_dist] at hq
      rcases hq with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
      · have : q = p01 := Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p00, p01] at hc ⊢; omega))
        rwa [this]
      · dsimp [p00] at hc; omega
      · have : q = p10 := Prod.ext (Fin.ext (by dsimp [p00, p10] at hr ⊢; omega)) (Fin.ext hc.symm)
        rwa [this]
      · dsimp [p00] at hr; omega
  -- Count A: bijection with {D ∈ DomSet n | Disjoint D B0}!
  let GoodDom := (DomSet n).filter (fun D => Disjoint D B0)
  let BadDom : Finset (Finset (Fin n × Fin n)) :=
    { {p00, p01}, {p00, p10}, {p01, p11}, {p10, p11},
      {p01, p02}, {p10, p20}, {p11, p12}, {p11, p21} }
  have hBad_eq : (DomSet n).filter (fun D => ¬ Disjoint D B0) = BadDom := by
    ext D
    simp only [DomSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.not_disjoint_iff, BadDom, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hD2, _, x, hx, y, hy, hxy⟩, u, huD, huB⟩
      have hDxy : D = {x, y} := by
        have hsub : ({x, y} : Finset _) ⊆ D := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (adj_ne hxy), hD2])).symm
      have huv : ∃ v, Adj u v ∧ D = {u, v} := by
        rw [hDxy, Finset.mem_insert, Finset.mem_singleton] at huD
        rcases huD with hux | huy
        · rw [hux]; exact ⟨y, hxy, hDxy⟩
        · rw [huy]; exact ⟨x, adj_symm hxy, by rw [hDxy, Finset.pair_comm]⟩
      rcases huv with ⟨v, huv, rfl⟩
      simp only [B0, Finset.mem_insert, Finset.mem_singleton] at huB
      rw [adj_iff_dist] at huv
      rcases huB with rfl | rfl | rfl | rfl
      · rcases huv with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · left; have hv : v = p01 := Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p00, p01] at hc ⊢; omega)); rw [hv]
        · dsimp [p00] at hc; omega
        · right; left; have hv : v = p10 := Prod.ext (Fin.ext (by dsimp [p00, p10] at hr ⊢; omega)) (Fin.ext hc.symm); rw [hv]
        · dsimp [p00] at hr; omega
      · rcases huv with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · right; right; right; right; left
          have hv : v = p02 := Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p01, p02] at hc ⊢; omega)); rw [hv]
        · left
          have hv : v = p00 := Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p01, p00] at hc ⊢; omega)); rw [hv, Finset.pair_comm]
        · right; right; left
          have hv : v = p11 := Prod.ext (Fin.ext (by dsimp [p01, p11] at hr ⊢; omega)) (Fin.ext hc.symm); rw [hv]
        · dsimp [p01] at hr; omega
      · rcases huv with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · right; right; right; left
          have hv : v = p11 := Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p10, p11] at hc ⊢; omega)); rw [hv]
        · dsimp [p10] at hc; omega
        · right; right; right; right; right; left
          have hv : v = p20 := Prod.ext (Fin.ext (by dsimp [p10, p20] at hr ⊢; omega)) (Fin.ext hc.symm); rw [hv]
        · right; left
          have hv : v = p00 := Prod.ext (Fin.ext (by dsimp [p10, p00] at hr ⊢; omega)) (Fin.ext hc.symm); rw [hv, Finset.pair_comm]
      · rcases huv with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · right; right; right; right; right; right; left
          have hv : v = p12 := Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p11, p12] at hc ⊢; omega)); rw [hv]
        · right; right; right; left
          have hv : v = p10 := Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p11, p10] at hc ⊢; omega)); rw [hv, Finset.pair_comm]
        · right; right; right; right; right; right; right
          have hv : v = p21 := Prod.ext (Fin.ext (by dsimp [p11, p21] at hr ⊢; omega)) (Fin.ext hc.symm); rw [hv]
        · right; right; left
          have hv : v = p01 := Prod.ext (Fin.ext (by dsimp [p11, p01] at hr ⊢; omega)) (Fin.ext hc.symm); rw [hv, Finset.pair_comm]
    · intro h
      have hmk : ∀ u v : Fin n × Fin n, u ∈ B0 → Adj u v →
          (({u, v} : Finset _).card = 2 ∧ IsDomino {u, v}) ∧ ∃ x ∈ ({u, v} : Finset _), x ∈ B0 := by
        intro u v hu huv
        have hc := Finset.card_pair (adj_ne huv)
        exact ⟨⟨hc, hc, u, by simp, v, by simp, huv⟩, u, by simp, hu⟩
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmk p00 p01 (by simp [B0]) (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact hmk p00 p10 (by simp [B0]) (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact hmk p01 p11 (by simp [B0]) (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact hmk p10 p11 (by simp [B0]) (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact hmk p01 p02 (by simp [B0]) (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact hmk p10 p20 (by simp [B0]) (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact hmk p11 p12 (by simp [B0]) (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact hmk p11 p21 (by simp [B0]) (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hBad_card : BadDom.card = 8 := by
    have hpt_ne : ∀ u v : Fin n × Fin n, (u.1.val ≠ v.1.val ∨ u.2.val ≠ v.2.val) → u ≠ v := by
      intro u v h heq; subst heq; omega
    have hpair_ne : ∀ u v x y : Fin n × Fin n,
        ((u.1.val ≠ x.1.val ∨ u.2.val ≠ x.2.val) ∧ (u.1.val ≠ y.1.val ∨ u.2.val ≠ y.2.val)) ∨
        ((v.1.val ≠ x.1.val ∨ v.2.val ≠ x.2.val) ∧ (v.1.val ≠ y.1.val ∨ v.2.val ≠ y.2.val)) →
        ({u, v} : Finset _) ≠ {x, y} := by
      intro u v x y h heq
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu : u ∈ ({x, y} : Finset _) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact hpt_ne _ _ h1 rfl
        · exact hpt_ne _ _ h2 rfl
      · have hv : v ∈ ({x, y} : Finset _) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hpt_ne _ _ h1 rfl
        · exact hpt_ne _ _ h2 rfl
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' apply And.intro
    all_goals apply hpair_ne
    all_goals dsimp [p00, p01, p10, p11, p02, p20, p12, p21]
    all_goals first | (left; omega) | (right; omega)
  have hGood_card : GoodDom.card = 2 * n * (n - 1) - 8 := by
    have h1 := filter_card_add_neg (DomSet n) (fun D => Disjoint D B0)
    rw [hBad_eq, hBad_card, domSet_card (by omega)] at h1
    change GoodDom.card + 8 = 2 * n * (n - 1) at h1
    omega
  have hT0_sub_B0 : T0 ⊆ B0 := by
    intro x hx; simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [B0]
  have hA_card : A.card = GoodDom.card := by
    symm
    refine Finset.card_bij (fun D _ => T0 ∪ D) ?_ ?_ ?_
    · intro D hD
      simp only [GoodDom, DomSet, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hD
      rcases hD with ⟨⟨hD2, _, u, hu, v, hv, huv⟩, hdisjB⟩
      have hdisjT : Disjoint T0 D := Disjoint.mono_left hT0_sub_B0 hdisjB.symm
      have hDuv : D = {u, v} := by
        have hsub : ({u, v} : Finset _) ⊆ D := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (adj_ne huv), hD2])).symm
      simp only [A, Finset.mem_filter, hmem_iso]
      refine ⟨⟨by rw [Finset.card_union_of_disjoint hdisjT, hT0_card, hD2], ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hpT | hpD
        · simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hpT
          rcases hpT with rfl | rfl | rfl
          · exact ⟨p11, Finset.mem_union_left _ (by simp [T0]), Or.inr ⟨rfl, Or.inl rfl⟩⟩
          · exact ⟨p11, Finset.mem_union_left _ (by simp [T0]), Or.inl ⟨rfl, Or.inl rfl⟩⟩
          · exact ⟨p01, Finset.mem_union_left _ (by simp [T0]), Or.inr ⟨rfl, Or.inr rfl⟩⟩
        · rw [hDuv, Finset.mem_insert, Finset.mem_singleton] at hpD
          rcases hpD with hpu | hpv
          · rw [hpu]; exact ⟨v, Finset.mem_union_right _ hv, huv⟩
          · rw [hpv]; exact ⟨u, Finset.mem_union_right _ hu, adj_symm huv⟩
      · intro h00
        rcases Finset.mem_union.mp h00 with hT | hD'
        · simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hT
          rcases hT with h | h | h <;>
            (first | (have := congrArg (fun x => x.1.val) h; dsimp [p00, p01, p10, p11] at this; omega)
                   | (have := congrArg (fun x => x.2.val) h; dsimp [p00, p01, p10, p11] at this; omega))
        · exact Finset.disjoint_left.mp hdisjB hD' (by simp [B0])
      · exact Finset.mem_union_left _ (by simp [T0])
      · exact Finset.mem_union_left _ (by simp [T0])
      · exact Finset.mem_union_left _ (by simp [T0])
      · rw [Finset.union_sdiff_cancel_left hdisjT]; exact ⟨hD2, u, hu, v, hv, huv⟩
    · intro D₁ hD₁ D₂ hD₂ heq
      simp only [GoodDom, Finset.mem_filter] at hD₁ hD₂
      have hd1 : Disjoint T0 D₁ := Disjoint.mono_left hT0_sub_B0 hD₁.2.symm
      have hd2 : Disjoint T0 D₂ := Disjoint.mono_left hT0_sub_B0 hD₂.2.symm
      rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
    · intro S hS
      simp only [A, Finset.mem_filter, hmem_iso] at hS
      rcases hS with ⟨⟨h5, hno, h00, h01, h10⟩, h11, hdom⟩
      have hTsub : T0 ⊆ S := by
        intro x hx; simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      refine ⟨S \ T0, ?_, Finset.union_sdiff_of_subset hTsub⟩
      simp only [GoodDom, DomSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨⟨hdom.1, hdom⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx hxB
      rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxT⟩
      simp only [B0, Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with rfl | rfl | rfl | rfl
      · exact h00 hxS
      · exact hxT (by simp [T0])
      · exact hxT (by simp [T0])
      · exact hxT (by simp [T0])
  -- Count B: exactly the 4 sets T0 ∪ {p02,p20}, T0 ∪ {p02,p21}, T0 ∪ {p12,p20}, T0 ∪ {p12,p21}!
  let BList : Finset (Finset (Fin n × Fin n)) :=
    { T0 ∪ {p02, p20}, T0 ∪ {p02, p21}, T0 ∪ {p12, p20}, T0 ∪ {p12, p21} }
  have hB_eq : B = BList := by
    ext S
    simp only [B, Finset.mem_filter, hmem_iso, BList, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h5, hno, h00, h01, h10⟩, h11, hnotdom⟩
      have hTsub : T0 ⊆ S := by
        intro x hx; simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard2 : (S \ T0).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hTsub; omega
      rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, huv, hST⟩
      have hnotadj : ¬ Adj u v := fun hadj => hnotdom ⟨hcard2, u, by rw [hST]; simp, v, by rw [hST]; simp, hadj⟩
      have hmem4 : ∀ x ∈ S \ T0, x = p02 ∨ x = p12 ∨ x = p21 ∨ x = p20 := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxT⟩
        rcases hno x hxS with ⟨y, hyS, hxy⟩
        have hyT : y ∈ T0 := by
          by_contra hyT
          have hyD : y ∈ S \ T0 := Finset.mem_sdiff.mpr ⟨hyS, hyT⟩
          rw [hST, Finset.mem_insert, Finset.mem_singleton] at hx hyD
          rcases hx with rfl | rfl <;> rcases hyD with rfl | rfl
          · exact adj_ne hxy rfl
          · exact hnotadj hxy
          · exact hnotadj (adj_symm hxy)
          · exact adj_ne hxy rfl
        simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hyT
        rw [adj_iff_dist] at hxy
        have hx00 : x ≠ p00 := fun h => h00 (h ▸ hxS)
        have hx01 : x ≠ p01 := fun h => hxT (by simp [T0, h])
        have hx10 : x ≠ p10 := fun h => hxT (by simp [T0, h])
        have hx11 : x ≠ p11 := fun h => hxT (by simp [T0, h])
        rcases hyT with rfl | rfl | rfl
        · rcases hxy with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
          · exfalso; exact hx00 (Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p01, p00] at hc ⊢; omega)))
          · left; exact Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p01, p02] at hc ⊢; omega))
          · dsimp [p01] at hr; omega
          · exfalso; exact hx11 (Prod.ext (Fin.ext (by dsimp [p01, p11] at hr ⊢; omega)) (Fin.ext hc))
        · rcases hxy with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
          · dsimp [p10] at hc; omega
          · exfalso; exact hx11 (Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p10, p11] at hc ⊢; omega)))
          · exfalso; exact hx00 (Prod.ext (Fin.ext (by dsimp [p10, p00] at hr ⊢; omega)) (Fin.ext hc))
          · right; right; right; exact Prod.ext (Fin.ext (by dsimp [p10, p20] at hr ⊢; omega)) (Fin.ext hc)
        · rcases hxy with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
          · exfalso; exact hx10 (Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p11, p10] at hc ⊢; omega)))
          · right; left; exact Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p11, p12] at hc ⊢; omega))
          · exfalso; exact hx01 (Prod.ext (Fin.ext (by dsimp [p11, p01] at hr ⊢; omega)) (Fin.ext hc))
          · right; right; left; exact Prod.ext (Fin.ext (by dsimp [p11, p21] at hr ⊢; omega)) (Fin.ext hc)
      have hu4 := hmem4 u (by rw [hST]; simp)
      have hv4 := hmem4 v (by rw [hST]; simp)
      have hSeq : S = T0 ∪ {u, v} := by rw [← hST, Finset.union_sdiff_of_subset hTsub]
      rw [hSeq]
      rcases hu4 with rfl | rfl | rfl | rfl <;> rcases hv4 with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · exact absurd (Or.inr ⟨rfl, Or.inl rfl⟩) hnotadj
      · right; left; rfl
      · left; rfl
      · exact absurd (Or.inr ⟨rfl, Or.inr rfl⟩) hnotadj
      · exact absurd rfl huv
      · right; right; right; rfl
      · right; right; left; rfl
      · right; left; rw [Finset.pair_comm]
      · right; right; right; rw [Finset.pair_comm]
      · exact absurd rfl huv
      · exact absurd (Or.inl ⟨rfl, Or.inr rfl⟩) hnotadj
      · left; rw [Finset.pair_comm]
      · right; right; left; rw [Finset.pair_comm]
      · exact absurd (Or.inl ⟨rfl, Or.inl rfl⟩) hnotadj
      · exact absurd rfl huv
    · intro h
      have hmk : ∀ u v : Fin n × Fin n, u ≠ v → ¬ Adj u v → u ∉ B0 → v ∉ B0 →
          (∃ x ∈ T0, Adj u x) → (∃ y ∈ T0, Adj v y) →
          ((T0 ∪ {u, v}).card = 5 ∧ NoIso1 (T0 ∪ {u, v}) ∧ p00 ∉ T0 ∪ {u, v} ∧
            p01 ∈ T0 ∪ {u, v} ∧ p10 ∈ T0 ∪ {u, v}) ∧
            p11 ∈ T0 ∪ {u, v} ∧ ¬ IsDomino ((T0 ∪ {u, v}) \ T0) := by
        intro u v huv hna huB hvB ⟨xu, hxu, hau⟩ ⟨yv, hyv, hav⟩
        have hdisj : Disjoint T0 {u, v} := by
          rw [Finset.disjoint_left]; intro x hxT hxuv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv
          have hxB : x ∈ B0 := hT0_sub_B0 hxT
          rcases hxuv with rfl | rfl; exact huB hxB; exact hvB hxB
        refine ⟨⟨by rw [Finset.card_union_of_disjoint hdisj, hT0_card, Finset.card_pair huv], ?_, ?_,
          Finset.mem_union_left _ (by simp [T0]), Finset.mem_union_left _ (by simp [T0])⟩,
          Finset.mem_union_left _ (by simp [T0]), ?_⟩
        · intro p hp
          rcases Finset.mem_union.mp hp with hpT | hpuv
          · simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hpT
            rcases hpT with rfl | rfl | rfl
            · exact ⟨p11, Finset.mem_union_left _ (by simp [T0]), Or.inr ⟨rfl, Or.inl rfl⟩⟩
            · exact ⟨p11, Finset.mem_union_left _ (by simp [T0]), Or.inl ⟨rfl, Or.inl rfl⟩⟩
            · exact ⟨p01, Finset.mem_union_left _ (by simp [T0]), Or.inr ⟨rfl, Or.inr rfl⟩⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hpuv
            rcases hpuv with rfl | rfl
            · exact ⟨xu, Finset.mem_union_left _ hxu, hau⟩
            · exact ⟨yv, Finset.mem_union_left _ hyv, hav⟩
        · intro h00
          rcases Finset.mem_union.mp h00 with hT | huv'
          · simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hT
            rcases hT with h | h | h <;>
              (first | (have := congrArg (fun x => x.1.val) h; dsimp [p00, p01, p10, p11] at this; omega)
                     | (have := congrArg (fun x => x.2.val) h; dsimp [p00, p01, p10, p11] at this; omega))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at huv'
            rcases huv' with h | h
            · exact huB (h ▸ by simp [B0])
            · exact hvB (h ▸ by simp [B0])
        · rw [Finset.union_sdiff_cancel_left hdisj]
          rintro ⟨_, x, hx, y, hy, hxy⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact adj_ne hxy rfl
          · exact hna hxy
          · exact hna (adj_symm hxy)
          · exact adj_ne hxy rfl
      rcases h with rfl | rfl | rfl | rfl
      · exact hmk p02 p20
          (by intro h; have := congrArg (fun x => x.1.val) h; dsimp [p02, p20] at this; omega)
          (by rw [adj_iff_dist]; dsimp [p02, p20]; omega)
          (by simp only [B0, Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg (fun x => x.2.val) h; dsimp [p02, p00, p01, p10, p11] at this; omega))
          (by simp only [B0, Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg (fun x => x.1.val) h; dsimp [p20, p00, p01, p10, p11] at this; omega))
          ⟨p01, by simp [T0], Or.inl ⟨rfl, Or.inr rfl⟩⟩ ⟨p10, by simp [T0], Or.inr ⟨rfl, Or.inr rfl⟩⟩
      · exact hmk p02 p21
          (by intro h; have := congrArg (fun x => x.1.val) h; dsimp [p02, p21] at this; omega)
          (by rw [adj_iff_dist]; dsimp [p02, p21]; omega)
          (by simp only [B0, Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg (fun x => x.2.val) h; dsimp [p02, p00, p01, p10, p11] at this; omega))
          (by simp only [B0, Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg (fun x => x.1.val) h; dsimp [p21, p00, p01, p10, p11] at this; omega))
          ⟨p01, by simp [T0], Or.inl ⟨rfl, Or.inr rfl⟩⟩ ⟨p11, by simp [T0], Or.inr ⟨rfl, Or.inr rfl⟩⟩
      · exact hmk p12 p20
          (by intro h; have := congrArg (fun x => x.1.val) h; dsimp [p12, p20] at this; omega)
          (by rw [adj_iff_dist]; dsimp [p12, p20]; omega)
          (by simp only [B0, Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg (fun x => x.2.val) h; dsimp [p12, p00, p01, p10, p11] at this; omega))
          (by simp only [B0, Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg (fun x => x.1.val) h; dsimp [p20, p00, p01, p10, p11] at this; omega))
          ⟨p11, by simp [T0], Or.inl ⟨rfl, Or.inr rfl⟩⟩ ⟨p10, by simp [T0], Or.inr ⟨rfl, Or.inr rfl⟩⟩
      · exact hmk p12 p21
          (by intro h; have := congrArg (fun x => x.1.val) h; dsimp [p12, p21] at this; omega)
          (by rw [adj_iff_dist]; dsimp [p12, p21]; omega)
          (by simp only [B0, Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg (fun x => x.2.val) h; dsimp [p12, p00, p01, p10, p11] at this; omega))
          (by simp only [B0, Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg (fun x => x.1.val) h; dsimp [p21, p00, p01, p10, p11] at this; omega))
          ⟨p11, by simp [T0], Or.inl ⟨rfl, Or.inr rfl⟩⟩ ⟨p11, by simp [T0], Or.inr ⟨rfl, Or.inr rfl⟩⟩
  have hB_card : B.card = 4 := by
    rw [hB_eq]
    have hnotT0 : ∀ x : Fin n × Fin n, x.1.val ≥ 2 ∨ x.2.val ≥ 2 → x ∉ T0 := by
      intro x hx hmem
      simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> dsimp [p01, p10, p11] at hx <;> omega
    have hpt_ne : ∀ u v : Fin n × Fin n, (u.1.val ≠ v.1.val ∨ u.2.val ≠ v.2.val) → u ≠ v := by
      intro u v h heq; subst heq; omega
    have hpair_union_ne : ∀ u v x y : Fin n × Fin n,
        (u.1.val ≥ 2 ∨ u.2.val ≥ 2) → (v.1.val ≥ 2 ∨ v.2.val ≥ 2) →
        (((u.1.val ≠ x.1.val ∨ u.2.val ≠ x.2.val) ∧ (u.1.val ≠ y.1.val ∨ u.2.val ≠ y.2.val)) ∨
         ((v.1.val ≠ x.1.val ∨ v.2.val ≠ x.2.val) ∧ (v.1.val ≠ y.1.val ∨ v.2.val ≠ y.2.val))) →
        T0 ∪ {u, v} ≠ T0 ∪ {x, y} := by
      intro u v x y hu2 hv2 h heq
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu : u ∈ T0 ∪ ({x, y} : Finset _) := by rw [← heq]; simp
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with huT | rfl | rfl
        · exact hnotT0 u hu2 huT
        · exact hpt_ne _ _ h1 rfl
        · exact hpt_ne _ _ h2 rfl
      · have hv : v ∈ T0 ∪ ({x, y} : Finset _) := by rw [← heq]; simp
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hvT | rfl | rfl
        · exact hnotT0 v hv2 hvT
        · exact hpt_ne _ _ h1 rfl
        · exact hpt_ne _ _ h2 rfl
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' apply And.intro
    all_goals apply hpair_union_ne
    all_goals dsimp [p02, p20, p12, p21]
    all_goals first | omega | (left; omega) | (right; omega)
  -- Count C: p11 ∉ S -> {p01, p02, p10, p20} ⊆ S, 5th cell is one of {p03, p12, p21, p30}!
  let F0 : Finset (Fin n × Fin n) := {p01, p02, p10, p20}
  let CList : Finset (Finset (Fin n × Fin n)) :=
    { insert p03 F0, insert p12 F0, insert p21 F0, insert p30 F0 }
  have hF0_card : F0.card = 4 := by
    have hpt_ne : ∀ u v : Fin n × Fin n, (u.1.val ≠ v.1.val ∨ u.2.val ≠ v.2.val) → u ≠ v := by
      intro u v h heq; subst heq; omega
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' apply And.intro
    all_goals apply hpt_ne
    all_goals dsimp [p01, p02, p10, p20]; omega
  have hC_eq : C = CList := by
    ext S
    simp only [C, Finset.mem_filter, hmem_iso, CList, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h5, hno, h00, h01, h10⟩, h11⟩
      have h02 : p02 ∈ S := by
        rcases hno p01 h01 with ⟨q, hqS, hq⟩
        rw [adj_iff_dist] at hq
        rcases hq with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · have : q = p02 := Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p01, p02] at hc ⊢; omega))
          rwa [← this]
        · exfalso; exact h00 ((Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p01, p00] at hc ⊢; omega)) : q = p00) ▸ hqS)
        · exfalso; exact h11 ((Prod.ext (Fin.ext (by dsimp [p01, p11] at hr ⊢; omega)) (Fin.ext hc.symm) : q = p11) ▸ hqS)
        · dsimp [p01] at hr; omega
      have h20 : p20 ∈ S := by
        rcases hno p10 h10 with ⟨q, hqS, hq⟩
        rw [adj_iff_dist] at hq
        rcases hq with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · exfalso; exact h11 ((Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [p10, p11] at hc ⊢; omega)) : q = p11) ▸ hqS)
        · dsimp [p10] at hc; omega
        · have : q = p20 := Prod.ext (Fin.ext (by dsimp [p10, p20] at hr ⊢; omega)) (Fin.ext hc.symm)
          rwa [← this]
        · exfalso; exact h00 ((Prod.ext (Fin.ext (by dsimp [p10, p00] at hr ⊢; omega)) (Fin.ext hc.symm) : q = p00) ▸ hqS)
      have hFsub : F0 ⊆ S := by
        intro x hx; simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hdiff : (S \ F0).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hFsub; omega
      rcases Finset.card_eq_one.mp hdiff with ⟨w, hw⟩
      have hw_mem : w ∈ S \ F0 := by rw [hw]; simp
      rcases Finset.mem_sdiff.mp hw_mem with ⟨hwS, hwF⟩
      have hSeq : S = insert w F0 := by
        rw [← Finset.union_sdiff_of_subset hFsub, hw, Finset.union_comm, Finset.singleton_union]
      rcases hno w hwS with ⟨y, hyS, hwy⟩
      have hyF : y ∈ F0 := by
        by_contra hyF
        have : y ∈ S \ F0 := Finset.mem_sdiff.mpr ⟨hyS, hyF⟩
        rw [hw, Finset.mem_singleton] at this
        exact adj_ne hwy this.symm
      rw [hSeq]
      simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hyF
      have hw00 : w ≠ p00 := fun h => h00 (h ▸ hwS)
      have hw11 : w ≠ p11 := fun h => h11 (h ▸ hwS)
      have hw01 : w ≠ p01 := fun h => hwF (by simp [F0, h])
      have hw02 : w ≠ p02 := fun h => hwF (by simp [F0, h])
      have hw10 : w ≠ p10 := fun h => hwF (by simp [F0, h])
      have hw20 : w ≠ p20 := fun h => hwF (by simp [F0, h])
      rw [adj_iff_dist] at hwy
      rcases hyF with rfl | rfl | rfl | rfl
      · rcases hwy with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · exfalso; exact hw00 (Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p01, p00] at hc ⊢; omega)))
        · exfalso; exact hw02 (Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p01, p02] at hc ⊢; omega)))
        · dsimp [p01] at hr; omega
        · exfalso; exact hw11 (Prod.ext (Fin.ext (by dsimp [p01, p11] at hr ⊢; omega)) (Fin.ext hc))
      · rcases hwy with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · exfalso; exact hw01 (Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p02, p01] at hc ⊢; omega)))
        · left; have hw' : w = p03 := Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p02, p03] at hc ⊢; omega)); rw [hw']
        · dsimp [p02] at hr; omega
        · right; left; have hw' : w = p12 := Prod.ext (Fin.ext (by dsimp [p02, p12] at hr ⊢; omega)) (Fin.ext hc); rw [hw']
      · rcases hwy with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · dsimp [p10] at hc; omega
        · exfalso; exact hw11 (Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p10, p11] at hc ⊢; omega)))
        · exfalso; exact hw00 (Prod.ext (Fin.ext (by dsimp [p10, p00] at hr ⊢; omega)) (Fin.ext hc))
        · exfalso; exact hw20 (Prod.ext (Fin.ext (by dsimp [p10, p20] at hr ⊢; omega)) (Fin.ext hc))
      · rcases hwy with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · dsimp [p20] at hc; omega
        · right; right; left; have hw' : w = p21 := Prod.ext (Fin.ext hr) (Fin.ext (by dsimp [p20, p21] at hc ⊢; omega)); rw [hw']
        · exfalso; exact hw10 (Prod.ext (Fin.ext (by dsimp [p20, p10] at hr ⊢; omega)) (Fin.ext hc))
        · right; right; right; have hw' : w = p30 := Prod.ext (Fin.ext (by dsimp [p20, p30] at hr ⊢; omega)) (Fin.ext hc); rw [hw']
    · intro h
      have hmk : ∀ w : Fin n × Fin n, w ∉ F0 → w ≠ p00 → w ≠ p11 → (∃ y ∈ F0, Adj w y) →
          ((insert w F0).card = 5 ∧ NoIso1 (insert w F0) ∧ p00 ∉ insert w F0 ∧
            p01 ∈ insert w F0 ∧ p10 ∈ insert w F0) ∧ p11 ∉ insert w F0 := by
        intro w hwF hw00 hw11 ⟨y, hyF, hwy⟩
        have hp_ne : ∀ a b : Fin n × Fin n, (a.1.val ≠ b.1.val ∨ a.2.val ≠ b.2.val) → a ≠ b := by
          intro a b h heq; subst heq; omega
        refine ⟨⟨by rw [Finset.card_insert_of_notMem hwF, hF0_card], ?_, ?_,
          Finset.mem_insert_of_mem (by simp [F0]), Finset.mem_insert_of_mem (by simp [F0])⟩, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huF
          · exact ⟨y, Finset.mem_insert_of_mem hyF, hwy⟩
          · simp only [F0, Finset.mem_insert, Finset.mem_singleton] at huF
            rcases huF with rfl | rfl | rfl | rfl
            · exact ⟨p02, Finset.mem_insert_of_mem (by simp [F0]), Or.inl ⟨rfl, Or.inl rfl⟩⟩
            · exact ⟨p01, Finset.mem_insert_of_mem (by simp [F0]), Or.inl ⟨rfl, Or.inr rfl⟩⟩
            · exact ⟨p20, Finset.mem_insert_of_mem (by simp [F0]), Or.inr ⟨rfl, Or.inl rfl⟩⟩
            · exact ⟨p10, Finset.mem_insert_of_mem (by simp [F0]), Or.inr ⟨rfl, Or.inr rfl⟩⟩
        · simp only [Finset.mem_insert, F0, Finset.mem_singleton, not_or]
          exact ⟨hw00.symm, hp_ne _ _ (by dsimp [p00, p01]; omega), hp_ne _ _ (by dsimp [p00, p02]; omega),
            hp_ne _ _ (by dsimp [p00, p10]; omega), hp_ne _ _ (by dsimp [p00, p20]; omega)⟩
        · simp only [Finset.mem_insert, F0, Finset.mem_singleton, not_or]
          exact ⟨hw11.symm, hp_ne _ _ (by dsimp [p11, p01]; omega), hp_ne _ _ (by dsimp [p11, p02]; omega),
            hp_ne _ _ (by dsimp [p11, p10]; omega), hp_ne _ _ (by dsimp [p11, p20]; omega)⟩
      have hp_ne : ∀ a b : Fin n × Fin n, (a.1.val ≠ b.1.val ∨ a.2.val ≠ b.2.val) → a ≠ b := by
        intro a b h heq; subst heq; omega
      rcases h with rfl | rfl | rfl | rfl
      · exact hmk p03 (by simp only [F0, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [p03, p01]; omega), hp_ne _ _ (by dsimp [p03, p02]; omega), hp_ne _ _ (by dsimp [p03, p10]; omega), hp_ne _ _ (by dsimp [p03, p20]; omega)⟩)
          (hp_ne _ _ (by dsimp [p03, p00]; omega)) (hp_ne _ _ (by dsimp [p03, p11]; omega))
          ⟨p02, by simp [F0], Or.inl ⟨rfl, Or.inr rfl⟩⟩
      · exact hmk p12 (by simp only [F0, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [p12, p01]; omega), hp_ne _ _ (by dsimp [p12, p02]; omega), hp_ne _ _ (by dsimp [p12, p10]; omega), hp_ne _ _ (by dsimp [p12, p20]; omega)⟩)
          (hp_ne _ _ (by dsimp [p12, p00]; omega)) (hp_ne _ _ (by dsimp [p12, p11]; omega))
          ⟨p02, by simp [F0], Or.inr ⟨rfl, Or.inr rfl⟩⟩
      · exact hmk p21 (by simp only [F0, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [p21, p01]; omega), hp_ne _ _ (by dsimp [p21, p02]; omega), hp_ne _ _ (by dsimp [p21, p10]; omega), hp_ne _ _ (by dsimp [p21, p20]; omega)⟩)
          (hp_ne _ _ (by dsimp [p21, p00]; omega)) (hp_ne _ _ (by dsimp [p21, p11]; omega))
          ⟨p20, by simp [F0], Or.inl ⟨rfl, Or.inr rfl⟩⟩
      · exact hmk p30 (by simp only [F0, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [p30, p01]; omega), hp_ne _ _ (by dsimp [p30, p02]; omega), hp_ne _ _ (by dsimp [p30, p10]; omega), hp_ne _ _ (by dsimp [p30, p20]; omega)⟩)
          (hp_ne _ _ (by dsimp [p30, p00]; omega)) (hp_ne _ _ (by dsimp [p30, p11]; omega))
          ⟨p20, by simp [F0], Or.inr ⟨rfl, Or.inr rfl⟩⟩
  have hC_card : C.card = 4 := by
    rw [hC_eq]
    have hnot_eq : ∀ a b : Fin n × Fin n, a ∉ F0 → a ≠ b → insert a F0 ≠ insert b F0 := by
      intro a b haF hab heq
      have : a ∈ insert b F0 := by rw [← heq]; simp
      simp only [Finset.mem_insert] at this
      rcases this with rfl | ha'; exact hab rfl; exact haF ha'
    have hp_ne : ∀ a b : Fin n × Fin n, (a.1.val ≠ b.1.val ∨ a.2.val ≠ b.2.val) → a ≠ b := by
      intro a b h heq; subst heq; omega
    have hnotF : ∀ x : Fin n × Fin n, x.1.val + x.2.val = 3 → x ∉ F0 := by
      intro x hx hmem
      simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> dsimp [p01, p02, p10, p20] at hx <;> omega
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    all_goals repeat' apply And.intro
    all_goals apply hnot_eq
    all_goals first
      | exact hnotF _ (by simp [p03, p12, p21, p30])
      | exact hp_ne _ _ (by simp [p03, p12, p21, p30])
  have hn1 : 3 ≤ n - 1 := by omega
  have hge8 : 8 ≤ 2 * n * (n - 1) := by nlinarith
  change (IsoAt n p00).card = 2 * n * (n - 1)
  omega

-- Top non-corner edge cell (0, c) with 1 ≤ c ≤ n - 2!
lemma isoAt_topEdge_card {n : ℕ} (hn : 4 ≤ n) (c : Fin n) (hc1 : 0 < c.val) (hc2 : c.val + 1 < n) :
    (IsoAt n (⟨0, by omega⟩, c)).card =
      1 + (if c.val + 2 < n then 1 else 0) + (if 2 ≤ c.val then 1 else 0) := by
  let z : Fin n × Fin n := (⟨0, by omega⟩, c)
  let qL : Fin n × Fin n := (⟨0, by omega⟩, ⟨c.val - 1, by omega⟩)
  let qR : Fin n × Fin n := (⟨0, by omega⟩, ⟨c.val + 1, by omega⟩)
  let qD : Fin n × Fin n := (⟨1, by omega⟩, c)
  let dL : Fin n × Fin n := (⟨1, by omega⟩, ⟨c.val - 1, by omega⟩)
  let dR : Fin n × Fin n := (⟨1, by omega⟩, ⟨c.val + 1, by omega⟩)
  let M : Finset (Fin n × Fin n) := {qL, qR, qD}
  have hMcard : M.card = 3 := by
    have hp_ne : ∀ a b : Fin n × Fin n, (a.1.val ≠ b.1.val ∨ a.2.val ≠ b.2.val) → a ≠ b := by
      intro a b h heq; subst heq; omega
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [qL, qR]; omega), hp_ne _ _ (by dsimp [qL, qD]; omega)⟩),
      Finset.card_pair (hp_ne _ _ (by dsimp [qR, qD]; omega))]
  let S0 : Finset (Fin n × Fin n) := {qL, qR, qD, dL, dR}
  let SR : Finset (Finset (Fin n × Fin n)) :=
    if h : c.val + 2 < n then { {qL, qR, qD, dL, (⟨0, by omega⟩, ⟨c.val + 2, h⟩)} } else ∅
  let SL : Finset (Finset (Fin n × Fin n)) :=
    if h : 2 ≤ c.val then { {qL, qR, qD, dR, (⟨0, by omega⟩, ⟨c.val - 2, by omega⟩)} } else ∅
  have hp_ne : ∀ a b : Fin n × Fin n, (a.1.val ≠ b.1.val ∨ a.2.val ≠ b.2.val) → a ≠ b := by
    intro a b h heq; subst heq; omega
  have heq : IsoAt n z = {S0} ∪ SR ∪ SL := by
    ext S
    simp only [IsoAt, NoIso1Set, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    simp only [IsIso0]
    constructor
    · rintro ⟨⟨h5, hno⟩, hznot, hznbr⟩
      have hqL : qL ∈ S := hznbr qL (Or.inl ⟨rfl, Or.inr (by dsimp [z, qL]; omega)⟩)
      have hqR : qR ∈ S := hznbr qR (Or.inl ⟨rfl, Or.inl rfl⟩)
      have hqD : qD ∈ S := hznbr qD (Or.inr ⟨rfl, Or.inl rfl⟩)
      have hMsub : M ⊆ S := by
        intro x hx; simp only [M, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hdiff : (S \ M).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card hMsub; omega
      rcases Finset.card_eq_two.mp hdiff with ⟨u, v, huv, hSM⟩
      have hSeq : S = {qL, qR, qD, u, v} := by
        have : S = M ∪ (S \ M) := (Finset.union_sdiff_of_subset hMsub).symm
        rw [this, hSM]
        ext x; simp only [M, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hM_indep : ∀ a ∈ M, ∀ b ∈ M, ¬ Adj a b := by
        intro a ha b hb hab
        simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rw [adj_iff_dist] at hab
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          dsimp [qL, qR, qD] at hab <;> omega
      have hcov : ∀ a ∈ M, Adj a u ∨ Adj a v := by
        intro a ha
        rcases hno a (hMsub ha) with ⟨b, hbS, hab⟩
        have hbnot : b ∉ M := fun hbM => hM_indep a ha b hbM hab
        have hbSM : b ∈ S \ M := Finset.mem_sdiff.mpr ⟨hbS, hbnot⟩
        rw [hSM, Finset.mem_insert, Finset.mem_singleton] at hbSM
        rcases hbSM with rfl | rfl; exact Or.inl hab; exact Or.inr hab
      have h1 := hcov qL (by simp [M])
      have h2 := hcov qR (by simp [M])
      have h3 := hcov qD (by simp [M])
      -- Any cell x ≠ z adjacent to BOTH qL and qD must be dL; adjacent to BOTH qR and qD must be dR;
      -- no cell ≠ z is adjacent to BOTH qL and qR!
      have h_noLR : ∀ x : Fin n × Fin n, x ≠ z → Adj qL x → Adj qR x → False := by
        intro x hxz h1 h2
        have m1 := adj_manhattan_one h1; have m2 := adj_manhattan_one h2
        dsimp [qL, qR] at m1 m2
        exact hxz (Prod.ext (Fin.ext (by dsimp [z]; omega)) (Fin.ext (by dsimp [z]; omega)))
      have h_LD : ∀ x : Fin n × Fin n, x ≠ z → Adj qL x → Adj qD x → x = dL := by
        intro x hxz h1 h2
        have m1 := adj_manhattan_one h1; have m2 := adj_manhattan_one h2
        dsimp [qL, qD] at m1 m2
        have hne_z : x.1.val ≠ 0 ∨ x.2.val ≠ c.val := by
          by_contra h; push Not at h; exact hxz (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
        exact Prod.ext (Fin.ext (by dsimp [dL]; omega)) (Fin.ext (by dsimp [dL]; omega))
      have h_RD : ∀ x : Fin n × Fin n, x ≠ z → Adj qR x → Adj qD x → x = dR := by
        intro x hxz h1 h2
        have m1 := adj_manhattan_one h1; have m2 := adj_manhattan_one h2
        dsimp [qR, qD] at m1 m2
        have hne_z : x.1.val ≠ 0 ∨ x.2.val ≠ c.val := by
          by_contra h; push Not at h; exact hxz (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
        exact Prod.ext (Fin.ext (by dsimp [dR]; omega)) (Fin.ext (by dsimp [dR]; omega))
      have huz : u ≠ z := fun h => hznot (h ▸ (Finset.mem_sdiff.mp (by rw [hSM]; simp : u ∈ S \ M)).1)
      have hvz : v ≠ z := fun h => hznot (h ▸ (Finset.mem_sdiff.mp (by rw [hSM]; simp : v ∈ S \ M)).1)
      have hadj_qR : ∀ x : Fin n × Fin n, x ≠ z → Adj qR x →
          x = dR ∨ (∃ h : c.val + 2 < n, x = (⟨0, by omega⟩, ⟨c.val + 2, h⟩)) := by
        intro x hxz hax
        rw [adj_iff_dist] at hax
        rcases hax with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · right; refine ⟨by dsimp [qR] at hc; have := x.2.isLt; omega,
            Prod.ext (Fin.ext (by dsimp [qR] at hr ⊢; omega)) (Fin.ext (by dsimp [qR] at hc ⊢; omega))⟩
        · exfalso; exact hxz (Prod.ext (Fin.ext (by dsimp [qR, z] at hr ⊢; omega)) (Fin.ext (by dsimp [qR, z] at hc ⊢; omega)))
        · left; exact Prod.ext (Fin.ext (by dsimp [qR, dR] at hr ⊢; omega)) (Fin.ext (by dsimp [qR, dR] at hc ⊢; omega))
        · dsimp [qR] at hr; omega
      have hadj_qL : ∀ x : Fin n × Fin n, x ≠ z → Adj qL x →
          x = dL ∨ (∃ h : 2 ≤ c.val, x = (⟨0, by omega⟩, ⟨c.val - 2, by omega⟩)) := by
        intro x hxz hax
        rw [adj_iff_dist] at hax
        rcases hax with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
        · exfalso; exact hxz (Prod.ext (Fin.ext (by dsimp [qL, z] at hr ⊢; omega)) (Fin.ext (by dsimp [qL, z] at hc ⊢; omega)))
        · right; refine ⟨by dsimp [qL] at hc; omega,
            Prod.ext (Fin.ext (by dsimp [qL] at hr ⊢; omega)) (Fin.ext (by dsimp [qL] at hc ⊢; omega))⟩
        · left; exact Prod.ext (Fin.ext (by dsimp [qL, dL] at hr ⊢; omega)) (Fin.ext (by dsimp [qL, dL] at hc ⊢; omega))
        · dsimp [qL] at hr; omega
      have hswap5 : ∀ a1 a2 a3 a4 a5 : Fin n × Fin n,
          ({a1, a2, a3, a4, a5} : Finset _) = {a1, a2, a3, a5, a4} := by
        intro a1 a2 a3 a4 a5
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      rw [hSeq]
      rcases h1 with h1u | h1v <;> rcases h2 with h2u | h2v <;> rcases h3 with h3u | h3v
      · exact absurd h2u (fun h => h_noLR u huz h1u h)
      · exact absurd h2u (fun h => h_noLR u huz h1u h)
      · have hudL := h_LD u huz h1u h3u
        subst hudL
        rcases hadj_qR v hvz h2v with rfl | ⟨hc2', rfl⟩
        · left; left; rfl
        · left; right; simp [SR, hc2']
      · have hvdR := h_RD v hvz h2v h3v
        subst hvdR
        rcases hadj_qL u huz h1u with rfl | ⟨hc2', rfl⟩
        · left; left; rfl
        · right; simp only [SL, hc2', ↓reduceDIte, Finset.mem_singleton]
          exact hswap5 _ _ _ _ _
      · have hudR := h_RD u huz h2u h3u
        subst hudR
        rcases hadj_qL v hvz h1v with rfl | ⟨hc2', rfl⟩
        · left; left; exact hswap5 _ _ _ _ _
        · right; simp [SL, hc2']
      · have hvdL := h_LD v hvz h1v h3v
        subst hvdL
        rcases hadj_qR u huz h2u with rfl | ⟨hc2', rfl⟩
        · left; left; exact hswap5 _ _ _ _ _
        · left; right; simp only [SR, hc2', ↓reduceDIte, Finset.mem_singleton]
          exact hswap5 _ _ _ _ _
      · exact absurd h2v (fun h => h_noLR v hvz h1v h)
      · exact absurd h2v (fun h => h_noLR v hvz h1v h)
    · have hmk : ∀ u v : Fin n × Fin n, u ≠ v → u ∉ M → v ∉ M → u ≠ z → v ≠ z →
          (∃ a ∈ M, Adj u a) → (∃ b ∈ M, Adj v b) →
          (∀ a ∈ M, Adj a u ∨ Adj a v) →
          (({qL, qR, qD, u, v} : Finset _).card = 5 ∧ NoIso1 {qL, qR, qD, u, v}) ∧
            z ∉ ({qL, qR, qD, u, v} : Finset _) ∧
            ∀ q, Adj z q → q ∈ ({qL, qR, qD, u, v} : Finset _) := by
        intro u v huv huM hvM huz hvz ⟨au, hau, haju⟩ ⟨bv, hbv, hajv⟩ hMcov
        have hcard5 : ({qL, qR, qD, u, v} : Finset _).card = 5 := by
          have : ({qL, qR, qD, u, v} : Finset _) = insert u (insert v M) := by
            ext x; simp only [M, Finset.mem_insert, Finset.mem_singleton]
            constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
          rw [this, Finset.card_insert_of_notMem (by simp [huv, huM]),
            Finset.card_insert_of_notMem hvM, hMcard]
        refine ⟨⟨hcard5, ?_⟩, ?_, ?_⟩
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · rcases hMcov qL (by simp [M]) with h | h
            · exact ⟨u, by simp, h⟩
            · exact ⟨v, by simp, h⟩
          · rcases hMcov qR (by simp [M]) with h | h
            · exact ⟨u, by simp, h⟩
            · exact ⟨v, by simp, h⟩
          · rcases hMcov qD (by simp [M]) with h | h
            · exact ⟨u, by simp, h⟩
            · exact ⟨v, by simp, h⟩
          · refine ⟨au, ?_, haju⟩
            simp only [M, Finset.mem_insert, Finset.mem_singleton] at hau ⊢; tauto
          · refine ⟨bv, ?_, hajv⟩
            simp only [M, Finset.mem_insert, Finset.mem_singleton] at hbv ⊢; tauto
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hp_ne _ _ (by dsimp [z, qL]; omega), hp_ne _ _ (by dsimp [z, qR]; omega),
            hp_ne _ _ (by dsimp [z, qD]; omega), huz.symm, hvz.symm⟩
        · intro q hq
          rw [adj_iff_dist] at hq
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hq with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
          · right; left; exact Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [z, qR] at hc ⊢; omega))
          · left; exact Prod.ext (Fin.ext hr.symm) (Fin.ext (by dsimp [z, qL] at hc ⊢; omega))
          · right; right; left; exact Prod.ext (Fin.ext (by dsimp [z, qD] at hr ⊢; omega)) (Fin.ext hc.symm)
          · dsimp [z] at hr; omega
      rintro ((rfl | hR) | hL)
      · exact hmk dL dR (hp_ne _ _ (by dsimp [dL, dR]; omega))
          (by simp only [M, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [dL, qL]; omega), hp_ne _ _ (by dsimp [dL, qR]; omega), hp_ne _ _ (by dsimp [dL, qD]; omega)⟩)
          (by simp only [M, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [dR, qL]; omega), hp_ne _ _ (by dsimp [dR, qR]; omega), hp_ne _ _ (by dsimp [dR, qD]; omega)⟩)
          (hp_ne _ _ (by dsimp [dL, z]; omega)) (hp_ne _ _ (by dsimp [dR, z]; omega))
          ⟨qL, by simp [M], Or.inr ⟨rfl, Or.inr rfl⟩⟩ ⟨qR, by simp [M], Or.inr ⟨rfl, Or.inr rfl⟩⟩
          (fun a ha => by simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl; exact Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩); exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩); exact Or.inl (Or.inl ⟨rfl, Or.inr (by dsimp [qD, dL]; omega)⟩))
      · unfold SR at hR; split_ifs at hR with h
        · rw [Finset.mem_singleton] at hR; subst hR
          let eR : Fin n × Fin n := (⟨0, by omega⟩, ⟨c.val + 2, h⟩)
          exact hmk dL eR (hp_ne _ _ (by dsimp [dL, eR]; omega))
            (by simp only [M, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [dL, qL]; omega), hp_ne _ _ (by dsimp [dL, qR]; omega), hp_ne _ _ (by dsimp [dL, qD]; omega)⟩)
            (by simp only [M, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [eR, qL]; omega), hp_ne _ _ (by dsimp [eR, qR]; omega), hp_ne _ _ (by dsimp [eR, qD]; omega)⟩)
            (hp_ne _ _ (by dsimp [dL, z]; omega)) (hp_ne _ _ (by dsimp [eR, z]; omega))
            ⟨qL, by simp [M], Or.inr ⟨rfl, Or.inr rfl⟩⟩ ⟨qR, by simp [M], Or.inl ⟨rfl, Or.inr rfl⟩⟩
            (fun a ha => by simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl; exact Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩); exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩); exact Or.inl (Or.inl ⟨rfl, Or.inr (by dsimp [qD, dL]; omega)⟩))
        · simp at hR
      · unfold SL at hL; split_ifs at hL with h
        · rw [Finset.mem_singleton] at hL; subst hL
          let eL : Fin n × Fin n := (⟨0, by omega⟩, ⟨c.val - 2, by omega⟩)
          exact hmk dR eL (hp_ne _ _ (by dsimp [dR, eL]; omega))
            (by simp only [M, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [dR, qL]; omega), hp_ne _ _ (by dsimp [dR, qR]; omega), hp_ne _ _ (by dsimp [dR, qD]; omega)⟩)
            (by simp only [M, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hp_ne _ _ (by dsimp [eL, qL]; omega), hp_ne _ _ (by dsimp [eL, qR]; omega), hp_ne _ _ (by dsimp [eL, qD]; omega)⟩)
            (hp_ne _ _ (by dsimp [dR, z]; omega)) (hp_ne _ _ (by dsimp [eL, z]; omega))
            ⟨qR, by simp [M], Or.inr ⟨rfl, Or.inr rfl⟩⟩ ⟨qL, by simp [M], Or.inl ⟨rfl, Or.inl (by dsimp [eL, qL]; omega)⟩⟩
            (fun a ha => by simp only [M, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl; exact Or.inr (Or.inl ⟨rfl, Or.inr (by dsimp [qL, eL]; omega)⟩); exact Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩); exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩))
        · simp at hL
  have hd1 : Disjoint ({S0} : Finset _) SR := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rw [Finset.mem_singleton] at h1; subst h1
    unfold SR at h2; split_ifs at h2 with h
    · rw [Finset.mem_singleton] at h2
      have : dR ∈ ({qL, qR, qD, dL, (⟨0, by omega⟩, ⟨c.val + 2, h⟩)} : Finset _) := by rw [← h2]; simp [S0]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with he | he | he | he | he <;>
        exact hp_ne _ _ (by dsimp [dR, qL, qR, qD, dL]; omega) he
    · simp at h2
  have hd2 : Disjoint ({S0} ∪ SR) SL := by
    rw [Finset.disjoint_left]; intro S h1 h2
    unfold SL at h2; split_ifs at h2 with h
    · rw [Finset.mem_singleton] at h2; subst h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rw [Finset.mem_singleton] at h1
        have : dL ∈ ({qL, qR, qD, dR, (⟨0, by omega⟩, ⟨c.val - 2, by omega⟩)} : Finset _) := by rw [h1]; simp [S0]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with he | he | he | he | he <;>
          exact hp_ne _ _ (by dsimp [dL, qL, qR, qD, dR]; omega) he
      · unfold SR at h1; split_ifs at h1 with hr
        · rw [Finset.mem_singleton] at h1
          have : dL ∈ ({qL, qR, qD, dR, (⟨0, by omega⟩, ⟨c.val - 2, by omega⟩)} : Finset _) := by rw [h1]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with he | he | he | he | he <;>
            exact hp_ne _ _ (by dsimp [dL, qL, qR, qD, dR]; omega) he
        · simp at h1
    · simp at h2
  rw [heq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton]
  simp only [SR, SL]
  split_ifs <;> simp

lemma hasIso0Set_card {n : ℕ} (hn : 4 ≤ n) :
    ((HasIso0Set n).card : ℤ) = 8 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - 32 := by
  have hpart : HasIso0Set n = Finset.univ.biUnion (fun z : Fin n × Fin n => IsoAt n z) := by
    ext S
    simp only [HasIso0Set, IsoAt, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    simp only [NoIso0, IsIso0]
    constructor
    · rintro ⟨hS, hnot⟩
      push Not at hnot
      rcases hnot with ⟨z, hz, hall⟩
      exact ⟨z, hS, hz, fun q hq => by_contra fun hqnot => hall q hqnot hq⟩
    · rintro ⟨z, hS, hz, hall⟩
      refine ⟨hS, fun h => ?_⟩
      rcases h z hz with ⟨q, hqnot, hzq⟩
      exact hqnot (hall q hzq)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
      (fun z => IsoAt n z) := by
    intro z₁ _ z₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [IsoAt, Finset.mem_filter] at h1 h2
    exact hne (unique_iso0 hn h1.1 h1.2 h2.2)
  rw [hpart, Finset.card_biUnion hdisj]
  -- Evaluate (IsoAt n z).card for every z : Fin n × Fin n!
  have hval : ∀ z : Fin n × Fin n,
      ((IsoAt n z).card : ℤ) =
        if (z.1.val = 0 ∨ z.1.val + 1 = n) ∧ (z.2.val = 0 ∨ z.2.val + 1 = n) then
          2 * (n : ℤ) * ((n : ℤ) - 1)
        else if (z.1.val = 0 ∨ z.1.val + 1 = n) ∧ (0 < z.2.val ∧ z.2.val + 1 < n) then
          1 + (if z.2.val + 2 < n then 1 else 0) + (if 2 ≤ z.2.val then 1 else 0)
        else if (0 < z.1.val ∧ z.1.val + 1 < n) ∧ (z.2.val = 0 ∨ z.2.val + 1 = n) then
          1 + (if z.1.val + 2 < n then 1 else 0) + (if 2 ≤ z.1.val then 1 else 0)
        else 0 := by
    intro z
    have h00_z : ((IsoAt n (⟨0, by omega⟩, ⟨0, by omega⟩)).card : ℤ) = 2 * (n : ℤ) * ((n : ℤ) - 1) := by
      rw [isoAt_origin_card hn]
      have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
      push_cast [hsub]; ring
    by_cases hcorn : (z.1.val = 0 ∨ z.1.val + 1 = n) ∧ (z.2.val = 0 ∨ z.2.val + 1 = n)
    · rw [if_pos hcorn]
      rcases hcorn.1 with hr0 | hrn <;> rcases hcorn.2 with hc0 | hcn
      · have hz : z = (⟨0, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext hr0) (Fin.ext hc0)
        rw [hz, h00_z]
      · have hz : z = flipColEquiv n (⟨0, by omega⟩, ⟨0, by omega⟩) := by
          apply Prod.ext <;> apply Fin.ext <;> simp [flipColEquiv, Fin.val_rev] <;> omega
        rw [hz, isoAt_card_of_aut _ (flipColEquiv_adj n), h00_z]
      · have hz : z = flipRowEquiv n (⟨0, by omega⟩, ⟨0, by omega⟩) := by
          apply Prod.ext <;> apply Fin.ext <;> simp [flipRowEquiv, Fin.val_rev] <;> omega
        rw [hz, isoAt_card_of_aut _ (flipRowEquiv_adj n), h00_z]
      · have hz : z = flipRowEquiv n (flipColEquiv n (⟨0, by omega⟩, ⟨0, by omega⟩)) := by
          apply Prod.ext <;> apply Fin.ext <;> simp [flipRowEquiv, flipColEquiv, Fin.val_rev] <;> omega
        rw [hz, isoAt_card_of_aut _ (flipRowEquiv_adj n), isoAt_card_of_aut _ (flipColEquiv_adj n), h00_z]
    · rw [if_neg hcorn]
      by_cases htb : (z.1.val = 0 ∨ z.1.val + 1 = n) ∧ (0 < z.2.val ∧ z.2.val + 1 < n)
      · rw [if_pos htb]
        rcases htb.1 with hr0 | hrn
        · have hz : z = (⟨0, by omega⟩, z.2) := Prod.ext (Fin.ext hr0) rfl
          conv_lhs => rw [hz]
          rw [isoAt_topEdge_card hn z.2 htb.2.1 htb.2.2]
          push_cast; split_ifs <;> ring
        · have hz : z = flipRowEquiv n (⟨0, by omega⟩, z.2) := by
            apply Prod.ext <;> apply Fin.ext <;> (simp [flipRowEquiv, Fin.val_rev]; try omega)
          conv_lhs => rw [hz]
          rw [isoAt_card_of_aut _ (flipRowEquiv_adj n), isoAt_topEdge_card hn z.2 htb.2.1 htb.2.2]
          push_cast; split_ifs <;> ring
      · rw [if_neg htb]
        by_cases hlr : (0 < z.1.val ∧ z.1.val + 1 < n) ∧ (z.2.val = 0 ∨ z.2.val + 1 = n)
        · rw [if_pos hlr]
          rcases hlr.2 with hc0 | hcn
          · have hz : z = swapEquiv n (⟨0, by omega⟩, z.1) := by
              apply Prod.ext <;> apply Fin.ext <;> (simp [swapEquiv]; try omega)
            conv_lhs => rw [hz]
            rw [isoAt_card_of_aut _ (swapEquiv_adj n), isoAt_topEdge_card hn z.1 hlr.1.1 hlr.1.2]
            push_cast; split_ifs <;> ring
          · have hz : z = flipColEquiv n (swapEquiv n (⟨0, by omega⟩, z.1)) := by
              apply Prod.ext <;> apply Fin.ext <;> (simp [flipColEquiv, swapEquiv, Fin.val_rev]; try omega)
            conv_lhs => rw [hz]
            rw [isoAt_card_of_aut _ (flipColEquiv_adj n), isoAt_card_of_aut _ (swapEquiv_adj n),
              isoAt_topEdge_card hn z.1 hlr.1.1 hlr.1.2]
            push_cast; split_ifs <;> ring
        · rw [if_neg hlr]
          have hemp : IsoAt n z = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro S hS
            simp only [IsoAt, Finset.mem_filter] at hS
            have hle3 := no_interior_iso0 hS.1 hS.2
            have hinter : (nbrsOf z).card = 4 := by
              rw [isInterior_iff]; have := z.1.isLt; have := z.2.isLt; omega
            omega
          simp [hemp]
  rw [Nat.cast_sum]
  simp_rw [hval]
  -- Split the sum over Fin n × Fin n using Fintype.sum_prod_type!
  have hinner_edge : (∑ c : Fin n,
      if 0 < c.val ∧ c.val + 1 < n then
        (1 : ℤ) + (if c.val + 2 < n then 1 else 0) + (if 2 ≤ c.val then 1 else 0)
      else 0) = 3 * (n : ℤ) - 8 := by
    have h1 : (∑ c : Fin n, if 0 < c.val ∧ c.val + 1 < n then (1 : ℤ) else 0) = (n : ℤ) - 2 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n)).card = n - 2 := by
        rw [← Finset.card_range (n - 2)]
        refine Finset.card_bij (fun (i : Fin n) _ => i.val - 1) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [Finset.mem_range]; omega
        · intro i hi j hj heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_range] at hk; exact ⟨⟨k + 1, by omega⟩, by simp; omega, rfl⟩
      rw [hcard]; omega
    have h2 : (∑ c : Fin n, if 0 < c.val ∧ c.val + 2 < n then (1 : ℤ) else 0) = (n : ℤ) - 3 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 2 < n)).card = n - 3 := by
        rw [← Finset.card_range (n - 3)]
        refine Finset.card_bij (fun (i : Fin n) _ => i.val - 1) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [Finset.mem_range]; omega
        · intro i hi j hj heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_range] at hk; exact ⟨⟨k + 1, by omega⟩, by simp; omega, rfl⟩
      rw [hcard]; omega
    have h3 : (∑ c : Fin n, if 2 ≤ c.val ∧ c.val + 1 < n then (1 : ℤ) else 0) = (n : ℤ) - 3 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin n => 2 ≤ i.val ∧ i.val + 1 < n)).card = n - 3 := by
        rw [← Finset.card_range (n - 3)]
        refine Finset.card_bij (fun (i : Fin n) _ => i.val - 2) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [Finset.mem_range]; omega
        · intro i hi j hj heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_range] at hk; exact ⟨⟨k + 2, by omega⟩, by simp; omega, rfl⟩
      rw [hcard]; omega
    have hsplit : ∀ c : Fin n,
        (if 0 < c.val ∧ c.val + 1 < n then
          (1 : ℤ) + (if c.val + 2 < n then 1 else 0) + (if 2 ≤ c.val then 1 else 0) else 0) =
        (if 0 < c.val ∧ c.val + 1 < n then (1 : ℤ) else 0) +
        (if 0 < c.val ∧ c.val + 2 < n then (1 : ℤ) else 0) +
        (if 2 ≤ c.val ∧ c.val + 1 < n then (1 : ℤ) else 0) := by
      intro c
      by_cases h1 : 0 < c.val <;> by_cases h2 : c.val + 1 < n <;>
        by_cases h3 : c.val + 2 < n <;> by_cases h4 : 2 ≤ c.val <;>
        (simp [h1, h2, h3, h4]; try omega)
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [h1, h2, h3]; ring
  have hend : (∑ i : Fin n, if i.val = 0 ∨ i.val + 1 = n then (1 : ℤ) else 0) = 2 := by
    rw [Finset.sum_boole]
    have hset : Finset.univ.filter (fun i : Fin n => i.val = 0 ∨ i.val + 1 = n) =
        {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    norm_num
  have hpointwise : ∀ z : Fin n × Fin n,
      (if (z.1.val = 0 ∨ z.1.val + 1 = n) ∧ (z.2.val = 0 ∨ z.2.val + 1 = n) then
        2 * (n : ℤ) * ((n : ℤ) - 1)
      else if (z.1.val = 0 ∨ z.1.val + 1 = n) ∧ (0 < z.2.val ∧ z.2.val + 1 < n) then
        1 + (if z.2.val + 2 < n then 1 else 0) + (if 2 ≤ z.2.val then 1 else 0)
      else if (0 < z.1.val ∧ z.1.val + 1 < n) ∧ (z.2.val = 0 ∨ z.2.val + 1 = n) then
        1 + (if z.1.val + 2 < n then 1 else 0) + (if 2 ≤ z.1.val then 1 else 0)
      else 0) =
      (if z.1.val = 0 ∨ z.1.val + 1 = n then (1 : ℤ) else 0) *
        (if z.2.val = 0 ∨ z.2.val + 1 = n then (1 : ℤ) else 0) * (2 * (n : ℤ) * ((n : ℤ) - 1)) +
      (if z.1.val = 0 ∨ z.1.val + 1 = n then (1 : ℤ) else 0) *
        (if 0 < z.2.val ∧ z.2.val + 1 < n then
          (1 : ℤ) + (if z.2.val + 2 < n then 1 else 0) + (if 2 ≤ z.2.val then 1 else 0) else 0) +
      (if z.2.val = 0 ∨ z.2.val + 1 = n then (1 : ℤ) else 0) *
        (if 0 < z.1.val ∧ z.1.val + 1 < n then
          (1 : ℤ) + (if z.1.val + 2 < n then 1 else 0) + (if 2 ≤ z.1.val then 1 else 0) else 0) := by
    intro z
    have h1 := z.1.isLt; have h2 := z.2.isLt
    by_cases hr : z.1.val = 0 ∨ z.1.val + 1 = n <;> by_cases hc : z.2.val = 0 ∨ z.2.val + 1 = n
    · have hrm : ¬ (0 < z.1.val ∧ z.1.val + 1 < n) := by omega
      have hcm : ¬ (0 < z.2.val ∧ z.2.val + 1 < n) := by omega
      simp [hr, hc, hrm, hcm]
    · have hcm : 0 < z.2.val ∧ z.2.val + 1 < n := by omega
      have hrm : ¬ (0 < z.1.val ∧ z.1.val + 1 < n) := by omega
      simp [hr, hc, hrm, hcm]
    · have hrm : 0 < z.1.val ∧ z.1.val + 1 < n := by omega
      have hcm : ¬ (0 < z.2.val ∧ z.2.val + 1 < n) := by omega
      simp [hr, hc, hrm, hcm]
    · have hrm : 0 < z.1.val ∧ z.1.val + 1 < n := by omega
      have hcm : 0 < z.2.val ∧ z.2.val + 1 < n := by omega
      simp [hr, hc, hrm, hcm]
  simp_rw [hpointwise, Finset.sum_add_distrib]
  have hprod : ∀ (f g : Fin n → ℤ), (∑ z : Fin n × Fin n, f z.1 * g z.2) = (∑ i, f i) * (∑ j, g j) := by
    intro f g
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have s1 : (∑ z : Fin n × Fin n,
      (if z.1.val = 0 ∨ z.1.val + 1 = n then (1 : ℤ) else 0) *
        (if z.2.val = 0 ∨ z.2.val + 1 = n then (1 : ℤ) else 0) *
        (2 * (n : ℤ) * ((n : ℤ) - 1))) = 8 * (n : ℤ) * ((n : ℤ) - 1) := by
    rw [← Finset.sum_mul,
      hprod (fun i => if i.val = 0 ∨ i.val + 1 = n then (1 : ℤ) else 0)
            (fun j => if j.val = 0 ∨ j.val + 1 = n then (1 : ℤ) else 0),
      hend]
    ring
  have s2 : (∑ z : Fin n × Fin n,
      (if z.1.val = 0 ∨ z.1.val + 1 = n then (1 : ℤ) else 0) *
        (if 0 < z.2.val ∧ z.2.val + 1 < n then
          (1 : ℤ) + (if z.2.val + 2 < n then 1 else 0) + (if 2 ≤ z.2.val then 1 else 0) else 0)) =
      2 * (3 * (n : ℤ) - 8) := by
    rw [hprod (fun i => if i.val = 0 ∨ i.val + 1 = n then (1 : ℤ) else 0)
              (fun j => if 0 < j.val ∧ j.val + 1 < n then
                (1 : ℤ) + (if j.val + 2 < n then 1 else 0) + (if 2 ≤ j.val then 1 else 0) else 0),
      hend, hinner_edge]
  have s3 : (∑ z : Fin n × Fin n,
      (if z.2.val = 0 ∨ z.2.val + 1 = n then (1 : ℤ) else 0) *
        (if 0 < z.1.val ∧ z.1.val + 1 < n then
          (1 : ℤ) + (if z.1.val + 2 < n then 1 else 0) + (if 2 ≤ z.1.val then 1 else 0) else 0)) =
      2 * (3 * (n : ℤ) - 8) := by
    have hcomm : (∑ z : Fin n × Fin n,
        (if z.2.val = 0 ∨ z.2.val + 1 = n then (1 : ℤ) else 0) *
          (if 0 < z.1.val ∧ z.1.val + 1 < n then
            (1 : ℤ) + (if z.1.val + 2 < n then 1 else 0) + (if 2 ≤ z.1.val then 1 else 0) else 0)) =
        (∑ z : Fin n × Fin n,
        (if 0 < z.1.val ∧ z.1.val + 1 < n then
            (1 : ℤ) + (if z.1.val + 2 < n then 1 else 0) + (if 2 ≤ z.1.val then 1 else 0) else 0) *
          (if z.2.val = 0 ∨ z.2.val + 1 = n then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl fun z _ => mul_comm _ _
    rw [hcomm,
      hprod (fun i => if 0 < i.val ∧ i.val + 1 < n then
                (1 : ℤ) + (if i.val + 2 < n then 1 else 0) + (if 2 ≤ i.val then 1 else 0) else 0)
            (fun j => if j.val = 0 ∨ j.val + 1 = n then (1 : ℤ) else 0),
      hinner_edge, hend]
    ring
  rw [s1, s2, s3]
  ring

-- =========================================================================
-- Part 7: Exact polynomial for n ≥ 4, Recurrence, and PowerSeries identity
-- =========================================================================

lemma a_poly {n : ℕ} (hn : 4 ≤ n) :
    (a n : ℤ) = 12 * (n : ℤ) ^ 4 - 36 * (n : ℤ) ^ 3 - 85 * (n : ℤ) ^ 2 + 324 * (n : ℤ) - 188 := by
  have h1 : ((Valid5 n).card : ℤ) + ((HasIso0Set n).card : ℤ) = ((NoIso1Set n).card : ℤ) := by
    exact_mod_cast valid5_card_add_hasIso0 n
  have h2 : ((Conn5 n).card : ℤ) + ((NonAdjSplit n).card : ℤ) = ((NoIso1Set n).card : ℤ) := by
    exact_mod_cast conn5_add_nonAdjSplit n
  have h3 : ((NonAdjSplit n).card : ℤ) = ((NonAdjPairs n).card : ℤ) := by
    exact_mod_cast nonAdjSplit_card n
  have h4 : ((NonAdjPairs n).card : ℤ) + ((TouchingDT n).card : ℤ) =
      ((DomSet n).card : ℤ) * ((TromSet n).card : ℤ) := by
    exact_mod_cast nonAdjPairs_add_touchingDT n
  have hD : ((DomSet n).card : ℤ) = 2 * (n : ℤ) * ((n : ℤ) - 1) := by
    rw [domSet_card (by omega)]
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
    push_cast [hsub]; ring
  have hT : ((TromSet n).card : ℤ) = 2 * (n : ℤ) * ((n : ℤ) - 2) + 4 * ((n : ℤ) - 1) * ((n : ℤ) - 1) := by
    rw [tromSet_card (by omega)]
    have hsub1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
    have hsub2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := Nat.cast_sub (by omega)
    push_cast [hsub1, hsub2]; ring
  have hC := conn5_card hn
  have hTd := touchingDT_card hn
  have hIso := hasIso0Set_card hn
  rw [a_eq_valid5_card]
  linarith [mul_comm ((DomSet n).card : ℤ) ((TromSet n).card : ℤ),
    show ((DomSet n).card : ℤ) * ((TromSet n).card : ℤ) =
      12 * (n : ℤ) ^ 4 - 36 * (n : ℤ) ^ 3 + 32 * (n : ℤ) ^ 2 - 8 * (n : ℤ) by rw [hD, hT]; ring]

lemma a_recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  have p0 := a_poly (n := n) (by omega)
  have p1 := a_poly (n := n - 1) (by omega)
  have p2 := a_poly (n := n - 2) (by omega)
  have p3 := a_poly (n := n - 3) (by omega)
  have p4 := a_poly (n := n - 4) (by omega)
  have p5 := a_poly (n := n - 5) (by omega)
  have s1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
  have s2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := Nat.cast_sub (by omega)
  have s3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := Nat.cast_sub (by omega)
  have s4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := Nat.cast_sub (by omega)
  have s5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := Nat.cast_sub (by omega)
  rw [s1] at p1; rw [s2] at p2; rw [s3] at p3; rw [s4] at p4; rw [s5] at p5
  rw [p0, p1, p2, p3, p4, p5]
  ring

lemma coeff_mul_X_pow_rat (f : PowerSeries ℚ) (k n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.X ^ k) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases h : k ≤ n
  · rw [if_pos h]
    rw [Finset.sum_eq_single (n - k, k)]
    · simp [PowerSeries.coeff_X_pow]
    · intro p hp hne
      rw [PowerSeries.coeff_X_pow]
      have h2 : p.2 ≠ k := by
        intro heq
        apply hne
        have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        exact Prod.ext (by omega) heq
      simp [h2]
    · intro hnotmem
      exfalso
      apply hnotmem
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [PowerSeries.coeff_X_pow]
    have h2 : p.2 ≠ k := by omega
    simp [h2]

open PowerSeries in
lemma gf_identity :
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
      32 * X ^ 3 + 356 * X ^ 4 + 47 * X ^ 5 - 223 * X ^ 6 + 89 * X ^ 7 - 13 * X ^ 8 := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ))
  have ha2 : (a 2 : ℚ) = 0 := by exact_mod_cast a_two
  have ha3 : (a 3 : ℚ) = 32 := by exact_mod_cast a_three
  have ha4 : (a 4 : ℚ) = 516 := by
    have h := a_poly (n := 4) (by omega); norm_num at h; exact_mod_cast h
  have ha5 : (a 5 : ℚ) = 2307 := by
    have h := a_poly (n := 5) (by omega); norm_num at h; exact_mod_cast h
  have ha6 : (a 6 : ℚ) = 6472 := by
    have h := a_poly (n := 6) (by omega); norm_num at h; exact_mod_cast h
  have ha7 : (a 7 : ℚ) = 14379 := by
    have h := a_poly (n := 7) (by omega); norm_num at h; exact_mod_cast h
  have ha8 : (a 8 : ℚ) = 27684 := by
    have h := a_poly (n := 8) (by omega); norm_num at h; exact_mod_cast h
  ext n
  have hlhs : PowerSeries.coeff n (A * (1 - X) ^ 5) =
      PowerSeries.coeff n A -
      5 * PowerSeries.coeff n (A * X ^ 1) +
      10 * PowerSeries.coeff n (A * X ^ 2) -
      10 * PowerSeries.coeff n (A * X ^ 3) +
      5 * PowerSeries.coeff n (A * X ^ 4) -
      PowerSeries.coeff n (A * X ^ 5) := by
    have hmul : A * (1 - X) ^ 5 =
        A - (5 : ℚ) • (A * X ^ 1) + (10 : ℚ) • (A * X ^ 2) -
        (10 : ℚ) • (A * X ^ 3) + (5 : ℚ) • (A * X ^ 4) - A * X ^ 5 := by
      simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, map_ofNat]
      ring
    rw [hmul]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
  have hrhs : PowerSeries.coeff n
        (32 * X ^ 3 + 356 * X ^ 4 + 47 * X ^ 5 - 223 * X ^ 6 + 89 * X ^ 7 - 13 * X ^ 8 : PowerSeries ℚ) =
      32 * PowerSeries.coeff n ((1 : PowerSeries ℚ) * X ^ 3) +
      356 * PowerSeries.coeff n ((1 : PowerSeries ℚ) * X ^ 4) +
      47 * PowerSeries.coeff n ((1 : PowerSeries ℚ) * X ^ 5) -
      223 * PowerSeries.coeff n ((1 : PowerSeries ℚ) * X ^ 6) +
      89 * PowerSeries.coeff n ((1 : PowerSeries ℚ) * X ^ 7) -
      13 * PowerSeries.coeff n ((1 : PowerSeries ℚ) * X ^ 8) := by
    have hmul : (32 * X ^ 3 + 356 * X ^ 4 + 47 * X ^ 5 - 223 * X ^ 6 + 89 * X ^ 7 - 13 * X ^ 8 : PowerSeries ℚ) =
        (32 : ℚ) • ((1 : PowerSeries ℚ) * X ^ 3) + (356 : ℚ) • ((1 : PowerSeries ℚ) * X ^ 4) +
        (47 : ℚ) • ((1 : PowerSeries ℚ) * X ^ 5) - (223 : ℚ) • ((1 : PowerSeries ℚ) * X ^ 6) +
        (89 : ℚ) • ((1 : PowerSeries ℚ) * X ^ 7) - (13 : ℚ) • ((1 : PowerSeries ℚ) * X ^ 8) := by
      simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, map_ofNat]
      ring
    rw [hmul]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
  rw [hlhs, hrhs]
  simp only [coeff_mul_X_pow_rat]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · simp [A]
  · simp [A]
  · simp [A, ha2]
  · simp [A, ha2, ha3]
  · simp [A, ha2, ha3, ha4]; norm_num
  · simp [A, ha2, ha3, ha4, ha5]; norm_num
  · simp [A, ha2, ha3, ha4, ha5, ha6]; norm_num
  · simp [A, ha2, ha3, ha4, ha5, ha6, ha7]; norm_num
  · simp [A, ha3, ha4, ha5, ha6, ha7, ha8]; norm_num
  · have hrec : (a (m + 9) : ℚ) =
        5 * a (m + 9 - 1) - 10 * a (m + 9 - 2) + 10 * a (m + 9 - 3) -
        5 * a (m + 9 - 4) + a (m + 9 - 5) := by
      exact_mod_cast a_recurrence (m + 9) (by omega)
    simp only [A, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have h1 : 1 ≤ m + 9 := by omega
    have h2 : 2 ≤ m + 9 := by omega
    have h3 : 3 ≤ m + 9 := by omega
    have h4 : 4 ≤ m + 9 := by omega
    have h5 : 5 ≤ m + 9 := by omega
    have h6 : 6 ≤ m + 9 := by omega
    have h7 : 7 ≤ m + 9 := by omega
    have h8 : 8 ≤ m + 9 := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
    have n0 : ¬ (m + 9 < 2) := by omega
    have n1 : ¬ (m + 9 - 1 < 2) := by omega
    have n2 : ¬ (m + 9 - 2 < 2) := by omega
    have n3 : ¬ (m + 9 - 3 < 2) := by omega
    have n4 : ¬ (m + 9 - 4 < 2) := by omega
    have n5 : ¬ (m + 9 - 5 < 2) := by omega
    have r3 : ¬ (m + 9 - 3 = 0) := by omega
    have r4 : ¬ (m + 9 - 4 = 0) := by omega
    have r5 : ¬ (m + 9 - 5 = 0) := by omega
    have r6 : ¬ (m + 9 - 6 = 0) := by omega
    have r7 : ¬ (m + 9 - 7 = 0) := by omega
    have r8 : ¬ (m + 9 - 8 = 0) := by omega
    simp only [n0, n1, n2, n3, n4, n5, r3, r4, r5, r6, r7, r8, ↓reduceIte]
    linarith

end Antigravity3_oeis_a146124

theorem OMA.solution : type_of% @OMA.S_oeis_a146124.main :=
  ⟨Antigravity3_oeis_a146124.gf_identity, Antigravity3_oeis_a146124.a_recurrence⟩




