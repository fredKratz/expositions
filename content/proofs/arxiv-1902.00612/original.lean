import OMAStatements.S_arxiv_1902_00612

namespace OMA.P_arxiv_1902_00612

def q0 : ℕ := 90
def q1 : ℕ := 4 + 2 * q0
def q2 : ℕ := 3 * (q1 - 1)

def q3 : SimpleGraph (Fin q1) where
  Adj i j :=
    (i.val < 4 ∧ j.val < 4 ∧ i ≠ j) ∨
    (4 ≤ i.val ∧ 4 ≤ j.val ∧
      ((i.val % 2 = 0 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 1)))
  symm := ⟨by
    intro i j h
    rcases h with ⟨hi, hj, hne⟩ | ⟨hi, hj, h1 | h2⟩
    · exact Or.inl ⟨hj, hi, hne.symm⟩
    · exact Or.inr ⟨hj, hi, Or.inr h1⟩
    · exact Or.inr ⟨hj, hi, Or.inl h2⟩⟩
  loopless := ⟨by
    intro i h
    rcases h with ⟨_, _, hne⟩ | ⟨_, _, ⟨_, h1⟩ | ⟨_, h2⟩⟩
    · exact hne rfl
    · omega
    · omega⟩

lemma q4 : ∀ v : Fin q1, ∃ u : Fin q1, q3.Adj v u := by
  intro v
  by_cases h4 : v.val < 4
  · by_cases h0 : v.val = 0
    · refine ⟨⟨1, by decide⟩, Or.inl ⟨h4, by decide, ?_⟩⟩
      intro heq
      have := congrArg (fun x : Fin q1 => x.val) heq
      dsimp at this
      omega
    · refine ⟨⟨0, by decide⟩, Or.inl ⟨h4, by decide, ?_⟩⟩
      intro heq
      have := congrArg (fun x : Fin q1 => x.val) heq
      dsimp at this
      omega
  · by_cases hev : v.val % 2 = 0
    · have hlt : v.val + 1 < q1 := by
        have hv := v.isLt
        dsimp [q1, q0] at hv ⊢
        omega
      refine ⟨⟨v.val + 1, hlt⟩, Or.inr ⟨by omega, by dsimp; omega, Or.inl ⟨hev, rfl⟩⟩⟩
    · refine ⟨⟨v.val - 1, by omega⟩, Or.inr ⟨by omega, by dsimp; omega, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩

def q5 (x : Fin q2) : Fin 3 :=
  ⟨x.val / (q1 - 1), by
    have hx := x.isLt
    dsimp [q2, q1, q0] at hx ⊢
    omega⟩

def q6 (x y : Fin q2) : Fin 4 :=
  if q5 x = q5 y then ⟨(q5 x).val + 1, by omega⟩ else 0

lemma q7 (x y : Fin q2) : q6 x y = q6 y x := by
  unfold q6
  by_cases h : q5 x = q5 y
  · rw [if_pos h, if_pos h.symm]
    exact Fin.ext (by simp [h])
  · rw [if_neg h, if_neg (Ne.symm h)]

def q8 : Sym2 (Fin q2) → Fin 4 :=
  Sym2.lift ⟨q6, q7⟩

lemma q9 (x y : Fin q2) : q8 s(x, y) = q6 x y := rfl

lemma q10 (r : Fin 3) :
    (Finset.univ.filter (fun x : Fin q2 => q5 x = r)).card = q1 - 1 := by
  have hbij : (Finset.univ.filter (fun x : Fin q2 => q5 x = r)).card =
      (Finset.range (q1 - 1)).card := by
    apply Finset.card_bij (fun x _ => x.val % (q1 - 1))
    · intro x _
      rw [Finset.mem_range]
      exact Nat.mod_lt x.val (by decide)
    · intro x hx y hy hmod
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hdiv : x.val / (q1 - 1) = y.val / (q1 - 1) := by
        have hx' := congrArg Fin.val hx
        have hy' := congrArg Fin.val hy
        dsimp [q5] at hx' hy'
        omega
      apply Fin.ext
      have h1 := Nat.div_add_mod x.val (q1 - 1)
      have h2 := Nat.div_add_mod y.val (q1 - 1)
      rw [hdiv, hmod] at h1
      linarith
    · intro k hk
      rw [Finset.mem_range] at hk
      have hlt : (q1 - 1) * r.val + k < q2 := by
        have hr := r.isLt
        dsimp [q2, q1, q0] at hk ⊢
        omega
      refine ⟨⟨(q1 - 1) * r.val + k, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Fin.ext
        dsimp [q5]
        have hm : 0 < q1 - 1 := by decide
        rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hk]
        omega
      · dsimp only
        rw [Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt hk
  rw [hbij, Finset.card_range]

lemma q11 :
    ¬ ∃ f : Fin 5 ↪ Fin q2, Function.Injective
      (fun i : Fin 4 => q8 s(f i.castSucc, f i.succ)) := by
  rintro ⟨f, hinj⟩
  have hsurj : Function.Surjective (fun i : Fin 4 => q8 s(f i.castSucc, f i.succ)) :=
    Finite.injective_iff_surjective.mp hinj
  have hpart_ge2 : ∀ r : Fin 3,
      2 ≤ (Finset.univ.filter (fun j : Fin 5 => q5 (f j) = r)).card := by
    intro r
    obtain ⟨i, hi⟩ := hsurj ⟨r.val + 1, by omega⟩
    dsimp only at hi
    rw [q9] at hi
    unfold q6 at hi
    split_ifs at hi with heq
    · have hpr : q5 (f i.castSucc) = r := by
        apply Fin.ext
        have := congrArg Fin.val hi
        dsimp at this
        omega
      have hpr2 : q5 (f i.succ) = r := heq.symm.trans hpr
      have hne : i.castSucc ≠ i.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
      have hsub : ({i.castSucc, i.succ} : Finset (Fin 5)) ⊆
          Finset.univ.filter (fun j : Fin 5 => q5 (f j) = r) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl
        · exact hpr
        · exact hpr2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard
      exact hcard
    · exfalso
      have := congrArg Fin.val hi
      dsimp at this
      omega
  set S0 := Finset.univ.filter (fun j : Fin 5 => q5 (f j) = 0)
  set S1 := Finset.univ.filter (fun j : Fin 5 => q5 (f j) = 1)
  set S2 := Finset.univ.filter (fun j : Fin 5 => q5 (f j) = 2)
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro j h0 h1
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hd02 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro j h01 h2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2
    rcases h01 with h0 | h1
    · rw [h0] at h2; exact absurd h2 (by decide)
    · rw [h1] at h2; exact absurd h2 (by decide)
  have hle : (S0 ∪ S1 ∪ S2).card ≤ (Finset.univ : Finset (Fin 5)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hd02, Finset.card_union_of_disjoint hd01] at hle
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  have h0 : 2 ≤ S0.card := hpart_ge2 0
  have h1 : 2 ≤ S1.card := hpart_ge2 1
  have h2 : 2 ≤ S2.card := hpart_ge2 2
  omega

lemma q12 :
    ¬ ∃ (f : Fin q1 ↪ Fin q2) (c : Fin 4),
      ∀ i j, q3.Adj i j → q8 s(f i, f j) = c := by
  rintro ⟨f, c, hf⟩
  by_cases hc0 : c = 0
  · subst hc0
    -- The K_4 on {0, 1, 2, 3} gives an injection Fin 4 -> Fin 3 via q5 (f i)
    let g : Fin 4 → Fin 3 := fun i => q5 (f ⟨i.val, by dsimp [q1, q0]; omega⟩)
    have hginj : Function.Injective g := by
      intro a b hab
      by_contra hne
      have hadj : q3.Adj ⟨a.val, by dsimp [q1, q0]; omega⟩
          ⟨b.val, by dsimp [q1, q0]; omega⟩ := by
        left
        refine ⟨a.isLt, b.isLt, ?_⟩
        intro heq
        apply hne
        exact Fin.ext (congrArg (fun x : Fin q1 => x.val) heq)
      have hcol := hf _ _ hadj
      rw [q9] at hcol
      unfold q6 at hcol
      rw [if_pos hab] at hcol
      have := congrArg Fin.val hcol
      dsimp at this
      omega
    have hcard := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at hcard
    omega
  · set r : Fin 3 := ⟨c.val - 1, by omega⟩
    have himg : ∀ v : Fin q1, q5 (f v) = r := by
      intro v
      obtain ⟨u, huv⟩ := q4 v
      have hcol := hf v u huv
      rw [q9] at hcol
      unfold q6 at hcol
      split_ifs at hcol with heq
      · apply Fin.ext
        have := congrArg Fin.val hcol
        dsimp [r] at this ⊢
        omega
      · exact absurd hcol.symm hc0
    have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun x : Fin q2 => q5 x = r) := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨v, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact himg v
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin, q10 r] at hle
    dsimp [q1, q0] at hle
    omega

-- Elementary 3-color Ramsey upper bound for cliques

def q13 (a b c : ℕ) : ℕ :=
  if a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1 then 1
  else q13 (a - 1) b c + q13 a (b - 1) c + q13 a b (c - 1)
termination_by a + b + c

lemma q14 (a b c : ℕ) : 1 ≤ q13 a b c := by
  unfold q13
  split_ifs with h
  · omega
  · have h1 := q14 (a - 1) b c
    omega
termination_by a + b + c

def q15 {n : ℕ} (color : Sym2 (Fin n) → Fin 3) (col : Fin 3) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T ⊆ S ∧ T.card = k ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → color s(x, y) = col

lemma q16 {n : ℕ} {color : Sym2 (Fin n) → Fin 3} {col : Fin 3}
    {S1 S2 : Finset (Fin n)} {k : ℕ} (hsub : S1 ⊆ S2) (h : q15 color col S1 k) :
    q15 color col S2 k := by
  rcases h with ⟨T, hT, hcard, hcol⟩
  exact ⟨T, hT.trans hsub, hcard, hcol⟩

lemma q17 {n : ℕ} (color : Sym2 (Fin n) → Fin 3) (col : Fin 3)
    (S : Finset (Fin n)) {k : ℕ} (hk : k ≤ 1) (hS : 1 ≤ S.card) :
    q15 color col S k := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact ⟨∅, Finset.empty_subset S, rfl, by simp⟩
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
    intro x hx y hy hne
    simp only [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne

lemma q18 {n : ℕ} (color : Sym2 (Fin n) → Fin 3) (a b c : ℕ) (S : Finset (Fin n))
    (hS : q13 a b c ≤ S.card) :
    q15 color 0 S a ∨ q15 color 1 S b ∨ q15 color 2 S c := by
  by_cases hbase : a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1
  · have h1 : 1 ≤ S.card := le_trans (q14 a b c) hS
    rcases hbase with ha | hb | hc
    · exact Or.inl (q17 color 0 S ha h1)
    · exact Or.inr (Or.inl (q17 color 1 S hb h1))
    · exact Or.inr (Or.inr (q17 color 2 S hc h1))
  · push_neg at hbase
    rcases hbase with ⟨ha, hb, hc⟩
    have hdef : q13 a b c = q13 (a - 1) b c + q13 a (b - 1) c + q13 a b (c - 1) := by
      conv_lhs => unfold q13
      rw [if_neg (by omega)]
    rw [hdef] at hS
    have hposA := q14 (a - 1) b c
    have hposB := q14 a (b - 1) c
    have hposC := q14 a b (c - 1)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    set S' := S.erase v
    have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
    set S0 := S'.filter (fun u => color s(v, u) = 0)
    set S1 := S'.filter (fun u => color s(v, u) = 1)
    set S2 := S'.filter (fun u => color s(v, u) = 2)
    have hcov : S' ⊆ S0 ∪ S1 ∪ S2 := by
      intro u hu
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
      have hfin := (color s(v, u)).isLt
      have hcases : color s(v, u) = 0 ∨ color s(v, u) = 1 ∨ color s(v, u) = 2 := by
        rcases color s(v, u) with ⟨val, hlt⟩
        interval_cases val
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hcases with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hu, h0⟩)
      · exact Or.inl (Or.inr ⟨hu, h1⟩)
      · exact Or.inr ⟨hu, h2⟩
    have hsum : S'.card ≤ S0.card + S1.card + S2.card := by
      calc S'.card ≤ (S0 ∪ S1 ∪ S2).card := Finset.card_le_card hcov
        _ ≤ (S0 ∪ S1).card + S2.card := Finset.card_union_le _ _
        _ ≤ S0.card + S1.card + S2.card := by linarith [Finset.card_union_le S0 S1]
    have hS0_sub : S0 ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset v S)
    have hS1_sub : S1 ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset v S)
    have hS2_sub : S2 ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset v S)
    by_cases h0 : q13 (a - 1) b c ≤ S0.card
    · have ih := q18 color (a - 1) b c S0 h0
      rcases ih with ⟨T, hT, hTc, hTcol⟩ | hB | hC
      · left
        have hvT : v ∉ T := fun h => (Finset.notMem_erase v S) ((Finset.filter_subset _ _) (hT h))
        refine ⟨insert v T, Finset.insert_subset hv (hT.trans hS0_sub), ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hvT, hTc]
          omega
        · intro x hx y hy hne
          simp only [Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hne
          · exact (Finset.mem_filter.mp (hT hy)).2
          · rw [Sym2.eq_swap]
            exact (Finset.mem_filter.mp (hT hx)).2
          · exact hTcol x hx y hy hne
      · exact Or.inr (Or.inl (q16 hS0_sub hB))
      · exact Or.inr (Or.inr (q16 hS0_sub hC))
    · by_cases h1 : q13 a (b - 1) c ≤ S1.card
      · have ih := q18 color a (b - 1) c S1 h1
        rcases ih with hA | ⟨T, hT, hTc, hTcol⟩ | hC
        · exact Or.inl (q16 hS1_sub hA)
        · right; left
          have hvT : v ∉ T := fun h => (Finset.notMem_erase v S) ((Finset.filter_subset _ _) (hT h))
          refine ⟨insert v T, Finset.insert_subset hv (hT.trans hS1_sub), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hvT, hTc]
            omega
          · intro x hx y hy hne
            simp only [Finset.mem_insert] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact absurd rfl hne
            · exact (Finset.mem_filter.mp (hT hy)).2
            · rw [Sym2.eq_swap]
              exact (Finset.mem_filter.mp (hT hx)).2
            · exact hTcol x hx y hy hne
        · exact Or.inr (Or.inr (q16 hS1_sub hC))
      · have h2 : q13 a b (c - 1) ≤ S2.card := by omega
        have ih := q18 color a b (c - 1) S2 h2
        rcases ih with hA | hB | ⟨T, hT, hTc, hTcol⟩
        · exact Or.inl (q16 hS2_sub hA)
        · exact Or.inr (Or.inl (q16 hS2_sub hB))
        · right; right
          have hvT : v ∉ T := fun h => (Finset.notMem_erase v S) ((Finset.filter_subset _ _) (hT h))
          refine ⟨insert v T, Finset.insert_subset hv (hT.trans hS2_sub), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hvT, hTc]
            omega
          · intro x hx y hy hne
            simp only [Finset.mem_insert] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact absurd rfl hne
            · exact (Finset.mem_filter.mp (hT hy)).2
            · rw [Sym2.eq_swap]
              exact (Finset.mem_filter.mp (hT hx)).2
            · exact hTcol x hx y hy hne
termination_by a + b + c

-- Greedy maximal matching in a single color

lemma q19 {n : ℕ} (color : Sym2 (Fin n) → Fin 3) (c : Fin 3) :
    ∀ S : Finset (Fin n),
      ∃ (k : ℕ) (p q : Fin k → Fin n),
        (∀ i, p i ∈ S ∧ q i ∈ S ∧ p i ≠ q i ∧ color s(p i, q i) = c) ∧
        (∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ q j) ∧
        ∃ U : Finset (Fin n), U ⊆ S ∧ U.card ≤ 2 * k ∧
          ∀ x ∈ S \ U, ∀ y ∈ S \ U, x ≠ y → color s(x, y) ≠ c := by
  intro S
  induction hN : S.card using Nat.strong_induction_on generalizing S with
  | h N ih =>
    by_cases hex : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ color s(x, y) = c
    · rcases hex with ⟨x, hxS, y, hyS, hxy, hcol⟩
      set S' := (S.erase x).erase y
      have hS'_lt : S'.card < N := by
        have h1 : S'.card ≤ (S.erase x).card := Finset.card_erase_le
        have h2 : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hxS
        have h3 : 0 < S.card := Finset.card_pos.mpr ⟨x, hxS⟩
        omega
      obtain ⟨k', p', q', hmem', hdisj', U', hU'sub, hU'card, hno'⟩ := ih S'.card hS'_lt S' rfl
      refine ⟨k' + 1,
        fun i => if h : i.val < k' then p' ⟨i.val, h⟩ else x,
        fun i => if h : i.val < k' then q' ⟨i.val, h⟩ else y, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        by_cases h : i.val < k'
        · rw [dif_pos h, dif_pos h]
          have hm := hmem' ⟨i.val, h⟩
          have hS'S : S' ⊆ S := (Finset.erase_subset y _).trans (Finset.erase_subset x S)
          exact ⟨hS'S hm.1, hS'S hm.2.1, hm.2.2.1, hm.2.2.2⟩
        · rw [dif_neg h, dif_neg h]
          exact ⟨hxS, hyS, hxy, hcol⟩
      · intro i j hij
        dsimp only
        have hxS' : x ∉ S' := fun h => (Finset.notMem_erase x S) (Finset.erase_subset y _ h)
        have hyS' : y ∉ S' := Finset.notMem_erase y _
        by_cases hi : i.val < k' <;> by_cases hj : j.val < k'
        · rw [dif_pos hi, dif_pos hj, dif_pos hi, dif_pos hj]
          have hne' : (⟨i.val, hi⟩ : Fin k') ≠ ⟨j.val, hj⟩ := by
            intro heq
            apply hij
            exact Fin.ext (congrArg (fun x : Fin k' => x.val) heq)
          exact hdisj' ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne'
        · rw [dif_pos hi, dif_neg hj, dif_pos hi, dif_neg hj]
          have hm := hmem' ⟨i.val, hi⟩
          exact ⟨fun h => hxS' (h ▸ hm.1), fun h => hyS' (h ▸ hm.1), fun h => hyS' (h ▸ hm.2.1)⟩
        · rw [dif_neg hi, dif_pos hj, dif_neg hi, dif_pos hj]
          have hm := hmem' ⟨j.val, hj⟩
          exact ⟨fun h => hxS' (h.symm ▸ hm.1), fun h => hxS' (h.symm ▸ hm.2.1), fun h => hyS' (h.symm ▸ hm.2.1)⟩
        · exfalso
          apply hij
          exact Fin.ext (by omega)
      · refine ⟨insert x (insert y U'), ?_, ?_, ?_⟩
        · exact Finset.insert_subset hxS (Finset.insert_subset hyS (hU'sub.trans ((Finset.erase_subset y _).trans (Finset.erase_subset x S))))
        · calc (insert x (insert y U')).card
              ≤ (insert y U').card + 1 := Finset.card_insert_le _ _
            _ ≤ U'.card + 1 + 1 := by linarith [Finset.card_insert_le y U']
            _ ≤ 2 * (k' + 1) := by omega
        · intro u hu v hv huv
          have hmemS' : ∀ z, z ∈ S \ insert x (insert y U') → z ∈ S' \ U' := by
            intro z hz
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hz ⊢
            refine ⟨Finset.mem_erase.mpr ⟨hz.2.2.1, Finset.mem_erase.mpr ⟨hz.2.1, hz.1⟩⟩, hz.2.2.2⟩
          exact hno' u (hmemS' u hu) v (hmemS' v hv) huv
    · push_neg at hex
      refine ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ∅, Finset.empty_subset S, by simp, ?_⟩
      intro x hx y hy hxy
      rw [Finset.sdiff_empty] at hx hy
      exact hex x hx y hy hxy

lemma q20 (color : Sym2 (Fin q2) → Fin 3) (c : Fin 3)
    (Q : Finset (Fin q2)) (hQcard : Q.card = 4)
    (hQcol : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → color s(x, y) = c)
    (k : ℕ) (hk : q0 ≤ k) (p q : Fin k → Fin q2)
    (hmem : ∀ i, p i ∈ Finset.univ \ Q ∧ q i ∈ Finset.univ \ Q ∧ p i ≠ q i ∧ color s(p i, q i) = c)
    (hdisj : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ q j) :
    ∃ (f : Fin q1 ↪ Fin q2) (col : Fin 3),
      ∀ i j, q3.Adj i j → color s(f i, f j) = col := by
  let eQ : Fin 4 ≃ Q := (Q.equivFin.trans (Equiv.cast (by rw [hQcard]))).symm
  let fFun : Fin q1 → Fin q2 := fun i =>
    if h4 : i.val < 4 then (eQ ⟨i.val, h4⟩).val
    else if i.val % 2 = 0 then p ⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩
    else q ⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    dsimp [fFun] at hij
    by_cases hi4 : i.val < 4 <;> by_cases hj4 : j.val < 4
    · rw [dif_pos hi4, dif_pos hj4] at hij
      have hsub : eQ ⟨i.val, hi4⟩ = eQ ⟨j.val, hj4⟩ := Subtype.ext hij
      have hfin := eQ.injective hsub
      exact Fin.ext (congrArg (fun x : Fin 4 => x.val) hfin)
    · rw [dif_pos hi4, dif_neg hj4] at hij
      exfalso
      have hmemQ : (eQ ⟨i.val, hi4⟩).val ∈ Q := (eQ ⟨i.val, hi4⟩).property
      split_ifs at hij
      · exact (Finset.mem_sdiff.mp (hmem _).1).2 (hij ▸ hmemQ)
      · exact (Finset.mem_sdiff.mp (hmem _).2.1).2 (hij ▸ hmemQ)
    · rw [dif_neg hi4, dif_pos hj4] at hij
      exfalso
      have hmemQ : (eQ ⟨j.val, hj4⟩).val ∈ Q := (eQ ⟨j.val, hj4⟩).property
      split_ifs at hij
      · exact (Finset.mem_sdiff.mp (hmem _).1).2 (hij.symm ▸ hmemQ)
      · exact (Finset.mem_sdiff.mp (hmem _).2.1).2 (hij.symm ▸ hmemQ)
    · rw [dif_neg hi4, dif_neg hj4] at hij
      by_cases hip : i.val % 2 = 0 <;> by_cases hjp : j.val % 2 = 0
      · rw [if_pos hip, if_pos hjp] at hij
        by_contra hne
        have hidx : (⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ : Fin k) ≠
            ⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ := by
          intro h
          apply hne
          have hv := congrArg Fin.val h
          dsimp at hv
          exact Fin.ext (by omega)
        exact (hdisj _ _ hidx).1 hij
      · rw [if_pos hip, if_neg hjp] at hij
        by_cases heq_idx : (i.val - 4) / 2 = (j.val - 4) / 2
        · have hidx : (⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ : Fin k) =
              ⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ := Fin.ext heq_idx
          rw [hidx] at hij
          exact absurd hij (hmem _).2.2.1
        · have hidx : (⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ : Fin k) ≠
              ⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ := fun h => heq_idx (congrArg Fin.val h)
          exact absurd hij (hdisj _ _ hidx).2.1
      · rw [if_neg hip, if_pos hjp] at hij
        by_cases heq_idx : (i.val - 4) / 2 = (j.val - 4) / 2
        · have hidx : (⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ : Fin k) =
              ⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ := Fin.ext heq_idx
          rw [hidx] at hij
          exact absurd hij.symm (hmem _).2.2.1
        · have hidx : (⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ : Fin k) ≠
              ⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ := fun h => heq_idx (congrArg Fin.val h).symm
          exact absurd hij.symm (hdisj _ _ hidx).2.1
      · rw [if_neg hip, if_neg hjp] at hij
        by_contra hne
        have hidx : (⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ : Fin k) ≠
            ⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ := by
          intro h
          apply hne
          have hv := congrArg Fin.val h
          dsimp at hv
          exact Fin.ext (by omega)
        exact (hdisj _ _ hidx).2.2 hij
  refine ⟨⟨fFun, hf_inj⟩, c, ?_⟩
  intro i j hadj
  rcases hadj with ⟨hi4, hj4, hne⟩ | ⟨hi4, hj4, ⟨hip, hji⟩ | ⟨hjp, hij⟩⟩
  · have hfi : fFun i = (eQ ⟨i.val, hi4⟩).val := dif_pos hi4
    have hfj : fFun j = (eQ ⟨j.val, hj4⟩).val := dif_pos hj4
    rw [show (⟨fFun, hf_inj⟩ : Fin q1 ↪ Fin q2) i = fFun i from rfl,
        show (⟨fFun, hf_inj⟩ : Fin q1 ↪ Fin q2) j = fFun j from rfl, hfi, hfj]
    exact hQcol _ (eQ ⟨i.val, hi4⟩).property _ (eQ ⟨j.val, hj4⟩).property
      (fun h => hne (Fin.ext (congrArg (fun x : Fin 4 => x.val) (eQ.injective (Subtype.ext h)))))
  · have hni : ¬ i.val < 4 := by omega
    have hnj : ¬ j.val < 4 := by omega
    have hjp : ¬ j.val % 2 = 0 := by omega
    have hfi : fFun i = p ⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ := by
      dsimp [fFun]; rw [dif_neg hni, if_pos hip]
    have hfj : fFun j = q ⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ := by
      dsimp [fFun]; rw [dif_neg hnj, if_neg hjp]
    have hidx : (⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ : Fin k) =
        ⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ := Fin.ext (by dsimp; omega)
    rw [show (⟨fFun, hf_inj⟩ : Fin q1 ↪ Fin q2) i = fFun i from rfl,
        show (⟨fFun, hf_inj⟩ : Fin q1 ↪ Fin q2) j = fFun j from rfl, hfi, hfj, hidx]
    exact (hmem _).2.2.2
  · have hni : ¬ i.val < 4 := by omega
    have hnj : ¬ j.val < 4 := by omega
    have hip : ¬ i.val % 2 = 0 := by omega
    have hfi : fFun i = q ⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ := by
      dsimp [fFun]; rw [dif_neg hni, if_neg hip]
    have hfj : fFun j = p ⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ := by
      dsimp [fFun]; rw [dif_neg hnj, if_pos hjp]
    have hidx : (⟨(i.val - 4) / 2, by have hi := i.isLt; dsimp [q1] at hi; omega⟩ : Fin k) =
        ⟨(j.val - 4) / 2, by have hj := j.isLt; dsimp [q1] at hj; omega⟩ := Fin.ext (by dsimp; omega)
    rw [show (⟨fFun, hf_inj⟩ : Fin q1 ↪ Fin q2) i = fFun i from rfl,
        show (⟨fFun, hf_inj⟩ : Fin q1 ↪ Fin q2) j = fFun j from rfl, hfi, hfj, hidx, Sym2.eq_swap]
    exact (hmem _).2.2.2

lemma q21 (color : Sym2 (Fin q2) → Fin 3)
    (hno : ¬ ∃ (f : Fin q1 ↪ Fin q2) (col : Fin 3),
      ∀ i j, q3.Adj i j → color s(f i, f j) = col)
    (c : Fin 3) :
    ∃ (b : Bool) (U : Finset (Fin q2)),
      U.card ≤ (if b then 2 * q0 + 2 else 0) ∧
      ¬ q15 color c (Finset.univ \ U) (if b then 2 else 4) := by
  by_cases hK4 : q15 color c Finset.univ 4
  · rcases hK4 with ⟨Q, _, hQcard, hQcol⟩
    obtain ⟨k, p, q, hmem, hdisj, U', hU'sub, hU'card, hno'⟩ :=
      q19 color c (Finset.univ \ Q)
    have hk_lt : k < q0 := by
      by_contra hge
      push_neg at hge
      exact hno (q20 color c Q hQcard hQcol k hge p q hmem hdisj)
    refine ⟨true, Q ∪ U', ?_, ?_⟩
    · simp only [ite_true]
      calc (Q ∪ U').card ≤ Q.card + U'.card := Finset.card_union_le Q U'
        _ ≤ 4 + 2 * k := by omega
        _ ≤ 2 * q0 + 2 := by omega
    · simp only [ite_true]
      rintro ⟨T, hTsub, hTcard, hTcol⟩
      obtain ⟨x, hxT, y, hyT, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      have hx' : x ∈ (Finset.univ \ Q) \ U' := by
        have hx := hTsub hxT
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢
        exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
      have hy' : y ∈ (Finset.univ \ Q) \ U' := by
        have hy := hTsub hyT
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hy ⊢
        exact ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩
      exact hno' x hx' y hy' hxy (hTcol x hxT y hyT hxy)
  · refine ⟨false, ∅, by simp, ?_⟩
    simp only [ite_false, Finset.sdiff_empty]
    exact hK4

lemma q22 (a b c : ℕ) (h : a ≤ 1) : q13 a b c = 1 := by
  unfold q13; rw [if_pos (Or.inl h)]

lemma q23 (a b c : ℕ) (h : b ≤ 1) : q13 a b c = 1 := by
  unfold q13; rw [if_pos (Or.inr (Or.inl h))]

lemma q24 (a b c : ℕ) (h : c ≤ 1) : q13 a b c = 1 := by
  unfold q13; rw [if_pos (Or.inr (Or.inr h))]

lemma q25 (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    q13 a b c = q13 (a - 1) b c + q13 a (b - 1) c + q13 a b (c - 1) := by
  conv_lhs => unfold q13
  rw [if_neg (by omega)]

lemma q26 (a b c : ℕ) : q13 a b c = q13 b a c := by
  by_cases h : a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1
  · rcases h with ha | hb | hc
    · rw [q22 _ _ _ ha, q23 _ _ _ ha]
    · rw [q23 _ _ _ hb, q22 _ _ _ hb]
    · rw [q24 _ _ _ hc, q24 _ _ _ hc]
  · push_neg at h
    rcases h with ⟨ha, hb, hc⟩
    rw [q25 a b c (by omega) (by omega) (by omega),
        q25 b a c (by omega) (by omega) (by omega),
        q26 (a - 1) b c, q26 a (b - 1) c, q26 a b (c - 1)]
    omega
termination_by a + b + c

lemma q27 (a b c : ℕ) : q13 a b c = q13 a c b := by
  by_cases h : a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1
  · rcases h with ha | hb | hc
    · rw [q22 _ _ _ ha, q22 _ _ _ ha]
    · rw [q23 _ _ _ hb, q24 _ _ _ hb]
    · rw [q24 _ _ _ hc, q23 _ _ _ hc]
  · push_neg at h
    rcases h with ⟨ha, hb, hc⟩
    rw [q25 a b c (by omega) (by omega) (by omega),
        q25 a c b (by omega) (by omega) (by omega),
        q27 (a - 1) b c, q27 a (b - 1) c, q27 a b (c - 1)]
    omega
termination_by a + b + c

lemma q28 : q13 2 2 2 = 3 := by
  rw [q25 2 2 2 (by omega) (by omega) (by omega),
      q22 _ _ _ (by omega), q23 _ _ _ (by omega), q24 _ _ _ (by omega)]

lemma q29 : q13 3 2 2 = 5 := by
  rw [q25 3 2 2 (by omega) (by omega) (by omega), q28,
      q23 _ _ _ (by omega), q24 _ _ _ (by omega)]

lemma q30 : q13 4 2 2 = 7 := by
  rw [q25 4 2 2 (by omega) (by omega) (by omega), q29,
      q23 _ _ _ (by omega), q24 _ _ _ (by omega)]

lemma q31 : q13 3 3 2 = 11 := by
  rw [q25 3 3 2 (by omega) (by omega) (by omega),
      q26 2 3 2, q29, q24 _ _ _ (by omega)]

lemma q32 : q13 4 3 2 = 19 := by
  rw [q25 4 3 2 (by omega) (by omega) (by omega), q31, q30,
      q24 _ _ _ (by omega)]

lemma q33 : q13 4 4 2 = 39 := by
  rw [q25 4 4 2 (by omega) (by omega) (by omega),
      q26 3 4 2, q32, q24 _ _ _ (by omega)]

lemma q34 : q13 3 3 3 = 33 := by
  rw [q25 3 3 3 (by omega) (by omega) (by omega),
      q26 2 3 3, q27 3 2 3, q31]

lemma q35 : q13 4 3 3 = 71 := by
  rw [q25 4 3 3 (by omega) (by omega) (by omega), q34,
      q27 4 2 3, q32]

lemma q36 : q13 4 4 3 = 181 := by
  rw [q25 4 4 3 (by omega) (by omega) (by omega),
      q26 3 4 3, q35, q33]

lemma q37 : q13 4 4 4 = 543 := by
  rw [q25 4 4 4 (by omega) (by omega) (by omega),
      q26 3 4 4, q27 4 3 4, q36]

lemma q38 : ∀ b0 b1 b2 : Bool,
    q13 (if b0 then 2 else 4) (if b1 then 2 else 4) (if b2 then 2 else 4) +
      (if b0 then 2 * q0 + 2 else 0) +
      (if b1 then 2 * q0 + 2 else 0) +
      (if b2 then 2 * q0 + 2 else 0) ≤ q2 := by
  intro b0 b1 b2
  cases b0 <;> cases b1 <;> cases b2 <;> dsimp [q2, q1, q0]
  · rw [q37]; omega
  · rw [q33]; omega
  · rw [q27 4 2 4, q33]; omega
  · rw [q30]; omega
  · rw [q26 2 4 4, q27 4 2 4, q33]; omega
  · rw [q26 2 4 2, q30]; omega
  · rw [q27 2 2 4, q26 2 4 2, q30]; omega
  · rw [q28]

lemma q39 (color : Sym2 (Fin q2) → Fin 3) :
    ∃ (f : Fin q1 ↪ Fin q2) (col : Fin 3),
      ∀ i j, q3.Adj i j → color s(f i, f j) = col := by
  by_contra hno
  obtain ⟨b0, U0, hU0c, hU0cl⟩ := q21 color hno 0
  obtain ⟨b1, U1, hU1c, hU1cl⟩ := q21 color hno 1
  obtain ⟨b2, U2, hU2c, hU2cl⟩ := q21 color hno 2
  set W := Finset.univ \ (U0 ∪ U1 ∪ U2)
  have hWcard : q13 (if b0 then 2 else 4) (if b1 then 2 else 4) (if b2 then 2 else 4) ≤ W.card := by
    have hunion : (U0 ∪ U1 ∪ U2).card ≤ U0.card + U1.card + U2.card := by
      calc (U0 ∪ U1 ∪ U2).card ≤ (U0 ∪ U1).card + U2.card := Finset.card_union_le _ _
        _ ≤ U0.card + U1.card + U2.card := by linarith [Finset.card_union_le U0 U1]
    have hdiff : (Finset.univ : Finset (Fin q2)).card - (U0 ∪ U1 ∪ U2).card ≤ W.card :=
      Finset.le_card_sdiff _ _
    simp only [Finset.card_univ, Fintype.card_fin] at hdiff
    have hchk := q38 b0 b1 b2
    omega
  have hram := q18 color (if b0 then 2 else 4) (if b1 then 2 else 4) (if b2 then 2 else 4) W hWcard
  have hW0 : W ⊆ Finset.univ \ U0 := by
    intro x hx
    simp only [W, Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢
    exact ⟨hx.1, hx.2.1.1⟩
  have hW1 : W ⊆ Finset.univ \ U1 := by
    intro x hx
    simp only [W, Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢
    exact ⟨hx.1, hx.2.1.2⟩
  have hW2 : W ⊆ Finset.univ \ U2 := by
    intro x hx
    simp only [W, Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  rcases hram with h0 | h1 | h2
  · exact hU0cl (q16 hW0 h0)
  · exact hU1cl (q16 hW1 h1)
  · exact hU2cl (q16 hW2 h2)

end OMA.P_arxiv_1902_00612

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1902_00612.main) := by
  intro hmain
  have hiff := hmain OMA.P_arxiv_1902_00612.q1 OMA.P_arxiv_1902_00612.q3
    OMA.P_arxiv_1902_00612.q4 OMA.P_arxiv_1902_00612.q2
  have hall := hiff.mp OMA.P_arxiv_1902_00612.q39
  have h4 := hall 4 (by decide) OMA.P_arxiv_1902_00612.q8
  rcases h4 with hmono | hrain
  · exact OMA.P_arxiv_1902_00612.q12 hmono
  · exact OMA.P_arxiv_1902_00612.q11 hrain
