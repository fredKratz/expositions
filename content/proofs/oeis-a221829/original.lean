import OMAStatements.S_oeis_a221829

open OMA.S_oeis_a221829 PowerSeries

private abbrev Rw := Fin 2 → Move
private abbrev V := ℕ × ℕ
private abbrev Q := V × Rw

private instance (priority := high) decRw : DecidableEq Rw := fun f g =>
  decidable_of_iff (f 0 = g 0 ∧ f 1 = g 1) (by
    constructor
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
    · rintro rfl; exact ⟨rfl, rfl⟩)

private def tr (f : Fin 2 → ℕ) : V := (f 0, f 1)

-- What a column of moves sends to the column at offset k, row i.
private def Cf (k : ℤ) (r : Rw) (i : Fin 2) : ℕ :=
  ∑ i' : Fin 2, if (r i').dc = k ∧ (i' : ℤ) + (r i').dr = i then 1 else 0

private def H (r : Rw) : V := tr (Cf 0 r)
private def U (r : Rw) : V := tr (Cf (-1) r)
private def D (r : Rw) : V := tr (Cf 1 r)

private def colOK (t b : Bool) (r : Rw) : Prop :=
  ∀ i : Fin 2, (t = true → (r i).dc ≠ -1) ∧ (b = true → (r i).dc ≠ 1) ∧
    0 ≤ (i : ℤ) + (r i).dr ∧ (i : ℤ) + (r i).dr < 2 ∧
    ∀ i' : Fin 2, (i : ℤ) + (r i).dr = i' → (r i).dc = 0 → allowed (r i) (r i')

private instance (t b : Bool) : DecidablePred (colOK t b) := fun r => by
  unfold colOK; infer_instance

private def pairOK (r s : Rw) : Prop :=
  ∀ i i' : Fin 2, ((i : ℤ) + (r i).dr = i' → (r i).dc = 1 → allowed (r i) (s i')) ∧
    ((i' : ℤ) + (s i').dr = i → (s i').dc = -1 → allowed (s i') (r i))

private instance (r : Rw) : DecidablePred (pairOK r) := fun s => by
  unfold pairOK; infer_instance

private def ok (r : Rw) : Prop := colOK false false r

private instance : DecidablePred ok := fun r => by unfold ok; infer_instance

private theorem colOK_iff : ∀ t b r, colOK t b r ↔ ok r ∧ (t = true → U r = 0) ∧
    (b = true → D r = 0) := by
  decide +kernel

private theorem dc_range (m : Move) : -1 ≤ m.dc ∧ m.dc ≤ 1 := by cases m <;> simp [Move.dc]

private theorem valid_iff (n : ℕ) (mv : Fin n → Rw) : valid n mv ↔
    ∀ j : Fin n, colOK (decide ((j : ℕ) = 0)) (decide ((j : ℕ) + 1 = n)) (mv j) ∧
      ∀ j' : Fin n, (j' : ℕ) = j + 1 → pairOK (mv j) (mv j') := by
  constructor
  · rintro ⟨hb, hp⟩ j
    refine ⟨fun i => ?_, fun j' hj i i' => ⟨fun h1 h2 => hp j i j' i' h1 ?_,
      fun h1 h2 => hp j' i' j i h1 ?_⟩⟩
    · obtain ⟨b1, b2, b3, b4⟩ := hb j i
      refine ⟨fun ht => ?_, fun hb' => ?_, b1, b2, fun i' h1 h2 => hp j i j i' h1 (by omega)⟩
      · simp at ht; omega
      · simp at hb'; omega
    · omega
    · omega
  · intro H
    refine ⟨fun j i => ?_, fun j i j' i' h1 h2 => ?_⟩
    · obtain ⟨ht, hb, b1, b2, -⟩ := (H j).1 i
      have := dc_range (mv j i)
      have := j.isLt
      refine ⟨b1, b2, ?_, ?_⟩
      · by_cases h0 : (j : ℕ) = 0
        · have := ht (by simp [h0]); omega
        · omega
      · by_cases h0 : (j : ℕ) + 1 = n
        · have := hb (by simp [h0]); omega
        · omega
    · have hr := dc_range (mv j i)
      rcases (by omega : (mv j i).dc = 0 ∨ (mv j i).dc = 1 ∨ (mv j i).dc = -1) with h | h | h
      · obtain rfl : j' = j := Fin.ext (by omega)
        exact ((H j').1 i).2.2.2.2 i' h1 h
      · exact ((H j).2 j' (by omega) i i').1 h1 h
      · exact ((H j').2 j (by omega) i' i).2 h1 h

private def PH : Rw → List Rw → Prop
  | _, [] => True
  | r, s :: _ => pairOK r s

private def VL : Bool → List Rw → Prop
  | _, [] => True
  | t, r :: rs => colOK t rs.isEmpty r ∧ PH r rs ∧ VL false rs

private theorem VL_ofFn : ∀ (n : ℕ) (t : Bool) (mv : Fin n → Rw), VL t (List.ofFn mv) ↔
    ∀ j : Fin n, colOK (t && decide ((j : ℕ) = 0)) (decide ((j : ℕ) + 1 = n)) (mv j) ∧
      ∀ j' : Fin n, (j' : ℕ) = j + 1 → pairOK (mv j) (mv j') := by
  intro n
  induction n with
  | zero => intro t mv; simp [VL]
  | succ n ih =>
    intro t mv
    rw [List.ofFn_succ, VL, ih, Fin.forall_fin_succ]
    have h1 : (List.ofFn fun i : Fin n => mv i.succ).isEmpty = decide (0 + 1 = n + 1) := by
      cases n <;> simp
    have h2 : PH (mv 0) (List.ofFn fun i : Fin n => mv i.succ) ↔
        ∀ j' : Fin (n + 1), (j' : ℕ) = ((0 : Fin (n + 1)) : ℕ) + 1 → pairOK (mv 0) (mv j') := by
      cases n with
      | zero =>
        simp only [List.ofFn_zero, PH, true_iff]
        intro j' h; have := j'.isLt; simp at h
      | succ m =>
        rw [List.ofFn_succ, PH]
        constructor
        · intro h j' hj
          obtain rfl : j' = (0 : Fin (m + 1)).succ := Fin.ext (by simp at hj ⊢; omega)
          exact h
        · intro h; exact h _ (by simp)
    have h3 : ∀ j : Fin n, (∀ j' : Fin n, (j' : ℕ) = j + 1 → pairOK (mv j.succ) (mv j'.succ)) ↔
        ∀ j' : Fin (n + 1), (j' : ℕ) = (j.succ : ℕ) + 1 → pairOK (mv j.succ) (mv j') := by
      intro j
      rw [Fin.forall_fin_succ (P := fun j' => (j' : ℕ) = (j.succ : ℕ) + 1 → pairOK (mv j.succ) (mv j'))]
      simp [Fin.val_succ]
    rw [h1, h2]
    simp only [h3]
    simp [Fin.val_succ, and_assoc]

private def headU : List Rw → V
  | [] => 0
  | r :: _ => U r

private def occRows : V → List Rw → List V
  | _, [] => []
  | ab, r :: rs => (ab + H r + headU rs) :: occRows (D r) rs

private theorem occRows_length : ∀ (L : List Rw) (ab : V), (occRows ab L).length = L.length
  | [], _ => rfl
  | r :: rs, _ => by simp [occRows, occRows_length rs]

private theorem occ_eq (n : ℕ) (mv : Fin n → Rw) (j : Fin n) (i : Fin 2) :
    occ n mv j i = ∑ j' : Fin n, Cf ((j : ℤ) - j') (mv j') i := by
  unfold occ Cf
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => ?_
  have : ((i' : ℤ) + (mv j' i').dr = i ∧ (j' : ℤ) + (mv j' i').dc = j) ↔
      ((mv j' i').dc = (j : ℤ) - j' ∧ (i' : ℤ) + (mv j' i').dr = i) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  simp only [this]

private theorem C_far (k : ℤ) (hk : 2 ≤ k ∨ k ≤ -2) (r : Rw) (i : Fin 2) : Cf k r i = 0 := by
  unfold Cf
  refine Finset.sum_eq_zero fun i' _ => ?_
  have : (r i').dc ≠ k := by cases r i' <;> simp [Move.dc] <;> omega
  simp [this]

private theorem occ_cons_succ (n : ℕ) (r : Rw) (mv : Fin n → Rw) (i : Fin n) :
    tr (occ (n + 1) (Fin.cons r mv : Fin (n + 1) → Rw) i.succ) =
      (if (i : ℕ) = 0 then D r else 0) + tr (occ n mv i) := by
  have h : ∀ j, occ (n + 1) (Fin.cons r mv : Fin (n + 1) → Rw) i.succ j =
      Cf ((i : ℤ) + 1) r j + occ n mv i j := by
    intro j
    rw [occ_eq, occ_eq, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero]
    congr 1
    push_cast; ring_nf
  by_cases hi : (i : ℕ) = 0
  · simp only [tr, h, hi, if_true, D, Nat.cast_zero, zero_add]
    rfl
  · have h0 : ∀ j, Cf ((i : ℤ) + 1) r j = 0 := fun j => C_far _ (by omega) r j
    simp only [tr, h, h0, hi, if_false, zero_add]

private theorem occ_cons_zero (n : ℕ) (r : Rw) (mv : Fin n → Rw) :
    tr (occ (n + 1) (Fin.cons r mv : Fin (n + 1) → Rw) 0) = H r + headU (List.ofFn mv) := by
  have h : ∀ j, occ (n + 1) (Fin.cons r mv : Fin (n + 1) → Rw) 0 j =
      Cf 0 r j + ∑ i' : Fin n, Cf (-(i' : ℤ) - 1) (mv i') j := by
    intro j
    rw [occ_eq, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero]
    congr 1
    refine Finset.sum_congr rfl fun i' _ => ?_
    push_cast; ring_nf
  cases n with
  | zero =>
    simp only [tr, h, Finset.univ_eq_empty, Finset.sum_empty, add_zero, List.ofFn_zero, headU, H]
  | succ m =>
    have h2 : ∀ j, ∑ i' : Fin (m + 1), Cf (-(i' : ℤ) - 1) (mv i') j = Cf (-1) (mv 0) j := by
      intro j
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      rw [Finset.sum_eq_zero fun i' _ => C_far _ (by omega) _ j]
      simp
    simp only [tr, h, h2, List.ofFn_succ, headU, H, U]
    rfl

private theorem occ_rows : ∀ (n : ℕ) (ab : V) (mv : Fin n → Rw),
    List.ofFn (fun i : Fin n => (if (i : ℕ) = 0 then ab else 0) + tr (occ n mv i)) =
      occRows ab (List.ofFn mv) := by
  intro n
  induction n with
  | zero => intro ab mv; rfl
  | succ n ih =>
    intro ab mv
    rw [← Fin.cons_self_tail mv]
    generalize mv 0 = r
    generalize Fin.tail mv = mv'
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, occRows]
    rw [← ih (D r) mv', occ_cons_zero]
    simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.add_one_ne_zero, if_false, zero_add,
      add_assoc]
    congr 1
    exact List.ofFn_inj.2 (funext fun i => occ_cons_succ n r mv' i)

private theorem hrows (m : ℕ) (mv : Fin (m + 1) → Rw) :
    List.ofFn (fun i => tr (occ (m + 1) mv i)) = occRows 0 (List.ofFn mv) := by
  rw [← occ_rows]
  simp

private theorem hb2 : ∀ r : Rw, (H r).1 ≤ 2 ∧ (H r).2 ≤ 2 ∧ (U r).1 ≤ 2 ∧ (U r).2 ≤ 2 ∧
    (D r).1 ≤ 2 ∧ (D r).2 ≤ 2 := by
  decide +kernel

private theorem occRows_le : ∀ (L : List Rw) (ab : V), ab.1 ≤ 2 → ab.2 ≤ 2 →
    ∀ v ∈ occRows ab L, v.1 ≤ 6 ∧ v.2 ≤ 6
  | [], _, _, _ => by simp [occRows]
  | r :: rs, ab, h1, h2 => by
    intro v hv
    simp only [occRows, List.mem_cons] at hv
    rcases hv with rfl | hv
    · have := hb2 r
      have hu : (headU rs).1 ≤ 2 ∧ (headU rs).2 ≤ 2 := by
        cases rs with
        | nil => simp [headU]
        | cons s _ => have := hb2 s; simp only [headU]; omega
      simp only [Prod.fst_add, Prod.snd_add]; omega
    · exact occRows_le rs (D r) (hb2 r).2.2.2.2.1 (hb2 r).2.2.2.2.2 v hv

private theorem occ_le (m : ℕ) (mv : Fin (m + 1) → Rw) (i : Fin (m + 1)) :
    occ (m + 1) mv i 0 ≤ 6 ∧ occ (m + 1) mv i 1 ≤ 6 := by
  have h := occRows_le (List.ofFn mv) 0 (by simp) (by simp) (tr (occ (m + 1) mv i))
    (by rw [← hrows]; exact List.mem_ofFn.2 ⟨i, rfl⟩)
  exact h

private def RunFrom : Q → List V → Prop
  | _, [] => False
  | q, a :: ws => (ws = [] ∧ D q.2 = 0 ∧ a = q.1) ∨
      ∃ r, ok r ∧ pairOK q.2 r ∧ a = q.1 + U r ∧ RunFrom (D q.2 + H r, r) ws

private theorem fits : ∀ (ws : List V) (ab : V) (r0 : Rw),
    (∃ rs, VL false (r0 :: rs) ∧ occRows ab (r0 :: rs) = ws) ↔
      ok r0 ∧ RunFrom (ab + H r0, r0) ws := by
  intro ws
  induction ws with
  | nil => intro ab r0; simp [occRows, RunFrom]
  | cons a ws ih =>
    intro ab r0
    constructor
    · rintro ⟨rs, ⟨hv, hph, hvl⟩, he⟩
      rw [colOK_iff] at hv
      simp only [occRows, List.cons.injEq] at he
      obtain ⟨ha, hws⟩ := he
      cases rs with
      | nil =>
        refine ⟨hv.1, Or.inl ⟨?_, hv.2.2 rfl, ?_⟩⟩
        · rw [← hws]; rfl
        · rw [← ha]; simp [headU]
      | cons r1 rs' =>
        have := (ih (D r0) r1).1 ⟨rs', hvl, hws⟩
        refine ⟨hv.1, Or.inr ⟨r1, this.1, hph, ?_, this.2⟩⟩
        rw [← ha]; rfl
    · rintro ⟨hok, ⟨h1, h2, h3⟩ | ⟨r1, hr1, hp, ha, hrun⟩⟩
      · refine ⟨[], ⟨(colOK_iff _ _ _).2 ⟨hok, by simp, fun _ => h2⟩, trivial, trivial⟩, ?_⟩
        simp [occRows, headU, h1, h3]
      · obtain ⟨rs', hv', he'⟩ := (ih (D r0) r1).2 ⟨hr1, hrun⟩
        refine ⟨r1 :: rs', ⟨(colOK_iff _ _ _).2 ⟨hok, by simp, by simp⟩, hp, hv'⟩, ?_⟩
        simp only [occRows] at he' ⊢
        rw [he', ha]
        rfl

private theorem sem (m : ℕ) (ws : List V) (hl : ws.length = m + 1) :
    (∃ mv, valid (m + 1) mv ∧ List.ofFn (fun i => tr (occ (m + 1) mv i)) = ws) ↔
      ∃ r0, ok r0 ∧ U r0 = 0 ∧ RunFrom (H r0, r0) ws := by
  have hval : ∀ mv : Fin (m + 1) → Rw, valid (m + 1) mv ↔ VL true (List.ofFn mv) := by
    intro mv
    rw [valid_iff, VL_ofFn]
    simp
  have hVL : ∀ r0 rs, VL true (r0 :: rs) ↔ U r0 = 0 ∧ VL false (r0 :: rs) := by
    intro r0 rs
    rw [VL, VL, colOK_iff, colOK_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hp, h4⟩; exact ⟨h2 rfl, ⟨h1, by simp, h3⟩, hp, h4⟩
    · rintro ⟨h0, ⟨h1, -, h3⟩, hp, h4⟩; exact ⟨⟨h1, fun _ => h0, h3⟩, hp, h4⟩
  constructor
  · rintro ⟨mv, hv, he⟩
    rw [hval, List.ofFn_succ] at hv
    rw [hrows, List.ofFn_succ] at he
    obtain ⟨hu, hv'⟩ := (hVL _ _).1 hv
    obtain ⟨hok, hrun⟩ := (fits ws 0 (mv 0)).1 ⟨_, hv', he⟩
    exact ⟨mv 0, hok, hu, by simpa using hrun⟩
  · rintro ⟨r0, hok, hu, hrun⟩
    obtain ⟨rs, hv, he⟩ := (fits ws 0 r0).2 ⟨hok, by simpa using hrun⟩
    have hlen : (r0 :: rs).length = m + 1 := by rw [← occRows_length _ 0, he, hl]
    have hL : List.ofFn (fun i : Fin (m + 1) => (r0 :: rs)[(i : ℕ)]'(by omega)) = r0 :: rs := by
      apply List.ext_getElem (by simp [hlen]); intro k h1 h2; cases k <;> simp
    refine ⟨fun i => (r0 :: rs)[(i : ℕ)]'(by omega), ?_, ?_⟩
    · rw [hval, hL, hVL]
      exact ⟨hu, hv⟩
    · rw [hrows, hL, he]

private def rd : List (Rw × V × V × V) := [(![Move.left, Move.left], (0, 0), (1, 1), (0, 0)), (![Move.left, Move.right], (0, 0), (1, 0), (0, 1)), (![Move.left, Move.upRight], (0, 0), (1, 0), (1, 0)), (![Move.right, Move.left], (0, 0), (0, 1), (1, 0)), (![Move.right, Move.right], (0, 0), (0, 0), (1, 1)), (![Move.right, Move.up], (1, 0), (0, 0), (1, 0)), (![Move.right, Move.upRight], (0, 0), (0, 0), (2, 0)), (![Move.down, Move.left], (0, 1), (0, 1), (0, 0)), (![Move.downLeft, Move.left], (0, 0), (0, 2), (0, 0)), (![Move.downLeft, Move.right], (0, 0), (0, 1), (0, 1)), (![Move.downLeft, Move.upRight], (0, 0), (0, 1), (1, 0))]

private def SS : Fin 13 → List Q := ![[((0, 0), ![Move.right, Move.right]), ((0, 0), ![Move.right, Move.upRight]), ((1, 0), ![Move.right, Move.up])],
  [((1, 1), ![Move.right, Move.right]), ((2, 0), ![Move.right, Move.right]), ((2, 0), ![Move.right, Move.upRight]), ((3, 0), ![Move.right, Move.up])],
  [((2, 0), ![Move.right, Move.left]), ((2, 1), ![Move.down, Move.left])],
  [((1, 0), ![Move.downLeft, Move.right]), ((1, 0), ![Move.downLeft, Move.upRight]), ((1, 0), ![Move.right, Move.left]), ((1, 1), ![Move.down, Move.left])],
  [((1, 0), ![Move.right, Move.right]), ((1, 0), ![Move.right, Move.upRight]), ((2, 0), ![Move.right, Move.up])],
  [((1, 0), ![Move.downLeft, Move.left])],
  [((1, 1), ![Move.right, Move.right])],
  [((0, 0), ![Move.right, Move.right]), ((0, 0), ![Move.right, Move.upRight]), ((1, 0), ![Move.downLeft, Move.right]), ((1, 0), ![Move.downLeft, Move.upRight]), ((1, 0), ![Move.right, Move.left]), ((1, 0), ![Move.right, Move.up]), ((1, 1), ![Move.down, Move.left])],
  [((0, 0), ![Move.downLeft, Move.right]), ((0, 0), ![Move.downLeft, Move.upRight]), ((0, 0), ![Move.right, Move.left]), ((0, 1), ![Move.down, Move.left]), ((1, 0), ![Move.downLeft, Move.left])],
  [((0, 0), ![Move.downLeft, Move.left])],
  [((0, 1), ![Move.right, Move.right]), ((1, 0), ![Move.right, Move.right]), ((1, 0), ![Move.right, Move.upRight]), ((2, 0), ![Move.right, Move.up])],
  [((0, 0), ![Move.downLeft, Move.right]), ((0, 0), ![Move.downLeft, Move.upRight]), ((0, 0), ![Move.right, Move.left]), ((0, 1), ![Move.down, Move.left])],
  []]

private def tblL : List (List ℕ) := [[1, 2, 12, 12, 12, 12, 12, 4, 3, 5, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [12, 12, 12, 12, 12, 12, 12, 12, 6, 12, 12, 12, 12, 12, 1, 2, 12, 12, 12, 12, 12, 4, 3, 5, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 4, 7, 8, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [12, 12, 12, 12, 12, 12, 12, 10, 7, 8, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [12, 12, 12, 12, 12, 12, 12, 1, 2, 12, 12, 12, 12, 12, 4, 3, 5, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [12, 12, 12, 12, 12, 12, 12, 0, 11, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [12, 12, 12, 12, 12, 12, 12, 12, 6, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [1, 2, 12, 12, 12, 12, 12, 10, 7, 8, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [10, 7, 8, 9, 12, 12, 12, 0, 11, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [0, 11, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [12, 6, 12, 12, 12, 12, 12, 1, 2, 12, 12, 12, 12, 12, 4, 3, 5, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [10, 7, 8, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12]]

-- The subset automaton.
private def AccS (S : List Q) (ws : List V) : Prop := ∃ q ∈ S, RunFrom q ws

private def stepL (S : List Q) (a : V) : List Q :=
  S.flatMap fun q => (rd.filter fun x => decide (a = q.1 + x.2.2.1 ∧ pairOK q.2 x.1)).map
    fun x => (D q.2 + x.2.1, x.1)

private def finB (S : List Q) (a : V) : Bool := S.any fun q => decide (D q.2 = 0 ∧ a = q.1)

private theorem rd_sound : ∀ x ∈ rd, ok x.1 ∧ x.2 = (H x.1, U x.1, D x.1) := by decide +kernel

private theorem rd_complete : ∀ r, ok r → (r, H r, U r, D r) ∈ rd := by decide +kernel

private theorem mem_stepL (S : List Q) (a : V) (q' : Q) : q' ∈ stepL S a ↔
    ∃ q ∈ S, ∃ r, ok r ∧ pairOK q.2 r ∧ a = q.1 + U r ∧ q' = (D q.2 + H r, r) := by
  simp only [stepL, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, x, ⟨hx, ha, hp⟩, rfl⟩
    obtain ⟨hr, he⟩ := rd_sound x hx
    obtain ⟨r, h, u, d⟩ := x
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨q, hq, r, hr, hp, ha, rfl⟩
  · rintro ⟨q, hq, r, hr, hp, ha, rfl⟩
    exact ⟨q, hq, _, ⟨rd_complete r hr, ha, hp⟩, rfl⟩

private theorem Acc_cons (S : List Q) (a : V) (ws : List V) :
    AccS S (a :: ws) ↔ (ws = [] ∧ finB S a = true) ∨ AccS (stepL S a) ws := by
  simp only [AccS, RunFrom, finB, List.any_eq_true, decide_eq_true_eq, mem_stepL]
  constructor
  · rintro ⟨q, hq, ⟨h1, h2, h3⟩ | ⟨r, hr, hp, ha, hrun⟩⟩
    · exact Or.inl ⟨h1, q, hq, h2, h3⟩
    · exact Or.inr ⟨_, ⟨q, hq, r, hr, hp, ha, rfl⟩, hrun⟩
  · rintro (⟨h1, q, hq, h2, h3⟩ | ⟨q', ⟨q, hq, r, hr, hp, ha, rfl⟩, hrun⟩)
    · exact ⟨q, hq, Or.inl ⟨h1, h2, h3⟩⟩
    · exact ⟨q, hq, Or.inr ⟨r, hr, hp, ha, hrun⟩⟩

private abbrev L := Fin 7 × Fin 7

private def val (a : L) : V := ((a.1 : ℕ), (a.2 : ℕ))

private def tblV (i : Fin 13) (v : V) : Fin 13 :=
  if v.1 < 7 ∧ v.2 < 7 then
    ⟨(tblL.getD i []).getD (7 * v.1 + v.2) 12 % 13, Nat.mod_lt _ (by norm_num)⟩
  else 12

private def tbl (i : Fin 13) (a : L) : Fin 13 := tblV i (val a)

private theorem hfwd : ∀ i : Fin 13, ∀ q ∈ SS i, ∀ x ∈ rd, pairOK q.2 x.1 →
    (SS (tblV i (q.1 + x.2.2.1))).elem (D q.2 + x.2.1, x.1) = true := by
  decide +kernel

private theorem hbwd : ∀ i : Fin 13, ∀ a : L, tbl i a = 12 ∨
    (SS (tbl i a)).all (fun q' => decide (q' ∈ stepL (SS i) (val a))) = true := by
  decide +kernel

private theorem hstep_iff (i : Fin 13) (a : L) (q' : Q) :
    q' ∈ stepL (SS i) (val a) ↔ q' ∈ SS (tbl i a) := by
  constructor
  · intro h
    simp only [stepL, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨q, hq, x, ⟨hx, ha, hp⟩, rfl⟩ := h
    have := List.elem_iff.1 (hfwd i q hq x hx hp)
    rw [tbl, ha]
    exact this
  · intro h
    rcases hbwd i a with h7 | h2
    · have hS : SS 12 = [] := rfl
      rw [h7, hS] at h
      simp at h
    · simp only [List.all_eq_true, decide_eq_true_eq] at h2
      exact h2 q' h

private theorem Acc_congr' (S S' : List Q) (h : ∀ q, q ∈ S ↔ q ∈ S') (ws : List V) :
    AccS S ws ↔ AccS S' ws := by
  constructor
  · rintro ⟨q, hq, hr⟩; exact ⟨q, (h q).1 hq, hr⟩
  · rintro ⟨q, hq, hr⟩; exact ⟨q, (h q).2 hq, hr⟩

private theorem hstart1 : ∀ q ∈ SS 0, ok q.2 ∧ U q.2 = 0 ∧ q.1 = H q.2 := by decide +kernel

private theorem hstart2' : ∀ r : Rw, ok r → U r = 0 → (SS 0).elem (H r, r) = true := by
  decide +kernel

private theorem hstart2 (r : Rw) (h1 : ok r) (h2 : U r = 0) : (H r, r) ∈ SS 0 :=
  List.elem_iff.1 (hstart2' r h1 h2)

open Classical in
private noncomputable def cnt (S : List Q) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → L => AccS S (List.ofFn fun i => val (w i))).card

private theorem card_cons {α : Type} [Fintype α] [DecidableEq α] (n : ℕ)
    (P : (Fin (n + 1) → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ c : α, (Finset.univ.filter fun y : Fin n → α => P (Fin.cons c y)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]
  simp only [Finset.card_filter]
  congr! 3

private theorem cnt_one (S : List Q) :
    cnt S 1 = (Finset.univ.filter fun a : L => finB S (val a) = true).card := by
  classical
  rw [cnt, card_cons, Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hA : AccS S [val a] ↔ finB S (val a) = true := by
    rw [Acc_cons]; simp [AccS, RunFrom]
  by_cases h : finB S (val a) = true
  · rw [if_pos h, Finset.filter_true_of_mem]
    · rfl
    · intro y _; simpa [List.ofFn_succ, hA] using h
  · rw [if_neg h, Finset.filter_false_of_mem]
    · rfl
    · intro y _; simpa [List.ofFn_succ, hA] using h

private theorem cnt_succ (S : List Q) (n : ℕ) :
    cnt S (n + 2) = ∑ a : L, cnt (stepL S (val a)) (n + 1) := by
  classical
  rw [cnt, card_cons]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cnt]
  congr 1
  refine Finset.filter_congr fun y _ => ?_
  rw [List.ofFn_succ, Fin.cons_zero, Acc_cons]
  simp only [Fin.cons_succ, List.ofFn_succ, reduceCtorEq, false_and, false_or]

private def T (i j : Fin 13) : ℕ := (Finset.univ.filter fun a : L => tbl i a = j).card

private def fc (i : Fin 13) : ℕ :=
  (Finset.univ.filter fun a : L => finB (SS i) (val a) = true).card

private def cv : ℕ → Fin 13 → ℕ
  | 0 => fc
  | n + 1 => fun i => ∑ j, T i j * cv n j

private theorem cnt_cv (n : ℕ) : ∀ i, cnt (SS i) (n + 1) = cv n i := by
  classical
  induction n with
  | zero => intro i; rw [cnt_one]; rfl
  | succ n ih =>
    intro i
    rw [cnt_succ]
    have h1 : ∀ a : L, cnt (stepL (SS i) (val a)) (n + 1) = cv n (tbl i a) := by
      intro a
      rw [← ih]
      unfold cnt
      congr 1
      exact Finset.filter_congr fun w _ => Acc_congr' _ _ (hstep_iff i a) _
    rw [Finset.sum_congr rfl fun a _ => h1 a]
    rw [← Finset.sum_fiberwise Finset.univ (tbl i) (fun a => cv n (tbl i a))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => cv n j) (fun a ha => by rw [(Finset.mem_filter.1 ha).2])]
    rw [Finset.sum_const, smul_eq_mul]
    rfl

private def Tn : Fin 13 → Fin 13 → ℕ := ![![0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 44],
  ![0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 43],
  ![0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 45],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 45],
  ![0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 44],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 46],
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 48],
  ![0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 43],
  ![1, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 42],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 46],
  ![0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 43],
  ![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 45],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49]]

private theorem hT : ∀ i j, T i j = Tn i j := by decide +kernel

private theorem cv_next (n : ℕ) (v w : Fin 13 → ℕ) (hv : ∀ j, cv n j = v j)
    (hw : ∀ i, ∑ j, Tn i j * v j = w i) : ∀ i, cv (n + 1) i = w i := by
  intro i
  rw [← hw i]
  show ∑ j, T i j * cv n j = _
  simp only [hT, hv]

private theorem e0 : ∀ i, cv 0 i = ![0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 0, 1, 0] i := by decide +kernel
private theorem e1 : ∀ i, cv 1 i = ![3, 3, 4, 4, 3, 2, 0, 5, 6, 2, 3, 4, 0] i := cv_next 0 _ _ e0 (by decide +kernel)
private theorem e2 : ∀ i, cv 2 i = ![16, 16, 16, 16, 16, 9, 0, 23, 25, 9, 16, 16, 0] i := cv_next 1 _ _ e1 (by decide +kernel)
private theorem e3 : ∀ i, cv 3 i = ![73, 73, 73, 73, 73, 41, 0, 105, 114, 41, 73, 73, 0] i := cv_next 2 _ _ e2 (by decide +kernel)
private theorem e4 : ∀ i, cv 4 i = ![333, 333, 333, 333, 333, 187, 0, 479, 520, 187, 333, 333, 0] i := cv_next 3 _ _ e3 (by decide +kernel)

private theorem cv_base : ∀ i, cv 4 i + 2 * cv 2 i = 5 * cv 3 i := by
  intro i; rw [e4, e2, e3]; revert i; decide +kernel

private theorem cv_rec (n : ℕ) : ∀ i, cv (n + 4) i + 2 * cv (n + 2) i = 5 * cv (n + 3) i := by
  induction n with
  | zero => exact cv_base
  | succ n ih =>
    intro i
    show ∑ j, T i j * cv (n + 4) j + 2 * ∑ j, T i j * cv (n + 2) j =
      5 * ∑ j, T i j * cv (n + 3) j
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show T i j * cv (n + 4) j + 2 * (T i j * cv (n + 2) j) =
      T i j * (cv (n + 4) j + 2 * cv (n + 2) j) by ring, ih j]
    ring

private def f7 (x : ℕ) : Fin 7 := ⟨x % 7, Nat.mod_lt _ (by norm_num)⟩

private theorem card_img (m : ℕ) : a (m + 1) = (Finset.univ.filter fun w : Fin (m + 1) → L =>
    ∃ mv, valid (m + 1) mv ∧ ∀ i, tr (occ (m + 1) mv i) = val (w i)).card := by
  unfold a
  apply Finset.card_nbij'
    (fun (z : Fin (m + 1) → Fin 2 → ℕ) i => (f7 (z i 0), f7 (z i 1)))
    (fun (w : Fin (m + 1) → L) i j => ![((w i).1 : ℕ), ((w i).2 : ℕ)] j)
  · intro z hz
    rw [Finset.mem_coe] at hz
    obtain ⟨mv, hmv, rfl⟩ := Finset.mem_image.1 hz
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, mv, (Finset.mem_filter.1 hmv).2, fun i => ?_⟩
    have h := occ_le m mv i
    simp only [tr, val, f7, Prod.mk.injEq]
    omega
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
    obtain ⟨mv, hmv, h⟩ := hw
    rw [Finset.mem_coe]
    have he : (fun i j => ![((w i).1 : ℕ), ((w i).2 : ℕ)] j) = occ (m + 1) mv :=
      funext fun i => funext fun j => by
        have := h i
        simp only [tr, val, Prod.mk.injEq] at this
        fin_cases j <;> simp [this.1, this.2]
    exact Finset.mem_image.2 ⟨mv, by simpa using hmv, he.symm⟩
  · intro z hz
    rw [Finset.mem_coe] at hz
    obtain ⟨mv, hmv, rfl⟩ := Finset.mem_image.1 hz
    funext i j
    have h := occ_le m mv i
    fin_cases j <;> simp [f7] <;> omega
  · intro w _
    funext i
    ext <;> simp [f7, Nat.mod_eq_of_lt (Fin.isLt _)]

private theorem start_iff (ws : List V) :
    (∃ r0, ok r0 ∧ U r0 = 0 ∧ RunFrom (H r0, r0) ws) ↔ AccS (SS 0) ws := by
  constructor
  · rintro ⟨r0, h1, h2, h3⟩; exact ⟨_, hstart2 r0 h1 h2, h3⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨h1, h2, h3⟩ := hstart1 q hq
    refine ⟨q.2, h1, h2, ?_⟩
    rw [← h3]
    exact h

private theorem a_eq (m : ℕ) : a (m + 1) = cv m 0 := by
  classical
  rw [← cnt_cv, card_img, cnt]
  congr 1
  refine Finset.filter_congr fun w _ => ?_
  rw [← start_iff, ← sem m _ (by simp)]
  simp only [List.ofFn_inj, funext_iff]

private theorem a1 : a 1 = 0 := by rw [a_eq, e0]; rfl
private theorem a2 : a 2 = 3 := by rw [a_eq, e1]; rfl
private theorem a3 : a 3 = 16 := by rw [a_eq, e2]; rfl
private theorem a4 : a 4 = 73 := by rw [a_eq, e3]; rfl

private theorem a_rec (m : ℕ) : a (m + 5) + 2 * a (m + 3) = 5 * a (m + 4) := by
  rw [a_eq, a_eq, a_eq]
  exact cv_rec m 0

private theorem gf :
    (1 - 5 * X + 2 * X ^ 2) * mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      (X ^ 2 * (3 + X - X ^ 2) : PowerSeries ℤ) := by
  set s : PowerSeries ℤ := mk (fun n => if n = 0 then 0 else (a n : ℤ)) with hs
  have hd : (1 - 5 * X + 2 * X ^ 2) * s =
      s - (s * C (5 : ℤ)) * X ^ 1 + (s * C (2 : ℤ)) * X ^ 2 := by
    simp only [pow_one, map_ofNat]
    ring
  have hn : (X ^ 2 * (3 + X - X ^ 2) : PowerSeries ℤ) =
      C (3 : ℤ) * X ^ 2 + C (1 : ℤ) * X ^ 3 - C (1 : ℤ) * X ^ 4 := by
    simp only [map_ofNat, map_one]
    ring
  rw [hd, hn]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mul_C, coeff_C, hs, coeff_mk]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with h | h | h | h | h | h
  · subst h; simp
  · subst h; simp [a1]
  · subst h; simp [a1, a2]
  · subst h; simp [a1, a2, a3]
  · subst h; simp [a2, a3, a4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have := a_rec m
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
    simp
    omega

private noncomputable def R (n : ℕ) : ℝ :=
  (((5 - Real.sqrt 17) / 2) ^ n * (-7 + Real.sqrt 17) +
    ((5 + Real.sqrt 17) / 2) ^ n * (7 + Real.sqrt 17)) / (16 * Real.sqrt 17)

private theorem R_eq (n : ℕ) : (2 : ℝ) ^ (-4 - (n : ℤ)) * ((5 - Real.sqrt 17) ^ n *
    (-7 + Real.sqrt 17) + (5 + Real.sqrt 17) ^ n * (7 + Real.sqrt 17)) / Real.sqrt 17 = R n := by
  have h2 : (2 : ℝ) ^ (-4 - (n : ℤ)) = 1 / (16 * 2 ^ n) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
    norm_num
    ring
  have hs : (0 : ℝ) < Real.sqrt 17 := by positivity
  rw [h2, R, div_pow, div_pow]
  field_simp

private theorem R_rec (j : ℕ) : R (j + 2) = 5 * R (j + 1) - 2 * R j := by
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hx : ((5 - Real.sqrt 17) / 2) ^ (j + 2) =
      5 * ((5 - Real.sqrt 17) / 2) ^ (j + 1) - 2 * ((5 - Real.sqrt 17) / 2) ^ j := by
    linear_combination ((5 - Real.sqrt 17) / 2) ^ j * hs / 4
  have hy : ((5 + Real.sqrt 17) / 2) ^ (j + 2) =
      5 * ((5 + Real.sqrt 17) / 2) ^ (j + 1) - 2 * ((5 + Real.sqrt 17) / 2) ^ j := by
    linear_combination ((5 + Real.sqrt 17) / 2) ^ j * hs / 4
  unfold R
  rw [hx, hy]
  ring

private theorem closed (m : ℕ) : (a (m + 3) : ℝ) = R (m + 3) ∧ (a (m + 4) : ℝ) = R (m + 4) := by
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < Real.sqrt 17 := by positivity
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [a3, R, eq_div_iff (by positivity)]; push_cast
      linear_combination (-11 * Real.sqrt 17 / 2) * hs
    · rw [a4, R, eq_div_iff (by positivity)]; push_cast
      linear_combination (-(Real.sqrt 17 * (Real.sqrt 17 ^ 2 + 307)) / 8) * hs
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have hr : (a (m + 5) : ℝ) + 2 * (a (m + 3) : ℝ) = 5 * (a (m + 4) : ℝ) := by
      exact_mod_cast a_rec m
    have e := R_rec (m + 3)
    rw [show m + 1 + 4 = m + 5 by ring, show m + 3 + 2 = m + 5 by ring,
      show m + 3 + 1 = m + 4 by ring] at *
    rw [e]
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a221829.main := by
  refine ⟨gf, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [R_eq, (closed m).1]
