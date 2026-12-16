import OMAStatements.S_oeis_a220031

/-!
Proof of Hardin's formula and of Barker's g.f. and recurrence for A220031 (arrays of minima over
each cell and its horizontal and diagonal neighbours, for the n X 7 0..1 arrays with
lexicographically nondecreasing rows and lexicographically nonincreasing columns).

Rows. A row `r` has the binary code `rc r < 128` (column 0 is the highest bit; inverse `rowOf`);
the lexicographic order of rows is the order of the codes (`rowle_iff`).

The filter. Row `i` of the array of minima depends on the rows `i - 1, i, i + 1` of `A` only: it
is `G (prv A i) (A i) (pad A (i + 1))` (`M_eq`), a missing row being replaced by the row of ones,
which changes no minimum. Entry `j` of `G p c q` is the minimum of `c (j - 1), c j, c (j + 1)`,
of `q (j + 1)` (down-right) and of `p (j - 1)` (up-left). On codes `G` is a bitwise "and" of
shifted codes (`gm`, `rc_G`).

Sorted arrays. Rows are nondecreasing iff consecutive rows are. For each of the 6 pairs of
adjacent columns a state (`cs2`) says whether the two columns are equal so far (0), the right one
is already smaller (1), or the order is violated (2); `cs A` packs the states in base 3 and
`fstep` updates it when a row is added at the bottom (`cs_snoc`). The columns are nonincreasing
iff every digit is at most 1 (`fok`, `colsAnti_iff`).

Staircases. In a sorted array every row is a staircase `1^k 0^(7-k)` (codes `STL`), and a
staircase row at least as large as the last row can always be added: the pairs (last row, column
state) of the sorted arrays lie in the finite set `IVF` (`inv_sorted`), which is closed under adding
a row (`chk_I1`), forces staircases (`chk_stair`) and allows every larger staircase (`chk_I3`).

The automaton. For an array `A` with `m + 1` rows, `P A` is its array of minima without the last
row, and its tail `tl A` codes (row above the last row, last row). Adding a row `x` appends the
letter `G (row above, last row, x)` to `P A` (`P_snoc`); the last row of the array of minima is
`G (row above, last row, ones)` (`M_last`). The sets of tails of the sorted arrays with a given
`P A` are the lists `tails s` of a deterministic automaton with 13 live states (`tau`, `run`):
`sound` and `complete`, by induction on the number of rows, each step a finite check on codes
(`chk_init_a`, `chk_init_b`, `chk_fwd`, `chk_bwd`). So an array `B` with `m + 1` rows is an array
of minima iff its last row is `G (p, b, ones)` for a tail `(p, b)` of the state reached by its
first `m` rows (`mem_image_iff`). With `w s` the number of letters that can end a word leading to
the state `s`, this gives `a (m + 1) = Sum over the words of length m of w (state)`.

Counting, backwards from the states. Let `Wm m s` be the number of pairs (word of length `m`, last
letter) accepted from the state `s`: `Wm 0 = w`, `Wm (m + 1) s = Sum_c Wm m (tau s c)`
(`Wm_succ`), and `a (m + 1) = Wm m 0` (`a_succ`, `PW_eq`). Tables `wv m` (`m ≤ 2`) and `K j`
(`j < 7`), over the live states and the dead one, satisfy `wv 0 = w`,
`Sum_c wv m (tau s c) = wv (m + 1) s`, `K 0 = wv 2`,
`Sum_c K j (tau s c) = K j s + K (j + 1) s`, `K 7 = 0` (finite checks, one lemma per `m` and
per `j`); with Pascal's rule `Wm (k + 2) s = Sum_j C(k, j) K j s`, which gives `a (k + 3)`
as a combination of binomial coefficients of `k` and hence the closed form `closedQ` for
`n ≥ 3`, which is Hardin's formula; the values `a 1, ..., a 9` = 7, 18, 55, 137, 302, 613, 1165, 2094, 3587 are read from
the tables (`a_small`). The recurrence for `n > 9` follows by substitution, the generating function by
comparing coefficients.
-/

namespace OMA.Helpers

open OMA.S_oeis_a220031 Finset

/-- A row of an n X 7 array. -/
abbrev Row := Fin 7 → Fin 2

/-- The row of ones (used for a missing row). -/
def topR : Row := fun _ => 1

/-- The binary code of a row, column 0 being the highest bit. -/
def rc (r : Row) : ℕ :=
  64 * (r 0).val + 32 * (r 1).val + 16 * (r 2).val + 8 * (r 3).val + 4 * (r 4).val +
    2 * (r 5).val + (r 6).val

/-- The row with code `c < 128`. -/
def rowOf (c : ℕ) : Row :=
  ![⟨c / 64 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨c / 32 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨c / 16 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨c / 8 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨c / 4 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨c / 2 % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨c % 2, Nat.mod_lt _ (by norm_num)⟩]

theorem rc_lt (r : Row) : rc r < 128 := by
  unfold rc
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  have h3 := (r 3).isLt
  have h4 := (r 4).isLt
  have h5 := (r 5).isLt
  have h6 := (r 6).isLt
  omega

theorem bt_rc (r : Row) :
    rc r / 64 % 2 = (r 0).val ∧ rc r / 32 % 2 = (r 1).val ∧ rc r / 16 % 2 = (r 2).val ∧
      rc r / 8 % 2 = (r 3).val ∧ rc r / 4 % 2 = (r 4).val ∧ rc r / 2 % 2 = (r 5).val ∧
      rc r % 2 = (r 6).val := by
  unfold rc
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  have h3 := (r 3).isLt
  have h4 := (r 4).isLt
  have h5 := (r 5).isLt
  have h6 := (r 6).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem rowOf_rc (r : Row) : rowOf (rc r) = r := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := bt_rc r
  funext j
  fin_cases j
  · exact Fin.ext e0
  · exact Fin.ext e1
  · exact Fin.ext e2
  · exact Fin.ext e3
  · exact Fin.ext e4
  · exact Fin.ext e5
  · exact Fin.ext e6

theorem rc_rowOf : ∀ c < 128, rc (rowOf c) = c := by
  decide +kernel

theorem rc_inj {r s : Row} (h : rc r = rc s) : r = s := by
  rw [← rowOf_rc r, ← rowOf_rc s, h]

theorem rc_topR : rc topR = 127 := by
  decide +kernel

/-! ### The lexicographic order -/

theorem lexlt_iff {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

theorem lexle_iff' {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x ≤ toLex y ↔ toLex x < toLex y ∨ x = y := by
  rw [le_iff_lt_or_eq, toLex_inj]
  exact Iff.rfl

theorem lexlt_irrefl {k : ℕ} (x : Fin k → Fin 2) : ¬ (toLex x < toLex x) := lt_irrefl _

theorem lt_imp (r s : Row) (h : toLex r < toLex s) : rc r < rc s := by
  obtain ⟨⟨i, hiW⟩, hi, hlt⟩ := (lexlt_iff r s).mp h
  have hi' : ∀ (j : ℕ) (hj : j < 7), j < i → (r ⟨j, hj⟩).val = (s ⟨j, hj⟩).val :=
    fun j hj hji => congrArg Fin.val (hi ⟨j, hj⟩ hji)
  have hlt' : (r ⟨i, hiW⟩).val < (s ⟨i, hiW⟩).val := hlt
  have E0 : 0 < i → (r 0).val = (s 0).val := hi' 0 (by norm_num)
  have E1 : 1 < i → (r 1).val = (s 1).val := hi' 1 (by norm_num)
  have E2 : 2 < i → (r 2).val = (s 2).val := hi' 2 (by norm_num)
  have E3 : 3 < i → (r 3).val = (s 3).val := hi' 3 (by norm_num)
  have E4 : 4 < i → (r 4).val = (s 4).val := hi' 4 (by norm_num)
  have E5 : 5 < i → (r 5).val = (s 5).val := hi' 5 (by norm_num)
  have E6 : 6 < i → (r 6).val = (s 6).val := hi' 6 (by norm_num)
  have a0 := (r 0).isLt
  have b0 := (s 0).isLt
  have a1 := (r 1).isLt
  have b1 := (s 1).isLt
  have a2 := (r 2).isLt
  have b2 := (s 2).isLt
  have a3 := (r 3).isLt
  have b3 := (s 3).isLt
  have a4 := (r 4).isLt
  have b4 := (s 4).isLt
  have a5 := (r 5).isLt
  have b5 := (s 5).isLt
  have a6 := (r 6).isLt
  have b6 := (s 6).isLt
  unfold rc
  interval_cases i
  · have q : (r 0).val < (s 0).val := hlt'
    omega
  · have q : (r 1).val < (s 1).val := hlt'
    have e0 := E0 (by norm_num)
    omega
  · have q : (r 2).val < (s 2).val := hlt'
    have e0 := E0 (by norm_num)
    have e1 := E1 (by norm_num)
    omega
  · have q : (r 3).val < (s 3).val := hlt'
    have e0 := E0 (by norm_num)
    have e1 := E1 (by norm_num)
    have e2 := E2 (by norm_num)
    omega
  · have q : (r 4).val < (s 4).val := hlt'
    have e0 := E0 (by norm_num)
    have e1 := E1 (by norm_num)
    have e2 := E2 (by norm_num)
    have e3 := E3 (by norm_num)
    omega
  · have q : (r 5).val < (s 5).val := hlt'
    have e0 := E0 (by norm_num)
    have e1 := E1 (by norm_num)
    have e2 := E2 (by norm_num)
    have e3 := E3 (by norm_num)
    have e4 := E4 (by norm_num)
    omega
  · have q : (r 6).val < (s 6).val := hlt'
    have e0 := E0 (by norm_num)
    have e1 := E1 (by norm_num)
    have e2 := E2 (by norm_num)
    have e3 := E3 (by norm_num)
    have e4 := E4 (by norm_num)
    have e5 := E5 (by norm_num)
    omega

theorem rowle_iff (r s : Row) : toLex r ≤ toLex s ↔ rc r ≤ rc s := by
  rw [lexle_iff']
  constructor
  · rintro (h | rfl)
    · exact (lt_imp r s h).le
    · exact le_refl _
  · intro hle
    rcases lt_trichotomy (toLex r) (toLex s) with h | h | h
    · exact Or.inl h
    · exact Or.inr (toLex_inj.mp h)
    · have h' := lt_imp s r h
      omega

theorem lex_snoc_lt {k : ℕ} (u v : Fin k → Fin 2) (a b : Fin 2) :
    toLex (Fin.snoc u a : Fin (k + 1) → Fin 2) < toLex (Fin.snoc v b : Fin (k + 1) → Fin 2) ↔
      toLex u < toLex v ∨ (u = v ∧ a < b) := by
  rw [lexlt_iff, lexlt_iff]
  constructor
  · rintro ⟨i, hi, hlt⟩
    cases i using Fin.lastCases with
    | last =>
      refine Or.inr ⟨funext fun j => ?_, by simpa using hlt⟩
      simpa using hi j.castSucc (Fin.castSucc_lt_last j)
    | cast i =>
      refine Or.inl ⟨i, fun j hj => ?_, by simpa using hlt⟩
      simpa using hi j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · rintro (⟨i, hi, hlt⟩ | ⟨rfl, h⟩)
    · refine ⟨i.castSucc, fun j hj => ?_, by simpa using hlt⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj (not_lt.mpr (Fin.le_last _))
      | cast j => simpa using hi j (Fin.castSucc_lt_castSucc_iff.mp hj)
    · refine ⟨Fin.last k, fun j hj => ?_, by simpa using h⟩
      cases j using Fin.lastCases with
      | last => exact absurd hj (lt_irrefl _)
      | cast j => simp

/-! ### The column states -/

/-- The state of the comparison of the columns `j` and `j'`: 0 if they are equal, 1 if column
`j'` is lexicographically smaller than column `j`, 2 otherwise. -/
noncomputable def cs2 {n : ℕ} (A : Fin n → Row) (j j' : Fin 7) : ℕ := by
  classical
  exact if (fun i => A i j) = (fun i => A i j') then 0
    else if toLex (fun i => A i j') < toLex (fun i => A i j) then 1 else 2

/-- The state of a pair of columns after adding a row with the entries `xj`, `xj'`. -/
def fstep1 (f xj xj' : ℕ) : ℕ :=
  if f = 0 then (if xj = xj' then 0 else if xj' < xj then 1 else 2) else f

theorem col_snoc {m : ℕ} (A : Fin m → Row) (x : Row) (j : Fin 7) :
    (fun i => (Fin.snoc A x : Fin (m + 1) → Row) i j) = Fin.snoc (fun i => A i j) (x j) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem cs2_snoc {m : ℕ} (A : Fin m → Row) (x : Row) (j j' : Fin 7) :
    cs2 (Fin.snoc A x : Fin (m + 1) → Row) j j' =
      fstep1 (cs2 A j j') (x j).val (x j').val := by
  classical
  unfold cs2
  rw [col_snoc A x j, col_snoc A x j']
  unfold fstep1
  generalize (fun i => A i j) = u
  generalize (fun i => A i j') = v
  by_cases huv : u = v
  · subst huv
    simp only [Fin.snoc_inj, true_and, lex_snoc_lt, lexlt_irrefl, false_or, if_true]
    by_cases h1 : x j = x j'
    · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (Fin.ext h))]
      by_cases h2 : x j' < x j
      · rw [if_pos h2, if_pos (show (x j').val < (x j).val from h2)]
      · rw [if_neg h2, if_neg (show ¬ (x j').val < (x j).val from h2)]
  · have hvu : ¬ v = u := fun h => huv h.symm
    simp only [Fin.snoc_inj, huv, hvu, false_and, if_false, lex_snoc_lt, or_false]
    split_ifs <;> simp_all

theorem cs2_le {n : ℕ} (A : Fin n → Row) (j j' : Fin 7) : cs2 A j j' ≤ 2 := by
  classical
  unfold cs2
  split_ifs <;> norm_num

theorem pair_iff {n : ℕ} (A : Fin n → Row) (j j' : Fin 7) :
    toLex (fun i => A i j') ≤ toLex (fun i => A i j) ↔ cs2 A j j' ≤ 1 := by
  classical
  rw [lexle_iff']
  unfold cs2
  split_ifs with ha hb
  · exact ⟨fun _ => by norm_num, fun _ => Or.inr ha.symm⟩
  · exact ⟨fun _ => by norm_num, fun _ => Or.inl hb⟩
  · constructor
    · rintro (h | h)
      · exact absurd h hb
      · exact absurd h.symm ha
    · intro h
      omega

/-- The 6 pair states, packed in base 3. -/
noncomputable def cs {n : ℕ} (A : Fin n → Row) : ℕ :=
  cs2 A 0 1 + 3 * cs2 A 1 2 + 9 * cs2 A 2 3 + 27 * cs2 A 3 4 + 81 * cs2 A 4 5 +
    243 * cs2 A 5 6

/-- The packed column state after adding a row with code `x`. -/
def fstep (f x : ℕ) : ℕ :=
  fstep1 (f % 3) (x / 64 % 2) (x / 32 % 2) +
    3 * fstep1 (f / 3 % 3) (x / 32 % 2) (x / 16 % 2) +
    9 * fstep1 (f / 9 % 3) (x / 16 % 2) (x / 8 % 2) +
    27 * fstep1 (f / 27 % 3) (x / 8 % 2) (x / 4 % 2) +
    81 * fstep1 (f / 81 % 3) (x / 4 % 2) (x / 2 % 2) +
    243 * fstep1 (f / 243) (x / 2 % 2) (x % 2)

/-- Every pair state is 0 or 1: the columns are nonincreasing. -/
def fok (f : ℕ) : Prop :=
  f % 3 ≤ 1 ∧ f / 3 % 3 ≤ 1 ∧ f / 9 % 3 ≤ 1 ∧ f / 27 % 3 ≤ 1 ∧ f / 81 % 3 ≤ 1 ∧ f / 243 ≤ 1

instance (f : ℕ) : Decidable (fok f) := by
  unfold fok
  infer_instance

theorem cs_digits {n : ℕ} (A : Fin n → Row) :
    cs A % 3 = cs2 A 0 1 ∧ cs A / 3 % 3 = cs2 A 1 2 ∧ cs A / 9 % 3 = cs2 A 2 3 ∧
      cs A / 27 % 3 = cs2 A 3 4 ∧ cs A / 81 % 3 = cs2 A 4 5 ∧ cs A / 243 = cs2 A 5 6 := by
  have b0 := cs2_le A 0 1
  have b1 := cs2_le A 1 2
  have b2 := cs2_le A 2 3
  have b3 := cs2_le A 3 4
  have b4 := cs2_le A 4 5
  have b5 := cs2_le A 5 6
  unfold cs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem cs_lt {n : ℕ} (A : Fin n → Row) : cs A < 729 := by
  have b0 := cs2_le A 0 1
  have b1 := cs2_le A 1 2
  have b2 := cs2_le A 2 3
  have b3 := cs2_le A 3 4
  have b4 := cs2_le A 4 5
  have b5 := cs2_le A 5 6
  unfold cs
  omega

theorem cs_snoc {m : ℕ} (A : Fin m → Row) (x : Row) :
    cs (Fin.snoc A x : Fin (m + 1) → Row) = fstep (cs A) (rc x) := by
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := cs_digits A
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := bt_rc x
  unfold fstep
  rw [d0, d1, d2, d3, d4, d5, e0, e1, e2, e3, e4, e5, e6]
  show cs2 (Fin.snoc A x : Fin (m + 1) → Row) 0 1 +
      3 * cs2 (Fin.snoc A x : Fin (m + 1) → Row) 1 2 +
      9 * cs2 (Fin.snoc A x : Fin (m + 1) → Row) 2 3 +
      27 * cs2 (Fin.snoc A x : Fin (m + 1) → Row) 3 4 +
      81 * cs2 (Fin.snoc A x : Fin (m + 1) → Row) 4 5 +
      243 * cs2 (Fin.snoc A x : Fin (m + 1) → Row) 5 6 = _
  rw [cs2_snoc, cs2_snoc, cs2_snoc, cs2_snoc, cs2_snoc, cs2_snoc]

theorem colsAnti_iff {n : ℕ} (A : Fin n → Row) :
    Antitone (fun j => toLex (fun i => A i j)) ↔ fok (cs A) := by
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := cs_digits A
  unfold fok
  rw [d0, d1, d2, d3, d4, d5, Fin.antitone_iff_succ_le]
  constructor
  · intro h
    exact ⟨(pair_iff A 0 1).mp (h 0), (pair_iff A 1 2).mp (h 1), (pair_iff A 2 3).mp (h 2),
      (pair_iff A 3 4).mp (h 3), (pair_iff A 4 5).mp (h 4), (pair_iff A 5 6).mp (h 5)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i
    · exact (pair_iff A 0 1).mpr h0
    · exact (pair_iff A 1 2).mpr h1
    · exact (pair_iff A 2 3).mpr h2
    · exact (pair_iff A 3 4).mpr h3
    · exact (pair_iff A 4 5).mpr h4
    · exact (pair_iff A 5 6).mpr h5

theorem fok_back_aux : ∀ k < 9, ∀ c < 81,
    ∀ x < 128, fok (fstep (81 * k + c) x) → fok (81 * k + c) := by
  decide +kernel

theorem fok_back (s : ℕ) (hs : s < 729) :
    ∀ x < 128, fok (fstep (s) x) → fok (s) := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 81 ∧ s = 81 * k + c :=
    ⟨s / 81, s % 81, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 9 := by omega
  exact fok_back_aux k hk c hc

theorem rowsMono_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    Monotone (fun i => toLex ((Fin.snoc A x : Fin (m + 2) → Row) i)) ↔
      Monotone (fun i => toLex (A i)) ∧ toLex (A (Fin.last m)) ≤ toLex x := by
  rw [Fin.monotone_iff_le_succ, Fin.monotone_iff_le_succ, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]

theorem sorted_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    Sorted (Fin.snoc A x : Fin (m + 2) → Row) ↔
      Sorted A ∧ rc (A (Fin.last m)) ≤ rc x ∧ fok (fstep (cs A) (rc x)) := by
  unfold Sorted
  rw [rowsMono_snoc, colsAnti_iff, colsAnti_iff, cs_snoc, rowle_iff]
  have : fok (fstep (cs A) (rc x)) → fok (cs A) := fok_back (cs A) (cs_lt A) (rc x) (rc_lt x)
  tauto

theorem cs_zero (A : Fin 0 → Row) : cs A = 0 := by
  have h : ∀ j j' : Fin 7, cs2 A j j' = 0 := by
    intro j j'
    unfold cs2
    rw [if_pos (funext fun i => Fin.elim0 i)]
  have e : cs A =
      cs2 A 0 1 + 3 * cs2 A 1 2 + 9 * cs2 A 2 3 + 27 * cs2 A 3 4 + 81 * cs2 A 4 5 +
      243 * cs2 A 5 6 := rfl
  have h0 := h 0 1
  have h1 := h 1 2
  have h2 := h 2 3
  have h3 := h 3 4
  have h4 := h 4 5
  have h5 := h 5 6
  omega

theorem cs_one (A : Fin 1 → Row) : cs A = fstep 0 (rc (A 0)) := by
  have h := cs_snoc (Fin.init A) (A (Fin.last 0))
  rw [Fin.snoc_init_self, cs_zero] at h
  exact h

theorem sorted_one (A : Fin 1 → Row) : Sorted A ↔ fok (cs A) := by
  unfold Sorted
  rw [colsAnti_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i j _ => ?_, h⟩
    rw [Subsingleton.elim i j]

/-! ### The filter -/

/-- Row `k` of `A`, or the row of ones if there is no such row. -/
def pad {n : ℕ} (A : Fin n → Row) (k : ℕ) : Row := if h : k < n then A ⟨k, h⟩ else topR

/-- The row above row `i`, or the row of ones if `i` is the first row. -/
def prv {n : ℕ} (A : Fin n → Row) (i : Fin n) : Row :=
  if i.val = 0 then topR else pad A (i.val - 1)

/-- The array of minima. -/
noncomputable def M {n : ℕ} (A : Fin n → Row) : Fin n → Row := fun i j => minNbr A (i, j)

/-- The entry to the left of column `j` in the row `r` (1 if there is none). -/
def evl (r : Row) (j : Fin 7) : Fin 2 :=
  if h : 0 < j.val then r ⟨j.val - 1, by omega⟩ else 1

/-- The entry to the right of column `j` in the row `r` (1 if there is none). -/
def evr (r : Row) (j : Fin 7) : Fin 2 :=
  if h : j.val + 1 < 7 then r ⟨j.val + 1, h⟩ else 1

/-- The minimum filter on one row, from the row above `p`, the row `c` and the row below `q`:
entry `j` is the minimum of `c (j - 1)`, `c j`, `c (j + 1)`, of `q (j + 1)` (down-right) and of
`p (j - 1)` (up-left). -/
def G (p c q : Row) : Row :=
  fun j => evl c j ⊓ c j ⊓ evr c j ⊓ evr q j ⊓ evl p j

/-- The function `G` on codes. -/
def gm (p c q : ℕ) : ℕ :=
  Nat.land (Nat.land (Nat.land (Nat.land (c / 2 + 64) c) (2 * c % 128 + 1)) (2 * q % 128 + 1))
    (p / 2 + 64)

theorem chk_inf_aux : ∀ k < 8, ∀ c < 16, ∀ b < 128,
    rc (fun j => rowOf (16 * k + c) j ⊓ rowOf b j) = Nat.land (16 * k + c) b := by
  decide +kernel

theorem chk_inf (a : ℕ) (ha : a < 128) (b : ℕ) (hb : b < 128) :
    rc (fun j => rowOf a j ⊓ rowOf b j) = Nat.land a b := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 16 ∧ a = 16 * k + c :=
    ⟨a / 16, a % 16, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 8 := by omega
  exact chk_inf_aux k hk c hc b hb

theorem chk_l : ∀ a < 128, rc (fun j => evl (rowOf a) j) = a / 2 + 64 := by
  decide +kernel

theorem chk_r : ∀ a < 128, rc (fun j => evr (rowOf a) j) = 2 * a % 128 + 1 := by
  decide +kernel

theorem rc_inf (r s : Row) : rc (fun j => r j ⊓ s j) = Nat.land (rc r) (rc s) := by
  have h := chk_inf (rc r) (rc_lt r) (rc s) (rc_lt s)
  rw [rowOf_rc, rowOf_rc] at h
  exact h

theorem rc_l (r : Row) : rc (fun j => evl r j) = rc r / 2 + 64 := by
  have h := chk_l (rc r) (rc_lt r)
  rw [rowOf_rc] at h
  exact h

theorem rc_r (r : Row) : rc (fun j => evr r j) = 2 * rc r % 128 + 1 := by
  have h := chk_r (rc r) (rc_lt r)
  rw [rowOf_rc] at h
  exact h

theorem rc_G (p c q : Row) : rc (G p c q) = gm (rc p) (rc c) (rc q) := by
  have h1 := rc_inf (fun j => evl c j ⊓ c j ⊓ evr c j ⊓ evr q j) (fun j => evl p j)
  have h2 := rc_inf (fun j => evl c j ⊓ c j ⊓ evr c j) (fun j => evr q j)
  have h3 := rc_inf (fun j => evl c j ⊓ c j) (fun j => evr c j)
  have h4 := rc_inf (fun j => evl c j) c
  rw [rc_l] at h4
  rw [h4, rc_r] at h3
  rw [h3, rc_r] at h2
  rw [h2, rc_l] at h1
  exact h1

theorem ev_top : ∀ j : Fin 7, evr topR j = 1 ∧ evl topR j = 1 := by
  decide +kernel

theorem isNbr_iff {n : ℕ} (p q : Fin n × Fin 7) : IsNbr p q ↔
    (((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = 0) ∨ ((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = 1) ∨
     ((q.1 : ℤ) - p.1 = 0 ∧ (q.2 : ℤ) - p.2 = -1) ∨ ((q.1 : ℤ) - p.1 = 1 ∧ (q.2 : ℤ) - p.2 = 1) ∨
     ((q.1 : ℤ) - p.1 = -1 ∧ (q.2 : ℤ) - p.2 = -1)) := by
  unfold IsNbr
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]

theorem inf_le_cell {n : ℕ} (A : Fin n → Row) (p q : Fin n × Fin 7) (h : IsNbr p q) :
    minNbr A p ≤ A q.1 q.2 := by
  classical
  unfold minNbr
  exact Finset.inf_le (f := fun q => A q.1 q.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem le_minNbr {n : ℕ} (A : Fin n → Row) (p : Fin n × Fin 7) (v : Fin 2)
    (h : ∀ q, IsNbr p q → v ≤ A q.1 q.2) : v ≤ minNbr A p := by
  classical
  unfold minNbr
  exact Finset.le_inf fun q hq => h q (Finset.mem_filter.mp hq).2

theorem cell_le {n : ℕ} (A : Fin n → Row) (i i' : Fin n) (j j' : Fin 7)
    (h : (i'.val = i.val ∧ (j'.val = j.val ∨ j'.val = j.val + 1 ∨ j'.val + 1 = j.val)) ∨
      (i'.val = i.val + 1 ∧ j'.val = j.val + 1) ∨ (i'.val + 1 = i.val ∧ j'.val + 1 = j.val)) :
    minNbr A (i, j) ≤ A i' j' := by
  have key : (((i' : ℤ) - i = 0 ∧ (j' : ℤ) - j = 0) ∨ ((i' : ℤ) - i = 0 ∧ (j' : ℤ) - j = 1) ∨
     ((i' : ℤ) - i = 0 ∧ (j' : ℤ) - j = -1) ∨ ((i' : ℤ) - i = 1 ∧ (j' : ℤ) - j = 1) ∨
     ((i' : ℤ) - i = -1 ∧ (j' : ℤ) - j = -1)) := by
    omega
  exact inf_le_cell A (i, j) (i', j') ((isNbr_iff _ _).mpr key)

theorem prv_eq {n : ℕ} (A : Fin n → Row) (i q : Fin n) (h : (q : ℤ) - i = -1) : prv A i = A q := by
  unfold prv pad
  rw [if_neg (by omega), dif_pos (by omega)]
  congr 1
  exact Fin.ext (by show i.val - 1 = q.val; omega)

theorem pad_eq {n : ℕ} (A : Fin n → Row) (i q : Fin n) (h : (q : ℤ) - i = 1) :
    pad A (i.val + 1) = A q := by
  unfold pad
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by show i.val + 1 = q.val; omega)

theorem evl_eq (r : Row) (j q : Fin 7) (h : (q : ℤ) - j = -1) : evl r j = r q := by
  unfold evl
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by show j.val - 1 = q.val; omega)

theorem evr_eq (r : Row) (j q : Fin 7) (h : (q : ℤ) - j = 1) : evr r j = r q := by
  unfold evr
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by show j.val + 1 = q.val; omega)

theorem five_le : ∀ a b c d e : Fin 2,
    a ⊓ b ⊓ c ⊓ d ⊓ e ≤ a ∧ a ⊓ b ⊓ c ⊓ d ⊓ e ≤ b ∧ a ⊓ b ⊓ c ⊓ d ⊓ e ≤ c ∧
      a ⊓ b ⊓ c ⊓ d ⊓ e ≤ d ∧ a ⊓ b ⊓ c ⊓ d ⊓ e ≤ e := by
  decide +kernel

theorem minNbr_eq {n : ℕ} (A : Fin n → Row) (i : Fin n) (j : Fin 7) :
    minNbr A (i, j) =
      evl (A i) j ⊓ A i j ⊓ evr (A i) j ⊓ evr (pad A (i.val + 1)) j ⊓ evl (prv A i) j := by
  have hi := i.isLt
  have hj := j.isLt
  apply le_antisymm
  · refine le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_
    · unfold evl
      split_ifs with h
      · exact cell_le A i i j ⟨j.val - 1, by omega⟩
          (Or.inl ⟨rfl, Or.inr (Or.inr (by show j.val - 1 + 1 = j.val; omega))⟩)
      · exact Fin.le_last _
    · exact cell_le A i i j j (Or.inl ⟨rfl, Or.inl rfl⟩)
    · unfold evr
      split_ifs with h
      · exact cell_le A i i j ⟨j.val + 1, h⟩ (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
      · exact Fin.le_last _
    · unfold pad
      split_ifs with h'
      · unfold evr
        split_ifs with h
        · exact cell_le A i ⟨i.val + 1, h'⟩ j ⟨j.val + 1, h⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Fin.le_last _
      · rw [(ev_top j).1]
        exact Fin.le_last _
    · unfold prv
      split_ifs with h0
      · rw [(ev_top j).2]
        exact Fin.le_last _
      · have h' : i.val - 1 < n := by omega
        unfold pad
        rw [dif_pos h']
        unfold evl
        split_ifs with h
        · exact cell_le A i ⟨i.val - 1, h'⟩ j ⟨j.val - 1, by omega⟩
            (Or.inr (Or.inr ⟨by show i.val - 1 + 1 = i.val; omega,
              by show j.val - 1 + 1 = j.val; omega⟩))
        · exact Fin.le_last _
  · apply le_minNbr
    rintro ⟨q1, q2⟩ hq0
    have hq : (((q1 : ℤ) - i = 0 ∧ (q2 : ℤ) - j = 0) ∨ ((q1 : ℤ) - i = 0 ∧ (q2 : ℤ) - j = 1) ∨
        ((q1 : ℤ) - i = 0 ∧ (q2 : ℤ) - j = -1) ∨ ((q1 : ℤ) - i = 1 ∧ (q2 : ℤ) - j = 1) ∨
        ((q1 : ℤ) - i = -1 ∧ (q2 : ℤ) - j = -1)) := (isNbr_iff _ _).mp hq0
    show _ ≤ A q1 q2
    have h1 := q1.isLt
    have h2 := q2.isLt
    obtain ⟨f1, f2, f3, f4, f5⟩ := five_le (evl (A i) j) (A i j) (evr (A i) j)
      (evr (pad A (i.val + 1)) j) (evl (prv A i) j)
    rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have e1 : q1 = i := Fin.ext (by omega)
      have e2 : q2 = j := Fin.ext (by omega)
      rw [e1, e2]
      exact f2
    · have e1 : q1 = i := Fin.ext (by omega)
      rw [e1, ← evr_eq (A i) j q2 hb]
      exact f3
    · have e1 : q1 = i := Fin.ext (by omega)
      rw [e1, ← evl_eq (A i) j q2 hb]
      exact f1
    · rw [← pad_eq A i q1 ha, ← evr_eq (pad A (i.val + 1)) j q2 hb]
      exact f4
    · rw [← prv_eq A i q1 ha, ← evl_eq (prv A i) j q2 hb]
      exact f5

theorem M_eq {n : ℕ} (A : Fin n → Row) (i : Fin n) :
    M A i = G (prv A i) (A i) (pad A (i.val + 1)) := by
  funext j
  exact minNbr_eq A i j

/-! ### Adding a row at the bottom -/

theorem pad_snoc_lt {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) (k : ℕ) (hk : k < m + 1) :
    pad (Fin.snoc A x : Fin (m + 2) → Row) k = pad A k := by
  unfold pad
  rw [dif_pos (by omega), dif_pos hk]
  exact Fin.snoc_castSucc (α := fun _ => Row) (i := ⟨k, hk⟩) (p := A) (x := x)

theorem pad_snoc_last {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    pad (Fin.snoc A x : Fin (m + 2) → Row) (m + 1) = x := by
  unfold pad
  rw [dif_pos (by omega)]
  exact Fin.snoc_last (α := fun _ => Row) (p := A) (x := x)

theorem prv_snoc_cast {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) (i : Fin (m + 1)) :
    prv (Fin.snoc A x : Fin (m + 2) → Row) i.castSucc = prv A i := by
  have hi := i.isLt
  unfold prv
  simp only [Fin.val_castSucc]
  split_ifs with h
  · rfl
  · exact pad_snoc_lt A x _ (by omega)

theorem prv_snoc_last {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    prv (Fin.snoc A x : Fin (m + 2) → Row) (Fin.last (m + 1)) = A (Fin.last m) := by
  unfold prv
  simp only [Fin.val_last]
  rw [if_neg (by omega), show m + 1 - 1 = m by omega, pad_snoc_lt A x m (by omega)]
  unfold pad
  rw [dif_pos (by omega)]
  rfl

/-- The array of minima without its last row. -/
noncomputable def P {m : ℕ} (A : Fin (m + 1) → Row) : Fin m → Row := Fin.init (M A)

theorem P_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    P (Fin.snoc A x : Fin (m + 2) → Row) =
      Fin.snoc (P A) (G (prv A (Fin.last m)) (A (Fin.last m)) x) := by
  funext i
  unfold P
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    show M (Fin.snoc A x : Fin (m + 2) → Row) (Fin.last m).castSucc = _
    rw [M_eq, prv_snoc_cast, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pad_snoc_last]
  | cast i =>
    rw [Fin.snoc_castSucc]
    show M (Fin.snoc A x : Fin (m + 2) → Row) i.castSucc.castSucc = M A i.castSucc
    have hi := i.isLt
    rw [M_eq, M_eq, prv_snoc_cast, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc]
    rw [pad_snoc_lt A x _ (by omega)]

theorem M_last {m : ℕ} (A : Fin (m + 1) → Row) :
    M A (Fin.last m) = G (prv A (Fin.last m)) (A (Fin.last m)) topR := by
  rw [M_eq]
  congr 1
  unfold pad
  rw [dif_neg (by simp)]

/-! ### Staircase rows -/

/-- The codes of the rows `1^k 0^(7-k)`, `k = 0, ..., 7`. -/
def STL : List ℕ := [0, 64, 96, 112, 120, 124, 126, 127]

/-- The column states that occur in a sorted array whose last row has the code `b` (none unless
`b` is in `STL`). -/
def IVF (b : ℕ) : List ℕ :=
  if b = 0 then [0] else
  if b = 64 then [1] else
  if b = 96 then [3, 4] else
  if b = 112 then [9, 10, 12, 13] else
  if b = 120 then [27, 28, 30, 31, 36, 37, 39, 40] else
  if b = 124 then [81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121] else
  if b = 126 then [243, 244, 246, 247, 252, 253, 255, 256, 270, 271, 273, 274, 279, 280, 282, 283, 324, 325, 327, 328, 333, 334, 336, 337, 351, 352, 354, 355, 360, 361, 363, 364] else
  if b = 127 then [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40, 81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121, 243, 244, 246, 247, 252, 253, 255, 256, 270, 271, 273, 274, 279, 280, 282, 283, 324, 325, 327, 328, 333, 334, 336, 337, 351, 352, 354, 355, 360, 361, 363, 364] else
  []

theorem chk_I0 : ∀ r < 128, fok (fstep 0 r) → fstep 0 r ∈ IVF r := by
  decide +kernel

theorem chk_I1a : ∀ b < 127, ∀ f ∈ IVF b, ∀ x < 128, b ≤ x → fok (fstep f x) →
    fstep f x ∈ IVF x := by
  decide +kernel

theorem chk_I1b : ∀ f ∈ IVF 127, ∀ x < 128, 127 ≤ x → fok (fstep f x) →
    fstep f x ∈ IVF x := by
  decide +kernel

theorem chk_I1 (b : ℕ) (hb : b < 128) (f : ℕ) (hf : f ∈ IVF b) (x : ℕ) (hx : x < 128)
    (hbx : b ≤ x) (hok : fok (fstep f x)) : fstep f x ∈ IVF x := by
  rcases Nat.lt_or_ge b 127 with h | h
  · exact chk_I1a b h f hf x hx hbx hok
  · obtain rfl : b = 127 := by omega
    exact chk_I1b f hf x hx hbx hok

theorem chk_stair : ∀ b < 128, ∀ f ∈ IVF b, b ∈ STL := by
  decide +kernel

theorem chk_I3 : ∀ b < 128, ∀ f ∈ IVF b, ∀ x ∈ STL, b ≤ x → fok (fstep f x) := by
  decide +kernel

/-- The column state of a sorted array is one of those listed for its last row. -/
theorem inv_sorted : ∀ (m : ℕ) (A : Fin (m + 1) → Row), Sorted A →
    cs A ∈ IVF (rc (A (Fin.last m))) := by
  intro m
  induction m with
  | zero =>
    intro A hA
    rw [sorted_one, cs_one] at hA
    rw [cs_one]
    exact chk_I0 (rc (A 0)) (rc_lt _) hA
  | succ m ih =>
    intro A hA
    obtain ⟨A0, x, rfl⟩ : ∃ (A0 : Fin (m + 1) → Row) (x : Row), A = Fin.snoc A0 x :=
      ⟨Fin.init A, A (Fin.last _), (Fin.snoc_init_self A).symm⟩
    rw [sorted_snoc] at hA
    obtain ⟨hA0, hle, hf⟩ := hA
    rw [cs_snoc, Fin.snoc_last]
    exact chk_I1 _ (rc_lt _) _ (ih A0 hA0) (rc x) (rc_lt x) hle hf

/-! ### The automaton -/

/-- The code of a tail: the row above the last row (`p`, the row of ones 127 if there is none)
and the last row (`b`). -/
def tc (p b : ℕ) : ℕ := 128 * p + b

theorem tc_dec (p b : ℕ) (hb : b < 128) : tc p b / 128 = p ∧ tc p b % 128 = b := by
  unfold tc
  omega

/-- The tail of an array with at least one row. -/
def tl {m : ℕ} (A : Fin (m + 1) → Row) : ℕ :=
  tc (rc (prv A (Fin.last m))) (rc (A (Fin.last m)))

theorem tl_snoc {m : ℕ} (A : Fin (m + 1) → Row) (x : Row) :
    tl (Fin.snoc A x : Fin (m + 2) → Row) = tc (rc (A (Fin.last m))) (rc x) := by
  unfold tl
  rw [prv_snoc_last, Fin.snoc_last]

theorem tl_one (A : Fin 1 → Row) : tl A = tc 127 (rc (A 0)) := by
  unfold tl
  have : prv A (Fin.last 0) = topR := by
    unfold prv
    rw [if_pos (Fin.val_last 0)]
  rw [this, rc_topR]
  rfl

/-- The tails of the 13 live states. -/
def TS : List (List ℕ) :=
  [[16256, 16320, 16352, 16368, 16376, 16380, 16382, 16383],
   [0, 64, 96, 112, 120, 124, 126, 127, 8256, 8288, 8304, 8312, 8316, 8318, 8319],
   [12384, 12400, 12408, 12412, 12414, 12415],
   [14448, 14456, 14460, 14462, 14463],
   [15480, 15484, 15486, 15487],
   [15996, 15998, 15999],
   [16254, 16255],
   [16383],
   [12384, 12400, 12408, 12412, 12414, 12415, 14448, 14456, 14460, 14462, 14463, 15480, 15484, 15486, 15487, 15996, 15998, 15999, 16254, 16255, 16383],
   [14448, 14456, 14460, 14462, 14463, 15480, 15484, 15486, 15487, 15996, 15998, 15999, 16254, 16255, 16383],
   [15480, 15484, 15486, 15487, 15996, 15998, 15999, 16254, 16255, 16383],
   [15996, 15998, 15999, 16254, 16255, 16383],
   [16254, 16255, 16383]]

/-- The tails of the state `s` (none for the dead state 13). -/
def tails (s : ℕ) : List ℕ := if s < 13 then TS.getD s [] else []

/-- The transitions of the 13 live states on the letters 0..127. -/
def TT : List (List ℕ) :=
  [[1, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4, 13, 13, 13, 13, 13, 13, 13, 5, 13, 13, 13, 6, 13, 13, 7],
   [1, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 8, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 9, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 10, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4, 13, 13, 13, 13, 13, 13, 13, 11, 13, 13, 13, 13, 13, 13, 13],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4, 13, 13, 13, 13, 13, 13, 13, 5, 13, 13, 13, 12, 13, 13, 13],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 5, 13, 13, 13, 6, 13, 7, 13],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 6, 13, 13, 7],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 7],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 10, 13, 13, 13, 13, 13, 13, 13, 11, 13, 13, 13, 12, 13, 7, 7],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4, 13, 13, 13, 13, 13, 13, 13, 11, 13, 13, 13, 12, 13, 7, 7],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4, 13, 13, 13, 13, 13, 13, 13, 5, 13, 13, 13, 12, 13, 7, 7],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 5, 13, 13, 13, 6, 13, 7, 7],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 6, 13, 13, 7]]

/-- The transition function; 13 is the dead state. -/
def tau (s g : ℕ) : ℕ := if s < 13 ∧ g < 128 then (TT.getD s []).getD g 13 else 13

/-- The automaton read on the word `β` of rows of the array of minima. -/
def run : (m : ℕ) → (Fin m → Row) → ℕ
  | 0, _ => 0
  | m + 1, β => tau (run m (Fin.init β)) (rc (β (Fin.last m)))

theorem run_snoc {m : ℕ} (β : Fin m → Row) (γ : Row) :
    run (m + 1) (Fin.snoc β γ) = tau (run m β) (rc γ) := by
  show tau (run m (Fin.init (Fin.snoc β γ : Fin (m + 1) → Row)))
    (rc ((Fin.snoc β γ : Fin (m + 1) → Row) (Fin.last m))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

theorem chk_init_a : ∀ r < 128, fok (fstep 0 r) → tc 127 r ∈ tails 0 := by
  decide +kernel

theorem chk_init_b : ∀ t ∈ tails 0, t / 128 = 127 ∧ fok (fstep 0 (t % 128)) := by
  decide +kernel

theorem chk_fwd_0 : ∀ c < 32,
    ∀ t ∈ tails (32 * 0 + c), ∀ x ∈ STL, t % 128 ≤ x →
    tc (t % 128) x ∈ tails (tau (32 * 0 + c) (gm (t / 128) (t % 128) x)) := by
  decide +kernel

theorem chk_fwd (s : ℕ) (hs : s < 13) :
    ∀ t ∈ tails (s), ∀ x ∈ STL, t % 128 ≤ x →
    tc (t % 128) x ∈ tails (tau (s) (gm (t / 128) (t % 128) x)) := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 32 ∧ s = 32 * k + c :=
    ⟨s / 32, s % 32, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_fwd_0 c hc

theorem chk_bwd_0 : ∀ c < 32,
    ∀ g < 128, ∀ u ∈ tails (tau (32 * 0 + c) g), ∃ t ∈ tails (32 * 0 + c),
    t % 128 ≤ u % 128 ∧ u % 128 ∈ STL ∧
      gm (t / 128) (t % 128) (u % 128) = g ∧ u = tc (t % 128) (u % 128) := by
  decide +kernel

theorem chk_bwd (s : ℕ) (hs : s < 13) :
    ∀ g < 128, ∀ u ∈ tails (tau (s) g), ∃ t ∈ tails (s),
    t % 128 ≤ u % 128 ∧ u % 128 ∈ STL ∧
      gm (t / 128) (t % 128) (u % 128) = g ∧ u = tc (t % 128) (u % 128) := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 32 ∧ s = 32 * k + c :=
    ⟨s / 32, s % 32, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_bwd_0 c hc

theorem ltNS_of_mem {s t : ℕ} (h : t ∈ tails s) : s < 13 := by
  by_contra hs
  unfold tails at h
  rw [if_neg hs] at h
  exact absurd h List.not_mem_nil

theorem sound : ∀ (m : ℕ) (A : Fin (m + 1) → Row), Sorted A → tl A ∈ tails (run m (P A)) := by
  intro m
  induction m with
  | zero =>
    intro A hA
    rw [sorted_one, cs_one] at hA
    rw [tl_one]
    exact chk_init_a (rc (A 0)) (rc_lt _) hA
  | succ m ih =>
    intro A hA
    obtain ⟨A0, x, rfl⟩ : ∃ (A0 : Fin (m + 1) → Row) (x : Row), A = Fin.snoc A0 x :=
      ⟨Fin.init A, A (Fin.last _), (Fin.snoc_init_self A).symm⟩
    rw [sorted_snoc] at hA
    obtain ⟨hA0, hle, hf⟩ := hA
    have ih' := ih A0 hA0
    have hI := chk_I1 _ (rc_lt _) _ (inv_sorted m A0 hA0) (rc x) (rc_lt x) hle hf
    have hst := chk_stair (rc x) (rc_lt x) _ hI
    rw [P_snoc, run_snoc, tl_snoc, rc_G]
    have key := chk_fwd _ (ltNS_of_mem ih') (tl A0) ih' (rc x) hst
    obtain ⟨d1, d2⟩ := tc_dec (rc (prv A0 (Fin.last m))) (rc (A0 (Fin.last m))) (rc_lt _)
    unfold tl at key
    rw [d1, d2] at key
    exact key hle

theorem complete : ∀ (m : ℕ) (β : Fin m → Row) (t : ℕ), t ∈ tails (run m β) →
    ∃ A : Fin (m + 1) → Row, Sorted A ∧ P A = β ∧ tl A = t := by
  intro m
  induction m with
  | zero =>
    intro β t ht
    obtain ⟨h1, h2⟩ := chk_init_b t ht
    have hr : t % 128 < 128 := Nat.mod_lt _ (by norm_num)
    refine ⟨fun _ => rowOf (t % 128), ?_, ?_, ?_⟩
    · rw [sorted_one, cs_one, rc_rowOf _ hr]
      exact h2
    · funext i
      exact Fin.elim0 i
    · rw [tl_one, rc_rowOf _ hr]
      unfold tc
      omega
  | succ m ih =>
    intro β u hu
    obtain ⟨β0, γ, rfl⟩ : ∃ (β0 : Fin m → Row) (γ : Row), β = Fin.snoc β0 γ :=
      ⟨Fin.init β, β (Fin.last _), (Fin.snoc_init_self β).symm⟩
    rw [run_snoc] at hu
    have hs : run m β0 < 13 := by
      by_contra h
      have : tau (run m β0) (rc γ) = 13 := by
        unfold tau
        rw [if_neg (by omega)]
      rw [this] at hu
      exact absurd (ltNS_of_mem hu) (lt_irrefl _)
    obtain ⟨t, ht, c1, c2, c3, c4⟩ := chk_bwd _ hs (rc γ) (rc_lt γ) u hu
    obtain ⟨A0, hA0, hP, htl⟩ := ih β0 t ht
    obtain ⟨d1, d2⟩ := tc_dec (rc (prv A0 (Fin.last m))) (rc (A0 (Fin.last m))) (rc_lt _)
    unfold tl at htl
    rw [htl] at d1 d2
    have hx : u % 128 < 128 := Nat.mod_lt _ (by norm_num)
    have hle : rc (A0 (Fin.last m)) ≤ u % 128 := by
      rw [← d2]
      exact c1
    refine ⟨Fin.snoc A0 (rowOf (u % 128)), ?_, ?_, ?_⟩
    · rw [sorted_snoc, rc_rowOf _ hx]
      exact ⟨hA0, hle, chk_I3 _ (rc_lt _) _ (inv_sorted m A0 hA0) (u % 128) c2 hle⟩
    · rw [P_snoc, hP]
      congr 1
      apply rc_inj
      rw [rc_G, rc_rowOf _ hx, ← d1, ← d2]
      exact c3
    · rw [tl_snoc, rc_rowOf _ hx, ← d2]
      exact c4.symm

/-- The letter `g` (a row code) can end a word that leads to the state `s`. -/
def finOK (s g : ℕ) : Prop := ∃ t ∈ tails s, gm (t / 128) (t % 128) 127 = g

instance (s g : ℕ) : Decidable (finOK s g) := by
  unfold finOK
  infer_instance

theorem mem_image_iff (m : ℕ) [DecidablePred fun A : Fin (m + 1) → Fin 7 → Fin 2 => Sorted A]
    [DecidableEq (Fin (m + 1) → Fin 7 → Fin 2)] (B : Fin (m + 1) → Row) :
    B ∈ (Finset.univ.filter (fun A : Fin (m + 1) → Fin 7 → Fin 2 => Sorted A)).image
      (fun A => fun i j => minNbr A (i, j)) ↔
      finOK (run m (Fin.init B)) (rc (B (Fin.last m))) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hA' := (Finset.mem_filter.mp hA).2
    refine ⟨tl A, sound m A hA', ?_⟩
    obtain ⟨d1, d2⟩ := tc_dec (rc (prv A (Fin.last m))) (rc (A (Fin.last m))) (rc_lt _)
    unfold tl
    rw [d1, d2]
    show gm _ _ 127 = rc (M A (Fin.last m))
    rw [M_last, rc_G, rc_topR]
  · rintro ⟨t, ht, hg⟩
    obtain ⟨A, hA, hP, htl⟩ := complete m (Fin.init B) t ht
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, ?_⟩
    show M A = B
    obtain ⟨d1, d2⟩ := tc_dec (rc (prv A (Fin.last m))) (rc (A (Fin.last m))) (rc_lt _)
    unfold tl at htl
    rw [htl] at d1 d2
    rw [← Fin.snoc_init_self (M A), ← Fin.snoc_init_self B]
    congr 1
    apply rc_inj
    rw [M_last, rc_G, rc_topR, ← d1, ← d2]
    exact hg

/-! ### Counting -/

theorem card_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (I : Finset α) :
    I.card = ∑ x, if x ∈ I then 1 else 0 := by
  rw [← Finset.card_filter, Finset.filter_univ_mem]

theorem sum_snoc (m : ℕ) (F : (Fin m → Row) → Row → ℕ) :
    ∑ B : Fin (m + 1) → Row, F (Fin.init B) (B (Fin.last m)) =
      ∑ β : Fin m → Row, ∑ γ : Row, F β γ := by
  calc ∑ B : Fin (m + 1) → Row, F (Fin.init B) (B (Fin.last m))
      = ∑ p : Row × (Fin m → Row), F p.2 p.1 :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ => Row)) (fun p => F p.2 p.1) _
          (fun p => by
            rw [show (Fin.snocEquiv (fun _ => Row)) p = Fin.snoc p.2 p.1 from rfl,
              Fin.init_snoc, Fin.snoc_last])).symm
    _ = ∑ γ : Row, ∑ β : Fin m → Row, F β γ := Fintype.sum_prod_type' (fun γ β => F β γ)
    _ = ∑ β : Fin m → Row, ∑ γ : Row, F β γ := Finset.sum_comm

theorem sum_row (F : ℕ → ℕ) : ∑ γ : Row, F (rc γ) = ∑ c ∈ range 128, F c :=
  Finset.sum_nbij' rc rowOf (fun γ _ => Finset.mem_range.mpr (rc_lt γ))
    (fun _ _ => Finset.mem_univ _) (fun γ _ => rowOf_rc γ)
    (fun c hc => rc_rowOf c (Finset.mem_range.mp hc)) (fun _ _ => rfl)

theorem chk_tau : ∀ s < 13, ∀ g < 128, (TT.getD s []).getD g 13 < 14 := by
  decide +kernel

theorem tau_lt (s g : ℕ) : tau s g < 14 := by
  unfold tau
  split_ifs with h
  · exact chk_tau s h.1 g h.2
  · norm_num

/-- The number of letters that can end a word leading to the state `s`. -/
def w (s : ℕ) : ℕ := ∑ c ∈ range 128, if finOK s c then 1 else 0

/-- One step back: the sum of `W` over the successors of a state. -/
def Tb (W : ℕ → ℕ) (s : ℕ) : ℕ := ∑ c ∈ range 128, W (tau s c)

/-- The sum of `W` over the states reached by all words of length `m`. -/
def PW (m : ℕ) (W : ℕ → ℕ) : ℕ := ∑ β : Fin m → Row, W (run m β)

theorem PW_zero (W : ℕ → ℕ) : PW 0 W = W 0 := by
  unfold PW
  rw [Fintype.sum_unique]
  exact rfl

theorem PW_succ (m : ℕ) (W : ℕ → ℕ) : PW (m + 1) W = PW m (Tb W) := by
  have h1 : PW (m + 1) W = ∑ β : Fin m → Row, ∑ γ : Row, W (tau (run m β) (rc γ)) :=
    sum_snoc m (fun β γ => W (tau (run m β) (rc γ)))
  rw [h1]
  show _ = ∑ β : Fin m → Row, ∑ c ∈ range 128, W (tau (run m β) c)
  exact Finset.sum_congr rfl fun β _ => sum_row (fun c => W (tau (run m β) c))

theorem PW_eq : ∀ (m : ℕ) (W : ℕ → ℕ), PW m W = (Tb^[m] W) 0 := by
  intro m
  induction m with
  | zero =>
    intro W
    exact PW_zero W
  | succ m ih =>
    intro W
    exact (PW_succ m W).trans (ih (Tb W))

theorem a_succ (m : ℕ) : a (m + 1) = (Tb^[m] w) 0 := by
  classical
  have h1 : a (m + 1) = ∑ B : Fin (m + 1) → Row,
      if finOK (run m (Fin.init B)) (rc (B (Fin.last m))) then 1 else 0 := by
    unfold a
    rw [card_eq_sum]
    exact Finset.sum_congr rfl fun B _ => if_congr (mem_image_iff m B) rfl rfl
  have h2 : (∑ B : Fin (m + 1) → Row,
      if finOK (run m (Fin.init B)) (rc (B (Fin.last m))) then 1 else 0) =
      ∑ β : Fin m → Row, ∑ γ : Row, if finOK (run m β) (rc γ) then 1 else 0 :=
    sum_snoc m (fun β γ => if finOK (run m β) (rc γ) then 1 else 0)
  have h3 : ∀ β : Fin m → Row, (∑ γ : Row, if finOK (run m β) (rc γ) then 1 else 0) =
      w (run m β) := fun β => sum_row (fun c => if finOK (run m β) c then 1 else 0)
  rw [h1, h2, Finset.sum_congr rfl (fun β _ => h3 β)]
  exact PW_eq m w

/-- `Wm m s`: the number of pairs (word of length `m`, last row) accepted from the state `s`. -/
def Wm (m : ℕ) : ℕ → ℕ := Tb^[m] w

theorem Wm_succ (m s : ℕ) : Wm (m + 1) s = ∑ c ∈ range 128, Wm m (tau s c) :=
  congrFun (Function.iterate_succ_apply' Tb m w) s

/-- The numbers `Wm m s` for `m ≤ 2` and the states `s ≤ 13` (0 for the dead state). -/
def WV : List (List ℕ) :=
  [[7, 3, 3, 3, 3, 3, 2, 1, 7, 6, 5, 4, 2, 0],
   [18, 16, 11, 10, 8, 6, 3, 1, 19, 14, 10, 7, 3, 0],
   [55, 49, 31, 25, 17, 10, 4, 1, 43, 30, 19, 11, 4, 0]]

/-- The coefficients `K j s` of `Wm (k + 2) s = Sum_j C(k, j) K j s`. -/
def KT : List (List ℕ) :=
  [[55, 49, 31, 25, 17, 10, 4, 1, 43, 30, 19, 11, 4, 0],
   [82, 73, 44, 28, 14, 5, 1, 0, 49, 29, 14, 5, 1, 0],
   [83, 78, 42, 19, 6, 1, 0, 0, 43, 19, 6, 1, 0, 0],
   [63, 62, 25, 7, 1, 0, 0, 0, 25, 7, 1, 0, 0, 0],
   [32, 32, 8, 1, 0, 0, 0, 0, 8, 1, 0, 0, 0, 0],
   [9, 9, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
   [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The entry `(m, s)` of the table `WV`. -/
def wv (m s : ℕ) : ℕ := (WV.getD m []).getD s 0

/-- The entry `(j, s)` of the table `KT`. -/
def K (j s : ℕ) : ℕ := (KT.getD j []).getD s 0

theorem chk_w0_0 : ∀ c < 64,
    w (64 * 0 + c) = wv 0 (64 * 0 + c) := by
  decide +kernel

theorem chk_w0 (s : ℕ) (hs : s < 14) :
    w (s) = wv 0 (s) := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 64 ∧ s = 64 * k + c :=
    ⟨s / 64, s % 64, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_w0_0 c hc

theorem chk_wv_0_0 : ∀ c < 64,
    (∑ e ∈ range 128, wv 0 (tau (64 * 0 + c) e)) = wv (0 + 1) (64 * 0 + c) := by
  decide +kernel

theorem chk_wv_0 (s : ℕ) (hs : s < 14) :
    (∑ e ∈ range 128, wv 0 (tau (s) e)) = wv (0 + 1) (s) := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 64 ∧ s = 64 * k + c :=
    ⟨s / 64, s % 64, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_wv_0_0 c hc

theorem chk_wv_1_0 : ∀ c < 64,
    (∑ e ∈ range 128, wv 1 (tau (64 * 0 + c) e)) = wv (1 + 1) (64 * 0 + c) := by
  decide +kernel

theorem chk_wv_1 (s : ℕ) (hs : s < 14) :
    (∑ e ∈ range 128, wv 1 (tau (s) e)) = wv (1 + 1) (s) := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 64 ∧ s = 64 * k + c :=
    ⟨s / 64, s % 64, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  · exact chk_wv_1_0 c hc

theorem chk_wv (m : ℕ) (hm : m < 2) (s : ℕ) (hs : s < 14) :
    (∑ c ∈ range 128, wv m (tau s c)) = wv (m + 1) s := by
  interval_cases m
  · exact chk_wv_0 s hs
  · exact chk_wv_1 s hs

theorem chk_K0 : ∀ s < 14, K 0 s = wv 2 s := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem chk_K_aux (j : ℕ) (hj : j < 7) : ∀ c < 64,
    (∑ e ∈ range 128, K j (tau (64 * 0 + c) e)) = K j (64 * 0 + c) + K (j + 1) (64 * 0 + c) := by
  interval_cases j <;> decide +kernel

theorem chk_K (j : ℕ) (hj : j < 7) (s : ℕ) (hs : s < 14) :
    (∑ c ∈ range 128, K j (tau s c)) = K j s + K (j + 1) s := by
  obtain ⟨k, c, hc, rfl⟩ : ∃ k c, c < 64 ∧ s = 64 * k + c :=
    ⟨s / 64, s % 64, Nat.mod_lt _ (by norm_num), by omega⟩
  have hk : k < 1 := by omega
  interval_cases k
  exact chk_K_aux j hj c hc

theorem chk_A_0 : wv 0 0 = 7 := by
  decide +kernel

theorem chk_A_1 : wv 1 0 = 18 := by
  decide +kernel

theorem chk_A_2 : wv 2 0 = 55 := by
  decide +kernel

theorem chk_AK : K 0 0 = 55 ∧ K 1 0 = 82 ∧ K 2 0 = 83 ∧ K 3 0 = 63 ∧ K 4 0 = 32 ∧ K 5 0 = 9 ∧ K 6 0 = 1 := by
  decide +kernel

theorem K_top (s : ℕ) : K 7 s = 0 := rfl

theorem Wm_small : ∀ m ≤ 2, ∀ s < 14, Wm m s = wv m s := by
  intro m
  induction m with
  | zero =>
    intro _ s hs
    exact chk_w0 s hs
  | succ m ih =>
    intro hm s hs
    rw [Wm_succ, Finset.sum_congr rfl (fun c _ => ih (by omega) (tau s c) (tau_lt s c))]
    exact chk_wv m (by omega) s hs

theorem Wm_big (k : ℕ) :
    ∀ s < 14, Wm (k + 2) s = ∑ j ∈ range 7, k.choose j * K j s := by
  induction k with
  | zero =>
    intro s hs
    rw [Nat.zero_add, Wm_small 2 (by norm_num) s hs, ← chk_K0 s hs]
    simp [Finset.sum_range_succ]
  | succ k ih =>
    intro s hs
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Wm_succ,
      Finset.sum_congr rfl (fun c _ => ih (tau s c) (tau_lt s c)), Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have step : ∀ j ∈ range 7, k.choose j * ∑ c ∈ range 128, K j (tau s c) =
        k.choose j * (K j s + K (j + 1) s) := fun j hj => by
      rw [chk_K j (Finset.mem_range.mp hj) s hs]
    rw [Finset.sum_congr rfl step]
    have htop := K_top s
    have p1 : (k + 1).choose 1 = k.choose 0 + k.choose 1 := Nat.choose_succ_succ k 0
    have p2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    have p3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
    have p4 : (k + 1).choose 4 = k.choose 3 + k.choose 4 := Nat.choose_succ_succ k 3
    have p5 : (k + 1).choose 5 = k.choose 4 + k.choose 5 := Nat.choose_succ_succ k 4
    have p6 : (k + 1).choose 6 = k.choose 5 + k.choose 6 := Nat.choose_succ_succ k 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p1, p2, p3, p4, p5, p6,
      Nat.choose_zero_right, htop]
    ring

theorem a_wv (m : ℕ) (hm : m ≤ 2) : a (m + 1) = wv m 0 := by
  have h : a (m + 1) = Wm m 0 := a_succ m
  rw [h, Wm_small m hm 0 (by norm_num)]


theorem a_big (k : ℕ) :
    a (k + 3) = 55 + 82 * k + 83 * k.choose 2 + 63 * k.choose 3 + 32 * k.choose 4 + 9 * k.choose 5 +
      1 * k.choose 6 := by
  have h : a (k + 2 + 1) = Wm (k + 2) 0 := a_succ (k + 2)
  rw [show k + 3 = k + 2 + 1 by omega, h, Wm_big k 0 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := chk_AK
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6,
    Nat.choose_zero_right, Nat.choose_one_right]
  ring

theorem a_small : a 1 = 7 ∧ a 2 = 18 ∧ a 3 = 55 ∧ a 4 = 137 ∧ a 5 = 302 ∧ a 6 = 613 ∧ a 7 = 1165 ∧
    a 8 = 2094 ∧ a 9 = 3587 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (a_wv 0 (by norm_num)).trans chk_A_0
  · exact (a_wv 1 (by norm_num)).trans chk_A_1
  · exact (a_wv 2 (by norm_num)).trans chk_A_2
  · exact (a_big 1).trans (by decide)
  · exact (a_big 2).trans (by decide)
  · exact (a_big 3).trans (by decide)
  · exact (a_big 4).trans (by decide)
  · exact (a_big 5).trans (by decide)
  · exact (a_big 6).trans (by decide)

theorem choose2 (m : ℕ) : (m.choose 2 : ℚ) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.choose_one_right]
    push_cast
    ring

theorem choose3 (m : ℕ) : (m.choose 3 : ℚ) = m * (m - 1) * (m - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose2]
    push_cast
    ring

theorem choose4 (m : ℕ) : (m.choose 4 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose3]
    push_cast
    ring

theorem choose5 (m : ℕ) : (m.choose 5 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) / 120 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose4]
    push_cast
    ring

theorem choose6 (m : ℕ) : (m.choose 6 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5) / 720 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose5]
    push_cast
    ring

theorem closedQ (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = ((n : ℚ) ^ 6 + 21 * (n : ℚ) ^ 5 + 55 * (n : ℚ) ^ 4 + 375 * (n : ℚ) ^ 3 + 2104 * (n : ℚ) ^ 2 + 1044 * (n : ℚ) - 2880) / 720 := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := a_small
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [a_big]
    push_cast
    simp only [choose2, choose3, choose4, choose5, choose6]
    ring

theorem hardin (n : ℕ) (hn : 2 < n) :
    (a n : ℚ) = (1 / 720) * (n : ℚ) ^ 6 + (7 / 240) * (n : ℚ) ^ 5 + (11 / 144) * (n : ℚ) ^ 4 + (25 / 48) * (n : ℚ) ^ 3 + (263 / 90) * (n : ℚ) ^ 2 + (29 / 20) * (n : ℚ) - 4 := by
  rw [closedQ n hn]
  ring

theorem recurrence (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  have h : ((a n : ℤ) : ℚ) = ((7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) : ℤ) : ℚ) := by
    push_cast
    rw [closedQ n (by omega), closedQ (n - 1) (by omega), closedQ (n - 2) (by omega),
      closedQ (n - 3) (by omega), closedQ (n - 4) (by omega), closedQ (n - 5) (by omega),
      closedQ (n - 6) (by omega), closedQ (n - 7) (by omega)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega]
    ring
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
        X * (7 - 31 * X + 76 * X ^ 2 - 115 * X ^ 3 + 113 * X ^ 4 - 66 * X ^ 5 + 17 * X ^ 6 + X ^ 7 - X ^ 8) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 7 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 7 * (PowerSeries.mk F * X ^ 1) + C 21 * (PowerSeries.mk F * X ^ 2) - C 35 * (PowerSeries.mk F * X ^ 3) + C 35 * (PowerSeries.mk F * X ^ 4) - C 21 * (PowerSeries.mk F * X ^ 5) + C 7 * (PowerSeries.mk F * X ^ 6) - C 1 * (PowerSeries.mk F * X ^ 7) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) * (7 - 31 * X + 76 * X ^ 2 - 115 * X ^ 3 + 113 * X ^ 4 - 66 * X ^ 5 + 17 * X ^ 6 + X ^ 7 - X ^ 8) =
      C 7 * X ^ 1 - C 31 * X ^ 2 + C 76 * X ^ 3 - C 115 * X ^ 4 + C 113 * X ^ 5 - C 66 * X ^ 6 + C 17 * X ^ 7 + C 1 * X ^ 8 - C 1 * X ^ 9 := by
    simp only [map_one, map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := a_small
  by_cases hk : k < 10
  · interval_cases k <;> norm_num [hF, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 10 := ⟨k - 10, by omega⟩
    simp only [show 0 ≤ j + 10 by omega, show 1 ≤ j + 10 by omega, show 2 ≤ j + 10 by omega,
      show 3 ≤ j + 10 by omega, show 4 ≤ j + 10 by omega, show 5 ≤ j + 10 by omega,
      show 6 ≤ j + 10 by omega, show 7 ≤ j + 10 by omega, show j + 10 - 0 = j + 10 by omega,
      show j + 10 - 1 = j + 9 by omega, show j + 10 - 2 = j + 8 by omega,
      show j + 10 - 3 = j + 7 by omega, show j + 10 - 4 = j + 6 by omega,
      show j + 10 - 5 = j + 5 by omega, show j + 10 - 6 = j + 4 by omega,
      show j + 10 - 7 = j + 3 by omega, show ¬ (j + 10 = 1) by omega,
      show ¬ (j + 10 = 2) by omega, show ¬ (j + 10 = 3) by omega, show ¬ (j + 10 = 4) by omega,
      show ¬ (j + 10 = 5) by omega, show ¬ (j + 10 = 6) by omega, show ¬ (j + 10 = 7) by omega,
      show ¬ (j + 10 = 8) by omega, show ¬ (j + 10 = 9) by omega, show ¬ (j + 10 = 0) by omega,
      show ¬ (j + 9 = 0) by omega, show ¬ (j + 8 = 0) by omega, show ¬ (j + 7 = 0) by omega,
      show ¬ (j + 6 = 0) by omega, show ¬ (j + 5 = 0) by omega, show ¬ (j + 4 = 0) by omega,
      show ¬ (j + 3 = 0) by omega, if_true, if_false, hF]
    rw [closedQ (j + 10) (by omega), closedQ (j + 9) (by omega), closedQ (j + 8) (by omega),
      closedQ (j + 7) (by omega), closedQ (j + 6) (by omega), closedQ (j + 5) (by omega),
      closedQ (j + 4) (by omega), closedQ (j + 3) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a220031.main :=
  ⟨OMA.Helpers.hardin, OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
