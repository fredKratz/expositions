import OMAStatements.S_oeis_a220036

/-!
Proof of Hardin's formula and of Barker's g.f. and recurrence for A220036 (6 X n arrays of the
minima of each element and its horizontal and diagonal neighbours, over the 6 X n 0..1 arrays
with lexicographically nondecreasing rows and lexicographically nonincreasing columns).

Columns as letters. The array is read column by column: `A : Fin 6 → Fin n → Fin 2` is replaced
by the word `fun j i => A i j` of its columns (`a_eq_sum`). A column (top entry first) has the
binary code `rc < 64` (inverse `rowOf`); the lexicographic order of columns is the order of the
codes (`rowle_iff`, from the finite check `chk_lex`).

The filter. Column `j` of the array of minima depends only on the columns `j - 1, j, j + 1` of
`A`: it is `G (prv A j) (A j) (pad A (j + 1))` (`M_eq`), where a missing column is replaced by
the padding column of ones, which does not change any minimum. The entry in row `i` is the
minimum of the entries in row `i` of the three columns, of the entry in row `i - 1` of the column
on the left and of the entry in row `i + 1` of the column on the right (its diagonal neighbours).
On codes, `G` is `gm` (`rc_G`).

Sorted arrays. The columns are nonincreasing iff consecutive columns are. The row condition is
followed by the state `cs A`, which has one ternary digit for each pair of adjacent rows: 0 if
the two rows are equal, 1 if the upper one is lexicographically smaller, 2 otherwise; adding a
column `x` on the right changes it to `fstep (cs A) (rc x)` (`cs_snoc`), and the rows are
nondecreasing iff every digit is at most 1 (`okf`, `rowsMono_iff`). So `Fin.snoc A x` is sorted
iff `A` is sorted, `x` is at most the last column of `A`, and the new state is `okf`
(`sorted_snoc`).

The automaton. For an array `A` with `m + 1` columns let `P A` be its array of minima without
the last column, and let its tail `tl A` be the code of (column before the last, last column,
row state). Adding a column `x` to `A` appends the letter `G (column before, last column, x)` to
`P A` (`P_snoc`), and the last column of the array of minima of `A` is
`G (column before, last column, padding)` (`M_last`). Let `T(β)` be the set of tails of the
sorted arrays `A` with `P A = β`. The reachable sets `T(β)` are the 658 lists `tails s` of a
deterministic automaton (`tau`, state 658 is dead; `run` reads a word):
* soundness: `tl A ∈ tails (run m (P A))` for every sorted `A` (`sound`);
* completeness: every tail in `tails (run m β)` is the tail of a sorted `A` with `P A = β`
  (`complete`).
Both are inductions on the number of columns whose steps are finite checks on codes
(`chk_init_a`, `chk_init_b`, `chk_fwd`, `chk_bwd`, by `decide +kernel`). Hence an array `B` with
`m + 1` columns is an array of minima iff its last column is `G (p, b, padding)` for a tail
`(p, b, f)` in the state reached by its first `m` columns (`mem_image_iff`).

Counting. The states fall into 25 classes (`cls`; class 25 is the dead state) such that the
number `w s` of possible last columns depends only on the class of `s` (`chk_w`) and the number
of letters leading from `s` into a class depends only on the class of `s` (`chk_cc`: the sorted
list of the classes reached by the 64 letters is the list `CLR` of the class of `s`). With
`N m c` the number of words of length `m` leading to a state of class `c`,
`a (m + 1) = Sum_c N m c * wc c` (`a_succ`) and `N (m + 1) = Mop (N m)` (`N_succ`) for the class
transfer counts `cc`. Tables `nv m` (`m ≤ 8`) and `K j` (`j ≤ 5`) satisfy `nv 0 = N 0`,
`Mop (nv m) = nv (m + 1)`, `K 0 = nv 8`, `Mop (K j) = K j + K (j + 1)` and `K 6 = 0` (finite
checks). By induction with Pascal's rule `N (k + 8) = Sum_{j < 6} C(k, j) K j`, hence `a (k + 9)`
is a fixed combination of `C(k, 0), ..., C(k, 5)` (`a_big`), while `a 1, ..., a 8` are computed
directly. Expanding the binomials gives Hardin's formula for `n ≥ 9` (`closedQ`). The recurrence
for `n > 14` follows by substituting it (all of `n - 6, ..., n` are at least 9), and the
generating function by comparing coefficients (the coefficients of x^0..x^14 from the values
`0, 7, 12, 28, 83, 187, 358, 613, 962, 1426, 2034, 2823, 3839, 5137, 6782`, the higher ones
vanish as sixth differences of a polynomial of degree 5).
-/

namespace OMA.Helpers

open OMA.S_oeis_a220036 Finset

/-- A column of a 6 X n array, top entry first. -/
abbrev Col := Fin 6 → Fin 2

/-- The padding column of ones. -/
def topR : Col := fun _ => 1

/-- The binary code of a column, top entry most significant. -/
def rc (r : Col) : ℕ :=
  32 * (r 0).val + 16 * (r 1).val + 8 * (r 2).val + 4 * (r 3).val + 2 * (r 4).val + (r 5).val

/-- The column with code `c < 64`. -/
def rowOf (c : ℕ) : Col := fun i => ⟨c / 2 ^ (5 - i.val) % 2, Nat.mod_lt _ (by norm_num)⟩

theorem rc_lt (r : Col) : rc r < 64 := by
  unfold rc
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  have h3 := (r 3).isLt
  have h4 := (r 4).isLt
  have h5 := (r 5).isLt
  omega

theorem rc_inj {r s : Col} (h : rc r = rc s) : r = s := by
  unfold rc at h
  have h0 := (r 0).isLt
  have h1 := (r 1).isLt
  have h2 := (r 2).isLt
  have h3 := (r 3).isLt
  have h4 := (r 4).isLt
  have h5 := (r 5).isLt
  have g0 := (s 0).isLt
  have g1 := (s 1).isLt
  have g2 := (s 2).isLt
  have g3 := (s 3).isLt
  have g4 := (s 4).isLt
  have g5 := (s 5).isLt
  have f0 : r 0 = s 0 := Fin.ext (by omega)
  have f1 : r 1 = s 1 := Fin.ext (by omega)
  have f2 : r 2 = s 2 := Fin.ext (by omega)
  have f3 : r 3 = s 3 := Fin.ext (by omega)
  have f4 : r 4 = s 4 := Fin.ext (by omega)
  have f5 : r 5 = s 5 := Fin.ext (by omega)
  funext i
  fin_cases i
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5

theorem rc_rowOf : ∀ c < 64, rc (rowOf c) = c := by
  decide +kernel

theorem rowOf_rc (r : Col) : rowOf (rc r) = r := rc_inj (rc_rowOf (rc r) (rc_lt r))

theorem rc_topR : rc topR = 63 := by
  decide +kernel

/-- The entry above `i` in the column `r`, or 1 if `i` is the top row. -/
def up (r : Col) (i : Fin 6) : Fin 2 :=
  if h : i.val = 0 then 1 else r ⟨i.val - 1, by have := i.isLt; omega⟩

/-- The entry below `i` in the column `r`, or 1 if `i` is the bottom row. -/
def dn (r : Col) (i : Fin 6) : Fin 2 :=
  if h : i.val + 1 < 6 then r ⟨i.val + 1, h⟩ else 1

/-- The minimum filter on one column, from the column `p` on its left, the column `c` and the
column `q` on its right: the entry in row `i` is the minimum of `c i`, of `p i`, `q i` (its
horizontal neighbours), of the entry of `p` above it (its diagonal neighbour, up-left) and of
the entry of `q` below it (its diagonal neighbour, down-right). -/
def G (p c q : Col) : Col := fun i => c i ⊓ p i ⊓ q i ⊓ up p i ⊓ dn q i

/-- The function `G` on codes. -/
def gm (p c q : ℕ) : ℕ := rc (G (rowOf p) (rowOf c) (rowOf q))

theorem rc_G (p c q : Col) : rc (G p c q) = gm (rc p) (rc c) (rc q) := by
  unfold gm
  rw [rowOf_rc, rowOf_rc, rowOf_rc]

theorem gm_lt (p c q : ℕ) : gm p c q < 64 := rc_lt _

theorem lexlt_iff {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x < toLex y ↔ ∃ i, (∀ j, j < i → x j = y j) ∧ x i < y i := Iff.rfl

theorem lexle_iff' {k : ℕ} (x y : Fin k → Fin 2) :
    toLex x ≤ toLex y ↔ toLex x < toLex y ∨ x = y := by
  rw [le_iff_lt_or_eq, toLex_inj]
  exact Iff.rfl

theorem lexlt_irrefl {k : ℕ} (x : Fin k → Fin 2) : ¬ (toLex x < toLex x) := lt_irrefl _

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

noncomputable def chk_lex0 : PLift (∀ a < 64, ∀ b < 64,
    (∃ i : Fin 6, (∀ j : Fin 6, j < i → rowOf a j = rowOf b j) ∧ rowOf a i < rowOf b i) ↔
      a < b) :=
  ⟨by decide +kernel⟩

theorem chk_lex : ∀ a < 64, ∀ b < 64,
    (∃ i : Fin 6, (∀ j : Fin 6, j < i → rowOf a j = rowOf b j) ∧ rowOf a i < rowOf b i) ↔
      a < b := chk_lex0.down

theorem rowlt_iff (r s : Col) : toLex r < toLex s ↔ rc r < rc s := by
  have h := chk_lex (rc r) (rc_lt r) (rc s) (rc_lt s)
  rw [rowOf_rc, rowOf_rc] at h
  rw [lexlt_iff]
  exact h

theorem rowle_iff (r s : Col) : toLex r ≤ toLex s ↔ rc r ≤ rc s := by
  rw [lexle_iff', rowlt_iff]
  constructor
  · rintro (h | rfl)
    · exact h.le
    · exact le_rfl
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (rc_inj h)

/-- The array as a word of columns is sorted: the columns are lexicographically nonincreasing
from left to right and the six rows are lexicographically nondecreasing from top to bottom. -/
def SortedT {n : ℕ} (A : Fin n → Col) : Prop :=
  Antitone (fun j => toLex (A j)) ∧ Monotone (fun i : Fin 6 => toLex (fun j => A j i))

/-- The state of the comparison of two rows `u` (upper) and `v` (lower): 0 if they are equal,
1 if `u` is lexicographically smaller, 2 otherwise. -/
noncomputable def cs2 {n : ℕ} (u v : Fin n → Fin 2) : ℕ := by
  classical
  exact if u = v then 0 else if toLex u < toLex v then 1 else 2

/-- The state of two rows after adding the entries `a` (upper) and `b` (lower). -/
def fs (f a b : ℕ) : ℕ := if f = 0 then (if a = b then 0 else if a < b then 1 else 2) else f

theorem cs2_le {n : ℕ} (u v : Fin n → Fin 2) : cs2 u v ≤ 2 := by
  unfold cs2
  split_ifs <;> norm_num

theorem cs2_nil (u v : Fin 0 → Fin 2) : cs2 u v = 0 := by
  unfold cs2
  rw [if_pos (funext fun i => Fin.elim0 i)]

theorem cs2_snoc {m : ℕ} (u v : Fin m → Fin 2) (a b : Fin 2) :
    cs2 (Fin.snoc u a : Fin (m + 1) → Fin 2) (Fin.snoc v b : Fin (m + 1) → Fin 2) =
      fs (cs2 u v) a.val b.val := by
  classical
  unfold cs2 fs
  by_cases huv : u = v
  · subst huv
    simp only [Fin.snoc_inj, true_and, lex_snoc_lt, lexlt_irrefl, false_or, if_true]
    by_cases h1 : a = b
    · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (Fin.ext h))]
      by_cases h2 : a < b
      · rw [if_pos h2, if_pos (show a.val < b.val from h2)]
      · rw [if_neg h2, if_neg (show ¬ a.val < b.val from h2)]
  · simp only [Fin.snoc_inj, huv, false_and, if_false, lex_snoc_lt, or_false]
    split_ifs <;> simp_all

theorem cs2_iff {n : ℕ} (u v : Fin n → Fin 2) : toLex u ≤ toLex v ↔ cs2 u v ≤ 1 := by
  classical
  rw [lexle_iff']
  unfold cs2
  split_ifs with ha hb
  · exact ⟨fun _ => by norm_num, fun _ => Or.inr ha⟩
  · exact ⟨fun _ => by norm_num, fun _ => Or.inl hb⟩
  · constructor
    · rintro (h | h)
      · exact absurd h hb
      · exact absurd h ha
    · intro h
      omega

/-- The row state: one ternary digit `cs2` for each pair of adjacent rows. -/
noncomputable def cs {n : ℕ} (A : Fin n → Col) : ℕ :=
  cs2 (fun i => A i 0) (fun i => A i 1) + 3 * cs2 (fun i => A i 1) (fun i => A i 2) +
    9 * cs2 (fun i => A i 2) (fun i => A i 3) + 27 * cs2 (fun i => A i 3) (fun i => A i 4) +
    81 * cs2 (fun i => A i 4) (fun i => A i 5)

/-- Every digit of the row state is at most 1. -/
def okf (f : ℕ) : Prop :=
  f % 3 ≤ 1 ∧ f / 3 % 3 ≤ 1 ∧ f / 9 % 3 ≤ 1 ∧ f / 27 % 3 ≤ 1 ∧ f / 81 % 3 ≤ 1

instance (f : ℕ) : Decidable (okf f) := by
  unfold okf
  infer_instance

/-- The row state after adding a column with code `x` to an array with row state `f`. -/
def fstep (f x : ℕ) : ℕ :=
  fs (f % 3) (x / 32 % 2) (x / 16 % 2) + 3 * fs (f / 3 % 3) (x / 16 % 2) (x / 8 % 2) +
    9 * fs (f / 9 % 3) (x / 8 % 2) (x / 4 % 2) + 27 * fs (f / 27 % 3) (x / 4 % 2) (x / 2 % 2) +
    81 * fs (f / 81 % 3) (x / 2 % 2) (x % 2)

theorem cs_lt {n : ℕ} (A : Fin n → Col) : cs A < 243 := by
  have b0 := cs2_le (fun i => A i 0) (fun i => A i 1)
  have b1 := cs2_le (fun i => A i 1) (fun i => A i 2)
  have b2 := cs2_le (fun i => A i 2) (fun i => A i 3)
  have b3 := cs2_le (fun i => A i 3) (fun i => A i 4)
  have b4 := cs2_le (fun i => A i 4) (fun i => A i 5)
  unfold cs
  omega

theorem col_snoc {m : ℕ} (A : Fin m → Col) (x : Col) (j : Fin 6) :
    (fun i => (Fin.snoc A x : Fin (m + 1) → Col) i j) = Fin.snoc (fun i => A i j) (x j) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem cs_snoc {m : ℕ} (A : Fin m → Col) (x : Col) :
    cs (Fin.snoc A x : Fin (m + 1) → Col) = fstep (cs A) (rc x) := by
  have b0 := cs2_le (fun i => A i 0) (fun i => A i 1)
  have b1 := cs2_le (fun i => A i 1) (fun i => A i 2)
  have b2 := cs2_le (fun i => A i 2) (fun i => A i 3)
  have b3 := cs2_le (fun i => A i 3) (fun i => A i 4)
  have b4 := cs2_le (fun i => A i 4) (fun i => A i 5)
  have x0 := (x 0).isLt
  have x1 := (x 1).isLt
  have x2 := (x 2).isLt
  have x3 := (x 3).isLt
  have x4 := (x 4).isLt
  have x5 := (x 5).isLt
  have r0 : rc x / 32 % 2 = (x 0).val := by unfold rc; omega
  have r1 : rc x / 16 % 2 = (x 1).val := by unfold rc; omega
  have r2 : rc x / 8 % 2 = (x 2).val := by unfold rc; omega
  have r3 : rc x / 4 % 2 = (x 3).val := by unfold rc; omega
  have r4 : rc x / 2 % 2 = (x 4).val := by unfold rc; omega
  have r5 : rc x % 2 = (x 5).val := by unfold rc; omega
  unfold cs
  rw [col_snoc A x 0, col_snoc A x 1, col_snoc A x 2, col_snoc A x 3, col_snoc A x 4,
    col_snoc A x 5]
  rw [cs2_snoc, cs2_snoc, cs2_snoc, cs2_snoc, cs2_snoc]
  generalize cs2 (fun i => A i 0) (fun i => A i 1) = d0 at *
  generalize cs2 (fun i => A i 1) (fun i => A i 2) = d1 at *
  generalize cs2 (fun i => A i 2) (fun i => A i 3) = d2 at *
  generalize cs2 (fun i => A i 3) (fun i => A i 4) = d3 at *
  generalize cs2 (fun i => A i 4) (fun i => A i 5) = d4 at *
  have e0 : (d0 + 3 * d1 + 9 * d2 + 27 * d3 + 81 * d4) % 3 = d0 := by omega
  have e1 : (d0 + 3 * d1 + 9 * d2 + 27 * d3 + 81 * d4) / 3 % 3 = d1 := by omega
  have e2 : (d0 + 3 * d1 + 9 * d2 + 27 * d3 + 81 * d4) / 9 % 3 = d2 := by omega
  have e3 : (d0 + 3 * d1 + 9 * d2 + 27 * d3 + 81 * d4) / 27 % 3 = d3 := by omega
  have e4 : (d0 + 3 * d1 + 9 * d2 + 27 * d3 + 81 * d4) / 81 % 3 = d4 := by omega
  unfold fstep
  rw [e0, e1, e2, e3, e4, r0, r1, r2, r3, r4, r5]

theorem rowsMono_iff {n : ℕ} (A : Fin n → Col) :
    Monotone (fun i : Fin 6 => toLex (fun j => A j i)) ↔ okf (cs A) := by
  have b0 := cs2_le (fun i => A i 0) (fun i => A i 1)
  have b1 := cs2_le (fun i => A i 1) (fun i => A i 2)
  have b2 := cs2_le (fun i => A i 2) (fun i => A i 3)
  have b3 := cs2_le (fun i => A i 3) (fun i => A i 4)
  have b4 := cs2_le (fun i => A i 4) (fun i => A i 5)
  have key : Monotone (fun i : Fin 6 => toLex (fun j => A j i)) ↔
      (cs2 (fun i => A i 0) (fun i => A i 1) ≤ 1 ∧ cs2 (fun i => A i 1) (fun i => A i 2) ≤ 1 ∧
        cs2 (fun i => A i 2) (fun i => A i 3) ≤ 1 ∧ cs2 (fun i => A i 3) (fun i => A i 4) ≤ 1 ∧
        cs2 (fun i => A i 4) (fun i => A i 5) ≤ 1) := by
    rw [Fin.monotone_iff_le_succ]
    constructor
    · intro h
      exact ⟨(cs2_iff _ _).mp (h 0), (cs2_iff _ _).mp (h 1), (cs2_iff _ _).mp (h 2),
        (cs2_iff _ _).mp (h 3), (cs2_iff _ _).mp (h 4)⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩ i
      fin_cases i
      · exact (cs2_iff _ _).mpr h0
      · exact (cs2_iff _ _).mpr h1
      · exact (cs2_iff _ _).mpr h2
      · exact (cs2_iff _ _).mpr h3
      · exact (cs2_iff _ _).mpr h4
  rw [key]
  unfold cs okf
  constructor <;> intro h <;> omega

theorem colsAnti_snoc {m : ℕ} (A : Fin (m + 1) → Col) (x : Col) :
    Antitone (fun j => toLex ((Fin.snoc A x : Fin (m + 2) → Col) j)) ↔
      Antitone (fun j => toLex (A j)) ∧ toLex x ≤ toLex (A (Fin.last m)) := by
  rw [Fin.antitone_iff_succ_le, Fin.antitone_iff_succ_le, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]

noncomputable def chk_ok0 : PLift (∀ f < 243, ∀ x < 64, okf (fstep f x) → okf f) :=
  ⟨by decide +kernel⟩

theorem chk_ok : ∀ f < 243, ∀ x < 64, okf (fstep f x) → okf f := chk_ok0.down

/-- The row state stays admissible when a column with code `x` is added: `okf (fstep f x)`,
tested digit by digit. -/
def oks (f x : ℕ) : Prop :=
  fs (f % 3) (x / 32 % 2) (x / 16 % 2) ≤ 1 ∧ fs (f / 3 % 3) (x / 16 % 2) (x / 8 % 2) ≤ 1 ∧
    fs (f / 9 % 3) (x / 8 % 2) (x / 4 % 2) ≤ 1 ∧ fs (f / 27 % 3) (x / 4 % 2) (x / 2 % 2) ≤ 1 ∧
    fs (f / 81 % 3) (x / 2 % 2) (x % 2) ≤ 1

instance (f x : ℕ) : Decidable (oks f x) := by
  unfold oks
  infer_instance

noncomputable def chk_oks0 : PLift (∀ f < 243, ∀ x < 64, (okf (fstep f x) ↔ oks f x)) :=
  ⟨by decide +kernel⟩

theorem chk_oks : ∀ f < 243, ∀ x < 64, (okf (fstep f x) ↔ oks f x) := chk_oks0.down

/-- A property of the states is checked in 14 blocks of 47 states. -/
theorem by_chunks (P : ℕ → Prop) (h : ∀ k < 14, ∀ i < 47, P (47 * k + i)) :
    ∀ s < 658, P s := by
  intro s hs
  have h1 := h (s / 47) (by omega) (s % 47) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at h1

theorem sorted_snoc {m : ℕ} (A : Fin (m + 1) → Col) (x : Col) :
    SortedT (Fin.snoc A x : Fin (m + 2) → Col) ↔
      SortedT A ∧ rc x ≤ rc (A (Fin.last m)) ∧ okf (fstep (cs A) (rc x)) := by
  unfold SortedT
  rw [colsAnti_snoc, rowsMono_iff, rowsMono_iff, cs_snoc, rowle_iff]
  have := chk_ok (cs A) (cs_lt A) (rc x) (rc_lt x)
  tauto

theorem cs_zero (A : Fin 0 → Col) : cs A = 0 := by
  unfold cs
  simp only [cs2_nil, mul_zero, add_zero]

theorem cs_one (A : Fin 1 → Col) : cs A = fstep 0 (rc (A 0)) := by
  have h := cs_snoc (Fin.init A) (A (Fin.last 0))
  rw [Fin.snoc_init_self, cs_zero] at h
  exact h

theorem sorted_one (A : Fin 1 → Col) : SortedT A ↔ okf (cs A) := by
  unfold SortedT
  rw [rowsMono_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i j _ => ?_, h⟩
    rw [Subsingleton.elim i j]

/-- Column `k` of `A`, or the padding column if there is no such column. -/
def pad {n : ℕ} (A : Fin n → Col) (k : ℕ) : Col := if h : k < n then A ⟨k, h⟩ else topR

/-- The column before column `i`, or the padding column if `i` is the first column. -/
def prv {n : ℕ} (A : Fin n → Col) (i : Fin n) : Col :=
  if i.val = 0 then topR else pad A (i.val - 1)

/-- The array of minima, as a word of columns. -/
noncomputable def M {n : ℕ} (A : Fin n → Col) : Fin n → Col :=
  fun j i => nbhdMin (fun i j => A j i) i j

theorem le_one (v : Fin 2) : v ≤ 1 := Fin.le_last v

theorem le_topR (v : Fin 2) (j : Fin 6) : v ≤ topR j := Fin.le_last v

theorem inf_le_cell {n : ℕ} (C : Fin 6 → Fin n → Fin 2) (i : Fin 6) (j : Fin n)
    (p : Fin 6 × Fin n) (h : Near i j p) : nbhdMin C i j ≤ C p.1 p.2 := by
  classical
  unfold nbhdMin
  exact Finset.inf_le (f := fun p => C p.1 p.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem le_nbhdMin {n : ℕ} (C : Fin 6 → Fin n → Fin 2) (i : Fin 6) (j : Fin n) (v : Fin 2)
    (h : ∀ p, Near i j p → v ≤ C p.1 p.2) : v ≤ nbhdMin C i j := by
  classical
  unfold nbhdMin
  exact Finset.le_inf fun p hp => h p (Finset.mem_filter.mp hp).2

theorem near_self {n : ℕ} (i : Fin 6) (j : Fin n) : Near i j (i, j) := Or.inl ⟨rfl, rfl⟩

theorem near_left {n : ℕ} (i : Fin 6) (j q : Fin n) (h : q.val + 1 = j.val) : Near i j (i, q) :=
  Or.inr (Or.inl ⟨rfl, Or.inl h⟩)

theorem near_right {n : ℕ} (i : Fin 6) (j q : Fin n) (h : j.val + 1 = q.val) : Near i j (i, q) :=
  Or.inr (Or.inl ⟨rfl, Or.inr h⟩)

theorem near_ul {n : ℕ} (i : Fin 6) (j : Fin n) (p : Fin 6) (q : Fin n) (h1 : p.val + 1 = i.val)
    (h2 : q.val + 1 = j.val) : Near i j (p, q) :=
  Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))

theorem near_dr {n : ℕ} (i : Fin 6) (j : Fin n) (p : Fin 6) (q : Fin n) (h1 : i.val + 1 = p.val)
    (h2 : j.val + 1 = q.val) : Near i j (p, q) :=
  Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

theorem prv_eq {n : ℕ} (A : Fin n → Col) (j q : Fin n) (h : q.val + 1 = j.val) :
    prv A j = A q := by
  have hj := j.isLt
  have hq := q.isLt
  unfold prv pad
  rw [if_neg (by omega), dif_pos (by omega)]
  congr 1
  exact Fin.ext (by simp only; omega)

theorem pad_eq {n : ℕ} (A : Fin n → Col) (j q : Fin n) (h : j.val + 1 = q.val) :
    pad A (j.val + 1) = A q := by
  have hj := j.isLt
  have hq := q.isLt
  unfold pad
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by simp only; omega)

theorem M_row {n : ℕ} (A : Fin n → Col) (j : Fin n) (i : Fin 6) :
    M A j i = A j i ⊓ prv A j i ⊓ pad A (j.val + 1) i ⊓ up (prv A j) i ⊓
      dn (pad A (j.val + 1)) i := by
  have hj := j.isLt
  have hi := i.isLt
  show nbhdMin (fun i j => A j i) i j = _
  apply le_antisymm
  · refine le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_
    · exact inf_le_cell (fun i j => A j i) i j (i, j) (near_self i j)
    · unfold prv
      split_ifs with h0
      · exact le_topR _ _
      · have h' : j.val - 1 < n := by omega
        unfold pad
        rw [dif_pos h']
        exact inf_le_cell (fun i j => A j i) i j (i, ⟨j.val - 1, h'⟩)
          (near_left i j ⟨j.val - 1, h'⟩ (by show j.val - 1 + 1 = j.val; omega))
    · unfold pad
      split_ifs with h'
      · exact inf_le_cell (fun i j => A j i) i j (i, ⟨j.val + 1, h'⟩)
          (near_right i j ⟨j.val + 1, h'⟩ rfl)
      · exact le_topR _ _
    · unfold up
      split_ifs with hi0
      · exact le_one _
      · unfold prv
        split_ifs with h0
        · exact le_topR _ _
        · have h' : j.val - 1 < n := by omega
          have hi' : i.val - 1 < 6 := by omega
          unfold pad
          rw [dif_pos h']
          exact inf_le_cell (fun i j => A j i) i j (⟨i.val - 1, hi'⟩, ⟨j.val - 1, h'⟩)
            (near_ul i j ⟨i.val - 1, hi'⟩ ⟨j.val - 1, h'⟩
              (by show i.val - 1 + 1 = i.val; omega) (by show j.val - 1 + 1 = j.val; omega))
    · unfold dn
      split_ifs with hi1
      · unfold pad
        split_ifs with h'
        · exact inf_le_cell (fun i j => A j i) i j (⟨i.val + 1, hi1⟩, ⟨j.val + 1, h'⟩)
            (near_dr i j ⟨i.val + 1, hi1⟩ ⟨j.val + 1, h'⟩ rfl rfl)
        · exact le_topR _ _
      · exact le_one _
  · apply le_nbhdMin
    rintro ⟨q1, q2⟩ hq
    show _ ≤ A q2 q1
    have hq1 := q1.isLt
    have hq' : (q1 = i ∧ q2 = j) ∨ (q1 = i ∧ (q2.val + 1 = j.val ∨ j.val + 1 = q2.val)) ∨
        ((q1.val + 1 = i.val ∧ q2.val + 1 = j.val) ∨
          (i.val + 1 = q1.val ∧ j.val + 1 = q2.val)) := hq
    rcases hq' with ⟨ha, hb⟩ | ⟨ha, hb | hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst ha
      subst hb
      exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
    · subst ha
      rw [← prv_eq A j q2 hb]
      exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    · subst ha
      rw [← pad_eq A j q2 hb]
      exact inf_le_left.trans (inf_le_left.trans inf_le_right)
    · have e : up (prv A j) i = A q2 q1 := by
        unfold up
        rw [dif_neg (by omega), prv_eq A j q2 hb]
        congr 1
        exact Fin.ext (by simp only; omega)
      rw [← e]
      exact inf_le_left.trans inf_le_right
    · have e : dn (pad A (j.val + 1)) i = A q2 q1 := by
        unfold dn
        rw [dif_pos (by omega), pad_eq A j q2 hb]
        congr 1
        exact Fin.ext (by simp only; omega)
      rw [← e]
      exact inf_le_right

theorem M_eq {n : ℕ} (A : Fin n → Col) (i : Fin n) :
    M A i = G (prv A i) (A i) (pad A (i.val + 1)) := by
  funext k
  exact M_row A i k

/-! ### Adding a column on the right -/

theorem pad_snoc_lt {m : ℕ} (A : Fin (m + 1) → Col) (x : Col) (k : ℕ) (hk : k < m + 1) :
    pad (Fin.snoc A x : Fin (m + 2) → Col) k = pad A k := by
  unfold pad
  rw [dif_pos (by omega), dif_pos hk]
  exact Fin.snoc_castSucc (α := fun _ => Col) (i := ⟨k, hk⟩) (p := A) (x := x)

theorem pad_snoc_last {m : ℕ} (A : Fin (m + 1) → Col) (x : Col) :
    pad (Fin.snoc A x : Fin (m + 2) → Col) (m + 1) = x := by
  unfold pad
  rw [dif_pos (by omega)]
  exact Fin.snoc_last (α := fun _ => Col) (p := A) (x := x)

theorem prv_snoc_cast {m : ℕ} (A : Fin (m + 1) → Col) (x : Col) (i : Fin (m + 1)) :
    prv (Fin.snoc A x : Fin (m + 2) → Col) i.castSucc = prv A i := by
  have hi := i.isLt
  unfold prv
  simp only [Fin.val_castSucc]
  split_ifs with h
  · rfl
  · exact pad_snoc_lt A x _ (by omega)

theorem prv_snoc_last {m : ℕ} (A : Fin (m + 1) → Col) (x : Col) :
    prv (Fin.snoc A x : Fin (m + 2) → Col) (Fin.last (m + 1)) = A (Fin.last m) := by
  unfold prv
  simp only [Fin.val_last]
  rw [if_neg (by omega), show m + 1 - 1 = m by omega, pad_snoc_lt A x m (by omega)]
  unfold pad
  rw [dif_pos (by omega)]
  rfl

/-- The array of minima without its last column. -/
noncomputable def P {m : ℕ} (A : Fin (m + 1) → Col) : Fin m → Col := Fin.init (M A)

theorem P_snoc {m : ℕ} (A : Fin (m + 1) → Col) (x : Col) :
    P (Fin.snoc A x : Fin (m + 2) → Col) =
      Fin.snoc (P A) (G (prv A (Fin.last m)) (A (Fin.last m)) x) := by
  funext i
  unfold P
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    show M (Fin.snoc A x : Fin (m + 2) → Col) (Fin.last m).castSucc = _
    rw [M_eq, prv_snoc_cast, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pad_snoc_last]
  | cast i =>
    rw [Fin.snoc_castSucc]
    show M (Fin.snoc A x : Fin (m + 2) → Col) i.castSucc.castSucc = M A i.castSucc
    have hi := i.isLt
    rw [M_eq, M_eq, prv_snoc_cast, Fin.snoc_castSucc]
    simp only [Fin.val_castSucc]
    rw [pad_snoc_lt A x _ (by omega)]

theorem M_last {m : ℕ} (A : Fin (m + 1) → Col) :
    M A (Fin.last m) = G (prv A (Fin.last m)) (A (Fin.last m)) topR := by
  rw [M_eq]
  congr 1
  unfold pad
  rw [dif_neg (by simp)]

/-! ### The automaton -/

/-- The code of a tail: the column before the last column (`p`, the padding column 63 if there
is none), the last column (`b`) and the row state (`f`). -/
def tc (p b f : ℕ) : ℕ := 243 * (64 * p + b) + f

theorem tc_dec (p b f : ℕ) (hb : b < 64) (hf : f < 243) :
    tc p b f / 15552 = p ∧ tc p b f / 243 % 64 = b ∧ tc p b f % 243 = f := by
  unfold tc
  omega

/-- The tail of an array with at least one column. -/
noncomputable def tl {m : ℕ} (A : Fin (m + 1) → Col) : ℕ :=
  tc (rc (prv A (Fin.last m))) (rc (A (Fin.last m))) (cs A)

theorem tl_snoc {m : ℕ} (A : Fin (m + 1) → Col) (x : Col) :
    tl (Fin.snoc A x : Fin (m + 2) → Col) =
      tc (rc (A (Fin.last m))) (rc x) (fstep (cs A) (rc x)) := by
  unfold tl
  rw [prv_snoc_last, Fin.snoc_last, cs_snoc]

theorem tl_one (A : Fin 1 → Col) : tl A = tc 63 (rc (A 0)) (fstep 0 (rc (A 0))) := by
  unfold tl
  rw [cs_one]
  have : prv A (Fin.last 0) = topR := by
    unfold prv
    rw [if_pos (Fin.val_last 0)]
  rw [this, rc_topR]
  rfl

/-- The tails of the 658 live states. -/
def TS : List (List ℕ) :=
  [[979776, 980100, 980532, 981486, 983424, 987310, 995085],
   [0, 15633, 46683, 108873, 233283, 482113, 979776],
   [15876, 47007, 109197, 233607, 482437, 980100],
   [47412, 109629, 234039, 482869, 980532],
   [110574, 234993, 483823, 981486],
   [236928, 485761, 983424],
   [489646, 987310],
   [995085],
   [0, 1, 3, 9, 27, 81],
   [15633, 15634, 15636, 15642, 15660, 15876],
   [15876, 15877, 15879, 15885, 15903],
   [46683, 46684, 46686, 46692],
   [47007, 47008, 47010, 47016, 47412],
   [47412, 47413, 47415, 47421],
   [108873, 108874, 108876],
   [109197, 109198, 109200],
   [109629, 109630, 109632, 110574],
   [110574, 110575, 110577],
   [233283, 233284],
   [233607, 233608],
   [234039, 234040],
   [234993, 234994, 236928],
   [236928, 236929],
   [482113],
   [482437],
   [482869],
   [483823],
   [485761, 489646],
   [489646],
   [979776],
   [980100],
   [980532],
   [981486],
   [983424],
   [987310],
   [81, 82, 84, 90, 108, 15633, 15876],
   [15633, 15634, 15636, 15642, 15660, 15876, 15877, 15879, 15885, 15903],
   [27, 28, 30, 36],
   [15660, 15661, 15663, 15669, 46683],
   [15903, 15904, 15906, 15912, 47007, 47412],
   [47007, 47008, 47010, 47016, 47412, 47413, 47415, 47421],
   [9, 10, 12],
   [15642, 15643, 15645],
   [15885, 15886, 15888],
   [46692, 46693, 46695, 108873],
   [47016, 47017, 47019, 109197],
   [47421, 47422, 47424, 109629, 110574],
   [109629, 109630, 109632, 110574, 110575, 110577],
   [3, 4],
   [15636, 15637],
   [15879, 15880],
   [46686, 46687],
   [47010, 47011],
   [47415, 47416],
   [108876, 108877, 233283],
   [109200, 109201, 233607],
   [109632, 109633, 234039],
   [110577, 110578, 234993, 236928],
   [234993, 234994, 236928, 236929],
   [1],
   [15634],
   [15877],
   [46684],
   [47008],
   [47413],
   [108874],
   [109198],
   [109630],
   [110575],
   [233284, 482113],
   [233608, 482437],
   [234040, 482869],
   [234994, 483823],
   [236929, 485761, 489646],
   [0],
   [15633],
   [15876],
   [46683],
   [47007],
   [47412],
   [108873],
   [109197],
   [109629],
   [110574],
   [233283],
   [233607],
   [234039],
   [234993],
   [236928],
   [485761],
   [81, 82, 84, 90, 108, 15633, 15634, 15636, 15642, 15660, 15876, 15877, 15879, 15885,
    15903],
   [27, 108, 109, 111, 117],
   [15660, 15661, 15663, 15669, 15903, 15904, 15906, 15912, 46683],
   [15903, 47007, 47412],
   [15660, 15661, 15663, 15669, 46683, 46684, 46686, 46692],
   [15903, 15904, 15906, 15912, 47007, 47008, 47010, 47016, 47412, 47413, 47415, 47421],
   [90, 91, 93],
   [15642, 15643, 15645, 15885, 15886, 15888],
   [9, 36, 37, 39],
   [15642, 15669, 15670, 15672],
   [15885, 15912, 15913, 15915],
   [47016, 47017, 47019, 47421, 47422, 47424, 109197],
   [47421, 109629, 110574],
   [46692, 46693, 46695, 108873, 108874, 108876],
   [47016, 47017, 47019, 109197, 109198, 109200],
   [47421, 47422, 47424, 109629, 109630, 109632, 110574, 110575, 110577],
   [84, 85],
   [15636, 15637, 15879, 15880],
   [30, 31],
   [15663, 15664],
   [15906, 15907],
   [47010, 47011, 47415, 47416],
   [3, 12, 13],
   [15636, 15645, 15646],
   [15879, 15888, 15889],
   [46686, 46695, 46696],
   [47010, 47019, 47020],
   [47415, 47424, 47425],
   [109632, 109633, 110577, 110578, 234039],
   [110577, 234993, 236928],
   [108876, 108877, 233283, 233284],
   [109200, 109201, 233607, 233608],
   [109632, 109633, 234039, 234040],
   [110577, 110578, 234993, 234994, 236928, 236929],
   [82],
   [15634, 15877],
   [28],
   [15661],
   [15904],
   [47008, 47413],
   [10],
   [15643],
   [15886],
   [46693],
   [47017],
   [47422],
   [109630, 110575],
   [1, 4],
   [15634, 15637],
   [15877, 15880],
   [46684, 46687],
   [47008, 47011],
   [47413, 47416],
   [108874, 108877],
   [109198, 109201],
   [109630, 109633],
   [110575, 110578],
   [234994, 236929, 483823],
   [81],
   [15633, 15876],
   [27],
   [15660],
   [15903],
   [47007, 47412],
   [9],
   [15642],
   [15885],
   [46692],
   [47016],
   [47421],
   [109629, 110574],
   [3],
   [15636],
   [15879],
   [46686],
   [47010],
   [47415],
   [108876],
   [109200],
   [109632],
   [110577],
   [234993, 236928],
   [233284],
   [233608],
   [234040],
   [234994],
   [236929],
   [27, 108, 109, 111, 117, 15660, 15661, 15663, 15669, 15903, 15904, 15906, 15912],
   [15660, 15903, 46683],
   [27, 28, 30, 36, 108, 109, 111, 117],
   [15660, 15661, 15663, 15669, 15903, 15904, 15906, 15912, 46683, 46684, 46686, 46692],
   [90, 91, 93, 15642, 15643, 15645, 15885, 15886, 15888],
   [90, 117, 118, 120],
   [15642, 15669, 15670, 15672, 15885, 15912, 15913, 15915],
   [15642, 15669, 15670, 15672, 46692, 46693, 46695],
   [15885, 15912, 15913, 15915, 47016, 47017, 47019, 47421, 47422, 47424],
   [46692, 108873],
   [47016, 47421, 109197],
   [9, 10, 12, 36, 37, 39],
   [15642, 15643, 15645, 15669, 15670, 15672],
   [15885, 15886, 15888, 15912, 15913, 15915],
   [47016, 47017, 47019, 47421, 47422, 47424, 109197, 109198, 109200],
   [84, 85, 15636, 15637, 15879, 15880],
   [111, 112],
   [15663, 15664, 15906, 15907],
   [15663, 15664, 46686, 46687],
   [15906, 15907, 47010, 47011, 47415, 47416],
   [84, 93, 94],
   [15636, 15645, 15646, 15879, 15888, 15889],
   [30, 39, 40],
   [15663, 15672, 15673],
   [15906, 15915, 15916],
   [47010, 47019, 47020, 47415, 47424, 47425],
   [46686, 46695, 46696, 108876, 108877],
   [47010, 47019, 47020, 109200, 109201],
   [47415, 47424, 47425, 109632, 109633, 110577, 110578],
   [108876, 233283],
   [109200, 233607],
   [109632, 110577, 234039],
   [3, 4, 12, 13],
   [15636, 15637, 15645, 15646],
   [15879, 15880, 15888, 15889],
   [46686, 46687, 46695, 46696],
   [47010, 47011, 47019, 47020],
   [47415, 47416, 47424, 47425],
   [109632, 109633, 110577, 110578, 234039, 234040],
   [82, 15634, 15877],
   [109],
   [15661, 15904],
   [15661, 46684],
   [15904, 47008, 47413],
   [91],
   [15643, 15886],
   [37],
   [15670],
   [15913],
   [47017, 47422],
   [46693, 108874],
   [47017, 109198],
   [47422, 109630, 110575],
   [82, 85],
   [15634, 15637, 15877, 15880],
   [28, 31],
   [15661, 15664],
   [15904, 15907],
   [47008, 47011, 47413, 47416],
   [10, 13],
   [15643, 15646],
   [15886, 15889],
   [46693, 46696],
   [47017, 47020],
   [47422, 47425],
   [109630, 109633, 110575, 110578],
   [108874, 108877, 233284],
   [109198, 109201, 233608],
   [109630, 109633, 234040],
   [110575, 110578, 234994, 236929],
   [81, 15633, 15876],
   [108],
   [15660, 15903],
   [15660, 46683],
   [90],
   [15642, 15885],
   [36],
   [15669],
   [15912],
   [47016, 47421],
   [47016, 109197],
   [84],
   [15636, 15879],
   [30],
   [15663],
   [15906],
   [47010, 47415],
   [12],
   [15645],
   [15888],
   [46695],
   [47019],
   [47424],
   [109632, 110577],
   [109632, 234039],
   [4],
   [15637],
   [15880],
   [46687],
   [47011],
   [47416],
   [108877],
   [109201],
   [109633],
   [110578],
   [234994, 236929],
   [27, 108, 15660, 15903],
   [27, 28, 30, 36, 108, 109, 111, 117, 15660, 15661, 15663, 15669, 15903, 15904, 15906,
    15912],
   [90, 117, 118, 120, 15642, 15669, 15670, 15672, 15885, 15912, 15913, 15915],
   [36, 37, 39, 90, 117, 118, 120],
   [15642, 15669, 15670, 15672, 15885, 15912, 15913, 15915, 46692, 46693, 46695],
   [15912, 15913, 15915, 47016, 47017, 47019, 47421, 47422, 47424],
   [9, 36],
   [15642, 15669, 46692],
   [15885, 15912, 47016, 47421],
   [90, 91, 93, 117, 118, 120],
   [15642, 15643, 15645, 15669, 15670, 15672, 15885, 15886, 15888, 15912, 15913, 15915],
   [15642, 15643, 15645, 15669, 15670, 15672, 46692, 46693, 46695],
   [15885, 15886, 15888, 15912, 15913, 15915, 47016, 47017, 47019, 47421, 47422, 47424],
   [111, 112, 15663, 15664, 15906, 15907],
   [30, 31, 111, 112],
   [15663, 15664, 15906, 15907, 46686, 46687],
   [84, 93, 94, 15636, 15645, 15646, 15879, 15888, 15889],
   [111, 120, 121],
   [15663, 15672, 15673, 15906, 15915, 15916],
   [15663, 15672, 15673, 46686, 46695, 46696],
   [15906, 15915, 15916, 47010, 47019, 47020, 47415, 47424, 47425],
   [12, 13, 30, 39, 40],
   [15645, 15646, 15663, 15672, 15673],
   [15888, 15889, 15906, 15915, 15916],
   [47010, 47019, 47020, 47415, 47424, 47425, 109200, 109201],
   [47424, 47425, 109632, 109633, 110577, 110578],
   [3, 12],
   [15636, 15645],
   [15879, 15888],
   [46686, 46695, 108876],
   [47010, 47019, 109200],
   [47415, 47424, 109632, 110577],
   [84, 85, 93, 94],
   [15636, 15637, 15645, 15646, 15879, 15880, 15888, 15889],
   [30, 31, 39, 40],
   [15663, 15664, 15672, 15673],
   [15906, 15907, 15915, 15916],
   [47010, 47011, 47019, 47020, 47415, 47416, 47424, 47425],
   [46686, 46687, 46695, 46696, 108876, 108877],
   [47010, 47011, 47019, 47020, 109200, 109201],
   [47415, 47416, 47424, 47425, 109632, 109633, 110577, 110578],
   [109, 15661, 15904],
   [28, 109],
   [15661, 15904, 46684],
   [91, 15643, 15886],
   [118],
   [15670, 15913],
   [15670, 46693],
   [15913, 47017, 47422],
   [10, 37],
   [15643, 15670],
   [15886, 15913],
   [47017, 47422, 109198],
   [82, 85, 15634, 15637, 15877, 15880],
   [109, 112],
   [15661, 15664, 15904, 15907],
   [15661, 15664, 46684, 46687],
   [15904, 15907, 47008, 47011, 47413, 47416],
   [91, 94],
   [15643, 15646, 15886, 15889],
   [37, 40],
   [15670, 15673],
   [15913, 15916],
   [47017, 47020, 47422, 47425],
   [46693, 46696, 108874, 108877],
   [47017, 47020, 109198, 109201],
   [47422, 47425, 109630, 109633, 110575, 110578],
   [4, 10, 13],
   [15637, 15643, 15646],
   [15880, 15886, 15889],
   [46687, 46693, 46696],
   [47011, 47017, 47020],
   [47416, 47422, 47425],
   [109630, 109633, 110575, 110578, 234040],
   [110578, 234994, 236929],
   [108, 15660, 15903],
   [27, 108],
   [90, 15642, 15885],
   [117],
   [15669, 15912],
   [15669, 46692],
   [15912, 47016, 47421],
   [15642, 15669],
   [15885, 15912],
   [84, 15636, 15879],
   [111],
   [15663, 15906],
   [15663, 46686],
   [15906, 47010, 47415],
   [93],
   [15645, 15888],
   [39],
   [15672],
   [15915],
   [47019, 47424],
   [46695, 108876],
   [47019, 109200],
   [47424, 109632, 110577],
   [46686, 46695],
   [47010, 47019],
   [47415, 47424],
   [85],
   [15637, 15880],
   [31],
   [15664],
   [15907],
   [47011, 47416],
   [13],
   [15646],
   [15889],
   [46696],
   [47020],
   [47425],
   [109633, 110578],
   [108877, 233284],
   [109201, 233608],
   [109633, 234040],
   [36, 37, 39, 90, 117, 118, 120, 15642, 15669, 15670, 15672, 15885, 15912, 15913, 15915],
   [15669, 15670, 15672, 15912, 15913, 15915, 46692, 46693, 46695],
   [36, 90, 117],
   [15642, 15669, 15885, 15912, 46692],
   [90, 91, 93, 117, 118, 120, 15642, 15643, 15645, 15669, 15670, 15672, 15885, 15886, 15888,
    15912, 15913, 15915],
   [36, 37, 39, 90, 91, 93, 117, 118, 120],
   [15642, 15643, 15645, 15669, 15670, 15672, 15885, 15886, 15888, 15912, 15913, 15915, 46692,
    46693, 46695],
   [30, 31, 111, 112, 15663, 15664, 15906, 15907],
   [111, 120, 121, 15663, 15672, 15673, 15906, 15915, 15916],
   [30, 39, 40, 111, 120, 121],
   [15663, 15672, 15673, 15906, 15915, 15916, 46686, 46695, 46696],
   [93, 94, 111, 120, 121],
   [15645, 15646, 15663, 15672, 15673, 15888, 15889, 15906, 15915, 15916],
   [15645, 15646, 15663, 15672, 15673, 46686, 46695, 46696],
   [15888, 15889, 15906, 15915, 15916, 47010, 47019, 47020, 47415, 47424, 47425],
   [46695, 46696, 108876, 108877],
   [47019, 47020, 47424, 47425, 109200, 109201],
   [84, 93],
   [15636, 15645, 15879, 15888],
   [12, 30, 39],
   [15645, 15663, 15672],
   [15888, 15906, 15915],
   [47010, 47019, 47415, 47424, 109200],
   [84, 85, 93, 94, 15636, 15637, 15645, 15646, 15879, 15880, 15888, 15889],
   [111, 112, 120, 121],
   [15663, 15664, 15672, 15673, 15906, 15907, 15915, 15916],
   [15663, 15664, 15672, 15673, 46686, 46687, 46695, 46696],
   [15906, 15907, 15915, 15916, 47010, 47011, 47019, 47020, 47415, 47416, 47424, 47425],
   [12, 13, 30, 31, 39, 40],
   [15645, 15646, 15663, 15664, 15672, 15673],
   [15888, 15889, 15906, 15907, 15915, 15916],
   [47010, 47011, 47019, 47020, 47415, 47416, 47424, 47425, 109200, 109201],
   [28, 109, 15661, 15904],
   [118, 15670, 15913],
   [37, 118],
   [15670, 15913, 46693],
   [91, 118],
   [15643, 15670, 15886, 15913],
   [15643, 15670, 46693],
   [15886, 15913, 47017, 47422],
   [109, 112, 15661, 15664, 15904, 15907],
   [28, 31, 109, 112],
   [15661, 15664, 15904, 15907, 46684, 46687],
   [91, 94, 15643, 15646, 15886, 15889],
   [118, 121],
   [15670, 15673, 15913, 15916],
   [15670, 15673, 46693, 46696],
   [15913, 15916, 47017, 47020, 47422, 47425],
   [10, 13, 37, 40],
   [15643, 15646, 15670, 15673],
   [15886, 15889, 15913, 15916],
   [47017, 47020, 47422, 47425, 109198, 109201],
   [85, 91, 94],
   [15637, 15643, 15646, 15880, 15886, 15889],
   [31, 37, 40],
   [15664, 15670, 15673],
   [15907, 15913, 15916],
   [47011, 47017, 47020, 47416, 47422, 47425],
   [46687, 46693, 46696, 108874, 108877],
   [47011, 47017, 47020, 109198, 109201],
   [47416, 47422, 47425, 109630, 109633, 110575, 110578],
   [109633, 110578, 234040],
   [117, 15669, 15912],
   [36, 117],
   [15669, 15912, 46692],
   [90, 117],
   [15642, 15669, 15885, 15912],
   [111, 15663, 15906],
   [30, 111],
   [15663, 15906, 46686],
   [93, 15645, 15888],
   [120],
   [15672, 15915],
   [15672, 46695],
   [15915, 47019, 47424],
   [12, 39],
   [15645, 15672],
   [15888, 15915],
   [47019, 47424, 109200],
   [30, 39],
   [15663, 15672],
   [15906, 15915],
   [47010, 47019, 47415, 47424],
   [85, 15637, 15880],
   [112],
   [15664, 15907],
   [15664, 46687],
   [15907, 47011, 47416],
   [94],
   [15646, 15889],
   [40],
   [15673],
   [15916],
   [47020, 47425],
   [46696, 108877],
   [47020, 109201],
   [47425, 109633, 110578],
   [4, 13],
   [15637, 15646],
   [15880, 15889],
   [46687, 46696],
   [47011, 47020],
   [47416, 47425],
   [36, 37, 39, 117, 118, 120, 15669, 15670, 15672, 15912, 15913, 15915],
   [36, 90, 117, 15642, 15669, 15885, 15912],
   [36, 37, 39, 90, 91, 93, 117, 118, 120, 15642, 15643, 15645, 15669, 15670, 15672, 15885,
    15886, 15888, 15912, 15913, 15915],
   [30, 39, 40, 111, 120, 121, 15663, 15672, 15673, 15906, 15915, 15916],
   [93, 94, 111, 120, 121, 15645, 15646, 15663, 15672, 15673, 15888, 15889, 15906, 15915,
    15916],
   [30, 39, 40, 93, 94, 111, 120, 121],
   [15645, 15646, 15663, 15672, 15673, 15888, 15889, 15906, 15915, 15916, 46686, 46695,
    46696],
   [12, 13, 39, 40],
   [15645, 15646, 15672, 15673, 46695, 46696],
   [15888, 15889, 15915, 15916, 47019, 47020, 47424, 47425],
   [84, 93, 15636, 15645, 15879, 15888],
   [93, 111, 120],
   [15645, 15663, 15672, 15888, 15906, 15915],
   [15645, 15663, 15672, 46686, 46695],
   [15888, 15906, 15915, 47010, 47019, 47415, 47424],
   [111, 112, 120, 121, 15663, 15664, 15672, 15673, 15906, 15907, 15915, 15916],
   [30, 31, 39, 40, 111, 112, 120, 121],
   [15663, 15664, 15672, 15673, 15906, 15907, 15915, 15916, 46686, 46687, 46695, 46696],
   [93, 94, 111, 112, 120, 121],
   [15645, 15646, 15663, 15664, 15672, 15673, 15888, 15889, 15906, 15907, 15915, 15916],
   [15645, 15646, 15663, 15664, 15672, 15673, 46686, 46687, 46695, 46696],
   [15888, 15889, 15906, 15907, 15915, 15916, 47010, 47011, 47019, 47020, 47415, 47416, 47424,
    47425],
   [37, 118, 15670, 15913],
   [91, 118, 15643, 15670, 15886, 15913],
   [37, 91, 118],
   [15643, 15670, 15886, 15913, 46693],
   [28, 31, 109, 112, 15661, 15664, 15904, 15907],
   [118, 121, 15670, 15673, 15913, 15916],
   [37, 40, 118, 121],
   [15670, 15673, 15913, 15916, 46693, 46696],
   [91, 94, 118, 121],
   [15643, 15646, 15670, 15673, 15886, 15889, 15913, 15916],
   [15643, 15646, 15670, 15673, 46693, 46696],
   [15886, 15889, 15913, 15916, 47017, 47020, 47422, 47425],
   [85, 91, 94, 15637, 15643, 15646, 15880, 15886, 15889],
   [112, 118, 121],
   [15664, 15670, 15673, 15907, 15913, 15916],
   [15664, 15670, 15673, 46687, 46693, 46696],
   [15907, 15913, 15916, 47011, 47017, 47020, 47416, 47422, 47425],
   [10, 13, 31, 37, 40],
   [15643, 15646, 15664, 15670, 15673],
   [15886, 15889, 15907, 15913, 15916],
   [47011, 47017, 47020, 47416, 47422, 47425, 109198, 109201],
   [46687, 46696, 108877],
   [47011, 47020, 109201],
   [47416, 47425, 109633, 110578],
   [36, 117, 15669, 15912],
   [90, 117, 15642, 15669, 15885, 15912],
   [30, 111, 15663, 15906],
   [120, 15672, 15915],
   [39, 120],
   [15672, 15915, 46695],
   [93, 120],
   [15645, 15672, 15888, 15915],
   [15645, 15672, 46695],
   [15888, 15915, 47019, 47424],
   [111, 120],
   [15663, 15672, 15906, 15915],
   [15663, 15672, 46686, 46695],
   [15906, 15915, 47010, 47019, 47415, 47424],
   [112, 15664, 15907],
   [31, 112],
   [15664, 15907, 46687],
   [94, 15646, 15889],
   [121],
   [15673, 15916],
   [15673, 46696],
   [15916, 47020, 47425],
   [13, 40],
   [15646, 15673],
   [15889, 15916],
   [47020, 47425, 109201],
   [85, 94],
   [15637, 15646, 15880, 15889],
   [31, 40],
   [15664, 15673],
   [15907, 15916],
   [47011, 47020, 47416, 47425],
   [30, 39, 40, 93, 94, 111, 120, 121, 15645, 15646, 15663, 15672, 15673, 15888, 15889, 15906,
    15915, 15916],
   [39, 40, 93, 94, 120, 121],
   [15645, 15646, 15672, 15673, 15888, 15889, 15915, 15916, 46695, 46696],
   [15915, 15916, 47019, 47020, 47424, 47425],
   [93, 111, 120, 15645, 15663, 15672, 15888, 15906, 15915],
   [30, 39, 93, 111, 120],
   [15645, 15663, 15672, 15888, 15906, 15915, 46686, 46695],
   [30, 31, 39, 40, 111, 112, 120, 121, 15663, 15664, 15672, 15673, 15906, 15907, 15915,
    15916],
   [93, 94, 111, 112, 120, 121, 15645, 15646, 15663, 15664, 15672, 15673, 15888, 15889, 15906,
    15907, 15915, 15916],
   [30, 31, 39, 40, 93, 94, 111, 112, 120, 121],
   [15645, 15646, 15663, 15664, 15672, 15673, 15888, 15889, 15906, 15907, 15915, 15916, 46686,
    46687, 46695, 46696],
   [37, 91, 118, 15643, 15670, 15886, 15913],
   [37, 40, 118, 121, 15670, 15673, 15913, 15916],
   [91, 94, 118, 121, 15643, 15646, 15670, 15673, 15886, 15889, 15913, 15916],
   [37, 40, 91, 94, 118, 121],
   [15643, 15646, 15670, 15673, 15886, 15889, 15913, 15916, 46693, 46696],
   [112, 118, 121, 15664, 15670, 15673, 15907, 15913, 15916],
   [31, 37, 40, 112, 118, 121],
   [15664, 15670, 15673, 15907, 15913, 15916, 46687, 46693, 46696],
   [91, 94, 112, 118, 121],
   [15643, 15646, 15664, 15670, 15673, 15886, 15889, 15907, 15913, 15916],
   [15643, 15646, 15664, 15670, 15673, 46687, 46693, 46696],
   [15886, 15889, 15907, 15913, 15916, 47011, 47017, 47020, 47416, 47422, 47425],
   [13, 31, 40],
   [15646, 15664, 15673],
   [15889, 15907, 15916],
   [47011, 47020, 47416, 47425, 109201],
   [39, 120, 15672, 15915],
   [93, 120, 15645, 15672, 15888, 15915],
   [39, 93, 120],
   [15645, 15672, 15888, 15915, 46695],
   [111, 120, 15663, 15672, 15906, 15915],
   [30, 39, 111, 120],
   [15663, 15672, 15906, 15915, 46686, 46695],
   [31, 112, 15664, 15907],
   [121, 15673, 15916],
   [40, 121],
   [15673, 15916, 46696],
   [94, 121],
   [15646, 15673, 15889, 15916],
   [15646, 15673, 46696],
   [15889, 15916, 47020, 47425],
   [85, 94, 15637, 15646, 15880, 15889],
   [112, 121],
   [15664, 15673, 15907, 15916],
   [15664, 15673, 46687, 46696],
   [15907, 15916, 47011, 47020, 47416, 47425],
   [39, 40, 93, 94, 120, 121, 15645, 15646, 15672, 15673, 15888, 15889, 15915, 15916],
   [15672, 15673, 15915, 15916, 46695, 46696],
   [30, 39, 93, 111, 120, 15645, 15663, 15672, 15888, 15906, 15915],
   [30, 31, 39, 40, 93, 94, 111, 112, 120, 121, 15645, 15646, 15663, 15664, 15672, 15673,
    15888, 15889, 15906, 15907, 15915, 15916],
   [37, 40, 91, 94, 118, 121, 15643, 15646, 15670, 15673, 15886, 15889, 15913, 15916],
   [31, 37, 40, 112, 118, 121, 15664, 15670, 15673, 15907, 15913, 15916],
   [91, 94, 112, 118, 121, 15643, 15646, 15664, 15670, 15673, 15886, 15889, 15907, 15913,
    15916],
   [31, 37, 40, 91, 94, 112, 118, 121],
   [15643, 15646, 15664, 15670, 15673, 15886, 15889, 15907, 15913, 15916, 46687, 46693,
    46696],
   [94, 112, 121],
   [15646, 15664, 15673, 15889, 15907, 15916],
   [15646, 15664, 15673, 46687, 46696],
   [15889, 15907, 15916, 47011, 47020, 47416, 47425],
   [39, 93, 120, 15645, 15672, 15888, 15915],
   [30, 39, 111, 120, 15663, 15672, 15906, 15915],
   [40, 121, 15673, 15916],
   [94, 121, 15646, 15673, 15889, 15916],
   [40, 94, 121],
   [15646, 15673, 15889, 15916, 46696],
   [112, 121, 15664, 15673, 15907, 15916],
   [31, 40, 112, 121],
   [15664, 15673, 15907, 15916, 46687, 46696],
   [39, 40, 120, 121, 15672, 15673, 15915, 15916],
   [31, 37, 40, 91, 94, 112, 118, 121, 15643, 15646, 15664, 15670, 15673, 15886, 15889, 15907,
    15913, 15916],
   [94, 112, 121, 15646, 15664, 15673, 15889, 15907, 15916],
   [31, 40, 94, 112, 121],
   [15646, 15664, 15673, 15889, 15907, 15916, 46687, 46696],
   [40, 94, 121, 15646, 15673, 15889, 15916],
   [31, 40, 112, 121, 15664, 15673, 15907, 15916],
   [31, 40, 94, 112, 121, 15646, 15664, 15673, 15889, 15907, 15916]]

/-- The tails of the state `s` (none for the dead state 658). -/
def tails (s : ℕ) : List ℕ := if s < 658 then TS.getD s [] else []

/-- The transitions of the 658 live states: the entry `64 * s' + g` says that the letter `g`
leads to the state `s'`; the letters that are not listed lead to the dead state. -/
def TT : List (List ℕ) :=
  [[64, 129, 195, 263, 335, 415, 511],
   [512],
   [576, 641],
   [704, 769, 835],
   [896, 961, 1027, 1095],
   [1152, 1217, 1283, 1351, 1423],
   [1472, 1537, 1603, 1671, 1743, 1823],
   [1856, 1921, 1987, 2055, 2127, 2207, 511],
   [512],
   [2240],
   [2304],
   [2368],
   [2432, 2497],
   [704, 2561],
   [2624],
   [2688, 2753],
   [2816, 2881, 2947],
   [896, 961, 3011],
   [3072],
   [3136, 3201],
   [3264, 3329, 3395],
   [3456, 3521, 3587, 3655],
   [1152, 1217, 1283, 3719],
   [3776],
   [3840, 3905],
   [3968, 4033, 4099],
   [4160, 4225, 4291, 4359],
   [4416, 4481, 4547, 4615, 4687],
   [1472, 1537, 1603, 1671, 1743],
   [4736],
   [4800, 4865],
   [4928, 4993, 5059],
   [5120, 5185, 5251, 5319],
   [5376, 5441, 5507, 5575, 5647],
   [1472, 1537, 1603, 1671, 5711, 1823],
   [2240],
   [5760],
   [2368],
   [5824],
   [5888, 5953],
   [6016, 6081],
   [2624],
   [6144],
   [6208],
   [6272],
   [6336, 6401],
   [2816, 6465, 6531],
   [6592, 6657, 6723],
   [3072],
   [6784],
   [6848],
   [6912],
   [6976, 7041],
   [3264, 7105],
   [7168],
   [7232, 7297],
   [7360, 7425, 7491],
   [3456, 3521, 7555, 7623],
   [7680, 7745, 7811, 7879],
   [3776],
   [7936],
   [8000],
   [8064],
   [8128, 8193],
   [3968, 8257],
   [8320],
   [8384, 8449],
   [8512, 8577, 8643],
   [4160, 4225, 8707],
   [8768],
   [8832, 8897],
   [8960, 9025, 9091],
   [9152, 9217, 9283, 9351],
   [4416, 4481, 4547, 9415, 4687],
   [4736],
   [9472],
   [9536],
   [9600],
   [9664, 9729],
   [4928, 9793],
   [9856],
   [9920, 9985],
   [10048, 10113, 10179],
   [5120, 5185, 10243],
   [10304],
   [10368, 10433],
   [10496, 10561, 10627],
   [10688, 10753, 10819, 10887],
   [5376, 5441, 5507, 10951],
   [11008, 11073, 11139, 11207, 11279],
   [5760],
   [5824],
   [11328],
   [11392, 5953],
   [11456],
   [11520, 6081],
   [6144],
   [11584],
   [6272],
   [11648],
   [11712],
   [11776, 11841],
   [11904, 11969, 6531],
   [12032],
   [12096, 12161],
   [6592, 12225, 6723],
   [6784],
   [12288],
   [6912],
   [12352],
   [12416],
   [12480, 12545],
   [7168],
   [12608],
   [12672],
   [12736],
   [12800, 12865],
   [7360, 12929],
   [12992, 13057, 13123],
   [13184, 13249, 13315, 7623],
   [13376],
   [13440, 13505],
   [13568, 13633, 13699],
   [7680, 7745, 13763, 7879],
   [7936],
   [13824],
   [8064],
   [13888],
   [13952],
   [14016, 14081],
   [8320],
   [14144],
   [14208],
   [14272],
   [14336, 14401],
   [8512, 14465],
   [14528, 14593, 14659],
   [8768],
   [14720],
   [14784],
   [14848],
   [14912, 14977],
   [8960, 15041],
   [15104],
   [15168, 15233],
   [15296, 15361, 15427],
   [9152, 9217, 15491],
   [15552, 15617, 15683, 15751],
   [9472],
   [15808],
   [9600],
   [15872],
   [15936],
   [16000, 5953],
   [9856],
   [16064],
   [16128],
   [16192],
   [16256, 16321],
   [10048, 16385],
   [11904, 16449, 6531],
   [10304],
   [16512],
   [16576],
   [16640],
   [16704, 16769],
   [10496, 16833],
   [16896],
   [16960, 17025],
   [17088, 17153, 17219],
   [10688, 10753, 17283],
   [13184, 13249, 17347, 7623],
   [17408],
   [17472, 17537],
   [17600, 17665, 17731],
   [17792, 17857, 17923, 17991],
   [11008, 11073, 11139, 18055],
   [11328],
   [18112],
   [11456],
   [18176],
   [11584],
   [11648],
   [18240],
   [18304],
   [18368, 18433],
   [18496],
   [18560, 18625],
   [12032],
   [18688],
   [18752],
   [18816, 18881],
   [12288],
   [12352],
   [18944],
   [19008],
   [19072, 12545],
   [12608],
   [19136],
   [12736],
   [19200],
   [19264],
   [19328, 19393],
   [19456],
   [19520, 19585],
   [12992, 19649, 19715],
   [19776],
   [19840, 19905],
   [19968, 20033, 20099],
   [13376],
   [20160],
   [20224],
   [20288],
   [20352, 20417],
   [13568, 20481],
   [20544, 20609, 20675],
   [13824],
   [13888],
   [20736],
   [20800],
   [20864, 14081],
   [14144],
   [20928],
   [14272],
   [20992],
   [21056],
   [21120, 21185],
   [21248],
   [21312, 21377],
   [14528, 21441, 14659],
   [14720],
   [21504],
   [14848],
   [21568],
   [21632],
   [21696, 21761],
   [15104],
   [21824],
   [21888],
   [21952],
   [22016, 22081],
   [15296, 22145],
   [22208, 22273, 22339],
   [22400],
   [22464, 22529],
   [22592, 22657, 22723],
   [15552, 15617, 22787, 22855],
   [15808],
   [15872],
   [22912],
   [22976],
   [16064],
   [23040],
   [16192],
   [23104],
   [23168],
   [23232, 23297],
   [23360, 23425],
   [16512],
   [23488],
   [16640],
   [23552],
   [23616],
   [23680, 23745],
   [16896],
   [23808],
   [23872],
   [23936],
   [24000, 24065],
   [17088, 24129],
   [24192, 24257, 24323],
   [24384, 24449, 24515],
   [17408],
   [24576],
   [24640],
   [24704],
   [24768, 24833],
   [17600, 24897],
   [24960],
   [25024, 25089],
   [25152, 25217, 25283],
   [17792, 17857, 25347],
   [25408, 25473, 25539, 22855],
   [18112],
   [18176],
   [18240],
   [18304],
   [25600],
   [25664, 18433],
   [18496],
   [25728],
   [25792, 23297],
   [18688],
   [25856],
   [25920],
   [25984, 18433],
   [18944],
   [19008],
   [26048],
   [19136],
   [19200],
   [26112],
   [26176],
   [26240, 19393],
   [19456],
   [26304],
   [26368],
   [26432, 26497],
   [26560, 26625, 19715],
   [19776],
   [26688],
   [26752],
   [26816],
   [26880, 26945],
   [19968, 27009, 24323],
   [20160],
   [27072],
   [20288],
   [27136],
   [27200],
   [27264, 27329],
   [27392],
   [27456, 27521],
   [20544, 27585, 19715],
   [20736],
   [20800],
   [27648],
   [20928],
   [20992],
   [27712],
   [27776],
   [27840, 21185],
   [21248],
   [27904],
   [27968],
   [28032, 28097],
   [21504],
   [21568],
   [28160],
   [28224],
   [28288, 21761],
   [21824],
   [28352],
   [21952],
   [28416],
   [28480],
   [28544, 28609],
   [28672],
   [28736, 28801],
   [22208, 28865, 22339],
   [22400],
   [28928],
   [28992],
   [29056],
   [29120, 29185],
   [22592, 29249],
   [29312, 29377, 29443],
   [25408, 25473, 29507, 22855],
   [22912],
   [22976],
   [23040],
   [23104],
   [29568],
   [29632],
   [29696, 23297],
   [29760],
   [29824],
   [23488],
   [23552],
   [29888],
   [29952],
   [30016, 23745],
   [23808],
   [30080],
   [23936],
   [30144],
   [30208],
   [30272, 30337],
   [30400],
   [30464, 30529],
   [24192, 30593, 24323],
   [30656],
   [30720, 30785],
   [24384, 30849],
   [24576],
   [30912],
   [24704],
   [30976],
   [31040],
   [31104, 31169],
   [24960],
   [31232],
   [31296],
   [31360],
   [31424, 31489],
   [25152, 31553],
   [31616, 31681, 31747],
   [31808],
   [31872, 31937],
   [32000, 32065, 32131],
   [25600],
   [32192],
   [25728],
   [32256],
   [25856],
   [25920],
   [32320],
   [26048],
   [26112],
   [26176],
   [32384],
   [26304],
   [32448],
   [32512],
   [32576, 19393],
   [32640],
   [32704, 32769],
   [26688],
   [32832],
   [26816],
   [32896],
   [32960],
   [33024, 33089],
   [27072],
   [27136],
   [33152],
   [33216],
   [33280, 27329],
   [27392],
   [33344],
   [33408],
   [33472, 33537],
   [27648],
   [27712],
   [27776],
   [33600],
   [27904],
   [33664],
   [33728],
   [33792, 21185],
   [28160],
   [28224],
   [33856],
   [28352],
   [28416],
   [33920],
   [33984],
   [34048, 28609],
   [28672],
   [34112],
   [34176],
   [34240, 34305],
   [28928],
   [34368],
   [29056],
   [34432],
   [34496],
   [34560, 34625],
   [34688],
   [34752, 34817],
   [29312, 34881, 22339],
   [34944, 35009, 35075],
   [29568],
   [29632],
   [35136],
   [29760],
   [35200],
   [29888],
   [29952],
   [35264],
   [30080],
   [30144],
   [35328],
   [35392],
   [35456, 30337],
   [30400],
   [35520],
   [35584],
   [35648, 35713],
   [30656],
   [35776],
   [35840],
   [35904, 35969],
   [30912],
   [30976],
   [36032],
   [36096],
   [36160, 31169],
   [31232],
   [36224],
   [31360],
   [36288],
   [36352],
   [36416, 36481],
   [36544],
   [36608, 36673],
   [31616, 36737, 31747],
   [31808],
   [36800],
   [36864],
   [36928],
   [36992, 37057],
   [32000, 37121],
   [32192],
   [32256],
   [32320],
   [32384],
   [32448],
   [32512],
   [37184],
   [32640],
   [37248],
   [37312, 37377],
   [32832],
   [32896],
   [37440],
   [37504],
   [37568, 35969],
   [33152],
   [33216],
   [37632],
   [33344],
   [37696],
   [37760],
   [37824, 27329],
   [33600],
   [33664],
   [33728],
   [37888],
   [33856],
   [33920],
   [33984],
   [37952],
   [34112],
   [38016],
   [38080],
   [38144, 28609],
   [34368],
   [34432],
   [38208],
   [38272],
   [38336, 34625],
   [34688],
   [38400],
   [38464],
   [38528, 38593],
   [38656],
   [38720, 38785],
   [34944, 38849, 31747],
   [35136],
   [35200],
   [35264],
   [35328],
   [35392],
   [38912],
   [35520],
   [38976],
   [39040],
   [39104, 30337],
   [35776],
   [39168],
   [39232],
   [39296, 35969],
   [36032],
   [36096],
   [39360],
   [36224],
   [36288],
   [39424],
   [39488],
   [39552, 36481],
   [36544],
   [39616],
   [39680],
   [39744, 39809],
   [36800],
   [39872],
   [36928],
   [39936],
   [40000],
   [40064, 40129],
   [37184],
   [37248],
   [40192],
   [40256, 37377],
   [37440],
   [37504],
   [40320],
   [37632],
   [37696],
   [37760],
   [40384],
   [37888],
   [37952],
   [38016],
   [38080],
   [40448],
   [38208],
   [38272],
   [40512],
   [38400],
   [40576],
   [40640],
   [40704, 34625],
   [38656],
   [40768],
   [40832],
   [40896, 40961],
   [38912],
   [38976],
   [39040],
   [41024],
   [39168],
   [39232],
   [41088],
   [39360],
   [39424],
   [39488],
   [41152],
   [39616],
   [41216],
   [41280],
   [41344, 36481],
   [39872],
   [39936],
   [41408],
   [41472],
   [41536, 40129],
   [40192],
   [41600],
   [40320],
   [40384],
   [40448],
   [40512],
   [40576],
   [40640],
   [41664],
   [40768],
   [41728],
   [41792],
   [41856, 40129],
   [41024],
   [41088],
   [41152],
   [41216],
   [41280],
   [41920],
   [41408],
   [41472],
   [41984],
   [41600],
   [41664],
   [41728],
   [41792],
   [42048],
   [41920],
   [41984],
   [42048]]

/-- The target of a transition entry (658 if there is none). -/
def tgt (o : Option ℕ) : ℕ :=
  match o with
  | some e => min (e / 64) 658
  | none => 658

theorem tgt_le (o : Option ℕ) : tgt o ≤ 658 := by
  cases o with
  | none => exact le_rfl
  | some e => exact Nat.min_le_right _ _

/-- The transition of the automaton (658 is the dead state). -/
def tau (s g : ℕ) : ℕ :=
  if s < 658 ∧ g < 64 then tgt ((TT.getD s []).find? (fun e => e % 64 == g)) else 658

/-- The automaton read on the word `β` of columns of the array of minima. -/
def run : (m : ℕ) → (Fin m → Col) → ℕ
  | 0, _ => 0
  | m + 1, β => tau (run m (Fin.init β)) (rc (β (Fin.last m)))

theorem run_snoc {m : ℕ} (β : Fin m → Col) (γ : Col) :
    run (m + 1) (Fin.snoc β γ) = tau (run m β) (rc γ) := by
  show tau (run m (Fin.init (Fin.snoc β γ : Fin (m + 1) → Col)))
    (rc ((Fin.snoc β γ : Fin (m + 1) → Col) (Fin.last m))) = _
  rw [Fin.init_snoc, Fin.snoc_last]

theorem chk_init_a : ∀ r < 64, okf (fstep 0 r) → tc 63 r (fstep 0 r) ∈ tails 0 := by
  decide +kernel

theorem chk_init_b : ∀ t ∈ tails 0,
    t / 15552 = 63 ∧ okf (fstep 0 (t / 243 % 64)) ∧ t % 243 = fstep 0 (t / 243 % 64) := by
  decide +kernel

/-- Forward step of the automaton at the state `s`. -/
def Pfwd (s : ℕ) : Prop :=
  ∀ t ∈ tails s, ∀ x < 64, x ≤ t / 243 % 64 → oks (t % 243) x →
    tc (t / 243 % 64) x (fstep (t % 243) x) ∈
      tails (tau s (gm (t / 15552) (t / 243 % 64) x))

instance (s : ℕ) : Decidable (Pfwd s) := by
  unfold Pfwd
  infer_instance

/-- Backward step of the automaton at the state `s`. -/
def Pbwd (s : ℕ) : Prop :=
  ∀ g < 64, ∀ u ∈ tails (tau s g), ∃ t ∈ tails s,
    u = tc (t / 243 % 64) (u / 243 % 64) (fstep (t % 243) (u / 243 % 64)) ∧
      u / 243 % 64 ≤ t / 243 % 64 ∧ oks (t % 243) (u / 243 % 64) ∧
      gm (t / 15552) (t / 243 % 64) (u / 243 % 64) = g

instance (s : ℕ) : Decidable (Pbwd s) := by
  unfold Pbwd
  infer_instance

-- The blocks are stated as definitions on purpose: definitions are checked one after the
-- other, so the kernel holds one of these computations in memory at a time.
noncomputable def chk_fwd_0 : PLift (∀ i < 47, Pfwd (47 * 0 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_1 : PLift (∀ i < 47, Pfwd (47 * 1 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_2 : PLift (∀ i < 47, Pfwd (47 * 2 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_3 : PLift (∀ i < 47, Pfwd (47 * 3 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_4 : PLift (∀ i < 47, Pfwd (47 * 4 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_5 : PLift (∀ i < 47, Pfwd (47 * 5 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_6 : PLift (∀ i < 47, Pfwd (47 * 6 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_7 : PLift (∀ i < 47, Pfwd (47 * 7 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_8 : PLift (∀ i < 47, Pfwd (47 * 8 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_9 : PLift (∀ i < 47, Pfwd (47 * 9 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_10 : PLift (∀ i < 47, Pfwd (47 * 10 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_11 : PLift (∀ i < 47, Pfwd (47 * 11 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_12 : PLift (∀ i < 47, Pfwd (47 * 12 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_fwd_13 : PLift (∀ i < 47, Pfwd (47 * 13 + i)) :=
  ⟨by decide +kernel⟩

theorem chk_fwd : ∀ s < 658, Pfwd s := by
  refine by_chunks Pfwd ?_
  intro k hk
  interval_cases k
  · exact chk_fwd_0.down
  · exact chk_fwd_1.down
  · exact chk_fwd_2.down
  · exact chk_fwd_3.down
  · exact chk_fwd_4.down
  · exact chk_fwd_5.down
  · exact chk_fwd_6.down
  · exact chk_fwd_7.down
  · exact chk_fwd_8.down
  · exact chk_fwd_9.down
  · exact chk_fwd_10.down
  · exact chk_fwd_11.down
  · exact chk_fwd_12.down
  · exact chk_fwd_13.down

-- The blocks are stated as definitions on purpose: definitions are checked one after the
-- other, so the kernel holds one of these computations in memory at a time.
noncomputable def chk_bwd_0 : PLift (∀ i < 47, Pbwd (47 * 0 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_1 : PLift (∀ i < 47, Pbwd (47 * 1 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_2 : PLift (∀ i < 47, Pbwd (47 * 2 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_3 : PLift (∀ i < 47, Pbwd (47 * 3 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_4 : PLift (∀ i < 47, Pbwd (47 * 4 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_5 : PLift (∀ i < 47, Pbwd (47 * 5 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_6 : PLift (∀ i < 47, Pbwd (47 * 6 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_7 : PLift (∀ i < 47, Pbwd (47 * 7 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_8 : PLift (∀ i < 47, Pbwd (47 * 8 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_9 : PLift (∀ i < 47, Pbwd (47 * 9 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_10 : PLift (∀ i < 47, Pbwd (47 * 10 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_11 : PLift (∀ i < 47, Pbwd (47 * 11 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_12 : PLift (∀ i < 47, Pbwd (47 * 12 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_bwd_13 : PLift (∀ i < 47, Pbwd (47 * 13 + i)) :=
  ⟨by decide +kernel⟩

theorem chk_bwd : ∀ s < 658, Pbwd s := by
  refine by_chunks Pbwd ?_
  intro k hk
  interval_cases k
  · exact chk_bwd_0.down
  · exact chk_bwd_1.down
  · exact chk_bwd_2.down
  · exact chk_bwd_3.down
  · exact chk_bwd_4.down
  · exact chk_bwd_5.down
  · exact chk_bwd_6.down
  · exact chk_bwd_7.down
  · exact chk_bwd_8.down
  · exact chk_bwd_9.down
  · exact chk_bwd_10.down
  · exact chk_bwd_11.down
  · exact chk_bwd_12.down
  · exact chk_bwd_13.down

theorem lt_of_mem {s t : ℕ} (h : t ∈ tails s) : s < 658 := by
  by_contra hs
  unfold tails at h
  rw [if_neg hs] at h
  exact absurd h List.not_mem_nil

theorem sound : ∀ (m : ℕ) (A : Fin (m + 1) → Col), SortedT A → tl A ∈ tails (run m (P A)) := by
  intro m
  induction m with
  | zero =>
    intro A hA
    rw [sorted_one, cs_one] at hA
    rw [tl_one]
    exact chk_init_a (rc (A 0)) (rc_lt _) hA
  | succ m ih =>
    intro A hA
    obtain ⟨A0, x, rfl⟩ : ∃ (A0 : Fin (m + 1) → Col) (x : Col), A = Fin.snoc A0 x :=
      ⟨Fin.init A, A (Fin.last _), (Fin.snoc_init_self A).symm⟩
    rw [sorted_snoc] at hA
    obtain ⟨hA0, hle, hf⟩ := hA
    have ih' := ih A0 hA0
    rw [P_snoc, run_snoc, tl_snoc, rc_G]
    have key := chk_fwd _ (lt_of_mem ih') (tl A0) ih' (rc x) (rc_lt x)
    obtain ⟨d1, d2, d3⟩ := tc_dec (rc (prv A0 (Fin.last m))) (rc (A0 (Fin.last m))) (cs A0)
      (rc_lt _) (cs_lt A0)
    unfold tl at key
    rw [d1, d2, d3] at key
    exact key hle ((chk_oks _ (cs_lt A0) _ (rc_lt x)).mp hf)

theorem complete : ∀ (m : ℕ) (β : Fin m → Col) (t : ℕ), t ∈ tails (run m β) →
    ∃ A : Fin (m + 1) → Col, SortedT A ∧ P A = β ∧ tl A = t := by
  intro m
  induction m with
  | zero =>
    intro β t ht
    obtain ⟨h1, h2, h3⟩ := chk_init_b t ht
    have hr : t / 243 % 64 < 64 := Nat.mod_lt _ (by norm_num)
    refine ⟨fun _ => rowOf (t / 243 % 64), ?_, ?_, ?_⟩
    · rw [sorted_one, cs_one, rc_rowOf _ hr]
      exact h2
    · funext i
      exact Fin.elim0 i
    · rw [tl_one, rc_rowOf _ hr]
      unfold tc
      omega
  | succ m ih =>
    intro β u hu
    obtain ⟨β0, γ, rfl⟩ : ∃ (β0 : Fin m → Col) (γ : Col), β = Fin.snoc β0 γ :=
      ⟨Fin.init β, β (Fin.last _), (Fin.snoc_init_self β).symm⟩
    rw [run_snoc] at hu
    have hs : run m β0 < 658 := by
      by_contra h
      have : tau (run m β0) (rc γ) = 658 := by
        unfold tau
        rw [if_neg (by omega)]
      rw [this] at hu
      exact absurd (lt_of_mem hu) (lt_irrefl _)
    obtain ⟨t, ht, c4, c1, c2, c3⟩ := chk_bwd _ hs (rc γ) (rc_lt γ) u hu
    obtain ⟨A0, hA0, hP, htl⟩ := ih β0 t ht
    obtain ⟨d1, d2, d3⟩ := tc_dec (rc (prv A0 (Fin.last m))) (rc (A0 (Fin.last m))) (cs A0)
      (rc_lt _) (cs_lt A0)
    unfold tl at htl
    rw [htl] at d1 d2 d3
    have hx : u / 243 % 64 < 64 := Nat.mod_lt _ (by norm_num)
    refine ⟨Fin.snoc A0 (rowOf (u / 243 % 64)), ?_, ?_, ?_⟩
    · rw [sorted_snoc, rc_rowOf _ hx]
      refine ⟨hA0, ?_, ?_⟩
      · rw [← d2]
        exact c1
      · rw [← d3]
        exact (chk_oks _ (Nat.mod_lt _ (by norm_num)) _ hx).mpr c2
    · rw [P_snoc, hP]
      congr 1
      apply rc_inj
      rw [rc_G, rc_rowOf _ hx, ← d1, ← d2]
      exact c3
    · rw [tl_snoc, rc_rowOf _ hx, ← d2, ← d3]
      exact c4.symm

/-- The last letter of the array of minima for the tail `t`. -/
def lastL (t : ℕ) : ℕ := gm (t / 15552) (t / 243 % 64) 63

/-- The letter `g` (a column code) can end a word that leads to the state `s`. -/
def finOK (s g : ℕ) : Prop := ∃ t ∈ tails s, lastL t = g

instance (s g : ℕ) : Decidable (finOK s g) := by
  unfold finOK
  infer_instance

theorem mem_image_iff (m : ℕ) (B : Fin (m + 1) → Col) :
    (∃ A : Fin (m + 1) → Col, SortedT A ∧ M A = B) ↔
      finOK (run m (Fin.init B)) (rc (B (Fin.last m))) := by
  constructor
  · rintro ⟨A, hA', rfl⟩
    refine ⟨tl A, sound m A hA', ?_⟩
    obtain ⟨d1, d2, d3⟩ := tc_dec (rc (prv A (Fin.last m))) (rc (A (Fin.last m))) (cs A)
      (rc_lt _) (cs_lt A)
    unfold lastL tl
    rw [d1, d2]
    show gm _ _ 63 = rc (M A (Fin.last m))
    rw [M_last, rc_G, rc_topR]
  · rintro ⟨t, ht, hg⟩
    obtain ⟨A, hA, hP, htl⟩ := complete m (Fin.init B) t ht
    refine ⟨A, hA, ?_⟩
    obtain ⟨d1, d2, d3⟩ := tc_dec (rc (prv A (Fin.last m))) (rc (A (Fin.last m))) (cs A)
      (rc_lt _) (cs_lt A)
    unfold tl at htl
    rw [htl] at d1 d2 d3
    rw [← Fin.snoc_init_self (M A), ← Fin.snoc_init_self B]
    congr 1
    apply rc_inj
    rw [M_last, rc_G, rc_topR, ← d1, ← d2]
    exact hg

/-! ### Counting -/

theorem a_eq_sum (n : ℕ)
    [DecidablePred fun B : Fin n → Col => ∃ A : Fin n → Col, SortedT A ∧ M A = B] :
    a n = ∑ B : Fin n → Col, if (∃ A : Fin n → Col, SortedT A ∧ M A = B) then 1 else 0 := by
  classical
  have key : ∀ B : Fin 6 → Fin n → Fin 2,
      (∃ A : Fin 6 → Fin n → Fin 2, Sorted A ∧ nbhdMin A = B) ↔
        ∃ A : Fin n → Col, SortedT A ∧
          M A = (Equiv.piComm (fun (_ : Fin 6) (_ : Fin n) => Fin 2)) B := by
    intro B
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨fun j i => A i j, ⟨hA.2, hA.1⟩, rfl⟩
    · rintro ⟨A, hA, hB⟩
      refine ⟨fun i j => A j i, ⟨hA.2, hA.1⟩, ?_⟩
      funext i j
      exact congrFun (congrFun hB j) i
  have e : {B : Fin 6 → Fin n → Fin 2 //
      ∃ A : Fin 6 → Fin n → Fin 2, Sorted A ∧ nbhdMin A = B} ≃
      {B : Fin n → Col // ∃ A : Fin n → Col, SortedT A ∧ M A = B} :=
    Equiv.subtypeEquiv (Equiv.piComm (fun (_ : Fin 6) (_ : Fin n) => Fin 2)) key
  unfold a
  rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter]

theorem sum_snoc (m : ℕ) (F : (Fin m → Col) → Col → ℕ) :
    ∑ B : Fin (m + 1) → Col, F (Fin.init B) (B (Fin.last m)) =
      ∑ β : Fin m → Col, ∑ γ : Col, F β γ := by
  calc ∑ B : Fin (m + 1) → Col, F (Fin.init B) (B (Fin.last m))
      = ∑ p : Col × (Fin m → Col), F p.2 p.1 :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ => Col)) (fun p => F p.2 p.1) _
          (fun p => by
            rw [show (Fin.snocEquiv (fun _ => Col)) p = Fin.snoc p.2 p.1 from rfl,
              Fin.init_snoc, Fin.snoc_last])).symm
    _ = ∑ γ : Col, ∑ β : Fin m → Col, F β γ := Fintype.sum_prod_type' (fun γ β => F β γ)
    _ = ∑ β : Fin m → Col, ∑ γ : Col, F β γ := Finset.sum_comm

theorem sum_row (F : ℕ → ℕ) : ∑ γ : Col, F (rc γ) = ∑ c ∈ range 64, F c :=
  Finset.sum_nbij' rc rowOf (fun γ _ => Finset.mem_range.mpr (rc_lt γ))
    (fun _ _ => Finset.mem_univ _) (fun γ _ => rowOf_rc γ)
    (fun c hc => rc_rowOf c (Finset.mem_range.mp hc)) (fun _ _ => rfl)

theorem sum_fiber {X : Type*} [Fintype X] (r : X → ℕ) (hr : ∀ x, r x < 26) (h : ℕ → ℕ) :
    ∑ x, h (r x) = ∑ s ∈ range 26, (∑ x, if r x = s then 1 else 0) * h s := by
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (hr x))]

theorem tau_lt (s g : ℕ) : tau s g < 659 := by
  unfold tau
  split_ifs with h
  · exact lt_of_le_of_lt (tgt_le _) (by norm_num)
  · norm_num

theorem run_lt : ∀ (m : ℕ) (β : Fin m → Col), run m β < 659
  | 0, _ => by
    show 0 < 659
    norm_num
  | _ + 1, _ => tau_lt _ _

theorem tau_dead (g : ℕ) : tau 658 g = 658 := by
  unfold tau
  rw [if_neg (by omega)]

/-- The classes of the 658 live states. -/
def CL : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 1, 1, 1, 1, 8, 9, 1, 10, 11, 12, 1, 10, 13, 14, 15, 1, 10, 13, 16,
    17, 18, 1, 10, 13, 16, 19, 20, 1, 1, 1, 1, 21, 8, 1, 1, 1, 1, 10, 22, 11, 1, 1, 1, 1, 10,
    9, 1, 10, 13, 23, 14, 1, 1, 1, 1, 10, 9, 1, 10, 13, 12, 1, 10, 13, 16, 24, 1, 1, 1, 1, 10,
    9, 1, 10, 13, 12, 1, 10, 13, 16, 15, 19, 1, 1, 1, 21, 1, 21, 1, 1, 1, 1, 1, 8, 22, 1, 10,
    22, 1, 1, 1, 1, 1, 8, 1, 1, 1, 1, 10, 9, 11, 23, 1, 10, 13, 23, 1, 1, 1, 1, 1, 8, 1, 1, 1,
    1, 10, 9, 11, 1, 1, 1, 1, 10, 9, 1, 10, 13, 12, 14, 1, 1, 1, 1, 1, 8, 1, 1, 1, 1, 10, 9,
    11, 1, 1, 1, 1, 10, 9, 1, 10, 13, 12, 14, 1, 10, 13, 16, 15, 1, 1, 1, 1, 1, 1, 1, 1, 21, 1,
    8, 1, 1, 1, 8, 1, 1, 1, 1, 21, 1, 1, 1, 1, 1, 8, 1, 10, 22, 1, 10, 11, 1, 1, 1, 1, 10, 9,
    11, 1, 1, 1, 1, 21, 1, 1, 1, 1, 1, 8, 1, 10, 22, 1, 1, 1, 1, 1, 8, 1, 1, 1, 1, 10, 9, 11,
    1, 10, 13, 23, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 10, 1, 1, 1, 1, 1, 8, 1, 1, 1, 1, 10, 9, 11,
    13, 1, 1, 1, 1, 10, 9, 1, 10, 13, 12, 14, 1, 1, 1, 1, 1, 21, 1, 1, 21, 1, 1, 1, 21, 1, 1,
    1, 1, 1, 1, 1, 21, 1, 1, 1, 8, 22, 1, 1, 1, 1, 10, 22, 1, 1, 1, 1, 1, 8, 1, 10, 22, 1, 1,
    1, 1, 1, 1, 1, 21, 1, 1, 1, 8, 1, 1, 1, 1, 21, 1, 1, 1, 1, 1, 8, 1, 10, 22, 1, 1, 1, 1, 10,
    9, 11, 23, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 1, 1, 8, 1, 10, 22, 1, 10,
    9, 1, 1, 1, 1, 1, 8, 1, 1, 1, 1, 10, 9, 11, 1, 10, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 21, 1, 8, 1, 1, 1, 1, 1, 8, 1, 1, 1, 1, 21, 1, 1, 1, 8, 1, 1, 1, 1, 1, 1, 1, 21, 1,
    1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 8, 1, 1, 1, 1, 1, 8, 1, 10, 22, 11, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 21, 1, 1, 1, 8, 1, 1, 1, 8, 1, 1, 1, 1, 21, 1, 1, 1, 1, 1, 8, 1, 10, 22, 1, 1,
    1, 1, 10, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 1, 21, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 1, 21, 1, 1, 1, 8, 1, 10, 22, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 21, 1, 1, 1, 21, 1, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 8, 1, 1, 1, 1, 1, 8, 1, 1, 1, 21, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 8, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 1, 21, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The class of the state `s` (25 for the dead state). -/
def cls (s : ℕ) : ℕ := if s < 658 then CL.getD s 25 else 25

/-- The number of possible last columns for the states of each class. -/
def WC : List ℕ :=
  [7, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]

/-- The number of letters that can end a word leading to a state of the class `c`. -/
def wc (c : ℕ) : ℕ := if c < 25 then WC.getD c 0 else 0

/-- For each class, the sorted list of the classes reached by the 64 letters from a state of
that class (25 stands for the dead state). -/
def padRow (l : List ℕ) : List ℕ := l ++ List.replicate (64 - l.length) 25

def CLR : List (List ℕ) :=
  [padRow [1, 2, 3, 4, 5, 6, 7],
   padRow [1],
   padRow [1, 1],
   padRow [1, 8, 9],
   padRow [1, 10, 11, 12],
   padRow [1, 10, 13, 14, 15],
   padRow [1, 10, 13, 16, 17, 18],
   padRow [1, 7, 10, 13, 16, 19, 20],
   padRow [1, 21],
   padRow [1, 8],
   padRow [1, 1],
   padRow [1, 10, 22],
   padRow [1, 10, 11],
   padRow [1, 9, 10],
   padRow [1, 10, 13, 23],
   padRow [1, 10, 13, 14],
   padRow [1, 10, 12, 13],
   padRow [1, 10, 13, 16, 24],
   padRow [1, 10, 13, 16, 17],
   padRow [1, 10, 13, 15, 16],
   padRow [1, 10, 13, 16, 18, 19],
   padRow [1, 21],
   padRow [1, 8, 22],
   padRow [1, 10, 11, 23],
   padRow [1, 10, 13, 14, 24]]def cc (c c' : ℕ) : ℕ := if c < 25 then (CLR.getD c []).count c' else 0

/-- The number of letters that can end a word leading to the state `s`. -/
def w (s : ℕ) : ℕ := ∑ c ∈ range 64, if finOK s c then 1 else 0

theorem chk_cls : ∀ s < 658, CL.getD s 25 < 25 := by
  decide +kernel

/-- The number of last letters at the state `s` is the number of its class. -/
def Pw (s : ℕ) : Prop := ((tails s).map lastL).dedup.length = wc (cls s)

instance (s : ℕ) : Decidable (Pw s) := by
  unfold Pw
  infer_instance

/-- The classes reached from the state `s` are those of its class. -/
def Pcc (s : ℕ) : Prop :=
  ((List.range 64).map (fun c => cls (tau s c))).insertionSort (· ≤ ·) = CLR.getD (cls s) []

instance (s : ℕ) : Decidable (Pcc s) := by
  unfold Pcc
  infer_instance

-- The blocks are stated as definitions on purpose: definitions are checked one after the
-- other, so the kernel holds one of these computations in memory at a time.
noncomputable def chk_w_0 : PLift (∀ i < 47, Pw (47 * 0 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_1 : PLift (∀ i < 47, Pw (47 * 1 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_2 : PLift (∀ i < 47, Pw (47 * 2 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_3 : PLift (∀ i < 47, Pw (47 * 3 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_4 : PLift (∀ i < 47, Pw (47 * 4 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_5 : PLift (∀ i < 47, Pw (47 * 5 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_6 : PLift (∀ i < 47, Pw (47 * 6 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_7 : PLift (∀ i < 47, Pw (47 * 7 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_8 : PLift (∀ i < 47, Pw (47 * 8 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_9 : PLift (∀ i < 47, Pw (47 * 9 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_10 : PLift (∀ i < 47, Pw (47 * 10 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_11 : PLift (∀ i < 47, Pw (47 * 11 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_12 : PLift (∀ i < 47, Pw (47 * 12 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_w_13 : PLift (∀ i < 47, Pw (47 * 13 + i)) :=
  ⟨by decide +kernel⟩

theorem chk_w : ∀ s < 658, Pw s := by
  refine by_chunks Pw ?_
  intro k hk
  interval_cases k
  · exact chk_w_0.down
  · exact chk_w_1.down
  · exact chk_w_2.down
  · exact chk_w_3.down
  · exact chk_w_4.down
  · exact chk_w_5.down
  · exact chk_w_6.down
  · exact chk_w_7.down
  · exact chk_w_8.down
  · exact chk_w_9.down
  · exact chk_w_10.down
  · exact chk_w_11.down
  · exact chk_w_12.down
  · exact chk_w_13.down

-- The blocks are stated as definitions on purpose: definitions are checked one after the
-- other, so the kernel holds one of these computations in memory at a time.
noncomputable def chk_cc_0 : PLift (∀ i < 47, Pcc (47 * 0 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_1 : PLift (∀ i < 47, Pcc (47 * 1 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_2 : PLift (∀ i < 47, Pcc (47 * 2 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_3 : PLift (∀ i < 47, Pcc (47 * 3 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_4 : PLift (∀ i < 47, Pcc (47 * 4 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_5 : PLift (∀ i < 47, Pcc (47 * 5 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_6 : PLift (∀ i < 47, Pcc (47 * 6 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_7 : PLift (∀ i < 47, Pcc (47 * 7 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_8 : PLift (∀ i < 47, Pcc (47 * 8 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_9 : PLift (∀ i < 47, Pcc (47 * 9 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_10 : PLift (∀ i < 47, Pcc (47 * 10 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_11 : PLift (∀ i < 47, Pcc (47 * 11 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_12 : PLift (∀ i < 47, Pcc (47 * 12 + i)) :=
  ⟨by decide +kernel⟩

noncomputable def chk_cc_13 : PLift (∀ i < 47, Pcc (47 * 13 + i)) :=
  ⟨by decide +kernel⟩

theorem chk_cc : ∀ s < 658, Pcc s := by
  refine by_chunks Pcc ?_
  intro k hk
  interval_cases k
  · exact chk_cc_0.down
  · exact chk_cc_1.down
  · exact chk_cc_2.down
  · exact chk_cc_3.down
  · exact chk_cc_4.down
  · exact chk_cc_5.down
  · exact chk_cc_6.down
  · exact chk_cc_7.down
  · exact chk_cc_8.down
  · exact chk_cc_9.down
  · exact chk_cc_10.down
  · exact chk_cc_11.down
  · exact chk_cc_12.down
  · exact chk_cc_13.down

theorem w_eq (s : ℕ) : w s = ((tails s).map lastL).dedup.length := by
  classical
  have hset : (range 64).filter (fun c => finOK s c) = ((tails s).map lastL).toFinset := by
    ext c
    rw [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨-, t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨gm_lt _ _ _, t, ht, rfl⟩
  unfold w
  rw [← Finset.card_filter, hset, List.card_toFinset]

theorem sum_count (f : ℕ → ℕ) (c' : ℕ) (n : ℕ) :
    (∑ c ∈ range n, if f c = c' then 1 else 0) = ((List.range n).map f).count c' := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.count_append]
    simp [List.count_cons]

theorem cls_lt' (s : ℕ) (h : s < 658) : cls s < 25 := by
  unfold cls
  rw [if_pos h]
  exact chk_cls s h

theorem cls_lt (s : ℕ) : cls s < 26 := by
  unfold cls
  split_ifs with h
  · exact lt_trans (chk_cls s h) (by norm_num)
  · norm_num

theorem cls_dead : cls 658 = 25 := by
  unfold cls
  rw [if_neg (lt_irrefl _)]

theorem cls_zero : cls 0 = 0 := by
  decide +kernel

theorem wc_dead : wc 25 = 0 := by
  unfold wc
  rw [if_neg (lt_irrefl _)]

theorem cc_dead (c' : ℕ) : cc 25 c' = 0 := by
  unfold cc
  rw [if_neg (lt_irrefl _)]

theorem w_dead : w 658 = 0 := by
  unfold w
  refine Finset.sum_eq_zero fun c _ => if_neg ?_
  rintro ⟨t, ht, -⟩
  exact absurd (lt_of_mem ht) (lt_irrefl _)

theorem w_cls (s : ℕ) (hs : s < 659) : w s = wc (cls s) := by
  by_cases h : s < 658
  · rw [w_eq]
    exact chk_w s h
  · obtain rfl : s = 658 := by omega
    rw [w_dead, cls_dead, wc_dead]

theorem cnt_cls (s : ℕ) (hs : s < 659) (c' : ℕ) (hc' : c' < 25) :
    (∑ c ∈ range 64, if cls (tau s c) = c' then 1 else 0) = cc (cls s) c' := by
  by_cases h : s < 658
  · have h1 := sum_count (fun c => cls (tau s c)) c' 64
    have h2 := (List.perm_insertionSort (· ≤ ·)
      ((List.range 64).map (fun c => cls (tau s c)))).count_eq c'
    have h3 : ((List.range 64).map (fun c => cls (tau s c))).insertionSort (· ≤ ·) =
        CLR.getD (cls s) [] := chk_cc s h
    rw [h3] at h2
    rw [h1, ← h2]
    unfold cc
    rw [if_pos (cls_lt' s h)]
  · obtain rfl : s = 658 := by omega
    rw [cls_dead, cc_dead]
    refine Finset.sum_eq_zero fun c _ => if_neg ?_
    rw [tau_dead, cls_dead]
    omega

/-- The number of words of length `m` leading to a state of the class `c`. -/
def N (m c : ℕ) : ℕ := ∑ β : Fin m → Col, if cls (run m β) = c then 1 else 0

/-- One step of the counts of the classes. -/
def Mop (f : ℕ → ℕ) (c' : ℕ) : ℕ := ∑ c ∈ range 25, f c * cc c c'

/-- The number of arrays of minima from the counts of the classes. -/
def Aop (f : ℕ → ℕ) : ℕ := ∑ c ∈ range 25, f c * wc c

theorem a_succ (m : ℕ) : a (m + 1) = Aop (N m) := by
  classical
  have h1 : a (m + 1) = ∑ B : Fin (m + 1) → Col,
      if finOK (run m (Fin.init B)) (rc (B (Fin.last m))) then 1 else 0 := by
    rw [a_eq_sum (m + 1)]
    exact Finset.sum_congr rfl fun B _ => if_congr (mem_image_iff m B) rfl rfl
  have h2 : (∑ B : Fin (m + 1) → Col,
      if finOK (run m (Fin.init B)) (rc (B (Fin.last m))) then 1 else 0) =
      ∑ β : Fin m → Col, ∑ γ : Col, if finOK (run m β) (rc γ) then 1 else 0 :=
    sum_snoc m (fun β γ => if finOK (run m β) (rc γ) then 1 else 0)
  have h3 : ∀ β : Fin m → Col, (∑ γ : Col, if finOK (run m β) (rc γ) then 1 else 0) =
      wc (cls (run m β)) := fun β =>
    (sum_row (fun c => if finOK (run m β) c then 1 else 0)).trans (w_cls _ (run_lt m β))
  rw [h1, h2, Finset.sum_congr rfl (fun β _ => h3 β),
    sum_fiber (fun β : Fin m → Col => cls (run m β)) (fun β => cls_lt _) wc,
    Finset.sum_range_succ, wc_dead, mul_zero, add_zero]
  rfl

theorem N_zero (c : ℕ) : N 0 c = if c = 0 then 1 else 0 := by
  unfold N
  rw [Fintype.sum_unique]
  show (if cls 0 = c then 1 else 0) = _
  rw [cls_zero]
  by_cases h : c = 0
  · subst h
    rfl
  · rw [if_neg (Ne.symm h), if_neg h]

theorem N_succ (m c' : ℕ) (hc' : c' < 25) : N (m + 1) c' = Mop (N m) c' := by
  have h1 : N (m + 1) c' = ∑ β : Fin m → Col, ∑ γ : Col,
      if cls (tau (run m β) (rc γ)) = c' then 1 else 0 :=
    sum_snoc m (fun β γ => if cls (tau (run m β) (rc γ)) = c' then 1 else 0)
  have h3 : ∀ β : Fin m → Col, (∑ γ : Col, if cls (tau (run m β) (rc γ)) = c' then 1 else 0) =
      cc (cls (run m β)) c' := fun β =>
    (sum_row (fun c => if cls (tau (run m β) c) = c' then 1 else 0)).trans
      (cnt_cls _ (run_lt m β) c' hc')
  rw [h1, Finset.sum_congr rfl (fun β _ => h3 β),
    sum_fiber (fun β : Fin m → Col => cls (run m β)) (fun β => cls_lt _) (fun c => cc c c'),
    Finset.sum_range_succ, cc_dead, mul_zero, add_zero]
  rfl

/-- The counts `N m` of the classes for `m ≤ 8`. -/
def NV : List (List ℕ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 8, 0, 0, 0, 0, 0, 1, 1, 1, 4, 1, 1, 3, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0],
   [0, 32, 0, 0, 0, 0, 0, 1, 1, 3, 14, 1, 2, 9, 1, 1, 5, 1, 1, 2, 1, 1, 1, 1, 1],
   [0, 93, 0, 0, 0, 0, 0, 1, 4, 9, 27, 3, 5, 14, 2, 2, 6, 1, 1, 2, 1, 2, 2, 2, 2],
   [0, 206, 0, 0, 0, 0, 0, 1, 11, 14, 42, 7, 6, 18, 4, 2, 6, 1, 1, 2, 1, 6, 5, 4, 3],
   [0, 382, 0, 0, 0, 0, 0, 1, 19, 18, 56, 10, 6, 21, 5, 2, 6, 1, 1, 2, 1, 17, 12, 8, 4],
   [0, 628, 0, 0, 0, 0, 0, 1, 30, 21, 68, 14, 6, 23, 6, 2, 6, 1, 1, 2, 1, 36, 22, 13, 5],
   [0, 954, 0, 0, 0, 0, 0, 1, 43, 23, 81, 19, 6, 25, 7, 2, 6, 1, 1, 2, 1, 66, 36, 19, 6]]

/-- The table of the counts `N m c` for `m ≤ 8`. -/
def nv (m c : ℕ) : ℕ := (NV.getD m []).getD c 0

/-- The coefficients `K j` of `N (k + 8) = Sum_j C(k, j) K j`. -/
def KT : List (List ℕ) :=
  [[0, 954, 0, 0, 0, 0, 0, 1, 43, 23, 81, 19, 6, 25, 7, 2, 6, 1, 1, 2, 1, 66, 36, 19, 6],
   [0, 426, 0, 0, 0, 0, 0, 0, 16, 2, 15, 6, 0, 2, 1, 0, 0, 0, 0, 0, 0, 43, 19, 7, 1],
   [0, 127, 0, 0, 0, 0, 0, 0, 5, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 6, 1, 0],
   [0, 33, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0],
   [0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The table of the coefficients `K j c`. -/
def K (j c : ℕ) : ℕ := (KT.getD j []).getD c 0

theorem chk_nv0 : ∀ c < 25, nv 0 c = if c = 0 then 1 else 0 := by
  decide +kernel

theorem chk_nv : ∀ m < 8, ∀ c < 25, Mop (nv m) c = nv (m + 1) c := by
  decide +kernel

theorem chk_K0 : ∀ c < 25, K 0 c = nv 8 c := by
  decide +kernel

theorem chk_K : ∀ j < 6, ∀ c < 25, Mop (K j) c = K j c + K (j + 1) c := by
  decide +kernel

theorem K_six (c : ℕ) : K 6 c = 0 := rfl

theorem Mop_congr {f g : ℕ → ℕ} (h : ∀ c < 25, f c = g c) (c' : ℕ) : Mop f c' = Mop g c' := by
  unfold Mop
  exact Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_range.mp hc)]

theorem Aop_congr {f g : ℕ → ℕ} (h : ∀ c < 25, f c = g c) : Aop f = Aop g := by
  unfold Aop
  exact Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_range.mp hc)]

theorem Mop_lin (S : Finset ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (s' : ℕ) :
    Mop (fun s => ∑ j ∈ S, c j * F j s) s' = ∑ j ∈ S, c j * Mop (F j) s' := by
  unfold Mop
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem Aop_lin (S : Finset ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ) :
    Aop (fun s => ∑ j ∈ S, c j * F j s) = ∑ j ∈ S, c j * Aop (F j) := by
  unfold Aop
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem N_small : ∀ m ≤ 8, ∀ c < 25, N m c = nv m c := by
  intro m
  induction m with
  | zero =>
    intro _ s hs
    rw [N_zero, chk_nv0 s hs]
  | succ m ih =>
    intro hm s hs
    rw [N_succ m s hs, Mop_congr (g := nv m) (fun s' hs' => ih (by omega) s' hs') s,
      chk_nv m (by omega) s hs]

theorem N_big (k : ℕ) : ∀ c < 25, N (k + 8) c = ∑ j ∈ range 6, k.choose j * K j c := by
  induction k with
  | zero =>
    intro s hs
    rw [Nat.zero_add, N_small 8 le_rfl s hs, ← chk_K0 s hs]
    simp [Finset.sum_range_succ]
  | succ k ih =>
    intro s hs
    rw [show k + 1 + 8 = (k + 8) + 1 by omega, N_succ _ s hs,
      Mop_congr (g := fun s => ∑ j ∈ range 6, k.choose j * K j s) ih, Mop_lin]
    rw [Finset.sum_congr rfl (fun j hj => by rw [chk_K j (Finset.mem_range.mp hj) s hs])]
    have h6 := K_six s
    have p1 : (k + 1).choose 1 = k.choose 0 + k.choose 1 := Nat.choose_succ_succ k 0
    have p2 : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
    have p3 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
    have p4 : (k + 1).choose 4 = k.choose 3 + k.choose 4 := Nat.choose_succ_succ k 3
    have p5 : (k + 1).choose 5 = k.choose 4 + k.choose 5 := Nat.choose_succ_succ k 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, p1, p2, p3, p4, p5,
      Nat.choose_zero_right, h6]
    ring

theorem chk_AK :
    Aop (K 0) = 1426 ∧ Aop (K 1) = 608 ∧ Aop (K 2) = 181 ∧ Aop (K 3) = 46 ∧ Aop (K 4) = 9 ∧
    Aop (K 5) = 1 := by
  decide +kernel

theorem chk_A1 : Aop (nv 0) = 7 := by
  decide +kernel

theorem a_1 : a 1 = 7 := by
  show a (0 + 1) = 7
  rw [a_succ, Aop_congr (fun s hs => N_small 0 (by norm_num) s hs)]
  exact chk_A1

theorem chk_A2 : Aop (nv 1) = 12 := by
  decide +kernel

theorem a_2 : a 2 = 12 := by
  show a (1 + 1) = 12
  rw [a_succ, Aop_congr (fun s hs => N_small 1 (by norm_num) s hs)]
  exact chk_A2

theorem chk_A3 : Aop (nv 2) = 28 := by
  decide +kernel

theorem a_3 : a 3 = 28 := by
  show a (2 + 1) = 28
  rw [a_succ, Aop_congr (fun s hs => N_small 2 (by norm_num) s hs)]
  exact chk_A3

theorem chk_A4 : Aop (nv 3) = 83 := by
  decide +kernel

theorem a_4 : a 4 = 83 := by
  show a (3 + 1) = 83
  rw [a_succ, Aop_congr (fun s hs => N_small 3 (by norm_num) s hs)]
  exact chk_A4

theorem chk_A5 : Aop (nv 4) = 187 := by
  decide +kernel

theorem a_5 : a 5 = 187 := by
  show a (4 + 1) = 187
  rw [a_succ, Aop_congr (fun s hs => N_small 4 (by norm_num) s hs)]
  exact chk_A5

theorem chk_A6 : Aop (nv 5) = 358 := by
  decide +kernel

theorem a_6 : a 6 = 358 := by
  show a (5 + 1) = 358
  rw [a_succ, Aop_congr (fun s hs => N_small 5 (by norm_num) s hs)]
  exact chk_A6

theorem chk_A7 : Aop (nv 6) = 613 := by
  decide +kernel

theorem a_7 : a 7 = 613 := by
  show a (6 + 1) = 613
  rw [a_succ, Aop_congr (fun s hs => N_small 6 (by norm_num) s hs)]
  exact chk_A7

theorem chk_A8 : Aop (nv 7) = 962 := by
  decide +kernel

theorem a_8 : a 8 = 962 := by
  show a (7 + 1) = 962
  rw [a_succ, Aop_congr (fun s hs => N_small 7 (by norm_num) s hs)]
  exact chk_A8

theorem a_big (k : ℕ) :
    a (k + 9) = 1426 + 608 * k + 181 * k.choose 2 + 46 * k.choose 3 +
      9 * k.choose 4 + 1 * k.choose 5 := by
  rw [show k + 9 = (k + 8) + 1 by omega, a_succ,
    Aop_congr (g := fun s => ∑ j ∈ range 6, k.choose j * K j s) (N_big k), Aop_lin]
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := chk_AK
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5,
    Nat.choose_zero_right, Nat.choose_one_right]
  ring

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

theorem choose5 (m : ℕ) :
    (m.choose 5 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) / 120 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, choose4]
    push_cast
    ring

theorem a_9 : a 9 = 1426 := by
  have h := a_big 0
  norm_num [Nat.choose] at h
  exact h

theorem a_10 : a 10 = 2034 := by
  have h := a_big 1
  norm_num [Nat.choose] at h
  exact h

theorem a_11 : a 11 = 2823 := by
  have h := a_big 2
  norm_num [Nat.choose] at h
  exact h

theorem a_12 : a 12 = 3839 := by
  have h := a_big 3
  norm_num [Nat.choose] at h
  exact h

theorem a_13 : a 13 = 5137 := by
  have h := a_big 4
  norm_num [Nat.choose] at h
  exact h

theorem a_14 : a 14 = 6782 := by
  have h := a_big 5
  norm_num [Nat.choose] at h
  exact h

theorem closedQ (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℚ) = (1 / 120) * (n : ℚ) ^ 5 - (1 / 12) * (n : ℚ) ^ 4 + (47 / 24) * (n : ℚ) ^ 3
      - (23 / 12) * (n : ℚ) ^ 2 + (1771 / 30) * (n : ℚ) - 323 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
  rw [a_big]
  push_cast
  rw [choose2, choose3, choose4, choose5]
  ring

theorem hardin (n : ℕ) (hn : 8 < n) :
    (a n : ℚ) = (1 / 120) * (n : ℚ) ^ 5 - (1 / 12) * (n : ℚ) ^ 4 + (47 / 24) * (n : ℚ) ^ 3
      - (23 / 12) * (n : ℚ) ^ 2 + (1771 / 30) * (n : ℚ) - 323 :=
  closedQ n hn

theorem recurrence (n : ℕ) (hn : 14 < n) :
    (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4)
      + 6 * a (n - 5) - a (n - 6) := by
  have h : ((a n : ℤ) : ℚ) = ((6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4)
      + 6 * a (n - 5) - a (n - 6) : ℤ) : ℚ) := by
    push_cast
    rw [closedQ n (by omega), closedQ (n - 1) (by omega), closedQ (n - 2) (by omega),
      closedQ (n - 3) (by omega), closedQ (n - 4) (by omega), closedQ (n - 5) (by omega),
      closedQ (n - 6) (by omega)]
    push_cast [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega]
    ring
  exact_mod_cast h

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
        X * (7 - 30 * X + 61 * X ^ 2 - 45 * X ^ 3 - 26 * X ^ 4 + 59 * X ^ 5 - 35 * X ^ 6
          + 3 * X ^ 7 + 24 * X ^ 8 - 21 * X ^ 9 + 3 * X ^ 10 + X ^ 11 - X ^ 12 + X ^ 13) := by
  set F : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hF
  have key : PowerSeries.mk F * (1 - X) ^ 6 =
      C 1 * (PowerSeries.mk F * X ^ 0) - C 6 * (PowerSeries.mk F * X ^ 1) +
        C 15 * (PowerSeries.mk F * X ^ 2) - C 20 * (PowerSeries.mk F * X ^ 3) +
        C 15 * (PowerSeries.mk F * X ^ 4) - C 6 * (PowerSeries.mk F * X ^ 5) +
        C 1 * (PowerSeries.mk F * X ^ 6) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (X : ℚ⟦X⟧) * (7 - 30 * X + 61 * X ^ 2 - 45 * X ^ 3 - 26 * X ^ 4 + 59 * X ^ 5
      - 35 * X ^ 6 + 3 * X ^ 7 + 24 * X ^ 8 - 21 * X ^ 9 + 3 * X ^ 10 + X ^ 11 - X ^ 12
      + X ^ 13) =
      C 7 * X ^ 1 - C 30 * X ^ 2 + C 61 * X ^ 3 - C 45 * X ^ 4 - C 26 * X ^ 5 + C 59 * X ^ 6 -
        C 35 * X ^ 7 + C 3 * X ^ 8 + C 24 * X ^ 9 - C 21 * X ^ 10 + C 3 * X ^ 11 +
        C 1 * X ^ 12 - C 1 * X ^ 13 + C 1 * X ^ 14 := by
    simp only [map_one, map_ofNat]
    ring
  rw [key, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  by_cases hk : k < 15
  · interval_cases k <;>
      norm_num [hF, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, a_12, a_13, a_14]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 15 := ⟨k - 15, by omega⟩
    simp only [show 0 ≤ j + 15 by omega, show 1 ≤ j + 15 by omega, show 2 ≤ j + 15 by omega,
      show 3 ≤ j + 15 by omega, show 4 ≤ j + 15 by omega, show 5 ≤ j + 15 by omega,
      show 6 ≤ j + 15 by omega,
      show j + 15 - 0 = j + 15 by omega, show j + 15 - 1 = j + 14 by omega,
      show j + 15 - 2 = j + 13 by omega, show j + 15 - 3 = j + 12 by omega,
      show j + 15 - 4 = j + 11 by omega, show j + 15 - 5 = j + 10 by omega,
      show j + 15 - 6 = j + 9 by omega,
      show ¬ (j + 15 = 1) by omega, show ¬ (j + 15 = 2) by omega, show ¬ (j + 15 = 3) by omega,
      show ¬ (j + 15 = 4) by omega, show ¬ (j + 15 = 5) by omega, show ¬ (j + 15 = 6) by omega,
      show ¬ (j + 15 = 7) by omega, show ¬ (j + 15 = 8) by omega, show ¬ (j + 15 = 9) by omega,
      show ¬ (j + 15 = 10) by omega, show ¬ (j + 15 = 11) by omega,
      show ¬ (j + 15 = 12) by omega, show ¬ (j + 15 = 13) by omega,
      show ¬ (j + 15 = 14) by omega,
      show ¬ (j + 15 = 0) by omega, show ¬ (j + 14 = 0) by omega, show ¬ (j + 13 = 0) by omega,
      show ¬ (j + 12 = 0) by omega, show ¬ (j + 11 = 0) by omega, show ¬ (j + 10 = 0) by omega,
      show ¬ (j + 9 = 0) by omega,
      if_true, if_false, hF]
    rw [closedQ (j + 15) (by omega), closedQ (j + 14) (by omega), closedQ (j + 13) (by omega),
      closedQ (j + 12) (by omega), closedQ (j + 11) (by omega), closedQ (j + 10) (by omega),
      closedQ (j + 9) (by omega)]
    push_cast
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a220036.main :=
  ⟨OMA.Helpers.hardin, OMA.Helpers.gen_fun, OMA.Helpers.recurrence⟩
